(** * Noninterference as a corollary of [preservation_of_respecting_the_specs]

    The main theorem transports a unary postcondition [Q_s] on the
    source's final (value, state) to [build_target_specification Q_s] on
    the target's.  Instantiating it with the source's *strongest*
    postcondition — "is the outcome of some source run" — shows that
    every target outcome is matched by a source outcome, up to
    [obs_val] on the value and [equivalence] on the state.  Applying
    this once per run lifts any ∀∀ two-run property [P] of source
    outcomes to the target, transported the same way
    ([build_target_2spec]).  Noninterference over the return value and
    final global memory is the instance where [P] is a low-equivalence.

    The main theorem is used as a black box.  What this corollary does
    not cover:
    - external-call traces ([Q] sees only the final value and state; see
      [noninterference_simulang.v] for the trace-aware version);
    - termination sensitivity ([respecting_the_specs] is a partial-
      correctness property);
    - ∀∃ (possibilistic) properties;
    - direct statements about pointer-valued data: the target property
      is only as strong as [equivalence], and [obs_val] relates any two
      pointers.  On pointer-free values [obs_val] is equality, so
      low-equivalences over pointer-free globals transfer exactly. *)
From stdpp Require Import gmap.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language fairness noninterference.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulang Require Import behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn lang_core.
From simuliris.simulang.simple_inv Require Import noninterference_simulang.
From iris.prelude Require Import options.

Section ni_spec.
  Context `{!simpleGpreS Σ} `{!simpleGS Σ}.
  Variable heap_by_uid : uobj_id → list loc.
  Variable ext_funcs : string → option (bool * ((state → Prop) * (state → Prop))).

  Definition hl_steps (p : prog) : expr * state → expr * state → Prop :=
    rtc (λ '(e0, σ0) '(e1, σ1), hl_prim_step p e0 σ0 e1 σ1).

  (** The strongest postcondition of [e] from [σ]: [(v, s)] is the
      outcome of some run. *)
  Definition strongest_post (p : prog) (e : expr) (σ : state) : val → state → Prop :=
    λ v s, hl_steps p (e, σ) (of_val v, s).

  (** Two-run analogue of [build_target_specification]. *)
  Definition build_target_2spec (P : val → state → val → state → Prop)
      : val → state → val → state → Prop :=
    λ v1 t1 v2 t2, ∃ w1 s1 w2 s2,
      obs_val v1 w1 ∧ equivalence s1 t1 ∧
      obs_val v2 w2 ∧ equivalence s2 t2 ∧ P w1 s1 w2 s2.

  (** An external call that returns is an ordinary [hl_prim_step]. *)
  Lemma hl_external_call_step p e m fname argv vret e' :
    hl_at_external p e = Some (fname, argv) →
    after_external vret fname argv →
    hl_after_external (Some vret) e = Some e' →
    hl_prim_step p e m e' m.
  Proof.
    intros Hat Hae Hafter.
    destruct (hl_after_external_inv _ _ _ _ _ _ Hat Hafter) as (K & <- & <- & Hnone).
    eapply (hl_prim_step_base _ _ _ _ _ []
      (Some {| ee_fn := fname; ee_arg := argv; ee_ret := vret |})).
    eapply Prim_step; [reflexivity|reflexivity|].
    eapply CallExternalS; [exact Hnone|exact Hae].
  Qed.

  (** Every well-formed program respects its own strongest postcondition. *)
  Lemma respecting_strongest_post p uid e σ :
    (∀ fname argv vret, loc_free argv → after_external vret fname argv → loc_free vret) →
    (∀ l k, In l (heap_by_uid uid) → In (l +ₗ k) (heap_by_uid uid)) →
    (∀ fname is_casm specs, ext_funcs fname = Some (is_casm, specs) → is_casm = false) →
    program_well_formed heap_by_uid heap_by_uid uid p e →
    program_state heap_by_uid uid σ →
    respecting_the_specs heap_by_uid ext_funcs p uid e σ (strongest_post p e σ).
  Proof using All.
    intros Habi Hadd Hno_casm [Hwfe Hwfp] Hps.
    set (Inv := λ e' m, program_state heap_by_uid uid m ∧
                        expr_well_formed heap_by_uid p uid e' ∧
                        hl_steps p (e, σ) (e', m)).
    assert (Hstep : ∀ e1 m1 e2 m2, Inv e1 m1 → hl_prim_step p e1 m1 e2 m2 → Inv e2 m2).
    { intros e1 m1 e2 m2 (Hps1 & Hwf1 & Hr) Hs.
      destruct (program_state_preserved_by_hl_prim_step heap_by_uid uid p _ _ _ _
                  Habi Hadd Hwf1 Hwfp Hps1 Hs) as [Hps2 Hwf2].
      split_and!; [done|done|]. eapply rtc_r; [exact Hr|exact Hs]. }
    apply (preservation_of_respecting_the_specs_gen heap_by_uid ext_funcs ∅ ∅ ∅ Inv p uid).
    - intros e' m [[Hcl _] _]. exact Hcl.
    - exact Hstep.
    - intros e' m v (_ & _ & Hr) Hhalt.
      unfold hl_halted in Hhalt. apply of_to_val in Hhalt. subst e'. exact Hr.
    - intros e1 m fname argv is_casm pre m' post vret e2 Hinv Hat Hext _ HR _ Hae Hafter.
      destruct is_casm.
      { symmetry in Hext. discriminate (Hno_casm _ _ _ Hext). }
      assert (m' = m) as ->.
      { eapply R_relation_ps_eq; [apply Hinv|exact HR]. }
      eapply Hstep; [exact Hinv|]. by eapply hl_external_call_step.
    - split_and!; [done|done|apply rtc_refl].
  Qed.

  Context (e_s e_t : expr) (x : string) (p : prog) (uid : uobj_id).
  Let p_t := <["main":=(x, e_t)]> p.
  Let p_s := <["main":=(x, e_s)]> p.

  (** The premises of [preservation_of_respecting_the_specs] that do not
      mention a particular initial state. *)
  Hypothesis Hlog : ∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s.
  Hypothesis Hpwf : map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p.
  Hypothesis Hfv_t : free_vars e_t = ∅.
  Hypothesis Hfv_s : free_vars e_s = ∅.
  Hypothesis Hmain : "main" ∉ dom p.
  Hypothesis Hwf_t : program_well_formed heap_by_uid heap_by_uid uid p_t e_t.
  Hypothesis Hwf_s : program_well_formed heap_by_uid heap_by_uid uid p_s e_s.
  Hypothesis Habi : ∀ fname argv vret,
      loc_free argv → after_external vret fname argv → loc_free vret.
  Hypothesis Hadd : ∀ l k, In l (heap_by_uid uid) → In (l +ₗ k) (heap_by_uid uid).
  Hypothesis Hno_casm : ∀ fname is_casm specs,
      ext_funcs fname = Some (is_casm, specs) → is_casm = false.

  (** One run: every target outcome is matched by a source outcome.
      Proved by the main theorem with [Q_s := strongest_post]. *)
  Lemma target_outcome_matched σ_s σ_t v t :
    safe p_s (language.of_call "main" #()) σ_s →
    init_state σ_t σ_s →
    program_state heap_by_uid uid σ_t →
    hl_steps p_t (e_t, σ_t) (of_val v, t) →
    ∃ w s, obs_val v w ∧ equivalence s t ∧ strongest_post p_s e_s σ_s w s.
  Proof using All.
    intros Hsafe Hinit Hps_t Hsteps.
    assert (Hps_s : program_state heap_by_uid uid σ_s).
    { destruct Hinit as (gs & _ & -> & ->). exact Hps_t. }
    pose proof (preservation_of_respecting_the_specs heap_by_uid ext_funcs ∅ ∅ ∅
      e_s e_t (@Hlog) p uid σ_s σ_t x (strongest_post p_s e_s σ_s) _
      Hpwf Hsafe Hfv_t Hfv_s Hmain Hinit eq_refl Hps_t Hwf_t Hwf_s Habi Hadd Hno_casm
      (respecting_strongest_post p_s uid e_s σ_s Habi Hadd Hno_casm Hwf_s Hps_s))
      as Hrts_t.
    destruct Hwf_t as [Hwfe_t Hwfp_t].
    exact (respecting_the_specs_prim_steps_halted heap_by_uid ext_funcs _ uid _ e_t σ_t v t
      Hrts_t Hps_t Hwfe_t Hwfp_t Habi Hadd Hsteps).
  Qed.

  (** Two runs: a ∀∀ property of source outcome pairs transports to the
      target as [build_target_2spec]. *)
  Theorem preservation_of_two_run_properties
      (P : val → state → val → state → Prop) σ_s1 σ_t1 σ_s2 σ_t2 :
    safe p_s (language.of_call "main" #()) σ_s1 →
    safe p_s (language.of_call "main" #()) σ_s2 →
    init_state σ_t1 σ_s1 → init_state σ_t2 σ_s2 →
    program_state heap_by_uid uid σ_t1 → program_state heap_by_uid uid σ_t2 →
    (∀ w1 s1 w2 s2, strongest_post p_s e_s σ_s1 w1 s1 →
                    strongest_post p_s e_s σ_s2 w2 s2 → P w1 s1 w2 s2) →
    ∀ v1 t1 v2 t2,
      hl_steps p_t (e_t, σ_t1) (of_val v1, t1) →
      hl_steps p_t (e_t, σ_t2) (of_val v2, t2) →
      build_target_2spec P v1 t1 v2 t2.
  Proof using All.
    intros Hsafe1 Hsafe2 Hinit1 Hinit2 Hps1 Hps2 HP v1 t1 v2 t2 Hr1 Hr2.
    destruct (target_outcome_matched _ _ _ _ Hsafe1 Hinit1 Hps1 Hr1)
      as (w1 & s1 & Hobs1 & Heq1 & Hsp1).
    destruct (target_outcome_matched _ _ _ _ Hsafe2 Hinit2 Hps2 Hr2)
      as (w2 & s2 & Hobs2 & Heq2 & Hsp2).
    exists w1, s1, w2, s2. split_and!; try done. by apply HP.
  Qed.

  (** Noninterference over the final value and state, ∀∀ form.  Secrets
      live in the initial state; [LowIn] relates low-equivalent initial
      states, [LowOut] low-equivalent outcomes. *)
  Definition ni_final (q : prog) (e : expr) (Init : state → Prop)
      (LowIn : state → state → Prop) (LowOut : val → state → val → state → Prop) : Prop :=
    ∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
    ∀ v1 s1 v2 s2, strongest_post q e σ1 v1 s1 → strongest_post q e σ2 v2 s2 →
      LowOut v1 s1 v2 s2.

  (** Admissible initial states: the ones the main theorem accepts. *)
  Definition ni_spec_init (σ : state) : Prop :=
    init_state σ σ ∧ program_state heap_by_uid uid σ ∧
    safe p_s (language.of_call "main" #()) σ.

  Corollary preservation_of_noninterference LowIn LowOut :
    ni_final p_s e_s ni_spec_init LowIn LowOut →
    ni_final p_t e_t ni_spec_init LowIn (build_target_2spec LowOut).
  Proof using All.
    intros Hni σ1 σ2 (Hi1 & Hps1 & Hs1) (Hi2 & Hps2 & Hs2) Hlow v1 t1 v2 t2 Hr1 Hr2.
    eapply (preservation_of_two_run_properties LowOut σ1 σ1 σ2 σ2); try done.
    intros w1 s1 w2 s2 Hsp1 Hsp2.
    eapply Hni; [exact (conj Hi1 (conj Hps1 Hs1))|exact (conj Hi2 (conj Hps2 Hs2))|done|done|done].
  Qed.
  (** On pointer-free values, [obs_val] is equality. *)
  Lemma obs_val_loc_free_eq v1 v2 : loc_free v1 → obs_val v1 v2 → v1 = v2.
  Proof.
    revert v2. induction v1 as [[]| | |]; intros [[]| | |]; simpl;
      naive_solver.
  Qed.

  (** Direct low-equivalence of two outcomes: return values and the low
      global cells present in both runs agree up to pointer values.  By
      [obs_val_loc_free_eq], pointer-free observations must be equal. *)
  Definition low_eq (L : gset string) (v1 : val) (σ1 : state) (v2 : val) (σ2 : state) : Prop :=
    obs_val v1 v2 ∧
    ∀ n, n ∈ L → n ∈ σ1.(globals) → n ∈ σ2.(globals) →
      ∀ ls1 w1 ls2 w2,
        σ1.(heap) !! global_loc n = Some (ls1, w1) →
        σ2.(heap) !! global_loc n = Some (ls2, w2) →
        obs_val w1 w2.

  Lemma strongest_post_program_state σ w s :
    program_state heap_by_uid uid σ →
    strongest_post p_s e_s σ w s →
    program_state heap_by_uid uid s.
  Proof using Habi Hadd Hwf_s.
    intros Hps Hsp. destruct Hwf_s as [Hwfe Hwfp].
    exact (proj1 (program_state_preserved_by_hl_steps heap_by_uid uid p_s
      Habi Hadd Hwfp (e_s, σ) (of_val w, s) Hsp (conj Hps Hwfe))).
  Qed.

  (** A target global cell matched by [equivalence] to a source state
      that satisfies [program_state]: the source cell exists and the
      values are [obs_val]-related. *)
  Lemma equivalence_global_cell s t n ls_t w_t :
    program_state heap_by_uid uid s →
    equivalence s t → n ∈ t.(globals) →
    t.(heap) !! global_loc n = Some (ls_t, w_t) →
    ∃ ls_s w_s, s.(heap) !! global_loc n = Some (ls_s, w_s) ∧ obs_val w_t w_s.
  Proof.
    intros (_ & _ & _ & Hgl) [Hgeq Hobs] Hn Ht.
    rewrite -Hgeq in Hn.
    pose proof (Hgl n Hn) as Hdom. apply elem_of_dom in Hdom as [[ls_s w_s] Hs].
    destruct (Hobs n Hn ls_s w_s Hs) as (ls' & w' & Ht' & Hov).
    rewrite Ht in Ht'. injection Ht' as <- <-. eauto.
  Qed.

  (** Noninterference stated directly on the target: if the source keeps
      return values and low globals [obs_val]-equal (in particular, equal
      on pointer-free data), so does the target. *)
  Corollary preservation_of_noninterference_direct LowIn L :
    ni_final p_s e_s ni_spec_init LowIn (low_eq L) →
    ni_final p_t e_t ni_spec_init LowIn (low_eq L).
  Proof using All.
    intros Hni σ1 σ2 Hi1 Hi2 Hlow v1 t1 v2 t2 Hr1 Hr2.
    destruct Hi1 as (Hii1 & Hps1 & Hs1), Hi2 as (Hii2 & Hps2 & Hs2).
    destruct (preservation_of_two_run_properties
      (λ w1 s1 w2 s2, low_eq L w1 s1 w2 s2 ∧
         program_state heap_by_uid uid s1 ∧ program_state heap_by_uid uid s2)
      σ1 σ1 σ2 σ2 Hs1 Hs2 Hii1 Hii2 Hps1 Hps2) with v1 t1 v2 t2
      as (w1 & s1 & w2 & s2 & Hov1 & Heq1 & Hov2 & Heq2 & [Hvw Hgw] & Hpss1 & Hpss2);
      [|done|done|].
    { intros w1 s1 w2 s2 Hsp1 Hsp2. split_and!.
      - eapply Hni; [exact (conj Hii1 (conj Hps1 Hs1))|exact (conj Hii2 (conj Hps2 Hs2))|done|done|done].
      - exact (strongest_post_program_state σ1 w1 s1 Hps1 Hsp1).
      - exact (strongest_post_program_state σ2 w2 s2 Hps2 Hsp2). }
    split.
    - etrans; [exact Hov1|]. etrans; [exact Hvw|]. by apply obs_val_sym.
    - intros n HnL Hn1 Hn2 ls1 x1 ls2 x2 Ht1 Ht2.
      destruct (equivalence_global_cell s1 t1 n ls1 x1 Hpss1 Heq1 Hn1 Ht1)
        as (ls1' & y1 & Hs1' & Hxy1).
      destruct (equivalence_global_cell s2 t2 n ls2 x2 Hpss2 Heq2 Hn2 Ht2)
        as (ls2' & y2 & Hs2' & Hxy2).
      assert (Hn1' : n ∈ s1.(globals)) by (destruct Heq1 as [-> _]; done).
      assert (Hn2' : n ∈ s2.(globals)) by (destruct Heq2 as [-> _]; done).
      pose proof (Hgw n HnL Hn1' Hn2' _ _ _ _ Hs1' Hs2') as Hy.
      etrans; [exact Hxy1|]. etrans; [exact Hy|]. by apply obs_val_sym.
  Qed.
  (** ** Full observation: return value, low globals and external trace

      [respecting_the_specs] postconditions do not see the external
      trace, so this version is built on the convergence lemma that
      the main theorem's halting case uses, which relates one target
      run to one source run on all three observables at once. *)

  (** [main] started in [σ] returns [v] in final state [s] after the
      external trace [tr]. *)
  Definition run_out (q : prog) σ v s tr : Prop :=
    ∃ I T, pool_steps q [language.of_call "main" #()] σ I (of_val v :: T) s tr.

  Definition ni_full (q : prog) (Init : state → Prop)
      (LowIn : state → state → Prop) (L : gset string) : Prop :=
    ∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
    ∀ v1 s1 tr1 v2 s2 tr2, run_out q σ1 v1 s1 tr1 → run_out q σ2 v2 s2 tr2 →
      low_eq L v1 s1 v2 s2 ∧ tr1 = tr2.

  Lemma main_reachable_nofork q y e σ :
    q !! "main" = Some (y, e) →
    program_well_formed heap_by_uid heap_by_uid uid q e →
    reachable_nofork q [language.of_call "main" #()] σ.
  Proof.
    intros Hmain_q Hwf.
    apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc|done].
  Qed.

  (** Source outcomes of [main] satisfy [program_state]. *)
  Lemma run_out_program_state σ w s tr :
    program_state heap_by_uid uid σ →
    run_out p_s σ w s tr →
    program_state heap_by_uid uid s.
  Proof using Habi Hadd Hwf_s ext_funcs.
    intros Hps (J & T & Hrun).
    assert (Hmain_s : p_s !! "main" = Some (x, e_s)) by by rewrite /p_s lookup_insert.
    pose proof (main_reachable_nofork p_s x e_s σ Hmain_s Hwf_s) as Hnf.
    pose proof (no_fork_singleton_pool_tail _ _ _ _ _ _ _ _ Hnf Hrun) as ->.
    pose proof (no_fork_pool_steps_to_rtc _ _ _ _ _ _ _ Hnf Hrun) as Hrtc.
    pose proof (program_well_formed_main_entry heap_by_uid ext_funcs p_s uid x e_s
                  Hmain_s Hwf_s) as [Hwfe Hwfp].
    exact (proj1 (program_state_preserved_by_hl_steps heap_by_uid uid p_s
      Habi Hadd Hwfp _ _ Hrtc (conj Hps Hwfe))).
  Qed.

  (** One run, all observables: every target run is matched by a source
      run with the same trace, an [obs_val]-related return value and an
      [equivalence]-related final state. *)
  Lemma target_run_matched σ v t tr :
    ni_spec_init σ →
    run_out p_t σ v t tr →
    ∃ w s, run_out p_s σ w s tr ∧ obs_val v w ∧ equivalence s t ∧
      program_state heap_by_uid uid s.
  Proof using All.
    intros (Hinit & Hps & Hsafe) (J & T & Hrun).
    assert (Hmain_t : p_t !! "main" = Some (x, e_t)) by by rewrite /p_t lookup_insert.
    pose proof (no_fork_singleton_pool_tail _ _ _ _ _ _ _ _
      (main_reachable_nofork p_t x e_t σ Hmain_t Hwf_t) Hrun) as ->.
    assert (Hfree : free_vars e_t ∪ free_vars e_s ⊆ {[x]}).
    { rewrite Hfv_t Hfv_s. set_solver. }
    destruct (reval_guarded_ctx_convergence_main heap_by_uid ext_funcs ∅ ∅ ∅
      e_s e_t x p uid Hpwf Hfree (@Hlog) Habi Hadd Hwf_t σ σ Hinit Hps Hsafe)
      as [_ Hconv].
    destruct (Hconv _ _ _ _ Hrun)
      as (w & T_s & s & J_s & tr_s & Hrun_s & Htr & Hobs & Hglobs).
    apply TraceRel_eq in Htr. subst tr_s.
    exists w, s. split_and!.
    - by exists J_s, T_s.
    - exact Hobs.
    - split; [|exact Hglobs].
      rewrite (globals_preserved_by_pool_steps _ _ _ _ _ _ _ Hrun_s).
      rewrite (globals_preserved_by_pool_steps _ _ _ _ _ _ _ Hrun). done.
    - eapply run_out_program_state; [exact Hps|by exists J_s, T_s].
  Qed.

  (** Noninterference on target runs over the return value, the low
      globals (pointer-free parts equal) and the external trace. *)
  Theorem preservation_of_noninterference_full LowIn L :
    ni_full p_s ni_spec_init LowIn L →
    ni_full p_t ni_spec_init LowIn L.
  Proof using All.
    intros Hni σ1 σ2 Hi1 Hi2 Hlow v1 t1 tr1 v2 t2 tr2 Hr1 Hr2.
    destruct (target_run_matched σ1 v1 t1 tr1 Hi1 Hr1)
      as (w1 & s1 & Hrs1 & Hov1 & Heq1 & Hpss1).
    destruct (target_run_matched σ2 v2 t2 tr2 Hi2 Hr2)
      as (w2 & s2 & Hrs2 & Hov2 & Heq2 & Hpss2).
    destruct (Hni σ1 σ2 Hi1 Hi2 Hlow _ _ _ _ _ _ Hrs1 Hrs2) as [[Hvw Hgw] Htr].
    split; [split|exact Htr].
    - etrans; [exact Hov1|]. etrans; [exact Hvw|]. by apply obs_val_sym.
    - intros n HnL Hn1 Hn2 ls1 x1 ls2 x2 Ht1 Ht2.
      destruct (equivalence_global_cell s1 t1 n ls1 x1 Hpss1 Heq1 Hn1 Ht1)
        as (ls1' & y1 & Hs1' & Hxy1).
      destruct (equivalence_global_cell s2 t2 n ls2 x2 Hpss2 Heq2 Hn2 Ht2)
        as (ls2' & y2 & Hs2' & Hxy2).
      assert (Hn1' : n ∈ s1.(globals)) by (destruct Heq1 as [-> _]; done).
      assert (Hn2' : n ∈ s2.(globals)) by (destruct Heq2 as [-> _]; done).
      pose proof (Hgw n HnL Hn1' Hn2' _ _ _ _ Hs1' Hs2') as Hy.
      etrans; [exact Hxy1|]. etrans; [exact Hy|]. by apply obs_val_sym.
  Qed.
End ni_spec.
