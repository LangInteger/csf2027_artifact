(** * Preservation of noninterference by REVAL

    If [⊢ log_rel e_t e_s] and the source program is noninterferent, so
    is the target ([preservation_of_noninterference]).

    Secrets live in the initial global memory; [LowIn] is an arbitrary
    low-equivalence on initial states.  An attacker observes, for each
    run of [main]:
    - the return value,
    - the final value of every low global ([L]),
    - the requests it sends to the environment (external calls:
      function and argument),
    - whether the run terminates.
    The answers of the environment (return values of external calls)
    are inputs, not secrets: external functions may be stateful or
    nondeterministic, and two runs are only required to look the same as
    long as the environment has answered them identically
    ([same_requests]).
    Values are compared by [obs_val], i.e. equal on their pointer-free
    parts ([obs_val_loc_free_eq]); pointer bits are not observable.

    Noninterference is stated in the ∀∀ form (any two low-equivalent
    runs look the same), which is preserved by the ∀∃ REVAL refinement.

    The proof relates every target run to a source run with the same
    trace, an [obs_val]-related return value and [equivalence]-related
    final memory ([reval_guarded_ctx_convergence_main], the lemma behind
    the halting case of [preservation_of_respecting_the_specs]), and
    every fairly diverging target run to a fairly diverging source run
    ([fresh_log_rel_guarded_main_prog_ref]).  The premises are those of
    [preservation_of_respecting_the_specs]. *)
From stdpp Require Import gmap.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language fairness.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulang Require Import behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn lang_core.
From iris.prelude Require Import options.

Lemma obs_val_sym v1 v2 : obs_val v1 v2 → obs_val v2 v1.
Proof.
  revert v2. induction v1 as [[]| | |]; intros [[]| | |]; naive_solver.
Qed.

(** On pointer-free values, [obs_val] is equality. *)
Lemma obs_val_loc_free_eq v1 v2 : loc_free v1 → obs_val v1 v2 → v1 = v2.
Proof.
  revert v2. induction v1 as [[]| | |]; intros [[]| | |]; simpl; naive_solver.
Qed.

(** External events are related by field-wise equality, so related
    traces are equal. *)
Lemma TraceRel_eq (t1 t2 : trace (val:=val)) : TraceRel t1 t2 → t1 = t2.
Proof.
  induction 1 as [|[f1 a1 r1] [f2 a2 r2] t1 t2 [? [? ?]] _ IH];
    simpl in *; subst; done.
Qed.

(** Low-equivalence of two outcomes: return values, and the low globals
    present in both final states, agree up to pointer values. *)
Definition low_eq (L : gset string) (v1 : val) (σ1 : state) (v2 : val) (σ2 : state) : Prop :=
  obs_val v1 v2 ∧
  ∀ n, n ∈ L → n ∈ σ1.(globals) → n ∈ σ2.(globals) →
    ∀ ls1 w1 ls2 w2,
      σ1.(heap) !! global_loc n = Some (ls1, w1) →
      σ2.(heap) !! global_loc n = Some (ls2, w2) →
      obs_val w1 w2.

(** [main] started in [σ] returns [v] in final state [s] after the
    external trace [tr]. *)
Definition run_out (q : prog) σ v s tr : Prop :=
  ∃ I T, pool_steps q [language.of_call "main" #()] σ I (of_val v :: T) s tr.

(** The textbook input relation: both runs start from initial global
    memories over the same variables that agree on the low ones in [L];
    the other (high) globals may differ arbitrarily. *)
Definition low_in (L : gset string) (σ1 σ2 : state) : Prop :=
  ∃ gs1 gs2, σ1 = state_init gs1 ∧ σ2 = state_init gs2 ∧
    dom gs1 = dom gs2 ∧ ∀ n, n ∈ L → gs1 !! n = gs2 !! n.

(** Two external-call traces send the same requests as long as the
    environment has answered identically: corresponding calls target the
    same function with the same argument, and once the answers diverge
    nothing more is required.  Under identical answers the traces are
    equal ([same_requests_responses_eq]). *)
Fixpoint same_requests (t1 t2 : trace (val:=val)) : Prop :=
  match t1, t2 with
  | [], [] => True
  | e1 :: t1', e2 :: t2' =>
      ee_fn e1 = ee_fn e2 ∧ ee_arg e1 = ee_arg e2 ∧
      (ee_ret e1 = ee_ret e2 → same_requests t1' t2')
  | _, _ => False
  end.

(** The environment's answers along a trace. *)
Definition responses (t : trace (val:=val)) : list val := ee_ret <$> t.

Lemma same_requests_responses_eq t1 t2 :
  same_requests t1 t2 → responses t1 = responses t2 → t1 = t2.
Proof.
  revert t2. induction t1 as [|[f1 a1 r1] t1 IH]; intros [|[f2 a2 r2] t2]; simpl; try done.
  intros (? & ? & Hrest) [= ? Hr]; subst. f_equal. by apply IH; [apply Hrest|].
Qed.

(** Termination-sensitive noninterference, ∀∀ form, relative to the
    environment's answers. *)
Definition noninterference (q : prog) (Init : state → Prop)
    (LowIn : state → state → Prop) (L : gset string) : Prop :=
  (* terminating runs: the same requests while the environment answers
     alike, and the same low outputs if it answered alike throughout *)
  (∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
    ∀ v1 s1 tr1 v2 s2 tr2, run_out q σ1 v1 s1 tr1 → run_out q σ2 v2 s2 tr2 →
      same_requests tr1 tr2 ∧
      (responses tr1 = responses tr2 → low_eq L v1 s1 v2 s2)) ∧
  (* termination: if one run returns, no low-equivalent run diverges *)
  (∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
    (∃ v s tr, run_out q σ1 v s tr) →
    ¬ fair_div q [language.of_call "main" #()] σ2).

Section noninterference.
  Context `{!simpleGpreS Σ} `{!simpleGS Σ}.
  Variable heap_by_uid : uobj_id → list loc.
  Variable ext_funcs : string → option (bool * ((state → Prop) * (state → Prop))).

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
  Hypothesis Hwf_t : program_well_formed heap_by_uid heap_by_uid uid p_t e_t.
  Hypothesis Hwf_s : program_well_formed heap_by_uid heap_by_uid uid p_s e_s.
  Hypothesis Habi : ∀ fname argv vret,
      loc_free argv → after_external vret fname argv → loc_free vret.
  Hypothesis Hadd : ∀ l k, In l (heap_by_uid uid) → In (l +ₗ k) (heap_by_uid uid).

  (** Admissible initial states: the ones the main theorem accepts. *)
  Definition ni_init (σ : state) : Prop :=
    init_state σ σ ∧ program_state heap_by_uid uid σ ∧
    safe p_s (language.of_call "main" #()) σ.

  Lemma main_reachable_nofork q y e σ :
    q !! "main" = Some (y, e) →
    program_well_formed heap_by_uid heap_by_uid uid q e →
    reachable_nofork q [language.of_call "main" #()] σ.
  Proof.
    intros Hmain_q Hwf.
    apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc|done].
  Qed.

  Lemma main_entry_wf q y e :
    q !! "main" = Some (y, e) →
    program_well_formed heap_by_uid heap_by_uid uid q e →
    program_well_formed heap_by_uid heap_by_uid uid q (language.of_call "main" #()).
  Proof using ext_funcs.
    intros. by eapply (program_well_formed_main_entry heap_by_uid ext_funcs).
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
    destruct (main_entry_wf p_s x e_s Hmain_s Hwf_s) as [Hwfe Hwfp].
    exact (proj1 (program_state_preserved_by_hl_steps heap_by_uid uid p_s
      Habi Hadd Hwfp _ _ Hrtc (conj Hps Hwfe))).
  Qed.

  (** A target global cell, [equivalence]-matched to a source state that
      satisfies [program_state], has a source counterpart holding an
      [obs_val]-related value. *)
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

  (** Every terminating target run is matched by a source run with the
      same trace, an [obs_val]-related return value and an
      [equivalence]-related final state. *)
  Lemma target_run_matched σ v t tr :
    ni_init σ →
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

  (** Every fairly diverging target run is matched by a fairly diverging
      source run. *)
  Lemma target_div_matched σ :
    ni_init σ →
    fair_div p_t [language.of_call "main" #()] σ →
    fair_div p_s [language.of_call "main" #()] σ.
  Proof using All.
    intros (Hinit & Hps & Hsafe) Hdiv.
    assert (Hmain_t : p_t !! "main" = Some (x, e_t)) by by rewrite /p_t lookup_insert.
    assert (Hfree : free_vars e_t ∪ free_vars e_s ⊆ {[x]}).
    { rewrite Hfv_t Hfv_s. set_solver. }
    assert (Href : @simuliris.simulation.behavior_extn.prog_ref simp_lang
      (λ σ_t σ_s, init_state σ_t σ_s ∧ program_state heap_by_uid uid σ_t)
      "main" #() obs_val p_t p_s).
    { eapply (fresh_log_rel_guarded_main_prog_ref heap_by_uid ext_funcs ∅ ∅ ∅); eauto.
      - by eapply wf_prog_no_alloc.
      - by eapply main_entry_wf. }
    destruct (Href σ σ (conj Hinit Hps) Hsafe) as (Hdiv_ref & _ & _).
    exact (Hdiv_ref Hdiv).
  Qed.

  Theorem preservation_of_noninterference LowIn L :
    noninterference p_s ni_init LowIn L →
    noninterference p_t ni_init LowIn L.
  Proof using All.
    intros [Hni Hterm]. split.
    - intros σ1 σ2 Hi1 Hi2 Hlow v1 t1 tr1 v2 t2 tr2 Hr1 Hr2.
      destruct (target_run_matched σ1 v1 t1 tr1 Hi1 Hr1)
        as (w1 & s1 & Hrs1 & Hov1 & Heq1 & Hpss1).
      destruct (target_run_matched σ2 v2 t2 tr2 Hi2 Hr2)
        as (w2 & s2 & Hrs2 & Hov2 & Heq2 & Hpss2).
      destruct (Hni σ1 σ2 Hi1 Hi2 Hlow _ _ _ _ _ _ Hrs1 Hrs2) as [Hreq Hout].
      split; [exact Hreq|]. intros Hresp.
      destruct (Hout Hresp) as [Hvw Hgw]. split.
      + etrans; [exact Hov1|]. etrans; [exact Hvw|]. by apply obs_val_sym.
      + intros n HnL Hn1 Hn2 ls1 x1 ls2 x2 Ht1 Ht2.
        destruct (equivalence_global_cell s1 t1 n ls1 x1 Hpss1 Heq1 Hn1 Ht1)
          as (ls1' & y1 & Hs1' & Hxy1).
        destruct (equivalence_global_cell s2 t2 n ls2 x2 Hpss2 Heq2 Hn2 Ht2)
          as (ls2' & y2 & Hs2' & Hxy2).
        assert (Hn1' : n ∈ s1.(globals)) by (destruct Heq1 as [-> _]; done).
        assert (Hn2' : n ∈ s2.(globals)) by (destruct Heq2 as [-> _]; done).
        pose proof (Hgw n HnL Hn1' Hn2' _ _ _ _ Hs1' Hs2') as Hy.
        etrans; [exact Hxy1|]. etrans; [exact Hy|]. by apply obs_val_sym.
    - intros σ1 σ2 Hi1 Hi2 Hlow (v1 & t1 & tr1 & Hr1) Hdiv.
      destruct (target_run_matched σ1 v1 t1 tr1 Hi1 Hr1) as (w1 & s1 & Hrs1 & _).
      eapply (Hterm σ1 σ2 Hi1 Hi2 Hlow); [by eauto|].
      exact (target_div_matched σ2 Hi2 Hdiv).
  Qed.

  (** Textbook form, the same [L] on both sides: if equal low inputs give
      equal low outputs (return value, low globals, requests to the
      environment, termination) in the source, the same holds in the target. *)
  Corollary preservation_of_noninterference_low L :
    noninterference p_s ni_init (low_in L) L →
    noninterference p_t ni_init (low_in L) L.
  Proof using All. apply preservation_of_noninterference. Qed.
End noninterference.
