(** * Non-vacuity check for [preservation_of_respecting_the_specs]

    An earlier version of the main theorem assumed
      [∀ e σ e' σ' efs eo, prim_step p e σ e' σ' efs eo → efs = []],
    which is false for every SimuLang program ([ForkS] is a base step of
    every program, see [no_fork_premise_unsatisfiable] below), so the
    theorem held vacuously.

    This file instantiates the current theorem on a concrete program and
    discharges every premise except the external ABI assumption on the
    abstract [after_external] relation (which is a [Parameter] and can
    only be assumed).  If a future change makes the premises
    contradictory again, this file stops compiling. *)
From stdpp Require Import gmap.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language fairness.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulang Require Import hoare behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn lang_core.
From iris.prelude Require Import options.

(** The old global no-fork premise cannot hold for any program. *)
Lemma no_fork_premise_unsatisfiable (p : prog) :
  ¬ (∀ e0 σ0 e1 σ1 efs eo, prim_step p e0 σ0 e1 σ1 efs eo → efs = []).
Proof.
  intros H.
  assert (Hst : prim_step p (Fork (Val (LitV LitUnit))) (state_init ∅)
                  (Val (LitV LitUnit)) (state_init ∅) [Val (LitV LitUnit)] None).
  { apply base_prim_step. constructor. }
  specialize (H _ _ _ _ _ _ Hst). discriminate.
Qed.

Definition nv_heap_by_uid : nat → list loc := λ _, [].
Definition nv_ext_funcs : string → option (bool * ((state → Prop) * (state → Prop))) :=
  λ _, None.
Definition nv_e : expr := Val (LitV LitUnit).
Definition nv_prog : prog := <["main" := ("x", nv_e)]> ∅.
Definition nv_σ : state := state_init ∅.
Definition nv_Q : val → state → Prop := λ _ _, True.

Lemma nv_log_rel `{!simpleGS Σ} : ⊢ log_rel nv_e nv_e.
Proof. log_rel. iModIntro. iIntros (π) "_". sim_val. done. Qed.

Section nonvacuity.
  Context `{!simpleGpreS Σ} `{!simpleGS Σ}.


  (** Every thread reachable from [main] is either the initial call or
      the returned unit value. *)
  Lemma nv_reachable T σ I t :
    pool_steps nv_prog [language.of_call "main" #()] nv_σ I T σ t →
    σ = nv_σ ∧ (T = [language.of_call "main" #()] ∨ T = [nv_e]).
  Proof.
    assert (Hgen : ∀ T0 σ0 T σ I t,
      pool_steps nv_prog T0 σ0 I T σ t →
      σ0 = nv_σ → (T0 = [language.of_call "main" #()] ∨ T0 = [nv_e]) →
      σ = nv_σ ∧ (T = [language.of_call "main" #()] ∨ T = [nv_e])).
    { intros T0 σ0 T' σ' I' t' Hs.
      induction Hs as [|T0 T1 T2 σ0 σ1 σ2 i J eo t0 Hstep Hrest IH];
        intros -> HT0; first done.
      apply IH; clear IH Hrest.
      - destruct HT0 as [-> | ->];
          apply pool_step_singleton in Hstep as (e' & efs & Hprim & -> & ->).
        + apply (prim_step_call_inv _ empty_ectx) in Hprim
            as [(fn & Hfn & -> & -> & -> & ->) | (Hnone & _)];
            [done | by rewrite /nv_prog lookup_insert in Hnone].
        + apply val_stuck in Hprim. done.
      - destruct HT0 as [-> | ->];
          apply pool_step_singleton in Hstep as (e' & efs & Hprim & -> & ->).
        + apply (prim_step_call_inv _ empty_ectx) in Hprim
            as [(fn & Hfn & -> & -> & -> & ->) | (Hnone & _)];
            [| by rewrite /nv_prog lookup_insert in Hnone].
          rewrite /nv_prog lookup_insert in Hfn. injection Hfn as <-.
          right. done.
        + apply val_stuck in Hprim. done. }
    intros Hs. eapply Hgen; [exact Hs | done | by left].
  Qed.

  Lemma nv_safe : safe nv_prog (language.of_call "main" #()) nv_σ.
  Proof.
    intros T σ I t Hs e i Hl.
    destruct (nv_reachable _ _ _ _ Hs) as [-> [-> | ->]];
      (destruct i as [|[]]; [|done|done]); injection Hl as <-.
    - right. eexists _, _, _, _.
      apply (Prim_step' _ empty_ectx). eapply CallKnownS.
      + rewrite /nv_prog lookup_insert. done.
      + done.
    - left. done.
  Qed.

  Lemma nv_program_state : program_state nv_heap_by_uid 0 nv_σ.
  Proof.
    rewrite /program_state /nv_σ /state_init /=.
    split_and!.
    - intros ????. done.
    - intros l. rewrite fmap_empty kmap_empty dom_empty. set_solver.
    - intros l ls v. rewrite fmap_empty kmap_empty lookup_empty. done.
    - intros n. rewrite dom_empty. set_solver.
  Qed.

  Lemma nv_wf : program_well_formed nv_heap_by_uid nv_heap_by_uid 0 nv_prog nv_e.
  Proof.
    split.
    - split_and!; done.
    - apply map_Forall_insert_2; last apply map_Forall_empty.
      split_and!; done.
  Qed.

  Lemma nv_respecting_source :
    respecting_the_specs nv_heap_by_uid nv_ext_funcs nv_prog 0 nv_e nv_σ nv_Q.
  Proof using All.
    apply (preservation_of_respecting_the_specs_gen nv_heap_by_uid nv_ext_funcs
      ∅ ∅ ∅ (λ e σ, e = nv_e ∧ σ = nv_σ)).
    - intros e m [-> ->] ????. done.
    - intros e m e' m' [-> ->] Hstep.
      inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
      apply val_stuck in Hprim. done.
    - intros. done.
    - intros e m fname argv ?????? [-> ->] Hat. done.
    - done.
  Qed.

  (** The main theorem, instantiated: all premises but the abstract
      external ABI are discharged above. *)
  Lemma nv_preservation :
    (∀ fname argv vret,
       loc_free argv → after_external vret fname argv → loc_free vret) →
    respecting_the_specs nv_heap_by_uid nv_ext_funcs nv_prog 0 nv_e nv_σ
      (build_target_specification nv_Q).
  Proof using All.
    intros Habi.
    eapply (preservation_of_respecting_the_specs nv_heap_by_uid nv_ext_funcs
      ∅ ∅ ∅ nv_e nv_e (λ _, nv_log_rel) ∅ 0 nv_σ nv_σ "x" nv_Q).
    - apply map_Forall_empty.
    - exact nv_safe.
    - done.
    - done.
    - rewrite dom_empty. set_solver.
    - exists ∅. split; [apply map_Forall_empty | done].
    - reflexivity.
    - exact nv_program_state.
    - exact nv_wf.
    - exact nv_wf.
    - exact Habi.
    - intros ?? [].
    - intros ??? [=].
    - exact nv_respecting_source.
  Qed.
End nonvacuity.
