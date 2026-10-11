(** * Guarded execution boundary, independent of legacy [simulirisGS]

    This module uses one explicitly supplied core dictionary and its
    pointer-free ABI proof.  It does not import [closed_sim] or create a
    legacy simulation instance.  It is the execution-level interface for
    a future guarded open-to-closed and adequacy construction. *)
From iris.bi Require Import bi.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language slsls.
From iris.prelude Require Import options.
Import bi.

Section guarded_exec.
  Context {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP}.
  Context {Λ : language}.
  Context (arg_guard : val Λ → Prop).
  Context (G : guardedSimulirisGS (PROP := PROP) (Λ := Λ) arg_guard).

  Let C : simulirisCoreGS PROP Λ := guarded_sim_core.
  Local Notation SI := (@core_state_interp PROP Λ C).
  Local Notation R := (@core_ext_rel PROP Λ C).
  Let Boundary : guardedExternalRel (@core_ext_rel PROP Λ C) arg_guard :=
    guarded_sim_boundary.
  Local Existing Instance Boundary.

  (** A guarded target external call has a matching source operational
      step, with the same observable event and with the source thread's
      state interpretation updated.  Unlike the legacy axioms, this
      requires the ABI guard at the actual call site. *)
  Lemma guarded_external_step
      (P_t P_s : prog Λ) (σ_t σ_s : state Λ)
      (T_s : list (expr Λ)) (π : thread_id)
      (f : string) (K_s : ectx Λ) (v_t v_s ret_t : val Λ) :
    P_s !! f = None →
    (∀ arg ret, arg_guard arg →
      after_external ret f arg → arg_guard ret) →
    after_external ret_t f v_t →
    T_s !! π = Some (fill K_s (of_call f v_s)) →
    ⌜arg_guard v_t⌝ -∗
    R π v_t v_s -∗
    SI P_t σ_t P_s σ_s T_s -∗
    ∃ ret_s,
      ⌜after_external ret_s f v_s⌝ ∗
      ⌜v_t = v_s ∧ ret_t = ret_s⌝ ∗
      ⌜prim_step P_s (fill K_s (of_call f v_s)) σ_s
        (fill K_s (of_val ret_s)) σ_s []
        (Some (ExtEvent f v_s ret_s))⌝ ∗
      R π ret_t ret_s ∗
      SI P_t σ_t P_s σ_s
        (<[π := fill K_s (of_val ret_s)]> T_s).
  Proof using All.
    iIntros (Hno Hreturns Hafter Hlook) "%Hguard Harg Hstate".
    iDestruct (guarded_external_value_eq
                (R := R) (arg_guard := arg_guard)
                π v_t v_s with "[//] Harg") as %Heq.
    subst v_s.
    iExists ret_t.
    iSplit; first done.
    iSplit; first done.
    iSplit.
    { iPureIntro.
      apply Prim_step'.
      eapply call_base_step_intro_no_body; eauto. }
    iSplitR "Hstate".
    { iApply (guarded_external_refl
                (R := R) (arg_guard := arg_guard) π ret_t).
      iPureIntro. eapply Hreturns; eauto. }
    iApply (core_state_interp_pure_prim_step
              (PROP := PROP) (Λ := Λ) (simulirisCoreGS := C)
              P_t σ_t P_s σ_s
              (fill K_s (of_call f v_t)) T_s π
              (fill K_s (of_val ret_t))
              (Some (ExtEvent f v_t ret_t))
              with "Hstate").
    - done.
    - intros σ. apply Prim_step'.
      eapply call_base_step_intro_no_body; eauto.
  Qed.

  (** Lift the matched external primitive step to both concrete thread
      pools.  Both observable traces are the very same singleton event.
      The conclusion is still conditional on a genuine reachable-call
      guard; no legacy [simulirisGS] field is used. *)
  Lemma guarded_external_pool_steps
      (P_t P_s : prog Λ) (σ_t σ_s : state Λ)
      (T_t T_s : list (expr Λ)) (π : thread_id)
      (f : string) (K_t K_s : ectx Λ)
      (v_t v_s ret_t : val Λ) :
    P_t !! f = None →
    P_s !! f = None →
    (∀ arg ret, arg_guard arg →
      after_external ret f arg → arg_guard ret) →
    after_external ret_t f v_t →
    T_t !! π = Some (fill K_t (of_call f v_t)) →
    T_s !! π = Some (fill K_s (of_call f v_s)) →
    ⌜arg_guard v_t⌝ -∗
    R π v_t v_s -∗
    SI P_t σ_t P_s σ_s T_s -∗
    ∃ ret_s,
      ⌜pool_steps P_t T_t σ_t [π]
        (<[π := fill K_t (of_val ret_t)]> T_t) σ_t
        [ExtEvent f v_t ret_t]⌝ ∗
      ⌜pool_steps P_s T_s σ_s [π]
        (<[π := fill K_s (of_val ret_s)]> T_s) σ_s
        [ExtEvent f v_s ret_s]⌝ ∗
      ⌜ExtEvent f v_t ret_t = ExtEvent f v_s ret_s⌝ ∗
      ⌜TraceRel [ExtEvent f v_t ret_t]
                [ExtEvent f v_s ret_s]⌝ ∗
      R π ret_t ret_s ∗
      SI P_t σ_t P_s σ_s
        (<[π := fill K_s (of_val ret_s)]> T_s).
  Proof using All.
    iIntros (Hnone_t Hnone_s Hreturns Hafter Hlook_t Hlook_s)
      "%Hguard Harg Hstate".
    iDestruct (guarded_external_step P_t P_s
        σ_t σ_s T_s π f K_s v_t v_s ret_t
        Hnone_s Hreturns Hafter Hlook_s
        with "[//] Harg Hstate") as
      (ret_s) "(%Hafter_s & %Heq & %Hprim_s & Hret & Hstate)".
    destruct Heq as [Heq_arg Heq_ret].
    iExists ret_s.
    iSplit.
    { iPureIntro. eapply pool_steps_step_some.
      - apply pool_step_iff. exists (fill K_t (of_call f v_t)),
          (fill K_t (of_val ret_t)), [].
        split.
        + apply Prim_step'.
          eapply call_base_step_intro_no_body; eauto.
        + split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit.
    { iPureIntro. eapply pool_steps_step_some.
      - apply pool_step_iff.
        exists (fill K_s (of_call f v_s)),
          (fill K_s (of_val ret_s)), [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first by iPureIntro; subst.
    iSplit.
    { iPureIntro. subst.
      constructor; [by repeat split | constructor]. }
    iFrame.
  Qed.

  (** Execution-level invariant with both actual histories and their
      observable trace correspondence.  Unlike the legacy meta-level
      simulation, the same explicit core dictionary is used throughout. *)
  Definition guarded_history (P_t P_s : prog Λ)
      (T_t0 T_s0 : tpool Λ) (σ_t0 σ_s0 : state Λ)
      (T_t : tpool Λ) (σ_t : state Λ)
      (T_s : tpool Λ) (σ_s : state Λ) : PROP :=
    (∃ I_t I_s tr_t tr_s,
      ⌜pool_steps P_t T_t0 σ_t0 I_t T_t σ_t tr_t⌝ ∗
      ⌜pool_steps P_s T_s0 σ_s0 I_s T_s σ_s tr_s⌝ ∗
      ⌜TraceRel tr_t tr_s⌝ ∗
      SI P_t σ_t P_s σ_s T_s)%I.

  Lemma guarded_history_init P_t P_s T_t0 T_s0 σ_t0 σ_s0 :
    SI P_t σ_t0 P_s σ_s0 T_s0 -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t0 σ_t0 T_s0 σ_s0.
  Proof using All.
    iIntros "Hstate".
    iExists [], [], [], [].
    iSplit; first by iPureIntro; constructor.
    iSplit; first by iPureIntro; constructor.
    iSplit; first by iPureIntro; constructor.
    iExact "Hstate".
  Qed.

  (** An actual matching external call preserves the *same* history
      invariant, appending one identical observable event to both traces.
      The guard remains an explicit call-site premise. *)
  Lemma guarded_history_external P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) f (K_t K_s : ectx Λ) v_t v_s ret_t :
    P_t !! f = None →
    P_s !! f = None →
    (∀ arg ret, arg_guard arg →
      after_external ret f arg → arg_guard ret) →
    after_external ret_t f v_t →
    T_t !! π = Some (fill K_t (of_call f v_t)) →
    T_s !! π = Some (fill K_s (of_call f v_s)) →
    ⌜arg_guard v_t⌝ -∗
    R π v_t v_s -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s -∗
    ∃ ret_s,
      R π ret_t ret_s ∗
      guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
        (<[π := fill K_t (of_val ret_t)]> T_t) σ_t
        (<[π := fill K_s (of_val ret_s)]> T_s) σ_s.
  Proof using All.
    iIntros (Hnone_t Hnone_s Hreturns Hafter Hlook_t Hlook_s)
      "%Hguard Hval Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iDestruct (guarded_external_pool_steps P_t P_s σ_t σ_s
        T_t T_s π f K_t K_s v_t v_s ret_t
        Hnone_t Hnone_s Hreturns Hafter Hlook_t Hlook_s
        with "[//] Hval Hstate") as
      (ret_s) "(%Hstep_t & %Hstep_s & %Heq & %Htrace_step & Hret & Hstate)".
    iExists ret_s.
    iSplitL "Hret"; first done.
    iExists (It ++ [π]), (Is ++ [π]),
      (tt ++ [ExtEvent f v_t ret_t]),
      (ts ++ [ExtEvent f v_s ret_s]).
    iSplit.
    { iPureIntro. eapply pool_steps_trans; eauto. }
    iSplit.
    { iPureIntro. eapply pool_steps_trans; eauto. }
    iSplit.
    { iPureIntro. eapply Forall2_app; eauto. }
    iExact "Hstate".
  Qed.

  (** Source-only silent reductions: when the source step is pure for
      every state, the existing core stuttering law advances the source
      thread without modifying the target or the observable traces. *)
  Lemma guarded_history_source_pure_step P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_s e_s' : expr Λ) :
    T_s !! π = Some e_s →
    (∀ σ, prim_step P_s e_s σ e_s' σ [] None) →
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t (<[π := e_s']> T_s) σ_s.
  Proof using All.
    iIntros (Hlook Hpure) "Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iExists It, (Is ++ [π]), tt, ts.
    iSplit; first done.
    iSplit.
    { iPureIntro.
      replace ts with (ts ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_s |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_s, e_s', [].
        split; first by apply Hpure.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first done.
    iApply (core_state_interp_pure_prim_step
        (PROP := PROP) (Λ := Λ) (simulirisCoreGS := C)
        P_t σ_t P_s σ_s e_s T_s π e_s' None
        with "Hstate"); done.
  Qed.

  (** Arbitrarily many source-only pure steps (finite stuttering) preserve
      the same paired execution-history invariant, without producing
      observable events or advancing the target. *)
  Lemma guarded_history_source_pure_steps P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_start e_final : expr Λ) :
    T_s !! π = Some e_start →
    rtc (λ e1 e2, ∀ σ, prim_step P_s e1 σ e2 σ [] None)
        e_start e_final →
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t (<[π := e_final]> T_s) σ_s.
  Proof using All.
    intros Hlook Hsteps.
    revert T_s Hlook.
    induction Hsteps as [e | e e_mid e_fin Hpure Hrest IH];
      intros T_s Hlook.
    - iIntros "Hhist".
      rewrite (list_insert_id T_s π e); done.
    - iIntros "Hhist".
      iPoseProof (guarded_history_source_pure_step
        P_t P_s T_t0 T_s0 σ_t0 σ_s0
        T_t σ_t T_s σ_s π e e_mid
        Hlook Hpure with "Hhist") as "Hnext".
      assert (Hlook_mid :
        (<[π:=e_mid]>T_s) !! π = Some e_mid).
      { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook. }
      replace (<[π:=e_fin]>T_s) with
        (<[π:=e_fin]>(<[π:=e_mid]>T_s)).
      + iApply (IH _ Hlook_mid with "Hnext").
      + by rewrite list_insert_insert_eq.
  Qed.

  (** Target-only state-preserving internal steps require no extra ghost
      update: the core state interpretation contains states and the source
      pool, but not the current target expression. *)
  Lemma guarded_history_target_pure_step P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_t e_t' : expr Λ) :
    T_t !! π = Some e_t →
    prim_step P_t e_t σ_t e_t' σ_t [] None →
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      (<[π := e_t']> T_t) σ_t T_s σ_s.
  Proof using All.
    iIntros (Hlook Hprim) "Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iExists (It ++ [π]), Is, tt, ts.
    iSplit.
    { iPureIntro.
      replace tt with (tt ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_t |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_t, e_t', [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first done.
    iSplit; first done.
    iExact "Hstate".
  Qed.

  (** General state-changing *internal* steps: heap ownership requires
      a basic update, not an ordinary separating implication.  The local
      resource premise is the instruction-specific state-simulation rule;
      its basic update is propagated to the history invariant. *)
  Lemma guarded_history_matched_internal_step P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_t e_t' e_s e_s' : expr Λ)
      (σ_t' σ_s' : state Λ) :
    T_t !! π = Some e_t →
    T_s !! π = Some e_s →
    prim_step P_t e_t σ_t e_t' σ_t' [] None →
    prim_step P_s e_s σ_s e_s' σ_s' [] None →
    (SI P_t σ_t P_s σ_s T_s ==∗
     SI P_t σ_t' P_s σ_s' (<[π := e_s']> T_s)) -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s ==∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      (<[π := e_t']> T_t) σ_t'
      (<[π := e_s']> T_s) σ_s'.
  Proof using All.
    iIntros (Hlook_t Hlook_s Hprim_t Hprim_s) "Hframe Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iMod ("Hframe" with "Hstate") as "Hstate".
    iModIntro.
    iExists (It ++ [π]), (Is ++ [π]), tt, ts.
    iSplit.
    { iPureIntro.
      replace tt with (tt ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_t |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_t, e_t', [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit.
    { iPureIntro.
      replace ts with (ts ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_s |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_s, e_s', [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first done.
    iExact "Hstate".
  Qed.

  (** A source-only state-changing silent step is the other internal
      case used by source stuttering.  Here too, the source state frame
      must be explicitly supplied as a genuine basic update. *)
  Lemma guarded_history_source_internal_step P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_s e_s' : expr Λ) (σ_s' : state Λ) :
    T_s !! π = Some e_s →
    prim_step P_s e_s σ_s e_s' σ_s' [] None →
    (SI P_t σ_t P_s σ_s T_s ==∗
     SI P_t σ_t P_s σ_s' (<[π := e_s']> T_s)) -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s ==∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t (<[π := e_s']> T_s) σ_s'.
  Proof using All.
    iIntros (Hlook Hprim) "Hframe Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iMod ("Hframe" with "Hstate") as "Hstate".
    iModIntro.
    iExists It, (Is ++ [π]), tt, ts.
    iSplit; first done.
    iSplit.
    { iPureIntro.
      replace ts with (ts ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_s |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_s, e_s', [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first done.
    iExact "Hstate".
  Qed.

  (** Keep the instruction's updated local resources, rather than
      discarding them when the source heap changes.  [Hupdate] can be
      instantiated with heap_write, alloc_rel_write, etc., and is a
      genuine Iris basic update on the core state interpretation. *)
  Lemma guarded_history_source_internal_step_frame P_t P_s
      T_t0 T_s0 σ_t0 σ_s0 T_t σ_t T_s σ_s
      (π : thread_id) (e_s e_s' : expr Λ) (σ_s' : state Λ)
      (Qbefore Qafter : PROP) :
    T_s !! π = Some e_s →
    prim_step P_s e_s σ_s e_s' σ_s' [] None →
    (Qbefore -∗ SI P_t σ_t P_s σ_s T_s ==∗
       Qafter ∗ SI P_t σ_t P_s σ_s' (<[π := e_s']> T_s)) -∗
    Qbefore -∗
    guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t T_s σ_s ==∗
    Qafter ∗ guarded_history P_t P_s T_t0 T_s0 σ_t0 σ_s0
      T_t σ_t (<[π := e_s']> T_s) σ_s'.
  Proof using All.
    iIntros (Hlook Hprim) "Hupdate Hbefore Hhist".
    rewrite /guarded_history.
    iDestruct "Hhist" as (It Is tt ts)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hstate)".
    iMod ("Hupdate" with "Hbefore Hstate") as "[Hafter Hstate]".
    iModIntro.
    iFrame "Hafter".
    iExists It, (Is ++ [π]), tt, ts.
    iSplit; first done.
    iSplit.
    { iPureIntro.
      replace ts with (ts ++ []) by apply app_nil_r.
      eapply pool_steps_trans; [exact Hprefix_s |].
      eapply pool_steps_step_none.
      - apply pool_step_iff.
        exists e_s, e_s', [].
        split; first done.
        split; first done. by rewrite app_nil_r.
      - constructor. }
    iSplit; first done.
    iExact "Hstate".
  Qed.
End guarded_exec.
