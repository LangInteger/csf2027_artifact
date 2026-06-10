From iris Require Import bi.bi.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import slsls lifting gen_log_rel.
From simuliris.simulang Require Import lang notation tactics
  proofmode log_rel_structural wf behavior_extn hoare.
From simuliris.simulang.simple_inv Require Export inv.
From simuliris.simulang.simple_inv.examples Require Import derived.
From iris.prelude Require Import options.

Section while_composition.
  Context `{!simpleGS Σ}.

  Implicit Types
    (I Q : iProp Σ)
    (π : thread_id).

  Local Lemma log_rel_closed_sim e_t e_s π :
    free_vars e_t = ∅ →
    free_vars e_s = ∅ →
    log_rel e_t e_s -∗
    e_t ⪯{π} e_s {{ val_rel }}.
  Proof.
    iIntros (Hfvt Hfvs) "#Hlr".
    rewrite /log_rel /gen_log_rel.
    assert (Hclosed : free_vars e_t ∪ free_vars e_s = ∅) by (rewrite Hfvt Hfvs; set_solver).
    iSpecialize ("Hlr" $! π ∅).
    rewrite Hclosed.
    change (fst <$> (∅ : gmap string (val * val))) with (∅ : gmap string val).
    change (snd <$> (∅ : gmap string (val * val))) with (∅ : gmap string val).
    rewrite !language.subst_map_empty.
    iApply (sim_wand with "[Hlr] []").
    { iApply "Hlr"; [iApply subst_map_rel_empty | done]. }
    iIntros (v_t v_s) "[_ $]".
  Qed.

  (** The [log_rel] version for closed expressions.
      Each piece is independently verified via [log_rel]; the loop invariant
      is [True] since [state_interp] (heap equivalence) is maintained
      implicitly by the simulation framework at every synchronization point. *)
  Lemma log_rel_seq_while_seq
      (pre_t pre_s c_t c_s b_t b_s post_t post_s : expr)
      (π : thread_id) :
    free_vars pre_t = ∅ → free_vars pre_s = ∅ →
    free_vars c_t = ∅ → free_vars c_s = ∅ →
    free_vars b_t = ∅ → free_vars b_s = ∅ →
    free_vars post_t = ∅ → free_vars post_s = ∅ →
    (⊢ log_rel pre_t pre_s) →
    (⊢ log_rel c_t c_s) →
    (⊢ log_rel b_t b_s) →
    (⊢ log_rel post_t post_s) →
    ⊢ (pre_t ;; (while: c_t do b_t od) ;; post_t)%E
      ⪯{π}
        (pre_s ;; (while: c_s do b_s od) ;; post_s)%E
      {{ val_rel }}.
  Proof.
    intros Hfv_pre_t Hfv_pre_s Hfv_c_t Hfv_c_s
           Hfv_b_t Hfv_b_s Hfv_post_t Hfv_post_s
           Hpre Hguard Hbody Hpost.
    iPoseProof Hpre as "#Hpre_lr".
    iPoseProof Hpost as "#Hpost_lr".
    (* Build Coq-level Hoare hypotheses for the while rule *)
    assert (Hguard_h : ⊢ {{{ True%I }}} c_t ⪯[π] c_s
              {{{ lift_post (λ v_t v_s, val_rel v_t v_s ∗
                    ((⌜v_s = #true⌝ ∗ True) ∨ (⌜v_s ≠ #true⌝ ∗ True)))%I }}}).
    { iIntros "!> _".
      iPoseProof Hguard as "#Hlr".
      iPoseProof (log_rel_closed_sim c_t c_s π Hfv_c_t Hfv_c_s with "Hlr") as "Hsim".
      iApply (sim_expr_mono with "[] Hsim").
      iIntros (e_t' e_s') "H". rewrite /lift_post.
      iDestruct "H" as (vt vs) "(% & % & #Hv)".
      iExists vt, vs. do 2 (iSplit; [done|]).
      iFrame "Hv".
      destruct (decide (vs = #true)) as [->|Hne].
      - iLeft. eauto.
      - iRight. eauto. }
    assert (Hbody_h : ⊢ {{{ True%I }}} b_t ⪯[π] b_s
              {{{ lift_post (λ _ _, True%I) }}}).
    { iIntros "!> _".
      iPoseProof Hbody as "#Hlr".
      iPoseProof (log_rel_closed_sim b_t b_s π Hfv_b_t Hfv_b_s with "Hlr") as "Hsim".
      iApply (sim_expr_mono with "[] Hsim").
      iIntros (e_t' e_s') "H". rewrite /lift_post.
      iDestruct "H" as (vt vs) "(% & % & _)".
      iExists vt, vs. do 2 (iSplit; [done|]). done. }
    (* Step 1: pre-loop *)
    sim_bind pre_t pre_s.
    iApply (sim_wand with "[] []").
    { iApply (log_rel_closed_sim with "Hpre_lr"); done. }
    iIntros (v_t v_s) "_".
    sim_pures.
    (* Step 2: while loop — use sim_while_simple with I = True *)
    sim_bind (while: c_t do b_t od)%E (while: c_s do b_s od)%E.
    iApply (sim_wand with "[] []").
    { iPoseProof (sim_while_simple True%I c_t c_s b_t b_s π True%I
                    (lift_post (λ _ _, True%I)) Hguard_h Hbody_h) as "Hw".
      by iApply "Hw". }
    iIntros (v_t' v_s') "_".
    sim_pures.
    (* Step 3: post-loop *)
    iApply (log_rel_closed_sim with "Hpost_lr"); done.
  Qed.

End while_composition.

Section extcall_log_rel.
  Context `{!simpleGS Σ}.

  (** If each piece (pre-call, call, post-call) is independently proved
      via [log_rel] for closed expressions, then the composed program
      simulates. Same reasoning as [log_rel_seq_while_seq]: the loop
      invariant is [True] because [state_interp] maintains heap equivalence
      implicitly at every synchronization point. *)
  Lemma log_rel_seq_extcall_seq
      (pre_t pre_s call_t call_s post_t post_s : expr)
      (π : thread_id) :
    free_vars pre_t = ∅ → free_vars pre_s = ∅ →
    free_vars call_t = ∅ → free_vars call_s = ∅ →
    free_vars post_t = ∅ → free_vars post_s = ∅ →
    (⊢ log_rel pre_t pre_s) →
    (⊢ log_rel call_t call_s) →
    (⊢ log_rel post_t post_s) →
    ⊢ (pre_t ;; call_t ;; post_t)%E
      ⪯{π}
        (pre_s ;; call_s ;; post_s)%E
      {{ val_rel }}.
  Proof.
    intros Hfv_pre_t Hfv_pre_s Hfv_call_t Hfv_call_s
           Hfv_post_t Hfv_post_s
           Hpre Hcall Hpost.
    iPoseProof Hpre as "#Hpre_lr".
    iPoseProof Hcall as "#Hcall_lr".
    iPoseProof Hpost as "#Hpost_lr".
    (* Step 1: pre-call *)
    sim_bind pre_t pre_s.
    iApply (sim_wand with "[] []").
    { iApply (log_rel_closed_sim with "Hpre_lr"); done. }
    iIntros (v_t v_s) "_".
    sim_pures.
    (* Step 2: external call *)
    sim_bind call_t call_s.
    iApply (sim_wand with "[] []").
    { iApply (log_rel_closed_sim with "Hcall_lr"); done. }
    iIntros (v_t' v_s') "_".
    sim_pures.
    (* Step 3: post-call *)
    iApply (log_rel_closed_sim with "Hpost_lr"); done.
  Qed.

End extcall_log_rel.
