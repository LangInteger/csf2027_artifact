From stdpp Require Import gmap.
From iris.bi Require Import bi fixpoint_mono.
From iris.algebra Require Import gset gmap list.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language fairness.
From simuliris.simulation Require Export slsls closed_sim.
From simuliris.logic Require Import satisfiable.
From iris.prelude Require Import options.
Import bi.

Section fix_lang.
Context {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP, !BiPureForall PROP, !BiPersistentlyForall PROP}.
Context {Λ : language}.
Context {s : simulirisGS PROP Λ}.

Set Default Proof Using "Type*".

Implicit Types
  (e_s e_t e: expr Λ)
  (p_s p_t p: prog Λ)
  (P: list (expr Λ * expr Λ))
  (O: gset nat)
  (I J: list nat)
  (D: gmap nat nat)
  (i j k: nat)
  (σ_s σ_t σ : state Λ).

(* Language Setup *)
Notation "P '.(tgt)'" := (P.*1) (at level 5).
Notation "P '.(src)'" := (P.*2) (at level 5).


Definition all_values O P :=
  (∀ i , i ∈ O → ∃ v_t v_s, P !! i = Some (of_val v_t, of_val v_s)).

Definition must_step_inner (post: list (expr Λ * expr Λ) → PROP) (must_step: list (expr Λ * expr Λ) → gset nat → gmap nat nat → PROP) (P: list (expr Λ * expr Λ)) (O: gset nat) (D: gmap nat nat) : PROP :=
  (∀ p_t σ_t p_s σ_s, state_interp p_t σ_t p_s σ_s P.(src) ∗ ⌜pool_safe p_s P.(src) σ_s⌝ ∗ ⌜delays_for P.(tgt) D⌝ ==∗
    (* the base case where every term in O must be a value *)
    (⌜all_values O P⌝ ∗ state_interp p_t σ_t p_s σ_s P.(src) ∗ post P) ∨
    (* the target can be stuttered for any finite number of steps *)
    (∃ P' σ_s' I, 
      ⌜pool_steps p_s P.(src) σ_s I P'.(src) σ_s' []⌝ ∗ 
      ⌜P'.(tgt) = P.(tgt)⌝ ∗ 
      state_interp p_t σ_t p_s σ_s' P'.(src) ∗ 
      must_step P' (O ∖ list_to_set I) D) ∨
    (* the target can step, and every fair step can be replayed (or stuttered) in the source *)
    (
      ∀ T_t' D' i σ_t' eo, ⌜fair_pool_step p_t P.(tgt) D σ_t i T_t' D' σ_t' eo⌝ ==∗
      ∃ P' σ_s' I,
        ⌜P'.(tgt) = T_t'⌝ ∗
        ⌜pool_steps p_s P.(src) σ_s I P'.(src) σ_s' (match eo with | Some ev => [ev] | None => [] end)⌝ ∗
        state_interp p_t σ_t' p_s σ_s' P'.(src) ∗
        must_step P' (O ∖ list_to_set I) D'
    ))%I.

Definition must_step (post: list (expr Λ * expr Λ) → PROP) :=
  curry3 (bi_least_fixpoint (λ (must_step: prodO (prodO (listO (prodO exprO exprO)) (gsetO natO)) (gmapO natO natO) → PROP), uncurry3 (must_step_inner post (curry3 must_step)))).

Definition sim_pool_inner (sim_pool: list (expr Λ * expr Λ) → PROP) (P: list (expr Λ * expr Λ)) :=
  (∀ D, must_step sim_pool P (threads P.(tgt)) D)%I.

Definition sim_pool :=
  bi_greatest_fixpoint (sim_pool_inner: (listO (prodO exprO exprO) → PROP) → (listO (prodO exprO exprO) → PROP)).


Lemma must_step_inner_mono (sim_pool sim_pool': list (expr Λ * expr Λ) → PROP) (rec rec': list (expr Λ * expr Λ) → gset nat → gmap nat nat → PROP) P O D:
  (∀ P, sim_pool P -∗ sim_pool' P) -∗
  (∀ P O D, rec P O D -∗ (∀ P, sim_pool P -∗ sim_pool' P) -∗ rec' P O D) -∗
  must_step_inner sim_pool rec P O D -∗
  must_step_inner sim_pool' rec' P O D.
Proof.
  iIntros "Hpool Hrec"; rewrite /must_step_inner.
  iIntros "Hinner". iIntros (p_t σ_t p_s σ_s) "H".
  iMod ("Hinner" with "H") as "[Val|[Stutter|Step]]".
  - iModIntro. iLeft. iDestruct "Val" as "($ & $ & Hsim)". by iApply "Hpool".
  - iRight. iLeft. iDestruct "Stutter" as (P' σ I Hsteps Heq) "(HP' & Hr)".
    iModIntro. iExists P', σ, I. do 2 (iSplit; first done).
    iFrame. by iApply ("Hrec" with "Hr").
  - iRight. iRight. iModIntro. iIntros (T_t' D' i σ_t' eo Hstep).
    iMod ("Step" with "[//]") as (P' σ_s' I) "(Heq & Hstep & SI & Hr)".
    iModIntro. iExists P', σ_s', I. iFrame. by iApply ("Hrec" with "Hr").
Qed.



(* free NonExpansive instances *)
Local Instance free_discrete_prod_ne (Φ: prodO (prodO (listO (prodO (@exprO _ Λ) (@exprO _ Λ))) (gsetO natO)) (gmapO natO natO) → PROP):
  NonExpansive Φ.
Proof.
  by intros n [[? ?] ?] [[? ?] ?] ->%discrete_iff%leibniz_equiv; last apply _.
Qed.

Local Instance free_discrete_expr_ne (Φ: listO (prodO (@exprO _ Λ) (@exprO _ Λ)) → PROP):
  NonExpansive Φ.
Proof.
  by intros n ? ? ->%discrete_iff%leibniz_equiv; last apply _.
Qed.


Local Instance must_step_body_mono post: BiMonoPred ((λ (must_step: prodO (prodO (listO (prodO exprO exprO)) (gsetO natO)) (gmapO natO natO) → PROP), uncurry3 (must_step_inner post (curry3 must_step)))).
Proof.
  split.
  - intros M1 M2 Hne1 Hne2. iIntros "#H" ([[P O] D]). simpl.
    iApply must_step_inner_mono; first by iIntros (?) "$".
    iIntros (???) "H' _"; rewrite /curry3. by iApply "H".
  - intros Φ Hne. apply _.
Qed.

Lemma must_step_mono (sim_pool sim_pool': list (expr Λ * expr Λ) → PROP) P O D:
  (∀ P, sim_pool P -∗ sim_pool' P) -∗
  must_step sim_pool P O D -∗ must_step sim_pool' P O D.
Proof.
  rewrite /must_step {1 3}/curry3.
  iIntros "Hmon Hmust". iRevert "Hmon".
  iApply (least_fixpoint_ind _ (λ x, (∀ P, sim_pool P -∗ sim_pool' P) -∗ bi_least_fixpoint
    (λ must_step0 : prodO (prodO (listO (prodO exprO exprO)) (gsetO natO))
                      (gmapO natO natO) → PROP,
      uncurry3 (must_step_inner sim_pool' (curry3 must_step0)))
    x)%I with "[] Hmust").
  iModIntro. clear P O D. iIntros ([[P O] D]) "Hinner Hmon".
  rewrite least_fixpoint_unfold {1 3}/uncurry3.
  iApply (must_step_inner_mono with "Hmon [] Hinner").
  clear P O D. iIntros (P O D) "Hpost Hmon"; rewrite /curry3.
  by iApply "Hpost".
Qed.

Instance sim_pool_body_mono: BiMonoPred (sim_pool_inner: (listO (prodO exprO exprO) → PROP) → (listO (prodO exprO exprO) → PROP)).
Proof.
  split.
  - intros M1 M2 Hne1 Hne2. iIntros "#H" (L).
    rewrite /sim_pool_inner. iIntros "Hi" (D).
    iApply (must_step_mono with "H Hi").
  - intros ??. apply _.
Qed.

Lemma must_step_ind F sim_pool P O D:
  □ (∀ P O D, must_step_inner sim_pool F P O D -∗ F P O D) -∗
  must_step sim_pool P O D -∗ F P O D.
Proof.
  iIntros "#IH HM". iApply (least_fixpoint_iter _ (uncurry3 F: prodO (prodO (listO (prodO exprO exprO)) (gsetO natO)) (gmapO natO natO) → PROP) with "[] HM").
  iModIntro. clear P O D. iIntros ([[P O] D]). simpl.
  iIntros "H". iApply "IH".
  rewrite curry3_uncurry3. done.
Qed.

Lemma must_step_unfold R P O D:
  must_step R P O D ≡ must_step_inner R (must_step R) P O D.
Proof.
  rewrite {1}/must_step {1}/curry3.
  rewrite least_fixpoint_unfold {1}/uncurry3 //.
Qed.


Lemma sim_pool_coind F P:
  □ (∀ P D, F P -∗ must_step F P (threads P.(tgt)) D) -∗
  F P -∗ sim_pool P.
Proof.
  iIntros "#IH HF". rewrite /sim_pool.
  iApply (greatest_fixpoint_coiter _ (F: listO (prodO (@exprO _ Λ) (@exprO _ Λ)) → PROP) with "[] HF").
  iModIntro. iIntros (L) "HF". rewrite /sim_pool_inner.
  iIntros (D). by iApply "IH".
Qed.

Lemma sim_pool_unfold P:
  sim_pool P ≡ (∀ D, must_step sim_pool P (threads P.(tgt)) D)%I.
Proof.
  rewrite {1}/sim_pool greatest_fixpoint_unfold //.
Qed.

(* proof structure:
  co-induction on the outer fixpoint
    we need to show that csim_expr_all is a post-fixpoint.
    induction on the set of threads
    + base case trivial
    + step case: let i be the new thread and IH the inductive hypothesis.
      induction on the least fixpoint of i
      * value case:
          - target is a value, source steps to a value.
            we can remove i and we are done with IH
      * step case:
          (we can step ∧ (we stuttered or we took a proper step))
          induction on the delay unil thread i is stepped again
          let j be the next thread that steps
          -- if j = i and we stuttered the source, then the claim follows from the lfp
          -- if j = i and we did not stutter, we can remove i and the claim follows
          -- if j ≠ i, then any step will decrease the delay of i.
             The claim follows with the IH for d.
*)


(* The open analogue retains the original [sim_expr] nested
   least/greatest fixpoints.  It is the per-thread resource consumed by
   the new stuttering induction; unlike [csim_expr_all] it does not
   presuppose conversion to the legacy closed simulation. *)
Definition open_sim_expr_all π (P: list (expr Λ * expr Λ)) :=
  ([∗ list] i↦(p:_*_) ∈ P,
    sim_expr (lift_post (ext_rel (π + i))) (π + i)
      (fst p) (snd p))%I.

Definition csim_expr_all π (P: list (expr Λ * expr Λ)) :=
  ([∗ list] i↦(p:_*_) ∈ P, csim_expr (lift_post (ext_rel (π + i))) (π + i) (fst p) (snd p))%I.
Notation must_step_all π := (must_step (csim_expr_all π)).


Lemma must_step_all_add_values P O O' D π:
  (∀ i, i ∈ O' → i ∈ O ∨ ∃ v_t v_s, P !! i = Some (of_val v_t, of_val v_s)) →
  must_step_all π P O D -∗
  must_step_all π P O' D.
Proof.
  intros Hall. iIntros "Hopen". iRevert (O' Hall).
  iApply (must_step_ind (λ P O D, ∀ O' : gset nat,
    ⌜∀ i, i ∈ O' → i ∈ O ∨ (∃ v_t v_s, P !! i = Some (of_val v_t, of_val v_s))⌝
    -∗ must_step_all π P O' D)%I with "[] Hopen").
  iModIntro. clear P O D. iIntros (P O D) "Hinner".
  iIntros (O' Hel). rewrite must_step_unfold.
  iIntros (p_t σ_t p_s σ_s) "H".
  iMod ("Hinner" with "H") as "[Base|[Stutter|Step]]"; iModIntro.
  - iLeft. iDestruct "Base" as "(%Base & $)". iPureIntro.
    intros i Hi. destruct (Hel _ Hi) as [?|(? & ? & Hlook)]; eauto.
  - iRight. iLeft. iDestruct "Stutter" as (P' σ_s' I) "(%Hsteps & %Htgt & Hstate & IH)".
    iExists P', σ_s', I. iFrame. do 2 (iSplitR "IH"; first done).
    iApply "IH". iPureIntro. intros i [Hi Hni]%elem_of_difference.
    destruct (Hel _ Hi) as [|Hvals]; first set_solver.
    right. destruct Hvals as (v_t & v_s & Hlook).
    exists v_t, v_s.
    eapply (pool_steps_value_preservation _ _ _ _ i) in Hsteps; last first.
    { rewrite list_lookup_fmap Hlook //=. }
    assert (P'.(tgt) !! i = Some (of_val v_t)) as Htgt_look.
    { rewrite Htgt list_lookup_fmap Hlook //. }
    revert Hsteps Htgt_look.
    rewrite !list_lookup_fmap.
    destruct (P' !! i) as [[]|]; simpl; naive_solver.
  - iRight. iRight. iIntros (T_t' D' i σ_t' eo Hfair).
    iMod ("Step" with "[//]") as (P' σ_s' I Heq Hsteps) "(SI & IH)".
    iExists P', σ_s', I. iFrame. iModIntro. do 2 (iSplit; first done).
    iApply "IH". iPureIntro. intros j Hj. eapply elem_of_difference in Hj as [Hj HI].
    destruct (Hel _ Hj) as [?|Hvals].
    { left; eapply elem_of_difference; eauto. }
    right. destruct Hvals as (v_t & v_s & Hlook).
    exists v_t, v_s.
    eapply (pool_steps_value_preservation _ _ _ _ j) in Hsteps; last first.
    { rewrite list_lookup_fmap Hlook //=. }
    rewrite -Heq in Hfair. eapply fair_pool_step_iff in Hfair as (Hstep & ?).
    eapply (pool_step_value_preservation _ _ _ _ j) in Hstep; last first.
    { rewrite list_lookup_fmap Hlook //=. }
    revert Hsteps Hstep. rewrite !list_lookup_fmap.
    destruct (P' !! j) as [[??]|]; simpl; naive_solver.
Qed.

Lemma must_step_all_weaken P O O' D π:
  O' ⊆ O →
  must_step_all π P O D -∗
  must_step_all π P O' D.
Proof.
  iIntros (Hsub) "Hall". iApply must_step_all_add_values; last done.
  naive_solver.
Qed.


Lemma must_step_all_delays_for P O D π:
  (⌜delays_for P.(tgt) D⌝ -∗ must_step_all π P O D) -∗ must_step_all π P O D.
Proof.
  rewrite must_step_unfold /must_step_inner.
  iIntros "Hsim". iIntros (p_t σ_t p_s σ_s) "(SI & Hsafe & %Hdel)".
  iApply ("Hsim" with "[//] [$SI $Hsafe //]").
Qed.

Definition open_sim_expr_all_wo π P O :=
  ([∗ list] k ↦ (p:_*_) ∈ P, if (decide (k ∈ O)) then emp else sim_expr (lift_post (ext_rel (π + k))) (π + k) (fst p) (snd p))%I.

Lemma open_sim_expr_all_to_wo P π:
  open_sim_expr_all π P ≡ open_sim_expr_all_wo π P ∅.
Proof.
  rewrite /open_sim_expr_all /open_sim_expr_all_wo. f_equiv.
  intros k [e_t e_s]. case_decide; set_solver.
Qed.

Lemma open_sim_expr_all_wo_split P O i e_t e_s π:
  P !! i = Some (e_t, e_s) →
  i ∉ O →
  open_sim_expr_all_wo π P O ≡ (sim_expr (lift_post (ext_rel (π + i))) (π + i) e_t e_s ∗ open_sim_expr_all_wo π P (O ∪ {[i]}))%I.
Proof.
  intros Hlook Hel. rewrite /open_sim_expr_all_wo.
  rewrite (big_sepL_delete _ _ i); last done.
  f_equiv; first by destruct (decide (i ∈ O)); set_solver.
  f_equiv. intros k [e_t' e_s']; simpl.
  destruct (decide (k = i)), (decide (k ∈ O)), (decide (k ∈ O ∪ {[i]}));
    eauto; set_solver.
Qed.

Lemma open_sim_expr_all_wo_insert i O P e_t e_s π:
  i ∈ O →
  open_sim_expr_all_wo π P O ≡ open_sim_expr_all_wo π (<[i := (e_t, e_s)]> P) O.
Proof.
  intros Hel. destruct (P !! i) as [[e_t' e_s']|] eqn: Hlook; last first.
  { rewrite list_insert_ge //; by eapply lookup_ge_None_1. }
  eapply bi.equiv_entails; split.
  - rewrite /open_sim_expr_all_wo. iIntros "H".
    rewrite big_sepL_insert_acc //.
    destruct (decide (i ∈ O)); last naive_solver.
    iDestruct "H" as "[_ H]". by iApply "H".
  - rewrite /open_sim_expr_all_wo. iIntros "H".
    rewrite big_sepL_insert_acc; last eapply list_lookup_insert_eq, lookup_lt_Some, Hlook.
    destruct (decide (i ∈ O)); last naive_solver.
    iDestruct "H" as "[_ H]". iSpecialize ("H" $! (e_t', e_s')).
    rewrite list_insert_insert_eq list_insert_id //. by iApply "H".
Qed.

Lemma open_sim_expr_all_wo_app O P1 P2:
  (∀ i, i ∈ O → i < length P1) →
  (open_sim_expr_all_wo 0 P1 O ∗ open_sim_expr_all (length P1) P2)%I ≡ open_sim_expr_all_wo 0 (P1 ++ P2)%I O.
Proof.
  intros Hlt; rewrite /open_sim_expr_all_wo /open_sim_expr_all.
  rewrite big_sepL_app. f_equiv. f_equiv.
  intros k [e_t e_s]; simpl.
  case_decide as Hel; last done.
  eapply Hlt in Hel.
  change (length P1 + k) with (length (P1: list (expr Λ * expr Λ)) + k) in Hel.
  lia.
Qed.

Lemma open_sim_expr_all_app P1 P2:
  open_sim_expr_all 0 (P1 ++ P2) ≡ (open_sim_expr_all 0 P1 ∗ open_sim_expr_all (length P1) P2)%I.
Proof.
  rewrite open_sim_expr_all_to_wo -open_sim_expr_all_wo_app; [ | set_solver].
  rewrite !open_sim_expr_all_to_wo //.
Qed.

Definition csim_expr_all_wo π P O :=
  ([∗ list] k ↦ (p:_*_) ∈ P, if (decide (k ∈ O)) then emp else csim_expr (lift_post (ext_rel (π + k))) (π + k) (fst p) (snd p))%I.

Lemma csim_expr_all_to_wo P π:
  csim_expr_all π P ≡ csim_expr_all_wo π P ∅.
Proof.
  rewrite /csim_expr_all /csim_expr_all_wo. f_equiv.
  intros k [e_t e_s]. case_decide; set_solver.
Qed.

Lemma csim_expr_all_wo_split P O i e_t e_s π:
  P !! i = Some (e_t, e_s) →
  i ∉ O →
  csim_expr_all_wo π P O ≡ (csim_expr (lift_post (ext_rel (π + i))) (π + i) e_t e_s ∗ csim_expr_all_wo π P (O ∪ {[i]}))%I.
Proof.
  intros Hlook Hel. rewrite /csim_expr_all_wo.
  rewrite (big_sepL_delete _ _ i); last done.
  f_equiv; first by destruct (decide (i ∈ O)); set_solver.
  f_equiv. intros k [e_t' e_s']; simpl.
  destruct (decide (k = i)), (decide (k ∈ O)), (decide (k ∈ O ∪ {[i]}));
    eauto; set_solver.
Qed.

Lemma csim_expr_all_wo_insert i O P e_t e_s π:
  i ∈ O →
  csim_expr_all_wo π P O ≡ csim_expr_all_wo π (<[i := (e_t, e_s)]> P) O.
Proof.
  intros Hel. destruct (P !! i) as [[e_t' e_s']|] eqn: Hlook; last first.
  { rewrite list_insert_ge //; by eapply lookup_ge_None_1. }
  eapply bi.equiv_entails; split.
  - rewrite /csim_expr_all_wo. iIntros "H".
    rewrite big_sepL_insert_acc //.
    destruct (decide (i ∈ O)); last naive_solver.
    iDestruct "H" as "[_ H]". by iApply "H".
  - rewrite /csim_expr_all_wo. iIntros "H".
    rewrite big_sepL_insert_acc; last eapply list_lookup_insert_eq, lookup_lt_Some, Hlook.
    destruct (decide (i ∈ O)); last naive_solver.
    iDestruct "H" as "[_ H]". iSpecialize ("H" $! (e_t', e_s')).
    rewrite list_insert_insert_eq list_insert_id //. by iApply "H".
Qed.

Lemma csim_expr_all_wo_app O P1 P2:
  (∀ i, i ∈ O → i < length P1) →
  (csim_expr_all_wo 0 P1 O ∗ csim_expr_all (length P1) P2)%I ≡ csim_expr_all_wo 0 (P1 ++ P2)%I O.
Proof.
  intros Hlt; rewrite /csim_expr_all_wo /csim_expr_all.
  rewrite big_sepL_app. f_equiv. f_equiv.
  intros k [e_t e_s]; simpl.
  case_decide as Hel; last done.
  eapply Hlt in Hel.
  change (length P1 + k) with (length (P1: list (expr Λ * expr Λ)) + k) in Hel.
  lia.
Qed.

Lemma csim_expr_all_app P1 P2:
  csim_expr_all 0 (P1 ++ P2) ≡ (csim_expr_all 0 P1 ∗ csim_expr_all (length P1) P2)%I.
Proof.
  rewrite csim_expr_all_to_wo -csim_expr_all_wo_app; [ | set_solver].
  rewrite !csim_expr_all_to_wo //.
Qed.


(** This is the inductive obligation for the distinguished thread in
    an OPEN [must_step] proof.  The surrounding threads remain related
    by [open_sim_expr_all_wo], while the induction hypothesis applies
    to the target-only stuttering continuation. *)
Definition open_core_progress (i : nat) (O : gset nat)
    : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP :=
  λ Φ π e_t e_s, (∀ P D,
    ⌜P !! i = Some (e_t,e_s)⌝ -∗
    ⌜i = π⌝ -∗
    ⌜O ⊆ threads P.(tgt)⌝ -∗
    open_sim_expr_all_wo 0 P {[i]} -∗
    (∀ u_t u_s, Φ u_t u_s -∗
      lift_post (ext_rel i) u_t u_s) -∗
    must_step (open_sim_expr_all 0) P O D)%I.

(** The remaining local body cases for open fair progress.  Unlike
    [legacyExternalEqGS], this is not an equality/reflexivity axiom:
    proving it requires concrete known-call lookup, guarded external
    execution and the normal source-step/value cases. *)
Definition open_core_cases (i : nat) (O : gset nat) : PROP :=
  (□ ∀ Φ π e_t e_s,
    sim_expr_inner sim_expr
      (λ Ψ π' u_t u_s,
        open_core_progress i O Ψ π' u_t u_s ∧
        sim_expr Ψ π' u_t u_s)
      Φ π e_t e_s -∗
    open_core_progress i O Φ π e_t e_s)%I.

(** The open analogue of the first, fixed-point-specific half of
    [csim_expr_must_step_all_core_ind].  The hypothesis now contains
    precisely the remaining operational cases of the [must_step]
    proof (value, internal synchronization and calls); it does NOT
    assume a numerical stuttering rank.  All recursion for target-only
    steps is discharged by the nested least fixpoint of [sim_expr]. *)
Lemma open_sim_expr_must_step_all_core_ind P O D i :
  i ∈ O →
  O ⊆ threads P.(tgt) →
  open_core_cases i O -∗
  open_sim_expr_all 0 P -∗
  must_step (open_sim_expr_all 0) P O D.
Proof.
  iIntros (Hel Hsub) "#Hcases Hall".
  pose proof (Hsub _ Hel) as Hthread.
  apply threads_spec in Hthread as (e & Hlook).
  apply list_lookup_fmap_Some_1 in Hlook as
    ([e_t e_s] & -> & Hlook).
  rewrite open_sim_expr_all_to_wo
    (open_sim_expr_all_wo_split _ _ i) //.
  replace (∅ ∪ {[i]} : gset nat) with ({[i]} : gset nat)
    by set_solver.
  iDestruct "Hall" as "[Hsim Hall]".
  assert (NonExpansive (open_core_progress i O)) as Hne.
  { solve_proper. }
  iPoseProof (sim_expr_strong_stutter_ind
    (open_core_progress i O) Hne with "Hcases Hsim") as "Hcore".
  iApply ("Hcore" $! P D with "[//] [//] [//] Hall").
  iIntros (u_t u_s) "Hpost". iExact "Hpost".
Qed.

(** One set of persistent operational-case proofs suffices to connect
    the original OPEN expression relations to the existing
    [sim_pool]/[must_step] coinductive fairness architecture.
    The least-fixpoint stuttering recursion is handled by
    [open_sim_expr_must_step_all_core_ind], not by an assumed nat rank. *)
Definition open_progress_cases : PROP :=
  (□ ∀ (i : nat) (O : gset nat),
    ⌜i ∈ O⌝ -∗ open_core_cases i O)%I.

Lemma open_sim_expr_all_to_sim_pool_from_cases P :
  open_progress_cases -∗
  open_sim_expr_all 0 P -∗ sim_pool P.
Proof.
  iIntros "#Hcases Hall".
  iApply (sim_pool_coind with "[] Hall").
  iModIntro. iIntros (P' D) "Hall".
  destruct (decide (threads P'.(tgt) ≡ ∅))
    as [Hempty | [i Hi]%set_choose].
  - rewrite must_step_unfold /must_step_inner.
    iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
    iModIntro. iLeft. iFrame.
    iPureIntro. intros j Hj. set_solver.
  - iPoseProof ("Hcases" $! i (threads P'.(tgt))
      with "[//]") as "Hcase".
    iApply (open_sim_expr_must_step_all_core_ind
      P' (threads P'.(tgt)) D i with "Hcase Hall");
      eauto.
Qed.

(** Once no target thread remains outstanding, [must_step] closes
    immediately with its postcondition.  This is the exact terminal
    branch reached after a nonempty source schedule in the singleton
    fairness argument; it does not require a further reduction or a
    stuttering rank. *)
Lemma must_step_empty R P D :
  R P -∗ must_step R P (∅ : gset nat) D.
Proof.
  iIntros "HR".
  rewrite must_step_unfold /must_step_inner.
  iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
  iModIntro. iLeft. iFrame.
  iPureIntro. intros i Hi. set_solver.
Qed.

(** The coinductive OPEN simulation after a real singleton source step
    already discharges the new [must_step] obligation.  The only pure
    hypotheses are the actual source schedule and its nonemptiness. *)
Lemma open_singleton_source_progress_closes_must_step
    p_s e_s σ_s e_s' σ_s' I tr_s e_t' D :
  pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s →
  I ≠ [] →
  sim_expr (lift_post (ext_rel 0)) 0 e_t' e_s' -∗
  must_step (open_sim_expr_all 0) [(e_t', e_s')]
    (({[0]} : gset nat) ∖ list_to_set I) D.
Proof.
  intros Hsrc Hne.
  rewrite (singleton_nonempty_steps_clear_obligation
    p_s e_s σ_s I [e_s'] σ_s' tr_s Hsrc Hne).
  iIntros "Hsim".
  iApply must_step_empty.
  rewrite /open_sim_expr_all big_sepL_singleton //.
Qed.

(** The value branch of the open single-thread progress proof needs no
    extra operational axiom.  If the target already is a value, the
    original open expression simulation silently brings the source to
    a related value.  The resulting paired singleton pool satisfies
    the base case of [must_step] immediately, independent of delays. *)
Lemma open_singleton_value_must_step (v_t : val Λ) e_s D :
  sim_expr (lift_post (ext_rel 0)) 0 (of_val v_t) e_s -∗
  must_step (open_sim_expr_all 0)
    [(of_val v_t, e_s)] ({[0]} : gset nat) D.
Proof.
  iIntros "Hsim".
  rewrite must_step_unfold /must_step_inner.
  iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
  rewrite sim_expr_unfold.
  iMod ("Hsim" $! p_t σ_t p_s σ_s [e_s] empty_ectx
    with "[SI]") as "[Hval | [Hstep | Hcall]]".
  { iFrame. iPureIntro. split; first by rewrite fill_empty.
    exact Hsafe. }
  - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI Hpost]".
    iDestruct "Hpost" as (v_t' v_s Heqt Heqs) "Hrel".
    apply of_val_inj in Heqt as ->.
    pose proof (no_forks_pool_steps [e_s] 0 p_s
      e_s σ_s e_s' σ_s' Hnfs eq_refl)
      as (I & Hsrc & _).
    iModIntro. iRight. iLeft.
    iExists [(of_val v_t',e_s')], σ_s', I.
    iSplit.
    { iPureIntro. exact Hsrc. }
    iSplit; first done.
    iSplitL "SI"; first by rewrite /= fill_empty.
    rewrite must_step_unfold /must_step_inner.
    iIntros (p_t' σ_t' p_s' σ_s'') "(SI & %Hsafe' & %Hdel')".
    iModIntro. iLeft.
    iSplit.
    { iPureIntro. intros i Hi.
      assert (i = 0) as -> by set_solver.
      exists v_t', v_s. rewrite /= Heqs //. }
    iFrame "SI".
    rewrite /open_sim_expr_all big_sepL_singleton.
    iApply sim_expr_base. iExists v_t', v_s.
    iSplit; first done.
    iSplit; first (iPureIntro; exact Heqs).
    iExact "Hrel".
  - iDestruct "Hstep" as "[%Hred _]".
    iExFalso.
    iPureIntro.
    destruct Hred as (e' & σ' & efs & eo & Hprim).
    by eapply val_prim_step.
  - iDestruct "Hcall" as
      (f K_t arg_t K_s arg_s σ_s') "(%Het & _)".
    exfalso.
    pose proof (to_val_fill_of_call K_t f arg_t) as Hnone.
    rewrite <- Het in Hnone.
    rewrite to_of_val in Hnone. discriminate.
Qed.

(** The target-value operational branch needed by the OPEN strong
    stutter induction.  This version consumes [sim_expr_inner] with an
    arbitrary recursive relation and postcondition: its proof never
    recurses, since a target value cannot take a primitive step or
    perform a call.  Thus it discharges an actual operational case,
    not another rank or fairness assumption. *)
Lemma open_singleton_inner_value_must_step
    (G L : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (v_t : val Λ) e_s D :
  sim_expr_inner G L Φ 0 (of_val v_t) e_s -∗
  (∀ u_t u_s, Φ u_t u_s -∗
    lift_post (ext_rel 0) u_t u_s) -∗
  must_step (open_sim_expr_all 0)
    [(of_val v_t, e_s)] ({[0]} : gset nat) D.
Proof.
  iIntros "Hinner Hpost".
  rewrite must_step_unfold /must_step_inner.
  iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
  rewrite /sim_expr_inner.
  iMod ("Hinner" $! p_t σ_t p_s σ_s [e_s] empty_ectx
    with "[SI]") as "[Hval | [Hstep | Hcall]]".
  { iFrame. iPureIntro. split; first by rewrite fill_empty.
    exact Hsafe. }
  - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI HΦ]".
    iDestruct ("Hpost" with "HΦ") as
      (v_t' v_s Heqt Heqs) "Hrel".
    apply of_val_inj in Heqt as ->.
    pose proof (no_forks_pool_steps [e_s] 0 p_s
      e_s σ_s e_s' σ_s' Hnfs eq_refl)
      as (I & Hsrc & _).
    iModIntro. iRight. iLeft.
    iExists [(of_val v_t',e_s')], σ_s', I.
    iSplit; first (iPureIntro; exact Hsrc).
    iSplit; first done.
    iSplitL "SI"; first by rewrite /= fill_empty.
    rewrite must_step_unfold /must_step_inner.
    iIntros (p_t' σ_t' p_s' σ_s'') "(SI & %Hsafe' & %Hdel')".
    iModIntro. iLeft.
    iSplit.
    { iPureIntro. intros i Hi.
      assert (i = 0) as -> by set_solver.
      exists v_t', v_s. rewrite /= Heqs //. }
    iFrame "SI".
    rewrite /open_sim_expr_all big_sepL_singleton.
    iApply sim_expr_base. iExists v_t', v_s.
    iSplit; first done.
    iSplit; first (iPureIntro; exact Heqs).
    iExact "Hrel".
  - iDestruct "Hstep" as "[%Hred _]".
    iExFalso. iPureIntro.
    destruct Hred as (e' & σ' & efs & eo & Hprim).
    by eapply val_prim_step.
  - iDestruct "Hcall" as
      (f K_t arg_t K_s arg_s σ_s') "(%Het & _)".
    exfalso.
    pose proof (to_val_fill_of_call K_t f arg_t) as Hnone.
    rewrite <- Het in Hnone.
    rewrite to_of_val in Hnone. discriminate.
Qed.

(** The normal-instruction case of the OPEN least-fixpoint body,
    specialized to a singleton source pool.  A genuine synchronized
    source step yields an actual nonempty source schedule.  In the
    stuttering branch the continuation stays in the *inductive* [L]
    relation, rather than being silently reset to the coinductive [G].
    This distinction is essential for the future must_step proof. *)
Lemma open_singleton_inner_noncall_step
    (G L : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t :
  prim_step p_t e_t σ_t e_t' σ_t' efs_t None →
  (∀ f K v, e_t ≠ fill K (of_call f v)) →
  pool_safe p_s [e_s] σ_s →
  state_interp p_t σ_t p_s σ_s [e_s] -∗
  (∀ u_t u_s, Φ u_t u_s -∗
    lift_post (ext_rel 0) u_t u_s) -∗
  sim_expr_inner G L Φ 0 e_t e_s ==∗
    (⌜efs_t = []⌝ ∗
      state_interp p_t σ_t' p_s σ_s [e_s] ∗
      L Φ 0 e_t' e_s)
    ∨
    (∃ e_s' e_s'' σ_s' σ_s'' efs_s I,
      ⌜I ≠ []⌝ ∗
      ⌜pool_steps p_s [e_s] σ_s I
        (e_s'' :: efs_s) σ_s'' []⌝ ∗
      state_interp p_t σ_t' p_s σ_s'' (e_s'' :: efs_s) ∗
      G Φ 0 e_t' e_s'' ∗
      [∗ list] π'↦e_tf; e_sf ∈ efs_t; efs_s,
        G (lift_post (ext_rel (1 + π')))
          (1 + π') e_tf e_sf).
Proof.
  intros Hprim Hnoncall Hsafe.
  iIntros "SI Hpost Hinner".
  rewrite /sim_expr_inner.
  iMod ("Hinner" $! p_t σ_t p_s σ_s [e_s] empty_ectx
    with "[SI]") as "[Hval | [Hstep | Hcall]]".
  { iFrame. iPureIntro. split; first by rewrite fill_empty.
    exact Hsafe. }
  - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI HΦ]".
    iDestruct ("Hpost" with "HΦ") as (v_t v_s Heqt Heqs) "Hrel".
    rewrite Heqt in Hprim.
    exfalso. by eapply val_prim_step.
  - iDestruct "Hstep" as "[_ Htake]".
    iMod ("Htake" $! e_t' efs_t σ_t' None with "[//]")
      as "[%Heo [Hstutter | Hsynch]]".
    + iModIntro.
      iDestruct "Hstutter" as "(%Hfork & SI & Hrec)".
      iLeft. iFrame. iPureIntro. exact Hfork.
    + iModIntro. iRight.
      iDestruct "Hsynch" as
        (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim_s)
        "(SI & Hrec & Hforks)".
      pose proof (no_forks_then_prim_step_pool_steps
        [e_s] 0 p_s e_s σ_s e_s' σ_s' e_s'' σ_s''
        efs_s None Hnfs Hprim_s eq_refl) as (I & Hsrc & HI).
      iExists e_s', e_s'', σ_s', σ_s'', efs_s, I.
      iSplit.
      { iPureIntro. intros ->. set_solver. }
      rewrite /= fill_empty. iFrame "SI Hrec Hforks".
      iPureIntro. by rewrite /= in Hsrc.
  - iDestruct "Hcall" as
      (f K_t arg_t K_s arg_s σ_s') "(%Heq & _)".
    exfalso. exact (Hnoncall f K_t arg_t Heq).
Qed.

(** A defined function call supplies real source progress, not just a
    logical stutter.  This is the positive-step half of the known-call
    case of the open fairness proof: the function logical relation
    handles the bodies and the existing continuation is preserved.
    No hypothesis about equality of pointer-valued external arguments
    is needed for a function defined in both programs. *)
Lemma open_singleton_known_call_progress_post
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    p_t p_s σ_t σ_s f (fn_t fn_s : func Λ)
    (v_t v_s : val Λ) (K_t K_s : ectx Λ) :
  p_t !! f = Some fn_t →
  p_s !! f = Some fn_s →
  func_rel fn_t fn_s -∗
  ext_rel 0 v_t v_s -∗
  state_interp p_t σ_t p_s σ_s
    [fill K_s (of_call f v_s)] -∗
  (∀ ret_t ret_s, ext_rel 0 ret_t ret_s -∗
    sim_expr Φ 0
      (fill K_t (of_val ret_t))
      (fill K_s (of_val ret_s))) -∗
  ⌜pool_steps p_s [fill K_s (of_call f v_s)] σ_s [0]
    [fill K_s (apply_func fn_s v_s)] σ_s []⌝ ∗
  state_interp p_t σ_t p_s σ_s
    [fill K_s (apply_func fn_s v_s)] ∗
  sim_expr Φ 0
    (fill K_t (apply_func fn_t v_t))
    (fill K_s (apply_func fn_s v_s)).
Proof.
  intros Ht Hs.
  assert (Hsource_step :
    pool_steps p_s [fill K_s (of_call f v_s)] σ_s [0]
      [fill K_s (apply_func fn_s v_s)] σ_s []).
  { apply (proj1 (pool_steps_single p_s
      [fill K_s (of_call f v_s)] σ_s 0
      [fill K_s (apply_func fn_s v_s)] σ_s None)).
    apply (proj2 (pool_step_singleton p_s
      (fill K_s (of_call f v_s)) σ_s 0 σ_s
      [fill K_s (apply_func fn_s v_s)] None)).
    exists (fill K_s (apply_func fn_s v_s)), [].
    split.
    { apply fill_prim_step, base_prim_step.
      by eapply call_base_step_intro. }
    split; done. }
  iIntros "Hfn Hval Hstate Hcont".
  iDestruct (open_sim_known_call_branch_post Φ
    p_t p_s σ_t σ_s [fill K_s (of_call f v_s)] 0
    (fill K_s (of_call f v_s)) empty_ectx K_t K_s
    f fn_t fn_s v_t v_s σ_s Ht Hs eq_refl
    with "Hfn Hval [Hstate] Hcont") as "[Hstate Hsim]".
  { by rewrite fill_empty. }
  iSplit; first (iPureIntro; exact Hsource_step).
  rewrite /= fill_empty. iFrame.
Qed.

(** The old, fixed-post form is a specialization of the new
    continuation-parametric call rule. *)
Lemma open_singleton_known_call_progress
    p_t p_s σ_t σ_s f (fn_t fn_s : func Λ)
    (v_t v_s : val Λ) (K_t K_s : ectx Λ) :
  p_t !! f = Some fn_t →
  p_s !! f = Some fn_s →
  func_rel fn_t fn_s -∗
  ext_rel 0 v_t v_s -∗
  state_interp p_t σ_t p_s σ_s
    [fill K_s (of_call f v_s)] -∗
  (∀ ret_t ret_s, ext_rel 0 ret_t ret_s -∗
    sim_expr (lift_post (ext_rel 0)) 0
      (fill K_t (of_val ret_t))
      (fill K_s (of_val ret_s))) -∗
  ⌜pool_steps p_s [fill K_s (of_call f v_s)] σ_s [0]
    [fill K_s (apply_func fn_s v_s)] σ_s []⌝ ∗
  state_interp p_t σ_t p_s σ_s
    [fill K_s (apply_func fn_s v_s)] ∗
  sim_expr (lift_post (ext_rel 0)) 0
    (fill K_t (apply_func fn_t v_t))
    (fill K_s (apply_func fn_s v_s)).
Proof.
  intros Ht Hs.
  iIntros "Hfn Hval Hstate Hcont".
  iApply (open_singleton_known_call_progress_post
    (lift_post (ext_rel 0)) p_t p_s σ_t σ_s
    f fn_t fn_s v_t v_s K_t K_s Ht Hs
    with "Hfn Hval Hstate Hcont").
Qed.

(** A known call may be reached only after silent source execution.
    This packages that prefix with the mandatory one-step function
    expansion.  The combined schedule is nonempty and the original
    open simulation continuation is preserved, exactly as required by
    the nonstuttering call branch of the singleton fairness proof. *)
Lemma open_singleton_known_call_after_prefix_post
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    p_t p_s σ_t σ_s σ_s_call e_s f (fn_t fn_s : func Λ)
    (v_t v_s : val Λ) (K_t K_s : ectx Λ) :
  p_t !! f = Some fn_t →
  p_s !! f = Some fn_s →
  steps_no_fork_and_extcall p_s e_s σ_s
    (fill K_s (of_call f v_s)) σ_s_call →
  func_rel fn_t fn_s -∗
  ext_rel 0 v_t v_s -∗
  state_interp p_t σ_t p_s σ_s_call
    [fill K_s (of_call f v_s)] -∗
  (∀ ret_t ret_s, ext_rel 0 ret_t ret_s -∗
    sim_expr Φ 0
      (fill K_t (of_val ret_t))
      (fill K_s (of_val ret_s))) -∗
  ∃ I,
    ⌜I ≠ []⌝ ∗
    ⌜pool_steps p_s [e_s] σ_s I
      [fill K_s (apply_func fn_s v_s)] σ_s_call []⌝ ∗
    state_interp p_t σ_t p_s σ_s_call
      [fill K_s (apply_func fn_s v_s)] ∗
    sim_expr Φ 0
      (fill K_t (apply_func fn_t v_t))
      (fill K_s (apply_func fn_s v_s)).
Proof.
  intros Ht Hs Hprefix.
  destruct (no_forks_pool_steps_single_thread
    p_s e_s σ_s (fill K_s (of_call f v_s)) σ_s_call
    Hprefix) as (Ipre & Hpre).
  iIntros "Hfn Hval Hstate Hcont".
  iDestruct (open_singleton_known_call_progress_post Φ
    p_t p_s σ_t σ_s_call f fn_t fn_s v_t v_s K_t K_s
    Ht Hs with "Hfn Hval Hstate Hcont") as
    "(%Hstep & Hstate & Hsim)".
  iExists (Ipre ++ [0]).
  iSplit.
  { iPureIntro. intros Hnil.
    apply (f_equal (@length nat)) in Hnil.
    rewrite length_app in Hnil. simpl in Hnil. lia. }
  iSplit.
  { iPureIntro.
    replace ([] : @trace (val Λ)) with
      (([] : @trace (val Λ)) ++ ([] : @trace (val Λ)))
      by reflexivity.
    eapply pool_steps_trans; eauto. }
  iFrame.
Qed.

Lemma open_singleton_known_call_after_prefix
    p_t p_s σ_t σ_s σ_s_call e_s f (fn_t fn_s : func Λ)
    (v_t v_s : val Λ) (K_t K_s : ectx Λ) :
  p_t !! f = Some fn_t →
  p_s !! f = Some fn_s →
  steps_no_fork_and_extcall p_s e_s σ_s
    (fill K_s (of_call f v_s)) σ_s_call →
  func_rel fn_t fn_s -∗
  ext_rel 0 v_t v_s -∗
  state_interp p_t σ_t p_s σ_s_call
    [fill K_s (of_call f v_s)] -∗
  (∀ ret_t ret_s, ext_rel 0 ret_t ret_s -∗
    sim_expr (lift_post (ext_rel 0)) 0
      (fill K_t (of_val ret_t))
      (fill K_s (of_val ret_s))) -∗
  ∃ I,
    ⌜I ≠ []⌝ ∗
    ⌜pool_steps p_s [e_s] σ_s I
      [fill K_s (apply_func fn_s v_s)] σ_s_call []⌝ ∗
    state_interp p_t σ_t p_s σ_s_call
      [fill K_s (apply_func fn_s v_s)] ∗
    sim_expr (lift_post (ext_rel 0)) 0
      (fill K_t (apply_func fn_t v_t))
      (fill K_s (apply_func fn_s v_s)).
Proof.
  intros Ht Hs Hprefix.
  iIntros "Hfn Hval Hstate Hcont".
  iApply (open_singleton_known_call_after_prefix_post
    (lift_post (ext_rel 0))
    p_t p_s σ_t σ_s σ_s_call e_s f fn_t fn_s
    v_t v_s K_t K_s Ht Hs Hprefix
    with "Hfn Hval Hstate Hcont").
Qed.

(** Combine the internal-instruction and *defined-call* cases of the
    actual OPEN least-fixpoint body.  A target-only step keeps the
    inductive [L] continuation; a source step, including a defined
    function call reached after silent source execution, yields a
    nonempty schedule and the coinductive [sim_expr] successor.
    This is the form used by a singleton [must_step] induction. *)
Lemma open_singleton_inner_internal_progress
    (L : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t :
  prim_step p_t e_t σ_t e_t' σ_t' efs_t None →
  pool_safe p_s [e_s] σ_s →
  (□ ∀ f fn_t, ⌜p_t !! f = Some fn_t⌝ -∗
     ∃ fn_s, ⌜p_s !! f = Some fn_s⌝ ∗ func_rel fn_t fn_s) -∗
  state_interp p_t σ_t p_s σ_s [e_s] -∗
  (∀ u_t u_s, Φ u_t u_s -∗
    lift_post (ext_rel 0) u_t u_s) -∗
  sim_expr_inner sim_expr L Φ 0 e_t e_s ==∗
    (⌜efs_t = []⌝ ∗
      state_interp p_t σ_t' p_s σ_s [e_s] ∗
      L Φ 0 e_t' e_s)
    ∨
    (∃ e_s'' σ_s'' I efs_s,
      ⌜I ≠ []⌝ ∗
      ⌜pool_steps p_s [e_s] σ_s I
        (e_s'' :: efs_s) σ_s'' []⌝ ∗
      state_interp p_t σ_t' p_s σ_s'' (e_s'' :: efs_s) ∗
      sim_expr Φ 0 e_t' e_s'' ∗
      [∗ list] π'↦e_tf; e_sf ∈ efs_t; efs_s,
        sim_expr (lift_post (ext_rel (1 + π')))
          (1 + π') e_tf e_sf).
Proof.
  intros Hprim Hsafe.
  iIntros "#Hfun SI Hpost Hinner".
  rewrite /sim_expr_inner.
  iMod ("Hinner" $! p_t σ_t p_s σ_s [e_s] empty_ectx
    with "[SI]") as "[Hval | [Hstep | Hcall]]".
  { iFrame. iPureIntro. split; first by rewrite fill_empty.
    exact Hsafe. }
  - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI HΦ]".
    iDestruct ("Hpost" with "HΦ") as (v_t v_s Heqt Heqs) "Hrel".
    rewrite Heqt in Hprim.
    exfalso. by eapply val_prim_step.
  - iDestruct "Hstep" as "[_ Htake]".
    iMod ("Htake" $! e_t' efs_t σ_t' None with "[//]")
      as "[%Heo [Hstutter | Hsynch]]".
    + iModIntro. iLeft.
      iDestruct "Hstutter" as "(%Hfork & SI & Hrec)".
      iFrame. iPureIntro. exact Hfork.
    + iModIntro. iRight.
      iDestruct "Hsynch" as
        (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim_s)
        "(SI & Hrec & Hforks)".
      pose proof (no_forks_then_prim_step_pool_steps
        [e_s] 0 p_s e_s σ_s e_s' σ_s' e_s'' σ_s''
        efs_s None Hnfs Hprim_s eq_refl) as (I & Hsrc & HI).
      iExists e_s'', σ_s'', I, efs_s.
      iSplit.
      { iPureIntro. intros ->. set_solver. }
      rewrite /= fill_empty.
      iSplit; first (iPureIntro; exact Hsrc).
      iFrame "SI Hrec Hforks".
  - iDestruct "Hcall" as
      (f K_t v_t K_s' v_s σ_s_call)
      "(%He_t & %Hnfs & Hval & SI & Hcont)".
    assert (Hcall_step :
      prim_step p_t (fill K_t (of_call f v_t)) σ_t
        e_t' σ_t' efs_t None).
    { by rewrite -He_t. }
    destruct (prim_step_call_inv p_t K_t f v_t
      e_t' σ_t σ_t' efs_t None Hcall_step) as
      [(fn_t & Ht & He' & Hσ' & Hefs & Heo)
      |(Hnone & ret & Hafter & Het & Hst & Hefs' & Hext)].
    2: { discriminate Hext. }
    subst e_t' σ_t' efs_t.
    iDestruct ("Hfun" $! f fn_t with "[%]") as
      (fn_s) "[%Hs Hfn]"; first exact Ht.
    iEval (rewrite /= fill_empty) in "SI".
    iDestruct (open_singleton_known_call_after_prefix_post Φ
      p_t p_s σ_t σ_s σ_s_call e_s f fn_t fn_s
      v_t v_s K_t K_s'
      Ht Hs Hnfs with "Hfn Hval SI Hcont") as
      (I) "(%Hnonempty & %Hsrc & SI & Hsim)".
    iModIntro. iRight.
    iExists (fill K_s' (apply_func fn_s v_s)), σ_s_call, I, [].
    iSplit; first done.
    iSplit; first done.
    iFrame "SI Hsim".
    iApply big_sepL2_nil.
    iEmpIntro.
Qed.

(** The complementary source-progress rule for an *external* call.
    Its only event assumptions are the missing source function and
    [after_external] for the actual return.  REVAL's reachable ABI
    lemma supplies these witnesses without global ext_rel equality.
    A matched external event necessarily schedules thread zero. *)
Lemma open_singleton_external_call_after_prefix
    (G : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    p_t p_s σ_t σ_s σ_s_call e_s e_t' f
    (arg ret : val Λ) (K_s : ectx Λ) :
  p_s !! f = None →
  after_external ret f arg →
  steps_no_fork_and_extcall p_s e_s σ_s
    (fill K_s (of_call f arg)) σ_s_call →
  state_interp p_t σ_t p_s σ_s_call
    [fill K_s (of_call f arg)] -∗
  G Φ 0 e_t' (fill K_s (of_val ret)) -∗
  ∃ I,
    ⌜I ≠ []⌝ ∗
    ⌜pool_steps p_s [e_s] σ_s I
      [fill K_s (of_val ret)] σ_s_call
      [ExtEvent f arg ret]⌝ ∗
    state_interp p_t σ_t p_s σ_s_call
      [fill K_s (of_val ret)] ∗
    G Φ 0 e_t' (fill K_s (of_val ret)).
Proof.
  intros Hnone Hafter Hprefix.
  assert (Hprim : ∀ σ,
    prim_step p_s (fill K_s (of_call f arg)) σ
      (fill K_s (of_val ret)) σ []
      (Some (ExtEvent f arg ret))).
  { intros σ.
    apply fill_prim_step, base_prim_step.
    by apply call_base_step_intro_no_body. }
  destruct (no_forks_then_prim_step_pool_steps
    [e_s] 0 p_s e_s σ_s
    (fill K_s (of_call f arg)) σ_s_call
    (fill K_s (of_val ret)) σ_s_call []
    (Some (ExtEvent f arg ret))
    Hprefix (Hprim σ_s_call) eq_refl)
    as (I & Hsteps & Hsched).
  iIntros "SI HG".
  iPoseProof (state_interp_pure_prim_step
    p_t σ_t p_s σ_s_call (fill K_s (of_call f arg))
    [fill K_s (of_call f arg)] 0
    (fill K_s (of_val ret)) (Some (ExtEvent f arg ret))
    eq_refl Hprim with "SI") as "SI".
  iExists I. iSplit.
  { iPureIntro. intros ->. set_solver. }
  iSplit.
  { iPureIntro. simpl in Hsteps.
    exact Hsteps. }
  rewrite /=. iFrame.
Qed.

(** The actual external-event branch of [sim_expr_inner], specialized
    to one thread.  The guard is required only for the concrete call
    expression selected by the target's external primitive step.  The
    result supplies a nonempty source schedule and the *coinductive*
    [G] successor directly, with no use of a legacy closed simulation. *)
Lemma open_singleton_inner_external_step
    (G L : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (arg_guard : val Λ → Prop)
    (Habi : guardedExternalRel
      (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
    p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t ev :
  (∀ f K v, e_t = fill K (of_call f v) →
     p_t !! f = None → arg_guard v) →
  (∀ f, p_t !! f = None → p_s !! f = None) →
  (∀ f arg ret, arg_guard arg →
     after_external ret f arg → arg_guard ret) →
  prim_step p_t e_t σ_t e_t' σ_t' efs_t (Some ev) →
  pool_safe p_s [e_s] σ_s →
  state_interp p_t σ_t p_s σ_s [e_s] -∗
  (∀ u_t u_s, Φ u_t u_s -∗
    lift_post (ext_rel 0) u_t u_s) -∗
  sim_expr_inner G L Φ 0 e_t e_s ==∗
  ∃ e_s' σ_s' I,
    ⌜I ≠ []⌝ ∗
    ⌜efs_t = [] ∧ σ_t' = σ_t⌝ ∗
    ⌜pool_steps p_s [e_s] σ_s I [e_s'] σ_s' [ev]⌝ ∗
    state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
    G Φ 0 e_t' e_s'.
Proof.
  intros Hguard Hdomain Hreturns Hprim Hsafe.
  iIntros "SI Hpost Hinner".
  rewrite /sim_expr_inner.
  iMod ("Hinner" $! p_t σ_t p_s σ_s [e_s] empty_ectx
    with "[SI]") as "[Hval | [Hstep | Hcall]]".
  { iFrame. iPureIntro. split; first by rewrite fill_empty.
    exact Hsafe. }
  - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI HΦ]".
    iDestruct ("Hpost" with "HΦ") as (v_t v_s Heq _)
      "Hrel".
    rewrite Heq in Hprim. exfalso.
    by eapply val_prim_step.
  - iDestruct "Hstep" as "[_ Htake]".
    iMod ("Htake" $! e_t' efs_t σ_t' (Some ev) with "[//]")
      as "[%Heo _]".
    discriminate Heo.
  - iDestruct "Hcall" as
      (f K_t v_t K_s' v_s σ_s_call)
      "(%He_t & %Hnfs & Hval & SI & Hcont)".
    assert (Hcall_step :
      prim_step p_t (fill K_t (of_call f v_t)) σ_t
        e_t' σ_t' efs_t (Some ev)).
    { by rewrite -He_t. }
    destruct (prim_step_call_inv p_t K_t f v_t
      e_t' σ_t σ_t' efs_t (Some ev) Hcall_step) as
      [(fn_t & Hknown & He' & Hσ' & Hefs & Hnoevent)
      |(Hnone_t & ret_t & Hafter & He' & Hσ' & Hefs & Hevent)].
    { discriminate Hnoevent. }
    pose proof (Hdomain f Hnone_t) as Hnone_s.
    pose proof (Hguard f K_t v_t He_t Hnone_t) as Hfree.
    iDestruct (@guarded_external_value_eq
      PROP Λ (λ π v_t v_s, ext_rel π v_t v_s)
      arg_guard Habi 0 v_t v_s
      with "[%] Hval") as %Heq_arg.
    { exact Hfree. }
    subst v_s.
    iPoseProof (@guarded_external_refl
      PROP Λ (λ π v_t v_s, ext_rel π v_t v_s)
      arg_guard Habi 0 ret_t with "[%]") as "Hret".
    { eapply Hreturns; eauto. }
    iPoseProof ("Hcont" $! ret_t ret_t with "Hret") as "HG".
    subst e_t' σ_t' efs_t.
    injection Hevent as Hev. subst ev.
    iEval (rewrite /= fill_empty) in "SI".
    iDestruct (open_singleton_external_call_after_prefix
      G Φ p_t p_s σ_t σ_s σ_s_call e_s
      (fill K_t (of_val ret_t)) f v_t ret_t K_s'
      Hnone_s Hafter Hnfs with "SI HG") as
      (I) "(%Hnonempty & %Hsrc & SI & HG)".
    iModIntro.
    iExists (fill K_s' (of_val ret_t)), σ_s_call, I.
    iSplit; first done.
    iSplit; first done.
    iSplit; first done.
    iFrame.
Qed.

(** The complete singleton OPEN operational step, assuming a guarded
    external ABI and a persistent known-function relation.  Every
    target step either decreases the inductive stutter relation without
    moving the source, or makes genuine source progress and resumes
    the coinductive simulation.  An external event is always matched
    by the *same* source event; forks are excluded by the program
    hypotheses, not by a change of language semantics. *)
Lemma open_singleton_inner_guarded_step
    (L : (@exprO _ Λ -d> @exprO _ Λ -d> PROP) -d>
      thread_id -d> @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (Φ : @exprO _ Λ -d> @exprO _ Λ -d> PROP)
    (arg_guard : val Λ → Prop)
    (Habi : guardedExternalRel
      (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
    p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t eo :
  (∀ e0 σ0 e1 σ1 efs0 eo0,
    prim_step p_t e0 σ0 e1 σ1 efs0 eo0 → efs0 = []) →
  (∀ e0 σ0 e1 σ1 efs0 eo0,
    prim_step p_s e0 σ0 e1 σ1 efs0 eo0 → efs0 = []) →
  (∀ f K v, e_t = fill K (of_call f v) →
    p_t !! f = None → arg_guard v) →
  (∀ f, p_t !! f = None → p_s !! f = None) →
  (∀ f arg ret, arg_guard arg →
    after_external ret f arg → arg_guard ret) →
  prim_step p_t e_t σ_t e_t' σ_t' efs_t eo →
  pool_safe p_s [e_s] σ_s →
  (□ ∀ f fn_t, ⌜p_t !! f = Some fn_t⌝ -∗
     ∃ fn_s, ⌜p_s !! f = Some fn_s⌝ ∗ func_rel fn_t fn_s) -∗
  state_interp p_t σ_t p_s σ_s [e_s] -∗
  (∀ u_t u_s, Φ u_t u_s -∗
    lift_post (ext_rel 0) u_t u_s) -∗
  sim_expr_inner sim_expr L Φ 0 e_t e_s ==∗
    (⌜eo = None⌝ ∗
      state_interp p_t σ_t' p_s σ_s [e_s] ∗
      L Φ 0 e_t' e_s)
    ∨
    (∃ e_s' σ_s' I tr_s,
      ⌜I ≠ [] ∧
        pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
        TraceRel (match eo with
          | None => []
          | Some ev => [ev]
          end) tr_s⌝ ∗
      state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
      sim_expr Φ 0 e_t' e_s').
Proof.
  intros Hnofork_t Hnofork_s Hguard Hdomain Hreturns Hprim Hsafe.
  pose proof (Hnofork_t _ _ _ _ _ _ Hprim) as Hfork_t.
  subst efs_t.
  iIntros "#Hfun SI Hpost Hinner".
  destruct eo as [ev|].
  - iMod (open_singleton_inner_external_step
      sim_expr L Φ arg_guard Habi
      p_t p_s σ_t σ_s e_t e_s e_t' σ_t' [] ev
      Hguard Hdomain Hreturns Hprim Hsafe
      with "SI Hpost Hinner") as
      (e_s' σ_s' I) "(%Hne & %Htarget & %Hsrc & SI & Hrec)".
    iModIntro. iRight.
    iExists e_s', σ_s', I, [ev].
    iSplit.
    { iPureIntro. repeat split; auto.
      constructor; [unfold EvRel; auto | constructor]. }
    iFrame "SI Hrec".
  - iMod (open_singleton_inner_internal_progress
      L Φ p_t p_s σ_t σ_s e_t e_s e_t' σ_t' []
      Hprim Hsafe with "Hfun SI Hpost Hinner") as
      "[Hstutter | Hsource]".
    + iModIntro. iLeft.
      iDestruct "Hstutter" as "(%Hno_fork & SI & Hrec)".
      iFrame. done.
    + iDestruct "Hsource" as
        (e_s' σ_s' I efs_s)
        "(%Hne & %Hsteps & SI & Hrec & Hforks)".
      pose proof (nofork_pool_steps_length
        p_s [e_s] σ_s I (e_s' :: efs_s) σ_s' []
        Hnofork_s Hsteps) as Hlen.
      destruct efs_s as [|e_extra efs_tail]; simpl in Hlen;
        last lia.
      iModIntro. iRight.
      iExists e_s', σ_s', I, [].
      iSplit.
      { iPureIntro. repeat split; auto.
        constructor. }
      rewrite /= in Hsteps.
      iFrame "SI Hrec".
Qed.

Lemma csim_expr_target_step_unfold T i p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t eo:
  T !! i = Some e_s →
  prim_step p_t e_t σ_t e_t' σ_t' efs_t eo →
  pool_safe p_s T σ_s →
  state_interp p_t σ_t p_s σ_s T -∗
  csim_expr (lift_post (ext_rel i)) i e_t e_s ==∗
  ∃ e_s' σ_s' efs_s I, csim_expr (lift_post (ext_rel i)) i e_t' e_s' ∗ state_interp p_t σ_t' p_s σ_s' (<[i := e_s']> T ++ efs_s) ∗
      ⌜pool_steps p_s T σ_s I (<[i := e_s']> T ++ efs_s) σ_s' (match eo with None => [] | Some e => [e] end)⌝ ∗ ⌜length efs_t = length efs_s⌝ ∗ csim_expr_all (length T) (zip efs_t efs_s).
Proof.
  intros Hlook Hprim Hsafe. iIntros "SI Hsim". rewrite csim_expr_unfold.
  iMod ("Hsim" with "[$SI]") as "[Val|Step]". { by erewrite fill_empty. }
  - iModIntro. iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI Hpost]".
    iDestruct "Hpost" as (v_t v_s Heq1 Heq2) "?".
    rewrite Heq1 in Hprim. exfalso. by eapply val_prim_step.
  - iDestruct "Step" as "[[_ Step]| Call]".
    {
      iMod ("Step" with "[//]") as "[-> [Stutter|NoStutter]]".
      + iModIntro. iDestruct "Stutter" as "(-> & SI & Hsim)".
        iExists e_s, σ_s. iFrame. iExists [], []. rewrite /csim_expr_all; simpl.
        rewrite app_nil_r list_insert_id //. iFrame.
        iPureIntro. repeat split. constructor.
      + iDestruct "NoStutter" as (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim') "(SI & Hsim & Hall)".
        iPoseProof (big_sepL2_length with "Hall") as "%Hlen".
        iModIntro. iExists e_s'', σ_s''. iFrame. iExists efs_s.
        eapply no_forks_then_prim_step_pool_steps in Hnfs as (I & ? & Hsub); [|done..].
        iExists I. rewrite fill_empty. iFrame. repeat iSplit; [done..|].
        by rewrite /csim_expr_all big_sepL2_alt bi.and_elim_r.
    }
    {
      iDestruct "Call" as (f K_t v_t K_s' v_s σ_s_call) 
        "(%Heq_et & %Hpt_none & %Hps_none & %Hsrc_to_call & %Heq_v & Hsi & Hafter)".
      subst e_t.
      eapply prim_step_call_inv in Hprim as [(fn & Hnof & _) | (_ & v' & Haft_t & Het' & -> & -> & Heo)].
      { rewrite Hnof in Hpt_none. discriminate Hpt_none. }
      iDestruct ("Hafter" $! v' with "[%]") as (vret_s) "(%Haft_s & -> & Hcsim_post)"; auto.
      set (eo_v := {| ee_fn := f; ee_arg := v_t; ee_ret := vret_s |}) in Heo.
      apply (no_forks_pool_steps T i p_s e_s σ_s (fill K_s' (of_call f v_s)) σ_s_call) in Hsrc_to_call as (I & Hnfs & HI); auto.
      iExists (fill K_s' (of_val vret_s)), σ_s_call, [], (I ++ [i]). 
      iSplitL "Hcsim_post". { rewrite Het'. iExact "Hcsim_post". }
      iSplitL "Hsi". { 
        iModIntro.
        assert (<[i:=fill K_s' (of_val vret_s)]> T ++ [] = <[i:=fill K_s' (of_val vret_s)]> T) as ->. { rewrite app_nil_r; done. }
        assert (fill empty_ectx (fill K_s' (of_call f v_s)) = fill K_s' (of_call f v_s)) as ->. { rewrite fill_empty; done. }        
        pose proof (state_interp_pure_prim_step p_t σ_t p_s σ_s_call (fill K_s' (of_call f v_s)) (<[i:=fill K_s' (of_call f v_s)]> T) i (fill K_s' (of_val vret_s)) eo) as Htrans.
        rewrite list_insert_insert in Htrans. rewrite decide_True // in Htrans.
        iApply Htrans; eauto.
        - apply list_lookup_insert_eq. apply lookup_lt_is_Some_1. unfold is_Some. exists e_s. auto.
        - intros σ_s0.
          apply Prim_step'.
          apply call_base_step.
          {
            right.
            split; [auto |].
            exists vret_s. split_and!; auto.
            rewrite -Heq_v. apply Heo.
          }
      } 
      iSplitR.
      { iPureIntro. 
        rewrite app_nil_r.
        rewrite Heo.
        assert ([eo_v] = [] ++ [eo_v]) as -> by done.
        apply (pool_steps_trans p_s T (<[i:=fill K_s' (of_call f v_s)]> T) (<[i:=fill K_s' (of_val vret_s)]> T) σ_s σ_s_call σ_s_call I [i] [] [eo_v]).
        { 
          pose proof (pool_steps_fill_context _ e_s K_s' i _ _ _ _ _ _ Hnfs) as Hlast.
          specialize (Hlast Hlook) as (e' & Hfill & Hstep).
          assumption.
        }
        {
          apply (pool_steps_trans p_s (<[i:=fill K_s' (of_call f v_s)]> T) (<[i:=fill K_s' (of_call f v_s)]> T) (<[i:=fill K_s' (of_val vret_s)]> T) σ_s_call σ_s_call σ_s_call [] [i] [] [eo_v]).
          - apply Pool_steps_refl. 
          - pose proof (call_base_step_intro_no_body _ _ _ _ σ_s_call Hps_none Haft_s).
            rewrite -Heq_v in H. 
            fold eo_v in H.
            pose proof (Prim_step' _ K_s' _ _ _ _ _ _ H).
            pose proof (prim_step_pool_step (<[i:=fill K_s' (of_call f v_s)]> T) i _ _ _ _ _ _ _ H0).
            assert (<[i:=fill K_s' (of_call f v_s)]> T !! i = Some (fill K_s' (of_call f v_t))). {
              rewrite Heq_v.
              apply list_lookup_insert_eq.
              pose proof (lookup_lt_Some T i e_s Hlook) as Hlook_i. auto.
            }
            apply H1 in H2.
            rewrite app_nil_r in H2.
            rewrite list_insert_insert_eq in H2.
            apply (pool_steps_step_some p_s (<[i:=fill K_s' (of_call f v_s)]> T) (<[i:=fill K_s' (of_val vret_s)]> T) (<[i:=fill K_s' (of_val vret_s)]> T) σ_s_call σ_s_call σ_s_call i []); auto; econstructor.
        }
      }
      {
        iModIntro. iSplit; auto.
        unfold csim_expr_all. 
        iApply big_sepL_nil. done.
      }
    }
Qed.


Lemma csim_expr_must_step_all_core_ind P O D i:
  i ∈ O →
  O ⊆ threads P.(tgt) →
  □ (∀ j D P', ⌜j ∈ O⌝ -∗ ⌜O ∖ {[j]} ⊆ threads P'.(tgt)⌝ -∗ csim_expr_all 0 P' -∗ must_step_all 0 P' (O ∖ {[j]}) D) -∗
  csim_expr_all 0 P -∗
  must_step_all 0 P O D.
Proof.
  iIntros (Hel Hsub) "#IHO Hall". specialize (Hsub _ Hel) as Hthread.
  eapply threads_spec in Hthread as (e & Hlook).
  eapply list_lookup_fmap_Some_1 in Hlook as ([e_t e_s] & -> & Hlook).
  rewrite csim_expr_all_to_wo (csim_expr_all_wo_split _ _ i) //.
  replace (∅ ∪ {[i]}: gset nat) with ({[i]}: gset nat) by set_solver.
  iDestruct "Hall" as "[Hsim Hall]".
  rewrite csim_expr_eq closed_greatest_def_unfold.
  iApply (closed_least_def_strong_ind (λ Ψ π e_t e_s, ∀ P D, ⌜P !! i = Some (e_t, e_s)⌝ -∗ ⌜i = π⌝ -∗ ⌜O ⊆ threads P.(tgt)⌝ -∗ csim_expr_all_wo 0 P {[i]} -∗ (∀ e_t e_s, Ψ e_t e_s -∗ lift_post (ext_rel i) e_t e_s) -∗ must_step_all 0 P O D)%I with "[] Hsim [] [] [] Hall"); eauto.
  { solve_proper. }
  clear P D Hsub e_t e_s Hlook. iModIntro. iIntros (Ψ π e_t e_s) "Hsim".
  iIntros (P D Hlook ? Hsub) "Hall Hpost". subst π.
  destruct (to_val e_t) as [v_t|] eqn: Hval.
  - (* thread i is a value *)
    rewrite must_step_unfold /csim_expr_inner /must_step_inner.
    iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
    iMod ("Hsim" with "[$SI]") as "[Val|Step]".
    + iPureIntro. erewrite fill_empty. rewrite list_lookup_fmap Hlook //.
    + iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI HΨ]".
      iSpecialize ("Hpost" with "HΨ"). iDestruct "Hpost" as (v_t' v_s Heq1 Heq2) "Hval".
      rewrite Heq1 to_of_val in Hval. injection Hval as ->.
      iModIntro. iRight. iLeft.
      eapply (no_forks_pool_steps P.(src) i) in Hnfs as (I & Hnfs & Hsub'); last first.
      { rewrite list_lookup_fmap Hlook //. }
      iExists (<[i := (e_t, e_s')]> P), σ_s', I.
      rewrite fill_empty !list_fmap_insert //=. iSplit; first done.
      rewrite list_insert_id ?list_lookup_fmap ?Hlook //. iSplit; first done.
      iFrame. iApply (must_step_all_weaken _ O); first set_solver.
      iApply (must_step_all_add_values _ (O ∖ {[i]})).
      { intros j Hj. destruct (decide (j = i)); subst; last set_solver.
        right. exists v_t, v_s. eapply list_lookup_insert_eq, lookup_lt_Some, Hlook. }
      iApply ("IHO" with "[//]").
      { iPureIntro. rewrite list_fmap_insert //=. etrans; last by eapply threads_insert. set_solver. }
      rewrite csim_expr_all_to_wo (csim_expr_all_wo_split _ ∅ i); last set_solver; last first.
      { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook. }
      replace (∅ ∪ {[i]}: gset nat) with ({[i]}: gset nat) by set_solver.
      rewrite (csim_expr_all_wo_insert i); last set_solver. iFrame.
      iApply csim_expr_base. iExists v_t, v_s. iFrame.
      by iPureIntro.
    + iDestruct "Step" as "[[%Hred _] | HCall]".
      {
        destruct Hred as (e_t' & σ_t' & efs & eo & Hprim).
        exfalso. eapply of_to_val in Hval. subst e_t.
        by eapply val_prim_step. 
      }
      {
        iDestruct "HCall" as (f K_t v_t0 K_s' v_s σ_s_call) "(%Het & %Hpt & %Hps & %Hnfs & %Heqv & Hsi & Hcont)".
        rewrite Het in Hval. 
        rewrite to_val_fill_of_call in Hval. discriminate Hval.
      }
  - (* thread i must be in D *)
    assert (i ∈ active_threads P.(tgt)) as Hact.
    { eapply active_threads_spec. exists e_t. split; last done.
      rewrite list_lookup_fmap Hlook //. }
    iApply must_step_all_delays_for. iIntros (Hdel).
    eapply Hdel in Hact as [d HD]. clear Hdel.
    iRevert (P D HD Hlook Hsub) "Hall".
    iInduction (lt_wf d) as [d _] "IHd".
    iIntros(P D HD Hlook Hsub) "Hall".
    rewrite must_step_unfold /must_step_inner.
    iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
    iModIntro. iRight. iRight.
    iIntros (T_t' D' j σ_t' eo Hstep).
    destruct (decide (j = i)) as [->|Hne].
    + iClear "IHd". iMod ("Hsim" with "[$SI]") as "[Val|Step]".
      * iPureIntro. erewrite fill_empty. rewrite list_lookup_fmap Hlook //.
      * iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI HΨ]".
        iDestruct ("Hpost" with "HΨ") as (v_t v_s Heq1 Heq2) "?".
        rewrite Heq1 to_of_val in Hval. naive_solver.
      * iDestruct "Step" as "[[_ Hstep] | HCall]".
        {
          eapply fair_pool_step_inv in Hstep as (e_t_alt & e_t' & efs_t & Hstep & Hlook' & Hupd & Hdecr).
          rewrite list_lookup_fmap Hlook //= in Hlook'. injection Hlook' as <-.
          iMod ("Hstep" with "[//]") as "[-> [Stutter|NoStutter]]".
          -- iDestruct "Stutter" as "(-> & SI & Hupd)".
            iModIntro. iExists (<[i := (e_t', e_s)]> P), σ_s, [].
            rewrite (list_fmap_insert snd) (list_insert_id (P.(src))).
            2: { rewrite list_lookup_fmap Hlook //. } iFrame.
            iSplit. { iPureIntro. rewrite Hupd right_id list_fmap_insert //. }
            iSplit. { iPureIntro. constructor. }
            simpl. rewrite bi.and_elim_l. replace (O ∖ ∅) with O by set_solver.
            iApply ("Hupd" with "[] [//] [] [Hall] Hpost").
            ++ iPureIntro. eapply list_lookup_insert_eq, lookup_lt_Some, Hlook.
            ++ iPureIntro. rewrite list_fmap_insert. by etrans; last eapply threads_insert.
            ++ rewrite -csim_expr_all_wo_insert //. set_solver.
          -- iDestruct "NoStutter" as (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim) "(SI & Hsim & Hfrks)".
            iPoseProof (big_sepL2_length with "Hfrks") as "%Hlen".
            iModIntro. eapply (no_forks_then_prim_step_pool_steps P.(src) i) in Hnfs as (I & Hsteps & Heq); [| done |]; last first.
            { rewrite list_lookup_fmap Hlook //. }
            iExists (<[i := (e_t', e_s'')]> P ++ zip efs_t efs_s), σ_s'', I.
            iSplit. { iPureIntro. rewrite fmap_app Hupd list_fmap_insert fst_zip // Hlen //. }
            iSplit. { iPureIntro. rewrite fmap_app list_fmap_insert //= snd_zip ?Hlen //. }
            rewrite fill_empty fmap_app list_fmap_insert snd_zip ?Hlen //.
            iFrame. rewrite Heq. iApply "IHO"; first done.
            { iPureIntro. rewrite fmap_app list_fmap_insert. etrans; last eapply threads_prim_step. set_solver. }

            rewrite csim_expr_all_app. iSplitR "Hfrks".
            ++ rewrite csim_expr_all_to_wo (csim_expr_all_wo_split _ ∅ i);
                last set_solver;
                last by eapply list_lookup_insert_eq, lookup_lt_Some, Hlook.
                rewrite -csim_expr_all_wo_insert; last set_solver.
                replace (∅ ∪ {[i]}: gset nat) with ({[i]}: gset nat) by set_solver.
                iFrame. iApply (csim_expr_mono with "Hpost [Hsim]").
                by rewrite csim_expr_eq.
            ++ rewrite /csim_expr_all.
                by rewrite big_sepL2_alt csim_expr_eq bi.and_elim_r length_insert length_fmap. }
        {
          eapply fair_pool_step_inv in Hstep as (e_t_alt & e_t' & efs_t & Hstep & Hlook' & Hupd & Hdecr).
          rewrite list_lookup_fmap Hlook //= in Hlook'. injection Hlook' as <-.
          iDestruct "HCall" as (f' K_t' v_t' K_s' v_s' σ_s_call) "(-> & %Hpt & %Hps & %Hnfs & -> & Hsi & Hcont)".
          pose proof (prim_step_call_inv _ _ _ _ _ _ _ _ _ Hstep) as [(fn & Hhasf & _) | (_ & v' & Hafter_t & Het' & -> & -> & Heo)].
          - rewrite Hhasf in Hpt. discriminate Hpt.
          - pose proof (prim_step_call_inv _ _ _ _ _ _ _ _ _ Hstep) as [(fn & Hfexist_t & _) | (_ & vret_t & Haft_t & Het'' & _ & _ & Heo')].
            { rewrite Hfexist_t in Hpt. discriminate Hpt. }
            rewrite Heo in Heo'. inversion Heo'.
            iSpecialize ("Hcont" $! vret_t with "[%]"); auto.
            iDestruct "Hcont" as "(%vret_s & %Haft_s & Hvret & Hclosed_g)".
            assert (Hlook_src : P.(src) !! i = Some e_s).
            { 
              rewrite list_lookup_fmap. 
              rewrite Hlook. 
              simpl. 
              reflexivity. 
            }
            pose proof (no_forks_pool_steps P.(src) i _ _ _ _ _ Hnfs Hlook_src) as (I & Hpoolstepssource & HIandi).

          iExists (<[i := (fill K_t' (of_val vret_t), fill K_s' (of_val vret_s))]> P), σ_s_call, (I ++ [i]).
          rewrite -H0.
          iModIntro. iSplit. { iPureIntro. rewrite Hupd. rewrite app_nil_r. rewrite list_fmap_insert. simpl. rewrite Het'. unfold of_val. reflexivity.  }
          iSplitL "Hvret". (* pool_steps from e_s to of_call to ret_value *)
          {
            injection Heo' as ->.
            iDestruct "Hvret" as %Hvret.
            subst vret_t.
            (* pool_steps_trans / pool_steps_sub_pool *)
            rewrite Heo.
            assert ( [({| ee_fn := f'; ee_arg := v_s'; ee_ret := vret_s |})] = [] ++ [({| ee_fn := f'; ee_arg := v_s'; ee_ret := vret_s |})] ) as ->. {
              apply app_nil_l.
            }
            iPureIntro.
            eapply pool_steps_trans.
            {(* pool_steps from e_s to of_call *)
              assert (Hsub_pool : [e_s] ⊆+ P.(src)).
              { 
                apply singleton_submseteq_l.
                apply (list_elem_of_lookup_2 (P.(src)) i).
                auto.
              }
              exact Hpoolstepssource.
            }
            {(* pool_steps from of_call to ret_value *)
              eapply pool_steps_single_some.
              assert ((<[i:=(fill K_t' (of_val vret_s), fill K_s' (of_val vret_s))]> P).(src) = (<[i:=(fill K_t' (of_val vret_s), fill K_s' (of_val vret_s))]> P).(src) ++ []) as ->. { by rewrite app_nil_r. }
              rewrite list_fmap_insert. simpl.
              assert ((<[i:=fill K_s' (of_val vret_s)]> P.(src)) = (<[i:=fill K_s' (of_val vret_s)]> (<[i:=fill K_s' (of_call f' v_s')]> P.(src))) ) as ->. { rewrite list_insert_insert. rewrite decide_True; last done. reflexivity. }
              eapply prim_step_pool_step.
              - eapply fill_prim_step. eapply base_prim_step. eapply call_base_step_intro_no_body; auto.
              - apply list_lookup_insert_eq. apply lookup_lt_is_Some_1. unfold is_Some. exists e_s. auto.
            }
          } 
          iSplitL "Hsi". (* state_interp p_t σ_t p_s σ_s_call (<[i:=(fill K_t' (of_val v'), fill K_s' (of_val vret_s))]> P).(src) *)
          {
            assert (fill empty_ectx (fill K_s' (of_call f' v_s')) = fill K_s' (of_call f' v_s')) as ->.
            { by rewrite fill_empty. }
            assert ( (<[i:=(fill K_t' (of_val v'), fill K_s' (of_val vret_s))]> P).(src) = (<[i:=(fill K_s' (of_val vret_s))]> )(P.(src))) as ->. { rewrite list_fmap_insert. simpl. reflexivity. }
            assert ((<[i:=fill K_s' (of_val vret_s)]> P.(src)) = (<[i:=fill K_s' (of_val vret_s)]> (<[i:=fill K_s' (of_call f' v_s')]> P.(src))) ) as ->. { rewrite list_insert_insert. rewrite decide_True; last done. reflexivity. }
            iApply (state_interp_pure_prim_step with "Hsi").
             - apply list_lookup_insert_eq. apply lookup_lt_is_Some_1. unfold is_Some. exists e_s. auto.
             - intros σ_s0.
               apply Prim_step'.
               apply call_base_step.
               { right. split; [auto |]. exists vret_s. split_and!; auto. }
          }
          (* must_step_all *)
          assert (O ∖ list_to_set (I ++ [i]) = O ∖ {[i]}) as ->.
          { 
            set_solver.
          }
          iApply ("IHO" $! i D' with "[%] [%]").
          { exact Hel. }
          { 
            assert ((<[i:=(fill K_t' (of_val v'), fill K_s' (of_val vret_s))]> P).(tgt) = (<[i:=(fill K_t' (of_val v'))]>) P.(tgt)) as ->.
            { rewrite list_fmap_insert. simpl. reflexivity. }
            apply subseteq_difference_l. 
            assert ((threads P.(tgt)) ⊆ (threads (<[i:=fill K_t' (of_val v')]> P.(tgt)))) as Hthreads. {
              apply threads_insert.
            }
            set_solver.
          }
          (* csim_expr_all *)
          rewrite csim_expr_all_to_wo.
          iApply (csim_expr_all_wo_split _ _ i (fill K_t' (of_val v')) (fill K_s' (of_val vret_s))).
          { rewrite list_lookup_insert_eq; auto. apply lookup_lt_is_Some_1. unfold is_Some. eauto. }
          { set_solver. }
          { 
            iSplitL "Hclosed_g Hpost".
            { 
                replace (∅ ∪ {[i]}: gset nat) with ({[i]}: gset nat) by set_solver.
                iFrame. iApply (csim_expr_mono with "Hpost [Hclosed_g]").
                by rewrite csim_expr_eq.
            }  
            {
              rewrite -csim_expr_all_wo_insert; last set_solver. rewrite left_id_L. eauto.
            }
          }
        }
    + eapply fair_pool_step_inv in Hstep as (e_j & e_j_t' & efs_t & Hstep & Hlook' & Hupd & Hdecr).
      eapply list_lookup_fmap_Some_1 in Hlook' as ([e_j_t e_j_s] & -> & Hlookj); simpl in Hstep.
      eapply Hdecr in HD as (d' & -> & HD'); last done.
      assert (d' < S d') as Hlt by lia.
      iSpecialize ("IHd" $! d' Hlt with "Hsim Hpost").
      rewrite (csim_expr_all_wo_split _ _ j) //; last set_solver.
      iDestruct "Hall" as "[Hsim Hall]".
      iMod (csim_expr_target_step_unfold P.(src) j with "SI Hsim") as (e_j_s' σ_s' efs_s I) "(Hsim & SI & %Hsteps & %Hlen & Hfrks)".
      * rewrite list_lookup_fmap Hlookj //.
      * done.
      * done.
      * iModIntro. iExists (<[j := (e_j_t', e_j_s')]> P ++ zip efs_t efs_s), σ_s', I.
        rewrite Hupd !fmap_app !list_fmap_insert //= fst_zip ?Hlen // snd_zip ?Hlen //. iFrame.
        do 2 (iSplit; first done). iApply (must_step_all_weaken _ O); first set_solver.
        iApply "IHd".
        -- done.
        -- iPureIntro. eapply lookup_app_l_Some. rewrite list_lookup_insert_ne //.
        -- iPureIntro. rewrite fmap_app list_fmap_insert fst_zip ?Hlen //=.
           etrans; last by eapply threads_prim_step. done.
        -- rewrite (csim_expr_all_wo_split _ {[i]} j); last set_solver; last first.
           { eapply lookup_app_l_Some, list_lookup_insert_eq, lookup_lt_Some, Hlookj. }
           iFrame. rewrite -csim_expr_all_wo_app; last first.
           { intros k Hk. assert (k = j ∨ k = i) as [] by set_solver; subst; rewrite length_insert; by eapply lookup_lt_Some. }
           rewrite length_insert length_fmap.
           iFrame. rewrite csim_expr_all_wo_insert //. set_solver.
Qed.

Lemma csim_expr_must_step_all P O D:
  O ⊆ threads P.(tgt) → csim_expr_all 0 P -∗ must_step_all 0 P O D.
Proof.
  intros Hsub. iRevert (D P Hsub).
  iInduction (set_wf O) as [O _] "IHO".
  iIntros (D P Hsub) "Hall".
  destruct (decide (O ≡ ∅)) as [Empty|[i Hel]%set_choose].
  - rewrite must_step_unfold /must_step_inner.
    iIntros (p_t σ_t p_s σ_s) "(SI & %Hsafe & %Hdel)".
    iModIntro. iLeft. iFrame. iPureIntro.
    intros i; set_solver.
  - iApply csim_expr_must_step_all_core_ind; eauto.
    iModIntro. iIntros (j D' P' Hel' Hsub') "Hall". iApply "IHO".
    + iPureIntro. set_solver.
    + iPureIntro. set_solver.
    + done.
Qed.

Lemma csim_expr_to_pool P:
  csim_expr_all 0 P -∗ sim_pool P.
Proof.
  iIntros "H". iApply (sim_pool_coind with "[] H"); clear P. iModIntro.
  iIntros (P D) "Hall". by iApply csim_expr_must_step_all.
Qed.



(* we use sim_pool to prove the preservation of fair termination *)
Section fair_termination.
  Context {sat: PROP → Prop} {Sat: Satisfiable sat}.
  Arguments sat _%_I.


  (* TODO: move these lemmas to different file *)
  Lemma no_magic_values_step (i: nat) p T σ j T' σ' eo:
    pool_step p T σ j T' σ' eo →
    i ∈ active_threads T →
    i ∉ active_threads T' →
    i = j.
  Proof.
    intros (e & e' & T_f & Hstep & Hlook & ->)%pool_step_iff.
    intros (e'' & Hlook' & Hnval)%active_threads_spec Hnact.
    destruct (decide (i = j)); first eauto.
    exfalso. eapply Hnact, active_threads_spec. exists e''.
    split; last done. eapply lookup_app_l_Some.
    rewrite list_lookup_insert_ne //.
  Qed.

  Lemma no_magic_values_steps (i: nat) p T σ I T' σ' eo:
    pool_steps p T σ I T' σ' eo →
    i ∈ active_threads T →
    i ∉ active_threads T' →
    i ∈ (list_to_set I: gset nat).
    Proof.
    induction 1 as [|T T' T'' σ σ' σ'' j I eo t Hstep Hsteps]; first naive_solver.
    intros Hact Hnact. destruct (decide (i ∈ active_threads T')); first set_solver.
    eapply no_magic_values_step in Hstep; eauto; subst; set_solver.
  Qed.

  Lemma threads_src_tgt P: threads P.(src) = threads P.(tgt).
  Proof.
    rewrite /threads !length_fmap //.
  Qed.

  Lemma fair_div_must_take_steps p_t p_s σ_t σ_s σ_s' P P' D I t:
    fair_div_delay p_t P'.(tgt) D σ_t →
    pool_steps p_s P.(src) σ_s I P'.(src) σ_s' t →
    all_values (threads P.(src) ∖ list_to_set I) P' →
    ∃ j, j ∈ I.
  Proof.
    intros Hfair Hsteps Hvalues.
    destruct I; last by set_solver.
    inversion Hsteps as [T σ I H1 H2 Heq|]; subst; clear H2.
    destruct Hfair as [j T'' D'' σ'' eo Hstep Hdel Hfair'].
    eapply fair_pool_step_inv in Hstep as (e & e' & T_f & Hstep & Hlook & -> & ?).
    destruct (Hvalues j) as (e_t & e_s & Hlook').
    { rewrite Heq threads_src_tgt //= difference_empty threads_spec; eauto. }
    revert Hlook.
    rewrite list_lookup_fmap Hlook' //=.
    injection 1 as <-. exfalso; by eapply val_prim_step.
  Qed.

  Lemma fair_div_forces_active_source p_t p_s σ_t σ_s σ_s' P P' D I t:
    fair_div_delay p_t P'.(tgt) D σ_t →
    pool_steps p_s P.(src) σ_s I P'.(src) σ_s' t →
    all_values (threads P.(src) ∖ list_to_set I) P' →
    ∃ j, j ∈ active_threads P.(src).
  Proof.
    intros Hfair Hsteps Hvalues.
    destruct (fair_div_must_take_steps p_t p_s σ_t σ_s σ_s' P P' D I t) as [i Hi]; eauto.
    inversion Hsteps as [|T T' T'' σ σ' σ'' j J eo t' Hstep Hsteps']; subst; first set_solver.
    eapply pool_step_iff in Hstep as (e & e' & T_f & Hstep & Hlook & ->).
    exists j. eapply active_threads_spec.
    exists e; split; first done.
    destruct (to_val e) as [v_t|] eqn: Heq; last done.
    eapply of_to_val in Heq. rewrite -Heq in Hstep.
    exfalso. by eapply val_prim_step.
  Qed.

  Lemma must_step_sat R p_s p_t P O D σ_s σ_t :
    fair_div_delay p_t P.(tgt) D σ_t →
    pool_safe p_s P.(src) σ_s →
    sat (state_interp p_t σ_t p_s σ_s P.(src) ∗ must_step R P O D) →
    ∃ P' D' σ_t' σ_s' I t,
      sat (state_interp p_t σ_t' p_s σ_s' P'.(src) ∗ R P') ∧
      fair_div_delay p_t P'.(tgt) D' σ_t' ∧
      pool_steps p_s P.(src) σ_s I P'.(src) σ_s' t ∧
      (all_values (O ∖ list_to_set I) P') ∧
      filter (λ i, i ∈ active_threads P.(src)) O ⊆ list_to_set I.
  Proof.
    intros Hdiv Hsafe Hsat. enough (sat (∃ P' D' σ_t' σ_s' I t,
    (state_interp p_t σ_t' p_s σ_s' P'.(src) ∗ R P') ∗
    ⌜fair_div_delay p_t P'.(tgt) D' σ_t'⌝ ∗
    ⌜pool_steps p_s P.(src) σ_s I P'.(src) σ_s' t⌝ ∗
    ⌜(all_values (O ∖ list_to_set I) P')⌝ ∗
    ⌜filter (λ i, i ∈ active_threads P.(src)) O ⊆ list_to_set I⌝)) as Hsat'.
    { eapply sat_exists in Hsat' as (P' & Hsat').
      eapply sat_exists in Hsat' as (D' & Hsat').
      eapply sat_exists in Hsat' as (σ_t' & Hsat').
      eapply sat_exists in Hsat' as (σ_s' & Hsat').
      eapply sat_exists in Hsat' as (I & Hsat').
      eapply sat_exists in Hsat' as (t & Hsat').
      eapply sat_sep in Hsat' as [Hpost Hsat'].
      do 3 (eapply sat_sep in Hsat' as [?%sat_elim Hsat']).
      eapply sat_elim in Hsat'. exists P', D', σ_t', σ_s', I, t. eauto. }
    eapply sat_bupd, sat_mono, Hsat; clear Hsat.
    iIntros "[SI Hmust]". iRevert (σ_t σ_s Hdiv Hsafe) "SI".
    iApply (must_step_ind (λ P O D, ∀ σ_t σ_s, ⌜fair_div_delay p_t P.(tgt) D σ_t⌝ -∗ ⌜pool_safe p_s P.(src) σ_s⌝ -∗ state_interp p_t σ_t p_s σ_s P.(src) ==∗
                             ∃ P' D' σ_t' σ_s' I t, (state_interp p_t σ_t' p_s σ_s' P'.(src) ∗ R P') ∗ _)%I
    with "[] Hmust").
    clear P O D. iModIntro. iIntros (P O D) "Hmust".
    iIntros (σ_t σ_s Hdiv Hsafe) "SI". eapply fair_div_delays_for in Hdiv as Hdel.
    rewrite /must_step_inner. iMod ("Hmust" with "[$SI //]") as "[Base|[Stutter|Step]]".
    - iDestruct "Base" as "(%Hvalues & SI & Hpost)".
      iModIntro. iExists P, D, σ_t, σ_s, [], []. iFrame. iPureIntro.
      repeat split.
      + done.
      + constructor.
      + simpl. by replace (O ∖ ∅) with O by set_solver.
      + intros j Hj. eapply elem_of_filter in Hj as [Hact HO].
        eapply active_threads_spec in Hact as (e & Hlook & Hnval).
        eapply Hvalues in HO as (v_t & v_s & Hlook').
        revert Hlook. rewrite list_lookup_fmap Hlook' //=.
        injection 1 as <-. rewrite to_of_val in Hnval. naive_solver.
    - iDestruct "Stutter" as (P' σ_s' I Hsteps Heq) "[SI Post]".
      iMod ("Post" with "[] [] SI") as (P'' D'' σ_t'' σ_s'' J t) "[R %Hrest]".
      { rewrite Heq //. }
      { iPureIntro. by eapply pool_steps_safe. }
      iModIntro. iExists P'', D'', σ_t'', σ_s'', (I ++ J), t. iFrame.
      destruct Hrest as (Hdiv' & Hsteps' & Hvals & Hfilter).
      repeat iSplit; first done.
      + iPureIntro. assert (t = [] ++ t) as ->. { rewrite app_nil_l. auto. } by eapply pool_steps_trans.
      + iPureIntro. by replace (O ∖ list_to_set (I ++ J)) with (O ∖ list_to_set I ∖ list_to_set J) by set_solver.
      + iPureIntro. rewrite list_to_set_app.
        intros j [Hact Hj]%elem_of_filter.
        destruct (decide (j ∈ (list_to_set I: gset nat))); first by set_solver.
        destruct (decide (j ∈ active_threads P'.*2)).
        { eapply elem_of_union_r, Hfilter, elem_of_filter. set_solver. }
        eapply elem_of_union_l, no_magic_values_steps; eauto.
    - destruct Hdiv as [i T_t' D' σ_t' eo Hfair _ Hdiv].
      iMod ("Step" with "[//]") as (P' σ_s' I Heq Hsteps) "(SI & Step)".
      iMod ("Step" with "[] [] SI") as (P'' D'' σ_t'' σ_s'' J t) "[R %Hrest]".
      { rewrite Heq //. }
      { iPureIntro. by eapply pool_steps_safe. }
      iModIntro. iExists P'', D'', σ_t'', σ_s'', (I ++ J), ((match eo with | Some ev => [ev] | None => [] end) ++ t). iFrame.
      destruct Hrest as (Hdiv' & Hsteps' & Hvals & Hfilter).
      repeat iSplit; first done.
      + iPureIntro. assert (t = [] ++ t) as ->. { rewrite app_nil_l. auto. } by eapply pool_steps_trans.
      + iPureIntro. by replace (O ∖ list_to_set (I ++ J)) with (O ∖ list_to_set I ∖ list_to_set J) by set_solver.
      + iPureIntro. rewrite list_to_set_app.
        intros j [Hact Hj]%elem_of_filter.
        destruct (decide (j ∈ (list_to_set I: gset nat))); first by set_solver.
        destruct (decide (j ∈ active_threads P'.*2)).
        { eapply elem_of_union_r, Hfilter, elem_of_filter. set_solver. }
        eapply elem_of_union_l, no_magic_values_steps; eauto.
  Qed.

  Lemma sim_pool_sat_unfold p_s p_t P D σ_s σ_t :
    fair_div_delay p_t P.(tgt) D σ_t →
    pool_safe p_s P.(src) σ_s →
    sat (state_interp p_t σ_t p_s σ_s P.(src) ∗ sim_pool P) →
    ∃ P' D' σ_t' σ_s' I t,
      sat (state_interp p_t σ_t' p_s σ_s' P'.(src) ∗ sim_pool P') ∧
      fair_div_delay p_t P'.(tgt) D' σ_t' ∧
      pool_steps p_s P.(src) σ_s I P'.(src) σ_s' t ∧
      ∅ ⊂ active_threads P.(src) ⊆ list_to_set I.
  Proof.
    intros Hfair Hsafe. rewrite sim_pool_unfold.
    intros Hsat. eapply sat_mono in Hsat; last first.
    { iDestruct 1 as "[SI Hmust]". iSpecialize ("Hmust" $! D). iCombine "SI Hmust" as "H". iExact "H". }
    eapply must_step_sat in Hsat; [|done..].
    destruct Hsat as (P' & D' & σ_t' & σ_s' & I & t & Hsat & Hfair' & Hpool & Hvals & Hfilter).
    exists P', D', σ_t', σ_s', I, t. do 3 (split; first done).
    revert Hfilter; rewrite -threads_src_tgt; replace (filter (λ i : nat, i ∈ active_threads P.(src)) (threads P.(src))) with (active_threads P.(src)); last first.
    { eapply leibniz_equiv. intros j.
      rewrite elem_of_filter threads_spec active_threads_spec.
      naive_solver. }
    intros Hsub; split; last done.
    enough (∃ j, j ∈ active_threads P.(src)) as [j Hj] by set_solver.
    eapply fair_div_forces_active_source; eauto.
    by rewrite threads_src_tgt.
  Qed.


  Lemma sim_pool_preserves_fair_termination p_s p_t P D σ_s σ_t:
    fair_div_delay p_t P.(tgt) D σ_t →
    pool_safe p_s P.(src) σ_s →
    sat (state_interp p_t σ_t p_s σ_s P.(src) ∗ sim_pool P) →
    fair_div_coind p_s P.(src) σ_s.
  Proof.
    revert p_s p_t P D σ_s σ_t. cofix IH. intros p_s p_t P D σ_s σ_t Hfair Hsafe Hsat.
    eapply sim_pool_sat_unfold in Hfair as (P' & D' & σ_t' & σ_s' & I & t & Hsat' & Hfair' & Hsteps & Hsub); eauto.
    econstructor; eauto.
    eapply IH; eauto using pool_steps_safe.
  Qed.

  (** The actual open-to-fair-divergence adapter.  The outer
      coinductive proof is reused unchanged; the only extra input
      is the operational-case proof required to establish [must_step].
      In particular no closed-simulation conversion, rank axiom,
      or legacy external-value equality is introduced here. *)
  Lemma open_sim_expr_all_preserves_fair_divergence
      p_s p_t P D σ_s σ_t :
    fair_div_delay p_t P.(tgt) D σ_t →
    pool_safe p_s P.(src) σ_s →
    sat (state_interp p_t σ_t p_s σ_s P.(src) ∗
      open_progress_cases ∗ open_sim_expr_all 0 P) →
    fair_div_coind p_s P.(src) σ_s.
  Proof.
    intros Hfair Hsafe Hsat.
    eapply (sim_pool_preserves_fair_termination
      p_s p_t P D σ_s σ_t Hfair Hsafe).
    eapply sat_mono; last exact Hsat.
    iIntros "(SI & Hcases & Hall)".
    iFrame "SI".
    iApply (open_sim_expr_all_to_sim_pool_from_cases
      with "Hcases Hall").
  Qed.

  End fair_termination.
End fix_lang.
