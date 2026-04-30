From Stdlib.Logic Require Import Classical.
From stdpp Require Import strings relations.
From simuliris.simulation Require Import fairness language behavior.
From iris.prelude Require Import options.
Require Import Coq.Wellfounded.Lexicographic_Product.
Require Import Coq.Wellfounded.Wellfounded.

(** * Extended behaviors with external function call 

We intentionally do not change [behavior.v] or [language.v].

We model external function call via:
- [at_external'] detects an external function call
- [after_external'] brings the return value back and resumes execution

We record completed external function calls as a trace of events [(fn,arg,ret)].
*)

Section beh.
  Context {Λ : language}.

  Variable (I : state Λ → state Λ → Prop).
  Variable (main : string) (u : val Λ).
  Variable (O : val Λ → val Λ → Prop).

  (** * "Whole-program refinement", stated in a constructive way. *)
  Definition prog_ref (p_t p_s : prog Λ) :=
    ∀ σ_t σ_s, I σ_t σ_s → safe p_s (of_call main u) σ_s →
    (* divergent case *)
    (fair_div p_t [of_call main u] σ_t → fair_div p_s [of_call main u] σ_s) ∧
    (* convergent case (for main thread) *)
    (∀ v_t T_t σ_t' I, pool_steps p_t [of_call main u] σ_t I (of_val v_t :: T_t) σ_t' →
      ∃ v_s T_s σ_s' J, pool_steps p_s [of_call main u] σ_s J (of_val v_s :: T_s) σ_s' ∧
        O v_t v_s) ∧
    (* safety *)
    (safe p_t (of_call main u) σ_t).

  (** External function call event: fname + arg + ret. Values inside are not ptr, see has_beh *)
  Record ext_event := ExtEvent {
    ee_fn  : string;
    ee_arg : val Λ;
    ee_ret : val Λ;
  }.

  Definition trace := list ext_event.

  (** Behaviors carry a trace. *)
  Inductive beh_ext :=
  | BehReturn (v : val Λ) (tr : trace)
  | BehDiverge (tr : trace)
  | BehUndefined (tr : trace).

  Definition beh_ext_prepend (ev : ext_event) (b : beh_ext) : beh_ext :=
    match b with
    | BehReturn v tr => BehReturn v (ev :: tr)
    | BehDiverge tr => BehDiverge (ev :: tr)
    | BehUndefined tr => BehUndefined (ev :: tr)
    end.

  Definition EvRel (ev_t ev_s : ext_event) : Prop :=
    ee_fn ev_t = ee_fn ev_s ∧
    ee_arg ev_t = ee_arg ev_s ∧
    ee_ret ev_t = ee_ret ev_s.
  Definition TraceRel : trace → trace → Prop := Forall2 EvRel.
  Lemma trace_rel_reflexive tr : TraceRel tr tr.
  Proof. 
    induction tr as [|ev tr' IH].  
    {
      constructor; auto.
    }
    {
      constructor.
      + unfold EvRel. auto.
      + apply IH. 
    }
  Qed.
  Lemma trace_rel_empty tr : TraceRel [] tr -> tr = [].
  Proof. 
    induction tr as [|ev tr' IH].  
    {
      constructor; auto.
    }
    {
      inversion 1. 
    }
  Qed.

  Inductive beh_ext_ref : beh_ext → beh_ext → Prop :=
  | ObsBehExtVal (v_t v_s : val Λ) tr_t tr_s :
      O v_t v_s → TraceRel tr_t tr_s →
      beh_ext_ref (BehReturn v_t tr_t) (BehReturn v_s tr_s)
  | ObsBehExtDiv tr_t tr_s :
      TraceRel tr_t tr_s →
      beh_ext_ref (BehDiverge tr_t) (BehDiverge tr_s)
  | ObsBehUndefined b tr_s :
      beh_ext_ref b (BehUndefined tr_s).

  (** Extended threadpool behavior.

      It mirrors [behavior.has_beh] but adds an [External] case that:
      - finds a thread [i] whose current expression [fill K e] is at an external boundary,
      - lets the environment pick a return value [ret],
      - resumes with [after_external' (Some ret) ... = Some e'],
      - records the event, and continues.
  *)
  Inductive has_beh (p : prog Λ) : tpool Λ → state Λ → beh_ext → Prop :=
  | HasBehStuck T σ tr :
      stuck_pool p T σ →
      has_beh p T σ (BehUndefined tr)
  | HasBehDiv T σ tr :
      fair_div p T σ →
      has_beh p T σ (BehDiverge tr)
  | HasBehRet v T σ tr :
      has_beh p (of_val v :: T) σ (BehReturn v tr)
  | HasBehStep T σ i T' σ' b :
      has_beh p T' σ' b →
      pool_step p T σ i T' σ' →
      has_beh p T σ b
  | HasBehExt T σ i K e fn arg ret T' b :
      T !! i = Some (fill K e) /\ to_call e = Some (fn, arg) /\ p !! fn = None 
      /\ non_pointer arg /\ non_pointer ret /\ after_external ret fn arg →
      T' = <[i := fill K (of_val ret)]> T →
      (* σ of current module does not change after external call *)
      has_beh p T' σ b →
      has_beh p T σ (beh_ext_prepend (ExtEvent fn arg ret) b).

  (** analogous to [behavior.prog_ref_alt]) *)
  Definition prog_ref_alt (p_t p_s : prog Λ) :=
    ∀ σ_t σ_s b_t,
      I σ_t σ_s →
      has_beh p_t [of_call main u] σ_t b_t →
      ∃ b_s, has_beh p_s [of_call main u] σ_s b_s ∧ beh_ext_ref b_t b_s.

  (** * [Classical] proof of equivalence of the two notions of behavior. *)
  Lemma has_beh_ub p T σ tr:
    has_beh p T σ (BehUndefined tr) ↔ pool_reach_stuck p T σ.
  Proof.
    split.
    - remember (BehUndefined tr) as b. 
      induction 1 as [| | |??????? IH|????????????? IH].
      * (* HasBehStuck *)
        exists T, σ, []. split; last done. constructor.
      * done. * done.
      * subst. specialize (IH eq_refl).
        eapply pool_steps_reach_stuck; last done.
        eapply pool_steps_single. done.
      * destruct tr as [|ev' tr'].
        + destruct b in Heqb.
          -- discriminate Heqb.
          -- discriminate Heqb.
          -- simpl in Heqb. inversion Heqb.
        + (* tr = ev' :: tr' *)
          admit. 
    - admit.
  Admitted.

  Lemma has_beh_div p T σ tr :
    has_beh p T σ (BehDiverge tr) ↔ fair_div p T σ.
  Proof.
    split.
    - remember (BehDiverge tr) as b. induction 1 as [???? | | |??????? IH|????????????? IH]; try done.
      + apply IH in Heqb. eapply fair_div_step; eauto.
      + admit.  
    - intros. constructor. done.
  Admitted.

  Lemma has_beh_ret p T σ v tr :
    has_beh p T σ (BehReturn v tr) ↔
    ∃ T' σ' I, pool_steps p T σ I (of_val v :: T') σ'.
  Proof.
  Admitted.

  (** Need classical logic for this. Alternatively, we could require decidability of reduction. *)
  Lemma not_pool_reach_stuck_pool_safe p T σ :
    ¬ pool_reach_stuck p T σ → pool_safe (Λ := Λ) p T σ.
  Proof.
    intros Hn T' σ' J Hsteps e i Hlookup.
    destruct (to_val e) as [v | ] eqn:Hval.
    { left. rewrite Hval. eauto. }
    right. destruct (classic (reducible p e σ')) as [Hred | Hnred]; first done.
    contradict Hn. exists T', σ', J. split; first done.
    exists e, i. split; first done. split; first done.
    by apply not_reducible.
  Qed.


  Lemma prog_ref_to_alt p_t p_s :
    prog_ref p_t p_s → prog_ref_alt p_t p_s.
  Proof.
    intros HB σ_t σ_s b_t HI Ht. destruct b_t.
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { exists (BehUndefined tr). split; last by constructor.
        apply has_beh_ub. done. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      apply has_beh_ret in Ht as (T_t' & σ_t' & J_t & Hsteps_t).
      destruct (Hret _ _ _ _ Hsteps_t) as (v_s' & T_s' & σ_s' & J_s & Hsteps_s & HO).
      exists (BehReturn v_s' tr). split.
      + apply has_beh_ret. eauto.
      + constructor; eauto. apply trace_rel_reflexive.
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { exists (BehUndefined tr). split; last by constructor.
        apply has_beh_ub. done. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      exists (BehDiverge tr). split.
      + apply has_beh_div. apply Hdiv. apply has_beh_div with (p:=p_t) (T:=[of_call main u]) (σ:=σ_t) (tr:=tr). done.
      + constructor. apply trace_rel_reflexive. 
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { exists (BehUndefined tr). split; last by constructor.
        apply has_beh_ub. done. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      exfalso. apply has_beh_ub in Ht.
      eapply pool_reach_stuck_not_safe. 
      + apply Ht. 
      + done.
  Qed.

  Lemma prog_ref_from_alt p_t p_s :
    prog_ref_alt p_t p_s → prog_ref p_t p_s.
  Proof.
    intros HB σ_t σ_s HI Hsafe.
    split; last split.
    - intros Hdiv.
      destruct (HB _ _ (BehDiverge []) HI) as (b_s & Hbeh_s & Hrel).
      { apply has_beh_div. eauto. }
      inversion Hrel.
      + apply has_beh_div with (p:=p_s) (T:=[of_call main u]) (σ:=σ_s) (tr:=[]).
        pose proof (trace_rel_empty _ H0) as Hempty; subst. done.
      + assert (HnoUB : ¬ has_beh p_s [of_call main u] σ_s (BehUndefined tr_s)).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
        subst. apply HnoUB in Hbeh_s. contradiction.
    - intros v_t T_t σ_t' J_t Hsteps.
      destruct (HB _ _ (BehReturn v_t []) HI) as (b_s & Hbeh_s & Hrel).
      { apply has_beh_ret. eauto. }
      inversion Hrel; simplify_eq.
      + apply has_beh_ret in Hbeh_s. naive_solver.
      + assert (HnoUB : ¬ has_beh p_s [of_call main u] σ_s (BehUndefined tr_s)).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
        subst. apply HnoUB in Hbeh_s. contradiction.
    - destruct (classic (safe p_t (of_call main u) σ_t)) as [ | Hnsafe]; first done.
      destruct (HB _ _ (BehUndefined []) HI) as (b_s & Hbeh_s & Hrel).
      { apply has_beh_ub. apply NNPP. intros Hnreach%not_pool_reach_stuck_pool_safe. done. }
      inversion Hrel; simplify_eq. 
      assert (HnoUB : ¬ has_beh p_s [of_call main u] σ_s (BehUndefined tr_s)).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
      done.
  Qed.


  Lemma prog_ref_equiv p_t p_s :
    prog_ref p_t p_s ↔ prog_ref_alt p_t p_s.
  Proof.
    split; eauto using prog_ref_to_alt, prog_ref_from_alt.
  Qed.

  Lemma prog_ref_refl :
    (∀ σ1 σ2, I σ1 σ2 → σ1 = σ2) →
    Reflexive O →
    Reflexive prog_ref.
  Proof.
    intros HI_eq HO_refl p σ_t σ_s Hinit Hsafe.
    specialize (HI_eq _ _ Hinit) as ->.
    split_and!.
    - done.
    - intros ?????. eexists _, _, _, _. split; first done.
      apply HO_refl.
    - done.
  Qed.

  Lemma prog_ref_trans :
    (∀ σ1 σ2, I σ1 σ2 → σ1 = σ2) →
    Transitive O →
    Transitive prog_ref.
  Proof.
    intros HI_eq HO_trans p1 p2 p3 H1 H2 σ1 σ3 HI Hsafe3.
    specialize (HI_eq _ _ HI) as <-.
    specialize (H2 σ1 σ1 HI Hsafe3) as (Hdiv23 & Hterm23 & Hsafe2).
    specialize (H1 σ1 σ1 HI Hsafe2) as (Hdiv12 & Hterm12 & Hsafe1).
    split_and!.
    - eauto.
    - intros ???? (? & ? & ? & ? & Hsteps & ?)%Hterm12.
      apply Hterm23 in Hsteps as (? & ? & ? & ? & ? & ?).
      eexists _, _, _, _. split; first done.
      etrans; done.
    - done.
  Qed.

End beh.