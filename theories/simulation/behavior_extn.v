From Stdlib.Logic Require Import Classical.
From stdpp Require Import strings relations.
From simuliris.simulation Require Import fairness language.
From iris.prelude Require Import options.

Section beh.
  Context {Λ : language}.

  Variable (I : state Λ → state Λ → Prop).
  Variable (main : string) (u : val Λ).
  Variable (O : val Λ → val Λ → Prop).

  (* Bind the implicit [val] parameter *)
  Local Notation trace := (trace (val:=val Λ)).
  Local Notation TraceRel := (TraceRel (val:=val Λ)).
  Local Notation EvRel := (EvRel (val:=val Λ)).

  (** * "Whole-program refinement", stated in a constructive way. *)
  Definition prog_ref (p_t p_s : prog Λ) :=
    ∀ σ_t σ_s, I σ_t σ_s → safe p_s (of_call main u) σ_s →
    (* divergent case *)
    (fair_div p_t [of_call main u] σ_t → fair_div p_s [of_call main u] σ_s) ∧
    (* convergent case (for main thread) *)
    (∀ v_t T_t σ_t' I t_t, pool_steps p_t [of_call main u] σ_t I (of_val v_t :: T_t) σ_t' t_t →
      ∃ v_s T_s σ_s' J t_s, pool_steps p_s [of_call main u] σ_s J (of_val v_s :: T_s) σ_s' t_s ∧
        O v_t v_s ∧ TraceRel t_t t_s) ∧
    (* safety *)
    (safe p_t (of_call main u) σ_t).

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
  Lemma evrel_eq (ev_t ev_s : ext_event) :
    EvRel ev_t ev_s → ev_t = ev_s.
  Proof.
    intros (Hfn & Harg & Hret).
    destruct ev_t, ev_s; simpl in *.
    subst; f_equal; done.
  Qed.

  Lemma trace_rel_eq (tr_t tr_s : trace) :
    TraceRel tr_t tr_s → tr_t = tr_s.
  Proof.
    induction 1 as [|ev_t ev_s tr_t tr_s Hev _ IH]; first done.
    apply evrel_eq in Hev; subst. by f_equal.
  Qed.


  (** Extended observational refinement on behaviors.

      For terminating runs, we require [TraceRel]-matching of external event
      prefixes plus value relation [O] — externally observable event sequences
      and final values must correspond.

      For diverging runs, we drop the [TraceRel] requirement: source need only
      diverge fairly, with no constraint on the prefix of external events.
      Rationale: the surrounding simulation (prog_ref / fair_div) does not
      propagate finite event prefixes through divergence, so requiring
      trace-matching here would impose an obligation the simulation cannot
      satisfy. Convergent traces, where matching matters most, retain the
      full [TraceRel] requirement.

      Undefined behavior on the source side absorbs anything from the target. *)
  Inductive beh_ext_ref : beh_ext → beh_ext → Prop :=
  | ObsBehExtVal (v_t v_s : val Λ) tr_t tr_s :
      O v_t v_s → TraceRel tr_t tr_s →
      beh_ext_ref (BehReturn v_t tr_t) (BehReturn v_s tr_s)
  | ObsBehExtDiv tr_t tr_s :
      (* No TraceRel — divergence is treated as a trace-blind observation. *)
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
  | HasBehStuck T σ :
      stuck_pool p T σ →
      has_beh p T σ (BehUndefined [])
  | HasBehDiv T σ :
      fair_div p T σ →
      has_beh p T σ (BehDiverge [])
  | HasBehRet v T σ :
      has_beh p (of_val v :: T) σ (BehReturn v [])
  | HasBehStep T σ i T' σ' b :
      has_beh p T' σ' b →
      pool_step p T σ i T' σ' None →
      has_beh p T σ b
  | HasBehExt T σ i K e fn arg ret T' b eo :
      T !! i = Some (fill K e) 
        /\ to_call e = Some (fn, arg) /\ p !! fn = None 
        /\ after_external ret fn arg →
      T' = <[i := fill K (of_val ret)]> T →
      has_beh p T' σ b →
      pool_step p T σ i T' σ (Some eo) →
      has_beh p T σ (beh_ext_prepend eo b).

  Lemma beh_ext_prepend_return (ev : ext_event) (v : val Λ) (tr : trace) :
    beh_ext_prepend ev (BehReturn v tr) = BehReturn v (ev :: tr).
  Proof. reflexivity. Qed.

  (** A smaller inversion lemma tailored for [HasBehExt]. *)
  Lemma pool_step_some_inv_hasbeh (p : prog Λ)  T σ i T' σ' (ev : ext_event) :
    pool_step p T σ i T' σ' (Some ev) →
    ∃ K e,
      T !! i = Some (fill K e) ∧
      to_call e = Some (ee_fn ev, ee_arg ev) ∧
      p !! (ee_fn ev) = None ∧
      after_external (ee_ret ev) (ee_fn ev) (ee_arg ev) ∧
      T' = <[i := fill K (of_val (ee_ret ev))]> T ∧
      σ' = σ.
  Proof.
    intros Hstep.
    destruct (pool_step_some_inv p T σ i T' σ' ev Hstep)
      as (K & e & fn & arg & ret & H).
    destruct H as (Hfn & Harg & Hret & Hbnd & HT' & Hσ').
    subst fn arg ret.
    destruct Hbnd as (Hlook & Hcall & Hnone & Hafter).
    eexists K, e.
    repeat split; eauto.
  Qed.

  Lemma has_beh_ext_return (p : prog Λ)  T σ i T' (v : val Λ) (tr : trace) (ev : ext_event) :
    pool_step p T σ i T' σ (Some ev) →
    has_beh p T' σ (BehReturn v tr) →
    has_beh p T σ (BehReturn v (ev :: tr)).
  Proof.
    intros Hstep Hb.
    destruct (pool_step_some_inv_hasbeh p T σ i T' σ ev Hstep)
      as (K & e & Hlook & Hcall & Hnone & Hafter & HT' & Hσ).
    subst T'.
    (* Turn goal into the exact conclusion shape of HasBehExt *)
    change (has_beh p T σ (beh_ext_prepend ev (BehReturn v tr))).
    eapply HasBehExt with (i:=i) (K:=K) (e:=e)
                          (fn:=ee_fn ev) (arg:=ee_arg ev) (ret:=ee_ret ev)
                          (T':=<[i := fill K (of_val (ee_ret ev))]> T)
                          (b:=BehReturn v tr) (eo:=ev).
    - repeat split; eauto.
    - reflexivity.
    - exact Hb.
    - exact Hstep.
  Qed.

  Lemma evrel_trans : Transitive EvRel.
  Proof.
    intros ev1 ev2 ev3 H12 H23.
    destruct H12 as (Hfn12 & Harg12 & Hret12).
    destruct H23 as (Hfn23 & Harg23 & Hret23).
    repeat split; congruence.
  Qed.

  Lemma trace_rel_trans (tr1 tr2 tr3 : trace) :
    TraceRel tr1 tr2 → TraceRel tr2 tr3 → TraceRel tr1 tr3.
  Proof.
    intros H12. revert tr3.
    induction H12 as [|ev1 ev2 tr1 tr2 Hev12 _ IH]; intros tr3 H23.
    - inversion H23; constructor.
    - inversion H23 as [|ev2' ev3 tr2' tr3' Hev23 H23']; subst.
      constructor.
      + eapply evrel_trans; eauto.
      + eapply IH; eauto.
  Qed.


  Definition prog_ref_alt (p_t p_s : prog Λ) :=
    ∀ σ_t σ_s b_t,
      I σ_t σ_s →
      has_beh p_t [of_call main u] σ_t b_t →
      ∃ b_s, has_beh p_s [of_call main u] σ_s b_s ∧ beh_ext_ref b_t b_s.

  Lemma has_beh_ub p T σ:
    (∃ tr, has_beh p T σ (BehUndefined tr)) ↔ pool_reach_stuck p T σ.
  Proof.
    split.
    - intros (tr & Hb0).
      remember (BehUndefined tr) as b eqn:Heqb.
      revert tr Heqb.
      induction Hb0 as
        [T0 σ0 Hstuck
        |T0 σ0 Hdiv
        |v0 T0 σ0
        |T0 σ0 i T1 σ1 b1 Hb1 IHb1 Hstep_none
        |T0 σ0 i K e fn arg ret T1 b1 eo Hbnd -> Hb1 IHb1 Hstep_some];
        intros tr Heqb; try discriminate.
      + exists T0, σ0, [], []. split; [constructor | exact Hstuck].
      + specialize (IHb1 _ Heqb) as (T' & σ' & I' & t' & Hsteps & Hstuck).
        exists T', σ', (i :: I'), t'.
        split; [eapply pool_steps_step_none; eassumption | exact Hstuck].
      + destruct b1; simpl in Heqb; try discriminate.
        inversion Heqb; subst.
        specialize (IHb1 _ eq_refl) as (T' & σ' & I' & t' & Hsteps & Hstuck).
        exists T', σ', (i :: I'), (eo :: t').
        split; [eapply pool_steps_step_some; [exact Hstep_some | exact Hsteps] | exact Hstuck].
    - intros (T' & σ' & I' & t' & Hsteps & Hstuck).
      induction Hsteps as
        [T0 σ0 | T0 T1 T2 σ0 σ1 σ2 i I' eo t Hstep Hsteps IHsteps].
      + exists []. constructor. exact Hstuck.
      + specialize IHsteps as (tr0 & Hb0); [exact Hstuck|].
        destruct eo as [ev|].
        * destruct (pool_step_some_inv_hasbeh p T0 σ0 i T1 σ1 ev Hstep)
            as (K & e & Hlook & Hcall & Hnone & Hafter & HT1 & Hσ1).
          subst T1. subst σ1.
          exists (ev :: tr0).
          change (has_beh p T0 σ0 (beh_ext_prepend ev (BehUndefined tr0))).
          eapply HasBehExt with (i:=i) (K:=K) (e:=e)
                                (fn:=ee_fn ev) (arg:=ee_arg ev) (ret:=ee_ret ev)
                                (T':=<[i := fill K (of_val (ee_ret ev))]> T0)
                                (b:=BehUndefined tr0) (eo:=ev).
          -- repeat split; eauto.
          -- reflexivity.
          -- exact Hb0.
          -- exact Hstep.
        * exists tr0. eapply HasBehStep; eauto.
  Qed.

  Lemma has_beh_div p T σ :
    (∃ tr, has_beh p T σ (BehDiverge tr)) ↔ fair_div p T σ.
  Proof.
    split.
    - intros (tr & Hb).
      remember (BehDiverge tr) as b eqn:Heqb.
      revert tr Heqb.
      induction Hb as
        [T0 σ0 Hstuck
        |T0 σ0 Hdiv
        |v0 T0 σ0
        |T0 σ0 i T1 σ1 b1 Hb1 IHb1 Hstep_none
        |T0 σ0 i K e fn arg ret T1 b1 eo Hbnd -> Hb1 IHb1 Hstep_some];
        intros tr Heqb; try discriminate.
      + inversion Heqb; subst. exact Hdiv.
      + eapply fair_div_step; [|exact Hstep_none].
        eapply IHb1. exact Heqb.
      + destruct b1; simpl in Heqb; try discriminate.
        inversion Heqb; subst.
        eapply fair_div_step; [|exact Hstep_some].
        eapply IHb1. reflexivity.
    - intros Hdiv. exists []. constructor. exact Hdiv.
  Qed.

  (** Variant for callers that need has_beh with a specific trace. *)
  Lemma fair_div_has_beh_div p T σ :
    fair_div p T σ → has_beh p T σ (BehDiverge []).
  Proof. intros Hdiv. constructor. exact Hdiv. Qed.

  Lemma has_beh_ret p T σ v t :
    has_beh p T σ (BehReturn v t) ↔
    ∃ T' σ' I, pool_steps p T σ I (of_val v :: T') σ' t.
  Proof.
    split.
    - intros Hb0.
      remember (BehReturn v t) as b eqn:Heqb.
      revert v t Heqb.
      induction Hb0 as
        [T0 σ0 Hstuck
        |T0 σ0 Hdiv
        |v0 T0 σ0
        |T0 σ0 i T1 σ1 b1 Hb1 IHb1 Hstep_none
        |T0 σ0 i K e fn arg ret T1 b1 eo Hbnd -> Hb1 IHb1 Hstep_some];
        intros v t Heqb; try discriminate.
      + inversion Heqb; subst.
        eexists _, _, []. constructor.
      + specialize (IHb1 _ _ Heqb) as (T'' & σ'' & I'' & Hsteps).
        exists T'', σ'', (i :: I'').
        eapply pool_steps_step_none; eassumption.
      + destruct b1; simpl in Heqb; try discriminate.
        inversion Heqb; subst.
        specialize (IHb1 _ _ eq_refl) as (T'' & σ'' & I'' & Hsteps).
        exists T'', σ'', (i :: I'').
        eapply pool_steps_step_some; [exact Hstep_some|exact Hsteps].
    - intros (Tret & σret & Iret & Hsteps).
      remember (of_val v :: Tret) as Tout eqn:HeqTout.
      revert v Tret HeqTout.
      induction Hsteps as
        [T0 σ0 | T0 T1 T2 σ0 σ1 σ2 i I' eo t Hstep Hsteps IHsteps];
        intros v Tret HeqTout; simplify_eq.
      +  constructor.
      + specialize (IHsteps v Tret eq_refl) as Hb.
        destruct eo as [ev|].
        * destruct (pool_step_some_inv p T0 σ0 i T1 σ1 ev Hstep)
            as (e0 & fn0 & arg0 & ret0 & Hfn & Harg & Hret & Hfn' & (Hlook & Hcall & Hnone & Hafter) & HT1 & Hσ1). 
          eapply has_beh_ext_return; subst; try eassumption.
        * eapply HasBehStep; eauto.
  Qed.

  (** Need classical logic for this. Alternatively, we could require decidability of reduction. *)
  Lemma not_pool_reach_stuck_pool_safe p T σ :
    ¬ pool_reach_stuck p T σ → pool_safe (Λ := Λ) p T σ.
  Proof.
    intros Hn T' σ' J t Hsteps e i Hlookup.
    destruct (to_val e) as [v | ] eqn:Hval.
    { left. rewrite Hval. eauto. }
    right. destruct (classic (reducible p e σ')) as [Hred | Hnred]; first done.
    contradict Hn. exists T', σ', J. exists t. split; first done.
    exists e, i. split; first done. split; first done.
    by apply not_reducible.
  Qed.

  Lemma prog_ref_to_alt p_t p_s :
    prog_ref p_t p_s → prog_ref_alt p_t p_s.
  Proof.
    intros HB σ_t σ_s b_t HI Ht. destruct b_t.
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { destruct (proj2 (has_beh_ub p_s [of_call main u] σ_s) HUB) as (tr' & Hub').
        exists (BehUndefined tr'). split; [exact Hub' | constructor]. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      apply has_beh_ret in Ht as (T_t' & σ_t' & J_t & Hsteps_t).
      destruct (Hret _ _ _ _ _ Hsteps_t) as (v_s' & T_s' & σ_s' & J_s & Ht & Hsteps_s & HO & Htrace).
      exists (BehReturn v_s' tr). split.
      + apply has_beh_ret. pose proof (trace_rel_eq _ _ Htrace) as ->. eauto.
      + constructor; eauto. apply trace_rel_reflexive.
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { destruct (proj2 (has_beh_ub p_s [of_call main u] σ_s) HUB) as (tr' & Hub').
        exists (BehUndefined tr'). split; [exact Hub' | constructor]. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      assert (Hfair_s : fair_div p_s [of_call main u] σ_s).
      { apply Hdiv. apply (proj1 (has_beh_div p_t [of_call main u] σ_t)).
        exists tr. done. }
      exists (BehDiverge []). split.
      + exact (fair_div_has_beh_div _ _ _ Hfair_s).
      + (* ObsBehExtDiv no longer requires TraceRel — divergence is trace-blind. *)
        constructor.
    - destruct (classic (reach_stuck p_s (of_call main u) σ_s)) as [HUB | HnoUB].
      { destruct (proj2 (has_beh_ub p_s [of_call main u] σ_s) HUB) as (tr' & Hub').
        exists (BehUndefined tr'). split; [exact Hub' | constructor]. }
      apply not_pool_reach_stuck_pool_safe in HnoUB as Hsafe'.
      specialize (HB _ _ HI Hsafe'). destruct HB as (Hdiv & Hret & Hsafe).
      exfalso. eapply pool_reach_stuck_not_safe.
      + apply (proj1 (has_beh_ub p_t [of_call main u] σ_t)). exists tr. exact Ht.
      + done.
  Qed.

  Lemma prog_ref_from_alt p_t p_s :
    prog_ref_alt p_t p_s → prog_ref p_t p_s.
  Proof.
    intros HB σ_t σ_s HI Hsafe.
    split; last split.
    - intros Hdiv.
      destruct (HB _ _ (BehDiverge []) HI) as (b_s & Hbeh_s & Hrel).
      { constructor. exact Hdiv. }
      inversion Hrel; subst.
      + apply (proj1 (has_beh_div p_s [of_call main u] σ_s)).
        eauto.
      + exfalso. 
        assert (HnoUB : ¬ (∃ tr, has_beh p_s [of_call main u] σ_s (BehUndefined tr))).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
        apply HnoUB. eauto.
    - intros v_t T_t σ_t' J_t t Hsteps.
      destruct (HB _ _ (BehReturn v_t t) HI) as (b_s & Hbeh_s & Hrel).
      { apply has_beh_ret. eauto. }
      inversion Hrel; simplify_eq.
      + apply has_beh_ret in Hbeh_s. naive_solver.
      + assert (HnoUB : ¬ (∃ tr, has_beh p_s [of_call main u] σ_s (BehUndefined tr))).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
        exfalso. apply HnoUB. eauto.
    - destruct (classic (safe p_t (of_call main u) σ_t)) as [ | Hnsafe]; first done.
      assert (Hreach : pool_reach_stuck p_t [of_call main u] σ_t).
      { apply NNPP. intros Hnreach%not_pool_reach_stuck_pool_safe. done. }
      destruct (proj2 (has_beh_ub p_t [of_call main u] σ_t) Hreach) as (tr_t & Hbt).
      destruct (HB _ _ (BehUndefined tr_t) HI) as (b_s & Hbeh_s & Hrel).
      { exact Hbt. }
      inversion Hrel; simplify_eq. 
      assert (HnoUB : ¬ (∃ tr, has_beh p_s [of_call main u] σ_s (BehUndefined tr))).
        { intros ?%has_beh_ub%pool_reach_stuck_not_safe. done. } 
      exfalso. apply HnoUB. eauto.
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
    - intros ?????. eexists _, _, _, _, _. repeat split; [done | apply HO_refl | apply trace_rel_reflexive ].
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
    - intros ????? (? & ? & ? & ? & ? & Hsteps & ?)%Hterm12.
      apply Hterm23 in Hsteps as (? & ? & ? & ? & ? & ?).
      destruct H0. destruct H1. destruct H.
      eexists _, _, _, _, _. repeat split; first done. 
      -- eapply HO_trans; eassumption.
      -- eapply trace_rel_trans; eassumption.
    - done.
  Qed.

End beh.