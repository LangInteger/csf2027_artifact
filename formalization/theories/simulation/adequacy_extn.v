From iris.bi Require Import bi.
From iris.proofmode Require Import proofmode.
From simuliris.logic Require Import satisfiable.
From simuliris.simulation Require Import
  fairness language behavior_extn slsls closed_sim fairness_adequacy.
From iris.prelude Require Import options.
Import bi.

(* The default 'Type' does not pick up enough assumptions. *)
Set Default Proof Using "Type*".

Section meta_level_simulation.

  Context {PROP : bi}.
  Context {Λ : language}.
  Context {s : simulirisGS PROP Λ}.
  Context {PROP_bupd : BiBUpd PROP}.
  Context {PROP_affine : BiAffine PROP}.
  Context {PROP_pure_forall : BiPureForall PROP}.
  Context {PROP_pers_forall : BiPersistentlyForall PROP}.
  Context {sat: PROP → Prop} {Sat: Satisfiable sat}.
  Arguments sat _%_I.

  Context (p_t p_s: prog Λ).

  (* we pull out the simulation to a meta-level simulation,
     the set V tracks which threads are already values in both target and source *)
  Definition msim (T_t: tpool Λ) (σ_t: state Λ)  (T_s: tpool Λ) (σ_s: state Λ) (V: gset nat) :=
    sat (state_interp p_t σ_t p_s σ_s T_s ∗ ⌜∀ i, i ∈ V → ∃ v_t v_s, T_t !! i = Some (of_val v_t) ∧ T_s !! i = Some (of_val v_s)⌝ ∗ [∗ list] i↦e_t; e_s ∈ T_t;T_s, csim_expr (lift_post (ext_rel i)) i e_t e_s).

  Lemma msim_length T_t T_s σ_t σ_s V:
    msim T_t σ_t T_s σ_s V → length T_t = length T_s.
  Proof.
    intros Hsim. eapply sat_elim, sat_mono, Hsim.
    iIntros "(_ & _ & Hsims)". rewrite big_sepL2_alt.
    iDestruct "Hsims" as "[$ _]".
  Qed.

  Lemma msim_add_val (v_t: val Λ) (T_t T_s: tpool Λ) (σ_t σ_s: state Λ) i V:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some (of_val v_t) →
    ∃ T_s' σ_s' I, pool_steps p_s T_s σ_s I T_s' σ_s' [] ∧ msim T_t σ_t T_s' σ_s' (V ∪ {[i]}).
  Proof.
    intros Hsim Hsafe Hlook. eapply msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook'].
    { eapply lookup_lt_is_Some; rewrite -Hlen; eapply lookup_lt_is_Some; eauto. }
    rewrite /msim in Hsim. eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [I Hsim]; exists I.
      eapply sat_sep in Hsim as [Hdone Hsim].
      eapply sat_elim in Hdone. split; [exact Hdone|exact Hsim].
    - simpl; clear Hsim. iIntros "(SI & %Hvals & Hsims)".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as "[Hsim Hpost]"; eauto.
      rewrite csim_expr_unfold. iMod ("Hsim" with "[$SI]") as "[Val|Step]".
      + iPureIntro. by erewrite fill_empty.
      + iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI Post]".
        iDestruct "Post" as (v_t' v_s Heq1 Heq2) "Val". rewrite fill_empty.
        eapply of_val_inj in Heq1 as <-. subst e_s'.
        eapply no_forks_pool_steps in Hnfs as (I & Hpool & _); last done.
        iModIntro. iExists (<[i := (of_val v_s)]> T_s), σ_s', I.
        iSplit; first done. iFrame. iSplit.
        * iPureIntro. intros j. destruct (decide (j = i)) as [->|Hne].
          { exists v_t, v_s. split; first done.
            eapply list_lookup_insert_eq, lookup_lt_Some, Hlook'. }
          intros Hj; assert (j ∈ V) as Hj' by set_solver.
          rewrite list_lookup_insert_ne //. eauto.
        * rewrite -{2}(list_insert_id T_t i (of_val v_t)) //. iApply "Hpost".
          iApply csim_expr_base. iExists v_t, v_s. by iFrame.
      + iDestruct "Step" as "[[%Hred _]|HCall]".
        {
          destruct Hred as (e_t' & σ_t' & efs & eo & Hprim).
          exfalso. by eapply val_prim_step. 
        }
        {
          iDestruct "HCall" as (f K_t v_t0 K_s' v_s σ_s') "(%Heq & Hrest)".
          apply (f_equal to_val) in Heq.
          rewrite to_of_val in Heq. rewrite fill_not_val in Heq.
          -  discriminate Heq.
          -  rewrite /of_call. apply to_val_of_call.
        }
  Qed.

  Lemma msim_proj_val (T_t T_s: tpool Λ) (σ_t σ_s: state Λ) i V:
    i ∈ V →
    pool_safe p_s T_s σ_s →
    msim T_t σ_t T_s σ_s V →
    ∃ v_t v_s,
      T_t !! i = Some (of_val v_t) ∧
      T_s !! i = Some (of_val v_s) ∧
      sat (state_interp p_t σ_t p_s σ_s T_s ∗ ext_rel i v_t v_s).
  Proof.
    intros Hel Hsafe Hsim. rewrite /msim in Hsim. eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [v_t Hsim]; exists v_t.
      eapply sat_exists in Hsim as [v_s Hsim]; exists v_s.
      eapply sat_sep in Hsim as [Hlook1%sat_elim Hsim].
      split; first exact Hlook1.
      eapply sat_sep in Hsim as [Hlook2%sat_elim Hsim].
      split; first exact Hlook2.
      exact Hsim.
    - simpl. iIntros "(SI & %Vals & Hsims)".
      destruct (Vals i Hel) as (v_t & v_s & Hlook1 & Hlook2).
      iPoseProof (big_sepL2_insert_acc with "Hsims") as "[Hsim _]"; eauto.
      rewrite csim_expr_unfold. iMod ("Hsim" with "[$SI]") as "[Val|Step]".
      + iPureIntro. by erewrite fill_empty.
      + iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI Hpost]". rewrite fill_empty.
        iModIntro. iExists v_t, v_s.
        do 2 (iSplit; first done).
        inversion Hnfs; subst.
        * rewrite list_insert_id //. iFrame. iDestruct "Hpost" as (v_t' v_s' ->%of_val_inj ->%of_val_inj) "$".
        * exfalso. by eapply val_prim_step.
      + iDestruct "Step" as "[[%Hred _]|HCall]".
        {
          exfalso. unfold reducible in Hred. 
          destruct Hred as (e_t' & σ_t' & efs & eo & Hprim).
          by eapply val_prim_step.
        }
        {
          iDestruct "HCall" as (f K_t v_t0 K_s' v_s0 σ_s') "(%Heq & %Hpt & %Hps & %Hnfs & %Heqv & Hsi & Hcont)".
          apply (f_equal to_val) in Heq.
          rewrite to_of_val in Heq. 
          rewrite fill_not_val in Heq.
          - rewrite /of_call /= in Heq.
            discriminate Heq.
          - rewrite /of_call /=. 
            apply to_val_of_call.
        }
  Qed.

  Lemma msim_step (T_t T_t' T_s: tpool Λ) (σ_t σ_t' σ_s: state Λ) i V eo:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    pool_step p_t T_t σ_t i T_t' σ_t' eo →
    ∃ T_s' σ_s' J t,
      pool_steps p_s T_s σ_s J T_s' σ_s' t ∧
      TraceRel (match eo with None => [] | Some ev => [ev] end) t ∧
      msim T_t' σ_t' T_s' σ_s' V.
  Proof.
    intros Hsim Hsafe Hstep. eapply pool_step_iff in Hstep as Hstep'.
    destruct Hstep' as (e_t & e_t' & efs & Hprim & Hlook & Hupd).
    eapply msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook'].
    { eapply lookup_lt_is_Some; rewrite -Hlen; eapply lookup_lt_is_Some; eauto. }
    rewrite /msim in Hsim. eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [J Hsim]; exists J.
      eapply sat_exists in Hsim as [t Hsim]; exists (match eo with | Some ev => [ev] | None => [] end).
      eapply sat_sep in Hsim as [Hdone Hsim].
      eapply sat_elim in Hdone. repeat split; [exact Hdone | | exact Hsim].
      destruct eo as [ev|] eqn:Heo; apply trace_rel_reflexive.
    - simpl; clear Hsim. iIntros "(SI & %Hvals & Hsims)".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as "[Hsim Hpost]"; eauto.
      rewrite csim_expr_unfold. iMod ("Hsim" with "[$SI]") as "[Val|Step]".
      + iPureIntro. by erewrite fill_empty.
      + iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI Post]".
        iDestruct "Post" as (v_t' v_s Heq1 Heq2) "Val".
        subst e_t. exfalso. by eapply val_prim_step.
      + iDestruct "Step" as "[[_ Step]|Call]".
        {
          iMod ("Step" with "[//]") as "[%Heot [(-> & SI & Hsim) | NoStutter]]".
          * iModIntro. iExists T_s, σ_s, [], [].
            iSplitR. 
            { iPureIntro. rewrite Heot. constructor. }
            iFrame. rewrite Hupd right_id. iSplit.
            { iPureIntro. intros j Hj. eapply Hvals in Hj as (v_t & v_s & Hlook1 & Hlook2).
              exists v_t, v_s. split; last done. eapply pool_step_value_preservation, Hlook1.
              rewrite Hupd right_id in Hstep. done. }
            iSpecialize ("Hpost" $! e_t' e_s with "Hsim").
            rewrite (list_insert_id T_s) //.
          * iDestruct "NoStutter" as (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim')  "(SI & Hsim & Hforks)".
            rewrite fill_empty.
            eapply no_forks_then_prim_step_pool_steps in Hnfs as (J & Hsteps & _); eauto.
            iModIntro. iExists (<[i:=e_s'']> T_s ++ efs_s), σ_s'', J, []; iSplitR.
            { rewrite Heot. iPureIntro. simpl in *. auto. }
            iFrame. iSplitR.
            { iPureIntro. intros j Hj. eapply Hvals in Hj as (v_t & v_s & Hlook1 & Hlook2).
              exists v_t, v_s. split; eauto using pool_step_value_preservation, pool_steps_value_preservation. }
            iSpecialize ("Hpost" $! e_t' e_s'' with "Hsim").
            rewrite Hupd. iApply (big_sepL2_app with "Hpost [Hforks]").
            by rewrite length_insert Hlen. 
        }
        {
          iDestruct "Call" as (f K_t_ v_t_ K_s' v_s_ σ_s_call) 
              "(%Heq_et & %Hpt_f & %Hps_f & %Hnfs & %Heq_v & Hsi & Hcont)".
          subst e_t. subst v_t_.

          eapply prim_step_call_inv in Hprim as
            [(fn & Hpt_some & Het_t' & -> & -> & ->)
            |(Hpt_none & vret_t & Haft_t & Het_t' & -> & -> & Heo)].
          { rewrite Hpt_some in Hpt_f. discriminate. }
          clear Hpt_none.
          iDestruct ("Hcont" $! vret_t with "[%]") as (vret_s) "(%Haft_s & %Heq_ret & Hsim_post)"; first done.
          subst vret_s.

          set (ev := ExtEvent f v_s_ vret_t).
          have Hprim_s : prim_step p_s (fill K_s' (of_call f v_s_)) σ_s_call (fill K_s' (of_val vret_t)) σ_s_call [] (Some ev).
          { apply Prim_step'. eapply call_base_step_intro_no_body; done. }
          eapply (no_forks_then_prim_step_pool_steps T_s i p_s e_s σ_s
            (fill K_s' (of_call f v_s_)) σ_s_call
            (fill K_s' (of_val vret_t)) σ_s_call [] (Some ev))
            in Hnfs as (J & Hsteps_src & HJset); [|exact Hprim_s|exact Hlook'].
          
          iModIntro.
          
          iExists (<[i := fill K_s' (of_val vret_t)]> T_s), σ_s_call, J, (match eo with | Some ev => [ev] | None => [] end).
          iSplitR.
          { iPureIntro.
            subst ev.
            rewrite app_nil_r in Hsteps_src.
            simpl in Hsteps_src.
            rewrite Heo.
            exact Hsteps_src.
          }
          
          iSplitL "Hsi".
          { 
            assert (fill empty_ectx (fill K_s' (of_call f v_s_)) = fill K_s' (of_call f v_s_)) as -> by (rewrite fill_empty; done).
            pose proof (state_interp_pure_prim_step p_t σ_t p_s σ_s_call
              (fill K_s' (of_call f v_s_)) (<[i:=fill K_s' (of_call f v_s_)]> T_s) i
              (fill K_s' (of_val vret_t)) eo) as Hsim_step.
            assert (<[i:=fill K_s' (of_call f v_s_)]> T_s !! i = Some (fill K_s' (of_call f v_s_))) as Hlook''. { apply list_lookup_insert_eq. apply lookup_lt_is_Some_1. exists e_s. exact Hlook'. }
            have Hprim_any :
              ∀ σ_s0 : state Λ,
                prim_step p_s (fill K_s' (of_call f v_s_)) σ_s0
                            (fill K_s' (of_val vret_t)) σ_s0 [] eo.
            {
              intro σ_s0.
              rewrite Heo.
              apply Prim_step'.
              eapply call_base_step_intro_no_body; eauto.
            }
            pose proof (Hsim_step Hlook'' Hprim_any) as Hsim_step.
            assert ((<[i:=fill K_s' (of_val vret_t)]> 
              (<[i:=fill K_s' (of_call f v_s_)]> T_s)) = (<[i:=fill K_s' (of_val vret_t)]> T_s)) as <-. {
              apply list_insert_insert_eq.
            }
            iPoseProof Hsim_step as "Hsim_step".
            iApply ("Hsim_step" with "Hsi") .
          }
          iSplit.
          { iPureIntro. intros j Hj.
            eapply Hvals in Hj as (v_t & v_s & Hlook1 & Hlook2).
            exists v_t, v_s. split.
            - eauto using pool_step_value_preservation.
            - assert ((<[i:=fill K_s' (of_val vret_t)]> T_s) = (<[i:=fill K_s' (of_val vret_t)]> T_s) ++ []) as ->. { rewrite app_nil_r. done. }
              eapply pool_steps_value_preservation; eauto.
          }
          iSpecialize ("Hpost" $! (fill K_t_ (of_val vret_t)) (fill K_s' (of_val vret_t)) with "Hsim_post").
          rewrite Hupd.
          rewrite Het_t'.
        
          assert ((<[i:=fill K_t_ (of_class (ExprVal vret_t))]> T_t ++ []) = (<[i:=fill K_t_ (of_val vret_t)]> T_t)) as ->. {
            rewrite app_nil_r. done.
          }
          rewrite -(list_insert_id T_s i e_s) //.
        }
  Qed.

  Lemma msim_not_stuck (T_t T_s: tpool Λ) (σ_t σ_s: state Λ) V i e_t :
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    not_stuck p_t e_t σ_t.
  Proof.
    intros Hsim Hsafe Hlook. eapply sat_elim, sat_bupd, sat_mono, Hsim.
    eapply msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook'].
    { eapply lookup_lt_is_Some; rewrite -Hlen; eapply lookup_lt_is_Some; eauto. }
    iIntros "(SI & _ & Hsims)".
    iPoseProof (big_sepL2_insert_acc with "Hsims") as "[Hsim Hpost]"; eauto.
    rewrite csim_expr_unfold. iMod ("Hsim" with "[$SI]") as "[Val|Step]".
    + iPureIntro. by erewrite fill_empty.
    + iDestruct "Val" as (e_s' σ_s' Hnfs) "[SI Post]".
      iDestruct "Post" as (v_t' v_s Heq1 Heq2) "Val".
      iModIntro. iPureIntro. left.
      rewrite Heq1 to_of_val. naive_solver.
    + iDestruct "Step" as "[[%Hred _] | HCall]".
      { iModIntro. iPureIntro. by right. }
      { 
        iDestruct "HCall" as (f K_t v_t0 K_s' v_s0 σ_s') "(%Heq & %Hpt & %Hps & %Hnfs & %Heqv & Hsi & Hcont)".
        (* destruct Hextpre as (vret_t & Haft). *)
        iModIntro. iPureIntro. right.
        unfold reducible.
        eapply no_forks_pool_steps in Hnfs as (I & HHH & _); eauto.
        eapply (pool_safe_call_in_prg) in Hsafe as [(fname & Hsomefunc) | (_ & (vret_t & Hafterext))].
        - setoid_rewrite Hps in Hsomefunc. discriminate Hsomefunc.
        -  
        eexists (fill K_t (of_val vret_t)), σ_t, ([] : list (expr Λ)),
                (Some (ExtEvent f v_t0 vret_t)).
        rewrite Heq.
        eapply fill_prim_step.
        eapply base_prim_step.
        eapply call_base_step_intro_no_body; eauto.
        - eauto.
        - rewrite Heqv. apply list_lookup_insert_eq. eapply lookup_lt_Some. eauto.
      }
  Qed.

  Lemma msim_sim_pool T_t σ_t T_s σ_s V:
    msim T_t σ_t T_s σ_s V →
    sat (state_interp p_t σ_t p_s σ_s T_s ∗ sim_pool (zip T_t T_s)).
  Proof.
    intros Hsim.
    eapply sat_mono, Hsim. iIntros "($ & _ & Hsims)".
    rewrite big_sepL2_alt. iDestruct "Hsims" as "[_ Hsims]".
    iApply csim_expr_to_pool. done.
  Qed.
 
  (* derived lemmas *)
  Lemma msim_steps T_t T_s σ_t σ_s T_t' σ_t' I V t_t:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    pool_steps p_t T_t σ_t I T_t' σ_t' t_t →
    ∃ T_s' σ_s' J t_s,
      pool_steps p_s T_s σ_s J T_s' σ_s' t_s ∧
      TraceRel t_t t_s ∧
      msim T_t' σ_t' T_s' σ_s' V.
  Proof.
    intros Hsim Hsafe; induction 1 as [T_t σ_t|T_t T_t' T_t'' σ_t σ_t' σ_t'' i I eo t1 Hstep Hsteps IH] in T_s, σ_s, Hsim, Hsafe.
    - exists T_s, σ_s, [], []. repeat split; eauto.
       + apply Pool_steps_refl.
       + apply trace_rel_reflexive.
    - eapply msim_step in Hstep as (T_s' & σ_s' & J1 & t2 & Hsteps_src & Htracerel & Hsim'); [|by eauto..].
      eapply IH in Hsim' as (T_s'' & σ_s'' & J2 & t3 & Hsteps_src' & Htracerel' & Hsim''); last by eapply pool_steps_safe.
      exists T_s'', σ_s'', (J1 ++ J2), (t2 ++ t3). repeat split; last done.
      + by eapply pool_steps_trans.
      + destruct eo as [ev|] eqn:Eqeo.
        * pose proof (trace_rel_eq _ _ Htracerel) as Heq1.
          pose proof (trace_rel_eq _ _ Htracerel') as Heq2.
          assert (ev :: t1 = [ev] ++ t1) as ->. { simpl. reflexivity. }
          subst. apply trace_rel_reflexive.
        * inversion Htracerel. simpl. auto.
  Qed.

  Lemma msim_safety T_t T_s σ_t σ_s V:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    pool_safe p_t T_t σ_t.
  Proof.
    intros Hsim Hsafe T_t' σ_t' I t Hsteps e_t i Hlook.
    eapply msim_steps in Hsteps as (T_s' & σ_s' & J & t' & Hsteps_src & Htracrel & Hsim'); [|eauto..].
    eapply msim_not_stuck; eauto using pool_steps_safe.
  Qed.

  Lemma msim_fair_divergence T_t T_s σ_t σ_s V:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    fair_div p_t T_t σ_t →
    fair_div p_s T_s σ_s.
  Proof.
    intros Hsim Hsafe Hfair.
    eapply msim_length in Hsim as Hlen.
    eapply fair_div_traditional_coind in Hfair;
    last by eapply msim_safety.
    eapply fair_div_coind_delay_iff in Hfair as [D Hfair].
    eapply msim_sim_pool in Hsim as Hpool.
    eapply fair_div_coind_traditional.
    assert (T_s = (zip T_t T_s).*2) as ->.
    { rewrite snd_zip // Hlen //. }
    eapply sim_pool_preserves_fair_termination.
    - rewrite fst_zip // Hlen //.
    - rewrite snd_zip // Hlen //.
    - rewrite snd_zip // Hlen //.
  Qed.

  Lemma msim_finish_source (T_t T_s: tpool Λ) (σ_t σ_s: state Λ) U V:
    (∀ i, i ∈ U → ∃ v_t, T_t !! i = Some (of_val v_t)) →
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    ∃ T_s' σ_s' I, pool_steps p_s T_s σ_s I T_s' σ_s' [] ∧ msim T_t σ_t T_s' σ_s' (V ∪ U).
  Proof.
    intros Hsub. revert V T_s σ_t σ_s.
    induction (set_wf U) as [U _ IH]; intros V T_s σ_t σ_s Hsim Hsafe.
    destruct (decide (U ≡ ∅)) as [->%leibniz_equiv|[i Hi]%set_choose].
    - exists T_s, σ_s, []. split; first constructor.
      by replace (V ∪ ∅) with V by set_solver.
    - eapply Hsub in Hi as Hx; destruct Hx as [v_t Hlook].
      eapply msim_add_val in Hsim as (T_s' & σ_s' & I & Hsteps & Hsim); [|eauto..].
      eapply (IH (U ∖ {[i]})) in Hsim as (T_s'' & σ_s'' & J & Hsteps'' & Hsim); first last.
      + by eapply pool_steps_safe.
      + set_solver.
      + set_solver.
      + exists T_s'', σ_s'', (I ++ J). assert ([] = [] ++ []) as ->. { auto. } 
        split; first by eapply pool_steps_trans.
        revert Hsim.
        replace (V ∪ {[i]} ∪ (U ∖ {[i]})) with (V ∪ U); first done.
        eapply leibniz_equiv. rewrite -union_assoc. f_equiv.
        rewrite union_comm difference_union. set_solver.
  Qed.

  Lemma msim_return T_t T_t' T_s σ_t σ_s σ_t' I V t_t:
    msim T_t σ_t T_s σ_s V →
    pool_safe p_s T_s σ_s →
    pool_steps p_t T_t σ_t I T_t' σ_t' t_t →
    ∃ T_s' σ_s' J U t_s,
      pool_steps p_s T_s σ_s J T_s' σ_s' t_s ∧
      TraceRel t_t t_s ∧
      msim T_t' σ_t' T_s' σ_s' U ∧
      (∀ i v_t, T_t' !! i = Some (of_val v_t) →
      ∃ v_s, T_s' !! i = Some (of_val v_s) ∧ sat (state_interp p_t σ_t' p_s σ_s' T_s' ∗ ext_rel i v_t v_s)).
  Proof.
    (* first we exectute the simulation to v_t *)
    intros Hsim Hstuck Htgt; eapply msim_steps in Hsim as (T_s' & σ_s' & J1 & t_1 & Hsrc & Htracerel & Hsim); [|eauto..].
    (* then we add finish all the threads where the target has been evaluated to a value *)
    eapply (msim_finish_source _ _ _ _ (threads T_t' ∖ active_threads T_t')) in Hsim
      as (T_s'' & σ_s'' & J2 & Hsrc' & Hsim); first last.
    - by eapply pool_steps_safe.
    - intros i [Ht Hact]%elem_of_difference.
      eapply threads_spec in Ht as [e Hlook].
      destruct (to_val e) as [v_t|] eqn: He.
      + eapply of_to_val in He. exists v_t. by subst.
      + exfalso. eapply Hact, active_threads_spec; eauto.
    - exists T_s'', σ_s'', (J1 ++ J2), (V ∪ threads T_t' ∖ active_threads T_t'), (t_1).
      assert (t_1 = t_1 ++ []) as ->. { apply app_nil_end_deprecated. } 
      repeat split; eauto using pool_steps_trans.
      { assert (t_1 ++ [] = t_1) as ->. { symmetry. apply app_nil_end_deprecated. } auto. }
      intros i v_t Hlook.
      eapply (msim_proj_val _ _ _ _ i) in Hsim as (v_t' & v_s & Hlook1 & Hlook2 & Hsat).
      3: { eapply pool_steps_safe; [done|]. by eapply pool_steps_safe. }
      { exists v_s. split; first done. rewrite Hlook1 in Hlook.
        by eapply Some_inj, of_val_inj in Hlook as ->. }
      eapply elem_of_union_r. eapply elem_of_difference.
      rewrite threads_spec active_threads_spec. split; first eauto.
      intros (e & Hlook' & Hnval). rewrite Hlook' in Hlook.
      eapply Some_inj in Hlook. rewrite Hlook in Hnval.
      rewrite to_of_val in Hnval. naive_solver.
  Qed.

End meta_level_simulation.

(** * Meta-level simulation directly over the original open fixpoint.
    This is separate from [msim], which consumes [csim_expr] and thus
    routes through the obsolete unconditional external ABI laws.  In
    particular, the same original [sim_expr] proofs for all internal
    primitives and for source stuttering are reused unchanged. *)
Section open_meta_level_simulation.
  Context {PROP : bi}.
  Context {Λ : language}.
  Context {s : simulirisGS PROP Λ}.
  Context {PROP_bupd : BiBUpd PROP}.
  Context {PROP_affine : BiAffine PROP}.
  Context {PROP_pure_forall : BiPureForall PROP}.
  Context {PROP_pers_forall : BiPersistentlyForall PROP}.
  Context {sat: PROP → Prop} {Sat: Satisfiable sat}.
  Arguments sat _%_I.
  Context (p_t p_s : prog Λ).

  Definition open_msim (T_t : tpool Λ) (σ_t : state Λ)
      (T_s : tpool Λ) (σ_s : state Λ) : Prop :=
    sat (state_interp p_t σ_t p_s σ_s T_s ∗
      [∗ list] i↦e_t; e_s ∈ T_t; T_s,
        sim_expr (lift_post (ext_rel i)) i e_t e_s).

  (** The strengthened open meta-simulation also retains the persistent
      program relation across actual target steps.  This is necessary
      for *known* calls: unlike a primitive heap step, they must look up
      matching source/target function bodies.  The guarded external
      contract is only used later at actual external events. *)
  Definition open_msim_guarded (arg_guard : val Λ → Prop)
      (T_t : tpool Λ) (σ_t : state Λ)
      (T_s : tpool Λ) (σ_s : state Λ) : Prop :=
    sat (prog_rel_guarded arg_guard p_t p_s ∗
      state_interp p_t σ_t p_s σ_s T_s ∗
      [∗ list] i↦e_t; e_s ∈ T_t; T_s,
        sim_expr (lift_post (ext_rel i)) i e_t e_s).

  Lemma open_msim_guarded_to_open arg_guard T_t σ_t T_s σ_s :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    open_msim T_t σ_t T_s σ_s.
  Proof.
    unfold open_msim_guarded, open_msim.
    intros Hsim. eapply sat_mono, Hsim.
    iIntros "(_ & SI & Hsims)".
    iFrame.
  Qed.

  (** A related singleton successor already closes an *empty*
      outstanding-thread [must_step] obligation.  It can therefore be
      used directly by the positive-progress branch of REVAL's
      reachable singleton fairness induction.  This extraction uses
      neither the legacy closed simulation nor pointer equality. *)
  Lemma open_msim_guarded_singleton_empty_must_step
      arg_guard e_t σ_t e_s σ_s D :
    open_msim_guarded arg_guard [e_t] σ_t [e_s] σ_s →
    sat (state_interp p_t σ_t p_s σ_s [e_s] ∗
      must_step (open_sim_expr_all 0)
        [(e_t, e_s)] (∅ : gset nat) D).
  Proof.
    intros Hsim.
    unfold open_msim_guarded in Hsim.
    eapply sat_mono; last exact Hsim.
    iIntros "(_ & SI & Hsims)".
    iFrame "SI".
    iApply must_step_empty.
    rewrite /open_sim_expr_all /=.
    iExact "Hsims".
  Qed.

  (** Initialize the persistent open meta-simulation directly from the
      guarded whole-program relation.  This is the entry-point counterpart
      of the generic internal-call step: the source function lookup supplies
      its matching target body and [func_rel] supplies the open simulation
      for that body.  There is no conversion to [csim_expr]. *)
  Lemma open_msim_guarded_initial_call
      arg_guard main (u_t u_s : val Λ) fn_s σ_t σ_s :
    p_s !! main = Some fn_s →
    sat (prog_rel_guarded arg_guard p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [of_call main u_s] ∗
      progs_are p_t p_s ∗ ext_rel 0 u_t u_s) →
    open_msim_guarded arg_guard
      [of_call main u_t] σ_t [of_call main u_s] σ_s.
  Proof.
    intros Hmain Hinit.
    rewrite /open_msim_guarded.
    eapply sat_mono, Hinit.
    iIntros "(#Hprog & Hstate & #Hprogs & Hunit)".
    iDestruct ("Hprog" $! main) as "[Hknown _]".
    iDestruct ("Hknown" $! fn_s Hmain) as
      (fn_t) "[%Htarget Hfn]".
    iFrame "Hprog Hstate".
    simpl. iSplit; last done.
    iApply (sim_call_inline p_t p_s u_t u_s fn_t fn_s main
      (lift_post (ext_rel 0)) 0 Htarget Hmain
      with "Hprogs Hunit").
    iIntros (v_t v_s) "Hrel".
    iApply ("Hfn" $! v_t v_s 0 with "Hrel").
  Qed.

  (** This handles *all* target steps with no external event, including
      calls to defined functions, with one proof.  [prog_rel_guarded]
      supplies the target-to-source body relation through
      [prog_rel_guarded_internal_target], and is kept persistent in
      the successor state. *)
  Lemma open_msim_guarded_internal_step
      arg_guard T_t σ_t T_s σ_s i (e_t e_t' : expr Λ)
      (σ_t' : state Λ) (efs_t : list (expr Λ)) :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t None →
    ∃ T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [] ∧
      open_msim_guarded arg_guard
        (<[i := e_t']> T_t ++ efs_t) σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hlook Hprim.
    assert (Hlen : length T_t = length T_s).
    { unfold open_msim_guarded in Hsim.
      eapply sat_elim, sat_mono, Hsim.
      iIntros "(_ & _ & Hsims)".
      rewrite big_sepL2_alt.
      iDestruct "Hsims" as "[$ _]". }
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim_guarded in Hsim.
    eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [J Hsim]; exists J.
      eapply sat_sep in Hsim as [Hsim Hdone].
      split; first by eapply sat_elim.
      exact Hsim.
    - simpl; clear Hsim.
      iIntros "(#Hprog & SI & Hsims)".
      iPoseProof (prog_rel_guarded_internal_target
        with "Hprog") as "#Hfun".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as
        "[Hsim Hpost]"; eauto.
      iMod (open_sim_internal_step p_t p_s σ_t σ_s T_s
          i e_t e_s empty_ectx e_t' σ_t' efs_t
          Hprim with "Hfun SI Hsim") as
        "[(%Hno_forks & SI & Hsim) | Hstep]".
      { by rewrite fill_empty. }
      { exact Hsafe. }
      + subst efs_t.
        iModIntro. iExists T_s, σ_s, [].
        iSplitL "Hprog SI Hsim Hpost".
        { iFrame "Hprog SI".
          iSpecialize ("Hpost" $! e_t' e_s with "Hsim").
          rewrite app_nil_r.
          rewrite (list_insert_id T_s i e_s) //. }
        iPureIntro. constructor.
      + iDestruct "Hstep" as
          (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim_s)
          "(SI & Hsim & Hforks)".
        rewrite fill_empty.
        eapply no_forks_then_prim_step_pool_steps
          in Hnfs as (J & Hsteps & _); eauto.
        iModIntro.
        iExists (<[i:=e_s'']> T_s ++ efs_s), σ_s'', J.
        iSplitL "Hprog SI Hsim Hpost Hforks".
        { iFrame "Hprog SI".
          iSpecialize ("Hpost" $! e_t' e_s'' with "Hsim").
          iApply (big_sepL2_app with "Hpost [Hforks]").
          by rewrite length_insert Hlen. }
        iPureIntro. exact Hsteps.
  Qed.

  Lemma open_msim_length T_t σ_t T_s σ_s :
    open_msim T_t σ_t T_s σ_s →
    length T_t = length T_s.
  Proof.
    intros Hsim. eapply sat_elim, sat_mono, Hsim.
    iIntros "(_ & Hsims)". rewrite big_sepL2_alt.
    iDestruct "Hsims" as "[$ _]".
  Qed.

  (** A related target thread cannot be stuck, provided any *actual*
      external call satisfies the boundary ABI guard.  Defined calls and
      ordinary instructions use the open [sim_expr] as usual; only the
      missing-function branch inspects source safety. *)
  Lemma open_msim_guarded_not_stuck
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s i e_t :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    (∀ f K v, e_t = fill K (of_call f v) →
       p_t !! f = None → arg_guard v) →
    not_stuck p_t e_t σ_t.
  Proof.
    intros Hsim Hsafe Hlook Hguard.
    pose proof (open_msim_guarded_to_open
      arg_guard T_t σ_t T_s σ_s Hsim) as Hplain.
    eapply open_msim_length in Hplain as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim_guarded in Hsim.
    eapply sat_elim, sat_bupd, sat_mono, Hsim.
    iIntros "(#Hprog & SI & Hsims)".
    iPoseProof (big_sepL2_insert_acc with "Hsims") as
      "[Hsim _]"; eauto.
    rewrite sim_expr_unfold.
    iMod ("Hsim" $! p_t σ_t p_s σ_s T_s empty_ectx
      with "[$SI]") as "[Hval | [Hstep | Hcall]]".
    { iPureIntro. split; [by rewrite fill_empty | exact Hsafe]. }
    - iDestruct "Hval" as (e_s' σ_s' Hnfs) "[SI Hpost]".
      iDestruct "Hpost" as (v_t v_s Heq_t Heq_s) "Hrel".
      iModIntro. iPureIntro. left.
      rewrite Heq_t to_of_val. eauto.
    - iDestruct "Hstep" as "[%Hred _]".
      iModIntro. iPureIntro. by right.
    - iDestruct "Hcall" as (f K_t v_t K_s' v_s σ_s')
        "(%Heq & %Hnfs & Harg & SI & Hcont)".
      destruct (p_t !! f) as [fn_t|] eqn:Htarget.
      + iModIntro. iPureIntro. right.
        unfold reducible. rewrite Heq.
        eexists (fill K_t (apply_func fn_t v_t)), σ_t, [], None.
        apply fill_prim_step, base_prim_step.
        by apply call_base_step_intro.
      + pose proof (Hguard f K_t v_t Heq Htarget) as Hfree.
        iDestruct (@guarded_external_value_eq
          PROP Λ (λ π v_t v_s, ext_rel π v_t v_s)
          arg_guard Habi i v_t v_s with "[%] Harg") as %Heq_arg.
        { exact Hfree. }
        subst v_s.
        eapply no_forks_pool_steps in Hnfs as (J & Hsteps & _);
          last exact Hlook_s.
        eapply (pool_safe_call_in_prg) in Hsafe as
          [(fn_s & Hsource) | (Hsource & (ret & Hafter))].
        * iDestruct ("Hprog" $! f) as "[Hknown _]".
          iDestruct ("Hknown" $! fn_s Hsource) as
            (fn_t) "[%Hlookup _]".
          rewrite Htarget in Hlookup. discriminate.
        * iModIntro. iPureIntro. right.
          unfold reducible. rewrite Heq.
          eexists (fill K_t (of_val ret)), σ_t, [],
            (Some (ExtEvent f v_t ret)).
          apply fill_prim_step, base_prim_step.
          by apply call_base_step_intro_no_body.
        * exact Hsteps.
        * apply list_lookup_insert_eq.
          by eapply lookup_lt_Some.
  Qed.

  (** Preserve the entire open meta-simulation on an arbitrary actual
      non-call target primitive step.  Neither the target nor source
      instructions are case-split; both the target stuttering and
      synchronized-source-step alternatives come from [sim_expr]. *)
  Lemma open_msim_noncall_step
      T_t σ_t T_s σ_s i (e_t e_t' : expr Λ)
      (σ_t' : state Λ) (efs_t : list (expr Λ)) :
    open_msim T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t None →
    (∀ f K v, e_t ≠ fill K (of_call f v)) →
    ∃ T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [] ∧
      open_msim (<[i := e_t']> T_t ++ efs_t) σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hlook Hprim Hnoncall.
    eapply open_msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim in Hsim.
    eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [J Hsim]; exists J.
      eapply sat_sep in Hsim as [Hsim Hdone].
      split; first by eapply sat_elim.
      exact Hsim.
    - simpl; clear Hsim.
      iIntros "(SI & Hsims)".
    iPoseProof (big_sepL2_insert_acc with "Hsims") as
        "[Hsim Hpost]"; eauto.
      iMod (open_sim_noncall_step p_t p_s σ_t σ_s T_s
          i e_t e_s empty_ectx e_t' σ_t' efs_t
          Hprim Hnoncall with "SI Hsim") as
        "[(%Hno_forks & SI & Hsim) | Hstep]".
      { by rewrite fill_empty. }
      { exact Hsafe. }
      + subst efs_t.
        iModIntro. iExists T_s, σ_s, [].
        iSplitL "SI Hsim Hpost".
        { iFrame "SI".
          iSpecialize ("Hpost" $! e_t' e_s with "Hsim").
          rewrite app_nil_r.
          rewrite (list_insert_id T_s i e_s) //. }
        iPureIntro. constructor.
      + iDestruct "Hstep" as
          (e_s' e_s'' σ_s' σ_s'' efs_s Hnfs Hprim_s)
          "(SI & Hsim & Hforks)".
        rewrite fill_empty.
        eapply no_forks_then_prim_step_pool_steps
          in Hnfs as (J & Hsteps & _); eauto.
        iModIntro.
        iExists (<[i:=e_s'']> T_s ++ efs_s), σ_s'', J.
        iSplitL "SI Hsim Hpost Hforks".
        { iFrame "SI".
          iSpecialize ("Hpost" $! e_t' e_s'' with "Hsim").
          iApply (big_sepL2_app with "Hpost [Hforks]").
          by rewrite length_insert Hlen. }
        iPureIntro. exact Hsteps.
  Qed.

  (** External target steps also preserve the *same* open meta-simulation.
      The caller must justify the guard for the actually reached target
      expression; unlike legacy closed adequacy there is no unconditional
      axiom about all values related by [ext_rel].  This result handles
      the source's silent prefix, matched observable event, and the
      continuation of the original open simulation in one rule. *)
  Lemma open_msim_external_step
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s i (e_t e_t' : expr Λ)
      (σ_t' : state Λ) (efs_t : list (expr Λ)) ev :
    open_msim T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t (Some ev) →
    (∀ f K v, e_t = fill K (of_call f v) →
       p_t !! f = None → arg_guard v) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    (∀ f arg ret, arg_guard arg →
       after_external ret f arg → arg_guard ret) →
    ∃ T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [ev] ∧
      open_msim (<[i := e_t']> T_t) σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hlook Hprim Hguard Hdomain Hreturns.
    eapply open_msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim in Hsim.
    eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [J Hsim]; exists J.
      eapply sat_sep in Hsim as [Hsim Hdone].
      split; first by eapply sat_elim.
      exact Hsim.
    - simpl; clear Hsim.
      iIntros "(SI & Hsims)".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as
        "[Hsim Hpost]"; eauto.
      iMod (open_sim_external_step_abi
          arg_guard Habi p_t p_s σ_t σ_s T_s
          i e_t e_s empty_ectx e_t' σ_t' efs_t ev
          Hguard Hdomain Hreturns Hprim with "SI Hsim") as
        (f K_t v_t K_s' v_s σ_s_call ret_t)
        "(%He_t & %He_t' & %Htarget & %Hnone & %Heq_arg & %Hev &
          %Hnfs & %Hafter & %Hprim_s & SI & Hsim)".
      { by rewrite fill_empty. }
      { exact Hsafe. }
      destruct Htarget as [Hσ_t' Hefs].
      subst e_t' σ_t' efs_t.
      pose proof (no_forks_then_prim_step_pool_steps
        T_s i p_s e_s σ_s
        (fill K_s' (of_call f v_s)) σ_s_call
        (fill K_s' (of_val ret_t)) σ_s_call
        [] (Some ev) Hnfs Hprim_s Hlook_s)
        as (J & Hsteps & _).
      assert (Hsteps_src :
        pool_steps p_s T_s σ_s J
          (<[i := fill K_s' (of_val ret_t)]> T_s) σ_s_call [ev]).
      { rewrite app_nil_r in Hsteps.
        simpl in Hsteps. exact Hsteps. }
      assert (Hlook_inter :
        (<[i := fill K_s' (of_call f v_s)]> T_s) !! i =
          Some (fill K_s' (of_call f v_s))).
      { apply list_lookup_insert_eq.
        by eapply lookup_lt_Some. }
      assert (Hev_s : ev = ExtEvent f v_s ret_t).
      { rewrite -Heq_arg. exact Hev. }
      assert (Hprim_any : ∀ σ,
        prim_step p_s (fill K_s' (of_call f v_s)) σ
          (fill K_s' (of_val ret_t)) σ [] (Some ev)).
      { intros σ. rewrite Hev_s.
        apply Prim_step'.
        eapply call_base_step_intro_no_body; eauto.
        destruct Hnone as [_ Hnone_s]. exact Hnone_s. }
      iEval (rewrite fill_empty) in "SI".
      iPoseProof (state_interp_pure_prim_step
          p_t σ_t p_s σ_s_call
          (fill K_s' (of_call f v_s))
          (<[i := fill K_s' (of_call f v_s)]> T_s) i
          (fill K_s' (of_val ret_t)) (Some ev)
          Hlook_inter Hprim_any with "SI") as "SI".
      iEval (rewrite list_insert_insert_eq) in "SI".
      iModIntro.
      iExists (<[i := fill K_s' (of_val ret_t)]> T_s), σ_s_call, J.
      iSplitL "SI Hsim Hpost".
      { iFrame "SI".
        iSpecialize ("Hpost" $! (fill K_t (of_val ret_t))
          (fill K_s' (of_val ret_t)) with "Hsim").
        iExact "Hpost". }
      iPureIntro. exact Hsteps_src.
  Qed.

  (** The guarded program relation survives a matched external event.
      This uses exactly the same runtime ABI proof as
      [open_msim_external_step], but keeps the persistent function
      relation available for subsequent known-function calls. *)
  Lemma open_msim_guarded_external_step
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s i (e_t e_t' : expr Λ)
      (σ_t' : state Λ) (efs_t : list (expr Λ)) ev :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some e_t →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t (Some ev) →
    (∀ f K v, e_t = fill K (of_call f v) →
       p_t !! f = None → arg_guard v) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    (∀ f arg ret, arg_guard arg →
       after_external ret f arg → arg_guard ret) →
    ∃ T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [ev] ∧
      open_msim_guarded arg_guard
        (<[i := e_t']> T_t) σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hlook Hprim Hguard Hdomain Hreturns.
    pose proof (open_msim_guarded_to_open
      arg_guard T_t σ_t T_s σ_s Hsim) as Hplain.
    eapply open_msim_length in Hplain as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim_guarded in Hsim.
    eapply sat_mono in Hsim.
    - eapply sat_bupd in Hsim.
      eapply sat_exists in Hsim as [T_s' Hsim]; exists T_s'.
      eapply sat_exists in Hsim as [σ_s' Hsim]; exists σ_s'.
      eapply sat_exists in Hsim as [J Hsim]; exists J.
      eapply sat_sep in Hsim as [Hsim Hdone].
      split; first by eapply sat_elim.
      exact Hsim.
    - simpl; clear Hsim.
      iIntros "(#Hprog & SI & Hsims)".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as
        "[Hsim Hpost]"; eauto.
      iMod (open_sim_external_step_abi
          arg_guard Habi p_t p_s σ_t σ_s T_s
          i e_t e_s empty_ectx e_t' σ_t' efs_t ev
          Hguard Hdomain Hreturns Hprim with "SI Hsim") as
        (f K_t v_t K_s' v_s σ_s_call ret_t)
        "(%He_t & %He_t' & %Htarget & %Hnone & %Heq_arg & %Hev &
          %Hnfs & %Hafter & %Hprim_s & SI & Hsim)".
      { by rewrite fill_empty. }
      { exact Hsafe. }
      destruct Htarget as [Hσ_t' Hefs].
      subst e_t' σ_t' efs_t.
      pose proof (no_forks_then_prim_step_pool_steps
        T_s i p_s e_s σ_s
        (fill K_s' (of_call f v_s)) σ_s_call
        (fill K_s' (of_val ret_t)) σ_s_call
        [] (Some ev) Hnfs Hprim_s Hlook_s)
        as (J & Hsteps & _).
      assert (Hsteps_src :
        pool_steps p_s T_s σ_s J
          (<[i := fill K_s' (of_val ret_t)]> T_s) σ_s_call [ev]).
      { rewrite app_nil_r in Hsteps.
        simpl in Hsteps. exact Hsteps. }
      assert (Hlook_inter :
        (<[i := fill K_s' (of_call f v_s)]> T_s) !! i =
          Some (fill K_s' (of_call f v_s))).
      { apply list_lookup_insert_eq.
        by eapply lookup_lt_Some. }
      assert (Hev_s : ev = ExtEvent f v_s ret_t).
      { rewrite -Heq_arg. exact Hev. }
      assert (Hprim_any : ∀ σ,
        prim_step p_s (fill K_s' (of_call f v_s)) σ
          (fill K_s' (of_val ret_t)) σ [] (Some ev)).
      { intros σ. rewrite Hev_s.
        apply Prim_step'.
        eapply call_base_step_intro_no_body; eauto.
        destruct Hnone as [_ Hnone_s]. exact Hnone_s. }
      iEval (rewrite fill_empty) in "SI".
      iPoseProof (state_interp_pure_prim_step
          p_t σ_t p_s σ_s_call
          (fill K_s' (of_call f v_s))
          (<[i := fill K_s' (of_call f v_s)]> T_s) i
          (fill K_s' (of_val ret_t)) (Some ev)
          Hlook_inter Hprim_any with "SI") as "SI".
      iEval (rewrite list_insert_insert_eq) in "SI".
      iModIntro.
      iExists (<[i := fill K_s' (of_val ret_t)]> T_s), σ_s_call, J.
      iSplitL "Hprog SI Hsim Hpost".
      { iFrame "Hprog SI".
        iSpecialize ("Hpost" $! (fill K_t (of_val ret_t))
          (fill K_s' (of_val ret_t)) with "Hsim").
        iExact "Hpost". }
      iPureIntro. exact Hsteps_src.
  Qed.

  (** Termination/return projection for the open meta-simulation.
      A target value cannot take an internal step or be a call redex.
      The existing [sim_expr] base case therefore produces the source
      silent prefix, a source return value, and its [ext_rel] proof.
      This is the observation needed for target-first convergence,
      without ever closing the open simulation. *)
  Lemma open_msim_return_value
      T_t σ_t T_s σ_s i (v_t : val Λ) :
    open_msim T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some (of_val v_t) →
    sat (∃ v_s T_s' σ_s' J,
      ⌜pool_steps p_s T_s σ_s J T_s' σ_s' [] ∧
        T_s' !! i = Some (of_val v_s)⌝ ∗
      state_interp p_t σ_t p_s σ_s' T_s' ∗
      ext_rel i v_t v_s).
  Proof.
    intros Hsim Hsafe Hlook_t.
    eapply open_msim_length in Hsim as Hlen.
    assert (is_Some (T_s !! i)) as [e_s Hlook_s].
    { eapply lookup_lt_is_Some; rewrite -Hlen;
        eapply lookup_lt_is_Some; eauto. }
    rewrite /open_msim in Hsim.
    eapply sat_bupd.
    eapply sat_mono, Hsim.
    iIntros "(SI & Hsims)".
      iPoseProof (big_sepL2_insert_acc with "Hsims") as
        "[Hsim _]"; eauto.
      rewrite sim_expr_unfold.
      iMod ("Hsim" $! p_t σ_t p_s σ_s T_s empty_ectx
            with "[$SI]") as
        "[Hbase | [Hstep | Hcall]]".
      { iPureIntro. split; [by rewrite fill_empty | exact Hsafe]. }
      + iDestruct "Hbase" as (e_s' σ_s' Hnfs) "(SI & Hpost)".
        iDestruct "Hpost" as (v_t' v_s Heq_t Heq_s) "Hval".
        apply of_val_inj in Heq_t as Heq_val.
        subst v_t' e_s'.
        eapply no_forks_pool_steps in Hnfs as (J & Hsteps & _);
          last exact Hlook_s.
        iEval (rewrite fill_empty) in "SI".
        iModIntro.
        iExists v_s, (<[i:=of_val v_s]> T_s), σ_s', J.
        iSplitR "SI Hval".
        { iPureIntro.
          split; first exact Hsteps.
          apply list_lookup_insert_eq.
          by eapply lookup_lt_Some. }
        iFrame "SI Hval".
      + iDestruct "Hstep" as "[%Hred _]".
        destruct Hred as (e_t' & σ_t' & efs_t & eo & Hprim).
        exfalso. by eapply val_prim_step.
      + iDestruct "Hcall" as
          (f K_t v_t' K_s' v_s σ_s')
          "(%He_t & _)".
        apply (f_equal to_val) in He_t.
        rewrite to_of_val in He_t.
        rewrite fill_not_val in He_t.
        * discriminate He_t.
        * rewrite /of_call. apply to_val_of_call.
  Qed.

  (** The traditional adequacy-facing formulation: move the source
      return witnesses and its actual silent execution out of [sat],
      retaining the linear state interpretation and related return
      value together inside [sat]. *)
  Lemma open_msim_return
      T_t σ_t T_s σ_s i (v_t : val Λ) :
    open_msim T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some (of_val v_t) →
    ∃ v_s T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [] ∧
      T_s' !! i = Some (of_val v_s) ∧
      sat (state_interp p_t σ_t p_s σ_s' T_s' ∗
        ext_rel i v_t v_s).
  Proof.
    intros Hsim Hsafe Hlook.
    pose proof (open_msim_return_value
      T_t σ_t T_s σ_s i v_t Hsim Hsafe Hlook) as Hret.
    eapply sat_exists in Hret as [v_s Hret]; exists v_s.
    eapply sat_exists in Hret as [T_s' Hret]; exists T_s'.
    eapply sat_exists in Hret as [σ_s' Hret]; exists σ_s'.
    eapply sat_exists in Hret as [J Hret]; exists J.
    eapply sat_sep in Hret as [Hp Hret].
    eapply sat_elim in Hp.
    destruct Hp as [Hsteps Hlook_s].
    repeat split; [exact Hsteps | exact Hlook_s | exact Hret].
  Qed.

  (** The return theorem for the strengthened invariant; it needs no
      additional assumption about the body or the external ABI. *)
  Lemma open_msim_guarded_return
      arg_guard T_t σ_t T_s σ_s i (v_t : val Λ) :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    T_t !! i = Some (of_val v_t) →
    ∃ v_s T_s' σ_s' J,
      pool_steps p_s T_s σ_s J T_s' σ_s' [] ∧
      T_s' !! i = Some (of_val v_s) ∧
      sat (state_interp p_t σ_t p_s σ_s' T_s' ∗
        ext_rel i v_t v_s).
  Proof.
    intros Hsim Hsafe Hlook.
    eapply open_msim_return; eauto.
    by eapply open_msim_guarded_to_open.
  Qed.

  (** One operational target pool step, matched by a concrete source
      execution, preserving the same strengthened meta-simulation for
      both internal and external events.  [Hguard] applies only to the
      *actual* reached target thread.  REVAL's no-fork property is
      needed solely to identify the target pool after an external step;
      the internal branch still supports arbitrary matching forks. *)
  Lemma open_msim_guarded_step
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s i T_t' σ_t' eo :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    pool_step p_t T_t σ_t i T_t' σ_t' eo →
    (∀ e_t f K v, T_t !! i = Some e_t →
      e_t = fill K (of_call f v) →
      p_t !! f = None → arg_guard v) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    (∀ f arg ret, arg_guard arg →
       after_external ret f arg → arg_guard ret) →
    (∀ e σ e' σ' efs ev,
       prim_step p_t e σ e' σ' efs (Some ev) → efs = []) →
    ∃ T_s' σ_s' J tr,
      pool_steps p_s T_s σ_s J T_s' σ_s' tr ∧
      TraceRel (match eo with None => [] | Some ev => [ev] end) tr ∧
      open_msim_guarded arg_guard T_t' σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hstep Hguard Hdomain Hreturns Hext_nofork.
    apply pool_step_iff in Hstep.
    destruct Hstep as (e_t & e_t' & efs & Hprim & Hlook & ->).
    destruct eo as [ev|].
    - assert (Hnil : efs = []) by
        (eapply Hext_nofork; exact Hprim).
      subst efs.
      destruct (open_msim_guarded_external_step
        arg_guard Habi T_t σ_t T_s σ_s i e_t e_t'
        σ_t' [] ev Hsim Hsafe Hlook Hprim
        (λ f K v Heq Hnone,
          Hguard e_t f K v Hlook Heq Hnone)
        Hdomain Hreturns) as
        (T_s' & σ_s' & J & Hsteps & Hsim').
      exists T_s', σ_s', J, [ev].
      rewrite app_nil_r.
      repeat split; [exact Hsteps | apply trace_rel_reflexive
                    | exact Hsim'].
    - destruct (open_msim_guarded_internal_step
        arg_guard T_t σ_t T_s σ_s i e_t e_t' σ_t' efs
        Hsim Hsafe Hlook Hprim) as
        (T_s' & σ_s' & J & Hsteps & Hsim').
      exists T_s', σ_s', J, [].
      repeat split; [exact Hsteps | apply trace_rel_reflexive
                    | exact Hsim'].
  Qed.

  (** The ABI guard is a property of *reachable target calls*, not an
      assertion about all internally related values.  Quantifying over
      target prefixes lets the induction below pass exactly the needed
      guard to each real external step. *)
  Definition reachable_call_guard (arg_guard : val Λ → Prop)
      (T_t0 : tpool Λ) (σ_t0 : state Λ) : Prop :=
    ∀ T_t σ_t I tr i e_t f K v,
      pool_steps p_t T_t0 σ_t0 I T_t σ_t tr →
      T_t !! i = Some e_t →
      e_t = fill K (of_call f v) →
      p_t !! f = None → arg_guard v.

  (** Finite target execution, including calls to defined functions,
      allocation/frees, forks, stuttering and external events, is matched
      by a concrete source execution.  The strengthened open simulation
      and the program relation survive *every* step.  In particular this
      statement never appeals to the legacy closed simulation or to its
      unconditional external-value axioms. *)
  Lemma open_msim_guarded_steps
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s I T_t' σ_t' tr_t :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    pool_steps p_t T_t σ_t I T_t' σ_t' tr_t →
    reachable_call_guard arg_guard T_t σ_t →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    (∀ f arg ret, arg_guard arg →
      after_external ret f arg → arg_guard ret) →
    (∀ e σ e' σ' efs ev,
      prim_step p_t e σ e' σ' efs (Some ev) → efs = []) →
    ∃ T_s' σ_s' J tr_s,
      pool_steps p_s T_s σ_s J T_s' σ_s' tr_s ∧
      TraceRel tr_t tr_s ∧
      open_msim_guarded arg_guard T_t' σ_t' T_s' σ_s'.
  Proof.
    intros Hsim Hsafe Hsteps Hguard Hdomain Hreturns Hext_nofork.
    induction Hsteps as
      [T_t σ_t | T_t T_t' T_t'' σ_t σ_t' σ_t'' i I eo tr
         Hstep Hsteps IH]
      in T_s, σ_s, Hsim, Hsafe, Hguard |- *.
    - exists T_s, σ_s, [], [].
      repeat split; [constructor | apply trace_rel_reflexive | done].
    - assert (Hcall_guard :
        ∀ e_t f K v, T_t !! i = Some e_t →
          e_t = fill K (of_call f v) →
          p_t !! f = None → arg_guard v).
      { intros e_t f K v Hlook Heq Hnone.
        eapply (Hguard T_t σ_t [] [] i e_t f K v);
          eauto using Pool_steps_refl. }
      destruct (open_msim_guarded_step
        arg_guard Habi T_t σ_t T_s σ_s i T_t' σ_t' eo
        Hsim Hsafe Hstep Hcall_guard Hdomain Hreturns Hext_nofork)
        as (T_s1 & σ_s1 & J1 & tr_s1 & Hsrc1 & Htr1 & Hsim1).
      assert (Hguard1 : reachable_call_guard arg_guard T_t' σ_t').
      { intros T_cur σ_cur I_cur tr_cur j e f K v Hpre Hlook Heq Hnone.
        eapply (Hguard T_cur σ_cur (i :: I_cur)
          (match eo with None => tr_cur | Some ev => ev :: tr_cur end)
          j e f K v); eauto.
        by eapply Pool_steps_step. }
      destruct (IH T_s1 σ_s1 Hsim1
        (pool_steps_safe _ _ _ _ _ _ _ Hsrc1 Hsafe) Hguard1)
        as (T_s2 & σ_s2 & J2 & tr_s2 & Hsrc2 & Htr2 & Hsim2).
      exists T_s2, σ_s2, (J1 ++ J2), (tr_s1 ++ tr_s2).
      split; first by eapply pool_steps_trans; eauto.
      split; last exact Hsim2.
      apply trace_rel_eq in Htr1.
      apply trace_rel_eq in Htr2.
      subst tr_s1 tr_s2.
      destruct eo; simpl; apply trace_rel_reflexive.
  Qed.
  (** Safety of the target follows by simulating each reachable finite
      prefix and inspecting the resulting open simulation.  Both known
      and missing-function calls are covered, with external values
      compared only at guarded call sites. *)
  Lemma open_msim_guarded_safety
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      T_t σ_t T_s σ_s :
    open_msim_guarded arg_guard T_t σ_t T_s σ_s →
    pool_safe p_s T_s σ_s →
    reachable_call_guard arg_guard T_t σ_t →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    (∀ f arg ret, arg_guard arg →
      after_external ret f arg → arg_guard ret) →
    (∀ e σ e' σ' efs ev,
      prim_step p_t e σ e' σ' efs (Some ev) → efs = []) →
    pool_safe p_t T_t σ_t.
  Proof.
    intros Hsim Hsafe Hguard Hdomain Hreturns Hext_nofork.
    intros T_t' σ_t' I tr Hsteps e_t i Hlook.
    destruct (open_msim_guarded_steps
      arg_guard Habi T_t σ_t T_s σ_s I T_t' σ_t' tr
      Hsim Hsafe Hsteps Hguard Hdomain Hreturns Hext_nofork)
      as (T_s' & σ_s' & J & tr_s & Hsrc & Htr & Hsim').
    eapply (open_msim_guarded_not_stuck arg_guard Habi
      T_t' σ_t' T_s' σ_s' i e_t).
    - exact Hsim'.
    - eapply pool_steps_safe; eauto.
    - exact Hlook.
    - intros f K v Heq Hnone.
      eapply (Hguard T_t' σ_t' I tr i e_t f K v); eauto.
  Qed.

  (** Reachable one-thread guarded states retain precisely the resources
      needed to resume the forward simulation.  Keeping the call guard
      in the relation makes it hereditary under finite target prefixes. *)
  Definition guarded_ranked_state
      (arg_guard : val Λ → Prop)
      (T_t : tpool Λ) (σ_t : state Λ)
      (T_s : tpool Λ) (σ_s : state Λ) : Prop :=
    open_msim_guarded arg_guard T_t σ_t T_s σ_s ∧
    pool_safe p_s T_s σ_s ∧
    reachable_call_guard arg_guard T_t σ_t ∧
    length T_t = 1 ∧ length T_s = 1.

  (** The rank is the only new ingredient missing from the existing
      finite-step guarded adequacy.  If a fair target chunk is matched
      by zero source steps, the rank must strictly decrease.  Under
      this local well-foundedness condition the source diverges fairly.
      In particular no legacy [csim_expr] is assumed here. *)
  Lemma open_msim_guarded_ranked_fair_divergence
      (arg_guard : val Λ → Prop)
      (Habi : guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) arg_guard)
      (Hdomain : ∀ f, p_t !! f = None → p_s !! f = None)
      (Hreturns : ∀ f arg ret, arg_guard arg →
        after_external ret f arg → arg_guard ret)
      (Hnofork_t : ∀ e σ e' σ' efs eo,
        prim_step p_t e σ e' σ' efs eo → efs = [])
      (Hnofork_s : ∀ e σ e' σ' efs eo,
        prim_step p_s e σ e' σ' efs eo → efs = [])
      (rank : tpool Λ → state Λ → tpool Λ → state Λ → nat)
      (Hrank : ∀ T_t σ_t T_s σ_s I T_t' σ_t' tr_t
                T_s' σ_s' tr_s,
        guarded_ranked_state arg_guard T_t σ_t T_s σ_s →
        pool_steps p_t T_t σ_t I T_t' σ_t' tr_t →
        ∅ ⊂ active_threads T_t ⊆ list_to_set I →
        pool_steps p_s T_s σ_s [] T_s' σ_s' tr_s →
        guarded_ranked_state arg_guard T_t' σ_t' T_s' σ_s' →
        rank T_t' σ_t' T_s' σ_s' <
          rank T_t σ_t T_s σ_s)
      T_t σ_t T_s σ_s :
    guarded_ranked_state arg_guard T_t σ_t T_s σ_s →
    fair_div p_t T_t σ_t →
    fair_div p_s T_s σ_s.
  Proof.
    intros HR Hfair.
    assert (Hsafe_t : pool_safe p_t T_t σ_t).
    { destruct HR as (Hsim & Hsafe & Hguard & _).
      eapply (open_msim_guarded_safety
        arg_guard Habi T_t σ_t T_s σ_s
        Hsim Hsafe Hguard Hdomain Hreturns).
      intros e σ e' σ' efs ev Hprim.
      eapply Hnofork_t; exact Hprim. }
    apply fair_div_coind_traditional.
    eapply (ranked_singleton_fair_divergence
      p_t p_s (guarded_ranked_state arg_guard) rank).
    - intros U_t ρ_t U_s ρ_s
        (_ & _ & _ & _ & Hlen).
      destruct U_s as [|e_s U_s]; simpl in Hlen;
        first lia.
      destruct U_s as [|e_s' U_s]; simpl in Hlen;
        last lia.
      eexists; reflexivity.
    - intros U_t ρ_t U_s ρ_s I U_t' ρ_t' tr_t
        (Hsim & Hsafe & Hguard & Hlen_t & Hlen_s)
        Hsteps _.
      destruct (open_msim_guarded_steps
        arg_guard Habi U_t ρ_t U_s ρ_s I U_t' ρ_t' tr_t
        Hsim Hsafe Hsteps Hguard Hdomain Hreturns
        (λ e σ e' σ' efs ev Hprim,
          Hnofork_t e σ e' σ' efs (Some ev) Hprim))
        as (U_s' & ρ_s' & J & tr_s & Hsrc & _ & Hsim').
      exists U_s', ρ_s', J, tr_s.
      split; first exact Hsrc.
      repeat split.
      + exact Hsim'.
      + eapply pool_steps_safe; eauto.
      + intros V_t η_t K tr i e f C v Hprefix Hlook Heq Hnone.
        eapply (Hguard V_t η_t (I ++ K) (tr_t ++ tr)
          i e f C v); eauto.
        eapply pool_steps_trans; eauto.
      + rewrite (nofork_pool_steps_length
          p_t U_t ρ_t I U_t' ρ_t' tr_t Hnofork_t Hsteps).
        exact Hlen_t.
      + rewrite (nofork_pool_steps_length
          p_s U_s ρ_s J U_s' ρ_s' tr_s Hnofork_s Hsrc).
        exact Hlen_s.
    - exact Hrank.
    - exact HR.
    - eapply fair_div_to_fair_div_coind; eauto.
  Qed.
End open_meta_level_simulation.

Section adequacy_statement.

  Context {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP, !BiPureForall PROP, !BiPersistentlyForall PROP}.
  Context {Λ : language}.
  Context {sat: PROP → Prop} {Sat: Satisfiable sat}.
  Arguments sat _%_I.

  Variable (I: state Λ → state Λ → Prop).
  Variable (main: string) (u: val Λ).
  Variable (O: val Λ → val Λ → Prop).

  Let prog_ref := prog_ref I main u O.

  Lemma slsls_adequacy p_t p_s:
    sat (∀ σ_t σ_s,
      (* Assuming the initial states are picked from I. *)
      ⌜I σ_t σ_s⌝ -∗
      (* Delay the choice of the simulation parameters *)
      |==> ∃ `(simulirisGS PROP Λ), ∃ (legacy : legacyExternalEqGS),
      (* The programs are related *)
      prog_rel p_t p_s ∗
      (* The initial states satisfy the state interpretation *)
      state_interp p_t σ_t p_s σ_s [of_call main u] ∗
      (* The programs are in the state *)
      progs_are p_t p_s ∗
      (* The "unit" argument to main is related *)
      ext_rel 0 u u ∗
      (* Logically related values are observationally related *)
      ∀ v_s v_t, ext_rel 0 v_t v_s -∗ ⌜O v_t v_s⌝) →
    p_s !! main <> None →
    prog_ref p_t p_s.
  Proof.
    intros Hsat Hps_main_exist σ_t σ_s HI Hsafe.
    eapply (safe_call_in_prg p_s empty_ectx _ _ _ main) in Hsafe as Hlook; last (rewrite fill_empty; constructor).
    destruct Hlook as [Hlookexists | Hlooknone].
    {
      destruct Hlookexists as (fn_s & Hlook).
      eapply (sat_forall _ σ_t) in Hsat.
      eapply (sat_forall _ σ_s) in Hsat.
      eapply sat_wand in Hsat; [| by iPureIntro].
      eapply sat_bupd in Hsat.
      eapply sat_exists in Hsat as [simG Hsat].
      eapply sat_exists in Hsat as [legacy Hsat].
      assert (msim (sat:=sat_frame (sat:=sat) ((∀ v_s v_t : val Λ, ext_rel 0 v_t v_s -∗ ⌜O v_t v_s⌝))) p_t p_s [of_call main u] σ_t [of_call main u] σ_s ∅) as Hsim.
      { rewrite /msim /sat_frame. eapply sat_mono, Hsat.
        iIntros "(Hloc & SI & Hprogs & Hunit & $)". iFrame.
        iSplit; first by iPureIntro; intros ??; set_solver.
        simpl. iSplit; last done.
        iApply (open_to_closed_call with "Hloc Hprogs Hunit"); eauto.  }
      split; last split.
      - intros Hfair. eapply (msim_fair_divergence (sat:=sat_frame _)); eauto.
      - intros v_t T_t σ_t' J t_t Hsteps.
        eapply msim_return in Hsim as (T_s & σ_s' & J' & U & t_s & Hsteps' & Htracerel & _ & Hvals); eauto.
        destruct (Hvals 0 v_t) as (v_s & Hlook' & Hsat'); first done.
        destruct T_s as [|? T_s]; first done.
        simpl in Hlook'. injection Hlook' as [= ->].
        exists v_s, T_s, σ_s', J', t_s. split; first done.
        rewrite /sat_frame in Hsat'.
        eapply sat_mono in Hsat'; first by eapply sat_elim.
        iIntros "(H1 & H2 & H3)". 
        iSplitL "H1 H3"; [by iApply "H1"| iPureIntro; auto].
      - eapply (msim_safety (sat:=sat_frame _)); eauto.
    }
    {
      destruct Hlooknone as (fn_s & Hlook).
      congruence.
    }
Qed.

End adequacy_statement.
