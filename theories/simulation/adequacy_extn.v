From iris.bi Require Import bi.
From iris.proofmode Require Import proofmode.
From simuliris.logic Require Import satisfiable.
From simuliris.simulation Require Import
  fairness language behavior_extn closed_sim fairness_adequacy.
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
      |==> ∃ `(simulirisGS PROP Λ),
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

  (** Extended adequacy: like [slsls_adequacy] but additionally exports
      [sat (state_interp ∗ ext_rel)] at convergence, allowing the caller
      to extract postconditions that depend on the final heap state. *)
  Lemma slsls_adequacy_with_state p_t p_s:
    sat (∀ σ_t σ_s,
      ⌜I σ_t σ_s⌝ -∗
      |==> ∃ `(simulirisGS PROP Λ),
      prog_rel p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [of_call main u] ∗
      progs_are p_t p_s ∗
      ext_rel 0 u u ∗
      ∀ v_s v_t, ext_rel 0 v_t v_s -∗ ⌜O v_t v_s⌝) →
    p_s !! main <> None →
    (* prog_ref as before *)
    prog_ref p_t p_s ∧
    (* additionally: at convergence, ∃ simulirisGS, sat (state_interp ∗ ext_rel) holds *)
    ∀ σ_t σ_s, I σ_t σ_s → safe p_s (of_call main u) σ_s →
    ∀ v_t T_t σ_t' J t_t,
      pool_steps p_t [of_call main u] σ_t J (of_val v_t :: T_t) σ_t' t_t →
      ∃ v_s T_s σ_s' J' t_s,
        pool_steps p_s [of_call main u] σ_s J' (of_val v_s :: T_s) σ_s' t_s ∧
        O v_t v_s ∧ TraceRel t_t t_s ∧
        ∃ (simG : simulirisGS PROP Λ),
          sat (@state_interp _ _ simG p_t σ_t' p_s σ_s' (of_val v_s :: T_s) ∗
               @ext_rel _ _ simG 0 v_t v_s).
  Proof.
    intros Hsat Hps_main_exist.
    split.
    { (* prog_ref: same as slsls_adequacy *)
      eapply slsls_adequacy; eauto. }
    { (* convergence with state_interp *)
      intros σ_t σ_s HI Hsafe v_t T_t σ_t' J t_t Hsteps.
      eapply (safe_call_in_prg p_s empty_ectx _ _ _ main) in Hsafe as Hlook;
        last (rewrite fill_empty; constructor).
      destruct Hlook as [Hlookexists | Hlooknone]; last first.
      { destruct Hlooknone as (fn_s & Hlook). congruence. }
      destruct Hlookexists as (fn_s & Hlook).
      (* Extract simG from Hsat *)
      eapply (sat_forall _ σ_t) in Hsat.
      eapply (sat_forall _ σ_s) in Hsat.
      eapply sat_wand in Hsat; [| by iPureIntro].
      eapply sat_bupd in Hsat.
      eapply sat_exists in Hsat as [simG Hsat].
      (* Build msim with sat_frame carrying (ext_rel 0 v_t v_s) as the frame *)
      assert (Hmsim : msim (sat:=sat_frame (sat:=sat)
                              (∀ v_s' v_t' : val Λ, ext_rel 0 v_t' v_s' -∗ ⌜O v_t' v_s'⌝))
                        p_t p_s [of_call main u] σ_t [of_call main u] σ_s ∅).
      { rewrite /msim /sat_frame. eapply sat_mono, Hsat.
        iIntros "(Hloc & SI & Hprogs & Hunit & $)". iFrame.
        iSplit; first by iPureIntro; intros ??; set_solver.
        simpl. iSplit; last done.
        iApply (open_to_closed_call with "Hloc Hprogs Hunit"); eauto. }
      (* Apply msim_return *)
      eapply (msim_return (sat:=sat_frame (sat:=sat) _)) in Hmsim
        as (T_s & σ_s' & J' & U & t_s & Hsteps' & Htracerel & _ & Hvals); eauto.
      destruct (Hvals 0 v_t) as (v_s & Hlook' & Hsat'); first done.
      destruct T_s as [|? T_s]; first done.
      simpl in Hlook'. injection Hlook' as [= ->].
      exists v_s, T_s, σ_s', J', t_s.
      split; first done.
      (* Extract O v_t v_s from Hsat' *)
      rewrite /sat_frame in Hsat'.
      assert (HO : O v_t v_s).
      { eapply sat_elim, sat_mono, Hsat'.
        iIntros "(H1 & _ & H3)". by iApply "H1". }
      split; first done.
      split; first done.
      (* Extract state_interp ∗ ext_rel from Hsat' *)
      exists simG.
      eapply sat_mono, Hsat'.
      iIntros "(_ & HSI & Hext)". iFrame.
    }
  Qed.

End adequacy_statement.

(** Like [slsls_adequacy_with_state] but returns ONLY the convergence part,
    not [prog_ref]. This avoids elaborating the coinductive [prog_ref] type
    which causes OOM when used inside a proof context. *)
Section slsls_conv_with_state.
Set Default Proof Using "Type*".
Context {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP, !BiPureForall PROP, !BiPersistentlyForall PROP}.
Context {Λ : language}.
Context {sat: PROP → Prop} {Sat: Satisfiable sat}.
Context (I: state Λ → state Λ → Prop).
Context (main: string) (u: val Λ).
Context (O: val Λ → val Λ → Prop).
Import bi.
Arguments sat _%_I.

Lemma slsls_conv_with_state (p_t p_s : prog Λ) :
  sat (∀ σ_t σ_s,
    ⌜I σ_t σ_s⌝ -∗
    |==> ∃ `(simulirisGS PROP Λ),
    prog_rel p_t p_s ∗
    state_interp p_t σ_t p_s σ_s [of_call main u] ∗
    progs_are p_t p_s ∗
    ext_rel 0 u u ∗
    ∀ v_s v_t, ext_rel 0 v_t v_s -∗ ⌜O v_t v_s⌝) →
  p_s !! main <> None →
  ∀ σ_t σ_s, I σ_t σ_s → safe p_s (of_call main u) σ_s →
  ∀ v_t T_t σ_t' J t_t,
    pool_steps p_t [of_call main u] σ_t J (of_val v_t :: T_t) σ_t' t_t →
    ∃ v_s T_s σ_s' J' t_s,
      pool_steps p_s [of_call main u] σ_s J' (of_val v_s :: T_s) σ_s' t_s ∧
      O v_t v_s ∧ TraceRel t_t t_s ∧
      ∃ (simG : simulirisGS PROP Λ),
        sat (@state_interp _ _ simG p_t σ_t' p_s σ_s' (of_val v_s :: T_s) ∗
             @ext_rel _ _ simG 0 v_t v_s).
Proof.
  intros Hsat Hmain σ_t σ_s HI Hsafe v_t T_t σ_t' J t_t Hsteps.
  (* Copy of the convergence proof from slsls_adequacy_with_state,
     without ever constructing prog_ref. *)
  eapply (safe_call_in_prg p_s empty_ectx _ _ _ main) in Hsafe as Hlook;
    last (rewrite fill_empty; constructor).
  destruct Hlook as [Hlookexists | Hlooknone]; last first.
  { destruct Hlooknone as (fn_s & Hlook). congruence. }
  destruct Hlookexists as (fn_s & Hlook).
  eapply (sat_forall _ σ_t) in Hsat.
  eapply (sat_forall _ σ_s) in Hsat.
  eapply sat_wand in Hsat; [| by iPureIntro].
  eapply sat_bupd in Hsat.
  eapply sat_exists in Hsat as [simG Hsat].
  assert (Hmsim : msim (sat:=sat_frame (sat:=sat)
                          (∀ v_s' v_t' : val Λ, ext_rel 0 v_t' v_s' -∗ ⌜O v_t' v_s'⌝))
                    p_t p_s [of_call main u] σ_t [of_call main u] σ_s ∅).
  { rewrite /msim /sat_frame. eapply sat_mono, Hsat.
    iIntros "(Hloc & SI & Hprogs & Hunit & $)". iFrame.
    iSplit; first by iPureIntro; intros ??; set_solver.
    simpl. iSplit; last done.
    iApply (open_to_closed_call with "Hloc Hprogs Hunit"); eauto. }
  eapply (msim_return (sat:=sat_frame (sat:=sat) _)) in Hmsim
    as (T_s & σ_s' & J' & U & t_s & Hsteps' & Htracerel & _ & Hvals); eauto.
  destruct (Hvals 0 v_t) as (v_s & Hlook' & Hsat'); first done.
  destruct T_s as [|? T_s]; first done.
  simpl in Hlook'. injection Hlook' as [= ->].
  exists v_s, T_s, σ_s', J', t_s.
  split; first done.
  rewrite /sat_frame in Hsat'.
  assert (HO : O v_t v_s).
  { eapply sat_elim, sat_mono, Hsat'.
    iIntros "(H1 & _ & H3)". by iApply "H1". }
  split; first done.
  split; first done.
  exists simG.
  eapply sat_mono, Hsat'.
  iIntros "(_ & HSI & Hext)". iFrame.
Qed.
End slsls_conv_with_state.

(** Convenience version of [slsls_adequacy_with_state] that uses [sat_frame]
    to carry a frame [F] through the simulation and expose it at convergence.
    This is the key lemma for extracting postconditions from [state_interp]. *)
Lemma slsls_adequacy_with_frame
    {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP, !BiPureForall PROP, !BiPersistentlyForall PROP}
    {Λ : language}
    {sat: PROP → Prop} {Sat: Satisfiable sat}
    (I: state Λ → state Λ → Prop)
    (main: string) (u: val Λ)
    (O: val Λ → val Λ → Prop)
    (F : PROP) (p_t p_s : prog Λ) :
  (sat_frame (sat:=sat) F) (∀ σ_t σ_s,
    ⌜I σ_t σ_s⌝ -∗
    |==> ∃ `(simulirisGS PROP Λ),
    prog_rel p_t p_s ∗
    state_interp p_t σ_t p_s σ_s [of_call main u] ∗
    progs_are p_t p_s ∗
    ext_rel 0 u u ∗
    ∀ v_s v_t, ext_rel 0 v_t v_s -∗ ⌜O v_t v_s⌝) →
  p_s !! main <> None →
  prog_ref I main u O p_t p_s ∧
  ∀ σ_t σ_s, I σ_t σ_s → safe p_s (of_call main u) σ_s →
  ∀ v_t T_t σ_t' J t_t,
    pool_steps p_t [of_call main u] σ_t J (of_val v_t :: T_t) σ_t' t_t →
    ∃ v_s T_s σ_s' J' t_s,
      pool_steps p_s [of_call main u] σ_s J' (of_val v_s :: T_s) σ_s' t_s ∧
      O v_t v_s ∧ TraceRel t_t t_s ∧
      ∃ (simG : simulirisGS PROP Λ),
        (sat_frame (sat:=sat) F) (bi_sep
          (@state_interp _ _ simG p_t σ_t' p_s σ_s' (of_val v_s :: T_s))
          (@ext_rel _ _ simG 0 v_t v_s)).
Proof.
  intros Hsat Hmain.
  destruct (@slsls_adequacy_with_state PROP _ _ _ _ _
              (sat_frame (sat:=sat) F) (sat_frame_satisfiable F)
              I main u O p_t p_s Hsat Hmain) as [Href Hconv].
  split; first exact Href.
  intros σ_t σ_s HI Hsafe v_t T_t σ_t' J t_t Hsteps.
  destruct (Hconv σ_t σ_s HI Hsafe v_t T_t σ_t' J t_t Hsteps)
    as (v_s & T_s & σ_s' & J' & t_s & Hsteps' & HO & Htrace & simG & Hsat').
  exists v_s, T_s, σ_s', J', t_s.
  repeat split; [done | done | done |].
  exists simG. exact Hsat'.
Qed.
