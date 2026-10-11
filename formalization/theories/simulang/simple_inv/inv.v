From iris.proofmode Require Import proofmode.
From iris.bi.lib Require Import fractional.
From simuliris.base_logic Require Export gen_sim_heap gen_sim_prog.
From simuliris.simulation Require Import slsls lifting gen_log_rel.
From iris.algebra.lib Require Import gset_bij.
From iris.base_logic.lib Require Import gset_bij.
From simuliris.simulang Require Export class_instances primitive_laws heapbij
  gen_val_rel globalbij.

From iris.prelude Require Import options.

(** * Instance of the SimpLang program logic that provides a means of establishing bijections on the heap. *)
Class simpleGS (Σ : gFunctors) := SimpleGS {
  simpleGS_heapGS :: sheapGS Σ;
  simpleGS_bijGS :: heapbijGS Σ;
}.

Notation val_rel := (gen_val_rel loc_rel).
Notation log_rel := (gen_log_rel val_rel (λ _, True%I)).

Section fix_heap.
  Context `{!simpleGS Σ}.

  Global Program Instance simple_inv : sheapInv Σ := {|
    sheap_inv _ _ _:=
      ∃ L,
        heapbij_interp L (λ _ _ q, q = Some 1%Qp) ∗
        globalbij_interp loc_rel;
    sheap_ext_rel _ := val_rel;
  |}%I.
  Next Obligation. auto. Qed.
  Global Instance : sheapInvStateIndependent.
  Proof. done. Qed.

  (** Concrete state-changing frame update for the admit-free core.
      A sequentially consistent source store modifies the owned source
      heap and advances its thread, while leaving the target heap and
      the heap-bijection invariant intact.  The heap ownership update
      is a genuine Iris basic update, not a pure implication. *)
  Lemma core_source_store_sc_update
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (π : thread_id) (K_s : ectx) (l : loc)
      (old new : val) :
    T_s !! π = Some (fill K_s (Store ScOrd #l (Val new))) →
    l ↦s old -∗
    core_state_interp P_t σ_t P_s σ_s T_s ==∗
    l ↦s new ∗
    core_state_interp P_t σ_t P_s
      (state_upd_heap <[l := (RSt 0, new)]> σ_s)
      (<[π := fill K_s #()]> T_s).
  Proof.
    iIntros (Hlook) "Hl (HPt & HPs & Ht & Hs & Hinv)".
    iMod (heap_write with "Hs Hl") as "[Hs Hl]".
    iModIntro. iFrame "Hl".
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Ht Hs Hinv".
  Qed.

  (** Actual *paired* sequentially consistent store under the heap
      bijection.  Both heaps are updated atomically by [alloc_rel_write],
      and the same allocation relation is reinserted into the invariant.
      No unconditional equation on related pointer values is required. *)
  Lemma core_paired_store_sc_update
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (π : thread_id) (K_s : ectx)
      (l_t l_s : loc) (old_s new_t new_s : val) :
    T_s !! π = Some (fill K_s (Store ScOrd #l_s (Val new_s))) →
    heap σ_s !! l_s = Some (RSt 0, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    core_state_interp P_t σ_t P_s σ_s T_s ==∗
    core_state_interp P_t
      (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t) P_s
      (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s)
      (<[π := fill K_s #()]> T_s).
  Proof.
    iIntros (Hlook Hheap) "#[Hbij %Hidx] Hval
      (HPt & HPs & Hσ_t & Hσ_s & Hinv)".
    destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iDestruct "Hinv" as (L) "[Halloc Hgs]".
    iPoseProof (heapbij_access with "Halloc Hbij") as
      "(%Hin & Hblock & Hclose)".
    iMod (alloc_rel_write with "Hblock Hσ_s Hσ_t Hval")
      as "(Hblock & Hσ_s & Hσ_t)"; [exact Hheap | naive_solver |].
    iModIntro.
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Hσ_t Hσ_s".
    iExists L. iFrame "Hgs".
    iApply "Hclose"; [|iExact "Hblock"].
    iPureIntro. naive_solver.
  Qed.

  (** The same non-destructive lookup for arbitrary lock states,
      including [WSt] during the second half of a nonatomic store. *)
  Lemma core_paired_cell_lookup
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (l_t l_s : loc) (v_s : val) (st : lock_state) :
    heap σ_s !! l_s = Some (st, v_s) →
    l_t ↔h l_s -∗
    core_state_interp P_t σ_t P_s σ_s T_s -∗
    ∃ v_t, ⌜heap σ_t !! l_t = Some (st, v_t)⌝ ∗
      val_rel v_t v_s ∗
      core_state_interp P_t σ_t P_s σ_s T_s.
  Proof.
    iIntros (Hheap) "#[Hbij %Hidx]
      (HPt & HPs & Hσ_t & Hσ_s & Hinv)".
    destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iDestruct "Hinv" as (L) "[Halloc Hgs]".
    iPoseProof (heapbij_access with "Halloc Hbij") as
      "(%Hin & Hblock & Hclose)".
    iDestruct (alloc_rel_read_sc_keep with "Hblock Hσ_s Hσ_t") as
      (v_t) "(%Hheap_t & #Hval & Hblock & Hσ_s & Hσ_t)";
      [exact Hheap | naive_solver |].
    iExists v_t.
    iSplit; first done.
    iFrame "Hval".
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Hσ_t Hσ_s".
    iExists L. iFrame "Hgs".
    iApply "Hclose"; [|iExact "Hblock"].
    iPureIntro. naive_solver.
  Qed.

  (** A common state-transition rule for a pair of related cells.
      The source lookup supplies the previous lock state; the update
      may change the lock state and/or the stored related values.
      The result is a real heap-bijection-preserving basic update. *)
  Lemma core_paired_cell_update
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (π : thread_id) (e_s' : expr)
      (l_t l_s : loc) (old_s new_t new_s : val)
      (st st' : lock_state) :
    heap σ_s !! l_s = Some (st, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    core_state_interp P_t σ_t P_s σ_s T_s ==∗
    core_state_interp P_t
      (state_upd_heap <[l_t := (st', new_t)]> σ_t) P_s
      (state_upd_heap <[l_s := (st', new_s)]> σ_s)
      (<[π := e_s']> T_s).
  Proof.
    iIntros (Hheap) "#[Hbij %Hidx] Hval
      (HPt & HPs & Hσ_t & Hσ_s & Hinv)".
    destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iDestruct "Hinv" as (L) "[Halloc Hgs]".
    iPoseProof (heapbij_access with "Halloc Hbij") as
      "(%Hin & Hblock & Hclose)".
    iMod (alloc_rel_write with "Hblock Hσ_s Hσ_t Hval")
      as "(Hblock & Hσ_s & Hσ_t)"; [exact Hheap | naive_solver |].
    iModIntro.
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Hσ_t Hσ_s".
    iExists L. iFrame "Hgs".
    iApply "Hclose"; [|iExact "Hblock"].
    iPureIntro. naive_solver.
  Qed.

  (** Recover the target side of a related SC-accessible cell while
      returning the entire state interpretation unchanged.  In
      particular, this gives target store enabledness from the source
      lookup alone, without requiring a target heap lookup hypothesis. *)
  Lemma core_paired_sc_lookup
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (l_t l_s : loc) (v_s : val) (n : nat) :
    heap σ_s !! l_s = Some (RSt n, v_s) →
    l_t ↔h l_s -∗
    core_state_interp P_t σ_t P_s σ_s T_s -∗
    ∃ v_t, ⌜heap σ_t !! l_t = Some (RSt n, v_t)⌝ ∗
      val_rel v_t v_s ∗
      core_state_interp P_t σ_t P_s σ_s T_s.
  Proof.
    iIntros (Hheap) "#[Hbij %Hidx]
      (HPt & HPs & Hσ_t & Hσ_s & Hinv)".
    destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iDestruct "Hinv" as (L) "[Halloc Hgs]".
    iPoseProof (heapbij_access with "Halloc Hbij") as
      "(%Hin & Hblock & Hclose)".
    iDestruct (alloc_rel_read_sc_keep with "Hblock Hσ_s Hσ_t") as
      (v_t) "(%Hheap_t & #Hval & Hblock & Hσ_s & Hσ_t)";
      [exact Hheap | naive_solver |].
    iExists v_t.
    iSplit; first done.
    iFrame "Hval".
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Hσ_t Hσ_s".
    iExists L. iFrame "Hgs".
    iApply "Hclose"; [|iExact "Hblock"].
    iPureIntro. naive_solver.
  Qed.

  (** An SC load from a related source location also has a matching
      target location and a related result.  The target value is obtained
      from the heap bijection; it is not an extra operational premise.
      Loads do not update either concrete heap. *)
  Lemma core_paired_load_sc_read
      P_t P_s (σ_t σ_s : state) (T_s : list expr)
      (π : thread_id) (K_s : ectx)
      (l_t l_s : loc) (v_s : val) (n : nat) :
    T_s !! π = Some (fill K_s (Load ScOrd #l_s)) →
    heap σ_s !! l_s = Some (RSt n, v_s) →
    l_t ↔h l_s -∗
    core_state_interp P_t σ_t P_s σ_s T_s -∗
    ∃ v_t, ⌜heap σ_t !! l_t = Some (RSt n, v_t)⌝ ∗
      val_rel v_t v_s ∗
      core_state_interp P_t σ_t P_s σ_s
        (<[π := fill K_s (Val v_s)]> T_s).
  Proof.
    iIntros (Hlook Hheap) "Hbij Hcore".
    iDestruct (core_paired_sc_lookup with "Hbij Hcore") as
      (v_t) "(%Hheap_t & Hval & Hcore)"; [exact Hheap |].
    iExists v_t.
    iSplit; first done.
    iFrame "Hval".
    iDestruct "Hcore" as "(HPt & HPs & Hσ_t & Hσ_s & Hinv)".
    rewrite /core_state_interp /=.
    iFrame "HPt HPs Hσ_t Hσ_s Hinv".
  Qed.



  Lemma sim_bij_contains_globalbij :
    sheap_inv_contains_globalbij loc_rel.
  Proof. by iIntros (???) "(%L&?&$)". Qed.

  Lemma sim_bij_load_sc π l_t l_s Φ :
    l_t ↔h l_s -∗
    (∀ v_t v_s, val_rel v_t v_s -∗ Val v_t ⪯{π} Val v_s [{ Φ }]) -∗
    (Load ScOrd (Val $ LitV $ LitLoc l_t)) ⪯{π} (Load ScOrd (Val $ LitV $ LitLoc l_s)) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&Hgs)) [% %Hsafe]]".
    have [l[v[m[[<-] Hsome]]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)"; first last.
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#?"; [done| naive_solver |]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iModIntro. iSplitR; eauto. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id.
    iSplitR "Hsim".
    - iExists L. iFrame. by iApply "Hclose".
    - by iApply "Hsim".
  Qed.

  Lemma sim_bij_load_na2 π l_t l_s Φ :
    l_t ↔h l_s -∗
    (∀ v_t v_s, val_rel v_t v_s -∗ Val v_t ⪯{π} Val v_s [{ Φ }]) -∗
    (Load Na2Ord (Val $ LitV $ LitLoc l_t)) ⪯{π} (Load Na2Ord (Val $ LitV $ LitLoc l_s)) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [l[v[m[[<-] Hsome]]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)".
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#Hv"; [done| naive_solver |]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iMod (alloc_rel_write with "Halloc Hσ_s Hσ_t Hv") as "[Halloc [Hσ_s Hσ_t]]"; [done|naive_solver|].
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id.
    iSplitR "Hsim".
    - iExists L. iFrame "Hgs". by iApply "Hclose".
    - by iApply "Hsim".
  Qed.

  Lemma sim_bij_load_na1 π l_t l_s Φ :
    l_t ↔h l_s -∗
    (∀ v_t v_s, val_rel v_t v_s -∗ Val v_t ⪯{π} Val v_s [{ Φ }]) -∗
    (Load Na1Ord (Val $ LitV $ LitLoc l_t)) ⪯{π} (Load Na1Ord (Val $ LitV $ LitLoc l_s)) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [l[v[m[[<-] Hsome]]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)"; first last.
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#Hv"; [done|naive_solver|]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iMod (alloc_rel_write with "Halloc Hσ_s Hσ_t Hv") as "[Halloc [Hσ_s Hσ_t]]"; [done|naive_solver|].
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id.
    iSplitR "Hsim".
    - iExists _. iFrame "Hgs". by iApply "Hclose".
    - iApply sim_bij_load_na2; [|done]. by iSplit.
  Qed.

  Lemma sim_bij_load π l_t l_s o Φ :
    l_t ↔h l_s -∗
    (∀ v_t v_s, val_rel v_t v_s -∗ Val v_t ⪯{π} Val v_s [{ Φ }]) -∗
    (Load o (Val $ LitV $ LitLoc l_t)) ⪯{π} (Load o (Val $ LitV $ LitLoc l_s)) [{ Φ }].
  Proof. destruct o; [iApply sim_bij_load_sc | iApply sim_bij_load_na1 | iApply sim_bij_load_na2]. Qed.

  Lemma sim_bij_store_sc π l_t l_s v_t v_s Φ :
    l_t ↔h l_s -∗
    val_rel v_t v_s -∗
    #() ⪯{π} #() [{ Φ }] -∗
    Store ScOrd (Val $ LitV (LitLoc l_t)) (Val v_t) ⪯{π} Store ScOrd (Val $ LitV (LitLoc l_s)) (Val v_s) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hval Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [l[v[[<-] Hsome]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)".
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#Hv"; [done|naive_solver|]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iMod (alloc_rel_write with "Halloc Hσ_s Hσ_t Hval") as "[Halloc [Hσ_s Hσ_t]]"; [done|naive_solver|].
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id. iExists _. iFrame "Hgs". by iApply "Hclose".
  Qed.

  Lemma sim_bij_store_na2 π l_t l_s v_t v_s Φ :
    l_t ↔h l_s -∗
    val_rel v_t v_s -∗
    #() ⪯{π} #() [{ Φ }] -∗
    Store Na2Ord (Val $ LitV (LitLoc l_t)) (Val v_t) ⪯{π} Store Na2Ord (Val $ LitV (LitLoc l_s)) (Val v_s) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hval Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [l[v[[<-] Hsome]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)"; first last.
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#Hv"; [done|naive_solver|]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iMod (alloc_rel_write with "Halloc Hσ_s Hσ_t Hval") as "[Halloc [Hσ_s Hσ_t]]"; [done|naive_solver|].
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id. iExists L. iFrame "Hgs". by iApply "Hclose".
  Qed.

  Lemma sim_bij_store_na1 π l_t l_s v_t v_s Φ :
    l_t ↔h l_s -∗
    val_rel v_t v_s -∗
    #() ⪯{π} #() [{ Φ }] -∗
    Store Na1Ord (Val $ LitV (LitLoc l_t)) (Val v_t) ⪯{π} Store Na1Ord (Val $ LitV (LitLoc l_s)) (Val v_s) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hval Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [l[v[[<-] Hsome]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)"; first last.
    iDestruct (alloc_rel_read true with "Halloc Hσ_s Hσ_t") as (????) "#Hv"; [done|naive_solver|]; simplify_eq.
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iMod (alloc_rel_write with "Halloc Hσ_s Hσ_t Hv") as "[Halloc [Hσ_s Hσ_t]]"; [done|naive_solver|].
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame => /=. rewrite right_id.
    iSplitR "Hsim Hval".
    - iExists _. iFrame "Hgs". by iApply "Hclose".
    - iApply (sim_bij_store_na2 with "[] Hval Hsim"). by iSplit.
  Qed.

  Lemma sim_bij_store π l_t l_s v_t v_s o Φ :
    l_t ↔h l_s -∗
    val_rel v_t v_s -∗
    #() ⪯{π} #() [{ Φ }] -∗
    Store o (Val $ LitV (LitLoc l_t)) (Val v_t) ⪯{π} Store o (Val $ LitV (LitLoc l_s)) (Val v_s) [{ Φ }].
  Proof. destruct o; [iApply sim_bij_store_sc | iApply sim_bij_store_na1 | iApply sim_bij_store_na2]. Qed.

  Lemma sim_bij_free π l_t l_s Φ n :
    l_t ↔h l_s -∗
    #() ⪯{π} #() [{ Φ }] -∗
    FreeN (Val $ LitV $ LitInt n) (Val $ LitV $ LitLoc l_t) ⪯{π} FreeN (Val $ LitV $ LitInt n) (Val $ LitV $ LitLoc l_s) [{ Φ }].
  Proof.
    iIntros "#[Hbij %Hidx] Hsim". destruct l_s as [b_s o], l_t as [b_t o']; simplify_eq/=.
    iApply sim_lift_base_step_both.
    iIntros (??????) "[(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs)) [% %Hsafe]]".
    have [m[?[[<-][[<-][?[??]]]]]]:= pool_safe_implies Hsafe ltac:(done).
    iPoseProof (heapbij_access with "Hinv Hbij") as "(% & Halloc & Hclose)"; first last.
    iMod (alloc_rel_free with "Halloc Hσ_s Hσ_t") as (??) "(Halloc & Hσ_s & Hσ_t)"; [done..|].
    iModIntro; iSplitR. { iPureIntro. econstructor. eexists _, _, _. econstructor; eauto. }
    iIntros (e_t' efs eo σ_t') "%"; inv_base_step.
    iSplitR; eauto.
    iModIntro. iExists _, _, _.
    iSplitR. { iPureIntro. econstructor; eauto. }
    iFrame. iSplit; [|done]. iExists L. iFrame "Hgs". by iApply "Hclose".
  Qed.

  Lemma sim_bij_insertN π l_t l_s vs_t vs_s e_t e_s n Φ :
    n > 0 →
    length vs_t = n →
    length vs_s = n →
    †l_t …t n -∗
    †l_s …s n -∗
    l_t ↦t∗ vs_t -∗
    l_s ↦s∗ vs_s -∗
    ([∗ list] vt;vs∈vs_t;vs_s, val_rel vt vs) -∗
    (l_t ↔h l_s -∗ e_t ⪯{π} e_s [{ Φ }]) -∗
    e_t ⪯{π} e_s [{ Φ }].
  Proof.
    iIntros (Hn Ht Hs) "[% Hs_t] [% Hs_s] Hl_t Hl_s Hval Hsim". iApply sim_update_si.
    iIntros (?????) "(HP_t & HP_s & Hσ_t & Hσ_s & (%L&Hinv&#Hgs))".
    iMod (heapbij_insertN with "Hinv Hl_t Hl_s Hval Hs_t Hs_s") as "[Hb #Ha]"; [done .. | ].
    iModIntro. iFrame. iDestruct ("Hsim" with "[//]") as "$". done.
  Qed.

  Lemma sim_bij_insert π l_t l_s v_t v_s e_t e_s Φ :
    †l_t …t 1 -∗
    †l_s …s 1 -∗
    l_t ↦t v_t -∗
    l_s ↦s v_s -∗
    val_rel v_t v_s -∗
    (l_t ↔h l_s -∗ e_t ⪯{π} e_s [{ Φ }]) -∗
    e_t ⪯{π} e_s [{ Φ }].
  Proof.
    iIntros "Hs_t Hs_s Hl_t Hl_s Hv".
    iApply (sim_bij_insertN _ _ _ [v_t] [v_s] with "Hs_t Hs_s [Hl_t] [Hl_s] [Hv]"); [lia | done | done |  | | ].
    - by rewrite heap_pointsto_vec_singleton.
    - by rewrite heap_pointsto_vec_singleton.
    - by iApply big_sepL2_singleton.
  Qed.
End fix_heap.

(** ** Extension of the proofmode *)
From iris.proofmode Require Import coq_tactics reduction.
From iris.proofmode Require Export proofmode.
From iris.bi Require Import bi derived_laws.
From simuliris.simulang Require Export proofmode.


(** New lemmas for the new tactics *)
Section sim.
  Context `{!simpleGS Σ}.

  Import bi.

  Implicit Types
    (K_t K_s : ectx)
    (l_t l_s : loc)
    (v_t v_s : val)
    (e_t e_s : expr).

  Instance maybe_persistent b (P : iProp Σ) : Persistent P → Persistent (□?b P).
  Proof.
    intros Hp. destruct b; simpl; last by eauto.
    rewrite /Persistent. iIntros "#H"; eauto.
  Qed.

  Lemma tac_bij_load π Δ i j b K_t K_s l_t l_s o Φ :
    envs_lookup i Δ = Some (b, l_t ↔h l_s)%I →
    (∀ v_t v_s,
      match envs_app true (Esnoc Enil j (val_rel v_t v_s)) Δ with
      | Some Δ' =>
          envs_entails Δ' (sim_expr Φ π (fill K_t (Val v_t)) (fill K_s (Val v_s)))
      | None => False
      end) →
    envs_entails Δ (sim_expr Φ π (fill K_t (Load o (LitV l_t))) (fill K_s (Load o (LitV l_s))))%I.
  Proof.
    rewrite envs_entails_unseal=> ? Hi.
    rewrite -sim_expr_bind. eapply wand_apply; first by apply bi.wand_entails, sim_bij_load.
    rewrite envs_lookup_split //; simpl.
    iIntros "[#Ha He]". iSpecialize ("He" with "Ha").
    rewrite intuitionistically_if_elim. iSplitR; first done.
    iIntros (v_t' v_s') "#Hv". specialize (Hi v_t' v_s').
    destruct (envs_app _ _ _) as [Δ'|] eqn:HΔ'; [ | contradiction].
    iApply sim_expr_base.
    iApply Hi. rewrite envs_app_sound //; simpl. iApply "He"; eauto.
  Qed.

  Lemma tac_bij_store π Δ i K_t K_s b l_t l_s v_t' v_s' o Φ :
    envs_lookup i Δ = Some (b, l_t ↔h l_s)%I →
    envs_entails Δ (val_rel v_t' v_s') →
    envs_entails Δ (sim_expr Φ π (fill K_t (Val $ LitV LitUnit)) (fill K_s (Val $ LitV LitUnit))) →
    envs_entails Δ (sim_expr Φ π (fill K_t (Store o (LitV l_t) (Val v_t'))) (fill K_s (Store o (LitV l_s) (Val v_s')))).
  Proof.
    rewrite envs_entails_unseal => HΔ.
    rewrite (persistent_persistently_2 (val_rel _ _)).
    intros Hv%persistently_entails_r Hi.
    rewrite -sim_expr_bind.
    iIntros "He". iPoseProof (Hv with "He") as "[He #Hv]".
    rewrite (envs_lookup_split Δ i b _ HΔ). iDestruct "He" as "[#Hbij He]".
    iSpecialize ("He" with "Hbij").
    iApply sim_bij_store; [ | done | ]. { by rewrite intuitionistically_if_elim. }
    iApply sim_expr_base. by iApply Hi.
  Qed.

  (* NOTE: we may want to actually keep the bijection assertion in context for some examples,
    where we need to use source stuckness for some runs of the target that access a deallocated location?
    In that case, change this lemma to not remove the fractional bijection assertion from the context.
    *)
  Lemma tac_bij_freeN π Δ i K_t K_s b l_t l_s n Φ :
    envs_lookup i Δ = Some (b, l_t ↔h l_s)%I →
    envs_entails (envs_delete true i b Δ) (sim_expr Φ π (fill K_t (Val $ LitV LitUnit)) (fill K_s (Val $ LitV LitUnit))) →
    envs_entails Δ (sim_expr Φ π (fill K_t (FreeN (Val $ LitV $ LitInt n) (LitV l_t))) (fill K_s (FreeN (Val $ LitV $ LitInt n) (LitV l_s)))).
  Proof.
    rewrite envs_entails_unseal => Hl HΔ.
    rewrite -sim_expr_bind. rewrite (envs_lookup_sound _ _ _ _ Hl).
    iIntros "[#bij He]". iPoseProof (HΔ with "He") as "He". rewrite intuitionistically_if_elim.
    iApply sim_bij_free; first done.
    iApply sim_expr_base. by iApply "He".
  Qed.
End sim.

Tactic Notation "sim_load" ident(v_t) ident(v_s) "as" constr(H) :=
  to_sim;
  let solve_bij _ :=
    match goal with |- _ = Some (_, (?l_t ↔h ?l_s)%I) =>
      iAssumptionCore || fail "sim_load: cannot find" l_t "↔h" l_s
    end in
  let finish _ :=
    first [intros v_t v_s | fail 1 "sim_load: " v_t " or " v_s " not fresh"];
    pm_reduce; sim_finish in
  sim_pures_int;
  lazymatch goal with
  | |- envs_entails _ (sim_expr ?Φ ?π ?e_t ?e_s) =>
    first
      [reshape_expr e_t ltac:(fun K_t e_t' =>
        reshape_expr e_s ltac:(fun K_s e_s' =>
          eapply (tac_bij_load _ _ _ H _ K_t K_s _ _ _)))
      |fail 1 "sim_load: cannot find 'Load' in" e_t " or " e_s];
    [ solve_bij ()
    | finish () ]
  | _ => fail "sim_load: not a 'sim'"
  end.
Tactic Notation "sim_load" ident(v_t) ident(v_s) :=
  sim_load v_t v_s as "?".

Tactic Notation "sim_store" :=
  to_sim;
  let Htmp := iFresh in
  let solve_bij _ :=
    match goal with |- _ = Some (_, (?l_t ↔h ?l_s)%I) =>
    iAssumptionCore || fail "sim_store: cannot find" l_t "↔h" l_s end in
  sim_pures_int;
  lazymatch goal with
  | |- envs_entails _ (sim_expr ?Φ ?π ?e_t ?e_s) =>
    first
      [reshape_expr e_t ltac:(fun K_t e_t' =>
        reshape_expr e_s ltac:(fun K_s e_s' =>
          eapply (tac_bij_store _ _ _ K_t K_s _ _ _ _ _)))
      |fail 1 "sim_store: cannot find 'Store' in" e_t " or " e_s];
    [solve_bij ()
    | pm_reduce
    |pm_reduce; sim_finish]
  | _ => fail "sim_store: not a 'sim'"
  end.

Tactic Notation "sim_free" :=
  to_sim;
  let solve_bij _ :=
    match goal with |- _ = Some (_, (?l_t ↔h ?l_s)%I) =>
    iAssumptionCore || fail "sim_free: cannot find" l_t "↔h" l_s end in
  sim_pures_int;
  lazymatch goal with
  | |- envs_entails _ (sim_expr ?Φ ?π ?e_t ?e_s) =>
    first
      [reshape_expr e_t ltac:(fun K_t e_t' =>
        reshape_expr e_s ltac:(fun K_s e_s' =>
          eapply (tac_bij_freeN _ _ _ K_t K_s _ _ _ _ _)))
      |fail 1 "sim_free: cannot find 'FreeN' in" e_t " or " e_s];
    [solve_bij ()
    |pm_reduce; sim_finish]
  | _ => fail "sim_free: not a 'sim'"
  end.
