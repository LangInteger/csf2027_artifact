From stdpp Require Import gmap.
From simuliris.simulation Require Import language .
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulation Require Import slsls lifting .
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.
From stdpp Require Import prelude.

From simuliris.simulang Require Import hoare behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn.

Lemma union_empty_inv `{Countable A} (X Y : gset A) :
  X ∪ Y = ∅ → X = ∅ ∧ Y = ∅.
Proof. intros H1; set_solver. Qed.

Definition hl_halted (e: expr) : option val := to_val e.

Definition hl_at_external (e: expr) : option (string * val) :=
  match (decompose_expr [] e) with
  | Some (K, Call e1 e2) => 
      match ((to_val e1), (to_val e2)) with
      (* and the parameter has been a value *)
      | (Some (LitV (LitFn f)), Some argv) => Some (f, argv)
      | _ => None
      end
  | _ => None
  end.

Definition hl_after_external (vret: option val) (e: expr) : option expr :=
  match vret with
  | Some v => 
      match (decompose_expr [] e) with
      | Some (K, Call e1 e2) => 
          match ((to_val e1), (to_val e2)) with
          | (Some (LitV (LitFn f)), Some argv) => Some (fill K (of_val v))
          | _ => None
          end
      | _ => None
      end
  | None => None
  end.

Notation uobj_id := nat.
(* how to support pointer to pointer *)
Definition closed (locs : list loc) (m : state) : Prop :=
  forall (l: loc) (l': loc) (ls: lock_state),
    In l locs ->
    m.(heap) !! l = Some (ls, LitV (LitLoc l')) ->
    In l' locs.

Definition sublist (l1 l2 : list loc) : Prop :=
  forall x, In x l1 -> In x l2.

Section specs.

  (* =====================================================================================
                                    source level definition 
     ===================================================================================== *)

  Inductive hl_prim_step : prog -> expr -> state -> expr -> state -> Prop :=
    | hl_prim_step_base : 
        forall p e σ σ' e' efs,
          prim_step p e σ e' σ' efs ->
          hl_prim_step p e σ e' σ'.

  Notation uobj_id := nat.
  (* compartmentally pre-allocated heap space for uids *)
  Variable heap_by_uid : uobj_id -> list loc.  
  (* fname -> (isCasm func * (pre-cond, post-cond)) *)
  Variable ext_funcs : string -> option (bool * ((state -> Prop) * (state -> Prop))). 

  Definition R_relation (uid: uobj_id) (m: state) (m': state) (modified: bool) : Prop :=
    closed (heap_by_uid uid) m' 
    /\ subseteq (dom m.(heap)) (dom m'.(heap))
    /\ (not modified -> forall l, In l (heap_by_uid uid) -> m.(heap) !! l = m'.(heap) !! l).

  CoInductive respecting_the_specs (p : prog) (uid: uobj_id) (e : expr) (m : state) (Q : state -> Prop) : Prop :=
    | rts_base : 
      forall m', R_relation uid m m' false ->
      (* internal steps *)
      ((forall (e' : expr) (m'' : state), hl_prim_step p e m' e' m'' -> respecting_the_specs p uid e' m'' Q )
        (* halted case *)
        /\ (not (eq (hl_halted e) None) -> Q m')
        (* external call case *)
        /\ (forall fname argv is_casm (pre_spec : state -> Prop) m'' (post_spec : state -> Prop) vret e',
          (* m_extra satisfied the pre_sped of the external call *)
          hl_at_external e = Some (fname, argv)
          -> Some (is_casm, (pre_spec, post_spec) ) = ext_funcs fname
          -> pre_spec m'
          -> R_relation uid m' m'' is_casm
          -> post_spec m''
          -> hl_after_external (Some vret) e = Some e'
          -> respecting_the_specs p uid e' m'' Q) 
      ) -> respecting_the_specs p uid e m Q.

  (* =====================================================================================
                                    memory mapping 
     ===================================================================================== *)
  Variable mapping: gmap loc loc.
  Variable heap_s: gset loc.
  Variable heap_t: gset loc.

  Definition wf_mapping : Prop :=
    heap_s ⊆ dom mapping.

  Definition equivalence (s_mem : state) (t_mem : state): Prop :=
    wf_mapping ->
    (forall add_s, add_s ∈ heap_s ->
      match mapping !! add_s with
      | Some add_t => s_mem.(heap) !! add_s = t_mem.(heap) !! add_t
      | None => False
      end).

  (* =====================================================================================
                                   spec preservation 
     ===================================================================================== *)
  Definition build_target_specification (Q : state -> Prop) : state -> Prop :=
    fun t_mem =>
      exists s_mem,
        equivalence s_mem t_mem /\ Q s_mem.

  Context `{!simpleGS Σ}.
  Context {Λ : language}.

  Fixpoint do_mem_points_to_t (mem : list (loc * (lock_state * val))) : iProp Σ :=
    match mem with
    | [] => emp
    | (l, (ls, v)) :: xs => l ↦t v ∗ do_mem_points_to_t xs
    end.
  Fixpoint do_mem_points_to_s (mem : list (loc * (lock_state * val))) : iProp Σ :=
    match mem with
    | [] => emp
    | (l, (ls, v)) :: xs => l ↦s v ∗ do_mem_points_to_s xs
    end.

  Definition mem_points_to_t (mem : gmap loc (lock_state * val)) : iProp Σ :=
    do_mem_points_to_t (map_to_list mem).
  Definition mem_points_to_s (mem : gmap loc (lock_state * val)) : iProp Σ :=
    do_mem_points_to_s (map_to_list mem).

  Definition mem_equiv_rel s_mem t_mem :=
    (⌜equivalence s_mem t_mem⌝ 
      ∗ (mem_points_to_s s_mem.(heap)) 
      ∗ (mem_points_to_t t_mem.(heap)))%I.

  Definition mem_equiv_post_rel :=
    (λ e_t e_s, ∃ v_t v_s, ∃ s_mem t_mem, 
      ⌜e_t = of_val v_t⌝ ∗ ⌜e_s = of_val v_s⌝ ∗ val_rel v_t v_s
      ∗ ⌜equivalence s_mem t_mem⌝ 
      ∗ (mem_points_to_s s_mem.(heap)) 
      ∗ (mem_points_to_t t_mem.(heap)))%I.

  Lemma subst_map_with_no_free_vars :
    forall e map,
      free_vars e = ∅ ->
      subst_map map e = e.
  Proof.
    intros e map HNoFreeVars.
    induction e.
    - simpl. reflexivity.
    - unfold free_vars in HNoFreeVars. inversion HNoFreeVars.
    - simpl. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. admit.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H12 H3].
      apply union_empty_inv in H12. destruct H12 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2. apply IHe3 in H3.
      rewrite H1. rewrite H2. rewrite H3. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H12 H3].
      apply union_empty_inv in H12. destruct H12 as [H1 H2].
      apply IHe1 in H1. rewrite H1. admit.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
      rewrite H1. rewrite H2. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply IHe in H0. rewrite H0. reflexivity.
    - simpl. inversion HNoFreeVars.
      apply union_empty_inv in H0. destruct H0 as [H1 H2].
      apply IHe1 in H1. apply IHe2 in H2.
  Admitted.

  Context `{!simpleGpreS Σ}.
  Context `{!simpleGS Σ}.

  Lemma preservation_of_respecting_the_specs :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)
    -> forall p uid σ_s σ_t x Q_s Q_t,
      (* functions in p should be well-formed and closed *)
      map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p
      (* source p with main -> (x, e_s) have no undefined behavior *)
      -> safe (<["main":=(x, e_s)]> p) (language.of_call "main" #()) σ_s
      (* e_t and e_s are the function body and only use one free variable x *)
      -> free_vars e_t ∪ free_vars e_s ⊆ {[x]}
      (* σ_s σ_t should be equivalent in terms of global variables *)
      -> init_state σ_t σ_s
      -> Q_t = build_target_specification Q_s
      -> respecting_the_specs p uid e_s σ_s Q_s
      -> respecting_the_specs p uid e_t σ_t Q_t.
  Proof.
    intros e_s e_t HLog_rel p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s HE_free_x HInit_state HQt HResp_s.
    assert (ctx_wf []) as HEmp_ctx_wf. {
      unfold ctx_wf. unfold wf.gen_ctxi_wf. constructor.
    }

    (* 1. by log_rel_adequacy from log_rel to prog_ref *)
    pose proof (log_rel_adequacy Σ e_t e_s HLog_rel [] "main" x p HP_wf HEmp_ctx_wf) as Hctx_ref.
    assert (fill_ctx [] e_s = e_s) as HFill_emp_s. {
      constructor.
    }
    rewrite HFill_emp_s in Hctx_ref.
    assert (fill_ctx [] e_t = e_t) as HFill_emp_t. {
      constructor.
    }
    rewrite HFill_emp_t in Hctx_ref.
    specialize (Hctx_ref HE_free_x).

    (* 2. from prog_ref to prog_ref_alt *)
    set (p_t := (<["main":=(x, e_t)]> p)) in Hctx_ref.
    set (p_s := (<["main":=(x, e_s)]> p)) in Hctx_ref.
    change (prog_ref p_t p_s) in Hctx_ref.
    unfold prog_ref in Hctx_ref.  
    pose proof (simulation.behavior.prog_ref_to_alt init_state "main" #() obs_val p_t p_s Hctx_ref) as Hpr_alt.
    unfold behavior.prog_ref_alt in Hpr_alt.
    pose proof (Hpr_alt σ_t σ_s) as Hpr_alt.

    pose proof (HLog_rel _) as Hlog.

    cofix SELF.
    eapply rts_base with (m' := σ_t).
    - (* 1：R_relation uid σ_t σ_t false *)
      admit.
    - (* 2. three conjunction *)
      repeat split.
      + (* internal steps *)
        intros e' m'' Hstep.
        inversion Hstep as [?????? Hprim]; subst.
        admit.
      + (* halted case *)
        admit.
      + (* external call case *)
        admit.
  Admitted.


  (************************************************************************
                       With non-inductive RS
  ************************************************************************)

  (* non-(co)inductive version of respecting_the_specs *)
  Inductive spec_step (p : prog) (uid : uobj_id) : (expr * state) -> (expr * state) -> Prop :=
  | SpecInternal e m e' m' :
      hl_prim_step p e m e' m' ->
      spec_step p uid (e,m) (e',m')
  | SpecExternal e m fname argv is_casm pre post m' vret e' :
      hl_at_external e = Some (fname, argv) ->
      ext_funcs fname = Some (is_casm, (pre, post)) ->
      pre m ->
      R_relation uid m m' is_casm ->
      post m' ->
      hl_after_external (Some vret) e = Some e' ->
      spec_step p uid (e,m) (e',m').

  Definition spec_step_deterministic (p : prog) (uid : uobj_id) : Prop :=
    forall c c1 c2,
      spec_step p uid c c1 ->
      spec_step p uid c c2 ->
      c1 = c2.

  Definition respecting_frame_prefix (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) : Prop :=
    exists m0,
      R_relation uid m m0 false /\
      (* halted -> Q *)
      (not (eq (hl_halted e) None) -> Q m0) /\
      (* at external -> pre holds *)
      (forall fname argv is_casm pre post,
        hl_at_external e = Some (fname, argv) ->
        ext_funcs fname = Some (is_casm, (pre, post)) ->
        pre m0).

  Definition respecting_the_specs_prefix
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) : Prop :=
      forall e' m',
        rtc (spec_step p uid) (e, m) (e', m') ->
        respecting_frame_prefix p uid e' m' Q.

  Lemma respecting_prefix_shift
    (p : prog) (uid : uobj_id) (Q : state -> Prop)
    (e0 e1 : expr) (m0 m1 : state) :
    respecting_the_specs_prefix p uid e0 m0 Q ->
    rtc (spec_step p uid) (e0, m0) (e1, m1) ->
    respecting_the_specs_prefix p uid e1 m1 Q.
  Proof.
    intros Hpref Hreach e2 m2 Hreach2.
    eapply Hpref.
    (* eapply rtc_trans'; eauto. *)
  Admitted.

  Lemma respecting_the_specs_prefix_implies_respecting
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) :
    respecting_the_specs_prefix p uid e m Q ->
    respecting_the_specs p uid e m Q.
  Proof.
    revert e m.
    cofix SELF.
    intros e m Hpref.

    pose proof (Hpref e m (rtc_refl _ _)) as Hframe.
    destruct Hframe as (HRmm & HQ & Hpre).

    eapply rts_base with (m' := m).
    { admit. } 
    repeat split.
    - (* internal steps *)
      intros e' m'' Hstep.
      assert (Hreach1 : rtc (spec_step p uid) (e, m) (e', m'')).
      { eapply rtc_l.
        - eapply SpecInternal; exact Hstep.
        - apply rtc_refl.
      }
      (* Recurse on successor using shifted prefix property *)
      eapply SELF.
      admit.
      (* eapply (respecting_prefix_shift p uid Q e m e' m'' Hpref); eauto. *)
    - (* halted case *)
      (* exact HQ. *)
      admit.
    - (* external call case *)
      intros fname argv is_casm pre_spec m'' post_spec vret e'
             Hat Hext Hpre0 HR Hpost Hafter.
      assert (Hreach1 : rtc (spec_step p uid) (e, m) (e', m'')).
      { eapply rtc_l.
        - eapply SpecExternal; eauto.
        - apply rtc_refl.
      }
      eapply SELF.
      (* eapply (respecting_prefix_shift p uid Q e m e' m'' Hpref); eauto. *)
  Admitted.


  Lemma preservation_of_respecting_the_specs_prefix :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)
    -> forall p uid σ_s σ_t x Q_s Q_t,
      (* functions in p should be well-formed and closed *)
      map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p
      (* source p with main -> (x, e_s) have no undefined behavior *)
      -> safe (<["main":=(x, e_s)]> p) (language.of_call "main" #()) σ_s
      (* e_t and e_s are the function body and only use one free variable x *)
      -> free_vars e_t ∪ free_vars e_s ⊆ {[x]}
      (* σ_s σ_t should be equivalent in terms of global variables *)
      -> init_state σ_t σ_s
      -> Q_t = build_target_specification Q_s
      -> respecting_the_specs_prefix p uid e_s σ_s Q_s
      -> respecting_the_specs_prefix p uid e_t σ_t Q_t.
  Proof.
    intros e_s e_t HLog_rel p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s HE_free_x HInit_state HQt HResp_s.
    assert (ctx_wf []) as HEmp_ctx_wf. {
      unfold ctx_wf. unfold wf.gen_ctxi_wf. constructor.
    }

    (* 1. by log_rel_adequacy from log_rel to prog_ref *)
    pose proof (log_rel_adequacy Σ e_t e_s HLog_rel [] "main" x p HP_wf HEmp_ctx_wf) as Hctx_ref.
    assert (fill_ctx [] e_s = e_s) as HFill_emp_s. {
      constructor.
    }
    rewrite HFill_emp_s in Hctx_ref.
    assert (fill_ctx [] e_t = e_t) as HFill_emp_t. {
      constructor.
    }
    rewrite HFill_emp_t in Hctx_ref.
    specialize (Hctx_ref HE_free_x).

    (* 2. from prog_ref to prog_ref_alt *)
    set (p_t := (<["main":=(x, e_t)]> p)) in Hctx_ref.
    set (p_s := (<["main":=(x, e_s)]> p)) in Hctx_ref.
    change (prog_ref p_t p_s) in Hctx_ref.
    unfold prog_ref in Hctx_ref.  
    pose proof (simulation.behavior.prog_ref_to_alt init_state "main" #() obs_val p_t p_s Hctx_ref) as Hpr_alt.
    unfold behavior.prog_ref_alt in Hpr_alt.
    pose proof (Hpr_alt σ_t σ_s) as Hpr_alt.

    pose proof (HLog_rel _) as Hlog.
  Admitted.

End specs.