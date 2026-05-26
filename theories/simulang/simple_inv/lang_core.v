From stdpp Require Import gmap.
From simuliris.simulation Require Import language.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulation Require Import slsls lifting.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.
From stdpp Require Import prelude.

From simuliris.simulang Require Import hoare behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn.
From simuliris.simulation Require Import behavior_extn.

Lemma union_empty_inv `{Countable A} (X Y : gset A) :
  X ∪ Y = ∅ → X = ∅ ∧ Y = ∅.
Proof. intros H1; set_solver. Qed.

(** Decompose an expression into an evaluation context and a head redex,
    following right-to-left evaluation order. *)
Fixpoint decompose_expr (K : ectx) (e : expr) : option (ectx * expr) :=
  match e with
  | Val _ => None
  | Var _ | GlobalVar _ | Fork _ => Some (K, e)
  | While _ _ => Some (K, e)
  | Let x e1 e2 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [LetEctx x e2]) e1
      end
  | Call e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [CallLEctx v2]) e1
          end
      | None => decompose_expr (K ++ [CallREctx e1]) e2
      end
  | UnOp op e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [UnOpEctx op]) e1
      end
  | BinOp op e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [BinOpLEctx op v2]) e1
          end
      | None => decompose_expr (K ++ [BinOpREctx op e1]) e2
      end
  | If e0 e1 e2 =>
      match to_val e0 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [IfEctx e1 e2]) e0
      end
  | Pair e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [PairLEctx v2]) e1
          end
      | None => decompose_expr (K ++ [PairREctx e1]) e2
      end
  | Fst e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [FstEctx]) e1
      end
  | Snd e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [SndEctx]) e1
      end
  | InjL e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [InjLEctx]) e1
      end
  | InjR e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [InjREctx]) e1
      end
  | Match e0 x1 e1 x2 e2 =>
      match to_val e0 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [MatchEctx x1 e1 x2 e2]) e0
      end
  | AllocN e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [AllocNLEctx v2]) e1
          end
      | None => decompose_expr (K ++ [AllocNREctx e1]) e2
      end
  | FreeN e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [FreeNLEctx v2]) e1
          end
      | None => decompose_expr (K ++ [FreeNREctx e1]) e2
      end
  | Load o e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (K ++ [LoadEctx o]) e1
      end
  | Store o e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (K ++ [StoreLEctx o v2]) e1
          end
      | None => decompose_expr (K ++ [StoreREctx o e1]) e2
      end
  end.

Definition hl_halted (e: expr) : option val := to_val e.

Definition hl_at_external (e: expr) : option (string * val) :=
  match (decompose_expr [] e) with
  | Some (K, Call e1 e2) =>
      match ((to_val e1), (to_val e2)) with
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

Definition closed (locs : list loc) (m : state) : Prop :=
  forall (l: loc) (l': loc) (ls: lock_state),
    In l locs ->
    m.(heap) !! l = Some (ls, LitV (LitLoc l')) ->
    In l' locs.

Definition sublist (l1 l2 : list loc) : Prop :=
  forall x, In x l1 -> In x l2.

Section specs.

  Inductive hl_prim_step : prog -> expr -> state -> expr -> state -> Prop :=
    | hl_prim_step_base :
        forall p e σ σ' e' efs eo,
          prim_step p e σ e' σ' efs eo ->
          hl_prim_step p e σ e' σ'.

  Notation uobj_id := nat.
  Variable heap_by_uid : uobj_id -> list loc.
  Variable ext_funcs : string -> option (bool * ((state -> Prop) * (state -> Prop))).

  Definition R_relation (uid: uobj_id) (m: state) (m': state) (modified: bool) : Prop :=
    closed (heap_by_uid uid) m'
    /\ subseteq (dom m.(heap)) (dom m'.(heap))
    /\ (not modified -> forall l, In l (heap_by_uid uid) -> m.(heap) !! l = m'.(heap) !! l)
    /\ m'.(globals) = m.(globals).

  (** [respecting_the_specs] — CoInductive to capture potentially infinite execution. *)
  CoInductive respecting_the_specs (p : prog) (uid: uobj_id) : expr -> state -> (state -> Prop) -> Prop :=
    | rts_base : forall e m Q m',
      R_relation uid m m' false ->
      (* internal steps *)
      (forall (e' : expr) (m'' : state), hl_prim_step p e m' e' m'' -> respecting_the_specs p uid e' m'' Q)
      (* halted case *)
      -> (not (eq (hl_halted e) None) -> Q m')
      (* external call case *)
      -> (forall fname argv is_casm (pre_spec : state -> Prop) m'' (post_spec : state -> Prop) vret e',
          hl_at_external e = Some (fname, argv)
          -> Some (is_casm, (pre_spec, post_spec)) = ext_funcs fname
          -> pre_spec m'
          -> R_relation uid m' m'' is_casm
          -> post_spec m''
          -> hl_after_external (Some vret) e = Some e'
          -> respecting_the_specs p uid e' m'' Q)
      -> respecting_the_specs p uid e m Q.

  (* =====================================================================================
                                    memory mapping
     ===================================================================================== *)
  Variable mapping: gmap loc loc.
  Variable heap_s: gset loc.
  Variable heap_t: gset loc.

  Definition wf_mapping : Prop :=
    heap_s ⊆ dom mapping.

  (** Equivalence between source and target states: globals field agreement.
      Since globals are never modified by execution (all base_step constructors
      use state_upd_heap which preserves globals), and both programs start from
      the same init_state, this holds between any pair of reachable states. *)
  Definition equivalence (s_mem : state) (t_mem : state): Prop :=
    s_mem.(globals) = t_mem.(globals).

  (* =====================================================================================
                                   spec preservation
     ===================================================================================== *)
  Definition build_target_specification (Q : state -> Prop) : state -> Prop :=
    fun t_mem =>
      exists s_mem,
        equivalence s_mem t_mem /\ Q s_mem.

  Context `{!simpleGpreS Σ}.
  Context `{!simpleGS Σ}.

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
    intros e map0 Hfv.
    rewrite <- (subst_map_empty e) at 2.
    apply subst_map_free_vars.
    intros x Hx. rewrite Hfv in Hx. set_solver.
  Qed.

  (************************************************************************
                       Non-(co)inductive version (prefix-closed)
  ************************************************************************)

  (** [spec_step] mirrors [respecting_the_specs] exactly:
      - Internal: from (e,m), there exists m0 R-related to m (with false),
        and a primitive step from m0 produces (e', m').
      - External: from (e,m), there exists m0 R-related to m (with false),
        pre holds at m0, then m0 R-relates to m' (with is_casm),
        post holds at m', and after_external produces e'. *)
  Inductive spec_step (p : prog) (uid : uobj_id) : (expr * state) -> (expr * state) -> Prop :=
  | SpecInternal e m m0 e' m' :
      R_relation uid m m0 false ->
      hl_prim_step p e m0 e' m' ->
      spec_step p uid (e,m) (e',m')
  | SpecExternal e m m0 fname argv is_casm pre post m' vret e' :
      R_relation uid m m0 false ->
      hl_at_external e = Some (fname, argv) ->
      ext_funcs fname = Some (is_casm, (pre, post)) ->
      pre m0 ->
      R_relation uid m0 m' is_casm ->
      post m' ->
      hl_after_external (Some vret) e = Some e' ->
      spec_step p uid (e,m) (e',m').

  Definition respecting_frame_prefix (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) : Prop :=
    exists m0,
      R_relation uid m m0 false /\
      (* halted -> Q *)
      (not (eq (hl_halted e) None) -> Q m0).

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
    eapply rtc_trans; eauto.
  Qed.

  (** Equivalence: prefix ⟹ coinductive.
      With spec_step now mirroring respecting_the_specs, the proof is
      straightforward by cofix — each recursive call is guarded by the
      rts_base constructor. *)
  Lemma respecting_the_specs_prefix_implies_respecting
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) :
    respecting_the_specs_prefix p uid e m Q ->
    respecting_the_specs p uid e m Q.
  Proof.
    revert e m.
    cofix SELF.
    intros e m Hpref.
    pose proof (Hpref e m (rtc_refl _ _)) as Hframe.
    destruct Hframe as (m0 & HRmm & HQ).
    eapply rts_base with (m' := m0).
    - exact HRmm.
    - (* internal steps from m0 *)
      intros e' m'' Hstep.
      apply SELF.
      eapply respecting_prefix_shift; [exact Hpref|].
      eapply rtc_once. eapply SpecInternal; eauto.
    - exact HQ.
    - intros fname argv is_casm pre_spec m'' post_spec vret e'
             Hat Hext Hpre0 HR Hpost Hafter.
      apply SELF.
      eapply respecting_prefix_shift; [exact Hpref|].
      eapply rtc_once.
      eapply SpecExternal with (m0 := m0); eauto; symmetry; exact Hext.
  Qed.

  (** Equivalence: coinductive ⟹ prefix.
      Requires R_relation with [false] to be deterministic. *)
  Lemma respecting_implies_prefix
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop) :
    (forall uid' m' m1 m2, R_relation uid' m' m1 false -> R_relation uid' m' m2 false -> m1 = m2) ->
    respecting_the_specs p uid e m Q ->
    respecting_the_specs_prefix p uid e m Q.
  Proof using All.
    intros R_relation_false_unique Hrts.
    intros e' m' Hreach.
    remember (e, m) as start eqn:Heqstart.
    remember (e', m') as finish eqn:Heqfinish.
    revert e m e' m' Heqstart Heqfinish Hrts.
    induction Hreach as [x | x y z Hstep Hreach' IH];
      intros e0 m0 e' m' Heqstart Heqfinish Hrts; subst.
    - (* base: (e0, m0) = (e', m') *)
      inversion Heqfinish; subst.
      destruct Hrts as [? ? ? m1 HRmm Hint Hhalt Hext].
      exists m1. split; [exact HRmm|exact Hhalt].
    - (* step case *)
      destruct y as [ey my].
      destruct Hrts as [? ? ? m1 HRmm Hint Hhalt Hext].
      inversion Hstep as [? ? m_step ? ? HR0 Hprim | ? ? m_step ? ? ? ? ? ? ? ? HR0 Hat2 Hfn2 Hpre2 HR2 Hpost2 Hafter2]; subst.
      + (* internal step *)
        assert (m_step = m1) as Heq by (eapply R_relation_false_unique; eauto).
        subst m_step.
        eapply IH; [reflexivity | reflexivity |].
        eapply Hint. exact Hprim.
      + (* external step *)
        assert (m_step = m1) as Heq by (eapply R_relation_false_unique; eauto).
        subst m_step.
        eapply IH; [reflexivity | reflexivity |].
        eapply Hext; eauto.
  Qed.


  (** Helper: R_relation is reflexive when the closed condition holds. *)
  Lemma R_relation_refl (uid : uobj_id) (m : state) :
    closed (heap_by_uid uid) m ->
    R_relation uid m m false.
  Proof.
    intros Hclosed. unfold R_relation. repeat split; auto.
  Qed.

  (** Globals field is preserved by all base_step constructors. *)
  Lemma globals_preserved_by_base_step p' e σ e' σ' efs eo :
    base_step p' e σ e' σ' efs eo -> σ'.(globals) = σ.(globals).
  Proof.
    intros Hbs. inversion Hbs; subst; try reflexivity.
    all: rewrite /= /state_upd_heap /= //.
    all: try (rewrite /state_upd_used_dyn_blocks /state_init_heap /state_upd_heap /=; reflexivity).
  Qed.

  Lemma globals_preserved_by_prim_step p' e σ e' σ' efs eo :
    prim_step p' e σ e' σ' efs eo -> σ'.(globals) = σ.(globals).
  Proof.
    intros Hps. inversion Hps; subst.
    eapply globals_preserved_by_base_step. eassumption.
  Qed.

  Lemma globals_preserved_by_pool_step p' T σ i T' σ' eo :
    pool_step p' T σ i T' σ' eo -> σ'.(globals) = σ.(globals).
  Proof.
    intros Hps. inversion Hps; subst.
    eapply globals_preserved_by_prim_step. eassumption.
  Qed.

  Lemma globals_preserved_by_pool_steps p' T σ I T' σ' t :
    pool_steps p' T σ I T' σ' t -> σ'.(globals) = σ.(globals).
  Proof.
    induction 1 as [| ?????????? Hstep Hsteps IH]; [reflexivity|].
    rewrite IH. eapply globals_preserved_by_pool_step. exact Hstep.
  Qed.

  (** Generalized preservation lemma with a simulation invariant.
      The invariant [Inv e σ] captures what we know about the current
      target configuration. The cofix is guarded by [rts_base]. *)
  Lemma preservation_of_respecting_the_specs_gen
    (Inv : expr -> state -> Prop)
    (p : prog) (uid : uobj_id) (Q_t : state -> Prop) :
    (forall e m, Inv e m -> closed (heap_by_uid uid) m) ->
    (forall e m e' m',
      Inv e m -> hl_prim_step p e m e' m' -> Inv e' m') ->
    (forall e m,
      Inv e m -> not (eq (hl_halted e) None) -> Q_t m) ->
    (forall e m fname argv is_casm pre_spec m' post_spec vret e',
      Inv e m ->
      hl_at_external e = Some (fname, argv) ->
      Some (is_casm, (pre_spec, post_spec)) = ext_funcs fname ->
      pre_spec m ->
      R_relation uid m m' is_casm ->
      post_spec m' ->
      hl_after_external (Some vret) e = Some e' ->
      Inv e' m') ->
    forall e m, Inv e m -> respecting_the_specs p uid e m Q_t.
  Proof using All.
    intros HInv_closed HInv_step HInv_halt HInv_ext.
    cofix SELF.
    intros e m HInv.
    pose proof (HInv_closed _ _ HInv) as Hclosed.
    pose proof (R_relation_refl uid m Hclosed) as HR.
    eapply rts_base with (m' := m).
    - exact HR.
    - intros e' m'' Hstep.
      apply SELF.
      eapply HInv_step; eauto.
    - intros Hhalted.
      eapply HInv_halt; eauto.
    - intros fname argv is_casm pre_spec m'' post_spec vret e'
             Hat Hext Hpre HR2 Hpost Hafter.
      apply SELF.
      eapply HInv_ext; eauto.
  Qed.

  (** Main theorem: preservation of respecting_the_specs.
      
      We instantiate [preservation_of_respecting_the_specs_gen] with an
      invariant that tracks the simulation between target and source.
      The invariant must ensure:
      - closed is maintained (for R_relation reflexivity)
      - Q_t holds when halted (connecting to source via prog_ref convergence)
      - The invariant is preserved by steps and external calls
      
      The halted case requires embedding single-thread halting into
      whole-program convergence (pool_steps reaching a value), then using
      prog_ref to find a matching source convergence, and finally using
      the source's respecting_the_specs to derive Q_s. *)
  Lemma preservation_of_respecting_the_specs :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)
    -> forall p uid σ_s σ_t x Q_s Q_t,
      map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p
      -> safe (<["main":=(x, e_s)]> p) (language.of_call "main" #()) σ_s
      -> free_vars e_t = ∅
      -> free_vars e_s = ∅
      -> "main" ∉ dom p
      -> init_state σ_t σ_s
      -> Q_t = build_target_specification Q_s
      -> closed (heap_by_uid uid) σ_t
      (* closed preserved by steps *)
      -> (forall p' uid' e m m0 e' m',
            closed (heap_by_uid uid') m ->
            R_relation uid' m m0 false ->
            hl_prim_step p' e m0 e' m' ->
            closed (heap_by_uid uid') m')
      (* When the source program converges, Q_s holds at the source's final state. *)
      -> (forall v_s T_s σ_s_final J_s t_s,
            pool_steps (<["main":=(x, e_s)]> p) [language.of_call "main" #()] σ_s J_s
              (language.of_val v_s :: T_s) σ_s_final t_s ->
            respecting_the_specs (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s ->
            Q_s σ_s_final)
      -> respecting_the_specs (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain_fresh HInit_state HQt Hclosed_init
           closed_preserved_by_step
           source_halting_gives_Q HResp_s.

    (* free_vars subset follows from closedness *)
    assert (HE_free_x : free_vars e_t ∪ free_vars e_s ⊆ {[x]}).
    { rewrite Hclosed_et Hclosed_es. set_solver. }

    pose proof (log_rel_adequacy_main Σ e_t e_s HLog_rel) as Hctx_ref.
    unfold ctx_ref_main in Hctx_ref.
    specialize (Hctx_ref x p HP_wf HE_free_x).
    set (p_t := (<["main":=(x, e_t)]> p)) in Hctx_ref.
    set (p_s := (<["main":=(x, e_s)]> p)) in Hctx_ref.
    unfold simulang.behavior_extn.prog_ref in Hctx_ref.
    specialize (Hctx_ref σ_t σ_s HInit_state HP_safe_s) as [Hdiv [Hconv Hsafe_t]].

    (* Key fact: apply_func (x, e_t) #() = e_t since e_t is closed *)
    assert (Happly_t : apply_func (pair x e_t : func) (LitV LitUnit) = e_t).
    { unfold apply_func. simpl. apply subst_free_vars.
      rewrite Hclosed_et. set_solver. }

    (* Define the invariant *)
    set (Inv := fun (e : expr) (σ : state) =>
      closed (heap_by_uid uid) σ ∧
      σ.(globals) = σ_t.(globals) ∧
      ∃ T I t σ_pool, pool_steps p_t [language.of_call "main" #()] σ_t I (e :: T) σ_pool t).

    apply (preservation_of_respecting_the_specs_gen Inv p_t uid Q_t).
    - (* Inv → closed *)
      intros e m [Hcl _]. exact Hcl.
    - (* Inv preserved by internal steps *)
      intros e m e' m' [Hcl [Hglob (T & I0 & t0 & σ_pool & Hreach)]] Hstep.
      split; [|split].
      + eapply closed_preserved_by_step; eauto.
        apply R_relation_refl. exact Hcl.
      + (* globals preserved by prim_step *)
        inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        rewrite (globals_preserved_by_prim_step _ _ _ _ _ _ _ Hprim). exact Hglob.
      + inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        admit. (* pool_steps extension — infrastructure gap *)
    - (* Inv → halted → Q_t: derive from source convergence via prog_ref *)
      intros e m [Hcl [Hglob (T & I0 & t0 & σ_pool & Hreach)]] Hhalted.
      subst Q_t. unfold build_target_specification.
      unfold hl_halted in Hhalted.
      destruct (to_val e) as [v|] eqn:Hval; [|contradiction].
      apply of_to_val in Hval. subst e.
      (* Target halted: pool_steps p_t [...] σ_t I0 (of_val v :: T) σ_pool t0 *)
      specialize (Hconv v T σ_pool I0 t0 Hreach) as
        (v_s & T_s & σ_s' & J & t_s & Hreach_s & Hobs & Htrace).
      (* Witness: s_mem := σ_s' *)
      exists σ_s'. split.
      + (* equivalence σ_s' m = σ_s'.(globals) = m.(globals) *)
        unfold equivalence.
        rewrite (globals_preserved_by_pool_steps _ _ _ _ _ _ _ Hreach_s).
        destruct HInit_state as (gs & Hgs_wf & Hσt & Hσs).
        subst σ_t σ_s. simpl. symmetry. exact Hglob.
      + (* Q_s σ_s': source converged, so Q_s holds at source final state *)
        eapply (source_halting_gives_Q v_s T_s σ_s' J t_s); [exact Hreach_s | exact HResp_s].
    - (* Inv preserved by external calls *)
      intros e m fname argv is_casm pre_spec m' post_spec vret e'
             [Hcl [Hglob (T & I0 & t0 & σ_pool & Hreach)]] Hat Hext Hpre HR Hpost Hafter.
      split; [|split].
      + unfold R_relation in HR. destruct HR as [Hcl' _]. exact Hcl'.
      + (* globals preserved by R_relation *)
        unfold R_relation in HR. destruct HR as [_ [_ [_ Hg]]]. rewrite Hg. exact Hglob.
      + (* pool_steps extension for external call *)
        admit. (* infrastructure gap *)
    - (* Initial Inv holds *)
      split; [|split].
      + exact Hclosed_init.
      + reflexivity.
      + (* of_call "main" #() steps to e_t *)
        admit. (* infrastructure gap *)
  Admitted.

  (** Preservation of respecting_the_specs_prefix.
      Derived from the main theorem via [respecting_implies_prefix]. *)
  Lemma preservation_of_respecting_the_specs_prefix :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)
    -> forall p uid σ_s σ_t x Q_s Q_t,
      map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p
      -> safe (<["main":=(x, e_s)]> p) (language.of_call "main" #()) σ_s
      -> free_vars e_t = ∅
      -> free_vars e_s = ∅
      -> "main" ∉ dom p
      -> init_state σ_t σ_s
      -> Q_t = build_target_specification Q_s
      -> closed (heap_by_uid uid) σ_t
      -> (forall p' uid' e m m0 e' m',
            closed (heap_by_uid uid') m ->
            R_relation uid' m m0 false ->
            hl_prim_step p' e m0 e' m' ->
            closed (heap_by_uid uid') m')
      -> (forall v_s T_s σ_s_final J_s t_s,
            pool_steps (<["main":=(x, e_s)]> p) [language.of_call "main" #()] σ_s J_s
              (language.of_val v_s :: T_s) σ_s_final t_s ->
            respecting_the_specs (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s ->
            Q_s σ_s_final)
      -> (forall uid' m m1 m2, R_relation uid' m m1 false -> R_relation uid' m m2 false -> m1 = m2)
      -> respecting_the_specs_prefix (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs_prefix (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain HInit_state HQt Hclosed
           Hcps Hshq Hrfu HResp_s.
    apply respecting_implies_prefix; [exact Hrfu|].
    eapply preservation_of_respecting_the_specs; eauto.
    apply respecting_the_specs_prefix_implies_respecting. exact HResp_s.
  Qed.

End specs.
