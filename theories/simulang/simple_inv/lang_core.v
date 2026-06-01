From stdpp Require Import gmap.
From simuliris.simulation Require Import language.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulation Require Import slsls lifting.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.
From stdpp Require Import prelude.

From simuliris.simulang Require Import hoare behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn refl.
From simuliris.simulation Require Import behavior_extn.
From simuliris.logic Require Import satisfiable.
From simuliris.simulang Require Import gen_refl wf gen_adequacy_extn.
From simuliris.simulation Require Import gen_log_rel adequacy_extn closed_sim.

Lemma union_empty_inv `{Countable A} (X Y : gset A) :
  X ∪ Y = ∅ → X = ∅ ∧ Y = ∅.
Proof. intros H1; set_solver. Qed.

(** Decompose an expression into an evaluation context and a head redex,
    following right-to-left evaluation order.
    The accumulator K is the context BUILT SO FAR, with the head being the innermost. *)
Fixpoint decompose_expr (K : ectx) (e : expr) : option (ectx * expr) :=
  match e with
  | Val _ => None
  | Var _ | GlobalVar _ | Fork _ => Some (K, e)
  | While _ _ => Some (K, e)
  | Let x e1 e2 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (LetEctx x e2 :: K) e1
      end
  | Call e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (CallLEctx v2 :: K) e1
          end
      | None => decompose_expr (CallREctx e1 :: K) e2
      end
  | UnOp op e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (UnOpEctx op :: K) e1
      end
  | BinOp op e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (BinOpLEctx op v2 :: K) e1
          end
      | None => decompose_expr (BinOpREctx op e1 :: K) e2
      end
  | If e0 e1 e2 =>
      match to_val e0 with
      | Some _ => Some (K, e)
      | None => decompose_expr (IfEctx e1 e2 :: K) e0
      end
  | Pair e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (PairLEctx v2 :: K) e1
          end
      | None => decompose_expr (PairREctx e1 :: K) e2
      end
  | Fst e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (FstEctx :: K) e1
      end
  | Snd e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (SndEctx :: K) e1
      end
  | InjL e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (InjLEctx :: K) e1
      end
  | InjR e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (InjREctx :: K) e1
      end
  | Match e0 x1 e1 x2 e2 =>
      match to_val e0 with
      | Some _ => Some (K, e)
      | None => decompose_expr (MatchEctx x1 e1 x2 e2 :: K) e0
      end
  | AllocN e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (AllocNLEctx v2 :: K) e1
          end
      | None => decompose_expr (AllocNREctx e1 :: K) e2
      end
  | FreeN e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (FreeNLEctx v2 :: K) e1
          end
      | None => decompose_expr (FreeNREctx e1 :: K) e2
      end
  | Load o e1 =>
      match to_val e1 with
      | Some _ => Some (K, e)
      | None => decompose_expr (LoadEctx o :: K) e1
      end
  | Store o e1 e2 =>
      match to_val e2 with
      | Some v2 =>
          match to_val e1 with
          | Some _ => Some (K, e)
          | None => decompose_expr (StoreLEctx o v2 :: K) e1
          end
      | None => decompose_expr (StoreREctx o e1 :: K) e2
      end
  end.

(** Soundness: decompose_expr produces a context that fills to the original expression.
    The accumulator K is at the tail of the produced context (outermost). *)
Lemma decompose_expr_sound_gen K e K' e' :
  decompose_expr K e = Some (K', e') →
  ∃ K_inner, K' = K_inner ++ K ∧ fill K_inner e' = e.
Proof.
  revert K K' e'.
  induction e; intros K K' e' Hde; simpl in Hde; try discriminate;
    try (injection Hde as <- <-; exists []; split; reflexivity).
  - (* Let *) destruct (to_val e1) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [LetEctx x e2]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Call *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [CallLEctx v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [CallREctx e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* UnOp *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [UnOpEctx op]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* BinOp *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [BinOpLEctx op v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [BinOpREctx op e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* If *) destruct (to_val e1) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [IfEctx e2 e3]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Pair *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [PairLEctx v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [PairREctx e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Fst *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [FstEctx]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Snd *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [SndEctx]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* InjL *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [InjLEctx]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* InjR *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [InjREctx]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Match *) destruct (to_val e1) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [MatchEctx x1 e2 x2 e3]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* AllocN *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [AllocNLEctx v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [AllocNREctx e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* FreeN *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [FreeNLEctx v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [FreeNREctx e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Load *) destruct (to_val e) eqn:Hv1.
    + injection Hde as <- <-. exists []. split; reflexivity.
    + apply IHe in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [LoadEctx o]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
  - (* Store *) destruct (to_val e2) eqn:Hv2.
    + destruct (to_val e1) eqn:Hv1.
      * injection Hde as <- <-. exists []. split; reflexivity.
      * apply IHe1 in Hde as (K_inner & Hk_eq & Hfill).
        exists (K_inner ++ [StoreLEctx o v]).
        rewrite -app_assoc. simpl. split; [exact Hk_eq|].
        rewrite fill_app. simpl. rewrite Hfill.
        apply of_to_val in Hv2 as ->. reflexivity.
    + apply IHe2 in Hde as (K_inner & Hk_eq & Hfill).
      exists (K_inner ++ [StoreREctx o e1]).
      rewrite -app_assoc. simpl. split; [exact Hk_eq|].
      rewrite fill_app. simpl. rewrite Hfill. reflexivity.
Qed.

(** Specialized soundness for decompose_expr starting with empty context. *)
Lemma decompose_expr_sound e K' e' :
  decompose_expr [] e = Some (K', e') → fill K' e' = e.
Proof.
  intros Hde. apply decompose_expr_sound_gen in Hde as (K_inner & Heq & Hfill).
  rewrite app_nil_r in Heq. subst K'. exact Hfill.
Qed.

Definition hl_halted (e: expr) : option val := to_val e.

Definition hl_at_external (p : prog) (e: expr) : option (string * val) :=
  match (decompose_expr [] e) with
  | Some (K, Call e1 e2) =>
      match ((to_val e1), (to_val e2)) with
      | (Some (LitV (LitFn f)), Some argv) =>
          (* Only return Some if f is truly external (not in p) *)
          match p !! f with
          | None => Some (f, argv)
          | Some _ => None
          end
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

(** When hl_at_external p e returns Some (fname, argv), we can extract:
    - A context K such that fill K (Call ...) = e
    - p !! fname = None (truly external) *)
Lemma hl_at_external_inv p e fname argv :
  hl_at_external p e = Some (fname, argv) →
  ∃ K, fill K (Call (Val (LitV (LitFn fname))) (Val argv)) = e ∧ p !! fname = None.
Proof.
  intros Hat. unfold hl_at_external in Hat.
  destruct (decompose_expr [] e) as [[K e_call]|] eqn:Hde; [|discriminate].
  destruct e_call; try discriminate.
  destruct (to_val e_call1) as [vfn|] eqn:Hv1; [|discriminate].
  destruct vfn as [lfn| | |]; try discriminate.
  destruct lfn; try discriminate.
  destruct (to_val e_call2) as [varg|] eqn:Hv2; [|discriminate].
  destruct (p !! fn) as [pfn|] eqn:Hpt; [discriminate|].
  inversion Hat as [[Hf Ha]]. subst fn varg.
  exists K. split; [|exact Hpt].
  pose proof (decompose_expr_sound _ _ _ Hde) as Hfill.
  apply of_to_val in Hv1.
  apply of_to_val in Hv2.
  rewrite -Hfill -Hv1 -Hv2. reflexivity.
Qed.

(** When both hl_at_external and hl_after_external return Some, the K is the same. *)
Lemma hl_after_external_inv p e e' vret fname argv :
  hl_at_external p e = Some (fname, argv) →
  hl_after_external (Some vret) e = Some e' →
  ∃ K, fill K (Call (Val (LitV (LitFn fname))) (Val argv)) = e ∧
       fill K (Val vret) = e' ∧ p !! fname = None.
Proof.
  intros Hat Hafter.
  unfold hl_at_external in Hat.
  unfold hl_after_external in Hafter.
  destruct (decompose_expr [] e) as [[K_d e_call]|] eqn:Hde; [|discriminate].
  destruct e_call; try discriminate.
  destruct (to_val e_call1) as [vfn|] eqn:Hv1; [|discriminate].
  destruct vfn as [lfn| | |]; try discriminate.
  destruct lfn; try discriminate.
  destruct (to_val e_call2) as [varg|] eqn:Hv2; [|discriminate].
  destruct (p !! fn) as [pfn|] eqn:Hpt; [discriminate|].
  inversion Hat as [[Hf Ha]]. subst fn varg.
  inversion Hafter as [Heq]. subst e'.
  exists K_d. split; [|split].
  - pose proof (decompose_expr_sound _ _ _ Hde) as Hfill.
    apply of_to_val in Hv1.
    apply of_to_val in Hv2.
    rewrite -Hfill -Hv1 -Hv2. reflexivity.
  - reflexivity.
  - exact Hpt.
Qed.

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

  (** [respecting_the_specs] — CoInductive to capture potentially infinite execution.
      The three cases (internal step, halted, external call) are connected by conjunction:
      only the applicable case needs to hold at any given expression. *)
  CoInductive respecting_the_specs (p : prog) (uid: uobj_id) : expr -> state -> (state -> Prop) -> Prop :=
    | rts_base : forall e m Q m',
      R_relation uid m m' false ->
      (* All three cases as a conjunction — only the applicable one matters *)
      ((forall (e' : expr) (m'' : state), hl_prim_step p e m' e' m'' -> respecting_the_specs p uid e' m'' Q)
      /\ (not (eq (hl_halted e) None) -> Q m')
      /\ (forall fname argv is_casm (pre_spec : state -> Prop) m'' (post_spec : state -> Prop) vret e',
          hl_at_external p e = Some (fname, argv)
          -> Some (is_casm, (pre_spec, post_spec)) = ext_funcs fname
          -> pre_spec m'
          -> R_relation uid m' m'' is_casm
          -> post_spec m''
          -> after_external vret fname argv  (* vret is a valid external return *)
          -> hl_after_external (Some vret) e = Some e'
          -> respecting_the_specs p uid e' m'' Q))
      -> respecting_the_specs p uid e m Q.

  (* =====================================================================================
                                    memory mapping
     ===================================================================================== *)
  Variable mapping: gmap loc loc.
  Variable heap_s: gset loc.
  Variable heap_t: gset loc.

  Definition wf_mapping : Prop :=
    heap_s ⊆ dom mapping.

  (** Equivalence between source and target states:
      - Same set of global variable names
      - Values at global locations are observationally equivalent *)
  Definition equivalence (s_mem : state) (t_mem : state): Prop :=
    s_mem.(globals) = t_mem.(globals) ∧
    ∀ n, n ∈ s_mem.(globals) →
      ∀ ls v_s v_t,
        s_mem.(heap) !! (global_loc n) = Some (ls, v_s) →
        t_mem.(heap) !! (global_loc n) = Some (ls, v_t) →
        obs_val v_t v_s.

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
      hl_at_external p e = Some (fname, argv) ->
      ext_funcs fname = Some (is_casm, (pre, post)) ->
      pre m0 ->
      R_relation uid m0 m' is_casm ->
      post m' ->
      after_external vret fname argv ->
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
    - repeat split.
      + (* internal steps from m0 *)
        intros e' m'' Hstep.
        apply SELF.
        eapply respecting_prefix_shift; [exact Hpref|].
        eapply rtc_once. eapply SpecInternal; eauto.
      + exact HQ.
      + intros fname argv is_casm pre_spec m'' post_spec vret e'
               Hat Hext Hpre0 HR Hpost Hae Hafter.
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
      destruct Hrts as [? ? ? m1 HRmm [Hint [Hhalt Hext]]].
      exists m1. split; [exact HRmm|exact Hhalt].
    - (* step case *)
      destruct y as [ey my].
      destruct Hrts as [? ? ? m1 HRmm [Hint [Hhalt Hext]]].
      inversion Hstep as [? ? m_step ? ? HR0 Hprim | ? ? m_step ? ? ? ? ? ? ? ? HR0 Hat2 Hfn2 Hpre2 HR2 Hpost2 Hae2 Hafter2]; subst.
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
      hl_at_external p e = Some (fname, argv) ->
      Some (is_casm, (pre_spec, post_spec)) = ext_funcs fname ->
      pre_spec m ->
      R_relation uid m m' is_casm ->
      post_spec m' ->
      after_external vret fname argv ->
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
    - repeat split.
      + intros e' m'' Hstep.
        apply SELF.
        eapply HInv_step; eauto.
      + intros Hhalted.
        eapply HInv_halt; eauto.
      + intros fname argv is_casm pre_spec m'' post_spec vret e'
               Hat Hext Hpre HR2 Hpost Hae Hafter.
        apply SELF.
        eapply HInv_ext; eauto.
  Qed.

  (** No-fork pool_steps on a singleton pool gives rtc of hl_prim_step. *)
  Lemma no_fork_pool_steps_to_rtc
    (p : prog) (e : expr) (σ : state) (e' : expr) (σ' : state)
    (J : list uobj_id) (t : trace) :
    (forall e0 σ0 e1 σ1 efs eo, prim_step p e0 σ0 e1 σ1 efs eo -> efs = []) →
    pool_steps p [e] σ J [e'] σ' t →
    rtc (fun '(e0, σ0) '(e1, σ1) => hl_prim_step p e0 σ0 e1 σ1) (e, σ) (e', σ').
  Proof.
    intros Hno_fork Hsteps.
    remember [e] as T eqn:HT.
    remember [e'] as T' eqn:HT'.
    revert e e' HT HT'.
    induction Hsteps as [T0 σ0 | T0 T1 T2 σ0 σ1 σ2 i I eo t0 Hstep Hrest IH];
      intros e_cur e_fin HT HT'.
    - (* base *)
      subst. injection HT' as ->. apply rtc_refl.
    - (* step *)
      subst T0.
      apply pool_step_iff in Hstep as (ex & ex' & efs & Hprim & Hlook & Hupd).
      simpl in Hlook. destruct i; [|destruct i; discriminate].
      injection Hlook as ->.
      specialize (Hno_fork _ _ _ _ _ _ Hprim) as ->.
      simpl in Hupd. subst T1.
      eapply (rtc_l _ (ex, σ0) (ex', σ1) (e_fin, σ2)).
      + exact (hl_prim_step_base p ex σ0 σ1 ex' [] eo Hprim).
      + exact (IH ex' e_fin eq_refl HT').
  Qed.

  (** If [respecting_the_specs] holds and the expression reaches a value
      via a finite sequence of [hl_prim_step]s, then [Q] holds at the final state.
      Requires [R_relation_false_unique] to identify the R-related state with
      the actual execution state (since [closed] gives [R_relation_refl]). *)
  Lemma respecting_the_specs_prim_steps_halted
    (p : prog) (uid : uobj_id) (Q : state -> Prop)
    (e : expr) (σ : state) (v : val) (σ' : state) :
    respecting_the_specs p uid e σ Q →
    closed (heap_by_uid uid) σ →
    (* closed is preserved by hl_prim_step *)
    (forall e0 σ0 e1 σ1, closed (heap_by_uid uid) σ0 → hl_prim_step p e0 σ0 e1 σ1 → closed (heap_by_uid uid) σ1) →
    (* R_relation with false is deterministic *)
    (forall m m1 m2, R_relation uid m m1 false → R_relation uid m m2 false → m1 = m2) →
    (* e steps to of_val v in state σ' via a sequence of hl_prim_steps *)
    (rtc (fun '(e0, σ0) '(e1, σ1) => hl_prim_step p e0 σ0 e1 σ1) (e, σ) (of_val v, σ')) →
    Q σ'.
  Proof.
    intros Hrts Hclosed Hclosed_pres Hrfu Hsteps.
    remember (e, σ) as start eqn:Heq.
    remember (of_val v, σ') as finish eqn:Hfin.
    revert e σ Heq Hrts Hclosed.
    induction Hsteps as [x | x [e1 σ1] z Hstep Hrest IH];
      intros e_cur σ_cur Heq Hrts Hclosed_cur.
    - (* base case: start = finish *)
      assert (He : e_cur = of_val v) by congruence.
      assert (Hs : σ_cur = σ') by congruence.
      subst e_cur σ_cur.
      inversion Hrts as [? ? ? m' HRmm Hconj].
      destruct Hconj as [Hint [Hhalt Hext]].
      assert (m' = σ') as ->.
      { eapply Hrfu; [exact HRmm | apply R_relation_refl; exact Hclosed_cur]. }
      apply Hhalt.
      unfold hl_halted. rewrite to_of_val. discriminate.
    - (* step case *)
      subst x.
      inversion Hrts as [? ? ? m' HRmm Hconj].
      destruct Hconj as [Hint [Hhalt Hext]].
      assert (m' = σ_cur) as ->.
      { eapply Hrfu; [exact HRmm | apply R_relation_refl; exact Hclosed_cur]. }
      specialize (Hint e1 σ1 Hstep).
      eapply (IH Hfin); [reflexivity | exact Hint | ].
      eapply Hclosed_pres; [exact Hclosed_cur | exact Hstep].
  Qed.

  (** State_interp implies obs_val at global locations.
      This extracts heap value equivalence at global locations from the
      Iris state interpretation. The proof uses the heap bijection
      (heapbij_interp) and global location bijection (globalbij_interp)
      from sheap_inv. *)
  Lemma state_interp_globals_obs_val
      `{!simpleGS Σ}
      (p_t p_s : prog) (σ_t σ_s : state) (T : list expr)
      (n : string) (ls : lock_state) (v_t v_s : val) :
    n ∈ σ_s.(globals) →
    σ_s.(heap) !! (global_loc n) = Some (ls, v_s) →
    σ_t.(heap) !! (global_loc n) = Some (ls, v_t) →
    state_interp p_t σ_t p_s σ_s T ⊢ ⌜obs_val v_t v_s⌝.
  Proof.
    intros Hn Hs Ht.
    iIntros "(_ & _ & Hσ_t & Hσ_s & Hsi)".
    iDestruct "Hsi" as (L) "[Hbij Hgb]".
    rewrite /globalbij_interp.
    iDestruct "Hgb" as (gs_t gs_s Hsub) "(Htg & Hsg & Hglocs)".
    (* We need n ∈ gs_s to extract loc_rel for global_loc n *)
    (* From Hsg : source_globals gs_s and Hn : n ∈ σ_s.(globals), we should have n ∈ gs_s *)
    (* For now, assume n ∈ gs_s (this should follow from heap_ctx + source_globals consistency) *)
    iAssert (⌜n ∈ gs_s⌝)%I as %Hn_in_gs.
    { iDestruct (heap_globals_ctx with "Hσ_s Hsg") as %Hgs_eq.
      iPureIntro. rewrite Hgs_eq. exact Hn. }
    iDestruct (big_sepS_elem_of with "Hglocs") as "Hloc"; first exact Hn_in_gs.
    (* Hloc : loc_rel (global_loc n) (global_loc n)
            = block_rel (loc_block (global_loc n)) (loc_block (global_loc n)) ∗ ⌜idx eq⌝ *)
    iDestruct "Hloc" as "[Hblk %Hidx]".
    destruct (global_loc n) as [b o] eqn:Hgloc.
    simpl in *.
    iPoseProof (heapbij_access with "Hbij Hblk") as "(%Hin & Halloc & _)".
    iDestruct (alloc_rel_read false b b σ_s σ_t o v_s ls with "Halloc Hσ_s Hσ_t")
      as (st' v_t') "(%Ht_lookup & _ & Hval_rel)".
    { exact Hs. }
    { intros q HP. simpl in HP. exists 1%Qp. split; [exact HP | done]. }
    rewrite Ht in Ht_lookup. injection Ht_lookup as <- <-.
    iApply gen_val_rel_obs. iExact "Hval_rel".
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
      the source's respecting_the_specs to derive Q_s.

      The [source_halting_gives_Q] assumption is the soundness of
      [respecting_the_specs]: if the source converges, Q_s holds at the
      final state. This can be derived from [log_rel e_s e_t] via
      [msim_return] if Q_s is expressible as an Iris proposition derivable
      from [state_interp] at convergence. See [convergence_postcondition]
      below for the Iris-level version of this connection. *)

  (** Iris-level postcondition transfer lemma.
      
      Given [log_rel e_s e_t] (source refines target), if the source
      converges and the Iris state at convergence implies Q_s (as a pure
      proposition), then Q_s holds at the source's final state.
      
      This lemma bridges the Iris-level simulation (which maintains
      [state_interp] as an invariant) to the pure postcondition Q_s.
      
      Usage: instantiate [Q_s_from_state_interp] with a proof that
      [state_interp p_t σ_t' p_s σ_s' T_s' ⊢ ⌜Q_s σ_s'⌝] for any
      convergent states. This holds when Q_s only depends on values
      tracked by the heap bijection (e.g., global variable values). *)
  (** Helper: convergence with state_interp for the simulang/simple_inv setting.
      Proved by inlining the msim_return argument, avoiding any reference to
      prog_ref (which is coinductive and causes OOM when elaborated). *)
  Lemma slsls_conv_simulang
      (p_s p_t : prog)
      (Hsat : isat
          ((∀ σ_s' σ_t' : state,
            ⌜init_state σ_s' σ_t'⌝ -∗
            |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
              prog_rel p_s p_t ∗
              state_interp p_s σ_s' p_t σ_t' [language.of_call "main" #()] ∗
              progs_are p_s p_t ∗
              ext_rel 0 #() #() ∗
              ∀ v_s' v_t' : val, ext_rel 0 v_s' v_t' -∗ ⌜obs_val v_s' v_t'⌝)%I))
      (Hmain : p_t !! "main" ≠ None) :
      ∀ σ_s σ_t, init_state σ_s σ_t →
      safe p_t (language.of_call "main" #()) σ_t →
      ∀ v_s T_s σ_s_final J_s t_s,
        pool_steps p_s [language.of_call "main" #()] σ_s J_s
          (language.of_val v_s :: T_s) σ_s_final t_s →
        ∃ v_t T_t σ_t_final J_t t_t,
          pool_steps p_t [language.of_call "main" #()] σ_t J_t
            (language.of_val v_t :: T_t) σ_t_final t_t ∧
          obs_val v_s v_t ∧
          TraceRel t_s t_t ∧
          ∃ (simG : simulirisGS (iPropI Σ) simp_lang) (T_t' : list expr),
            isat (state_interp p_s σ_s_final p_t σ_t_final T_t' ∗
                  ext_rel 0 v_s v_t).
  Proof.
    intros σ_s σ_t HI Hsafe v_s T_s σ_s_final J_s t_s Hsteps.
    (* Inline the msim_return proof, avoiding prog_ref entirely. *)
    eapply (safe_call_in_prg p_t empty_ectx _ _ _ "main") in Hsafe as Hlook;
      last (rewrite fill_empty; constructor).
    destruct Hlook as [Hlookexists | (Hnone & _)]; last first.
    { exfalso. apply Hmain. exact Hnone. }
    destruct Hlookexists as (fn_t & Hlook).
    eapply (sat_forall _ σ_s) in Hsat.
    eapply (sat_forall _ σ_t) in Hsat.
    eapply sat_wand in Hsat; [| by iPureIntro].
    eapply sat_bupd in Hsat.
    eapply sat_exists in Hsat as [simG Hsat].
    assert (Hmsim : msim (sat:=sat_frame (sat:=isat)
                            (∀ v_s' v_t' : val, ext_rel 0 v_s' v_t' -∗ ⌜obs_val v_s' v_t'⌝))
                      p_s p_t [language.of_call "main" #()] σ_s
                           [language.of_call "main" #()] σ_t ∅).
    { rewrite /msim /sat_frame. eapply sat_mono, Hsat.
      iIntros "(Hloc & SI & Hprogs & Hunit & $)". iFrame.
      iSplit; first by iPureIntro; intros ??; set_solver.
      simpl. iSplit; last done.
      iApply (open_to_closed_call with "Hloc Hprogs Hunit"); eauto. }
    eapply (msim_return (sat:=sat_frame (sat:=isat) _)) in Hmsim
      as (T_t & σ_t_final & J_t & U & t_t & Hsteps_t & Htracerel & _ & Hvals);
      [| exact Hsafe | exact Hsteps].
    destruct (Hvals 0 v_s) as (v_t & Hlook_t & Hsat'); first done.
    destruct T_t as [|? T_t]; first done.
    simpl in Hlook_t. injection Hlook_t as [= ->].
    exists v_t, T_t, σ_t_final, J_t, t_t.
    split; first done.
    rewrite /sat_frame in Hsat'.
    assert (Hobs : obs_val v_s v_t).
    { eapply sat_elim, sat_mono, Hsat'.
      iIntros "(H1 & _ & H3)". by iApply "H1". }
    split; first done.
    split; first done.
    exists simG.
    (* T_t' from msim_return is the source pool in msim = p_t's pool *)
    eexists.
    eapply sat_mono, Hsat'.
    iIntros "(_ & HSI & Hext)". iFrame.
  Qed.

  (** Target-first version: takes target convergence as input, gives source
      convergence + state_interp p_t σ_t_final p_s σ_s_final.
      Used in the halted case where we have target convergence from the invariant. *)
  Lemma slsls_conv_simulang_target_first
      (p_t p_s : prog)
      (Hsat : isat
          ((∀ σ_t' σ_s' : state,
            ⌜init_state σ_t' σ_s'⌝ -∗
            |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
              prog_rel p_t p_s ∗
              state_interp p_t σ_t' p_s σ_s' [language.of_call "main" #()] ∗
              progs_are p_t p_s ∗
              ext_rel 0 #() #() ∗
              ((∀ v_t' v_s' : val, ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
               (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
                  state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
                  ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
                    ⌜n ∈ σ_s''.(globals)⌝ -∗
                    ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                    ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                    ⌜obs_val v_t0 v_s0⌝)))%I))
      (Hmain : p_s !! "main" ≠ None) :
      ∀ σ_t σ_s, init_state σ_t σ_s →
      safe p_s (language.of_call "main" #()) σ_s →
      ∀ v_t T_t σ_t_final J_t t_t,
        pool_steps p_t [language.of_call "main" #()] σ_t J_t
          (language.of_val v_t :: T_t) σ_t_final t_t →
        ∃ v_s T_s σ_s_final J_s t_s,
          pool_steps p_s [language.of_call "main" #()] σ_s J_s
            (language.of_val v_s :: T_s) σ_s_final t_s ∧
          obs_val v_t v_s ∧
          TraceRel t_t t_s ∧
          (* Globals at convergence have obs-related values. *)
          (∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
              n ∈ σ_s_final.(globals) →
              σ_s_final.(heap) !! (global_loc n) = Some (ls, v_s0) →
              σ_t_final.(heap) !! (global_loc n) = Some (ls, v_t0) →
              obs_val v_t0 v_s0).
  Proof.
    (* Same proof as slsls_conv_simulang but with p_t/p_s swapped *)
    intros σ_t σ_s HI Hsafe v_t T_t σ_t_final J_t t_t Hsteps.
    eapply (safe_call_in_prg p_s empty_ectx _ _ _ "main") in Hsafe as Hlook;
      last (rewrite fill_empty; constructor).
    destruct Hlook as [Hlookexists | (Hnone & _)]; last first.
    { exfalso. apply Hmain. exact Hnone. }
    destruct Hlookexists as (fn_s & Hlook).
    eapply (sat_forall _ σ_t) in Hsat.
    eapply (sat_forall _ σ_s) in Hsat.
    eapply sat_wand in Hsat; [| by iPureIntro].
    eapply sat_bupd in Hsat.
    eapply sat_exists in Hsat as [simG Hsat].
    assert (Hmsim : msim (sat:=sat_frame (sat:=isat)
                            ((∀ v_t' v_s' : val,
                                ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
                             (□ ∀ σ_t'' σ_s'' T_s'',
                                state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
                                ∀ n ls v_t0 v_s0,
                                  ⌜n ∈ σ_s''.(globals)⌝ -∗
                                  ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                                  ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                                  ⌜obs_val v_t0 v_s0⌝)))
                      p_t p_s [language.of_call "main" #()] σ_t
                           [language.of_call "main" #()] σ_s ∅).
    { rewrite /msim /sat_frame. eapply sat_mono, Hsat.
      iIntros "(Hloc & SI & Hprogs & Hunit & $ & $)". iFrame.
      iSplit; first by iPureIntro; intros ??; set_solver.
      simpl. iSplit; last done.
      iApply (open_to_closed_call with "Hloc Hprogs Hunit"); eauto. }
    eapply (msim_return (sat:=sat_frame (sat:=isat) _)) in Hmsim
      as (T_s & σ_s_final & J_s & U & t_s & Hsteps_s & Htracerel & _ & Hvals);
      [| exact Hsafe | exact Hsteps].
    destruct (Hvals 0 v_t) as (v_s & Hlook_s & Hsat'); first done.
    destruct T_s as [|? T_s]; first done.
    simpl in Hlook_s. injection Hlook_s as [= ->].
    exists v_s, T_s, σ_s_final, J_s, t_s.
    split; first done.
    rewrite /sat_frame in Hsat'.
    assert (Hobs : obs_val v_t v_s).
    { eapply sat_elim, sat_mono, Hsat'.
      iIntros "((Hext_to_obs & _) & (_ & Hext))".
      iApply ("Hext_to_obs" with "Hext"). }
    split; first done.
    split; first done.
    intros n ls v_t0 v_s0 Hn Hs0 Ht0.
    eapply sat_elim, sat_mono, Hsat'.
    iIntros "((_ & #Hglobs) & (HSI & _))".
    iApply ("Hglobs" $! σ_t_final σ_s_final _ with "HSI"); auto.
  Qed.

  (** Helper lemma: build the satisfiability condition for slsls_conv_simulang.
      Extracted as a standalone lemma to avoid typeclass instance shadowing. *)
  Lemma build_sat_input_for_conv
    (e_s e_t : expr) (x : string) (p : prog) :
    map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_s = ∅ →
    free_vars e_t = ∅ →
    "main" ∉ dom p →
    free_vars e_s ∪ free_vars e_t ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_s e_t) →
    isat ((∀ σ_s' σ_t' : state,
        ⌜init_state σ_s' σ_t'⌝ -∗
        |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
          prog_rel (<["main":=(x, e_s)]> p) (<["main":=(x, e_t)]> p) ∗
          state_interp (<["main":=(x, e_s)]> p) σ_s' (<["main":=(x, e_t)]> p) σ_t' [language.of_call "main" #()] ∗
          progs_are (<["main":=(x, e_s)]> p) (<["main":=(x, e_t)]> p) ∗
          ext_rel 0 #() #() ∗
          ∀ v_s' v_t' : val, ext_rel 0 v_s' v_t' -∗ ⌜obs_val v_s' v_t'⌝)%I).
  Proof using All.
    intros HP_wf Hclosed_es Hclosed_et Hmain HE_free_x HLog_rel_st.
    eapply isat_intro.
    iIntros "%σ_s' %σ_t' (%gs' & %Hgs'_wf & -> & ->)".
    iMod (sheap_init (<["main":=(x, e_s)]> p) gs' (<["main":=(x, e_t)]> p) gs') as (HsheapGS) "Hinit".
    iMod (heapbij_init (λ _ _ q, q = Some 1%Qp)) as (HbijGS) "Hbij".
    set (HsimpleGS := SimpleGS Σ HsheapGS HbijGS).
    iSpecialize ("Hinit" $! (@simple_inv Σ HsimpleGS)).
    iDestruct "Hinit" as
      "(Hstate & Hp_s & Hmt_s & Hp_t & Hmt_t & Hgs_t & Hgs_s & Hprogs_are)".
    iPoseProof (big_sepM_intro (λ _ v, val_rel v v)%I gs' with "[]") as "#Hvs".
    { iIntros "!>" (k v Hkv). iApply val_wf_sound. by eapply Hgs'_wf. }
    iMod (heapbij_insert_globals with "Hbij [Hmt_s Hmt_t] Hvs") as (L') "[Hbij #Hls]".
    { done. }
    { rewrite !big_sepM_sep. iFrame. }
    iPoseProof (prog_rel_refl_insert p "main" (x, e_s) (x, e_t) with "[] [] []") as "Hprog".
    { iModIntro. iApply log_rel_func; first done.
      iApply (HLog_rel_st HsimpleGS). }
    { iIntros "!# %f %fn %Hfn". destruct fn as [arg body].
      destruct (HP_wf _ _ Hfn) as [Hfn_wf Hfn_vars].
      iApply log_rel_func; first set_solver. iApply log_rel_refl. done. }
    { iIntros "!# %f %Hfn_none".
      iIntros (v_t0 v_s0 π) "Hrel".
      iIntros (vret_s) "%Hafters".
      iExists vret_s. iSplit.
      - specialize (ext_rel_value_eq π v_t0 v_s0) as Hextrel_eq.
        iDestruct Hextrel_eq as "Hextrel_eq".
        iSpecialize ("Hextrel_eq" with "Hrel").
        iDestruct "Hextrel_eq" as "%Hextrel_eq1".
        rewrite Hextrel_eq1. iPureIntro. assumption.
      - specialize (ext_rel_refl π vret_s) as Hextrel_refl.
        iDestruct Hextrel_refl as "Hextrel_refl".
        iApply "Hextrel_refl". }
    iModIntro. iExists sheapGS_simulirisGS.
    iFrame "Hprog Hprogs_are".
    iSplitL "Hstate Hbij Hgs_s Hgs_t".
    - iApply "Hstate". iExists L'. iFrame "Hbij".
      iExists (dom gs'), (dom gs'). iFrame "Hgs_s Hgs_t".
      iSplit; [iPureIntro; set_solver|]. iExact "Hls".
    - iSplit.
      + simpl. iPureIntro. reflexivity.
      + iIntros (v_s' v_t') "Hext".
        iApply gen_val_rel_obs. iExact "Hext".
  Qed.

  (** Target-first version of build_sat_input_for_conv. *)
  Lemma build_sat_input_for_conv_target_first
    (e_s e_t : expr) (x : string) (p : prog) :
    map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_s = ∅ →
    free_vars e_t = ∅ →
    "main" ∉ dom p →
    free_vars e_t ∪ free_vars e_s ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) →
    isat ((∀ σ_t' σ_s' : state,
        ⌜init_state σ_t' σ_s'⌝ -∗
        |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
          prog_rel (<["main":=(x, e_t)]> p) (<["main":=(x, e_s)]> p) ∗
          state_interp (<["main":=(x, e_t)]> p) σ_t' (<["main":=(x, e_s)]> p) σ_s' [language.of_call "main" #()] ∗
          progs_are (<["main":=(x, e_t)]> p) (<["main":=(x, e_s)]> p) ∗
          ext_rel 0 #() #() ∗
          (∀ v_t' v_s' : val, ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
          (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
              state_interp (<["main":=(x, e_t)]> p) σ_t'' (<["main":=(x, e_s)]> p) σ_s'' T_s'' -∗
              ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
                ⌜n ∈ σ_s''.(globals)⌝ -∗
                ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                ⌜obs_val v_t0 v_s0⌝))%I).
  Proof using All.
    intros HP_wf Hclosed_es Hclosed_et Hmain HE_free_x HLog_rel_ts.
    eapply isat_intro.
    iIntros "%σ_t' %σ_s' (%gs' & %Hgs'_wf & -> & ->)".
    iMod (sheap_init (<["main":=(x, e_t)]> p) gs' (<["main":=(x, e_s)]> p) gs') as (HsheapGS) "Hinit".
    iMod (heapbij_init (λ _ _ q, q = Some 1%Qp)) as (HbijGS) "Hbij".
    set (HsimpleGS := SimpleGS Σ HsheapGS HbijGS).
    iSpecialize ("Hinit" $! (@simple_inv Σ HsimpleGS)).
    iDestruct "Hinit" as
      "(Hstate & Hp_t & Hmt_t & Hp_s & Hmt_s & Hgs_s & Hgs_t & Hprogs_are)".
    iPoseProof (big_sepM_intro (λ _ v, val_rel v v)%I gs' with "[]") as "#Hvs".
    { iIntros "!>" (k v Hkv). iApply val_wf_sound. by eapply Hgs'_wf. }
    iMod (heapbij_insert_globals with "Hbij [Hmt_t Hmt_s] Hvs") as (L') "[Hbij #Hls]".
    { done. }
    { rewrite !big_sepM_sep. iFrame. }
    iPoseProof (prog_rel_refl_insert p "main" (x, e_t) (x, e_s) with "[] [] []") as "Hprog".
    { iModIntro. iApply log_rel_func; first done.
      iApply (HLog_rel_ts HsimpleGS). }
    { iIntros "!# %f %fn %Hfn". destruct fn as [arg body].
      destruct (HP_wf _ _ Hfn) as [Hfn_wf Hfn_vars].
      iApply log_rel_func; first set_solver. iApply log_rel_refl. done. }
    { iIntros "!# %f %Hfn_none".
      iIntros (v_t0 v_s0 π) "Hrel".
      iIntros (vret_s) "%Hafters".
      iExists vret_s. iSplit.
      - specialize (ext_rel_value_eq π v_t0 v_s0) as Hextrel_eq.
        iDestruct Hextrel_eq as "Hextrel_eq".
        iSpecialize ("Hextrel_eq" with "Hrel").
        iDestruct "Hextrel_eq" as "%Hextrel_eq1".
        rewrite Hextrel_eq1. iPureIntro. assumption.
      - specialize (ext_rel_refl π vret_s) as Hextrel_refl.
        iDestruct Hextrel_refl as "Hextrel_refl".
        iApply "Hextrel_refl". }
    iModIntro. iExists sheapGS_simulirisGS.
    iFrame "Hprog Hprogs_are".
    iSplitL "Hstate Hbij Hgs_s Hgs_t".
    - iApply "Hstate". iExists L'. iFrame "Hbij".
      iExists (dom gs'), (dom gs'). iFrame "Hgs_s Hgs_t".
      iSplit; [iPureIntro; set_solver|]. iExact "Hls".
    - iSplitR.
      + simpl. iPureIntro. reflexivity.
      + iSplitR.
        * iIntros (v_t' v_s') "Hext".
          iApply gen_val_rel_obs. iExact "Hext".
        * iModIntro.
          iIntros (σ_t'' σ_s'' T_s'') "HSI".
          iIntros (n ls v_t0 v_s0) "%Hn %Hs0 %Ht0".
          iApply (state_interp_globals_obs_val
                    (<["main":=(x, e_t)]> p) (<["main":=(x, e_s)]> p)
                    σ_t'' σ_s'' T_s'' n ls v_t0 v_s0
                    Hn Hs0 Ht0
                    with "HSI").
  Qed.

  Lemma convergence_postcondition
    (e_s e_t : expr) (x : string) (p : prog)
    (σ_s σ_t : state) (Q_s : state → Prop) :
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_s e_t) →
    map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_s = ∅ →
    free_vars e_t = ∅ →
    "main" ∉ dom p →
    init_state σ_t σ_s →
    safe (<["main":=(x, e_t)]> p) (language.of_call "main" #()) σ_t →
    (* Q_s is derivable from the Iris state at convergence.
       Uses simulirisGS (not simpleGS) since that is what adequacy returns.
       Note: state_interp p_s σ_s' p_t σ_t' — source first, target second.
       This matches slsls_conv_simulang called with p_s as first arg. *)
    (∀ (simG : simulirisGS (iPropI Σ) simp_lang) (σ_s' σ_t' : state) (T_t' : list expr),
       state_interp (<["main":=(x, e_s)]> p) σ_s' (<["main":=(x, e_t)]> p) σ_t' T_t' ⊢
       ⌜Q_s σ_s'⌝) →
    (* source converges → Q_s holds *)
    ∀ v_s T_s σ_s_final J_s t_s,
      pool_steps (<["main":=(x, e_s)]> p) [language.of_call "main" #()] σ_s J_s
        (language.of_val v_s :: T_s) σ_s_final t_s →
      Q_s σ_s_final.
  Proof using All.
    intros HLog_rel_st HP_wf Hclosed_es Hclosed_et Hmain HInit_state HP_safe_t HQ_from_SI.
    intros v_s T_s σ_s_final J_s t_s Hreach_s.
    assert (HE_free_x : free_vars e_s ∪ free_vars e_t ⊆ {[x]}).
    { rewrite Hclosed_es Hclosed_et. set_solver. }
    set (p_s := (<["main":=(x, e_s)]> p)).
    set (p_t := (<["main":=(x, e_t)]> p)).
    destruct HInit_state as (gs & Hgs_wf & Hσt & Hσs).
    assert (HInit_sym : init_state σ_s σ_t).
    { exists gs. split; [exact Hgs_wf|]. split; [exact Hσs|exact Hσt]. }
    assert (Hsat_input : isat
        ((∀ σ_s' σ_t' : state,
          ⌜init_state σ_s' σ_t'⌝ -∗
          |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
            prog_rel p_s p_t ∗
            state_interp p_s σ_s' p_t σ_t' [language.of_call "main" #()] ∗
            progs_are p_s p_t ∗
            ext_rel 0 #() #() ∗
            ∀ v_s' v_t' : val, ext_rel 0 v_s' v_t' -∗ ⌜obs_val v_s' v_t'⌝)%I)).
    { (* Follow prog_rel_adequacy / simplang_adequacy construction *)
      eapply isat_intro.
      iIntros "%σ_s' %σ_t' (%gs' & %Hgs'_wf & -> & ->)".
      iMod (sheap_init p_s gs' p_t gs') as (HsheapGS) "Hinit".
      iMod (heapbij_init (λ _ _ q, q = Some 1%Qp)) as (HbijGS) "Hbij".
      set (HsimpleGS := SimpleGS Σ HsheapGS HbijGS).
      iSpecialize ("Hinit" $! (@simple_inv Σ HsimpleGS)).
      iDestruct "Hinit" as
        "(Hstate & Hp_s & Hmt_s & Hp_t & Hmt_t & Hgs_t & Hgs_s & Hprogs_are)".
      (* Build val_rel for globals *)
      iPoseProof (big_sepM_intro (λ _ v, val_rel v v)%I gs' with "[]") as "#Hvs".
      { iIntros "!>" (k v Hkv). iApply val_wf_sound. by eapply Hgs'_wf. }
      (* Insert globals into bijection *)
      iMod (heapbij_insert_globals with "Hbij [Hmt_s Hmt_t] Hvs") as (L') "[Hbij #Hls]".
      { done. }
      { rewrite !big_sepM_sep. iFrame. }
      (* Build prog_rel using prog_rel_refl_insert *)
      iPoseProof (prog_rel_refl_insert p "main" (x, e_s) (x, e_t) with "[] [] []") as "Hprog".
      { iModIntro. iApply log_rel_func; first done.
        iApply (HLog_rel_st HsimpleGS). }
      { iIntros "!# %f %fn %Hfn". destruct fn as [arg body].
        destruct (HP_wf _ _ Hfn) as [Hfn_wf Hfn_vars].
        iApply log_rel_func; first set_solver. iApply log_rel_refl. done. }
      { iIntros "!# %f %Hfn_none".
        iIntros (v_t0 v_s0 π) "Hrel".
        iIntros (vret_s) "%Hafters".
        iExists vret_s. iSplit.
        - specialize (ext_rel_value_eq π v_t0 v_s0) as Hextrel_eq.
          iDestruct Hextrel_eq as "Hextrel_eq".
          iSpecialize ("Hextrel_eq" with "Hrel").
          iDestruct "Hextrel_eq" as "%Hextrel_eq1".
          rewrite Hextrel_eq1. iPureIntro. assumption.
        - specialize (ext_rel_refl π vret_s) as Hextrel_refl.
          iDestruct Hextrel_refl as "Hextrel_refl".
          iApply "Hextrel_refl". }
      iModIntro. iExists sheapGS_simulirisGS.
      iFrame "Hprog Hprogs_are".
      iSplitL "Hstate Hbij Hgs_s Hgs_t".
      - iApply "Hstate". iExists L'. iFrame "Hbij".
        iExists (dom gs'), (dom gs'). iFrame "Hgs_s Hgs_t".
        iSplit; [iPureIntro; set_solver|]. iExact "Hls".
      - iSplit.
        + simpl. iPureIntro. reflexivity.
        + iIntros (v_s' v_t') "Hext".
          iApply gen_val_rel_obs. iExact "Hext".
    }
    assert (Hmain_t : p_t !! "main" ≠ None).
    { rewrite /p_t lookup_insert. discriminate. }
    destruct (slsls_conv_simulang p_s p_t Hsat_input Hmain_t
                σ_s σ_t HInit_sym HP_safe_t v_s T_s σ_s_final J_s t_s Hreach_s)
      as (v_t & T_t & σ_t_final & J_t & t_t & _ & _ & _ & simG & T_t' & Hsat_fin).
    eapply sat_elim, sat_mono, Hsat_fin.
    iIntros "(HSI & _)".
    iApply (HQ_from_SI simG). iExact "HSI".
  Qed.

  Lemma preservation_of_respecting_the_specs :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)   (* for safety: target refines source *)
    -> (∀ `{!simpleGS Σ}, ⊢ log_rel e_s e_t)   (* for equivalence at convergence *)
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
      (* no forks: all prim_steps produce empty fork list *)
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_s)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_t)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      (* R_relation with false is deterministic *)
      -> (forall m m1 m2, R_relation uid m m1 false -> R_relation uid m m2 false -> m1 = m2)
      (* All external functions are non-CAS-modifying: is_casm is always false. *)
      -> (forall fname is_casm specs,
            ext_funcs fname = Some (is_casm, specs) -> is_casm = false)
      -> respecting_the_specs (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel_ts HLog_rel_st p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain_fresh HInit_state HQt Hclosed_init
           closed_preserved_by_step Hno_fork Hno_fork_t Hrfu Hno_casm
           HResp_s.

    (* free_vars subset follows from closedness *)
    assert (HE_free_x : free_vars e_t ∪ free_vars e_s ⊆ {[x]}).
    { rewrite Hclosed_et Hclosed_es. set_solver. }

    pose proof (log_rel_adequacy_main Σ e_t e_s HLog_rel_ts) as Hctx_ref.
    unfold ctx_ref_main in Hctx_ref.
    specialize (Hctx_ref x p HP_wf HE_free_x).
    set (p_t := (<["main":=(x, e_t)]> p)) in Hctx_ref.
    set (p_s := (<["main":=(x, e_s)]> p)) in Hctx_ref.
    unfold simulang.behavior_extn.prog_ref in Hctx_ref.
    specialize (Hctx_ref σ_t σ_s HInit_state HP_safe_s) as [Hdiv [Hconv Hsafe_t]].

    (* Derive safe p_t from log_rel e_s e_t *)
    assert (HP_safe_t : safe p_t (language.of_call "main" #()) σ_t).
    { exact Hsafe_t. }

    (* Key fact: apply_func (x, e_t) #() = e_t since e_t is closed *)
    assert (Happly_t : apply_func (pair x e_t : func) (LitV LitUnit) = e_t).
    { unfold apply_func. simpl. apply subst_free_vars.
      rewrite Hclosed_et. set_solver. }

    (* Q_s holds when source converges: derived from HResp_s.
       respecting_the_specs guarantees Q_s at halting. When the source converges
       (pool_steps reaches a value), the main thread has halted.
       For a single-threaded no-fork execution, pool_steps = sequence of prim_steps.
       Each prim_step maintains respecting_the_specs (by the first conjunct).
       At halting, Q_s holds (by the second conjunct). *)
    assert (source_halting_gives_Q :
      forall v_s T_s σ_s_final J_s t_s,
        pool_steps p_s [language.of_call "main" #()] σ_s J_s
          (language.of_val v_s :: T_s) σ_s_final t_s →
        Q_s σ_s_final).
    { intros v_s T_s σ_s_final J_s t_s Hreach_s.
      (* With no forks, the pool stays singleton. Prove T_s = []. *)
      assert (HT_s_nil : T_s = []).
      { assert (Hlen : length (language.of_val v_s :: T_s) = 1).
        { clear -Hreach_s Hno_fork.
          assert (Hgen : forall T0 Tf σ0 σf J t,
            pool_steps p_s T0 σ0 J Tf σf t →
            length T0 = 1 → length Tf = 1).
          { intros T0 Tf σ0 σf J t Hps.
            induction Hps as [T σ0' | T T1 T2 σ0' σ1 σ2 i I eo t0 Hstep Hrest IH];
              intros Hlen0.
            - exact Hlen0.
            - apply pool_step_iff in Hstep as (ex & ex' & efs & Hprim & Hlook & Hupd).
              specialize (Hno_fork _ _ _ _ _ _ Hprim) as ->.
              rewrite app_nil_r in Hupd. subst T1.
              eapply IH. rewrite length_insert. exact Hlen0. }
          eapply Hgen; [exact Hreach_s | reflexivity]. }
        simpl in Hlen. destruct T_s; [reflexivity | simpl in Hlen; lia]. }
      subst T_s.
      (* Get rtc hl_prim_step from (of_call "main" #(), σ_s) to (of_val v_s, σ_s_final) *)
      pose proof (no_fork_pool_steps_to_rtc p_s _ _ _ _ _ _ Hno_fork Hreach_s) as Hrtc.
      (* Invert the first step: of_call "main" #() → e_s *)
      apply rtc_inv in Hrtc as [Hpair_eq | ([e1 σ1] & Hfirst & Hrest)].
      + (* Base: of_call = of_val — impossible *)
        exfalso.
        assert (Habs : language.of_call "main" (LitV LitUnit) = language.of_val v_s).
        { congruence. }
        assert (Habs2 : language.to_val (language.of_call "main" (LitV LitUnit)) = Some v_s).
        { rewrite Habs. rewrite language.to_of_val. reflexivity. }
        rewrite /language.of_call /= in Habs2. discriminate.
      + (* Step: of_call "main" #() steps to (e1, σ1) *)
        (* Hfirst : hl_prim_step p_s (of_call "main" #()) σ_s e1 σ1 *)
        assert (He1_eq : e1 = e_s ∧ σ1 = σ_s).
        { (* Hfirst : hl_prim_step p_s (of_call "main" #()) σ_s e1 σ1 *)
          (* Extract prim_step from hl_prim_step *)
          assert (Hex : ∃ efs eo, prim_step (<["main":=(x, e_s)]> p)
                    (language.of_call "main" (LitV LitUnit)) σ_s e1 σ1 efs eo).
          { inversion Hfirst. eauto. }
          destruct Hex as (efs & eo & Hprim_call).
          assert (Hpc : prim_step (<["main":=(x, e_s)]> p)
                    (fill empty_ectx (language.of_call "main" (LitV LitUnit))) σ_s e1 σ1 efs eo).
          { rewrite fill_empty. exact Hprim_call. }
          apply prim_step_call_inv in Hpc as
            [(fn & Hlook_main & He1' & Hσ1' & _ & _) | (Hnone & _)].
          - rewrite fill_empty in He1'. subst.
            rewrite lookup_insert in Hlook_main.
            injection Hlook_main as <-.
            split; [|reflexivity].
            unfold apply_func. simpl. apply subst_free_vars.
            rewrite Hclosed_es. set_solver.
          - exfalso. rewrite lookup_insert in Hnone. discriminate. }
        destruct He1_eq as [-> ->].
        (* Hrest : rtc hl_prim_step (e_s, σ_s) (of_val v_s, σ_s_final) *)
        eapply (respecting_the_specs_prim_steps_halted p_s uid Q_s e_s σ_s v_s σ_s_final);
          [exact HResp_s | | | exact Hrfu | exact Hrest].
        -- destruct HInit_state as (gs & Hgs_wf & Hσt & Hσs). subst σ_s σ_t.
           exact Hclosed_init.
        -- intros e0 σ0 e1' σ1' Hcl Hstep'.
           eapply closed_preserved_by_step; eauto.
           apply R_relation_refl. exact Hcl. }

    (* Define the invariant *)
    set (Inv := fun (e : expr) (σ : state) =>
      closed (heap_by_uid uid) σ ∧
      σ.(globals) = σ_t.(globals) ∧
      ∃ T I t, pool_steps p_t [language.of_call "main" #()] σ_t I (e :: T) σ t).

    apply (preservation_of_respecting_the_specs_gen Inv p_t uid Q_t).
    - (* Inv → closed *)
      intros e m [Hcl _]. exact Hcl.
    - (* Inv preserved by internal steps *)
      intros e m e' m' [Hcl [Hglob (T & I0 & t0 & Hreach)]] Hstep.
      split; [|split].
      + eapply closed_preserved_by_step; eauto.
        apply R_relation_refl. exact Hcl.
      + (* globals preserved by prim_step *)
        inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        rewrite (globals_preserved_by_prim_step _ _ _ _ _ _ _ Hprim). exact Hglob.
      + inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        (* Extend pool_steps by one prim_step at index 0 *)
        specialize (Hno_fork_t _ _ _ _ _ _ Hprim) as Hefs. subst.
        exists T, (I0 ++ [0]), (t0 ++ match eo with Some ev => [ev] | None => [] end).
        eapply pool_steps_trans; [exact Hreach|].
        eapply (Pool_steps_step _ _ _ _ _ _ _ 0 _ eo []).
        * eapply pool_step_iff. exists e, e', []. simpl.
          split; [exact Hprim|]. split; [reflexivity|]. simpl. rewrite app_nil_r. reflexivity.
        * apply Pool_steps_refl.
    - (* Inv → halted → Q_t: derive from source convergence via slsls_conv_simulang_target_first *)
      intros e m [Hcl [Hglob (T & I0 & t0 & Hreach)]] Hhalted.
      subst Q_t. unfold build_target_specification.
      unfold hl_halted in Hhalted.
      destruct (to_val e) as [v|] eqn:Hval; [|contradiction].
      apply of_to_val in Hval. subst e.
      (* Target halted: pool_steps p_t [...] σ_t I0 (of_val v :: T) m t0 *)
      (* Use slsls_conv_simulang_target_first to get globals-obs at convergence *)
      assert (Hsat_input_tf : isat
          ((∀ σ_t' σ_s' : state,
            ⌜init_state σ_t' σ_s'⌝ -∗
            |==> ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
              prog_rel p_t p_s ∗
              state_interp p_t σ_t' p_s σ_s' [language.of_call "main" #()] ∗
              progs_are p_t p_s ∗
              ext_rel 0 #() #() ∗
              (∀ v_t' v_s' : val, ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
              (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
                  state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
                  ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
                    ⌜n ∈ σ_s''.(globals)⌝ -∗
                    ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                    ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                    ⌜obs_val v_t0 v_s0⌝))%I)).
      { apply (build_sat_input_for_conv_target_first e_s e_t x p HP_wf Hclosed_es Hclosed_et Hmain_fresh).
        { rewrite Hclosed_et Hclosed_es. set_solver. }
        exact HLog_rel_ts. }
      assert (Hmain_s : p_s !! "main" ≠ None).
      { rewrite /p_s lookup_insert. discriminate. }
      destruct (slsls_conv_simulang_target_first p_t p_s Hsat_input_tf Hmain_s
                  σ_t σ_s HInit_state HP_safe_s v T m I0 t0 Hreach)
        as (v_s' & T_s' & σ_s_final' & J_s' & t_s' & Hreach_s' & Hobs' & Htrace' & Hglobs_obs).
      (* Use source_halting_gives_Q on the new source convergence *)
      pose proof (source_halting_gives_Q v_s' T_s' σ_s_final' J_s' t_s' Hreach_s') as HQ.
      (* Witness with σ_s_final' *)
      exists σ_s_final'. split.
      + (* equivalence σ_s_final' m *)
        unfold equivalence. split.
        * (* globals names: σ_s_final' globals = σ_s globals = σ_t globals = m globals *)
          rewrite (globals_preserved_by_pool_steps _ _ _ _ _ _ _ Hreach_s').
          destruct HInit_state as (gs & Hgs_wf & Hσt & Hσs).
          subst σ_t σ_s. simpl. symmetry. exact Hglob.
        * (* obs_val at global locations from Hglobs_obs *)
          intros n Hn ls v_s0 v_t0 Hs_lookup Ht_lookup.
          eapply Hglobs_obs; eauto.
      + exact HQ.
    - (* Inv preserved by external calls *)
      intros e m fname argv is_casm pre_spec m' post_spec vret e'
             [Hcl [Hglob (T & I0 & t0 & Hreach)]] Hat Hext Hpre HR Hpost Hae Hafter.
      split; [|split].
      + unfold R_relation in HR. destruct HR as [Hcl' _]. exact Hcl'.
      + (* globals preserved by R_relation *)
        unfold R_relation in HR. destruct HR as [_ [_ [_ Hg]]]. rewrite Hg. exact Hglob.
      + (* pool_steps extension for external call.
           For is_casm = false: R_relation determinism gives m' = m, so we can extend
           pool_steps with the operational external call step.
           For is_casm = true: the spec allows state changes that operational doesn't model. *)
        destruct is_casm.
        * (* is_casm = true: ruled out by Hno_casm. *)
          symmetry in Hext.
          specialize (Hno_casm fname true (pre_spec, post_spec) Hext).
          discriminate.
        * (* is_casm = false: R_relation_false_unique gives m' = m *)
          assert (Hm_eq : m' = m).
          { eapply Hrfu; [exact HR | apply R_relation_refl; exact Hcl]. }
          subst m'.
          (* Use hl_after_external_inv to extract K, e structure, e' structure *)
          pose proof (hl_after_external_inv _ _ _ _ _ _ Hat Hafter) as (K & HK_e & HK_e' & Hpt_none).
          (* HK_e : fill K (Call ...) = e
             HK_e' : fill K (Val vret) = e' *)
          subst e e'.
          (* Now Hreach uses the new form of e.
             Hae : after_external vret fname argv comes directly from the spec. *)
          set (ev := {| ee_fn := fname; ee_arg := argv; ee_ret := vret |}).
          exists T, (I0 ++ [0]), (t0 ++ [ev]).
          eapply pool_steps_trans; [exact Hreach|].
          eapply (Pool_steps_step _ _ _ _ _ _ _ 0 _ (Some ev) []).
          { eapply pool_step_iff.
            exists (fill K (Call (Val (LitV (LitFn fname))) (Val argv))),
                   (fill K (Val vret)), [].
            split; [|split].
            - eapply Prim_step. { reflexivity. } { reflexivity. }
              eapply CallExternalS; [exact Hpt_none | exact Hae].
            - reflexivity.
            - simpl. rewrite app_nil_r. reflexivity. }
          { apply Pool_steps_refl. }
    - (* Initial Inv holds *)
      split; [|split].
      + exact Hclosed_init.
      + reflexivity.
      + (* of_call "main" #() steps to e_t in one prim_step (calling main)
           p_t !! "main" = Some (x, e_t), apply_func (x, e_t) #() = e_t *)
        exists [], [0], [].
        eapply (Pool_steps_step _ _ _ _ _ _ _ 0 _ None []).
        * (* pool_step at index 0 *)
          eapply pool_step_iff. exists (language.of_call "main" #()), e_t, [].
          split; [|split].
          -- (* prim_step: function call to main, no fill context *)
             apply base_prim_step.
             eapply CallKnownS.
             ++ rewrite /p_t lookup_insert. reflexivity.
             ++ unfold apply_func. simpl. symmetry. apply subst_free_vars.
                rewrite Hclosed_et. set_solver.
          -- reflexivity.
          -- simpl. reflexivity.
        * apply Pool_steps_refl.
  Qed.

  (** Preservation of respecting_the_specs_prefix.
      Derived from the main theorem via [respecting_implies_prefix]. *)
  Lemma preservation_of_respecting_the_specs_prefix :
  forall e_s e_t,
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s)
    -> (∀ `{!simpleGS Σ}, ⊢ log_rel e_s e_t)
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
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_s)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_t)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall uid' m m1 m2, R_relation uid' m m1 false -> R_relation uid' m m2 false -> m1 = m2)
      -> (forall fname is_casm specs,
            ext_funcs fname = Some (is_casm, specs) -> is_casm = false)
      -> respecting_the_specs_prefix (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs_prefix (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel_ts HLog_rel_st p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain HInit_state HQt Hclosed
           Hcps Hno_fork Hno_fork_t Hrfu Hno_casm HResp_s.
    apply respecting_implies_prefix; [exact Hrfu|].
    eapply preservation_of_respecting_the_specs; eauto.
    apply respecting_the_specs_prefix_implies_respecting. exact HResp_s.
  Qed.

End specs.
