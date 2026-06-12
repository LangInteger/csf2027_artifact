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

(** [loc_free v] — value contains no [LitLoc] literal anywhere. *)
Fixpoint loc_free (v : val) : Prop :=
  match v with
  | LitV (LitLoc _) => False
  | LitV _ => True
  | PairV v1 v2 => loc_free v1 /\ loc_free v2
  | InjLV v => loc_free v
  | InjRV v => loc_free v
  end.

(** [val_locs_in_region locs v] — every [LitLoc] leaf of [v] is in [locs]. *)
Fixpoint val_locs_in_region (locs : list loc) (v : val) : Prop :=
  match v with
  | LitV (LitLoc l) => In l locs
  | LitV _ => True
  | PairV v1 v2 => val_locs_in_region locs v1 /\ val_locs_in_region locs v2
  | InjLV v => val_locs_in_region locs v
  | InjRV v => val_locs_in_region locs v
  end.

Lemma loc_free_implies_val_locs_in_region locs v :
  loc_free v -> val_locs_in_region locs v.
Proof.
  induction v as [[]| | |]; simpl; intros; auto; try contradiction.
  - destruct H as [H1 H2]. split; auto.
Qed.

(** Every value cell in the heap has all its [LitLoc] leaves in [locs]. *)
Definition heap_locs_in_region (locs : list loc) (m : state) : Prop :=
  forall l ls v, m.(heap) !! l = Some (ls, v) -> val_locs_in_region locs v.

Lemma heap_locs_in_region_implies_closed locs m :
  heap_locs_in_region locs m -> closed locs m.
Proof.
  intros Hh l l' ls Hin Hlk.
  specialize (Hh _ _ _ Hlk). simpl in Hh. exact Hh.
Qed.

(** program_state: heap domain bounded by tracked region, region is closed
    in a strong sense (all loc leaves of heap values are in-region),
    closed (the original direct-LitLoc closure clause), and globals are
    backed by heap entries. *)
Definition program_state (heap_by_uid : uobj_id -> list loc) (uid : uobj_id) (m : state) : Prop :=
  closed (heap_by_uid uid) m ∧
  (forall l, l ∈ dom m.(heap) -> In l (heap_by_uid uid)) ∧
  heap_locs_in_region (heap_by_uid uid) m ∧
  (forall n, n ∈ m.(globals) -> global_loc n ∈ dom m.(heap)).

Section specs.

  Inductive hl_prim_step : prog -> expr -> state -> expr -> state -> Prop :=
    | hl_prim_step_base :
        forall p e σ σ' e' efs eo,
          prim_step p e σ e' σ' efs eo ->
          hl_prim_step p e σ e' σ'.

  Notation uobj_id := nat.
  Variable heap_by_uid : uobj_id -> list loc.
  Variable ext_funcs : string -> option (bool * ((state -> Prop) * (state -> Prop))).

  (** ====================================================================
        Structural program well-formedness predicates

      These predicates capture three syntactic constraints on programs and
      expressions which together make [program_state] an invariant of
      reduction:

      (1) [expr_no_alloc]: no [AllocN] or [FreeN] anywhere — the heap
          domain cannot grow or shrink during execution.
      (2) [expr_locs_in_region]: every [LitLoc l] literal has [l] in the
          tracked region. Combined with [program_state]'s
          [heap_locs_in_region], this preserves that all loc-leaves of any
          [Val v] subterm stay in-region under reduction.
      (3) [expr_loc_free_at_ext]: every [Call] sub-expression has the form
          [Call (Val (LitV (LitFn fname))) e2], and if [fname] is external
          then [e2] is already a [Val argv] with [loc_free argv]. This
          rules out dynamic dispatch and computation in external-call
          arguments — both of which would let a non-region pointer flow
          into an external boundary.

      These are checkable properties of source code: the proof of
      [program_state_preserved_by_prim_step] discharges the operational
      preservation hypothesis, replacing what was previously an opaque
      caller obligation. *)

  (** (1) No [AllocN] / [FreeN] in the expression. *)
  Fixpoint expr_no_alloc (e : expr) : Prop :=
    match e with
    | Val _ | Var _ | GlobalVar _ => True
    | AllocN _ _ | FreeN _ _ => False
    | Let _ e1 e2 | Call e1 e2 | BinOp _ e1 e2 | While e1 e2
    | Pair e1 e2 | Store _ e1 e2 =>
        expr_no_alloc e1 /\ expr_no_alloc e2
    | If e0 e1 e2 | Match e0 _ e1 _ e2 =>
        expr_no_alloc e0 /\ expr_no_alloc e1 /\ expr_no_alloc e2
    | UnOp _ e | Fst e | Snd e | InjL e | InjR e | Fork e | Load _ e =>
        expr_no_alloc e
    end.

  (** (2) Every [LitLoc] literal in the expression lies in [locs]. *)
  Fixpoint expr_locs_in_region (locs : list loc) (e : expr) : Prop :=
    match e with
    | Val v => val_locs_in_region locs v
    | Var _ | GlobalVar _ => True
    | Let _ e1 e2 | Call e1 e2 | BinOp _ e1 e2 | While e1 e2
    | Pair e1 e2 | AllocN e1 e2 | FreeN e1 e2 | Store _ e1 e2 =>
        expr_locs_in_region locs e1 /\ expr_locs_in_region locs e2
    | If e0 e1 e2 | Match e0 _ e1 _ e2 =>
        expr_locs_in_region locs e0 /\ expr_locs_in_region locs e1 /\ expr_locs_in_region locs e2
    | UnOp _ e | Fst e | Snd e | InjL e | InjR e | Fork e | Load _ e =>
        expr_locs_in_region locs e
    end.

  (** (3) Local check at a [Call] node: function position must be a
      static [LitFn fname], and external calls (those with [p !! fname = None])
      must already have a [loc_free] [Val] argument so the no-pointer
      protocol at the boundary is syntactically guaranteed. *)
  Definition ext_call_arg_ok (p : prog) (e1 e2 : expr) : Prop :=
    match e1 with
    | Val (LitV (LitFn fname)) =>
        match p !! fname with
        | None =>
            (* External call: argument must be evaluated and loc_free. *)
            match e2 with
            | Val argv => loc_free argv
            | _ => False
            end
        | Some _ => True
        end
    | _ => False
    end.

  (** Recursive lift of [ext_call_arg_ok] over expressions. Notice that
      every [Call] also requires [ext_call_arg_ok]; this restricts source
      code to use static function names at all call positions. *)
  Fixpoint expr_loc_free_at_ext (p : prog) (e : expr) : Prop :=
    match e with
    | Val _ | Var _ | GlobalVar _ => True
    | Let _ e1 e2 | BinOp _ e1 e2 | While e1 e2
    | Pair e1 e2 | AllocN e1 e2 | FreeN e1 e2 | Store _ e1 e2 =>
        expr_loc_free_at_ext p e1 /\ expr_loc_free_at_ext p e2
    | Call e1 e2 =>
        ext_call_arg_ok p e1 e2 /\
        expr_loc_free_at_ext p e1 /\ expr_loc_free_at_ext p e2
    | If e0 e1 e2 | Match e0 _ e1 _ e2 =>
        expr_loc_free_at_ext p e0 /\ expr_loc_free_at_ext p e1 /\ expr_loc_free_at_ext p e2
    | UnOp _ e | Fst e | Snd e | InjL e | InjR e | Fork e | Load _ e =>
        expr_loc_free_at_ext p e
    end.

  (** Combine (1)–(3) for a single expression. *)
  Definition expr_well_formed (p : prog) (uid : uobj_id) (e : expr) : Prop :=
    expr_no_alloc e /\
    expr_locs_in_region (heap_by_uid uid) e /\
    expr_loc_free_at_ext p e.

  (** [program_well_formed uid p e] — every function body in [p] and the
      expression [e] are [expr_well_formed]. *)
  Definition program_well_formed (heap_by_uid : uobj_id -> list loc) (uid : uobj_id) (p : prog) (e : expr) : Prop :=
    expr_well_formed p uid e /\
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p.

  (** ====================================================================
        Preservation of [expr_well_formed] under substitution.

      [subst x v e] replaces [Var x] with [Val v]. The resulting
      expression is well-formed when [e] was, provided that [v] satisfies
      the corresponding leaf condition for each predicate. *)

  (** Equational lemmas for [subst] — needed because [subst] has
      [Arguments simpl never] in tactics.v. *)
  Lemma subst_Val x v u : subst x v (Val u) = Val u.
  Proof. reflexivity. Qed.
  Lemma subst_Var x v y : subst x v (Var y) = if decide (x = y) then Val v else Var y.
  Proof. reflexivity. Qed.
  Lemma subst_GlobalVar x v y : subst x v (GlobalVar y) = GlobalVar y.
  Proof. reflexivity. Qed.
  Lemma subst_Let x v y e1 e2 :
    subst x v (Let y e1 e2) = Let y (subst x v e1) (if decide (BNamed x ≠ y) then subst x v e2 else e2).
  Proof. reflexivity. Qed.
  Lemma subst_Call x v e1 e2 : subst x v (Call e1 e2) = Call (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_UnOp x v op e : subst x v (UnOp op e) = UnOp op (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_BinOp x v op e1 e2 : subst x v (BinOp op e1 e2) = BinOp op (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_If x v e0 e1 e2 : subst x v (If e0 e1 e2) = If (subst x v e0) (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_While x v e0 e1 : subst x v (While e0 e1) = While (subst x v e0) (subst x v e1).
  Proof. reflexivity. Qed.
  Lemma subst_Pair x v e1 e2 : subst x v (Pair e1 e2) = Pair (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_Fst x v e : subst x v (Fst e) = Fst (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_Snd x v e : subst x v (Snd e) = Snd (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_InjL x v e : subst x v (InjL e) = InjL (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_InjR x v e : subst x v (InjR e) = InjR (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_Match x v e0 y1 e1 y2 e2 :
    subst x v (Match e0 y1 e1 y2 e2) =
      Match (subst x v e0) y1 (if decide (BNamed x ≠ y1) then subst x v e1 else e1)
            y2 (if decide (BNamed x ≠ y2) then subst x v e2 else e2).
  Proof. reflexivity. Qed.
  Lemma subst_Fork x v e : subst x v (Fork e) = Fork (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_AllocN x v e1 e2 : subst x v (AllocN e1 e2) = AllocN (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_FreeN x v e1 e2 : subst x v (FreeN e1 e2) = FreeN (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.
  Lemma subst_Load x v o e : subst x v (Load o e) = Load o (subst x v e).
  Proof. reflexivity. Qed.
  Lemma subst_Store x v o e1 e2 : subst x v (Store o e1 e2) = Store o (subst x v e1) (subst x v e2).
  Proof. reflexivity. Qed.

  Lemma expr_no_alloc_subst x v e :
    expr_no_alloc e -> expr_no_alloc (subst x v e).
  Proof.
    induction e; intros H.
    - rewrite subst_Val. done.
    - rewrite subst_Var. destruct (decide (x = x0)); cbn; done.
    - rewrite subst_GlobalVar. done.
    - rewrite subst_Let. cbn. destruct H as [H1 H2]. destruct (decide _); cbn; auto.
    - rewrite subst_Call. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_UnOp. cbn. auto.
    - rewrite subst_BinOp. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_If. cbn. destruct H as [H0 [H1 H2]]; auto.
    - rewrite subst_While. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Pair. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Fst. cbn. auto.
    - rewrite subst_Snd. cbn. auto.
    - rewrite subst_InjL. cbn. auto.
    - rewrite subst_InjR. cbn. auto.
    - rewrite subst_Match. cbn. destruct H as [H0 [H1 H2]].
      destruct (decide _); destruct (decide _); cbn; auto.
    - rewrite subst_Fork. cbn. auto.
    - rewrite subst_AllocN. done.
    - rewrite subst_FreeN. done.
    - rewrite subst_Load. cbn. auto.
    - rewrite subst_Store. cbn. destruct H as [H1 H2]; auto.
  Qed.

  Lemma expr_locs_in_region_subst uid x v e :
    val_locs_in_region (heap_by_uid uid) v ->
    expr_locs_in_region (heap_by_uid uid) e ->
    expr_locs_in_region (heap_by_uid uid) (subst x v e).
  Proof.
    intros Hv. induction e; intros H.
    - rewrite subst_Val. done.
    - rewrite subst_Var. destruct (decide (x = x0)); cbn; auto.
    - rewrite subst_GlobalVar. done.
    - rewrite subst_Let. cbn. destruct H as [H1 H2]. destruct (decide _); cbn; auto.
    - rewrite subst_Call. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_UnOp. cbn. auto.
    - rewrite subst_BinOp. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_If. cbn. destruct H as [H0 [H1 H2]]; auto.
    - rewrite subst_While. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Pair. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Fst. cbn. auto.
    - rewrite subst_Snd. cbn. auto.
    - rewrite subst_InjL. cbn. auto.
    - rewrite subst_InjR. cbn. auto.
    - rewrite subst_Match. cbn. destruct H as [H0 [H1 H2]].
      destruct (decide _); destruct (decide _); cbn; auto.
    - rewrite subst_Fork. cbn. auto.
    - rewrite subst_AllocN. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_FreeN. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Load. cbn. auto.
    - rewrite subst_Store. cbn. destruct H as [H1 H2]; auto.
  Qed.

  Lemma ext_call_arg_ok_subst p x v e1 e2 :
    ext_call_arg_ok p e1 e2 ->
    ext_call_arg_ok p (subst x v e1) (subst x v e2).
  Proof.
    unfold ext_call_arg_ok.
    destruct e1; cbn; try contradiction.
    destruct v0; try contradiction.
    destruct l; try contradiction.
    intros H.
    rewrite subst_Val.
    destruct (p !! fn) as [[??]|]; auto.
    destruct e2; rewrite ?subst_Val; try contradiction; auto.
  Qed.

  Lemma expr_loc_free_at_ext_subst p x v e :
    expr_loc_free_at_ext p e ->
    expr_loc_free_at_ext p (subst x v e).
  Proof.
    induction e; intros H.
    - rewrite subst_Val. done.
    - rewrite subst_Var. destruct (decide (x = x0)); cbn; auto.
    - rewrite subst_GlobalVar. done.
    - rewrite subst_Let. cbn. destruct H as [H1 H2]. destruct (decide _); cbn; auto.
    - rewrite subst_Call. cbn. destruct H as [Hok [H1 H2]].
      split; [apply ext_call_arg_ok_subst; auto | auto].
    - rewrite subst_UnOp. cbn. auto.
    - rewrite subst_BinOp. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_If. cbn. destruct H as [H0 [H1 H2]]; auto.
    - rewrite subst_While. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Pair. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Fst. cbn. auto.
    - rewrite subst_Snd. cbn. auto.
    - rewrite subst_InjL. cbn. auto.
    - rewrite subst_InjR. cbn. auto.
    - rewrite subst_Match. cbn. destruct H as [H0 [H1 H2]].
      destruct (decide _); destruct (decide _); cbn; auto.
    - rewrite subst_Fork. cbn. auto.
    - rewrite subst_AllocN. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_FreeN. cbn. destruct H as [H1 H2]; auto.
    - rewrite subst_Load. cbn. auto.
    - rewrite subst_Store. cbn. destruct H as [H1 H2]; auto.
  Qed.

  Lemma expr_well_formed_subst p uid x v e :
    val_locs_in_region (heap_by_uid uid) v ->
    expr_well_formed p uid e ->
    expr_well_formed p uid (subst x v e).
  Proof.
    intros Hv (H1 & H2 & H3). split; [|split].
    - apply expr_no_alloc_subst; auto.
    - apply expr_locs_in_region_subst; auto.
    - apply expr_loc_free_at_ext_subst; auto.
  Qed.

  Lemma expr_well_formed_subst' p uid mx v e :
    val_locs_in_region (heap_by_uid uid) v ->
    expr_well_formed p uid e ->
    expr_well_formed p uid (subst' mx v e).
  Proof.
    intros Hv He. destruct mx as [|x]; simpl; auto.
    apply expr_well_formed_subst; auto.
  Qed.

  (** ====================================================================
        Preservation of [expr_well_formed] under context filling.

      [fill K e] = foldl (flip fill_item) e K. We show that
      [expr_well_formed] of a filled term decomposes pointwise: filling
      preserves well-formedness IF the context's static parts and the
      hole are individually well-formed. *)

  Lemma expr_no_alloc_fill_item_inv Ki e :
    expr_no_alloc (fill_item Ki e) -> expr_no_alloc e.
  Proof. destruct Ki; cbn; tauto. Qed.

  Lemma expr_no_alloc_fill_item_swap Ki e e' :
    expr_no_alloc (fill_item Ki e) -> expr_no_alloc e' -> expr_no_alloc (fill_item Ki e').
  Proof. destruct Ki; cbn; tauto. Qed.

  Lemma expr_no_alloc_fill_inv K e :
    expr_no_alloc (fill K e) -> expr_no_alloc e.
  Proof.
    revert e. induction K as [|Ki K IH]; cbn; intros e H.
    - exact H.
    - apply IH in H. eapply expr_no_alloc_fill_item_inv; eauto.
  Qed.

  Lemma expr_no_alloc_fill_swap K e e' :
    expr_no_alloc (fill K e) -> expr_no_alloc e' -> expr_no_alloc (fill K e').
  Proof.
    revert e e'. induction K as [|Ki K IH]; cbn; intros e e' Hfill He'.
    - exact He'.
    - eapply IH; [exact Hfill |].
      eapply expr_no_alloc_fill_item_swap;
        [apply expr_no_alloc_fill_inv in Hfill; exact Hfill | exact He'].
  Qed.

  Lemma expr_locs_in_region_fill_item_inv locs Ki e :
    expr_locs_in_region locs (fill_item Ki e) -> expr_locs_in_region locs e.
  Proof. destruct Ki; cbn; tauto. Qed.

  Lemma expr_locs_in_region_fill_item_swap locs Ki e e' :
    expr_locs_in_region locs (fill_item Ki e) ->
    expr_locs_in_region locs e' ->
    expr_locs_in_region locs (fill_item Ki e').
  Proof. destruct Ki; cbn; tauto. Qed.

  Lemma expr_locs_in_region_fill_inv locs K e :
    expr_locs_in_region locs (fill K e) -> expr_locs_in_region locs e.
  Proof.
    revert e. induction K as [|Ki K IH]; cbn; intros e H.
    - exact H.
    - apply IH in H. eapply expr_locs_in_region_fill_item_inv; eauto.
  Qed.

  Lemma expr_locs_in_region_fill_swap locs K e e' :
    expr_locs_in_region locs (fill K e) ->
    expr_locs_in_region locs e' ->
    expr_locs_in_region locs (fill K e').
  Proof.
    revert e e'. induction K as [|Ki K IH]; cbn; intros e e' Hfill He'.
    - exact He'.
    - eapply IH; [exact Hfill |].
      eapply expr_locs_in_region_fill_item_swap;
        [apply expr_locs_in_region_fill_inv in Hfill; exact Hfill | exact He'].
  Qed.

  Lemma expr_loc_free_at_ext_fill_item_inv p Ki e :
    expr_loc_free_at_ext p (fill_item Ki e) -> expr_loc_free_at_ext p e.
  Proof.
    destruct Ki; cbn; tauto.
  Qed.

  Lemma expr_loc_free_at_ext_fill_inv p K e :
    expr_loc_free_at_ext p (fill K e) -> expr_loc_free_at_ext p e.
  Proof.
    revert e. induction K as [|Ki K IH]; cbn; intros e H.
    - exact H.
    - apply IH in H. eapply expr_loc_free_at_ext_fill_item_inv; eauto.
  Qed.

  (** Swap inside a single ectx_item, given that the original hole is not
      a value. The non-value constraint rules out CallLEctx (which would
      make the call's function position non-static) and CallREctx with an
      external function (which would require the argument to already be a
      value). *)
  Lemma expr_loc_free_at_ext_fill_item_swap p Ki e e' :
    to_val e = None ->
    expr_loc_free_at_ext p (fill_item Ki e) ->
    expr_loc_free_at_ext p e' ->
    expr_loc_free_at_ext p (fill_item Ki e').
  Proof.
    intros Hev Hf He'.
    destruct Ki; cbn in *; try tauto.
    - (* CallLEctx v2: contradiction — hole is non-Val, so ext_call_arg_ok is False. *)
      destruct Hf as [Hok [Hlf_e _]].
      exfalso. unfold ext_call_arg_ok in Hok.
      destruct e; try done.
    - (* CallREctx e1 *)
      destruct Hf as [Hok [Hlf_e1 _]].
      split; [|split]; auto.
      unfold ext_call_arg_ok in *.
      destruct e1; try done.
      destruct v; try done.
      destruct l; try done.
      destruct (p !! fn) as [[??]|]; auto.
      destruct e; try done.
  Qed.

  Lemma expr_well_formed_fill_item_swap p uid Ki e e' :
    to_val e = None ->
    expr_well_formed p uid (fill_item Ki e) ->
    expr_well_formed p uid e' ->
    expr_well_formed p uid (fill_item Ki e').
  Proof.
    intros Hev (Hna & Hlr & Hlf) (He'_na & He'_lr & He'_lf).
    split; [|split].
    - eapply expr_no_alloc_fill_item_swap; eauto.
    - eapply expr_locs_in_region_fill_item_swap; eauto.
    - eapply expr_loc_free_at_ext_fill_item_swap; eauto.
  Qed.

  Lemma to_val_fill_item Ki e : to_val (fill_item Ki e) = None.
  Proof. destruct Ki; reflexivity. Qed.

  Lemma expr_well_formed_fill_swap p uid K e e' :
    to_val e = None ->
    expr_well_formed p uid (fill K e) ->
    expr_well_formed p uid e' ->
    expr_well_formed p uid (fill K e').
  Proof.
    revert e e'. induction K as [|Ki K IH]; cbn; intros e e' Hev Hfill He'.
    - exact He'.
    - eapply IH.
      + apply to_val_fill_item.
      + exact Hfill.
      + eapply expr_well_formed_fill_item_swap; [exact Hev | |exact He'].
        destruct Hfill as (Hna & Hlr & Hlf).
        split; [|split].
        * eapply expr_no_alloc_fill_inv. exact Hna.
        * eapply expr_locs_in_region_fill_inv. exact Hlr.
        * eapply expr_loc_free_at_ext_fill_inv. exact Hlf.
  Qed.

  (** ====================================================================
        Preservation of [program_state] and [program_well_formed] by
        operational steps.

      [program_state σ] is preserved as long as:
      - source code has no [AllocN] / [FreeN] (so [dom σ] doesn't change),
      - source-level [LitLoc l] literals are in-region (so [Store] of a
        direct loc keeps closure),
      - external returns are [loc_free] when arguments are (so external
        calls don't introduce out-of-region pointers),
      - [heap_by_uid uid] is closed under pointer arithmetic (so
        [BinOp OffsetOp] on an in-region location stays in-region). *)

  Lemma val_locs_in_region_bin_op_eval locs op v1 v2 v :
    (forall l k, In l locs -> In (l +ₗ k) locs) ->
    val_locs_in_region locs v1 ->
    val_locs_in_region locs v2 ->
    bin_op_eval op v1 v2 = Some v ->
    val_locs_in_region locs v.
  Proof.
    intros Hadd Hv1 Hv2 Heq.
    unfold bin_op_eval in Heq.
    destruct (decide (op = EqOp)) as [->|Hne].
    - destruct (decide _); [|done].
      injection Heq as <-. cbn. done.
    - destruct v1 as [[i1| | | |l1|]| | |]; try done.
      + destruct v2 as [[i2| | | | |]| | |]; try done.
        destruct (bin_op_eval_int op i1 i2) as [b|] eqn:E; cbn in Heq; try done.
        injection Heq as <-.
        unfold bin_op_eval_int in E.
        destruct op; try done; (try (destruct (decide _); try done));
          injection E as <-; cbn; done.
      + destruct v2 as [[|b2| | | |]| | |]; try done.
        destruct (bin_op_eval_bool op b b2) as [b'|] eqn:E; cbn in Heq; try done.
        injection Heq as <-.
        unfold bin_op_eval_bool in E.
        destruct op; try done; injection E as <-; cbn; done.
      + destruct v2 as [b2| | |]; try done.
        destruct (bin_op_eval_loc op l1 b2) as [b'|] eqn:E; cbn in Heq; try done.
        injection Heq as <-.
        unfold bin_op_eval_loc in E.
        destruct op; try done.
        destruct b2; try done.
        injection E as <-.
        cbn. apply Hadd. cbn in Hv1. exact Hv1.
  Qed.

  Lemma val_locs_in_region_un_op_eval locs op v v' :
    val_locs_in_region locs v ->
    un_op_eval op v = Some v' ->
    val_locs_in_region locs v'.
  Proof.
    intros Hv Heq. unfold un_op_eval in Heq.
    destruct op, v as [[]| | |]; try done; injection Heq as <-; cbn; done.
  Qed.

  (** Helper: heap insertion at an existing key preserves dom. *)
  Lemma dom_insert_preserved (σ : state) l ls' v :
    l ∈ dom σ.(heap) ->
    dom (state_upd_heap (<[l := (ls', v)]>) σ).(heap) = dom σ.(heap).
  Proof.
    intros Hin. cbn. apply set_eq.
    intros l'. rewrite dom_insert. set_solver.
  Qed.

  (** Updating heap at l with a new (lock_state, val) preserves
      [program_state] iff the new value is in-region. *)
  Lemma program_state_heap_update_inregion uid σ l ls v_new :
    l ∈ dom σ.(heap) ->
    program_state heap_by_uid uid σ ->
    val_locs_in_region (heap_by_uid uid) v_new ->
    program_state heap_by_uid uid (state_upd_heap (<[l := (ls, v_new)]>) σ).
  Proof.
    intros Hl (Hcl & Hdom & Hh & Hgib) Hv_new.
    split; [|split; [|split]].
    - intros l1 l' ls0 Hin Hlk. cbn in Hlk.
      rewrite lookup_insert_Some in Hlk.
      destruct Hlk as [[<- Heq]|[? Hlk]].
      + injection Heq as Hls Hval. subst.
        cbn in Hv_new. exact Hv_new.
      + eapply Hcl; eauto.
    - intros l' Hl'.
      rewrite (dom_insert_preserved σ l ls v_new Hl) in Hl'.
      apply Hdom. exact Hl'.
    - intros l' ls' v' Hlk. cbn in Hlk.
      rewrite lookup_insert_Some in Hlk.
      destruct Hlk as [[<- Heq]|[? Hlk]].
      + injection Heq as Hls Hval. subst. exact Hv_new.
      + eapply Hh; eauto.
    - intros n Hn. rewrite (dom_insert_preserved σ l ls v_new Hl).
      apply Hgib. exact Hn.
  Qed.

  (** [program_state] is preserved by [base_step], given the structural
      well-formedness of the source code and protocol assumptions on
      external functions / loc_add closure. *)
  Lemma program_state_preserved_by_base_step uid p e σ e' σ' efs eo :
    (forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    expr_well_formed p uid e ->
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p ->
    program_state heap_by_uid uid σ ->
    base_step p e σ e' σ' efs eo ->
    program_state heap_by_uid uid σ' /\ expr_well_formed p uid e'.
  Proof.
    intros Haxef Hadd Hwfe Hwfp Hps Hbs.
    inversion Hbs; subst.
    - (* GlobalVarS *)
      split; [exact Hps | split; [|split]; cbn; try done].
      destruct Hps as (_ & Hdom & _ & Hgib).
      apply Hdom. apply Hgib. exact H.
    - (* PairS *)
      split; [exact Hps |].
      destruct Hwfe as (Hna & Hlr & _). cbn in Hna, Hlr.
      split; [|split]; cbn; auto.
    - (* InjLS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; auto.
    - (* InjRS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; auto.
    - (* LetS *)
      split; [exact Hps |].
      apply expr_well_formed_subst'.
      + destruct Hwfe as (_ & Hlr & _). cbn in Hlr. tauto.
      + destruct Hwfe as (Hna & Hlr & Hlf). split; [|split]; cbn in *; tauto.
    - (* UnOpS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; try done.
      eapply val_locs_in_region_un_op_eval; eauto.
    - (* BinOpS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; try done.
      destruct Hlr as [Hv1 Hv2].
      eapply val_locs_in_region_bin_op_eval; [exact Hadd|exact Hv1|exact Hv2|exact H].
    - (* IfTrueS *)
      split; [exact Hps |].
      destruct Hwfe as (Hna & Hlr & Hlf). cbn in *.
      split; [|split]; cbn in *; tauto.
    - (* IfFalseS *)
      split; [exact Hps |].
      destruct Hwfe as (Hna & Hlr & Hlf). cbn in *.
      split; [|split]; cbn in *; tauto.
    - (* WhileS *)
      split; [exact Hps |].
      destruct Hwfe as (Hna & Hlr & Hlf). cbn in *.
      split; [|split]; cbn in *; naive_solver.
    - (* FstS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; try done. tauto.
    - (* SndS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      split; [|split]; cbn; try done. tauto.
    - (* MatchLS *)
      split; [exact Hps |].
      apply expr_well_formed_subst'.
      + destruct Hwfe as (_ & Hlr & _). cbn in Hlr. tauto.
      + destruct Hwfe as (Hna & Hlr & Hlf). split; [|split]; cbn in *; tauto.
    - (* MatchRS *)
      split; [exact Hps |].
      apply expr_well_formed_subst'.
      + destruct Hwfe as (_ & Hlr & _). cbn in Hlr. tauto.
      + destruct Hwfe as (Hna & Hlr & Hlf). split; [|split]; cbn in *; tauto.
    - (* ForkS *)
      split; [exact Hps |]. split; [|split]; cbn; done.
    - (* AllocNS — ruled out by Hwfe *)
      destruct Hwfe as (Hna & _).
      cbn in Hna. exfalso. tauto.
    - (* FreeNS — ruled out *)
      destruct Hwfe as (Hna & _).
      cbn in Hna. exfalso. tauto.
    - (* LoadScS *)
      split; [exact Hps |].
      destruct Hps as (_ & _ & Hh & Hgib).
      pose proof (Hh _ _ _ H) as Hv.
      split; [|split]; cbn; auto.
    - (* StoreScS *)
      split.
      + (* program_state σ' where σ' = state_upd_heap <[l := (RSt 0, v')]> σ *)
        (* l ∈ dom σ.heap from σ.heap !! l = Some (RSt 0, v) *)
        destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
        destruct Hlr as [Hv_l Hv'].
        cbn in Hv_l. (* Hv_l : val_locs_in_region locs (LitV (LitLoc l)) = In l locs *)
        eapply program_state_heap_update_inregion;
          [|exact Hps|exact Hv'].
        apply elem_of_dom. eauto.
      + split; [|split]; cbn; done.
    - (* LoadNa1S *)
      split.
      + destruct Hps as (Hcl & Hdom & Hh & Hgib).
        pose proof (Hh _ _ _ H) as Hv.
        eapply program_state_heap_update_inregion;
          [apply elem_of_dom; eauto |
           split; [exact Hcl | split; [exact Hdom | split; [exact Hh | exact Hgib]]] |
           exact Hv].
      + destruct Hwfe as (Hna & Hlr & Hlf). cbn in *.
        split; [|split]; cbn; auto.
    - (* LoadNa2S *)
      split.
      + destruct Hps as (Hcl & Hdom & Hh & Hgib).
        pose proof (Hh _ _ _ H) as Hv.
        eapply program_state_heap_update_inregion;
          [apply elem_of_dom; eauto |
           split; [exact Hcl | split; [exact Hdom | split; [exact Hh | exact Hgib]]] |
           exact Hv].
      + destruct Hps as (_ & _ & Hh & _).
        pose proof (Hh _ _ _ H) as Hv.
        split; [|split]; cbn; auto.
    - (* StoreNa1S *)
      split.
      + destruct Hps as (Hcl & Hdom & Hh & Hgib).
        pose proof (Hh _ _ _ H) as Hv.
        eapply program_state_heap_update_inregion;
          [apply elem_of_dom; eauto |
           split; [exact Hcl | split; [exact Hdom | split; [exact Hh | exact Hgib]]] |
           exact Hv].
      + destruct Hwfe as (Hna & Hlr & Hlf). cbn in *.
        split; [|split]; cbn; tauto.
    - (* StoreNa2S *)
      split.
      + destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
        destruct Hlr as [Hv_l Hv'].
        eapply program_state_heap_update_inregion;
          [|exact Hps|exact Hv'].
        apply elem_of_dom. eauto.
      + split; [|split]; cbn; done.
    - (* CallKnownS *)
      split; [exact Hps |].
      unfold apply_func. cbn.
      destruct Hwfe as (_ & Hlr & _). cbn in Hlr.
      destruct Hlr as [_ Hv].
      pose proof (Hwfp _ _ H) as Hbody.
      destruct fn as [arg body]. cbn.
      apply expr_well_formed_subst; auto.
    - (* CallExternalS *)
      split; [exact Hps |].
      destruct Hwfe as (_ & _ & Hlf).
      cbn in Hlf.
      destruct Hlf as [Hok _].
      unfold ext_call_arg_ok in Hok.
      rewrite H in Hok.
      (* Hok : loc_free v from predicate (3b) since p !! f = None *)
      pose proof (Haxef _ _ _ Hok H0) as Hv'.
      split; [|split]; cbn; try done.
      apply loc_free_implies_val_locs_in_region; auto.
  Qed.

  (** Lift base_step preservation to [prim_step] by decomposing through
      [fill K]. *)
  Lemma program_state_preserved_by_prim_step uid p e σ e' σ' efs eo :
    (forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    expr_well_formed p uid e ->
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p ->
    program_state heap_by_uid uid σ ->
    prim_step p e σ e' σ' efs eo ->
    program_state heap_by_uid uid σ' /\ expr_well_formed p uid e'.
  Proof.
    intros Haxef Hadd Hwfe Hwfp Hps Hps_step.
    inversion Hps_step as [K base_e base_e' σ1 σ2 baseE1 baseE2 efs0 ext_event He_eq He'_eq Hbs]; subst.
    (* From [expr_well_formed p uid (fill K base_e)], we extract well-formedness
       of base_e using inv lemmas. *)
    assert (Hwfe_base : expr_well_formed p uid baseE1).
    { destruct Hwfe as (Hna & Hlr & Hlf). split; [|split].
      - eapply expr_no_alloc_fill_inv. exact Hna.
      - eapply expr_locs_in_region_fill_inv. exact Hlr.
      - eapply expr_loc_free_at_ext_fill_inv. exact Hlf. }
    pose proof (program_state_preserved_by_base_step uid p _ _ _ _ _ _
                  Haxef Hadd Hwfe_base Hwfp Hps Hbs) as [Hps' Hwfe_base'].
    split; [exact Hps' |].
    (* Need expr_well_formed p uid (fill K base_e'). Use fill_swap. *)
    eapply expr_well_formed_fill_swap; [|exact Hwfe |exact Hwfe_base'].
    (* base_e is non-Val: base_step doesn't apply to Vals *)
    inversion Hbs; subst; reflexivity.
  Qed.

  (** [hl_prim_step] is just the wrapper around [prim_step] that hides
      [efs, eo]. *)
  Lemma program_state_preserved_by_hl_prim_step uid p e σ e' σ' :
    (forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    expr_well_formed p uid e ->
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p ->
    program_state heap_by_uid uid σ ->
    hl_prim_step p e σ e' σ' ->
    program_state heap_by_uid uid σ' /\ expr_well_formed p uid e'.
  Proof.
    intros Haxef Hadd Hwfe Hwfp Hps Hhl.
    inversion Hhl as [? ? ? ? ? ? ? Hps_step]; subst.
    eapply program_state_preserved_by_prim_step; eauto.
  Qed.

  Definition R_relation (uid: uobj_id) (m: state) (m': state) (modified: bool) : Prop :=
    closed (heap_by_uid uid) m'
    /\ (if modified then subseteq (dom m.(heap)) (dom m'.(heap)) else dom m.(heap) = dom m'.(heap))
    /\ (not modified -> forall l, In l (heap_by_uid uid) -> m.(heap) !! l = m'.(heap) !! l)
    /\ (not modified -> m'.(globals) = m.(globals))
    /\ (not modified -> m'.(used_dyn_blocks) = m.(used_dyn_blocks)).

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

  (** program_state + R_relation false implies state equality (no-op stutter). *)
  Lemma R_relation_ps_eq uid m m' :
    program_state heap_by_uid uid m →
    R_relation uid m m' false →
    m' = m.
  Proof.
    intros [Hcl [Hdom [Hheap_vals Hgib]]] [Hcl' [Hdom_eq [Heq_vals [Hg Hdb]]]].
    assert (Hg' : m'.(globals) = m.(globals)) by (apply Hg; exact (fun H : false => H)).
    assert (Hdb' : m'.(used_dyn_blocks) = m.(used_dyn_blocks)) by (apply Hdb; exact (fun H : false => H)).
    assert (Hdom' : forall l, l ∈ dom m'.(heap) → In l (heap_by_uid uid)).
    { intros l Hl. apply Hdom. rewrite Hdom_eq. exact Hl. }
    assert (Hheap : m'.(heap) = m.(heap)).
    { apply map_eq. intros l.
      destruct (in_dec loc_eq_decision l (heap_by_uid uid)) as [Hin|Hnotin].
      - symmetry. apply Heq_vals; [exact (fun H : false => H) | exact Hin].
      - assert (l ∉ dom m'.(heap)) as Hnd1 by (intros ?%Hdom'; contradiction).
        assert (l ∉ dom m.(heap)) as Hnd2 by (intros ?%Hdom; contradiction).
        rewrite not_elem_of_dom in Hnd1. rewrite not_elem_of_dom in Hnd2.
        congruence. }
    destruct m', m; simpl in *; congruence.
  Qed.

  (** program_state preservation by spec_step.
      Internal steps preserve via Hps_step (operational lift).
      External steps with is_casm = false preserve via R_relation_ps_eq giving m' = m. *)
  Lemma program_state_preserved_by_spec_step
    (p : prog) (uid : uobj_id)
    (Hps_step : forall p' e m e' m',
                  program_state heap_by_uid uid m ->
                  hl_prim_step p' e m e' m' ->
                  program_state heap_by_uid uid m')
    (Hno_casm : forall fname is_casm specs,
                  ext_funcs fname = Some (is_casm, specs) -> is_casm = false) :
    forall e m e' m',
      program_state heap_by_uid uid m ->
      spec_step p uid (e, m) (e', m') ->
      program_state heap_by_uid uid m'.
  Proof.
    intros e m e' m' Hps Hstep.
    inversion Hstep as [? ? m_step ? ? HR0 Hprim | ? ? m_step ? ? ? ? ? ? ? ? HR0 Hat2 Hfn2 Hpre2 HR2 Hpost2 Hae2 Hafter2]; subst.
    - (* internal: m → m_step → m' (where m_step = m by R_relation_ps_eq, then prim_step preserves) *)
      assert (m_step = m) as -> by (eapply R_relation_ps_eq; eauto).
      eapply Hps_step; [exact Hps | exact Hprim].
    - (* external: m → m_step → m' via R_relation is_casm; is_casm = false by Hno_casm *)
      assert (Hcasm_eq : is_casm = false).
      { eapply Hno_casm; eauto. }
      subst is_casm.
      assert (m_step = m) as -> by (eapply R_relation_ps_eq; eauto).
      assert (m' = m) as -> by (eapply R_relation_ps_eq; eauto).
      exact Hps.
  Qed.

  (** program_state preservation along rtc spec_step. *)
  Lemma program_state_preserved_by_rtc_spec_step
    (p : prog) (uid : uobj_id)
    (Hps_step : forall p' e m e' m',
                  program_state heap_by_uid uid m ->
                  hl_prim_step p' e m e' m' ->
                  program_state heap_by_uid uid m')
    (Hno_casm : forall fname is_casm specs,
                  ext_funcs fname = Some (is_casm, specs) -> is_casm = false) :
    forall e m e' m',
      program_state heap_by_uid uid m ->
      rtc (spec_step p uid) (e, m) (e', m') ->
      program_state heap_by_uid uid m'.
  Proof.
    intros e m e' m' Hps Hreach.
    remember (e, m) as start eqn:Heqstart.
    remember (e', m') as finish eqn:Heqfinish.
    revert e m e' m' Heqstart Heqfinish Hps.
    induction Hreach as [x | x [ey my] z Hstep Hreach' IH];
      intros e0 m0 ef mf Heqstart Heqfinish Hps; subst.
    - inversion Heqfinish; subst. exact Hps.
    - eapply IH; [reflexivity | reflexivity |].
      eapply program_state_preserved_by_spec_step;
        [exact Hps_step | exact Hno_casm | exact Hps | exact Hstep].
  Qed.

  (** Variant of [respecting_implies_prefix] using program_state preservation
      instead of universal R_relation determinism. *)
  Lemma respecting_implies_prefix_ps
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : state -> Prop)
    (Haxef : forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret)
    (Hadd : forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid))
    (Hwfp : map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p)
    (Hno_casm : forall fname is_casm specs,
                  ext_funcs fname = Some (is_casm, specs) -> is_casm = false) :
    expr_well_formed p uid e ->
    program_state heap_by_uid uid m ->
    respecting_the_specs p uid e m Q ->
    respecting_the_specs_prefix p uid e m Q.
  Proof using All.
    intros Hwfe Hps Hrts.
    intros e' m' Hreach.
    remember (e, m) as start eqn:Heqstart.
    remember (e', m') as finish eqn:Heqfinish.
    revert e m e' m' Heqstart Heqfinish Hps Hwfe Hrts.
    induction Hreach as [x | x y z Hstep Hreach' IH];
      intros e0 m0 ef mf Heqstart Heqfinish Hps0 Hwfe0 Hrts.
    - subst x. inversion Heqfinish; subst.
      destruct Hrts as [? ? ? m1 HRmm [Hint [Hhalt Hext]]].
      exists m1. split; [exact HRmm | exact Hhalt].
    - subst x.
      destruct y as [ey my].
      destruct Hrts as [? ? ? m1 HRmm [Hint [Hhalt Hext]]].
      assert (Hm1 : m1 = m) by (eapply R_relation_ps_eq; eauto).
      subst m1.
      inversion Hstep as [? ? m_step ? ? HR0 Hprim | ? ? m_step ? ? ? ? ? ? ? ? HR0 Hat2 Hfn2 Hpre2 HR2 Hpost2 Hae2 Hafter2]; subst.
      + (* internal *)
        assert (Hms : m_step = m) by (eapply R_relation_ps_eq; eauto).
        subst m_step.
        pose proof (program_state_preserved_by_hl_prim_step uid p _ _ _ _
                      Haxef Hadd Hwfe0 Hwfp Hps0 Hprim) as [Hps' Hwfe'].
        eapply IH; [reflexivity | reflexivity | exact Hps' | exact Hwfe' |].
        eapply Hint; exact Hprim.
      + (* external *)
        assert (Hcasm_eq : is_casm = false).
        { eapply Hno_casm; eauto. }
        subst is_casm.
        assert (Hms : m_step = m) by (eapply R_relation_ps_eq; eauto).
        subst m_step.
        assert (Hmy : my = m) by (eapply R_relation_ps_eq; eauto).
        subst my.
        pose proof (hl_after_external_inv _ _ _ _ _ _ Hat2 Hafter2)
          as (K & HK_e & HK_e' & Hpt_none).
        subst.
        assert (Hwfe_call : expr_well_formed p uid (Call (Val (LitV (LitFn fname0))) (Val argv))).
        { destruct Hwfe0 as (Hna & Hlr & Hlf). split; [|split].
          - eapply expr_no_alloc_fill_inv. exact Hna.
          - eapply expr_locs_in_region_fill_inv. exact Hlr.
          - eapply expr_loc_free_at_ext_fill_inv. exact Hlf. }
        destruct Hwfe_call as (_ & _ & Hlf_call). cbn in Hlf_call.
        destruct Hlf_call as [Hok _].
        unfold ext_call_arg_ok in Hok. rewrite Hpt_none in Hok.
        pose proof (Haxef _ _ _ Hok Hae2) as Hvret.
        assert (Hwfe' : expr_well_formed p uid (fill K (Val vret))).
        { eapply expr_well_formed_fill_swap with (e := Call (Val (LitV (LitFn fname0))) (Val argv));
            [done | exact Hwfe0 |].
          split; [|split]; cbn; try done.
          apply loc_free_implies_val_locs_in_region; auto. }
        eapply IH; [reflexivity | reflexivity | exact Hps0 | exact Hwfe' |].
        eapply Hext; eauto.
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

  Lemma respecting_the_specs_prim_steps_halted
    (p : prog) (uid : uobj_id) (Q : state -> Prop)
    (e : expr) (σ : state) (v : val) (σ' : state) :
    respecting_the_specs p uid e σ Q →
    program_state heap_by_uid uid σ →
    expr_well_formed p uid e →
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p →
    (forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret) →
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) →
    (* e steps to of_val v in state σ' via a sequence of hl_prim_steps *)
    (rtc (fun '(e0, σ0) '(e1, σ1) => hl_prim_step p e0 σ0 e1 σ1) (e, σ) (of_val v, σ')) →
    Q σ'.
  Proof.
    intros Hrts Hps Hwfe Hwfp Haxef Hadd Hsteps.
    remember (e, σ) as start eqn:Heq.
    remember (of_val v, σ') as finish eqn:Hfin.
    revert e σ Heq Hrts Hps Hwfe.
    induction Hsteps as [x | x [e1 σ1] z Hstep Hrest IH];
      intros e_cur σ_cur Heq Hrts Hps_cur Hwfe_cur.
    - (* base case: start = finish *)
      assert (He : e_cur = of_val v) by congruence.
      assert (Hs : σ_cur = σ') by congruence.
      subst e_cur σ_cur.
      inversion Hrts as [? ? ? m' HRmm Hconj].
      destruct Hconj as [Hint [Hhalt Hext]].
      assert (m' = σ') as ->.
      { eapply R_relation_ps_eq; [exact Hps_cur | exact HRmm]. }
      apply Hhalt.
      unfold hl_halted. rewrite to_of_val. discriminate.
    - (* step case *)
      subst x.
      inversion Hrts as [? ? ? m' HRmm Hconj].
      destruct Hconj as [Hint [Hhalt Hext]].
      assert (m' = σ_cur) as ->.
      { eapply R_relation_ps_eq; [exact Hps_cur | exact HRmm]. }
      specialize (Hint e1 σ1 Hstep).
      pose proof (program_state_preserved_by_hl_prim_step uid p _ _ _ _
                    Haxef Hadd Hwfe_cur Hwfp Hps_cur Hstep) as [Hps' Hwfe'].
      eapply (IH Hfin); [reflexivity | exact Hint | exact Hps' | exact Hwfe'].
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

  (* Preservation of respecting the interface is trivial from preservation_of_respecting_the_specs 
      since respecting the interface = respecting the specs + boundary respecting
      and boundary respecting for target is already part of the assumption
  *)
  Lemma preservation_of_respecting_the_specs :
  forall e_s e_t,
    (* log_rel e_t e_s is represents {Eq_a} e_t \preceq e_s {Eq_a} in the paper *)
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) 
    -> forall p uid σ_s σ_t x Q_s Q_t,
      (* Wellformedness of the code *)
      map_Forall (λ _ '(arg, body), expr_wf body ∧ free_vars body ⊆ {[arg]}) p
      (* Source side does not stuck *)
      -> safe (<["main":=(x, e_s)]> p) (language.of_call "main" #()) σ_s
      -> free_vars e_t = ∅
      -> free_vars e_s = ∅
      -> "main" ∉ dom p
      -> init_state σ_t σ_s
      -> Q_t = build_target_specification Q_s
      (* Boundary respecting part 1: program_state holds initially *)
      -> program_state heap_by_uid uid σ_t
      (* Boundary respecting part 2: 
         target program is structurally well-formed: no AllocN/Free, all
         LitLoc literals in heap_by_uid uid, external-call arguments are
         loc_free and statically dispatched *)
      -> program_well_formed heap_by_uid uid (<["main":=(x, e_t)]> p) e_t
      (* Boundary respecting part 3: 
         same for the source program — needed to lift the operational
         preservation theorem to source steps *)
      -> program_well_formed heap_by_uid uid (<["main":=(x, e_s)]> p) e_s
      (* Boundary respecting part 4: external functions cannot manufacture out-of-region pointers *)
      -> (forall fname argv vret,
            loc_free argv -> after_external vret fname argv -> loc_free vret)
      (* Boundary respecting part 5: 
         tracked region is closed under pointer arithmetic *)
      -> (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid))
      (* The assumption is concistent with our case study 
         no forks: all prim_steps produce empty fork list *)
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_s)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_t)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      (* CASM functions are handled as internal functions
         So for external functions, is_casm is always false. *)
      -> (forall fname is_casm specs,
            ext_funcs fname = Some (is_casm, specs) -> is_casm = false)
      (* Respecting the specs at source *)
      -> respecting_the_specs (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      (* Respecting the specs at target *)
      -> respecting_the_specs (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel_ts p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain_fresh HInit_state HQt Hps_init
           Hpwf_t Hpwf_s Haxef Hadd Hno_fork Hno_fork_t Hno_casm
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
          [exact HResp_s | | | | exact Haxef | exact Hadd | exact Hrest].
        -- destruct HInit_state as (gs & Hgs_wf & Hσt & Hσs). subst σ_s σ_t.
           exact Hps_init.
        -- destruct Hpwf_s as [Hwfe_s _]. exact Hwfe_s.
        -- destruct Hpwf_s as [_ Hwfp_s]. exact Hwfp_s. }

    (* Define the invariant *)
    set (Inv := fun (e : expr) (σ : state) =>
      program_state heap_by_uid uid σ ∧
      expr_well_formed p_t uid e ∧
      σ.(globals) = σ_t.(globals) ∧
      ∃ T I t, pool_steps p_t [language.of_call "main" #()] σ_t I (e :: T) σ t).

    apply (preservation_of_respecting_the_specs_gen Inv p_t uid Q_t).
    - (* Inv → closed *)
      intros e m [[Hcl _] _]. exact Hcl.
    - (* Inv preserved by internal steps *)
      intros e m e' m' [Hps [Hwfe [Hglob (T & I0 & t0 & Hreach)]]] Hstep.
      destruct Hpwf_t as [_ Hwfp_t].
      pose proof (program_state_preserved_by_hl_prim_step uid p_t _ _ _ _
                    Haxef Hadd Hwfe Hwfp_t Hps Hstep) as [Hps' Hwfe'].
      split; [|split; [|split]].
      + exact Hps'.
      + exact Hwfe'.
      + (* globals preserved by prim_step *)
        inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        rewrite (globals_preserved_by_prim_step _ _ _ _ _ _ _ Hprim). exact Hglob.
      + inversion Hstep as [? ? ? ? ? ? ? Hprim]; subst.
        specialize (Hno_fork_t _ _ _ _ _ _ Hprim) as Hefs. subst.
        exists T, (I0 ++ [0]), (t0 ++ match eo with Some ev => [ev] | None => [] end).
        eapply pool_steps_trans; [exact Hreach|].
        eapply (Pool_steps_step _ _ _ _ _ _ _ 0 _ eo []).
        * eapply pool_step_iff. exists e, e', []. simpl.
          split; [exact Hprim|]. split; [reflexivity|]. simpl. rewrite app_nil_r. reflexivity.
        * apply Pool_steps_refl.
    - (* Inv → halted → Q_t: derive from source convergence via slsls_conv_simulang_target_first *)
      intros e m [Hps [Hwfe [Hglob (T & I0 & t0 & Hreach)]]] Hhalted.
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
             [Hps [Hwfe [Hglob (T & I0 & t0 & Hreach)]]] Hat Hext Hpre HR Hpost Hae Hafter.
      split; [|split; [|split]].
      + (* program_state of m': closed comes from R_relation, dom bound from is_casm = false case. *)
        destruct is_casm.
        * (* is_casm = true: ruled out by Hno_casm. *)
          symmetry in Hext.
          specialize (Hno_casm fname true (pre_spec, post_spec) Hext).
          discriminate.
        * (* is_casm = false: R_relation_ps_eq gives m' = m, so program_state m' = program_state m *)
          assert (Hm_eq : m' = m).
          { eapply R_relation_ps_eq; [exact Hps | exact HR]. }
          subst m'. exact Hps.
      + (* expr_well_formed e' *)
        destruct is_casm.
        * symmetry in Hext.
          specialize (Hno_casm fname true (pre_spec, post_spec) Hext).
          discriminate.
        * (* Extract K, fill K (Call...) = e, fill K (Val vret) = e' *)
          pose proof (hl_after_external_inv _ _ _ _ _ _ Hat Hafter) as (K & HK_e & HK_e' & Hpt_none).
          subst e e'.
          (* From Hwfe : expr_well_formed p_t uid (fill K (Call ...)),
             extract loc_free argv via predicate (3b) and fill_inv. *)
          assert (Hwfe_call : expr_well_formed p_t uid (Call (Val (LitV (LitFn fname))) (Val argv))).
          { destruct Hwfe as (Hna & Hlr & Hlf). split; [|split].
            - eapply expr_no_alloc_fill_inv. exact Hna.
            - eapply expr_locs_in_region_fill_inv. exact Hlr.
            - eapply expr_loc_free_at_ext_fill_inv. exact Hlf. }
          destruct Hwfe_call as (_ & _ & Hlf_call).
          cbn in Hlf_call.
          destruct Hlf_call as [Hok _].
          unfold ext_call_arg_ok in Hok. rewrite Hpt_none in Hok.
          (* Hok : loc_free argv *)
          pose proof (Haxef _ _ _ Hok Hae) as Hvret.
          (* Now build expr_well_formed (fill K (Val vret)) using fill_swap *)
          eapply expr_well_formed_fill_swap with (e := Call (Val (LitV (LitFn fname))) (Val argv));
            [done | exact Hwfe |].
          split; [|split]; cbn; try done.
          apply loc_free_implies_val_locs_in_region; auto.
      +  destruct is_casm.
        * symmetry in Hext.
          specialize (Hno_casm fname true (pre_spec, post_spec) Hext).
          discriminate.
        * unfold R_relation in HR. destruct HR as [_ [_ [_ [Hg _]]]].
          rewrite (Hg (fun H : false => H)). exact Hglob.
      + destruct is_casm.
        * (* is_casm = true: ruled out by Hno_casm. *)
          symmetry in Hext.
          specialize (Hno_casm fname true (pre_spec, post_spec) Hext).
          discriminate.
        * (* is_casm = false: R_relation_ps_eq gives m' = m *)
          assert (Hm_eq : m' = m).
          { eapply R_relation_ps_eq; [exact Hps | exact HR]. }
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
      split; [|split; [|split]].
      + exact Hps_init.
      + (* expr_well_formed of e_t comes from Hpwf_t *)
        destruct Hpwf_t as [Hwfe_t _]. exact Hwfe_t.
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
      Derived from the main theorem via [respecting_implies_prefix_ps]. *)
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
      -> program_state heap_by_uid uid σ_t
      -> program_well_formed heap_by_uid uid (<["main":=(x, e_t)]> p) e_t
      -> program_well_formed heap_by_uid uid (<["main":=(x, e_s)]> p) e_s
      -> (forall fname argv vret,
            loc_free argv -> after_external vret fname argv -> loc_free vret)
      -> (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid))
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_s)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall e0 σ0 e1 σ1 efs eo,
            prim_step (<["main":=(x, e_t)]> p) e0 σ0 e1 σ1 efs eo -> efs = [])
      -> (forall fname is_casm specs,
            ext_funcs fname = Some (is_casm, specs) -> is_casm = false)
      -> respecting_the_specs_prefix (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs_prefix (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel_ts p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain HInit_state HQt Hps_init
           Hpwf_t Hpwf_s Haxef Hadd Hno_fork Hno_fork_t Hno_casm HResp_s.
    eapply respecting_implies_prefix_ps with (p := <["main":=(x, e_t)]> p);
      [exact Haxef | exact Hadd | apply Hpwf_t | exact Hno_casm
       | apply Hpwf_t | exact Hps_init |].
    eapply preservation_of_respecting_the_specs;
      [exact HLog_rel_ts | exact HP_wf | exact HP_safe_s | exact Hclosed_et
       | exact Hclosed_es | exact Hmain | exact HInit_state | exact HQt
       | exact Hps_init | exact Hpwf_t | exact Hpwf_s | exact Haxef | exact Hadd
       | exact Hno_fork | exact Hno_fork_t | exact Hno_casm |].
    apply respecting_the_specs_prefix_implies_respecting. exact HResp_s.
  Qed.

End specs.
