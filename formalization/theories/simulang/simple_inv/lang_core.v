From stdpp Require Import gmap.
From simuliris.simulation Require Import language fairness.
From simuliris.simulang Require Import lang notation tactics class_instances.
From simuliris.simulation Require Import slsls lifting guarded_exec.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.
From stdpp Require Import prelude.

From simuliris.simulang Require Import hoare behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn refl.
From simuliris.simulation Require Import behavior_extn.
From simuliris.logic Require Import satisfiable.
From simuliris.simulang Require Import gen_refl wf gen_adequacy_extn.
From simuliris.simulation Require Import gen_log_rel adequacy_extn closed_sim fairness_adequacy.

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

      (1) [expr_no_alloc]: no [AllocN], [FreeN] or [Fork] anywhere — the
          heap domain cannot grow or shrink, and no thread is forked.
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

  (** (1) No [AllocN] / [FreeN] / [Fork] in the expression.  Excluding
      [Fork] syntactically is what makes "no thread is ever forked" a
      *provable* property of reachable executions (see
      [no_alloc_reachable_nofork]); a premise quantifying over all
      [prim_step]s would be unsatisfiable, because [ForkS] is a base step
      of every program. *)
  Fixpoint expr_no_alloc (e : expr) : Prop :=
    match e with
    | Val _ | Var _ | GlobalVar _ => True
    | AllocN _ _ | FreeN _ _ => False
    | Let _ e1 e2 | Call e1 e2 | BinOp _ e1 e2 | While e1 e2
    | Pair e1 e2 | Store _ e1 e2 =>
        expr_no_alloc e1 /\ expr_no_alloc e2
    | If e0 e1 e2 | Match e0 _ e1 _ e2 =>
        expr_no_alloc e0 /\ expr_no_alloc e1 /\ expr_no_alloc e2
    | Fork _ => False
    | UnOp _ e | Fst e | Snd e | InjL e | InjR e | Load _ e =>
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

  (** If [main] is an internal entry point, its initial unit call is
      structurally well-formed under the same program environment.
      This lets reachability preservation start at the actual entry
      expression rather than the body entered after the first step. *)
  Lemma program_well_formed_main_entry p uid x e :
    p !! "main" = Some (x, e) →
    program_well_formed heap_by_uid uid p e →
    program_well_formed heap_by_uid uid p (language.of_call "main" #()).
  Proof using All.
    intros Hmain [_ Hwfp]. split; [|done].
    unfold expr_well_formed.
    split; [|split]; cbn; try done.
    unfold ext_call_arg_ok. rewrite Hmain. done.
  Qed.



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

  (** ====================================================================
        Syntactic fork freedom

      [expr_no_alloc] excludes [Fork], is preserved by every primitive
      step of a program whose bodies satisfy it, and therefore yields
      [reachable_nofork] for any initial thread pool of such expressions. *)
  Definition prog_no_alloc (p : prog) : Prop :=
    map_Forall (λ _ '(_, body), expr_no_alloc body) p.

  Lemma expr_no_alloc_prim_step_nofork p e σ e' σ' efs eo :
    expr_no_alloc e → prim_step p e σ e' σ' efs eo → efs = [].
  Proof.
    intros Hna Hstep.
    inversion Hstep as [K e1 e2 σ1 σ2 e1' e2' efs0 eo0 He He' Hbs]; subst.
    apply expr_no_alloc_fill_inv in Hna.
    inversion Hbs; subst; try done; cbn in Hna; contradiction.
  Qed.

  Lemma expr_no_alloc_base_step p e σ e' σ' efs eo :
    prog_no_alloc p → expr_no_alloc e →
    base_step p e σ e' σ' efs eo → expr_no_alloc e'.
  Proof.
    intros Hp Hna Hbs.
    (* [tauto] is avoided on purpose: it silently uses the section
       variable [ext_funcs] as an inhabitant. *)
    inversion Hbs; subst; cbn in *; try done;
      repeat match goal with H : _ ∧ _ |- _ => destruct H end; try done.
    all: try (split_and!; done).
    all: try (match goal with |- expr_no_alloc (subst' ?b _ _) =>
                destruct b; cbn; [done | by apply expr_no_alloc_subst] end).
    (* CallKnownS *)
    match goal with H : p !! _ = Some ?fn |- _ =>
      pose proof (Hp _ _ H) as Hbody; destruct fn as [arg body] end.
      unfold apply_func. cbn. apply expr_no_alloc_subst. exact Hbody.
  Qed.

  Lemma expr_no_alloc_prim_step p e σ e' σ' efs eo :
    prog_no_alloc p → expr_no_alloc e →
    prim_step p e σ e' σ' efs eo → expr_no_alloc e'.
  Proof.
    intros Hp Hna Hstep.
    inversion Hstep as [K e1 e2 σ1 σ2 e1' e2' efs0 eo0 He He' Hbs]; subst.
    eapply expr_no_alloc_fill_swap; [exact Hna |].
    eapply expr_no_alloc_base_step; [exact Hp | | exact Hbs].
    eapply expr_no_alloc_fill_inv; exact Hna.
  Qed.

  Lemma no_alloc_reachable_nofork p T σ :
    prog_no_alloc p → Forall expr_no_alloc T → reachable_nofork p T σ.
  Proof.
    intros Hp HT I T' σ' tr i e e' σ'' efs eo Hs Hl Hprim.
    revert HT Hl Hprim.
    induction Hs as [T0 σ0 | T0 T1 T2 σ0 σ1 σ2 j J eo0 t Hstep Hrest IH];
      intros HT Hl Hprim.
    - eapply expr_no_alloc_prim_step_nofork; [|exact Hprim].
      eapply Forall_lookup_1; [exact HT | exact Hl].
    - apply pool_step_iff in Hstep as (e0 & e1 & efs1 & Hp1 & Hl1 & ->).
      pose proof (Forall_lookup_1 _ _ _ _ HT Hl1) as Hna0.
      rewrite (expr_no_alloc_prim_step_nofork _ _ _ _ _ _ _ Hna0 Hp1) app_nil_r
        in IH |- *.
      eapply IH; [| exact Hl | exact Hprim].
      apply Forall_insert; [exact HT |].
      eapply expr_no_alloc_prim_step; [exact Hp | exact Hna0 | exact Hp1].
  Qed.

  Lemma no_alloc_singleton_reachable_nofork p e σ :
    prog_no_alloc p → expr_no_alloc e → reachable_nofork p [e] σ.
  Proof. intros Hp He. apply no_alloc_reachable_nofork; [exact Hp | by constructor]. Qed.

  Lemma wf_prog_no_alloc uid p e :
    program_well_formed heap_by_uid uid p e → prog_no_alloc p.
  Proof.
    intros [_ Hwfp] f [x body] Hl.
    destruct (Hwfp f (x, body) Hl) as [? _]. done.
  Qed.

  Lemma wf_reachable_nofork uid p e σ :
    program_well_formed heap_by_uid uid p e → reachable_nofork p [e] σ.
  Proof.
    intros Hwf. apply no_alloc_singleton_reachable_nofork.
    - by eapply wf_prog_no_alloc.
    - destruct Hwf as [[? _] _]. done.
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

  (** Obtain the external ABI premise at a *reachable call site* from
      the structural invariant, without imposing pointer-freedom on
      unrelated internal calls or values in [ext_rel]. *)
  Lemma well_formed_external_call_arg p uid e K fname argv :
    expr_well_formed p uid e ->
    e = fill K (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p !! fname = None ->
    loc_free argv.
  Proof.
    intros (_ & _ & Hext) -> Hnone.
    apply expr_loc_free_at_ext_fill_inv in Hext.
    cbn in Hext.
    destruct Hext as [Hok _].
    unfold ext_call_arg_ok in Hok.
    rewrite Hnone in Hok.
    exact Hok.
  Qed.

  (** The corresponding fact for a redex nested both in its own
      evaluation context and in the enclosing target thread.  This is
      the shape presented to closed simulation by a thread pool. *)
  Lemma well_formed_external_call_thread p uid e_t
      (K_thread K_call : ectx) fname argv :
    expr_well_formed p uid (fill K_thread e_t) →
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) →
    p !! fname = None →
    loc_free argv.
  Proof.
    intros (_ & _ & Hext) -> Hnone.
    apply expr_loc_free_at_ext_fill_inv in Hext.
    apply expr_loc_free_at_ext_fill_inv in Hext.
    cbn in Hext.
    destruct Hext as [Hok _].
    unfold ext_call_arg_ok in Hok.
    rewrite Hnone in Hok.
    exact Hok.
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

  (** The boundary invariant is stable along any finite sequential
      execution.  This packages the single-step result into the form
      needed by a reachability-sensitive external-call rule. *)
  Lemma program_state_preserved_by_hl_steps uid p :
    (forall fname argv vret,
       loc_free argv -> after_external vret fname argv -> loc_free vret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    map_Forall (fun _ '(_, body) => expr_well_formed p uid body) p ->
    forall (start finish : expr * state),
    rtc (fun '(e0, σ0) '(e1, σ1) => hl_prim_step p e0 σ0 e1 σ1)
        start finish ->
    program_state heap_by_uid uid start.2 /\
      expr_well_formed p uid start.1 ->
    program_state heap_by_uid uid finish.2 /\
      expr_well_formed p uid finish.1.
  Proof.
    intros Haxef Hadd Hwfp start finish Hsteps.
    induction Hsteps as [x | x [e1 σ1] z Hstep Hrest IH].
    - done.
    - destruct x as [e_cur σ_cur].
      intros [Hstate_cur Hwf_cur].
      pose proof (program_state_preserved_by_hl_prim_step uid p _ _ _ _
                    Haxef Hadd Hwf_cur Hwfp Hstate_cur Hstep)
        as [Hstate_next Hwf_next].
      apply IH. by split.
  Qed.

  (** The executable form of the guard required by [prog_rel_guarded].
      A pointer-free external argument follows from a well-formed initial
      program and any finite execution reaching that call site, including
      calls nested under multiple evaluation contexts. *)
  Lemma reachable_external_call_arg_from_steps uid p e_init σ_init
      e_t σ_t (K_thread K_call : ectx) fname argv :
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p e_init ->
    program_state heap_by_uid uid σ_init ->
    rtc (fun '(e0, σ0) '(e1, σ1) => hl_prim_step p e0 σ0 e1 σ1)
        (e_init, σ_init) (fill K_thread e_t, σ_t) ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p !! fname = None ->
    loc_free argv.
  Proof.
    intros Hreturns Hadd [Hwf_init Hwfp] Hstate_init Hsteps Hcall Hnone.
    pose proof (program_state_preserved_by_hl_steps uid p
                  Hreturns Hadd Hwfp
                  (e_init, σ_init) (fill K_thread e_t, σ_t)
                  Hsteps (conj Hstate_init Hwf_init))
      as [_ Hwf_reachable].
    eapply well_formed_external_call_thread; eauto.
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
  CoInductive respecting_the_specs (p : prog) (uid: uobj_id) : expr -> state -> (val -> state -> Prop) -> Prop :=
    | rts_base : forall e m Q m',
      R_relation uid m m' false ->
      (* All three cases as a conjunction — only the applicable one matters *)
      ((forall (e' : expr) (m'' : state), hl_prim_step p e m' e' m'' -> respecting_the_specs p uid e' m'' Q)
      /\ (forall v, hl_halted e = Some v -> Q v m')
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
  Definition build_target_specification (Q : val -> state -> Prop) : val -> state -> Prop :=
    fun v_t t_mem =>
      exists v_s s_mem,
        obs_val v_t v_s /\ equivalence s_mem t_mem /\ Q v_s s_mem.

  Context `{!simpleGpreS Σ}.
  Context `{!simpleGS Σ}.

  (** The observable ABI of a single external function.  The restriction on
      call arguments belongs to a call site; the guarantee about returns
      belongs to the environment/function contract. *)
  Record external_boundary_contract (f : string) : Prop := {
    external_returns_loc_free :
      ∀ arg ret, loc_free arg → after_external ret f arg → loc_free ret
  }.

  Lemma external_boundary_contract_of_global
      (Hreturns : ∀ f arg ret,
          loc_free arg → after_external ret f arg → loc_free ret) f :
    external_boundary_contract f.
  Proof. constructor. intros. eapply Hreturns; eauto. Qed.

  (** Pointer-free values are related exactly by equality for *every*
      location relation, not just the ambient [simpleGS] instance.
      This parametric version is needed while allocating fresh heap and
      bijection ghost names in the initial adequacy construction. *)
  Lemma loc_free_gen_val_rel_refl
      (R : loc → loc → iProp Σ) (v : val) :
    loc_free v → ⊢ gen_val_rel R v v.
  Proof.
    induction v as [[n|b| | |l|f]|v1 IH1 v2 IH2|v IH|v IH];
      simpl; intros H; try contradiction;
      try (iPureIntro; reflexivity).
    - destruct H as [H1 H2].
      iSplitL; [iApply (IH1 H1) | iApply (IH2 H2)].
    - iApply (IH H).
    - iApply (IH H).
  Qed.

  Lemma loc_free_gen_val_rel_eq
      (R : loc → loc → iProp Σ) (v_t v_s : val) :
    loc_free v_t → gen_val_rel R v_t v_s -∗ ⌜v_t = v_s⌝.
  Proof.
    revert v_s.
    induction v_t as [[n|b| | |l|f]|v1 IH1 v2 IH2|v IH|v IH];
      intros v_s Hfree; try contradiction;
      destruct v_s as [[n'|b'| | |l'|f']|vs1 vs2|vs|vs];
      simpl.
    all: try solve [iIntros "%Heq"; iPureIntro; congruence].
    all: try solve [iIntros "H"; iDestruct "H" as %Heq; iPureIntro; congruence].
    all: try solve [iIntros "H"; iExFalso; iExact "H"].
    - destruct Hfree as [Hfree1 Hfree2].
      iIntros "[H1 H2]".
      iDestruct (IH1 _ Hfree1 with "H1") as %->.
      iDestruct (IH2 _ Hfree2 with "H2") as %->.
      iPureIntro; reflexivity.
    - iIntros "H". iDestruct (IH _ Hfree with "H") as %->.
      iPureIntro; reflexivity.
    - iIntros "H". iDestruct (IH _ Hfree with "H") as %->.
      iPureIntro; reflexivity.
  Qed.

  (** Pointer-free interface values admit equality at a concrete external
      boundary, even though general [val_rel] allows heap relocation. *)
  Lemma loc_free_val_rel_refl (v : val) :
    loc_free v → ⊢ val_rel v v.
  Proof.
    induction v as [[n|b| | |l|f]|v1 IH1 v2 IH2|v IH|v IH];
      simpl; intros H; try contradiction;
      try (iPureIntro; reflexivity).
    - destruct H as [H1 H2]. iSplit; [iApply (IH1 H1) | iApply (IH2 H2)].
    - iApply (IH H).
    - iApply (IH H).
  Qed.

  Lemma loc_free_val_rel_eq (v_t v_s : val) :
    loc_free v_t → val_rel v_t v_s -∗ ⌜v_t = v_s⌝.
  Proof.
    revert v_s.
    induction v_t as [[n|b| | |l|f]|v1 IH1 v2 IH2|v IH|v IH];
      intros v_s Hfree; try contradiction;
      destruct v_s as [[n'|b'| | |l'|f']|vs1 vs2|vs|vs];
      simpl.
    all: try solve [iIntros "%Heq"; iPureIntro; congruence].
    all: try solve [iIntros "H"; iDestruct "H" as %Heq; iPureIntro; congruence].
    all: try solve [iIntros "H"; iExFalso; iExact "H"].
    - destruct Hfree as [Hfree1 Hfree2].
      iIntros "[H1 H2]".
      iDestruct (IH1 _ Hfree1 with "H1") as %->.
      iDestruct (IH2 _ Hfree2 with "H2") as %->.
      iPureIntro; reflexivity.
    - iIntros "H". iDestruct (IH _ Hfree with "H") as %->.
      iPureIntro; reflexivity.
    - iIntros "H". iDestruct (IH _ Hfree with "H") as %->.
      iPureIntro; reflexivity.
  Qed.

  (** The pointer-free ABI relation can be constructed independently of
      the legacy [sheapGS_simulirisGS] instance and its two admitted
      obligations.  This is a concrete, mechanically checked dictionary
      for exactly the boundary values on which REVAL relies. *)
  Global Instance loc_free_guarded_external_rel :
      guardedExternalRel (λ _ v_t v_s, val_rel v_t v_s) loc_free.
  Proof.
    constructor.
    - iIntros (π v_t v_s) "%Hfree Hval".
      iApply (loc_free_val_rel_eq v_t v_s Hfree with "Hval").
    - iIntros (π v) "%Hfree".
      iApply loc_free_val_rel_refl. done.
  Qed.

  (** A single explicit dictionary pairs the actual REVAL core with its
      guarded boundary proof.  It is deliberately not registered as a
      second implicit [simulirisCoreGS] instance. *)
  Definition reval_guarded_simuliris :
      guardedSimulirisGS (PROP := iPropI Σ) (Λ := simp_lang) loc_free := {|
    guarded_sim_core := sheapGS_simulirisCoreGS;
    guarded_sim_boundary := loc_free_guarded_external_rel;
  |}.

  (** The complete external function contract can now be discharged using
      only the independent guarded ABI dictionary, instead of projecting
      either of the admitted fields of [sheapGS_simulirisGS]. *)
  Lemma loc_free_guarded_external_function f :
    (∀ arg ret, loc_free arg → after_external ret f arg → loc_free ret) →
    ⊢ ∀ (π : thread_id) (v_t v_s : val),
      ⌜loc_free v_t⌝ -∗ val_rel v_t v_s -∗
      ⌜v_t = v_s⌝ ∗
      (∀ ret_t, ⌜after_external ret_t f v_t⌝ -∗
        ∃ ret_s, ⌜after_external ret_s f v_s⌝ ∗
                 ⌜ret_t = ret_s⌝ ∗ val_rel ret_t ret_s).
  Proof.
    intros Hreturns.
    iIntros (π v_t v_s) "%Hfree Hval".
    iDestruct (guarded_external_value_eq
      (R := λ _ v_t v_s, val_rel v_t v_s)
      (arg_guard := loc_free) π v_t v_s with "[//] Hval") as %Heq.
    subst v_s.
    iSplit; first done.
    iIntros (ret_t) "%Hafter".
    iExists ret_t.
    iSplit; first done.
    iSplit; first done.
    iApply (guarded_external_refl
      (R := λ _ v_t v_s, val_rel v_t v_s)
      (arg_guard := loc_free) π ret_t).
    iPureIntro. eapply Hreturns; eauto.
  Qed.

  (** Connect the admit-free core dictionary to the actual REVAL
      heap-bijection value relation.  No legacy simulirisGS fields are
      involved in this definitional equality. *)
  Lemma core_external_relation_is_val_rel (π : thread_id) (v_t v_s : val) :
    core_ext_rel π v_t v_s ⊣⊢ val_rel v_t v_s.
  Proof. done. Qed.

  Lemma loc_free_core_external_function f :
    (∀ arg ret, loc_free arg → after_external ret f arg → loc_free ret) →
    ⊢ ∀ (π : thread_id) (v_t v_s : val),
      ⌜loc_free v_t⌝ -∗ core_ext_rel π v_t v_s -∗
      ⌜v_t = v_s⌝ ∗
      (∀ ret_t, ⌜after_external ret_t f v_t⌝ -∗
        ∃ ret_s, ⌜after_external ret_s f v_s⌝ ∗
                 ⌜ret_t = ret_s⌝ ∗ core_ext_rel π ret_t ret_s).
  Proof.
    intros Hreturns.
    change (⊢ ∀ (π : thread_id) (v_t v_s : val),
      ⌜loc_free v_t⌝ -∗ val_rel v_t v_s -∗
      ⌜v_t = v_s⌝ ∗
      (∀ ret_t, ⌜after_external ret_t f v_t⌝ -∗
        ∃ ret_s, ⌜after_external ret_s f v_s⌝ ∗
                 ⌜ret_t = ret_s⌝ ∗ val_rel ret_t ret_s)).
    iApply (loc_free_guarded_external_function f Hreturns).
  Qed.

  (** A sound external-function compatibility rule, restricted to the
      pointer-free ABI used by the compartmentalized REVAL theorem.
      Unlike [ext_rel_value_eq] / [ext_rel_refl], this does not claim
      anything about unrelated or pointer-carrying values. *)
  Lemma loc_free_external_compatibility f v_t v_s vret_s :
    external_boundary_contract f →
    loc_free v_t →
    after_external vret_s f v_s →
    val_rel v_t v_s -∗
    ∃ vret_t, ⌜after_external vret_t f v_t⌝ ∗ val_rel vret_t vret_s.
  Proof.
    intros Hreturns Harg Hafter.
    iIntros "Hrel".
    iDestruct (loc_free_val_rel_eq v_t v_s Harg with "Hrel") as %Heq.
    subst v_s.
    iExists vret_s. iSplit; first done.
    iApply loc_free_val_rel_refl.
    eapply (external_returns_loc_free _ Hreturns); eauto.
  Qed.

  (** Under the pointer-free external ABI, the concrete call events also
      agree exactly, as required by [TraceRel].  This is deliberately
      scoped to an actual external call rather than all [val_rel] values. *)
  Lemma loc_free_external_event_compatibility f v_t v_s vret_s :
    external_boundary_contract f →
    loc_free v_t →
    after_external vret_s f v_s →
    val_rel v_t v_s -∗
    ∃ vret_t,
      ⌜after_external vret_t f v_t⌝ ∗
      ⌜(ExtEvent f v_t vret_t) = (ExtEvent f v_s vret_s)⌝ ∗
      val_rel vret_t vret_s.
  Proof.
    intros Hreturns Harg Hafter.
    iIntros "Hrel".
    iDestruct (loc_free_val_rel_eq v_t v_s Harg with "Hrel") as %Heq.
    subst v_s.
    iExists vret_s.
    iSplit; first done.
    iSplit; first done.
    iApply loc_free_val_rel_refl.
    eapply (external_returns_loc_free _ Hreturns); eauto.
  Qed.

  (** Target-first external-event compatibility for a *reachable* call.
      This is the precise boundary case needed by closed simulation:
      the call-site invariant supplies pointer-freedom for the argument;
      the environmental contract supplies it for the return value.
      Unlike the two generic [ext_rel] obligations, neither fact is
      asserted for unrelated values or internal function calls. *)
  Lemma reachable_external_event_compatibility
      p uid e K f v_t v_s vret_t :
    external_boundary_contract f →
    expr_well_formed p uid e →
    e = fill K (Call (Val (LitV (LitFn f))) (Val v_t)) →
    p !! f = None →
    after_external vret_t f v_t →
    val_rel v_t v_s -∗
    ∃ vret_s,
      ⌜after_external vret_s f v_s⌝ ∗
      ⌜ExtEvent f v_t vret_t = ExtEvent f v_s vret_s⌝ ∗
      val_rel vret_t vret_s.
  Proof.
    intros Hboundary Hwf Hcall Hnone Hafter.
    pose proof (well_formed_external_call_arg p uid e K f v_t
                  Hwf Hcall Hnone) as Hfree.
    iIntros "Hval".
    iDestruct (loc_free_val_rel_eq v_t v_s Hfree with "Hval") as %Heq.
    subst v_s.
    iExists vret_t.
    iSplit; first done.
    iSplit; first done.
    iApply loc_free_val_rel_refl.
    eapply (external_returns_loc_free _ Hboundary); eauto.
  Qed.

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

  Definition respecting_frame_prefix (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : val -> state -> Prop) : Prop :=
    exists m0,
      R_relation uid m m0 false /\
      (* halted -> Q *)
      (forall v, hl_halted e = Some v -> Q v m0).

  Definition respecting_the_specs_prefix
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : val -> state -> Prop) : Prop :=
      forall e' m',
        rtc (spec_step p uid) (e, m) (e', m') ->
        respecting_frame_prefix p uid e' m' Q.

  Lemma respecting_prefix_shift
    (p : prog) (uid : uobj_id) (Q : val -> state -> Prop)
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
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : val -> state -> Prop) :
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
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : val -> state -> Prop) :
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
    (p : prog) (uid : uobj_id) (e : expr) (m : state) (Q : val -> state -> Prop)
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
    (p : prog) (uid : uobj_id) (Q_t : val -> state -> Prop) :
    (forall e m, Inv e m -> closed (heap_by_uid uid) m) ->
    (forall e m e' m',
      Inv e m -> hl_prim_step p e m e' m' -> Inv e' m') ->
    (forall e m v,
      Inv e m -> hl_halted e = Some v -> Q_t v m) ->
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
      + intros v Hhalted.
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
    reachable_nofork p [e] σ →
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
      pose proof (reachable_nofork_step _ _ _ _ _ _ _ Hno_fork Hstep) as Hno_fork1.
      apply pool_step_iff in Hstep as (ex & ex' & efs & Hprim & Hlook & Hupd).
      pose proof (reachable_nofork_now _ _ _ _ _ _ _ _ _ Hno_fork Hlook Hprim) as ->.
      simpl in Hlook. destruct i; [|destruct i; discriminate].
      injection Hlook as ->.
      specialize (IH Hno_fork1).
      simpl in Hupd. subst T1.
      eapply (rtc_l _ (ex, σ0) (ex', σ1) (e_fin, σ2)).
      + exact (hl_prim_step_base p ex σ0 σ1 ex' [] eo Hprim).
      + exact (IH ex' e_fin eq_refl HT').
  Qed.

  (** The single thread reached by a target prefix does not fork. *)
  Lemma reval_prefix_nofork (p : prog) (e_init : expr) σ_init J e_t σ_t tr e' σ' efs eo :
    reachable_nofork p [e_init] σ_init →
    pool_steps p [e_init] σ_init J [e_t] σ_t tr →
    prim_step p e_t σ_t e' σ' efs eo → efs = [].
  Proof.
    intros Hnf Hpre Hprim.
    eapply (reachable_nofork_now _ [e_t] σ_t 0); [| done | exact Hprim].
    eapply reachable_nofork_steps; [exact Hnf | exact Hpre].
  Qed.

  (** Reachable external boundary ABI for the actual singleton thread-pool
      executions used by REVAL's no-fork adequacy theorem.  The guard is
      proved for each reached call, not imposed on all logical values. *)
  Lemma reachable_external_call_arg_from_pool_steps
      uid p e_init σ_init e_t σ_t
      (K_thread K_call : ectx) fname argv
      (J : list uobj_id) (t : trace) :
    reachable_nofork p [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p [e_init] σ_init J [fill K_thread e_t] σ_t t ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p !! fname = None ->
    loc_free argv.
  Proof.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hsteps Hcall Hnone.
    eapply reachable_external_call_arg_from_steps;
      [exact Hreturns | exact Hadd | exact Hwf | exact Hstate
      | | exact Hcall | exact Hnone].
    eapply no_fork_pool_steps_to_rtc; eauto.
  Qed.

  (** No-fork executions cannot grow the singleton thread pool.  Keeping
      the tail in the statement matches the thread-list representation
      available inside the execution-level REVAL invariant. *)
  Lemma no_fork_singleton_pool_tail (p : prog) (e e' : expr)
      (σ σ' : state) (J : list nat) (T : list expr) (t : trace) :
    reachable_nofork p [e] σ ->
    pool_steps p [e] σ J (e' :: T) σ' t ->
    T = [].
  Proof.
    intros Hno_fork Hsteps.
    pose proof (nofork_pool_steps_length _ _ _ _ _ _ _ Hno_fork Hsteps) as Hlen.
    simpl in Hlen. destruct T; [reflexivity | simpl in Hlen; lia].
  Qed.

  (** Runtime ABI rule for reachable REVAL external events.  The ordinary
      open-simulation instance has no legacy external-value obligations.
      The reachable target prefix, rather than a global pointer-equality
      axiom, supplies the pointer-free condition at each call site. *)
  Section reachable_open_runtime.
  Local Instance runtime_simulirisGS :
      simulirisGS (iPropI Σ) simp_lang :=
    @sheapGS_simulirisGS Σ _ (@simple_inv Σ _).

  Local Instance runtime_guarded_external_rel :
      guardedExternalRel
        (λ π v_t v_s, ext_rel π v_t v_s) loc_free.
  Proof.
    constructor.
    - iIntros (π v_t v_s) "%Hfree Hval".
      iApply (loc_free_val_rel_eq v_t v_s Hfree with "Hval").
    - iIntros (π v) "%Hfree".
      iApply loc_free_val_rel_refl; done.
  Qed.

  (** Whole-program relation for the actual REVAL main replacement.
      Its external-function clause is proved using the guarded ABI
      rather than either legacy unconditional [ext_rel] obligation. *)
  Lemma reval_guarded_prog_rel_insert
      (e_s e_t : expr) (x : string) (p : prog) :
    map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_t ∪ free_vars e_s ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    ⊢ prog_rel_guarded loc_free
      (<["main":=(x,e_t)]> p) (<["main":=(x,e_s)]> p).
  Proof using All.
    intros Hpwf Hfree Hrel Hreturns.
    iApply prog_rel_guarded_refl_insert.
    - iModIntro. iApply log_rel_func; first exact Hfree.
      iApply Hrel.
    - iIntros "!# %f %fn %Hfn".
      destruct fn as [arg body].
      destruct (Hpwf _ _ Hfn) as [Hwfb Hvars].
      iApply log_rel_func; first set_solver.
      iApply log_rel_refl. done.
    - iIntros "!# %f %Hnone".
      rewrite /ext_func_rel_guarded.
      iIntros (v_t v_s π) "%Harg_free Hval".
      iDestruct (@guarded_external_value_eq
        (iPropI Σ) simp_lang
        (λ π v_t v_s, ext_rel π v_t v_s)
        loc_free runtime_guarded_external_rel π v_t v_s
        with "[//] Hval") as %Heq.
      subst v_s.
      iSplit; first done.
      iIntros (ret_t) "%Hafter".
      iExists ret_t.
      iSplit; first done.
      iSplit; first done.
      iApply (@guarded_external_refl
        (iPropI Σ) simp_lang
        (λ π v_t v_s, ext_rel π v_t v_s)
        loc_free runtime_guarded_external_rel π ret_t).
      iPureIntro. eapply Hreturns; eauto.
  Qed.

  (** Explicit REVAL initialization bridge.  Once the initial
      heap-bijection state and guarded program relation have been
      constructed, the actual main-thread open simulation follows
      from the common initial-call lemma, without [open_to_closed]. *)
  Lemma reval_guarded_initial_open_msim
      p_t p_s (fn_s : func) σ_t σ_s :
    p_s !! "main" = Some fn_s →
    isat (prog_rel_guarded loc_free p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [language.of_call "main" #()] ∗
      progs_are p_t p_s ∗ ext_rel 0 #() #()) →
    open_msim_guarded (sat:=isat) p_t p_s loc_free
      [language.of_call "main" #()] σ_t
      [language.of_call "main" #()] σ_s.
  Proof.
    intros Hmain Hinit.
    eapply (open_msim_guarded_initial_call (sat:=isat)
      p_t p_s loc_free "main" #() #() fn_s σ_t σ_s);
      eauto.
  Qed.


  Lemma reachable_open_sim_external_step_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s : expr) (σ_t σ_s : state) (T_s : list expr)
      e_t' σ_t' efs ev :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' efs (Some ev) →
    T_s !! 0 = Some e_s →
    pool_safe p_s T_s σ_s →
    state_interp p_t σ_t p_s σ_s T_s -∗
    sim_expr (lift_post (ext_rel 0)) 0 e_t e_s ==∗
    ∃ f (K_t : ectx) v_t (K_s' : ectx) v_s σ_s' ret_t,
      ⌜e_t = fill K_t (of_call f v_t)⌝ ∗
      ⌜e_t' = fill K_t (of_val ret_t)⌝ ∗
      ⌜σ_t' = σ_t ∧ efs = []⌝ ∗
      ⌜p_t !! f = None ∧ p_s !! f = None⌝ ∗
      ⌜v_t = v_s⌝ ∗
      ⌜ev = ExtEvent f v_t ret_t⌝ ∗
      ⌜steps_no_fork_and_extcall p_s e_s σ_s
          (fill K_s' (of_call f v_s)) σ_s'⌝ ∗
      ⌜after_external ret_t f v_s⌝ ∗
      ⌜prim_step p_s
          (fill K_s' (of_call f v_s)) σ_s'
          (fill K_s' (of_val ret_t)) σ_s' [] (Some ev)⌝ ∗
      state_interp p_t σ_t p_s σ_s'
        (<[0 := fill empty_ectx (fill K_s' (of_call f v_s))]> T_s) ∗
      sim_expr (lift_post (ext_rel 0)) 0
        (fill K_t (of_val ret_t)) (fill K_s' (of_val ret_t)).
  Proof using All.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
           Hdomain Hprim Hlook Hsafe.
    assert (Hguard : ∀ f K v,
      e_t = fill K (of_call f v) →
      p_t !! f = None → loc_free v).
    { intros f K v Hcall Hnone.
      eapply (reachable_external_call_arg_from_pool_steps
        uid p_t e_init σ_init e_t σ_t
        empty_ectx K f v J tr
        Hnofork Hreturns Hadd Hwf Hinit).
      - by rewrite fill_empty.
      - exact Hcall.
      - exact Hnone. }
    iIntros "Hstate Hsim".
    iApply (open_sim_external_step_abi
        loc_free runtime_guarded_external_rel
        p_t p_s σ_t σ_s T_s 0 e_t e_s empty_ectx
        e_t' σ_t' efs ev Hguard Hdomain Hreturns
        Hprim with "Hstate Hsim").
    - by rewrite fill_empty.
    - exact Hsafe.
  Qed.

  (** Executable REVAL external-event step for the *new* meta-level
      open simulation.  The target prefix is the proof of the ABI
      guard at the reached call site; the source event and successor
      meta-level simulation are produced by the generic theorem. *)
  Lemma reachable_open_msim_external_step_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t : expr) (σ_t σ_s : state) (T_s : list expr)
      e_t' σ_t' efs ev :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' efs (Some ev) →
    pool_safe p_s T_s σ_s →
    open_msim (sat:=isat) p_t p_s [e_t] σ_t T_s σ_s →
    ∃ T_s' σ_s' J',
      pool_steps p_s T_s σ_s J' T_s' σ_s' [ev] ∧
      open_msim (sat:=isat)
        p_t p_s [e_t'] σ_t' T_s' σ_s'.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hprim Hsafe Hsim.
    assert (Hguard : ∀ f K v,
        e_t = fill K (of_call f v) →
        p_t !! f = None → loc_free v).
    { intros f K v Hcall Hnone.
      eapply (reachable_external_call_arg_from_pool_steps
        uid p_t e_init σ_init e_t σ_t
        empty_ectx K f v J tr
        Hnofork Hreturns Hadd Hwf Hinit).
      - by rewrite fill_empty.
      - exact Hcall.
      - exact Hnone. }
    eapply (open_msim_external_step
        (sat:=isat)
        p_t p_s loc_free runtime_guarded_external_rel
        [e_t] σ_t T_s σ_s 0 e_t e_t' σ_t' efs ev);
      eauto.
  Qed.

  (** A *single* reachable REVAL target pool step, whether an ordinary
      instruction, a known-function call, or an external event.
      All three cases reuse the existing open simulation and the
      persistent guarded program relation.  The only pointer-free
      requirement is extracted from the actual target execution prefix
      at an external call. *)
  Lemma reachable_open_msim_guarded_step_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t : expr) (σ_t σ_s : state) (T_s : list expr)
      i T_t' σ_t' eo :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_step p_t [e_t] σ_t i T_t' σ_t' eo →
    pool_safe p_s T_s σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t T_s σ_s →
    ∃ T_s' σ_s' J' tr_s,
      pool_steps p_s T_s σ_s J' T_s' σ_s' tr_s ∧
      TraceRel (match eo with None => [] | Some ev => [ev] end) tr_s ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free T_t' σ_t' T_s' σ_s'.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hstep Hsafe Hsim.
    assert (Hguard :
      ∀ e0 f K v, [e_t] !! i = Some e0 →
        e0 = fill K (of_call f v) →
        p_t !! f = None → loc_free v).
    { intros e0 f K v Hlook Hcall Hnone.
      destruct i as [|i]; [|by simpl in Hlook].
      simpl in Hlook. inversion Hlook; subst e0.
      eapply (reachable_external_call_arg_from_pool_steps
        uid p_t e_init σ_init e_t σ_t
        empty_ectx K f v J tr
        Hnofork Hreturns Hadd Hwf Hinit);
        try assumption. }
    eapply (open_msim_guarded_step
        (sat:=isat)
        p_t p_s loc_free runtime_guarded_external_rel
        [e_t] σ_t T_s σ_s i T_t' σ_t' eo
        Hsim Hsafe Hstep Hguard Hdomain Hreturns).
    intros j e0 e1 σ1 efs ev Hl Hprim.
    eapply (reachable_nofork_now _ _ _ j); [|exact Hl|exact Hprim].
    eapply reachable_nofork_steps; [exact Hnofork | exact Hprefix].
  Qed.

  (** Observable external calls make genuine progress on the source.
      The reachable ABI proof supplies argument equality *at this
      call site*; the matched observable event forces a nonempty
      source schedule.  This is the external-call progress case
      required by singleton fair-divergence adequacy, not a global
      pointer-equality premise. *)
  Lemma reachable_open_msim_guarded_external_progress_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_t' : expr) (σ_t σ_s σ_t' : state)
      (T_s : list expr) ev :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' [] (Some ev) →
    pool_safe p_s T_s σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t T_s σ_s →
    ∃ T_s' σ_s' I,
      I ≠ [] ∧
      pool_steps p_s T_s σ_s I T_s' σ_s' [ev] ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free [e_t'] σ_t' T_s' σ_s'.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hprim Hsafe Hsim.
    assert (Hpool :
      pool_step p_t [e_t] σ_t 0 [e_t'] σ_t' (Some ev)).
    { apply (proj2 (pool_step_singleton
        p_t e_t σ_t 0 σ_t' [e_t'] (Some ev))).
      exists e_t', []. split; first exact Hprim.
      split; done. }
    destruct (reachable_open_msim_guarded_step_abi
      uid p_t p_s e_init σ_init J tr e_t σ_t σ_s T_s
      0 [e_t'] σ_t' (Some ev)
      Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hpool Hsafe Hsim) as
      (T_s' & σ_s' & I & tr_s & Hsrc & Htrace & Hnext).
    apply trace_rel_eq in Htrace as Heq.
    subst tr_s.
    exists T_s', σ_s', I.
    repeat split; eauto.
    intros ->.
    inversion Hsrc.
  Qed.

  (** REVAL's reachable-prefix invariant supplies the external-call
      guard needed by the open least-fixed-point *body*, not only by
      the already-unfolded meta-simulation.  Thus the fair-progress
      proof may use its inductive [L] stutter continuation and the
      coinductive [sim_expr] successor without legacy external axioms. *)
  Lemma reval_reachable_inner_external_progress
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s e_t' : expr) (σ_t σ_s σ_t' : state)
      (efs_t : list expr) ev
      (L : (exprO -d> exprO -d> iPropI Σ) -d> thread_id -d>
        exprO -d> exprO -d> iPropI Σ)
      (Φ : exprO -d> exprO -d> iPropI Σ) :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t (Some ev) →
    pool_safe p_s [e_s] σ_s →
    state_interp p_t σ_t p_s σ_s [e_s] -∗
    (∀ u_t u_s, Φ u_t u_s -∗
      lift_post (ext_rel 0) u_t u_s) -∗
    sim_expr_inner sim_expr L Φ 0 e_t e_s ==∗
    ∃ e_s' σ_s' I,
      ⌜I ≠ []⌝ ∗
      ⌜efs_t = [] ∧ σ_t' = σ_t⌝ ∗
      ⌜pool_steps p_s [e_s] σ_s I [e_s'] σ_s' [ev]⌝ ∗
      state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
      sim_expr Φ 0 e_t' e_s'.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hprim Hsafe.
    assert (Hguard : ∀ f K v,
      e_t = fill K (of_call f v) →
      p_t !! f = None → loc_free v).
    { intros f K v Hcall Hnone.
      eapply (reachable_external_call_arg_from_pool_steps
        uid p_t e_init σ_init e_t σ_t
        empty_ectx K f v J tr
        Hnofork Hreturns Hadd Hwf Hinit).
      - by rewrite fill_empty.
      - exact Hcall.
      - exact Hnone. }
    iIntros "SI Hpost Hinner".
    iApply (open_singleton_inner_external_step
      sim_expr L Φ loc_free runtime_guarded_external_rel
      p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t ev
      Hguard Hdomain Hreturns Hprim Hsafe
      with "SI Hpost Hinner").
  Qed.

  (** The eventful singleton case already satisfies the *fair-chunk*
      progress obligation: source thread zero is really scheduled and
      the remaining source configuration is a singleton.  The first
      fact comes from the observable event, the second from no-fork
      preservation.  Source safety is inherited from the initial safe
      configuration. *)
  Lemma reachable_guarded_external_fair_chunk_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_t' e_s : expr)
      (σ_t σ_s σ_t' : state) ev :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' [] (Some ev) →
    pool_safe p_s [e_s] σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s →
    ∃ e_s' σ_s' I,
      pool_steps p_s [e_s] σ_s I [e_s'] σ_s' [ev] ∧
      ∅ ⊂ active_threads [e_s] ⊆ list_to_set I ∧
      pool_safe p_s [e_s'] σ_s' ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free [e_t'] σ_t' [e_s'] σ_s'.
  Proof.
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hprim Hsafe Hsim.
    destruct (reachable_open_msim_guarded_external_progress_abi
      uid p_t p_s e_init σ_init J tr e_t e_t'
      σ_t σ_s σ_t' [e_s] ev
      Hnofork_t Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hprim Hsafe Hsim) as
      (T_s' & σ_s' & I & Hne & Hsteps & Hnext).
    pose proof (nofork_pool_steps_length p_s [e_s] σ_s I
      T_s' σ_s' [ev] Hnofork_s Hsteps) as Hlen.
    destruct T_s' as [|e_s' Ttail]; simpl in Hlen;
      first lia.
    destruct Ttail as [|e_s'' Ttail]; simpl in Hlen;
      last lia.
    exists e_s', σ_s', I.
    split; first exact Hsteps.
    split.
    - eapply singleton_nonempty_steps_cover; eauto.
    - split.
      + eapply pool_steps_safe; eauto.
      + exact Hnext.
  Qed.

  (** All three non-value target-step cases, specialized to reachable
      REVAL singleton executions.  The known-function premise is
      extracted from the persistent [prog_rel_guarded] resource, while
      the external ABI guard is derived from the actual target prefix.
      Only a target-only internal step may keep the source unchanged,
      in which case the [L] inductive obligation is preserved. *)
  Lemma reval_reachable_inner_guarded_step
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s e_t' : expr) (σ_t σ_s σ_t' : state)
      (efs_t : list expr) eo
      (L : (exprO -d> exprO -d> iPropI Σ) -d>
        thread_id -d> exprO -d> exprO -d> iPropI Σ)
      (Φ : exprO -d> exprO -d> iPropI Σ) :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t eo →
    pool_safe p_s [e_s] σ_s →
    prog_rel_guarded loc_free p_t p_s -∗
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
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hprim Hsafe.
    assert (Hguard : ∀ f K v,
      e_t = fill K (of_call f v) →
      p_t !! f = None → loc_free v).
    { intros f K v Hcall Hnone.
      eapply (reachable_external_call_arg_from_pool_steps
        uid p_t e_init σ_init e_t σ_t
        empty_ectx K f v J tr
        Hnofork_t Hreturns Hadd Hwf Hinit).
      - by rewrite fill_empty.
      - exact Hcall.
      - exact Hnone. }
    iIntros "#Hprog SI Hpost Hinner".
    iAssert (□ ∀ f fn_t, ⌜p_t !! f = Some fn_t⌝ -∗
       ∃ fn_s, ⌜p_s !! f = Some fn_s⌝ ∗ func_rel fn_t fn_s)%I
      as "#Hfun".
    { iApply (prog_rel_guarded_internal_target with "Hprog"). }
    iApply (open_singleton_inner_guarded_step
      L Φ loc_free runtime_guarded_external_rel
      p_t p_s σ_t σ_s e_t e_s e_t' σ_t' efs_t eo
      (reachable_nofork_steps _ _ _ _ _ _ _ Hnofork_t Hprefix)
      Hnofork_s Hguard Hdomain Hreturns
      Hprim Hsafe
      with "Hfun SI Hpost Hinner").
  Qed.

  (** The runtime-indexed invariant intended for the strong
      least-fixpoint induction.  In contrast to the universal
      [open_core_progress], the quantification is restricted to the
      fixed REVAL target/source programs and to states reachable from
      the actual initial configuration.  It states *eventual genuine
      source progress* along a diverging target run, retaining the
      arbitrary continuation [Φ] and the program resources needed
      for the next coinductive round. *)
  Definition reval_runtime_singleton_progress
      (uid : uobj_id) p_t p_s e_init σ_init :
      (exprO -d> exprO -d> iPropI Σ) -d>
      thread_id -d> exprO -d> exprO -d> iPropI Σ :=
    λ Φ π e_t e_s,
    (∀ (J : list uobj_id) (tr : trace) (σ_t σ_s : state),
      ⌜π = 0⌝ -∗
      ⌜pool_steps p_t [e_init] σ_init J [e_t] σ_t tr⌝ -∗
      ⌜pool_safe p_s [e_s] σ_s⌝ -∗
      ⌜reachable_nofork p_s [e_s] σ_s⌝ -∗
      ⌜fair_div p_t [e_t] σ_t⌝ -∗
      prog_rel_guarded loc_free p_t p_s -∗
      state_interp p_t σ_t p_s σ_s [e_s] -∗
      (□ ∀ u_t u_s, Φ u_t u_s -∗
        lift_post (ext_rel 0) u_t u_s) -∗
      |==>
      ∃ e_t' σ_t' e_s' σ_s' (J' : list uobj_id)
          (tr_t : trace) (I : list uobj_id) (tr_s : trace),
        ⌜pool_steps p_t [e_t] σ_t J' [e_t'] σ_t' tr_t ∧
          J' ≠ [] ∧
          pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
          I ≠ [] ∧
          fair_div p_t [e_t'] σ_t' ∧
          pool_safe p_s [e_s'] σ_s'⌝ ∗
        prog_rel_guarded loc_free p_t p_s ∗
        state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
        sim_expr Φ 0 e_t' e_s')%I.

  Lemma reval_runtime_singleton_progress_ne
      (uid : uobj_id) p_t p_s e_init σ_init :
    NonExpansive
      (reval_runtime_singleton_progress
        uid p_t p_s e_init σ_init).
  Proof. solve_proper. Qed.

  (** An infinitely running target cannot have a returned value in
      its sole thread.  This closes the base/value branch of the new
      runtime-indexed least-fixpoint induction, with no assumptions
      about source heap contents or external calls. *)
  Lemma reval_runtime_singleton_progress_value
      (uid : uobj_id) p_t p_s e_init σ_init Φ v_t e_s :
    ⊢ reval_runtime_singleton_progress
      uid p_t p_s e_init σ_init Φ 0 (of_val v_t) e_s.
  Proof.
    rewrite /reval_runtime_singleton_progress.
    iIntros (J tr σ_t σ_s)
      "%Hindex %Hreach %Hsafe %_ %Hdiv Hprog SI Hpost".
    exfalso.
    exact (singleton_value_not_fair_div p_t v_t σ_t Hdiv).
  Qed.

  (** An induction-ready REVAL singleton step.  Unlike the meta-level
      step theorem, the silent branch retains the *least-fixed-point*
      recursive predicate [L].  Both branches carry the extended
      concrete target prefix, and any real source step clears the
      pending singleton fairness obligation while preserving source
      safety.  This is precisely the choice consumed by a
      runtime-indexed strong-stuttering induction. *)
  Lemma reval_reachable_inner_fair_split
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s e_t' : expr) (σ_t σ_s σ_t' : state)
      (efs_t : list expr) eo
      (L : (exprO -d> exprO -d> iPropI Σ) -d>
        thread_id -d> exprO -d> exprO -d> iPropI Σ)
      (Φ : exprO -d> exprO -d> iPropI Σ) :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' efs_t eo →
    pool_safe p_s [e_s] σ_s →
    prog_rel_guarded loc_free p_t p_s -∗
    state_interp p_t σ_t p_s σ_s [e_s] -∗
    (∀ u_t u_s, Φ u_t u_s -∗
      lift_post (ext_rel 0) u_t u_s) -∗
    sim_expr_inner sim_expr L Φ 0 e_t e_s ==∗
      ⌜pool_steps p_t [e_init] σ_init (J ++ [0])
        [e_t'] σ_t'
        (tr ++ match eo with None => [] | Some ev => [ev] end)⌝ ∗
      ((⌜eo = None ∧ efs_t = []⌝ ∗
        state_interp p_t σ_t' p_s σ_s [e_s] ∗
        L Φ 0 e_t' e_s)
      ∨ (∃ e_s' σ_s' I tr_s,
        ⌜I ≠ [] ∧
          pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
          TraceRel (match eo with None => [] | Some ev => [ev] end)
            tr_s ∧
          ({[0]} : gset nat) ∖ list_to_set I = ∅ ∧
          pool_safe p_s [e_s'] σ_s'⌝ ∗
        state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
        sim_expr Φ 0 e_t' e_s')).
  Proof.
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hprim Hsafe.
    assert (Htarget_step :
      pool_step p_t [e_t] σ_t 0 [e_t'] σ_t' eo).
    { apply (proj2 (pool_step_singleton
        p_t e_t σ_t 0 σ_t' [e_t'] eo)).
      exists e_t', [].
      split.
      - rewrite -(reval_prefix_nofork _ _ _ _ _ _ _ _ _ _ _ Hnofork_t Hprefix Hprim).
        exact Hprim.
      - split; done. }
    assert (Hprefix' :
      pool_steps p_t [e_init] σ_init (J ++ [0])
        [e_t'] σ_t'
        (tr ++ match eo with None => [] | Some ev => [ev] end)).
    { eapply pool_steps_trans; first exact Hprefix.
      apply (proj1 (pool_steps_single p_t
        [e_t] σ_t 0 [e_t'] σ_t' eo)).
      exact Htarget_step. }
    iIntros "Hprog SI Hpost Hinner".
    iMod (reval_reachable_inner_guarded_step
      uid p_t p_s e_init σ_init J tr
      e_t e_s e_t' σ_t σ_s σ_t' efs_t eo
      L Φ Hnofork_t Hnofork_s Hreturns Hadd
      Hwf Hinit Hprefix Hdomain Hprim Hsafe
      with "Hprog SI Hpost Hinner") as "[Hstutter | Hprogress]".
    - iModIntro. iSplit; first done.
      iLeft.
      iDestruct "Hstutter" as "(%Heo & SI & HL)".
      iFrame. iPureIntro.
      split; first exact Heo.
      exact (reval_prefix_nofork _ _ _ _ _ _ _ _ _ _ _ Hnofork_t Hprefix Hprim).
    - iModIntro. iSplit; first done.
      iRight.
      iDestruct "Hprogress" as
        (e_s' σ_s' I tr_s)
        "(%Hprogress & SI & Hrec)".
      destruct Hprogress as (Hnonempty & Hsteps & Htr).
      iExists e_s', σ_s', I, tr_s.
      iSplit.
      { iPureIntro. repeat split; auto.
        - eapply singleton_nonempty_steps_clear_obligation; eauto.
        - eapply pool_steps_safe; eauto. }
      iFrame.
  Qed.

  Print Assumptions reval_runtime_singleton_progress_value.
  Print Assumptions reval_reachable_inner_fair_split.

  (** Discharge the induction body for the *actual* REVAL runtime
      progress predicate.  Infinite target execution rules out a
      returned target value.  On each target step, the open logical
      relation either schedules the source (and we terminate the
      induction), or supplies the smaller least-fixed-point hypothesis
      at a configuration with the extended reachable target prefix.
      This proof does not postulate a numerical stuttering rank. *)
  Lemma reval_runtime_singleton_progress_body
      uid p_t p_s e_init σ_init :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    ⊢ □ ∀ Φ π e_t e_s,
      sim_expr_inner sim_expr
        (λ Ψ π' u_t u_s,
          (reval_runtime_singleton_progress
            uid p_t p_s e_init σ_init Ψ π' u_t u_s ∧
          sim_expr Ψ π' u_t u_s)%I)
        Φ π e_t e_s -∗
      reval_runtime_singleton_progress
        uid p_t p_s e_init σ_init Φ π e_t e_s.
  Proof.
    intros Hnofork_t Hreturns Hadd Hwf Hinit Hdomain.
    iModIntro. iIntros (Φ π e_t e_s) "Hinner".
    rewrite /reval_runtime_singleton_progress.
    iIntros (J tr σ_t σ_s)
      "%Hindex %Hprefix %Hsafe %Hnofork_s %Hfair #Hprog SI #Hpost".
    subst π.
    destruct (nofork_fair_div_singleton_step p_t e_t σ_t
      (reachable_nofork_steps _ _ _ _ _ _ _ Hnofork_t Hprefix) Hfair)
      as (e_t' & σ_t' & eo & Hprim & Hfair_next).
    assert (Htarget_one :
      pool_steps p_t [e_t] σ_t [0] [e_t'] σ_t'
        (match eo with None => [] | Some ev => [ev] end)).
    { apply (proj1 (pool_steps_single p_t
        [e_t] σ_t 0 [e_t'] σ_t' eo)).
      apply (proj2 (pool_step_singleton
        p_t e_t σ_t 0 σ_t' [e_t'] eo)).
      exists e_t', []. split; first exact Hprim.
      split; done. }
    iMod (reval_reachable_inner_fair_split
      uid p_t p_s e_init σ_init J tr
      e_t e_s e_t' σ_t σ_s σ_t' [] eo
      (λ Ψ π' u_t u_s,
        (reval_runtime_singleton_progress
          uid p_t p_s e_init σ_init Ψ π' u_t u_s ∧
        sim_expr Ψ π' u_t u_s)%I)
      Φ Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hprim Hsafe
      with "Hprog SI Hpost Hinner") as
      "(%Hprefix_next & [Hstutter | Hprogress])".
    - iDestruct "Hstutter" as "(%Hsilent & SI & Hrec)".
      iDestruct "Hrec" as "[Hind _]".
      iMod ("Hind" $! (J ++ [0])
        (tr ++ match eo with None => [] | Some ev => [ev] end)
        σ_t' σ_s with "[%] [%] [%] [%] [%] Hprog SI Hpost")
        as (e_t'' σ_t'' e_s'' σ_s'' J'' tr_t'' I tr_s)
        "(%Hresult & Hprog_tail & SI & Hsim)".
      { done. }
      { exact Hprefix_next. }
      { exact Hsafe. }
      { exact Hnofork_s. }
      { exact Hfair_next. }
      destruct Hresult as
        (Htarget_tail & Htarget_nonempty & Hsrc & Hsrc_nonempty &
         Hfair_tail & Hsafe_tail).
      iModIntro.
      iExists e_t'', σ_t'', e_s'', σ_s'',
        ([0] ++ J''),
        ((match eo with None => [] | Some ev => [ev] end) ++ tr_t''),
        I, tr_s.
      iSplit.
      { iPureIntro.
        repeat split; eauto using pool_steps_trans; try discriminate. }
      iFrame "Hprog_tail SI Hsim".
    - iDestruct "Hprogress" as
        (e_s' σ_s' I tr_s) "(%Hsrc & SI & Hsim)".
      destruct Hsrc as
        (Hnonempty & Hsrc & Htrace & Hcleared & Hsafe').
      iModIntro.
      iExists e_t', σ_t', e_s', σ_s',
        [0], (match eo with None => [] | Some ev => [ev] end),
        I, tr_s.
      iSplit.
      { iPureIntro. repeat split; auto; discriminate. }
      iFrame "Hprog SI Hsim".
  Qed.

  (** Rank-free eventual source progress, obtained by applying the
      already-proved OPEN strong least-fixed-point induction to the
      fully discharged REVAL runtime-indexed induction body.  This
      theorem no longer has a stuttering-rank or progress-case premise. *)
  Lemma reval_runtime_singleton_progress_from_sim
      uid p_t p_s e_init σ_init :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    ⊢ ∀ Φ π e_t e_s,
      sim_expr Φ π e_t e_s -∗
      reval_runtime_singleton_progress
        uid p_t p_s e_init σ_init Φ π e_t e_s.
  Proof.
    intros Hnofork_t Hreturns Hadd Hwf Hinit Hdomain.
    iApply (sim_expr_strong_stutter_ind
      (reval_runtime_singleton_progress
        uid p_t p_s e_init σ_init)
      (reval_runtime_singleton_progress_ne
        uid p_t p_s e_init σ_init)).
    iApply (reval_runtime_singleton_progress_body
      uid p_t p_s e_init σ_init
      Hnofork_t Hreturns Hadd Hwf Hinit Hdomain).
  Qed.

  (** Reify the rank-free logical progress theorem at the operational
      level.  Starting from a guarded OPEN meta-simulation and a fair
      diverging target singleton, one obtains finite *nonempty* source
      execution, target fair-divergent continuation, source safety and
      a fresh guarded meta-simulation.  Both programs are fixed, and
      target reachability is witnessed by the actual initial prefix. *)
  Lemma reachable_guarded_eventual_source_progress_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s : expr) (σ_t σ_s : state) :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s [e_s] σ_s →
    fair_div p_t [e_t] σ_t →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s →
    ∃ e_t' σ_t' e_s' σ_s' J' tr_t I tr_s,
      pool_steps p_t [e_t] σ_t J' [e_t'] σ_t' tr_t ∧
      J' ≠ [] ∧
      pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
      I ≠ [] ∧
      fair_div p_t [e_t'] σ_t' ∧
      pool_safe p_s [e_s'] σ_s' ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free [e_t'] σ_t' [e_s'] σ_s'.
  Proof.
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hsafe Hfair Hsim.
    rewrite /open_msim_guarded in Hsim.
    assert (Hout :
      isat (∃ (e_t' : expr) (σ_t' : state)
          (e_s' : expr) (σ_s' : state)
          (J' : list uobj_id) (tr_t : trace)
          (I : list uobj_id) (tr_s : trace),
        ⌜pool_steps p_t [e_t] σ_t J' [e_t'] σ_t' tr_t ∧
          J' ≠ [] ∧
          pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
          I ≠ [] ∧
          fair_div p_t [e_t'] σ_t' ∧
          pool_safe p_s [e_s'] σ_s'⌝ ∗
        (prog_rel_guarded loc_free p_t p_s ∗
          state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
          sim_expr (lift_post (ext_rel 0)) 0 e_t' e_s'))%I).
    { eapply sat_bupd.
      eapply sat_mono; last exact Hsim.
      iIntros "(#Hprog & SI & Hsims)".
      rewrite /=.
      iDestruct "Hsims" as "[Hsim _]".
      iPoseProof (reval_runtime_singleton_progress_from_sim
        uid p_t p_s e_init σ_init
        Hnofork_t Hreturns Hadd Hwf Hinit Hdomain
        $! (lift_post (ext_rel 0)) 0 e_t e_s
        with "Hsim") as "Hprogress".
      iMod ("Hprogress" $! J tr σ_t σ_s
        with "[%] [%] [%] [%] [%] Hprog SI []")
        as (e_t' σ_t' e_s' σ_s' J' tr_t I tr_s)
        "(%Hsteps & Hprog_next & SI & Hsim)".
      { done. }
      { exact Hprefix. }
      { exact Hsafe. }
      { exact Hnofork_s. }
      { exact Hfair. }
      { iModIntro. iIntros (u_t u_s) "$". }
      iModIntro.
      iExists e_t', σ_t', e_s', σ_s', J', tr_t, I, tr_s.
      iSplit; first done.
      iFrame "Hprog_next SI Hsim". }
    eapply sat_exists in Hout as [e_t' Hout].
    eapply sat_exists in Hout as [σ_t' Hout].
    eapply sat_exists in Hout as [e_s' Hout].
    eapply sat_exists in Hout as [σ_s' Hout].
    eapply sat_exists in Hout as [J' Hout].
    eapply sat_exists in Hout as [tr_t Hout].
    eapply sat_exists in Hout as [I Hout].
    eapply sat_exists in Hout as [tr_s Hout].
    eapply sat_sep in Hout as [Hpure Hnext].
    destruct (sat_elim _ Hpure) as
      (Htarget & Htarget_nonempty & Hsrc & Hsrc_nonempty &
       Hfair_tail & Hsafe_tail).
    exists e_t', σ_t', e_s', σ_s', J', tr_t, I, tr_s.
    repeat split; try assumption.
    unfold open_msim_guarded.
    eapply sat_mono; last exact Hnext.
    iIntros "(Hprog & SI & Hsim)".
    iFrame "Hprog SI".
    rewrite /=. iFrame.
  Qed.

  (** Full fair-divergence preservation for reachable single-thread
      REVAL executions, without any stuttering rank assumption.
      Strong least-fixed-point induction yields one *positive* source
      segment; the outer coinduction repeats this forever.  The
      no-fork singleton scheduling lemma makes every source segment
      fair, and the final conversion gives the traditional [fair_div].
      Neither legacy closed simulation nor global pointer equality
      enters this proof. *)
  Lemma reachable_guarded_fair_divergence_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_s : expr) (σ_t σ_s : state) :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s [e_s] σ_s →
    fair_div p_t [e_t] σ_t →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s →
    fair_div p_s [e_s] σ_s.
  Proof.
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hsafe Hfair Hsim.
    apply fair_div_coind_traditional.
    revert J tr e_t σ_t e_s σ_s Hnofork_s Hprefix Hsafe Hfair Hsim.
    cofix IH.
    intros J tr e_t σ_t e_s σ_s Hnofork_s Hprefix Hsafe Hfair Hsim.
    destruct (reachable_guarded_eventual_source_progress_abi
      uid p_t p_s e_init σ_init J tr e_t e_s σ_t σ_s
      Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hsafe Hfair Hsim) as
      (e_t' & σ_t' & e_s' & σ_s' & J' & tr_t' & I & tr_s &
       Htarget & Hnonempty_target & Hsource & Hnonempty_source &
       Hfair_next & Hsafe_next & Hsim_next).
    econstructor.
    - exists tr_s; exact Hsource.
    - eapply singleton_nonempty_steps_cover; eauto.
    - eapply IH.
      + eapply reachable_nofork_steps; eauto.
      + eapply pool_steps_trans; eauto.
      + exact Hsafe_next.
      + exact Hfair_next.
      + exact Hsim_next.
  Qed.

  (** Main-entry fair divergence, with *no rank premise*.
      The initial guarded logical resources construct the OPEN main
      simulation directly, and the just-proved reachable fair
      divergence theorem eliminates source stuttering internally.
      This is the counterpart of the earlier rank-conditional result. *)
  Lemma reval_guarded_main_fair_divergence_abi
      uid p_t p_s (fn_s : func) σ_t σ_s :
    p_s !! "main" = Some fn_s →
    reachable_nofork p_t [language.of_call "main" #()] σ_t →
    reachable_nofork p_s [language.of_call "main" #()] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t
      (language.of_call "main" #()) →
    program_state heap_by_uid uid σ_t →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s [language.of_call "main" #()] σ_s →
    isat (prog_rel_guarded loc_free p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [language.of_call "main" #()] ∗
      progs_are p_t p_s ∗ ext_rel 0 #() #()) →
    fair_div p_t [language.of_call "main" #()] σ_t →
    fair_div p_s [language.of_call "main" #()] σ_s.
  Proof.
    intros Hmain Hnofork_t Hnofork_s Hreturns Hadd
      Hwf Hinit Hdomain Hsafe Hresources Hfair.
    eapply (reachable_guarded_fair_divergence_abi
      uid p_t p_s (language.of_call "main" #()) σ_t
      [] [] (language.of_call "main" #())
      (language.of_call "main" #()) σ_t σ_s);
      eauto using Pool_steps_refl.
    eapply reval_guarded_initial_open_msim; eauto.
  Qed.

  Print Assumptions reachable_guarded_fair_divergence_abi.
  Print Assumptions reval_guarded_main_fair_divergence_abi.

  (** Preserve the concrete runtime invariant after *every* singleton
      target step, not just an external call.  In particular the full
      target execution prefix is extended, source safety is retained,
      and a nonempty source schedule covers its sole active thread.
      The empty-schedule case is intentionally kept distinct: it is
      the one that requires least-fixed-point stuttering induction. *)
  Lemma reachable_guarded_singleton_fair_step_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t e_t' e_s : expr)
      (σ_t σ_s σ_t' : state) eo :
    reachable_nofork p_t [e_init] σ_init →
    reachable_nofork p_s [e_s] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    prim_step p_t e_t σ_t e_t' σ_t' [] eo →
    pool_safe p_s [e_s] σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s →
    ∃ e_s' σ_s' I tr_s,
      pool_steps p_t [e_init] σ_init (J ++ [0])
        [e_t'] σ_t' (tr ++ match eo with
          | Some ev => [ev]
          | None => []
          end) ∧
      pool_steps p_s [e_s] σ_s I [e_s'] σ_s' tr_s ∧
      TraceRel (match eo with
        | Some ev => [ev]
        | None => []
        end) tr_s ∧
      ((I = [] ∧ eo = None ∧ e_s' = e_s ∧ σ_s' = σ_s) \/
        (∅ ⊂ active_threads [e_s] ⊆ list_to_set I ∧
         ({[0]} : gset nat) ∖ list_to_set I = ∅ ∧
         ∀ D : gmap nat nat,
           isat (state_interp p_t σ_t' p_s σ_s' [e_s'] ∗
             must_step (open_sim_expr_all 0)
               [(e_t', e_s')]
               (({[0]} : gset nat) ∖ list_to_set I) D))) ∧
      pool_safe p_s [e_s'] σ_s' ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free [e_t'] σ_t' [e_s'] σ_s'.
  Proof.
    intros Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hprefix Hdomain Hprim Hsafe Hsim.
    assert (Hstep :
      pool_step p_t [e_t] σ_t 0 [e_t'] σ_t' eo).
    { apply (proj2 (pool_step_singleton
        p_t e_t σ_t 0 σ_t' [e_t'] eo)).
      exists e_t', []. split; first exact Hprim.
      split; done. }
    assert (Htarget_prefix :
      pool_steps p_t [e_init] σ_init (J ++ [0]) [e_t']
        σ_t' (tr ++ match eo with Some ev => [ev] | None => [] end)).
    { eapply pool_steps_trans; first exact Hprefix.
      apply (proj1 (pool_steps_single p_t
        [e_t] σ_t 0 [e_t'] σ_t' eo)); exact Hstep. }
    destruct (reachable_open_msim_guarded_step_abi
      uid p_t p_s e_init σ_init J tr e_t
      σ_t σ_s [e_s] 0 [e_t'] σ_t' eo
      Hnofork_t Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hstep Hsafe Hsim) as
      (T_s' & σ_s' & I & tr_s & Hsrc & Htrace & Hnext).
    pose proof (nofork_pool_steps_length p_s [e_s] σ_s I
      T_s' σ_s' tr_s Hnofork_s Hsrc) as Hlen.
    destruct T_s' as [|e_s' Ttail]; simpl in Hlen;
      first lia.
    destruct Ttail as [|e_s'' Ttail]; simpl in Hlen;
      last lia.
    exists e_s', σ_s', I, tr_s.
    split; first exact Htarget_prefix.
    split; first exact Hsrc.
    split; first exact Htrace.
    split.
    - destruct I as [|i I'].
      + left.
        pose proof (pool_steps_empty_schedule
          p_s [e_s] σ_s [e_s'] σ_s' tr_s Hsrc)
          as (Heq_pool & Heq_state & Heq_trace).
        assert (e_s' = e_s) as Heq_expr.
        { by injection Heq_pool. }
        apply trace_rel_eq in Htrace.
        rewrite Heq_trace in Htrace.
        destruct eo as [ev|]; simpl in Htrace;
          first discriminate.
        repeat split; eauto.
      + right. split.
        * eapply singleton_nonempty_steps_cover; eauto.
        * split.
          -- eapply singleton_nonempty_steps_clear_obligation; eauto.
          -- intros D.
             rewrite (singleton_nonempty_steps_clear_obligation
               p_s e_s σ_s (i :: I') [e_s'] σ_s' tr_s
               Hsrc ltac:(discriminate)).
             eapply (open_msim_guarded_singleton_empty_must_step
               (sat:=isat) p_t p_s loc_free e_t' σ_t'
               e_s' σ_s' D); exact Hnext.
    - split.
      + eapply pool_steps_safe; eauto.
      + exact Hnext.
  Qed.

  (** A single reusable reachability-to-ABI bridge, valid for *any*
      target suffix after a structurally well-formed, no-fork prefix.
      In particular the guard remains true through known calls and
      external returns, without requiring globally equal pointers. *)
  Lemma reval_reachable_call_guard
      uid p e_init σ_init (J : list uobj_id) (tr : trace)
      e_t σ_t :
    reachable_nofork p [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p [e_init] σ_init J [e_t] σ_t tr →
    reachable_call_guard p loc_free [e_t] σ_t.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix.
    intros T_cur σ_cur I_cur tr_cur i e_cur f K v
      Hcur Hlook Hcall Hnone.
    destruct T_cur as [|e Ttail]; first by destruct i.
    pose proof (no_fork_singleton_pool_tail
      p e_t e σ_t σ_cur I_cur Ttail tr_cur
      (reachable_nofork_steps _ _ _ _ _ _ _ Hnofork Hprefix) Hcur)
      as ->.
    destruct i as [|i]; [|by simpl in Hlook].
    simpl in Hlook. injection Hlook as ->.
    eapply (reachable_external_call_arg_from_pool_steps
      uid p e_init σ_init e_cur σ_cur
      empty_ectx K f v (J ++ I_cur) (tr ++ tr_cur)
      Hnofork Hreturns Hadd Hwf Hinit).
    - rewrite fill_empty.
      eapply pool_steps_trans; eauto.
    - exact Hcall.
    - exact Hnone.
  Qed.

  (** The reachable-call guard needed for arbitrarily many open
      simulation steps follows from the *initial* well-formed REVAL
      execution, rather than being assumed at each intermediate call.
      No-fork execution keeps the pool a singleton. *)
  Lemma reachable_open_msim_guarded_steps_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t : expr) (σ_t σ_s : state) (T_s : list expr)
      I T_t' σ_t' tr_t :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_steps p_t [e_t] σ_t I T_t' σ_t' tr_t →
    pool_safe p_s T_s σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t T_s σ_s →
    ∃ T_s' σ_s' J' tr_s,
      pool_steps p_s T_s σ_s J' T_s' σ_s' tr_s ∧
      TraceRel tr_t tr_s ∧
      open_msim_guarded (sat:=isat)
        p_t p_s loc_free T_t' σ_t' T_s' σ_s'.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hsteps Hsafe Hsim.
    pose proof (reval_reachable_call_guard
      uid p_t e_init σ_init J tr e_t σ_t
      Hnofork Hreturns Hadd Hwf Hinit Hprefix) as Hguard.
    eapply (open_msim_guarded_steps
      (sat:=isat) p_t p_s loc_free runtime_guarded_external_rel
      [e_t] σ_t T_s σ_s I T_t' σ_t' tr_t
      Hsim Hsafe Hsteps Hguard Hdomain Hreturns).
    eapply reachable_nofork_steps; [exact Hnofork | exact Hprefix].
  Qed.

  (** Target safety from the same initial REVAL boundary invariant.
      This closes the safety part of guarded finite-trace adequacy
      without assuming unrestricted [ext_rel] equality/reflexivity. *)
  Lemma reachable_open_msim_guarded_safety_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t : expr) (σ_t σ_s : state) (T_s : list expr) :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s T_s σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t T_s σ_s →
    pool_safe p_t [e_t] σ_t.
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hsafe Hsim.
    eapply (open_msim_guarded_safety
      (sat:=isat) p_t p_s loc_free runtime_guarded_external_rel
      [e_t] σ_t T_s σ_s Hsim Hsafe).
    - eapply reval_reachable_call_guard; eauto.
    - exact Hdomain.
    - exact Hreturns.
    - eapply reachable_nofork_steps; [exact Hnofork | exact Hprefix].
  Qed.

  (** Target-first convergence after an arbitrary finite REVAL execution.
      The source executes the matching observable trace and then may
      stutter silently to an observationally related result. Unlike the old adequacy
      stack, this theorem consumes only the original open simulation and
      reachable external-call guards, including through known calls. *)
  Lemma reachable_open_msim_guarded_return_abi
      uid p_t p_s e_init σ_init
      (J : list uobj_id) (tr : trace)
      (e_t : expr) (σ_t σ_s : state) (T_s : list expr)
      I (v_t : val) σ_t' tr_t :
    reachable_nofork p_t [e_init] σ_init →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t e_init →
    program_state heap_by_uid uid σ_init →
    pool_steps p_t [e_init] σ_init J [e_t] σ_t tr →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_steps p_t [e_t] σ_t I [of_val v_t] σ_t' tr_t →
    pool_safe p_s T_s σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t T_s σ_s →
    ∃ v_s T_s' σ_s' J' tr_s,
      pool_steps p_s T_s σ_s J' T_s' σ_s' tr_s ∧
      TraceRel tr_t tr_s ∧
      T_s' !! 0 = Some (of_val v_s) ∧
      obs_val v_t v_s ∧
      isat (state_interp p_t σ_t' p_s σ_s' T_s' ∗
        ext_rel 0 v_t v_s).
  Proof.
    intros Hnofork Hreturns Hadd Hwf Hinit Hprefix
      Hdomain Hsteps Hsafe Hsim.
    destruct (reachable_open_msim_guarded_steps_abi
      uid p_t p_s e_init σ_init J tr e_t σ_t σ_s T_s
      I [of_val v_t] σ_t' tr_t
      Hnofork Hreturns Hadd Hwf Hinit Hprefix Hdomain
      Hsteps Hsafe Hsim) as
      (T_s1 & σ_s1 & J1 & tr_s1 & Hsrc1 & Htr & Hsim1).
    assert (Hsafe1 : pool_safe p_s T_s1 σ_s1).
    { eapply pool_steps_safe; eauto. }
    destruct (open_msim_guarded_return (sat:=isat)
      p_t p_s loc_free [of_val v_t] σ_t' T_s1 σ_s1 0 v_t
      Hsim1 Hsafe1 eq_refl) as
      (v_s & T_s2 & σ_s2 & J2 & Hsrc2 & Hlook & Hret).
    assert (Hobs : obs_val v_t v_s).
    { eapply sat_elim, sat_mono, Hret.
      iIntros "(_ & Hrel)".
      iApply gen_val_rel_obs. iExact "Hrel". }
    exists v_s, T_s2, σ_s2, (J1 ++ J2), tr_s1.
    split.
    { replace tr_s1 with (tr_s1 ++ []) by apply app_nil_r.
      eapply pool_steps_trans; eauto. }
    repeat split; eauto.
  Qed.

  (** End-to-end finite execution and safety from the *real* initial
      guarded resources, rather than an assumed intermediate simulation.
      The initial call is related through [func_rel], each reachable
      external event uses [loc_free], and the target return is observed
      without [open_to_closed] or the legacy external equality axioms. *)
  Lemma reval_guarded_initial_return_and_safety
      uid p_t p_s (fn_s : func) σ_t σ_s
      I (v_t : val) σ_t' tr_t :
    p_s !! "main" = Some fn_s →
    reachable_nofork p_t [language.of_call "main" #()] σ_t →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t
      (language.of_call "main" #()) →
    program_state heap_by_uid uid σ_t →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s [language.of_call "main" #()] σ_s →
    isat (prog_rel_guarded loc_free p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [language.of_call "main" #()] ∗
      progs_are p_t p_s ∗ ext_rel 0 #() #()) →
    pool_steps p_t [language.of_call "main" #()] σ_t I
      [of_val v_t] σ_t' tr_t →
    pool_safe p_t [language.of_call "main" #()] σ_t ∧
    ∃ v_s T_s σ_s' J tr_s,
      pool_steps p_s [language.of_call "main" #()] σ_s J
        (of_val v_s :: T_s) σ_s' tr_s ∧
      TraceRel tr_t tr_s ∧
      obs_val v_t v_s.
  Proof.
    intros Hmain Hnofork Hreturns Hadd Hwf Hinit Hdomain
      Hsafe Hresources Hsteps.
    pose proof (reval_guarded_initial_open_msim
      p_t p_s fn_s σ_t σ_s Hmain Hresources) as Hsim.
    split.
    - eapply (reachable_open_msim_guarded_safety_abi
        uid p_t p_s (language.of_call "main" #()) σ_t
        [] [] (language.of_call "main" #()) σ_t σ_s
        [language.of_call "main" #()]);
        eauto using Pool_steps_refl.
    - destruct (reachable_open_msim_guarded_return_abi
        uid p_t p_s (language.of_call "main" #()) σ_t
        [] [] (language.of_call "main" #()) σ_t σ_s
        [language.of_call "main" #()]
        I v_t σ_t' tr_t
        Hnofork Hreturns Hadd Hwf Hinit
        (Pool_steps_refl _ _ _) Hdomain Hsteps Hsafe Hsim)
        as (v_s & T_s' & σ_s' & J & tr_s &
            Hsrc & Htr & Hlook & Hobs & _).
      destruct T_s' as [|e_s T_s]; first done.
      simpl in Hlook. injection Hlook as Heq. subst e_s.
      exists v_s, T_s, σ_s', J, tr_s.
      repeat split; auto.
  Qed.

  (** Specialize the ranked open-simulation divergence argument to the
      actual REVAL main entry and its reachable pointer-free ABI.  The
      remaining [Hrank] condition is explicit: every fair target chunk
      matched by zero source steps strictly decreases the stutter
      measure.  Everything else follows from existing REVAL invariants. *)
  Lemma reval_guarded_ranked_fair_divergence_abi
      uid p_t p_s (fn_s : func) σ_t σ_s
      (rank : list expr → state → list expr → state → nat)
      (Hrank : ∀ T_t σt T_s σs I T_t' σt' tr_t
                T_s' σs' tr_s,
        guarded_ranked_state (sat:=isat) p_t p_s loc_free
          T_t σt T_s σs →
        pool_steps p_t T_t σt I T_t' σt' tr_t →
        ∅ ⊂ active_threads T_t ⊆ list_to_set I →
        pool_steps p_s T_s σs [] T_s' σs' tr_s →
        guarded_ranked_state (sat:=isat) p_t p_s loc_free
          T_t' σt' T_s' σs' →
        rank T_t' σt' T_s' σs' < rank T_t σt T_s σs) :
    p_s !! "main" = Some fn_s →
    reachable_nofork p_t [language.of_call "main" #()] σ_t →
    reachable_nofork p_s [language.of_call "main" #()] σ_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t
      (language.of_call "main" #()) →
    program_state heap_by_uid uid σ_t →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    pool_safe p_s [language.of_call "main" #()] σ_s →
    isat (prog_rel_guarded loc_free p_t p_s ∗
      state_interp p_t σ_t p_s σ_s [language.of_call "main" #()] ∗
      progs_are p_t p_s ∗ ext_rel 0 #() #()) →
    fair_div p_t [language.of_call "main" #()] σ_t →
    fair_div p_s [language.of_call "main" #()] σ_s.
  Proof.
    intros Hmain Hnofork_t Hnofork_s Hreturns Hadd Hwf Hinit
      Hdomain Hsafe Hresources Hfair.
    pose proof (reval_guarded_initial_open_msim
      p_t p_s fn_s σ_t σ_s Hmain Hresources) as Hsim.
    pose proof (reval_reachable_call_guard
      uid p_t (language.of_call "main" #()) σ_t
      [] [] (language.of_call "main" #()) σ_t
      Hnofork_t Hreturns Hadd Hwf Hinit
      (Pool_steps_refl _ _ _)) as Hguard.
    eapply (open_msim_guarded_ranked_fair_divergence
      (sat:=isat) p_t p_s loc_free runtime_guarded_external_rel
      Hdomain Hreturns rank Hrank
      [language.of_call "main" #()] σ_t
      [language.of_call "main" #()] σ_s);
      eauto.
    repeat split; auto.
  Qed.

  (** Full behavioral refinement from the *same* initial guarded
      resources.  This packages rank-free fair-divergence preservation,
      target-first convergence and target safety in the actual
      [prog_ref] interface.  The state relation records the initial
      allocated heap interpretation; without it an arbitrary pair of
      states need not admit a heap bijection. *)
  Lemma reval_guarded_main_prog_ref
      uid p_t p_s (fn_s : func) :
    p_s !! "main" = Some fn_s →
    prog_no_alloc p_s →
    (∀ f arg ret, loc_free arg →
       after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
       In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t
      (language.of_call "main" #()) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    @prog_ref simp_lang
      (λ σ_t σ_s,
        program_state heap_by_uid uid σ_t ∧
        isat (prog_rel_guarded loc_free p_t p_s ∗
          state_interp p_t σ_t p_s σ_s
            [language.of_call "main" #()] ∗
          progs_are p_t p_s ∗ ext_rel 0 #() #()))
      "main" #() obs_val p_t p_s.
  Proof.
    intros Hmain Hno_alloc_s Hreturns Hadd
      Hwf Hdomain σ_t σ_s [Hstate Hresources] Hsafe.
    (* Fork freedom of both reachable executions, from syntax. *)
    assert (Hnofork_t : reachable_nofork p_t [language.of_call "main" #()] σ_t).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }
    assert (Hnofork_s : reachable_nofork p_s [language.of_call "main" #()] σ_s).
    { apply no_alloc_singleton_reachable_nofork; [exact Hno_alloc_s | done]. }
    pose proof (reval_guarded_initial_open_msim
      p_t p_s fn_s σ_t σ_s Hmain Hresources) as Hsim.
    assert (Hsafe_t :
      pool_safe p_t [language.of_call "main" #()] σ_t).
    { eapply (reachable_open_msim_guarded_safety_abi
        uid p_t p_s (language.of_call "main" #()) σ_t
        [] [] (language.of_call "main" #()) σ_t σ_s
        [language.of_call "main" #()]);
        eauto using Pool_steps_refl. }
    split.
    - intros Hfair.
      eapply (reval_guarded_main_fair_divergence_abi
        uid p_t p_s fn_s σ_t σ_s);
        eauto.
    - split.
      + intros v_t T_t σ_t' I tr_t Hsteps.
        pose proof (nofork_pool_steps_length
          p_t [language.of_call "main" #()] σ_t I
          (of_val v_t :: T_t) σ_t' tr_t
          Hnofork_t Hsteps) as Hlen.
        destruct T_t as [|e_t' T_t]; simpl in Hlen;
          last lia.
        destruct (reval_guarded_initial_return_and_safety
          uid p_t p_s fn_s σ_t σ_s I v_t σ_t' tr_t
          Hmain Hnofork_t Hreturns Hadd Hwf Hstate
          Hdomain Hsafe Hresources Hsteps) as
          (_ & v_s & T_s & σ_s' & J & tr_s &
           Hsrc & Htr & Hobs).
        exists v_s, T_s, σ_s', J, tr_s.
        repeat split; eauto.
      + exact Hsafe_t.
  Qed.

  End reachable_open_runtime.

  Lemma reachable_external_call_arg_from_pool_with_tail
      uid p e_init σ_init e_t σ_t T
      (K_thread K_call : ectx) fname argv
      (J : list uobj_id) (t : trace) :
    reachable_nofork p [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p [e_init] σ_init J (fill K_thread e_t :: T) σ_t t ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p !! fname = None ->
    loc_free argv.
  Proof.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hreach Hcall Hnone.
    pose proof (no_fork_singleton_pool_tail p e_init
                   (fill K_thread e_t) σ_init σ_t J T t
                   Hno_fork Hreach) as ->.
    eapply reachable_external_call_arg_from_pool_steps; eauto.
  Qed.

  (** Boundary-aware trace matching after an actual no-fork execution
      prefix.  Unlike [ext_rel_value_eq] / [ext_rel_refl], the equality and
      return relation are only claimed after the concrete reachable call
      has been shown to satisfy the pointer-free ABI. *)
  Lemma reachable_external_event_from_pool_steps
      uid p e_init σ_init e_t σ_t
      (K_thread K_call : ectx) fname argv v_s vret_t
      (J : list uobj_id) (t : trace) :
    reachable_nofork p [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p [e_init] σ_init J [fill K_thread e_t] σ_t t ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p !! fname = None ->
    after_external vret_t fname argv ->
    val_rel argv v_s -∗
    ∃ vret_s,
      ⌜after_external vret_s fname v_s⌝ ∗
      ⌜ExtEvent fname argv vret_t = ExtEvent fname v_s vret_s⌝ ∗
      val_rel vret_t vret_s.
  Proof.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hsteps Hcall Hnone Hafter.
    pose proof (reachable_external_call_arg_from_pool_steps
      uid p e_init σ_init e_t σ_t K_thread K_call fname argv J t
      Hno_fork Hreturns Hadd Hwf Hstate Hsteps Hcall Hnone) as Harg.
    iIntros "Hval".
    iDestruct (loc_free_val_rel_eq argv v_s Harg with "Hval") as %Heq.
    subst v_s.
    iExists vret_t.
    iSplit; first done.
    iSplit; first done.
    iApply loc_free_val_rel_refl.
    eapply Hreturns; eauto.
  Qed.

  (** Connect the *actual target execution prefix* to the stand-alone
      admit-free guarded simulation boundary.  This lemma yields a genuine
      matching source prim_step and updates the source state interpretation;
      it does not use the old [simulirisGS] external-value obligations. *)
  Lemma reachable_external_core_step_from_pool
      uid p_t p_s e_init σ_init e_t σ_t T
      (K_thread K_call K_s : ectx) fname argv v_s vret_t
      (J : list uobj_id) (t : trace)
      (σ_s : state) (T_s : list expr) (π : thread_id) :
    reachable_nofork p_t [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p_t e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p_t [e_init] σ_init J (fill K_thread e_t :: T) σ_t t ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p_t !! fname = None ->
    p_s !! fname = None ->
    after_external vret_t fname argv ->
    T_s !! π = Some (fill K_s (language.of_call fname v_s)) ->
    val_rel argv v_s -∗
    core_state_interp p_t σ_t p_s σ_s T_s -∗
    ∃ vret_s,
      ⌜after_external vret_s fname v_s⌝ ∗
      ⌜argv = v_s ∧ vret_t = vret_s⌝ ∗
      ⌜prim_step p_s (fill K_s (language.of_call fname v_s)) σ_s
         (fill K_s (language.of_val vret_s)) σ_s []
         (Some (ExtEvent fname v_s vret_s))⌝ ∗
      core_ext_rel π vret_t vret_s ∗
      core_state_interp p_t σ_t p_s σ_s
        (<[π := fill K_s (language.of_val vret_s)]> T_s).
  Proof using All.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hsteps Hcall
           Hnone_t Hnone_s Hafter Hlook.
    pose proof (reachable_external_call_arg_from_pool_with_tail
       uid p_t e_init σ_init e_t σ_t T K_thread K_call fname argv J t
       Hno_fork Hreturns Hadd Hwf Hstate Hsteps Hcall Hnone_t) as Hfree.
    assert (Hreturns_f :
      ∀ arg ret, loc_free arg →
        after_external ret fname arg → loc_free ret).
    { intros arg ret Harg Hret. eapply Hreturns; eauto. }
    iIntros "Harg Hcore".
    iApply (guarded_external_step loc_free reval_guarded_simuliris
              p_t p_s σ_t σ_s T_s π fname K_s argv v_s vret_t
              Hnone_s Hreturns_f Hafter Hlook
              with "[%] Harg Hcore").
    done.
  Qed.

  (** Append one *observable* external step to an actual target execution
      prefix and construct the corresponding source pool execution.  The
      two one-step traces satisfy [TraceRel], while the source's core
      state interpretation and external value relation are preserved.
      This is a no-fork REVAL execution rule, not a global axiom on all
      heap-bijection values. *)
  Lemma reachable_external_core_pool_steps
      uid p_t p_s e_init σ_init e_t σ_t T
      (K_thread K_call K_s : ectx) fname argv v_s vret_t
      (J : list uobj_id) (t : trace)
      (σ_s : state) (T_s : list expr) :
    reachable_nofork p_t [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p_t e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p_t [e_init] σ_init J (fill K_thread e_t :: T) σ_t t ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p_t !! fname = None ->
    p_s !! fname = None ->
    after_external vret_t fname argv ->
    T_s !! 0 = Some (fill K_s (language.of_call fname v_s)) ->
    val_rel argv v_s -∗
    core_state_interp p_t σ_t p_s σ_s T_s -∗
    ∃ vret_s,
      ⌜pool_steps p_t [e_init] σ_init (J ++ [0])
        (<[0 := fill (comp_ectx K_thread K_call)
                     (language.of_val vret_t)]> (fill K_thread e_t :: T))
        σ_t (t ++ [ExtEvent fname argv vret_t])⌝ ∗
      ⌜pool_steps p_s T_s σ_s [0]
        (<[0 := fill K_s (language.of_val vret_s)]> T_s)
        σ_s [ExtEvent fname v_s vret_s]⌝ ∗
      ⌜TraceRel [ExtEvent fname argv vret_t]
                [ExtEvent fname v_s vret_s]⌝ ∗
      core_ext_rel 0 vret_t vret_s ∗
      core_state_interp p_t σ_t p_s σ_s
        (<[0 := fill K_s (language.of_val vret_s)]> T_s).
  Proof using All.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hprefix Hcall
           Hnone_t Hnone_s Hafter Hlook_s.
    pose proof (reachable_external_call_arg_from_pool_with_tail
       uid p_t e_init σ_init e_t σ_t T K_thread K_call fname argv J t
       Hno_fork Hreturns Hadd Hwf Hstate Hprefix Hcall Hnone_t) as Hfree.
    assert (Hreturns_f :
      ∀ arg ret, loc_free arg →
        after_external ret fname arg → loc_free ret).
    { intros arg ret Harg Hret. eapply Hreturns; eauto. }
    assert (Hlook_t :
      (fill K_thread e_t :: T) !! 0 =
        Some (fill (comp_ectx K_thread K_call)
                   (language.of_call fname argv))).
    { simpl. rewrite Hcall fill_comp. reflexivity. }
    iIntros "Harg Hcore".
    iDestruct (guarded_external_pool_steps loc_free
        reval_guarded_simuliris p_t p_s σ_t σ_s
        (fill K_thread e_t :: T) T_s 0 fname
        (comp_ectx K_thread K_call) K_s argv v_s vret_t
        Hnone_t Hnone_s Hreturns_f Hafter Hlook_t Hlook_s
        with "[%] Harg Hcore") as
      (ret_s) "(%Hstep_t & %Hstep_s & %Hevent & %Htrace & Hval & Hcore)".
    { done. }
    iExists ret_s.
    iSplit.
    { iPureIntro. eapply pool_steps_trans; [exact Hprefix | exact Hstep_t]. }
    iSplit; first done.
    iSplit; first done.
    iFrame.
  Qed.

  (** The compositional form of the guarded external rule: if the two
      execution prefixes already have related observable traces, the
      extended executions preserve [TraceRel] over the *entire* traces.
      This is the one-event induction step required by a future
      admit-free execution-level adequacy theorem. *)
  Lemma reachable_external_core_pool_steps_trace
      uid p_t p_s e_init σ_init e_t σ_t T
      (K_thread K_call K_s : ectx) fname argv v_s vret_t
      (J : list uobj_id) (t : trace)
      (e_s_init : expr) (σ_s_init σ_s : state)
      (J_s : list nat) (t_s : trace) (T_s : list expr) :
    reachable_nofork p_t [e_init] σ_init ->
    (forall f arg ret,
       loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p_t e_init ->
    program_state heap_by_uid uid σ_init ->
    pool_steps p_t [e_init] σ_init J (fill K_thread e_t :: T) σ_t t ->
    pool_steps p_s [e_s_init] σ_s_init J_s T_s σ_s t_s ->
    TraceRel t t_s ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p_t !! fname = None ->
    p_s !! fname = None ->
    after_external vret_t fname argv ->
    T_s !! 0 = Some (fill K_s (language.of_call fname v_s)) ->
    val_rel argv v_s -∗
    core_state_interp p_t σ_t p_s σ_s T_s -∗
    ∃ vret_s,
      ⌜pool_steps p_t [e_init] σ_init (J ++ [0])
        (<[0 := fill (comp_ectx K_thread K_call)
                     (language.of_val vret_t)]> (fill K_thread e_t :: T))
        σ_t (t ++ [ExtEvent fname argv vret_t])⌝ ∗
      ⌜pool_steps p_s [e_s_init] σ_s_init (J_s ++ [0])
        (<[0 := fill K_s (language.of_val vret_s)]> T_s)
        σ_s (t_s ++ [ExtEvent fname v_s vret_s])⌝ ∗
      ⌜TraceRel (t ++ [ExtEvent fname argv vret_t])
                (t_s ++ [ExtEvent fname v_s vret_s])⌝ ∗
      core_ext_rel 0 vret_t vret_s ∗
      core_state_interp p_t σ_t p_s σ_s
        (<[0 := fill K_s (language.of_val vret_s)]> T_s).
  Proof using All.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hprefix_t Hprefix_s
           Htrace Hcall Hnone_t Hnone_s Hafter Hlook_s.
    iIntros "Harg Hcore".
    iDestruct (reachable_external_core_pool_steps
        uid p_t p_s e_init σ_init e_t σ_t T
        K_thread K_call K_s fname argv v_s vret_t J t σ_s T_s
        Hno_fork Hreturns Hadd Hwf Hstate Hprefix_t Hcall
        Hnone_t Hnone_s Hafter Hlook_s
        with "Harg Hcore") as
      (ret_s) "(%Hext_t & %Hext_s & %Hstep_trace & Hval & Hcore)".
    iExists ret_s.
    iSplit; first done.
    iSplit.
    { iPureIntro. eapply pool_steps_trans; eauto. }
    iSplit.
    { iPureIntro. eapply Forall2_app; eauto. }
    iFrame.
  Qed.

  (** The guarded history *itself* now supplies the reachable-call ABI
      condition in REVAL, so clients do not need to carry a separate
      target prefix proof.  This composes dynamic pointer-freedom with
      generic [guarded_history_external] in one invariant-preserving step.
      Both the core and its boundary dictionary are explicitly fixed. *)
  Lemma reval_guarded_history_external
      uid p_t p_s e_init e_s_init σ_init σ_s_init
      e_t σ_t T (K_thread K_call K_s : ectx)
      (σ_s : state) (T_s : list expr)
      fname argv v_s vret_t :
    reachable_nofork p_t [e_init] σ_init ->
    (forall f arg ret,
      loc_free arg -> after_external ret f arg -> loc_free ret) ->
    (forall l k, In l (heap_by_uid uid) -> In (l +ₗ k) (heap_by_uid uid)) ->
    program_well_formed heap_by_uid uid p_t e_init ->
    program_state heap_by_uid uid σ_init ->
    e_t = fill K_call (Call (Val (LitV (LitFn fname))) (Val argv)) ->
    p_t !! fname = None ->
    p_s !! fname = None ->
    after_external vret_t fname argv ->
    T_s !! 0 = Some (fill K_s (language.of_call fname v_s)) ->
    val_rel argv v_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (fill K_thread e_t :: T) σ_t T_s σ_s -∗
    ∃ vret_s, core_ext_rel 0 vret_t vret_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill (comp_ectx K_thread K_call)
                     (language.of_val vret_t)]> (fill K_thread e_t :: T))
        σ_t
        (<[0 := fill K_s (language.of_val vret_s)]> T_s) σ_s.
  Proof using All.
    intros Hno_fork Hreturns Hadd Hwf Hstate Hcall
           Hnone_t Hnone_s Hafter Hlook_s.
    iIntros "Hval Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    pose proof (reachable_external_call_arg_from_pool_with_tail
       uid p_t e_init σ_init e_t σ_t T K_thread K_call fname argv It tr_t
       Hno_fork Hreturns Hadd Hwf Hstate Hprefix_t Hcall Hnone_t) as Hfree.
    assert (Hreturns_f :
      ∀ arg ret, loc_free arg →
        after_external ret fname arg → loc_free ret).
    { intros arg ret Harg Hret. eapply Hreturns; eauto. }
    assert (Hlook_t :
      (fill K_thread e_t :: T) !! 0 =
        Some (fill (comp_ectx K_thread K_call)
                   (language.of_call fname argv))).
    { simpl. rewrite Hcall fill_comp. reflexivity. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (fill K_thread e_t :: T) σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iApply (guarded_history_external loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (fill K_thread e_t :: T) σ_t T_s σ_s
        0 fname (comp_ectx K_thread K_call) K_s argv v_s vret_t
        Hnone_t Hnone_s Hreturns_f Hafter Hlook_t Hlook_s
        with "[%] Hval Hhist").
    done.
  Qed.

  (** A concrete state-changing stuttering rule, not an abstract SI
      frame assumption: this uses the proven source heap write in
      [core_source_store_sc_update] and the generic guarded-history
      resource-preserving internal transition.  The old points-to
      ownership is returned with the new stored value. *)
  Lemma reval_guarded_history_source_store_sc
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t : list expr) (σ_t σ_s : state)
      (T_s : list expr) (K_s : ectx)
      (l : loc) (old new : val) :
    T_s !! 0 = Some (fill K_s (Store ScOrd #l (Val new))) →
    heap σ_s !! l = Some (RSt 0, old) →
    l ↦s old -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    l ↦s new ∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t
      (<[0 := fill K_s #()]> T_s)
      (state_upd_heap <[l := (RSt 0, new)]> σ_s).
  Proof using All.
    intros Hlook Hheap.
    assert (Hprim :
      prim_step p_s (fill K_s (Store ScOrd #l (Val new))) σ_s
        (fill K_s #())
        (state_upd_heap <[l := (RSt 0, new)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iIntros "Hl Hhist".
    iApply (guarded_history_source_internal_step_frame
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_s (Store ScOrd #l (Val new))) (fill K_s #())
        (state_upd_heap <[l := (RSt 0, new)]> σ_s)
        (l ↦s old) (l ↦s new)
        Hlook Hprim
        with "[ ] Hl Hhist").
    iIntros "Hl Hcore".
    iApply (core_source_store_sc_update with "Hl Hcore"); done.
  Qed.

  (** A concrete *matched* SC store on relocated source and target
      addresses.  Both heaps change; [core_paired_store_sc_update]
      proves the accompanying ownership and heap-bijection update.
      The operational premises are the actual source/target store
      lookups, not a fabricated globally reflexive external relation. *)
  Lemma reval_guarded_history_matched_store_sc_with_target_lookup
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (old_t old_s new_t new_s : val) :
    T_t !! 0 = Some (fill K_t (Store ScOrd #l_t (Val new_t))) →
    T_s !! 0 = Some (fill K_s (Store ScOrd #l_s (Val new_s))) →
    heap σ_t !! l_t = Some (RSt 0, old_t) →
    heap σ_s !! l_s = Some (RSt 0, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (<[0 := fill K_t #()]> T_t)
      (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t)
      (<[0 := fill K_s #()]> T_s)
      (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_t Hheap_s.
    assert (Hprim_t :
      prim_step p_t (fill K_t (Store ScOrd #l_t (Val new_t))) σ_t
        (fill K_t #())
        (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Store ScOrd #l_s (Val new_s))) σ_s
        (fill K_s #())
        (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iIntros "#Hbij Hval Hhist".
    iApply (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Store ScOrd #l_t (Val new_t))) (fill K_t #())
        (fill K_s (Store ScOrd #l_s (Val new_s))) (fill K_s #())
        (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t)
        (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s)
        Hlook_t Hlook_s Hprim_t Hprim_s
        with "[Hval] Hhist").
    iIntros "Hcore".
    iApply (core_paired_store_sc_update with "Hbij Hval Hcore"); done.
  Qed.

  (** Strengthened SC store rule.  A source-side writable cell and the
      persistent heap bijection suffice: the target-side writable cell
      and its previous value are recovered from the guarded history.
      There is no independent target-heap lookup premise. *)
  Lemma reval_guarded_history_matched_store_sc
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (old_s new_t new_s : val) :
    T_t !! 0 = Some (fill K_t (Store ScOrd #l_t (Val new_t))) →
    T_s !! 0 = Some (fill K_s (Store ScOrd #l_s (Val new_s))) →
    heap σ_s !! l_s = Some (RSt 0, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (<[0 := fill K_t #()]> T_t)
      (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t)
      (<[0 := fill K_s #()]> T_s)
      (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij Hnew Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_sc_lookup with "Hbij Hcore") as
      (old_t) "(%Hheap_t & #Hold & Hcore)"; [exact Hheap_s |].
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iApply (reval_guarded_history_matched_store_sc_with_target_lookup
        p_t p_s e_init e_s_init σ_init σ_s_init
        T_t T_s σ_t σ_s K_t K_s l_t l_s old_t old_s new_t new_s
        Hlook_t Hlook_s Hheap_t Hheap_s
        with "Hbij Hnew Hhist").
  Qed.

  (** The target result of a paired SC load is discovered from the
      source heap and the heap bijection, not assumed as a separate
      premise.  Both concrete threads advance and their return values
      satisfy [val_rel]; a load changes neither heap nor trace. *)
  Lemma reval_guarded_history_matched_load_sc
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (v_s : val) (n : nat) :
    T_t !! 0 = Some (fill K_t (Load ScOrd #l_t)) →
    T_s !! 0 = Some (fill K_s (Load ScOrd #l_s)) →
    heap σ_s !! l_s = Some (RSt n, v_s) →
    l_t ↔h l_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ v_t, val_rel v_t v_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill K_t (Val v_t)]> T_t) σ_t
        (<[0 := fill K_s (Val v_s)]> T_s) σ_s.
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_load_sc_read with "Hbij Hcore") as
      (v_t) "(%Hheap_t & #Hval & Hcore)";
      [exact Hlook_s | exact Hheap_s |].
    assert (Hprim_t :
      prim_step p_t (fill K_t (Load ScOrd #l_t)) σ_t
        (fill K_t (Val v_t)) σ_t [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Load ScOrd #l_s)) σ_s
        (fill K_s (Val v_s)) σ_s [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      rewrite /core_state_interp /=.
      iExact "Hcore". }
    iMod (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Load ScOrd #l_t)) (fill K_t (Val v_t))
        (fill K_s (Load ScOrd #l_s)) (fill K_s (Val v_s))
        σ_t σ_s Hlook_t Hlook_s Hprim_t Hprim_s
        with "[] Hhist") as "Hhist".
    { iIntros "Hcore". iModIntro.
      rewrite /core_state_interp /=. iExact "Hcore". }
    iModIntro.
    iExists v_t. iFrame "Hval Hhist".
  Qed.

  (** The first half of a nonatomic read does not return a value: it
      increments the reader count on *both* corresponding cells and
      changes the expression to [Load Na2Ord].  Target enabledness and
      the related stored value come from the source heap and the
      existing bijection, without an independent target lookup. *)
  Lemma reval_guarded_history_matched_load_na1
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (v_s : val) (n : nat) :
    T_t !! 0 = Some (fill K_t (Load Na1Ord #l_t)) →
    T_s !! 0 = Some (fill K_s (Load Na1Ord #l_s)) →
    heap σ_s !! l_s = Some (RSt n, v_s) →
    l_t ↔h l_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ v_t, val_rel v_t v_s ∗
      guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (<[0 := fill K_t (Load Na2Ord #l_t)]> T_t)
      (state_upd_heap <[l_t := (RSt (S n), v_t)]> σ_t)
      (<[0 := fill K_s (Load Na2Ord #l_s)]> T_s)
      (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_sc_lookup with "Hbij Hcore") as
      (v_t) "(%Hheap_t & #Hval & Hcore)"; [exact Hheap_s |].
    assert (Hprim_t :
      prim_step p_t (fill K_t (Load Na1Ord #l_t)) σ_t
        (fill K_t (Load Na2Ord #l_t))
        (state_upd_heap <[l_t := (RSt (S n), v_t)]> σ_t) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Load Na1Ord #l_s)) σ_s
        (fill K_s (Load Na2Ord #l_s))
        (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iMod (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Load Na1Ord #l_t))
        (fill K_t (Load Na2Ord #l_t))
        (fill K_s (Load Na1Ord #l_s))
        (fill K_s (Load Na2Ord #l_s))
        (state_upd_heap <[l_t := (RSt (S n), v_t)]> σ_t)
        (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s)
        Hlook_t Hlook_s Hprim_t Hprim_s
        with "[Hval] Hhist") as "Hhist".
    { iIntros "Hcore".
      iApply (core_paired_cell_update with "Hbij Hval Hcore");
        exact Hheap_s. }
    iModIntro. iExists v_t. iFrame "Hval Hhist".
  Qed.

  (** A nonatomic store first acquires the exclusive write lock.
      The existing source cell determines the related old target value;
      the new values are not committed before the second stage. *)
  Lemma reval_guarded_history_matched_store_na1
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (old_s new_t new_s : val) :
    T_t !! 0 = Some (fill K_t (Store Na1Ord #l_t (Val new_t))) →
    T_s !! 0 = Some (fill K_s (Store Na1Ord #l_s (Val new_s))) →
    heap σ_s !! l_s = Some (RSt 0, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ old_t, val_rel old_t old_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill K_t (Store Na2Ord #l_t (Val new_t))]> T_t)
        (state_upd_heap <[l_t := (WSt, old_t)]> σ_t)
        (<[0 := fill K_s (Store Na2Ord #l_s (Val new_s))]> T_s)
        (state_upd_heap <[l_s := (WSt, old_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij #Hnew Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_sc_lookup with "Hbij Hcore") as
      (old_t) "(%Hheap_t & #Hold & Hcore)"; [exact Hheap_s |].
    assert (Hprim_t :
      prim_step p_t (fill K_t (Store Na1Ord #l_t (Val new_t))) σ_t
        (fill K_t (Store Na2Ord #l_t (Val new_t)))
        (state_upd_heap <[l_t := (WSt, old_t)]> σ_t) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Store Na1Ord #l_s (Val new_s))) σ_s
        (fill K_s (Store Na2Ord #l_s (Val new_s)))
        (state_upd_heap <[l_s := (WSt, old_s)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iMod (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Store Na1Ord #l_t (Val new_t)))
        (fill K_t (Store Na2Ord #l_t (Val new_t)))
        (fill K_s (Store Na1Ord #l_s (Val new_s)))
        (fill K_s (Store Na2Ord #l_s (Val new_s)))
        (state_upd_heap <[l_t := (WSt, old_t)]> σ_t)
        (state_upd_heap <[l_s := (WSt, old_s)]> σ_s)
        Hlook_t Hlook_s Hprim_t Hprim_s
        with "[Hold] Hhist") as "Hhist".
    { iIntros "Hcore".
      iApply (core_paired_cell_update with "Hbij Hold Hcore");
        exact Hheap_s. }
    iModIntro. iExists old_t. iFrame "Hold Hhist".
  Qed.

  (** A nonatomic store finishes by writing related new values and
      releasing the exclusive write state [WSt] back to [RSt 0].
      [core_paired_cell_lookup] provides the old target [WSt] cell. *)
  Lemma reval_guarded_history_matched_store_na2
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (old_s new_t new_s : val) :
    T_t !! 0 = Some (fill K_t (Store Na2Ord #l_t (Val new_t))) →
    T_s !! 0 = Some (fill K_s (Store Na2Ord #l_s (Val new_s))) →
    heap σ_s !! l_s = Some (WSt, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      (<[0 := fill K_t #()]> T_t)
      (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t)
      (<[0 := fill K_s #()]> T_s)
      (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij #Hnew Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_cell_lookup with "Hbij Hcore") as
      (old_t) "(%Hheap_t & #Hold & Hcore)"; [exact Hheap_s |].
    assert (Hprim_t :
      prim_step p_t (fill K_t (Store Na2Ord #l_t (Val new_t))) σ_t
        (fill K_t #())
        (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Store Na2Ord #l_s (Val new_s))) σ_s
        (fill K_s #())
        (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iApply (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Store Na2Ord #l_t (Val new_t)))
        (fill K_t #())
        (fill K_s (Store Na2Ord #l_s (Val new_s)))
        (fill K_s #())
        (state_upd_heap <[l_t := (RSt 0, new_t)]> σ_t)
        (state_upd_heap <[l_s := (RSt 0, new_s)]> σ_s)
        Hlook_t Hlook_s Hprim_t Hprim_s
        with "[Hnew] Hhist").
    iIntros "Hcore".
    iApply (core_paired_cell_update with "Hbij Hnew Hcore");
      exact Hheap_s.
  Qed.

  (** The complete two-step nonatomic store: both sides acquire their
      write lock and then commit the related new value and release it.
      The intermediate thread states and heaps are derived from the
      first step, not externally supplied premises. *)
  Lemma reval_guarded_history_matched_store_na
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (old_s new_t new_s : val) :
    T_t !! 0 = Some (fill K_t (Store Na1Ord #l_t (Val new_t))) →
    T_s !! 0 = Some (fill K_s (Store Na1Ord #l_s (Val new_s))) →
    heap σ_s !! l_s = Some (RSt 0, old_s) →
    l_t ↔h l_s -∗
    val_rel new_t new_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ old_t, val_rel old_t old_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill K_t #()]>
          (<[0 := fill K_t (Store Na2Ord #l_t (Val new_t))]> T_t))
        (state_upd_heap <[l_t := (RSt 0, new_t)]>
          (state_upd_heap <[l_t := (WSt, old_t)]> σ_t))
        (<[0 := fill K_s #()]>
          (<[0 := fill K_s (Store Na2Ord #l_s (Val new_s))]> T_s))
        (state_upd_heap <[l_s := (RSt 0, new_s)]>
          (state_upd_heap <[l_s := (WSt, old_s)]> σ_s)).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij #Hnew Hhist".
    iMod (reval_guarded_history_matched_store_na1
        p_t p_s e_init e_s_init σ_init σ_s_init
        T_t T_s σ_t σ_s K_t K_s l_t l_s old_s new_t new_s
        Hlook_t Hlook_s Hheap_s with "Hbij Hnew Hhist")
      as (old_t) "[#Hold Hhist]".
    assert (Hnext_t :
      (<[0 := fill K_t (Store Na2Ord #l_t (Val new_t))]> T_t) !! 0 =
        Some (fill K_t (Store Na2Ord #l_t (Val new_t)))).
    { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook_t. }
    assert (Hnext_s :
      (<[0 := fill K_s (Store Na2Ord #l_s (Val new_s))]> T_s) !! 0 =
        Some (fill K_s (Store Na2Ord #l_s (Val new_s)))).
    { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook_s. }
    assert (Hheap_next :
      heap (state_upd_heap <[l_s := (WSt, old_s)]> σ_s) !! l_s =
        Some (WSt, old_s)).
    { change ((<[l_s := (WSt, old_s)]> (heap σ_s)) !! l_s =
              Some (WSt, old_s)).
      rewrite lookup_insert.
      destruct (decide (l_s = l_s)) as [_ | Hneq];
        [reflexivity | exfalso; apply Hneq; reflexivity]. }
    iMod (reval_guarded_history_matched_store_na2
        p_t p_s e_init e_s_init σ_init σ_s_init
        (<[0 := fill K_t (Store Na2Ord #l_t (Val new_t))]> T_t)
        (<[0 := fill K_s (Store Na2Ord #l_s (Val new_s))]> T_s)
        (state_upd_heap <[l_t := (WSt, old_t)]> σ_t)
        (state_upd_heap <[l_s := (WSt, old_s)]> σ_s)
        K_t K_s l_t l_s old_s new_t new_s
        Hnext_t Hnext_s Hheap_next with "Hbij Hnew Hhist")
      as "Hhist".
    iModIntro. iExists old_t. iFrame "Hold Hhist".
  Qed.

  (** Completing a nonatomic load releases the reader count and
      returns related values on both sides.  The related target
      value is again obtained from the source-side memory observation,
      not postulated as a target lookup. *)
  Lemma reval_guarded_history_matched_load_na2
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (v_s : val) (n : nat) :
    T_t !! 0 = Some (fill K_t (Load Na2Ord #l_t)) →
    T_s !! 0 = Some (fill K_s (Load Na2Ord #l_s)) →
    heap σ_s !! l_s = Some (RSt (S n), v_s) →
    l_t ↔h l_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ v_t, val_rel v_t v_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill K_t (Val v_t)]> T_t)
        (state_upd_heap <[l_t := (RSt n, v_t)]> σ_t)
        (<[0 := fill K_s (Val v_s)]> T_s)
        (state_upd_heap <[l_s := (RSt n, v_s)]> σ_s).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij Hhist".
    iEval (rewrite /guarded_history) in "Hhist".
    iDestruct "Hhist" as (It Is tr_t tr_s)
      "(%Hprefix_t & %Hprefix_s & %Htrace & Hcore)".
    iDestruct (core_paired_sc_lookup with "Hbij Hcore") as
      (v_t) "(%Hheap_t & #Hval & Hcore)"; [exact Hheap_s |].
    assert (Hprim_t :
      prim_step p_t (fill K_t (Load Na2Ord #l_t)) σ_t
        (fill K_t (Val v_t))
        (state_upd_heap <[l_t := (RSt n, v_t)]> σ_t) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    assert (Hprim_s :
      prim_step p_s (fill K_s (Load Na2Ord #l_s)) σ_s
        (fill K_s (Val v_s))
        (state_upd_heap <[l_s := (RSt n, v_s)]> σ_s) [] None).
    { apply fill_prim_step. apply base_prim_step.
      econstructor; eauto. }
    iAssert (guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s) with "[Hcore]" as "Hhist".
    { rewrite /guarded_history.
      iExists It, Is, tr_t, tr_s.
      iSplit; first done.
      iSplit; first done.
      iSplit; first done.
      iExact "Hcore". }
    iMod (guarded_history_matched_internal_step
        loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        T_t σ_t T_s σ_s 0
        (fill K_t (Load Na2Ord #l_t))
        (fill K_t (Val v_t))
        (fill K_s (Load Na2Ord #l_s))
        (fill K_s (Val v_s))
        (state_upd_heap <[l_t := (RSt n, v_t)]> σ_t)
        (state_upd_heap <[l_s := (RSt n, v_s)]> σ_s)
        Hlook_t Hlook_s Hprim_t Hprim_s
        with "[Hval] Hhist") as "Hhist".
    { iIntros "Hcore".
      iApply (core_paired_cell_update with "Hbij Hval Hcore");
        exact Hheap_s. }
    iModIntro. iExists v_t. iFrame "Hval Hhist".
  Qed.


  (** Both nonatomic read phases composed into one matched pair of
      histories.  The two related target witnesses describe the
      acquired and released read-lock states, respectively. *)
  Lemma reval_guarded_history_matched_load_na
      p_t p_s e_init e_s_init σ_init σ_s_init
      (T_t T_s : list expr) (σ_t σ_s : state)
      (K_t K_s : ectx) (l_t l_s : loc)
      (v_s : val) (n : nat) :
    T_t !! 0 = Some (fill K_t (Load Na1Ord #l_t)) →
    T_s !! 0 = Some (fill K_s (Load Na1Ord #l_s)) →
    heap σ_s !! l_s = Some (RSt n, v_s) →
    l_t ↔h l_s -∗
    guarded_history loc_free reval_guarded_simuliris
      p_t p_s [e_init] [e_s_init] σ_init σ_s_init
      T_t σ_t T_s σ_s ==∗
    ∃ v_t0 v_t1, val_rel v_t0 v_s ∗ val_rel v_t1 v_s ∗
      guarded_history loc_free reval_guarded_simuliris
        p_t p_s [e_init] [e_s_init] σ_init σ_s_init
        (<[0 := fill K_t (Val v_t1)]>
          (<[0 := fill K_t (Load Na2Ord #l_t)]> T_t))
        (state_upd_heap <[l_t := (RSt n, v_t1)]>
          (state_upd_heap <[l_t := (RSt (S n), v_t0)]> σ_t))
        (<[0 := fill K_s (Val v_s)]>
          (<[0 := fill K_s (Load Na2Ord #l_s)]> T_s))
        (state_upd_heap <[l_s := (RSt n, v_s)]>
          (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s)).
  Proof using All.
    intros Hlook_t Hlook_s Hheap_s.
    iIntros "#Hbij Hhist".
    iMod (reval_guarded_history_matched_load_na1
        p_t p_s e_init e_s_init σ_init σ_s_init
        T_t T_s σ_t σ_s K_t K_s l_t l_s v_s n
        Hlook_t Hlook_s Hheap_s with "Hbij Hhist")
      as (v_t0) "[#Hval0 Hhist]".
    assert (Hnext_t :
      (<[0 := fill K_t (Load Na2Ord #l_t)]> T_t) !! 0 =
        Some (fill K_t (Load Na2Ord #l_t))).
    { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook_t. }
    assert (Hnext_s :
      (<[0 := fill K_s (Load Na2Ord #l_s)]> T_s) !! 0 =
        Some (fill K_s (Load Na2Ord #l_s))).
    { eapply list_lookup_insert_eq, lookup_lt_Some, Hlook_s. }
    assert (Hheap_next :
      heap (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s) !! l_s =
        Some (RSt (S n), v_s)).
    { change ((<[l_s := (RSt (S n), v_s)]> (heap σ_s)) !! l_s =
              Some (RSt (S n), v_s)).
      rewrite lookup_insert.
      destruct (decide (l_s = l_s)) as [_ | Hneq];
        [reflexivity | exfalso; apply Hneq; reflexivity]. }
    iMod (reval_guarded_history_matched_load_na2
        p_t p_s e_init e_s_init σ_init σ_s_init
        (<[0 := fill K_t (Load Na2Ord #l_t)]> T_t)
        (<[0 := fill K_s (Load Na2Ord #l_s)]> T_s)
        (state_upd_heap <[l_t := (RSt (S n), v_t0)]> σ_t)
        (state_upd_heap <[l_s := (RSt (S n), v_s)]> σ_s)
        K_t K_s l_t l_s v_s n
        Hnext_t Hnext_s Hheap_next with "Hbij Hhist")
      as (v_t1) "[#Hval1 Hhist]".
    iModIntro. iExists v_t0, v_t1.
    iFrame "Hval0 Hval1 Hhist".
  Qed.

  Lemma respecting_the_specs_prim_steps_halted
    (p : prog) (uid : uobj_id) (Q : val -> state -> Prop)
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
    Q v σ'.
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
      unfold hl_halted. rewrite to_of_val. reflexivity.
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

  (** Admit-free initialization of the guarded REVAL simulation.
      This is the same concrete heap/global initialization as the legacy
      adequacy path, but exports [prog_rel_guarded] and never constructs
      the unsound [legacyExternalEqGS] obligations. *)
  Lemma build_sat_input_for_conv_guarded
      (e_s e_t : expr) (x : string) (p : prog) :
    map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_t ∪ free_vars e_s ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    isat ((∀ σ_t' σ_s' : state,
      ⌜init_state σ_t' σ_s'⌝ -∗
      |==> ∃ (freshGS : simpleGS Σ),
        ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
        ⌜simG = @sheapGS_simulirisGS Σ
          (@simpleGS_heapGS Σ freshGS)
          (@simple_inv Σ freshGS)⌝ ∗
        ∃ (abi : guardedExternalRel
          (λ π v_t v_s, ext_rel π v_t v_s) loc_free),
        prog_rel_guarded loc_free
          (<["main":=(x,e_t)]> p) (<["main":=(x,e_s)]> p) ∗
        state_interp
          (<["main":=(x,e_t)]> p) σ_t'
          (<["main":=(x,e_s)]> p) σ_s'
          [language.of_call "main" #()] ∗
        progs_are
          (<["main":=(x,e_t)]> p) (<["main":=(x,e_s)]> p) ∗
        ext_rel 0 #() #() ∗
        (∀ v_t' v_s' : val,
          ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
        (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
          state_interp
            (<["main":=(x,e_t)]> p) σ_t''
            (<["main":=(x,e_s)]> p) σ_s'' T_s'' -∗
          ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
            ⌜n ∈ σ_s''.(globals)⌝ -∗
            ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
            ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
            ⌜obs_val v_t0 v_s0⌝))%I).
  Proof using All.
    intros Hpwf Hfree HLog_rel Hreturns.
    eapply isat_intro.
    iIntros "%σ_t' %σ_s' (%gs' & %Hgs'_wf & -> & ->)".
    iMod (sheap_init (<["main":=(x,e_t)]> p) gs'
      (<["main":=(x,e_s)]> p) gs') as (HsheapGS) "Hinit".
    iMod (heapbij_init (λ _ _ q, q = Some 1%Qp))
      as (HbijGS) "Hbij".
    set (HsimpleGS := SimpleGS Σ HsheapGS HbijGS).
    set (HsimG := @sheapGS_simulirisGS Σ HsheapGS
      (@simple_inv Σ HsimpleGS)).
    assert (Habi : guardedExternalRel
      (λ π v_t v_s, @ext_rel (iPropI Σ) simp_lang HsimG π v_t v_s)
      loc_free).
    { constructor.
      - iIntros (π v_t v_s) "%Harg_free Hval".
        iApply (loc_free_gen_val_rel_eq
          (@loc_rel Σ HbijGS) v_t v_s Harg_free with "Hval").
      - iIntros (π v) "%Harg_free".
        iApply (loc_free_gen_val_rel_refl (@loc_rel Σ HbijGS)).
        exact Harg_free. }
    iSpecialize ("Hinit" $! (@simple_inv Σ HsimpleGS)).
    iDestruct "Hinit" as
      "(Hstate & Hp_t & Hmt_t & Hp_s & Hmt_s & Hgs_s & Hgs_t & Hprogs_are)".
    iPoseProof (big_sepM_intro (λ _ v, val_rel v v)%I gs'
      with "[]") as "#Hvs".
    { iIntros "!>" (k v Hkv). iApply val_wf_sound.
      by eapply Hgs'_wf. }
    iMod (heapbij_insert_globals with "Hbij [Hmt_t Hmt_s] Hvs")
      as (L') "[Hbij #Hls]".
    { done. }
    { rewrite !big_sepM_sep. iFrame. }
    iPoseProof (prog_rel_guarded_refl_insert (simulirisGS0 := HsimG)
      loc_free p "main" (x,e_t) (x,e_s) with "[] [] []")
      as "Hprog".
    { iModIntro. iApply log_rel_func; first exact Hfree.
      iApply (HLog_rel HsimpleGS). }
    { iIntros "!# %f %fn %Hfn".
      destruct fn as [arg body].
      destruct (Hpwf _ _ Hfn) as [Hbody Hvars].
      iApply log_rel_func; first set_solver.
      iApply log_rel_refl. done. }
    { iIntros "!# %f %Hnone".
      rewrite /ext_func_rel_guarded.
      iIntros (v_t0 v_s0 π) "%Harg Hval".
      iDestruct (loc_free_gen_val_rel_eq
        (@loc_rel Σ HbijGS) v_t0 v_s0 Harg with "Hval")
        as %Heq.
      subst v_s0.
      iSplit; first done.
      iIntros (ret_t) "%Hafter".
      iExists ret_t. iSplit; first done.
      iSplit; first done.
      iApply (loc_free_gen_val_rel_refl (@loc_rel Σ HbijGS)).
      eapply Hreturns; eauto. }
    iModIntro.
    iExists HsimpleGS.
    iExists HsimG.
    iSplit; first done.
    iExists Habi.
    iFrame "Hprog Hprogs_are".
    iSplitL "Hstate Hbij Hgs_s Hgs_t".
    - iApply "Hstate". iExists L'. iFrame "Hbij".
      iExists (dom gs'), (dom gs'). iFrame "Hgs_s Hgs_t".
      iSplit; [iPureIntro; set_solver|].
      iExact "Hls".
    - iSplitR.
      + simpl. iPureIntro. reflexivity.
      + iSplitR.
        * iIntros (v_t' v_s') "Hext".
          iApply gen_val_rel_obs. iExact "Hext".
        * iModIntro.
          iIntros (σ_t'' σ_s'' T_s'') "HSI".
          iIntros (n ls v_t0 v_s0) "%Hn %Hs0 %Ht0".
          iApply (state_interp_globals_obs_val
            (<["main":=(x,e_t)]> p) (<["main":=(x,e_s)]> p)
            σ_t'' σ_s'' T_s'' n ls v_t0 v_s0
            Hn Hs0 Ht0 with "HSI").
  Qed.

  (** Fresh-ghost coherence for rank-free divergence: the initializer
      now exports both [freshGS] and [simG], together with their exact
      defining equality.  Importantly, [reachable_guarded_fair_divergence_abi]
      is parameterized by the ambient [simpleGS] of this Section, so
      it cannot be instantiated with [freshGS] until [End specs].
      [fresh_guarded_main_fair_divergence] below the Section boundary
      makes that instantiation without changing the ghost resources. *)

  (** Target-first finite adequacy from a freshly initialized guarded
      heap: unlike the former legacy target-first path, this
      never constructs a closed simulation or a legacy equality instance.
      The observer frame survives every open simulation step. *)
  Lemma slsls_conv_simulang_guarded_target_first
      uid (p_t p_s : prog) (fn_s : func)
      (Hsat : isat (∀ σ_t' σ_s' : state,
        ⌜init_state σ_t' σ_s'⌝ -∗
        |==> ∃ (freshGS : simpleGS Σ),
          ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
          ⌜simG = @sheapGS_simulirisGS Σ
            (@simpleGS_heapGS Σ freshGS)
            (@simple_inv Σ freshGS)⌝ ∗
          ∃ (abi : guardedExternalRel
            (λ π v_t v_s, ext_rel π v_t v_s) loc_free),
          prog_rel_guarded loc_free p_t p_s ∗
          state_interp p_t σ_t' p_s σ_s' [language.of_call "main" #()] ∗
          progs_are p_t p_s ∗ ext_rel 0 #() #() ∗
          (∀ v_t' v_s' : val,
            ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
          (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
            state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
            ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
              ⌜n ∈ σ_s''.(globals)⌝ -∗
              ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
              ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
              ⌜obs_val v_t0 v_s0⌝))%I) :
    p_s !! "main" = Some fn_s →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid p_t
      (language.of_call "main" #()) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    ∀ σ_t σ_s, init_state σ_t σ_s →
      program_state heap_by_uid uid σ_t →
      safe p_s (language.of_call "main" #()) σ_s →
      pool_safe p_t [language.of_call "main" #()] σ_t ∧
      ∀ I (v_t : val) σ_t' tr_t,
        pool_steps p_t [language.of_call "main" #()] σ_t I
          [of_val v_t] σ_t' tr_t →
        ∃ v_s T_s σ_s' J tr_s,
          pool_steps p_s [language.of_call "main" #()] σ_s J
            (of_val v_s :: T_s) σ_s' tr_s ∧
          TraceRel tr_t tr_s ∧
          obs_val v_t v_s ∧
          (∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
            n ∈ σ_s'.(globals) →
            σ_s'.(heap) !! (global_loc n) = Some (ls, v_s0) →
            σ_t'.(heap) !! (global_loc n) = Some (ls, v_t0) →
            obs_val v_t0 v_s0).
  Proof.
    intros Hmain Hreturns Hadd Hwf Hdomain
      σ_t σ_s Hinit Hstate Hsafe.
    assert (Hnofork : reachable_nofork p_t [language.of_call "main" #()] σ_t).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }
    eapply (sat_forall _ σ_t) in Hsat.
    eapply (sat_forall _ σ_s) in Hsat.
    eapply sat_wand in Hsat; [|by iPureIntro].
    eapply sat_bupd in Hsat.
    eapply sat_exists in Hsat as [freshGS Hsat].
    eapply sat_exists in Hsat as [simG Hsat].
    eapply sat_sep in Hsat as [Hcoherent Hsat].
    pose proof (sat_elim _ Hcoherent) as Hsame.
    eapply sat_exists in Hsat as [abi Hsat].
    set (F := ((∀ v_t' v_s' : val,
      ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
      (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
        state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
        ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
          ⌜n ∈ σ_s''.(globals)⌝ -∗
          ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
          ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
          ⌜obs_val v_t0 v_s0⌝))%I).
    assert (Hopen :
      open_msim_guarded (sat:=sat_frame (sat:=isat) F)
        p_t p_s loc_free
        [language.of_call "main" #()] σ_t
        [language.of_call "main" #()] σ_s).
    { rewrite /open_msim_guarded /sat_frame.
      eapply sat_mono, Hsat.
      iIntros "(#Hprog & SI & Hprogs & Hunit & $ & $)".
      iFrame "Hprog SI".
      simpl. iSplit; last done.
      iDestruct ("Hprog" $! "main") as "[Hsome _]".
      iDestruct ("Hsome" $! fn_s Hmain) as
        (fn_t) "[%Htarget Hfn]".
      iApply (sim_call_inline p_t p_s #() #() fn_t fn_s
        "main" (lift_post (ext_rel 0)) 0 Htarget Hmain
        with "Hprogs Hunit").
      iIntros (v_t' v_s') "Hval".
      iApply ("Hfn" $! v_t' v_s' 0 with "Hval"). }
    assert (Hguard : reachable_call_guard p_t loc_free
      [language.of_call "main" #()] σ_t).
    { eapply (reval_reachable_call_guard
        uid p_t (language.of_call "main" #()) σ_t
        [] [] (language.of_call "main" #()) σ_t);
        eauto using Pool_steps_refl. }
    assert (Htarget_safe : pool_safe p_t
      [language.of_call "main" #()] σ_t).
    { eapply (open_msim_guarded_safety
        (sat:=sat_frame (sat:=isat) F)
        p_t p_s loc_free abi
        [language.of_call "main" #()] σ_t
        [language.of_call "main" #()] σ_s
        Hopen Hsafe Hguard Hdomain Hreturns Hnofork). }
    split; first exact Htarget_safe.
    intros I v_t σ_t' tr_t Hsteps.
    destruct (open_msim_guarded_steps
      (sat:=sat_frame (sat:=isat) F)
      p_t p_s loc_free abi
      [language.of_call "main" #()] σ_t
      [language.of_call "main" #()] σ_s
      I [of_val v_t] σ_t' tr_t
      Hopen Hsafe Hsteps Hguard Hdomain Hreturns Hnofork)
      as (T_s1 & σ_s1 & J1 & tr_s1 & Hsrc1 & Htr & Hsim1).
    assert (Hsafe1 : pool_safe p_s T_s1 σ_s1).
    { eapply pool_steps_safe; eauto. }
    destruct (open_msim_guarded_return
      (sat:=sat_frame (sat:=isat) F)
      p_t p_s loc_free [of_val v_t] σ_t'
      T_s1 σ_s1 0 v_t Hsim1 Hsafe1 eq_refl)
      as (v_s & T_s2 & σ_s2 & J2 & Hsrc2 & Hlook & Hret).
    assert (Hobs : obs_val v_t v_s).
    { eapply sat_elim, sat_mono, Hret.
      rewrite /sat_frame /F.
      iIntros "((Hvalobs & _) & (_ & Hval))".
      iApply ("Hvalobs" with "Hval"). }
    assert (Hglobals : ∀ (n : string) (ls : lock_state)
        (v_t0 v_s0 : val),
      n ∈ σ_s2.(globals) →
      σ_s2.(heap) !! (global_loc n) = Some (ls, v_s0) →
      σ_t'.(heap) !! (global_loc n) = Some (ls, v_t0) →
      obs_val v_t0 v_s0).
    { intros n ls v_t0 v_s0 Hn Hs0 Ht0.
      eapply sat_elim, sat_mono, Hret.
      rewrite /sat_frame /F.
      iIntros "((_ & Hglobobs) & (HSI & _))".
      iApply ("Hglobobs" $! σ_t' σ_s2 T_s2 with "HSI");
        auto. }
    destruct T_s2 as [|e_s T_s]; first done.
    simpl in Hlook. injection Hlook as Heq. subst e_s.
    exists v_s, T_s, σ_s2, (J1 ++ J2), tr_s1.
    split.
    { replace tr_s1 with (tr_s1 ++ []) by apply app_nil_r.
      eapply pool_steps_trans; eauto. }
    repeat split; eauto.
  Qed.

  (** Forget the observer frame without changing the fresh simulation
      instance.  Fair divergence needs only this unframed guarded
      simulation; finite convergence retains the frame. *)
  Lemma reval_guarded_main_unframe
      (F : iPropI Σ) p_t p_s e_t e_s σ_t σ_s :
    open_msim_guarded (sat:=sat_frame (sat:=isat) F)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s →
    open_msim_guarded (sat:=isat)
      p_t p_s loc_free [e_t] σ_t [e_s] σ_s.
  Proof.
    rewrite /open_msim_guarded /sat_frame.
    intros Hframe. eapply sat_mono; last exact Hframe.
    iIntros "(_ & Hcore)". iExact "Hcore".
  Qed.

  (** A context-level version of the complete behavioral refinement
      theorem.  Unlike the unrestricted legacy [ctx_ref_main], this
      theorem records the boundary/well-formedness conditions of
      REVAL and relates only initial states carrying the actual
      guarded logical resources.  The conclusion is the original
      full [prog_ref], including fair divergence. *)
  Lemma reval_guarded_context_prog_ref_main
      (e_s e_t : expr) (x : string) (p : prog) uid :
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    prog_no_alloc (<["main":=(x,e_s)]> p) →
    program_well_formed heap_by_uid uid
      (<["main":=(x,e_t)]> p) e_t →
    @prog_ref simp_lang
      (λ σ_t σ_s,
        program_state heap_by_uid uid σ_t ∧
        isat (prog_rel_guarded loc_free
          (<["main":=(x,e_t)]> p)
          (<["main":=(x,e_s)]> p) ∗
          state_interp
            (<["main":=(x,e_t)]> p) σ_t
            (<["main":=(x,e_s)]> p) σ_s
            [language.of_call "main" #()] ∗
          progs_are
            (<["main":=(x,e_t)]> p)
            (<["main":=(x,e_s)]> p) ∗
          ext_rel 0 #() #()))
      "main" #() obs_val
      (<["main":=(x,e_t)]> p)
      (<["main":=(x,e_s)]> p).
  Proof using All.
    intros Hreturns Hadd Hnofork_s Hwf.
    eapply (reval_guarded_main_prog_ref uid
      (<["main":=(x,e_t)]> p)
      (<["main":=(x,e_s)]> p) (Datatypes.pair x e_s)).
    - by rewrite lookup_insert.
    - exact Hnofork_s.
    - exact Hreturns.
    - exact Hadd.
    - eapply program_well_formed_main_entry.
      + by rewrite lookup_insert.
      + exact Hwf.
    - intros f Hnone.
      destruct (decide (f = "main")) as [->|Hneq].
      + rewrite lookup_insert in Hnone. discriminate.
      + rewrite !lookup_insert_ne // in Hnone |- *.
  Qed.

  (** The direct, executable REVAL theorem for replacing [main]:
      the original [log_rel] establishes a guarded whole-program
      simulation after allocating the initial heap bijection.  Target
      finite convergence implies matching source convergence, and the
      target is safe, with observable returns, trace and global data.
      No unguarded external equality laws are assumed. *)
  Lemma reval_guarded_ctx_convergence_main
      (e_s e_t : expr) (x : string) (p : prog) uid :
    map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_t ∪ free_vars e_s ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid uid
      (<["main":=(x,e_t)]> p) e_t →
    ∀ σ_t σ_s, init_state σ_t σ_s →
      program_state heap_by_uid uid σ_t →
      safe (<["main":=(x,e_s)]> p)
        (language.of_call "main" #()) σ_s →
      pool_safe (<["main":=(x,e_t)]> p)
        [language.of_call "main" #()] σ_t ∧
      ∀ I (v_t : val) σ_t' tr_t,
        pool_steps (<["main":=(x,e_t)]> p)
          [language.of_call "main" #()] σ_t I
          [of_val v_t] σ_t' tr_t →
        ∃ v_s T_s σ_s' J tr_s,
          pool_steps (<["main":=(x,e_s)]> p)
            [language.of_call "main" #()] σ_s J
            (of_val v_s :: T_s) σ_s' tr_s ∧
          TraceRel tr_t tr_s ∧
          obs_val v_t v_s ∧
          (∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
            n ∈ σ_s'.(globals) →
            σ_s'.(heap) !! (global_loc n) = Some (ls, v_s0) →
            σ_t'.(heap) !! (global_loc n) = Some (ls, v_t0) →
            obs_val v_t0 v_s0).
  Proof using All.
    intros Hpwf Hfree Hrel Hreturns Hadd Hwf
      σ_t σ_s Hinit Hstate Hsafe.
    pose proof (build_sat_input_for_conv_guarded
      e_s e_t x p Hpwf Hfree Hrel Hreturns) as Hsat.
    eapply (slsls_conv_simulang_guarded_target_first
      uid (<["main":=(x,e_t)]> p) (<["main":=(x,e_s)]> p)
      (Datatypes.pair x e_s) Hsat).
    - rewrite lookup_insert. reflexivity.
    - exact Hreturns.
    - exact Hadd.
    - eapply program_well_formed_main_entry.
      + by rewrite lookup_insert.
      + exact Hwf.
    - intros f Hnone.
      destruct (decide (f = "main")) as [->|Hneq].
      + rewrite lookup_insert in Hnone. discriminate.
      + rewrite !lookup_insert_ne // in Hnone |- *.
    - exact Hinit.
    - exact Hstate.
    - exact Hsafe.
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
      (* No forks: this is NOT a separate premise.  [Fork] is excluded
         syntactically by [program_well_formed] (via [expr_no_alloc]),
         which yields fork freedom of every reachable thread. *)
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
           Hpwf_t Hpwf_s Haxef Hadd Hno_casm
           HResp_s.

    (* Fork freedom of the reachable executions of both programs follows
       from syntactic well-formedness. *)
    assert (Hno_fork : reachable_nofork (<["main":=(x, e_s)]> p)
              [language.of_call "main" #()] σ_s).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }
    assert (Hno_fork_t : reachable_nofork (<["main":=(x, e_t)]> p)
              [language.of_call "main" #()] σ_t).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }

    (* free_vars subset follows from closedness *)
    assert (HE_free_x : free_vars e_t ∪ free_vars e_s ⊆ {[x]}).
    { rewrite Hclosed_et Hclosed_es. set_solver. }

    set (p_t := (<["main":=(x, e_t)]> p)).
    set (p_s := (<["main":=(x, e_s)]> p)).
    pose proof (reval_guarded_ctx_convergence_main
      e_s e_t x p uid HP_wf HE_free_x HLog_rel_ts
      Haxef Hadd Hpwf_t
      σ_t σ_s HInit_state Hps_init HP_safe_s)
      as [Hsafe_t Hconv].

    (* Guarded open simulation provides target safety independently
       of whether the target terminates. *)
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
        Q_s v_s σ_s_final).
    { intros v_s T_s σ_s_final J_s t_s Hreach_s.
      (* With no forks, the pool stays singleton. Prove T_s = []. *)
      assert (HT_s_nil : T_s = []).
      { pose proof (nofork_pool_steps_length _ _ _ _ _ _ _ Hno_fork Hreach_s) as Hlen.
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
        pose proof (reachable_nofork_now _ (e :: T) m 0 _ _ _ _ _
          (reachable_nofork_steps _ _ _ _ _ _ _ Hno_fork_t Hreach) eq_refl Hprim)
          as Hefs. subst.
        exists T, (I0 ++ [0]), (t0 ++ match eo with Some ev => [ev] | None => [] end).
        eapply pool_steps_trans; [exact Hreach|].
        eapply (Pool_steps_step _ _ _ _ _ _ _ 0 _ eo []).
        * eapply pool_step_iff. exists e, e', []. simpl.
          split; [exact Hprim|]. split; [reflexivity|]. simpl. rewrite app_nil_r. reflexivity.
        * apply Pool_steps_refl.
    - (* Inv → halted → Q_t: use the guarded target-first convergence. *)
      intros e m v [Hps [Hwfe [Hglob (T & I0 & t0 & Hreach)]]] Hhalted.
      subst Q_t. unfold build_target_specification.
      unfold hl_halted in Hhalted.
      apply of_to_val in Hhalted. subst e.
      pose proof (no_fork_singleton_pool_tail p_t
        (language.of_call "main" #()) (of_val v)
        σ_t m I0 T t0 Hno_fork_t Hreach) as ->.
      (* Target halted: pool_steps p_t [...] σ_t I0 (of_val v :: T) m t0 *)
      (* The guarded convergence result carries the same observables,
         without legacy closed simulation or global pointer equality. *)
      destruct (Hconv I0 v m t0 Hreach)
        as (v_s' & T_s' & σ_s_final' & J_s' & t_s' &
            Hreach_s' & Htrace' & Hobs' & Hglobs_obs).
      (* Use source_halting_gives_Q on the new source convergence *)
      pose proof (source_halting_gives_Q v_s' T_s' σ_s_final' J_s' t_s' Hreach_s') as HQ.
      (* Witness with the source return value and σ_s_final' *)
      exists v_s', σ_s_final'. split; [exact Hobs'|]. split.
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
          (* Derive the external ABI guard from the actual target run
             recorded in [Inv], rather than only inspecting the current
             expression syntactically.  The no-fork premise ensures that
             the reachable thread pool is still a singleton. *)
          assert (Hentry_wf :
            program_well_formed heap_by_uid uid p_t
              (language.of_call "main" #())).
          { eapply program_well_formed_main_entry.
            - rewrite /p_t lookup_insert. reflexivity.
            - exact Hpwf_t. }
          pose proof (reachable_external_call_arg_from_pool_with_tail
              uid p_t (language.of_call "main" #()) σ_t
              (Call (Val (LitV (LitFn fname))) (Val argv))
              m T K empty_ectx fname argv I0 t0
              Hno_fork_t Haxef Hadd Hentry_wf Hps_init
              Hreach eq_refl Hpt_none) as Hok.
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
      -> (forall fname is_casm specs,
            ext_funcs fname = Some (is_casm, specs) -> is_casm = false)
      -> respecting_the_specs_prefix (<["main":=(x, e_s)]> p) uid e_s σ_s Q_s
      -> respecting_the_specs_prefix (<["main":=(x, e_t)]> p) uid e_t σ_t Q_t.
  Proof using All.
    intros e_s e_t HLog_rel_ts p uid σ_s σ_t x Q_s Q_t HP_wf HP_safe_s
           Hclosed_et Hclosed_es Hmain HInit_state HQt Hps_init
           Hpwf_t Hpwf_s Haxef Hadd Hno_casm HResp_s.
    eapply respecting_implies_prefix_ps with (p := <["main":=(x, e_t)]> p);
      [exact Haxef | exact Hadd | apply Hpwf_t | exact Hno_casm
       | apply Hpwf_t | exact Hps_init |].
    eapply preservation_of_respecting_the_specs;
      [exact HLog_rel_ts | exact HP_wf | exact HP_safe_s | exact Hclosed_et
       | exact Hclosed_es | exact Hmain | exact HInit_state | exact HQt
       | exact Hps_init | exact Hpwf_t | exact Hpwf_s | exact Haxef | exact Hadd
       | exact Hno_casm |].
    apply respecting_the_specs_prefix_implies_respecting. exact HResp_s.
  Qed.

End specs.

(** Freshly allocated logical resources must be consumed *outside* the
    specification Section: only here is its [simpleGS] parameter
    generalized, so it can be instantiated with the newly allocated
    witness rather than the Section's old ambient instance. *)
Section fresh_guarded_fairness.
  Context {Σ : gFunctors}.
  Context (heap_by_uid : uobj_id → list loc).

  Lemma fresh_guarded_main_fair_divergence
      uid (p_t p_s : prog) (fn_s : func)
      (Hsat : isat (∀ σ_t' σ_s' : state,
        ⌜init_state σ_t' σ_s'⌝ -∗
        |==> ∃ (freshGS : simpleGS Σ),
          ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
          ⌜simG = @sheapGS_simulirisGS Σ
            (@simpleGS_heapGS Σ freshGS)
            (@simple_inv Σ freshGS)⌝ ∗
          ∃ (abi : guardedExternalRel
            (λ π v_t v_s, ext_rel π v_t v_s) loc_free),
            prog_rel_guarded loc_free p_t p_s ∗
            state_interp p_t σ_t' p_s σ_s'
              [language.of_call "main" #()] ∗
            progs_are p_t p_s ∗ ext_rel 0 #() #() ∗
            (∀ v_t' v_s' : val,
              ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
            (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
              state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
              ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
                ⌜n ∈ σ_s''.(globals)⌝ -∗
                ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                ⌜obs_val v_t0 v_s0⌝))%I) :
    p_s !! "main" = Some fn_s →
    prog_no_alloc p_s →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid heap_by_uid uid p_t
      (language.of_call "main" #()) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    ∀ σ_t σ_s, init_state σ_t σ_s →
      program_state heap_by_uid uid σ_t →
      pool_safe p_s [language.of_call "main" #()] σ_s →
      fair_div p_t [language.of_call "main" #()] σ_t →
      fair_div p_s [language.of_call "main" #()] σ_s.
  Proof.
    intros Hmain Hno_alloc_s Hreturns Hadd Hwf
      Hdomain σ_t σ_s Hinit Hstate Hsafe Hfair.
    assert (Hnf_t : reachable_nofork p_t [language.of_call "main" #()] σ_t).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }
    assert (Hnf_s : reachable_nofork p_s [language.of_call "main" #()] σ_s).
    { apply no_alloc_singleton_reachable_nofork; [exact Hno_alloc_s | done]. }
    eapply (sat_forall _ σ_t) in Hsat.
    eapply (sat_forall _ σ_s) in Hsat.
    eapply sat_wand in Hsat; [|by iPureIntro].
    eapply sat_bupd in Hsat.
    eapply sat_exists in Hsat as [freshGS Hsat].
    eapply sat_exists in Hsat as [simG Hsat].
    eapply sat_sep in Hsat as [Hcoherent Hsat].
    pose proof (sat_elim _ Hcoherent) as Hsame.
    eapply sat_exists in Hsat as [abi Hsat].
    assert (Hopen : open_msim_guarded (sat:=isat)
      p_t p_s loc_free [language.of_call "main" #()] σ_t
      [language.of_call "main" #()] σ_s).
    { unfold open_msim_guarded.
      eapply sat_mono; last exact Hsat.
      iIntros "(#Hprog & SI & Hprogs & Hunit & _)".
      iFrame "Hprog SI".
      simpl. iSplit; last done.
      iDestruct ("Hprog" $! "main") as "[Hsome _]".
      iDestruct ("Hsome" $! fn_s Hmain) as
        (fn_t) "[%Htarget Hfn]".
      iApply (sim_call_inline p_t p_s #() #() fn_t fn_s
        "main" (lift_post (ext_rel 0)) 0 Htarget Hmain
        with "Hprogs Hunit").
      iIntros (v_t' v_s') "Hval".
      iApply ("Hfn" $! v_t' v_s' 0 with "Hval"). }
    rewrite Hsame in Hopen.
    eapply (@reachable_guarded_fair_divergence_abi
      heap_by_uid Σ freshGS uid
      p_t p_s (language.of_call "main" #()) σ_t
      [] [] (language.of_call "main" #())
      (language.of_call "main" #()) σ_t σ_s);
      eauto using Pool_steps_refl.
  Qed.

  (** Full guarded program refinement from an ordinary initial state,
      without requiring the caller to supply pre-allocated Iris ghost
      resources.  The *same* fresh initialization assumption is used
      independently for the finite and fair-infinite observations. *)
  Lemma fresh_guarded_main_prog_ref
      uid (p_t p_s : prog) (fn_s : func)
      (Hsat : isat (∀ σ_t' σ_s' : state,
        ⌜init_state σ_t' σ_s'⌝ -∗
        |==> ∃ (freshGS : simpleGS Σ),
          ∃ (simG : simulirisGS (iPropI Σ) simp_lang),
          ⌜simG = @sheapGS_simulirisGS Σ
            (@simpleGS_heapGS Σ freshGS)
            (@simple_inv Σ freshGS)⌝ ∗
          ∃ (abi : guardedExternalRel
            (λ π v_t v_s, ext_rel π v_t v_s) loc_free),
            prog_rel_guarded loc_free p_t p_s ∗
            state_interp p_t σ_t' p_s σ_s'
              [language.of_call "main" #()] ∗
            progs_are p_t p_s ∗ ext_rel 0 #() #() ∗
            (∀ v_t' v_s' : val,
              ext_rel 0 v_t' v_s' -∗ ⌜obs_val v_t' v_s'⌝) ∗
            (□ ∀ (σ_t'' σ_s'' : state) (T_s'' : list expr),
              state_interp p_t σ_t'' p_s σ_s'' T_s'' -∗
              ∀ (n : string) (ls : lock_state) (v_t0 v_s0 : val),
                ⌜n ∈ σ_s''.(globals)⌝ -∗
                ⌜σ_s''.(heap) !! (global_loc n) = Some (ls, v_s0)⌝ -∗
                ⌜σ_t''.(heap) !! (global_loc n) = Some (ls, v_t0)⌝ -∗
                ⌜obs_val v_t0 v_s0⌝))%I) :
    p_s !! "main" = Some fn_s →
    prog_no_alloc p_s →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid heap_by_uid uid p_t
      (language.of_call "main" #()) →
    (∀ f, p_t !! f = None → p_s !! f = None) →
    @prog_ref simp_lang
      (λ σ_t σ_s,
        init_state σ_t σ_s ∧
        program_state heap_by_uid uid σ_t)
      "main" #() obs_val p_t p_s.
  Proof.
    intros Hmain Hno_alloc_s Hreturns Hadd Hwf
      Hdomain σ_t σ_s [Hinit Hstate] Hsafe.
    assert (Hnf_t : reachable_nofork p_t [language.of_call "main" #()] σ_t).
    { apply no_alloc_singleton_reachable_nofork; [by eapply wf_prog_no_alloc | done]. }
    assert (Hnf_s : reachable_nofork p_s [language.of_call "main" #()] σ_s).
    { apply no_alloc_singleton_reachable_nofork; [exact Hno_alloc_s | done]. }
    destruct (slsls_conv_simulang_guarded_target_first
      heap_by_uid uid p_t p_s fn_s Hsat
      Hmain Hreturns Hadd Hwf Hdomain
      σ_t σ_s Hinit Hstate Hsafe) as
      [Hsafe_t Hconverge].
    split.
    - intros Hfair.
      eapply (fresh_guarded_main_fair_divergence
        uid p_t p_s fn_s Hsat);
        eauto.
    - split.
      + intros v_t T_t σ_t' I tr_t Hsteps.
        pose proof (nofork_pool_steps_length
          p_t [language.of_call "main" #()] σ_t I
          (of_val v_t :: T_t) σ_t' tr_t
          Hnf_t Hsteps) as Hlen.
        destruct T_t as [|e_t' Ttail]; simpl in Hlen;
          last lia.
        destruct (Hconverge I v_t σ_t' tr_t Hsteps)
          as (v_s & T_s & σ_s' & J & tr_s &
            Hsrc & Htrace & Hobs & _).
        exists v_s, T_s, σ_s', J, tr_s.
        repeat split; eauto.
      + exact Hsafe_t.
  Qed.

  (** End-to-end guarded REVAL contextual main replacement: construct
      fresh heap and bijection from [log_rel], then obtain complete
      behavioral refinement without externally supplied Iris ghost
      resources or a numerical target stuttering rank. *)
  Lemma fresh_log_rel_guarded_main_prog_ref
      `{!simpleGpreS Σ}
      `{!simpleGS Σ}
      (ext_funcs : string → option (bool * ((state → Prop) * (state → Prop))))
      (mapping : gmap loc loc) (heap_s heap_t : gset loc)
      (e_s e_t : expr) (x : string) (p : prog) uid :
    map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p →
    free_vars e_t ∪ free_vars e_s ⊆ {[x]} →
    (∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s) →
    (∀ f arg ret, loc_free arg →
      after_external ret f arg → loc_free ret) →
    prog_no_alloc (<["main":=(x,e_s)]> p) →
    (∀ l k, In l (heap_by_uid uid) →
      In (l +ₗ k) (heap_by_uid uid)) →
    program_well_formed heap_by_uid heap_by_uid uid
      (<["main":=(x,e_t)]> p)
      (language.of_call "main" #()) →
    @prog_ref simp_lang
      (λ σ_t σ_s,
        init_state σ_t σ_s ∧
        program_state heap_by_uid uid σ_t)
      "main" #() obs_val
      (<["main":=(x,e_t)]> p)
      (<["main":=(x,e_s)]> p).
  Proof.
    intros Hpwf Hfree Hlog Hreturns Hnofork_s
      Hadd Hwf.
    pose proof (build_sat_input_for_conv_guarded
      heap_by_uid ext_funcs mapping heap_s heap_t
      e_s e_t x p Hpwf Hfree Hlog Hreturns)
      as Hsat.
    eapply (fresh_guarded_main_prog_ref uid
      (<["main":=(x,e_t)]> p)
      (<["main":=(x,e_s)]> p) (Datatypes.pair x e_s)
      Hsat).
    - by rewrite lookup_insert.
    - exact Hnofork_s.
    - exact Hreturns.
    - exact Hadd.
    - exact Hwf.
    - intros f Hnone.
      destruct (decide (f = "main")) as [->|Hneq].
      + rewrite lookup_insert in Hnone. discriminate.
      + rewrite !lookup_insert_ne // in Hnone |- *.
  Qed.
End fresh_guarded_fairness.
