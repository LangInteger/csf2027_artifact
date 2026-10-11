
From stdpp Require Import binders.
From iris.bi Require Import bi.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language.
From simuliris.simulation Require Export simulation slsls.
From iris.prelude Require Import options.
Import bi.

(** * Logical relation

    General definition of [prog_rel], relating whole programs, and [log_rel]
    which lifts the simulation relation (the "expression relation") to open
    terms.on open terms. *)

Section fix_lang.
  Context {PROP : bi} `{!BiBUpd PROP, !BiAffine PROP, !BiPureForall PROP, !BiPersistentlyForall PROP}.
  Context {Λ : language}.
  Context `{!simulirisGS PROP Λ}.

  Set Default Proof Using "Type*".

  Implicit Types
    (e_s e_t e: expr Λ)
    (P_s P_t P: prog Λ)
    (σ_s σ_t σ : state Λ).

  (** Whole-program logical relation *)
  Definition func_rel (fn_t fn_s : func Λ) : PROP :=
    ∀ v_t v_s π, ext_rel π v_t v_s -∗
      (apply_func fn_t v_t) ⪯{π} (apply_func fn_s v_s) {{ ext_rel π }}.
  Definition ext_func_rel f : PROP :=
    ∀ v_t v_s π,
      ext_rel π v_t v_s -∗
      (∀ vret_s, ⌜after_external vret_s f v_s⌝ →
         (∃ vret_t, ⌜after_external vret_t f v_t⌝ ∗ ext_rel π vret_t vret_s)).

  (** A target-first relation for calls whose actual arguments satisfy an
      ABI guard.  Internal calls continue to use [ext_rel] without imposing
      the guard.  Unlike [ext_func_rel], this relation also provides the
      exact equality needed by the current event-based [TraceRel].
      The guard must be justified at the *reachable call site*; this
      definition does not claim it for all values in [ext_rel]. *)
  Definition ext_func_rel_guarded (arg_guard : val Λ → Prop) f : PROP :=
    ∀ v_t v_s π,
      ⌜arg_guard v_t⌝ -∗
      ext_rel π v_t v_s -∗
      ⌜v_t = v_s⌝ ∗
      (∀ vret_t, ⌜after_external vret_t f v_t⌝ -∗
         ∃ vret_s,
           ⌜after_external vret_s f v_s⌝ ∗
           ⌜vret_t = vret_s⌝ ∗
           ext_rel π vret_t vret_s).
  Definition prog_rel P_t P_s : PROP :=
    □ ∀ f, (
      ( ∀ fn_s, ⌜P_s !! f = Some fn_s⌝ →
        ∃ fn_t, ⌜P_t !! f = Some fn_t⌝ ∗ func_rel fn_t fn_s)
      ∧
      (⌜P_s !! f = None⌝ →
        ⌜P_t !! f = None⌝ ∧ ext_func_rel f)
    ).

  (** Alternate program relation: missing/external functions obey a
      call-site guard, rather than an unconditional law on all [ext_rel]
      values.  This is a building block for boundary-aware adequacy;
      callers must additionally establish the guard for every reachable
      external call.  It is not a replacement for [prog_rel] by itself. *)
  Definition prog_rel_guarded (arg_guard : val Λ → Prop) P_t P_s : PROP :=
    □ ∀ f, (
      (∀ fn_s, ⌜P_s !! f = Some fn_s⌝ →
        ∃ fn_t, ⌜P_t !! f = Some fn_t⌝ ∗ func_rel fn_t fn_s)
      ∧
      (⌜P_s !! f = None⌝ →
        ⌜P_t !! f = None⌝ ∧ ext_func_rel_guarded arg_guard f)
    ).

  Global Instance prog_rel_guarded_persistent arg_guard P_t P_s :
    Persistent (prog_rel_guarded arg_guard P_t P_s).
  Proof. rewrite /prog_rel_guarded; apply _. Qed.

  (** A guarded whole-program relation already supplies the
      target-to-source direction for *defined* functions.  If the target
      contains [f], the source cannot be missing [f] (the latter would
      force the target to be missing as well).  This is precisely the
      program-body assumption needed to match known calls in the open
      simulation.  The external guarded ABI is not used here. *)
  Lemma prog_rel_guarded_internal_target arg_guard P_t P_s :
    prog_rel_guarded arg_guard P_t P_s -∗
    □ ∀ f fn_t, ⌜P_t !! f = Some fn_t⌝ -∗
      ∃ fn_s, ⌜P_s !! f = Some fn_s⌝ ∗ func_rel fn_t fn_s.
  Proof.
    iIntros "#Hprog !# %f %fn_t %Htarget".
    destruct (P_s !! f) as [fn_s|] eqn:Hsource.
    - iDestruct ("Hprog" $! f) as "[Hsome _]".
      iDestruct ("Hsome" $! fn_s Hsource) as
        (fn_t') "[%Htarget' Hfn]".
      rewrite Htarget in Htarget'. inversion Htarget'; subst.
      iExists fn_s. iSplit; first done.
      iExact "Hfn".
    - iDestruct ("Hprog" $! f) as "[_ Hnone]".
      iDestruct ("Hnone" $! Hsource) as "[%Hnone_t _]".
      rewrite Htarget in Hnone_t. discriminate.
  Qed.

  Global Typeclasses Opaque prog_rel.

  Global Instance prog_rel_persistent P_t P_s : Persistent (prog_rel P_t P_s).
  Proof. rewrite /prog_rel; apply _. Qed.

  (** [prog_rel] is a congruence for program composition *)
  Lemma prog_rel_union P_t1 P_t2 P_s1 P_s2 :
    P_t1 ##ₘ P_t2 →
    prog_rel P_t1 P_s1 -∗
    prog_rel P_t2 P_s2 -∗
    prog_rel (P_t1 ∪ P_t2) (P_s1 ∪ P_s2).
  Proof.
    rewrite /prog_rel.
    iIntros (Hdisj) "#Hrel1 #Hrel2 !# %f".
    iSplit.
    - (* Some case *)
      iIntros "%fn_s".
      iIntros "Hsome".
      destruct (P_s1 !! f) as [fn_s1|] eqn:Hf1.
      + (* f ∈ P_s1 *)
        rewrite (lookup_union_Some_l _ _ _ fn_s1); try auto.
        iDestruct ("Hrel1" $! f) as "(Hrel11 & Hrel12)".
        iDestruct ("Hrel11" $! fn_s1 Hf1) as "(%fn_t & %Hfsome & Hfrel)".
        iExists fn_t. iSplit.
        * rewrite (lookup_union_Some_l _ _ _ fn_t) //.
        * iDestruct "Hsome" as %Hsome. inversion Hsome. rewrite -H0. auto.
      + (* f ∉ P_s1, f ∈ P_s2 *)
        destruct (P_s2 !! f) as [fn_s2|] eqn:Hf2.
        {
          rewrite lookup_union_r; [|done].
          iDestruct ("Hrel2" $! f) as "(Hrel21 & Hrel22)".
          iDestruct ("Hrel21" $! fn_s2 Hf2) as "(%fn_t2 & %Hfsome2 & Hfunc2)".
          iExists fn_t2. iSplit.
          * iDestruct ("Hrel1" $! f) as "(Hrel11 & Hrel12)".
            iDestruct ("Hrel12" $! Hf1) as "(%Hptnone & Hextfuncr)".
            rewrite lookup_union_r; auto.
          * iDestruct "Hsome" as %Hsome. rewrite Hf2 in Hsome. inversion Hsome. rewrite -H0. auto.
        }
        {
          iDestruct "Hsome" as %Hsome.
          rewrite lookup_union_Some_raw in Hsome.
          destruct Hsome as [Hf_s1 | (Hf_s2 & Hf_s3)].
          ** rewrite Hf1 in Hf_s1. inversion Hf_s1.
          ** rewrite Hf2 in Hf_s3. inversion Hf_s3.
        }
    - (* None case *)
      iIntros "Hnone".
      iDestruct "Hnone" as %Hnone.
      apply lookup_union_None in Hnone as (Hf1 & Hf2).
      iSpecialize ("Hrel1" $! f).
      iDestruct "Hrel1" as "(_ & Hrel1)".
      iSpecialize ("Hrel2" $! f).
      iDestruct "Hrel2" as "(_ & Hrel2)".
      iDestruct ("Hrel1" $! Hf1) as "[Hnt1 Hext1]".
      iDestruct ("Hrel2" $! Hf2) as "[Hnt2 Hext2]".
      iSplit.
      + rewrite lookup_union_None Hf1 Hf2. iSplit; done. 
      + done.
  Qed.

  Lemma prog_rel_guarded_refl_insert arg_guard P
      (fname : string) (fn_t fn_s : func Λ) :
    □ func_rel fn_t fn_s -∗
    □ (∀ f fn, ⌜P !! f = Some fn⌝ -∗ func_rel fn fn) -∗
    □ (∀ f, ⌜P !! f = None⌝ -∗ ext_func_rel_guarded arg_guard f) -∗
    prog_rel_guarded arg_guard
      (<[fname:=fn_t]> P) (<[fname:=fn_s]> P).
  Proof.
    rewrite /prog_rel_guarded.
    iIntros "#Hnew #Hrefl #Hextfun !# %f".
    iSplit.
    - iIntros "%fn Hsome".
      destruct (decide (f = fname)) as [->|Hneq].
      + rewrite !lookup_insert_eq.
        iExists fn_t. iSplit; first done.
        iDestruct "Hsome" as %Hsome. inversion Hsome.
        rewrite -H0. auto.
      + rewrite !lookup_insert_ne; [|done|done].
        iExists fn. iSplit; first done.
        iApply ("Hrefl" $! f fn). done.
    - iIntros "Hnone".
      destruct (decide (f = fname)) as [->|Hneq].
      + rewrite !lookup_insert_eq.
        iDestruct "Hnone" as %Hnone. inversion Hnone.
      + rewrite !lookup_insert_ne; [|done|done].
        iSplit.
        * iDestruct "Hnone" as %Hnone. auto.
        * iApply ("Hextfun" $! f with "Hnone").
  Qed.

  (** Typical lemma needed to show [log_rel → ctx_ref]. *)
  Lemma prog_rel_refl_insert P (fname : string) (fn_t fn_s : func Λ) :
    □ func_rel fn_t fn_s -∗
    □ (∀ f fn, ⌜P !! f = Some fn⌝ -∗ func_rel fn fn) -∗
    □ (∀ f, ⌜P !! f = None⌝ -∗ ext_func_rel f) -∗
    prog_rel (<[fname:=fn_t]> P) (<[fname:=fn_s]> P).
  Proof.
    rewrite /prog_rel.
    iIntros "#Hnew #Hrefl #Hextfun !# %f".
    iSplit.
    - (* Some case *)
      iIntros "%fn Hsome".
      destruct (decide (f = fname)) as [->|Hneq].
      + (* f = fname *)
        rewrite !lookup_insert_eq.
        iExists fn_t. iSplit; [done | ].
        iDestruct "Hsome" as %Hsome. inversion Hsome. rewrite -H0. auto.
      + (* f ≠ fname *)
        rewrite !lookup_insert_ne; [|done|done].
        iExists fn. iSplit; first done.
        iApply ("Hrefl" $! f fn). done.
    - (* None case *)
      iIntros "Hnone".
      destruct (decide (f = fname)) as [->|Hneq].
      + (* f = fname *)
        rewrite !lookup_insert_eq. iDestruct "Hnone" as %Hnone. inversion Hnone.
      + (* f ≠ fname *)
        rewrite !lookup_insert_ne; [|done|done].
        iSplit.
        * iDestruct "Hnone" as %Hnone. auto.
        * iSpecialize ("Hextfun" $! f with "Hnone").
          auto.
  Qed.

  (** Relation on "contexts", lifted from a value relation:
      Well-formed substitutions closing source and target, with [X] denoting the
      free variables. *)
  Context (val_rel : val Λ → val Λ → PROP).

  Definition subst_map_rel (X : gset string) (map : gmap string (val Λ * val Λ)) : PROP :=
    [∗ set] x ∈ X,
      match map !! x with
      | Some (v_t, v_s) => val_rel v_t v_s
      | None => False
      end.

  Global Instance subst_map_rel_pers X map `{!∀ vt vs, Persistent (val_rel vt vs)} :
    Persistent (subst_map_rel X map).
  Proof.
    rewrite /subst_map_rel. apply big_sepS_persistent=>x.
    destruct (map !! x) as [[v_t v_s]|]; apply _.
  Qed.

  Lemma subst_map_rel_lookup {X map} x :
    x ∈ X →
    subst_map_rel X map -∗
    ∃ v_t v_s, ⌜map !! x = Some (v_t, v_s)⌝ ∗ val_rel v_t v_s.
  Proof.
    iIntros (Hx) "Hrel".
    iDestruct (big_sepS_elem_of _ _ x with "Hrel") as "Hrel"; first done.
    destruct (map !! x) as [[v_t v_s]|]; last done. eauto.
  Qed.

  (* FIXME requiring persistence for convenience. Probably also works without *)
  Lemma subst_map_rel_dom `{!∀ vt vs, Persistent (val_rel vt vs)} X map :
    subst_map_rel X map -∗ ⌜X ⊆ dom map⌝.
  Proof.
    rewrite /subst_map_rel. erewrite big_sepS_forall.
    2: { intros. destruct (_ !! _) as [[]|]; apply _. }
    iIntros "Hl". rewrite elem_of_subseteq.
    iIntros (x Hx). iSpecialize ("Hl" $! x Hx).
    rewrite elem_of_dom. destruct (_ !! _); eauto.
  Qed.

  Lemma subst_map_rel_weaken X1 X2 map :
    X2 ⊆ X1 →
    subst_map_rel X1 map -∗ subst_map_rel X2 map.
  Proof. iIntros (HX). iApply big_sepS_subseteq. done. Qed.

  Lemma subst_map_rel_singleton X x v_t v_s :
    X ⊆ {[x]} →
    val_rel v_t v_s -∗
    subst_map_rel X {[x:=(v_t, v_s)]}.
  Proof.
    iIntros (?) "Hrel".
    iApply (subst_map_rel_weaken {[x]}); first done.
    rewrite /subst_map_rel big_sepS_singleton lookup_singleton_eq. done.
  Qed.

  (* TODO: use [binder_delete], once we can [delete] on [gset]. *)
  Definition binder_delete_gset (b : binder) (X : gset string) :=
    match b with BAnon => X | BNamed x => X ∖ {[x]} end.

  Lemma subst_map_rel_insert X x v_t v_s map :
    subst_map_rel (binder_delete_gset x X) map -∗
    val_rel v_t v_s -∗
    subst_map_rel X (binder_insert x (v_t, v_s) map).
  Proof.
    iIntros "Hmap Hval". destruct x as [|x]; first done. simpl.
    rewrite /subst_map_rel. iApply (big_sepS_delete_2 x with "[Hval]").
    - rewrite /= lookup_insert_eq. done.
    - iApply (big_sepS_impl with "Hmap").
      iIntros "!# %x' %Hx'".
      destruct (decide (x = x')) as [<-|Hne]; first by set_solver.
      rewrite lookup_insert_ne //. auto.
  Qed.

  Lemma subst_map_rel_empty map :
    ⊢ subst_map_rel ∅ map.
  Proof. iApply big_sepS_empty. done. Qed.

  (** The core "logical relation" of our system:
      The simulation relation ("expression relation") must hold after applying
      an arbitrary well-formed closing substitution [map].

      We might define multiple logical relations for the same Simuliris
      instance, so this is parameterized separately. The "main" logical relation
      will usually choose these such that [ext_rel = val_rel ∗ thread_own], but
      further auxiliary logical relations might make different choices. *)
  (* TODO: make this not persistent? *)
  Context (thread_own : thread_id → PROP).

  Definition gen_log_rel e_t e_s : PROP :=
    □ ∀ π (map : gmap string (val Λ * val Λ)),
      subst_map_rel (free_vars e_t ∪ free_vars e_s) map -∗
      thread_own π -∗
      subst_map (fst <$> map) e_t ⪯{π} subst_map (snd <$> map) e_s
        {{ λ v_t v_s, thread_own π ∗ val_rel v_t v_s }}.

  Global Instance gen_log_rel_persistent e_t e_s : Persistent (gen_log_rel e_t e_s).
  Proof. rewrite /gen_log_rel; apply _. Qed.

  Lemma gen_log_rel_closed_1 e_t e_s π :
    free_vars e_t ∪ free_vars e_s = ∅ →
    gen_log_rel e_t e_s ⊢
      thread_own π -∗ e_t ⪯{π} e_s {{ λ v_t v_s, thread_own π ∗ val_rel v_t v_s }}.
  Proof.
    iIntros (Hclosed) "#Hrel". iSpecialize ("Hrel" $! π ∅).
    rewrite ->!fmap_empty, ->!subst_map_empty.
    rewrite Hclosed. iApply "Hrel". by iApply subst_map_rel_empty.
  Qed.

  Lemma gen_log_rel_closed e_t e_s :
    free_vars e_t ∪ free_vars e_s = ∅ →
    gen_log_rel e_t e_s ⊣⊢
      (□ ∀ π, thread_own π -∗
        e_t ⪯{π} e_s {{ λ v_t v_s, thread_own π ∗ val_rel v_t v_s }}).
  Proof.
    intros Hclosed. iSplit.
    { iIntros "#Hrel !#" (π). iApply gen_log_rel_closed_1; done. }
    iIntros "#Hsim" (π xs) "!# Hxs".
    rewrite !subst_map_closed //; set_solver.
  Qed.

  Lemma gen_log_rel_singleton e_t e_s v_t v_s arg π :
    free_vars e_t ∪ free_vars e_s ⊆ {[ arg ]} →
    gen_log_rel e_t e_s -∗
    val_rel v_t v_s -∗
    thread_own π -∗
    subst_map {[arg := v_t]} e_t ⪯{π} subst_map {[arg := v_s]} e_s
      {{ λ v_t v_s, thread_own π ∗ val_rel v_t v_s }}.
  Proof.
    iIntros (?) "Hlog Hval Hπ".
    iDestruct ("Hlog" $! _ {[arg := (v_t, v_s)]} with "[Hval] Hπ") as "Hsim".
    { by iApply subst_map_rel_singleton. }
    rewrite !map_fmap_singleton. done.
  Qed.

  (** Substitute away a single free variable in an [gen_log_rel]. *)
  Lemma gen_log_rel_subst x e_t e_s dummy {HPers : ∀ vt vs, Persistent (val_rel vt vs)} :
    (* In case [x] is not free, we need a reflexive "default value". (Really we
       should require [x ∈ free_vars e_t ∪ free_vars e_s] here, but that is hard
       for the [log_rel] automation tactic to prove, so we use this approach
       instead.) *)
    □ val_rel dummy dummy -∗
    (□ ∀ (v_t v_s : val Λ), val_rel v_t v_s -∗
      gen_log_rel (subst_map {[x:=v_t]} e_t) (subst_map {[x:=v_s]} e_s)) -∗
    gen_log_rel e_t e_s.
  Proof.
    iIntros "#Hdummy #Hsim %π %xs !# #Hxs Hπ".
    destruct (decide (x ∈ free_vars e_t ∪ free_vars e_s)) as [Hin|Hnotin]; last first.
    { iSpecialize ("Hsim" $! dummy dummy).
      rewrite ->(subst_map_free_vars _ ∅ e_t); last first.
      { intros x' ?. assert (x ≠ x') by set_solver.
        rewrite lookup_singleton_ne //. }
      rewrite ->(subst_map_free_vars _ ∅ e_s); last first.
      { intros x' ?. assert (x ≠ x') by set_solver.
        rewrite lookup_singleton_ne //. }
      rewrite !subst_map_empty.
      iApply "Hsim"; eauto. }
    iDestruct (subst_map_rel_lookup x with "Hxs") as (v_t v_s Hv) "Hrel"; first done.
    iSpecialize ("Hsim" $! v_t v_s with "Hrel").
    iSpecialize ("Hsim" $! π xs with "[Hxs]").
    { iApply (subst_map_rel_weaken with "Hxs").
      rewrite !free_vars_subst_map. set_solver. }
    rewrite !subst_map_subst_map.
    replace ({[x := v_t]} ∪ (fst <$> xs)) with (fst <$> xs); last first.
    { rewrite -insert_union_singleton_l insert_id //.
      rewrite lookup_fmap Hv //. }
    replace ({[x := v_s]} ∪ (snd <$> xs)) with (snd <$> xs); last first.
    { rewrite -insert_union_singleton_l insert_id //.
      rewrite lookup_fmap Hv //. }
    iApply "Hsim"; eauto.
  Qed.

End fix_lang.

Arguments prog_rel : simpl never.
Arguments gen_log_rel : simpl never.
Global Typeclasses Opaque prog_rel gen_log_rel.
