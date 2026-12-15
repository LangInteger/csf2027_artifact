(** * Preservation of 2-safety noninterference by whole-program refinement

    [prog_ref] is a ∀∃ refinement: every target behaviour is matched by
    some source behaviour.  Such a refinement preserves exactly the
    subset-closed hyperproperties (Clarkson & Schneider).  The ∀∀
    ("observational determinism") form of noninterference below is one
    of them; the ∀∃ (possibilistic) form is not, in general.

    The observations are the behaviours [prog_ref] talks about: the
    return value of [main] (compared by an arbitrary low-equivalence
    [LowV]) and the trace of external events.  Intermediate states and
    final memory are *not* observations here. *)
From stdpp Require Import strings relations.
From simuliris.simulation Require Import language fairness behavior_extn.
From iris.prelude Require Import options.

Section ni.
  Context {Λ : language}.
  Variable (main : string) (u : val Λ).

  Local Notation trace := (trace (val:=val Λ)).
  Local Notation TraceRel := (TraceRel (val:=val Λ)).

  (** [main] started in [σ] returns [v] after emitting trace [t]
      (other threads, if any, may still be running). *)
  Definition terminates (p : prog Λ) (σ : state Λ) (v : val Λ) (t : trace) : Prop :=
    ∃ I T σ', pool_steps p [of_call main u] σ I (of_val v :: T) σ' t.

  (** Termination-insensitive noninterference, ∀∀ form: any two runs from
      low-equivalent admissible initial states that both return produce
      low-equivalent values and the same external trace. *)
  Definition NI_ti (Init : state Λ → Prop) (LowIn : state Λ → state Λ → Prop)
      (LowV : val Λ → val Λ → Prop) (p : prog Λ) : Prop :=
    ∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
    ∀ v1 t1 v2 t2, terminates p σ1 v1 t1 → terminates p σ2 v2 t2 →
      LowV v1 v2 ∧ TraceRel t1 t2.

  (** Termination-sensitive noninterference: additionally, termination is
      not influenced by secrets — if one run returns, no low-equivalent
      run fairly diverges. *)
  Definition NI_ts (Init : state Λ → Prop) (LowIn : state Λ → state Λ → Prop)
      (LowV : val Λ → val Λ → Prop) (p : prog Λ) : Prop :=
    NI_ti Init LowIn LowV p ∧
    ∀ σ1 σ2, Init σ1 → Init σ2 → LowIn σ1 σ2 →
      (∃ v t, terminates p σ1 v t) → ¬ fair_div p [of_call main u] σ2.

  (** [EvRel] is field-wise equality, so [TraceRel] is equality. *)
  Lemma TraceRel_eq (t1 t2 : trace) : TraceRel t1 t2 → t1 = t2.
  Proof.
    induction 1 as [|[f1 a1 r1] [f2 a2 r2] t1 t2 [? [? ?]] _ IH];
      simpl in *; subst; done.
  Qed.

  Section transport.
    Variable (I : state Λ → state Λ → Prop) (O : val Λ → val Λ → Prop).
    Variable (Init : state Λ → Prop) (LowIn : state Λ → state Λ → Prop).
    Variable (LowV : val Λ → val Λ → Prop).

    (** Admissible initial states are related to themselves by the
        refinement's initial-state relation. *)
    Hypothesis Init_I : ∀ σ, Init σ → I σ σ.
    (** Low-equivalence of results is closed under the refinement's
        observation relation on both sides. *)
    Hypothesis LowV_O : ∀ vt1 vs1 vt2 vs2,
      O vt1 vs1 → O vt2 vs2 → LowV vs1 vs2 → LowV vt1 vt2.

    Lemma prog_ref_terminates p_t p_s σ v_t t_t :
      prog_ref I main u O p_t p_s → Init σ →
      safe p_s (of_call main u) σ →
      terminates p_t σ v_t t_t →
      ∃ v_s t_s, terminates p_s σ v_s t_s ∧ O v_t v_s ∧ TraceRel t_t t_s.
    Proof using Init_I LowV_O.
      intros Href Hinit Hsafe (J & T & σ' & Hsteps).
      destruct (Href σ σ (Init_I σ Hinit) Hsafe) as (_ & Hconv & _).
      destruct (Hconv _ _ _ _ _ Hsteps)
        as (v_s & T_s & σ_s' & J_s & t_s & Hs & HO & Htr).
      exists v_s, t_s. split; [|done]. by exists J_s, T_s, σ_s'.
    Qed.

    Theorem prog_ref_preserves_NI_ti p_t p_s :
      prog_ref I main u O p_t p_s →
      (∀ σ, Init σ → safe p_s (of_call main u) σ) →
      NI_ti Init LowIn LowV p_s → NI_ti Init LowIn LowV p_t.
    Proof using Init_I LowV_O.
      intros Href Hsafe Hni σ1 σ2 Hi1 Hi2 Hlow v1 t1 v2 t2 Ht1 Ht2.
      destruct (prog_ref_terminates _ _ _ _ _ Href Hi1 (Hsafe _ Hi1) Ht1)
        as (s1 & r1 & Hs1 & HO1 & Htr1).
      destruct (prog_ref_terminates _ _ _ _ _ Href Hi2 (Hsafe _ Hi2) Ht2)
        as (s2 & r2 & Hs2 & HO2 & Htr2).
      destruct (Hni σ1 σ2 Hi1 Hi2 Hlow s1 r1 s2 r2 Hs1 Hs2) as [HV Htr].
      split; first by eapply LowV_O.
      apply TraceRel_eq in Htr1, Htr2, Htr. subst.
      apply trace_rel_reflexive.
    Qed.

    Theorem prog_ref_preserves_NI_ts p_t p_s :
      prog_ref I main u O p_t p_s →
      (∀ σ, Init σ → safe p_s (of_call main u) σ) →
      NI_ts Init LowIn LowV p_s → NI_ts Init LowIn LowV p_t.
    Proof using Init_I LowV_O.
      intros Href Hsafe [Hni Hterm]. split.
      { by eapply prog_ref_preserves_NI_ti. }
      intros σ1 σ2 Hi1 Hi2 Hlow (v1 & t1 & Ht1) Hdiv.
      destruct (prog_ref_terminates _ _ _ _ _ Href Hi1 (Hsafe _ Hi1) Ht1)
        as (s1 & r1 & Hs1 & _ & _).
      destruct (Href σ2 σ2 (Init_I σ2 Hi2) (Hsafe _ Hi2)) as (Hdiv_ref & _ & _).
      eapply (Hterm σ1 σ2 Hi1 Hi2 Hlow); [by exists s1, r1 | by apply Hdiv_ref].
    Qed.
  End transport.
End ni.
