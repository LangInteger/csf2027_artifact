(** * Noninterference preservation for REVAL-verified SimuLang programs

    Instantiates [simulation/noninterference.v] with the admit-free
    guarded refinement [fresh_log_rel_guarded_main_prog_ref]: if the
    source program satisfies ∀∀ noninterference (termination-insensitive
    or termination-sensitive), so does the target.

    Secrets live in the initial global memory; [LowIn] is an arbitrary
    low-equivalence on initial states.  Observations are [main]'s return
    value, compared by any low-equivalence [LowV] that is closed under
    [obs_val], and the trace of external calls, compared exactly.

    Not covered:
    - final or intermediate memory as an observation channel.  Concurrent
      observers need it; [reval_guarded_ctx_convergence_main] only relates
      final global cells whose lock states agree, which is too weak to
      transport a memory low-equivalence;
    - pointer bits: [obs_val] relates any two pointers, so [LowV] must
      not distinguish pointers (see [LowV_obs_closed]). *)
From stdpp Require Import gmap.
From iris.proofmode Require Import proofmode.
From simuliris.simulation Require Import language fairness behavior_extn noninterference.
From simuliris.simulang Require Import lang wf behavior_extn.
From simuliris.simulang.simple_inv Require Import inv adequacy_extn lang_core.
From iris.prelude Require Import options.

Lemma obs_val_sym v1 v2 : obs_val v1 v2 → obs_val v2 v1.
Proof.
  revert v2. induction v1 as [[]| | |]; intros [[]| | |]; naive_solver.
Qed.

(** A result low-equivalence is admissible if it cannot see more than
    [obs_val] does on either side. *)
Definition LowV_obs_closed (LowV : val → val → Prop) : Prop :=
  ∀ vt1 vs1 vt2 vs2, obs_val vt1 vs1 → obs_val vt2 vs2 → LowV vs1 vs2 → LowV vt1 vt2.

(** [obs_val] itself ("equal up to pointer values") is admissible. *)
Lemma obs_val_obs_closed : LowV_obs_closed obs_val.
Proof.
  intros vt1 vs1 vt2 vs2 H1 H2 H.
  etrans; [exact H1|]. etrans; [exact H|]. by apply obs_val_sym.
Qed.

Section ni_simulang.
  Context `{!simpleGpreS Σ} `{!simpleGS Σ}.
  Variable (heap_by_uid : uobj_id → list loc).

  (** Admissible initial states: initialised globals without pointers,
      inside the uobj's region. *)
  Definition ni_init (uid : uobj_id) (σ : state) : Prop :=
    ∃ gs, map_Forall (λ _ v, val_wf v) gs ∧ σ = state_init gs ∧
      program_state heap_by_uid uid σ.

  Context (e_s e_t : expr) (x : string) (p : prog) (uid : uobj_id).
  Let p_t := <["main":=(x,e_t)]> p.
  Let p_s := <["main":=(x,e_s)]> p.

  (** The premises of the admit-free refinement theorem. *)
  Hypothesis Hpwf : map_Forall (λ _ '(arg, body),
      expr_wf body ∧ free_vars body ⊆ {[arg]}) p.
  Hypothesis Hfree : free_vars e_t ∪ free_vars e_s ⊆ {[x]}.
  Hypothesis Hlog : ∀ `{!simpleGS Σ}, ⊢ log_rel e_t e_s.
  Hypothesis Habi : ∀ f arg ret, loc_free arg → after_external ret f arg → loc_free ret.
  Hypothesis Hnoalloc_s : prog_no_alloc p_s.
  Hypothesis Hadd : ∀ l k, In l (heap_by_uid uid) → In (l +ₗ k) (heap_by_uid uid).
  Hypothesis Hwf_t : program_well_formed heap_by_uid heap_by_uid uid p_t
      (language.of_call "main" #()).
  (** The source is safe from every admissible initial state. *)
  Hypothesis Hsafe_s : ∀ σ, ni_init uid σ → safe p_s (language.of_call "main" #()) σ.

  (** The refinement's initial-state relation. *)
  Definition ni_I (σ_t σ_s : state) : Prop :=
    init_state σ_t σ_s ∧ program_state heap_by_uid uid σ_t.

  Lemma ni_prog_ref :
    @simuliris.simulation.behavior_extn.prog_ref simp_lang
      ni_I "main" #() obs_val p_t p_s.
  Proof using All.
    eapply (fresh_log_rel_guarded_main_prog_ref heap_by_uid (λ _, None) ∅ ∅ ∅);
      eauto.
  Qed.

  Lemma ni_init_I σ :
    ni_init uid σ → ni_I σ σ.
  Proof. intros (gs & Hwf & -> & Hps). split; [by exists gs|done]. Qed.

  Theorem reval_preserves_NI_ti LowIn LowV :
    LowV_obs_closed LowV →
    NI_ti "main" #() (ni_init uid) LowIn LowV p_s →
    NI_ti "main" #() (ni_init uid) LowIn LowV p_t.
  Proof using All.
    intros HLowV.
    eapply (prog_ref_preserves_NI_ti _ _ ni_I obs_val); [exact ni_init_I|exact HLowV| |].
    - exact ni_prog_ref.
    - exact Hsafe_s.
  Qed.

  Theorem reval_preserves_NI_ts LowIn LowV :
    LowV_obs_closed LowV →
    NI_ts "main" #() (ni_init uid) LowIn LowV p_s →
    NI_ts "main" #() (ni_init uid) LowIn LowV p_t.
  Proof using All.
    intros HLowV.
    eapply (prog_ref_preserves_NI_ts _ _ ni_I obs_val); [exact ni_init_I|exact HLowV| |].
    - exact ni_prog_ref.
    - exact Hsafe_s.
  Qed.

  (** The canonical instance: results are compared up to pointer values. *)
  Corollary reval_preserves_NI_ts_obs LowIn :
    NI_ts "main" #() (ni_init uid) LowIn obs_val p_s →
    NI_ts "main" #() (ni_init uid) LowIn obs_val p_t.
  Proof using All. apply reval_preserves_NI_ts, obs_val_obs_closed. Qed.
End ni_simulang.
