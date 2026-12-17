# Guarded adequacy migration (REVAL)

## Verified entry point

Use `fresh_log_rel_guarded_main_prog_ref` in
`formalization/theories/simulang/simple_inv/lang_core.v` for
REVAL-restricted full behavioral refinement:

- Starts from `log_rel` and an ordinary initial-state relation, not
  caller-owned `state_interp` / `isat` resources.
- The initializer allocates `freshGS` and exports the *matching*
  `simG` with a proved equality; the fairness theorem is instantiated
  with this fresh instance **after** `End specs`.
- Proves target safety, target termination with matching source
  return/observable trace, and target fair divergence implying source
  fair divergence, without a numerical stuttering rank.
- Requires the explicit REVAL restrictions: target
  `program_well_formed`, syntactic absence of `Fork`/`AllocN`/`FreeN`
  in the source program (`prog_no_alloc`), initial `program_state`,
  tracked-region closure, and `loc_free` external-return closure.
  The current initializer also retains its original `simpleGS` and
  `simpleGpreS` typeclass parameters.

## Fork freedom (fixed)

Earlier versions assumed
`∀ e σ e' σ' efs eo, prim_step p e σ e' σ' efs eo → efs = []`.
That premise is **unsatisfiable**: `ForkS` is a base step of every
SimuLang program, so every theorem carrying it was vacuously true.
Fork freedom is now stated for *reachable* threads only
(`reachable_nofork` in `simulation/fairness.v`) and derived from
syntax: `expr_no_alloc` excludes `Fork`, is preserved by every step
(`expr_no_alloc_prim_step`), and gives `reachable_nofork`
(`no_alloc_reachable_nofork`). The main theorems no longer take a
separate no-fork premise. `simple_inv/examples/reval_nonvacuity.v`
instantiates `preservation_of_respecting_the_specs` on a concrete
program, discharging every premise except the abstract external ABI,
so a contradictory premise would break the build.

## Postconditions see the return value

The postcondition of `respecting_the_specs` has type
`val → state → Prop`: the halting clause is
`∀ v, hl_halted e = Some v → Q v m'`. Accordingly
`build_target_specification Q_s v_t t` is
`∃ v_s s, obs_val v_t v_s ∧ equivalence s t ∧ Q_s v_s s`; the
target return value is related to the source one by `obs_val`
(equal up to pointer values), which the guarded convergence lemma
already provides. The paper's Def. 3 binds `v` in the halting case
but does not pass it to `Q`.

## Legacy boundary

`sheapGS_legacyExternalEqGS` in `primitive_laws.v` has two
unproved obligations. They correspond to **unconditional**
`ext_rel_value_eq` (false for relocated pointers) and
`ext_rel_refl` (false for arbitrary unallocated pointers).

The legacy dictionary is **not registered globally**: it is defined
as a `Local Program Instance` and explicitly re-enabled only by
`simple_inv/adequacy_extn.v`. This isolates accidental use via
typeclass search; it **does not make old theorems sound**.

`Print Assumptions log_rel_adequacy_main` explicitly reports
`sheapGS_legacyExternalEqGS_obligation_1` and `_2`, whereas
`Print Assumptions fresh_log_rel_guarded_main_prog_ref` does not.
The latter still uses the abstract external-return relation
`after_external` and the library's constructive indefinite
description principle. External calls are not assumed to be
deterministic: corresponding source and target calls are related by
receiving the same return value (`EvRel`), which the simulation
enforces.

## Existing consumers and migration constraints

| Consumer | Current interface | Obstacle to direct REVAL migration |
| --- | --- | --- |
| `simple_inv/adequacy_extn.v` | `log_rel_adequacy_main` → unrestricted `ctx_ref_main` | Does not require fork freedom, region or external ABI restrictions |
| `simple_inv/examples/paper.v` | Five `ctx_ref_main` proofs via legacy theorem | Examples use runtime allocation, excluded by current `expr_no_alloc` boundary |
| `simple_inv/examples/reorder_malloc.v` | `alloc2_reorder_ctx` via legacy theorem | Allocates relocated pointers and passes them to an external continuation |
| `simulang/gen_adequacy_extn.v` | `simplang_adequacy` → `slsls_adequacy` | Generic closed-simulation adequacy demands unconditional legacy laws |

Do **not** replace an unrestricted `ctx_ref_main` claim by a
REVAL-restricted `prog_ref` and pretend the old theorem survived
unchanged. Existing example *logical relation* proofs are separate
from the old contextual-adequacy implications.

## Next safe migration

1. Keep the admit-free REVAL end-to-end theorem as the maintained
   result for the safety-critical compilation artifact.
2. For legacy dynamic-allocation examples, either prove a separate
   guarded theorem allowing allocation and a location-aware external
   ABI, or weaken the advertised contextual theorem to precisely
   restricted contexts with a proved boundary.
3. Remove the two legacy obligations only after every remaining
   `slsls_adequacy` / `log_rel_adequacy_main` dependent theorem
   has a validated replacement (or is explicitly retired).
