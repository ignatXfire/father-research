# Claim map for the old Lean snapshot

This repository contains early Lean 4 probes from an earlier FATHER
architecture — an old version, not the current FATHER design or its
definition. This file records what those probes contain and what was
verified in that old snapshot on 24 December 2026. It is not a description
of the current FATHER programme.

Status legend:

- **Verified in this old snapshot** — a fresh local run of these files
  produced the stated result; see [`publication/VALIDATION.md`](publication/VALIDATION.md).
- **Code present** — source exists; a specific behavior is not individually tested.
- **Historical only** — reported earlier; not reproducible from this snapshot.
- **Not claimed** — should not be inferred.

| ID | Claim about the old Lean snapshot | Where | How to test | Status / boundary |
|---|---|---|---|---|
| C01 | The Lean package separates a small trusted core from replaceable search/experiment layers. | `probes/lean-core/father/Core/` vs. `Search/`, `Experiment/`, `World/`, `Probability/` | Inspect the source tree | Code present; organizational/design claim about this old snapshot, not a proof of safety. |
| C02 | The trusted core has no `sorry`, `admit`, new `axiom`, `unsafe`, or `Float` as a fundamental source. | `probes/lean-core/father/Core/` | Scan for those tokens; `lake build` | **Verified for this old snapshot:** token scan found 0 matches in `Core/`; `lake build` passed (28 jobs). |
| C03 | The lambda-style term language has executable checks for closed terms, substitution, fuel bounds, codec round-trips, Church encodings, and capture avoidance. | `probes/lean-core/LambdaTests.lean`, `father/Kernel.lean`, `father/Language/Term*.lean` | `lake exe father_lambda_tests` | **Verified for this old snapshot:** `LAMBDA_TESTS_PASSED 26` (exit 0). |
| C04 | The finite evidence-update layer has checks for explicit masses, conditional updates, duplicate/alias replay, provenance, derived information, unknown dependencies, payload conflicts, zero-likelihood cases, and no forced tie-breaking. | `probes/lean-core/Tests.lean`, `father/Experiment/Evidence.lean` | `lake exe father_tests` | **Verified for this old snapshot:** `ALL 19 EVIDENCE TESTS PASSED` (exit 0). |
| C05 | The 32×32 baseline searches a finite candidate pool and ranks short programs by description + residual cost. | `probes/lean-core/Father.lean`, `father/World/Grid.lean`, `father/Experiment/Run.lean` | `lake exe father` | **Verified for this old snapshot:** completes with `best discovered program: Father.Language.Expr.rotate 7`, `total cost: 9`, and the causal-ambiguity check. Not a general world-discovery result. |
| C06 | A finite DAG evaluator is extensionally equivalent to expanding the DAG; bounded enumeration, DAG codec, and reuse checks pass. | `probes/lean-core/father/Language/DAG.lean`, `father/Language/DAGJson.lean`, `father/Experiment/Reuse.lean`, `BoundedTests.lean`, `DAGTests.lean`, `ReuseTests.lean` | `lake exe father_bounded_tests`, `lake exe father_dag_tests`, `lake exe father_reuse_tests` | **Verified for this old snapshot:** bounded 9, DAG 12, reuse 15 checks passed; `CODEC_DOMAIN programs=148 ... tree_bytes=3504 dag_bytes=1766`. |
| C07 | In one finite structural-reuse experiment, a shared fragment is extracted from two tasks and reused in a third; one tagged-JSON description shrinks from 464 to 200 bytes. | `probes/lean-core/father/Experiment/Reuse.lean`, `father/Search/Reuse.lean`, `father/Language/DAGJson.lean` | `lake exe father_reuse` | **Verified for this old snapshot:** 464 → 200 bytes; 932 separate hypotheses; 106 joint rows; 10 holdout records (20 predictions) with residuals `[0,0]`; final status `PASSED`. No search speedup: 876,139 ticks with library vs 874,332 without. Unrelated control rejected sharing (305 vs 327). Masks/atoms fixed in advance. Not a general compression or intelligence result. |
| C08 | Belief alternatives with equal support are not forcibly merged; sharing is rejected when the dictionary costs more; syntax twins can remain distinct. | `probes/lean-core/father/Search/Reuse.lean`, `father/Language/SemanticIdentity.lean` | `lake exe father_reuse_tests`, `lake exe father_reuse` | **Verified for this old snapshot** for the finite reuse run and tests listed above. |
| C09 | Provenance handling keeps repeated external inputs and derived computations from automatically counting as new independent evidence; pending cases are retained. | `probes/lean-core/father/Core/Provenance.lean`, `father/Core/EvidenceUpdate.lean`, `Tests.lean`, `father/Experiment/Reuse.lean` | `lake exe father_tests`, `lake exe father_reuse` | **Verified for this old snapshot** for the tested finite cases, including provenance-negative records (`conflict_preserved`, `derived_preserved`, `impossible_preserved`, `unknown_preserved` all true). Does not establish that every possible live system enforces this everywhere. |
| C10 | The old Lean core contains a formal `GoalNeutral` file stating that the same belief state can be compatible with opposite actions. | `probes/lean-core/father/Core/GoalNeutral.lean` | Compiled in `lake build`; inspect the file | Code present and compiled; a property of this old core, not a definition of FATHER and not a claim about FATHER's goals. |
| C11 | The finite probabilistic core updates over a stated model and retains pending/unknown cases. | `probes/lean-core/father/Core/EvidenceUpdate.lean`, `father/Experiment/Evidence.lean` | `lake exe father_tests` | **Verified for this old snapshot** via the 19 evidence checks. The general learning loop and universal prior are not claimed. |
| C12 | Composition and multi-context experience probes have executable checks. | `probes/lean-core/father/Experiment/Composition.lean`, `father/Continuous/Runtime.lean`, `CompositionTests.lean`, `ExperienceTests.lean` | `lake exe father_composition_tests`, `lake exe father_experience_tests` | **Verified for this old snapshot:** composition 21 checks passed; experience 32 checks passed. The long-running `father_composition` and `father_continuous` main programs were not part of the validation pass. |
| C13 | Earlier local work also included a Rust/SQLite host and real-file intake. | Historical only | Not reproducible from this snapshot | **Not included** in this old snapshot. Treat as historical and unverified here. |
| C14 | A proof-of-work specialization gave a negative result: no valid block or demonstrated speedup in recorded runs. | Historical only | Not reproducible from this snapshot | **Not included**; reported in `publication/HISTORICAL_RESULTS.md`; not evidence about all future work. |

The old snapshot is not AGI, not a finished FATHER system, and not a
demonstration of recursive self-improvement. The old snapshot is not
claimed to be the current architecture; the current formulation is in
[`README.md`](README.md) and [`RESEARCH.md`](RESEARCH.md).

## Validation summary

- **Build:** `lake build` passed (28 jobs); 3 non-fatal warnings (two
  unused `simp` arguments in `Core/Update.lean`; one `String.mk`
  deprecation in `World/Grid.lean`).
- **Tests:** evidence 19, lambda 26, reuse 15, bounded 9, DAG 12,
  composition 21, experience 32 — all exit 0.
- **Experiment:** structural reuse restored 464 → 200 bytes, 932 separate
  hypotheses, 106 joint rows, no search win, rejected unrelated sharing,
  final `PASSED`.
- **Not run:** kernel/streaming executables, `father_evidence` standalone,
  `father_composition` and `father_continuous` runtime mains, the
  Rust/SQLite host, the proof-of-work branch.
- Exact environment and output details: [`publication/VALIDATION.md`](publication/VALIDATION.md).
