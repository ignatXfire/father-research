# Claim-to-evidence map

This table separates what the repository contains, what was **verified in this snapshot on 24 December 2026**, what earlier local runs reported, and what is **not** established. Each row names a command or a boundary so a reader can check it.

Status legend:

- **Verified in this snapshot** — a fresh local run of the exact public files produced the stated result; see [`publication/VALIDATION.md`](publication/VALIDATION.md).
- **Code present** — source exists; a specific behavior is not individually tested.
- **Historical only** — reported earlier; not reproducible from this snapshot.
- **Not claimed** — should not be inferred.

| ID | Claim | Where | How to test | Status / boundary |
|---|---|---|---|---|
| C01 | FATHER asks how a finite process can discover the limits of its own representations and verification methods and revise them. | `RESEARCH.md` | Conceptual; no executable test | Research question, not a result. |
| C02 | No final architecture is assumed; even whether a fixed goal `E` is necessary is open. | `RESEARCH.md`, `LIMITATIONS.md` | Conceptual | Explicit limitation. |
| C03 | The Lean package separates a small trusted core from replaceable search/experiment layers. | `probes/lean-core/father/Core/` vs. `Search/`, `Experiment/`, `World/`, `Probability/` | Read `docs/PRINCIPLES.md`, `docs/PROBES.md`, `docs/source-ru/TRUST_BOUNDARY.md` | Code present; organizational/design claim, not a proof of safety. |
| C04 | The trusted core has no `sorry`, `admit`, new `axiom`, `unsafe`, or `Float` as a fundamental source. | `probes/lean-core/father/Core/` | Scan for those tokens; `lake build` | **Verified in this snapshot:** token scan found 0 matches in `Core/`; `lake build` passed (28 jobs). |
| C05 | The lambda-style term language has executable checks for closed terms, substitution, fuel bounds, codec round-trips, Church encodings, and capture avoidance. | `probes/lean-core/LambdaTests.lean`, `father/Kernel.lean`, `father/Language/Term*.lean` | `lake exe father_lambda_tests` | **Verified in this snapshot:** `LAMBDA_TESTS_PASSED 26` (exit 0). |
| C06 | The finite evidence-update layer has checks for explicit masses, conditional updates, duplicate/alias replay, provenance, derived information, unknown dependencies, payload conflicts, zero-likelihood cases, and no forced tie-breaking. | `probes/lean-core/Tests.lean`, `father/Experiment/Evidence.lean` | `lake exe father_tests` | **Verified in this snapshot:** `ALL 19 EVIDENCE TESTS PASSED` (exit 0). |
| C07 | The 32×32 baseline searches a finite candidate pool and ranks short programs by description + residual cost. | `probes/lean-core/Father.lean`, `father/World/Grid.lean`, `father/Experiment/Run.lean` | `lake exe father` | **Verified in this snapshot:** completes with `best discovered program: Father.Language.Expr.rotate 7`, `total cost: 9`, and the causal-ambiguity check. **Not** a general world-discovery result. |
| C08 | A finite DAG evaluator is extensionally equivalent to expanding the DAG; bounded enumeration, DAG codec, and reuse checks pass. | `probes/lean-core/father/Language/DAG.lean`, `father/Language/DAGJson.lean`, `father/Experiment/Reuse.lean`, `BoundedTests.lean`, `DAGTests.lean`, `ReuseTests.lean` | `lake exe father_bounded_tests`, `lake exe father_dag_tests`, `lake exe father_reuse_tests` | **Verified in this snapshot:** bounded 9, DAG 12, reuse 15 checks passed; `CODEC_DOMAIN programs=148 ... tree_bytes=3504 dag_bytes=1766`. The earlier local "76 tests" figure referred to a broader historical suite and is superseded by these fresh counts. |
| C09 | In one finite structural-reuse experiment, a shared fragment is extracted from two tasks and reused in a third; one tagged-JSON description shrinks from 464 to 200 bytes. | `probes/lean-core/father/Experiment/Reuse.lean`, `father/Search/Reuse.lean`, `father/Language/DAGJson.lean` | `lake exe father_reuse` | **Verified in this snapshot:** 464 → 200 bytes; 932 separate hypotheses; 106 joint rows; 10 holdout records (20 predictions) with residuals `[0,0]`; final status `PASSED`. **No search speedup:** 876,139 ticks with library vs 874,332 without. Unrelated control rejected sharing (305 vs 327). Masks/atoms fixed in advance. Not a general compression or intelligence result. |
| C10 | Belief alternatives with equal support are not forcibly merged; sharing is rejected when the dictionary costs more; syntax twins can remain distinct. | `probes/lean-core/father/Search/Reuse.lean`, `father/Language/SemanticIdentity.lean`, `docs/source-ru/FORMAL_CLAIMS.md` | `lake exe father_reuse_tests`, `lake exe father_reuse` | **Verified in this snapshot** for the finite reuse run and tests listed above. |
| C11 | Provenance handling keeps repeated external inputs and derived computations from automatically counting as new independent evidence; pending cases are retained. | `probes/lean-core/father/Core/Provenance.lean`, `father/Core/EvidenceUpdate.lean`, `Tests.lean`, `father/Experiment/Reuse.lean` | `lake exe father_tests`, `lake exe father_reuse` | **Verified in this snapshot** for the tested finite cases, including provenance-negative records (`conflict_preserved`, `derived_preserved`, `impossible_preserved`, `unknown_preserved` all true). Does not establish that every possible live system enforces this everywhere. |
| C12 | The core is goal-neutral: the same belief state can be compatible with opposite action policies. | `probes/lean-core/father/Core/GoalNeutral.lean`, `docs/source-ru/FORMAL_CLAIMS.md` | Compiled in `lake build`; inspect the theorem in `GoalNeutral.lean` | Code present and compiled; this is a formal property of the core, not a theory of how goals arise. |
| C13 | The finite probabilistic core updates over a stated model and retains pending/unknown cases. | `probes/lean-core/father/Core/EvidenceUpdate.lean`, `father/Experiment/Evidence.lean` | `lake exe father_tests` | **Verified in this snapshot** via the 19 evidence checks. `lake exe father_evidence` was not separately run in the validation pass. The general learning loop and universal prior are **not** claimed. |
| C14 | Composition and multi-context experience probes have executable checks. | `probes/lean-core/father/Experiment/Composition.lean`, `father/Continuous/Runtime.lean`, `CompositionTests.lean`, `ExperienceTests.lean` | `lake exe father_composition_tests`, `lake exe father_experience_tests` | **Verified in this snapshot:** composition 21 checks passed; experience 32 checks passed. The long-running `father_composition` / `father_continuous` main programs were not part of the validation pass. |
| C15 | Earlier local work also included a Rust/SQLite host and real-file intake. | Historical only | Not reproducible from this snapshot | **Not included** in v0.1. A later local audit reported runtime checks; treat as historical and unverified here. |
| C16 | A proof-of-work specialization gave a negative result: no valid block or demonstrated speedup in recorded runs. | Historical only | Not reproducible from this snapshot | **Not included**; reported in `publication/HISTORICAL_RESULTS.md`; not evidence about all future work. |
| C17 | The system is AGI, has general intelligence, or has demonstrated recursive self-improvement. | — | — | **Not claimed.** Explicitly outside the evidence. |
| C18 | The author personally hand-wrote all code. | — | — | **Not claimed.** Implementation was AI-assisted under the author's direction (`AUTHORS.md`). |

## Validation summary

- **Build:** `lake build` passed (28 jobs); 3 non-fatal warnings (two unused `simp` arguments in `Core/Update.lean`; one `String.mk` deprecation in `World/Grid.lean`).
- **Tests:** evidence 19, lambda 26, reuse 15, bounded 9, DAG 12, composition 21, experience 32 — all exit 0.
- **Experiment:** structural reuse restored 464 → 200 bytes, 932 separate hypotheses, 106 joint rows, no search win, rejected unrelated sharing, final `PASSED`.
- **Not run:** kernel/streaming executables, `father_evidence` standalone, `father_composition`/`father_continuous` runtime mains, the Rust/SQLite host, the proof-of-work branch.
- Exact environment and output details: [`publication/VALIDATION.md`](publication/VALIDATION.md).

## What would change a status

- An independent reproduction or a counterexample.
- A claim without a command, file, and stated boundary stays a hypothesis, not evidence.
