# Map of the old Lean probes

Everything under `probes/lean-core/` is a Lean 4.35.0 workspace from an
earlier FATHER architecture (old version). It has no external Lake
packages beyond Lean itself (see `lake-manifest.json`). Some source
comments are in Russian; the public overview documents are in English.

## Trusted core

| Path | Contents | Status |
|---|---|---|
| `father/Core/Types.lean` | Basic types used by the core. | Trusted-core candidate |
| `father/Core/Provenance.lean` | Provenance identities and ledger helpers. | Trusted-core candidate |
| `father/Core/Update.lean` | Ordinary multiplicative update definitions. | Trusted-core candidate |
| `father/Core/Simplicity.lean` | Simplicity/description cost helpers. | Trusted-core candidate |
| `father/Core/EvidenceUpdate.lean` | Finite evidence update: canonical records, likelihood, states, pending cases. | Trusted-core candidate |
| `father/Core/GoalNeutral.lean` | A formal statement about this old core: the same belief can be compatible with opposite actions. This is a property of the old code, not a claim about FATHER's goals. | Trusted-core candidate (old version) |

The core is small by design. It is not a complete model of a mind and does not by itself choose what to compute next.

## Research layers

| Path | Contents |
|---|---|
| `father/Language/` | A minimal lambda-style `Term` language with codes and bounded execution, an earlier `Expr` language, and a typed `DAG` representation with JSON codec and semantic identity. |
| `father/Search/` | Finite enumerators, bounded search, composition, and reuse of shared fragments. |
| `father/Experiment/` | Entry points for the 32×32 world, finite evidence updates, composition experiments, and structural reuse. |
| `father/World/` | Finite test worlds and fixtures (grid, causality, composition, reuse). These are constructed experimental environments, not claims about the real world. |
| `father/Probability/` | Finite probability/coding machinery: canonical codes, Kraft-type bounds, semimeasures, certificates, paged/streaming helpers, and related lemmas. This is a research layer, not a universal prior. |
| `father/Inference/` | Finite replay and trace-table helpers for checking concrete executions. |
| `father/Experience/` | Deterministic experience state and support helpers used by continuous-world experiments. |
| `father/Continuous/` | Runtime for the multi-context continuous-world experiments. |

Kernel entry points (`father/Kernel.lean`, `PagedKernel.lean`, `OpaquePagedKernel.lean`, `StreamKernel.lean`, `UnifiedKernel.lean`) expose different bounded execution paths. They are part of the research layer; see `publication/HISTORICAL_RESULTS.md` for what earlier local runs reported and what was not reproduced here.

## Root-level executables and tests

All targets are defined in `probes/lean-core/lakefile.lean`. The most useful starting points:

| Target | Root | What it is for |
|---|---|---|
| `father` | `Father.lean` / `Main.lean` | 32×32 finite baseline experiment. |
| `father_tests` | `Tests.lean` | Evidence-update checks (19 checks; verified 24 Dec 2026). |
| `father_lambda_tests` | `LambdaTests.lean` | Lambda-term checks (26 checks; verified 24 Dec 2026). |
| `father_evidence` | `EvidenceMain.lean` | Prints finite evidence-to-belief transitions. |
| `father_composition_tests`, `father_composition` | `CompositionTests.lean`, `CompositionMain.lean` | Composition experiment and checks. |
| `father_bounded_tests`, `father_dag_tests`, `father_reuse_tests`, `father_reuse` | corresponding `*.lean` files | Bounded enumeration, DAG equivalence, reuse checks, and the reuse experiment JSONL. |
| `father_experience_tests`, `father_continuous` | `ExperienceTests.lean`, `ContinuousMain.lean` | Multi-context experience checks and runtime. |
| kernel targets | `*KernelMain.lean` | Bounded kernel executables. |

## What is not here

The Rust/SQLite host, Windows launcher, broker, private databases, raw conversations, and the FATHER-2037 scenario work are not part of this snapshot. See `LIMITATIONS.md` and `publication/SCOPE.md`.
