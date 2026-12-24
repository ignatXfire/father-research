# FATHER Lean probes

This directory is a Lean 4.35.0 workspace copied from the author's FATHER research project. It contains the small trusted-core candidates, a minimal lambda-style term language, finite experiments, probability helpers, and executables/tests.

**Build status in this public snapshot: verified on 24 December 2026.** `lake build` completed (28 jobs, 3 non-fatal warnings); the core test targets and the reuse experiment passed. See `../../publication/VALIDATION.md` for exact commands, counts, warnings, and what was not run.

## Requirements

- Lean 4.35.0, pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`). The easiest setup is usually `elan`: install it, then run `lake` in this directory; `elan` reads `lean-toolchain`.
- A C compiler for the `pure_bootstrap` target is supplied by Lean's toolchain through `lakefile.lean`.
- No external Lake packages are listed in `lake-manifest.json`.

If `lake` is not on `PATH`, install Lean/elan for your user first and open a new terminal. Network access is only needed for the initial toolchain installation; the package itself declares no remote dependencies.

## Quick check

From this directory:

```powershell
lake build
lake exe father_tests
lake exe father_lambda_tests
lake exe father_reuse_tests
lake exe father_reuse
```

Or from the repository root, run the helper:

```powershell
powershell -ExecutionPolicy Bypass -File .\replication\run-lean-probes.ps1
```

The helper writes output to `replication/logs/<timestamp>/` (git-ignored) and prints a summary. It does not modify the core or source files.

## What the useful targets are

| Target | What it does |
|---|---|
| `father` | 32×32 finite baseline experiment (`Main.lean` → `Father.Experiment.run`). |
| `father_tests` | Finite evidence-update checks (`Tests.lean`). |
| `father_lambda_tests` | Minimal lambda-term checks (`LambdaTests.lean`). |
| `father_evidence` | Runs finite evidence-to-belief transitions (`EvidenceMain.lean`). |
| `father_composition_tests`, `father_composition` | Composition experiment and checks. |
| `father_bounded_tests`, `father_dag_tests`, `father_reuse_tests` | Bounded enumeration, DAG equivalence, and reuse checks. |
| `father_reuse` | Structural-reuse experiment; prints JSONL. |
| `father_experience_tests`, `father_continuous` | Multi-context experience checks and runtime. |
| `father_kernel`, `father_full_kernel`, `father_paged_kernel`, `father_opaque_kernel`, `father_stream_kernel` | Kernel executables (research layer). |

## Trust boundary

- `father/Core/` is the small trusted-core candidate. Treat changes there as claims that need proof, tests, and justification.
- `father/Language/` contains the minimal term language and DAG machinery. The term language is part of the core-adjacent foundation; DAG/search/reuse code is research layer.
- `Search/`, `Experiment/`, `Probability/`, `World/`, `Inference/`, `Experience/`, and `Continuous/` are replaceable research layers.
- Do not add `sorry`, `admit`, new `axiom`, or `unsafe` to make a proof pass. See `docs/PRINCIPLES.md` and `docs/source-ru/PROOF_POLICY.md`.
- Do not expand the trusted core merely to make a test green. A failed proof can reveal a real contradiction in the claim.

## Reading order

1. `../../RESEARCH.md` — the research question and method.
2. `../../docs/PRINCIPLES.md` — observation/state/claim/reality, provenance, goal-neutrality, trust boundary.
3. `../../docs/PROBES.md` — map of folders and targets.
4. `father/Core/EvidenceUpdate.lean`, `father/Core/GoalNeutral.lean`, `father/Core/Provenance.lean` — small core files.
5. `Tests.lean`, `LambdaTests.lean`, `ReuseTests.lean` — concrete checks.
6. `../../CLAIMS.md` — what each check does and does not support.

## Notes

- Some source comments and source notes are in Russian; public overview documents are in English.
- The workspace is research code. It is not a supported library, not a sandbox, and not a production system.
- If a command fails, keep the full output and report it in an issue or in `publication/VALIDATION.md`; do not silently edit expectations.
