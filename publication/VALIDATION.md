# Fresh validation record

**Status: PASSED for the commands listed below (24 December 2026).**

This validation applies to the old Lean workspace files, which are unchanged in this snapshot. The README/RESEARCH/CLAIMS wording was updated on 26 December 2026 to identify this repository correctly as an old version and to state the current formulation of FATHER.

This record covers the exact files in the old Lean snapshot. Logs were produced locally; raw logs contain machine-specific paths and are not included in the public repository. The results below are a faithful summary; the full raw logs are retained by the author.

## Environment

- Date (UTC): 2026-12-24, run started 20:27:23 UTC
- Operating system: Windows 10 Pro, version 10.0.19045, x64
- Lean version: `Lean 4.35.0` (`lake --version`: `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)`)
- Snapshot identifier: public snapshot v0.1; initial publish commit `f0dea645abb0f1c1eed66f4400a044fc66effda5`; per-file SHA-256 values are recorded in `PUBLIC_MANIFEST.json`.
- Run by: Ignat Makharynskyi (local machine; validation run executed by an AI agent under his instruction)

## Commands and results

All commands were run from `probes/lean-core/`.

| Command | Exit code | Actual result |
|---|---:|---|
| `lake --version` | 0 | `Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)` |
| `lake build` | 0 | `Build completed successfully (28 jobs).` Three non-fatal warnings: two unused `simp` arguments in `Father/Core/Update.lean` (lines 22 and 35), one deprecation of `String.mk` in `Father/World/Grid.lean` (line 51). |
| `lake exe father_tests` | 0 | `ALL 19 EVIDENCE TESTS PASSED` |
| `lake exe father_lambda_tests` | 0 | `LAMBDA_TESTS_PASSED 26` |
| `lake exe father_reuse_tests` | 0 | `ALL 15 REUSE TESTS PASSED` |
| `lake exe father_reuse` | 0 | 85 JSON records; final record: `{"confirmed_holdout":true,"kind":"result","scope":"bounded grammar; actual shared composite across three task programs; no intelligence or CPU-saving claim","status":"PASSED"}`. See reproduction details below. |
| `lake exe father` | 0 | `best discovered program: Father.Language.Expr.rotate 7`; `total cost: 9`; causal ambiguity check printed as expected. |
| `lake exe father_bounded_tests` (extra) | 0 | `ALL 9 BOUNDED TESTS PASSED` |
| `lake exe father_dag_tests` (extra) | 0 | `ALL 12 DAG TESTS PASSED`; `CODEC_DOMAIN programs=148 nodes=148 roots=148 tree_bytes=3504 dag_bytes=1766` |
| `lake exe father_composition_tests` (extra) | 0 | `ALL 21 COMPOSITION TESTS PASSED` |
| `lake exe father_experience_tests` (extra) | 0 | `EXPERIENCE_TESTS_PASSED 32` |

## Reproduction details for the structural-reuse run

The `father_reuse` run printed JSONL with 85 JSON objects. Key scalars from that run:

| Observation | Value |
|---|---|
| Baseline description bytes (`baseline_best_found_forest_bytes`) | **464** |
| DAG description bytes (`dag_bytes`) | **200** |
| Baseline AST nodes / DAG unique nodes | 15 / 9 |
| Hypotheses retained separately | 932 |
| Joint outcome rows (exact table storage, not merged laws) | 106 |
| Search work ticks, plain basis (`bounded_search`) | 874,332 |
| Search work ticks, library-augmented basis | 876,139 |
| Unrelated control: baseline bytes vs DAG bytes | 305 vs 327; sharing rejected (`adopted: false`) |
| Holdout score records | 10 records, each with residuals `[0, 0]` (20 predictions), `confirmed_holdout: true` |
| Provenance negative checks | `conflict_preserved: true`, `derived_preserved: true`, `impossible_preserved: true`, `unknown_preserved: true` |
| Controlled corruption | residual retained as `pending: true`, not forced to a candidate |
| Registry semantics control | syntax twins remain distinct; no new external events; class mass counted separately |

**Boundary:** the 464 → 200 byte reduction is a serialized-description result in a bounded grammar with fixed masks/atoms, not a search-speedup result, not a posterior, and not evidence of intelligence. Search ticks were slightly higher with the library.

## What this run does and does not establish

**Established for this snapshot:**

- The Lean package builds under Lean 4.35.0 with 28 build jobs and 3 non-fatal warnings.
- The listed test executables run and print the counts above.
- The `father_reuse` experiment reproduces the reported 464 → 200 byte reduction, 932 separate hypotheses, 106 joint rows, no search win, rejected unrelated sharing, and the final `PASSED` holdout record.
- The 32×32 baseline completes and prints `rotate 7` / total cost `9`.

**Not established:**

- No general intelligence, self-improving capability, or universal learning claim.
- Not every executable target in `lakefile.lean` was built or run. The kernel/streaming executables and `father_composition` / `father_continuous` main programs were not part of this validation run.
- No independent third-party reproduction has happened yet.
- The historical "76 tests" figure in earlier notes referred to a broader historical suite; the current fresh run counts are listed above and should be used instead.

## Reproduce it yourself

```powershell
cd probes/lean-core
lake build
lake exe father_tests
lake exe father_lambda_tests
lake exe father_reuse_tests
lake exe father_reuse
lake exe father
```

Or run `replication/run-lean-probes.ps1` / `replication/run-lean-probes.sh` from the repository root. After editing this file, run `replication/update-manifest.ps1` to refresh `PUBLIC_MANIFEST.json`.

## Sign-off

- Tested by: Ignat Makharynskyi (AI-assisted run under his instruction)
- Raw logs: retained locally by the author (not included because they contain machine paths)
- Initial publish commit: `f0dea645abb0f1c1eed66f4400a044fc66effda5` (2026-12-24)
