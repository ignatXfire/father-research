# Historical local results (October 2026)

**Status: historical local reports (October 2026), supplemented by fresh validation of this public snapshot on 24 December 2026.**

The fresh run is recorded in [`VALIDATION.md`](VALIDATION.md): it verifies the build and the listed test counts, reproduces the 464 → 200 byte reuse result with no search speedup, and confirms the 32×32 baseline output. Everything below remains a historical summary and is not a certificate for targets that were not rerun.

These results come from local FATHER working reports dated 17–26 October 2026. They are included to make the provenance of claims visible. The original local logs and raw report are not included in v0.1. Where this summary and a fresh run disagree, the fresh run wins.

## 1. Evidence transition and 32×32 baseline (18 October 2026)

The local report stated that, on Lean 4.35.0, the project built and that the finite evidence transition passed its tests. The public test file `probes/lean-core/Tests.lean` contains 19 named checks covering explicit masses, conditional updates, replay/alias handling, derived information, unknown dependencies, payload conflicts, impossible observations, equal hypotheses, zero-model mass, and rejection of an all-zero prior. `LambdaTests.lean` contains 26 checks for the minimal lambda-term language.

The 32×32 experiment is a finite test world with flat 1024-bit inputs. The system is not given the concept “image”; it searches a finite pool of short programs and ranks them by description cost plus unexplained residual. The local report expected `rotate 7` among the fixed candidates. **This is a controlled finite experiment, not evidence of general world discovery.**

## 2. Composition and structural reuse (18 October 2026)

The local report stated that composition experiments and the structural-reuse stage ran on Lean 4.35.0. For the reuse stage it reported:

- 76 tests passed and a dependency audit covered 96 declarations;
- a shared fragment (`rotate3; xorMaskA`) was extracted from explanations of two tasks and reused in a third;
- one tagged-JSON description shrank from **464 to 200 bytes** with the dictionary and references;
- all 20 checked predictions on new inputs for the minimal records were correct;
- in an unrelated-task control, sharing was rejected (327 vs 305 bytes);
- equal belief alternatives were retained (932 hypotheses remained separate; 106 joint outcome rows are exact table storage, not a merger of laws);
- **no search speedup was found**: reported search visits were 876,139 ticks with the library versus 874,332 without it.

Boundaries stated in the local report: masks/atoms were fixed in advance, not discovered from a general world; the codec round-trip was tested only on finite cases; memoization and primitive-computation savings were absent; the byte reduction is not a posterior, reward, or evidence of intelligence.

## 3. Real-file intake and runtime audit (25–26 October 2026)

Later local work used a separate Rust/SQLite host and Windows launcher. That host is **not included** in this snapshot. The local audit reported, among other things:

- 13 Rust tests, 13 native Windows checks, and 14 earlier end-to-end checks passing on the final local executable;
- a small real-file corpus of 15,678 bytes and 247 observations;
- recovered state after pause/restart, with raw bytes and provenance retained;
- in 246 checks of the next portion, selected frequency components won on the formatted record but lost on the original content bits;
- no evidence that the system understood file contents, and **zero autonomous external actions**.

Those are historical engineering results about a private host, not properties of `probes/lean-core/` and not evidence of general intelligence.

## 4. Proof-of-work specialization (October 2026)

A separate specialization was documented in the author's local archive. The archived report records, for example:

- one stage: about 600 cycles, 304 records, zero newly found SHA-256 updates, `BTC=0`;
- a later snapshot: 16 receipts, 5 candidates, 77 CPU-minutes, `BTC=0`;
- no demonstrated cryptographic speedup.

The code and data for this branch are **not included** in v0.1. The result is kept as a negative result: activity and internal structure do not by themselves produce an external valid outcome.

## 5. What remains unverified

Everything in this file, for the exact public snapshot, until `VALIDATION.md` contains a fresh run. In particular:

- whether the Lean package builds from a clean checkout;
- whether the tests and experiments produce the outputs summarized above;
- whether the reported counts match the current files;
- whether any later local changes introduced a regression.
