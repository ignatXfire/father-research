# Limitations and scope of FATHER v0.1

This file is deliberately blunt. It protects the reader from mistaking a research probe for a finished system.

## 1. What FATHER is not

- **Not an AGI.** No general intelligence, universal learning, autonomous agency, or self-improvement has been demonstrated.
- **Not a final architecture.** Every architectural choice here is a hypothesis. The author explicitly does not assume that the final architecture is known.
- **Not a claim that a fixed goal `E` is necessary.** The place of goals and direction remains an open research question.
- **Not a product.** There is no supported application, API, installer, service, or production security guarantee in this snapshot.
- **Not peer-reviewed.** This is a public working snapshot, not a published paper.

## 2. Limits of the Lean probes

- The probability machinery operates on **explicit finite models and finite hypothesis pools**. It is not a universal prior over all computable explanations.
- Conditional updates are meaningful only relative to a stated model, prior, and active set of hypotheses. Normalising the currently found candidates does not turn a finite search into universal certainty.
- Incomplete computation, unknown models, and unresolved observations are represented as pending/unknown rather than forced into false or true.
- The evidence/update layer does not prove that a live system will choose the right hypotheses, keep the right memories, or discover useful new representations.
- Goal-neutrality in the core means the core does not hide a utility function. It does not yet explain how stable direction arises in a full system.
- Lean checks conditional statements. It does not prove that the formal model matches the intended philosophy, nor that the compiled runtime behaves correctly in every environment.

## 3. What this public snapshot does not include

- No Rust/SQLite host, Windows launcher, broker, databases, checkpoints, or logs from later local work. The historical local reports mention them; they are not part of this repository and cannot be reproduced from it.
- No proof-of-work specialization code or data. The negative result is reported historically only.
- No private conversations, raw archives, personal data, or the FATHER-2037 scenario work.
- No general learning loop, no broad empirical benchmark, and no evidence that the probes improve any end-to-end task.

## 4. Fresh validation (24 December 2026)

The commands in `replication/` were run against this snapshot. Result: **passed** for the listed commands. `lake build` completed (28 jobs, 3 non-fatal warnings); evidence 19, lambda 26, reuse 15, bounded 9, DAG 12, composition 21, and experience 32 checks passed; the reuse experiment reproduced 464 → 200 bytes with no search speedup; the 32×32 baseline printed `rotate 7` / cost 9. Exact details are in `publication/VALIDATION.md`.

This does **not** mean every target was tested. The kernel/streaming executables, the standalone `father_evidence` main, the `father_composition` / `father_continuous` long-running mains, the Rust/SQLite host, and the proof-of-work branch were not part of this validation pass. No independent third-party reproduction has happened yet.

## 5. AI-assisted implementation and remaining warnings

Formal and software implementation was AI-assisted under the author's direction. This is disclosed in `AUTHORS.md`. Readers should not assume that every line was hand-written by the author, nor that generated code is original or correct simply because it passes a test.

The fresh build produced three non-fatal warnings: two unused `simp` arguments in `Father/Core/Update.lean` and a `String.mk` deprecation in `Father/World/Grid.lean`. They are recorded rather than silently cleaned up in this validation pass.

## 6. Historical results are narrow

- The 464 → 200 byte result concerns one tagged-JSON description in a finite reuse experiment. It is **not** a general compression result, a posterior, or evidence of intelligence.
- No search speedup was demonstrated; the reported search ticks were slightly higher with the library.
- Other local experiments produced mixed transfer results. The full probabilistic learning loop was not complete.
- The proof-of-work branch produced no valid block or demonstrated speedup in recorded runs.

## 7. Maintenance

This is a research snapshot. There is no promise of active maintenance, issue response time, merge policy, or completion date. Counterexamples, reproductions, and well-argued corrections are welcome; see `CONTRIBUTING.md`.
