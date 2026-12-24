# FATHER

**A research program on computational intelligence: how a finite computational process can discover the limits of its own representations and verification methods, revise them, and decide whether changing its own algorithms is worthwhile.**

Author: **Ignat Makharynskyi** ([@ignatXfire](https://github.com/ignatXfire)) · Status: research snapshot **v0.1** · License: [Apache-2.0](LICENSE) · Contact: ignatxfire@gmail.com

---

## The question

Current computational systems are strong inside the representations we give them. I am interested in a different problem:

> How can a finite computational process — limited by its own organization and by the information it has actually received — find out that its own way of representing, testing, or pursuing a goal is insufficient, revise it, and decide whether changing its own algorithms is worth the cost?

This is not a question about adding another module to a language model. It is a question about the level at which a process organizes its information, generates and checks explanations, and changes the procedures it uses to investigate.

## The limitation, stated first

**I do not know the final architecture.** I do not assume that a fixed goal `E` is necessary. Every architecture is a hypothesis.

We will have to guess into the unknown — *poke a finger into the sky* — and the real difference is how efficiently we make those guesses and how much each one teaches us. Earlier prototypes in this repository are **probes**, not a finished system, not a final ontology, and not evidence of general intelligence.

## Method

- **Intuition** proposes candidate mechanisms.
- **Mathematics** searches for necessary conditions, contradictions, and bounds.
- **Computation and experiments** distinguish explanations.
- **Probabilistic reasoning** handles what remains uncertain.
- **Re-analysis** can revise the question itself.

Biology, physics, and computation are different voices carrying one story about reality. None of them owns the whole vocabulary.

One thesis runs through the program: a system should discover through execution of data and interaction with external information when changing its own representations or algorithms is worthwhile — not be told by a hard-coded rule. Whether a fixed goal is required, and what could make self-modification beneficial rather than wasteful, remain open questions.

## What is in this repository

| Path | What it contains |
|---|---|
| [`RESEARCH.md`](RESEARCH.md) | The research statement: question, method, thesis, open questions. |
| [`CLAIMS.md`](CLAIMS.md) | Claim-to-evidence map: what the probes support, what they do not, and which command would test each claim. |
| [`LIMITATIONS.md`](LIMITATIONS.md) | Scope and known limits of this snapshot. |
| [`docs/PRINCIPLES.md`](docs/PRINCIPLES.md) | Working principles: observation ≠ state ≠ claim ≠ reality; provenance; no hidden reward or goal; trust boundary. |
| [`docs/PROBES.md`](docs/PROBES.md) | Map of the Lean probes and what each area is for. |
| [`probes/lean-core/`](probes/lean-core/) | A self-contained Lean 4.35.0 workspace: trusted core, minimal term language, search/reuse experiments, finite evidence updates, runtime kernels, and tests. |
| [`publication/HISTORICAL_RESULTS.md`](publication/HISTORICAL_RESULTS.md) | Summary of earlier local runs, clearly separated from fresh validation in this snapshot. |
| [`publication/VALIDATION.md`](publication/VALIDATION.md) | Reproduction record: **passed on 24 December 2026** for the commands listed there. |
| [`replication/`](replication/) | Scripts to run the Lean probes and save the output. |
| [`docs/source-ru/`](docs/source-ru/) | Selected earlier working notes in Russian, kept for provenance. |

This snapshot contains the **Lean research workspace only**. It does not contain the later Rust/SQLite host, private databases, raw conversations, or the FATHER-2037 scenario work.

## What the Lean probes are

Under `probes/lean-core/`:

- `father/Core/` is the **trusted core**: observation/state/claim distinctions, provenance, finite evidence updates, goal-neutrality, simplicity accounting. It is meant to be small enough to inspect.
- `father/Language/` contains a minimal lambda-style term language (`Term`), a typed DAG representation, and identity/codec helpers.
- `father/Search/`, `father/Experiment/`, `father/Probability/`, `father/World/`, `father/Inference/`, `father/Experience/`, and `father/Continuous/` are **replaceable research layers**: enumerators, finite experiments, probability/certificate machinery, kernels, and test worlds.
- Root `*.lean` files are executable entry points and tests. All targets are listed in `lakefile.lean`.

The package has no external Lake dependencies beyond Lean 4.35.0. See [`probes/lean-core/README.md`](probes/lean-core/README.md) for commands.

**Build status in this public snapshot:** verified on 24 December 2026. `lake build` completed successfully (28 jobs, 3 non-fatal warnings); the listed test targets passed: evidence 19, lambda 26, reuse 15, bounded 9, DAG 12, composition 21, experience 32. The `father_reuse` experiment reproduced the 464 → 200 byte reduction with no search speedup, and the 32×32 baseline completed with `rotate 7` / cost 9. Exact commands, output boundaries, and what was **not** run are in [`publication/VALIDATION.md`](publication/VALIDATION.md).

## What this is not

- Not an AGI, not a claim of general intelligence, and not a prediction about when AGI will appear.
- Not an LLM wrapper, an agent product, or a ready-to-use application.
- Not a completed probabilistic learning theory: several finite experiments are implemented, while the general learning loop and the full link from terms to observation probabilities remain open.
- Not a claim that self-modification always helps. Preserving the current organization can be the right decision.
- Not a production or security boundary where its claims have not been tested.

## Historical probes, in one paragraph

Earlier local runs reported a narrow structural-reuse result: in one tagged-JSON experiment, sharing a fragment across tasks reduced the description from 464 to 200 bytes, with **no demonstrated search speedup** (search ticks were slightly higher with the library). A proof-of-work specialization produced no valid block or demonstrated speedup in the recorded runs and is kept as a negative result. These are probes of the method, not the thesis. Details and boundaries are in [`publication/HISTORICAL_RESULTS.md`](publication/HISTORICAL_RESULTS.md) and [`CLAIMS.md`](CLAIMS.md).

## How to inspect, cite, and challenge

- Start with [`RESEARCH.md`](RESEARCH.md), then open [`CLAIMS.md`](CLAIMS.md) and the specific Lean files named there.
- If you find a counterexample, a failed reproduction, or a claim that outruns its evidence, please open an issue with the exact file, command, and observed result. Negative results are part of the record.
- Citation metadata is in [`CITATION.cff`](CITATION.cff).
- This is a research snapshot, not a promise of active maintenance or of any particular response time. See [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Author and provenance

Research direction, method, thesis, and evaluation criteria: **Ignat Makharynskyi**. Formal and software implementation in the probes was AI-assisted under his direction. This boundary is stated so that readers do not attribute generated code to the author as hand-written work. See [`AUTHORS.md`](AUTHORS.md).

If this direction produces something real, it will be because the questions became calculations and the calculations survived attempts to break them. That is the standard this repository is trying to make possible.
