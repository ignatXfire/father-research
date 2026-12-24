# FATHER — research statement (v0.1)

**Author:** Ignat Makharynskyi · [@ignatXfire](https://x.com/ignatXfire)  
**Snapshot:** December 2026

## What I am trying to find out

Current computational systems are powerful inside the representations we give them. I work on a different question:

> How can a finite computational process — limited by its own organization and by the information it has actually received — discover that its own way of representing, testing, or pursuing a goal is insufficient, revise it, and decide whether changing its own algorithms is worth the cost?

I call this research program **FATHER**. It is not a claim that a computational process has already achieved this, and it is not an LLM wrapper. The question is about the level at which a process organizes its own information, generates and checks explanations, and changes the procedures it uses to investigate.

## The limitation, stated first

I do not know the final architecture. I do not assume that a fixed goal `E` is necessary. Every architecture is a hypothesis.

We will have to guess into the unknown — “poke a finger into the sky,” as I put it — and the real difference is how efficiently we make those guesses and turn them into knowledge. Earlier diagrams and prototypes are probes, not a final definition.

## Method

- **Intuition** proposes candidate mechanisms.
- **Mathematics** searches for necessary conditions, contradictions, and bounds.
- **Computation and controlled experiments** distinguish explanations.
- **Probabilistic reasoning** handles what remains uncertain.
- **Re-analysis** can revise the question itself.

I do not treat biology, physics, and computer science as separate ontologies. They are different voices carrying one story about reality, and none of them owns the whole vocabulary. A useful research program should be able to move between them without confusing a model with the reality it describes.

## Thesis

A system should discover through execution of data and interaction with external information when changing its own representations or algorithms is worthwhile — not be told by a hard-coded rule.

Even whether a fixed goal `E` is necessary remains open: direction may emerge from information and from the system's own history. Self-modification is not assumed to be always beneficial; preserving the current organization can be the right decision.

## Questions I want to turn into calculations

1. **Architectural self-knowledge.** What minimal conditions must an architecture satisfy so that it can later discover the limits of that same architecture? Which choices preserve that possibility and which destroy it?
2. **Genuine revision.** What clean experiment separates a real revision of a representation or strategy from memorization, longer search, or self-confirming evidence?
3. **Provenance.** How can a system's own computations remain data for further work without becoming independent external evidence about the world? If two different histories collapse into the same stored state, what can still be recovered?
4. **Cost.** When do the benefits of reorganization, reuse, or self-modification exceed the costs of discovery, execution, storage, and checking?
5. **Before building.** What can be proved mathematically about these questions, and what has to be measured empirically?

## What counts as progress

A useful result should identify:

- the problem and the hypothesis being tested;
- the decision or mechanism being examined;
- the competing explanation or baseline;
- the artifact, exact version, and input conditions;
- the observed outcome and its cost;
- what the result does **not** establish.

A negative result is progress when it removes a mistaken mechanism or shows that a claimed advantage disappears under a fair comparison. A larger number of agents, cycles, tokens, or generated lines is not progress by itself.

## Existing probes

Under my direction, AI-assisted implementation has produced earlier probes in Lean 4: definitions for finite evidence updates, provenance, goal-neutrality, a minimal executable term language, finite search and reuse experiments, and small test worlds. Later local work also included a Rust/SQLite host; that host is not part of this v0.1 Lean snapshot.

Historical local runs reported a narrow structural-reuse reduction from 464 to 200 bytes for one tagged description, with no search speedup, and a negative proof-of-work specialization. These are probes of the method. They are not the thesis and do not establish general intelligence. See `publication/HISTORICAL_RESULTS.md` for exact boundaries.

## My contribution and working method

My contribution is the research question, the method, the philosophical constraints, the architectural requirements, and the standard of evidence. I direct AI systems through formalization, implementation, experiments, and audits. I do not claim to have hand-written every line of code; the implementation is AI-assisted under my direction.

For each public case, I want a reader to be able to identify the original problem, the decisions I contributed, the alternatives considered, the artifact produced, and the evidence and limits of the result.

## What this statement does not claim

- It does not report achieved general intelligence.
- It does not predict a date for AGI.
- It does not claim that the current probes already revise their own representations.
- It does not claim that every earlier experiment has been reproduced from this public snapshot.
- It does not claim that one architecture has been shown to be the final one.

It describes a research program, its current method, and the first calculations I want to run.
