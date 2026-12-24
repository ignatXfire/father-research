# Working principles

These principles come from the earlier FATHER working notes. They are constraints on the research, not claims that the current probes already satisfy them at full scale.

## 1. Observation ≠ state ≠ claim ≠ reality

What arrives as input is not automatically a true model of the world. A model is the system's attempt to explain observations. A claim is an inference inside that model. Reality is not obliged to match any of them.

> **OBSERVATION ≠ STATE ≠ CLAIM ≠ REALITY**

If this boundary is lost, a system becomes a machine for confirming itself.

## 2. Uncertainty is not a malfunction

If several explanations fit the available data, the system is not required to invent a winner. A correct state of knowledge can be “not yet determined”. Zero mass on a hypothesis cannot be resurrected by an ordinary multiplicative update alone; discovering new hypotheses is a different operation from reweighting old ones.

## 3. No hidden goal

From “action A would probably lead to B” it does **not** follow that A should be chosen. The same knowledge of the world is compatible with opposite actions.

The trusted core is therefore goal-neutral: it does not silently contain survival, curiosity, reward maximization, approval seeking, or any other utility function. When a task requires a criterion, the criterion belongs to an explicit task context and remains distinguishable from belief about the world.

## 4. Internal computation is not fresh external evidence

A system may use its own results as data for later computation. It may not count a rephrasing or a descendant of an earlier external observation as an independent new observation of the world.

Provenance is part of the data, not decoration. Repeated delivery, aliasing, and derived computations must not automatically inflate confidence.

## 5. The unexplained is not automatically noise

If the current model cannot explain a datum, that is a boundary of the current model. It may become a residual today and part of a deeper structure later. “I cannot explain it” is not “it has no meaning”.

## 6. Structure matters more than a fixed human vocabulary

A structure may contain other structures and may apply at different levels. The first enumerator, the first probability prior, or the first representation is a replaceable research choice, not a final law of intelligence.

## 7. Trust boundary

- **Trusted core:** the small set of definitions in `probes/lean-core/father/Core/` (and the basic term language on which it depends). It should be small enough to inspect.
- **Research layer:** search, experiments, test worlds, probability conveniences, kernels, and infrastructure. These may be wrong, replaced, or rewritten.
- No AI system or optimizer may expand the trusted core merely because a test then passes. If a proof fails, that may be a real contradiction in the claim, not a missing axiom.

## 8. Proof policy

In the trusted core, do not use `sorry`, `admit`, new axioms, `unsafe` to bypass a proof, or `Float` as the source of a fundamental decision. Do not weaken a theorem into meaninglessness or add a premise only to keep Lean quiet.

Lean proves: *if the assumptions hold, then the conclusion follows.* It does not prove that the assumptions match the intended philosophy or that a compiled runtime behaves correctly everywhere.

## 9. The limitation

The final architecture is not known. A fixed goal `E` may not be necessary. We will have to guess into the unknown; the work is to make each guess more informative, cheaper to test, and harder to confuse with knowledge.
