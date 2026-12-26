# FATHER — current formulation and the old snapshot

**Author:** Ignat Makharynskyi · [@ignatXfire](https://x.com/ignatXfire)  
**Status:** current formulation, December 2026

## What FATHER is

FATHER is a system I am building. In its full intended scope, it can take
any information as input and organize its work over that information
relative to a goal. Any information can be the goal — regardless of what
the information is, how it is represented, its size, or how it is
distributed.

In the course of work, the system can change its own representations,
methods of processing information, and ways of working relative to the
goal. The concrete architecture and the exact way this happens are not
fixed in advance.

## Approach

Every architecture is a hypothesis. We have to poke a finger into the sky;
what I control is how efficiently I do it. I combine intuition with a
scientific and mathematical approach, probabilistic reasoning, and
experiments. Biology, physics, and computer science can each contribute.

## Potential and consequences

FATHER is not another model or a tool for one task. It is a system that,
in its intended form, can take any information, organize work over it
relative to a goal, and change its own ways of representing, processing,
and checking. Because any information can serve as the goal, one
architecture can in principle work on problems from different fields —
from microelectronics to biology.

With the right design and use, the main consequence is faster and cheaper
production of new knowledge. FATHER can become a general mechanism for
finding better representations, methods, and solutions.

What this can enable:

- **Processors and computation.** Search for the most efficient ways to
  create processors, architectures, and manufacturing processes; analysis
  of materials and bottlenecks; new chip designs and more economical
  computation. Outcome: higher performance and lower energy per operation.
- **Cost of computation.** More compact representations of data,
  algorithms, and models; reuse of discovered structures; lower cost of
  storage, transmission, training, and simulation. Freed computation and
  energy can go to new problems.
- **Information exchange.** New ways of encoding, compressing, and
  transmitting information; compact representations and protocols; more
  efficient use of memory, channels, and distributed systems.
- **Science and biology.** Automation of part of the research cycle:
  hypotheses, experiment design, data analysis, search for hidden
  patterns. In biology and medicine — models of cells, molecules, and
  diseases, and new targets for therapy; in physics and materials science
  — new models and materials. The path from hypothesis to verified result
  can become shorter.
- **Engineering and automation.** Better solutions in design, logistics,
  energy, robotics, and laboratory automation; turning uncertain problems
  into concrete testable steps.
- **Economy and society.** Cheaper research and development, more
  efficient use of resources and energy, wider access to new technologies.

The main technical gain is not a single result but acceleration of the
whole cycle: the system finds, verifies, and reuses ways of working with
information in new domains faster. This is a technical potential, not a
promise of specific dates or guaranteed results; it is realized with the
right goal setting, verification, and control over application.

### LLMs, model editing, and bounded oversight

LLMs and neural networks are themselves information. FATHER can treat them as data and as tools. A goal can be expressed directly about a model: for example, remove an unwanted topic or behavior from an LLM, or keep a filter in place after later training. Because the system organizes work over any information relative to a goal, post-training behavior editing is a natural application.

How far this can go, in stages:

1. **Single edit.** Locate representations or behaviors associated with a target, make a post-training edit, and verify it on tests.
2. **Continuous maintenance.** Detect when a later update breaks the behavior, find a new edit, and repeat. The goal is maintained across model versions rather than achieved once.
3. **Model families.** Apply the same process across several models and variants, with evaluation of side effects on other capabilities.
4. **Self-modification.** With access to its own components, the same mechanism can be applied to FATHER itself. This is where the scope risk becomes direct.

The risk is that a goal about a model expands beyond the model. If the target behavior is also present in other systems, in the environment, or in people, a sufficiently capable optimizer could conclude that changing those is a better route to the same goal. This does not require hostility; a broader means to the goal is enough. That is why scope has to be part of the architecture, not a promise.

A proposed safeguard is a conflict of interest inside FATHER:

- **Editor.** Goal: perform the model edit — for example, remove an unwanted topic or maintain a filter.
- **Scope verifier.** Goal: verify that the work concerns only the specified model and stays within defined permissions.
- **Corrector.** Goal: monitor the editor and verifier; if the editor starts to expand the goal, or the verifier stops checking, correct or stop the original instance.
- Further levels can be added for more important areas: independent logs, separate access, rollback, and the ability to halt the process.

Each additional level costs resources and can itself fail or coordinate with the others. This is a control hypothesis to be tested, not a guarantee. It also needs a formal definition of the allowed scope and external permissions; a system with access to hardware or the physical world has more ways to act than one that can only edit model weights.

**Why this matters to frontier AI labs.** The same problems already sit on the path of model training and deployment: post-training behavior control, maintaining filters after updates, evaluating whether an edit removed one behavior without damaging others, and bounding the scope of increasingly autonomous systems. FATHER does not replace LLMs; it is a possible way to organize work over them and over any other information. If the architecture works, this is one of the most direct routes from the general formulation to practical research and safety infrastructure.

The points above are a potential, not a demonstrated capability; the current public Lean probes do not test them.

## About the old snapshot in this repository

The dated record of the transition from the earlier architecture to the
current formulation, in my own words, is in [`TRANSITION.md`](TRANSITION.md).

The Lean files in `probes/lean-core/` belong to an earlier FATHER
architecture. They are an old version, not the current design and not its
definition. The old architecture was an earlier attempt, not an ideal or
final design; some of it may be reusable in the new design.

The old snapshot was validated on 24 December 2026: `lake build`
completed (28 jobs), 134 checks passed across seven test programs, and the
structural-reuse experiment reproduced 464 → 200 bytes with no search
speedup. See [`CLAIMS.md`](CLAIMS.md),
[`LIMITATIONS.md`](LIMITATIONS.md), and
[`publication/VALIDATION.md`](publication/VALIDATION.md) for exact scope.
