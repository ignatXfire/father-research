# Scope of the public snapshot (old Lean version)

## Included

- Current formulation of FATHER and its potential (`README.md`,
  `RESEARCH.md`).
- Scope and technical limits of the old snapshot (`LIMITATIONS.md`).
- Claim-to-evidence map for the old Lean probes (`CLAIMS.md`).
- Authorship, license, citation, contribution, privacy, and security notes.
- Probe map (`docs/PROBES.md`).
- A self-contained Lean 4.35.0 workspace (`probes/lean-core/`): 73
  `.lean` files including `lakefile.lean`, plus `lake-manifest.json`,
  `lean-toolchain`, and `System/pure_bootstrap.c`.
- Replication scripts and the validation record.

## Not included

- The current FATHER architecture — it is not yet published here.
- The Rust/SQLite host, Windows launcher, broker, real-file intake, local
  databases, checkpoints, and logs.
- Old AI working notes (`docs/PRINCIPLES.md`, `docs/source-ru/`), removed
  because they are not the author's formulation and describe an earlier
  architecture.
- The proof-of-work specialization and its data.
- Private conversations, exported chat histories, family/personal
  information, machine paths, credentials, keys, and local operational
  files.
- The FATHER-2037 scenario material and the "first ten years" narrative.
- Any prebuilt Lean binaries, `.lake` build caches, or `runtime/target`
  artifacts.
- Any third-party material without a clear redistribution basis.

## Provenance

The Lean sources were copied from the author's local FATHER working tree
on 24 December 2026. They had been developed with AI assistance under the
author's direction in 2026. The historical local results summarized in
`HISTORICAL_RESULTS.md` come from local reports dated October 2026.

## Status

This is an **old technical snapshot**, not the current FATHER design, not
a byte-for-byte publication of a private workstation. Fresh validation of
this old Lean workspace was completed on 24 December 2026; see
`VALIDATION.md`.
