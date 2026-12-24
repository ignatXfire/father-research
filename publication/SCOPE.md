# Scope of the public snapshot v0.1

## Included

- Research statement and limitation (`README.md`, `RESEARCH.md`, `LIMITATIONS.md`).
- Claim-to-evidence map (`CLAIMS.md`).
- Authorship, license, citation, contribution, privacy, and security notes.
- English summaries of core principles and the probe map (`docs/PRINCIPLES.md`, `docs/PROBES.md`).
- Selected earlier working notes in Russian (`docs/source-ru/`), kept for provenance.
- A self-contained Lean 4.35.0 workspace (`probes/lean-core/`): 73 `.lean` files including `lakefile.lean`, plus `lake-manifest.json`, `lean-toolchain`, and `System/pure_bootstrap.c`.
- Replication scripts and a validation template.

## Excluded

- The Rust/SQLite host, Windows launcher, broker, real-file intake, local databases, checkpoints, and logs.
- The proof-of-work specialization and its data.
- Private conversations, exported chat histories, family/personal information, machine paths, credentials, keys, and local operational files.
- The FATHER-2037 scenario material and the "first ten years" narrative.
- Any prebuilt Lean binaries, `.lake` build caches, or `runtime/target` artifacts.
- Any third-party material without a clear redistribution basis.

## Provenance

The Lean sources were copied from the author's local FATHER working tree on 24 December 2026. They had been developed with AI assistance under the author's direction in 2026. The historical local results summarized in `HISTORICAL_RESULTS.md` come from local reports dated October 2026.

## Status

This is a **curated research snapshot**, not a byte-for-byte publication of a private workstation. Fresh validation of this exact snapshot was completed on 24 December 2026; see `VALIDATION.md`.
