# Security and scope

This repository contains an old research snapshot of Lean definitions, experiments, and tests from an earlier FATHER architecture. It is **not** a production system, not a sandbox, and not a security boundary. It is also not the current FATHER design.

Do not rely on this repository to:

- run untrusted code safely;
- protect secrets or personal data;
- make autonomous external actions;
- enforce permissions in a real environment.

The formal results apply only to the stated finite models and assumptions. Historical local reports about a separate Rust/SQLite host are not a security certification for this snapshot.

If you believe a credential or private datum was accidentally published here, email `ignatxfire@gmail.com` with the file path and a short description. Please do not include the sensitive value itself in a public issue.
