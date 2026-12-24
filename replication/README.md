# Replication

This folder is for running the public Lean probes and recording what actually happens.

## Prerequisites

- Lean 4.35.0, pinned by `probes/lean-core/lean-toolchain`. Install `elan` from the official Lean setup and let it fetch the toolchain; then open a new terminal.
- PowerShell 5.1+ on Windows (primary path), or Bash on Linux/macOS.
- No external Lake packages are declared.

## Windows

From the repository root:

```powershell
powershell -ExecutionPolicy Bypass -File .\replication\run-lean-probes.ps1
```

The script:

1. changes into `probes/lean-core/`;
2. records `lake --version`, `lake build`, and a set of executable runs;
3. writes full output and exit codes to `replication/logs/<UTC timestamp>/`;
4. prints a summary and exits non-zero if any command failed.

It does **not** modify source files and does **not** automatically edit `publication/VALIDATION.md`. After running it, copy the real environment and results into that file yourself.

## Linux / macOS

```bash
bash replication/run-lean-probes.sh
```

The Bash script does the same and uses the same log layout.

## Commands run by the helper

From `probes/lean-core/`:

```text
lake --version
lake build
lake exe father_tests
lake exe father_lambda_tests
lake exe father_reuse_tests
lake exe father_reuse
lake exe father
```

You can run additional targets manually; see `probes/lean-core/README.md`.

## Interpreting the output

- A non-zero exit code is a result. Keep the log and record it; do not edit expected values to make the table look green.
- `father_reuse` prints JSONL. The reported historical byte reduction was 464 → 200 for one tagged description, with no demonstrated search speedup; see `publication/HISTORICAL_RESULTS.md`.
- If `lake` is not found, the toolchain/elan is not on `PATH`; install it and reopen the terminal.
- If the build fails, record the first error and the full log path. Then decide whether to fix the build or label the snapshot unverified in `LIMITATIONS.md` / `VALIDATION.md`.

## After a successful run

Fill `publication/VALIDATION.md` with:

- date, OS, Lean version, snapshot SHA-256 or commit;
- each command and its exit code;
- the relevant final lines of output;
- any difference from the historical summary.

That record is what turns a “reported locally” claim into a verified result for this snapshot.

After editing `VALIDATION.md` or any other file, regenerate the public manifest:

```powershell
powershell -ExecutionPolicy Bypass -File .\replication\update-manifest.ps1
```

This updates `publication/PUBLIC_MANIFEST.json` and excludes `.git`, `.lake`, build outputs, and `replication/logs/`.
