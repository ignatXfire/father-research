#!/usr/bin/env bash
# Run the public FATHER Lean probes and save full logs.
# Does not modify source files or publication/VALIDATION.md.
set -u

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
LEAN_DIR="$REPO_ROOT/probes/lean-core"
STAMP="$(date -u +%Y%m%dT%H%M%SZ)"
LOG_DIR="$REPO_ROOT/replication/logs/$STAMP"
mkdir -p "$LOG_DIR"

log() { echo "$@" | tee -a "$LOG_DIR/summary.txt"; }

if ! command -v lake >/dev/null 2>&1; then
  log "ERROR: lake was not found on PATH. Install Lean 4.35.0 / elan and retry."
  exit 2
fi

cd "$LEAN_DIR" || exit 2
log "FATHER replication run $STAMP"
log "Lean directory: $LEAN_DIR"
log "Lean version: $(lean --version 2>&1 | head -1)"

run_one() {
  name="$1"; shift
  out="$LOG_DIR/$name.out.txt"
  log "RUN  $*"
  "$@" >"$out" 2>&1
  code=$?
  echo "EXIT $code  $*" | tee -a "$LOG_DIR/summary.txt"
  return $code
}

failed=0

run_one lake-version lake --version || failed=$((failed+1))
run_one lake-build lake build || failed=$((failed+1))
run_one father-tests lake exe father_tests || failed=$((failed+1))
run_one father-lambda-tests lake exe father_lambda_tests || failed=$((failed+1))
run_one father-reuse-tests lake exe father_reuse_tests || failed=$((failed+1))
run_one father-reuse lake exe father_reuse || failed=$((failed+1))
run_one father-baseline lake exe father || failed=$((failed+1))

if [ "$failed" -gt 0 ]; then
  log "FAILED commands: $failed. Logs: $LOG_DIR"
  exit 1
fi
log "All commands completed with exit code 0. Logs: $LOG_DIR"
exit 0
