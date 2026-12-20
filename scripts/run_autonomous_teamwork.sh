#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

# ==============================================================================
# Autonomous Lean 4 Swarm Session (`OddPerfect`) — High-Velocity & Marathon Mode
# ==============================================================================
# Historical sprint orchestration harness preserved for methodological
# transparency (see `AI_DISCLOSURE.md`). Running this harness requires the
# exploratory sprint state files (`PROOF_PLAN.md`, `PROGRESS.md`,
# `state/backlog.md`) that were pruned from `main` during publication cleanup
# and archived on Git tag `archive/pre-cleanup-v11`. To restore them on a
# dedicated branch before running:
#   git checkout archive/pre-cleanup-v11 -- PROOF_PLAN.md PROGRESS.md state/backlog.md
#
# Runs bounded sprints (18 min in turbo-2h preset, 35 min in marathon-4h):
#   - Controlled multi-track parallelism without `.lake/` conflicts:
#       * Track A (Lean `xhigh`): formalization, targeted builds & auditing
#       * Track B (Math+SymPy `xhigh`, if --parallel-tracks >= 2):
#           theoretical exploration + Python/SymPy falsification in proofs_or_notes/
#       * Track C (Math+SymPy `xhigh`, if --parallel-tracks == 3):
#           3rd parallel exploratory track in proofs_or_notes/
#   - Fast consolidator (`--report-effort high`) at sprint end:
#       merges Track A/B/C into reports/sprint_XX_{progress,blockers}.md
#       and updates state/backlog.md (auto-rotation after 2 blocked sprints)
#   - Deterministic host validation: lake build + changed .lean files + integrity
#   - Automatic snapshot in checkpoints/sprint_XX_<timestamp>/ + Git commit
#   - Quota tracking via `agy usage` after each sprint + backoff on error/quota
#   - Early stop as soon as PerfectNumber.no_odd_perfect is proved without sorry
#
# Usage:
#   ./scripts/run_autonomous_teamwork.sh [options]
#
# Options:
#   --preset <name>          Pre-calibrated profile:
#                              * turbo-2h    : 2h, 18 min sprints, 2 parallel tracks, xhigh/high
#                              * marathon-4h : 4h, 35 min sprints, 1 track, xhigh/high
#   --hours <N>              Max duration in whole hours (default: 2 in turbo-2h, 4 otherwise)
#   --minutes <M>            Exact max duration in minutes (overrides --hours, e.g. 90 for 1h30)
#   --cycle-minutes <M>      Target sprint duration in minutes (default: 18 in turbo-2h, 35 otherwise)
#   --min-cycle-seconds <S>  Minimum remaining time to launch a sprint (default: 780 / 900)
#   --parallel-tracks <1-3>  Number of parallel tracks (1=Track A only, 2=A+B, 3=A+B+C)
#   --orchestrator <mode>    Track A: teamwork (default) or planner (--agent proof-planner)
#   --scout-orchestrator <m> Track B/C: planner (default, synchronous), teamwork, or print
#   --branch <name>          Dedicated branch name (default: timestamped)
#   --resume                 Resume on the current dedicated branch (disallowed on main)
#   --model <name>           Explicitly override agy model (optional)
#   --effort <level>         Reasoning effort for proof/research tracks (default: xhigh)
#   --report-effort <level>  Reasoning effort for report consolidator (default: high; 'none' to disable)
#   --no-report-agent        Disable the agy consolidator (keep deterministic host generator)
#   -h, --help               Show this help message
# ==============================================================================

HOURS=4
MINUTES=""
CYCLE_MINUTES=35
MIN_CYCLE_SECONDS=900
PARALLEL_TRACKS=1
ORCHESTRATOR="teamwork"
SCOUT_ORCHESTRATOR="planner"
BRANCH_NAME=""
RESUME=0
MODEL_OVERRIDE=""
EFFORT_OVERRIDE="xhigh"
REPORT_EFFORT="high"
PRESET=""
SETTINGS_FILE=".agents/autonomous-settings.json"
BACKOFF_SECONDS=240

# Apply --preset first if provided, then let explicit flags override it
ARGS=("$@")
for ((i=0; i<${#ARGS[@]}; i++)); do
  if [[ "${ARGS[$i]}" == "--preset" && $((i + 1)) -lt ${#ARGS[@]} ]]; then
    PRESET="${ARGS[$((i + 1))]}"
    case "$PRESET" in
      turbo-2h)
        HOURS=2
        CYCLE_MINUTES=18
        MIN_CYCLE_SECONDS=780
        PARALLEL_TRACKS=2
        EFFORT_OVERRIDE="xhigh"
        REPORT_EFFORT="high"
        ;;
      marathon-4h)
        HOURS=4
        CYCLE_MINUTES=35
        MIN_CYCLE_SECONDS=900
        PARALLEL_TRACKS=1
        EFFORT_OVERRIDE="xhigh"
        REPORT_EFFORT="high"
        ;;
      *)
        echo "Error: unknown --preset '$PRESET' (expected: turbo-2h or marathon-4h)." >&2
        exit 2
        ;;
    esac
  fi
done

while [[ $# -gt 0 ]]; do
  case "$1" in
    --preset)
      shift 2
      ;;
    --hours)
      HOURS="$2"
      shift 2
      ;;
    --minutes)
      MINUTES="$2"
      shift 2
      ;;
    --cycle-minutes)
      CYCLE_MINUTES="$2"
      shift 2
      ;;
    --min-cycle-seconds)
      MIN_CYCLE_SECONDS="$2"
      shift 2
      ;;
    --parallel-tracks)
      PARALLEL_TRACKS="$2"
      shift 2
      ;;
    --orchestrator)
      ORCHESTRATOR="$2"
      shift 2
      ;;
    --scout-orchestrator)
      SCOUT_ORCHESTRATOR="$2"
      shift 2
      ;;
    --branch)
      BRANCH_NAME="$2"
      shift 2
      ;;
    --resume)
      RESUME=1
      shift
      ;;
    --model)
      MODEL_OVERRIDE="$2"
      shift 2
      ;;
    --effort)
      EFFORT_OVERRIDE="$2"
      shift 2
      ;;
    --report-effort)
      REPORT_EFFORT="$2"
      shift 2
      ;;
    --no-report-agent)
      REPORT_EFFORT="none"
      shift
      ;;
    -h|--help)
      sed -n '5,53p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [[ "$ORCHESTRATOR" != "teamwork" && "$ORCHESTRATOR" != "planner" ]]; then
  echo "Error: --orchestrator must be 'teamwork' or 'planner'." >&2
  exit 2
fi

if [[ "$SCOUT_ORCHESTRATOR" != "planner" && "$SCOUT_ORCHESTRATOR" != "teamwork" && "$SCOUT_ORCHESTRATOR" != "print" ]]; then
  echo "Error: --scout-orchestrator must be 'planner', 'teamwork', or 'print'." >&2
  exit 2
fi

if [[ "$PARALLEL_TRACKS" != "1" && "$PARALLEL_TRACKS" != "2" && "$PARALLEL_TRACKS" != "3" ]]; then
  echo "Error: --parallel-tracks must be 1, 2, or 3." >&2
  exit 2
fi

if [[ -n "$MINUTES" ]]; then
  if ! [[ "$MINUTES" =~ ^[1-9][0-9]*$ ]]; then
    echo "Error: --minutes must be a strictly positive integer (received: '$MINUTES')." >&2
    exit 2
  fi
  TOTAL_SEC=$((MINUTES * 60))
  DURATION_LABEL="${MINUTES}min"
else
  if ! [[ "$HOURS" =~ ^[1-9][0-9]*$ ]]; then
    echo "Error: --hours must be a strictly positive integer (use --minutes for e.g. 90 min; received: '$HOURS')." >&2
    exit 2
  fi
  TOTAL_SEC=$((HOURS * 3600))
  DURATION_LABEL="${HOURS}h"
fi

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

for bin in agy lake git timeout python3; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "Error: required binary not found in PATH: $bin" >&2
    exit 1
  fi
done

for req in PROOF_PLAN.md PROGRESS.md AGENTS.md state/backlog.md "$SETTINGS_FILE"; do
  if [[ ! -f "$req" ]]; then
    echo "Error: required file missing: $req" >&2
    echo "Note: sprint state files (PROOF_PLAN.md, PROGRESS.md, state/backlog.md) were pruned" >&2
    echo "from 'main' for publication and archived on Git tag 'archive/pre-cleanup-v11'." >&2
    echo "Restore them on a working branch with:" >&2
    echo "  git checkout archive/pre-cleanup-v11 -- PROOF_PLAN.md PROGRESS.md state/backlog.md" >&2
    exit 1
  fi
done

# Refuse to start with a dirty tree to avoid mixing with in-progress work
if [[ -n "$(git status --porcelain)" ]]; then
  echo "Error: repository contains uncommitted changes." >&2
  echo "Commit or stash your changes before starting the autonomous session." >&2
  git status --short >&2
  exit 1
fi

CURRENT_BRANCH="$(git branch --show-current)"
RUN_STAMP="$(date +%Y%m%d_%H%M)"
mkdir -p logs reports checkpoints proofs_or_notes/scripts proofs_or_notes/track_b state
LOG_FILE="logs/lean_run_${RUN_STAMP}.log"

if [[ "$RESUME" -eq 1 ]]; then
  if [[ -z "$BRANCH_NAME" ]]; then
    BRANCH_NAME="$CURRENT_BRANCH"
  fi
  if [[ "$BRANCH_NAME" == "main" || "$BRANCH_NAME" == "master" || -z "$BRANCH_NAME" ]]; then
    echo "Error: --resume is disallowed directly on '$BRANCH_NAME'. Switch to a dedicated branch or pass --branch <name>." >&2
    exit 1
  fi
else
  if [[ -z "$BRANCH_NAME" ]]; then
    BRANCH_NAME="exp/swarm-oddperfect-${RUN_STAMP}"
  fi
fi

# Guaranteed cleanup of child processes if the script is interrupted
ACTIVE_PIDS=()
cleanup_children() {
  for pid in "${ACTIVE_PIDS[@]:-}"; do
    if [[ -n "$pid" ]] && kill -0 "$pid" 2>/dev/null; then
      kill -TERM "$pid" 2>/dev/null || true
    fi
  done
}
trap cleanup_children EXIT INT TERM

# Redirect stdout/stderr to the timestamped log + terminal (tmux)
exec > >(tee -a "$LOG_FILE") 2>&1

echo "========================================================================"
echo "[$(date -Is)] Starting autonomous Lean 4 swarm session (OddPerfect)"
echo "  Repository     : $REPO_ROOT"
echo "  Preset         : ${PRESET:-custom}"
echo "  Orchestrator   : Track A=$ORCHESTRATOR | Track B/C=$SCOUT_ORCHESTRATOR | Tracks: $PARALLEL_TRACKS"
echo "  Resume mode    : $RESUME"
echo "  Max duration   : ${DURATION_LABEL} | Target sprint: ${CYCLE_MINUTES}min | Min threshold: ${MIN_CYCLE_SECONDS}s"
echo "  Branch         : $BRANCH_NAME"
echo "  Track effort   : ${EFFORT_OVERRIDE:-default} | Report effort: ${REPORT_EFFORT}"
[[ -n "$MODEL_OVERRIDE" ]] && echo "  Forced model   : $MODEL_OVERRIDE"
echo "  Settings       : $SETTINGS_FILE"
echo "  Log file       : $LOG_FILE"
echo "========================================================================"

echo ""
echo "--- Pre-run quota check (agy usage) ---"
agy usage || echo "[WARN] Unable to read agy usage (continuing session)."
echo ""

# Create or switch to the dedicated branch (never directly on main)
if [[ "$CURRENT_BRANCH" != "$BRANCH_NAME" ]]; then
  if git show-ref --verify --quiet "refs/heads/${BRANCH_NAME}"; then
    git checkout "$BRANCH_NAME"
  else
    git checkout -b "$BRANCH_NAME"
  fi
fi

# Explicitly compile every added or modified .lean file (even if not yet exported)
check_changed_lean_files() {
  local failed=0
  local files
  files="$(python3 - <<'PY'
import subprocess
out = subprocess.check_output(["git", "status", "--porcelain", "-uall"], text=True)
seen = set()
for line in out.splitlines():
    if len(line) < 4:
        continue
    status = line[:2]
    if "D" in status:
        continue
    path = line[3:]
    if " -> " in path:
        path = path.split(" -> ", 1)[1]
    path = path.strip('"')
    if path.endswith(".lean") and path not in seen:
        seen.add(path)
        print(path)
PY
)"
  if [[ -z "$files" ]]; then
    return 0
  fi
  while IFS= read -r f; do
    [[ -z "$f" || ! -f "$f" ]] && continue
    echo "[$(date -Is)] Targeted verification of modified/new Lean file: $f"
    if ! lake env lean "$f"; then
      echo "FAIL: compilation error in $f" >&2
      failed=1
    fi
  done <<< "$files"
  return "$failed"
}

# Verify integrity of .lean files (zero sorry/axiom/admit/unsafe/native_decide
# outside the two open conjectures, and signature of no_odd_perfect preserved)
check_lean_integrity() {
  python3 - <<'PY'
import pathlib, re, sys

odd_file = pathlib.Path("PerfectNumber/OddPerfect.lean").read_text()
if "theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n" not in odd_file:
    print("FAIL: signature of PerfectNumber.no_odd_perfect was modified!", file=sys.stderr)
    sys.exit(1)

allowed_sorry = {
    pathlib.Path("PerfectNumber/OddPerfect.lean"),
    pathlib.Path("PerfectNumber/EvenPerfect.lean"),
}
forbidden_re = re.compile(r"\b(sorry|axiom|admit|unsafe|native_decide)\b")

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)

errors = []
for root in ["PerfectNumber.lean", "PerfectNumber", "assumptions", "strategy"]:
    p = pathlib.Path(root)
    files = [p] if p.is_file() else sorted(p.rglob("*.lean"))
    for f in files:
        code = strip_comments(f.read_text())
        for m in forbidden_re.finditer(code):
            tok = m.group(1)
            if tok == "sorry" and f in allowed_sorry:
                continue
            errors.append(f"{f}: forbidden primitive '{tok}' detected outside comments")

if errors:
    for e in errors:
        print("FAIL:", e, file=sys.stderr)
    sys.exit(1)
print("OK: Lean syntactic integrity verified (0 forbidden primitives, signature intact).")
PY
}

# Check early-stop criterion: no_odd_perfect completely proved without sorry
check_odd_perfect_complete() {
  if python3 - <<'PY'
import pathlib, re, sys
txt = pathlib.Path("PerfectNumber/OddPerfect.lean").read_text()
out, i, n, d = [], 0, len(txt), 0
while i < n:
    if d == 0 and txt[i:i+2] == "--":
        while i < n and txt[i] != "\n": i += 1
    elif txt[i:i+2] == "/-":
        d += 1; i += 2
    elif d > 0 and txt[i:i+2] == "-/":
        d -= 1; i += 2
    else:
        if d == 0: out.append(txt[i])
        i += 1
code = "".join(out)
sys.exit(0 if not re.search(r"\bsorry\b", code) else 1)
PY
  then
    echo "[$(date -Is)] No 'sorry' left in PerfectNumber/OddPerfect.lean! Running #print axioms check..."
    if lake build && check_lean_integrity; then
      AXIOM_OUT="$(lake env lean --stdin <<'EOF'
import PerfectNumber
#print axioms PerfectNumber.no_odd_perfect
EOF
)"
      echo "$AXIOM_OUT"
      if echo "$AXIOM_OUT" | python3 -c "import re, sys; s = sys.stdin.read(); m = re.search(r'depends on axioms:\s*\[([^\]]*)\]', s, re.S); sys.exit(0 if m and all(a.strip() in {'', 'propext', 'Classical.choice', 'Quot.sound'} for a in m.group(1).split(',')) else 1)"; then
        return 0
      fi
    fi
  fi
  return 1
}

# Host safety net: append an automatic entry if PROGRESS.md was not updated after valid edits
append_auto_progress_if_missing() {
  local sprint_pad="$1"
  local cycle_num="$2"
  local agy_exit="$3"
  local elapsed="$4"
  if git diff --quiet -- PROGRESS.md; then
    python3 - "$sprint_pad" "$cycle_num" "$agy_exit" "$elapsed" "$LOG_FILE" <<'PY'
import pathlib, re, subprocess, sys
from datetime import datetime

sprint_pad, cycle_num, agy_exit, elapsed, log_file = sys.argv[1:6]
status_out = subprocess.check_output(["git", "status", "--porcelain", "-uall"], text=True)
changed_lean, changed_notes = [], []
for line in status_out.splitlines():
    if len(line) < 4:
        continue
    p = line[3:].split(" -> ")[-1].strip('"')
    if not pathlib.Path(p).is_file():
        continue
    if p.endswith(".lean"):
        changed_lean.append(p)
    elif p.startswith("proofs_or_notes/"):
        changed_notes.append(p)

if not changed_lean and not changed_notes:
    sys.exit(0)

lines = [
    "",
    f"### Cycle {cycle_num} (Sprint {sprint_pad}) — {datetime.now().astimezone().isoformat(timespec='seconds')} — Automatic host checkpoint (code={agy_exit}, elapsed={elapsed}s)",
    "- **Status**: validated by the host check (`lake build` + `lake env lean` + zero forbidden primitives), automatically completed after sprint end/timeout.",
]
thm_re = re.compile(r"^(?:private\s+)?(?:theorem|lemma|instance)\s+([^\s:({]+)")
if changed_lean:
    lines.append("- **Added/modified Lean files (`[PROVED IN LEAN]`)**:")
    for f in changed_lean:
        content = pathlib.Path(f).read_text().splitlines()
        decls = [m.group(1) for ln in content if (m := thm_re.match(ln))]
        tail = ", ".join(f"`{d}`" for d in decls[-5:]) if decls else "(no named theorem)"
        lines.append(f"  - `{f}` ({len(content)} lines, {len(decls)} theorems/instances; last: {tail})")
if changed_notes:
    lines.append("- **Notes / scripts produced by parallel tracks (`proofs_or_notes/`)**:")
    for f in changed_notes:
        lines.append(f"  - `{f}`")
lines.append(f"- **Sprint reports**: `reports/sprint_{sprint_pad}_progress.md` and `reports/sprint_{sprint_pad}_blockers.md` (log: `{log_file}`).")

with open("PROGRESS.md", "a", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
PY
  fi
}

# Guarantee that reports/sprint_XX_progress.md and reports/sprint_XX_blockers.md always exist
ensure_sprint_reports_exist() {
  local sprint_pad="$1"
  local cycle_num="$2"
  local status_label="$3"
  local elapsed="$4"
  local exit_a="$5"
  local exit_b="$6"
  local exit_c="$7"
  python3 - "$sprint_pad" "$cycle_num" "$status_label" "$elapsed" "$exit_a" "$exit_b" "$exit_c" "$BRANCH_NAME" "$LOG_FILE" <<'PY'
import pathlib, subprocess, sys
from datetime import datetime

sprint_pad, cycle_num, status_label, elapsed, exit_a, exit_b, exit_c, branch, log_file = sys.argv[1:10]
now = datetime.now().astimezone().isoformat(timespec="seconds")
status_out = subprocess.check_output(["git", "status", "--porcelain", "-uall"], text=True).strip()
diff_stat = subprocess.check_output(["git", "diff", "--stat"], text=True).strip()

prog = pathlib.Path(f"reports/sprint_{sprint_pad}_progress.md")
if not prog.exists():
    prog.write_text(
        f"# Progress Report — Sprint {sprint_pad} (Cycle {cycle_num})\n\n"
        f"- **Timestamp**: `{now}`\n"
        f"- **Branch**: `{branch}`\n"
        f"- **Host status**: `{status_label}` (elapsed `{elapsed}s`, exit codes Track A=`{exit_a}`, Track B=`{exit_b}`, Track C=`{exit_c}`)\n"
        f"- **Log**: `{log_file}`\n\n"
        f"## Files Touched in Sprint\n\n```text\n{status_out or '(no modifications)'}\n```\n\n"
        f"## Diff Stat\n\n```text\n{diff_stat or '(no diff on tracked files)'}\n```\n",
        encoding="utf-8",
    )

blk = pathlib.Path(f"reports/sprint_{sprint_pad}_blockers.md")
if not blk.exists():
    blk.write_text(
        f"# Blocker Report — Sprint {sprint_pad} (Cycle {cycle_num})\n\n"
        f"- **Timestamp**: `{now}`\n"
        f"- **Host status**: `{status_label}` (exit codes Track A=`{exit_a}`, Track B=`{exit_b}`, Track C=`{exit_c}`)\n\n"
        f"## Automatic Host Diagnostic\n"
        f"- **Target subproblem**: see `state/backlog.md` and `PROGRESS.md`.\n"
        f"- **Deductive chain reached**: see files produced in `strategy/Strategy/Proofs/` and `proofs_or_notes/`.\n"
        f"- **Breaking point (the wall)**: sprint closed before manual blocker report generation (see `{log_file}`).\n"
        f"- **Discarded attempts**: to be consolidated at the start of the next sprint from `logs/` and `proofs_or_notes/`.\n"
        f"- **Proposed next action**: inspect partial files and continue or rotate the track if blocked for 2 consecutive sprints.\n",
        encoding="utf-8",
    )
PY
}

# Create timestamped snapshot in checkpoints/sprint_XX_<YYYYMMDD_HHMM>/
create_sprint_checkpoint() {
  local sprint_pad="$1"
  local cycle_num="$2"
  local snap_stamp
  snap_stamp="$(date +%Y%m%d_%H%M)"
  local ckpt_dir="checkpoints/sprint_${sprint_pad}_${snap_stamp}"
  mkdir -p "$ckpt_dir"
  cp -f state/backlog.md "$ckpt_dir/backlog.md" 2>/dev/null || true
  cp -f PROGRESS.md "$ckpt_dir/PROGRESS.md" 2>/dev/null || true
  cp -f "reports/sprint_${sprint_pad}_progress.md" "$ckpt_dir/" 2>/dev/null || true
  cp -f "reports/sprint_${sprint_pad}_blockers.md" "$ckpt_dir/" 2>/dev/null || true
  git rev-parse HEAD > "$ckpt_dir/git_head.txt" 2>/dev/null || true
  git status --short > "$ckpt_dir/git_status.txt" 2>/dev/null || true
  git diff --stat > "$ckpt_dir/git_diff_stat.txt" 2>/dev/null || true
  agy usage > "$ckpt_dir/quota_snapshot.txt" 2>&1 || true
  echo "[$(date -Is)] Snapshot saved in ${ckpt_dir}/ (Sprint ${sprint_pad}, Cycle ${cycle_num})."
}

# Launch an agy worker with common options (model + effort)
run_agy_worker() {
  local mode="$1"        # teamwork | planner | print
  local effort="$2"
  local soft_to="$3"
  local hard_to="$4"
  local prompt="$5"

  local args=(
    --print-timeout "${soft_to}s"
    --mode auto
    --sandbox
    --settings "$SETTINGS_FILE"
  )
  [[ -n "$MODEL_OVERRIDE" ]] && args+=(--model "$MODEL_OVERRIDE")
  [[ -n "$effort" && "$effort" != "none" ]] && args+=(--effort "$effort")

  if [[ "$mode" == "teamwork" ]]; then
    timeout --signal=TERM --kill-after=60 "${hard_to}s" \
      agy -p "/teamwork [skip-interview] ${prompt}" "${args[@]}"
  elif [[ "$mode" == "planner" ]]; then
    timeout --signal=TERM --kill-after=60 "${hard_to}s" \
      agy --agent proof-planner -p "${prompt}" "${args[@]}"
  else
    timeout --signal=TERM --kill-after=60 "${hard_to}s" \
      agy -p "${prompt}" "${args[@]}"
  fi
}

# Resume cycle numbering from PROGRESS.md and sprint numbering from reports/
CYCLE="$(python3 - <<'PY'
import pathlib, re
txt = pathlib.Path("PROGRESS.md").read_text()
nums = [int(m.group(1)) for m in re.finditer(r"^### Cycle (\d+)\b", txt, re.M)]
print(max(nums) if nums else 0)
PY
)"

SPRINT_NUM="$(python3 - <<'PY'
import pathlib, re
nums = []
for f in pathlib.Path("reports").glob("sprint_*.md"):
    m = re.match(r"sprint_(\d+)_", f.name)
    if m:
        nums.append(int(m.group(1)))
print(max(nums) if nums else 0)
PY
)"

# Pre-sprint Gemini quota check: 0 = OK/unknown, 10 = 5h at 0% (pause), 20 = weekly at 0% (stop)
check_gemini_quota_status() {
  local raw
  if ! raw="$(agy usage 2>&1)"; then
    return 0
  fi
  python3 - "$raw" <<'PY'
import re, sys
txt = sys.argv[1]
w = re.search(r"Gemini Models\s+Weekly Limit Remaining\s+(\d+)%", txt)
f = re.search(r"Gemini Models\s+Five Hour Limit Remaining\s+(\d+)%", txt)
if w and int(w.group(1)) == 0:
    print("QUOTA_WEEKLY_EXHAUSTED")
    sys.exit(20)
if f and int(f.group(1)) == 0:
    print("QUOTA_5H_EXHAUSTED")
    sys.exit(10)
if w and f:
    print(f"QUOTA_OK (weekly={w.group(1)}%, 5h={f.group(1)}%)")
sys.exit(0)
PY
}

CYCLE_SEC=$((CYCLE_MINUTES * 60))
START_EPOCH="$(date +%s)"
DEADLINE=$((START_EPOCH + TOTAL_SEC))

while true; do
  NOW="$(date +%s)"
  REMAINING=$((DEADLINE - NOW))
  if (( REMAINING < MIN_CYCLE_SECONDS )); then
    echo "[$(date -Is)] Allocated duration (${DURATION_LABEL}) reached or insufficient for a useful sprint (${REMAINING}s remaining < ${MIN_CYCLE_SECONDS}s). Ending session."
    break
  fi

  if check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] COMPLETE SUCCESS: PerfectNumber.no_odd_perfect proved without sorry!"
    echo "========================================================================"
    break
  fi

  set +e
  QUOTA_MSG="$(check_gemini_quota_status)"
  QUOTA_RC=$?
  set -e
  if (( QUOTA_RC == 20 )); then
    echo "[$(date -Is)] [QUOTA] Gemini weekly quota exhausted (0%). Stopping session cleanly."
    break
  elif (( QUOTA_RC == 10 )); then
    PAUSE_SEC=600
    if (( REMAINING - MIN_CYCLE_SECONDS < PAUSE_SEC )); then
      PAUSE_SEC=$((REMAINING - MIN_CYCLE_SECONDS))
    fi
    if (( PAUSE_SEC <= 0 )); then
      echo "[$(date -Is)] [QUOTA] Gemini 5h quota at 0% and insufficient time remaining (${REMAINING}s). Clean exit."
      break
    fi
    echo "[$(date -Is)] [QUOTA] Gemini 5h quota at 0% — pausing cleanly for ${PAUSE_SEC}s without incrementing SPRINT_NUM or creating an empty commit..."
    sleep "$PAUSE_SEC"
    continue
  elif [[ -n "$QUOTA_MSG" ]]; then
    echo "[$(date -Is)] [QUOTA] ${QUOTA_MSG}"
  fi

  CYCLE=$((CYCLE + 1))
  SPRINT_NUM=$((SPRINT_NUM + 1))
  SPRINT_PAD="$(printf '%02d' "$SPRINT_NUM")"

  SOFT_TIMEOUT="$CYCLE_SEC"
  if (( REMAINING - 210 < SOFT_TIMEOUT )); then
    SOFT_TIMEOUT=$((REMAINING - 210))
  fi
  if (( SOFT_TIMEOUT < 300 )); then
    SOFT_TIMEOUT=300
  fi
  HARD_TIMEOUT=$((SOFT_TIMEOUT + 150))

  AUDIT_MARGIN=5
  if (( CYCLE_MINUTES >= 30 )); then
    AUDIT_MARGIN=7
  fi

  echo ""
  echo "========================================================================"
  echo "[$(date -Is)] === SPRINT ${SPRINT_PAD} / CYCLE ${CYCLE} (budget ${SOFT_TIMEOUT}s, tracks=${PARALLEL_TRACKS}, global remaining ${REMAINING}s) ==="
  echo "========================================================================"

  TRACK_A_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — MAIN TRACK (Track A — Lean 4 Formalization & Audit, budget ~${CYCLE_MINUTES} min).
1. Read PROOF_PLAN.md, state/backlog.md, PROGRESS.md, AGENTS.md, and recent notes in proofs_or_notes/track_b/. Do not replay any recorded dead end (IMP-01 through IMP-14+).
2. Pick the P1/active priority track for Track A in state/backlog.md (first check any partial .lean file or pre-validated DAG in proofs_or_notes/track_b/ to CONTINUE rather than restarting from scratch).
3. Orchestrate math-strategist (if no DAG exists yet), computational-prober (Python/SymPy in proofs_or_notes/scripts/ to falsify before Lean), lean-prover (STRICT ATOMIC RULE: write and compile via 'lake env lean -DwarningAsError=true <file>.lean' in 250-350 line chunks before adding the next chunk — never write >600 lines without an intermediate compilation!), and proof-auditor (6 checks: lake build, -DwarningAsError=true, #print axioms, anti-IMP-12, semantic fidelity, reports).
4. Strict invariants: Lean v4.37.0 module system, zero sorry/admit/axiom/unsafe/native_decide, zero warnings, Assumptions never imports Strategy, explicitly named instances (IMP-06), zero tautological reductions (IMP-12), golden anti-hallucination rule ([PROVED IN LEAN] vs [NUMERICALLY VERIFIED] vs [CONJECTURE / UNPROVED] vs [REFUTED]).
5. Mandatory audit margin (IMP-11): keep at least ${AUDIT_MARGIN} min before sprint end for proof-auditor and to write/update:
   - reports/sprint_${SPRINT_PAD}_progress.md (format reports/TEMPLATE_progress.md),
   - reports/sprint_${SPRINT_PAD}_blockers.md (strict 5-section format reports/TEMPLATE_blockers.md),
   - state/backlog.md (increment blocked_sprints if stalled; switch to 'blocked' if >= 2) and PROGRESS.md.
   Do not run git commit/push (the host script validates, snapshots checkpoints/, and commits)."

  TRACK_B_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — PARALLEL EXPLORATORY TRACK (Track B — Mathematical Research & SymPy/Python Falsification, budget ~${CYCLE_MINUTES} min).
ABSOLUTE ISOLATION RULE (ZERO CONFLICT WITH TRACK A):
- You are READ-ONLY on all .lean files, PROGRESS.md, state/backlog.md, and .lake/.
- NEVER modify strategy/, assumptions/, PerfectNumber/, PROGRESS.md, or state/backlog.md.
- NEVER run lake build (read-only 'lake env lean --stdin' probes are permitted).
- Write EXCLUSIVELY to:
  * proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md
  * proofs_or_notes/scripts/sprint_${SPRINT_PAD}_trackB_*.py

MISSION:
1. Read state/backlog.md, PROGRESS.md (IMP-01 through IMP-14+), and PROOF_PLAN.md. Pick the first 'todo' track tagged Track B (distinct from Track A's P1 track).
2. MANDATORY SYNCHRONOUS EXECUTION (Sprint 25 anti-abandonment): run Python/SymPy/NumPy scripts (in proofs_or_notes/scripts/) and read-only 'lake env lean --stdin' probes directly in your main turn (or via synchronous run_workflow). NEVER finish your turn passively waiting for asynchronous subagents without first writing the full DAG proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md to disk! If you delegate to math-strategist / computational-prober, wait explicitly or author the scripts and DAG yourself before finishing.
3. Anti-hallucination rule: tag every claim [COMPLETE SKETCH], [NUMERICALLY VERIFIED], [CONJECTURE / UNPROVED], or [REFUTED + COUNTEREXAMPLE].
4. Deliver in proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md:
   - either a complete ready-to-formalize DAG for Track A on the next sprint (with exact Lean signatures and passing tests),
   - or a strict 5-section blocker card (target subproblem, chain 1->k, breaking point, discarded attempts + counterexamples, next action) ready to merge into reports/sprint_${SPRINT_PAD}_blockers.md."

  TRACK_C_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — PARALLEL EXPLORATORY TRACK (Track C — 2nd Research & SymPy Counterexample Track, budget ~${CYCLE_MINUTES} min).
ABSOLUTE ISOLATION RULE (ZERO CONFLICT WITH TRACK A AND TRACK B):
- READ-ONLY on all .lean files, PROGRESS.md, state/backlog.md, and .lake/. NEVER run lake build.
- Write EXCLUSIVELY to:
  * proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md
  * proofs_or_notes/scripts/sprint_${SPRINT_PAD}_trackC_*.py

MISSION:
1. Read state/backlog.md and PROGRESS.md. Pick the 2nd 'todo' track tagged Track B (distinct from Track A and Track B's 1st track) — e.g. Lock B/C or Track 3/4.
2. Use math-strategist + computational-prober (Python/SymPy + Lean --stdin probes) to falsify candidate lemmas, test the anti-spoof filter descartesSpoof, and produce either a ready-to-formalize DAG or a 5-section blocker diagnostic in proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md."

  CYCLE_START="$(date +%s)"
  ACTIVE_PIDS=()
  PID_A=""
  PID_B=""
  PID_C=""
  EXIT_A=0
  EXIT_B=0
  EXIT_C=0

  TRACK_B_LOG="logs/lean_run_${RUN_STAMP}_sprint_${SPRINT_PAD}_trackB.log"
  TRACK_C_LOG="logs/lean_run_${RUN_STAMP}_sprint_${SPRINT_PAD}_trackC.log"

  set +e
  if (( PARALLEL_TRACKS >= 2 )); then
    echo "[$(date -Is)] [Track B] Launching in parallel (${SCOUT_ORCHESTRATOR}, log: ${TRACK_B_LOG})..."
    (
      run_agy_worker "$SCOUT_ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_B_PROMPT"
    ) > "$TRACK_B_LOG" 2>&1 &
    PID_B=$!
    ACTIVE_PIDS+=("$PID_B")
  fi

  if (( PARALLEL_TRACKS >= 3 )); then
    echo "[$(date -Is)] [Track C] Launching in parallel (${SCOUT_ORCHESTRATOR}, log: ${TRACK_C_LOG})..."
    (
      run_agy_worker "$SCOUT_ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_C_PROMPT"
    ) > "$TRACK_C_LOG" 2>&1 &
    PID_C=$!
    ACTIVE_PIDS+=("$PID_C")
  fi

  echo "[$(date -Is)] [Track A] Launching main Lean track (${ORCHESTRATOR}, effort=${EFFORT_OVERRIDE})..."
  run_agy_worker "$ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_A_PROMPT"
  EXIT_A=$?

  if [[ -n "$PID_B" ]]; then
    echo "[$(date -Is)] [Track B] Waiting for exploratory Track B to finish..."
    wait "$PID_B"
    EXIT_B=$?
    echo "[$(date -Is)] [Track B] Finished (code=${EXIT_B}, log=${TRACK_B_LOG})."
  fi

  if [[ -n "$PID_C" ]]; then
    echo "[$(date -Is)] [Track C] Waiting for exploratory Track C to finish..."
    wait "$PID_C"
    EXIT_C=$?
    echo "[$(date -Is)] [Track C] Finished (code=${EXIT_C}, log=${TRACK_C_LOG})."
  fi
  set -e
  ACTIVE_PIDS=()

  CYCLE_END="$(date +%s)"
  CYCLE_ELAPSED=$((CYCLE_END - CYCLE_START))
  echo "[$(date -Is)] Tracks completed for Sprint ${SPRINT_PAD} / Cycle ${CYCLE} (elapsed=${CYCLE_ELAPSED}s, A=${EXIT_A}, B=${EXIT_B}, C=${EXIT_C})."

  # Deterministic host check after the sprint
  echo "[$(date -Is)] Post-sprint check: lake build + modified Lean files + integrity..."
  LEAN_OK=0
  if lake build && check_changed_lean_files && check_lean_integrity; then
    LEAN_OK=1
    echo "[$(date -Is)] Sprint ${SPRINT_PAD} VALIDATED by the Lean compiler."
  else
    echo "[$(date -Is)] [WARN] Sprint ${SPRINT_PAD} INVALID (lake build, isolated Lean file, or integrity failure)."
    echo "[$(date -Is)] Restoring .lean files only (PROGRESS.md, backlog, proofs_or_notes/, and reports/ preserved)."
    git reset -q -- '*.lean' 2>/dev/null || true
    git checkout -- '*.lean' 2>/dev/null || true
    git clean -fd -- '*.lean' 2>/dev/null || true
    {
      echo ""
      echo "### Cycle ${CYCLE} (Sprint ${SPRINT_PAD}) — $(date -Is) — HOST VALIDATION FAILURE (automatic .lean rollback)"
      echo "- Host check \`lake build\` / \`lake env lean\` / integrity failed (elapsed=${CYCLE_ELAPSED}s, A=${EXIT_A}, B=${EXIT_B}, C=${EXIT_C})."
      echo "- Modified \`.lean\` files were restored to the last green commit; \`proofs_or_notes/\` notes/scripts and reports were preserved (log: \`${LOG_FILE}\`)."
    } >> PROGRESS.md
  fi

  # Fast report consolidation (high effort) if parallel tracks ran or reports are missing
  NEED_CONSOLIDATION=0
  if [[ ! -f "reports/sprint_${SPRINT_PAD}_progress.md" || ! -f "reports/sprint_${SPRINT_PAD}_blockers.md" ]]; then
    NEED_CONSOLIDATION=1
  elif (( PARALLEL_TRACKS >= 2 )) && [[ -f "proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md" || -f "proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md" ]]; then
    NEED_CONSOLIDATION=1
  fi

  if [[ "$NEED_CONSOLIDATION" -eq 1 && "$REPORT_EFFORT" != "none" ]]; then
    NOW="$(date +%s)"
    if (( DEADLINE - NOW > 120 )); then
      echo "[$(date -Is)] Fast report consolidation for Sprint ${SPRINT_PAD} (effort=${REPORT_EFFORT}, max 150s)..."
      CONSOLIDATE_PROMPT="Fast end-of-sprint consolidation for Sprint ${SPRINT_PAD} (Cycle ${CYCLE}, max budget 2 min, Lean status=${LEAN_OK}).
DO NOT MODIFY ANY .lean FILE.
1. Read git status/diff, PROGRESS.md, state/backlog.md, and any outputs in proofs_or_notes/track_b/sprint_${SPRINT_PAD}_*.md.
2. Create or complete by merging Track A + Track B/C:
   - reports/sprint_${SPRINT_PAD}_progress.md (following reports/TEMPLATE_progress.md, strictly distinguishing [PROVED IN LEAN], [NUMERICALLY VERIFIED], [COMPLETE SKETCH], [CONJECTURE / UNPROVED], and [REFUTED + COUNTEREXAMPLE]),
   - reports/sprint_${SPRINT_PAD}_blockers.md (following reports/TEMPLATE_blockers.md: 5 mandatory sections),
   - state/backlog.md (update statuses and apply the rotation rule if blocked_sprints >= 2)."
      set +e
      run_agy_worker "print" "$REPORT_EFFORT" 150 180 "$CONSOLIDATE_PROMPT" >/dev/null 2>&1
      CONS_EXIT=$?
      set -e
      echo "[$(date -Is)] Consolidator finished for Sprint ${SPRINT_PAD} (code=${CONS_EXIT})."
      if ! check_lean_integrity; then
        echo "[$(date -Is)] [WARN] Lean integrity altered during consolidation: restoring .lean files."
        git reset -q -- '*.lean' 2>/dev/null || true
        git checkout -- '*.lean' 2>/dev/null || true
        git clean -fd -- '*.lean' 2>/dev/null || true
        LEAN_OK=0
      fi
    fi
  fi

  # Deterministic safety net: always ensure reports and PROGRESS.md exist
  STATUS_LABEL="VALIDATED"
  if [[ "$LEAN_OK" -eq 0 ]]; then
    STATUS_LABEL="ROLLBACK_LEAN"
  else
    append_auto_progress_if_missing "$SPRINT_PAD" "$CYCLE" "$EXIT_A" "$CYCLE_ELAPSED"
  fi
  ensure_sprint_reports_exist "$SPRINT_PAD" "$CYCLE" "$STATUS_LABEL" "$CYCLE_ELAPSED" "$EXIT_A" "$EXIT_B" "$EXIT_C"

  # Timestamped snapshot in checkpoints/ + automatic Git commit
  create_sprint_checkpoint "$SPRINT_PAD" "$CYCLE"

  HAS_CHANGES=0
  if [[ -n "$(git status --porcelain)" ]]; then
    HAS_CHANGES=1
    git add -A
    git reset -q -- logs .lake 2>/dev/null || true
    if ! git diff --cached --quiet; then
      if [[ "$LEAN_OK" -eq 1 ]]; then
        git commit -m "checkpoint: sprint ${SPRINT_PAD} (cycle ${CYCLE}) validated by lake build"
      else
        git commit -m "checkpoint: sprint ${SPRINT_PAD} (cycle ${CYCLE}) recorded after lean rollback"
      fi
    fi
  fi

  echo "--- Post-sprint ${SPRINT_PAD} quota check (agy usage) ---"
  agy usage || true

  # Immediate early-stop check after a green commit
  if [[ "$LEAN_OK" -eq 1 ]] && check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] COMPLETE SUCCESS: PerfectNumber.no_odd_perfect proved without sorry!"
    echo "========================================================================"
    break
  fi

  # Automatic backoff on fast failure without progress (e.g. 5h quota hit)
  if (( EXIT_A != 0 )) || (( CYCLE_ELAPSED < 45 && HAS_CHANGES == 0 )); then
    NOW="$(date +%s)"
    REMAINING=$((DEADLINE - NOW))
    SLEEP_TIME="$BACKOFF_SECONDS"
    if (( REMAINING - 180 < SLEEP_TIME )); then
      SLEEP_TIME=$((REMAINING - 180))
    fi
    if (( SLEEP_TIME > 0 )); then
      echo "[$(date -Is)] [BACKOFF] Fast exit or error (A=${EXIT_A}, B=${EXIT_B}, elapsed=${CYCLE_ELAPSED}s). Pausing for ${SLEEP_TIME}s..."
      sleep "$SLEEP_TIME"
    fi
  fi
done

echo ""
echo "========================================================================"
echo "[$(date -Is)] Autonomous session completed after Sprint ${SPRINT_PAD:-00} / Cycle ${CYCLE}."
echo "Recommended post-run review:"
echo "  git log --oneline main..${BRANCH_NAME}"
echo "  ls -la reports/ checkpoints/"
echo "  cat state/backlog.md"
echo "  lake build"
echo "  grep -rnE '\\b(sorry|axiom|admit|unsafe|native_decide)\\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/"
echo "========================================================================"
