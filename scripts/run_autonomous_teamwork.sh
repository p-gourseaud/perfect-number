#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1

# ==============================================================================
# Session autonome Essaim Lean 4 (`OddPerfect`) — Mode Haute Vélocité & Marathon
# ==============================================================================
# Enchaîne des sprints bornés (18 min en preset turbo-2h, 35 min en marathon-4h) :
#   - Parallélisme contrôlé multi-pistes sans conflit `.lake/` :
#       * Track A (Lean `xhigh`)   : formalisation, compilation ciblée & audit
#       * Track B (Math+SymPy `xhigh`, si --parallel-tracks >= 2) :
#           exploration théorique + falsification Python/SymPy dans proofs_or_notes/
#       * Track C (Math+SymPy `xhigh`, si --parallel-tracks == 3) :
#           3e piste d'exploration parallèle dans proofs_or_notes/
#   - Consolidateur rapide (`--report-effort high`) en fin de sprint :
#       fusionne Track A/B/C dans reports/sprint_XX_{progress,blockers}.md
#       et met à jour state/backlog.md (rotation automatique après 2 sprints bloqués)
#   - Validation déterministe hôte : lake build + fichiers .lean isolés + intégrité
#   - Snapshot automatique dans checkpoints/sprint_XX_<horodatage>/ + commit Git
#   - Suivi quota `agy usage` à chaque fin de sprint + backoff si erreur/quota
#   - Arrêt anticipé dès que PerfectNumber.no_odd_perfect est prouvé sans sorry
#
# Usage :
#   ./scripts/run_autonomous_teamwork.sh [options]
#
# Options :
#   --preset <nom>           Profil pré-calibré :
#                              * turbo-2h    : 2h, sprints 18 min, 2 pistes parallèles, xhigh/high
#                              * marathon-4h : 4h, sprints 35 min, 1 piste, xhigh/high
#   --hours <N>              Durée maximale en heures entières (défaut : 2 en turbo-2h, 4 sinon)
#   --minutes <M>            Durée maximale exacte en minutes (prioritaire sur --hours, ex. 90 pour 1h30)
#   --cycle-minutes <M>      Durée cible d'un sprint en minutes (défaut : 18 en turbo-2h, 35 sinon)
#   --min-cycle-seconds <S>  Temps restant minimal pour lancer un sprint (défaut : 780 / 900)
#   --parallel-tracks <1-3>  Nombre de pistes parallèles (1=Track A seule, 2=A+B, 3=A+B+C)
#   --orchestrator <mode>    Track A : teamwork (défaut) ou planner (--agent proof-planner)
#   --scout-orchestrator <m> Track B/C : planner (défaut, synchrone), teamwork ou print
#   --branch <nom>           Nom de la branche dédiée (défaut : horodaté)
#   --resume                 Reprendre sur la branche dédiée courante (interdit sur main)
#   --model <nom>            Forcer explicitement un modèle agy (optionnel)
#   --effort <niveau>        Effort des pistes de recherche/preuve (défaut : xhigh)
#   --report-effort <niveau> Effort du consolidateur de rapports (défaut : high ; 'none' pour désactiver)
#   --no-report-agent        Désactive le consolidateur agy (garde le générateur hôte déterministe)
#   -h, --help               Afficher cette aide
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

# Appliquer d'abord --preset si fourni, puis laisser les flags explicites surcharger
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
        echo "Erreur : --preset inconnu '$PRESET' (attendu : turbo-2h ou marathon-4h)." >&2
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
      sed -n '4,44p' "$0"
      exit 0
      ;;
    *)
      echo "Option inconnue : $1" >&2
      exit 2
      ;;
  esac
done

if [[ "$ORCHESTRATOR" != "teamwork" && "$ORCHESTRATOR" != "planner" ]]; then
  echo "Erreur : --orchestrator doit valoir 'teamwork' ou 'planner'." >&2
  exit 2
fi

if [[ "$SCOUT_ORCHESTRATOR" != "planner" && "$SCOUT_ORCHESTRATOR" != "teamwork" && "$SCOUT_ORCHESTRATOR" != "print" ]]; then
  echo "Erreur : --scout-orchestrator doit valoir 'planner', 'teamwork' ou 'print'." >&2
  exit 2
fi

if [[ "$PARALLEL_TRACKS" != "1" && "$PARALLEL_TRACKS" != "2" && "$PARALLEL_TRACKS" != "3" ]]; then
  echo "Erreur : --parallel-tracks doit valoir 1, 2 ou 3." >&2
  exit 2
fi

if [[ -n "$MINUTES" ]]; then
  if ! [[ "$MINUTES" =~ ^[1-9][0-9]*$ ]]; then
    echo "Erreur : --minutes doit être un entier strictement positif (reçu : '$MINUTES')." >&2
    exit 2
  fi
  TOTAL_SEC=$((MINUTES * 60))
  DURATION_LABEL="${MINUTES}min"
else
  if ! [[ "$HOURS" =~ ^[1-9][0-9]*$ ]]; then
    echo "Erreur : --hours doit être un entier strictement positif (utilise --minutes pour ex. 90 min ; reçu : '$HOURS')." >&2
    exit 2
  fi
  TOTAL_SEC=$((HOURS * 3600))
  DURATION_LABEL="${HOURS}h"
fi

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

for bin in agy lake git timeout python3; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "Erreur : binaire requis introuvable dans PATH : $bin" >&2
    exit 1
  fi
done

for req in PROOF_PLAN.md PROGRESS.md AGENTS.md state/backlog.md "$SETTINGS_FILE"; do
  if [[ ! -f "$req" ]]; then
    echo "Erreur : fichier requis absent : $req" >&2
    exit 1
  fi
done

# Refuser de démarrer avec un arbre sale pour ne pas mélanger avec le travail en cours
if [[ -n "$(git status --porcelain)" ]]; then
  echo "Erreur : le dépôt contient des modifications non commitées." >&2
  echo "Fais un commit ou un stash avant de lancer la session autonome." >&2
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
    echo "Erreur : --resume interdit directement sur '$BRANCH_NAME'. Bascule sur une branche dédiée ou passe --branch <nom>." >&2
    exit 1
  fi
else
  if [[ -z "$BRANCH_NAME" ]]; then
    BRANCH_NAME="exp/swarm-oddperfect-${RUN_STAMP}"
  fi
fi

# Nettoyage garanti des processus enfants si le script est interrompu
ACTIVE_PIDS=()
cleanup_children() {
  for pid in "${ACTIVE_PIDS[@]:-}"; do
    if [[ -n "$pid" ]] && kill -0 "$pid" 2>/dev/null; then
      kill -TERM "$pid" 2>/dev/null || true
    fi
  done
}
trap cleanup_children EXIT INT TERM

# Redirige stdout/stderr vers le log horodaté + le terminal (tmux)
exec > >(tee -a "$LOG_FILE") 2>&1

echo "========================================================================"
echo "[$(date -Is)] Démarrage session autonome Essaim Lean 4 (OddPerfect)"
echo "  Dépôt          : $REPO_ROOT"
echo "  Preset         : ${PRESET:-custom}"
echo "  Orchestrateur  : Track A=$ORCHESTRATOR | Track B/C=$SCOUT_ORCHESTRATOR | Pistes : $PARALLEL_TRACKS"
echo "  Mode reprise   : $RESUME"
echo "  Durée max      : ${DURATION_LABEL} | Sprint cible : ${CYCLE_MINUTES}min | Seuil min : ${MIN_CYCLE_SECONDS}s"
echo "  Branche        : $BRANCH_NAME"
echo "  Effort pistes  : ${EFFORT_OVERRIDE:-default} | Effort rapports : ${REPORT_EFFORT}"
[[ -n "$MODEL_OVERRIDE" ]] && echo "  Modèle forcé   : $MODEL_OVERRIDE"
echo "  Paramètres     : $SETTINGS_FILE"
echo "  Journal        : $LOG_FILE"
echo "========================================================================"

echo ""
echo "--- Vérification quota amont (agy usage) ---"
agy usage || echo "[WARN] Impossible de lire agy usage (poursuite de la session)."
echo ""

# Créer ou basculer sur la branche dédiée (jamais directement sur main)
if [[ "$CURRENT_BRANCH" != "$BRANCH_NAME" ]]; then
  if git show-ref --verify --quiet "refs/heads/${BRANCH_NAME}"; then
    git checkout "$BRANCH_NAME"
  else
    git checkout -b "$BRANCH_NAME"
  fi
fi

# Compile explicitement tout fichier .lean ajouté ou modifié (même non encore exporté)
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
    echo "[$(date -Is)] Vérification ciblée du fichier Lean modifié/nouveau : $f"
    if ! lake env lean "$f"; then
      echo "FAIL: erreur de compilation dans $f" >&2
      failed=1
    fi
  done <<< "$files"
  return "$failed"
}

# Vérifie l'intégrité des fichiers .lean (zéro sorry/axiom/admit/unsafe/native_decide
# hors les deux conjectures ouvertes, et signature de no_odd_perfect préservée)
check_lean_integrity() {
  python3 - <<'PY'
import pathlib, re, sys

odd_file = pathlib.Path("PerfectNumber/OddPerfect.lean").read_text()
if "theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n" not in odd_file:
    print("FAIL: signature de PerfectNumber.no_odd_perfect modifiée !", file=sys.stderr)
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
            errors.append(f"{f}: primitive interdite '{tok}' détectée hors commentaire")

if errors:
    for e in errors:
        print("FAIL:", e, file=sys.stderr)
    sys.exit(1)
print("OK: intégrité syntaxique Lean vérifiée (0 primitive interdite, signature intacte).")
PY
}

# Vérifie le critère d'arrêt anticipé : no_odd_perfect entièrement prouvé sans sorry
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
    echo "[$(date -Is)] Plus aucun 'sorry' dans PerfectNumber/OddPerfect.lean ! Vérification #print axioms..."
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

# Filet de sécurité hôte : si PROGRESS.md n'a pas été mis à jour après des edits valides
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
    f"### Cycle {cycle_num} (Sprint {sprint_pad}) — {datetime.now().astimezone().isoformat(timespec='seconds')} — Checkpoint automatique hôte (code={agy_exit}, durée={elapsed}s)",
    "- **Statut** : validé par le contrôle hôte (`lake build` + `lake env lean` + zéro primitive interdite), complété automatiquement après fin/timeout du sprint.",
]
thm_re = re.compile(r"^(?:private\s+)?(?:theorem|lemma|instance)\s+([^\s:({]+)")
if changed_lean:
    lines.append("- **Fichiers Lean ajoutés/modifiés (`[PROUVÉ LEAN]`)** :")
    for f in changed_lean:
        content = pathlib.Path(f).read_text().splitlines()
        decls = [m.group(1) for ln in content if (m := thm_re.match(ln))]
        tail = ", ".join(f"`{d}`" for d in decls[-5:]) if decls else "(aucun théorème nommé)"
        lines.append(f"  - `{f}` ({len(content)} lignes, {len(decls)} théorèmes/instances ; derniers : {tail})")
if changed_notes:
    lines.append("- **Notes / scripts produits par les pistes parallèles (`proofs_or_notes/`)** :")
    for f in changed_notes:
        lines.append(f"  - `{f}`")
lines.append(f"- **Rapports de sprint** : `reports/sprint_{sprint_pad}_progress.md` et `reports/sprint_{sprint_pad}_blockers.md` (journal : `{log_file}`).")

with open("PROGRESS.md", "a", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
PY
  fi
}

# Garantit que reports/sprint_XX_progress.md et reports/sprint_XX_blockers.md existent toujours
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
        f"# Rapport d'avancement — Sprint {sprint_pad} (Cycle {cycle_num})\n\n"
        f"- **Horodatage** : `{now}`\n"
        f"- **Branche** : `{branch}`\n"
        f"- **Statut hôte** : `{status_label}` (durée `{elapsed}s`, codes Track A=`{exit_a}`, Track B=`{exit_b}`, Track C=`{exit_c}`)\n"
        f"- **Journal** : `{log_file}`\n\n"
        f"## Fichiers touchés sur le sprint\n\n```text\n{status_out or '(aucune modification)'}\n```\n\n"
        f"## Diff stat\n\n```text\n{diff_stat or '(aucun diff sur fichiers suivis)'}\n```\n",
        encoding="utf-8",
    )

blk = pathlib.Path(f"reports/sprint_{sprint_pad}_blockers.md")
if not blk.exists():
    blk.write_text(
        f"# Rapport de blocages — Sprint {sprint_pad} (Cycle {cycle_num})\n\n"
        f"- **Horodatage** : `{now}`\n"
        f"- **Statut hôte** : `{status_label}` (codes Track A=`{exit_a}`, Track B=`{exit_b}`, Track C=`{exit_c}`)\n\n"
        f"## Diagnostic automatique hôte\n"
        f"- **Sous-problème visé** : voir `state/backlog.md` et `PROGRESS.md`.\n"
        f"- **Chaîne déductive atteinte** : voir les fichiers produits dans `strategy/Strategy/Proofs/` et `proofs_or_notes/`.\n"
        f"- **Point de rupture (le « mur »)** : sprint clos avant génération manuelle du rapport de blocage (voir `{log_file}`).\n"
        f"- **Tentatives écartées** : à consolider au début du sprint suivant depuis `logs/` et `proofs_or_notes/`.\n"
        f"- **Action suivante proposée** : inspecter les fichiers partiels et poursuivre ou faire tourner la piste si bloquée 2 sprints consécutifs.\n",
        encoding="utf-8",
    )
PY
}

# Crée le snapshot horodaté dans checkpoints/sprint_XX_<YYYYMMDD_HHMM>/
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
  echo "[$(date -Is)] Snapshot sauvegardé dans ${ckpt_dir}/ (Sprint ${sprint_pad}, Cycle ${cycle_num})."
}

# Lance une voie agy avec options communes (modèle + effort)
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

# Reprend la numérotation des cycles depuis PROGRESS.md et des sprints depuis reports/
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

# Contrôle quota Gemini amont : 0 = OK/inconnu, 10 = 5h à 0 % (pause), 20 = hebdo à 0 % (arrêt)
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
    echo "[$(date -Is)] Temps imparti (${DURATION_LABEL}) atteint ou insuffisant pour un sprint utile (reste ${REMAINING}s < ${MIN_CYCLE_SECONDS}s). Fin de la session."
    break
  fi

  if check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] SUCCÈS COMPLET : PerfectNumber.no_odd_perfect prouvé sans sorry !"
    echo "========================================================================"
    break
  fi

  set +e
  QUOTA_MSG="$(check_gemini_quota_status)"
  QUOTA_RC=$?
  set -e
  if (( QUOTA_RC == 20 )); then
    echo "[$(date -Is)] [QUOTA] Quota hebdomadaire Gemini épuisé (0 %). Arrêt propre de la session."
    break
  elif (( QUOTA_RC == 10 )); then
    PAUSE_SEC=600
    if (( REMAINING - MIN_CYCLE_SECONDS < PAUSE_SEC )); then
      PAUSE_SEC=$((REMAINING - MIN_CYCLE_SECONDS))
    fi
    if (( PAUSE_SEC <= 0 )); then
      echo "[$(date -Is)] [QUOTA] Quota 5h Gemini à 0 % et temps restant insuffisant (${REMAINING}s). Fin propre."
      break
    fi
    echo "[$(date -Is)] [QUOTA] Quota 5h Gemini à 0 % — pause propre de ${PAUSE_SEC}s sans incrémenter SPRINT_NUM ni créer de commit vide..."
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
  echo "[$(date -Is)] === SPRINT ${SPRINT_PAD} / CYCLE ${CYCLE} (budget ${SOFT_TIMEOUT}s, pistes=${PARALLEL_TRACKS}, reste global ${REMAINING}s) ==="
  echo "========================================================================"

  TRACK_A_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — VOIE PRINCIPALE (Track A — Formalisation Lean 4 & Audit, budget ~${CYCLE_MINUTES} min).
1. Lis PROOF_PLAN.md, state/backlog.md, PROGRESS.md, AGENTS.md et les fiches récentes dans proofs_or_notes/track_b/. Ne rejoue aucune impasse (IMP-01 à IMP-14+).
2. Prends la piste PRIORITAIRE P1/active de Track A dans state/backlog.md (vérifie d'abord tout fichier .lean partiel ou DAG pré-validé dans proofs_or_notes/track_b/ pour CONTINUER au lieu de repartir de zéro).
3. Orchestre math-strategist (si DAG manquant), computational-prober (Python/SymPy dans proofs_or_notes/scripts/ pour falsifier avant Lean), lean-prover (RÈGLE ATOMIQUE STRICTE : écrire et compiler via 'lake env lean -DwarningAsError=true <fichier>.lean' par tranches de 250-350 lignes avant d'ajouter la tranche suivante — ne jamais écrire >600 lignes sans compilation intermédiaire !) et proof-auditor (6 contrôles : lake build, -DwarningAsError=true, #print axioms, anti-IMP-12, fidélité sémantique, rapports).
4. Invariants stricts : système module Lean v4.37.0, zéro sorry/admit/axiom/unsafe/native_decide, zéro avertissement, Assumptions n'importe jamais Strategy, instances nommées explicitement (IMP-06), zéro réduction tautologique (IMP-12), règle d'or anti-hallucination ([PROUVÉ LEAN] vs [VÉRIFIÉ NUMÉRIQUEMENT] vs [CONJECTURE / NON PROUVÉ] vs [RÉFUTÉ]).
5. Marge d'audit obligatoire (IMP-11) : garde au moins ${AUDIT_MARGIN} min avant la fin du sprint pour proof-auditor et pour écrire/mettre à jour :
   - reports/sprint_${SPRINT_PAD}_progress.md (format reports/TEMPLATE_progress.md),
   - reports/sprint_${SPRINT_PAD}_blockers.md (format strict en 5 sections reports/TEMPLATE_blockers.md),
   - state/backlog.md (incrémente sprints_bloques si bloqué ; bascule en 'blocked' si >= 2) et PROGRESS.md.
   Ne lance pas de git commit/push (le script hôte valide, fait le snapshot checkpoints/ et commite)."

  TRACK_B_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — VOIE EXPLORATOIRE PARALLÈLE (Track B — Recherche mathématique & Falsification SymPy/Python, budget ~${CYCLE_MINUTES} min).
RÈGLE D'ISOLATION ABSOLUE (ZÉRO CONFLIT AVEC TRACK A) :
- Tu es en LECTURE SEULE sur tous les fichiers .lean, PROGRESS.md, state/backlog.md et .lake/.
- NE MODIFIE JAMAIS strategy/, assumptions/, PerfectNumber/, PROGRESS.md ni state/backlog.md.
- NE LANCE JAMAIS lake build (les sondes lecture seule 'lake env lean --stdin' sont autorisées).
- Écris EXCLUSIVEMENT dans :
  * proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md
  * proofs_or_notes/scripts/sprint_${SPRINT_PAD}_trackB_*.py

MISSION :
1. Lis state/backlog.md, PROGRESS.md (IMP-01 à IMP-14+) et PROOF_PLAN.md. Choisis la première piste 'todo' marquée Track B (distincte de la piste P1 de Track A).
2. EXÉCUTION SYNCHRONE OBLIGATOIRE (anti-abandon Sprint 25) : exécute directement les scripts Python/SymPy/NumPy (dans proofs_or_notes/scripts/) et les sondes lecture seule 'lake env lean --stdin' dans ton tour principal (ou via run_workflow synchrone). NE TERMINE JAMAIS ton tour en attente passive de sous-agents asynchrones sans avoir d'abord écrit le DAG complet proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md sur disque ! Si tu délègues à math-strategist / computational-prober, attends explicitement ou rédige toi-même les scripts et le DAG avant de rendre la main.
3. Règle anti-hallucination : étiquette chaque énoncé [ESQUISSE COMPLÈTE], [VÉRIFIÉ NUMÉRIQUEMENT], [CONJECTURE / NON PROUVÉ] ou [RÉFUTÉ + CONTRE-EXEMPLE].
4. Livre dans proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md :
   - soit un DAG complet prêt-à-formaliser par Track A au sprint suivant (avec signatures Lean exactes et batterie de tests passés),
   - soit une fiche de blocage stricte en 5 sections (sous-problème, chaîne 1->k, point de rupture, tentatives écartées + contre-exemples, action suivante) prête à fusionner dans reports/sprint_${SPRINT_PAD}_blockers.md."

  TRACK_C_PROMPT="Sprint ${SPRINT_PAD} (Cycle ${CYCLE}) — VOIE EXPLORATOIRE PARALLÈLE (Track C — 2e piste Recherche & Contre-exemples SymPy, budget ~${CYCLE_MINUTES} min).
RÈGLE D'ISOLATION ABSOLUE (ZÉRO CONFLIT AVEC TRACK A ET TRACK B) :
- LECTURE SEULE sur tous les .lean, PROGRESS.md, state/backlog.md et .lake/. NE LANCE JAMAIS lake build.
- Écris EXCLUSIVEMENT dans :
  * proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md
  * proofs_or_notes/scripts/sprint_${SPRINT_PAD}_trackC_*.py

MISSION :
1. Lis state/backlog.md et PROGRESS.md. Choisis la 2e piste 'todo' marquée Track B (distincte de Track A et de la 1re piste Track B) — par ex. Verrou B/C ou Axe 3/4.
2. Utilise math-strategist + computational-prober (Python/SymPy + sondes Lean --stdin) pour falsifier les lemmes candidats, tester le filtre anti-spoof descartesSpoof et produire soit un DAG prêt-à-formaliser, soit un diagnostic de blocage en 5 sections dans proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md."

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
    echo "[$(date -Is)] [Track B] Lancement en parallèle (${SCOUT_ORCHESTRATOR}, log : ${TRACK_B_LOG})..."
    (
      run_agy_worker "$SCOUT_ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_B_PROMPT"
    ) > "$TRACK_B_LOG" 2>&1 &
    PID_B=$!
    ACTIVE_PIDS+=("$PID_B")
  fi

  if (( PARALLEL_TRACKS >= 3 )); then
    echo "[$(date -Is)] [Track C] Lancement en parallèle (${SCOUT_ORCHESTRATOR}, log : ${TRACK_C_LOG})..."
    (
      run_agy_worker "$SCOUT_ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_C_PROMPT"
    ) > "$TRACK_C_LOG" 2>&1 &
    PID_C=$!
    ACTIVE_PIDS+=("$PID_C")
  fi

  echo "[$(date -Is)] [Track A] Lancement voie principale Lean (${ORCHESTRATOR}, effort=${EFFORT_OVERRIDE})..."
  run_agy_worker "$ORCHESTRATOR" "$EFFORT_OVERRIDE" "$SOFT_TIMEOUT" "$HARD_TIMEOUT" "$TRACK_A_PROMPT"
  EXIT_A=$?

  if [[ -n "$PID_B" ]]; then
    echo "[$(date -Is)] [Track B] Attente fin de la voie exploratoire B..."
    wait "$PID_B"
    EXIT_B=$?
    echo "[$(date -Is)] [Track B] Terminée (code=${EXIT_B}, log=${TRACK_B_LOG})."
  fi

  if [[ -n "$PID_C" ]]; then
    echo "[$(date -Is)] [Track C] Attente fin de la voie exploratoire C..."
    wait "$PID_C"
    EXIT_C=$?
    echo "[$(date -Is)] [Track C] Terminée (code=${EXIT_C}, log=${TRACK_C_LOG})."
  fi
  set -e
  ACTIVE_PIDS=()

  CYCLE_END="$(date +%s)"
  CYCLE_ELAPSED=$((CYCLE_END - CYCLE_START))
  echo "[$(date -Is)] Fin des pistes du Sprint ${SPRINT_PAD} / Cycle ${CYCLE} (durée=${CYCLE_ELAPSED}s, A=${EXIT_A}, B=${EXIT_B}, C=${EXIT_C})."

  # Contrôle déterministe hôte après le sprint
  echo "[$(date -Is)] Contrôle post-sprint : lake build + fichiers Lean modifiés + intégrité..."
  LEAN_OK=0
  if lake build && check_changed_lean_files && check_lean_integrity; then
    LEAN_OK=1
    echo "[$(date -Is)] Sprint ${SPRINT_PAD} VALIDÉ par le compilateur Lean."
  else
    echo "[$(date -Is)] [WARN] Sprint ${SPRINT_PAD} NON VALIDE (échec lake build, fichier Lean isolé ou intégrité)."
    echo "[$(date -Is)] Restauration des fichiers .lean uniquement (PROGRESS.md, backlog, proofs_or_notes/ et reports/ préservés)."
    git reset -q -- '*.lean' 2>/dev/null || true
    git checkout -- '*.lean' 2>/dev/null || true
    git clean -fd -- '*.lean' 2>/dev/null || true
    {
      echo ""
      echo "### Cycle ${CYCLE} (Sprint ${SPRINT_PAD}) — $(date -Is) — ÉCHEC DE VALIDATION HÔTE (rollback .lean automatique)"
      echo "- Le contrôle hôte \`lake build\` / \`lake env lean\` / intégrité a échoué (durée=${CYCLE_ELAPSED}s, A=${EXIT_A}, B=${EXIT_B}, C=${EXIT_C})."
      echo "- Les fichiers \`.lean\` modifiés ont été restaurés au dernier commit vert ; les notes/scripts \`proofs_or_notes/\` et les rapports ont été préservés (journal : \`${LOG_FILE}\`)."
    } >> PROGRESS.md
  fi

  # Consolidation rapide des rapports (effort high) si pistes parallèles actives ou rapports manquants
  NEED_CONSOLIDATION=0
  if [[ ! -f "reports/sprint_${SPRINT_PAD}_progress.md" || ! -f "reports/sprint_${SPRINT_PAD}_blockers.md" ]]; then
    NEED_CONSOLIDATION=1
  elif (( PARALLEL_TRACKS >= 2 )) && [[ -f "proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackB_dag.md" || -f "proofs_or_notes/track_b/sprint_${SPRINT_PAD}_trackC_dag.md" ]]; then
    NEED_CONSOLIDATION=1
  fi

  if [[ "$NEED_CONSOLIDATION" -eq 1 && "$REPORT_EFFORT" != "none" ]]; then
    NOW="$(date +%s)"
    if (( DEADLINE - NOW > 120 )); then
      echo "[$(date -Is)] Consolidation rapide des rapports Sprint ${SPRINT_PAD} (effort=${REPORT_EFFORT}, max 150s)..."
      CONSOLIDATE_PROMPT="Consolidation rapide de fin de Sprint ${SPRINT_PAD} (Cycle ${CYCLE}, budget max 2 min, statut Lean=${LEAN_OK}).
NE MODIFIE AUCUN FICHIER .lean.
1. Lis git status/diff, PROGRESS.md, state/backlog.md, et les sorties éventuelles de proofs_or_notes/track_b/sprint_${SPRINT_PAD}_*.md.
2. Crée ou complète en fusionnant Track A + Track B/C :
   - reports/sprint_${SPRINT_PAD}_progress.md (selon reports/TEMPLATE_progress.md, en distinguant strictement [PROUVÉ LEAN], [VÉRIFIÉ NUMÉRIQUEMENT], [ESQUISSE COMPLÈTE], [CONJECTURE / NON PROUVÉ] et [RÉFUTÉ + CONTRE-EXEMPLE]),
   - reports/sprint_${SPRINT_PAD}_blockers.md (selon reports/TEMPLATE_blockers.md : 5 sections obligatoires),
   - state/backlog.md (mets à jour les statuts et applique la règle de rotation si sprints_bloques >= 2)."
      set +e
      run_agy_worker "print" "$REPORT_EFFORT" 150 180 "$CONSOLIDATE_PROMPT" >/dev/null 2>&1
      CONS_EXIT=$?
      set -e
      echo "[$(date -Is)] Fin du consolidateur Sprint ${SPRINT_PAD} (code=${CONS_EXIT})."
      if ! check_lean_integrity; then
        echo "[$(date -Is)] [WARN] Intégrité Lean altérée pendant la consolidation : restauration .lean."
        git reset -q -- '*.lean' 2>/dev/null || true
        git checkout -- '*.lean' 2>/dev/null || true
        git clean -fd -- '*.lean' 2>/dev/null || true
        LEAN_OK=0
      fi
    fi
  fi

  # Filet de sécurité déterministe : garantit toujours la présence des rapports et de PROGRESS.md
  STATUS_LABEL="VALIDÉ"
  if [[ "$LEAN_OK" -eq 0 ]]; then
    STATUS_LABEL="ROLLBACK_LEAN"
  else
    append_auto_progress_if_missing "$SPRINT_PAD" "$CYCLE" "$EXIT_A" "$CYCLE_ELAPSED"
  fi
  ensure_sprint_reports_exist "$SPRINT_PAD" "$CYCLE" "$STATUS_LABEL" "$CYCLE_ELAPSED" "$EXIT_A" "$EXIT_B" "$EXIT_C"

  # Snapshot horodaté dans checkpoints/ + commit Git automatique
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

  echo "--- Suivi quota post-sprint ${SPRINT_PAD} (agy usage) ---"
  agy usage || true

  # Vérification d'arrêt anticipé immédiat après commit vert
  if [[ "$LEAN_OK" -eq 1 ]] && check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] SUCCÈS COMPLET : PerfectNumber.no_odd_perfect prouvé sans sorry !"
    echo "========================================================================"
    break
  fi

  # Backoff automatique en cas d'erreur rapide sans progrès (ex. quota 5h atteint)
  if (( EXIT_A != 0 )) || (( CYCLE_ELAPSED < 45 && HAS_CHANGES == 0 )); then
    NOW="$(date +%s)"
    REMAINING=$((DEADLINE - NOW))
    SLEEP_TIME="$BACKOFF_SECONDS"
    if (( REMAINING - 180 < SLEEP_TIME )); then
      SLEEP_TIME=$((REMAINING - 180))
    fi
    if (( SLEEP_TIME > 0 )); then
      echo "[$(date -Is)] [BACKOFF] Sortie rapide ou erreur (A=${EXIT_A}, B=${EXIT_B}, durée=${CYCLE_ELAPSED}s). Pause de ${SLEEP_TIME}s..."
      sleep "$SLEEP_TIME"
    fi
  fi
done

echo ""
echo "========================================================================"
echo "[$(date -Is)] Session autonome terminée après Sprint ${SPRINT_PAD:-00} / Cycle ${CYCLE}."
echo "Revue post-run recommandée :"
echo "  git log --oneline main..${BRANCH_NAME}"
echo "  ls -la reports/ checkpoints/"
echo "  cat state/backlog.md"
echo "  lake build"
echo "  grep -rnE '\\b(sorry|axiom|admit|unsafe|native_decide)\\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/"
echo "========================================================================"
