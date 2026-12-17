#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# Session autonome Lean 4 (7h max, arrêt anticipé si OddPerfect est complété)
# ==============================================================================
# Enchaîne des cycles bornés (35 min par défaut) avec :
#   - agy --mode auto --sandbox --settings .agents/autonomous-settings.json
#   - branche Git dédiée (ne modifie jamais main directement)
#   - validation déterministe hôte : lake build + compilation des .lean non
#     encore importés + audit primitives interdites + signature no_odd_perfect
#   - commit automatique sur chaque cycle vert (contourne .git/index.lock RO)
#   - mise à jour automatique de PROGRESS.md si le cycle est coupé par timeout
#   - backoff automatique (5 min) en cas d'erreur rapide / quota temporaire
#   - rollback automatique des .lean cassés tout en préservant PROGRESS.md
#   - arrêt anticipé dès que PerfectNumber.no_odd_perfect est prouvé sans sorry
#
# Usage :
#   ./scripts/run_autonomous_teamwork.sh [options]
#
# Options :
#   --hours <N>              Durée maximale en heures (défaut : 7)
#   --cycle-minutes <M>      Durée cible d'un cycle en minutes (défaut : 35)
#   --min-cycle-seconds <S>  Temps restant minimal pour lancer un cycle (défaut : 900)
#   --orchestrator <mode>    teamwork (défaut, /teamwork [skip-interview])
#                            ou planner (--agent proof-planner)
#   --branch <nom>           Nom de la branche dédiée (défaut : horodaté)
#   --resume                 Reprendre sur la branche dédiée courante (interdit sur main)
#   --model <nom>            Forcer explicitement un modèle agy (optionnel)
#   --effort <niveau>        Forcer explicitement l'effort agy (optionnel)
#   -h, --help               Afficher cette aide
# ==============================================================================

HOURS=7
CYCLE_MINUTES=35
MIN_CYCLE_SECONDS=900
ORCHESTRATOR="teamwork"
BRANCH_NAME=""
RESUME=0
MODEL_OVERRIDE=""
EFFORT_OVERRIDE=""
SETTINGS_FILE=".agents/autonomous-settings.json"
BACKOFF_SECONDS=300

while [[ $# -gt 0 ]]; do
  case "$1" in
    --hours)
      HOURS="$2"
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
    --orchestrator)
      ORCHESTRATOR="$2"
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
    -h|--help)
      sed -n '3,32p' "$0"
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

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

for bin in agy lake git timeout python3; do
  if ! command -v "$bin" >/dev/null 2>&1; then
    echo "Erreur : binaire requis introuvable dans PATH : $bin" >&2
    exit 1
  fi
done

for req in PROOF_PLAN.md PROGRESS.md AGENTS.md "$SETTINGS_FILE"; do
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
mkdir -p logs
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
    BRANCH_NAME="exp/teamwork-oddperfect-${RUN_STAMP}"
  fi
fi

# Redirige stdout/stderr vers le log horodaté + le terminal (tmux)
exec > >(tee -a "$LOG_FILE") 2>&1

echo "========================================================================"
echo "[$(date -Is)] Démarrage session autonome Lean 4 (OddPerfect)"
echo "  Dépôt        : $REPO_ROOT"
echo "  Orchestrateur: $ORCHESTRATOR"
echo "  Mode reprise : $RESUME"
echo "  Durée max    : ${HOURS}h | Cycle cible : ${CYCLE_MINUTES}min | Seuil min : ${MIN_CYCLE_SECONDS}s"
echo "  Branche      : $BRANCH_NAME"
echo "  Paramètres   : $SETTINGS_FILE"
[[ -n "$MODEL_OVERRIDE" ]] && echo "  Modèle forcé : $MODEL_OVERRIDE"
[[ -n "$EFFORT_OVERRIDE" ]] && echo "  Effort forcé : $EFFORT_OVERRIDE"
echo "  Journal      : $LOG_FILE"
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

# Compile explicitement tout fichier .lean ajouté ou modifié (même s'il n'est pas
# encore ré-exporté dans Proofs.lean et donc ignoré par `lake build` par défaut)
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
    # Retire commentaires blocs /- ... -/ (y compris imbriqués) et lignes -- ...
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

# Si le cycle a produit du code Lean valide mais a été coupé avant d'éditer PROGRESS.md,
# consigne automatiquement un résumé factuel pour que le cycle suivant reprenne sans doublon.
append_auto_progress_if_missing() {
  local cycle_num="$1"
  local agy_exit="$2"
  local elapsed="$3"
  if git diff --quiet -- PROGRESS.md; then
    python3 - "$cycle_num" "$agy_exit" "$elapsed" "$LOG_FILE" <<'PY'
import pathlib, re, subprocess, sys
from datetime import datetime

cycle_num, agy_exit, elapsed, log_file = sys.argv[1:5]
status_out = subprocess.check_output(["git", "status", "--porcelain", "-uall"], text=True)
changed_lean = []
for line in status_out.splitlines():
    if len(line) < 4:
        continue
    p = line[3:].split(" -> ")[-1].strip('"')
    if p.endswith(".lean") and pathlib.Path(p).is_file():
        changed_lean.append(p)

if not changed_lean:
    sys.exit(0)

lines = [
    "",
    f"### Cycle {cycle_num} — {datetime.now().astimezone().isoformat(timespec='seconds')} — Checkpoint automatique hôte (code agy={agy_exit}, durée={elapsed}s)",
    "- **Statut** : compilé et validé par le contrôle hôte (`lake build` + `lake env lean` + zéro primitive interdite), mais interrompu avant mise à jour manuelle de `PROGRESS.md`.",
    "- **Fichiers Lean ajoutés/modifiés** :",
]
thm_re = re.compile(r"^(?:private\s+)?(?:theorem|lemma|instance)\s+([^\s:({]+)")
for f in changed_lean:
    content = pathlib.Path(f).read_text().splitlines()
    decls = [m.group(1) for ln in content if (m := thm_re.match(ln))]
    tail = ", ".join(f"`{d}`" for d in decls[-5:]) if decls else "(aucun théorème nommé)"
    lines.append(f"  - `{f}` ({len(content)} lignes, {len(decls)} théorèmes/instances ; derniers : {tail})")
lines.append(f"- **Prochaine action** : inspecter les fichiers ci-dessus et poursuivre exactement là où le Cycle {cycle_num} s'est arrêté (journal : `{log_file}`).")

with open("PROGRESS.md", "a", encoding="utf-8") as fh:
    fh.write("\n".join(lines) + "\n")
PY
  fi
}

# Reprend la numérotation des cycles à partir du dernier "### Cycle N" présent dans PROGRESS.md
CYCLE="$(python3 - <<'PY'
import pathlib, re
txt = pathlib.Path("PROGRESS.md").read_text()
nums = [int(m.group(1)) for m in re.finditer(r"^### Cycle (\d+)\b", txt, re.M)]
print(max(nums) if nums else 0)
PY
)"

TOTAL_SEC=$((HOURS * 3600))
CYCLE_SEC=$((CYCLE_MINUTES * 60))
START_EPOCH="$(date +%s)"
DEADLINE=$((START_EPOCH + TOTAL_SEC))

EXTRA_AGY_ARGS=()
[[ -n "$MODEL_OVERRIDE" ]] && EXTRA_AGY_ARGS+=(--model "$MODEL_OVERRIDE")
[[ -n "$EFFORT_OVERRIDE" ]] && EXTRA_AGY_ARGS+=(--effort "$EFFORT_OVERRIDE")

while true; do
  NOW="$(date +%s)"
  REMAINING=$((DEADLINE - NOW))
  if (( REMAINING < MIN_CYCLE_SECONDS )); then
    echo "[$(date -Is)] Temps imparti (${HOURS}h) atteint ou insuffisant pour un cycle utile (reste ${REMAINING}s < ${MIN_CYCLE_SECONDS}s). Fin de la session."
    break
  fi

  if check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] SUCCÈS COMPLET : PerfectNumber.no_odd_perfect prouvé sans sorry !"
    echo "========================================================================"
    break
  fi

  CYCLE=$((CYCLE + 1))
  SOFT_TIMEOUT="$CYCLE_SEC"
  if (( REMAINING - 180 < SOFT_TIMEOUT )); then
    SOFT_TIMEOUT=$((REMAINING - 180))
  fi
  HARD_TIMEOUT=$((SOFT_TIMEOUT + 180))

  echo ""
  echo "========================================================================"
  echo "[$(date -Is)] === CYCLE ${CYCLE} (budget ${SOFT_TIMEOUT}s, reste global ${REMAINING}s) ==="
  echo "========================================================================"

  CYCLE_PROMPT="Cycle ${CYCLE} d'une session autonome Lean 4 (budget ~${CYCLE_MINUTES} min).
1. Lis PROOF_PLAN.md, PROGRESS.md et AGENTS.md. Ne rejoue aucune impasse de PROGRESS.md (IMP-01 à IMP-12 et toute impasse ultérieure).
2. Reprends exactement au prochain jalon non complété de PROOF_PLAN.md en vérifiant d'abord les fichiers déjà présents afin de CONTINUER tout travail partiel au lieu de repartir de zéro.
3. Orchestre math-strategist (esquisse atomique + vérification des cas limites + anti-spoof), lean-prover (formalisation modulaire par blocs de 300-800 lignes + lake build ciblé) et proof-auditor (lake build + -DwarningAsError=true + #print axioms + contrôle anti-IMP-12 et fidélité sémantique).
4. Respecte strictement : système module Lean v4.37.0, zéro sorry/admit/axiom/unsafe/native_decide, zéro avertissement, Assumptions n'importe jamais Strategy, aucune signature existante affaiblie, instances paramétrées par un littéral nommées explicitement (IMP-06), et aucune réduction tautologique (IMP-12 : jamais '∀ B, GoalNoOddPerfectBelowStmt B' en hypothèse ni '∃ B, GoalNoOddPerfectBelowStmt B → ... → OddPerfectTarget' en conclusion). Déclare explicitement toute hypothèse externe utilisée.
5. Respecte IMP-11 : garde au moins 7 min de marge avant la fin du cycle pour l'audit proof-auditor et la mise à jour de PROGRESS.md (ne lance jamais un nouveau gros bloc à moins de 12 min du timeout). Ne tente pas de git push (le script hôte valide et commite automatiquement)."

  CYCLE_START="$(date +%s)"
  set +e
  if [[ "$ORCHESTRATOR" == "teamwork" ]]; then
    timeout --signal=TERM --kill-after=60 "${HARD_TIMEOUT}s" \
      agy -p "/teamwork [skip-interview] ${CYCLE_PROMPT}" \
        --print-timeout "${SOFT_TIMEOUT}s" \
        --mode auto \
        --sandbox \
        --settings "$SETTINGS_FILE" \
        "${EXTRA_AGY_ARGS[@]}"
  else
    timeout --signal=TERM --kill-after=60 "${HARD_TIMEOUT}s" \
      agy --agent proof-planner -p "${CYCLE_PROMPT}" \
        --print-timeout "${SOFT_TIMEOUT}s" \
        --mode auto \
        --sandbox \
        --settings "$SETTINGS_FILE" \
        "${EXTRA_AGY_ARGS[@]}"
  fi
  AGY_EXIT=$?
  set -e
  CYCLE_END="$(date +%s)"
  CYCLE_ELAPSED=$((CYCLE_END - CYCLE_START))

  echo "[$(date -Is)] Fin de l'exécution agy du cycle ${CYCLE} (code=${AGY_EXIT}, durée=${CYCLE_ELAPSED}s)."

  # Contrôle déterministe hôte après le cycle
  echo "[$(date -Is)] Contrôle post-cycle : lake build + fichiers Lean modifiés + intégrité..."
  HAS_CHANGES=0
  if [[ -n "$(git status --porcelain)" ]]; then
    HAS_CHANGES=1
  fi

  if lake build && check_changed_lean_files && check_lean_integrity; then
    echo "[$(date -Is)] Cycle ${CYCLE} VALIDÉ par le compilateur Lean."
    if [[ "$HAS_CHANGES" -eq 1 ]]; then
      append_auto_progress_if_missing "$CYCLE" "$AGY_EXIT" "$CYCLE_ELAPSED"
      git add -A
      git reset -q -- logs .lake 2>/dev/null || true
      if ! git diff --cached --quiet; then
        git commit -m "chore(teamwork): checkpoint cycle ${CYCLE} validated by lake build"
      fi
    else
      echo "[$(date -Is)] Aucune modification de fichier sur ce cycle."
    fi
  else
    echo "[$(date -Is)] [WARN] Cycle ${CYCLE} NON VALIDE (échec lake build, fichier Lean isolé ou intégrité)."
    echo "[$(date -Is)] Restauration des fichiers Lean au dernier commit vert (PROGRESS.md préservé)."
    git reset -q -- '*.lean' 2>/dev/null || true
    git checkout -- '*.lean' 2>/dev/null || true
    git clean -fd -- '*.lean' 2>/dev/null || true
    {
      echo ""
      echo "### Cycle ${CYCLE} — $(date -Is) — ÉCHEC DE VALIDATION HÔTE (rollback automatique)"
      echo "- Le contrôle hôte \`lake build\` / \`lake env lean\` / intégrité a échoué en fin de cycle (code agy=${AGY_EXIT}, durée=${CYCLE_ELAPSED}s)."
      echo "- Les fichiers \`.lean\` modifiés sur ce cycle ont été restaurés au dernier commit vert ; consulter \`${LOG_FILE}\` pour le diagnostic exact avant de reprendre."
    } >> PROGRESS.md
    git add PROGRESS.md
    if ! git diff --cached --quiet; then
      git commit -m "chore(teamwork): record failed cycle ${CYCLE} after automatic rollback"
    fi
  fi

  # Vérification d'arrêt anticipé immédiat après commit vert
  if check_odd_perfect_complete; then
    echo "========================================================================"
    echo "[$(date -Is)] SUCCÈS COMPLET : PerfectNumber.no_odd_perfect prouvé sans sorry !"
    echo "========================================================================"
    break
  fi

  # Backoff automatique en cas d'erreur agy ou de sortie très rapide sans progrès (ex. quota 5h atteint)
  if (( AGY_EXIT != 0 )) || (( CYCLE_ELAPSED < 45 && HAS_CHANGES == 0 )); then
    NOW="$(date +%s)"
    REMAINING=$((DEADLINE - NOW))
    SLEEP_TIME="$BACKOFF_SECONDS"
    if (( REMAINING - 180 < SLEEP_TIME )); then
      SLEEP_TIME=$((REMAINING - 180))
    fi
    if (( SLEEP_TIME > 0 )); then
      echo "[$(date -Is)] [BACKOFF] Sortie rapide ou erreur (code=${AGY_EXIT}, durée=${CYCLE_ELAPSED}s, changements=${HAS_CHANGES})."
      echo "--- Vérification quota (agy usage) ---"
      agy usage || true
      echo "[$(date -Is)] Pause de ${SLEEP_TIME}s avant le prochain cycle..."
      sleep "$SLEEP_TIME"
    fi
  fi
done

echo ""
echo "========================================================================"
echo "[$(date -Is)] Session autonome terminée après le cycle ${CYCLE}."
echo "Revue post-run recommandée :"
echo "  git log --oneline main..${BRANCH_NAME}"
echo "  cat PROGRESS.md"
echo "  lake build"
echo "  grep -rnE '\\b(sorry|axiom|admit|unsafe|native_decide)\\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/"
echo "========================================================================"
