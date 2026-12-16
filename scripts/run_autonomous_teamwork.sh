#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# Session autonome Lean 4 (7h max, arrêt anticipé si OddPerfect est complété)
# ==============================================================================
# Enchaîne des cycles bornés (20 min par défaut) avec :
#   - agy --mode auto --sandbox --settings .agents/autonomous-settings.json
#   - branche Git dédiée (ne modifie jamais main directement)
#   - validation déterministe hôte (lake build + audit primitives + signature)
#   - commit automatique sur chaque cycle vert (contourne .git/index.lock RO)
#   - rollback automatique des .lean cassés tout en préservant PROGRESS.md
#   - arrêt anticipé dès que PerfectNumber.no_odd_perfect est prouvé sans sorry
#
# Usage :
#   ./scripts/run_autonomous_teamwork.sh [options]
#
# Options :
#   --hours <N>              Durée maximale en heures (défaut : 7)
#   --cycle-minutes <M>      Durée cible d'un cycle en minutes (défaut : 20)
#   --orchestrator <mode>    teamwork (défaut, /teamwork [skip-interview])
#                            ou planner (--agent proof-planner)
#   --branch <nom>           Nom de la branche dédiée (défaut : horodaté)
#   -h, --help               Afficher cette aide
# ==============================================================================

HOURS=7
CYCLE_MINUTES=20
ORCHESTRATOR="teamwork"
BRANCH_NAME=""
SETTINGS_FILE=".agents/autonomous-settings.json"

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
    --orchestrator)
      ORCHESTRATOR="$2"
      shift 2
      ;;
    --branch)
      BRANCH_NAME="$2"
      shift 2
      ;;
    -h|--help)
      sed -n '3,26p' "$0"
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

RUN_STAMP="$(date +%Y%m%d_%H%M)"
mkdir -p logs
LOG_FILE="logs/lean_run_${RUN_STAMP}.log"

if [[ -z "$BRANCH_NAME" ]]; then
  BRANCH_NAME="exp/teamwork-oddperfect-${RUN_STAMP}"
fi

# Redirige stdout/stderr vers le log horodaté + le terminal (tmux)
exec > >(tee -a "$LOG_FILE") 2>&1

echo "========================================================================"
echo "[$(date -Is)] Démarrage session autonome Lean 4 (OddPerfect)"
echo "  Dépôt        : $REPO_ROOT"
echo "  Orchestrateur: $ORCHESTRATOR"
echo "  Durée max    : ${HOURS}h | Cycle cible : ${CYCLE_MINUTES}min"
echo "  Branche      : $BRANCH_NAME"
echo "  Paramètres   : $SETTINGS_FILE"
echo "  Journal      : $LOG_FILE"
echo "========================================================================"

echo ""
echo "--- Vérification quota amont (agy usage) ---"
agy usage || echo "[WARN] Impossible de lire agy usage (poursuite de la session)."
echo ""

# Créer ou basculer sur la branche dédiée (jamais directement sur main)
if git show-ref --verify --quiet "refs/heads/${BRANCH_NAME}"; then
  git checkout "$BRANCH_NAME"
else
  git checkout -b "$BRANCH_NAME"
fi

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
# Retire commentaires simples et blocs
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

TOTAL_SEC=$((HOURS * 3600))
CYCLE_SEC=$((CYCLE_MINUTES * 60))
START_EPOCH="$(date +%s)"
DEADLINE=$((START_EPOCH + TOTAL_SEC))
CYCLE=0

while true; do
  NOW="$(date +%s)"
  REMAINING=$((DEADLINE - NOW))
  if (( REMAINING < 120 )); then
    echo "[$(date -Is)] Temps imparti (${HOURS}h) atteint (reste ${REMAINING}s). Fin de la session."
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
  if (( REMAINING - 120 < SOFT_TIMEOUT )); then
    SOFT_TIMEOUT=$((REMAINING - 120))
  fi
  HARD_TIMEOUT=$((SOFT_TIMEOUT + 180))

  echo ""
  echo "========================================================================"
  echo "[$(date -Is)] === CYCLE ${CYCLE} (budget ${SOFT_TIMEOUT}s, reste global ${REMAINING}s) ==="
  echo "========================================================================"

  CYCLE_PROMPT="Cycle ${CYCLE} d'une session autonome Lean 4 (budget ~${CYCLE_MINUTES} min).
1. Lis PROOF_PLAN.md, PROGRESS.md et AGENTS.md. Ne rejoue aucune impasse de PROGRESS.md.
2. Reprends exactement au prochain jalon non complété (P1 -> P7) en orchestrant math-strategist (esquisse atomique + cas limites + anti-spoof), lean-prover (formalisation pas à pas + lake build ciblé) et proof-auditor (lake build + #print axioms + fidélité sémantique).
3. Respecte strictement : système module Lean v4.37.0, zéro sorry/admit/axiom/unsafe/native_decide, zéro avertissement, Assumptions n'importe jamais Strategy, aucune signature existante affaiblie.
4. Avant la fin du cycle, vérifie que 'lake build' passe intégralement et mets à jour PROGRESS.md (jalon travaillé, lemmes prouvés et leurs axiomes, impasses rencontrées, prochaine action exacte). Ne tente pas de git push (le script hôte commite automatiquement après vérification)."

  set +e
  if [[ "$ORCHESTRATOR" == "teamwork" ]]; then
    timeout --signal=TERM --kill-after=60 "${HARD_TIMEOUT}s" \
      agy -p "/teamwork [skip-interview] ${CYCLE_PROMPT}" \
        --print-timeout "${SOFT_TIMEOUT}s" \
        --mode auto \
        --sandbox \
        --settings "$SETTINGS_FILE"
  else
    timeout --signal=TERM --kill-after=60 "${HARD_TIMEOUT}s" \
      agy --agent proof-planner -p "${CYCLE_PROMPT}" \
        --print-timeout "${SOFT_TIMEOUT}s" \
        --mode auto \
        --sandbox \
        --settings "$SETTINGS_FILE"
  fi
  AGY_EXIT=$?
  set -e

  echo "[$(date -Is)] Fin de l'exécution agy du cycle ${CYCLE} (code=${AGY_EXIT})."

  # Contrôle déterministe hôte après le cycle
  echo "[$(date -Is)] Contrôle post-cycle : lake build + intégrité Lean..."
  if lake build && check_lean_integrity; then
    echo "[$(date -Is)] Cycle ${CYCLE} VALIDÉ par le compilateur Lean."
    if [[ -n "$(git status --porcelain)" ]]; then
      git add -A -- ':!logs'
      if ! git diff --cached --quiet; then
        git commit -m "chore(teamwork): checkpoint cycle ${CYCLE} validated by lake build"
      fi
    else
      echo "[$(date -Is)] Aucune modification de fichier sur ce cycle."
    fi
  else
    echo "[$(date -Is)] [WARN] Cycle ${CYCLE} NON VALIDE (échec lake build ou intégrité)."
    echo "[$(date -Is)] Restauration des fichiers Lean au dernier commit vert (PROGRESS.md préservé)."
    git checkout -- '*.lean' 2>/dev/null || true
    # Supprimer les fichiers .lean non suivis cassés sans toucher à PROGRESS.md ni logs/
    git clean -fd -- '*.lean' 2>/dev/null || true
    {
      echo ""
      echo "### Cycle ${CYCLE} — $(date -Is) — ÉCHEC DE VALIDATION HÔTE (rollback automatique)"
      echo "- Le contrôle hôte \`lake build\` / intégrité Lean a échoué en fin de cycle (code agy=${AGY_EXIT})."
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
done

echo ""
echo "========================================================================"
echo "[$(date -Is)] Session autonome terminée après ${CYCLE} cycle(s)."
echo "Revue post-run recommandée :"
echo "  git log --oneline main..${BRANCH_NAME}"
echo "  cat PROGRESS.md"
echo "  lake build"
echo "  grep -rnE '\\b(sorry|axiom|admit|unsafe|native_decide)\\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/"
echo "========================================================================"
