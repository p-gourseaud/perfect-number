#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# Vérification isolée des preuves externes Lean 4 (RH/GRH & abc/Effective abc)
# ==============================================================================
# Ce script vérifie localement les preuves formelles externes référencées en
# git submodules sous `external/` SANS modifier ni polluer le `lakefile.toml`
# ni la toolchain (`v4.37.0`) racine de `perfect-number`.
#
# Usage :
#   ./scripts/verify_external_proofs.sh [options]
#
# Options :
#   --rh               Vérifier RH & GRH (`external/riemann-hypothesis`, Lean v4.37.0)
#   --abc              Vérifier abc & Effective abc (`external/openai-math`, 585 modules)
#   --four-term        Vérifier MinimalFourTermException + pont k=4 (`openai-math`, 850 modules)
#   --higher-abc       Vérifier SharpHigherABC (`openai-math`, 883 modules)
#   --erh              Vérifier ERH + GRH + Hecke/Artin (`openai-math`, 1 081 modules)
#   --all              Vérifier --rh et --abc (défaut si aucune cible indiquée)
#   --all-extended     Vérifier --rh, --abc, --four-term, --higher-abc et --erh
#   --from-source      Pour --rh : recompiler `Main` sans cache grh-lean (vérification
#                      indépendante complète des 827 fichiers ; ~plusieurs heures)
#   --batch-size <N>   Nombre max de modules OAI compilés en parallèle par vague
#                      dans `external/verify-abc` (défaut : 4, sûr sur 16-20 Go RAM)
#   -h, --help         Afficher cette aide
# ==============================================================================

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
DO_RH=0
DO_ABC=0
DO_FOUR_TERM=0
DO_HIGHER_ABC=0
DO_ERH=0
FROM_SOURCE=0
BATCH_SIZE=4

while [[ $# -gt 0 ]]; do
  case "$1" in
    --rh) DO_RH=1; shift ;;
    --abc) DO_ABC=1; shift ;;
    --four-term) DO_FOUR_TERM=1; shift ;;
    --higher-abc) DO_HIGHER_ABC=1; shift ;;
    --erh) DO_ERH=1; shift ;;
    --all) DO_RH=1; DO_ABC=1; shift ;;
    --all-extended) DO_RH=1; DO_ABC=1; DO_FOUR_TERM=1; DO_HIGHER_ABC=1; DO_ERH=1; shift ;;
    --from-source) FROM_SOURCE=1; shift ;;
    --batch-size)
      BATCH_SIZE="${2:?--batch-size requiert un entier}"
      shift 2
      ;;
    -h|--help)
      sed -n '4,27p' "$0" | sed 's/^# \{0,1\}//'
      exit 0
      ;;
    *)
      echo "Option inconnue : $1 (voir --help)" >&2
      exit 2
      ;;
  esac
done

if [[ "$DO_RH" -eq 0 && "$DO_ABC" -eq 0 && "$DO_FOUR_TERM" -eq 0 && "$DO_HIGHER_ABC" -eq 0 && "$DO_ERH" -eq 0 ]]; then
  DO_RH=1
  DO_ABC=1
fi

check_axioms_clean() {
  local output="$1"
  local label="$2"
  echo "$output"
  python3 -c '
import re, sys
label = sys.argv[1]
text = sys.stdin.read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'\''([^'\'']+)'\'' depends on axioms: \[([^\]]*)\]", text, flags=re.S)
if not matches:
    print(f"[ERREUR] Aucune ligne #print axioms détectée pour {label}", file=sys.stderr)
    sys.exit(1)
for decl, raw in matches:
    axioms = [a.strip() for a in raw.split(",") if a.strip()]
    bad = [a for a in axioms if a not in allowed]
    if bad:
        print(f"[ERREUR] Axiome(s) non standard sur {decl} ({label}) : {bad}", file=sys.stderr)
        sys.exit(1)
print(f"[OK] {len(matches)} déclaration(s) vérifiées pour {label} : axiomes ⊆ [propext, Classical.choice, Quot.sound]")
' "$label" <<<"$output"
}

run_rh_cache_script() {
  local rh_dir="$1"
  if python3 -I -c "import sys; sys.exit(sys.version_info < (3, 11))" 2>/dev/null; then
    (cd "$rh_dir" && python3 -I scripts/lake-cache-get.py)
  elif command -v uv >/dev/null 2>&1; then
    echo "[RH] python3 < 3.11 détecté : exécution de scripts/lake-cache-get.py via uv (Python 3.12)..."
    (cd "$rh_dir" && uv run --python 3.12 python -I scripts/lake-cache-get.py)
  else
    echo "[ERREUR] scripts/lake-cache-get.py requiert Python >= 3.11 (ou 'uv' installé sur PATH)." >&2
    return 1
  fi
}

verify_rh() {
  local rh_dir="$REPO_ROOT/external/riemann-hypothesis"
  echo "========================================================================"
  echo "[RH/GRH] Vérification de external/riemann-hypothesis (Lean v4.37.0)"
  echo "========================================================================"

  if [[ ! -f "$rh_dir/lakefile.toml" ]]; then
    echo "[RH/GRH] Initialisation shallow du submodule external/riemann-hypothesis..."
    git -C "$REPO_ROOT" submodule update --init --depth 1 external/riemann-hypothesis
  fi

  local rh_head
  rh_head="$(git -C "$rh_dir" rev-parse HEAD)"
  echo "[RH/GRH] Commit épinglé : $rh_head"
  echo "[RH/GRH] Toolchain      : $(cat "$rh_dir/lean-toolchain")"

  if [[ "$FROM_SOURCE" -eq 1 ]]; then
    echo "[RH/GRH] Mode --from-source : récupération du cache Mathlib uniquement puis recompilation complète..."
    (cd "$rh_dir" && lake exe mathlib/cache get)
    echo "[RH/GRH] Recompilation complète depuis les sources (peut prendre plusieurs heures)..."
    (cd "$rh_dir" && lake build Main)
  else
    echo "[RH/GRH] Restauration des caches Mathlib + TauCeti + grh-lean..."
    echo "         (Note CACHE.md : le cache prouve la correspondance binaire SHA-256 ;"
    echo "          passez --from-source pour une recompilation indépendante intégrale.)"
    run_rh_cache_script "$rh_dir"
    (cd "$rh_dir" && lake build --no-build)
  fi

  echo "[RH/GRH] Retypage local de src/Main.lean..."
  (cd "$rh_dir" && lake env lean --tstack=400000 src/Main.lean)

  echo "[RH/GRH] Vérification du pont external/bridges/CheckRH_GRH.lean et #print axioms..."
  local bridge_out
  bridge_out="$(cd "$rh_dir" && lake env lean --tstack=400000 "$REPO_ROOT/external/bridges/CheckRH_GRH.lean" 2>&1)"
  check_axioms_clean "$bridge_out" "RH/GRH (CheckRH_GRH.lean)"
}

init_openai_math_sparse() {
  local oai_dir="$REPO_ROOT/external/openai-math"
  local pinned_sha
  pinned_sha="$(git -C "$REPO_ROOT" ls-tree HEAD external/openai-math | awk '{print $3}')"
  if [[ -z "$pinned_sha" ]]; then
    pinned_sha="$(git -C "$REPO_ROOT" ls-files --stage external/openai-math | awk '{print $2}')"
  fi
  if [[ -z "$pinned_sha" ]]; then
    echo "[ERREUR] Impossible de déterminer le commit épinglé de external/openai-math" >&2
    return 1
  fi

  if [[ ! -d "$oai_dir/.git" && ! -f "$oai_dir/.git" ]]; then
    echo "[openai/math] Clone blobless shallow (--filter=blob:none --no-checkout) @ $pinned_sha..."
    rm -rf "$oai_dir"
    git clone --depth 1 --filter=blob:none --no-checkout \
      https://github.com/openai/math.git "$oai_dir"
    if [[ "$(git -C "$oai_dir" rev-parse HEAD)" != "$pinned_sha" ]]; then
      git -C "$oai_dir" fetch --depth 1 --filter=blob:none origin "$pinned_sha"
      git -C "$oai_dir" checkout --detach "$pinned_sha" --no-overlay || \
        git -C "$oai_dir" reset --hard "$pinned_sha"
    fi
  fi

  echo "[openai/math] Application du sparse-checkout ciblé..."
  local paths_file
  paths_file="$(mktemp)"
  trap 'rm -f "$paths_file"' RETURN
  if [[ "$DO_ABC" -eq 1 ]]; then
    cat "$REPO_ROOT/external/verify-abc/abc_sparse_paths.txt" >> "$paths_file"
  fi
  if [[ "$DO_FOUR_TERM" -eq 1 ]]; then
    cat "$REPO_ROOT/external/verify-abc/four_term_sparse_paths.txt" >> "$paths_file"
  fi
  if [[ "$DO_HIGHER_ABC" -eq 1 ]]; then
    cat "$REPO_ROOT/external/verify-abc/higher_abc_sparse_paths.txt" >> "$paths_file"
  fi
  if [[ "$DO_ERH" -eq 1 ]]; then
    cat "$REPO_ROOT/external/verify-abc/erh_sparse_paths.txt" >> "$paths_file"
  fi
  sort -u "$paths_file" -o "$paths_file"

  git -C "$oai_dir" sparse-checkout init --no-cone
  git -C "$oai_dir" sparse-checkout set --stdin < "$paths_file"
  git -C "$oai_dir" checkout "$pinned_sha"
  echo "[openai/math] Sparse-checkout prêt @ $(git -C "$oai_dir" rev-parse HEAD)"
}

verify_oai_targets() {
  local verify_dir="$REPO_ROOT/external/verify-abc"
  local oai_lean="$REPO_ROOT/external/openai-math/lean"

  echo "========================================================================"
  echo "[openai/math] Vérification depuis les sources via external/verify-abc (Lean v4.34.1)"
  echo "========================================================================"

  init_openai_math_sparse

  echo "[openai/math] Récupération du cache Mathlib v4.34.1 (d13f23b723b8)..."
  (cd "$verify_dir" && lake exe cache get)

  local targets=()
  if [[ "$DO_ABC" -eq 1 ]]; then
    targets+=("OAI.NumberTheory.ABC.Main" "OAI.NumberTheory.ABC.Effective.Main")
  fi
  if [[ "$DO_FOUR_TERM" -eq 1 ]]; then
    targets+=("OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException")
  fi
  if [[ "$DO_HIGHER_ABC" -eq 1 ]]; then
    targets+=("OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc")
  fi
  if [[ "$DO_ERH" -eq 1 ]]; then
    targets+=(
      "OAI.NumberTheory.ExtendedRiemannHypothesis.Main"
      "OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures"
    )
  fi

  echo "[openai/math] Compilation topologique RAM-safe (batch_size=$BATCH_SIZE) de : ${targets[*]}"
  python3 "$verify_dir/topo_build.py" \
    --lean-src "$oai_lean" \
    --build-dir "$verify_dir" \
    --batch-size "$BATCH_SIZE" \
    "${targets[@]}"

  if [[ "$DO_ABC" -eq 1 ]]; then
    echo "[openai/math] Vérification du pont external/bridges/CheckABC.lean et #print axioms..."
    local abc_out
    abc_out="$(cd "$verify_dir" && lake env lean "$REPO_ROOT/external/bridges/CheckABC.lean" 2>&1)"
    check_axioms_clean "$abc_out" "abc & Effective abc (CheckABC.lean)"
  fi

  if [[ "$DO_FOUR_TERM" -eq 1 && "$DO_HIGHER_ABC" -eq 1 ]]; then
    echo "[openai/math] Vérification du pont external/bridges/CheckHigherABC.lean et #print axioms..."
    local higher_out
    higher_out="$(cd "$verify_dir" && lake env lean "$REPO_ROOT/external/bridges/CheckHigherABC.lean" 2>&1)"
    check_axioms_clean "$higher_out" "SharpHigherABC & MinimalFourTermException / k=4 (CheckHigherABC.lean)"
  elif [[ "$DO_FOUR_TERM" -eq 1 ]]; then
    echo "[openai/math] Vérification #print axioms sur MinimalFourTermException..."
    local four_out
    four_out="$(cd "$verify_dir" && lake env lean --stdin <<'EOF' 2>&1
import OAI.NumberTheory.Vojta.Unbounded.Four.MinimalException
#print axioms OAI.NumberTheory.Vojta.Unbounded.minimal_four_term_exception
EOF
)"
    check_axioms_clean "$four_out" "MinimalFourTermException"
  elif [[ "$DO_HIGHER_ABC" -eq 1 ]]; then
    echo "[openai/math] Vérification #print axioms sur SharpHigherAbc..."
    local sharp_out
    sharp_out="$(cd "$verify_dir" && lake env lean --stdin <<'EOF' 2>&1
import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc
#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
EOF
)"
    check_axioms_clean "$sharp_out" "SharpHigherAbc"
  fi

  if [[ "$DO_ERH" -eq 1 ]]; then
    echo "[openai/math] Vérification du pont external/bridges/CheckERH.lean et #print axioms..."
    local erh_out
    erh_out="$(cd "$verify_dir" && lake env lean "$REPO_ROOT/external/bridges/CheckERH.lean" 2>&1)"
    check_axioms_clean "$erh_out" "ERH, GRH & Hecke/Artin (CheckERH.lean)"
  fi
}

if [[ "$DO_RH" -eq 1 ]]; then
  verify_rh
fi

if [[ "$DO_ABC" -eq 1 || "$DO_FOUR_TERM" -eq 1 || "$DO_HIGHER_ABC" -eq 1 || "$DO_ERH" -eq 1 ]]; then
  verify_oai_targets
fi

echo "========================================================================"
echo "[SUCCÈS] Vérification externe terminée proprement."
echo "========================================================================"
