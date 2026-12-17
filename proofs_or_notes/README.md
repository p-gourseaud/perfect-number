# `proofs_or_notes/` — Brouillons mathématiques, DAGs & scripts de sondage

Ce répertoire héberge tout le travail préparatoire et computationnel de l'essaim **en dehors des bibliothèques Lake** (`PerfectNumber/`, `assumptions/`, `strategy/`), afin de garantir **zéro conflit de compilation** entre la voie Lean (`Track A`) et les voies d'exploration parallèles (`Track B` / `Track C` / `computational-prober`).

## Organisation
- **`proofs_or_notes/scripts/`** : scripts Python / SymPy / NumPy de `computational-prober` (chasse aux contre-exemples, vérifications d'abondance exacte en `Fraction`/`Rational`, tests anti-*spoof*, benchmarks `decide`/`powModB`).
- **`proofs_or_notes/track_b/`** : fiches de DAG mathématiques pré-validés, esquisses de preuves et notes d'exploration produites en parallèle par Track B (et Track C le cas échéant) pour alimenter directement `lean-prover` au sprint suivant.

## Règle anti-hallucination
Tout fichier dans `proofs_or_notes/` est considéré comme `[ESQUISSE]` ou `[VÉRIFIÉ NUMÉRIQUEMENT]`, **jamais** comme `[PROUVÉ LEAN]` tant que le théorème correspondant n'est pas compilé sans `sorry` et audité (`#print axioms`) dans `strategy/Strategy/Proofs/` ou `assumptions/Assumptions/Proofs/`.
