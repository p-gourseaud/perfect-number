# `reports/` — Rapports systématiques par sprint (progrès & blocages)

À la fin de **chaque sprint** (toutes les 15–20 minutes), l'essaim (avec filet de sécurité automatique du script hôte [run_autonomous_teamwork.sh](../scripts/run_autonomous_teamwork.sh)) produit deux rapports normalisés :

1. **`reports/sprint_XX_progress.md`** — Avancées concrètes (voir [TEMPLATE_progress.md](TEMPLATE_progress.md)) :
   - lemmes et théorèmes **`[PROUVÉ LEAN]`** (fichiers, lignes, `#print axioms`, `lake build`),
   - scripts/tests **`[VÉRIFIÉ NUMÉRIQUEMENT]`** ou **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (`computational-prober`),
   - esquisses / DAGs préparés en parallèle par Track B/C (`[ESQUISSE COMPLÈTE]` / `[CONJECTURE / NON PROUVÉ]`),
   - gain réel par rapport au sprint précédent et consommation quota (`agy usage`).
2. **`reports/sprint_XX_blockers.md`** — Diagnostic précis des blocages (voir [TEMPLATE_blockers.md](TEMPLATE_blockers.md)) :
   - **Sous-problème visé**,
   - **Chaîne déductive atteinte ($1 \to k$)**,
   - **Point de rupture (le « mur »)**,
   - **Tentatives écartées** (avec contre-exemples ou bornes défaillantes),
   - **Action suivante proposée** (et compteur `sprints_bloques` pour la rotation au bout de 2 sprints).
