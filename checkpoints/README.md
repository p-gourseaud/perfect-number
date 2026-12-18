# `checkpoints/` — Snapshots horodatés de fin de sprint

À la fin de **chaque sprint**, le script hôte [scripts/run_autonomous_teamwork.sh](../scripts/run_autonomous_teamwork.sh) crée automatiquement un dossier `checkpoints/sprint_XX_<YYYYMMDD_HHMM>/` contenant une copie figée des fichiers clés d'état :

- `backlog.md` (copie de `state/backlog.md`),
- `PROGRESS.md`,
- `sprint_XX_progress.md` et `sprint_XX_blockers.md` (copies de `reports/`),
- `git_diff_stat.txt` et `git_head.txt` (traçabilité exacte des fichiers Lean et scripts modifiés),

suivi d'un commit Git automatique (`checkpoint: sprint XX (cycle NN) validated by lake build`).

> **Note de passation (tag `swarm`)** : pour garder un arbre de travail léger (`~256 Ko` au lieu de `3,9 Mo`), seul le dernier snapshot consolidé (`sprint_18_20261218_0257/`) est conservé dans l'arbre courant ; les 17 snapshots intermédiaires (`sprint_01` à `sprint_17`) demeurent intégralement accessibles dans l'historique Git.
