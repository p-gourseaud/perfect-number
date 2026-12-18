# `checkpoints/` — Snapshots horodatés de fin de sprint

À la fin de **chaque sprint**, le script hôte [scripts/run_autonomous_teamwork.sh](../scripts/run_autonomous_teamwork.sh) crée automatiquement un dossier `checkpoints/sprint_XX_<YYYYMMDD_HHMM>/` contenant une copie figée des fichiers clés d'état :

- `backlog.md` (copie de `state/backlog.md`),
- `PROGRESS.md`,
- `sprint_XX_progress.md` et `sprint_XX_blockers.md` (copies de `reports/`),
- `git_diff_stat.txt` et `git_head.txt` (traçabilité exacte des fichiers Lean et scripts modifiés),

suivi d'un commit Git automatique (`checkpoint: sprint XX (cycle NN) validated by lake build`).

> **Note de passation (`AssemblyStatusV6`)** : pour garder un arbre de travail léger, seul le dernier snapshot consolidé (`sprint_25_20261218_1758/`) est conservé dans l'arbre courant ; les 24 snapshots intermédiaires (`sprint_01` à `sprint_24`) demeurent intégralement accessibles dans l'historique Git.
