# `checkpoints/` — Snapshots horodatés de fin de sprint

À la fin de **chaque sprint**, le script hôte [scripts/run_autonomous_teamwork.sh](../scripts/run_autonomous_teamwork.sh) crée automatiquement un dossier `checkpoints/sprint_XX_<YYYYMMDD_HHMM>/` contenant une copie figée des fichiers clés d'état :

- `backlog.md` (copie de `state/backlog.md`),
- `PROGRESS.md`,
- `sprint_XX_progress.md` et `sprint_XX_blockers.md` (copies de `reports/`),
- `git_diff_stat.txt` et `git_head.txt` (traçabilité exacte des fichiers Lean et scripts modifiés),

suivi d'un commit Git automatique (`checkpoint: sprint XX (cycle NN) validated by lake build`).
