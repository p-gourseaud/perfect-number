# 06 — Workflow multi-agents Lean 4 avec Antigravity CLI (`agy`)

Pour démontrer un théorème mathématique en Lean 4 avec **Antigravity CLI (`agy`)**, le principe directeur est de **transformer le compilateur Lean en juge déterministe** : un agent peut proposer une intuition, un changement de variable ou une tactique, mais **seul un fichier qui compile sans `sorry` et passe l'audit `#print axioms` valide l'étape**.

---

## 1. Quatre règles d'or pour exploiter les agents en Lean 4

### 1. Découper en lemmes atomiques et vérifier à chaque étape
- Ne jamais demander la formalisation complète d'un théorème complexe d'un seul bloc.
- Exiger une décomposition explicite en **lemmes intermédiaires atomiques** (`have`, lemmes `private` ou théorèmes auxiliaires) où chaque sous-but est compilé individuellement via :
  ```bash
  lake build <Bibliotheque>.<Module>   # ex. lake build Assumptions.Proofs.AcquaahKonyagin
  lake env lean <chemin/fichier.lean>  # contrôle isolé d'un fichier
  ```
- Un lemme dépassant ~40–50 lignes ou approchant `maxHeartbeats` doit être scindé plutôt que forcé par des tactiques lourdes.

### 2. Interdire les faux raccourcis
- Interdiction absolue de laisser `sorry` (hors les deux conjectures ouvertes `PerfectNumber.no_odd_perfect` et `PerfectNumber.infinite_even_perfect`), `admit`, `axiom`, `unsafe` ou `native_decide`.
- Ne jamais affaiblir un énoncé cible pour faire passer une preuve.
- Exiger systématiquement un audit `#print axioms <NomDuTheoreme>` (uniquement `[propext, Classical.choice, Quot.sound]`) et une **vérification de fidélité sémantique** (l'énoncé Lean formalisé correspond-il exactement à l'énoncé mathématique visé, sans piège de soustraction tronquée sur `ℕ` ni hypothèse vacue ?).

### 3. Séparer l'exploration informelle de la formalisation
- **Phase 1 (mathématiques pures)** : raisonnement mathématique libre pour établir la stratégie, vérifier les cas limites (`n = 0`, `c = 0`, `α = 1` vs `α ≥ 5`), trouver les changements de variables et passer le **filtre anti-*spoof*** (`descartesSpoof`).
- **Phase 2 (formalisation Lean)** : traduction méthodique de chaque bloc validé en tactiques Lean (`simp only`, `ring`, `linarith`, `omega`, `calc`, `aesop`, induction structurelle) après recherche dans Mathlib (`mathlib-search`).
- **Règle anti-boucle** : si une tactique échoue après 3 tentatives raisonnées, le formalisateur s'arrête et renvoie le diagnostic exact (`goals`, hypothèses, erreur Lean) au planificateur plutôt que de tourner en boucle.

### 4. Isoler les tentatives risquées ou concurrentes
- Lorsque plusieurs pistes concurrentes ou des réécritures lourdes sont testées, ne jamais polluer la branche principale `main` avec des impasses :
  - **Côté sous-agents `agy`** : utiliser `invoke_subagent` avec `workspace: "branch"` (clone isolé) ou `workspace: "share"` (copie de travail isolée partageant le stockage Git).
  - **Côté Git manuel** : créer un **Git worktree** ou une branche dédiée par stratégie, puis ne fusionner dans `main` qu'après compilation verte et verdict `PASS` de l'auditeur :
    ```bash
    git worktree add ../perfect-number-exp -b exp/<nom-piste>
    # ... essais, lake build, audit ...
    git worktree remove ../perfect-number-exp
    ```

---

## 2. Architecture essaim du dépôt (5 agents dans `.agents/agents/`)

Les **5 agents spécialisés** du dépôt sont définis en Markdown avec en-tête YAML dans [`.agents/agents/`](../.agents/agents/) :

```mermaid
flowchart TD
    USER["Utilisateur\n(--preset turbo-2h / agy --agent proof-planner)"]
    PLAN["proof-planner\n(Orchestrateur & Backlog)\nMaintient state/backlog.md,\nrotation apres 2 sprints bloques"]
    MATH["math-strategist (xhigh)\n(Lecture seule)\nEsquisses, DAG atomiques,\nfiltre anti-spoof"]
    PROBE["computational-prober\n(Python/SymPy + Lean --stdin)\nChasse contre-exemples,\nbenchmarks decide/powModB"]
    PROVER["lean-prover (xhigh)\n(Edition Lean 4)\nBlocs 250-600 lignes,\ncompilation incrementale"]
    AUDIT["proof-auditor\n(Lecture seule - 6 controles)\nlake build, #print axioms,\nanti-IMP-12 & anti-hallucination"]
    LEAN["Compilateur Lean v4.37.0\n(Juge deterministe)"]

    USER --> PLAN
    PLAN -->|"1a. Esquisse & DAG"| MATH
    PLAN -->|"1b. Falsification parallele"| PROBE
    MATH <-->|"Tests / Contre-exemples"| PROBE
    MATH -->|"DAG filtre anti-spoof"| PLAN
    PROBE -->|"Verdict SymPy + benchmarks"| PLAN
    PLAN -->|"2. Traduction par blocs"| PROVER
    PROVER <-->|"lake env lean / lake build"| LEAN
    PROVER -.->|"Blocage (3 essais) -> blockers"| PLAN
    PROVER -->|"Module compile"| PLAN
    PLAN -->|"3. Audit 6 controles"| AUDIT
    AUDIT <-->|"lake build + #print axioms"| LEAN
    AUDIT -->|"PASS / FAIL + rapports sprint"| PLAN
    PLAN -->|"Checkpoints + commit Git"| USER
```

| Agent | Fichier | Mode | Outils clés | Rôle exact |
| :--- | :--- | :--- | :--- | :--- |
| **`proof-planner`** | [proof-planner.md](../.agents/agents/proof-planner.md) | `mainAgent: true`, `subagent: true`, `permissionMode: plan` | `read_file`, `edit_file`, `write_file`, `run_command`, `search_web`, `invoke_subagent`, `manage_subagents`, `send_message`, `run_workflow`, `update_steps`, `ask_question` | Orchestrateur : maintient `state/backlog.md`, lance les spécialistes en parallèle, applique la rotation après 2 sprints bloqués et consolide `reports/sprint_XX_{progress,blockers}.md`. |
| **`math-strategist`** | [math-strategist.md](../.agents/agents/math-strategist.md) | `mainAgent: false`, `subagent: true`, `permissionMode: plan` | `read_file`, `search_web`, `send_message` | Explorateur théorique (`xhigh`, lecture seule) : esquisses sur $\sigma(n)$, $I(n)=\sigma(n)/n$ et forme d'Euler, cas limites, filtre anti-*spoof*, co-conception des tests de falsification. |
| **`computational-prober`** | [computational-prober.md](../.agents/agents/computational-prober.md) | `mainAgent: false`, `subagent: true`, `permissionMode: acceptEdits` | `read_file`, `write_file`, `edit_file`, `run_command`, `send_message` | Chercheur de contre-exemples & calcul symbolique (Python/SymPy/NumPy dans `proofs_or_notes/scripts/` + sondes `lake env lean --stdin`) : falsifie les lemmes candidats et benchmarke `decide`/`powModB` sans jamais toucher aux `.lean` ni à `.lake/`. |
| **`lean-prover`** | [lean-prover.md](../.agents/agents/lean-prover.md) | `mainAgent: false`, `subagent: true`, `permissionMode: acceptEdits` | `read_file`, `edit_file`, `write_file`, `run_command`, `send_message` | Formalisateur Lean 4 (`xhigh`) : écrit des blocs atomiques de 250–600 lignes, compile après chaque bloc, escalade proprement après 3 essais (`goals`). |
| **`proof-auditor`** | [proof-auditor.md](../.agents/agents/proof-auditor.md) | `mainAgent: false`, `subagent: true`, `permissionMode: plan` | `read_file`, `run_command`, `send_message` | Auditeur de rigueur (lecture seule, 6 contrôles) : `lake build`, `grep`, `#print axioms` + `inferInstance`, fidélité sémantique (`IMP-08`/`IMP-12`/`IMP-13`), hygiène Git et contrôle anti-hallucination des rapports de sprint. |

---

## 3. Démarrer une session avec `agy`

- **Lancer directement le chef de projet en mode planification** :
  ```bash
  agy --agent proof-planner --mode plan
  ```
- **Dans une session interactive `agy`** :
  - Utiliser `/plan` pour figer le graphe des lemmes avant toute édition ;
  - Utiliser `/agents` pour inspecter ou basculer vers un agent personnalisé.

---

## 4. Pièges récurrents capitalisés dans `perfect-number`

Checklist des pièges déjà rencontrés sur ce dépôt (à consulter avant toute formalisation et à enrichir par `proof-auditor`) :

1. **Système `module` Lean `v4.37.0`** :
   - Toute `def` dépliée dans un autre module doit être marquée `@[expose]`.
   - Éviter les collisions de noms entre `Assumptions.Proofs` et `Strategy.Proofs` (les modules `Strategy.Proofs.*` ouvrent les deux espaces de noms).
2. **APIs Mathlib `v4.37.0` mises à jour** :
   - Utiliser `FunLike.coe_add` / `FunLike.coe_smul` (ou `add_apply` / `smul_apply`) au lieu de `Finsupp.coe_add` / `Finsupp.add_apply` / `Finsupp.smul_apply`.
   - Utiliser `Finset.one_le_prod` au lieu de `Finset.one_le_prod'`.
3. **Explosion de `maxHeartbeats` dans les grands contextes** :
   - Ne jamais appeler `nlinarith` ou `omega` dans un contexte contenant des dizaines d'hypothèses et de `let`-bindings (`k := σ 1 ... / p`, `h := (p + 1) / 2`) : extraire un petit lemme pur ou conclure par `calc` + `Nat.mul_le_mul`.
4. **Réduction noyau sur de grands entiers** :
   - Ne jamais laisser `omega` ou `decide` évaluer `10 ^ 1500`, `σ 1 198585576189`, `Nat.Coprime` sur de grands entiers, ni `rw [pow_mul]` avec un exposant littéral $> 256$.
5. **Réécriture sur des types dépendants (`OddPerfectParams n`)** :
   - Quand `P : OddPerfectParams n` apparaît dans le but, préférer `conv_rhs => rw [P.hn_eq]` (ou `conv_lhs`) à `rw [P.hn_eq]` pour éviter les erreurs de *motive* dépendant.

---

## 5. Exécution autonome en mode Essaim Haute Vélocité (« 5 h de quota en 2 h ») & Marathon

Pour accélérer la recherche avec **Gemini 4 Neon `xhigh`** (Plan Ultra) tout en capitalisant systématiquement sur chaque sprint :

1. **Arborescence de persistance et rapports obligatoires** :
   - [PROOF_PLAN.md](../PROOF_PLAN.md) : cahier des charges, critères d'arrêt anticipé et règles d'essaim.
   - [state/backlog.md](../state/backlog.md) : file active des sous-problèmes (`todo`, `in-progress`, `proved`, `refuted`, `blocked`) + compteur `sprints_bloques` (rotation automatique après 2 sprints bloqués).
   - [proofs_or_notes/](../proofs_or_notes/README.md) : scripts Python/SymPy (`scripts/`) et DAGs pré-vérifiés produits en parallèle par Track B/C (`track_b/`), totalement découplés de `.lake/`.
   - [reports/](../reports/README.md) : à la fin de **chaque sprint** (15–20 min), génération de `reports/sprint_XX_progress.md` et `reports/sprint_XX_blockers.md` (format strict en 5 sections : sous-problème, chaîne $1 \to k$, point de rupture, tentatives écartées + contre-exemples, action suivante).
   - [checkpoints/](../checkpoints/README.md) : snapshot horodaté `checkpoints/sprint_XX_<horodatage>/` + commit Git automatique `checkpoint: sprint XX (cycle NN) validated by lake build`.
   - [PROGRESS.md](../PROGRESS.md) : journal historique et registre cumulatif des impasses (`IMP-01` à `IMP-14`+).
2. **Parallélisme contrôlé sans conflit `.lake/` (`--parallel-tracks 2` ou `3`)** :
   - **Track A (`--effort xhigh`)** : formalise et audite la piste prioritaire P1 en Lean 4 (`strategy/Strategy/Proofs/`).
   - **Track B (`--effort xhigh`, en parallèle)** : explore la piste suivante en lecture seule sur `.lean`/`.lake/` via `math-strategist` + `computational-prober` (Python/SymPy) et dépose un DAG filtré contre les contre-exemples dans `proofs_or_notes/track_b/`.
   - **Consolidateur rapide (`--report-effort high`)** : en fin de sprint, fusionne Track A + Track B dans `reports/` et `state/backlog.md` (avec filet de sécurité Python déterministe si timeout), puis `agy usage` affiche la consommation quota en temps réel.
3. **Garde-fous de permissions (`Allow` / `Deny`) et bac à sable** :
   - [.agents/autonomous-settings.json](../.agents/autonomous-settings.json) passé uniquement via `--settings`, combiné à `--mode auto --sandbox`. Autorise `lake` et `python3` (SymPy/NumPy hors réseau) ainsi que l'écriture dans `Proofs/`, `state/backlog.md`, `proofs_or_notes/`, `reports/`, `checkpoints/`, tout en bloquant les commandes destructrices et les fichiers protégés.
   - En cas d'échec `lake build` post-sprint, seuls les fichiers `.lean` sont restaurés : les scripts/DAGs `proofs_or_notes/`, `reports/` et `PROGRESS.md` sont préservés.
4. **Lancement détaché dans `tmux`** :
   - **Mode Essaim Haute Vélocité (2 h, ~2,5× débit, sprints de 18 min, 2 pistes parallèles `xhigh` + rapports `high`)** :
     ```bash
     tmux new-session -d -s oddperfect-turbo-2h \
       './scripts/run_autonomous_teamwork.sh --preset turbo-2h --branch exp/swarm-oddperfect-run4'
     ```
   - *(Ajuster le débit : `--parallel-tracks 3` pour 3 pistes simultanées, `--cycle-minutes 15` pour des sprints encore plus courts, `--preset marathon-4h` pour le mode classique mono-piste 4 h / 35 min, et `--resume` pour reprendre sur une branche dédiée.)*
5. **Revue post-run obligatoire** :
   - Inspecter `git log --oneline main..exp/swarm-oddperfect-...`, `ls -la reports/ checkpoints/`, `state/backlog.md` et `PROGRESS.md`, puis exécuter `lake build`, `grep` et `#print axioms` avant toute fusion dans `main`.
