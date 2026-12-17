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

## 2. Architecture multi-agents du dépôt (`.agents/agents/`)

Les 4 agents spécialisés du dépôt sont définis en Markdown avec en-tête YAML dans [`.agents/agents/`](../.agents/agents/) :

```mermaid
flowchart TD
    USER["Utilisateur\n(agy --agent proof-planner --mode plan\nou /plan)"]
    PLAN["proof-planner\n(mainAgent: true, subagent: true)\nDécompose en DAG de lemmes,\nsuit l'avancement, isole les branches"]
    MATH["math-strategist\n(subagent: true, lecture seule)\nEsquisses, cas limites,\ncontre-exemples, filtre anti-spoof"]
    PROVER["lean-prover\n(subagent: true, acceptEdits)\nCode Lean 4 + Mathlib,\ncompilation incrémentale"]
    AUDIT["proof-auditor\n(subagent: true, lecture seule)\nlake build, grep sorry/axiom,\n#print axioms, fidélité sémantique"]
    LEAN["Compilateur Lean v4.37.0\n(Juge déterministe)"]

    USER --> PLAN
    PLAN -->|"1. Esquisse & lemmes atomiques"| MATH
    MATH -->|"Plan mathématique validé"| PLAN
    PLAN -->|"2. Traduction bloc par bloc\n(workspace branch/share si risqué)"| PROVER
    PROVER <-->|"lake build <Module>"| LEAN
    PROVER -.->|"Blocage / goals après 3 essais"| PLAN
    PROVER -->|"Module compilé"| PLAN
    PLAN -->|"3. Audit indépendant"| AUDIT
    AUDIT <-->|"lake build + #print axioms"| LEAN
    AUDIT -->|"PASS / FAIL + pièges consignés"| PLAN
    PLAN -->|"Livrable certifié"| USER
```

| Agent | Fichier | Mode | Outils clés | Rôle exact |
| :--- | :--- | :--- | :--- | :--- |
| **`proof-planner`** | [proof-planner.md](../.agents/agents/proof-planner.md) | `mainAgent: true`, `subagent: true`, `permissionMode: plan` | `read_file`, `edit_file`, `write_file`, `run_command`, `search_web`, `invoke_subagent`, `manage_subagents`, `send_message`, `update_steps`, `ask_question` | Chef de projet : décompose le théorème en DAG de lemmes atomiques, suit les étapes/impasses, orchestre les 3 spécialistes, impose l'isolation des pistes risquées. |
| **`math-strategist`** | [math-strategist.md](../.agents/agents/math-strategist.md) | `mainAgent: false`, `subagent: true`, `permissionMode: plan` | `read_file`, `search_web`, `send_message` | Mathématicien lecture seule : propose des preuves brouillon, vérifie les cas limites et le filtre anti-*spoof*, fournit contre-exemples ou reformulations quand `lean-prover` bloque. |
| **`lean-prover`** | [lean-prover.md](../.agents/agents/lean-prover.md) | `mainAgent: false`, `subagent: true`, `permissionMode: acceptEdits` | `read_file`, `edit_file`, `write_file`, `run_command`, `send_message` | Formalisateur Lean 4 / Mathlib : écrit les lemmes, consulte Mathlib, lance `lake build <Module>` après chaque édition, escalade proprement si blocage. |
| **`proof-auditor`** | [proof-auditor.md](../.agents/agents/proof-auditor.md) | `mainAgent: false`, `subagent: true`, `permissionMode: plan` | `read_file`, `run_command`, `send_message` | Vérificateur lecture seule : `lake build` global, `grep` primitives interdites, `#print axioms`, `inferInstance`, contrôle de fidélité sémantique et capitalisation des pièges. |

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

## 5. Exécution autonome longue durée (ex. 7 heures avec arrêt anticipé)

Pour lancer une recherche autonome multi-agents sur plusieurs heures sans intervention continue :

1. **Cahier des charges et mémoire persistante** :
   - [PROOF_PLAN.md](../PROOF_PLAN.md) : énoncé exact de `PerfectNumber.no_odd_perfect`, file ordonnée de jalons (`P1` → `P7`), critères d'arrêt anticipé et règles de cycle.
   - [PROGRESS.md](../PROGRESS.md) : journal des cycles et registre d'impasses/pièges afin de ne jamais rejouer une piste déjà réfutée et de permettre une reprise propre après interruption.
2. **Garde-fous de permissions (`Allow` / `Deny`) et bac à sable** :
   - [.agents/autonomous-settings.json](../.agents/autonomous-settings.json) passé en session uniquement via `--settings` (sans modifier `~/.gemini/antigravity-cli/settings.json`), combiné à `--mode auto --sandbox` (jamais `--dangerously-skip-permissions` hors conteneur jetable).
   - Remarque technique : sous `--sandbox`, `.git/index.lock` est en lecture seule ; le script hôte [scripts/run_autonomous_teamwork.sh](../scripts/run_autonomous_teamwork.sh) exécute donc le contrôle déterministe (`lake build` + compilation ciblée des `.lean` nouveaux/modifiés + intégrité) et le `git commit` sur une branche dédiée `exp/teamwork-oddperfect-<horodatage>` à l'issue de chaque cycle de 35 minutes (avec mise à jour automatique de `PROGRESS.md` en cas de timeout et backoff 5 min en cas de quota/erreur rapide).
3. **Lancement détaché dans `tmux` avec logs horodatés** :
   - Vérifier le quota amont (`agy usage`), puis lancer dans `tmux` :
     ```bash
     tmux new -s oddperfect-7h './scripts/run_autonomous_teamwork.sh --hours 7 --cycle-minutes 35 --orchestrator planner'
     ```
   - Utiliser `--orchestrator teamwork` pour `/teamwork [skip-interview]`, et `--resume` pour reprendre sur une branche dédiée existante après une pause ou un redémarrage.
4. **Revue post-run obligatoire** :
   - Inspecter `git log --oneline main..exp/teamwork-oddperfect-...`, relire [PROGRESS.md](../PROGRESS.md), puis exécuter `lake build`, `grep` et `#print axioms` avant toute fusion dans `main`.
