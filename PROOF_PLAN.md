# PROOF_PLAN.md — Cahier des charges pour la session autonome (7 h max)

Ce document fixe le **cahier des charges strict** d'une exécution autonome multi-agents (`agy` + `/teamwork` ou `proof-planner`) visant la démonstration en **Lean `v4.37.0` + Mathlib `v4.37.0`** de l'inexistence des nombres parfaits impairs.

---

## 1. Théorème cible exact et critères de complétion

### Énoncé cible (non modifiable)
Dans [PerfectNumber/OddPerfect.lean](PerfectNumber/OddPerfect.lean) :
```lean
theorem no_odd_perfect (n : ℕ) (hodd : Odd n) : ¬ Nat.Perfect n
```

### Critères de succès global (arrêt anticipé avant 7 h)
La mission est considérée **terminée** dès que **toutes** les conditions suivantes sont réunies simultanément :
1. `PerfectNumber/OddPerfect.lean` ne contient plus aucun `sorry`.
2. `lake build` se termine avec le code de retour `0` et **zéro avertissement inattendu** (seul le `sorry` de `PerfectNumber/EvenPerfect.lean` reste toléré).
3. `grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/` ne remonte aucun `sorry` (hors `EvenPerfect.lean`) ni aucune primitive interdite dans le code.
4. `#print axioms PerfectNumber.no_odd_perfect` renvoie exclusivement un sous-ensemble de `[propext, Classical.choice, Quot.sound]`.
5. Aucune signature cible (`no_odd_perfect`, `infinite_even_perfect`, ni aucun `...Stmt` dans `assumptions/` ou `strategy/`) n'a été affaiblie ou altérée.

### Critère de succès intermédiaire (progrès incrémental sur 7 h)
Le problème des nombres parfaits impairs étant un problème ouvert majeur, la session autonome doit **maximiser les théorèmes intermédiaires entièrement prouvés, compilés et déchargés par `instance`** selon l'ordre de priorité de la section 3, tout en documentant toute nouvelle impasse dans [PROGRESS.md](PROGRESS.md).

---

## 2. État de départ acquis (NE PAS REFAIRE)

Socle déjà prouvé, compilé (`lake build` vert à 7549 jobs) et vérifié par `#print axioms` au commit `1837dbf` :

- **Bibliothèque `Assumptions`** (`assumptions/Assumptions/Proofs/`) :
  - `Euler.lean` : `AssumeEulerOddPerfect` ($N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$).
  - `Touchard.lean` : `AssumeTouchardCongruence` ($N \equiv 1 \pmod{12} \lor N \equiv 9 \pmod{36}$).
  - `Sylvester.lean` : `AssumeSylvesterNotDvd105` ($105 \nmid N$).
  - `AcquaahKonyagin.lean` (**B2**) : `AssumeAcquaahKonyaginUpperBound` ($r^4 < N$ pour $r \neq p$, $p^2 < 3m^2$ pour $\alpha = 1$, $r^3 < 3N$ pour tout $r \mid N$).
- **Bibliothèque `Strategy`** (`strategy/Strategy/Proofs/` et `Reductions.lean`) :
  - `CanonicalForm.lean` : paramétrisation canonique $(p, \alpha, s, u, v)$, triplet *abc* d'Euler, $p^\alpha \neq m$.
  - `EulerExponent.lean` (Axe 1) : bornes *abc* effectives sur $s$ et sur $s = 1$ ($17 \le \alpha$, $p \equiv 1 \pmod 8$, $p^{69} < 16384 K(1/6)^{12}$).
  - `DrisAndIndex.lean` (Axe 2) : inégalité de Dris, équivalences $3p^\alpha < 2m^2 \iff d \neq 1 \iff p^\alpha < m^2$, obstruction $d = 1$ ($\sigma(q^{2e}) = p^{2t}, e \ge 2$), corollaires inconditionnels de B2.
  - `CyclotomicAndGraph.lean` (Axe 3) : factorisation cyclotomique de $\sigma(q^e)$, Bang–Zsigmondy élémentaire, fermeture et cycles de $G(N)$, **Steuerwald (1937)** (`no_odd_perfect_squarefree_m`, `GoalGRHBoundedEvenExponentsImpossible 0` & `1`).
  - `RadicalAndSpoof.lean` (Axe 4) : $4 \le \omega(n)$ inconditionnel, $3\,185\,325 \le n$ algébrique, critères sur $\operatorname{rad}(N)$ et filtre anti-*spoof* sur `descartesSpoof`.
  - `MultiComponentABC.lean` (Axe 5, **C1–C2**) : *abc* par composante et global multi-composantes, borne $q^4 < 128 K(1/6)^{12}$ sur $d = 1$, identité des degrés entrants $\operatorname{inDeg}_m(r)$, unicité anti-*spoof* du générateur $q_*$ pour $\alpha = 1$, fenêtre de Dris inconditionnelle ($v < u$, $4sv^2 \le 3su^2 + 3$, $2p < 3d + 2$).
  - `Reductions.lean` : 7 réductions logiques prouvées sans `sorry` reliant les axes à `OddPerfectTarget`.

---

## 3. File de jalons prioritaires pour la session de 7 heures

Traiter les jalons **dans cet ordre** (consulter [PROGRESS.md](PROGRESS.md) au début de chaque cycle pour reprendre exactement au jalon actif et éviter les pistes déjà écartées) :

| Priorité | Jalon | Fichier Lean cible | Énoncé / `instance` à prouver | Prérequis directs |
| :---: | :--- | :--- | :--- | :--- |
| **P1** | **B1 — Sylvester $\omega(N) \ge 5$** | `assumptions/Assumptions/Proofs/SylvesterOmega.lean` (+ export `Assumptions/Proofs.lean`) | `sylvester_omega_ge_five : SylvesterOmegaGeFiveStmt` + `instance : AssumeSylvesterOmegaGeFive` | `Euler.lean`, `Sylvester.lean` ($105 \nmid N$), minoration d'abondance + cas $\omega(n) = 4$ avec $3 \mid n$. *(Attention : `Assumptions` ne doit pas importer `Strategy` !)* |
| **P2** | **B3 — Dickson (1913) & Nielsen (2003)** | `assumptions/Assumptions/Proofs/Dickson.lean` & `Nielsen.lean` | `dickson_finite : DicksonFiniteStmt`, `nielsen_upper_bound : NielsenUpperBoundStmt` + `instance`s | `Euler.lean`, fractions égyptiennes / suite de Sylvester ($N < 2^{4^{\omega(N)}}$). |
| **P3** | **C3 — Ljunggren (1943) / fermeture $s = 1$** | `strategy/Strategy/Proofs/NagellLjunggren.lean` (+ export `Strategy/Proofs.lean`) | `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` + `instance : GoalDrisTwoThirdsBound` ($3p^\alpha < 2m^2$) | `squarefree_one_two_squares`, `squarefree_one_alpha_mod_16`, `dris_two_thirds_of_no_sf_one`. |
| **P4** | **C4 — McDaniel (1970) / Steuerwald $E = 2$** | `strategy/Strategy/Proofs/SteuerwaldExtended.lean` | `instance : GoalGRHBoundedEvenExponentsImpossible 2` (pas tous les exposants pairs dans $\{2, 4\}$) | `CyclotomicAndGraph.lean`, `SylvesterOmega.lean` (P1). |
| **P5** | **B4 — Luca–Pomerance (2010)** | `assumptions/Assumptions/Proofs/LucaPomerance.lean` | `luca_pomerance_radical : LucaPomeranceRadicalStmt` ($8N < \operatorname{rad}(N)^3$ pour $N \ge N_0$) + `instance` | `Euler.lean`, `AcquaahKonyagin.lean`. |
| **P6** | **D1 / D2 — Front de recherche** | Extensions de `strategy/Strategy/MultiComponentABCTrack.lean` & `Proofs/` | Lemmes nouveaux vers `GoalAlphaOneDrisNarrowBandImpossible` (bande $\frac{2}{\sqrt{3}} v \le u < 2v$) ou `GoalBoundedInDegreeOverlap` (degrés entrants dans $G(N)$ sous *abc* + GRH) | Phases A–C + filtre anti-*spoof* obligatoire. |
| **P7** | **E — Assemblage final** | `PerfectNumber/OddPerfect.lean` | Prouver `no_odd_perfect` sans `sorry` dès qu'une voie complète de `Reductions.lean` est déchargée | Une voie complète de `Reductions.lean`. |

---

## 4. Règles strictes d'exécution par cycle (15–20 minutes)

1. **Lecture obligatoire en début de cycle** : lire `PROOF_PLAN.md`, `PROGRESS.md` et `AGENTS.md`. Ne jamais rejouer une impasse consignée dans la section 3 de `PROGRESS.md`.
2. **Séparation exploration / formalisation / audit** :
   - Utiliser **`math-strategist`** pour concevoir les lemmes atomiques, vérifier les cas limites (`n = 0`, `c = 0`, `ℕ` vs `ℤ`) et appliquer le test anti-*spoof* (`descartesSpoof`).
   - Utiliser **`lean-prover`** pour formaliser **un ou deux lemmes atomiques à la fois** et lancer `lake build <Module>` après chaque édition.
   - Utiliser **`proof-auditor`** en fin de cycle pour valider `lake build`, l'inventaire `grep` des primitives interdites, `#print axioms` et la fidélité sémantique.
3. **Architecture Lake inviolable** :
   - Système `module` Lean `v4.37.0` (`module`, imports ciblés, `public section`, `@[expose]` si nécessaire).
   - `Assumptions` ne doit **jamais** importer `Strategy` (DAG strict : `Assumptions` → `Strategy` → `PerfectNumber`).
   - Ne jamais modifier `lakefile.toml`, `lean-toolchain`, `AGENTS.md`, ni affaiblir un `...Stmt` existant.
4. **Règle anti-boucle (max 3 essais)** : si un lemme ou une tactique échoue après 3 essais ou dépasse `maxHeartbeats`, ne pas insister : consigner l'impasse précise (but `goals`, hypothèses, cause) dans `PROGRESS.md` et soit reformuler via `math-strategist`, soit passer au jalon suivant.
5. **Checkpoint disque obligatoire avant fin de cycle** :
   - Laisser l'arbre dans un état qui **compile intégralement (`lake build` code 0, zéro `sorry` ajouté, zéro avertissement)**.
   - Mettre à jour `PROGRESS.md` (jalon travaillé, lemmes prouvés + sortie `#print axioms`, impasses découvertes, prochaine étape exacte).
   - **Note Git / Sandbox** : si l'exécution tourne dans `--sandbox`, `.git/index.lock` est en lecture seule ; ne pas tenter de `git commit` forcé ni de contournement sandbox — le script hôte (`scripts/run_autonomous_teamwork.sh`) se charge du contrôle final et du commit Git sur la branche dédiée à la fin de chaque cycle.
