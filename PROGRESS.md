# PROGRESS.md — Journal d'état et registre d'impasses (`OddPerfect`)

Ce fichier est la **mémoire persistante sur disque** de la session autonome.
**Tout cycle DOIT lire ce fichier au démarrage et le mettre à jour avant de se terminer.**

---

## 1. Tableau d'avancement des jalons (`1837dbf` sur `main`)

| Priorité | Jalon | Cible Lean | Statut | Notes / Axiomes |
| :---: | :--- | :--- | :--- | :--- |
| Socle | Euler, Touchard, Sylvester ($105 \nmid N$) | `assumptions/Assumptions/Proofs/{Euler,Touchard,Sylvester}.lean` | **✅ Prouvé** | `[propext, Classical.choice, Quot.sound]` |
| Phase A | Socle canonique + Axes 1–4 Niveau 1 + 5 réductions | `strategy/Strategy/Proofs/*.lean` | **✅ Prouvé** | 41 théorèmes, 0 `sorry` |
| C1–C2 | Axe 5 Niveau 1 (*abc* multi-composantes + générateur $q_*$ + fenêtre Dris) + 2 réductions | `strategy/Strategy/Proofs/MultiComponentABC.lean` | **✅ Prouvé** | 7 théorèmes, 6 `instance`s, 0 `sorry` |
| **B2** | Acquaah–Konyagin ($P_1(N)^3 < 3N$) + corollaires inconditionnels | `assumptions/Assumptions/Proofs/AcquaahKonyagin.lean` | **✅ Prouvé** | `instance : AssumeAcquaahKonyaginUpperBound`, 7549 jobs |
| **P1 (B1)** | Sylvester $\omega(N) \ge 5$ (`AssumeSylvesterOmegaGeFive`) | `assumptions/Assumptions/Proofs/SylvesterOmega.lean` | **✅ Prouvé** | `instance : AssumeSylvesterOmegaGeFive`, 1 957 lignes (71 théorèmes), `[propext, Classical.choice, Quot.sound]`, 7 551 jobs |
| **P2 (B3)** | Dickson (1913) & Nielsen (2003) (`N < 2 ^ (4 ^ ω(N))`) | `assumptions/Assumptions/Proofs/{Nielsen,Dickson}.lean` | **✅ Prouvé** | `instance : AssumeNielsenUpperBound` & `AssumeDicksonFinite`, 1 642 + 34 lignes, `[propext, Classical.choice, Quot.sound]`, 7 555 jobs |
| **P3 (C3)** | Ljunggren (1943) / $s = 1$ $\implies$ `GoalDrisTwoThirdsBound` | `strategy/Strategy/Proofs/NagellLjunggren.lean` | **⬜ À faire** | Ferme aussi `GoalDrisTwoThirdsBound` via `dris_two_thirds_of_no_sf_one` |
| **P4 (C4)** | McDaniel (1970) / Steuerwald $E = 2$ | `strategy/Strategy/Proofs/SteuerwaldExtended.lean` | **⬜ À faire** | `GoalGRHBoundedEvenExponentsImpossible 2` |
| **P5 (B4)** | Luca–Pomerance (2010) ($8N < \operatorname{rad}(N)^3$) | `assumptions/Assumptions/Proofs/LucaPomerance.lean` | **⬜ À faire** | `AssumeLucaPomeranceRadical` |
| **P6 (D1–D2)** | Front de recherche (bande Dris $\alpha = 1$ / overlap $G(N)$) | `strategy/Strategy/MultiComponentABCTrack.lean` + `Proofs/` | **🔬 Ouvert** | Doit passer les 2 filtres anti-*spoof* |
| **P7 (E)** | Assemblage final `PerfectNumber.no_odd_perfect` | `PerfectNumber/OddPerfect.lean` | **🔬 Ouvert** | Critère d'arrêt anticipé |

---

## 2. Journal des cycles (checkpoints)

### Cycle 0 — Initialisation (`2026-12-16`, commit `1837dbf`)
- **État initial vérifié** : `lake build` OK (7549 jobs), 0 avertissement hors les 2 `sorry` ouverts (`PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`).
- **Prochaine action recommandée (Cycle 1)** : attaquer **P1 (`B1 — SylvesterOmegaGeFive`)** dans `assumptions/Assumptions/Proofs/SylvesterOmega.lean` en commençant par une esquisse atomique via `math-strategist` :
  1. Lemmes autonomes dans `Assumptions.Proofs` (sans importer `Strategy`) : minoration $\prod_{p \mid n} \frac{p}{p-1} > 2$ sous forme d'entiers $2 \varphi(\operatorname{rad}(n)) < \operatorname{rad}(n)$ ;
  2. Cas $3 \nmid n \implies 7 \le \omega(n)$ (déjà simple par produit des 6 plus petits premiers $\ge 5$ : $5,7,11,13,17,19$) ;
  3. Cas $3 \mid n$ : exclure $\omega(n) \le 3$ puis éliminer les quadruplets admissibles avec $105 \nmid n$ (soit $3 \mid n, 5 \mid n, 7 \nmid n$, soit $3 \mid n, 5 \nmid n, 7 \mid n$, soit $3 \mid n, 5 \nmid n, 7 \nmid n$) par abondance + congruences sur $\sigma(q^{2e})$ et diviseurs premiers.

*(Ajouter chaque nouveau cycle ci-dessous au format : `### Cycle N — <horodatage> — <jalon>` avec : Objectif, Lemmes prouvés, Audit `lake build` + `#print axioms`, Prochaine action.)*

### Cycle 1 — `2026-12-17T00:00:36+01:00` → `00:20:38+01:00` — **P1 (`B1 — SylvesterOmegaGeFive`)**
- **Objectif** : prouver `SylvesterOmegaGeFiveStmt` (`5 ≤ omega n`) dans `assumptions/Assumptions/Proofs/SylvesterOmega.lean` sans importer `Strategy`.
- **Travail accompli et compilé (0 `sorry`, 0 avertissement, `lake build Assumptions.Proofs.SylvesterOmega` OK en 4120 jobs)** :
  - `math-strategist` a conçu un DAG complet en 20 lemmes atomiques ; `lean-prover` a écrit **1 333 lignes (49 théorèmes prouvés)** dans `assumptions/Assumptions/Proofs/SylvesterOmega.lean` :
    - socle abondance sur `ℕ` (`abundancy_upper_bound_primeFactors`, `abundancy_upper_bound_exact_one`, `abundancy_lower_bound_subset`, `abundancy_bound_two`/`three`/`four`) ;
    - mini-Zsigmondy élémentaire autonome (`exists_primitive_prime_dvd_sigma_sub_one`, `killer_lemma_for_odd_perfect`, `non_euler_has_killer_successor`) ;
    - Grande Dichotomie modulo 5 (`grand_dichotomy_three_five_four_primes`) ;
    - élimination complète de `not_omega_le_two`, `not_omega_le_four_of_not_three_dvd`, `not_omega_eq_three_of_three_dvd`, et `not_four_primes_three_seven` (`{3, 7, q₃, q₄}`).
- **Cause de fin de cycle** : interruption par `--print-timeout 1200s` avant les derniers théorèmes et l'audit ; bug `git add -A -- ':!logs'` corrigé dans `scripts/run_autonomous_teamwork.sh`.
- **Prochaine action exacte (Cycle 2)** : **CONTINUER** `assumptions/Assumptions/Proofs/SylvesterOmega.lean` (ne pas réécrire les 1 333 lignes déjà compilées !) pour :
  1. prouver le dernier sous-cas `not_four_primes_three_five` (`{3, 5, q₃, q₄}` via `grand_dichotomy_three_five_four_primes` déjà prouvé en ligne 731) et le cas résiduel `3 ∣ n, 5 ∤ n, 7 ∤ n` (immédiat par `abundancy_bound_four` sur `3, 11, 13, 17`) ;
  2. assembler `theorem sylvester_omega_ge_five : SylvesterOmegaGeFiveStmt` et `instance : AssumeSylvesterOmegaGeFive := ⟨sylvester_omega_ge_five⟩` ;
  3. ajouter `public import Assumptions.Proofs.SylvesterOmega` dans `assumptions/Assumptions/Proofs.lean` ;
  4. auditer via `proof-auditor` (`lake build`, `grep`, `#print axioms`, `inferInstance`) puis passer à **P2 (`B3 — Dickson & Nielsen`)**.

### Cycle 2 — `2026-12-17T03:18+01:00` → `03:53+01:00` — **P1 (`B1 — SylvesterOmegaGeFive`) & P2 (`B3 — Nielsen & Dickson`) terminés & audités**
- **Objectif** : achever et auditer **P1 (`SylvesterOmega`)**, puis formaliser et auditer **P2 (`Nielsen` & `Dickson`)** dans `assumptions/Assumptions/Proofs/`.
- **Lemmes prouvés & compilés (0 `sorry`, 0 avertissement)** :
  - **P1 (`B1`)** — `assumptions/Assumptions/Proofs/SylvesterOmega.lean` (+624 lignes, 1 957 lignes au total, 71 théorèmes) : utilitaires modulaires sur `11 ^ d % r`, `not_three_killer_target_29_89_149`, élimination complète de `{3, 5, q₃, q₄}` (`q₃ ∈ {11, 13, 17, 19, 23, 29}`, y compris les cas à `q₄` non borné pour `q₃ ∈ {11, 13}` via `abundancy_lower_bound_subset` + `abundancy_upper_bound_exact_one`), `not_four_primes_three_ge_eleven`, `not_omega_eq_four_of_three_dvd`, **`sylvester_omega_ge_five : SylvesterOmegaGeFiveStmt`** et **`instance : AssumeSylvesterOmegaGeFive`**.
  - **P2 (`B3`)** — `assumptions/Assumptions/Proofs/Nielsen.lean` (1 642 lignes, 39 théorèmes) : preuve 100 % sur `ℕ` (sans `ℝ`, `ℚ` ni `Real.log`, `zify` local uniquement sur 2 identités polynomiales) du Lemme 1 de Nielsen (`nielsen_prod_bound`), de la récurrence symétrique sur partitions `(U, W, Z)` (`nielsen_outer_induction`), **`nielsen_upper_bound : NielsenUpperBoundStmt`** et **`instance : AssumeNielsenUpperBound`**.
  - **P2 (`B3`)** — `assumptions/Assumptions/Proofs/Dickson.lean` (34 lignes) : corollaire direct de `nielsen_upper_bound` via `Set.finite_Iio_nat (2 ^ (4 ^ k))`, **`dickson_finite : DicksonFiniteStmt`** et **`instance : AssumeDicksonFinite`**.
  - `assumptions/Assumptions/Proofs.lean` : ajout de `public import Assumptions.Proofs.SylvesterOmega`, `public import Assumptions.Proofs.Nielsen` et `public import Assumptions.Proofs.Dickson`.
- **Audits indépendants (`proof-auditor`) — APPROUVÉS (`PASS`)** :
  - `lake build` : **OK** (7 555 jobs, 0 avertissement hors les 2 `sorry` ouverts de `PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`).
  - `lake env lean -DwarningAsError=true` : **OK (code 0)** sur `SylvesterOmega.lean`, `Nielsen.lean`, `Dickson.lean`, `Assumptions/Proofs.lean`, `Assumptions.lean` et `Strategy.lean`.
  - `grep` des primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes.
  - `#print axioms` :
    - `Assumptions.Proofs.sylvester_omega_ge_five` : `[propext, Classical.choice, Quot.sound]`
    - `Assumptions.Proofs.nielsen_upper_bound` : `[propext, Classical.choice, Quot.sound]`
    - `Assumptions.Proofs.dickson_finite` : `[propext, Classical.choice, Quot.sound]`
  - `inferInstance` validé sans collision de noms avec `Assumptions` + `Strategy` + `PerfectNumber` ouverts simultanément pour `AssumeSylvesterOmegaGeFive`, `AssumeNielsenUpperBound` et `AssumeDicksonFinite`.
- **Prochaine action exacte (Cycle 3)** : attaquer **P3 (`C3 — Ljunggren (1943) / fermeture s = 1`)** dans `strategy/Strategy/Proofs/NagellLjunggren.lean` (+ export `strategy/Strategy/Proofs.lean`) afin de prouver `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` et décharger `instance : GoalDrisTwoThirdsBound` (`3 * p ^ α < 2 * m ^ 2`) via `dris_two_thirds_of_no_sf_one` (en commençant par l'esquisse atomique `math-strategist` sur l'équation de Nagell–Ljunggren $(x^n - 1)/(x - 1) = y^2$ / le cas $s = 1$ déjà préparé dans `Strategy/Proofs/EulerExponent.lean` et `DrisAndIndex.lean`).

---

## 3. Registre des impasses et pièges connus (NE PAS REJOUER)

| ID | Domaine | Impasse / Piège confirmé | Règle d'évitement |
| :--- | :--- | :--- | :--- |
| **IMP-01** | Architecture Lake | `Assumptions` ne peut pas importer `Strategy` (cycle de dépendances). | Tout lemme requis dans `assumptions/Assumptions/Proofs/` doit être autonome ou importé d'un autre module `Assumptions.Proofs.*`, jamais de `Strategy`. |
| **IMP-02** | Anti-*spoof* | Toute preuve visant $\alpha = 1$ sans exploiter la primalité réelle de $p$ ni le vrai radical $\operatorname{rad}(N)$ est réfutée par `descartesSpoof` ($3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$). | Vérifier chaque lemme de recherche D1/D2 contre `descartesSpoof` avant de formaliser. |
| **IMP-03** | Lean `v4.37.0` perf | Appeler `nlinarith` ou `omega` dans un contexte saturé de `let`-bindings déclenche `maxHeartbeats`. | Extraire un lemme arithmétique pur ou utiliser `calc` + `Nat.mul_le_mul`. |
| **IMP-04** | Noyau Lean | `omega` / `decide` sur de grands entiers (`10 ^ 1500`, `σ 1 198585576189`, `Nat.Coprime` sur grands entiers, `pow_mul` avec exposant littéral $> 256$) bloque ou émet un avertissement. | Rester symbolique / factorisé, paramétrer les grands exposants par une variable. |
| **IMP-05** | Mathlib `v4.37.0` | `Finsupp.coe_add`, `Finsupp.coe_smul`, `Finsupp.add_apply`, `Finset.one_le_prod'` sont dépréciés ; `rw [P.hn_eq]` échoue sur type dépendant `OddPerfectParams n`. | Utiliser `FunLike.coe_add`, `FunLike.coe_smul`, `add_apply`, `smul_apply`, `Finset.one_le_prod`, et `conv_rhs => rw [P.hn_eq]`. |
| **IMP-06** | Collisions noms | `Strategy.Proofs.*` ouvre à la fois `Strategy.Proofs` et `Assumptions.Proofs`. | Ne pas réutiliser dans `Assumptions.Proofs` les noms déjà publics dans `Strategy.Proofs` (`one_add_pred_mul_sigma_one_prime_pow`, `coprime_prime_sigma_one_prime_pow`). |

---

## 4. Critère d'arrêt anticipé (complétion)

- [ ] `PerfectNumber/OddPerfect.lean` ne contient plus `sorry`
- [ ] `lake build` passe sans erreur ni avertissement inattendu
- [ ] `#print axioms PerfectNumber.no_odd_perfect` $\subseteq$ `[propext, Classical.choice, Quot.sound]`
