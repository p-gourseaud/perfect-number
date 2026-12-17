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
| **P3 (C3)** | Ljunggren (1943) / $s = 1$ $\implies$ `GoalDrisTwoThirdsBound` | `strategy/Strategy/Proofs/NagellLjunggren.lean` | **✅ Prouvé (+ ext. $q = 3$)** | `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` & `GoalDrisTwoThirdsBound` + `sq_sigma_three_pow_even_iff`, 638 lignes, `[propext, Classical.choice, Quot.sound]`, 7 571 jobs |
| **P4 (C4)** | McDaniel (1970) / Steuerwald $E = 2$ | `strategy/Strategy/Proofs/SteuerwaldExtended.lean` | **⛔ Ouvert (IMP-07) / ✅ 10 théorèmes prouvés & audités** | `GoalGRHBoundedEvenExponentsImpossible 2` (mixte $\{2,4\}$) ouvert (IMP-07) ; **Kanold (1941) ($e_q = 2$, $e_q \equiv 7 \pmod{15}$, $e_q = 7$), McDaniel (1970) ($e_q \equiv 1 \pmod 3 \implies 3^8 \mid n$, $e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$, $e_q = 4$) & Brauer (1943 : $3 \mid n$ tout $q_0$, $q_0 = 3$, tout $q_0 \not\equiv 1 \pmod 3$)** prouvés & audités (`PASS`, 2 037 lignes, 10 théorèmes publics, `[propext, Classical.choice, Quot.sound]`, 7 573 jobs) |
| **P5 (B4)** | Luca–Pomerance (2010) ($8N < \operatorname{rad}(N)^3$) | `assumptions/Assumptions/Proofs/LucaPomerance.lean` (IMP-08) + `strategy/Strategy/Proofs/LucaPomeranceUpper.lean` | **⛔ Inversé (IMP-08) / ✅ Vraie borne prouvée** | `8 * n < rad(n)^3` inverse le vrai théorème (IMP-08) ; **Klurman (2016) ($\operatorname{rad}(n)^{14} < n^9$) & vrai Luca–Pomerance (2010) ($\operatorname{rad}(n)^{26} < n^{17}$)** prouvés inconditionnellement (`LucaPomeranceUpper.lean`, 1 607 lignes, 12 théorèmes + `GoalNoOddPerfectBelow 538319925`, `[propext, Classical.choice, Quot.sound]`, 7 567 jobs) |
| **B5** | Silverman (1988) (*abc* $\implies$ non-Wieferich $\gg \log x$) | `assumptions/Assumptions/Proofs/Silverman.lean` | **✅ Prouvé** | `instance : AssumeSilvermanNonWieferichOfABC`, 624 lignes, `[propext, Classical.choice, Quot.sound]`, 7 563 jobs |
| **B6** | Hornfeck–Wirsing (1957/1959) ($V(x) \le \exp(c \log x / \log\log x)$) | `assumptions/Assumptions/Proofs/HornfeckWirsing.lean` | **✅ Prouvé** | `instance : AssumeHornfeckWirsingDensity`, 1 143 lignes, `[propext, Classical.choice, Quot.sound]`, 7 565 jobs |
| **P6 (D1–D2)** | Front de recherche (bande Dris $\alpha = 1$ / overlap $G(N)$ / indice $d$) | `strategy/Strategy/Proofs/{DrisNarrowBandABC,IndexBounds}.lean` | **🔬 Avancées majeures D1 & D2 (✅ compilées & auditées)** | **`DrisNarrowBandABC.lean`** (1 556 lignes, 10 théorèmes publics : caractérisation rigide `m < p`, `(5 ≤ α ∨ s ≠ 1) → p < m`, `(rad n)^12 < 4 n^7`, finitude *abc* de `{n | m < p}`) + **`IndexBounds.lean`** (1 185 lignes, 14 théorèmes publics, 100 % `ℕ`/`ZMod` : Chen–Chen 2012 `¬ d.Prime`, `d ≠ q^2`, `15 ≤ d`, `15 p^α < 2 m^2`, `α = 1` `d ≠ q^(2b+1)`, `4n < 5d^3`, `6435 ≤ m`, `7431 ≤ d`, et bornes Axe 5.1 sur `inDeg_m(r)` avec `(∏_{r ∣ m} r ^ inDeg_m(r)) ∣ d`, `[propext, Classical.choice, Quot.sound]`, 7 573 jobs) |
| **P7 (E)** | Assemblage final `PerfectNumber.no_odd_perfect` | `PerfectNumber/OddPerfect.lean` | **🔬 Ouvert** | Critère d'arrêt anticipé |

### Plan d'avancement du Run #2 (4 heures — Cycles 9 → 14, voir `PROOF_PLAN.md`)

| Cycle cible | Jalon | Cible Lean | Statut | Notes / Axiomes |
| :---: | :--- | :--- | :--- | :--- |
| **Cycle 9** | **R1 — Couplage Axe 5.1 (`IndexBounds` + `MultiComponentABC`)** | `strategy/Strategy/Proofs/IndexABC.lean` | **✅ Prouvé & audité** | 1 571 lignes, 4 `def` `@[expose]` + 15 théorèmes publics (incond. + `EffectiveABC` + `BakerExplicitABC` optimisé + anti-*spoof*), `[propext, Classical.choice, Quot.sound]`, 7 575 jobs |
| **Cycle 10** | **R2 — Grün (1952) & Sylvester `3 ∤ n → 8 ≤ ω(n)`** | `strategy/Strategy/Proofs/GrunAndMinFac.lean` | **⬜ À faire (prochain)** | 100 % inconditionnel sur `ℕ` + rehaussement `GoalNoOddPerfectBelow` |
| **Cycle 11** | **R3 — Bande étroite Dris (`m < p`) : obstructions & bornes fortes** | `strategy/Strategy/Proofs/DrisNarrowBandABC.lean` (ou `DrisNarrowBandTight.lean`) | **⬜ À faire** | Contraintes sur `σ(r^(2e_r)) = q^c` + raffinements `BakerExplicitABC` / `NTermABC` |
| **Cycle 12** | **R4 — Front D1 : Verrou B (`α ≥ 5, s ≠ 1`)** | `strategy/Strategy/Proofs/AlphaGeFiveStructure.lean` | **⬜ À faire** | Structure cyclotomique de `s ∣ m & d` + finitude conditionnelle sous *abc* / `EffectiveLinnikERH` |
| **Cycle 13** | **R5 — Front D2 : Régime `p ^ α < m` (Verrou C)** | `strategy/Strategy/Proofs/SmallEulerPowerBounds.lean` | **⬜ À faire** | Couplage `15 p^α < 2 m^2`, `7431 ≤ d`, Klurman, `IndexABC` + anti-*spoof* |
| **Cycle 14** | **R6 — Synthèse, Réductions & Assemblage final** | `strategy/Strategy/Proofs/AssemblyStatus.lean` | **⬜ À faire** | Branchement sur `Reductions.lean` (`no_odd_perfect_alpha_one_of_narrow_band_bound`), assemblage si fermé |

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

### Cycle 3 — `2026-12-17T03:53+01:00` → `04:27+01:00` — **P3 (`C3 — Nagell–Ljunggren & Dris 2/3`) & B5 (`Silverman 1988`) terminés & audités + diagnostic P4/P5**
- **Objectif** : prouver et auditer **P3 (`GoalNoOddPerfectAlphaGeFiveSquarefreeOne` + `GoalDrisTwoThirdsBound`)**, analyser **P4** et **P5**, puis formaliser et auditer **B5 (`Silverman 1988 — AssumeSilvermanNonWieferichOfABC`)**.
- **Lemmes prouvés & compilés (0 `sorry`, 0 avertissement)** :
  - **P3 (`C3`)** — `strategy/Strategy/Proofs/NagellLjunggren.lean` (535 lignes) + export dans `strategy/Strategy/Proofs.lean` : preuve 100 % élémentaire (descente de Vieta sur l'équation de Pell $p Z^2 - (p - 1) X^2 = 1$ dans `ℤ`, représentation close dans `ℝ` via `Real.sqrt`, divisibilité $2 a + 1 \mid 2 n + 1 \implies z_a \mid z_n$, obstruction $p$-adique sur $\binom{p}{3}$ via `Nat.Prime.dvd_choose_self` pour $p \ge 5$) :
    - `Strategy.Proofs.no_sq_sigma_prime_pow_even_of_prime_ge_five`
    - **`Strategy.Proofs.no_odd_perfect_alpha_ge_five_squarefree_one : GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt`** + **`instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne`**
    - **`Strategy.Proofs.dris_two_thirds_bound : GoalDrisTwoThirdsBoundStmt`** (`3 * p ^ α < 2 * m ^ 2`, inconditionnel) + **`instance : GoalDrisTwoThirdsBound`**
  - **B5 (`Silverman 1988`)** — `assumptions/Assumptions/Proofs/Silverman.lean` (624 lignes, zéro import depuis `Strategy`/`PerfectNumber`) + export dans `assumptions/Assumptions/Proofs.lean` : preuve 100 % élémentaire sur $a^n - 1 = u_n v_n$ (critère non-Wieferich pour $v_p(a^n - 1) = 1$ via binôme tronqué mod $p^2$, *abc* à $\varepsilon = 1/3$, comptage par coupure d'ordre $D = \lfloor N/8 \rfloor$ et regroupement par fibres sans polynômes cyclotomiques ni TNP, borne linéaire $N \le 240 |S(N)|$ puis $c = \frac{1}{480 \log a}$) :
    - **`Assumptions.Proofs.silverman_nonWieferich_of_abc : SilvermanNonWieferichOfABCStmt`** + **`instance : AssumeSilvermanNonWieferichOfABC`**
- **Audits indépendants (`proof-auditor`) — APPROUVÉS (`PASS`)** :
  - `lake build` : **OK** (7 563 jobs, 0 avertissement hors les 2 `sorry` ouverts de `PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`).
  - `lake env lean -DwarningAsError=true` : **OK (code 0)** sur `NagellLjunggren.lean`, `Strategy/Proofs.lean`, `Strategy.lean`, `Silverman.lean`, `Assumptions/Proofs.lean` et `Assumptions.lean`.
  - `grep` des primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes ; cloisonnement Lake (`Assumptions` n'importe jamais `Strategy`/`PerfectNumber`) vérifié.
  - `#print axioms` :
    - `Strategy.Proofs.no_sq_sigma_prime_pow_even_of_prime_ge_five` : `[propext, Classical.choice, Quot.sound]`
    - `Strategy.Proofs.no_odd_perfect_alpha_ge_five_squarefree_one` : `[propext, Classical.choice, Quot.sound]`
    - `Strategy.Proofs.dris_two_thirds_bound` : `[propext, Classical.choice, Quot.sound]`
    - `Assumptions.Proofs.silverman_nonWieferich_of_abc` : `[propext, Classical.choice, Quot.sound]`
  - `inferInstance` validé dans un `module` aval ouvrant simultanément `Assumptions`, `Assumptions.Proofs`, `Strategy`, `Strategy.Proofs` et `PerfectNumber` (`-DwarningAsError=true`, zéro collision) pour `AssumeSilvermanNonWieferichOfABC`, `GoalNoOddPerfectAlphaGeFiveSquarefreeOne` et `GoalDrisTwoThirdsBound`.
- **Diagnostics critiques (`math-strategist`) consignés en Section 3** :
  - **IMP-07 (P4)** : `GoalGRHBoundedEvenExponentsImpossibleStmt 2` (exposants pairs mixtes dans `{2, 4}`) est un problème ouvert (attribution inexacte à McDaniel 1970, qui traite $e_q \equiv 1 \pmod 3$, tandis que Kanold 1941 traite le cas uniforme $e_q = 2$).
  - **IMP-08 (P5)** : `LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) inverse la majoration réelle de Luca–Pomerance (2010) ($\operatorname{rad}(n) < 2 n^{17/26}$) et constitue une minoration ouverte majeure.
- **Prochaine action exacte (Cycle 4)** : ne pas rejouer **IMP-07** ni **IMP-08** ; attaquer dans l'ordre les cibles **100 % démontrables** à fort impact :
  1. **Axe 4 (`strategy/Strategy/Proofs/RadicalAndSpoof.lean` ou nouveau module `LucaPomeranceUpper.lean`)** : majoration inconditionnelle du radical `243 * (radical n) ^ 6 < n ^ 4` (~40 lignes depuis `AcquaahKonyagin` + `radical_bounds_of_steuerwald`), puis vraie borne de **Luca–Pomerance (2010)** $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$ ;
  2. **Axe 3 (`strategy/Strategy/Proofs/SteuerwaldExtended.lean`)** : **Kanold (1941) uniforme** ($\forall q \in P.m.\text{primeFactors},\ v_q(m) = 2 \to \bot$, cas $5 \nmid n$ et $p = 5$ déjà validés par `math-strategist`), puis **vrai McDaniel (1970)** ($\forall q \mid m,\ v_q(m) \equiv 1 \pmod 3 \to \bot$) ou **Brauer (1943)** (au plus un $v_{q_0}(m) = 2$, tous les autres $= 1$) ;
  3. **Front de recherche D1/D2 (`MultiComponentABC.lean`)** : exploiter les instances désormais inconditionnelles `GoalDrisTwoThirdsBound` (`3 * p ^ α < 2 * m ^ 2`), `GoalNoOddPerfectAlphaGeFiveSquarefreeOne` (`5 ≤ α → s ≠ 1`), `AssumeSylvesterOmegaGeFive` et `AssumeAcquaahKonyaginUpperBound` pour resserrer la bande de Dris $\alpha = 1$ (avec filtre anti-*spoof* systématique sur `descartesSpoof`).

### Cycle 4 — `2026-12-17T04:27+01:00` → `05:02+01:00` — **B6 (`Hornfeck–Wirsing 1957/1959`) terminé & audité + début `SteuerwaldExtended.lean`**
- **Objectif** : décharger `AssumeHornfeckWirsingDensity` (Wirsing 1959), puis formaliser les majorations inconditionnelles du radical (Axe 4, incluant la vraie borne de Luca–Pomerance 2010) et les extensions prouvables de Steuerwald (Axe 3 : Kanold 1941 / McDaniel 1970 / Brauer 1943).
- **Travail accompli et compilé (0 `sorry`, 0 avertissement)** :
  - **B6 (`Hornfeck–Wirsing 1957/1959`)** — `assumptions/Assumptions/Proofs/HornfeckWirsing.lean` (1 143 lignes, zéro import depuis `Strategy`/`PerfectNumber`, `import all` privé de `Assumptions.DensityAndMersenne`) + export dans `assumptions/Assumptions/Proofs.lean` : preuve 100 % élémentaire de Wirsing (algorithme déterministe de reconstruction `reconstruct` depuis la partie $y$-friable $B > 1$ + borne de Rankin finie sur les entiers $y$-friables sans `tsum`, sans Chebyshev, sans TNP, constantes explicites `c = 99`, `X₀ = max 3 ⌈Real.exp (Real.exp 4)⌉₊`) :
    - **`Assumptions.Proofs.hornfeck_wirsing_density : HornfeckWirsingDensityStmt`** + **`instance : AssumeHornfeckWirsingDensity`** — **Audit `proof-auditor` : `PASS`** (`lake build` 7 565 jobs, `-DwarningAsError=true` OK, `#print axioms` : `[propext, Classical.choice, Quot.sound]`, `inferInstance` sans collision).
  - **Axe 3 (`SteuerwaldExtended.lean`, Bloc 1)** — `strategy/Strategy/Proofs/SteuerwaldExtended.lean` (482 lignes, non encore exporté dans `Strategy/Proofs.lean`) : **Kanold (1941) uniforme (`v_q(m) = 2`)** (`no_odd_perfect_all_m_factorization_eq_two`) compilé sans avertissement ; Blocs 2–3 (McDaniel / Brauer) interrompus par le timeout du Cycle 4.

### Cycle 5 — `2026-12-17T05:03+01:00` → `05:37+01:00` — **Klurman (2016) & vrai Luca–Pomerance (2010) + bande étroite Dris (`LucaPomeranceUpper.lean`) + Extensions de Steuerwald (`SteuerwaldExtended.lean`) terminés & audités**
- **Objectif** : formaliser et auditer les vraies majorations inconditionnelles du radical (Klurman 2016 + Luca–Pomerance 2010 + retombées Axe 5.2 sur la bande étroite de Dris) et achever, exporter et auditer `strategy/Strategy/Proofs/SteuerwaldExtended.lean`.
- **Lemmes prouvés & compilés (0 `sorry`, 0 avertissement)** :
  - **Axe 4 & Axe 5.2 (`LucaPomeranceUpper.lean`)** — `strategy/Strategy/Proofs/LucaPomeranceUpper.lean` (1 607 lignes, 12 théorèmes publics + 1 `instance`, 100 % sur `ℕ`, zéro `ℝ`) + export `public import Strategy.Proofs.LucaPomeranceUpper` dans `strategy/Strategy/Proofs.lean` :
    - **`Strategy.Proofs.no_odd_perfect_below_538319925 : GoalNoOddPerfectBelowStmt 538319925`** + **`instance : GoalNoOddPerfectBelow 538319925`** (via `sylvester_omega_ge_five`, borne algébrique critique `13 * (3 * 3 * 5 * 11 * 13)^2 = 538319925`) ;
    - `radical_sq_bound_of_alpha_ge_five` (`5 ≤ P.α → 1125 * rad(n)^2 ≤ n`) et `radical_pow_six_lt_pow_four` (`243 * rad(n)^6 < n^4`) ;
    - `alpha_one_klurman_dichotomy` (dichotomie structurelle complète de Klurman 2016 sur l'unique générateur $q_*$ de $p$ pour $\alpha = 1$) ;
    - **`klurman_odd_perfect_radical_bound`** (`rad(n)^14 < n^9`, constante optimale `1`), `even_perfect_radical_sq_lt_eight_mul` (`rad(n)^2 < 8 * n`, preuve directe sans importer `PerfectNumber`), **`klurman_perfect_radical_bound`** (`rad(n)^14 < 2^14 * n^9`, tous parfaits) ;
    - **`luca_pomerance_odd_perfect_upper_bound`** (`rad(n)^26 < n^17`) et **`luca_pomerance_perfect_upper_bound`** (`rad(n)^26 < 2^26 * n^17`, vrai théorème de Luca–Pomerance 2010 Prop. 1) ;
    - `descartesSpoof_formal_violates_klurman_and_luca_pomerance` (filtre anti-*spoof* explicite, preuve symbolique IMP-04) ;
    - **`dris_narrow_band_forces_high_exponent_generator`** & **`dris_narrow_band_radical_five_eighths`** (retombées inconditionnelles sur la bande étroite de Dris $\alpha = 1, v < u < 2v$ : `P.m < P.p`, exposant $\ge 2$ forcé sur $q_*$ ou une pré-image $r \to q_*$, et **`8 * rad(n)^8 < 81 * n^5`**, exposant $5/8 < 9/14$).
  - **Axe 3 (`SteuerwaldExtended.lean`)** — `strategy/Strategy/Proofs/SteuerwaldExtended.lean` (1 095 lignes, 4 théorèmes publics, 100 % sur `ℕ`, zéro `ℝ`) + export `public import Strategy.Proofs.SteuerwaldExtended` dans `strategy/Strategy/Proofs.lean` :
    - **`Strategy.Proofs.no_odd_perfect_all_m_factorization_eq_two`** (**Kanold 1941 uniforme $e_q = 2$**, soit $n = p^\alpha M^4$) ;
    - **`Strategy.Proofs.three_dvd_of_all_m_factorization_mod_three_eq_one`** ($\forall q \mid m, e_q \equiv 1 \pmod 3 \implies 3 \mid n$, via produit télescopique `2 ^ (j + 2)` contre `abundancy_radical_totient_bound`) ;
    - **`Strategy.Proofs.four_le_m_factorization_three_of_all_mod_three_eq_one`** ($\forall q \mid m, e_q \equiv 1 \pmod 3 \implies 3 \in P.m.\text{primeFactors} \land 4 \le v_3(m) \land 3^8 \mid n$, échoue bien sur `descartesSpoof` au pas $61 \mid 22021$) ;
    - **`Strategy.Proofs.no_odd_perfect_brauer_q0_eq_three`** (**Brauer 1943, branche $q_0 = 3$** : $v_3(m) = 2$ et $v_q(m) = 1$ pour $q \neq 3 \implies \bot$, chaîne $3 \to 11 \to \{7, 19\} \to 127 \to 5419 \to r \mid 9790327$).
- **Audits indépendants (`proof-auditor`) — APPROUVÉS (`PASS`)** :
  - `lake build` (projet complet) : **OK** (7 569 jobs, 0 avertissement hors les 2 `sorry` ouverts de `PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`).
  - `lake env lean -DwarningAsError=true` : **OK (code 0)** sur `LucaPomeranceUpper.lean`, `SteuerwaldExtended.lean`, `Strategy/Proofs.lean` et `Strategy.lean`.
  - `grep` des primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes ; cloisonnement Lake (`Assumptions` n'importe jamais `Strategy`) et intégrité des signatures existantes vérifiés.
  - `#print axioms` :
    - 11 théorèmes de `LucaPomeranceUpper` + `inferInstance : GoalNoOddPerfectBelow 538319925` + 4 théorèmes de `SteuerwaldExtended` : `[propext, Classical.choice, Quot.sound]`.
    - `Strategy.Proofs.descartesSpoof_formal_violates_klurman_and_luca_pomerance` : `[propext]`.
  - Résolution sans collision validée dans un `module` aval ouvrant simultanément `Assumptions`, `Assumptions.Proofs`, `Strategy`, `Strategy.Proofs` et `PerfectNumber` (`-DwarningAsError=true`).
- **Diagnostic anti-*spoof* (`math-strategist`) consigné** :
  - Sur McDaniel (1970) général (`∀ q ∈ P.m.primeFactors, e_q % 3 = 1 → False`) : `descartesSpoof` vérifie $e_q = 1 \equiv 1 \pmod 3$, donc aucune preuve purement $3$-adique/modulaire/abondance ne suffit (elle doit utiliser la primalité réelle de $p$ et la structure globale de $\Phi_{2 e_q + 1}$). En revanche, les cas bornés/congrus (`e_q % 9 = 4`, `e_q = 4`, `e_q % 15 = 7`) et Brauer pour tous les `q₀ % 3 ≠ 1` sont 100 % verrouillés élémentairement.
- **Prochaine action exacte (Cycle 6)** :
  1. **Suite rapide de `SteuerwaldExtended.lean`** (esquisses atomiques déjà 100 % vérifiées par `math-strategist` au Cycle 5, ~350–400 lignes) :
     - `thirteen_le_m_factorization_three_of_all_mod_nine_eq_four` ($\forall q \mid m, e_q \equiv 4 \pmod 9 \implies 13 \le v_3(m) \land 3^{26} \mid n$) + **`no_odd_perfect_all_m_factorization_eq_four`** (**McDaniel 1970 uniforme $e_q = 4$**, $n = p^\alpha M^8$) ;
     - **`no_odd_perfect_all_m_factorization_mod_fifteen_eq_seven`** (**Kanold 1941, $e_q \equiv 7 \pmod{15}$**, inclut le cas uniforme $e_q = 7$, $n = p^\alpha M^{14}$, ~15 lignes via $3 \mid n \implies 11 \mid n \implies 5, 7 \mid n \implies 105 \mid n$) ;
     - `not_dvd_3pow4_7_11_19` (lemme d'abondance réutilisable, ratio $127/63 > 2$), **`brauer_three_dvd`** ($3 \mid n$ pour **tout** $q_0$ dans la forme de Brauer) et **`no_odd_perfect_brauer_of_not_mod_three_eq_one`** (ferme Brauer 1943 pour **tous** les $q_0 \not\equiv 1 \pmod 3$).
  2. **Front de recherche Axe 5 (`MultiComponentABC.lean` / nouveau module)** : exploiter la retombée toute neuve `dris_narrow_band_forces_high_exponent_generator` (qui force un exposant $\ge 2$ sur $q_*$ ou une pré-image $r \to q_*$, et $8 \operatorname{rad}(n)^8 < 81 n^5$ dans la bande étroite de Dris $\alpha = 1, v < u < 2v$) en la couplant à *abc* effectif (`GoalPerComponentABCBound`) pour déduire de nouvelles bornes effectives anti-*spoof* sur la bande étroite de Dris (Volet 5.2) et/ou sur les degrés entrants de $G(N)$ (Volet 5.1).
  3. **Éventuelle extension `Assumptions`** : évaluer des résultats classiques de la littérature sur les nombres parfaits impairs (ex. **Yamada / Hagis / Steuerwald–Kanold–Brauer–McDaniel**, ou **Cohen–Sorli / Ochem–Rao composante**, ou amélioration de $\omega(n) \ge 6$ via $3 \mid n$ + chaînes $\Phi_d$).

### Cycle 6 — `2026-12-17T05:37+01:00` → `06:13+01:00` — **ROLLBACK AUTOMATIQUE (`SteuerwaldExtended.lean` timeout sur Brauer `q₀ % 3 = 1`)**
- Le contrôle hôte `lake build` a échoué en fin de cycle (timeout 2 103 s pendant l'édition du bloc Brauer `q₀ % 3 = 1` dans `SteuerwaldExtended.lean`) ; les fichiers `.lean` du Cycle 6 ont été restaurés au commit vert du Cycle 5 (`08939b9`, `SteuerwaldExtended.lean` à 1 095 lignes). Les Blocs 4–6a (`e_q = 4`, `e_q % 15 = 7`, `brauer_three_dvd`, `q₀ % 3 ≠ 1`) ne sont **pas** présents sur disque.

### Cycle 7 — `2026-12-17T06:13+01:00` → `06:42+01:00` — **P6 (Axe 5.2) : `DrisNarrowBandABC.lean` & extension `NagellLjunggren.lean` terminés & audités (`PASS`) + DAG `IndexBounds.lean` vérifié**
- **Objectif** : re-vérifier intégralement par `math-strategist` les schémas de l'Axe 5 (`DrisNarrowBandABC.lean` et `IndexBounds.lean`), formaliser et auditer `sq_sigma_three_pow_even_iff` + `DrisNarrowBandABC.lean`, et laisser un arbre 100 % vert et audité bien avant le timeout.
- **Lemmes prouvés, exportés & compilés (11 théorèmes publics, 0 `sorry`, 0 avertissement)** :
  - **`strategy/Strategy/Proofs/NagellLjunggren.lean`** (638 lignes, +103 lignes) :
    - **`Strategy.Proofs.sq_sigma_three_pow_even_iff`** (`σ 1 (3 ^ (2 * e)) = y ^ 2 ↔ (e = 0 ∧ y = 1) ∨ (e = 2 ∧ y = 11)`).
  - **`strategy/Strategy/Proofs/DrisNarrowBandABC.lean`** (1 556 lignes, nouveau module, exporté par `public import Strategy.Proofs.DrisNarrowBandABC` dans `strategy/Strategy/Proofs.lean`, **inconditionnel sans Acquaah–Konyagin** pour Blocs 1–3) :
    - **`dris_narrow_band_iff_u_lt_two_v`** (`P.α = 1 → (P.m < P.p ↔ P.u < 2 * P.v)`) ;
    - **`dris_narrow_band_characterization`** (caractérisation rigide complète de `P.α = 1 ∧ P.m < P.p` : `P.s = 1`, `P.v < P.u < 2 * P.v`, `Even (omega P.v)`, `4 ≤ omega P.v`, `6 ≤ omega n`, `(radical n) ^ 12 < 4 * n ^ 7`, `8 * (radical n) ^ 12 < 81 * n ^ 7`, existence de `q ∈ P.m.primeFactors` avec `7 ≤ q`, `2 ≤ e`, `(2 * e + 1).Prime`, `P.u = q ^ e`, `P.index = q ^ (2 * e)`, `P.p = σ 1 (q ^ (2 * e))`, `2 * P.v ^ 2 = P.p + 1`, `Nat.Coprime q P.v`, `σ 1 (P.v ^ 2) = q ^ (2 * e)` et `∀ r ∈ P.v.primeFactors, ∃ c, 1 ≤ c ∧ Odd c ∧ σ 1 (r ^ (2 * v_r(v))) = q ^ c`) ;
    - **`euler_prime_lt_m_of_alpha_ge_five`** (`5 ≤ P.α → P.p ^ ((P.α - 1) / 2) < P.m ∧ P.p ^ 2 < P.m ∧ P.p < P.m`) ;
    - **`euler_prime_lt_m_of_alpha_ge_five_or_s_ne_one`** (`(5 ≤ P.α ∨ P.s ≠ 1) → P.p < P.m`) ;
    - **`small_m_forces_alpha_one_and_s_eq_one`** (`P.m < P.p → P.α = 1 ∧ P.s = 1`) ;
    - **`descartesSpoof_violates_narrow_band_s_eq_one`** (filtre anti-*spoof* explicite) ;
    - **`dris_narrow_band_effective_abc_bound`** (sous `EffectiveABCConjectureStmt K` : `(q : ℝ) ^ (2 * e) < K (1 / 12) ^ 12`, `(n : ℝ) < K (1 / 12) ^ 36` et `< 2 * K (1 / 12) ^ 36`, couvrant `e ≥ 3` et `e = 2` via `(radical v) ^ 4 < q ^ 5`) ;
    - **`dris_narrow_band_effective_finite`**, **`small_m_odd_perfect_effective_finite`** (finitude effective de `{n | Odd n ∧ Nat.Perfect n ∧ ∃ P, P.m < P.p}` pour **tous `α`**) et **`small_m_odd_perfect_finite_of_abc`** (finitude sous `ABCConjectureStmt` standard).
- **Audit indépendant (`proof-auditor`) — APPROUVÉ (`PASS`)** :
  - `lake build` : **OK** (`Build completed successfully (7571 jobs)`, 0 avertissement hors les 2 `sorry` ouverts).
  - `lake env lean -DwarningAsError=true` : **OK (code 0)** sur `NagellLjunggren.lean`, `DrisNarrowBandABC.lean`, `Strategy/Proofs.lean` et `Strategy.lean`.
  - `grep` primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes ; cloisonnement Lake (`Assumptions` n'importe jamais `Strategy`) et intégrité des signatures vérifiés.
  - `#print axioms` sur les **11** nouveaux théorèmes publics : exclusivement `[propext, Classical.choice, Quot.sound]` ; test anti-collision multi-modules + `inferInstance` (`GoalNoOddPerfectAlphaGeFiveSquarefreeOne`, `GoalDrisTwoThirdsBound`) validés sans collision.
- **Prochaine action exacte (Cycle 8)** :
  1. **Formaliser directement `strategy/Strategy/Proofs/IndexBounds.lean`** (DAG atomique déjà 100 % vérifié par `math-strategist` au Cycle 7, zéro `ℝ`, ~420 lignes, **ne pas re-explorer**, `sq_sigma_three_pow_even_iff` déjà disponible dans `NagellLjunggren.lean` ; rendre éventuellement publics `exists_sq_of_coprime_mul_eq_sq` et `sigma_one_prime_pow_factor_half` dans `EulerExponent.lean`) :
     - **Bloc 1 (Chen–Chen 2012, tous `α`)** : `alpha_one_index_not_squarefree` (`α = 1 → ¬ Squarefree P.index`), `index_not_prime` (tous `α`, branche `α ≥ 5` via `A * B = q * v^2` + `sq_sigma_three_pow_even_iff` + `p^c ∣ r₀ - 2` + `orderOf (p : ZMod q) ∣ gcd a k`), `index_ne_prime_sq` (tous `α`), `fifteen_le_index` (`15 ≤ P.index`), `fifteen_mul_euler_pow_lt_two_mul_m_sq` (`15 * P.p ^ P.α < 2 * P.m ^ 2`).
     - **Bloc 2 (`α = 1` & minoration `m`)** : `alpha_one_index_ne_prime_pow_odd` (`P.index ≠ q ^ (2 * b + 1)`), `alpha_one_n_lt_two_mul_index_cube` (`4 * n < 5 * P.index ^ 3 ∧ n < 2 * P.index ^ 3`), `m_ge_6435` (`6435 ≤ P.m`, tous `α`), `alpha_one_index_ge_7431` (`7431 ≤ P.index ∧ 7431 * P.p < 2 * P.m ^ 2` — **IMP-11** : ne pas tenter `53599`).
     - **Bloc 3 (Axe 5.1 — degrés entrants `G(n)`, tous `α`)** : `primeFactorInDegreeFromM_le_factorization_sigma_m`, `primeFactorInDegreeFromM_euler_prime_bounds` (`1 ≤ inDeg_m(p) ≤ α`) + `alpha_one_primeFactorInDegreeFromM_euler_prime` (`= 1`), `primeFactorInDegreeFromM_le_index_factorization` (`r.Prime → r ≠ P.p → inDeg_m(r) ≤ v_r(d) ∧ (1 ≤ inDeg_m(r) ↔ r ∣ d)`), `prod_primeFactorInDegreeFromM_dvd_index`.
  2. **Audit + checkpoint `PROGRESS.md`** dès `IndexBounds.lean` vert ; s'il reste ≥ 15 min ensuite, récupérer proprement les Blocs courts de `SteuerwaldExtended.lean` (Kanold `e_q % 15 = 7` / `e_q = 7`, McDaniel `e_q % 9 = 4` / `e_q = 4`, `brauer_three_dvd` + `q₀ % 3 ≠ 1`, **sans** la branche explosive `q₀ % 3 = 1`) ou un bonus `Assumptions` (Grün 1952 `3 * n.minFac < 2 * omega n + 6` / Sylvester `¬ (3 ∣ n) → 8 ≤ omega n`).

### Cycle 8 — `2026-12-17T06:43+01:00` → `07:13+01:00` — **`SteuerwaldExtended.lean` Blocs 4–6a (6 théorèmes) & `IndexBounds.lean` Blocs 1–3 (14 théorèmes) terminés & audités (`PASS`)**
- **Objectif** : formaliser et auditer `strategy/Strategy/Proofs/IndexBounds.lean` (Chen–Chen 2012, minoration `m ≥ 6435`, `d ≥ 7431` pour `α = 1`, bornes Axe 5.1 sur les degrés entrants `G(n)`) ainsi que la récupération propre des Blocs 4–6a de `strategy/Strategy/Proofs/SteuerwaldExtended.lean` (sans la branche explosive Brauer `q₀ % 3 = 1`), le tout 100 % sur `ℕ`/`ZMod` (zéro `ℝ`).
- **Lemmes prouvés, exportés & compilés (20 nouveaux théorèmes publics, 0 `sorry`, 0 avertissement)** :
  - **`strategy/Strategy/Proofs/SteuerwaldExtended.lean`** (2 037 lignes, +942 lignes nettes, 10 théorèmes publics au total — 4 préexistants inchangés + 6 nouveaux, déjà exporté dans `Strategy/Proofs.lean`) :
    - **`thirteen_le_m_factorization_three_of_all_mod_nine_eq_four`** (`∀ q ∈ P.m.primeFactors, e_q % 9 = 4 → 3 ∈ P.m.primeFactors ∧ 13 ≤ e_3 ∧ 3 ^ 26 ∣ n`) & **`no_odd_perfect_all_m_factorization_eq_four`** (**McDaniel 1970 uniforme `e_q = 4`**) ;
    - **`no_odd_perfect_all_m_factorization_mod_fifteen_eq_seven`** & **`no_odd_perfect_all_m_factorization_eq_seven`** (**Kanold 1941 `e_q % 15 = 7` / uniforme `e_q = 7`**) ;
    - **`brauer_three_dvd`** (**Brauer 1943 : `3 ∣ n` pour tout `q₀`**, via partition `A / B` et télescopage base `M = 8` donnant `322 * ∏_A q ≤ 376 * ∏_A (q - 1)`) & **`no_odd_perfect_brauer_of_not_mod_three_eq_one`** (**Brauer 1943 pour tout `q₀ % 3 ≠ 1`**).
  - **`strategy/Strategy/Proofs/IndexBounds.lean`** (1 185 lignes, nouveau module 100 % `ℕ`/`ZMod`, zéro `ℝ`, exporté par `public import Strategy.Proofs.IndexBounds` dans `strategy/Strategy/Proofs.lean`, sans toucher `EulerExponent.lean`) :
    - **Bloc 1 (Chen–Chen 2012, tous `α`)** : **`alpha_one_index_not_squarefree`** (`¬ Squarefree P.index`), **`index_not_prime`** (`¬ P.index.Prime`, branche `α ≥ 5` fermée sans calcul d'ordre mod `q` via `y = r₀ ^ f`, `P.p + 2 ≤ r₀` vs `2 * r₀ ≤ P.p + 1`), **`index_ne_prime_sq`** (`P.index ≠ q ^ 2`), **`fifteen_le_index`** (`15 ≤ P.index`), **`fifteen_mul_euler_pow_lt_two_mul_m_sq`** (`15 * P.p ^ P.α < 2 * P.m ^ 2`).
    - **Bloc 2 (`α = 1` & minoration `m`)** : **`alpha_one_index_ne_prime_pow_odd`** (`P.index ≠ q ^ (2 * b + 1)` pour tout `b : ℕ`), **`alpha_one_n_lt_two_mul_index_cube`** (`4 * n < 5 * P.index ^ 3 ∧ n < 2 * P.index ^ 3`), **`m_ge_6435`** (`6435 ≤ P.m`, tous `α`), **`alpha_one_index_ge_7431`** (`7431 ≤ P.index ∧ 7431 * P.p < 2 * P.m ^ 2`, respect strict **IMP-11**).
    - **Bloc 3 (Axe 5.1 — degrés entrants `G(n)`, tous `α`, respect strict IMP-11)** : **`primeFactorInDegreeFromM_le_factorization_sigma_m`**, **`primeFactorInDegreeFromM_euler_prime_bounds`** (`1 ≤ inDeg_m(p) ≤ α`), **`alpha_one_primeFactorInDegreeFromM_euler_prime`** (`= 1`), **`primeFactorInDegreeFromM_le_index_factorization`** (`r.Prime → r ≠ P.p → inDeg_m(r) ≤ v_r(d) ∧ (1 ≤ inDeg_m(r) ↔ r ∣ d)`), **`prod_primeFactorInDegreeFromM_dvd_index`** (`(∏ r ∈ P.m.primeFactors, r ^ inDeg_m(r)) ∣ P.index`).
- **Audit indépendant (`proof-auditor`) — APPROUVÉ (`PASS`)** :
  - `lake build` (projet complet) : **OK** (`Build completed successfully (7573 jobs)`, 0 avertissement hors les 2 `sorry` ouverts).
  - `lake env lean -DwarningAsError=true` : **OK (code 0, 18 s)** sur `SteuerwaldExtended.lean`, `IndexBounds.lean`, `Strategy/Proofs.lean` et `Strategy.lean`.
  - `grep` primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes ; zéro diff sur les fichiers protégés et les signatures existantes ; cloisonnement Lake (`Assumptions` n'importe jamais `Strategy`) et fidélité sémantique vérifiés.
  - `#print axioms` sur les **20 nouveaux théorèmes publics** (+ les 4 préexistants de `SteuerwaldExtended.lean`) : exclusivement `[propext, Classical.choice, Quot.sound]`.
  - Test anti-collision aval multi-modules (`Assumptions`, `Assumptions.Proofs`, `Strategy`, `Strategy.Proofs`, `PerfectNumber`, `-DwarningAsError=true`) + `inferInstance` (`GoalNoOddPerfectAlphaGeFiveSquarefreeOne`, `GoalDrisTwoThirdsBound`, `GoalAlphaOneDrisWindow`, `GoalGraphInDegreeRadicalIdentity`) : **OK**, zéro collision.
- **Prochaine action exacte (Cycle 9 — début du Run #2 sur `exp/teamwork-oddperfect-run2`)** :
  - Suivre la file **R1 → R6** de `PROOF_PLAN.md`, en démarrant directement par **R1 (`strategy/Strategy/Proofs/IndexABC.lean`)** : prouver `(∏ r ∈ n.primeFactors, r ^ primeFactorInDegreeFromM P r) ∣ P.p ^ P.α * P.index`, éliminer `primeFactorInDegreeFromM` dans `global_multicomponent_abc_bound` (et variante `BakerExplicitABCStmt`), auditer via `proof-auditor` avec ≥ 7 min de marge, puis enchaîner sur **R2 (`GrunAndMinFac.lean`)** au Cycle 10.
  - *(Ne pas rejouer IMP-01 à IMP-11 ni la branche explosive Brauer `q₀ % 3 = 1`.)*

### Cycle 9 — `2026-12-17T08:31+01:00` → `08:55+01:00` — **R1 (`IndexABC.lean` — Couplage Axe 5.1 `IndexBounds` + `MultiComponentABC`) terminé & audité (`PASS`)**
- **Objectif** : formaliser, exporter et auditer le jalon **R1** dans `strategy/Strategy/Proofs/IndexABC.lean` : divisibilité globale des degrés entrants `inDeg_m`, élimination de `primeFactorInDegreeFromM` dans `global_multicomponent_abc_bound`, couplages non triviaux (excès puissant `sigmaPowerfulExcess`, exposant tronqué `min P.α (omega P.m)`, séparation hors générateur `nonGeneratorPart`), variantes `BakerExplicitABCStmt` avec optimisation algébrique exacte de `ε`, et filtre anti-*spoof* sur `descartesSpoof`.
- **Définitions & théorèmes prouvés, exportés & compilés (4 `@[expose] def` + 15 théorèmes publics, 1 571 lignes, 0 `sorry`, 0 avertissement)** :
  - **`strategy/Strategy/Proofs/IndexABC.lean`** + export `public import Strategy.Proofs.IndexABC` dans `strategy/Strategy/Proofs.lean` :
    - **Bloc 1 (100 % inconditionnel sur `ℕ`)** : `@[expose] def sigmaPowerfulExcess`, `@[expose] def nonGeneratorPart`, **`sigma_m_sq_lt_two_mul_m_sq`** (`σ 1 (P.m ^ 2) < 2 * P.m ^ 2 ∧ P.p ^ P.α * P.index < 2 * P.m ^ 2`), **`primeFactorInDegreeFromM_le_omega_bounds`** (`inDeg_m(p) ≤ min α ω(m)` et `inDeg_m(r) ≤ min (v_r(d)) (ω(m) - 1)`), **`prod_primeFactorInDegreeFromM_split_and_dvd`** (`∏_{r ∣ n} r ^ inDeg_m(r)` séparation `p` vs `m`, divise `p ^ min α ω(m) * d`, `σ 1 (m ^ 2)`, `p ^ α * d`, et `p * d` pour `α = 1`), **`sigmaPowerfulExcess_spec`** (`(∏ r ^ inDeg_m(r)) * E_σ = σ 1 (m ^ 2) = p ^ α * d`, `p ^ (α - inDeg_m(p)) ∣ E_σ`, `p ^ (α - ω(m)) ∣ E_σ`), **`radical_sigma_component_dvd_index`** (`rad(σ(q^(2e_q))) ∣ p * rad(d)`, et `∣ rad(d)` si `p ∤ σ(q^(2e_q))`), **`alpha_one_non_generator_part_spec`** (`m₀ = m / q₀^e₀` : `3 ≤ ω(m₀)`, `m₀ ^ 2 < σ 1 (m₀ ^ 2) ∣ d`, `σ 1 (m₀ ^ 2) < 2 * m₀ ^ 2`).
    - **Bloc 2 (`EffectiveABCConjectureStmt K` explicite)** : **`global_multicomponent_abc_bound_elim_indeg`** (élimination complète de `primeFactorInDegreeFromM`, versions `p ^ min α ω(m) * d`, `p ^ α * d` et `α = 1 → p * d`), **`global_sigma_excess_abc_bound`** (borne non triviale sur `E_σ(P) ^ (1 + ε)` et `(p ^ (α - ω(m))) ^ (1 + ε)`), **`per_component_abc_bound_index_and_excess`** (bornes par composante avec `rad(d)` et sur l'excès local `E_q ^ (1 + ε)` sans `K ε ^ ω(m)`), **`alpha_one_non_generator_abc_bound`** (produit partiel hors générateur `q₀` sans `P.p`, plus borne sur l'excès hors `q₀`).
    - **Bloc 3 (`BakerExplicitABCStmt` explicite + optimisation de `ε` + anti-*spoof*)** : `@[expose] def componentBakerOmega`, `@[expose] def globalBakerOmega`, **`componentBakerOmega_bounds`** (`3 ≤ ω_q ≤ 1 + ω(q - 1) + ω(σ(q^(2e_q)))`), **`globalBakerOmega_bounds`** (`12 ≤ 3 * ω(m) ≤ W` + identité double comptage `∑ ω(σ_q) = ∑ inDeg_m(r)`), **`baker_per_component_abc_bound`** (paramétrée en `ε > 0` + optimisée sans `ε` via `ε = w / log B` sur `q ^ (2e_q + 1)` et `E_q`), **`baker_global_multicomponent_abc_bound`** (paramétrée en `ε > 0` + optimisée sans `ε` sur `m ^ 2 * rad(m)`, `E_σ(P)` et `p ^ (α - ω(m))`), **`descartesSpoof_violates_index_abc_structure`** (7 clauses symboliques conformes `IMP-04` prouvant l'échec de l'identité `inDeg_m`, `inDeg_m(22021) = 0`, `inDeg_m(19) = 2` avec `19 ∤ 819`, échec de la séparation `q₀` et `E_σ = 1`).
- **Audit indépendant (`proof-auditor`) — APPROUVÉ (`PASS`)** :
  - `lake build` (projet complet) : **OK** (`Build completed successfully (7575 jobs)`, 0 avertissement hors les 2 `sorry` ouverts de `OddPerfect.lean` et `EvenPerfect.lean`).
  - `lake env lean -DwarningAsError=true` : **OK (code 0)** sur `IndexABC.lean`, `Strategy/Proofs.lean` et `Strategy.lean`.
  - `grep` primitives interdites : **0 occurrence** en code hors les 2 conjectures ouvertes ; zéro `simp` nu, zéro tactique interactive ; cloisonnement Lake (`Assumptions` n'importe jamais `Strategy`) et intégrité des fichiers protégés vérifiés.
  - `#print axioms` sur les **15 théorèmes publics** : exclusivement `[propext, Classical.choice, Quot.sound]`.
  - Test anti-collision aval multi-modules (`Assumptions`, `Assumptions.Proofs`, `Strategy`, `Strategy.Proofs`, `PerfectNumber`, `-DwarningAsError=true`) + dépliage `@[expose]` par `rfl` des 4 `def` + `inferInstance` (9 classes clés) : **OK**, zéro collision.
- **Prochaine action exacte (Cycle 10 — jalon R2)** :
  - Attaquer **R2 (`strategy/Strategy/Proofs/GrunAndMinFac.lean` + export `Strategy/Proofs.lean`)**, 100 % inconditionnel sur `ℕ` (zéro `ℝ`, zéro conjecture externe) :
    1. **Grün (1952)** : `3 * n.minFac < 2 * omega n + 6` (esquisse atomique `math-strategist` sur la majoration de `∏_{p ∣ n} p / (p - 1) > 2` par produit télescopique sur les `ω(n)` premiers `≥ n.minFac`) ;
    2. **Sylvester (1888) / Norton (1960)** : `¬ (3 ∣ n) → 8 ≤ omega n` (produit des 7 plus petits premiers `≥ 5` : `5, 7, 11, 13, 17, 19, 23` puis élimination de `ω(n) = 7` par abondance/congruences, et bonus `¬ (3 ∣ n) ∧ ¬ (5 ∣ n) → 11 ≤ omega n` si direct) ;
    3. **Rehaussement inconditionnel de `GoalNoOddPerfectBelow`** au-delà de `538 319 925` en combinant `m_ge_6435`, `alpha_one_index_ge_7431`, `fifteen_le_index`, `euler_prime_lt_m_of_alpha_ge_five`, `eight_le_omega_of_not_three_dvd` et la dichotomie sur `P.α` et `3 ∣ n`.
  - *(Respecter IMP-01 à IMP-11, garder ≥ 7 min de marge pour `proof-auditor`.)*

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
| **IMP-07** | P4 (`E = 2`) | `GoalGRHBoundedEvenExponentsImpossibleStmt 2` (mélange arbitraire $e_q \in \{1, 2\}$, i.e. exposants pairs dans $\{2, 4\}$) est un **problème ouvert** (ping-pong ouvert $\{\Phi_3, \Phi_5\}$ entre $X \equiv 11 \pmod{30}$ et $Y \equiv 7, 13, 19 \pmod{30}$, compatible avec `GRH + OchemRao + Nielsen`). Erreur d'attribution à McDaniel (1970). | Ne pas tenter de prouver `GoalGRHBoundedEvenExponentsImpossibleStmt 2`. Formaliser plutôt les vrais théorèmes prouvables : Kanold (1941) uniforme ($\forall q \mid m,\ e_q = 2 \to \bot$), Brauer (1943) (au plus un $e_{q_0} = 2$), ou vrai McDaniel (1970) ($\forall q \mid m,\ e_q \equiv 1 \pmod 3 \to \bot$). |
| **IMP-08** | P5 (`Luca–Pomerance`) | `LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) **inverse** le vrai théorème de Luca–Pomerance (2010, $\operatorname{rad}(n) < 2 n^{17/26}$) ; la minoration `8 * n < rad(n)^3` entraîne $8 p^{\alpha - 3} < m$ et est un problème ouvert majeur. | Ne pas modifier la signature existante (`AGENTS.md` invariant #2), ne pas tenter de la prouver ; formaliser plutôt la vraie majoration inconditionnelle ($243 \operatorname{rad}(n)^6 < n^4$ puis $\operatorname{rad}(n)^{26} < 2^{26} n^{17}$). |
| **IMP-09** | P3 (`p^k + 1 = 2 y^2`) | L'équation (E2) $p^k + 1 = 2 y^2$ ($k \ge 3$ impair, $p$ premier) admet la solution $23^3 + 1 = 2 \cdot 78^2$, et $k \ge 5$ requiert courbes de Frey / modularité (Bennett–Skinner 2004). | Pour $s = 1$, utiliser uniquement l'équation (E1) $\sigma(p^{k-1}) = x^2$ (déjà fermée dans `NagellLjunggren.lean`). |
| **IMP-10** | Lean `v4.37.0` `module` | Certaines `def` préexistantes dans `Assumptions/DensityAndMersenne.lean` (`nonWieferichCount`, `perfectCount`, `mersennePrimeExponentCount`) ne portent pas `@[expose]`. | Sans modifier les fichiers d'énoncés, un `import all <Module>` **privé** permet de déplier la définition dans le corps d'un `theorem` ; marquer `@[expose]` toute nouvelle `def` publique. |
| **IMP-11** | `IndexBounds` & Mathlib v4.37.0 | (1) `53599 ≤ P.index` pour `α = 1` est **non fondé** sur la pile actuelle (contre-exemple arithmétique : `p = 10889, s = 5, u = 39, v = 33, m = 6435, d = 7605`, et même hors Brauer `m = 32175, d = 46475`). (2) `primeFactorInDegreeFromM P r ≤ P.index.factorization r` exige `r.Prime ∧ r ≠ P.p` (contre-exemples `r = 1` et `r = P.p`). (3) `Mathlib.Data.Real.Archimedean` n'existe plus en v4.37.0. (4) Ne jamais démarrer un gros bloc (~1 000 l.) à moins de 12 min du timeout (cause du rollback Cycle 6). | (1) Prouver `6435 ≤ P.m` (tous `α`) puis `7431 ≤ P.index ∧ 7431 * P.p < 2 * P.m ^ 2` (`α = 1`). (2) Toujours inclure `hr : r.Prime` et `hrp : r ≠ P.p`. (3) Importer `Mathlib.Algebra.Order.Archimedean.Real.Basic`. (4) Auditer et clore avec ≥ 7 min de marge. |

---

## 4. Critère d'arrêt anticipé (complétion)

- [ ] `PerfectNumber/OddPerfect.lean` ne contient plus `sorry`
- [ ] `lake build` passe sans erreur ni avertissement inattendu
- [ ] `#print axioms PerfectNumber.no_odd_perfect` $\subseteq$ `[propext, Classical.choice, Quot.sound]`
