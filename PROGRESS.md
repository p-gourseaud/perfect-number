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
| **P3 (C3)** | Ljunggren (1943) / $s = 1$ $\implies$ `GoalDrisTwoThirdsBound` | `strategy/Strategy/Proofs/NagellLjunggren.lean` | **✅ Prouvé** | `instance : GoalNoOddPerfectAlphaGeFiveSquarefreeOne` & `GoalDrisTwoThirdsBound`, 535 lignes, `[propext, Classical.choice, Quot.sound]`, 7 561 jobs |
| **P4 (C4)** | McDaniel (1970) / Steuerwald $E = 2$ | `strategy/Strategy/Proofs/SteuerwaldExtended.lean` | **⛔ Ouvert (IMP-07) / ✅ Extensions prouvées** | `GoalGRHBoundedEvenExponentsImpossible 2` (mixte $\{2,4\}$) ouvert (IMP-07) ; **Kanold (1941) ($e_q = 2$, $e_q \equiv 7 \pmod{15}$, $e_q = 7$), McDaniel (1970) ($e_q \equiv 1 \pmod 3 \implies 3^8 \mid n$, $e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$, uniforme $e_q = 4$) & Brauer (1943)** (branche $q_0 \not\equiv 1 \pmod 3$ + `brauer_three_dvd` compilés, branche $q_0 \equiv 1 \pmod 3$ en cours) |
| **P5 (B4)** | Luca–Pomerance (2010) ($8N < \operatorname{rad}(N)^3$) | `assumptions/Assumptions/Proofs/LucaPomerance.lean` (IMP-08) + `strategy/Strategy/Proofs/LucaPomeranceUpper.lean` | **⛔ Inversé (IMP-08) / ✅ Vraie borne prouvée** | `8 * n < rad(n)^3` inverse le vrai théorème (IMP-08) ; **Klurman (2016) ($\operatorname{rad}(n)^{14} < n^9$) & vrai Luca–Pomerance (2010) ($\operatorname{rad}(n)^{26} < n^{17}$)** prouvés inconditionnellement (`LucaPomeranceUpper.lean`, 1 607 lignes, 12 théorèmes + `GoalNoOddPerfectBelow 538319925`, `[propext, Classical.choice, Quot.sound]`, 7 567 jobs) |
| **B5** | Silverman (1988) (*abc* $\implies$ non-Wieferich $\gg \log x$) | `assumptions/Assumptions/Proofs/Silverman.lean` | **✅ Prouvé** | `instance : AssumeSilvermanNonWieferichOfABC`, 624 lignes, `[propext, Classical.choice, Quot.sound]`, 7 563 jobs |
| **B6** | Hornfeck–Wirsing (1957/1959) ($V(x) \le \exp(c \log x / \log\log x)$) | `assumptions/Assumptions/Proofs/HornfeckWirsing.lean` | **✅ Prouvé** | `instance : AssumeHornfeckWirsingDensity`, 1 143 lignes, `[propext, Classical.choice, Quot.sound]`, 7 565 jobs |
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

### Cycle 6 — `2026-12-17T05:37+01:00` → en cours — **Extensions complètes `SteuerwaldExtended.lean` (McDaniel $e_q \equiv 4 \pmod 9$ / $e_q = 4$, Kanold $e_q \equiv 7 \pmod{15}$ / $e_q = 7$, Brauer 1943) + schémas vérifiés Axe 5**
- **Checkpoint intermédiaire compilé (`05:05Z`, 0 `sorry`, 0 avertissement)** :
  - `strategy/Strategy/Proofs/SteuerwaldExtended.lean` (2 474 lignes, +1 379 lignes, `lake build Strategy.Proofs.SteuerwaldExtended` OK en 7 511 jobs, `-DwarningAsError=true` OK, `#print axioms` : `[propext, Classical.choice, Quot.sound]` sur les 7 nouveaux théorèmes publics) :
    - **Bloc 4 (McDaniel 1970)** : `thirteen_le_m_factorization_three_of_all_mod_nine_eq_four` ($e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$) et **`no_odd_perfect_all_m_factorization_eq_four`** (uniforme $e_q = 4$, $n = p^\alpha M^8$) ;
    - **Bloc 5 (Kanold 1941)** : **`no_odd_perfect_all_m_factorization_mod_fifteen_eq_seven`** ($e_q \equiv 7 \pmod{15}$) et **`no_odd_perfect_all_m_factorization_eq_seven`** (uniforme $e_q = 7$, $n = p^\alpha M^{14}$) ;
    - **Bloc 6a (Brauer 1943)** : `not_dvd_3pow4_7_11_19`, **`brauer_three_dvd`** ($3 \mid n$ pour tout $q_0$) et **`no_odd_perfect_brauer_of_not_mod_three_eq_one`** ($q_0 \not\equiv 1 \pmod 3$).
- **En cours** : Bloc 6b (**Brauer 1943 COMPLET** : `no_odd_perfect_brauer_of_mod_three_eq_one` en 11 feuilles + `no_odd_perfect_brauer`), puis audit final `proof-auditor`.
- **Schémas atomiques 100 % vérifiés (`math-strategist`) prêts pour le Cycle 7 (ne pas re-explorer)** :
  1. **`DrisNarrowBandABC.lean`** (+ 35 l. dans `NagellLjunggren.lean` pour `sq_sigma_three_pow_even_iff`) : caractérisation rigide inconditionnelle de la bande étroite de Dris (`P.α = 1 ∧ P.m < P.p` $\implies$ `P.s = 1`, `P.u = q^e` (`e ≥ 2`, `q ≥ 5`, `(2*e+1).Prime`), `P.p = σ(q^(2*e))`, `2*P.v^2 = P.p + 1`, `σ(P.v^2) = q^(2*e)`, `Even (omega P.v)`, `6 ≤ omega n`, **`8 * rad(n)^12 < 81 * n^7`**), corollaire **`(5 ≤ P.α ∨ P.s ≠ 1) → P.p < P.m`**, et sous `EffectiveABCConjectureStmt K` : **`(q : ℝ)^(2*e) < K(1/12)^12`**, **`(n : ℝ) < 2 * K(1/12)^36`** et finitude effective des contre-exemples à Dris pour `α = 1`.
  2. **`IndexBounds.lean`** (Chen–Chen 2012 / Broughan–Delbourgo–Zhou 2013 + degrés entrants `G(N)`) : **`¬ Nat.Prime P.index`** (tous `α`), **`P.index ≠ q^2`**, **`15 ≤ P.index`**, **`15 * P.p^P.α < 2 * P.m^2`**, et pour `α = 1` : `P.index ≠ q^(2*b+1)`, `¬ Squarefree P.index`, **`53599 ≤ P.index`**, `n < 2 * P.index^3`, `primeFactorInDegreeFromM P P.p = 1`, `primeFactorInDegreeFromM P r ≤ P.index.factorization r`.
  3. **Bonus `Assumptions`** : Grün (1952) `3 * n.minFac < 2 * omega n + 6`, Perisastri mod 6, et Sylvester complet `¬ (3 ∣ n) → 8 ≤ omega n`.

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

---

## 4. Critère d'arrêt anticipé (complétion)

- [ ] `PerfectNumber/OddPerfect.lean` ne contient plus `sorry`
- [ ] `lake build` passe sans erreur ni avertissement inattendu
- [ ] `#print axioms PerfectNumber.no_odd_perfect` $\subseteq$ `[propext, Classical.choice, Quot.sound]`

### Cycle 6 — 2026-12-17T06:13:01+01:00 — ÉCHEC DE VALIDATION HÔTE (rollback automatique)
- Le contrôle hôte `lake build` / `lake env lean` / intégrité a échoué en fin de cycle (code agy=0, durée=2103s).
- Les fichiers `.lean` modifiés sur ce cycle ont été restaurés au dernier commit vert ; consulter `logs/lean_run_20261217_0318.log` pour le diagnostic exact avant de reprendre.
