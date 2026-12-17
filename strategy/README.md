# Stratégie d'attaque pour `OddPerfect` (`./strategy/`)

Cette bibliothèque Lake (`Strategy`, configurée via `srcDir = "strategy"` dans [lakefile.toml](../lakefile.toml)) formalise un **plan d'attaque structuré en théorèmes intermédiaires et en 5 phases** pour traiter l'inexistence des nombres parfaits impairs ([OddPerfect.lean](../PerfectNumber/OddPerfect.lean) : `∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) à partir de `./assumptions/` ([OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean), [DensityAndMersenne.lean](../assumptions/Assumptions/DensityAndMersenne.lean), [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean)).

- **Zéro `sorry`, zéro `axiom` global** : chaque jalon intermédiaire est encodé comme une proposition transparente (`abbrev Goal...Stmt : Prop`) et une typeclass (`class Goal... : Prop`), exactement sur le modèle de `./assumptions/`.
- **Réductions logiques machine-vérifiées** : [Strategy/Reductions.lean](Strategy/Reductions.lean) **démontre intégralement en Lean 4** que l'assemblage de l'une quelconque des voies complètes entraîne formellement `OddPerfectTarget`.

**Légende des statuts dans cette feuille de route :**
- **✅ Prouvé en Lean** : compilé, 0 `sorry`, `#print axioms` limité à `[propext, Classical.choice, Quot.sound]`.
- **🔧 Niveau 1 (démontrable)** : résultat classique ou couplage accessible en Lean 4, prêt à formaliser.
- **🔬 Niveau 2 (verrou de recherche ouverte)** : frontière mathématique ouverte dont la résolution clôturerait (ou presque) la conjecture des nombres parfaits impairs.
- **⛔ Erratum / Ouvert (`IMP-07`, `IMP-08`)** : énoncé identifié comme ouvert ou inversé par rapport à la littérature (conservé intact par discipline d'intégrité, vrai théorème formalisé séparément).

---

## 1. Colonne vertébrale : paramétrisation canonique $(p, \alpha, s, u, v)$

À partir du théorème d'Euler ([Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$), l'équation $\sigma(p^\alpha)\sigma(m^2) = 2 p^\alpha m^2$ force :

$$
d := \gcd(m^2, \sigma(m^2)) = \frac{\sigma(m^2)}{p^\alpha}, \qquad
m^2 = d \cdot \frac{\sigma(p^\alpha)}{2}.
$$

Comme $d \cdot \frac{\sigma(p^\alpha)}{2} = m^2$ est un carré parfait, $d$ et $\frac{\sigma(p^\alpha)}{2}$ partagent exactement la même partie sans facteur carré $s$ (`Squarefree s`) :

$$
d = s u^2, \qquad \frac{\sigma(p^\alpha)}{2} = s v^2, \qquad m = s u v, \qquad \sigma(m^2) = p^\alpha s u^2,
$$

ce qui donne le **triplet *abc* exact** sur la composante d'Euler ([CanonicalForm.lean](Strategy/CanonicalForm.lean)) :

$$
1 + 2(p - 1) s v^2 = p^{\alpha + 1}, \qquad \gcd\bigl(1,\ 2(p - 1) s v^2\bigr) = 1.
$$

---

## 2. État actuel : Phases A, B (théorique) & C accomplies (7 573 jobs, 0 `sorry`) ✅

### A. Hypothèses déjà déchargées dans `./assumptions/Assumptions/Proofs/` (**9/19**, soit 100 % des théorèmes théoriques classiques)

| Théorème | Fichier | Énoncé prouvé (`instance`) |
| :--- | :--- | :--- |
| Forme d'Euler (1747 / 1849) | [Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean) | `AssumeEulerOddPerfect` : $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p,m) = 1$ |
| Touchard–Holdener (1953 / 2002) | [Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean) | `AssumeTouchardCongruence` : $N \equiv 1 \pmod{12} \lor N \equiv 9 \pmod{36}$ |
| Sylvester (1888) — $105 \nmid N$ | [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean) | `AssumeSylvesterNotDvd105` : $105 \nmid N$ |
| Sylvester (1888) — $\omega(N) \ge 5$ | [SylvesterOmega.lean](../assumptions/Assumptions/Proofs/SylvesterOmega.lean) | `AssumeSylvesterOmegaGeFive` : $5 \le \omega(N)$ |
| Acquaah–Konyagin (2012) | [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean) | `AssumeAcquaahKonyaginUpperBound` : $P_1(N)^3 < 3 N$ (et $r^4 < N$ pour $r \neq p$) |
| Nielsen (2003) | [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean) | `AssumeNielsenUpperBound` : $N < 2^{4^{\omega(N)}}$ |
| Dickson (1913) | [Dickson.lean](../assumptions/Assumptions/Proofs/Dickson.lean) | `AssumeDicksonFinite` : finitude à $\omega(N) = k$ fixé |
| Silverman (1988) | [Silverman.lean](../assumptions/Assumptions/Proofs/Silverman.lean) | `AssumeSilvermanNonWieferichOfABC` : *abc* $\implies$ non-Wieferich $\gg \log x$ |
| Hornfeck–Wirsing (1957 / 1959) | [HornfeckWirsing.lean](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean) | `AssumeHornfeckWirsingDensity` : $V(x) \le \exp(c \log x / \log\log x)$ |

*(Hypothèses restantes non déchargées dans `Assumptions` : 4 résultats calculatoires massifs — Iannucci $P_2, P_3$, Goto–Ohno $P_1 > 10^8$, Ochem–Rao $N > 10^{1500}$, Nielsen $\omega \ge 10$ ; 7 conjectures/conséquences externes dans [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) — `ABC`, `EffectiveABC`, `BakerExplicitABC`, `NTermABC`, `RH`, `GRH`, `EffectiveLinnikERH` ; et 1 énoncé inversé `LucaPomeranceRadicalStmt`, cf. `IMP-08` ci-dessous.)*

### B. Modules de `./strategy/` et bilan des 5 Axes (**11 modules de preuves** + `Reductions.lean`)

| Module (Spec / Preuves) | Axe mathématique | Jalons **✅ Prouvés** dans [Proofs.lean](Strategy/Proofs.lean) | Verrous **🔧 / 🔬** restants |
| :--- | :--- | :--- | :--- |
| [CanonicalForm.lean](Strategy/CanonicalForm.lean) / [Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean) | Socle $(p, \alpha, s, u, v)$ | `GoalCanonicalDecomposition`, `GoalEulerABCEquation`, `GoalEulerPowerNeSquareRoot` | — |
| [EulerExponentTrack.lean](Strategy/EulerExponentTrack.lean) / [Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) | **Axe 1** — Exposant d'Euler ($\alpha = 1$ vs $\alpha \ge 5$) & *abc* | `GoalABCBoundOnEulerEquation`, `GoalABCLowerBoundOnSForAlphaGeFive`, `squarefree_one_alpha_mod_16`, **`GoalNoOddPerfectAlphaGeFiveSquarefreeOne`** (Ljunggren 1943, inconditionnel), `sq_sigma_three_pow_even_iff` | 🔬 `GoalNoOddPerfectAlphaGeFive` *(Verrou B, $s \neq 1$)*, `GoalNoOddPerfectAlphaOne` *(Verrou A)* |
| [DrisAndIndexTrack.lean](Strategy/DrisAndIndexTrack.lean) / [Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean) + [Proofs/NagellLjunggren.lean](Strategy/Proofs/NagellLjunggren.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) | **Axe 2** — Conjecture de Dris ($p^\alpha < m$) & indice $d = su^2$ | `GoalLargeEulerPowerForcesSmallU`, `euler_prime_cube_bound_unconditional`, `alpha_one_euler_prime_sq_lt_three_m_sq_unconditional`, **`GoalDrisTwoThirdsBound`** ($3p^\alpha < 2m^2$, inconditionnel), **Chen–Chen (2012)** (`¬ d.Prime`, `d ≠ q^2`, `15 ≤ d`, `15 p^α < 2 m^2`, `4n < 5d^3`, `6435 ≤ m`, `α = 1 → 7431 ≤ d`) | 🔬 `GoalNoOddPerfectLargeEulerPower` *(Dris — réduit à $\alpha = 1, s = 1$ et prouvé fini sous *abc*)*, `GoalNoOddPerfectSmallEulerPower` *(Verrou C)* |
| [CyclotomicAndGraphTrack.lean](Strategy/CyclotomicAndGraphTrack.lean) / [Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean) + [Proofs/SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean) | **Axe 3** — Cyclotomie $\Phi_d(q)$, Bang–Zsigmondy, graphe $G(N)$ | `GoalCyclotomicSigmaFactorization`, `GoalGraphClosure`, `GoalZsigmondyPrimitiveDivisor`, **Steuerwald (1937)** (`GoalGRHBoundedEvenExponentsImpossible 0` & `1`), **Kanold (1941)** ($e_q = 2$, $e_q \equiv 7 \pmod{15}$, $e_q = 7$), **McDaniel (1970)** ($e_q \equiv 1 \pmod 3 \implies 3^8 \mid n$, $e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$, $e_q = 4$), **Brauer (1943)** ($3 \mid n$ tout $q_0$, élimination pour tout $q_0 \not\equiv 1 \pmod 3$) | ⛔ `GoalGRHBoundedEvenExponentsImpossible 2` *(mixte $\{2, 4\}$ : ouvert, `IMP-07`)* ; 🔬 cas $E \ge 2$ arbitraire |
| [RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean) / [Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean) + [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean) | **Axe 4** — Radical $\operatorname{rad}(N)$, fenêtres globales & anti-*spoof* | **`GoalNoOddPerfectBelow 538319925`** (algébrique), `abundancy_radical_totient_bound`, **`klurman_odd_perfect_radical_bound`** ($\operatorname{rad}(n)^{14} < n^9$), **`luca_pomerance_perfect_upper_bound`** ($\operatorname{rad}(n)^{26} < 2^{26} n^{17}$), filtres anti-*spoof* (`descartesSpoof`) | ⛔ `LucaPomeranceRadicalStmt` (`8n < rad(n)^3`, minoration inversée ouverte, `IMP-08`) ; 🔬 `GoalGlobalRadicalUpperBound`, `GoalGlobalOmegaUpperBound 9` |
| [MultiComponentABCTrack.lean](Strategy/MultiComponentABCTrack.lean) / [Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) + [Proofs/DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean) + [Proofs/IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) | **Axe 5** — Couplage multi-composantes *abc*, degrés entrants de $G(N)$ & bande de Dris | `GoalPerComponentABCBound`, `GoalIndexOneEffectiveQBound`, `GoalGraphInDegreeRadicalIdentity`, `GoalGlobalMultiComponentABCBound`, `GoalAlphaOneUniqueEulerGenerator`, `alpha_one_dris_window_unconditional`, **`dris_narrow_band_characterization`** (`m < p ⇒ α = 1 ∧ s = 1 ∧ 6 ≤ ω(n) ∧ rad(n)^12 < 4n^7`), **`small_m_odd_perfect_effective_finite`** (finitude effective sous *abc* de $\{n \mid m < p\}$), **`prod_primeFactorInDegreeFromM_dvd_index`** ($(\prod_{r \mid m} r^{\operatorname{inDeg}_m(r)}) \mid d$) | 🔧 Couplage `IndexBounds` + `MultiComponentABC` (éliminer $\operatorname{inDeg}_m$) ; 🔬 `GoalBoundedInDegreeOverlap` *(D1)*, `GoalAlphaOneDrisNarrowBandImpossible` *(D2)* |
| [Reductions.lean](Strategy/Reductions.lean) | **Synthèse logique (0 `sorry`, 9 réductions)** | `no_odd_perfect_of_alpha_dichotomy`, `no_odd_perfect_of_dris_dichotomy`, `no_odd_perfect_of_omega_le_nine`, `no_odd_perfect_of_radical_contradiction` *(cf. `IMP-08`)*, `no_odd_perfect_below_10_pow_1500`, `no_odd_perfect_alpha_one_of_dris_and_narrow_band`, `no_odd_perfect_of_multicomponent_abc_overlap` *(cf. `IMP-08`)*, **`no_odd_perfect_of_effective_bound`**, **`no_odd_perfect_alpha_one_of_narrow_band_bound`** | — |

---

## 3. Corrections importantes issues de l'audit formel (`IMP-07` & `IMP-08`)

1. **`IMP-07` — Attribution sur `GoalGRHBoundedEvenExponentsImpossible 2`** :
   - L'impossibilité d'un mélange arbitraire d'exposants pairs dans $\{2, 4\}$ (`∀ q ∈ P.m.primeFactors, v_q(m) ≤ 2`) est un **problème ouvert** (ping-pong cyclotomique ouvert entre $\Phi_3$ et $\Phi_5$), et non le théorème de McDaniel (1970).
   - Les vrais théorèmes démontrables associés (**Kanold 1941** uniforme $e_q = 2$ et $e_q \equiv 7 \pmod{15}$, **McDaniel 1970** $e_q \equiv 1 \pmod 3 \implies 3^8 \mid n$, $e_q \equiv 4 \pmod 9 \implies 3^{26} \mid n$ et uniforme $e_q = 4$, **Brauer 1943** pour tout $q_0 \not\equiv 1 \pmod 3$) sont intégralement prouvés dans [Proofs/SteuerwaldExtended.lean](Strategy/Proofs/SteuerwaldExtended.lean).
2. **`IMP-08` — Sens réel du théorème de Luca–Pomerance (2010)** :
   - L'énoncé historique `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) **inverse** le vrai théorème de Luca–Pomerance (2010), qui est une **majoration** ($\operatorname{rad}(n) < 2 n^{17/26}$). Une minoration $8 n < \operatorname{rad}(n)^3$ est en réalité un problème ouvert majeur.
   - La vraie majoration de Luca–Pomerance (2010) **et** son renforcement par Klurman (2016 : $\operatorname{rad}(n)^{14} < n^9$) sont prouvés inconditionnellement dans [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean). Par conséquent, les réductions 4 et 6 de [Reductions.lean](Strategy/Reductions.lean) (qui consommaient `LucaPomeranceRadicalStmt`) ne sont plus la voie de synthèse principale : la priorité stratégique bascule sur la **dichotomie de Dris** (Réductions 2 & 5) et le **couplage multi-composantes *abc* / ERH** (Section 4).

---

## 4. Plan maître actualisé (Phases A → E) et nouveaux axes de recherche

```mermaid
flowchart TD
    ASSUMP["Assumptions [9/19 OK]\nEuler, Touchard, Sylvester (105 & omega>=5),\nAcquaah-Konyagin, Nielsen, Dickson,\nSilverman, Hornfeck-Wirsing prouves"]

    PA["Phase A [OK]\nSocle canonique + Axes 1-4 Niveau 1\n+ Reductions.lean (0 sorry)"]

    PB["Phase B [OK theorique]\nB1 Sylvester, B2 Acquaah-Konyagin,\nB3 Dickson+Nielsen, B5 Silverman,\nB6 Hornfeck-Wirsing prouves"]

    PC["Phase C [OK]\nC1-C2 Axe 5, C3 Ljunggren+Dris 2/3,\nKlurman/Luca-Pomerance (maj.),\nKanold/McDaniel/Brauer, Chen-Chen 2012"]

    PD0["D0 [Niveau 1 - Prochain]\nCouplage IndexBounds + MultiComponentABC\n(eliminer inDeg_m via prod | d)\n+ Grun 1952 & Sylvester 3 nmid N => omega >= 8"]

    PD1["D1 [Recherche - Axe 5.1 + ERH / abc fort]\nMulti-composantes abc (SharpHigherABC / n-termes)\n+ ERH / Chebotarev effectif sur G(N) & s != 1 (Verrou B)"]

    PD2["D2 [Recherche - Axe 5.2 / Dris]\nFinitude effective abc (OK) -> Impossibilite m < p\n(bande Dris s=1, alpha=1) + attaque p^alpha < m (Verrou C)"]

    PE["Phase E [Objectif]\nAssemblage via Reductions.lean\n-> PerfectNumber.no_odd_perfect"]

    ASSUMP --> PA
    ASSUMP --> PB
    PA --> PC
    PB --> PC
    PC --> PD0
    PD0 --> PD1
    PD0 --> PD2
    PD1 --> PE
    PD2 --> PE
```

### Nouveaux axes de travail et de recherche (prochaines étapes)

#### Volet D0 — Renforcements démontrables immédiats (**🔧 Niveau 1**)
1. **Couplage Axe 5.1 (`IndexBounds` + `MultiComponentABC`)** :
   - Combiner `prod_primeFactorInDegreeFromM_dvd_index` (`(∏_{r ∣ m} r ^ inDeg_m(r)) ∣ d`) et `primeFactorInDegreeFromM_euler_prime_bounds` (`1 ≤ inDeg_m(p) ≤ α`) pour prouver $(\prod_{r \mid n} r^{\operatorname{inDeg}_m(r)}) \mid \sigma(m^2) = p^\alpha d$ (et $\mid p d$ pour $\alpha = 1$).
   - Injecter cette divisibilité dans `global_multicomponent_abc_bound` pour **éliminer complètement $\operatorname{inDeg}_m(r)$** et obtenir des bornes *abc* multi-composantes explicites couplant $m$, $\operatorname{rad}(m)$, $d = P.\text{index}$ et $p^\alpha$.
2. **Classiques élémentaires de renforcement** :
   - **Théorème de Grün (1952)** : $3 P_{\min}(N) < 2\omega(N) + 6$ ;
   - **Sylvester étendu** : $3 \nmid N \implies \omega(N) \ge 8$ (voire $\ge 9$) ;
   - **Raffinements d'indice et borne inférieure** : extensions de [IndexBounds.lean](Strategy/Proofs/IndexBounds.lean) (exclusion de nouvelles formes simples de $d$, renforcement de `GoalNoOddPerfectBelow` au-delà de `538319925`, bornes sur $P.u, P.v$).

#### Volet D1 — Couplage multi-composantes avec variantes fortes d'*abc* et ERH (**🔬 Niveau 2 — Recherche**)
- **Conjecture *abc* renforcée (`SharpHigherABC` / *abc* $n$-termes / Baker explicite)** : évaluer l'ajout dans [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) de propositions/typeclasses (`abbrev ...Stmt` / `class Assume... : Prop`, jamais `axiom`) pour une version *abc* multi-termes ou à constante explicite (cf. [2026_OpenAI_Conjecture-abc-ERH-Lean4.md](../litterature/2026_OpenAI_Conjecture-abc-ERH-Lean4.md), Family 383), afin de contrôler simultanément les équations couplées $\sigma(q^{2e_q})$ et le facteur $s$ dans le **Verrou B ($\alpha \ge 5, s \neq 1$)**.
- **ERH / Chebotarev effectif** : évaluer l'ajout dans [ExternalConjectures.lean](../assumptions/Assumptions/ExternalConjectures.lean) d'une hypothèse de **théorème de Chebotarev effectif sous ERH** (pour les extensions cyclotomiques / kummériennes associées aux diviseurs de $\Phi_d(q)$), plutôt qu'une formulation naïve via `NumberField.dedekindZeta` (qui vaut `0` par défaut pour $\operatorname{Re}(s) \le 1$ dans Mathlib `v4.37.0`).

#### Volet D2 — Fermeture de la conjecture de Dris & régime $p^\alpha < m$ (**🔬 Niveau 2 — Recherche**)
- **De la finitude effective à l'impossibilité dans la bande étroite de Dris (`m < p`)** : [DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean) a déjà prouvé que $m < p \implies \alpha = 1 \land s = 1 \land P.\text{index} = q^{2e} \land P.p = \sigma(q^{2e}) \land \sigma(P.v^2) = q^{2e}$ et que cet ensemble est **effectivement fini sous *abc*** (`n < K(1/12)^36`). Prochain objectif : exploiter la structure $\sigma(r^{2e_r}) = q^{c_r}$ pour chaque $r \mid v$ (équations de Nagell–Ljunggren couplées + *abc* / formes linéaires en logarithmes / ERH) pour viser `GoalAlphaOneDrisNarrowBandImpossible` (fermeture complète de la conjecture de Dris !).
- **Attaque du Verrou C (`p ^ α < m`)** : combiner `15 * P.p ^ P.α < 2 * P.m ^ 2`, `4 * n < 5 * d ^ 3`, `7431 ≤ d` (`α = 1`), les bornes de Klurman ($\operatorname{rad}(n)^{14} < n^9$) et le couplage multi-composantes *abc* + ERH sur $G(N)$.

---

## 5. Tableau de suivi des prochaines tâches Lean 4 (Run autonome #2 : `R1` → `R6`, voir [PROOF_PLAN.md](../PROOF_PLAN.md))

| Priorité | Étape | Fichier Lean cible | Objectif | Statut |
| :---: | :--- | :--- | :--- | :---: |
| **1** | **R1 — Couplage Axe 5.1** | `strategy/Strategy/Proofs/IndexABC.lean` | Éliminer $\operatorname{inDeg}_m$ via `prod_primeFactorInDegreeFromM_dvd_index`, bornes *abc* / `BakerExplicitABC` en $(d, p^\alpha, \operatorname{rad}(m))$ | **🔧 Prêt (Cycle 9)** |
| **2** | **R2 — Classiques élémentaires** | `strategy/Strategy/Proofs/GrunAndMinFac.lean` | Grün (1952 : $3 P_{\min} < 2\omega + 6$), Sylvester $3 \nmid n \implies 8 \le \omega(n)$, rehaussement `GoalNoOddPerfectBelow` | **🔧 Prêt (Cycle 10)** |
| **3** | **R3 — Bande étroite Dris** | `strategy/Strategy/Proofs/DrisNarrowBandABC.lean` (ou `DrisNarrowBandTight.lean`) | Obstructions sur $\sigma(r^{2e_r}) = q^{c_r}$ + raffinements sous `BakerExplicitABC` / `NTermABC` | **🔬 Prêt (Cycle 11)** |
| **4** | **R4 — Verrou B (`α ≥ 5, s ≠ 1`)** | `strategy/Strategy/Proofs/AlphaGeFiveStructure.lean` | Structure cyclotomique de $s \mid m, d$ + finitude conditionnelle sous *abc* / `EffectiveLinnikERH` | **🔬 Prêt (Cycle 12)** |
| **5** | **R5 — Verrou C (`p^α < m`)** | `strategy/Strategy/Proofs/SmallEulerPowerBounds.lean` | Couplage `15 p^α < 2 m^2`, `7431 ≤ d`, Klurman, `IndexABC` + filtre anti-*spoof* | **🔬 Prêt (Cycle 13)** |
| **6** | **R6 — Synthèse & Assemblage** | `strategy/Strategy/Proofs/AssemblyStatus.lean` (+ `OddPerfect.lean` si fermé) | Relier toutes les `instance`s à [Reductions.lean](Strategy/Reductions.lean) (`no_odd_perfect_alpha_one_of_narrow_band_bound`) | **🏁 Prêt (Cycle 14)** |

---

## 6. Discipline anti-*spoof* et règles d'intégrité

Toute future proposition censée faire progresser un verrou de Niveau 2 doit passer les **filtres anti-*spoof*** formalisés dans le dépôt :
1. **Filtre du radical** ([Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean) & [Proofs/LucaPomeranceUpper.lean](Strategy/Proofs/LucaPomeranceUpper.lean)) : `descartesSpoof_true_radical_eq_and_not_perfect`, `spoof_radical_lt_formal_of_not_squarefree_base`, `descartesSpoof_formal_violates_klurman_and_luca_pomerance`.
2. **Filtre du générateur unique & $s = 1$** ([Proofs/MultiComponentABC.lean](Strategy/Proofs/MultiComponentABC.lean) & [Proofs/DrisNarrowBandABC.lean](Strategy/Proofs/DrisNarrowBandABC.lean)) : `descartesSpoof_violates_unique_generator`, `descartesSpoof_violates_narrow_band_s_eq_one`.

Chaque conversion en Lean 4 respecte impérativement les invariants de `AGENTS.md` : système `module` de Lean `v4.37.0`, zéro `sorry`, zéro `axiom` custom, zéro avertissement, compilation complète `lake build` et audit `#print axioms`.
