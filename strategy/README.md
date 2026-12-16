# Stratégie d'attaque pour `OddPerfect` (`./strategy/`)

Cette bibliothèque Lake (`Strategy`, configurée via `srcDir = "strategy"` dans [lakefile.toml](../lakefile.toml)) formalise un **plan d'attaque structuré en théorèmes intermédiaires** pour attaquer l'inexistence des nombres parfaits impairs (`∀ n : ℕ, Odd n → ¬ Nat.Perfect n`) à partir de `./assumptions/`.

- **Zéro `sorry`, zéro `axiom` global** : chaque théorème intermédiaire à démontrer ultérieurement est représenté comme une proposition transparente (`abbrev Goal...Stmt : Prop`) et une typeclass (`class Goal... : Prop`), exactement sur le modèle de `./assumptions/`.
- **Réductions logiques machine-vérifiées** : le module [Strategy/Reductions.lean](Strategy/Reductions.lean) **démontre intégralement en Lean 4** que l'assemblage des buts intermédiaires entraîne `OddPerfectTarget`.

---

## 1. Colonne vertébrale : paramétrisation canonique $(p, \alpha, s, u, v)$

À partir du théorème d'Euler déjà prouvé (`Assumptions.Proofs.euler_odd_perfect`, $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$), l'équation $\sigma(p^\alpha)\sigma(m^2) = 2 p^\alpha m^2$ force :

$$
d := \gcd(m^2, \sigma(m^2)) = \frac{\sigma(m^2)}{p^\alpha}, \qquad
m^2 = d \cdot \frac{\sigma(p^\alpha)}{2}.
$$

Comme $d \cdot \frac{\sigma(p^\alpha)}{2} = m^2$ est un carré parfait, $d$ et $\frac{\sigma(p^\alpha)}{2}$ partagent exactement la même partie sans facteur carré $s$ (`Squarefree s`) :

$$
d = s u^2, \qquad \frac{\sigma(p^\alpha)}{2} = s v^2, \qquad m = s u v, \qquad \sigma(m^2) = p^\alpha s u^2.
$$

On obtient ainsi le **triplet *abc* exact** ([Strategy/CanonicalForm.lean](Strategy/CanonicalForm.lean)) :

$$
1 + 2(p - 1) s v^2 = p^{\alpha + 1}.
$$

---

## 2. Les quatre axes et leurs théorèmes intermédiaires

| Module | Axe mathématique | Jalons **[Niveau 1 — Démontrables]** | Verrous **[Niveau 2 — Recherche ouverte]** | Dépendances `Assumptions` |
| :--- | :--- | :--- | :--- | :--- |
| [CanonicalForm.lean](Strategy/CanonicalForm.lean) | Paramétrisation $(p, \alpha, s, u, v)$ | **`GoalCanonicalDecomposition`**, **`GoalEulerABCEquation`**, **`GoalEulerPowerNeSquareRoot`** *(tous **prouvés** dans [Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean))* | — | `AssumeEulerOddPerfect` *(prouvé)* |
| [EulerExponentTrack.lean](Strategy/EulerExponentTrack.lean) | Exposant d'Euler ($\alpha = 1$ vs $\alpha \ge 5$) & *abc* effectif | **`GoalABCBoundOnEulerEquation`**, **`GoalABCLowerBoundOnSForAlphaGeFive`**, **`abc_lower_bound_on_s_pow_seven`**, **`squarefree_one_two_squares`**, **`squarefree_one_alpha_mod_16`** ($17 \le \alpha$), **`squarefree_one_effective_abc_bound`** ($p^{69} < 16384 K(1/6)^{12}$) *(**prouvés** dans [Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean))* ; `GoalNoOddPerfectAlphaGeFiveSquarefreeOne` *(réduit à Nagell–Ljunggren $\alpha \ge 17$)* | `GoalNoOddPerfectAlphaGeFive` *(Verrou B)*, `GoalNoOddPerfectAlphaOne` *(Verrou A — contient le spoof de Descartes)* | `AssumeEffectiveABC` |
| [DrisAndIndexTrack.lean](Strategy/DrisAndIndexTrack.lean) | Conjecture de Dris ($p^\alpha < m$) & indice $d = s u^2$ | **`GoalLargeEulerPowerForcesSmallU`**, **`GoalEulerPrimeCubeBound`**, **`dris_abundancy_inequality`** ($I(p^\alpha) < I(m)$), **`dris_two_thirds_equivalences`** ($3 p^\alpha < 2 m^2 \iff d \neq 1 \iff p^\alpha < m^2$), **`dris_two_thirds_of_alpha_eq_one`**, **`dris_two_thirds_of_no_sf_one`**, **`index_one_forces_square_sigma_component`** ($d = 1 \implies \exists q \mid m,\ 2 \le v_q(m),\ \sigma(q^{2 v_q(m)}) = p^{2t}$), **`alpha_one_euler_prime_sq_lt_three_m_sq`** ($p^2 < 3 m^2$) *(**prouvés** dans [Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean))* ; `GoalDrisTwoThirdsBound` *(réduit à `d ≠ 1` / Nagell–Ljunggren $\alpha \ge 17$)* | `GoalNoOddPerfectLargeEulerPower` *(Conjecture de Dris)*, `GoalNoOddPerfectSmallEulerPower` *(Verrou C)* | `AssumeAcquaahKonyaginUpperBound` |
| [CyclotomicAndGraphTrack.lean](Strategy/CyclotomicAndGraphTrack.lean) | Cyclotomie $\Phi_d(q)$, Bang–Zsigmondy, graphe $G(N)$ & GRH | **`GoalCyclotomicSigmaFactorization`**, **`GoalGraphClosure`**, **`GoalZsigmondyPrimitiveDivisor`**, **`cyclotomic_prime_dvd_intrinsic_or_mod_eq_one`**, **`cyclotomic_graph_edge_of_dvd_succ`**, **`primeFactorGraph_no_self_loop_and_no_sink`**, **`primeFactorGraph_has_directed_cycle`**, **`no_odd_perfect_squarefree_m`** *(Steuerwald 1937)* *(tous **prouvés** dans [Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean))* | `GoalGRHBoundedEvenExponentsImpossible E` *(**prouvé** inconditionnellement pour $E = 0, 1$ ; ouvert pour $E \ge 2$)* | `AssumeGeneralizedRiemannHypothesis`, `AssumeOchemRaoLowerBound`, `AssumeNielsenOmegaGeTen` |
| [RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean) | Radical $\operatorname{rad}(N)$, fenêtres globales & critère anti-*spoof* | **`GoalNoOddPerfectBelow 3185325`**, **`omega_and_radical_eq_of_params`**, **`radical_bounds_of_steuerwald`** ($3\operatorname{rad}(m) \le m$), **`abundancy_radical_totient_bound`** ($2\varphi(\operatorname{rad}(n)) < \operatorname{rad}(n)$), **`seven_le_omega_of_not_three_dvd`**, **`four_le_omega`**, **`radical_cube_le_eight_mul_iff`**, **`luca_pomerance_forces_large_m`**, **`nielsen_ochem_rao_seven_le_omega`** ($7 \le \omega(n)$), **`spoof_radical_lt_formal_of_not_squarefree_base`**, **`descartesSpoof_true_radical_eq_and_not_perfect`** *(tous **prouvés** dans [Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean))* | `GoalGlobalRadicalUpperBound` *(Verrou D — seuil exact caractérisé)*, `GoalGlobalOmegaUpperBound` | `AssumeLucaPomeranceRadical`, `AssumeNielsenOmegaGeTen`, `AssumeOchemRaoLowerBound` |
| [Reductions.lean](Strategy/Reductions.lean) | **Synthèse logique (0 `sorry`)** | **`no_odd_perfect_of_alpha_dichotomy`**, **`no_odd_perfect_of_dris_dichotomy`**, **`no_odd_perfect_of_omega_le_nine`**, **`no_odd_perfect_of_radical_contradiction`**, **`no_odd_perfect_below_10_pow_1500`** *(tous prouvés !)* | — | Toutes ci-dessus |

---

## 3. Critère anti-*spoof* et priorités pour les preuves suivantes

Le théorème `descartesSpoof_true_radical_lt_formal` (prouvé dans [Strategy/RadicalAndSpoofTrack.lean](Strategy/RadicalAndSpoofTrack.lean)) vérifie directement en Lean que pour le *spoof* de Descartes ($198\,585\,576\,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$), le **vrai radical** ($3 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 61 = 3\,480\,477$) est strictement inférieur au produit des bases formelles ($66\,129\,063$).

**Ordre conseillé pour attaquer les preuves (jalons Niveau 1 d'abord) :**
1. ~~`GoalCanonicalDecomposition`, `GoalEulerABCEquation`, `GoalEulerPowerNeSquareRoot` (`CanonicalForm.lean`)~~ — **prouvés** ([Proofs/CanonicalForm.lean](Strategy/Proofs/CanonicalForm.lean)).
2. ~~`GoalABCBoundOnEulerEquation` et `GoalABCLowerBoundOnSForAlphaGeFive` (`EulerExponentTrack.lean`)~~ — **prouvés** ([Proofs/EulerExponent.lean](Strategy/Proofs/EulerExponent.lean)).
3. ~~`GoalLargeEulerPowerForcesSmallU`, `GoalEulerPrimeCubeBound` et réductions de `GoalDrisTwoThirdsBound` (`DrisAndIndexTrack.lean`)~~ — **prouvés** ([Proofs/DrisAndIndex.lean](Strategy/Proofs/DrisAndIndex.lean)) ; reste la fermeture de `d ≠ 1` pour $\alpha \ge 17$ (Nagell–Ljunggren).
4. ~~`GoalGraphClosure`, `GoalCyclotomicSigmaFactorization` et `GoalZsigmondyPrimitiveDivisor` (`CyclotomicAndGraphTrack.lean`)~~ — **tous prouvés** ([Proofs/CyclotomicAndGraph.lean](Strategy/Proofs/CyclotomicAndGraph.lean)), avec le théorème de Steuerwald ($E = 0, 1$).
5. ~~Axe 4 (`RadicalAndSpoofTrack.lean`)~~ — **prouvé** ([Proofs/RadicalAndSpoof.lean](Strategy/Proofs/RadicalAndSpoof.lean)) : tous les jalons de Niveau 1 des 4 axes sont désormais démontrés ou exactement réduits aux verrous de recherche de Niveau 2 (Nagell–Ljunggren $\alpha \ge 17$, Conjecture de Dris, Verrous A/B/C/D et GRH $E \ge 2$).
