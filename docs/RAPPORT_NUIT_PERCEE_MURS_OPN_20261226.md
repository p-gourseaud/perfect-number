# Rapport Matinal — Campagne Nocturne « Percer les Murs de `OddPerfect` » (25–26 décembre 2026)

> **Branche** : `feat/categorical-bridges-opn` (base `32698af`, sur `505bec4`)  
> **Environnement certifié** : Lean `v4.37.0` + Mathlib `v4.37.0` (100 % pur Mathlib à la racine, zéro dépendance externe `TauCeti`)  
> **Verdict d’audit indépendant zéro-confiance (`proof-auditor`)** : **`PASS`** — `./scripts/verify_all.sh` exit **`0`** (`18m16s`)

---

## 1. Bilan Quantitatif Certifié par le Noyau Lean 4

| Métrique | Départ (`32698af` / `505bec4`) | Clôture (26 déc. 2026) | Delta de la nuit |
| :--- | ---: | ---: | ---: |
| Jobs `lake build` complets | `8 635` | **`8 865`** | `+230` |
| Modules stricts (`-DwarningAsError=true`) | `165` (`164` à `505bec4`) | **`196`** | **`+31` nouveaux modules** |
| Fichiers `.lean` cœur audités | `258` | **`289`** | **`+31`** |
| Nouvelles lignes de Lean 4 certifiées | — | **`66 616` lignes** | max `4 711` (`< 9 500`) |
| Déclarations vérifiées par `#print axioms` | `937` (`922` à `505bec4`) | **`1 240 / 1 240`** | **`+303` théorèmes publics** |
| Axiomes non standards / primitives interdites | `0` | **`0`** | `100 % ⊆ [propext, Classical.choice, Quot.sound]` |
| `sorry` dans tout le dépôt | `2` (conjectures ouvertes) | **`2`** (`OddPerfect.lean`, `EvenPerfect.lean`) | `0` ajouté |
| Nouvelles `instance` globales (`IMP-06`) | `0` | **`0`** | `inferInstance` multi-modules OK |
| Fichiers protégés modifiés | `0` | **`0`** | Intacts (`OddPerfect`, `EvenPerfect`, `lakefile.toml`, `lean-toolchain`, `ExternalConjectures.lean`) |

*Correction d’infrastructure pérenne intégrée* : [scripts/verify_all.sh](file:///home/pg/projects/perfect-number/scripts/verify_all.sh) a été corrigé pour écrire `$AXIOM_OUT` dans un fichier temporaire (`mktemp` + `trap`) au lieu de le passer en argument CLI (`python3 - "$AXIOM_OUT"`), éliminant définitivement le dépassement `E2BIG` (128 KiB `MAX_ARG_STRLEN`) atteint au-delà de ~1 100 déclarations `#print axioms`.

*Expositions chirurgicales sur 2 modules existants (zéro affaiblissement de signature)* :
- [BipartiteMonsterOmegaAndMertensKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/BipartiteMonsterOmegaAndMertensKill.lean) : retrait de `private` sur 6 lemmes auxiliaires de Mertens/abondance (`abs_re_M_periodic_le_bm`, `scale_harmonic_sum_bm`, `pow_dlog_mul_norm_bm`, `mertens_prog_upper_bm`, `opn_abundancy_sub_bm`, `scale_spread_contradiction_bm`).
- [LockCOmegaThreeZeroPolyHirzebruch.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeZeroPolyHirzebruch.lean) : retrait de `private` sur `lock_c_omega3_e0_two_collapse_lc3h`.

---

## 2. Les Percées Historiques de la Nuit (par Cible + Synergies Inter-Murs)

Chaque affirmation ci-dessous porte son étiquette épistémique stricte : `[PROVED IN LEAN]` (100 % inconditionnel, zéro conjecture), `[CONDITIONAL — PROVED IN LEAN]` (sous conjectures strictement standards de [ExternalConjectures.lean](file:///home/pg/projects/perfect-number/assumptions/Assumptions/ExternalConjectures.lean), 0 hypothèse *ad hoc* OPN), `[NUMERICALLY VERIFIED]`, `[REFUTED + COUNTEREXAMPLE]`, ou `[OPEN BARRIER]`.

### Synergie Maîtresse Inter-Murs — [OvernightWallsBreakthroughSynthesis.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean)

1. **`[CONDITIONAL — PROVED IN LEAN]` Nouveau Corridor Bilatéral Global du Plus Grand Premier `P₁(n)` à 0-`Poly`** (`overnight_global_zero_poly_prime_corridor_three_tenths_and_subpoly_two_thirds`) : sous `EffectiveABCConjectureStmt K` + `TruncatedVojtaSigmaSurfaceStmt` **seuls** (0 `Poly`, 0 `JRB`, 0 `M4`, 0 GRH), **amélioration simultanée des DEUX bornes** du corridor de `WallOneConditionalSynthesis` (`c₁ (log n)^{2/3 - δ} ≤ P₁(n) ≤ C₂ n^{4/13 + δ}`) :
   $$(\log n)^{2/3} \exp\!\left(-C_2 \frac{\log\log n}{\log\log\log n}\right) \;\le\; P_1(n) \;\le\; C_\delta \, n^{\mathbf{3/10} + \delta} \qquad (\forall \delta > 0, \text{ tout OPN } n)$$
   *(borne inférieure sans perte `+δ` via Baker–Wigert ; borne supérieure abaissée de `4/13 ≈ 0,3077` à `3/10 = 0,3000` par assemblage en 6 branches exploitant notre nouveau théorème `2/7 + δ` pour 100 % de `e₀ = 1` et `abc_euler_gen_master_ineq` à `ε = min(1/6, δ)` pour `e₀ ≥ 3`).*
2. **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Synergie Super-Norton 0-GRH × Fermeture Totale Lock C `ω(d) ≤ 3` Tous `α`** (`overnight_zero_grh_super_norton_and_all_alpha_lock_c_flat_upgrade`) : réunit la décharge **100 % inconditionnelle (zéro GRH)** de `SuperNortonConcentrationStmt` + croissance exponentielle étirée avec la **fermeture 100,00 % à 0-`Poly`, 0-`JRB` de tout `ω(P.index) ≤ 3` pour tous les `P.α ≥ 1`**, rehaussant simultanément les **3 verrous plats Lock C** à `4 ≤ ω(P.index)`.
3. **Parties AA, BB, CC** : synthèses maîtresses inconditionnelle (`overnight_walls_breakthrough_unconditional_master`), conditionnelle unifiée (`overnight_walls_breakthrough_conditional_master`), et anti-*spoof* pure-`ℕ`/`ℤ` (`overnight_walls_breakthrough_antispoof_master`).

---

### Cible A (Mur 1) — Graphes Iso-Scalaires `≥ 3`-Couleurs (`(6, 10, 12)`), Cascades à Fuites & Cœurs Monochromatiques

- **`[PROVED IN LEAN]` Conservation `Ω` & Mertens sans intégrales mod 5 (`1/4`) / mod 13 (`1/12`)** ([MultiColorOmegaAndMertensMod5Mod13.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/MultiColorOmegaAndMertensMod5Mod13.lean)) :
  - Toute bande étroite `2 P₁^{2E} ≤ p₁^{2E+1}` force `2E < P.α` (tuant inconditionnellement tout OPN iso-scalaire à `α = 1`, `∀ E, k`, avec `P₀ = 0`).
  - Dispersion directe d’échelle sur `(6, 10, 12)` (`P₁ > p₁^7`) et `(4, 6, 10, 12)` (`P₁ > p₁^3`), 0 intégrale, 0 PNT.
- **`[PROVED IN LEAN]` Destruction inconditionnelle de `(6, 10, 12)` (et de tout OPN `k`-couleurs à exposants bornés) sur TOUTE bande polynomiale et quasi-polynomiale `P₁(n) ≤ exp(C (log p₁)^A)`** ([TwoZoneSelbergStretchedExpSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean), `unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite`) : `exp(p₁^{c₀}) < P₁(n), ω(n)` avec `P.α` non borné, **0 GRH, 0 `abc`, 0 `JRB`** !
- **`[CONDITIONAL — PROVED IN LEAN]` Cœurs monochromatiques `v_ℓ → ∞` tués sous `EffectiveABC` seul** ([MonochromaticCoreABCKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/MonochromaticCoreABCKill.lean)) : `|V_mono| ≤ W C P₁^{1/2+δ}`, finitude par abondance haute (Dickson) et borne de bande racine-quatrième `< log 2`.
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Peeling affiné, cascades à fuites `k`-couleurs à 0-`Poly` & rigidité `(6, 10, 12)` sous-échelle sous `ABC` seul** ([LeakingCascadeAndTopShellKColorKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LeakingCascadeAndTopShellKColorKill.lean), [ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean)) :
  - Peeling multi-couleurs affiné (`4e_A² → 2e_A(2e_A - 1)`, base `< 2^{2e_A}`), kill des cascades sur `(6, 10)` jusqu’à `|A_leak| ≤ B_min^{0.42}`, puis généralisation **0-`Poly`** à tout `E_A` `k`-couleurs (`opn_multicolor_leaking_cascade_kill_and_abundancy_zero_poly`) et cap de coquille haute à **0-`Poly`** (`opn_global_top_shell_high_exp_cap_zero_poly`).
  - **Sous `ABC` seul (0 `JRB`, 0 `Poly`, `P.α` arbitraire)** : rigidité stricte sous-échelle `q^a ≤ r^b` (`b < a`) donnant exactement sur `(6, 10, 12)` : `e_r = 6 → r % 77 = 1`, `e_r = 5 → r % 13 = 1`, `e_r = 3 → r % 11 = 1 ∨ r % 13 = 1` sans terme `+1` (`opn_subscale_kcolor_and_tripartite_6_10_12_rigidity_of_abc`).

---

### Cible B (Mur 2 & Lock C) — Fermeture 100,00 % de `ω(d) ≤ 3` (TOUS `P.α ≥ 1`), Balayage Nucléaire `ω(d) = 4` à 0-`Poly`, & `Poly = 0` Boîte Blanche

- **`[CONDITIONAL — PROVED IN LEAN]` PERCÉE HISTORIQUE : Fermeture 100,00 % à 0-`Poly`, 0-`JRB` de tout `ω(P.index) ≤ 3` pour TOUS les `P.α ≥ 1` (`P.α = 1` ET `5 ≤ P.α`) !**
  - **Secteur `P.α = 1`** ([LockCOmegaThreeTotalZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeTotalZeroPolyClosure.lean)) : anéantissement de la dernière micro-poche `e₀ = 2` via l’identité `q₁^{2c}(r²+r+1) = (r q₁^c + 1)(r q₁^c + q₁^c - 1) + (q₁^{2c} - q₁^c + 1)` + Goormaghtigh-*abc* + Nielsen (`EffectiveABC + hTV`, zéro exception !).
  - **Secteur `9 ≤ P.α`** ([LockCAlphaGeFiveOmegaThreeEngine.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeEngine.lean)) : **100,00 % fermé sous `EffectiveABC` SEUL** (0 `Poly`, 0 `JRB`, 0 `hTV`), accompagné de 3 nouveaux piliers pure-`ℕ` inconditionnels dont **`∃ q ∈ P.index.primeFactors, q < ((P.α+1)/2) (P.p+1)`** (`opn_alpha_ge_five_exists_small_index_prime`, valable pour *tout* OPN à `5 ≤ P.α` et *tout* `ω(d)` !) et d’un théorème bonus général en `k`.
  - **Secteur `P.α = 5` & Synthèse Tous `P.α ≥ 1`** ([LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean)) : 99,9 % fermé sous `EffectiveABC` seul (pilier U3 `w₁ = w₂`, Vieta jumping, `¬ IsSquare (q²+q+1)`) et poche ultime `(2, 2, 2)` fermée par `hTV` (`s₀ ∈ {1, 3}`) vs U2d (`s₀ ∉ {1, 3}`). **Conséquence globale (`lock_c_all_alpha_omega_le_three_total_zero_poly_of_hirzebruch_vojta`) : les 3 verrous plats Lock C (`ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) sont simultanément rehaussés de `3 ≤ ω(d)` à `4 ≤ ω(d)` au-dessus d’une borne uniforme `B` !**
- **`[CONDITIONAL — PROVED IN LEAN]` + `[PROVED IN LEAN]` Brèche & Balayage Nucléaire de `ω(d) = 4` à 0-`Poly`, 0-`JRB` (5 modules !)** :
  - [LockCOmegaFourZeroPolyHirzebruch.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourZeroPolyHirzebruch.lean), [LockCOmegaFourG1AndE0FourZeroPoly.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourG1AndE0FourZeroPoly.lean), [LockCOmegaFourQminAndQ3ZeroPoly.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourQminAndQ3ZeroPoly.lean), [LockCOmegaFourNuclearZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourNuclearZeroPolyClosure.lean), [LockCOmegaFourFinalPocketsZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourFinalPocketsZeroPolyClosure.lean) :
  - **Théorème Nucléaire Général en `k` (`EffectiveABC` seul)** : pour tout `k ≥ 2`, tout OPN à `ω(d) ≤ k` au-dessus de `B(K, k, E)` possède au moins **2 exposants simultanément `> E`** dans `P.index` (`lock_c_general_k_two_unbounded_exps_forced_of_abc`).
  - Upgrades paramétriques tout-`k` (`k ≥ 4`) : `3k+3 → 3k → 3k-6` (tout `g`, `ABC + hTV`) et `3k → k+2 → k` (`g = 1`, `ABC` seul).
  - Loi inconditionnelle pure-`ℕ` `¬ (q₄ ∣ Φ₃(q₃) ∧ q₃² ∣ Φ₃(q₄))` (`phi3_reciprocal_no_sq_dvd_pure_nat`).
  - Balayage `ω(d) = 4` sur les 4 positions de `q₀` (`g = 1` : 100 % de `e₄ ≥ 2` et `e₃ ≥ 2` sous `ABC` seul ; rayon `(0,0,1/2,1/2)` fermé pour `q₁ = 3`, `q₁ % 3 = 2`, `q₁ ∤ σ(q₃²)σ(q₄²)`, `q₂ ∤ σ(q₃²)σ(q₄²)`, et pour tout `q₃ q₄ ∣ σ(q_other^{2e_other})` à `A ≥ 0` arbitraire ; Poche (I) `q₀ = q₄, e₄ = 1` fermée pour tout `q₁ q₂ q₃ ≤ M₃` à `g = 1` sous `ABC` seul et pour deux touches `e_a, e_b ≥ 14` sous `FourTermABC` ; Poche (II-c) `q₀ = q₃` anatomie inconditionnelle `g = 1` + fermeture deux touches sous `FourTermABC`).
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` `Poly = 0` Boîte Blanche & Quadrinômes toute dimension** ([PolyQuadrinomialAndWhiteBoxOPNKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/PolyQuadrinomialAndWhiteBoxOPNKill.lean)) : élimination des quadrinômes en toute dimension `k` (`FourTermABC` & `MinimalFourTermException`), et kills **100 % inconditionnels** de `zhangPoly H` (sur `ω(d) = 3`), `threeAPPolyThreeVar` (3 positions + point milieu à exposants non bornés), `gapPolyTwoVar` (à exposants fixés) et quadrinômes diagonaux `c₃ ≠ 0`.

---

### Cible C (Lock B) — Staircases, `JointRadicalBoundAt 2/3` 0-`Poly`, Mod-8/Mod-16 `[5, 173]`, & `UniformMordell × GRH-Littlewood`

- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Record-Telescoping & Kill des *Staircases* et Cycles Dominants** ([LockBRecordTelescopingAndStaircaseKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBRecordTelescopingAndStaircaseKill.lean)) :
  - Inconditionnel : `(p² - 1) Q < p^{α+1}` et élimination totale des graphes plats `v_q = 1, V = α` (`∀ α ≥ 5`).
  - Sous `EffectiveABC` seul (0-`Poly`) : Record-Telescoping (`t_A² + 2 t_A ≤ 4 V_A`) tuant tout graphe sans marche de longueur `L` (`∀ L ≥ 2`).
  - Sous `JRB` de rang fixe `k = 2, 3` : finitude pour tout cycle dominant (`∀ ℓ ≥ 2`), pour toute valuation bornée `v_max ≤ M₀`, et pour tout degré entrant borné `indeg ≤ D₀` (tuant le *Doubling Staircase* `v_i = 2^i`), spécialisée à `ResLockBNot3` et `ResLockBAlphaGe17`.
- **`[CONDITIONAL — PROVED IN LEAN]` Lock B 100 % 0-`Poly` par Schwartz–Zippel à Dimension Fixe Certifiée (`JointRadicalBoundAt 2` & `3`)** ([LockBZeroPolySchwartzZippelJRB.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBZeroPolySchwartzZippelJRB.lean), [LockBZeroPolyInterWallSynergy.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBZeroPolyInterWallSynergy.lean)) :
  - `JointRadicalBoundAt k` (`rfl`-transparent à `JointRadicalBoundStmt k`) certifie par le vérificateur de types que :
    - Sous `EffectiveABC + JointRadicalBoundAt 2` **seul** (0 `Poly`, `v_q` non borné) : effondrement des bonnes arêtes (`V(U_good) < 2 D₀ ε α`) et des bons 2-cycles (`V(S_cyc2_good) < ε α`).
    - Sous `EffectiveABC + JointRadicalBoundAt 3` **seul** (0 `Poly`, **0 `B ≤ n`**, **0 `P_exc < p`**) : kill direct **`→ False`** des graphes de haut degré entrant minimal à valuation bornée sur Lock B général, `ResLockBNot3` et `ResLockBAlphaGe17` !
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Obstructions Universelles Mod-8 & Mod-16 sur `s_B` : Fermeture de `40/43` Valeurs de `[5, 173]` (`93 %`)** ([TargetDSliceIISharpenedAndAlphaMod8Closure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDSliceIISharpenedAndAlphaMod8Closure.lean), [AlphaMod16AndCompositeClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AlphaMod16AndCompositeClosure.lean)) :
  - Loi universelle Mod-16 (`p % 16 = 9 → s_B % 8 = 5`, `p % 16 = 1 → s_B = 1 ∨ 17 ≤ s_B`).
  - Fermeture **100 % inconditionnelle** de `[5, 173] \ {33, 81, 145}` (`40/43` valeurs, dont tous les multiples composés de `17` jusqu’à `173`).
  - Anatomie forcée exacte à `α ∈ {33, 81, 145}` (`137 ≤ P.s` inconditionnel à `α = 33`, et `s_B = 1 ⇒ P.p + 1 = 7650 t² / 89298 t² / 30225650 t²`).
  - Borne universelle `EffectiveABC` `P.p^{5k - 14} < 2187 K(1/6)^{12} s_B^7` tuant `s_B = 1` pour tout `α ≥ 5` hors d’une boîte finie explicite (`P.p^{71} < 2187 K(1/6)^{12}` à `α = 33`).
- **`[CONDITIONAL — PROVED IN LEAN]` `UniformMordellHyperellipticTwist` + Première Exploitation de `ExplicitGRHLittlewoodClassNumberStmt`** ([UniformMordellAndGRHLittlewoodOPNClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/UniformMordellAndGRHLittlewoodOPNClosure.lean)) : finitude Lock B à `α` non borné pour `P.s` et `(α+1)/2` lisses (0 `abc`, 0 `JRB`, 0 `Poly`), réduction en puissance 6 (`D^3 → √D log log D`) via `ExplicitGRHLittlewoodClassNumberStmt`, et finitude couplée `GRH-Littlewood × UniformMordell`.

---

### Cible D (Mur Radical `1/2` & Exact Tier C) — `r² ∣ (P.p+1)/2`, `2/7 + δ` pour 100 % de `e₀ = 1`, & Fermetures Tier C

- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Annihilation pure-`ℕ` `r² ∣ (P.p+1)/2 ⇒ r ≤ 71`, Borne Radicale Autonome `39/62`, `8/31` Inconditionnel & `2/7 + δ` Global pour 100 % de `e₀ = 1`** ([TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean)) :
  - `alpha_one_e1_prime_sq_dvd_half_succ_le_71` : inconditionnel pure-`ℕ`, `r ≤ 71 ∧ q₀ ≤ 5113 ∧ P.p ≤ 26147883`.
  - Borne radicale globale autonome `(radical n)^62 < C · n^39` (`39/62 ≈ 0,6290`, sans `10^17 ≤ n` ni pile Taylor–Klurman ; à situer rigoureusement par rapport à `37/62` de `RadicalRegimeWorldRecordSub43.lean`) + borne inconditionnelle **`8/31 ≈ 0,2581`** sur `P₁(n)` pour tout OPN `e₀ = 1` à ensemble de touches sans carré.
  - **Sous `EffectiveABC` seul (0 `Poly`, 0 `M4`, 0 `hTV`)** : **`P₁(n) ≤ C_δ n^{2/7 + δ}` (`≈ 0,2857 + δ`) pour 100 % de TOUS les OPN à `e₀ = 1`** (`q₀ % 3 = 1` ET `q₀ % 3 = 2`), pièce maîtresse du nouveau corridor global `3/10 + δ` !
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Atlas Radical & Pell-7** ([TargetDRadicalAtlasAndPell7.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDRadicalAtlasAndPell7.lean)) :
  - `H1 f ≥ 1` **inconditionnel** `(rad n)^{12 e₀ - 4} < 2 n^{6 e₀ - 1}` (`11/20 = 0,55` dès `e₀ = 2`, battant le `5/9` de Vojta !).
  - Pell-7 sous `EffectiveABC` seul : **`rad(n) ≤ C n^{4/7 + δ}`** et `P.p ≤ C n^{2/7 + δ}` pour **100 % de `q₀ % 3 = 2` (tout `e₀ ≥ 1`)** ; `|S| = 1 ⇒ 1/2 + δ` ; `e₀ = 2, f = 0` à `29/50` / `14/25 + δ`.
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Fermetures Exact Tier C (Tranches (i), (ii), (iii))** ([TargetDSliceClosureBreakthrough.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDSliceClosureBreakthrough.lean), [SliceIIICase1bThreeDvdGapCutoff.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/SliceIIICase1bThreeDvdGapCutoff.lean), [TargetDSliceIISharpenedAndAlphaMod8Closure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDSliceIISharpenedAndAlphaMod8Closure.lean)) :
  - **`3 ∤ n` Tranche (ii)** : 100 % fermé pour tout `e₀ ≥ 5` (tout `a`, `ABC` seul + `→ False` sous Ochem–Rao dès `K(1/48) ≤ 10⁴`), `e₀ ∈ {2, 3}, a = 1` (`M4`), `e₀ = 3, a = 0, S₂₁^{(=2)} = ∅`, et `e₀ = 2, a = 0, S₂₁ = ∅, K' ≤ q₀^{1-δ}`.
  - **Tranche (iii) Cas 1b** : 100 % fermé sous `EffectiveABC` seul (0-`Poly`) pour `3 ∤ n`, `r % 3 = 2`, `r ∣ P.v`, `q₀³ ∣ Φ₅(r)`, ET pour **tout `|S₁₁| ≤ M` ou `e₃ ≤ E₃` borné (y compris `3 ∣ n`)** par gap-cutoff.
  - **Tranche (i)** : inconditionnel `r₀ ≥ 541` (`r₀ ≠ 71, 103` par certificats Pratt/Lucas) et kill à `k = 1` de `r₀ % 4 = 3`.

---

### Cible E (Mur Asymptotique `$m$-Smooth`) — Super-Norton 100 % Inconditionnel (0 GRH !), Modèle M1 au-delà de `D = 2`, & Modèles M2/M3 au-delà de `2/3`

- **`[PROVED IN LEAN]` PERCÉE HISTORIQUE ZERO-GRH : Décharge 100 % Inconditionnelle de `SuperNortonConcentrationStmt` (`∀ K ≥ 1`) & Crible de Selberg à Deux Zones Exponentiel Étiré !**
  - [UnconditionalSelbergSieveSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/UnconditionalSelbergSieveSuperNorton.lean), [AllOddPrimeSelbergAndUnconditionalSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AllOddPrimeSelbergAndUnconditionalSuperNorton.lean), [TwoZoneSelbergStretchedExpSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean) :
  - Mertens bilatéral inconditionnel mod `r` pour **tout premier impair `r ≥ 3`** (via `LFunction_apply_one_ne_zero` en import privé, 0 GRH !), crible de Selberg pur-`Finset` uniforme `κ(r) = 2`, et **décharge 100 % inconditionnelle de `SuperNortonConcentrationStmt` (`∀ K ≥ 1`, zéro GRH !)** + comptage échelle Norton `10⁻⁶ p₁² / log p₁` + mise à niveau 0-GRH de `SuperNortonPastenCoupling`.
  - **Crible à Deux Zones** (`#{q ≤ X : r ∣ v_q + 1} ≤ C_r X / (log X · log p₁)`) ⇒ **croissance exponentielle étirée inconditionnelle `exp(p₁^{c₀}) < P₁(n), ω(n)` et `p₁^{c₀} < log log n`** (et finitude quasi-polynomiale `P₁(n) ≤ exp(C (log p₁)^A)`) pour **TOUS** les OPN à exposants de `m` bornés ET (dans [ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean)) pour **TOUS** les OPN de rugosité bornée (`P⁻(v_q+1) ≤ B` hors `≤ C₀ p₁^β, β < 2`, avec `v_q` et `P.α` **non bornés** !), plus le mur général-`E` Régime II `c_E p₁^{2E} (log p₁)² ≤ P.p`.
- **`[CONDITIONAL — PROVED IN LEAN]` Brèche sur le Modèle M1 AU-DELÀ de `D = 2` (`2 ≤ D < 4` & `D < 8/3`)** ([JointRadicalCriticalTwoThirdsWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/JointRadicalCriticalTwoThirdsWall.lean), [ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean)) :
  - À `D = 2` exact (0 GRH, 0 `Poly`, `JRB` via Schwartz–Zippel injectif) : écrasement des exposants `p₁`-rugueux et `(c₀ p₁)`-rugueux (`|H| ≤ C' p₁ / log p₁`).
  - **Au-delà de `D = 2` sous `EffectiveABC` seul (0 GRH, 0 `JRB`)** : primalité forcée et cap exact `L ≤ B₁ p₁^{D/2}` (sans `+δ` !) pour tout `2 ≤ D < 4`, forçage dual sur la multiplicité maximale (`α < 2 - D/2` jusqu’à **`D < 4`**) et le nombre d’exposants `p₁`-rugueux distincts (`γ < 4 - 3D/2` jusqu’à **`D < 8/3`**).
- **`[PROVED IN LEAN]` + `[CONDITIONAL — PROVED IN LEAN]` Brèche au-delà de `2/3` sur Modèles M2 & M3 (`p₁ ∈ {3, 5, 7}` inclus !)** ([ModLConservationAndSublinearH2Wall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ModLConservationAndSublinearH2Wall.lean), [BakerWigertAndReducedTauCriticalWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/BakerWigertAndReducedTauCriticalWall.lean), [ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean)) :
  - **Première exploitation de `BakerExplicitABCStmt`** + Wigert (`L ≥ 21`) ⇒ mur sous-polynomial `3/2` pour **tous** les OPN `(log n)^{2/3} exp(-C₂ log log n / log log log n) ≤ P₁(n)` (0 borne sur `τ`, 0 `+δ`), prouvé à la fois sous `EffectiveABC` et sous `JointRadicalBoundStmt` **seul** !
  - `reducedTau` tue le seuil critique `θ = 2/3` (Modèle M2) même à `τ(v_q+1)` **non borné** (`p^a` & `2 p^a`), et force une **concentration triple-extrémale** sur Modèle M3 (`(1 - ε) log n` de masse et `≥ Y / exp(C₂ log Y / log log Y)` premiers simultanément dans `q > Y^{1-η} ∧ v_q > Y^{1/2-η} ∧ reducedTau(v_q+1) > T₀` avec `ω(v_q+1) ≥ 2`).
  - Lois pure-`ℕ` inconditionnelles de conservation des puissances `ℓ^{m_q}` non bornées (`∀ ℓ ≥ 3` premier impair) ⇒ **percée uniforme en `ℓ` (`∃ ℓ` à l’intérieur des ensembles de finitude !)** strictement au-delà de `2/3` sur **tout Modèle M3** (jusqu’à `θ < 1` même si `ℓ ∣ n`, et jusqu’à **`θ < 2`** si `ℓ ∤ n`) sous `EffectiveABC` **seul** !

---

## 3. Inventaire Complet des 31 Nouveaux Modules Certifiés (`66 616` lignes, `303` théorèmes publics)

| # | Cible | Module (`strategy/Strategy/Proofs/...`) | Lignes | Thms pub. | Statut `#print axioms` |
| :-: | :---: | :--- | ---: | ---: | :---: |
| 1 | A | [MultiColorOmegaAndMertensMod5Mod13.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/MultiColorOmegaAndMertensMod5Mod13.lean) | 1 209 | 9 | `9/9` purs |
| 2 | A | [MonochromaticCoreABCKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/MonochromaticCoreABCKill.lean) | 966 | 8 | `8/8` purs |
| 3 | A | [LeakingCascadeAndTopShellKColorKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LeakingCascadeAndTopShellKColorKill.lean) | 1 284 | 10 | `10/10` purs |
| 4 | A/E | [ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ZeroPolyKColorCascadeAndBeyondQuadModelM1.lean) | 2 487 | 11 | `11/11` purs |
| 5 | B | [LockCOmegaThreeTotalZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeTotalZeroPolyClosure.lean) | 1 192 | 8 | `8/8` purs |
| 6 | B | [LockCOmegaFourZeroPolyHirzebruch.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourZeroPolyHirzebruch.lean) | 1 770 | 8 | `8/8` purs |
| 7 | B | [LockCOmegaFourG1AndE0FourZeroPoly.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourG1AndE0FourZeroPoly.lean) | 1 744 | 10 | `10/10` purs |
| 8 | B | [LockCOmegaFourQminAndQ3ZeroPoly.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourQminAndQ3ZeroPoly.lean) | 3 037 | 6 | `6/6` purs |
| 9 | B | [LockCOmegaFourNuclearZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourNuclearZeroPolyClosure.lean) | 1 813 | 12 | `12/12` purs |
| 10 | B | [LockCOmegaFourFinalPocketsZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaFourFinalPocketsZeroPolyClosure.lean) | 3 043 | 5 | `5/5` purs |
| 11 | B | [LockCAlphaGeFiveOmegaThreeEngine.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeEngine.lean) | 2 390 | 26 | `26/26` purs |
| 12 | B | [LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCAlphaGeFiveOmegaThreeZeroPolyClosure.lean) | 4 031 | 8 | `8/8` purs |
| 13 | B | [PolyQuadrinomialAndWhiteBoxOPNKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/PolyQuadrinomialAndWhiteBoxOPNKill.lean) | 2 189 | 13 | `13/13` purs |
| 14 | C | [LockBRecordTelescopingAndStaircaseKill.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBRecordTelescopingAndStaircaseKill.lean) | 4 711 | 17 | `17/17` purs |
| 15 | C | [LockBZeroPolySchwartzZippelJRB.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBZeroPolySchwartzZippelJRB.lean) | 1 221 | 7 | `7/7` purs |
| 16 | C | [LockBZeroPolyInterWallSynergy.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBZeroPolyInterWallSynergy.lean) | 1 856 | 5 | `5/5` purs |
| 17 | C | [AlphaMod16AndCompositeClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AlphaMod16AndCompositeClosure.lean) | 1 249 | 9 | `9/9` purs |
| 18 | C/D/E | [UniformMordellAndGRHLittlewoodOPNClosure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/UniformMordellAndGRHLittlewoodOPNClosure.lean) | 1 124 | 8 | `8/8` purs |
| 19 | D | [TargetDSliceClosureBreakthrough.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDSliceClosureBreakthrough.lean) | 3 705 | 11 | `11/11` purs |
| 20 | D | [TargetDRadicalAtlasAndPell7.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDRadicalAtlasAndPell7.lean) | 2 632 | 7 | `7/7` purs |
| 21 | D | [SliceIIICase1bThreeDvdGapCutoff.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/SliceIIICase1bThreeDvdGapCutoff.lean) | 1 214 | 5 | `5/5` purs |
| 22 | D/C | [TargetDSliceIISharpenedAndAlphaMod8Closure.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDSliceIISharpenedAndAlphaMod8Closure.lean) | 1 826 | 9 | `9/9` purs |
| 23 | D | [TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TargetDGlobalUnconditionalRadical39_62AndE1TwoSevenths.lean) | 3 043 | 5 | `5/5` purs |
| 24 | E | [ModLConservationAndSublinearH2Wall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ModLConservationAndSublinearH2Wall.lean) | 977 | 9 | `9/9` purs |
| 25 | E | [JointRadicalCriticalTwoThirdsWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/JointRadicalCriticalTwoThirdsWall.lean) | 1 889 | 8 | `8/8` purs |
| 26 | E | [UnconditionalSelbergSieveSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/UnconditionalSelbergSieveSuperNorton.lean) | 2 435 | 10 | `10/10` purs |
| 27 | E/A | [AllOddPrimeSelbergAndUnconditionalSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AllOddPrimeSelbergAndUnconditionalSuperNorton.lean) | 3 233 | 19 | `19/19` purs |
| 28 | E/A | [TwoZoneSelbergStretchedExpSuperNorton.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/TwoZoneSelbergStretchedExpSuperNorton.lean) | 2 238 | 9 | `9/9` purs |
| 29 | E | [BakerWigertAndReducedTauCriticalWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/BakerWigertAndReducedTauCriticalWall.lean) | 2 697 | 15 | `15/15` purs |
| 30 | E | [ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/ModelM3ExtremalConcentrationAndUnboundedEllPowerWall.lean) | 2 479 | 11 | `11/11` purs |
| 31 | **ALL** | [OvernightWallsBreakthroughSynthesis.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean) | 932 | 5 | `5/5` purs |
| **Σ** | **A–E** | **31 modules certifiés** | **66 616** | **303** | **`303/303` purs** |

---

## 4. Carte Honnête de la Frontière Résiduelle (`[REFUTED + COUNTEREXAMPLE]` & `[OPEN BARRIER]`)

Conformément à notre discipline anti-hallucination, chaque obstacle irréductible identifié cette nuit est consigné sans fard :

1. **`[OPEN BARRIER]` `EffectiveLinnikERHStmt`** : inadéquation directionnelle structurelle (affirme uniquement l’existence d’un petit premier en progression arithmétique, ne fournit ni majoration de crible ni exclusion diophantienne). Non injectée par respect strict d’anti-`IMP-12`. *(Toutes les autres conjectures majeures de `ExternalConjectures.lean` — `EffectiveABC`, `ABC`, `BakerExplicitABC`, `FourTermABC`, `MinimalFourTermException`, `JointRadicalBound`, `TruncatedVojtaSigmaSurface`, `UniformMordellHyperellipticTwist`, `ExplicitGRHLittlewoodClassNumber`, `ExplicitGRHThetaAP` [désormais surpassée inconditionnellement pour Super-Norton !], `PastenDec2026ABC`, `OchemRaoUpdatedLowerBound` — ont été authentiquement exploitées.)*
2. **`[REFUTED + COUNTEREXAMPLE]` Élimination pure-algèbre de `Poly₂`/`Poly₃` sur graphes bornés & suppression `5 → 4` sur Lock B** :
   - `Poly₂(X, Y) = (X - Y - 8 X Y)³ - 216 X² Y²` s’annule sur tous les couples de premiers jumeaux `(1/q³, 1/(q+2)³)` ; `Poly_k = ∏_{a < b} F(X_a, X_b)` bloque toute symétrisation `k!`.
   - L’arbre géométrique `B`-aire (où `indeg → ∞` ET `v_max → ∞` simultanément) reste la frontière irréductible de `ResLockBNot3` / `ResLockBAlphaGe17`.
3. **`[OPEN BARRIER]` Élimination inconditionnelle de `s_B = 1` à `α = 33`** : se réduit à l’équation de Fermat généralisée `P.p^{17} + 1 = 2 y²` (signature `(17, 17, 2)`, nécessitant modularité / Darmon–Merel ; déjà fermée hors boîte finie sous `EffectiveABC` par `P.p^{71} < 2187 K(1/6)^{12}`).
4. **`[REFUTED + COUNTEREXAMPLE]` `P.α = 5, ω(d) = 3, (2, 2, 2)` sous `EffectiveABC` seul** : l’adversaire explicite `p ≈ q₁ ≈ q₂ ≈ q₃ ≈ T`, `s = q₁ q₂ q₃`, `p + 1 = 2 w₁²` atteint qualité *abc* `≤ 1,000` sur chaque triple 3-termes ; c’est l’unique micro-cas nécessitant `TruncatedVojtaSigmaSurfaceStmt` dans notre fermeture totale de `ω(d) ≤ 3`.
5. **`[REFUTED + COUNTEREXAMPLE]` Tranche (i) repunit `4s = 3^{r₀}+1` & `3 ∤ n` Tranche (ii) `S₂₁^{(=2)} ≠ ∅`** : adversaires *mock* explicites vérifiés (pour Tranche (i) : `P.v = 1`, `P.s = (3^{r₀}+1)/4` premier, `UniformMordell`/`hTV` à exposant fixe inapplicables à base `3` fixe ; pour Tranche (ii) `e₀ = 3, a = 0` : `r ≈ 0,9 q₀, e_r = 2, r⁴ ∣ σ(M₁₂²)` donnant une égalité exacte `q₀²⁸ = q₀²⁸` dans `M4`).
6. **`[OPEN BARRIER]` Rayons résiduels de `ω(d) = 4`** : Poche (I) Cas A (`q₄` ne touche qu’au plus 1 premier à exposant non borné, `q₁ q₂ q₃` non borné — demanderait Beukers–Schlickewei uniforme) et Poche (II-a/b) Branche 4A (`¬(q₃ q₄ ∣ σ(q_other^{2e_other}))` avec `q₀ ∣ σ(q₃²)σ(q₄²)`).
7. **`[OPEN BARRIER]` Modèle M1 `D > 2` sans contrainte sur `H_{p₁}` & Modèles M2/M3 à `reducedTau` primoriel non borné** : à `Y = p₁^{2+ε}`, `∑_ℓ |B(ℓ)|` peut atteindre `p₁^{2 + 3ε/2}` ; et les exposants primoriels `L = p_k#` saturent le mur sous-polynomial `√Y exp((log 2 + o(1)) log Y / log log Y)`.
8. **`[OPEN BARRIER]` Élimination de `P₂ = 0` au rang exact `|S₂(r)| ≤ 1` sur la coquille haute globale de `(6, 10, 12)`** : Schwartz–Zippel donne `|S₂(r)| ≤ deg P₂ + 1` (0-`Poly`), tandis que `≤ 1` sur une courbe arbitraire `P₂ = 0` requiert Faltings/Elkies ; résolu en revanche sous `ABC` seul (0-`JRB`, 0-`Poly`) sur tout régime sous-échelle `q^a ≤ r^b` (`b < a`).
9. **`[NUMERICALLY VERIFIED]` Vérifications de falsification & certificats Python** : tous les scripts de vérification Devil’s Advocate sont archivés hors suivi Git dans `proofs_or_notes/scratch/` (`verify_wave*.py`, `100 000+` configurations testées sur `α = 5, ω(d) = 3`, `1 000/1 000` tuples 4-termes vérifiés, recherche exhaustive `r ≤ 300` sur `r² ∣ (P.p+1)/2` avec `0` solution).

---

## 5. État de Vérification Finale (`verify_all.sh` = EXIT `0`)

```text
[1/5] lake build                         -> Build completed successfully (8865 jobs).
[2/5] -DwarningAsError=true              -> [OK] Strict warning-free check passed (196 modules).
[3/5] Forbidden primitives outside comms -> [OK] Checked 289 core .lean files: 0 forbidden primitives, 2 open-conjecture sorry(s).
[4/5] #print axioms purity               -> [OK] All 1240 verified declarations depend strictly on [propext, Classical.choice, Quot.sound].
[5/5] Shell scripts syntax               -> [OK] All shell scripts pass bash -n.
[SUCCESS] Full verification suite passed cleanly.
```
