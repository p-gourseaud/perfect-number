# Stratégie Lean 4 pour `OddPerfect` (`strategy/`)

Cette bibliothèque Lake (`Strategy`) organise l'attaque formelle de `PerfectNumber.no_odd_perfect` en **5 axes mathématiques**, **61 modules de preuves** (`0 sorry`, `0 axiom`, `0 native_decide`, axiomes exclusivement `[propext, Classical.choice, Quot.sound]`) et une **synthèse maîtresse unique et plate** : **[`Strategy/Proofs/AssemblyStatus.lean`](Strategy/Proofs/AssemblyStatus.lean)**.

## 1. Principes architecturaux

- **Énoncés cibles (`*Track.lean`)** : `CanonicalForm.lean`, `EulerExponentTrack.lean`, `DrisAndIndexTrack.lean`, `CyclotomicAndGraphTrack.lean`, `RadicalAndSpoofTrack.lean` et `MultiComponentABCTrack.lean` définissent les objectifs intermédiaires (`Goal...Stmt` / `Goal...`).
- **Réductions abstraites (`Reductions.lean`)** : enchaînements logiques directs (`R1`–`R3`, `R5`, `R7`–`R9`) sans réduction vacueuse (`IMP-12`).
- **Synthèse plate (`Proofs/AssemblyStatus.lean`)** : expose **6 structures résiduelles nommées** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) et **8 théorèmes maîtres** couvrant 4 volets :
  - **Volet 0 (`odd_perfect_unconditional_master_summary`)** : 100 % inconditionnel (`0 abc`, `0 JRB`, `0 Poly = 0`).
  - **Volet A (`EffectiveABC` / `NTermABC` / `BakerExplicitABC`)** : réduction anti-`IMP-12` à **6 verrous plats**, **0 `Poly = 0`**, avec une unique borne explicite `B`.
  - **Volet B (`JointRadicalBoundStmt` seul)** : **`ResLockBAlpha5` 100 % éliminé** (`6 → 5` verrous), **100 % de `ω(d) ≤ max K_d 3` clos** (`4 ≤ ω(d)` et `K_d < ω(d)` sur 5/5 verrous, `K_p < |S_p|` sur les 2 verrous `B`, **0 `Poly_plane`**).
  - **Volet C & D** : finitude globale 4-variantes (`global_captured_odd_perfect_finite_of_abc`) et certification anti-*spoof* (`descartesSpoof_assembly_status_filter`).

## 2. Carte des 61 modules de preuves (`Strategy/Proofs/`)

Les imports sont ordonnés par axe dans [`Strategy/Proofs.lean`](Strategy/Proofs.lean) :

| Groupe / Axe | Modules clés | Acquis principaux (0 `sorry`) |
| :--- | :--- | :--- |
| **Socle & outillage** (`10` modules) | `CanonicalForm`, `EulerExponent`, `CyclotomicAndGraph`, `RadicalAndSpoof`, `MultiComponentABC`, `NagellLjunggren`, `PadicLogarithms`, `CyclotomicValuations`, `EisensteinDescent`, `CyclotomicReciprocityAndPurePower` | Paramétrisation canonique `(p, α, s, u, v)` (`d = s u^2`), graphe de divisibilité, `descartesSpoof`, *abc* multi-composantes, Nagell–Ljunggren, `Padic.log` LTE dual, descente $\mathbb{Z}[\omega]$, réciprocité cyclotomique |
| **Axe 5 — Dris & Indice** (`8` modules) | `DrisAndIndex`, `DrisNarrowBandABC`, `IndexBounds`, `IndexABC`, `DrisNarrowBandTight`, `AlphaGeFiveStructure`, `SmallEulerPowerBounds`, `ResidualLocksTight` | Fenêtre de Dris `u < 2v ⇔ m < p`, clôture 100 % de la bande étroite sous *abc* / Baker, borne ponctuelle `rad(d) ≤ R ⇒ n < B`, squelette des verrous résiduels |
| **Axe 4 — Radical, `ω` & minorations** (`12` modules) | `GrunAndMinFac`, `ZelinskyAndRoberts`, `SteuerwaldExtended`, `EvenExponentsObstructions`, `EvenExponentsTight`, `OmegaSixAndLowerBound`, `OmegaSixBase`, `OmegaSixRegimes`, `OmegaSixComplete`, `OmegaSixLowerBoundTight`, `RadicalRegimeCore`, `RadicalRegimeTight` | Grün, `3 ∤ n ⇒ ω ≥ 8`, Brauer, Zelinsky–Roberts, **`ω(n) ≥ 6`** complet, **`n ≥ 10^{17}`**, **`m ≥ 984\,555`**, **`2\,621\,440 · rad(n)^8 < n^5`**, **`2^{21} · rad(n)^8 < n^5`** pour tout parfait $n > 33\,550\,336$, dichotomie `31/50 ∨ 327 K^4`, `even_perfect_radical_sq_lt_eight_mul` |
| **Axe 3 — Exposants uniformes** (`3` modules) | `KanoldUniformExponents`, `KanoldUniformExponentsV2`, `KanoldUniformExponentsV3` | Exclusion inconditionnelle des **10 exposants uniformes** `e ∈ {5, 10, 12, 16, 17, 25, 31, 34, 49, 62}` et classes modulaires infinies (`mod 21, 25, 33, 35, 51`) |
| **Axe 1 — Verrou B (`5 ≤ α`, `m < p^α`)** (`6` modules) | `LockBFactorization`, `LockBTightBounds`, `LockBAlphaFiveAndPadicTight`, `LockBAlphaFiveJointRadical`, `LockBGeneralAlphaDeep`, `LockBProductMiracleAndVoletA` | Factorisation `s₀, s₁, s₂, sA, sB`, paires `s₁·s₂`, `s₀·s₂` à `ε = 1/24`, Candidat A (`3 ≤ |S_p| ≤ 5`), **clôture 100 % de `α = 5` sous `JRB`**, **élimination 100 % de `9 ≤ α ∧ p % 3 = 2` sous *abc***, miracle produit et domination des préimages `SqfreeS` |
| **Axe 2 — Verrou C (`p^α < m`, `α = 1`, `JRB`)** (`21` modules) | `LockCAlphaOneStrata`, `LockCStrataTight`, `LockCOmegaTwoDeep`, `LockCOmegaTwoComplete`, `LockCOmegaGeThreeDeep`, `LockCOmegaGeThreeTight`, `LockCJointRadical`, `LockCEoThreeFourTight`, `LockCEoGeThreeComplete`, `LockCEoTwoComplete`, `LockCEoOneCore`, `LockCEoOneAllKComplete`, `LockCEoOneGOneVoletADeep`, `LockCEoOneOmegaThree{VoletAComplete,Mod3Eq2,CompleteV10,B5Bounds,B5Complete}`, `LockCOmegaThreeEoFourComplete`, `LockCOmegaThreeEoThreeAndSector2`, `LockCOmegaThreeEoFourAllQ0Complete` | **100 % de `ω(d) = 2`**, **100 % de `ω(d) = 3 ∧ e₀ ∈ {1, 4}`** sous *abc* seul (tout $q_0$, tout $g$), **`JRB → EffectiveABC`**, **100 % de `ω(d) ≤ K_d` sous `JRB` seul** (tous `α, e₀, g`, `0 Poly_plane`), obstruction boîte noire `Poly = 0` (`k ≥ 2`) |
| **Synthèse unifiée** (`1` module) | [`AssemblyStatus`](Strategy/Proofs/AssemblyStatus.lean) | 6 structures plates, 8 théorèmes maîtres (Volets 0, A, B, C & D) |

## 3. Verrous résiduels & fronts ouverts

| Verrou plat | Volet A (*abc* seul, 0 `Poly = 0`) | Volet B (`JRB` seul, 0 `Poly_plane`) |
| :--- | :--- | :--- |
| **`ResLockBNot3`** (`9 ≤ α, 3 ∤ k`) | `p % 12 = 1`, `3 ≤ |S_p| ≤ α`, `sA, sB > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `K_p < |S_p|` |
| **`ResLockBAlpha5`** (`α = 5`) | `3 ≤ |S_p| ≤ 5`, `v_p ≤ 2`, score `≤ 24`, paires `> S` | **100 % ÉLIMINÉ** ✅ |
| **`ResLockBAlphaGe17`** (`17 ≤ α, 3 ∣ k`) | `p % 12 = 1`, `4 ≤ |S_p| ≤ α`, `s₀, s₁, s₂, sA, sB > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `K_p < |S_p|` |
| **`ResLockCAlphaGe5`** (`5 ≤ α, p^α < m`) | `rad^50 < n^31`, `759375 rad^5 < n^3`, `ω(d) > K_d` ou `s_* > S` | + `4 ≤ ω(d)`, `K_d < ω(d)`, `p^8 ≤ m` (`α = 5`) |
| **`ResLockCOmegaGe3G1`** (`α = 1, g = 1`) | `e₀ = 1 ⇒ 4 ≤ ω(d)`, `ω(d) = 3 ⇒ e₀ ≠ 1, 4` (`q₀ = q_max ⇒ e₀ = 2`) | + `4 ≤ ω(d)`, `K_d < ω(d)` |
| **`ResLockCOmegaGe3GGt1`** (`α = 1, g > 1`) | `e₀ = 1 ⇒ 4 ≤ ω(d)`, `ω(d) = 3 ⇒ e₀ ≠ 1, 4 ∧ g ≠ 3` (`q₀ = q_max ⇒ e₀ ∈ {2, 3}`) | + `4 ≤ ω(d)`, `K_d < ω(d)` |

Les deux obstacles structurels de fond restent : (i) le régime asymptotique $\omega(d), |S_p| \to \infty$ et (ii) l'élimination de l'hypersurface exceptionnelle `Poly = 0` (`k ≥ 2`) de `JointRadicalBoundStmt`.
