# DAG Track B — Sprint 20 (Cycle 46) : **`T13b` — Verrou C V5 (`ω(d) = 3, q₀ = q_max, e₀ ∈ {3, 4}, 1 < g_unram`) & Lieu `Poly = 0`**

- **Date** : `2026-12-18` (Sprint 20 / Cycle 46 — Voie exploratoire parallèle Track B, isolation stricte lecture seule sur `.lean`, `.lake/`, `PROGRESS.md` et `state/backlog.md`, zéro `lake build`)
- **Piste cible** : **`T13b`** (`state/backlog.md`, `sprints_bloques = 1` → **DAG complet prêt-à-formaliser livré avant rotation**)
- **Statut global** :
  - **5 sondes Lean `v4.37.0` (`lake env lean --stdin -DwarningAsError=true`, 0 `sorry`, 0 warning, `#print axioms` = `[propext, Classical.choice, Quot.sound]`)** : **`[PROUVÉ LEAN (sondes A–E, 5/5 VERTES, 7 théorèmes compilés en 33.51 s)]`** via [`sprint_20_trackB_lean_probes.py`](../scripts/sprint_20_trackB_lean_probes.py) ;
  - **Batteries Python 100 % exactes (`int` / `Fraction` / `SymPy`, 0 `float`)** : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** via [`sprint_20_trackB_verify.py`](../scripts/sprint_20_trackB_verify.py) (`0.20 s`, `4/4 PASS`) + [`sprint_19_trackB_falsify.py`](../scripts/sprint_19_trackB_falsify.py) (`1.39 s`, `exit 0`) ;
  - **Chaîne déductive complète (Volet B `B1–B5` + Volet A `A1–A4`)** : **`[ESQUISSE COMPLÈTE]`** — **PRÊTE À FORMALISER PAR TRACK A** en deux modules indépendants (`LockCJointRadicalV2.lean` ~940 l. + `LockCEoThreeFourTight.lean` ~1 450 l., `0 instance` [`IMP-06`], strict anti-`IMP-01..14`) ;
  - **Frontières mathématiques résiduelles (`e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` en LP ; élimination boîte noire de `Poly = 0` pour `k ≥ 2` ; `(e₁, e₂) = (2, 2)` et `(≥2, 1)` à `e₀ = 4` Volet A)** : **`[RÉFUTÉ + CONTRE-EXEMPLE]`** / **`[CONJECTURE / NON PROUVÉ]`** (fiche de blocage stricte en 5 sections en Section 6, prête à fusionner dans `reports/sprint_20_blockers.md`).

---

## 1. Synthèse des percées & tableau de statuts (anti-hallucination)

| ID | Volet | Résultat mathématique exact | Statut | Gain par rapport à `AssemblyStatusV5` |
| :---: | :---: | :--- | :---: | :--- |
| **B1** | Volet B (`JRB`) | **`k = 1` élimine 100 % de `Poly = 0`** : `JointRadicalBoundStmt → ABCConjectureStmt` et `∃ K, EffectiveABCConjectureStmt K` (valable pour tout `ε > 0`, y compris `ε ≥ 1`) | **`[PROUVÉ LEAN (Sonde A, 5.56 s)]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | **Supprime `(K, hABC)` des prémisses de tout Volet B** : `JointRadicalBoundStmt` SEUL implique tout Volet A + Volet B ! |
| **B2** | Volet B (`JRB`) | **Réduction `drop_q0` (`Fin k → Fin (k - 1)`)** à `P.α = 1` : **`B ^ (1 - 3η) ≤ C * q₀`** (zéro `P.p`, zéro facteur `2`, **zéro plafond `E₀`**) ; ferme **100 % de Percée 3C** (`ω(d) = 3, q₀ < q_max`) sur **une seule courbe plane `Poly : MvPolynomial (Fin 2) ℚ ≠ 0`** sous `hJ` seul | **`[PROUVÉ LEAN (Sonde B, 5.51 s)]`** + **`[ESQUISSE COMPLÈTE]`** | Abaisse 3C de `Fin 3` (`Poly₁ * Poly₂`) à **1 courbe plane `Fin 2`** canonique, sans 3B ni plafond `E₀` |
| **B3** | Volet B (`JRB`) | **`2 e₀ + 1 = r · t` composé (`3 ≤ r, t`)** : `σ(q₀^(2e₀)) = A · B`, `P.p` divise exactement un des deux (`P.α = 1`, `Coprime P.p P.index`), Cas 1 (`A ∣ d`) et Cas 2 (`B ∣ d`) donnent **`rad(d) ≤ C²`** à `η = 1/6` sous `hJ` seul ; norme cubique élémentaire `N_uni = F₀³ + X F₁³ + X² F₂³ - 3 X F₀ F₁ F₂ ≠ 0` unifie **100 % de `e₀ = 4`** au seul point standard `z_std` (`Poly_e4 : MvPolynomial (Fin k) ℚ ≠ 0`) | **`[PROUVÉ LEAN (Sonde C, 7.84 s)]`** (cœur `r·t`) + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[ESQUISSE COMPLÈTE]`** (`L3.4–L3.5`) | **Ferme 100 % de `e₀ = 4`** (tout `k`, tout `q₀`, tous `e_j ≥ 1`, tout `g ≥ 1`) sous `hJ` seul ; **abaisse le plafond Volet B de `e₀ ≤ 4` à `e₀ ≤ 3`** ! |
| **B4** | Volet B (`JRB`) | **`ω(d) = 3, q₀ = q_max, e₀ = 3, 3 ≤ e₂`** (tout `e₁ ≥ 1`, tout `g ≥ 1`) via `drop_q0` (`Fin 2`, sans `+ 7η`) + `T12.3` + trichotomie `e₁ = 1` : `N_min = 93` (`α = 1/4`) / **`N_min = 129`** (`α = 3/11`), uniforme à `N = 160` (`q₀ < M^120`, `rad(d) < M^360`) sur **la même courbe plane `Fin 2`** que B2 (`Poly_plane`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Ferme 100 % de `e₂ ≥ 3` à `e₀ = 3` (frontière LP exacte) sur une courbe plane `Fin 2` ; réduit `e₀ = 3` en Volet B à **`1 < g_unram ∧ e₂ ∈ {1, 2}`** |
| **B5** | Volet B (`Poly = 0`) | Nécessité stricte de `Poly ≠ 0` (`k ≥ 2`), obstruction boîte noire `P ↦ P * Q` (`B_k` sur `{0, 1}^k`), et lemme constructif d'évitement `P(0,…,0) ≠ 0` | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Clôture définitivement la question boîte noire sur `Poly = 0` (`k ≥ 2`) |
| **A1** | Volet A (0 `Poly`) | **`e₀ = 3, g_unram = 1` complet (`g ∈ {1, 7}`)** : raccourci optimal `g = 7 ∈ {q₁, q₂} ⇒ q₁ ≤ 7 ⇒ s₁ < q₀` (zéro compression, zéro NL) + `1 + 2·3⁷ = 5⁴·7` (`7 < K(1/N)` dès `N ≥ 5`) ⇒ **`rad(d) < M₂₈^21 ∧ M₉₆^13`** (et `M₉₆^36` sur tout `g_unram = 1`) | **`[PROUVÉ LEAN (Sonde D, 6.58 s)]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Écrase `9^21 M₀^17` → `M₉₆^13` sur `g = 7` et prouve l'équivalence `g_unram = 1 ↔ g ∈ {1, 7}` |
| **A2** | Volet A (0 `Poly`) | **`e₀ = 4` (`σ(q₀⁸) = Φ₃(q₀)·Φ₉(q₀)`)** : Cas A (`P.p ∣ Φ₃`, `2 ≤ k ≤ 5`, `rad(d) < M₀^2` à `k = 3`, échec à `k = 6`) ; Cas B (`P.p ∣ Φ₉`) via `abc(Φ₃(q₀))` fermant B0 (`< M₀^14`), **B1 `(e₁ = e₂ = 1) → False` en pur `ℕ`**, **B2 tout `e₁ = 1, 2 ≤ e₂` dès `N = 24` (`< M₀^13`)**, B3 `(3 ≤ e₁, 2 ≤ e₂) ∨ (2 ≤ e₁, 3 ≤ e₂)` (`< M₀^32`, `< M₉₆^22`), et bonus `e₂ = 1, ¬(q₀ ∣ σ(q₂²))` (`< M₉₆^21`) | **`[PROUVÉ LEAN (Sonde E, 8.02 s)]`** (Cas A + B1) + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (A, B0–B2) + **`[ESQUISSE COMPLÈTE]`** (B3) | Ferme Cas A (`k ≤ 5`) et la quasi-totalité de Cas B à `e₀ = 4` sous `EffectiveABC` seul (0 `Poly = 0`) |
| **A3** | Volet A (0 `Poly`) | **`e₀ = 3` (tout `g ≥ 1`) compression raffinée** + **bonus `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂`** : `5 ≤ e₂` (`N ≥ 88`, `M₉₆^206`), `e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁)` (`N ≥ 172` ; `e₁ = 1` dès `N ≥ 71`, `q₀ = Φ₃(q₁)` sans facteur `2` ⇒ `rad(d) < M₉₆^2` / `M₀^5` tous `e₀, g`), `e₂ = 3 ∧ 7 ≤ e₁` (`N ≥ 359`), unifiés à **`M₄₈₀`** (`< M₄₈₀^745`), plus `IsLockCOmegaThreeCapturedV3` | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (seuils & `q₀ = Φ₃(q₁)`) | Étend strictement `IsLockCOmegaThreeCapturedV2 → V3` sous `EffectiveABC` seul (0 `Poly = 0`) |

---

## 2. Résultats des vérifications computationnelles & des 5 sondes Lean `v4.37.0`

### 2.1 Sondes Lean `v4.37.0` lecture seule (`[PROUVÉ LEAN (sondes A–E)]`)
Exécution reproductible : `python3 proofs_or_notes/scripts/sprint_20_trackB_lean_probes.py` (`lake env lean --stdin -DwarningAsError=true`, **zéro `lake build`**, **0 `sorry`**, **0 warning**, **33.51 s total**) :

| Sonde | Théorèmes compilés (code Lean prêt-à-coller) | Temps | `#print axioms` |
| :--- | :--- | :---: | :--- |
| **Sonde A** | `jointRadicalBound_imp_abc`, `jointRadicalBound_imp_effectiveABC` | `5.56 s` | `[propext, Classical.choice, Quot.sound]` |
| **Sonde B** | `lock_c_drop_q0_joint_radical_bound` (`Fin (k - 1)`, `B^(1 - 3η) ≤ C * q₀`) | `5.51 s` | `[propext, Classical.choice, Quot.sound]` |
| **Sonde C** | `lock_c_composite_odd_exp_joint_radical_bound` (`2e₀ + 1 = r * t`, Cas 1 + Cas 2 ⇒ `rad(d) ≤ C²`) | `7.84 s` | `[propext, Classical.choice, Quot.sound]` |
| **Sonde D** | `alpha_one_omega_three_e0_three_g7_complete_abc` (`1 + 2·3⁷ = 5⁴·7`, `s₁ < q₀` ⇒ `rad(d) < M₂₈^21 ∧ M₉₆^13`) | `6.58 s` | `[propext, Classical.choice, Quot.sound]` |
| **Sonde E** | `e0_four_caseA_abc` (`k ≤ 5`), `e0_four_caseB_e11_impossible` (pur `ℕ`) | `8.02 s` | `[propext, Classical.choice, Quot.sound]` |

### 2.2 Batterie Python exacte (`[VÉRIFIÉ NUMÉRIQUEMENT]`, 100 % `int`/`Fraction`/`SymPy`, 0 `float`)
Exécution reproductible : `python3 proofs_or_notes/scripts/sprint_20_trackB_verify.py` (**`0.20 s`, `4/4 PASS`**) et `python3 proofs_or_notes/scripts/sprint_19_trackB_falsify.py` (**`1.39 s`, `exit 0`**) :

1. **Test A (`e₀ = 4` Cas B `(e₁ = 1, e₂ = 2)` + `e₀ = 3, (e₁ = 1, e₂ = 4)`)** :
   - Trichotomie `q₁² + q₁ + 1 ∈ {q₂, q₀}` vérifiée sur 668 premiers impairs `q₁ ≤ 5 000` ; branche `q₀ = Φ₃(q₁)` (`c₁ ≥ 1`) : identité SymPy `Φ₃(Φ₃(q₁)) = q₁(q₁³ + 2q₁² + 4q₁ + 3) + 3` ⇒ unique impair `q₁ = 3, q₀ = 13`, `Φ₃(13) = 183 = 3 × 61` (`61 > 13`, contradiction pure `ℕ`).
   - Branche `q₂ = Φ₃(q₁)`, `e₂ ≥ 2` :
     - via **`abc(Φ₃(q₀))`** (`N_min = 11`) : à `N = 24`, **`rad(d)_tight < M₀^13`** (`7944/655`) ; à `N = 28`, `< M₂₈^11` ; à `N = 96`, `< M₉₆^8`.
     - via `T12.3` (`N_min = 25`) : **PIÈGE CAPTURÉ — `N = 24` ÉCHOUE (`Δ = -7/184 ≤ 0`)** ; préférer systématiquement `abc(Φ₃(q₀))` !
   - **`e₀ = 3, (e₁ = 1, e₂ = 4), q₀ = Φ₃(q₁)`** (865 paires `≤ 200`) : amélioration gratuite **`q₁ + 1 ≤ q₂ ⇒ q₂²·q₁·q₀ < q₂⁵` (SANS facteur `2`)**, livrant à `N = 96` : `q₂ < M₉₆`, `q₀ < M₉₆`, **`rad(d) < M₉₆^2`** (et à `N = 24` pour tout `3 ≤ e₂` : `rad(d) < M₀^5`).
2. **Test B (`2e₀ + 1 = r · t`, `r, t ≥ 3`, `η = 1/6`)** :
   - 225 couples `(q₀ ≤ 200, r, t)` vérifiés à 100 % : Cas 1 (`marge ≥ 1/2`) et Cas 2 (`marge ≥ 7/2`, exact `7/2` à `e₀ = 4`) donnent `rad(d) ≤ C²`.
   - Contre-exemples frontières confirmés : `r = 2` échoue Cas 1 pour tout `η > 0` (`-2η < 0`) ; `(r, t) = (2, 2)` échoue Cas 2 à `η = 1/6`.
3. **Test C (`drop_q0` `Fin 2` vs ancien `Fin 3` `+ 7η` sur `e₀ = 3`)** :
   - `α = 1/5` (`∀ j, e_j ≥ 3`) : `N_min = 57` (vs 68), à `N = 96` : `(E_q0, E_B, E_rad_tight) = (22, 24, 27)` (vs `(31, 35, 38)`).
   - `α = 1/4` (`(e₁ ≥ 2, e₂ ≥ 3)` ou `(e₁ = 1, e₂ ≥ 4)`) : **`N_min = 93`** (vs 115), à `N = 128` : `(55, 57, 69)` (vs `(138, 150, 176)`, gain `×2.5`).
   - `α = 3/11` (`(e₁ = 1, e₂ = 3), q₂ = Φ₃(q₁)`) : **`N_min = 129`** (vs 161), à `N = 160` : `(107, 110, 137)` (ancien échoue à `N = 160` !), à `N = 200` : `(59, 61, 76)`.
4. **Test D (`k = 1`, `g = 7`, filtre anti-*spoof*)** :
   - 12 231 triplets primitifs `c ≤ 200` vérifiés (`(a/c).den = c`, zéro collision) ; `1/(1 - ε/(1+ε)) = 1 + ε` exact en SymPy + `Fraction`.
   - `1 + 2·3⁷ = 5⁴·7 = 4375`, `rad = 210` ⇒ `7 < K(1/N)` dès `N ≥ 5`, `10 < K(1/N)` dès `N ≥ 8` ; `rad(d) < M₂₈^21` (`301 ≤ 21·15`) et `< M₉₆^13` (`1049 ≤ 13·83`).
   - **`descartesSpoof`** (`198585576189 = 22021 · 3003²`, `d = 819 = 3² · 7 · 13`, `p_fake = 22021 = 19² · 61`) :
     - Sur B1/B2 : `q₁ = 3, q₂ = 7, q₀ = 13` vérifie bien `q₀ = q₁² + q₁ + 1`, mais le facteur `61 ∣ Φ₃(13) = 183` fuit dans `p_fake` **composé** ;
     - Sur `drop_q0` : `σ(3²) = 13 ∣ d`, mais **`σ(7²) = 3·19 ∤ d` ET `σ(13²) = 3·61 ∤ d`** (2 fuites simultanées hors de `d`, prouvant que la primalité de `P.p` est structurellement indispensable).
   - **Remarque anti-hallucination** : la norme cubique `L3.4` (`cubic_norm_poly_ne_zero`) et les exposants `N = 480` de `A3` sont **`[ESQUISSE COMPLÈTE]`** (algébriquement exacts dans les rapports `math-strategist` #1/#2, non encore exécutés dans `sprint_20_trackB_verify.py` — à valider en 1 seconde par Track A au démarrage de la formalisation).

---

## 3. DAG Module 1 (PRIORITÉ #1 Track A) — `strategy/Strategy/Proofs/LockCJointRadicalV2.lean` (~940 l., 2 passes, Volet B)

**Imports publics** : `Mathlib.Algebra.MvPolynomial.Equiv`, `Mathlib.Algebra.Polynomial.Roots`, `Strategy.Proofs.LockCJointRadicalTight`. **Zéro `instance` (`IMP-06`)**, **zéro `sorry`**.

### Passe 1 (Blocs 0–3.3, ~480 lignes) — Cœur 100 % déjà sondé en Lean (Sondes A, B, C)
- **Bloc 0 (`_jrb2`, ~55 l.)** : `m_pos_jrb2`, `index_pos_jrb2`, `prime_mem_m_of_mem_index_jrb2`, `sigma_other_prime_dvd_index_jrb2`, `coprime_p_index_jrb2`, `one_add_pred_mul_geom_sum_jrb2` (`1 + (x - 1) * ∑_{m < t} x^m = x^t`, 100 % `ℕ`), `bound_n_of_rad_bound_jrb2`.
- **Bloc 1 (`B1`, ~80 l., `[PROUVÉ LEAN — Sonde A]`)** :
  ```lean
  theorem abc_of_jointRadicalBound (hJ : JointRadicalBoundStmt) : ABCConjectureStmt
  theorem exists_effective_abc_of_jointRadicalBound (hJ : JointRadicalBoundStmt) :
      ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K
  ```
  *(Reprend directement Sonde A : `MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)`, `Rat.den_div_eq_of_coprime`, `D := p.roots.toFinset.sup Rat.den`, `η = ε / (1 + ε)`.)*
- **Bloc 2 (`B2`, ~200 l., cœur `[PROUVÉ LEAN — Sonde B]`)** :
  1. `lock_c_drop_q0_joint_radical_bound` (`Fin (k - 1)`, `B ^ (1 - 3 * η) ≤ C * q₀` — directement depuis Sonde B).
  2. `lock_c_drop_q0_bounded_of_excess (hJ : JointRadicalBoundStmt) (m : ℕ) {δ : ℝ} (hδ : 0 < δ)` : à `η = δ / (6 * (1 + δ))`, sans plafond `E₀`, `(q₀ : ℝ)^(1 + δ) ≤ B ⇒ B ≤ M ∧ q₀ ≤ M ∧ rad(d) ≤ M^2`.
  3. `lock_c_omega_three_non_max_plane_curve_of_joint_radical (hJ : JointRadicalBoundStmt)` : ferme **100 % de `P.α = 1 ∧ ω(d) = 3 ∧ q₀ < q_max`** (tout `e₀ ≥ 1`, tout `g ≥ 1`, sans `hABC` séparé ni `3B` !) hors **une seule courbe plane `Poly : MvPolynomial (Fin 2) ℚ ≠ 0`** (via `B1`, `T12.1` si `2 ≤ e_b`, `lock_c_omega_three_q_mid_e_max_one_excess_or_nl` si `e_b = 1` et `q_a < q₀`, `q₀^2 ≤ B` si `q₀ < q_a`).
- **Bloc 3a (`B3.1–B3.3`, ~145 l., `[PROUVÉ LEAN — Sonde C]`)** :
  1. `sigma_prime_pow_composite_factorization` (`σ(q₀^(2e₀)) = A * B_cyc`).
  2. `alpha_one_prime_dvd_xor_composite_sigma` (`(¬ P.p ∣ A ∧ A ∣ P.index) ∨ (P.p ∣ A ∧ ¬ P.p ∣ B_cyc ∧ B_cyc ∣ P.index)`).
  3. `lock_c_composite_two_e0_add_one_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` (`[PROUVÉ LEAN — Sonde C]` : à `η = 1/6`, `rad(d)^(1/2) ≤ C ∧ rad(d) ≤ C^2` pour tout `2e₀ + 1 = r * t`, `3 ≤ r, t`, tout `k`, tout `q₀`, tous `e_j ≥ 1`, tout `g ≥ 1`).

### Passe 2 (Blocs 3.4–5, ~460 lignes) — Norme cubique, courbe plane `e₀ = 3` & bilan `Poly = 0`
- **Bloc 3b (`B3.4–B3.5`, ~105 l., `[ESQUISSE COMPLÈTE]`)** :
  1. `cubic_norm_poly_ne_zero {k : ℕ} (Poly : MvPolynomial (Fin k) ℚ) (hPoly : Poly ≠ 0) (i₀ : Fin k)` : permutation `0 ↔ i₀` + `MvPolynomial.finSuccEquiv ℚ m` → décomposition mod 3 `F = F₀(X³) + X F₁(X³) + X² F₂(X³)` → **`N_uni := F₀^3 + X * F₁^3 + X^2 * F₂^3 - 3 * X * F₀ * F₁ * F₂ ≠ 0`** (3 lignes sur `natDegree` mod 3, `3 * (d₀ + d₁ + d₂ + 1) < 3 * max (3d₀) (max (3d₁+1) (3d₂+2))`) + factorisation `by ring` ⇒ `y^3 = z i₀ → aeval z N ≠ 0 → aeval (Function.update z i₀ y) Poly ≠ 0`.
  2. `lock_c_any_k_e0_four_single_poly_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : `Poly_e4 := Poly * ∏ i, N i ≠ 0` ferme **100 % de `e₀ = 4`** (tout `k, q₀, e_j, g`) au **seul point standard `z_std`**, abaissant le plafond Volet B à **`e₀ ≤ 3`** !
- **Bloc 4 (`B4`, ~180 l., `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
  1. `alpha_one_omega_three_e1_one_trichotomy` (`q₁^2 + q₁ + 1 = q₂ ∨ q₁^2 + q₁ + 1 = q₀`, `100 % ℕ`).
  2. `alpha_one_omega_three_e2_ge_three_B_ineq` (`3 ≤ e₂ ⇒ (q₁ * q₂)^11 < B^3 ∨ q₀^2 < B`, `100 % ℕ`, couvrant `(2 ≤ e₁, 3 ≤ e₂)`, `(e₁ = 1, 4 ≤ e₂)` et `(e₁ = 1, e₂ = 3)`).
  3. `lock_c_omega_three_e0_three_e2_ge_three_plane_curve_of_joint_radical (hJ : JointRadicalBoundStmt)` : à `ε = η = 1 / 160` (`497/14080 > 1/30`, `663/176 < 4`, `77/160 > 1/3`), ferme 100 % de `ω(d) = 3, q₀ = q_max, e₀ = 3, 3 ≤ e₂` (tout `e₁ ≥ 1`, tout `g ≥ 1`) avec `q₀ < M^120`, `rad(d) < M^360`, hors d'une courbe plane `Poly : MvPolynomial (Fin 2) ℚ ≠ 0`.
  4. `lock_c_omega_three_unified_plane_curve_of_joint_radical` : `Poly_plane := Poly_3C_plane * Poly_B4 : MvPolynomial (Fin 2) ℚ ≠ 0` unifie **100 % de `q₀ < q_max`** ET **100 % de `q₀ = q_max ∧ e₀ = 3 ∧ 3 ≤ e₂`** au même point canonique `Fin 2`.
- **Bloc 5 (`B5`, ~160 l., `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
  1. `jointRadicalBound_requires_poly_for_k_ge_two (k : ℕ) (hk : 2 ≤ k)` (contre-exemple `(1, 2^m - 1, 2^m)` à `η = 1/4`).
  2. `jointRadicalBound_blackbox_adversarial_vanishing` (`P ↦ P * Q`, obstruction boîte noire `B_k` sur `{0, 1}^k`).
  3. `mvPolynomial_aeval_ne_zero_of_constantCoeff_ne_zero` (évitement constructif sans division si `P.coeff 0 ≠ 0`).
  4. `descartesSpoof_and_volet_b_v6_filter` (`100 % ℕ`, `IMP-04`).

---

## 4. DAG Module 2 (Volet A — ZERO `Poly = 0`) — `strategy/Strategy/Proofs/LockCEoThreeFourTight.lean` (~1 450 l., 2–3 passes)

**Imports publics** : `Strategy.Proofs.LockCOmegaGeThreeTight`. **Zéro `instance` (`IMP-06`)**, **zéro `sorry`**, **zéro `Poly = 0`**.
**Astuce performance majeure** : définir un unique helper `abc_nat_pow_of_effective_abc` qui élève `c < K(1/N) * R^(1 + 1/N)` à la puissance `N` dès la ligne 1 (`(c : ℝ)^N < K(1/N)^N * (R : ℝ)^(N + 1)`), ramenant toute l'algèbre de A1/A2/A3 à `^ : ℝ → ℕ → ℝ` (gain ~60 % en lignes et `heartbeats`).

- **Bloc 1 (`A1`, ~250 l., cœur `[PROUVÉ LEAN — Sonde D]`)** :
  1. `abc_witness_seven_and_ten_lt_K` (`1 + 2·3⁷ = 5⁴·7`, `rad ≤ 210` ⇒ `5 ≤ N → 7 < K(1/N)` et `8 ≤ N → 10 < K(1/N)`).
  2. `alpha_one_e0_three_g_unram_one_iff` (`100 % ℕ` : `g_unram = 1 ↔ g = 1 ∨ g = 7`).
  3. `alpha_one_omega_three_e0_three_g7_complete_abc` (`[PROUVÉ LEAN — Sonde D]` : `rad(d) < M₂₈^21 ∧ M₉₆^13`) et corollaire `alpha_one_omega_three_e0_three_g_unram_one_complete_abc` (`rad(d) < M₉₆^36`).
- **Bloc 2 (`A2 — e₀ = 4`, ~480 l., Cas A & B1 `[PROUVÉ LEAN — Sonde E]`)** :
  1. `alpha_one_e0_four_cyclotomic_dichotomy` (`100 % ℕ`, zéro soustraction : `σ(q₀⁸) = Φ₃ · Φ₉`, identité additive `Φ₉ + (q₀³ + 2) Φ₃ = q₀ (q₀³ + 2) Φ₃ + 3` ⇒ `gcd Φ₃ Φ₉ ∣ 3`, dichotomie Cas A / Cas B).
  2. `alpha_one_e0_four_case_a_parametric_abc` (`[PROUVÉ LEAN — Sonde E]` : `2 ≤ k ≤ 5` à `N = 2k + 4` et `N = 24`, dont `k = 3 ⇒ rad(d) < M₀^2`).
  3. `alpha_one_omega_three_e0_four_case_b_joint_dvd` (`100 % ℕ` : `Φ₃(q₀) * σ(q₁^(2e₁)) * σ(q₂^(2e₂)) ∣ P.index`, `c₁ + v_{q₁}(σ(q₂^{2e₂})) ≤ 2e₁`, `c₂ + v_{q₂}(σ(q₁^{2e₁})) ≤ 2e₂`).
  4. `alpha_one_omega_three_e0_four_case_b_abc_bounds` (via **`abc(Φ₃(q₀))`** à `N = 24, 96`) :
     - **B0** (`c₁ = 0 ∨ c₂ = 0`, NL) ⇒ `rad(d) < M₀^14` ;
     - **B1** (`e₁ = 1 ∧ e₂ = 1`, `[PROUVÉ LEAN — Sonde E]`) ⇒ **`False` (`100 % ℕ`)** ;
     - **B2** (`e₁ = 1 ∧ 2 ≤ e₂`) ⇒ `rad(d) < M₀^14` (`< M₀^13` si `c₁, c₂ ≥ 1`) ;
     - **B3** (`(3 ≤ e₁ ∧ 2 ≤ e₂) ∨ (2 ≤ e₁ ∧ 3 ≤ e₂)`) ⇒ `rad(d) < M₀^32 ∧ rad(d) < M₉₆^22` ;
     - **Bonus NL `e₂ = 1, ¬(q₀ ∣ σ(q₂²))`** ⇒ `rad(d) < M₉₆^21`.
- **Bloc 3 (`A3 — e₀ = 3` & bonus `q₀ = Φ₃(q₁)`, ~420 l., `[ESQUISSE COMPLÈTE]`)** :
  1. `alpha_one_omega_three_q0_eq_phi3_q1_e2_ge_three_abc` (indépendant de `e₀` et `g` ! Avec l'amélioration sans facteur `2` de `computational-prober` : `q₁ + 1 ≤ q₂ ⇒ q₂² q₁ q₀ < q₂⁵` ⇒ `rad(d) < M₀^5` pour `3 ≤ e₂`, et `< M₉₆^2` pour `4 ≤ e₂`).
  2. `alpha_one_omega_three_e0_three_any_g_refined_compression_abc` : unifié à **`M₄₈₀ := max (K (1 / 480)) 1`** (seuils exacts : `N ≥ 88` pour `5 ≤ e₂`, `N ≥ 172` pour `5 ≤ e₁ ∧ e₂ = 4`, **`N ≥ 359`** pour `7 ≤ e₁ ∧ e₂ = 3` — ne pas tenter `N = 300` !) :
     - `5 ≤ e₂` ⇒ `rad(d) < M₉₆^206 ∧ M₄₈₀^56` ;
     - `e₂ = 4 ∧ (e₁ = 1 ∨ 5 ≤ e₁)` ⇒ `rad(d) < M₄₈₀^141` ;
     - `e₂ = 3 ∧ 7 ≤ e₁` ⇒ `rad(d) < M₄₈₀^745` (`M₄₈₀^327` via `q₁ q₂ q₀`) ;
     - `e₂ = 1 ∧ ¬(q₀ ∣ σ(q₂²))` ⇒ `rad(d) < M₉₆^48`.
- **Bloc 4 (`IsLockCOmegaThreeCapturedV3`, finitude 4-variantes & anti-*spoof*, ~300 l.)** :
  - `@[expose] def IsLockCOmegaThreeCapturedV3` étendant strictement `V2` (Volet A seul, zéro `Poly = 0`), enveloppe unifiée `radical P.index < max (max (9^21 * M₀^17) (M₉₆^169)) (M₄₈₀^745)`, finitude 4-variantes *abc*, et `descartesSpoof_and_e0_three_four_filter`.

---

## 5. Pièges Lean `v4.37.0` & consignes `lean-prover` (vérifiés par les 5 sondes)

1. **`Finsupp.add_apply` déprécié** → utiliser **`add_apply`** (`IMP-05`).
2. **Sonde A (`JRB → EffectiveABC`)** : sortir `eval_uniqueAlgEquiv` en lemme privé et réécrire explicitement avec `rw [map_add, Polynomial.eval_add, map_add, hf, hg]` (ne pas utiliser `simp` dans l'induction car `@[simps]` déplie `uniqueAlgEquiv` trop tôt).
3. **Anti-`maxRecDepth` / `maxHeartbeats` (`IMP-03`, `IMP-04`)** : sur `(q₀ : ℝ) ^ a = (q₀ : ℝ) ^ b`, utiliser `exact congrArg ((q₀ : ℝ) ^ ·) (by omega)` au lieu de `congr 1; omega` ; ne jamais évaluer `M ^ 182712` ni `primeFactors 4375` ; borner `rad(1 * 4374 * 4375) ≤ 210` via `radical_le_of_primeFactors_dvd`.
4. **Métavariables sur `radical`** : extraire `hrad_dvd_of_d : r.Prime → r ∣ P.index → r ∣ radical P.index` avant de le passer à `dvd_mul_of_dvd_left`.
5. **`let`-bindings et `omega`** : dans Sonde C (`2 e₀ + 1 = r * t`), faire `change 2 * e i₀ + 1 = r * t at hrt` immédiatement.
6. **Seuils numériques piégeux** : dans `e₀ = 4` Cas B `(e₁ = 1, e₂ = 2)`, utiliser **`abc(Φ₃(q₀))`** (pas `T12.3` à `N = 24` qui échoue) ; dans `e₀ = 3`, utiliser **`N = 480`** pour Volet A `A3.3` (`N ≥ 359`) et **`N = 160`** (ou `128 / 200`) pour Volet B `B4` (`N ≥ 129`).

---

## 6. Fiche de blocage résiduelle (format strict 5 sections, prête pour `reports/sprint_20_blockers.md`)

### Mur résiduel post-`T13b` — `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` (Volet B) & élimination boîte noire de `Poly = 0` (`k ≥ 2`)

- **Sous-problème visé** : Après formalisation de `LockCJointRadicalV2.lean` (Volet B) + `LockCEoThreeFourTight.lean` (Volet A), le résidu sur `P.α = 1 ∧ ω(d) = 3` en Volet B est strictement réduit à **`q₀ = q_max ∧ e₀ ∈ {1, 2, 3}`**, et à `e₀ = 3` uniquement **`1 < g_unram ∧ e₂ ∈ {1, 2}`** ; en parallèle, élimination du lieu exceptionnel `Poly = 0` de `JointRadicalBoundStmt` pour `k ≥ 2`.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. Socle `LockCOmegaGeThreeTight.lean` (`T12`) + `LockCJointRadicalTight.lean` (`3A–3C`) + `AssemblyStatusV5.lean` — **`[PROUVÉ LEAN]`**.
  2. Sondes Lean `v4.37.0` A–E (`JRB → EffectiveABC`, `drop_q0` `Fin (k - 1)`, `2e₀ + 1 = r·t` composé, `e₀ = 3, g = 7`, `e₀ = 4` Cas A `k ≤ 5` & Cas B `(1, 1)` pur `ℕ`) — **`[PROUVÉ LEAN (sondes A–E)]`**.
  3. Norme cubique `L3.4` (`e₀ = 4` sur `z_std` unique), courbe plane `Fin 2` unifiant `3C` + `e₀ = 3, 3 ≤ e₂` (`N = 160`), Cas B2/B3 (`e₀ = 4`) & compression `A3` (`M₄₈₀`, `IsLockCOmegaThreeCapturedV3`) — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** :
  1. **Mur LP sur `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : dans le polytope linéaire de `T12.3 + drop_q0` (`x + y ≥ 1/3`, `(2e₁ - 1)x + (2e₂ - 1)y ≤ 1`, `0 ≤ x ≤ y ≤ 1`), la marge minimale est `≤ 0` (atteinte au bord `(x, y) = (0, 1/3)` pour `e₂ = 2` et `(0, 1/2)` pour `e₂ = 1`) — aucune combinaison linéaire de `T12.3` et `JointRadicalBound` sur `d` seul ne peut clore `e₂ ∈ {1, 2}` sans équation supplémentaire sur `P.v` ou `g_unram`.
  2. **Mur qualité `abc = 1` en Volet A sur `e₀ = 4` Cas B (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `(e₁ = 2, e₂ = 2)` (`q₁ ≈ q₂ ≈ q₀^(1/2)`) et `(2 ≤ e₁, e₂ = 1, q₀ ∣ σ(q₂²), q₁ ∣ σ(q₂²))` (`q₁ ≈ q₀^(1/(2e₁)), q₂ ≈ q₀^((4e₁ - 1)/(4e₁))`) saturent toutes les bornes `EffectiveABC` mono-équation (en revanche **100 % fermés en Volet B par `B3`** !).
  3. **Mur boîte noire `Poly = 0` pour `k ≥ 2` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `L5.1` (`(1, 2^m - 1, 2^m)` répété à `η = 1/4`) et `L5.2` (`P ↦ P * Q` avec `Q` `B_k`-invariant nul sur `q_i = 3, e_i = 1`) prouvent que `Poly = 0` ne peut être éliminé en traitant `JointRadicalBoundStmt` comme boîte noire.
- **Tentatives écartées + contre-exemples** :
  - `e₀ = 4` Cas A à `k = 6` (`EffectiveABC` seul) : échoue (`4 + 5 = 9`, exposant net `-9ε < 0`).
  - `e₀ = 4` Cas B `(e₁ = 1, e₂ = 2)` via `T12.3` à `N = 24` : échoue (`Δ = -7/184 ≤ 0`, `N_min = 25` ; remplacé par `abc(Φ₃(q₀))` valide dès `N_min = 11`).
  - `e₀ = 4` Cas B `(e₁ ≥ 2, e₂ = 1)` `B⁴ > q₀⁵` sans contrainte couplée `σ(q₂²) = q₁ᵃ q₀` : réfuté par le témoin Pell premier `(3, 1321442641, 2288805793)`.
  - `e₀ = 3, (7 ≤ e₁, e₂ = 3)` en Volet A à `N ≤ 358` : réfuté à `N = 300` (`2683240 < 2718030`, seuil exact `N_min = 359`).
  - `2e₀ + 1 = r · t` avec `r = 2` ou `t = 2` : échoue Cas 1 pour tout `η > 0` (`-2η < 0`).
  - Évitement de `Poly = 0` via les sommets `{0, 1}^k` / symétries `B_k` : réfuté (contre-exemples `B_k`-invariants `Maynard–Tao`, `Pell`, `Q = ∏ (27 X_i - 1)(27(1 - X_i) - 1)`).
- **Action suivante proposée** :
  1. **Track A (Sprint 21)** : formaliser directement **`strategy/Strategy/Proofs/LockCJointRadicalV2.lean`** (Passe 1 Blocs 0–3.3 ~480 l. depuis Sondes A–C déjà vertes, puis Passe 2 Blocs 3.4–5 ~460 l.), puis **`strategy/Strategy/Proofs/LockCEoThreeFourTight.lean`** (Volet A 0 `Poly = 0`) et consolider **`AssemblyStatusV6.lean`** (Volet B sous `hJ` seul, plafond abaissé à **`e₀ ≤ 3`**, courbe plane `Fin 2` unique `Poly_plane`).
  2. **Track B (prochaine exploration après transfert `T13b`)** : exploiter `P.v` (type Goormaghtigh / `LockCOmegaTwoComplete`) ou la factorisation cyclotomique de `g_unram` sur **`e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}`**, ou inspecter `external/bridges/CheckHigherABC.lean` pour déterminer si `P(0,…,0) ≠ 0` (ou une borne sur `deg P`) est extractible de la preuve `openai/math` de `jointRadicalBound`.
