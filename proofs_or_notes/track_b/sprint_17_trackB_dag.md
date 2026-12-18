# DAG Track B — Sprint 17 (Cycle 43) : **T10 (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`)**

- **Date** : `2026-12-18` (Sprint 17 / Cycle 43 — Voie exploratoire parallèle Track B, lecture seule sur `.lean`, `.lake/`, `PROGRESS.md` et `state/backlog.md`)
- **Piste cible** : **T10 — Fermeture complète 100 % sous *abc* de la strate `P.α = 1 ∧ omega P.index = 2`** (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`), distincte de **T9** (`LockCOmegaGeThreeDeep.lean`, Passe 2 active sur Track A au Sprint 17)
- **Statut global** :
  - Chaîne déductive (6 maillons, `Thm 1–11`) : **`[ESQUISSE COMPLÈTE]`**
  - Batterie Python/SymPy/Fraction 100 % exacte (zéro `float`) : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`sprint_16_trackB_t10_falsify.py` `0.27 s` + `sprint_17_trackB_t10_full_verify.py` `0.05 s`, `exit 0`)
  - Sondes Lean `v4.37.0` (`lake env lean --stdin -DwarningAsError=true`, **0 `sorry`**, **`[propext, Classical.choice, Quot.sound]`**) : **`[PROUVÉ LEAN (sondes A–F, 6/6 VERTES)]`** (`sprint_16_trackB_t10_lean_probes.py` `31.28 s` + `sprint_17_trackB_t10_lean_probes.py` `29.85 s`)
  - Fichier cible `strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean` : **PRÊT À FORMALISER PAR TRACK A AU SPRINT 18** en 2 passes atomiques (`~730 l. + ~670 l.`), **`0 instance`** (`IMP-06`), strict anti-`IMP-04`/`IMP-11`/`IMP-12`.
  - Conjectures globales (`no_odd_perfect`, strates résiduelles hors `ω(d) = 2`) : **`[CONJECTURE / NON PROUVÉ]`**.

---

## 1. Percée mathématique & bilan par rapport à T8 (`LockCOmegaTwoDeep.lean`)

Dans `strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean` (`T8`, `[PROUVÉ LEAN]`), toute la strate `P.α = 1 ∧ omega P.index = 2` avait été fermée sous *abc* (`ε = 1 / 24`) **à l'exception exacte des deux survivants hyper-rigides `S1` (`e₀ = 1`) et `S2` (`e₀ = 2`)** regroupés dans `@[expose] def IsLockCOmegaTwoSurvivorS1S2`.

**T10 (`LockCOmegaTwoComplete.lean`) élimine complètement `S1` et `S2` sous *abc***, fermant **100 % de la strate `P.α = 1 ∧ omega P.index = 2`** (zéro survivant résiduel, zéro borne auxiliaire sur `P.s`, `g`, `e₀`, `R`, `S` ou `M`) :

1. **Mécanisme Goormaghtigh + Nagell–Ljunggren (`Thm 2–3`)** : dans la partition canonique `P.v.primeFactors = W_v ⊔ S_v` (où `W_v` regroupe les premiers `r ∣ P.v` tels que `q₀ ∣ σ(r^(2e_r))`), chaque `r ∈ S_v` vérifie `σ(r^(2e_r)) = q₁^(c_r)` avec `c_r` impair (`13 ≤ q₁` tue `c_r` pair via `no_sq_sigma_prime_pow_even_of_prime_ge_five` et `sq_sigma_three_pow_even_iff`).
   - Si `∃ r ∈ S_v, 3 ≤ c_r` : `nagell_ljunggren_sigma_abc_bound` (`[PROUVÉ LEAN]`) borne `q₁ < M₀^9` et `r^(2e_r+1) < M₀^14`.
   - Si `∀ r ∈ S_v, c_r = 1` et `4 ≤ S_v.card` : par injectivité de `r ↦ 2 e_r + 1` (premiers impairs distincts), le principe des tiroirs fournit `n₂ < n₁` avec `7 ≤ n₂` et `11 ≤ n₁`, et **`goormaghtigh_prime_abc_bound`** (`r₂^{n₂}(r₁ - 1) + (r₂ - r₁) = r₁^{n₁}(r₂ - 1)`, `ε = 1 / 24`, compilé en Sonde B) donne `q₁^13 < K(1/24)^48`, donc `q₁ < M₀^4 ≤ M₀^9`.
   - Dans les deux cas (`K(1/24) < M₀`, `4 ≤ M₀` via `3 < K(1/24)`), on obtient uniformément `q₁ < M₀^9`, `v₀ ≤ (M₀^14)^(M₀^14)` et `D := ∑_{r ∈ S_v} c_r ≤ M₀^28`.
2. **Fermeture 100 % de `S1` (`e₀ = 1`, `Thm 4`)** : `24 ≤ omega P.v` et `W_v.card = 1` (`W_v = {r*}`) forcent `23 ≤ S_v.card`, activant inconditionnellement `Thm 3`.
   - Si `e* = 1` : une identité 100 % `ℕ` indépendante de `t` (`Δ * q₁^t + 1 = (q₁ - 1) M`, `Δ ≥ 1`, compilée en Sonde D) donne `q₀ < 2 v₀^2 (q₁ - 1) (2 v₀ + 1)`.
   - Si `2 ≤ e*` : l'équation `7 + (2 q₀ + 1)^2 = 8 v₀^2 r*^(2e*)` (`Coprime 7 ((2 q₀ + 1)^2)` direct depuis `¬(7 ∣ n)`, compilée en Sonde D) à `ε = 1 / 24` donne `q₀ < M₀^3 * (14 v₀)^3`.
   - Unification : `q₀ < M₀^9 * (14 * B_v₀)^3` et `n < 2 * q₀^7`.
3. **Fermeture 100 % de `S2` (`e₀ = 2`, `Thm 5–6`)** : `1 ≤ W_v.card ≤ 3`, `169 < q₀`, `5, 7, 11 ∤ n`, `13 ∤ P.v`.
   - **Cas 1 (`∃ r ∈ W_v, r^4 < q₀`)** : `s2_small_w_prime_abc_bound` (`q₀^5 + (q₀ - 2) = 2(q₀ - 1) P.v^2`, `ε = 1 / 24`, compilé en Sonde C) donne `q₀^5 < 3^25 K(1/24)^96`, soit `q₀ < 3^5 * M₀^20`.
   - **Cas 2 (`∀ r ∈ W_v, q₀ ≤ r^4`)** : `R := W_v.min'` vérifie **`17 ≤ R`**, d'où la borne 100 % `ℕ` **`q₀ < 2^16 * q₁^(4 * D + 4)`** (compilée en Sonde E).
     - **Cas 2a (`(∃ r ∈ S_v, 3 ≤ c_r) ∨ 4 ≤ S_v.card`)** : `Thm 3` donne immédiatement `q₀ < 2^16 * (M₀^9)^(4 * M₀^28 + 4)`.
     - **Cas 2b (`(∀ r ∈ S_v, c_r = 1) ∧ S_v.card ≤ 3`)** : `omega P.v ≤ 6 < 24` élimine `¬(3 ∣ n)` dans `s2_structure`, forçant `3 ∣ P.v`, puis `3 ∈ S_v` (car `3^4 = 81 < 169 < q₀`), `q₁ < 2 * 3^(2 e₃)`, `D ≤ 3`, d'où `q₀ < 2^32 * 3^(32 e₃)`. La coupe **`M = 40, ε = 1 / 239`** (compilée en **6.30 s** en Sonde F, `240 = 40 * 6`, `5 * 239 - 199 * 6 = 1`, zéro `1 ≤ K(1/239)`) donne :
       - Côté A (`3^(40 e₃) < q₀`) : `q₀ < 2^160` (`≤ 3^240 * M₂₃₉^239` car `1 ≤ M₂₃₉`) ;
       - Côté B (`q₀ ≤ 3^(40 e₃)`) : `q₀ < 3^240 * K(1/239)^239 < 3^240 * M₂₃₉^239`.
   - Conclusion S2 : `n < 2 * q₀^13`.
4. **Borne unique S1 + S2 & élimination totale de `ω(d) = 2` (`Thm 7–10`)** :
   - Pour tout `M₀ ≥ 4` et `M₂₃₉ ≥ 1`, **une unique borne explicite** absorbe simultanément S1 et toutes les branches de S2 :
     $$B_{\mathrm{s1s2}}(M_0, M_{239}) := 2 \cdot \left(\max\left(2^{16} \cdot (M_0^9)^{4 M_0^{28} + 4},\; 3^{240} \cdot M_{239}^{239}\right)\right)^{13}.$$
   - Conséquence immédiate (`Thm 8`) : `{n | Odd n ∧ Nat.Perfect n ∧ ∃ P, P.α = 1 ∧ omega P.index = 2}.Finite` sous **`EffectiveABC`**, **`ABC`**, **`NTermABC`** et **`BakerExplicitABC`**.
   - Réductions anti-`IMP-12` (`Thm 9` & `Thm 10`) : suppression **totale** de `hResC_omega2_s1` et `hResC_omega2_s2` dans `LockCOmegaTwoDeep`, et suppression **totale** de `hResC_omega2` dans `AssemblyStatusV3` (passant de 7 à **6 verrous résiduels**).

---

## 2. Chaîne déductive détaillée des 6 maillons (`[ESQUISSE COMPLÈTE]`)

### Maillon 1 — Partition canonique `v = v₀ * w` (`Thm 1 : alpha_one_omega_two_survivor_v_partition`)
- **Hypothèses** : `Odd n`, `Nat.Perfect n`, `P.α = 1`, `omega P.index = 2`, `P.index.primeFactors = {q₁, q₀}`, `q₁ < q₀`, `q₀ ∈ P.m.primeFactors`, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, `σ 1 (q₁ ^ (2 * e₁)) = q₀`, `e₀ = 1 ∨ e₀ = 2`.
- **Définitions canoniques (zéro `Classical.choose`)** :
  - `W_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r)))`
  - `S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r))))`
  - `v₀ := ∏ r ∈ S_v, r ^ P.v.factorization r`, `w := ∏ r ∈ W_v, r ^ P.v.factorization r`
  - `c_fn r := (σ 1 (r ^ (2 * P.v.factorization r))).factorization q₁`
  - `D := ∑ r ∈ S_v, c_fn r`, `t := 2 * e₁ - D`
- **Astuce clé vérifiée** :
  - Depuis `s1_structure` / `s2_structure`, on a `P.s = 1`, `P.index.factorization q₁ = 2 * e₁`, `P.index.factorization q₀ = 2 * e₀`, d'où `P.u ^ 2 = P.index = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀)`. En comparant `P.index.factorization q = 2 * P.u.factorization q` et `P.m.factorization q = P.u.factorization q + P.v.factorization q`, on obtient en 5 lignes **`¬(q₁ ∣ P.v) ∧ ¬(q₀ ∣ P.v)`**, puis **`∀ r ∈ P.v.primeFactors, P.m.factorization r = P.v.factorization r`** (`P.u.primeFactors = {q₁, q₀}`).
  - Puisque `13 ≤ q₁` (`q₁ ≠ 11`), `no_sq_sigma_prime_pow_even_of_prime_ge_five` + `sq_sigma_three_pow_even_iff` éliminent tout exposant pair `c_fn r` (y compris pour `r = 3`).
  - `169 < q₀` suit immédiatement de `13 ^ 2 ≤ q₁ ^ (2 * e₁) < σ 1 (q₁ ^ (2 * e₁)) = q₀`.
- **Cas limites vérifiés** : `S_v = ∅` (`D = 0, v₀ = 1, t = 2 * e₁`), `t = 0` (`D = 2 * e₁`), `1 ≤ W_v.card ≤ 2 * e₀ - 1` (en S1 : `W_v.card = 1` et `23 ≤ S_v.card`).

### Maillon 2 — Goormaghtigh 3-termes & Bornes `(q₁, v₀, D)` (`Thm 2–3`)
- **`Thm 2` (`goormaghtigh_prime_abc_bound`)** : `[PROUVÉ LEAN — Sonde B, 7.04 s]`.
  - Identité : `r₂ ^ n₂ * (r₁ - 1) + (r₂ - r₁) = r₁ ^ n₁ * (r₂ - 1)`, réduction par `G = gcd(A, B) ≤ r₂ - r₁ < r₂ - 1`, d'où `q₁ < C / G = c`, `rad(a * b * c) < r₁ ^ 2 * r₂ ^ 3`, `rad ^ 10 < q₁ ^ 7` (`r₁^10 < q₁`, `r₂^6 < q₁`), et *abc* à `ε = 1 / 24` donne **`r₁ < r₂ ∧ q₁ ^ 13 < K (1 / 24) ^ 48`**.
- **`Thm 3` (`sv_large_or_cube_bounds_q1_v0_D`)** : `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT (Test A)]`.
  - `three_lt_K_one_twentyfourth_lc2c` (`3 + 125 = 128`) + `K (1 / 24) < M₀` ⇒ **`4 ≤ M₀`** (zéro hypothèse implicite `1 ≤ K`).
  - Si `∃ r ∈ S_v, 3 ≤ c r` : `nagell_ljunggren_sigma_abc_bound` donne `q₁ < M₀ ^ 9`.
  - Sinon (`∀ r ∈ S_v, c r = 1` et `4 ≤ S_v.card`) : `f r := 2 * e r + 1` est injective (`sigma_even_strictMono_base_lc2c`) dans les premiers impairs (`prime_of_sigma_prime_pow_prime_lc2c`). Sur `I := S_v.image f`, `I.filter (¬ (7 ≤ ·)) ⊆ {3, 5}` (card `≤ 2`), donc par `Finset.card_filter_add_card_filter_not`, `J := I.filter (7 ≤ ·)` a card `≥ 2`. Posant `n₂ := J.min'`, `n₁ := J.max'`, on a `7 ≤ n₂ < n₁` et `11 ≤ n₁` (`8, 9, 10` composés). `Thm 2` donne `q₁ ^ 13 < M₀ ^ 48 < (M₀ ^ 4) ^ 13 ≤ (M₀ ^ 9) ^ 13` ⇒ `q₁ < M₀ ^ 9`.
  - Pour tout `r ∈ S_v` :
    - si `c r = 1` : `r ^ (2 * e r) < q₁ < M₀ ^ 9 ≤ M₀ ^ 14` et `c r = 1 < M₀ ^ 14` ;
    - si `3 ≤ c r` : `nagell_ljunggren_sigma_abc_bound` donne `(r ^ (2 * e r + 1)) ^ 2 < M₀ ^ 27 < (M₀ ^ 14) ^ 2` ⇒ `r ^ (2 * e r) < r ^ (2 * e r + 1) < M₀ ^ 14`, et `c r < 2 ^ (c r) ≤ q₁ ^ (c r) = σ(r^(2e_r)) < r ^ (2 * e r + 1) < M₀ ^ 14`.
  - `S_v ⊆ Finset.range (M₀ ^ 14)` ⇒ `S_v.card ≤ M₀ ^ 14` ⇒ **`v₀ ≤ (M₀ ^ 14) ^ (M₀ ^ 14)`** et **`D ≤ M₀ ^ 28`**.

### Maillon 3 — Fermeture complète S1 (`Thm 4 : s1_effective_abc_bound`)
- `W_v.card = 1` (`W_v = {r*}`), `23 ≤ S_v.card` ⇒ `Thm 3` s'applique inconditionnellement (`q₁ < M₀ ^ 9`, `v₀ ≤ B_v₀ := (M₀ ^ 14) ^ (M₀ ^ 14)`).
- **Branche `e* = 1`** (`s1_e_star_eq_one_nat_bound`, `[PROUVÉ LEAN — Sonde D, 100 % ℕ]`) :
  - `2 * v₀ ^ 2 * r* ^ 2 = q₀ ^ 2 + q₀ + 2`, `r* ^ 2 + r* + 1 = q₀ * q₁ ^ t`, `q₀ = σ 1 (q₁ ^ (D + t))` ⇒ **`q₀ < 2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1)`** (valable pour `t = 0` et `t ≥ 1`, sans `0 < r*` ni `3 ≤ q₀` supplémentaires car la branche `2 v₀^2 + 2 < q₀` implique déjà `5 ≤ q₀`).
  - Majoration : `2 * v₀ ^ 2 * (q₁ - 1) * (2 * v₀ + 1) ≤ 6 * v₀ ^ 3 * (q₁ - 1) < M₀ ^ 9 * (14 * B_v₀) ^ 3`.
- **Branche `2 ≤ e*`** (`s1_e_star_ge_two_abc_bound`, `[PROUVÉ LEAN — Sonde D]`) :
  - `7 + (2 * q₀ + 1) ^ 2 = 8 * v₀ ^ 2 * r* ^ (2 * e*) = c`, `Nat.Coprime 7 ((2 * q₀ + 1) ^ 2)` immédiat via `¬ (7 ∣ P.v)` (depuis `¬ (7 ∣ n)` de `s1_structure`).
  - `rad ^ 4 < (14 * v₀) ^ 4 * c ^ 3` ; *abc* à `ε = 1 / 24` donne `q₀ ^ 42 < c ^ 21 < K (1 / 24) ^ 96 * (14 * v₀) ^ 100 < (M₀ ^ 3 * (14 * v₀) ^ 3) ^ 42` ⇒ **`q₀ < M₀ ^ 3 * (14 * v₀) ^ 3 ≤ M₀ ^ 9 * (14 * B_v₀) ^ 3`**.
- **Borne sur `n`** : `P.u ^ 2 = q₁ ^ (2 * e₁) * q₀ ^ 2 < q₀ ^ 3`, `P.p < 2 * q₀ ^ 2`, `2 * P.v ^ 2 < 2 * q₀ ^ 2` ⇒ **`n < 2 * q₀ ^ 7`**.

### Maillon 4 — Fermeture complète S2 (`Thm 5–6 : s2_small_w_prime_abc_bound`, `s2_effective_abc_bound`)
- **Cas 1 (`∃ r ∈ W_v, r ^ 4 < q₀`)** : `Thm 5` (`[PROUVÉ LEAN — Sonde C, 9.01 s]`) donne `q₀ ^ 5 < 3 ^ 25 * K (1 / 24) ^ 96 < (3 ^ 5 * M₀ ^ 20) ^ 5` ⇒ `q₀ < 3 ^ 5 * M₀ ^ 20 ≤ 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)` (car `4 ≤ M₀` ⇒ `3 ^ 5 * M₀ ^ 20 ≤ M₀ ^ 25 ≤ (M₀ ^ 9) ^ 3`).
- **Cas 2 (`∀ r ∈ W_v, q₀ ≤ r ^ 4`)** :
  - `R := W_v.min' hW_ne` est premier impair dans `P.v.primeFactors` ; `169 < q₀ ≤ R ^ 4` exclut `R = 3` (`3 ^ 4 = 81 < 169`), et `¬(5, 7, 11 ∣ n) ∧ ¬(13 ∣ P.v)` donne **`17 ≤ R`**.
  - `s2_large_w_primes_nat_bound` (`[PROUVÉ LEAN — Sonde E, 14.62 s, 100 % ℕ]`) prouve **`q₀ < 2 ^ 16 * q₁ ^ (4 * D + 4)`** via `3 * R ^ 3 ≤ 4 * (R - 1) ^ 3`, `2 * R ^ 3 ≤ 3 * (R - 1) ^ 3`, `Δ ≥ 1`, `q₀ < q₁ ^ (D + 1) * M` et split `M ≤ 3` vs `4 ≤ M`.
  - **Cas 2a (`(∃ r ∈ S_v, 3 ≤ c_fn r) ∨ 4 ≤ S_v.card`)** : `Thm 3` ⇒ `q₀ < 2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)`.
  - **Cas 2b (`(∀ r ∈ S_v, c_fn r = 1) ∧ S_v.card ≤ 3`)** :
    - `omega P.v = S_v.card + W_v.card ≤ 6 < 24` élimine `¬ (3 ∣ n)` dans `s2_structure` ⇒ `3 ∣ P.v`, puis `3 ∉ W_v` (`81 < 169 < q₀`) ⇒ **`3 ∈ S_v`**, `1 ≤ e₃ := P.v.factorization 3`, `σ 1 (3 ^ (2 * e₃)) = q₁`, `q₁ < 2 * 3 ^ (2 * e₃)`, `D = S_v.card ≤ 3`, donc `q₀ < 2 ^ 32 * 3 ^ (32 * e₃)`.
    - `s2_case2b_three_in_sv_abc_bound` (`[PROUVÉ LEAN — Sonde F, 6.30 s, M = 40, ε = 1 / 239]`) prouve **`q₀ < max (2 ^ 160) (3 ^ 240 * M₂₃₉ ^ 239)`** ; comme `0 < K (1 / 239) < M₂₃₉` force `1 ≤ M₂₃₉` et `2 ^ 160 = 4 ^ 80 < 27 ^ 80 = 3 ^ 240`, cela se simplifie en **`q₀ < 3 ^ 240 * M₂₃₉ ^ 239`** (zéro `1 ≤ K (1 / 239)` requis !).
- **Borne sur `n`** : `P.u ^ 2 = q₁ ^ (2 * e₁) * q₀ ^ 4 < q₀ ^ 5`, `P.p < 2 * q₀ ^ 4`, `2 * P.v ^ 2 < 2 * q₀ ^ 4` ⇒ **`n < 2 * q₀ ^ 13`**.

### Maillon 5 — Unification S1 + S2, Finitude 4-variantes & Réductions anti-`IMP-12` (`Thm 7–10`)
- **`Thm 7` (`s1_s2_unified_effective_abc_bound`)** : pour `4 ≤ M₀`, `14 ^ 3 = 2744 ≤ 65536 = 2 ^ 16` et `9 + 42 * M₀ ^ 14 ≤ 36 + 36 * M₀ ^ 28 = 9 * (4 * M₀ ^ 28 + 4)` (car `42 ≤ 36 * 4 ≤ 36 * M₀ ^ 14`), donc la borne de `S1` est absorbée dans `2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)` et `2 * q₀ ^ 7 ≤ 2 * q₀ ^ 13`, donnant l'unique borne :
  `n < 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13`.
- **`Thm 8` (`alpha_one_omega_two_complete_finite_of_abc`)** : combine `alpha_one_omega_two_radical_bound_or_s1_s2`, `bounded_radical_index_odd_perfect_effective_bound` et `Thm 7` (`B := max B_rad B_s1s2`) sur les 4 variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`).
- **`Thm 9` (`no_odd_perfect_of_effective_abc_and_lock_c_omega2_complete`)** : se branche sur `no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep` en déchargeant **100 % de `hResC_omega2_s1` ET `hResC_omega2_s2`** via `Thm 7` + `hBelow` (unique borne `B`, anti-`IMP-12`).
- **`Thm 10` (`no_odd_perfect_of_effective_abc_and_locks_v3_no_omega2`)** : se branche sur `no_odd_perfect_of_effective_abc_and_locks_v3` (`AssemblyStatusV3.lean`) avec `hR_M₀ : M₀ ^ 9 ≤ R`, `hM₂₃₉` et `hB_s1s2`, déchargeant **100 % de `hResC_omega2`** (via `alpha_one_omega_two_radical_bound_or_s1_s2` + `Thm 7` + `hBelow`), ramenant `AssemblyStatusV3` de 7 à **6 verrous résiduels**.

### Maillon 6 — Filtre anti-*spoof* & témoins de bord (`Thm 11 : descartesSpoof_lock_c_omega_two_complete_filter`)
- 100 % symbolique (`IMP-04`, zéro `decide` sur grands entiers) : `descartesSpoof` (`198585576189`, `omega 819 = 3 ≠ 2`, `¬ Prime 22021`, `¬(22021 ∣ σ(q^2))`), témoins Goormaghtigh `31` et **`90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90`** (via `one_add_pred_mul_sigma_one_prime_pow`), frontière `c_r = 2` (`σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 < 13`), bords `q₀ = 2`, et frontière `R = 3` vs `R = 17`.

---

## 3. Pièges et contre-exemples filtrés avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

| # | Affirmation / Tactique candidate | Statut | Contre-exemple / Mur exact | Correctif intégré au DAG |
| :-: | :--- | :---: | :--- | :--- |
| **1** | `σ 1 (90 ^ 2) = 8191` comme témoin Goormaghtigh | `[RÉFUTÉ + CONTRE-EXEMPLE]` | `90 = 2 · 3² · 5` est composé, donc `σ 1 (90²) = 7 · 121 · 31 = 26257 ≠ 8191` ! | Utiliser **`90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90`** (prouvé symboliquement par `one_add_pred_mul_sigma_one_prime_pow`). |
| **2** | Goormaghtigh 3-termes pour `3 ≤ S_v.card` ou `(n₁, n₂) ∈ {(5,3), (7,5), (9,5)}` | `[RÉFUTÉ + CONTRE-EXEMPLE]` | Triplets `{3, 5, 7}` (max `< 11`) et `{3, 5, p}` (1 seul premier `≥ 7`) ; `E(5,3) = 2`, `E(7,5) = 13/12`, `E(9,5) = 1`. | Exiger **`4 ≤ S_v.card`** (toujours vrai en S1 car `≥ 23`, et en S2 Cas 2a) et `7 ≤ n₂ < n₁ ∧ 11 ≤ n₁` (`E(11,7)·25/24 = 35/48 < 1`). |
| **3** | `v₀ * r* < q₀` et `v < q₀ ^ 2` sans `3 ≤ q₀` | `[RÉFUTÉ + CONTRE-EXEMPLE]` | À `q₀ = 2` : `2·2² = 8 = 2²+2+2` (`v₀r* = q₀`) et `2·4² = 32 = 2⁴+2³+2²+2+2` (`v = q₀²`). | Exiger `3 ≤ q₀` (automatique via `169 < q₀` en S1/S2 ; en Sonde D Branche 2, `2 v₀² + 2 < q₀` implique `5 ≤ q₀`). |
| **4** | `Nat.Coprime 7 ((2 q₀ + 1)^2)` sans `¬(7 ∣ P.v)` | `[RÉFUTÉ + CONTRE-EXEMPLE]` | À `q₀ = 3` : `2·3 + 1 = 7`, `gcd(7, 49) = 7 ≠ 1` (`7 + 7² = 56 = 8·7`). | Déduire directement de `¬(7 ∣ P.v)` (lui-même de `¬(7 ∣ n)` dans `s1_structure`). |
| **5** | `3 R^3 ≤ 4 (R - 1)^3` et `2 R^3 ≤ 3 (R - 1)^3` pour `R = 3` ou `R ≤ 10` | `[RÉFUTÉ + CONTRE-EXEMPLE]` | Échoue jusqu'à **`R = 10`** (`3000 > 2916`) pour `3/4` et **`R = 7`** (`686 > 648`) pour `2/3` (`R = 3` échoue même `8/5` : `81 > 64`, `54 > 40`). | Seuil exact `11 ≤ R` ; en S2 Cas 2, **`17 ≤ R`** est prouvé en 5 lignes (`81 < 169 < q₀`, `¬(5,7,11 ∣ n)`, `¬(13 ∣ P.v)`). |
| **6** | `s2_large_w_primes_nat_bound` sans `q₁.Prime` | `[RÉFUTÉ + CONTRE-EXEMPLE]` | Pour `q₁ = 15` (composé), `σ 1 (15 ^ 1) = 24`, mais `1 + 14 · 24 = 337 ≠ 225 = 15²`. | Inclure `hq₁_prime : q₁.Prime` (déjà vérifié en Sonde E). |
| **7** | `push_cast` sur `((3 ^ 240 * M₂₃₉ ^ 239 : ℕ) : ℝ)` en Lean `v4.37.0` | **Piège `IMP-04` (capté Sonde F)** | `push_cast` déplie `3 ^ 240` en littéral décimal de 115 chiffres ! | Utiliser **`rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]`** (0 expansion, Sonde F compile en `6.30 s`). |
| **8** | `push_neg` et `three_lt_K_one_twentyfourth_lc2` | **Pièges Lean `v4.37.0` (captés Sondes A/D–F)** | `push_neg` est déprécié (`-DwarningAsError=true` échoue) ; `three_lt_K_one_twentyfourth_lc2` est `private` dans `LockCOmegaTwoDeep`. | Utiliser `Nat.lt_of_not_ge` / `push Not`, et définir `private three_lt_K_one_twentyfourth_lc2c` en Bloc 0. |

---

## 4. Architecture Lean 4 exacte (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`)

### 4.1 Header validé (`Sonde A`, `rc = 0`, `-DwarningAsError=true`, `0 instance` [`IMP-06`])

```lean
module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.AssemblyStatusV3
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
```

### 4.2 Plan 2 passes atomiques (anti-`IMP-11`, `~1 350–1 500 l.` au total)

| Passe | Blocs & contenu exact | Volume estimé | Sondes Lean déjà compilées (`0 sorry`) |
| :---: | :--- | :---: | :--- |
| **Passe 1** (Sprint 18a) | **Bloc 0 (`_lc2c`)** : 12 auxiliaires privés (`m_pos_lc2c`, `index_pos_lc2c`, `odd_of_dvd_odd_lc2c`, `v_odd_lc2c`, `sigma_prime_pow_pos_lc2c`, `prime_pow_lt_sigma_lc2c`, `sigma_one_sq_eq_prod_primeFactors_lc2c`, `sigma_even_strictMono_base_lc2c`, `prime_of_sigma_prime_pow_prime_lc2c`, `pair_eq_of_lt_lc2c`, `three_lt_K_one_twentyfourth_lc2c`, `exists_effective_abc_of_abc_lc2c`)<br>**Bloc 1** : `Thm 1` (`alpha_one_omega_two_survivor_v_partition`), `Thm 2` (`goormaghtigh_prime_abc_bound`), `Thm 3` (`sv_large_or_cube_bounds_q1_v0_D`)<br>**Bloc 2** : `private s1_e_star_eq_one_nat_bound_lc2c`, `private s1_e_star_ge_two_abc_bound_lc2c`, `Thm 4` (`s1_effective_abc_bound`) | **~700–780 l.** | **Sonde A** (Header + 19 symboles)<br>**Sonde B** (`Thm 2`, copier-coller direct)<br>**Sonde D** (2 moteurs Bloc 2, copier-coller direct) |
| **Passe 2** (Sprint 18b) | **Bloc 3** : `private radical_mul_prime_pow_le_lc2c`, `private s2_abc_triple_and_rad_lc2c`, `Thm 5` (`s2_small_w_prime_abc_bound`), `private s2_large_w_primes_nat_bound_lc2c`, `private s2_case2b_three_in_sv_abc_bound_lc2c`, `Thm 6` (`s2_effective_abc_bound`)<br>**Bloc 4** : `Thm 7` (`s1_s2_unified_effective_abc_bound`), `Thm 8` (`alpha_one_omega_two_complete_finite_of_abc`), `Thm 9` (`no_odd_perfect_of_effective_abc_and_lock_c_omega2_complete`), `Thm 10` (`no_odd_perfect_of_effective_abc_and_locks_v3_no_omega2`), `Thm 11` (`descartesSpoof_lock_c_omega_two_complete_filter`) + export `public import Strategy.Proofs.LockCOmegaTwoComplete` dans `strategy/Strategy/Proofs.lean` | **~640–720 l.** | **Sonde C** (`Thm 5`, copier-coller direct)<br>**Sonde E** (moteur S2 Cas 2, copier-coller direct)<br>**Sonde F** (moteur S2 Cas 2b `ε = 1/239`, copier-coller direct) |

### 4.3 Signatures Lean 4 exactes des 11 théorèmes publics (`namespace Strategy.Proofs`)

```lean
-- [Bloc 1 — Thm 1]
theorem alpha_one_omega_two_survivor_v_partition
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2) :
    let e₁ := P.m.factorization q₁
    let e₀ := P.m.factorization q₀
    let W_v := P.v.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r)))
    let S_v := P.v.primeFactors.filter (fun r ↦ ¬ (q₀ ∣ σ 1 (r ^ (2 * P.v.factorization r))))
    let v₀ := ∏ r ∈ S_v, r ^ P.v.factorization r
    let w := ∏ r ∈ W_v, r ^ P.v.factorization r
    let c_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q₁
    let D := ∑ r ∈ S_v, c_fn r
    let t := 2 * e₁ - D
    q₁.Prime ∧ q₀.Prime ∧ Odd q₁ ∧ Odd q₀ ∧ 13 ≤ q₁ ∧ 169 < q₀ ∧
    P.s = 1 ∧ eulerGeneratorCofactor P q₀ = 1 ∧
    P.u ^ 2 = q₁ ^ (2 * e₁) * q₀ ^ (2 * e₀) ∧
    ¬ (q₁ ∣ P.v) ∧ ¬ (q₀ ∣ P.v) ∧
    (∀ r ∈ P.v.primeFactors, P.m.factorization r = P.v.factorization r) ∧
    Disjoint W_v S_v ∧ W_v ∪ S_v = P.v.primeFactors ∧
    0 < v₀ ∧ 0 < w ∧ Odd v₀ ∧ Odd w ∧ P.v = v₀ * w ∧ Nat.Coprime v₀ w ∧
    1 ≤ W_v.card ∧ W_v.card ≤ 2 * e₀ - 1 ∧
    D + t = 2 * e₁ ∧ S_v.card ≤ D ∧
    (∀ r ∈ S_v, r.Prime ∧ Odd r ∧ 1 ≤ P.v.factorization r ∧
      Odd (c_fn r) ∧ 1 ≤ c_fn r ∧ σ 1 (r ^ (2 * P.v.factorization r)) = q₁ ^ c_fn r) ∧
    (∏ r ∈ S_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ D ∧
    (∏ r ∈ W_v, σ 1 (r ^ (2 * P.v.factorization r))) = q₁ ^ t * q₀ ^ (2 * e₀ - 1)

-- [Bloc 1 — Thm 2] (compilé en Sonde B)
theorem goormaghtigh_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr₂_ge3 : 3 ≤ r₂)
    (hn₂ : 7 ≤ n₂) (hn₁ : 11 ≤ n₁) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    r₁ < r₂ ∧ ((q₁ : ℝ) ^ 13 < K (1 / 24) ^ 48)

-- [Bloc 1 — Thm 3]
theorem sv_large_or_cube_bounds_q1_v0_D (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    {q₁ : ℕ} (hq₁ : q₁.Prime) (hq₁_ge3 : 3 ≤ q₁)
    (S_v : Finset ℕ) (e c : ℕ → ℕ)
    (hS : ∀ r ∈ S_v, r.Prime ∧ Odd r ∧ 1 ≤ e r ∧ Odd (c r) ∧ 1 ≤ c r ∧
      σ 1 (r ^ (2 * e r)) = q₁ ^ (c r))
    (hbig : (∃ r ∈ S_v, 3 ≤ c r) ∨ 4 ≤ S_v.card) :
    4 ≤ M₀ ∧ q₁ < M₀ ^ 9 ∧
    (∀ r ∈ S_v, r ^ (2 * e r) < M₀ ^ 14 ∧ c r < M₀ ^ 14) ∧
    S_v.card ≤ M₀ ^ 14 ∧
    (∏ r ∈ S_v, r ^ (e r)) ≤ (M₀ ^ 14) ^ (M₀ ^ 14) ∧
    (∑ r ∈ S_v, c r) ≤ M₀ ^ 28

-- [Bloc 2 — Thm 4]
theorem s1_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 1) :
    let B_v₀ := (M₀ ^ 14) ^ (M₀ ^ 14)
    q₀ < M₀ ^ 9 * (14 * B_v₀) ^ 3 ∧ n < 2 * q₀ ^ 7

-- [Bloc 3 — Thm 5] (compilé en Sonde C)
theorem s2_small_w_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v r f : ℕ} (hq₀_odd : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hv_pos : 0 < v) (h2v2 : 2 * v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrf_dvd : r ^ f ∣ v)
    (hq₀_dvd : q₀ ∣ σ 1 (r ^ (2 * f))) (hr4_lt : r ^ 4 < q₀) :
    ((q₀ : ℝ) ^ 5 < ((9 : ℝ) / 4) ^ 25 * K (1 / 24) ^ 96) ∧
    ((q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96)

-- [Bloc 3 — Thm 6]
theorem s2_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₂₃₉ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2)
    {q₁ q₀ : ℕ} (hpf : P.index.primeFactors = {q₁, q₀}) (hlt : q₁ < q₀)
    (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hc₁ : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀)
    (he₀ : P.m.factorization q₀ = 2) :
    q₀ < max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239) ∧
    n < 2 * q₀ ^ 13

-- [Bloc 4 — Thm 7]
theorem s1_s2_unified_effective_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (M₀ M₂₃₉ : ℕ) (hM₀ : K (1 / 24) < (M₀ : ℝ)) (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hω2 : omega P.index = 2) (hsurv : IsLockCOmegaTwoSurvivorS1S2 P) :
    n < 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13

-- [Bloc 4 — Thm 8]
theorem alpha_one_omega_two_complete_finite_of_abc :
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (ABCConjectureStmt →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (∀ (K : ℕ → ℝ → ℝ), NTermABCConjectureStmt K →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite) ∧
    (BakerExplicitABCStmt →
      (∃ B : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → omega P.index = 2 → n < B) ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        P.α = 1 ∧ omega P.index = 2}.Finite)

-- [Bloc 4 — Thm 9 (Réduction anti-IMP-12 : élimine 100 % hResC_omega2_s1 ET hResC_omega2_s2)]
theorem no_odd_perfect_of_effective_abc_and_lock_c_omega2_complete (K : ℝ → ℝ)
    (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ M₂₃₉ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_sB : ((2187 : ℝ) ^ 6 * K (1 / 6) ^ 72 * ((max S 1 : ℕ) : ℝ) ^ 42) ^ 3 ≤ (B : ℝ))
    (hB_sA : (K (1 / 8) ^ 80 * ((max S 1 : ℕ) : ℝ) ^ 45) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hResB : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 → S < sB) →
      (9 ≤ P.α → ∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 →
        S < sA) → False)
    (hResC_omega_ge3_g1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 → False)
    (hResC_omega_ge3_g_gt1 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → P.p < P.m → R < radical P.index → 3 ≤ omega P.index →
      ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        1 < eulerGeneratorCofactor P q₀ → False)
    (hResC_alpha_ge5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      5 ≤ P.α → P.p ^ P.α < P.m → R < radical P.index → False) :
    OddPerfectTarget

-- [Bloc 4 — Thm 10 (Réduction v3 anti-IMP-12 : élimine 100 % hResC_omega2, 7 → 6 verrous)]
theorem no_odd_perfect_of_effective_abc_and_locks_v3_no_omega2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
    (R S B₁ B_p B₂ M₀ B₀ M₂₃₉ B : ℕ)
    (hB₁_pos : 1 ≤ B₁)
    (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
    (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
    (hB₂_pos : 1 ≤ B₂)
    (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
    (hM₀ : K (1 / 24) < (M₀ : ℝ))
    (hM₂₃₉ : K (1 / 239) < (M₂₃₉ : ℝ))
    (hR_M₀ : M₀ ^ 9 ≤ R)
    (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
    (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
    (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
    (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
    (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
    (hB_omega2 : (B₀ ^ B₀) ^ 6 ≤ B)
    (hB_s1s2 : 2 * (max (2 ^ 16 * (M₀ ^ 9) ^ (4 * M₀ ^ 28 + 4)) (3 ^ 240 * M₂₃₉ ^ 239)) ^ 13 ≤ B)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    -- + les 6 seuls verrous résiduels de `no_odd_perfect_of_effective_abc_and_locks_v3`
    --   (hResB_not3, hResB_alpha5, hResB_alpha_ge17, hResC_omega_ge3_g1,
    --    hResC_omega_ge3_g_gt1, hResC_alpha_ge5 — ZERO `hResC_omega2` !)
    : OddPerfectTarget

-- [Bloc 4 — Thm 11 (Filtre anti-spoof 100 % symbolique anti-IMP-04)]
theorem descartesSpoof_lock_c_omega_two_complete_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    (omega 819 = 3 ∧ omega 819 ≠ 2) ∧
    ¬ Nat.Prime 22021 ∧
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    (σ 1 (5 ^ 2) = 31 ∧ σ 1 (2 ^ 4) = 31 ∧ Nat.Prime 31) ∧
    (90 ^ 2 + 90 + 1 = 8191 ∧ σ 1 (2 ^ 12) = 8191 ∧ Nat.Prime 8191 ∧ ¬ Nat.Prime 90) ∧
    (σ 1 (3 ^ 4) = 11 ^ 2 ∧ 11 < 13) ∧
    (2 * 2 ^ 2 = 2 ^ 2 + 2 + 2 ∧ 2 * (2 ^ 2) ^ 2 = 2 ^ 4 + 2 ^ 3 + 2 ^ 2 + 2 + 2) ∧
    (8 * (3 - 1) ^ 3 < 3 * 3 ^ 3 ∧ 5 * (3 - 1) ^ 3 < 2 * 3 ^ 3 ∧
      3 * 17 ^ 3 ≤ 4 * (17 - 1) ^ 3 ∧ 2 * 17 ^ 3 ≤ 3 * (17 - 1) ^ 3)
```

---

## 5. Batterie complète de tests & benchmarks (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[PROUVÉ LEAN (sondes)]`)

### 5.1 Scripts exacts Python/SymPy/Fraction (zéro `float`, `PYTHONDONTWRITEBYTECODE=1 python3 -B`)

| Script | Temps | Code | Couverture exacte |
| :--- | :---: | :---: | :--- |
| [sprint_16_trackB_t10_falsify.py](../scripts/sprint_16_trackB_t10_falsify.py) | `0.27 s` | `0` | Goormaghtigh 3-termes (`840` paires, table exacte `E(n₁, n₂)`, monotonie `79 650` quadruplets), S1 Pell + scan exhaustif `q₀ ≤ 500 000`, S2 Cas 1/Cas 2/Cas 2b table `(M, ε)` + scan exhaustif `q₀ ≤ 200 000`, `c_r = 2`, `descartesSpoof`, anti-`IMP-04`. |
| [sprint_17_trackB_t10_full_verify.py](../scripts/sprint_17_trackB_t10_full_verify.py) | `0.05 s` | `0` | Pigeonhole `3 060` quadruplets + contre-exemples `{3, 5, 7}` / `{3, 5, p}` ; `2 σ(r^(2e)) < r^(2e+1)` (`450` couples) ; `v₀ ≤ (M₀^14)^(M₀^14)` & `D ≤ M₀^28` ; S1 unification `e* = 1` / `e* ≥ 2` (`2 716` configs, contre-exemple `q₀ = 3`) ; seuil exact `R ≥ 11` (`17 ≤ R`), S2 Cas 2 (`1 621` bords, contre-exemple `q₁ = 15`), S2 Cas 2b `M = 40, ε = 1/239` (sans `1 ≤ K(1/239)`), absorption `2^160 < 3^240` & unification globale `B_s1s2`. |

### 5.2 Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`, **0 `sorry`**)

| Sonde | Script source | Cible Lean compilée | `rc` | Temps | `#print axioms` |
| :---: | :--- | :--- | :---: | :---: | :--- |
| **A** | [sprint_16_trackB_t10_lean_probes.py](../scripts/sprint_16_trackB_t10_lean_probes.py) | Header `module` + `19` symboles publics + visibilité `three_lt_K_one_twentyfourth` | `0` | `7.61 s` | — |
| **B** | [sprint_16_trackB_t10_lean_probes.py](../scripts/sprint_16_trackB_t10_lean_probes.py) | `goormaghtigh_prime_abc_bound` (`Thm 2`) | `0` | `7.04 s` | `[propext, Classical.choice, Quot.sound]` |
| **C** | [sprint_16_trackB_t10_lean_probes.py](../scripts/sprint_16_trackB_t10_lean_probes.py) | `s2_small_w_prime_abc_bound` (`Thm 5`) | `0` | `9.01 s` | `[propext, Classical.choice, Quot.sound]` |
| **D** | [sprint_17_trackB_t10_lean_probes.py](../scripts/sprint_17_trackB_t10_lean_probes.py) | `s1_e_star_eq_one_nat_bound` + `s1_e_star_ge_two_abc_bound` (moteurs Bloc 2) | `0` | `8.93 s` | `[propext, Classical.choice, Quot.sound]` |
| **E** | [sprint_17_trackB_t10_lean_probes.py](../scripts/sprint_17_trackB_t10_lean_probes.py) | `s2_large_w_primes_nat_bound` (moteur S2 Cas 2, 100 % `ℕ`) | `0` | `14.62 s` | `[propext, Classical.choice, Quot.sound]` |
| **F** | [sprint_17_trackB_t10_lean_probes.py](../scripts/sprint_17_trackB_t10_lean_probes.py) | `s2_case2b_three_in_sv_abc_bound` (moteur S2 Cas 2b `M = 40, ε = 1/239`) | `0` | `6.30 s` | `[propext, Classical.choice, Quot.sound]` |

---

## 6. Fiche de statut / blocage prête-à-fusionner (`reports/sprint_17_blockers.md`)

- **Sous-problème visé** : **T10** (`strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean`) — Fermeture complète 100 % sous *abc* de la strate `P.α = 1 ∧ omega P.index = 2` (élimination des deux derniers survivants `S1` et `S2` de `LockCOmegaTwoDeep.lean`) — statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[PROUVÉ LEAN (6/6 sondes A–F)]`** pour T10, et **`[CONJECTURE / NON PROUVÉ]`** pour les 6 verrous résiduels hors `ω(d) = 2`.
- **Chaîne déductive atteinte** :
  1. Socle amont **`[PROUVÉ LEAN]`** : `LockCOmegaTwoDeep.lean` (`T8`, `2 217` l., `IsLockCOmegaTwoSurvivorS1S2` + `11` thms) et `AssemblyStatusV3.lean` (`T7`, `2 058` l.).
  2. Falsification exacte **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : `sprint_16_trackB_t10_falsify.py` (`0.27 s`) + `sprint_17_trackB_t10_full_verify.py` (`0.05 s`), `exit 0`, zéro `float`.
  3. Sondes Lean `v4.37.0` sans `sorry` **`[PROUVÉ LEAN (sondes)]`** : `sprint_16_trackB_t10_lean_probes.py` (Sondes A/B/C, `31.28 s`) + `sprint_17_trackB_t10_lean_probes.py` (Sondes D/E/F, `29.85 s`), tous `-DwarningAsError=true` et `[propext, Classical.choice, Quot.sound]`.
  4. DAG atomique complet livré : `proofs_or_notes/track_b/sprint_17_trackB_dag.md` (`11` théorèmes publics `Thm 1–11`, `0 instance`, 2 passes atomiques).
- **Point de rupture (le « mur »)** :
  - **Aucun mur technique ni mathématique sur T10** (tous les moteurs `S1` et `S2` compilent déjà en sondes Lean `v4.37.0`).
  - **Mur mathématique résiduel global hors T10 (`[CONJECTURE / NON PROUVÉ]`)** : les 6 verrous résiduels restants après élimination totale de `ω(d) = 2` (`hResB_not3`, `hResB_alpha5`, `hResB_alpha_ge17`, `hResC_omega_ge3_g1`, `hResC_omega_ge3_g_gt1`, `hResC_alpha_ge5`, partiellement resserrés par T9 `LockCOmegaGeThreeDeep.lean`).
- **Tentatives écartées (`8` pièges `[RÉFUTÉ + CONTRE-EXEMPLE]` / `IMP-04` filtrés)** : `σ 1 (90²) = 8191` (`26257 ≠ 8191`), Goormaghtigh à `|S_v| = 3` (`{3, 5, 7}`), bord `q₀ = 2` (`2·4² = 32`), `Coprime 7 ((2q₀+1)²)` sans `¬(7 ∣ P.v)` (`q₀ = 3`), seuils `R ≤ 10` (`3000 > 2916`), `s2_large_w_primes_nat_bound` sans `q₁.Prime` (`q₁ = 15`), `push_cast` sur `3^240` (`IMP-04`), et `push_neg` déprécié.
- **Action suivante proposée** :
  - **Track A (Sprint 18, dès clôture de T9 Passe 2)** : ajouter **T10 (`LockCOmegaTwoComplete.lean`)** en **`P1`** dans `state/backlog.md` et formaliser **Passe 1** (`Bloc 0 + Bloc 1 + Bloc 2`, `Thm 1–4`, copier-coller direct des Sondes B et D) puis **Passe 2** (`Bloc 3 + Bloc 4`, `Thm 5–11`, copier-coller direct des Sondes C, E et F + export `Strategy/Proofs.lean`).
  - **Track B (Sprint 18)** : attaquer **T11 (`AssemblyStatusV4.lean`)** consolidant `T8` (`LockCOmegaTwoDeep`) + `T9` (`LockCOmegaGeThreeDeep`) + `T10` (`LockCOmegaTwoComplete`, zéro verrou sur `ω(d) = 2`), ou explorer une attaque ciblée sur les sous-strates résiduelles de `ω(d) = 3` (`e₀ ∈ {1, 2}` / `1 < g_unram`) / Verrou B `α = 5`.
