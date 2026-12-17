# Piste T6 — Axe 4 : Percée inconditionnelle sur le radical (`rad(n)^62 < n^39` — `RadicalRegimeTight.lean`)

> **Statut** : `[DAG VERIFIE COMPUTATIONNELLEMENT — 100 % EXACT, PRET POUR FORMALISATION LEAN 4]`
> **Script de vérification exact** : [`proofs_or_notes/scripts/sprint_07_trackC_t6_verify.py`](../scripts/sprint_07_trackC_t6_verify.py) (`ALL ASSERTIONS PASSED in 0.04s`, arithmétique 100 % exacte `int`/`Fraction`/`sympy`, zéro flottant).
> **Module cible** : `strategy/Strategy/Proofs/RadicalRegimeTight.lean` (`100 % ℕ`, zéro `ℝ`, zéro `sorry`, zéro `instance`, exporté dans `strategy/Strategy/Proofs.lean`).

---

## 1. Résultat phare — Amélioration inconditionnelle de Klurman (2016)

Klurman (2016) — déjà formalisé dans `Strategy/Proofs/LucaPomeranceUpper.lean` (`klurman_odd_perfect_radical_bound`) — établit inconditionnellement pour tout nombre parfait impair $n$ :
$$\operatorname{rad}(n)^{14} < n^9 \qquad \left(\frac{9}{14} \approx 0{,}642857\right).$$

En combinant :
1. le couplage **Brauer (1943)** + **Hagis–McDaniel cubique** (`15 * rad(m) ≤ m`, `21 * rad(m) ≤ m` si `5 ∤ n`, `35 * rad(m) ≤ m` si `3 ∤ n`, `77 * rad(m) ≤ m` si `3 ∤ n ∧ 5 ∤ n`) ;
2. la borne inférieure inconditionnelle Run #3 (`19538715893697 ≤ n`, `no_odd_perfect_below_19538715893697`) ;
3. le verrou B (`alpha_mod_six_eq_five_sylvester_and_roberts` : `α = 5 → p ≥ 13`, et `5 ∣ n → p ≥ 29`) ;
4. l'effondrement complet de la **Branche (H)** et du **Cas C2** de Klurman vers l'exposant **`5/8`** (`rad(n)^8 < n^5`, soit `0,625`), ainsi que le déploiement de la chaîne cyclotomique du **Cas C1** à profondeur $L = 1$ (`19/30`) et profondeur $L = 2$ (**`39/62`**) ;

on obtient **inconditionnellement en arithmétique pure sur `ℕ`** :
- **Intermédiaire (profondeur $L = 1$)** : $\operatorname{rad}(n)^{30} < n^{19}$ (`19/30 ≈ 0,633333`) ;
- **Théorème phare (profondeur $L = 2$)** :
  $$\operatorname{rad}(n)^{62} < n^{39} \qquad \left(\frac{39}{62} \approx 0{,}629032 < \frac{9}{14} \approx 0{,}642857\right) ;$$
- **Extension à tout nombre parfait** (pairs + impairs) :
  $$\operatorname{rad}(n)^{62} < 2^{62} \cdot n^{39} \quad (\text{avec constante exacte } C = 1 \text{ dès que } k \ge 7 \text{ pour les pairs } 2^{k-1}(2^k-1)) ;$$
- **Régime `5 ≤ α`** :
  $$968\,877 \cdot \operatorname{rad}(n)^2 \le n \quad (\text{tous } 5 \le \alpha), \qquad 34\,453\,125 \cdot \operatorname{rad}(n)^2 \le n \quad (9 \le \alpha), \qquad 463\,203\,125 \cdot \operatorname{rad}(n)^2 \le n \quad (3 \nmid n \wedge 5 \le \alpha) ;$$
- **Couplage Zelinsky $P_k(n)$** :
  $$\forall k \ge 1,\quad \big(15 \cdot \operatorname{rad}(n)\big)^{2k-1} < n^k \quad (\text{en particulier } 15^5 \operatorname{rad}(n)^5 < n^3 \text{ via } P_2, \text{ et } 225^6 \operatorname{rad}(n)^{12} < n^7 \text{ via } P_3).$$

> **Mur structurel identifié à profondeur $L = 3$** : la formule générale à profondeur $L$ donne $\operatorname{rad}(n)^{2^{L+4}-2} < n^{5 \cdot 2^{L+1}-1}$ d'exposant $\frac{5}{8} + \frac{1}{8(2^{L+3}-1)}$ ($L=0 \to 9/14$, $L=1 \to 19/30$, $L=2 \to 39/62$, $L=3 \to 79/126$). L'élimination algébrique de $r_L^2 \mid h$ utilise le facteur $2 \cdot (2/3)^{L-1} q^2 > q^2 + q + 2$ : vrai pour $L = 1$ ($2 > 1$) et $L = 2$ ($4/3 > 1$, tout $q \ge 5$), mais **cassé à $L = 3$** ($8/9 < 1$). L'exposant **`39/62`** est donc l'**optimum algébrique exact** de cette méthode élémentaire !

---

## 2. Architecture modulaire & graphe de dépendances (4 blocs atomiques)

### Bloc 0 — Auxiliaires privés (`_rrt`, 100 % `ℕ`)
- Dépendances importées :
  - `Strategy.Proofs.LucaPomeranceUpper` (`alpha_one_klurman_dichotomy`, `even_perfect_radical_sq_lt_eight_mul`, `radical_bounds_of_steuerwald`)
  - `Strategy.Proofs.OmegaSixAndLowerBound` (`no_odd_perfect_below_19538715893697`, `fifteen_mul_radical_m_le`, `radical_m_quotient_lower_bounds_tight` / `brauer_m_div_radical_not_prime`)
  - `Strategy.Proofs.ZelinskyAndRoberts` (`zelinsky_second_prime_pow_five_lt`, `zelinsky_third_prime_pow_six_lt`, `zelinsky_kth_prime_pow_two_mul_sub_one_lt`)
  - `Strategy.Proofs.LockBFactorization` (`alpha_mod_six_eq_five_sylvester_and_roberts`)
- Auxiliaires arithmétiques :
  - `radical_sq_le_p_mul_n_225_rrt` : pour `P.α = 1`, `225 * (radical n) ^ 2 ≤ P.p * n` (et `k_ge_3q_of_brauer_rrt` : si `q ∣ m / rad(m)` avec `m / rad(m)` impair composé, alors `3 * q ≤ m / rad(m)`, donc `3 * q * radical n ≤ P.p * P.m`!).
  - `rad_pow8_lt_n_pow5_of_p_pow4_lt_rrt` : si `A * P.p ^ 4 < B * n` avec `B ≤ A * 225 ^ 4` (ou même `B ≤ A * 9 ^ 4`), alors `(radical n) ^ 8 < n ^ 5`!
  - `rad_pow8_lt_n_pow5_of_p_pow8_lt_rrt` : si `A * P.p ^ 8 < B * n ^ 2` avec `B ≤ A * 225 ^ 8` (ou `9 ^ 8`), alors `(radical n) ^ 8 < n ^ 5`!
  - `rad_pow62_lt_n_pow39_of_rad8_lt_n5_rrt` : si `(radical n) ^ 8 < n ^ 5`, alors `(radical n) ^ 30 < n ^ 19` ET `(radical n) ^ 62 < n ^ 39`! (Car `30/8 = 15/4`, `(rad^8)^15 = rad^120 < n^75 ≤ n^76 = (n^19)^4`, et `(rad^8)^31 = rad^248 < n^155 < n^156 = (n^39)^4`!)

### Bloc 1 — Régime `5 ≤ α`, constantes exactes `k = m / rad(m)` et couplage Zelinsky (`T1–T3`)
1. **`T1` — `radical_sq_bound_of_alpha_ge_five_tight`** :
   Pour tout parfait impair avec `5 ≤ P.α` :
   - `968877 * (radical n) ^ 2 ≤ n` (inconditionnel ! `α = 5 → p ≥ 13`, si `5 ∤ n → k ≥ 21 → 13^3 · 21^2 = 968877`, si `5 ∣ n → p % 7 = 1 ∧ p % 4 = 1 → p ≥ 29 → 29^3 · 15^2 = 5487525` ; `9 ≤ α → min(5^7 · 21^2, 13^7 · 15^2) = 34453125`) ;
   - `9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n` ;
   - `¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n` ;
   - corollaire immédiat : `(radical n) ^ 8 < n ^ 5` (donc `rad(n)^30 < n^19` et `rad(n)^62 < n^39`).
2. **`T2` — `odd_perfect_radical_bounds_of_zelinsky_prime_hierarchy`** :
   Couplage `225 * rad(n)^2 ≤ P.p * n` (`α = 1`) / `968877 * rad(n)^2 ≤ n` (`5 ≤ α`) avec `P_k(n)` (Zelinsky) :
   - si `P.p ≤ P₂(n)` : `15 ^ 5 * (radical n) ^ 5 < n ^ 3` (`759375 * rad^5 < n^3`) ;
   - si `P.p ≤ P₃(n)` : `225 ^ 6 * (radical n) ^ 12 < n ^ 7` (`129746337890625 * rad^12 < n^7`) ;
   - pour tout `k ≥ 1`, si `P.p ≤ nthLargestPrimeFactor n k` : `(15 * radical n) ^ (2 * k - 1) < n ^ k`.
3. **`T3` — `odd_perfect_radical_five_eighths_of_branch_H`** :
   Effondrement complet de la **Branche (H)** de Klurman (`α = 1`, `v_q(m) ≥ 2` ou `v_q(m) = 1 ∧ q ∤ h ∧ ∃ r ≠ q, v_r(m) ≥ 2 ∧ q ∣ σ(r^(2 v_r(m)))`) vers **`(radical n) ^ 8 < n ^ 5`** :
   - `v_q(m) ≥ 2` : `8 * rad(n)^12 < 81 * n^7`, et comme `6561 ≤ 64 * n` (`103 ≤ n`), `(radical n) ^ 8 < n ^ 5` (bonus : `v_q(m) = 2` + Brauer donne `52488 * rad(n)^12 < n^7`, `v_q(m) ≥ 3` donne `64 * rad(n)^18 < 2187 * n^10`) ;
   - `v_q(m) = 1, v_r(m) = 2` + Brauer : `3 * r * rad(n) ≤ P.p * P.m` et `8 * P.p < 27 * r^8`, d'où `648 * (radical n) ^ 8 < n ^ 5` (zéro `N_MIN` !) ;
   - `v_q(m) = 1, v_r(m) ≥ 3` : `2 * f ≤ 3 * (f - 1)` → `512 * (radical n) ^ 18 < 3 ^ 11 * n ^ 11`, et comme `3 ^ 44 < 512 ^ 4 * 19538715893697` (`n₀ = 14 330 302 688 < N_MIN`), `(radical n) ^ 8 < n ^ 5` !

### Bloc 2 — Effondrement complet du Cas C2 vers `5/8` (`T4`)
4. **`T4` — `odd_perfect_radical_five_eighths_of_case_C2`** :
   Pour `P.α = 1`, `v_q(m) = 1`, `q ∤ h`, `r₁ < r₂` distincts de `q` avec `v_{r₁}(m) = v_{r₂}(m) = 1`, `q ∣ r₁²+r₁+1`, `q ∣ r₂²+r₂+1` → **`(radical n) ^ 8 < n ^ 5`** :
   - `q < 17` : `q ∈ {5, 7, 11}` impossibles (`p ≡ 1 [4]`), `q = 3 → p = 13` (`13^4 = 28561 < N_MIN`), `q = 13 → p = 61` (`61^4 = 13845841 < N_MIN`), donc `P.p ^ 4 < n` → `(radical n) ^ 8 < n ^ 5` ;
   - `q ≥ 17` :
     - **(2a)** `r₂² ∣ h ∧ r₁ ∣ h` : impossible (`q³ > 12(q² + q + 2)` pour tout `q ≥ 17`) ;
     - **(2b)** `r₂² ∣ h ∧ r₁ ∤ h` : `p⁴ < 162 * n` (`162 < 9⁴`) → `rad^8 < n^5` ;
     - **(2c)** `r₂ ∤ h` : `p⁴ < 18 * n` → `rad^8 < n^5` ;
     - **(2d)** `r₂ ∣ h ∧ r₂² ∤ h` : comme `r₂ ∣ h` et `v_{r₂}(m) = 1`, `r₂ ∣ P.index`, donc `∃ t ∈ m.primeFactors, t ≠ r₂ ∧ r₂ ∣ σ(t^(2 e_t))` :
       - *(2d-i)* `t = q` : `p * r₂ ∣ q²+q+1` → `2 * p < 5 * q` et `q³ * p < 4 * m²` → `2 * p⁴ < 125 * m²` → `2 * p⁵ < 125 * n` → `rad^8 < n^5` ;
       - *(2d-ii)* `t = r₁` : `q * r₂ ∣ r₁²+r₁+1` → `q² < 3 * r₁²` ; `r₁² ∣ h` impossible (`q³ > 3(q²+q+2)`), et `¬(r₁² ∣ h)` unifié donne `p⁸ < 243 * n²` (`243 < 9⁸`) → `rad^8 < n^5` ;
       - *(2d-iii)* `t ∉ {q, r₁, r₂}` :
         - `e_t ≥ 2` : `4 * rad(n)^28 < 3^15 * n^17` + `3^30 < 16 * 19538715893697` (`n₀ = 12 868 195 755 916 < N_MIN`) → `rad^8 < n^5` ;
         - `e_t = 1` : matrice 3×3 sur `(r₁, t)` mod `h` :
           - `r₁ ∤ h` → `2 * p⁴ < 27 * n` ;
           - `t ∤ h` → `p⁴ < 27 * n` ;
           - `r₁ ∣ h, r₁² ∤ h, t ∣ h, t² ∤ h` → `2 * p⁸ < 729 * n²` ;
           - `r₁ ∣ h, t² ∣ h` → impossible (`2 * q⁵ > 27 * (q²+q+2)²` pour `q ≥ 17`) ;
           - `r₁² ∣ h, t ∣ h` → impossible (`4 * q⁵ > 27 * (q²+q+2)²` pour `q ≥ 11`).

### Bloc 3 — Descente Cas C1 (`19/30` et `39/62`), théorèmes globaux & anti-*spoof* (`T5–T9`)
5. **`T5` — `odd_perfect_radical_c1_depth_one_and_two`** :
   Pour `P.α = 1`, `v_q(m) = 1`, `q ∤ h`, `r ≠ q`, `v_r(m) = 1`, `q² ∣ r²+r+1` :
   - **Profondeur 0** (`r ∤ h` ou `r² ∣ h`) : `r² ∣ h` impossible (`2 * r² > 3 * q² > q²+q+2`), `r ∤ h` donne `2 * p⁴ < 9 * n` → `rad^8 < n^5` ;
   - **Profondeur 1** (`r ∣ h, r² ∤ h`, `∃ t ≠ r, r ∣ σ(t^(2 e_t))`) :
     - `t = q` impossible (`4(2r²-r) ≥ 6r² > 9q² > 4(q²+q+1)`) ;
     - `e_t ≥ 2` → `128 * rad^28 < 3^10 * n^17` → `rad^8 < n^5` (`n₀ = 212 817 << N_MIN`) ;
     - `e_t = 1, t² ∣ h` impossible (`2 r t² > 2 q² > q²+q+2`) ;
     - `e_t = 1, t ∤ h` → `2 * p⁴ < 9 * n` → `rad^8 < n^5` ;
     - `e_t = 1, t ∣ h, t² ∤ h` → `4 * p^15 < 729 * n^4` → **`(radical n) ^ 30 < n ^ 19`** (`19/30`), puis descente profondeur 2 (`∃ w ≠ t, t ∣ σ(w^(2 e_w))`) :
       - `w = q` impossible (`4(2 r t² - t) ≥ 6 r t² > 4 r² > 6 q² > 4(q²+q+1)`) ;
       - `w = r` → `q² t ∣ r²+r+1` → `8 * p⁴ < 81 * n` → `rad^8 < n^5` ;
       - `w ∉ {q, r, t}, e_w ≥ 2` → `2^26 * rad^60 < 3^33 * n^37` + `(3^33 / 2^26)^31 < N_MIN^23` → **`(radical n) ^ 62 < n ^ 39`** ;
       - `w ∉ {q, r, t}, e_w = 1` : `w² ∣ h` impossible (`4 q² > 3(q²+q+2)` pour `q ≥ 5`), `w ∤ h` → `4 * p⁴ < 27 * n` → `rad^8 < n^5`, et `w ∣ h, w² ∤ h` → `1024 * p^31 < 3^18 * n^8` → **`(radical n) ^ 62 < n ^ 39`** !
6. **`T6` — `odd_perfect_radical_pow_thirty_lt_pow_nineteen`** :
   `∀ n, Odd n → Nat.Perfect n → (radical n) ^ 30 < n ^ 19`.
7. **`T7` — `odd_perfect_radical_pow_sixty_two_lt_pow_thirty_nine`** :
   `∀ n, Odd n → Nat.Perfect n → (radical n) ^ 62 < n ^ 39` (**percée phare inconditionnelle**).
8. **`T8` — `perfect_radical_pow_sixty_two_lt_all_perfect`** :
   Pour **tout** nombre parfait `n` (pair ou impair) : `(radical n) ^ 62 < 2 ^ 62 * n ^ 39`, et pour tout parfait pair `n = 2^(k-1) * (2^k - 1)` avec `7 ≤ k` : `(radical n) ^ 62 < n ^ 39`.
9. **`T9` — `descartesSpoof_radical_regime_tight_filter`** *(100 % symbolique, preuves factorisées $O(1)$ anti-`IMP-04`)* :
   Vérifie que `spoofFormalBaseProduct descartesSpoof` viole **toutes** les bornes (`19/30`, `39/62`, `2^62 * n^39`, `5/8`, `15^5 * rad^5 < n^3`, `225^6 * rad^12 < n^7`, `968877 * rad^2 ≤ n`) alors que le vrai `radical (spoofValue descartesSpoof).natAbs` les satisfait.

---

## 3. Journal de vérifications pré-formalisation

- **Script Python/SymPy exact** : `PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_07_trackC_t6_verify.py` → exit `0` en `0.04 s` (`100 %` des 4 batteries PASS).
- **Aucun piège résiduel** :
  - `q = 13` dans C2 (2a) échoue (`2197 < 2208`) → traité dans la branche petits `q < 17` (`p = 61`, `61^4 < N_MIN`) ;
  - `q = 3` dans C1 (`w² ∣ h`) échoue (`36 < 42`) → impossible dans C1 car `9 ∤ r² + r + 1` impose `5 ≤ q` ;
  - `e_w ≥ 2` sans Brauer ne suffit pas pour `5/8` à `N_MIN` (`6,86 × 10^15 > 1,95 × 10^13`), mais passe largement pour **`39/62`** (`n₀ << N_MIN`, gap `n^23`) !
