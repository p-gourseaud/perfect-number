# DAG de reprise modulaire — T1a : `OmegaSixRegimes.lean` (Kühnel 1949, Régimes 1–3)

- **Statut** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (100 % validé en arithmétique exacte `int`/`Fraction` dans `proofs_or_notes/scripts/kuhnel_190_verify.py` ; zéro survivant sur les `220` paires exactes de `five_primes_classification_k6`)
- **Objectif** : Débloquer proprement **T1a** après la rotation du Sprint 04 (`reports/sprint_04_blockers.md`) en **ne modifiant plus** `strategy/Strategy/Proofs/OmegaSixBase.lean` (`2 458` l., déjà gelé et compilé vert), mais en créant un **nouveau module dédié** `strategy/Strategy/Proofs/OmegaSixRegimes.lean` découpé en **4 tranches atomiques de `≤ 250` lignes chacune** (`~850` lignes au total), chaque tranche étant compilée isolément par `lake env lean -DwarningAsError=true` avant de passer à la suivante.
- **Cloisonnement** : `module`, `public import Strategy.Proofs.OmegaSixBase` (et `import` privés strictement nécessaires), **zéro `instance`** (`IMP-06`), **zéro `ℝ`**, 100 % sur `ℕ` (et `ZMod` local ou congruence `ℕ` directe sans `maxRecDepth`), suffixe interne `_k6r`.

---

## 1. Post-mortem technique du Sprint 04 et règles anti-récidive (`IMP-14`)

L'échec du Sprint 04 (`logs/lean_run_20261217_1816.log`, lignes `2536–3419` ajoutées d'un bloc dans `OmegaSixBase.lean`) provenait de **5 causes exactes**, toutes éliminées par conception dans ce DAG :

1. **Surcharge d'un fichier monolithique (`2 458 + 960 = 3 418` l.)** → **Correction** : créer un fichier séparé `strategy/Strategy/Proofs/OmegaSixRegimes.lean` et valider chaque tranche (`Slice 0 → 1 → 2 → 3`) séparément (`≤ 250` l./tranche).
2. **`maximum recursion depth has been reached` (l. 3073) sur le lifting `p^r ≡ ±1 (mod q^2)`** → **Correction** : ne **jamais** réduire `p ^ r % (q * q)` via `decide` ou `norm_num` sur `r ≥ 7` ; utiliser uniquement `powModK6 p r (q * q)` + `powModK6_eq` (déjà prouvés dans `OmegaSixBase.lean`, complexité $O(\log r)$ avec `fuel = 32`).
3. **Récurrence cassée `Odd (m + 1) → Odd m` et buts `ZMod` non fermés (l. 2623–3099)** → **Correction** :
   - Ne jamais faire de récurrence sur `Odd m` ; paramétrer par `k : ℕ` avec `m = 2 * k + 1` (ou utiliser directement l'identité géométrique `(p - 1) * A_r = p ^ r - 1` et `(p + 1) * B_r = p ^ r + 1` déjà fournie par `div_sigma_prime_pow_cyclotomic_k6`!).
   - Travailler en divisibilité `ℕ` directe (`q ^ 2 ∣ A_r → p ^ r % (q * q) = 1`, `q ^ 2 ∣ B_r → p ^ r % (q * q) = q * q - 1`), sans jamais passer par `ZMod` pour des sommes géométriques.
4. **`subst` invalide sur champ de structure `P.p` (l. 3391) ou `let`-binding `r` (l. 3419)** → **Correction** : utiliser `rw [hp_eq] at ...` ou abstraire `generalize hp : P.p = p at ...`, et ne jamais appliquer `subst` sur une projection ou un `let`.
5. **Dépréciations Mathlib `v4.37.0` (`Finset.prod_le_prod'`, `Finset.prod_le_prod_of_subset_of_one_le'`) et `if ... then decide ... else true` non déballé** → **Correction** : utiliser `Finset.prod_le_prod` / `abundancy_exact_mono_contra_k6` déjà exporté par `OmegaSixBase`, et toujours déballer les booléens par `Bool.and_eq_true` / `split_ifs` (`IMP-14`).

---

## 2. Socle déjà exporté par `Strategy.Proofs.OmegaSixBase` (à réutiliser tel quel)

- Classification complète des `220` paires (`190` + `20` pour `q₃ = 11` + `10` pour `q₃ = 13`) :
  - `five_primes_classification_k6`
  - Tables `@[expose] def` : `unboundedPairsGe17K6` (`70`), `boundedPairsGe17K6` (`92`), `unboundedPairsQ13K6` (`8`), `boundedPairsQ13K6` (`10`), `unboundedPairsQ11K6` (`20`), `boundedPairsQ11K6` (`20`).
- Cyclotomie & chaînes : `div_sigma_prime_pow_cyclotomic_k6` (donne `A_r, B_r` premiers entre eux divisant `σ 1 (p ^ α)` avec `(p - 1) * A_r = p ^ r - 1` et `(p + 1) * B_r = p ^ r + 1`), `sigma_two_mul_sub_one_dvd_of_dvd_k6`, `sigma_two_mul_sub_one_dvd_of_dvd_half_k6`, `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6`, `phi5_not_square_k6`, `v_mod_three_lt_k6`, `v_mod_five_lt_k6`.
- Abondance & graphe des killers : `abundancy_upper_bound{_exact_one,_exact_two,_five}_k6`, `abundancy_lower_bound_subset_k6`, `abundancy_bound_{three,four}_k6`, `non_euler_has_killer_successor_k6`, `euler_succ_mem_k6`.
- Checkers rapides `fuel : ℕ` : `powModK6` + `powModK6_eq`, `isPrimeK6` + `isPrimeK6_sound`, `smoothListK6` + `smoothListK6_eq_true_of_primes_mem` + `smoothListK6_sound`, `smoothUpToK6` + `smoothUpToK6_sound`.

---

## 3. Architecture des 4 tranches de `OmegaSixRegimes.lean` (≤ 250 lignes/tranche)

### Slice 0 (~180 lignes) — Ponts modulaires `powModK6`, `killerCheckK6R` & éligibilité
1. **Lifting élémentaire `ℕ` (zéro `ZMod`, zéro `maxRecDepth`)** :
   - `pow_mod_one_of_dvd_A_k6r` : si `(p - 1) * A = p ^ r - 1`, `q ∣ A` (ou `q ^ 2 ∣ A`), `2 ≤ p`, `q ≥ 2`, alors `p ^ r % q = 1` (resp. `p ^ r % (q * q) = 1`), donc `powModK6 p r (q * q) = 1` dès que `r < 2 ^ 32`.
   - `pow_mod_pred_of_dvd_B_k6r` : si `(p + 1) * B = p ^ r + 1`, `q ∣ B` (ou `q ^ 2 ∣ B`), alors `p ^ r % q = q - 1` (resp. `p ^ r % (q * q) = q * q - 1`), donc `powModK6 p r (q * q) = q * q - 1`.
   - `div_prime_pow_only_one_prime_contra_k6r` : si `A > q` (ou `A > q₃ * q₄`), tous les facteurs premiers de `A` sont dans `{q}` (resp. `{q₃, q₄}`), et aucun `q_i ^ 2` ne divise `A`, alors `A ∣ q` (resp. `A ∣ q₃ * q₄`), contradiction ! *(Ferme instantanément tout `r ≥ 7` en Régime 1 !)*
2. **Checker booléen de killer-survivor (`@[expose] def`, `fuel : ℕ`)** :
   - `hasKillerEdgeK6R (ps : List ℕ) (x : ℕ) : Bool` : vérifie s'il existe `r ∈ ps`, `r ≠ x`, et un premier impair `d ∣ (r - 1) / 2` tel que `powModK6 x d r = 1` et (si `d = 3`, `smoothListK6 ps (1 + x + x * x)` ; si `d = 5`, `smoothListK6 ps (1 + x + x^2 + x^3 + x^4)`).
   - `not_hasKillerEdgeK6R_contra` : relie `non_euler_has_killer_successor_k6` + `smoothListK6_eq_true_of_primes_mem` pour prouver qu'un quintuplet `{3, 5, q₃, q₄, q₅}` avec un non-Euler `x` vérifiant `hasKillerEdgeK6R ps x = false` est impossible.
3. **Éligibilité d'un premier d'Euler dans `{q₃, q₄}`** :
   - `euler_elig_in_pair_k6r` : si `P.p ∈ {q₃, q₄}`, alors `P.p % 4 = 1` et `smoothListK6 [3, 5, q₃, q₄] ((P.p + 1) / 2) = true` (car `q₅ > q₄ ≥ P.p > (P.p + 1) / 2`), ce qui réduit la liste exacte des `P.p` admissibles sur les `200` paires (`190 + 10`) aux `12` valeurs `{17, 29, 37, 53, 61, 89, 101, 113, 149, 269, 449, 509}` (`10` non vacueuses).

### Slice 1 (~210 lignes) — Régime 1 : `P.p ∈ {5, q₃, q₄}` et `5 ≤ P.α`
- **Théorème cible** : `regime1_euler_alpha_ge_five_contra_k6r` (sous `hpf : n.primeFactors = {3, 5, q₃, q₄, q₅}`, `P.p = 5 ∨ P.p = q₃ ∨ P.p = q₄`, `5 ≤ P.α`, conclut `False`).
- **Preuve atomique (zéro survivant vérifié par `kuhnel_190_verify.py`)** :
  1. Exclure les `20` paires `q₃ = 11` extra (`boundedPairsQ11K6`) : `five_primes_classification_k6` impose déjà `P.p = 5 ∧ P.α = 1`, incompatible avec `5 ≤ P.α`.
  2. Choisir un facteur premier impair `r ∣ (P.α + 1) / 2` (`r ≥ 3`, existe car `P.α ≡ 1 [MOD 4]` et `5 ≤ P.α ⇒ 3 ≤ (P.α + 1) / 2` est impair `≥ 3` ; ou `r = 2` impossible car `2 ∣ (P.α + 1) / 2 ↔ P.α ≡ 3 [MOD 4]`). Appliquer `div_sigma_prime_pow_cyclotomic_k6` → obtenir `A_r, B_r > 1` premiers entre eux, impairs, divisant `n`, sans facteur `P.p` (et facteurs de `A_r, B_r` dans `{3, 5, q₃, q₄, q₅} \ {P.p}`).
  3. **Cas `r ∈ {3, 5}`** : checker booléen `checkR35Regime1K6R` sur les `13` valeurs `p ∈ {5} ∪ elig_p_all` et les `200` paires (par tranches `≤ 50` pour `decide` instantané) : vérifie que `A_r` ou `B_r` a soit un facteur hors `{3, 5, q₃, q₄, q₅}` soit deux nouveaux facteurs distincts `> q₄`. L'unique survivant brut `(11, 71, p = 5, r = 5, q₅ = 521)` est fermé en 3 lignes par `five_primes_classification_k6` (`q₃ = 11 ∧ 5 ≤ P.α ⇒ q₄ = 13 ≠ 71`!).
  4. **Cas `r ≥ 7`** : comme `A_r, B_r` sont premiers entre eux, au moins l'un des deux (`X ∈ {A_r, B_r}`) ne contient pas `q₅` (et `3, 5 ∤ X` car `r ≥ 7 > 5` et `3, 5` ne divisent pas `Φ_r(p)` ou `Φ_{2r}(p)` pour `r ≥ 7` premier : `ord_3(p) ≤ 2`, `ord_5(p) ≤ 4`). Donc `X` est `{q₃, q₄}`-friable (si `P.p = 5`) ou `{q_other}`-friable (si `P.p ∈ {q₃, q₄}`).
     - Par checker booléen `checkRGe7Regime1K6R` utilisant `powModK6` sur tous les couples `(p, q, r)` (`r ≥ 7`, `r ∣ (q - 1) / 2`), **aucun** ne vérifie `powModK6 p r (q * q) ∈ {1, q * q - 1}` (`0` hit carré).
     - Donc `X ∣ q₃ * q₄ ≤ 17 * 509 = 8653 < 13021 = (5^7 + 1) / 6 ≤ X` (si `P.p = 5`) ou `X ∣ q_other ≤ 509 < 22796593 = (17^7 + 1) / 18 ≤ X` (si `P.p ∈ {q₃, q₄}`), contradiction !

### Slice 2 (~220 lignes) — Régime 2 : `P.p = 5` et `P.α = 1`
- **Théorème cible** : `regime2_euler_five_alpha_one_contra_k6r` (sous `P.p = 5`, `P.α = 1`, conclut `False`).
- **Preuve atomique (zéro survivant vérifié par `kuhnel_190_verify.py`)** :
  1. **Abondance exacte `v₅ = 1`** (`σ(5) = 6`) : `10 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1) < 9 * q₃ * q₄ * q₅`. Par checker booléen sur les tables, **0** des `92` paires `boundedPairsGe17K6` et **0** des `10` paires `boundedPairsQ13K6` ne survivent ; seules survivent `38` paires de `unboundedPairs*` + les `20` de `boundedPairsQ11K6`.
  2. **Source de `3` dans `σ(n)`** : `v₃(σ(5)) = 1` est impair, tandis que `v₃(2n) = v₃(n) ≥ 2` est pair (`3 ≠ P.p = 5`). Donc au moins un premier `q ∈ {q₃, q₄, q₅}` satisfait `3 ∣ σ(q^(2e))`, d'où `q ≡ 1 [MOD 3]` et `1 + q + q² ∣ n` (via `sigma_pow_sub_one_dvd_sigma_pow_k6`).
  3. **Sous-cas 2a (`q ∈ {q₃, q₄}` contribue `3`)** : `1 + q + q²` est `{3, 5, q₃, q₄, q₅}`-friable. Checker booléen `checkRegime2aK6R` sur les paires survivantes :
     - Si `1 + q + q²` a `0` ou `≥ 2` facteurs hors `{3, 5, q₃, q₄}`, impossible ;
     - S'il a exactement `1` facteur `q₅ > q₄`, il produit les **`26` triplets exacts** (plus `3` triplets de `boundedPairsQ11K6` qui échouent l'abondance `q₅ ≤ m₅`), et **tous les `26 + 3` triplets échouent `hasKillerEdgeK6R`** (`decide` instantané)!
  4. **Sous-cas 2b (`q₅` est l'unique source de `3` hors `5`)** :
     - **Cas `q₃ = 11, q₄ = 13`** : `v₁₁ ≥ 6` (car `v₁₁ = 2 → 7 ∣ 133`, `v₁₁ = 4 → 3221 = q₅ ≡ 2 [MOD 3]`) et `v₁₃ ≥ 4` (sinon `v₁₃ = 2` renvoie à 2a). Si `v₃ = 2`, `abundancy_bound_four_k6` avec `(3^2, 5^1, 11^6, 13^4)` donne `120590505394 / 58381792755 > 2` (contradiction). Si `v₃ ≥ 4`, alors `27 ∣ σ(q₅^(2e₅))`, ce qui déclenche `cyclotomic_three_chain_contra_k6` déjà prouvé dans `OmegaSixBase.lean`!
     - **Cas `13 ∉ {q₃, q₄}`** (couvre aussi les `20` paires `boundedPairsQ11K6`) : `v₃ ≠ 2` (sinon `13 ∣ σ(3^2)`) ⇒ `v₃ ≥ 4` ⇒ `27 ∣ σ(q₅^(2e₅))` ⇒ `cyclotomic_three_chain_contra_k6` immédiat !
     - **Cas `q₃ = 13`** : si `v₃ ≥ 4`, `cyclotomic_three_chain_contra_k6` immédiat ; si `v₃ = 2`, l'abondance exacte `v₃ = 2, v₅ = 1` donne `169 * q₄ * q₅ > 180 * (q₄ - 1) * (q₅ - 1)`, forçant `q₄ ∈ {17, 19, 23, 29}` et `q₅ ≤ 411`, où un checker booléen sur `[q₄+2..411]` vérifie en `0` survivant qu'aucun premier `q₅ ≡ 1 [MOD 3]` n'a `1 + q₅ + q₅²` `{3, 13, q₄}`-friable.

### Slice 3 (~220 lignes) — Régime 3 : `P.p ∈ {q₃, q₄}` et `P.α = 1` + Export Régimes 1–3
- **Théorème cible** : `regime3_euler_q3_q4_alpha_one_contra_k6r` (sous `P.p ∈ {q₃, q₄}`, `P.α = 1`, conclut `False`), et corollaire unifié **`five_primes_forces_euler_eq_q5_k6r`** (`P.p = q₅` forcé pour tout nombre parfait impair avec `n.primeFactors = {3, 5, q₃, q₄, q₅}`).
- **Preuve atomique par `v₅ := n.factorization 5` (pair ≥ 2, puisque `P.p ≠ 5`)** :
  1. **`v₅ = 4`** : `σ(5^4) = 781 = 11 * 71 ∣ n` ⇒ `q₃ = 11` et `71 ∈ {q₄, q₅}` ⇒ par `five_primes_classification_k6` (`P.p ≠ 5`), `q₄ = 13` et `q₅ = 71`, or `11 % 4 = 3` et `13 + 1 = 2 * 7` (`7 ∉ n.primeFactors`), donc aucun `P.p ∈ {11, 13}` n'est admissible !
  2. **`v₅ = 2`** : `σ(5^2) = 31 ∣ n` ⇒ `31 ∈ {q₃, q₄, q₅}`.
     - Abondance exacte `v₅ = 2, P.α = 1` : `93 * (P.p + 1) * q_other * q₅ > 100 * P.p * (q_other - 1) * (q₅ - 1)`.
     - **Unique cas non borné** : `(q₃, q₄, P.p) = (17, 31, 17)` (`93 * 18 * 31 = 51894 > 51000 = 100 * 17 * 30`). Comme `v₅(17 + 1) = 0` et `Φ₅(31) = 5 * 11 * 17351` (`11 ∉ {3, 5, 17, 31, q₅}` car `q₅ > 31`), on a `v₅(σ(31^(2e))) = 0`, donc `25 ∣ σ(q₅^(2e₅))`, et `cyclotomic_five_chain_contra_k6` (avec `31` comme seul candidat pour `M₅, M₂₅` hors `q₅` et `17`) conclut!
     - **Tous les autres couples `(q₃, q₄, P.p)` admissibles** : `D > 0` borne `q₅` (`38` triplets finis au total). Un checker booléen `checkRegime3V5TwoK6R` vérifie `hasKillerEdgeK6R` sur les `38` triplets : seuls `(23, 29, 31, P.p = 29)` et `(29, 31, 83, P.p = 29)` survivent aux killers, et tous deux échouent la parité `v₃` (`v₃(29 + 1) = 1`, `v₃(σ(5^2)) = 0`, `23 ≡ 83 ≡ 2 [MOD 3]`, donc `3 ∣ σ(31^(2e))`, d'où `331 ∣ 1 + 31 + 31² ∣ n`, absurde!).
  3. **`6 ≤ v₅`** : sur les `10` premiers `P.p` admissibles (avec `q₅` premier existant), checker booléen sur toutes les paires `(q₃, q₄, P.p)` admissibles :
     - `v₅(P.p + 1) ≤ 2`, et jamais `P.p % 5 = 1 ∧ q_other % 5 = 1` simultanément ;
     - En outre, si `q_other % 5 = 1` (`q_other ∈ {11, 31, 41, 61, 71, 101, 131, 151, ...}`), vérifier explicitement `¬ smoothListK6 [3, 5, q₃, q₄] (Φ₅(q_other))` sauf éventuel `q₅` unique ; plus simplement, comme `v₅(σ(q₅^(2e₅))) ≤ 1` (sinon `M₅, M₂₅` dans `{P.p, q_other}` avec un seul `≡ 1 [MOD 5]` contredit `cyclotomic_five_chain_contra_k6`!) et `v₅(P.p + 1) ≤ 2`, il reste `v₅(σ(q_other^(2e))) ≥ 3` (car `v₅(σ(3^(2e₃))) = 0` puisque `3^4 ≡ 1 [MOD 5]` donne `5 ∣ σ(3^4) = 121` faux, `v₅(σ(3^(2e₃))) = 0` car `2e₃ + 1` est impair et `ord_5(3) = 4` est pair!), d'où `125 ∣ σ(q_other^(2e))` et `cyclotomic_five_chain_contra_k6` dans `{P.p, q₅}` (3 facteurs `M₅, M₂₅, M₁₂₅` dans 2 premiers) conclut uniformément!

---

## 4. Suite naturelle vers T1b (`OmegaSixComplete.lean`)

Une fois `OmegaSixRegimes.lean` compilé (et exporté dans `Strategy/Proofs.lean`), `five_primes_forces_euler_eq_q5_k6r` réduit entièrement le cas `{3, 5, q₃, q₄, q₅}` au **Régime 4 (`P.p = q₅`)**, cible unique de **T1b (`OmegaSixComplete.lean`)** :
- Traiter les `10` paires extra `(13, 47..89, v₃ = 2)` (seul `(13, 53, 269)` passe `killer_survivors`, fermé par `v₃ = 2` dans `kuhnel_190_verify.py`) + les `190` paires en `P.p = q₅` ;
- Combiner avec `six_le_omega_of_not_five_dvd` (`OmegaSixAndLowerBound.lean`) et `sylvester_omega_ge_five` (`Assumptions.Proofs.SylvesterOmega`) pour prouver **`kuhnel_omega_ge_six : ∀ n, Odd n → Nat.Perfect n → 6 ≤ n.primeFactors.card`** inconditionnellement + filtre anti-*spoof* `descartesSpoof`.
