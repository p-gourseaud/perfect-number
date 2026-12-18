# Rapport de blocages — Sprint 26 (Cycle 52 — Consolidation Track A + Track B)

- **Horodatage** : `2026-12-18T20:31+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **Aucune nouvelle rotation au Sprint 26** :
  - Track A : **`T13a` Passe 2 (`KanoldUniformExponents.lean`) a abouti et passe à `proved` (`sprints_bloques = 0`)** ;
  - Track B : **`T15a` (`LockCEoTwoComplete.lean`) a livré un DAG complet avec 4/4 batteries numériques PASS et 4/4 sondes Lean PASS (`sprints_bloques = 0`)**, prêt pour formalisation Track A au Sprint 27 ;
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  Les entrées ci-dessous documentent strictement les obstructions mathématiques et frontières résiduelles identifiées par Track A (`T13a` Passe 3) et Track B (frontière post-`T15a` : `T17` et `JointRadicalBoundStmt`).

---

## Blocage 1 — `T13a Passe 3 : Obstruction P.p = 13 en e_q = 6 (M^{12})`

- **Sous-problème visé** : exclure complètement l'exposant uniforme `∀ q ∈ P.m.primeFactors, P.m.factorization q = 6` (`n = p ^ α * M^{12}`), notamment la branche `P.p = 13`. Statut : `[CONJECTURE / NON PROUVÉ]` pour la contradiction complète (`13 ∣ n` est `[PROUVÉ LEAN]` via `thirteen_dvd_of_all_m_factorization_eq_six`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(`T13a` Passe 2 est `proved` ; cas `P.p = 13` délibérément hors périmètre de Passe 2)*.
- **Chaîne déductive atteinte** :
  1. `13 ∣ n` (`thirteen_dvd_of_all_m_factorization_eq_six`, `[PROUVÉ LEAN]`).
  2. Si `P.p ≠ 13`, alors `13 ∈ P.m.primeFactors`, ce qui ouvre une descente cyclotomique analogue aux cas antérieurs (`[ESQUISSE COMPLÈTE]` partielle).
  3. Si `P.p = 13`, `P.p + 1 = 14 = 2 * 7` force uniquement `7 ∈ P.m.primeFactors` (`[VÉRIFIÉ NUMÉRIQUEMENT]`).
- **Point de rupture (le « mur »)** : dans la branche `P.p = 13`, les méthodes élémentaires cyclotomiques / d'abondance sur `(7, 13, ...)` donnent une abondance `< 2` (`[VÉRIFIÉ NUMÉRIQUEMENT]` dans [sprint_26_trackA_kanold_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackA_kanold_verify.py) et `sprint_22_trackC_probe.py`), insuffisante pour forcer `σ(n)/n > 2` ou fermer l'arbre des diviseurs de `σ(q^12)`.
- **Tentatives écartées** : aucun théorème général `P.p ≠ ℓ` pour `ℓ % 4 = 1` (faux élémentairement à `ℓ = 13, e_q = 6` ; interdit dans `KanoldUniformExponents.lean`), ni aucune majoration générale pour `2 * e_q + 1 = ℓ ^ w * t` (`t > 1`).
- **Action suivante proposée** : laisser `e_q = 6` au résultat acquis `13 ∣ n` dans `T13a` Passe 2, ou explorer ultérieurement des contraintes supplémentaires sur `σ(13^α)` / chaînes de diviseurs de `Φ₁₃(7)`.

---

## Blocage 2 — `T13a Passe 3 : Premier 77-bit Φ₁₉(19) en e_q = 9 (M^{18})`

- **Sous-problème visé** : étendre la contradiction complète à `∀ q ∈ P.m.primeFactors, P.m.factorization q = 9` (`n = p ^ α * M^{18}`). Statut : `[BLOQUÉ LEAN]` / hors portée Pocklington `< 2 ^ 40` (`19 ∣ n ∧ 19 ∈ P.m.primeFactors` est `[PROUVÉ LEAN]` via `nineteen_mem_m_of_all_m_factorization_eq_nine`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(périmètre explicitement borné dans `T13a` Passe 2)*.
- **Chaîne déductive atteinte** :
  1. `19 ∣ n` et `19 ∈ P.m.primeFactors` (`nineteen_mem_m_of_all_m_factorization_eq_nine`, `[PROUVÉ LEAN]`).
  2. La factorisation de `σ 1 (19 ^ 18) = Φ₁₉(19)` fait apparaître un grand facteur premier de `77` bits (`> 2 ^ 40`).
- **Point de rupture (le « mur »)** : un certificat de primalité pour un premier de `77` bits dépasse la borne `N - 1 < 2 ^ 40` de `powModFuelK6 40` et la vérification directe par `norm_num` (`IMP-14`), nécessitant un moteur Pocklington / Pratt à plus grand `fuel` et une factorisation partielle de `N - 1` plus coûteuse.
- **Tentatives écartées** : usage de `decide` sur des puissances géantes ou de `native_decide` (strictement interdit).
- **Action suivante proposée** : conserver `nineteen_mem_m_of_all_m_factorization_eq_nine` (`19 ∣ n ∧ 19 ∈ P.m.primeFactors`) comme acquis définitif de `T13a` Passe 2 ; ne pas investir sur `e_q = 9` complet sans besoin explicite.

---

## Blocage 3 — `T13a Passe 3 : Contradictions complètes différées pour e_q ∈ {8, 10, 12}`

- **Sous-problème visé** : transformer les caractérisations uniformes `[PROUVÉ LEAN]` de [KanoldUniformExponents.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/KanoldUniformExponents.lean) Bloc 2 (`e_q = 8 → 17 ∈ P.m ∧ P.p ≠ 17`, `e_q = 10 → 3 ∈ P.m ∧ 3 ^ 20 ∣ n`, `e_q = 12 → 5 ∈ P.m ∧ P.p ≠ 5`) en contradictions complètes (`→ False`). Statut : `[CONJECTURE / NON PROUVÉ]` (scope différé à `T13a` Passe 3).
- **Compteur de stagnation** : `sprints_bloques = 0` *(scope explicitement différé au Sprint 26 pour respecter la marge d'audit `IMP-11`)*.
- **Chaîne déductive atteinte** :
  1. `seventeen_mem_m_of_all_m_factorization_eq_eight` (`17 ∣ n ∧ 17 ∈ P.m.primeFactors ∧ P.p ≠ 17`, `[PROUVÉ LEAN]`).
  2. `three_mem_m_pow_twenty_dvd_of_all_m_factorization_eq_ten` (`3 ∣ n ∧ 3 ∈ P.m.primeFactors ∧ 3 ^ 20 ∣ n`, `[PROUVÉ LEAN]`).
  3. `five_mem_m_of_all_m_factorization_eq_twelve` (`5 ∣ n ∧ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5`, `[PROUVÉ LEAN]`).
- **Point de rupture (le « mur »)** : les contradictions complètes exigent des arbres de branchement cyclotomique `σ(q^(2 e_q))` + certificats de primalité Pocklington sur plusieurs branches (non réalisés dans le budget du Sprint 26).
- **Tentatives écartées** : surcharge du Sprint 26 au détriment de l'audit complet (`IMP-11`).
- **Action suivante proposée** : laisser `T15a` (`LockCEoTwoComplete.lean`) et `T15b` (`RadicalRegimeTightV3.lean`) prioritaires au Sprint 27 (fort levier direct sur `T16` / `AssemblyStatusV7.lean`) ; n'ouvrir `T13a` Passe 3 que si l'essaim choisit de pousser l'Axe 3 uniforme plus loin.

---

## Blocage 4 — `T17 : Mur quadratique Volet B en e₀ = 1, 1 < g (14 survivants ω(d) = 3, 5 survivants ω(d) = 4)`

- **Sous-problème visé** : éliminer le dernier exposant `e₀ = 1` en Volet B sous `JointRadicalBoundStmt` seul pour `1 < g` (`hResC_gt1_J` à `k ≤ K_d`) après clôture de `e₀ = 2` (`T15a`) et fermeture attendue de `e₀ = 1, g = 1` (`T17`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` *(diagnostic LP exact obtenu par Track B au Sprint 26 dans [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py) et [sprint_26_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_26_trackB_dag.md))*.
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV6.lean` (`5` verrous Volet B, plafond `e₀ ≤ 2`) — `[PROUVÉ LEAN]`.
  2. `T15a` (`LockCEoTwoComplete.lean`) : fermeture 100 % de `P.α = 1 ∧ e₀ = 2` (tous `k ≥ 1, g ≥ 1, e_j ≥ 1`) via Percée 3F (`Fin (k+1)`, `N = 38`, `rad < 16 M^6`) + Percée 3F-Mod (`Fin k`, `N = 336`, `g³`, `25 ∤ Φ₅`, `q_j ∣ Φ₅(t_j)`, `rad < 2^42 M^90`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + 4/4 sondes Lean PASS.
  3. `T17` (`e₀ = 1, g = 1`) : vacuité pure `ℕ` `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1` (validée Sonde 1), `402/402` premiers `q₀ ∈ (5, 50000)` `≡ 2 [3]`, unification Br1+Br2 (`N_min = 14 / 13`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`.
  4. `T17` (`e₀ = 1, 1 < g`) : `12/27` scénarios `ω(d) = 3` (dont `8/8` `+Eq_ex`) + `1` kill pur `ℕ` (`a₁ = a₂ = 1, q₁² q₂ ∣ g → False`) et `6/11` scénarios `ω(d) = 4` (dont `3/3` `+Eq_ex`) fermés au LP exact `Fraction` — `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : dans les **14 survivants `ω(d) = 3`** et **5 survivants `ω(d) = 4`** sans `Eq_ex` (ex. `v = (1, 1), (2, 0), (1, 0), (0, 2), (0, 1)` à `e = (1, 1)`, régime où vit `descartesSpoof`), le système LP exact (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admet des solutions d'échelle non triviales avec `γ_g ≤ 2` et `∑ α_i ∈ [1, 2]` (ex. `w3 e=(1,1) a=(1,1) v=(1,1) +mod` : `α = (4/3, 2/3), γ_g = 2, σ_s = β_v = 0` ; `w3 e=(1,1) a=(2,0) v=(0,1) +mod` : `α = (1, 0), γ_g = 0, σ_s = 1, β_v = 1/2`, saturant la courbe de Pell `q₁^2 + q₁ + 1 = t₁ q₀^2`).
- **Tentatives écartées** :
  - Inégalité `10 * q_j^7 > q₀^4` (`e₀ = 2, a_j = 1`) : `[RÉFUTÉ + CONTRE-EXEMPLE]` à `(q_j = 5, q₀ = 31, t_j = 1)` (`781 250 < 923 521`), corrigée en `q₀^(4 a_j) < 32 * q_j^7` via `25 ∤ Φ₅(q₀)`.
  - Assertion arbitraire `len(g1_primes_gt3) > 500` (`sprint_24_trackB_verify.py:755`) : `[RÉFUTÉ + CONTRE-EXEMPLE]` (compte exact `= 402` sur `(5, 50000)`).
  - `by ring` sur `(2 : ℝ) ^ k` pour `k > 256` (`N = 336`) : rejeté par Lean `v4.37.0` (`IMP-04`), contourné par `simp only [mul_assoc]` / `rw [← pow_add]`.
- **Action suivante proposée** : formaliser d'abord `T15a` (`LockCEoTwoComplete.lean`) sur Track A au Sprint 27 pour abaisser le plafond Volet B à `e₀ = 1` dans `T16` (`AssemblyStatusV7.lean`), puis formaliser en `T17` (`LockCEoOneDeep.lean`) la fermeture complète de `e₀ = 1, g = 1` + les 13 sous-cas `e₀ = 1, 1 < g` déjà fermés, en recherchant des obstructions arithmétiques anti-*spoof* (au-delà du LP d'échelle) pour les 14 survivants quadratiques.

---

## Blocage 5 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les hypothèses de dimension bornée `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les fermetures Volet B (`hResB_gt1_J`, `hResC_g1_J`, `hResC_gt1_J` lorsque `K_d < ω(d)` ou `K_p < |S_p|`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` *(verrou structurel documenté dans [sprint_26_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_26_trackB_dag.md))*.
- **Chaîne déductive atteinte** :
  1. Fermetures uniformes à dimension bornée `|S_p| ≤ K_p` (`LockBAlphaFiveJointRadical.lean`, `[PROUVÉ LEAN]`) et `ω(d) ≤ K_d, 3 ≤ e₀` (`LockCEoGeThreeComplete.lean`, `[PROUVÉ LEAN]`).
  2. Extension à `ω(d) ≤ K_d, e₀ = 2` (`T15a`, `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + 4/4 sondes Lean PASS).
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et l'hypersurface exceptionnelle `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement du nombre de variables `k`, ce qui empêche toute borne uniforme sur `K_d < ω(d)` ou `K_p < |S_p|` sans hypothèse uniforme en `k`.
- **Tentatives écartées** : passage direct à un sup sur `k : ℕ` non borné (impossible car `k ↦ B_fin k` n'a pas de majorant uniforme garanti par `JointRadicalBoundStmt`).
- **Action suivante proposée** : maintenir le paramètre explicite `(K_d, K_p)` dans `AssemblyStatusV7.lean` (`T16`), et réallouer Track B au Sprint 27 vers **`T15b` (`RadicalRegimeTightV3.lean`)** pour obtenir des gains inconditionnels `100 % ℕ` (indépendants de `JointRadicalBoundStmt`).
