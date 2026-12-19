# DAG Track A — Sprint 41 : Piste P1 **`T24`** (`strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean`) — Fermeture complète de `omega P.index ≤ 2` (TOUS `P.α ≥ 1`, 4 variantes *abc*, ZERO `Poly = 0`), Réciprocité Demi-Équations `100 % ℕ`, Dominance Verrou C `≥ 92 %`, Split-Miracle `P.α = 5 ∧ P.p % 3 = 2` & Ponts `AssemblyStatusV8` / `AssemblyStatusV9`

- **Date** : `2026-12-19` (Sprint 41 Track A — Plan de formalisation atomique pour `lean-prover`)
- **Spécification directrice** : [`SPEC.md`](/home/pg/.gemini/antigravity-cli/brain/8bdfbd6d-73b2-43b8-9fda-0e929ef0889e/scratch/.agents/teamwork/teamwork_orchestrator_sprint41/SPEC.md)
- **Références exactes de conception** :
  - [`proofs_or_notes/scripts/sprint_39_trackB_t24_exact_verify.py`](../scripts/sprint_39_trackB_t24_exact_verify.py) : exécuté directement (`exit 0`, **`0.086 s`**, **`6/6` batteries 100 % exactes `int` / `Fraction` / `SymPy`**, **ZÉRO `float`**, `5 895` paires vérifiées sur le discriminant quadratique `(3*q₀ - 2)^2 - 16`) ;
  - [`proofs_or_notes/scripts/sprint_40_trackB_t24_lean_probes.py`](../scripts/sprint_40_trackB_t24_lean_probes.py) (`2 999` lignes, base `V8` — `Thm 1–10` incluant `assembly_v8_omega_index_ge_three_and_verrou_c_bridge`) ;
  - [`proofs_or_notes/scripts/sprint_41_trackB_t24_v9_lean_probe.py`](../scripts/sprint_41_trackB_t24_v9_lean_probe.py) (`3 072` lignes, variante `V9` — ajout de `assembly_v9_omega_index_ge_three_and_verrou_c_bridge`) ;
  - [`strategy/Strategy/Proofs/AssemblyStatusV8.lean`](../../strategy/Strategy/Proofs/AssemblyStatusV8.lean) & [`strategy/Strategy/Proofs/AssemblyStatusV9.lean`](../../strategy/Strategy/Proofs/AssemblyStatusV9.lean) (`ResLock*V8`, `ResLock*V9`).
- **État pré-formalisation (rigueur anti-hallucination)** : les sondes monolithiques `sprint_40_trackB_t24_lean_probes.py` / `sprint_41_trackB_t24_v9_lean_probe.py` requièrent **5 correctifs tactiques obligatoires** sous `-DwarningAsError=true` et une **refactorisation en 11 tranches atomiques (`Slice 0`–`Slice 10`)** décrites en Section 4 (`≤ 340` lignes ajoutées par tranche) pour éviter `maxRecDepth` / `maxHeartbeats` et obtenir `0` avertissement. Tant que `OmegaIndexLeTwoComplete.lean` n'a pas passé `lake build` + `#print axioms` + `rfl`, tous les items `T24` portent strictement le statut **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** (et jamais `[PROUVÉ LEAN]`).

---

## 1. Tableau des statuts (règle d'or anti-hallucination)

| Composant / Théorème | Énoncé mathématique exact | Statut strict | Socle & Preuve associée |
| :--- | :--- | :---: | :--- |
| **Prérequis amont (`T10`, `T19`, `T22`, `V8`, `V9`, `DrisNarrowBandABC`)** | `alpha_one_omega_two_complete_finite_of_abc`, `alpha_ge_five_euler_abc_four_v_param`, `alpha_five_exact_three_factorization`, `eulerPreimages_product_miracle_pure_nat`, `bounded_radical_index_odd_perfect_effective_bound`, `ResLock*V8`, `ResLock*V9`. | **`[PROUVÉ LEAN]`** | Modules déjà compilés et exportés dans `strategy/Strategy/Proofs.lean` (`66` modules). |
| **`T24` Déf. (`pureVPreimagesValSum`)** | `@[expose] def pureVPreimagesValSum P := ∑ r ∈ P.m.primeFactors \ P.index.primeFactors, (σ 1 (r ^ (2 * P.m.factorization r))).factorization P.p` (somme sur les préimages « pur-`v` »). | **`[ESQUISSE COMPLÈTE]`** | Signature & test `rfl` spécifiés dans `SPEC.md` §2.2 / §5.2. |
| **`T24` Thm 1 (`half_eq_reciprocity_phi3_dvd_pure_nat`)** | **`100 % ℕ`** : réciprocité sur `(a)` `2*D*q = p^k + 1` (`p^a ≤ 7*D^2`), `(b)` `(p-1)*D*q = p^k - 1` (`p^a < p^2*D^2`), `(c)` `D*q = p^2 ± p + 1` (`p ≤ 3*D^2`), et `(d)` **kill quadratique `(3*q₀ - 2)^2 - 16`** : `q ∣ q₀^2 + q₀ + 2 ⇒ ¬ (q₀^2 ∣ q^2 + q + 1)` (`q₀` premier impair, `q` impair). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B1` (`sprint_39_trackB_t24_exact_verify.py`, `exit 0`, SymPy + `5 895` paires exactes, `0` exception). |
| **`T24` Thm 2 (`pure_v_product_miracle_and_verrou_c_dominance`)** | **`100 % ℕ`** (Verrou B **ET** Verrou C) : `P.p ^ pureVPreimagesValSum P < 2 * P.v ^ 2` et partition exacte avec `P.index.primeFactors` ; sous `EffectiveABC` (`5 ≤ P.α`, `N = 24`, coût `B` nul) : `K(1/24)^48 ≤ P.p ⇒ 25 * pureVPreimagesValSum P ≤ 2 * P.α + 52` (**dominance Verrou C ≥ 92 %**) et `P.α = 5 ∧ 3 ≤ pureVPreimagesValSum P ⇒ P.p < K(1/24)^4 ∧ P.p < K(1/96)^3`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B2` (`sprint_39_trackB_t24_exact_verify.py`, `exit 0`, `N = 24` : `13 > 0`, `N = 96` : `85 > 0`, `77 > 0`). |
| **`T24` Thm 3 (`alpha_ge_five_omega_index_le_two_sB_one_abc_bound`)** | Pour `5 ≤ P.α`, `omega P.index ≤ 2`, `sB = 1` (`P.s = sA`) à **`N = 6`** : `(P.p ^ P.α : ℝ) < K(1/6)^90 ∧ (radical P.index : ℝ) < K(1/6)^204`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B3` §3.1 (`128 < 7^3`, `6 + 14*45 = 636 = 4*159`, `45 + 159 = 204`). |
| **`T24` Thm 4 (`alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound`)** | Pour `9 ≤ P.α` (`5 ≤ k`), `omega P.index ≤ 2`, `3 ≤ sB` à **`N = 96`** (`0 Poly = 0`) : `((P.p ^ P.α : ℕ) : ℝ) < K(1/96)^166 ∧ (radical P.index : ℝ) < K(1/96)^166`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B3` §3.2 (tous sous-cas `(eB ≥ 2)`, `(eA = 1, eB = 1)`, `(eA ≥ 2, k ≥ 7)`, et les 5 sous-cas de `k = 5, eB = 1, eA ≥ 2`). |
| **`T24` Thm 5 (`alpha_five_omega_index_eq_two_abc_bound`)** | Pour `P.α = 5` (`k = 3`, `13 ≤ s₁ ⇒ s₀ = g, s₁ = g*sB`) et `omega P.index ≤ 2` à **`N = 96`** : `(P.p : ℝ) < K(1/96)^12 ∧ ((P.p^5 : ℕ) : ℝ) < K(1/96)^60 ∧ (radical P.index : ℝ) < K(1/96)^60`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B3` §3.3 (les 4 régimes `(eA, eB)` et leurs 8 sous-branches symétriques). |
| **`T24` Thm 6 (`alpha_ge_five_omega_index_le_two_rad_and_n_bound`)** | Synthèse **`5 ≤ P.α ∧ omega P.index ≤ 2`** (Verrou B **ET** Verrou C) : `(radical P.index : ℝ) < max (K(1/6)^204) (K(1/96)^166)` et `∃ B : ℕ, ... → n < B`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Agrégation Thm 3 + Thm 4 + Thm 5 + `bounded_radical_index_odd_perfect_effective_bound`. |
| **`T24` Thm 7 (`omega_index_le_two_complete_finite_of_abc`)** | **THÉORÈME MAÎTRE GLOBAL (`0 Poly = 0`)** : borne effective et finitude de `S_le2 := {n | Odd n ∧ Nat.Perfect n ∧ ∃ P, omega P.index ≤ 2}` (**TOUS `P.α ≥ 1`**, Verrous A, B, C) sous les **4 variantes *abc*** (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Union `DrisNarrowBandABC` (`α = 1, ω = 1`) + `T10` (`α = 1, ω = 2`) + Thm 6 (`5 ≤ α, ω ≤ 2`). |
| **`T24` Thm 8 (`lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc`)** | **Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`** : `q ∣ (P.p+1)/2` à `e_q = 2, a_q = 2` (`N = 24`, `n < K(1/24)^195`, coût `B` nul) ; hors `max (K(1/24)^3240) (K(1/96)^2055)`, **`4 ≤ (eulerPreimages P).card`**, tout `q ∈ S_p` à `v_p = 2` vérifie `q ∣ P.s ∧ ¬ (q ∣ (P.p+1)/2)` et est unique. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B4` (`sprint_39_trackB_t24_exact_verify.py`, `exit 0` : `n < K(1/24)^195`, `n < K(1/96)^120`, `n < K(1/96)^2055`). |
| **`T24` Thm 9 (`assembly_v8_omega_index_ge_three_and_verrou_c_bridge`)** | Pont sur **`AssemblyStatusV8`** : `3 ≤ omega P.index` sur `ResLockBNot3V8`, `ResLockBAlpha5V8`, `ResLockBAlphaGe17V8`, `ResLockCAlphaGe5V8` dès `max (K(1/6)^204) (K(1/96)^166) ≤ R` ; Split-Miracle `V8` ; dominance Verrou C ≥ 92 % ; kill `¬ (q₀^2 ∣ q^2+q+1)` sur `ResLockCOmegaGe3G1V8` (`e₀ = 1`). | **`[ESQUISSE COMPLÈTE]`** | Conserve la signature exacte de `sprint_40_trackB_t24_lean_probes.py` Thm 9. |
| **`T24` Thm 10 (`assembly_v9_omega_index_ge_three_and_verrou_c_bridge`)** | Pont sur **`AssemblyStatusV9`** : transporte les 5 conjonctions exactes vers `ResLockBNot3V9`, `ResLockBAlpha5V9`, `ResLockBAlphaGe17V9`, `ResLockCAlphaGe5V9` et `ResLockCOmegaGe3G1V9` via `.1` (tandis que `ResLockCOmegaGe3GGt1V9` porte déjà `3 ≤ omega P.index`). | **`[ESQUISSE COMPLÈTE]`** | Signature exacte spécifiée dans `SPEC.md` §2.3 (Thm 10) et validée contre `AssemblyStatusV9.lean` (`ll. 61–197`). |
| **`T24` Thm 11 (`descartesSpoof_and_omega_index_le_two_filter`)** | Filtre anti-*spoof* `100 % ℕ` : `descartesSpoof` (`198585576189 = 22021 * 3003^2`, `819 = 3^2 * 7 * 13`, `omega 819 = 3`) + témoins exacts `(313, 3, 49, 312901)`, `(13, 61, 3)`, `(7, 29)`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | `B5/B6` (`sprint_39_trackB_t24_exact_verify.py`, `exit 0`). |
| **Mur ouvert `3 ≤ ω(P.index)` général (hors `EffectiveABC` `rad(d)` borné)** | Borner uniformément `3 ≤ omega P.index` pour tous les nombres parfaits impairs sous `EffectiveABC` seul (Verrous C2/C3 à `4 ≤ ω(d)` ou sans `K_d < ω(d)` en Volet B). | **`[CONJECTURE / NON PROUVÉ]`** | `T24` ramène **100 %** des verrous `T24` à `3 ≤ ω(d)`, mais ne lève pas `3 ≤ ω(d) → ∞` (rejoint les murs `V9` Blocages 1 & 3). |
| **Mur ouvert Volet A `S_1^s` (`P.p % 12 = 1`) & relèvement `P.α = 5, p % 3 = 2` au-delà de `4 ≤ |S_p|`** | Fermer `|S_1^s| ≥ 3` (`3 ∣ k`) / `≥ 4` (`3 ∤ k`) sous `EffectiveABC` seul (`0 Poly = 0`), et éliminer `4 ≤ |S_p| ∧ W ≤ 24` à `P.α = 5, p % 3 = 2`. | **`[CONJECTURE / NON PROUVÉ]`** | Barrière exacte Volet A Verrou B consignée dans `reports/sprint_40_blockers.md` Blocage 2. |

---

## 2. Mécanismes mathématiques (`[ESQUISSE COMPLÈTE]`)

### 2.1 Réciprocité Demi-Équations `(a)`–`(c)` et Kill par Discriminant Quadratique `(3 q₀ - 2)^2 - 16` `(d)` (`Thm 1`, `100 % ℕ`)

Le cœur arithmétique inconditionnel de `T24` élimine la variable `q` dans $\Phi_3(q) = q^2 + q + 1$ sans recourir à `EffectiveABC`, en multipliant par le carré du cofacteur de demi-équation :

1. **Cas `(a)` (`2 D q = p^k + 1`, `p^a ∣ q^2 + q + 1`, `a ≤ k`, `3 ≤ p`)** :
   $$(2D)^2 (q^2 + q + 1) = (2Dq)^2 + 2D(2Dq) + 4D^2 = p^k(p^k + 2D + 2) + (4D^2 + 2D + 1).$$
   Comme `p^a ∣ p^k`, on déduit `p^a ∣ 4D^2 + 2D + 1` et `p^a ≤ 4D^2 + 2D + 1 ≤ 7D^2` (`1 ≤ D`).
2. **Cas `(b)` (`(p - 1) D q = p^k - 1`, `p^a ∣ q^2 + q + 1`, `a ≤ k`, `5 ≤ p`, `Coprime p D`)** :
   En passant dans `ℤ` (puisque `1 ≤ p^k` et `(p - 1)D ≤ (p - 1)^2 D^2`) :
   $$((p - 1)D)^2 (q^2 + q + 1) = p^k(p^k + (p - 1)D - 2) + \big((p - 1)^2 D^2 - (p - 1)D + 1\big),$$
   d'où `p^a ∣ (p - 1)^2 D^2 - (p - 1)D + 1` et `p^a < p^2 D^2`.
3. **Cas `(c)` (`D q = p^2 ± p + 1`, `p ∣ q^2 + q + 1`, `5 ≤ p`)** :
   Identité explicite sur `ℕ` (pour `+`) et `ℤ` (pour `-`) :
   $$D^2(q^2 + q + 1) = p \cdot Q_{\pm}(p, D) + (D^2 + D + 1),$$
   avec $Q_+(p, D) = p^3 + 2p^2 + 3p + 2 + D(p + 1)$ et $Q_-(p, D) = p^3 - 2p^2 + 3p - 2 + D(p - 1)$, d'où `p ∣ D^2 + D + 1` et `p ≤ 3 D^2`.
4. **Cas `(d)` — Kill par discriminant quadratique `(3 q₀ - 2)^2 - 16`** :
   Soit `q₀` premier impair (`3 ≤ q₀`) et `q` impair avec `q ∣ q₀^2 + q₀ + 2`, et supposons `q₀^2 ∣ q^2 + q + 1`.
   - Si `q < q₀`, alors `q^2 + q + 1 < q₀^2`, absurde ; si `q = q₀`, alors `q₀ ∣ 1`, absurde ; donc `q₀ < q`.
   - Puisque `q₀^2 + q₀ + 2` est pair et `Odd q`, `2 q ∣ q₀^2 + q₀ + 2` : écrivons `2 k q = q₀^2 + q₀ + 2` (`1 ≤ k`, `2k ≤ q₀ - 1` car `(2k)(q₀ + 1) ≤ q₀^2 + q₀ + 2` et `2k ≠ q₀` par parité).
   - En multipliant `q₀^2 ∣ q^2 + q + 1` par `(2k)^2` :
     $$(2k)^2(q^2 + q + 1) = q₀^2(q₀^2 + 2q₀ + 2k + 5) + \big((2k + 4)q₀ + 4(k^2 + k + 1)\big),$$
     donc `q₀^2 ∣ (2k + 4)q₀ + 4(k^2 + k + 1)`.
   - Comme `Nat.Coprime q₀ 4`, `q₀ ∣ k^2 + k + 1` ; posons `k^2 + k + 1 = m q₀` (`1 ≤ m`). La divisibilité par `q₀^2` devient `q₀ ∣ 2k + 4 + 4m`, soit `2k + 4 + 4m = c q₀` avec `2 ∣ c` (`Odd q₀`).
   - Or `4(k^2 + k + 1) = (2k)^2 + 2(2k) + 4 ≤ (q₀ - 1)^2 + 2(q₀ - 1) + 4 = q₀^2 + 3`, d'où `4m ≤ q₀` (et contrôle explicite `q₀ ∈ {3, 5, 7}`), ce qui force `q₀ c = 2k + 4 + 4m < 3 q₀`, donc `c = 2`.
   - En éliminant `4m = 2q₀ - 2k - 4` dans `4(k^2 + k + 1) = (4m) q₀`, on obtient exactement l'identité quadratique :
     $$(4k + q₀ + 2)^2 + 16 = (3q₀ - 2)^2.$$
   - Mais pour `a := 4k + q₀ + 2` et `b := 3q₀ - 2`, on a `a ≥ 9` (`k ≥ 1, q₀ ≥ 3`) et `a^2 < b^2 ⇒ a + 1 ≤ b ⇒ (a + 1)^2 ≤ b^2 = a^2 + 16 ⇒ 2a + 1 ≤ 16`, absurde (`2a + 1 ≥ 19`) !
   - **Impact sur `AssemblyStatusV8`/`V9`** : sur `ResLockCOmegaGe3G1V8`/`V9` (`α = 1`, `g = 1`), lorsque `e₀ = 1` (`P.p = q₀^2 + q₀ + 1`), on a `q₀^2 + q₀ + 2 = P.p + 1 = 2 P.s P.v^2`, donc tout facteur premier impair `q ∣ P.s * P.v^2` vérifie `¬ (q₀^2 ∣ q^2 + q + 1)`.

---

### 2.2 Miracle Produit sur `S_{pure-v}` & Dominance Verrou C `≥ 92 %` à `N = 24` (`Thm 2`)

- **Définition transparente** : `pureVPreimagesValSum P` somme `(σ 1 (r ^ (2 * e_r))).factorization P.p` sur `S_{pure-v} := P.m.primeFactors \ P.index.primeFactors` (les premiers qui divisent **uniquement `P.v`** et ni `P.s` ni `P.u`).
- **Miracle Produit `100 % ℕ` (valable sans `P.m < P.p^P.α`, donc en Verrou B ET Verrou C !)** :
  Chaque `r ∈ S_{pure-v}` vérifie `P.m.factorization r = P.v.factorization r`, donc `∏_{r ∈ S_{pure-v}} r^{e_r} ∣ P.v`. Par `eulerPreimages_product_miracle_pure_nat` (`T22`), on obtient :
  $$P.p^{\text{pureVPreimagesValSum } P} < 2 \cdot P.v^2, \qquad \text{pureVPreimagesValSum } P + \sum_{r \in P.\text{index}.\text{primeFactors}} v_p(\sigma(r^{2e_r})) = P.\alpha.$$
- **Dominance linéaire en Verrou C (`N = 24`, coût `B` nul)** :
  Pour tout `5 ≤ P.α` et `1 ≤ N`, en élevant à `N + 1` et en couplant à `(4 P.v)^{N+1} < K(1/N)^N P.p^{P.α + N + 2}` (`alpha_ge_five_euler_abc_four_v_param`, `T19`) :
  $$4^{2(N+1)} \cdot P.p^{(N+1) \cdot \text{pureVPreimagesValSum } P} < 2^{N+1} \cdot K(1/N)^{2N} \cdot P.p^{2(P.\alpha + N + 2)}.$$
  À **`N = 24`** (dont le seuil `K(1/24)^{48} ≤ P.p` est absorbé **sans aucune hausse de `B`** dans `AssemblyStatusV8`/`V9` puisque `K(1/24)^{72} ≤ B_S`), comme `2^{25} < 4^{50}` et `K(1/24)^{48} ≤ P.p`, il vient `P.p^{25 \cdot A_{pure}} < P.p^{2 P.\alpha + 53}`, d'où :
  $$25 \cdot \text{pureVPreimagesValSum } P \le 2 \cdot P.\alpha + 52 \quad \Longrightarrow \quad 23 \cdot P.\alpha \le 25 \cdot \left(\sum_{r \in P.\text{index}.\text{primeFactors}} v_p(\sigma(r^{2e_r}))\right) + 52.$$
  Ainsi **≥ 92 % (`23/25`)** de `P.p^{P.α}` provient des facteurs de `P.index` même lorsque `P.p^{P.α} < P.m` (Verrou C) ! Et à `P.α = 5`, `25 * 3 = 75 > 62` force `pureVPreimagesValSum P ≤ 2` (et `3 ≤ pureVPreimagesValSum P ⇒ P.p < K(1/24)^4 ∧ P.p < K(1/96)^3`).

---

### 2.3 Fermeture complète de `5 ≤ P.α ∧ omega P.index ≤ 2` (`Thm 3`–`Thm 6`) & Théorème Maître `omega_index_le_two_complete_finite_of_abc` (`Thm 7`, `0 Poly = 0`)

L'architecture des blocs 2–3 ferme **100 %** des cas `omega P.index ≤ 2` pour **tous `P.α ≥ 1`** (Verrous A, B et C) sous `EffectiveABC` seul (**zéro `JointRadicalBoundStmt`, zéro `Poly = 0`**) :

1. **Cas `sB = 1` à `N = 6` (`Thm 3` — couvre tout `ω(d) = 1` et `ω(d) = 2 ∧ sB = 1`)** :
   - Ici `P.p^k + 1 = 2 y^2` (`k = (P.α + 1)/2 ≥ 3`, `P.s = sA`, `σ(p^{k-1}) = sA x^2 < 2 p^{k-1}`).
   - `abc` à `N = 6` sur `1 + p^k = 2 y^2` (`rad ≤ 2 p y`) donne `y^5 < 2 K(1/6)^6 p^7`, puis `p^{5k-14} < 128 K(1/6)^{12} < K(1/6)^{15}` (car `128 < 7^3 < K(1/6)^3`), et comme `k ≤ 3(5k - 14)` pour `k ≥ 3` :
     $$P.p^k < K(1/6)^{45} \implies P.p^{P.\alpha} < K(1/6)^{90}, \qquad sA < P.p^k < K(1/6)^{45}.$$
   - Si `ω(d) = 1`, `rad(d) = sA < K(1/6)^{45}`. Si `ω(d) = 2`, `P.index.primeFactors = {q₂, sA}` ; le lemme `prime_component_abc_two_primes_o2c` sur `1 + (q₂ - 1) σ(q₂^{2e₂}) = q₂^{2e₂+1}` à `N = 6` donne `q₂^4 < K(1/6)^6 (p \cdot sA)^7 < K(1/6)^{636}`, soit `q₂ < K(1/6)^{159}` et **`rad(P.index) = q₂ \cdot sA < K(1/6)^{204}`**.

2. **Cas `3 ≤ sB` et `9 ≤ P.α` (`5 ≤ k`) à `N = 96` (`Thm 4`)** :
   - `3 ≤ sA, sB`, `Nat.Coprime sA sB` et `ω(d) ≤ 2` forcent `sA, sB` premiers distincts, `P.index.primeFactors = {sA, sB}` et **`rad(P.index) = P.s < P.p^{P.α}`**. On montre uniformément `P.p^{P.α} < K(1/96)^{166}` via quatre branches disjointes :
     - **Branche `2 ≤ eB`** : `prime_component_abc_two_primes_o2c` (`N = 96`) sur `sB` (`2 eB + 1 ≥ 5`) donne `sB^{286} < K^{96} (p \cdot sA)^{97}` ; avec `p^k < 2 sB y^2` et `sA x^2 < 2 p^{k-1}`, `y ≤ v` donne `p^{189k} < 2^{383} K^{96} v^{572}` ; `real_pow_euler_elim_o2c` (`(4v)^{97} < K^{96} p^{2k+97}`, `2^{383} < 4^{572}`) donne `p^{17189k - 55484} < K^{64224}`, d'où `p^k < K^{11}` et **`p^α < K^{22}`**.
     - **Branche `eB = 1 ∧ eA = 1`** : `half_eq_reciprocity_phi3_dvd_pure_nat` borne directement `p^{aA} < p^2 x^4` et `p^{aB} ≤ 7 y^4` ; en multipliant par `p^{A_{pure}} < 2 v^2` (`p^{A_{pure}+aA+aB} = p^{2k-1}`), on obtient `p^{2k-3} < 14 v^6`. `real_pow_euler_elim_o2c` (`14 < 4^6`) donne `p^{182k - 873} < K^{576}` (`7k ≤ 182k - 873` pour `k ≥ 5`), soit `p^k < K^{83}` et **`p^α < K^{166}`**.
     - **Branche `eB = 1 ∧ 2 ≤ eA ∧ 7 ≤ k`** : `abc` sur `sA` donne l'inégalité couplée `p^{189k - 383} y^{194} < K^{96} x^{572}` ; avec `1 ≤ y` et `x ≤ v`, `real_pow_euler_elim_o2c` donne `p^{17189k - 92635} < K^{64224}` (`3900 k ≤ 17189 k - 92635` pour `k ≥ 7`), d'où `p^k < K^{17}` et **`p^α < K^{34}`**.
     - **Branche `k = 5 (α = 9) ∧ eB = 1 ∧ 2 ≤ eA`** (5 sous-cas exhaustifs → `p < K^6 ⇒ p^9 < K^{54}`) :
       - `3 ≤ eA` : `sA^{478} < K^{96} (p \cdot sB)^{97}` ⇒ `p^{26718} < K^{101088}` ⇒ `p < K^4` ;
       - `eA = 2 ∧ 1 ≤ aB` : `p ≤ 7 y^4` couplé à `p^{562} y^{766} < K^{96} v^{572}` via `real_pow_euler_y_elim_o2c` ⇒ `p^{47542} < K^{256896}` ⇒ `p < K^6` ;
       - `eA = 2 ∧ aB = 0 ∧ 3 ≤ A_{pure}` : `Thm 2` (`N = 96`, `α = 9`) ⇒ `p^{77} < K^{192}` ⇒ `p < K^3` ;
       - `eA = 2 ∧ aB = 0 ∧ 7 ≤ aA ∧ ¬ sB ∣ σ(sA^4)` : `abc` sans `sB` donne `sA^{286} < K^{96} p^{97}` ⇒ `p^{40355} < K^{64224}` ⇒ `p < K^2` ;
       - `eA = 2 ∧ aB = 0 ∧ 7 ≤ aA ∧ sB ∣ σ(sA^4)` : `p^7 sB ∣ σ(sA^4) < 2 sA^4` entraîne **`x^8 < 64 p^4 y^2`**, qui par `real_pow_cancel_xy_o2c` annule **simultanément `x` et `y`** contre `p^{562} y^{194} < K^{96} x^{572}` (`64 < 10^2 < K^2`) ⇒ `p^{1104} < K^{956}` ⇒ **`p < K`** !

3. **Cas `3 ≤ sB` et `P.α = 5` (`k = 3`) à `N = 96` (`Thm 5`)** :
   - `alpha_five_exact_three_factorization` + `alpha_five_pairwise_product_and_eisenstein_tight` donnent `s₀ = g, s₁ = g sB, g ∣ 3`, `P.index.primeFactors = {s₂, sB}`, `rad(d) = P.s < P.p^5`, et **`p (z₁ z₂)^2 < 6 v^2`**.
   - Si `3 ≤ A_{pure}`, `Thm 2` donne `p < K^3`. Si `eA = 1 ∧ eB = 1`, `alpha_ge_five_sigma_p_divisors_phi3_pure_nat` donne `aA ≤ 1` et `aB ≤ 1`, contredisant `A_{pure} + aA + aB = 5`.
   - Les 3 régimes restants (`2 ≤ eA ∧ 2 ≤ eB`, `2 ≤ eA ∧ eB = 1` et son miroir exact `eA = 1 ∧ 2 ≤ eB`) suivent la même structure à 4 sous-cas que `k = 5`, avec le couplage `p (z₁ z₂)^2 < 6 v^2` et l'annulation croisée `z₁, z₂` (`z₂^8 < 192 p^3 z₁^2` en sous-cas `3d`, `z₁^8 < 2 p^3 z₂^2` en sous-cas `4d`), aboutissant uniformément à **`p < K(1/96)^{12}`**, **`p^5 < K(1/96)^{60}`** et **`rad(P.index) < K(1/96)^{60}`**.

4. **Synthèse & Unification globale (`Thm 6` + `Thm 7` `omega_index_le_two_complete_finite_of_abc`)** :
   - `Thm 6` combine `Thm 3, 4, 5` : pour tout `5 ≤ P.α ∧ omega P.index ≤ 2`, `(radical P.index : ℝ) < max (K(1/6)^204) (K(1/96)^166)`, d'où `n < B₅` par `bounded_radical_index_odd_perfect_effective_bound`.
   - `Thm 7` réunit **tous `P.α ≥ 1`** avec `omega P.index ≤ 2` via `B := max (max B₁ B₂) B₅` (`B₁` pour `P.α = 1 ∧ ω(d) = 1` via `DrisNarrowBandABC`, `B₂` pour `P.α = 1 ∧ ω(d) = 2` via `LockCOmegaTwoComplete` [`T10`], `B₅` pour `5 ≤ P.α ∧ ω(d) ≤ 2`), prouvant `S_le2.Finite` et la borne uniforme sous les **4 variantes *abc*** (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`), **zéro `Poly = 0`**.

---

### 2.4 Split-Miracle `P.α = 5 ∧ P.p % 3 = 2` (`Thm 8`)

Sous `P.α = 5`, `P.m < P.p^5` et `P.p % 3 = 2` (donc `n < P.p^{15}`) :
1. **Élimination `q ∣ (P.p + 1)/2` à `e_q = 2, a_q = 2` à `N = 24` (coût `B` nul)** :
   `2 k q = P.p + 1` et `P.p ∣ σ(q^4)` impliquent `P.p ∣ 16k^4 + 8k^3 + 4k^2 + 2k + 1 ≤ 31 k^4`, donc `16 q^4 P.p ≤ 31 (P.p + 1)^4 < 80 P.p^4` (pour `P.p ≥ 5`), soit `q^4 < 5 P.p^3`. Chaîné avec `component_abc_a2_e2_lower_q_o2c` à `N = 24` (`p^{25} < K(1/24)^{24} q^{30}`) et `5 < 7 < K(1/24)` : `p^{10} < K(1/24)^{126}` ⇒ `p < K(1/24)^{13}` ⇒ **`n < K(1/24)^{195}`**.
2. **Relèvement `4 ≤ (eulerPreimages P).card` hors `max (K(1/24)^{3240}) (K(1/96)^{2055})`** :
   - Hors `K(1/24)^{3240}`, `T14` + `T19` donnent `2 ≤ e_q`, `a_q ≤ 2` et `a_q = 2 ⇒ e_q = 2`.
   - **Kill `q ∈ S_{uv}` à `a_q = 2`** : si `¬ q ∣ P.s`, `R := S_p \ {q}` a `A(R) = 3`, donc `p^3 < 2 M^4` (`eulerPreimages_product_miracle_pure_nat`) et `q^2 M ∣ P.u P.v < 2 P.v^2`, soit `q^8 p^3 < 32 v^8`. Par `component_abc_a2_e2_lower_q_o2c` (`N = 96`) + Euler-*abc* (`N = 96`) : `p^{20906} < K(1/96)^{152832}` ⇒ `p < K(1/96)^8` ⇒ **`n < K(1/96)^{120}`**.
   - **Unicité de `a_q = 2`** : si deux premiers distincts `q₁, q₂ ∈ S_p` ont `a_{q₁} = a_{q₂} = 2`, alors `R := S_p \ {q₁, q₂}` a `A(R) = 1`, donc `p < 2 M^4` et `q₁ q₂ M ∣ P.u P.v < 2 P.v^2`, soit `(q₁ q₂)^4 p < 32 v^8`. Chaîné à `N = 96` : `p^{1118} < K(1/96)^{152832}` ⇒ `p < K(1/96)^{137}` ⇒ **`n < K(1/96)^{2055}`**.
   - Puisque `∑_{q ∈ S_p} a_q = 5` et qu'au plus un premier atteint `a_q = 2` (les autres ayant `a_q = 1`), on obtient **`4 ≤ (eulerPreimages P).card`**, et l'éventuel unique `q` à `v_p = 2` vérifie **`q ∣ P.s ∧ ¬ (q ∣ (P.p + 1) / 2)`**.

---

### 2.5 Ponts directs sur `AssemblyStatusV8` (`Thm 9`) et `AssemblyStatusV9` (`Thm 10`) & Filtre anti-*spoof* (`Thm 11`)

- **`Thm 9` (`assembly_v8_omega_index_ge_three_and_verrou_c_bridge`)** : dès `max (K(1/6)^204) (K(1/96)^166) ≤ (R : ℝ)` :
  - Tout contre-exemple éventuel aux verrous `ResLockBNot3V8`, `ResLockBAlpha5V8`, `ResLockBAlphaGe17V8` et `ResLockCAlphaGe5V8` vérifie `R < radical P.index`, donc `Thm 6` force **`3 ≤ omega P.index`** (alignant ces 4 verrous avec `ResLockCOmegaGe3G1V8` et `ResLockCOmegaGe3GGt1V8`) ;
  - `ResLockBAlpha5V8` hérite du Split-Miracle `Thm 8` ;
  - `ResLockCAlphaGe5V8` hérite de la dominance Verrou C ≥ 92 % (`Thm 2`, `N = 24`) ;
  - `ResLockCOmegaGe3G1V8` avec `e₀ = 1` hérite du kill quadratique `Thm 1(d)` : `¬ (q₀^2 ∣ q^2 + q + 1)` pour tout `q` impair divisant `P.s * P.v^2`.
- **`Thm 10` (`assembly_v9_omega_index_ge_three_and_verrou_c_bridge`)** : dans `AssemblyStatusV9.lean` (`ll. 61–197`), chacun des 5 prédicats `ResLockBNot3V9`, `ResLockBAlpha5V9`, `ResLockBAlphaGe17V9`, `ResLockCAlphaGe5V9` et `ResLockCOmegaGe3G1V9` contient son homologue `V8` en premier champ `.1` (tandis que `ResLockCOmegaGe3GGt1V9` possède déjà `3 ≤ omega P.index` via `h.1.1.1.1.1`). Les 5 conjonctions exactes de `Thm 9` se transportent donc directement vers `V9` par simple projection `.1`.
- **Anti-*spoof* (`Thm 11`, `descartesSpoof_and_omega_index_le_two_filter`)** :
  `descartesSpoof = 198585576189 = 22021 * 3003^2` a pour indice formel `819 = 3^2 * 7 * 13` et **`omega 819 = 3`** (la réduction `omega P.index ≤ 2` n'accepte donc pas le faux-positif de Descartes, qui échoue déjà sur `¬ Nat.Prime 22021` et `¬ Nat.Perfect 198585576189`), et `Thm 11` certifie en `100 % ℕ` les témoins exacts `(313, 3, 49, 312901)` pour `(a)`, `(13, 61, 3)` pour `(c)`, et `(7, 29)` pour `(d)`.

---

## 3. Spécification exacte d'interface & Correctifs obligatoires de `lean-prover`

### 3.1 En-tête, imports & fermeture (`module` Lean `v4.37.0`)

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.AssemblyStatusV8
public import Strategy.Proofs.AssemblyStatusV9

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.AlphaGeFiveStructure
import Strategy.Proofs.DrisNarrowBandABC
import Strategy.Proofs.LockBAlphaFiveAndPadicTight
import Strategy.Proofs.LockBAlphaFiveJointRadical
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockBProductMiracleAndVoletA
import Strategy.Proofs.LockCEoThreeFourTight
import Strategy.Proofs.LockCOmegaTwoComplete
import Strategy.Proofs.MultiComponentABC
import Strategy.Proofs.ResidualLocksTight
import Strategy.Proofs.SmallEulerPowerBounds

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma
```

Fermeture en fin de fichier :
```lean
end Strategy.Proofs

end
```
Export dans `strategy/Strategy/Proofs.lean` (ajout d'une seule ligne en fin de fichier) :
```lean
public import Strategy.Proofs.OmegaIndexLeTwoComplete
```

### 3.2 Inventaire exact des déclarations publiques (`1` `@[expose] def` + `11` théorèmes, `0` `instance` [`IMP-06`])

- `@[expose] def pureVPreimagesValSum` (`rfl`-transparent hors module)
1. `half_eq_reciprocity_phi3_dvd_pure_nat` (`Bloc 1`, `100 % ℕ`)
2. `pure_v_product_miracle_and_verrou_c_dominance` (`Bloc 1`, `100 % ℕ` + `EffectiveABC`)
3. `alpha_ge_five_omega_index_le_two_sB_one_abc_bound` (`Bloc 2`, `sB = 1` à `N = 6`)
4. `alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound` (`Bloc 2`, `3 ≤ sB` et `9 ≤ P.α` à `N = 96`)
5. `alpha_five_omega_index_eq_two_abc_bound` (`Bloc 2`, `3 ≤ sB` et `P.α = 5` à `N = 96`)
6. `alpha_ge_five_omega_index_le_two_rad_and_n_bound` (`Bloc 2`, synthèse `5 ≤ P.α ∧ omega P.index ≤ 2`)
7. `omega_index_le_two_complete_finite_of_abc` (`Bloc 3`, THÉORÈME MAÎTRE GLOBAL, `0 Poly = 0`, 4 variantes *abc*)
8. `lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc` (`Bloc 4`, Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`)
9. `assembly_v8_omega_index_ge_three_and_verrou_c_bridge` (`Bloc 4`, Pont `AssemblyStatusV8`)
10. `assembly_v9_omega_index_ge_three_and_verrou_c_bridge` (`Bloc 4`, Pont `AssemblyStatusV9`)
11. `descartesSpoof_and_omega_index_le_two_filter` (`Bloc 4`, filtre anti-*spoof* `100 % ℕ`)

### 3.3 Les 5 correctifs tactiques obligatoires (sur `sprint_40/41` probes sous `-DwarningAsError=true`)

1. **Boucles `simp` / `maxRecDepth` / `unusedSimpArgs`** : ne jamais combiner `mul_comm` + `mul_left_comm` + `mul_assoc` dans `simp only [...]` (`real_pow_euler_y_elim_o2c`, `real_pow_cancel_xy_o2c`) ; employer `ac_rfl`, `ring_nf` ciblé, ou `calc` + `mul_pow` + `← pow_mul` + `congr` avec égalités d'exposants par `by decide` / `ring`.
2. **Métavariables non instanciées dans `(by positivity)`** : dans `real_pow_euler_elim_o2c`, `real_pow_euler_y_elim_o2c`, `real_pow_cancel_xy_o2c`, ordonner les hypothèses structurelles (`hstep`, `heul`, `hC`, `hpy`) **avant** les témoins de positivité ou passer explicitement `hp`, `hv`, `hC0` pour éviter que `positivity` ne tourne sur `?m`.
3. **Produits `ℕ` dans les exposants** : remplacer les `try rw [show 2 * 97 = 194 by decide]` / `simp only [mul_assoc, ...]` sur les exposants (`2 * 97 = 194`, `4 * 102 = 408`, etc.) par des réécritures ciblées explicites (`by decide` / `norm_num`) sans `try` silencieux ni arguments inutilisés.
4. **`dsimp` / `rwa` inutiles (`ll. 1432, 1437` de la sonde)** : ne pas invoquer `dsimp only [OddPerfectParams.m]` lorsque `OddPerfectParams.m` n'est pas présent dans le but ; utiliser `rw` explicite au lieu de `rwa` sur `eA` vs `2 * 2`.
5. **Timeout `maxHeartbeats` (`whnf`) dans `alpha_five_omega_index_eq_two_abc_bound` (ainsi que `Thm 4` et `Thm 8`)** : extraire les sous-cas internes en `private theorem ..._o2c` (selon les `Slices 3–9` ci-dessous), nettoyer le contexte (`clear`) avant `linarith` / `nlinarith`, et utiliser `omega` / `nlinarith only [...]` sur les relations linéaires telles que `2 * (g * y₀ ^ 2) = P.p + 1`.

---

## 4. Plan de formalisation incrémentale par tranches atomiques (`Slice 0`–`Slice 10`)

**Règle impérative de compilation** : ajouter les déclarations tranche par tranche (**250–340 lignes/tranche**, jamais `> 600` lignes entre deux compilations) et exécuter après **chaque** tranche :
```bash
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean
```

| Tranche | Lignes ajoutées | Cumul approx. | Contenu exact (privé + public) | Porte obligatoire |
| :---: | :---: | :---: | :--- | :--- |
| **Slice 0** | ~275 l. | 1–275 | En-tête `module`, `public import` (`AssemblyStatusV8`, `AssemblyStatusV9`, `ExternalConjectures`, etc.) & `import` privés, `public section`, `namespace Strategy.Proofs`, `@[expose] def pureVPreimagesValSum`, helpers `m_pos_o2c` .. `real_pow_cancel_xy_o2c` (avec correctifs #1–#3), fermeture provisoire `end Strategy.Proofs` / `end` | `lake env lean -DwarningAsError=true` (`exit 0`, 0 warning) |
| **Slice 1** | ~315 l. | 276–590 | Helpers `sigma_prime_pow_dvd_index_mul_o2c` .. `quadratic_discriminant_sixteen_contra_o2c` (~164 l.) + **Thm 2** `pure_v_product_miracle_and_verrou_c_dominance` (~152 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 2** | ~290 l. | 591–880 | **Thm 1** `half_eq_reciprocity_phi3_dvd_pure_nat` (~217 l.) + helper `component_abc_a2_e2_lower_q_o2c` (~72 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 3** | ~340 l. | 881–1220 | **Thm 3** `alpha_ge_five_omega_index_le_two_sB_one_abc_bound` (~176 l.) + helpers privés de `Thm 4` (`k_ge_five_eB2_o2c`, `k_ge_five_eA1_eB1_o2c`, `k_ge_seven_o2c`, ~165 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 4** | ~330 l. | 1221–1550 | Helper privé `k_eq_five_subcases_o2c` (~215 l.) + **Thm 4** `alpha_ge_five_omega_index_eq_two_k_ge_five_abc_bound` (~115 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 5** | ~285 l. | 1551–1835 | Helper privé `alpha_five_eq2_setup_and_case2_o2c` (factorisation `s₀, s₁, s₂, sB`, `hpf_2B`, `hxy_A_of_eA2`, `hxy_B_of_eB2`, `Case 1 eA=1∧eB=1`, `Case 2 2≤eA∧2≤eB`) | Idem (`exit 0`, 0 warning) |
| **Slice 6** | ~260 l. | 1836–2095 | Helper privé `alpha_five_eq2_case3_o2c` (`Case 3 : 2 ≤ eA ∧ eB = 1`, sous-cas 3a–3d) | Idem (`exit 0`, 0 warning) |
| **Slice 7** | ~265 l. | 2096–2360 | Helper privé `alpha_five_eq2_case4_o2c` (`Case 4 : eA = 1 ∧ 2 ≤ eB`, sous-cas 4a–4d) + **Thm 5** `alpha_five_omega_index_eq_two_abc_bound` (~50 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 8** | ~285 l. | 2361–2645 | **Thm 6** `alpha_ge_five_omega_index_le_two_rad_and_n_bound` (~36 l.) + **Thm 7** `omega_index_le_two_complete_finite_of_abc` (~64 l.) + helpers privés de `Thm 8` (`split_miracle_hs0_kill_o2c`, `split_miracle_uv_miracle_o2c`, ~185 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 9** | ~255 l. | 2646–2900 | Helper privé `split_miracle_a2_dvd_s_and_uniq_o2c` (~170 l.) + **Thm 8** `lock_b_alpha_five_p_mod_three_eq_two_split_miracle_abc` (~85 l.) | Idem (`exit 0`, 0 warning) |
| **Slice 10** | ~160 l. | 2901–3060 | **Thm 9** `assembly_v8_omega_index_ge_three_and_verrou_c_bridge` (~83 l.) + **Thm 10** `assembly_v9_omega_index_ge_three_and_verrou_c_bridge` (~25 l.) + **Thm 11** `descartesSpoof_and_omega_index_le_two_filter` (~35 l.) + fermeture `end Strategy.Proofs` / `end` + export dans `strategy/Strategy/Proofs.lean` | `lake env lean -DwarningAsError=true` sur `OmegaIndexLeTwoComplete.lean` & `Proofs.lean` + `lake build` |

---

## 5. Checklist de vérification & d'audit post-formalisation (`proof-auditor`)

1. **Compilation zéro-avertissement** :
   - `lake env lean -DwarningAsError=true strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean`
   - `lake env lean -DwarningAsError=true strategy/Strategy/Proofs.lean`
   - `lake build` (`exit 0`, aucun nouveau `sorry` hors `OddPerfect.lean` & `EvenPerfect.lean`).
2. **Hygiène & isolation** :
   - `grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/` (strictement les 2 conjectures ouvertes connues) ;
   - `grep -rn 'Strategy' assumptions/` (vide — `IMP-01`) ;
   - `grep -rnE '\binstance\b' strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean` (vide — `IMP-06`).
3. **Transparence `rfl` + `#print axioms` (`11/11` purs dans `{propext, Classical.choice, Quot.sound}`)** :
   - Vérifier `pureVPreimagesValSum P = ... := rfl` hors module ;
   - Vérifier `#print axioms` sur les **11 théorèmes publics** (`half_eq_reciprocity_phi3_dvd_pure_nat` .. `descartesSpoof_and_omega_index_le_two_filter`).
4. **Batterie arithmétique exacte (`0 float`)** :
   - `python3 proofs_or_notes/scripts/sprint_39_trackB_t24_exact_verify.py` (`exit 0`, `6/6` batteries PASS).
