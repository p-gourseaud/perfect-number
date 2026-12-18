# DAG Track B — Sprint 22 (Cycle 48) : **`T14a` — Verrou B `α = 5` (Percée 3D + Candidat A complet) & Verrou C `3 ≤ e₀` (Percée 3E+ / 1B.2, Bonus `e₀ = 2` & `CheckHigherABC.lean`)**

- **Date** : `2026-12-18` (Sprint 22 / Cycle 48 — Voie exploratoire parallèle Track B, isolation absolue lecture seule sur `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`)
- **Piste cible** : **`T14a`** (`state/backlog.md`, première piste `todo` Track B, distincte de la piste P1 Track A `T13b`)
- **Statut global (strict anti-hallucination)** :
  - **Batteries Python/SymPy/Fraction 100 % exactes (ZERO `float`)** : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** via :
    * [`sprint_22_trackB_extra_verify.py`](../scripts/sprint_22_trackB_extra_verify.py) (`exit 0` en **`0.05 s`**, 100 % PASS) ;
    * [`sprint_22_trackB_verify.py`](../scripts/sprint_22_trackB_verify.py) (Batteries 1, 2, 3 et 4.1 100 % PASS — 524 exemples réels 3D, 112 vrais témoins 3E+, rangs exacts `10/10` et `15/15`, 1 331 triplets norme cubique ; l'unique assertion finale ligne 913 a capté la distinction `E_rad_tight(96) = 206` vs `E_rad_q03(96) = 492` dans `A3` de Sprint 20) ;
  - **Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`)** : script prêt [`sprint_22_trackB_lean_probes.py`](../scripts/sprint_22_trackB_lean_probes.py) (Sondes A–D ; exécution `computational-prober` en cours / à relancer en tête de Track A si interrompue par le budget de 18 min) ;
  - **Chaînes déductives complètes (Module 1 `LockBAlphaFiveJointRadical.lean` ~1 150 l. + Module 2 `LockCEoGeThreeComplete.lean` ~750 l.)** : **`[ESQUISSE COMPLÈTE]`** — **PRÊTES À FORMALISER PAR TRACK A** (`0 instance` [`IMP-06`], strict anti-`IMP-01..14`) ;
  - **Frontières irréductibles & correctifs d'erreurs détectées (`CheckHigherABC.lean`, `(a = 2, e = 1)` Pell, `ω(d) → ∞`, `e₀ ∈ {1, 2}`, réfutation du contre-exemple d'échelle Sprint 21, alerte `M_J^8`, alerte `N_min = 444 vs 397`, bug `p_fake = 25` à `e = 1`)** : **`[RÉFUTÉ + CONTRE-EXEMPLE]`** / **`[CONJECTURE / NON PROUVÉ]`** (fiche de blocage stricte en 5 sections en Section 6).

---

## 1. Synthèse des percées & tableau de statuts (anti-hallucination)

| ID | Volet | Résultat mathématique exact | Statut | Gain par rapport à `AssemblyStatusV5` & `T13b` |
| :---: | :---: | :--- | :---: | :--- |
| **3D** | Volet B (`hJ` seul) | **Percée 3D sur `S_p = eulerPreimages P`** (`1 ≤ r = |S_p| ≤ P.α`, `Fin (r + 1)` à **`η = 1 / 24`**) : `R_joint ∣ P.p ((P.p-1)/2) (∏ (q_i-1)/2) rad(P.m)`, borne maître `p^((2α-1) - (5α/2+1)η) < (C/30) m` ⇒ **ferme 100 % de `P.α = 5 ∧ P.m < P.p ^ 5` (`n < (C/30)^5`) ET `P.α = 5 ∧ P.m < P.p ^ 8` (`n < (C/30)^48`)**, **SANS `ω(d) ≤ K_d` ni `EffectiveABC`**, avec au plus 5 hypersurfaces `Poly_3D 1..5`, + extension `5 ≤ α, |S_p| ≤ K_p, m^5 < (p^α)^8` | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (524 ex., rang `10/10` & `15/15`) | **SUPPRIME 100 % `hResB_alpha5_J` en Volet B (6 → 5 verrous !)**, même pour `ω(d) → ∞`, et coupe `P.p ^ 8 ≤ P.m` dans Verrou C1 ! |
| **CA** | Volet A (0 `Poly`) | **Candidat A COMPLET (`3 ≤ v_p(σ(q^(2e)))` pour TOUT `e ≥ 1`)** sous `EffectiveABC` seul à `ε = 1/24` : **(i)** `(E1)` constante `1` ferme uniformément `(a ≥ 3, e ≥ 2)` (`n < K^36`), `(5, 1)` (`n < K^54`), `(2, e ≥ 4)` (`n < K^72`), `(2, 3)` (`n < K^3240`) ; **(ii) PERCÉE `(a ∈ {3, 4}, e = 1)`** (réfute le contre-exemple d'échelle Sprint 21 !) : si `q ∣ P.s P.v`, **contradiction pure `ℕ` (`0 < R_{1,2} < p^3`, ZERO *abc*, ZERO `m < p^5`)** ; si `q ∣ P.u < 2v`, `(4v)^25 < K^24 p^31` ⇒ **`4^25 p^13 < K^48`**, **`n < K^56 < K^144 ≤ B`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (0 hit / 159 premiers `p ≤ 5000`, 824 div.) | Force sur **100 % de `ResLockBAlpha5V5`** en Volet A (**0 `Poly = 0`, 0 hausse de `B`**, absorbé dans `hB_S`) : **`∀ q ∈ S_p, v_p ≤ 2`**, **`3 ≤ |S_p| ≤ 5`**, **`v_p = 2 → e ≤ 3`**, et **`p % 3 = 2 → ∀ q ∈ S_p, 2 ≤ e`** ! |
| **3E+** | Volet B (`hJ` seul) | **Percée 3E+ (1B.2) — Fermeture UNIVERSELLE `3 ≤ e₀`** (`Fin k` mixte `{Eq 0 = habc2_eq/G, Eq j}` + `eq1` + `B1`) à **`η = ε = 1 / 44`** (indépendant de `k` !) : pour **TOUT `k ≥ 1`, TOUT `q₀` (même `q₀ < q_max`), TOUT `3 ≤ e₀`, TOUS `e_j ≥ 1` (même `e_j = 1`), TOUT `g ≥ 1` (y compris `g = 1` et `1 < g_unram`)** ⇒ **`rad(d) < M ^ 6`**, **`q₀^(2e₀+1) < M ^ 42`**, **`B < M ^ 6`** (avec `M = max (max C_k (K_J (1/44))) 1`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (112 vrais témoins dont `g=1` et `q₀∣s`, rang `10/10`) | **Élimine 100 % du mur post-`T13b` (`e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}`)** et **abaisse le plafond Volet B de `e₀ ≤ 4` (V5) / `e₀ ≤ 3` (`T13b`) à `e₀ ≤ 2` COMPLET** pour tout `k ≤ K_d` ! |
| **E2** | Volet B (`hJ` seul) | **Bonus `e₀ = 2` sous 3E+** : **(i)** tout `g ≥ 1` à `η = ε = 1 / 150` (`N_min = 76`), si `∃ j ≠ i₀, 2 ≤ e_j ∧ (q₀ < q_j ∨ q₀ ∣ σ(q_j^{2e_j}))` ⇒ `rad(d) < 4^10 M^30` ; **(ii)** `g = 1` (sans `eq1`) à `η = 1 / 26` (`N_min = 14`), si `∃ j ≠ i₀, q₀ < q_j ∨ q₀ ∣ σ(q_j^{2e_j})` (même `e_j = 1` !) ⇒ `rad(d) < 8 M^6` | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Coupe massivement le régime résiduel `e₀ = 2` dans `hResC_g1_J` et `hResC_gt1_J` |
| **PN** | Pur `ℕ` (0 `abc`, 0 `Poly`) | **Kills 100 % purs `ℕ` sur `ω(d) = 3, q₀ = q_max, e₁ = 1, e₂ = 2`** (`b = v_{q₀}(σ(q₂^4))`) : `b = 0 → False` ; `b = 1 ∧ q₀ = Φ₃(q₁) → False` ; `e₀ = 3 ∧ 1 < g ∧ b = 1 → False` (`σ(31^4) = 5·11·17351` ; `σ(5^6) = 19531` premier ≡ 1 [3] ⇒ `3 ∣ Φ₃(19531)`) | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Renforce gratuitement Volet A (0 `abc`, 0 `Poly = 0`) |
| **CH** | Audit externe | **`external/bridges/CheckHigherABC.lean`** (`1 769` l., Lean `v4.34.1`) & `external/openai-math` (`update = none`) : `bridge_jointRadicalBound` expose uniquement `∃ P ≠ 0` en boîte noire (ni `deg P` ni `P(0,…,0) ≠ 0`) | **`[PROUVÉ LEAN (v4.34.1)]`** + **`[RÉFUTÉ + CONTRE-EXEMPLE]`** (boîte noire `k ≥ 2`) | Clôt factuellement la piste `CheckHigherABC.lean` dans `T14a` |

---

## 2. Vérifications computationnelles exactes & 6 pièges/bugs captés (ZERO `float`)

### 2.1 Scripts exécutés et résultats exacts (`[VÉRIFIÉ NUMÉRIQUEMENT]`)
1. **`python3 proofs_or_notes/scripts/sprint_22_trackB_extra_verify.py`** (**`exit 0` en `0.05 s`**, 100 % `int`/`Fraction`/`SymPy`) :
   - **Candidat A complet** : identités exactes `M^2(q^2 + q + 1) = p^3(p ± 2) + R_{1,2}`, `0` hit de `p^3 ∣ q^2+q+1` sur **159 premiers `p ≤ 5000` (`p ≡ 1 [12]`, 824 diviseurs premiers testés)** (et `0` hit de `p^2 ∣ q^2+q+1` pour `q ∣ p^2 - p + 1`) ; `4^25 p^13 < K(1/24)^48 ⇒ n < K^(720/13) < K^56 < K^144` ; `(E1)` constante `1` `n < K^36, K^54, K^72, K^3240` ; frontière Pell sharp `(p = 181, q = 313, 313^2 + 313 + 1 = 3 · 181^2)` ; correctif spoof `p = 25` à `e = 2`.
   - **Percée 3D à `η = 1/24`** : `Δ₁(5, 8, 1/12) = -1/8 < 0` (échec confirmé), `Δ₁(α, α, 1/24) ≥ 11α/16` (`n < (C/30)^5`), `Δ₁(α, 8α/5, 1/24) ≥ 7α/80` (`n < (C/30)^48` exact), bonus `p ≡ 2 [3]` `β_max = 935/96 > 9`.
   - **Percée 3E+ & bonus `e₀ = 2`** : contre-exemple `M_J^8` (`D₁ = 1000 ⇒ K(1/44) = 1001 > 1^2`), `2^45 < 3^44`, bonus `e₀ = 2` (`N_min = 76`, `N = 150` ; `g = 1` : `N_min = 14`, `N = 26`), vrai seuil `N_min = 444` (`397` et `443` échouent), pur `ℕ` `σ(31^4) = 5·11·17351` & `σ(5^6) = 19531` premier.
2. **`python3 proofs_or_notes/scripts/sprint_22_trackB_verify.py`** (Batteries 1–3 et 4.1 **`100 % PASS`** en `29 s`) :
   - **Batterie 1 (3D)** : **524 exemples réels** (`p ∈ {5, 13, 17, 29, 37, 41, 61, 73, 313, ...}`, `0` échec, dont `q_i = 3`), `min(M_tight / R_joint) = 1`, `min(Borne_stricte / R_joint) = 2407 / 2296 > 1` ; rang exact sur `ℚ` des monômes `deg ≤ 2` : **`10/10` (`r = 2`)** et **`15/15` (`r = 3`)** ; `descartesSpoof` `S_p = ∅` ; témoins `IMP-13` exacts `[(5, 3, 21, 31, 217), (13, 7, 157, 183, 201117), (17, 1, 273, 307, 83811), (313, 157, 1993, 3, 938703)]`.
   - **Batterie 2 (Candidat A)** : tableau `(a, e)` complet, `0` premier `p ≡ 2 [3]` divisant `q^2 + q + 1` sur `q ∈ [1..5000]`, recherche Hensel `p ≤ 500`.
   - **Batterie 3 (3E+)** : **112 vrais témoins premiers** (`e₀ ∈ {3, 4}`, `0` échec, dont `4` témoins **`g = 1`** et **`3` témoins réels `q₀ ∣ s`** `[(5, 4, ...), (37, 4, ...), (293, 3, ...)]` validant l'absorption dans `rad(d) = q₀ R'`), `c₀` toujours pair ; **rang exact sur `ℚ` des monômes `deg ≤ 2` sur `(a₀/c₀, 1/q₁^(2e₁+1), 1/q₂^(2e₂+1))` : `10/10` (plein rang)** sur 30 témoins à `e₁ = e₂ = 1` fixé ET 30 témoins à `(e₁, e₂)` variés !
   - **Batterie 4.1 (Sprint 20 `L3.4`)** : identité `N_uni(X³) = F(X)·Q(X)`, 7 masques non nuls et 1 331 triplets `natDegree` mod 3 vérifiés.
3. **Sondes Lean `v4.37.0`** : [`sprint_22_trackB_lean_probes.py`](../scripts/sprint_22_trackB_lean_probes.py) écrit (Sondes A–D : cœur 3D, cœur Candidat A, cœur 3E+ `rad(d) < M^6`, pur `ℕ` + anti-*spoof*) — à exécuter via `python3 proofs_or_notes/scripts/sprint_22_trackB_lean_probes.py` au démarrage de Track A (`lake env lean --stdin -DwarningAsError=true`).

### 2.2 Les 6 pièges / bugs captés et corrigés par l'audit Sprint 22 (`[RÉFUTÉ + CONTRE-EXEMPLE]`)
1. **Contre-exemple d'échelle Sprint 21 sur `(a ∈ {3, 4}, e = 1)`** : **RÉFUTÉ** — plaçait `q ∣ P.s` de taille `q ~ p^γ` (`γ > 2`), impossible car `q ∣ σ(p^5) = (p+1)(p^2-p+1)(p^2+p+1)` et `R_{1,2} < p^3` ; ferme 100 % de `a ≥ 3` en Volet A !
2. **Alerte `M_J ^ 8` (`sprint_21_trackC_explore.py:726`)** : **RÉFUTÉ** par `C_k = C₁ = 1, D₁ = 1000 ⇒ K_J(1/44) = 1001 > 1^2` (oubli de `D₁ = p₁.roots.sup Rat.den` dans `B1`). **Correctif** : `M := max (max C_k (K_J (1/44))) 1 ⇒ rad(d) < M ^ 6` (ou `M_J := max (max C_k (max C₁ (D₁ + 1))) 2 ⇒ rad(d) < M_J ^ 8`).
3. **Alerte `N_min = 397` (`sprint_21_trackB_verify.py:873`)** : **RÉFUTÉ** (`19·394·314 = 2 350 604 < 2 423 820 = 15·398·406`, `443` échoue aussi) ; vrai seuil **`N_min = 444`** (`3 024 819 > 3 023 775`), `N = 480` passe (et branche 100 % subsumée par 3E+ à `N = 44`).
4. **Piège `η = 1/12` sur Percée 3D `m < p^8`** : `Δ₁(5, 8, 1/12) = -1/8 < 0` → utiliser **`η = 1/24`** (unifie `m < p^5` `n < (C/30)^5` et `m^5 < (p^α)^8` `n < (C/30)^48` avec les mêmes 5 polynômes).
5. **Bug spoof `p_fake = 25` à `e = 1` (`sprint_21_trackB_verify.py:416`)** : `5 ∤ q^2 + q + 1` pour tout `q` ; le vrai témoin utilise **`e = 2`** (`σ(q^4) ≡ 5 [25]` pour tout `q ≡ 1 [5]`, ex. `σ(11^4) = 5 · 3221`).
6. **Piège `A3.1(96)` (`sprint_20_trackB_dag.md` / `sprint_22_trackB_verify.py:913`)** : à `N = 96`, `E_rad_tight = 206` (`57776 / 281`) tandis que `E_rad_q03 = 492` (`138096 / 281`) ; à `N = 480`, `E_rad_tight = 24` et `E_rad_q03 = 56` (exact).

---

## 3. DAG Module 1 — `strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean` (~1 150 l., 2 passes, 0 `instance`)

**Imports publics** : `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Data.Finset.Sort`, `Mathlib.Data.Set.Finite.Basic`, `Assumptions.ExternalConjectures`, `Strategy.Proofs.LockBAlphaFiveAndPadicTight`, `Strategy.Proofs.LockCJointRadicalTight`, `Strategy.Proofs.EvenExponentsObstructions`.
**Invariants** : `module`, `0 sorry`, `0 axiom`, `0 native_decide`, **`0 instance` (`IMP-06`)**, strict anti-`IMP-12`.

### Passe 1 (Blocs 0–2, ~580 lignes) — Socle `S_p` & Percée 3D (Volet B, `hJ` seul)
- **Bloc 0 (`_lb3d`, ~110 l.)** :
  ```lean
  @[expose] def eulerPreimages {n : ℕ} (P : OddPerfectParams n) : Finset ℕ :=
    P.m.primeFactors.filter (fun q ↦ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)))

  @[expose] def eulerPreimagesPoint {n : ℕ} (P : OddPerfectParams n) :
      Fin ((eulerPreimages P).card + 1) → ℚ :=
    let emb := (eulerPreimages P).orderEmbOfFin rfl
    Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
      (fun i ↦ (1 : ℚ) / ((emb i : ℚ) ^ (2 * P.m.factorization (emb i) + 1)))
  ```
  Privés : `two_mul_sigma_lt_three_mul_pow_lb3d` (`q ≥ 3 → 2 * σ(q^(2e)) < 3 * q^(2e)`), `rad_sub_one_dvd_half_lb3d`, `prime_mod_three_eq_one_of_dvd_phi3_lb3d` (`ZMod.pow_card_sub_one_eq_one`), `rpow_to_nat_lt_lb3d`.
- **Bloc 1 (Structure `S_p` & radical joint, ~170 l.)** :
  1. `eulerPreimages_sum_factorization_and_card_bounds` :
     `(∑ q ∈ eulerPreimages P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α ∧ 1 ≤ (eulerPreimages P).card ∧ (eulerPreimages P).card ≤ P.α ∧ P.p ^ P.α ∣ ∏ q ∈ eulerPreimages P, σ 1 (q ^ (2 * P.m.factorization q))`.
  2. `eulerPreimages_joint_radical_dvd_and_bound` : pour toute bijection `q : Fin r → ℕ` sur `eulerPreimages P`, construit le `(r + 1)`-uplet primitif `{p} ∪ S_p`, prouve `q_prod ^ 2 ≤ Q`, `2 ^ r * P.p ^ P.α < 3 ^ r * Q`, `R_joint ∣ P.p * ((P.p - 1) / 2) * (∏ i, (q i - 1) / 2) * radical P.m` (le facteur `2` de `q_i - 1` et `σ(p^α)` est absorbé par `2 ∣ (P.p - 1) / 2` ; aucune divisibilité par `P.p^a` requise grâce à `σ(q_i^(2e_i)) ∣ P.p^α * P.index`), `2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * radical P.m`, et via `fifteen_mul_radical_m_le` : `15 * 2 ^ (r + 1) * R_joint < P.p ^ 2 * q_prod * P.m`.
- **Bloc 2 (Percée 3D sous `hJ : JointRadicalBoundStmt` seul, ~300 l.)** :
  3. `lock_b_eulerPreimages_joint_radical_master` (paramétrique `0 < η < 2/3`, `r : ℕ`) :
     `(P.p : ℝ) ^ ((2 * (P.α : ℝ) - 1) - ((5 / 2 : ℝ) * (P.α : ℝ) + 1) * η) < (C / 30) * (P.m : ℝ)` (avec `(1/2^(r+1)) * (3/2)^(r(1 - 3η/2)) ≤ 1/2`).
  4. **`lock_b_alpha_five_joint_radical_complete`** (à **`η = 1 / 24`**, ferme **100 % `ResLockBAlpha5V5` ET `α = 5 ∧ m < p^8`**, sans `ω(d) ≤ K_d` ni `EffectiveABC` !) :
     ```lean
     theorem lock_b_alpha_five_joint_radical_complete (hJ : JointRadicalBoundStmt) :
         ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (B_B B_C1 : ℕ),
           (∀ r, Poly r ≠ 0) ∧
           ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
             P.α = 5 →
             MvPolynomial.aeval (eulerPreimagesPoint P) (Poly (eulerPreimages P).card) ≠ 0 →
             (P.m < P.p ^ 5 → n < B_B) ∧ (P.m < P.p ^ 8 → n < B_C1)
     ```
  5. `lock_b_alpha_ge_five_bounded_preimages_joint_radical_bound` (`5 ≤ P.α ∧ (eulerPreimages P).card ≤ K_p` à `η = 1/24` ⇒ `P.m < P.p ^ P.α → n < B_B` et `P.m ^ 5 < (P.p ^ P.α) ^ 8 → n < B_C1`), + `lock_b_alpha_fixed_beta_joint_radical` (tout `α₀ ≥ 5`, tout `β < 2α₀ - 1`).

### Passe 2 (Blocs 3–4, ~570 lignes) — Candidat A complet (Volet A, 0 `Poly = 0`) & Anti-*spoof*
- **Bloc 3 (Candidat A — `EffectiveABC` seul à `ε = 1/24`, absorbé dans `hB_S`, ~410 l.)** :
  6. `alpha_five_sigma_p_divisors_not_cube_dvd_phi3` (`100 % ℕ`, zéro `m < p^5`, zéro *abc*) :
     `q ∣ P.s * P.v → ¬ (P.p ^ 3 ∣ q ^ 2 + q + 1)` (et `q ∣ (P.p+1)/2 ∨ q ∣ P.p^2 - P.p + 1 → ¬ (P.p ^ 2 ∣ q ^ 2 + q + 1)`).
  7. `alpha_five_euler_abc_four_v_bound` : `P.α = 5 → (4 * P.v : ℝ) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ 31`.
  8. `alpha_five_preimage_eq1_abc_uniform_bounds` (`(E1)` constante `1` à `ε = 1/24` : `(3 ≤ a, 2 ≤ e) → n < K^36`, `(5, 1) → n < K^54`, `(2, 4 ≤ e) → n < K^72`, `(2, 3) → n < K^3240`).
  9. `alpha_five_preimage_e_one_a_ge_three_abc_bound` (Thm 6 + Thm 7 + `P.u < 2 * P.v` : `P.α = 5 → P.m < P.p ^ 5 → q ∈ eulerPreimages P → e = 1 → 3 ≤ a → 4^25 * P.p^13 < K(1/24)^48 ∧ n < K(1/24)^56`).
  10. **`alpha_five_lock_b_preimages_volet_a_tight`** (corollaire maître Volet A, **0 `Poly = 0`**, **0 hausse de `B`** dans `hB_S` : **`∀ q ∈ eulerPreimages P, v_p ≤ 2`**, **`3 ≤ (eulerPreimages P).card ≤ 5`**, `v_p = 2 → e ≤ 3`, `P.p % 3 = 2 → ∀ q ∈ eulerPreimages P, 2 ≤ e`) + finitude 4-variantes *abc*.
- **Bloc 4 (Filtre anti-*spoof* & témoins, `100 % ℕ`, ~160 l.)** :
  11. `descartesSpoof_and_lock_b_alpha5_joint_radical_filter` (`descartesSpoof` `S_p = ∅`, spoofs `p = 21, 25` [`e = 2`, `16105 = 5 * 3221`], `p = 22021`, `IMP-13` `p ∈ {5, 13, 17, 313}`, frontière Pell sharp `(181, 313)`).

---

## 4. DAG Module 2 — `strategy/Strategy/Proofs/LockCEoGeThreeComplete.lean` (~750 l., 2 passes, 0 `instance`)

**Imports publics** : `Mathlib.Analysis.SpecialFunctions.Pow.Real`, `Mathlib.Data.Finset.Card`, `Mathlib.Data.Set.Finite.Basic`, `Assumptions.ExternalConjectures`, `Strategy.Proofs.LockCJointRadicalV2` (pour `B1 : exists_effective_abc_of_jointRadicalBound`).
**Piège Lean capté** : `eq1_elim_g_t12` est `private` dans `LockCOmegaGeThreeTight.lean:1143` → exposer `alpha_one_eq1_cofactor_abc_bound` (~45 l.) en Bloc 1.

### Passe 1 (Blocs 0–2, ~420 lignes) — Cœur universel Percée 3E+ (`3 ≤ e₀`, tout `k, q₀, e_j, g`)
- **Bloc 0 (`_e3`, ~70 l.)** : auxiliaires privés + point d'évaluation canonique :
  ```lean
  @[expose] noncomputable def mixedEq2EvalPoint {n k : ℕ} (P : OddPerfectParams n)
      (q : Fin k → ℕ) (i₀ : Fin k) : Fin k → ℚ :=
    fun i ↦
      if i = i₀ then
        let q₀ := q i₀
        let g := eulerGeneratorCofactor P q₀
        ((g * (q₀ - 1) - 1 : ℕ) : ℚ) / ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℚ)
      else
        (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))
  ```
- **Bloc 1 (Système mixte `Fin k`, `★_JRB` & `eq1`, ~190 l.)** :
  1. `lock_c_mixed_eq2_system_and_joint_radical` (~95 l.) : construit `(a, b, c : Fin k → ℕ)` (`a₀ = (g(q₀-1)-1)/G`, `b₀ = q₀^(2e₀+1)/G`, `c₀ = 2g(q₀-1)sv²/G`), prouve primitivité (y compris `g = 1`), `(a i : ℚ)/(c i : ℚ) = mixedEq2EvalPoint P q i₀ i` (via `mul_div_mul_left`), `4 ∣ c i₀` (d'où `i ≠ j → z i ≠ z j`), `R_joint ≤ M_joint` (**attention `q₀ ∣ P.s` absorbé par `rad(P.s) ∣ radical P.index = q₀ * R'`** — ne jamais tenter `r ∣ R'` pour `r ∣ P.s` !), et `4 ^ (k - 1) * (G * M_joint) ^ 2 < g * R' ^ 4 * q₀ ^ (2 * e₀ + 6)`.
  2. `lock_c_mixed_eq2_jrb_squared_master` (~50 l.) : établit `★_JRB` pour tout `k, 0 < η < 1` sous `hJ` seul (`G^(1-η) ≤ G`).
  3. `alpha_one_eq1_cofactor_abc_bound` (~45 l.) : `(g : ℝ) ≤ (g : ℝ) ^ (1 + ε) < K ε * (R' : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (1 + ((2 * e₀ + 2 : ℕ) : ℝ) * ε)` (pour tout `g ≥ 1`).
- **Bloc 2 (Théorèmes maîtres Percée 3E+ à `η = ε = 1 / 44`, ~160 l.)** :
  4. **`lock_c_any_k_e0_ge_three_effective_abc_and_joint_radical`** :
     ```lean
     theorem lock_c_any_k_e0_ge_three_effective_abc_and_joint_radical
         (hJ : JointRadicalBoundStmt) (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) :
         ∃ (Poly : MvPolynomial (Fin k) ℚ) (M : ℝ) (B_fin : ℕ), Poly ≠ 0 ∧ 1 ≤ M ∧
           ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin k → ℕ) (i₀ : Fin k),
             P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors →
             let e : Fin k → ℕ := fun i ↦ P.m.factorization (q i)
             P.p ∣ σ 1 ((q i₀) ^ (2 * e i₀)) → 3 ≤ e i₀ →
             MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly ≠ 0 →
             (radical P.index : ℝ) < M ^ 6 ∧
             ((q i₀ ^ (2 * e i₀ + 1) : ℕ) : ℝ) < M ^ 42 ∧
             ((∏ j ∈ Finset.univ.erase i₀, (q j) ^ (2 * e j - 1) : ℕ) : ℝ) < M ^ 6 ∧
             n < B_fin
     ```
  5. **`lock_c_any_k_e0_ge_three_of_joint_radical`** (~25 l.) : même conclusion **sous `hJ : JointRadicalBoundStmt` SEUL** (via `exists_effective_abc_of_jointRadicalBound hJ`, avec `M := max (max C_k (K_J (1/44))) 1`).
  6. `lock_c_bounded_omega_d_e0_ge_three_uniform_bound` (~40 l.) : enveloppe uniforme `k ≤ K_d` (`n < B_J`) sous `hJ` seul, prête pour `AssemblyStatusV6.lean`.

### Passe 2 (Blocs 3–4, ~330 lignes) — Bonus `e₀ = 2`, kills pur `ℕ` & anti-*spoof*
- **Bloc 3 (Bonus `e₀ = 2` sous `hJ` seul, ~160 l.)** :
  7. `lock_c_any_k_e0_two_sigma_or_gt_ge_two_of_joint_radical` (`η = ε = 1/150`, `e₀ = 2`, `∃ j ≠ i₀, 2 ≤ e j ∧ (q₀ < q j ∨ q₀ ∣ σ(q j^(2e j)))` ⇒ `rad(d) < 4^10 * M^30 ∧ n < B_fin`).
  8. `lock_c_any_k_e0_two_g1_non_max_or_sigma_of_joint_radical` (`η = 1/26`, sans `eq1`, `e₀ = 2, g = 1`, `∃ j ≠ i₀, q₀ < q j ∨ q₀ ∣ σ(q j^(2e j))` [même `e j = 1` !] ⇒ `rad(d) < 8 * M^6 ∧ n < B_fin`).
- **Bloc 4 (Pur `ℕ` Volet A & filtre anti-*spoof*, ~170 l.)** :
  9. `alpha_one_omega_three_e1_one_e2_two_b_le_one_impossible` (`100 % ℕ` : `b = 0 → False`, `b = 1 ∧ q₀ = Φ₃(q₁) → False`, `e₀ = 3 ∧ 1 < g ∧ b = 1 → False`).
  10. `descartesSpoof_and_eo_ge_three_complete_filter` (`100 % ℕ`, `descartesSpoof`, `σ(31^4) = 5·11·17351`, `Nat.Prime 19531`, `3 ∣ Φ₃(19531)`, témoins exacts `397` vs `444`).

---

## 5. Impact sur `AssemblyStatusV6.lean` (`T14b`)

| Volet | Améliorations cumulées `T13a + T13b + T13c + T14a` |
| :--- | :--- |
| **Inconditionnel** | `(radical n)^8 < n^5` (`T13c`), Hagis–McDaniel cubique complet (`T13a`), kills pur `ℕ` `q ∣ P.s P.v → ¬(P.p^3 ∣ q^2+q+1)` & `e₁ = 1, e₂ = 2, b ≤ 1` (`T14a`) |
| **Volet A (`EffectiveABC` seul, 0 `Poly = 0`)** | `ResLockBAlpha5V6` gagne **`∀ q ∈ S_p, v_p ≤ 2`**, **`3 ≤ |S_p| ≤ 5`**, `v_p = 2 → e ≤ 3`, `p % 3 = 2 → ∀ q ∈ S_p, 2 ≤ e` (**zéro hausse de `B`**, absorbé dans `hB_S`) ; `IsLockCOmegaThreeCapturedV3` (`T13b`) |
| **Volet B (`JointRadicalBoundStmt` SEUL — zéro `(K, hABC)` séparé !)** | **6 → 5 verrous résiduels** (**`hResB_alpha5_J` 100 % ÉLIMINÉ** par 3D, même sans `ω(d) ≤ K_d` !) ; `hResB_not3_J` & `hResB_alpha_ge17_J` gagnent `K_p < |S_p|` ; `hResC_alpha_ge5_J` gagne `P.α = 5 → P.p^8 ≤ P.m` & `|S_p| ≤ K_p → (P.p^α)^8 ≤ P.m^5` ; `hResC_g1_J` & `hResC_gt1_J` voient le plafond `ω(d) ≤ K_d` abaissé à **`e₀ ∈ {1, 2}`** (**3E+**) + coupes `e₀ = 2` + `ω(d) = 3 → q₀ = q_max` sur courbe plane `Fin 2` (`B2`) |

---

## 6. Fiche de blocage résiduelle (format strict 5 sections, prête pour `reports/sprint_22_blockers.md`)

### Murs ultimes post-`T14a` — Frontière `(a = 2, e = 1)` (Volet A), `ω(d) → ∞` / `e₀ ∈ {1, 2}` (Volet B) & `CheckHigherABC.lean`

- **Sous-problème visé** : (1) Élimination totale de `ResLockBAlpha5V5` en Volet A (0 `Poly = 0`) au-delà de `v_p ≤ 2` ; (2) Élimination des derniers résidus Volet B sous `JointRadicalBoundStmt` seul après Percées 3D + 3E+ ; (3) Extraction d'informations structurelles (`P(0,…,0) ≠ 0`, `deg P`) sur `Poly` depuis `external/bridges/CheckHigherABC.lean`.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. Socle `AssemblyStatusV5.lean` (`47` modules, `T13a`, `T13c`, `LockCJointRadicalV2` en cours sur Track A) — **`[PROUVÉ LEAN]`**.
  2. Percée 3D (`hResB_alpha5_J` 100 % éliminé en Volet B à `η = 1/24` + `P.p^8 ≤ P.m`), Candidat A complet (`3 ≤ v_p` 100 % fermé en Volet A à `ε = 1/24`, absorbé dans `hB_S` ⇒ `3 ≤ |S_p| ≤ 5`), Percée 3E+ (`100 %` de `3 ≤ e₀` pour tout `k, q₀, e_j, g` à `η = ε = 1/44` ⇒ `rad(d) < M^6`), bonus `e₀ = 2`, et kills purs `ℕ` — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`sprint_22_trackB_extra_verify.py` `0.05 s`, `sprint_22_trackB_verify.py` Batteries 1–3).
  3. Sondes Lean `v4.37.0` (`sprint_22_trackB_lean_probes.py`) rédigées pour vérification lecture seule par `lake env lean --stdin -DwarningAsError=true`.
- **Point de rupture (les 3 murs ultimes)** :
  1. **Volet A — Frontière sharp `(a = 2, e = 1)` & `(a = 2, e = 2)` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : la famille de Pell `4 p^2 - 3 k^2 = 1` (`q = (3k-1)/2 < 2p`, témoin premier **`p = 181, q = 313, 313^2 + 313 + 1 = 3 · 181^2`**) satisfait `q < 2v` et sature `q_abc → 1` sur `(E1)` et `(E2)` ; `(a = 2, e = 2)` a un tie exact à `γ = 1`.
  2. **Volet B — Deux murs structurels irréductibles (`[CONJECTURE / NON PROUVÉ]`)** :
     - nombre de variables non borné `K_d < ω(d)` (et `K_p < |S_p|`, `P.α → ∞`) car la constante `C(k, η)` de `JointRadicalBoundStmt` dépend de `k` ;
     - `P.α = 1 ∧ 3 ≤ ω(d) ≤ K_d ∧ e₀ ∈ {1, 2}` (à `e₀ = 2`, réduit au cas où `q₀` ne divise aucun `σ(q_j^{2e_j})` à `e_j ≥ 2`, ni aucun `σ(q_j^{2e_j})` si `g = 1` : courbe de genre 1 `2gsv² = σ(q₀^4) + g`, tie `q₀^10` vs `q₀^{10+10ε}` ; à `e₀ = 1`, mur quadratique où vit `descartesSpoof`).
  3. **Lieu exceptionnel `Poly = 0` (`CheckHigherABC.lean`, `[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `external/openai-math` est en `update = none` (Lean `v4.34.1`) et `bridge_jointRadicalBound` (`external/bridges/CheckHigherABC.lean:1598-1760`) ne laisse filtrer que `∃ P ≠ 0` en boîte noire (or `B5` prouve qu'en boîte noire `Poly = 0` est inéliminable pour `k ≥ 2`).
- **Tentatives écartées + contre-exemples** :
  - Contre-exemple d'échelle Sprint 21 sur `(a ∈ {3, 4}, e = 1)` : **réfuté** (`q ∣ σ(p^5)` interdit `q > p^2 + p + 1`, et `0 < R_{1,2} < p^3` donne contradiction pure `ℕ`).
  - Borne `rad(d) < M_J ^ 8` avec `M_J = max(C_k, C₁, 1)` (`sprint_21_trackC_explore.py:726`) : **réfuté** par `C_k = C₁ = 1, D₁ = 1000 ⇒ K_J(1/44) = 1001 > 1^2` (corrigé via `M = max(C_k, K_J(1/44), 1) ⇒ rad(d) < M ^ 6`).
  - Seuil `N_min = 397` sur `e₀ = 3, e₂ = 2, b = 1, e₁ ≥ 3` (`sprint_21_trackB_verify.py:873`) : **réfuté** (`2 350 604 < 2 423 820`, vrai seuil `N_min = 444`, branche subsumée par 3E+ à `N = 44`).
  - `η = 1 / 12` sur Percée 3D `α = 5, m < p^8` : **réfuté** (`Δ₁ = -1/8 < 0` ; corrigé par `η = 1/24`).
  - Spoof synthétique `p_fake = 25` à `e = 1` (`sprint_21_trackB_verify.py:416`) : **réfuté** (`5 ∤ q^2 + q + 1 ∀ q` ; corrigé par `e = 2`, `σ(11^4) = 5 · 3221`).
  - Assertion `E_rad_q03(96) ≤ 206` dans `A3.1` (`sprint_22_trackB_verify.py:913`) : `E_rad_tight(96) = 206` mais `E_rad_q03(96) = 492` (`E_rad_q03(480) = 56`).
- **Action suivante proposée** :
  1. **Track A (prochain sprint après `T13b`)** : exécuter `python3 proofs_or_notes/scripts/sprint_22_trackB_lean_probes.py` pour valider les 4 sondes Lean, puis formaliser **`LockBAlphaFiveJointRadical.lean`** (Passe 1 Percée 3D ~580 l., Passe 2 Candidat A complet + anti-*spoof* ~570 l.) et **`LockCEoGeThreeComplete.lean`** (Passe 1 Percée 3E+ ~420 l., Passe 2 bonus `e₀ = 2` + pur `ℕ` ~330 l.), avant consolidation dans **`AssemblyStatusV6.lean` (`T14b`)**.
  2. **Track B (prochaine exploration après `T14a`)** : explorer soit **Axe 3** (formalisation Kanold `e_q = 5` `M^10`, `e_q = 6` `M^12`, `e_q = 12` `M^24` déjà amorcés dans `sprint_21_trackC_deep.py`), soit **Axe 1** (`ω(n) ≥ 7` via `kuhnel_omega_ge_six` + `powModB` ou relèvement `GoalNoOddPerfectBelow` au-delà de `10^17`), soit **`e₀ = 2` sans `q₀ ∣ σ(q_j^{2e_j})`** par Goormaghtigh / descente sur `P.v`.
