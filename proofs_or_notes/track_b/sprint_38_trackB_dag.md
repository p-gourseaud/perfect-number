# DAG Track B — Sprint 38 (Cycle 64) : DOUBLE PERCÉE PRÊTE-À-FORMALISER — **`T22` (`LockBProductMiracleAndVoletA.lean` : Élimination `100 %` de `P.p % 3 = 2` pour tout `9 ≤ P.α` & Dominance `S_1^s` sous `EffectiveABC` seul, ZERO `Poly = 0` !)** + **`T23` (`KanoldUniformExponentsV2.lean` : 3 classes infinies & 4 contradictions inconditionnelles zéro-branchement `e_q ∈ {10, 12, 16, 17}` en `100 % ℕ` !)**

- **Date** : `2026-12-19` (Sprint 38 / Cycle 64 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`).
- **Exécution synchrone intégrale** : tous les scripts Python/SymPy/Fraction 100 % exacts (ZÉRO `float`) et **les deux sondes Lean `v4.37.0` lecture seule complètes (`lake env lean --stdin -DwarningAsError=true`)** ont été exécutés directement dans le tour principal avec **`exit 0`** et **`18/18` `#print axioms` purs (`[propext, Classical.choice, Quot.sound]`)** (`10/10` pour `T22` + `8/8` pour `T23`).
- **Contexte & continuité Sprint 37 → Sprint 38** :
  - Track A (Sprint 38) consolide `AssemblyStatusV8.lean` (`T17 + T18 + T19 + T21`) + optionnel `T20` Bloc 1 (`CyclotomicReciprocityAndPurePower.lean`).
  - Les brouillons `sprint_37_trackB_t22_*` du Sprint 37 n'avaient pas abouti avant timeout (20+ erreurs tactiques Lean dans la sonde et aucun DAG livré). Au Sprint 38, Track B **répare, intègre directement contre `LockBGeneralAlphaDeep.lean` (`T19`, désormais `[PROUVÉ LEAN]`) et enrichit `T22`** (ajout des bornes pures `ℕ` sur `P.p % 3 = 2`, du seuil asymptotique exact `W ≤ 24` à `N = 192` pour `α = 5`, et des minorations de cardinalité `|S_1^s| ≥ 2, 3` par couplage `T19 + T22`), **ET** livre en parallèle le module inconditionnel **`T23` (`KanoldUniformExponentsV2.lean`)** sur l'Axe 3 (`e_q ∈ {10, 12, 16, 17}` + 3 classes infinies, zéro Pocklington, `5.77 s` de compilation).

---

## 1. Synthèse des percées & tableau des statuts (strict anti-hallucination)

*(Note d'intégrité : Track B étant strictement lecture seule sur `strategy/`, aucun fichier `.lean` de `strategy/` n'a été créé ni modifié ; chaque théorème compilé de bout en bout par `lake env lean --stdin -DwarningAsError=true` porte donc le statut exact `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`, prêt pour promotion directe en `[PROUVÉ LEAN]` par Track A au Sprint 39.)*

| Piste / Théorème | Énoncé mathématique exact | Statut strict | Gain réel par rapport à `T19` / `T13a` / `AssemblyStatusV7–V8` |
| :--- | :--- | :---: | :--- |
| **`T22` Thm 1–2 (`eulerPreimages_product_miracle_pure_nat`, `lock_b_product_miracle_v_bounds_pure_nat`)** | Pour tout `T ⊆ P.m.primeFactors`, **`P.p ^ A(T) < 2 * (∏_{q ∈ T} q^{e_q})^2`** (constante `2` indépendante de `|T|` !). En Verrou B (`P.m < P.p^P.α`), `100 % ℕ` : `P.u < 2 P.v`, `3 ≤ P.v`, `P.p^A(S_u) < 8 P.v^2`, `P.p^A(S_uv) < 8 P.v^4`, `P.p^((E-1)A(S_{≥E})) < 2^(3E-1) P.v^(4E)`, score pondéré **`2^23 * P.p^W < (4 P.v)^24`** (`W = 6 A(S_uv) + 4 A(S_{s,≥3}) + 3 A(S_{s,2})`), partition à 4 termes, et **`P.p % 3 = 2 → P.p^P.α < 32 P.v^8 ∧ P.s^4 < 32 P.p^(3 P.α)`**. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Nouvelle identité globale `100 % ℕ` couplant **simultanément** tous les premiers de `S_p` (brise la barrière « 1 premier à la fois » de `T19` en Volet A !). |
| **`T22` Thm 3 (`lock_b_mod_six_eq_five_s0_s1_s2_pure_nat`)** | Pour `5 ≤ P.α, 3 ∣ (P.α + 1)/2` (`r = (P.α+1)/6, Q = P.p^r`) : `A(S_1^{(0)}) ≤ (P.α - 2)/3`. À `P.α = 5` (`100 % ℕ`) : **`S_1^{(0)} = ∅`** (`q ∣ (P.p+1)/2 ⇒ P.p ∤ q^2+q+1`), **`|S_1^{(1)}| ≤ 3`** (`q ∣ p^2-p+1`), **`|S_1^{(2)}| ≤ 3`** (`q ∣ p^2+p+1`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Élimine complètement `s₀` des préimages `e_q = 1` à `α = 5` et borne la multiplicité dans `s₁` et `s₂` en pur `ℕ`. |
| **`T22` Thm 4 (`lock_b_weighted_score_and_subfamilies_abc_param`)** | Pour tout `5 ≤ P.α`, `P.m < P.p^P.α`, `1 ≤ N` (réutilise `alpha_ge_five_euler_abc_four_v_param` de `T19`) : bornes *abc* paramétriques sur `S_u`, `S_uv`, `S_{≥E}` (`2 ≤ E`) et **`2^(23(N+1)) P.p^((N+1)W) < K(1/N)^(24N) P.p^(24(P.α+N+2))`** (**ZERO `Poly = 0`**). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Moteur paramétrique unifié Volet A sans aucune duplication de `T19`. |
| **`T22` Thm 5 (`lock_b_p_mod_three_eq_two_complete_elimination_abc`)** | **PERCÉE MAJEURE VOLET A (`EffectiveABC` seul, ZERO `Poly = 0`, ZERO `|S_p| ≤ K_p`)** : si `P.m < P.p^P.α` et `P.p % 3 = 2` (`P.p % 12 = 5`), alors : `17 ≤ P.α → n < K(1/24)^121` (**ZERO hausse de `B` !**), `13 ≤ P.α → n < K(1/48)^113 ∧ n < K(1/24)^576`, et **`9 ≤ P.α → n < K(1/96)^1220`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | **Élimine `100 %` de la classe `P.p ≡ 5 [12]` (50 % des premiers d'Euler !) pour TOUT `9 ≤ P.α` en Verrou B sous `EffectiveABC` seul !** |
| **`T22` Thm 6 (`lock_b_sqfree_s_preimage_dominance_abc`)** | Dominance linéaire de `S_1^s` : à `N = 24` (**ZERO hausse `B`**) `39 P.α < 75 A(S_1^s) + 624` (`17 ≤ α → 1 ≤ |S_1^s| ∧ P.p % 12 = 1`) ; à `N = 96` **`266 P.α < 291 A(S_1^s) + 2352`** (`> 91 %` de `P.p^P.α` vient de `S_1^s` !), `9 ≤ α → 1 ≤ |S_1^s| ∧ P.p % 12 = 1`, et par couplage **`T19 + T22`** : **`3 ∣ (α+1)/2 ⇒ (17 ≤ α → 2 ≤ |S_1^s|) ∧ (29 ≤ α → 3 ≤ |S_1^s|)`**, et **`21 ≤ α ∧ 3^75 K(1/24)^144 ≤ n ⇒ 2 ≤ |S_1^s|`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Force la concentration massive dans `S_1^s` et donne les premières minorations strictes sur **`|S_1^s|`** (pas seulement `|S_p|`) en Volet A. |
| **`T22` Thm 7 (`lock_b_alpha_five_product_miracle_tight_abc`)** | À `P.α = 5` (`0 Poly = 0`) : à `N = 24` (**ZERO hausse `B`**) `A(S_u) ≤ 2`, `|S_u| ≤ 2`, `3 ≤ A(S_{sv})`, au plus `1` premier `(e_q = 1, v_p = 2)`, et `(∀ e_q = 1) → 4 ≤ |S_p|` ; à `N = 48` `A(S_uv) ≤ 4 ∧ ∃ q ∈ S_p, q ∣ P.s` ; à `N = 96` `W ≤ 25` ; **UPGRADE Sprint 38 à `N = 192` (`K(1/192)^1411`)** : **`W ≤ 24`** (seuil asymptotique exact !) + `∃ q ∈ S_p, e_q ≤ 5`, forçant en `p % 3 = 2` : `A(S_uv) = 3 → A(S_{s,≥3}) = 0 ∧ A(S_{s,2}) = 2` ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Atteint le seuil asymptotique exact `W ≤ 24` à `α = 5` et élimine 100 % du cas `∀ q ∈ S_p, e_q = 1 ∧ |S_p| = 3` à coût `B` nul ! |
| **`T22` Thm 8–10 (`lock_b_product_miracle_captured_finite_of_abc`, `assembly_v7_lock_b_product_miracle_bridge`, filtre `descartesSpoof`)** | Finitude 4-variantes (`EffectiveABC`/`ABC`/`NTermABC`/`BakerExplicitABC`, `0 Poly = 0`), pont direct `ResLockBAlphaGe17V7` (`P.p % 12 = 1`, `sB = s₀ s₁`, `3 ∣ s₂`, `3 ∤ s₀, s₁, sB`, `2/3 ≤ |S_1^s|`), `ResLockBNot3V7` (`3 ∤ P.s P.v`, `1/2 ≤ |S_1^s|`), `ResLockBAlpha5V7` à coût `B` nul + filtre anti-*spoof* `100 % ℕ`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Resserrage simultané des **3 verrous Volet A Verrou B** sans gonfler `B` (`N = 24`). |
| **`T23` Thm 1–3 (Classes infinies `mod 21`, `mod 33`, `mod 35` en `100 % ℕ`)** | `e_q % 21 = 10 ⇒ {3, 7} ⊆ P.m.primeFactors` ; `e_q % 33 = 16 ⇒ {3, 7, 11, 23} ⊆ P.m.primeFactors` ; `e_q % 35 = 17 ⇒ 5 ∈ P.m.primeFactors ∧ P.p ≠ 5` (via Sylvester `105 ∤ n`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | 3 nouvelles classes infinies de congruences inconditionnelles en `100 % ℕ`. |
| **`T23` Thm 4–8 (4 contradictions complètes zéro-branchement `e_q ∈ {10, 12, 16, 17}` + anti-*spoof*)** | **Aucun nombre parfait impair** ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = e` pour **`e = 10` (`M^{20}`)**, **`e = 12` (`M^{24}`)**, **`e = 16` (`M^{32}`)** ou **`e = 17` (`M^{34}`)** (`100 % ℕ`, zéro `ℝ`, zéro conjecture, zéro branchement sur `P.p`, tous les premiers `< 310 000` — zéro Pocklington !). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Passe le compteur d'exposants uniformes entièrement éliminés de **`7` → `11`** (`e_q ∈ {1, 2, 3, 4, 5, 7, 10, 12, 13, 16, 17}`), compile en **`5.77 s`** ! |
| **Fermeture `S_1^s` en Volet A Verrou B (`EffectiveABC` seul)** | Exclure `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`) avec `P.p % 12 = 1` sans `JointRadicalBoundStmt`. | **`[CONJECTURE / NON PROUVÉ]`** | Mur résiduel exact de Volet A Verrou B — consigné en Section 6.1. |
| **Exposants uniformes `e_q ∈ {6, 8, 9, 11, 14, 15}` (`2e+1` premier)** | Éliminer `M^{12}, M^{16}, M^{18}, M^{22}, M^{28}, M^{30}` sans branchement/Pocklington lourd. | **`[CONJECTURE / NON PROUVÉ]`** | Mur technique Axe 3 (absence de petits facteurs `≡ 3 [4]` de `Φ_ℓ(ℓ)`) — consigné en Section 6.2. |

---

## 2. Volet 1 — Mécanisme mathématique & DAG prêt-à-formaliser **`T22`** (`strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean`)

### 2.1 Pourquoi le « Miracle Produit » brise la barrière 1-premier de Volet A (`[ESQUISSE COMPLÈTE]`)
Dans `T19` (`LockBGeneralAlphaDeep.lean`), chaque application d'*abc* 3-termes ne couplait qu'**un seul** premier $q \in S_p$ à $p^\alpha$, plafonnant ainsi `|S_p|` à des minorations constantes et échouant à éliminer `P.p % 3 = 2`.
Le **Miracle Produit (`Thm 1`, `100 % ℕ`)** exploite l'identité globale d'abondance $\sigma(m^2) < 2 m^2$ (puisque $p^\alpha < \sigma(p^\alpha)$ et $\sigma(p^\alpha) \sigma(m^2) = 2 p^\alpha m^2$) : pour **tout** sous-ensemble $T \subseteq P.m.\text{primeFactors}$ (quelle que soit sa taille $|T|$ !), en laissant de côté le complémentaire $R = P.m.\text{primeFactors} \setminus T$ où $q^{2e_q} \le \sigma(q^{2e_q})$, on obtient la constante universelle **`2`** (au lieu de $2^{|T|}$) :
$$p^{A(T)} \;\le\; \prod_{q \in T} \sigma(q^{2 e_q}) \;<\; 2 \left(\prod_{q \in T} q^{e_q}\right)^2, \qquad A(T) := \sum_{q \in T} v_p(\sigma(q^{2 e_q})).$$
En Verrou B ($P.m < P.p^{P.\alpha} \implies P.u < 2 P.v$ et $P.u P.v < 2 P.v^2$), en partitionnant $S_p$ en 4 blocs disjoints $S_1^s \sqcup S_{uv} \sqcup S_{s,\ge 3} \sqcup S_{s,2}$ et en exploitant la divisibilité simultanée :
$$M_1 M_2 M_3 := \left(\prod_{q \in S_{uv}} q^{e_q}\right)\left(\prod_{q \in S_{s,\ge 3}} q^{e_q - 1}\right)\left(\prod_{q \in S_{s,2}} q\right) \;\Big|\; P.u \cdot P.v < 2 P.v^2,$$
avec $8 e_q \le 12(e_q - 1)$ pour $e_q \ge 3$ et $6 e_q = 12(e_q - 1)$ pour $e_q = 2$, on déduit en **`100 % ℕ`** l'inégalité pondérée maître (`Thm 2`) :
$$2^{23} \cdot p^W < (4 v)^{24}, \qquad W := 6 A(S_{uv}) + 4 A(S_{s,\ge 3}) + 3 A(S_{s,2}) \ge 3(\alpha - A(S_1^s)).$$
Couplée à `alpha_ge_five_euler_abc_four_v_param` (`T19`) : $(4v)^{N+1} < K(1/N)^N p^{\alpha + N + 2}$, cela produit immédiatement :
1. **Élimination `100 %` de `P.p % 3 = 2` pour tout `9 ≤ α`** (`Thm 5`) : si $p \equiv 2 \pmod 3$, alors $S_1 = \emptyset$, donc $A(S_{\ge 2}) = \alpha$ et $2^{11(N+1)} p^{(N+1)\alpha} < K(1/N)^{8N} p^{8(\alpha + N + 2)}$, soit $p^{(N-7)\alpha - (8N+16)} < K(1/N)^{8N}$ — strictement positif dès `N = 24, α ≥ 17` (`n < K(1/24)^121 ≤ K(1/24)^144`, **coût `B` nul !**), `N = 48, α ≥ 13` (`n < K(1/48)^113`), et `N = 96, α ≥ 9` (`n < K(1/96)^1220`, **uniforme en tout `9 ≤ α`**) !
2. **Dominance linéaire de `S_1^s` + minorations de `|S_1^s|`** (`Thm 6`) : à `N = 96`, `97 W < 25 α + 2352 ⇒ 291 A(S_1^s) > 266 α - 2352` (`> 91 %` de `p^α` provient de `S_1^s` !). Couplé à `3 a_q ≤ α - 2` (pur `ℕ`, `T19`) quand `3 ∣ (α+1)/2` : **`2 ≤ |S_1^s|`** dès `17 ≤ α` et **`3 ≤ |S_1^s|`** dès `29 ≤ α` ! Couplé à `77 a_q < 29 α + 77` (`T19`, `N = 24`) : **`2 ≤ |S_1^s|`** dès `21 ≤ α` !
3. **Seuil asymptotique exact `W ≤ 24` à `α = 5`** (`Thm 7`, **Upgrade Sprint 38**) : à `N = 192`, `193 · 25 - 24 · (5 + 194) = 49 > 0`, d'où `n < K(1/192)^1411` dès `W ≥ 25`, forçant `W ≤ 24` et en `p % 3 = 2` : `A(S_{uv}) ≤ 3`, `A(S_s) ≥ 2`, et si `A(S_{uv}) = 3` alors `A(S_{s,\ge 3}) = 0 ∧ A(S_{s,2}) = 2` !

### 2.2 Recette exacte de formalisation Track A — `strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean` (`1 853` l., **1 seule passe**, `18.25 s`, `0 instance`, `0 sorry`)

*(Le code Lean complet, compilant à `0` erreur et `0` avertissement sous `-DwarningAsError=true`, réside verbatim dans `LEAN_T22_FULL` de [`sprint_38_trackB_t22_lean_probes.py`](../scripts/sprint_38_trackB_t22_lean_probes.py) — remplacer `namespace T22ProductMiracleProbe` par `namespace Strategy.Proofs`, retirer les `example`/`#print axioms` de test final, et ajouter `public import Strategy.Proofs.LockBProductMiracleAndVoletA` dans `strategy/Strategy/Proofs.lean` !)*

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Finite.Basic
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockBAlphaFiveJointRadical
public import Strategy.Proofs.LockBGeneralAlphaDeep
public import Strategy.Proofs.LockCEoThreeFourTight
public import Strategy.Proofs.AssemblyStatusV7

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
```

**Inventaire exact (`5` `@[expose] def` + `10` théorèmes publics, `0` `instance` [`IMP-06`], `0` `sorry`, `0` `Poly = 0`)** :
- `@[expose] def eulerPreimagesValSum`, `eulerPreimagesPureU`, `eulerPreimagesNotS`, `eulerPreimagesSqfreeS`, `eulerPreimagesWeightedScore` (`5/5` `rfl` vérifiés).
1. `eulerPreimages_product_miracle_pure_nat` (`100 % ℕ`)
2. `lock_b_product_miracle_v_bounds_pure_nat` (`100 % ℕ` + `p % 3 = 2 → p^α < 32 v^8 ∧ s^4 < 32 p^(3α)`)
3. `lock_b_mod_six_eq_five_s0_s1_s2_pure_nat` (`100 % ℕ` : `A(S_0) ≤ (α-2)/3`, `α = 5 → S_0 = ∅ ∧ |S_1^(1)| ≤ 3 ∧ |S_1^(2)| ≤ 3`)
4. `lock_b_weighted_score_and_subfamilies_abc_param` (paramétrique `1 ≤ N`, réutilise `T19`)
5. `lock_b_p_mod_three_eq_two_complete_elimination_abc` (`100 %` `P.p % 3 = 2` pour `9 ≤ P.α`, `0` hausse `B` dès `17 ≤ P.α`)
6. `lock_b_sqfree_s_preimage_dominance_abc` (dominance `S_1^s` + couplage `T19` `|S_1^s| ≥ 2, 3`)
7. `lock_b_alpha_five_product_miracle_tight_abc` (`α = 5` : `N = 24, 48, 96, 192`, `W ≤ 24` exact)
8. `lock_b_product_miracle_captured_finite_of_abc` (finitude 4-variantes `EffectiveABC`/`ABC`/`NTermABC`/`BakerExplicitABC`, `0 Poly = 0`)
9. `assembly_v7_lock_b_product_miracle_bridge` (pont vers `ResLockBAlphaGe17V7`, `ResLockBNot3V7`, `ResLockBAlpha5V7` à coût `B` nul)
10. `descartesSpoof_and_lock_b_product_miracle_filter` (filtre anti-*spoof* `100 % ℕ`)

---

## 3. Volet 2 — Percée inconditionnelle Axe 3 & DAG prêt-à-formaliser **`T23`** (`strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean`)

### 3.1 Mécanisme mathématique : moteur générique zéro-branchement (`100 % ℕ`, zéro Pocklington !) (`[ESQUISSE COMPLÈTE]`)
Pour un exposant uniforme $e_q = e$ avec $\ell^a \mid 2e + 1$ ($\ell \in P.m.\text{primeFactors}$), chaque premier $r \in S_\ell := \{q \in P.m.\text{primeFactors} \mid q \equiv 1 \pmod \ell\}$ contribue $\ge a$ à $v_\ell(\sigma(m^2)) \le v_\ell(2n) = 2e$, d'où le plafond $|S_\ell| \le \lfloor 2e / a \rfloor$.
Pour `e = 12` (`2e + 1 = 25`), la divisibilité `25 ∣ σ(q^24)` pour `q ≡ 1 [5]` se prouve en **10 lignes élémentaires sans LTE** via la factorisation exacte $\sigma(q^{24}) = (1+q+q^2+q^3+q^4)(1+q^5+q^{10}+q^{15}+q^{20})$ (`a = 2 ⇒ |S_5| ≤ 12`).
**Clé zéro-branchement** : en n'étendant la chaîne cyclotomique $r \mid \Phi_d(q) \mid \sigma(q^{2e})$ (`powModFuelK6 40 q d r = 1`, `q % r ≠ 1`) qu'à partir de premiers vérifiant **`q ≡ 3 [4]`** (qui ne peuvent **jamais** égaler `P.p ≡ 1 [4]` !) ou des graines déjà prouvées dans `P.m.primeFactors`, et en collectant `cap + 2` premiers distincts `r ≡ 1 [ℓ]` tous **`< 310 000`** (`Nat.Prime` instantané par `norm_num`, **zéro certificat de Pocklington !**), le retrait d'au plus un premier (`P.p`) laisse `≥ cap + 1 > cap` éléments dans `S_ℓ` → **contradiction directe sans aucun branchement sur `P.p`** !

De plus, les 3 lemmes d'amorçage valent sur des **classes infinies de congruences** :
- `e_q % 21 = 10` : `3 ∈ m.pf` (`SteuerwaldExtended`), `1093 ∣ Φ_7(3)` et `368089 ∣ Φ_{21}(3)` sont tous deux `≡ 1 [7]` et distincts ⇒ au moins un est dans `m.pf` ⇒ **`7 ∈ m.pf`** ;
- `e_q % 33 = 16` : `3 ∈ m.pf ⇒ 23 ∈ m.pf` (`23 ≡ 3 [4]`, `23 ∣ Φ_{11}(3)`) ⇒ `7 ∈ m.pf` (`7 ∣ Φ_3(23)`) et `11 ∈ m.pf` (`23 ≡ 1 [11]`) ;
- `e_q % 35 = 17` : `5 ∣ n` (`EvenExponentsTight`) ; si `P.p = 5`, alors `3 ∣ (5+1)/2 ⇒ 3 ∈ m.pf ⇒ 1093 ∣ Φ_7(3) ⇒ 1093 ∈ m.pf ⇒ 7 ∣ n ⇒ 105 ∣ n` (absurde par **Sylvester** `sylvester_not_dvd_105` !), donc **`5 ∈ m.pf ∧ P.p ≠ 5`** !

### 3.2 Recette exacte de formalisation Track A — `strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean` (`837` l., **1 seule passe**, `5.77 s`, `0 instance`, `0 sorry`)

*(Le code Lean complet, compilant en **`5.77 s`** à `0` erreur et `0` avertissement sous `-DwarningAsError=true`, réside verbatim dans `LEAN_T23_FULL` de [`sprint_38_trackB_t23_lean_probes.py`](../scripts/sprint_38_trackB_t23_lean_probes.py) — remplacer `namespace T23KanoldV2Probe` par `namespace Strategy.Proofs`, retirer les `#print axioms` de test final, et ajouter `public import Strategy.Proofs.KanoldUniformExponentsV2` dans `strategy/Strategy/Proofs.lean` !)*

```lean
module

public import Strategy.Proofs.KanoldUniformExponents
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
```

**Inventaire exact (`8` théorèmes publics, `100 % ℕ`, `0` `ℝ`, `0` `instance` [`IMP-06`], `0` `sorry`)** :
1. `three_and_seven_mem_m_of_all_mod_twentyone_eq_ten` (`e_q % 21 = 10 → 3 ∈ m.pf ∧ 7 ∈ m.pf`)
2. `three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen` (`e_q % 33 = 16 → {3, 7, 11, 23} ⊆ m.pf`)
3. `five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen` (`e_q % 35 = 17 → 5 ∈ m.pf ∧ P.p ≠ 5`)
4. **`no_odd_perfect_all_m_factorization_eq_ten`** (`e_q = 10`, $M^{20}$ : `22` arêtes, `22` premiers `≡ 1 [3]`, `max_p = 307 189`)
5. **`no_odd_perfect_all_m_factorization_eq_twelve`** (`e_q = 12`, $M^{24}$ : `14` arêtes, `14` premiers `≡ 1 [5]`, `max_p = 292 661`)
6. **`no_odd_perfect_all_m_factorization_eq_sixteen`** (`e_q = 16`, $M^{32}$ : `37` arêtes, `34` premiers `≡ 1 [3]`, `max_p = 293 459`)
7. **`no_odd_perfect_all_m_factorization_eq_seventeen`** (`e_q = 17`, $M^{34}$ : `45` arêtes, `36` premiers `≡ 1 [5]`, `max_p = 299 861`)
8. `descartesSpoof_kanold_uniform_exponents_v2_filter` (`100 % ℕ`)

---

## 4. Batteries de vérifications & Sondes Lean `v4.37.0` exécutées en synchrone (`100 % PASS`)

| Script exécuté (synchrone, lecture seule) | Verdict | Temps | Couverture & `#print axioms` |
| :--- | :---: | :---: | :--- |
| [`sprint_38_trackB_kanold_and_t22_scout.py`](../scripts/sprint_38_trackB_kanold_and_t22_scout.py) | **`PASS`** (`exit 0`) | `1.44 s` | Synergies `T19 + T22` (`N = 192` `W ≤ 24`, `|S_1^s| ≥ 2, 3`) + scout `12` exposants Kanold (`e_q ∈ {6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19}`). |
| [`sprint_38_trackB_exact_verify.py`](../scripts/sprint_38_trackB_exact_verify.py) | **`PASS`** (`exit 0`, `4/4` batteries) | `0.032 s` | `100 % int / Fraction / SymPy` (ZÉRO `float`) : certificats `T22 + T19`, 3 classes infinies (`mod 21, 33, 35`), validation exacte des 4 chaînes complètes `e_q ∈ {10, 12, 16, 17}` (`14 + 22 + 37 + 45 = 118` arêtes, tous `< 310 000`), filtre `descartesSpoof`. |
| [`sprint_38_trackB_t22_lean_probes.py`](../scripts/sprint_38_trackB_t22_lean_probes.py) | **`PASS`** (`exit 0`, `-DwarningAsError=true`) | `18.25 s` | **PREUVE COMPLÈTE `T22` (`1 853` l. Lean, `5` `@[expose] def` + `10` thms publics)**, `0` avertissement, `0` `sorry`, `0` `instance`, **`5/5` `rfl` PASS**, **`10/10` `#print axioms` = `[propext, Classical.choice, Quot.sound]`** ! |
| [`sprint_38_trackB_t23_lean_probes.py`](../scripts/sprint_38_trackB_t23_lean_probes.py) | **`PASS`** (`exit 0`, `-DwarningAsError=true`) | `5.77 s` | **PREUVE COMPLÈTE `T23` (`837` l. Lean, `8` thms publics, `100 % ℕ`)**, `0` avertissement, `0` `sorry`, `0` `instance`, **`8/8` `#print axioms` = `[propext, Classical.choice, Quot.sound]`** ! |

---

## 5. Ordonnancement recommandé pour Track A (Sprint 39)

1. **`T22`** (`strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean`, `1 853` l., **1 seule passe**, `18.25 s` en sonde, `10/10` `#print axioms` purs) — **priorité P1** (percée majeure Volet A `0 Poly = 0`, élimine `100 %` de `P.p % 3 = 2` pour tout `9 ≤ P.α`, resserre les 3 verrous Verrou B à coût `B` nul).
2. **`T23`** (`strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean`, `837` l., **1 seule passe**, `5.77 s` en sonde, `8/8` `#print axioms` purs) — **priorité P1/P2** (4 nouvelles éliminations inconditionnelles `e_q ∈ {10, 12, 16, 17}` + 3 classes infinies en `100 % ℕ`). *(Peuvent être formalisés ensemble dans un même sprint de 20–25 min !)*
3. Consolidation ultérieure (`AssemblyStatusV9.lean`) intégrant `T22 + T23` (+ `T20` Bloc 1 si non intégré au Sprint 38).

---

## 6. Fiches de blocage strictes (5 sections — prêtes à fusionner dans `reports/sprint_38_blockers.md`)

### 6.1 Blocage exploratoire `T22` — Frontière ultime de Volet A Verrou B (`EffectiveABC` seul, ZERO `Poly = 0`) : barrière de dominance `S_1^s`

- **Sous-problème visé** : fermer intégralement `5 ≤ P.α ∧ P.m < P.p ^ P.α` sous `EffectiveABCConjectureStmt` seul (**ZERO `JointRadicalBoundStmt`**, **ZERO `Poly = 0`**) après élimination de `P.p % 3 = 2` (`9 ≤ P.α`) et établissement de la dominance linéaire `291 * A(S_1^s) > 266 * P.α - 2352`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `LockBGeneralAlphaDeep.lean` (`T19`, `[PROUVÉ LEAN]`) : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a`, `3 a_q ≤ α - 2` (`3 ∣ k`) et `77 a_q < 29 α + 77` (`3 ∤ k`).
  2. `sprint_38_trackB_exact_verify.py` (`exit 0`, `0.032 s`, `4/4` batteries PASS, zéro `float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. `sprint_38_trackB_t22_lean_probes.py` (`exit 0`, `18.25 s`, `-DwarningAsError=true`, `5/5` `rfl`, `10/10` `#print axioms` purs) — **`[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** : élimine `100 %` de `P.p % 3 = 2` pour tout `9 ≤ P.α`, force `P.p % 12 = 1`, `> 91 %` de `P.p^P.α` dans `S_1^s`, `2 ≤ |S_1^s|` (`17 ≤ α` pour `3 ∣ k`, `21 ≤ α` pour `3 ∤ k`), `3 ≤ |S_1^s|` (`29 ≤ α` pour `3 ∣ k`), et `W ≤ 24` exact à `α = 5`.
- **Point de rupture (le « mur »)** : pour $q \in S_1^s$, on a $e_q = 1$ et $q \mid P.s$ donc $q \nmid P.u \cdot P.v$ ; le Miracle Produit ne donne que $p^{A(S_1^s)} < 2 P.s^2 \approx p^{2\alpha}/(2v^4)$ (ce qui ne contredit jamais $A(S_1^s) \approx \alpha$), tandis que chaque équation *abc* 3-termes individuelle $q^2 + q + 1 = L_q p^{a_q}$ ne plafonne chaque terme qu'à $a_q \le \frac{1}{3}\alpha + O(1)$, parfaitement compatible avec $\sum_{q \in S_1^s} a_q \approx \alpha$ dès que $|S_1^s| \ge 3$ (pour `3 ∣ k`) ou $|S_1^s| \ge 4$ (pour `3 ∤ k`). Fermer $S_1^s$ sans `JointRadicalBoundStmt` requiert soit un couplage multiplicatif simultané entre plusieurs premiers $q_1, \dots, q_t \in S_1^s$ divisant $\sigma(p^\alpha)/2$ (théorème du sous-espace / `JointRadicalBoundStmt` à dimension $t = |S_1^s|$), soit une borne supérieure sur $P.s$ inférieure à $p^{\alpha/2}$ (alors que Euler-*abc* donne $P.s \gg p^{\alpha - 2}$).
- **Tentatives écartées + contre-exemples exacts** :
  - *Appliquer `one_lt_K` (`1 < K(1/N)`) pour `N = 1..4` via le témoin `1 + 2*3^7 = 5^4 * 7`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : pour `N = 1` (`ε = 1`), aucun triplet *abc* ne vérifie $c \ge \operatorname{rad}(abc)^2$ (`1 + 1 = 2` a $c = 2 < 2^2 = 4$) ; le lemme exige `5 ≤ N` (`4375^5 > 210^6`, corrigé dans `one_lt_K_ge5_pm`).
  - *Borner $A(S_1^s)$ en majorant $P.s = \sigma(p^\alpha)/(2 v^2) < p^\alpha / v^2$ puis en couplant au Miracle Produit sur $S_1^s$* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : donne $p^{A(S_1^s)} < 2 p^{2\alpha} / v^4 \iff v^4 < 2 p^{2\alpha - A(S_1^s)}$, ce qui (puisque $A(S_1^s) \le \alpha$) est toujours plus faible que $v < p^{\alpha/4}$, lui-même plus faible que Euler-*abc* ($v < p^{1+\varepsilon}$) dès $\alpha \ge 5$.
  - *Fermer `(e₀ = 4, e₁ = 2, e₂ = 2)` en Volet A Verrou C par l'unique équation `Eq2` (`1 + (q₀ - 1) g p = q₀^9`)* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : $g \ge \Phi_3(q_0) > q_0^2$ et $q_1 q_2 > q_0^{1/2}$, donc $\operatorname{rad}(a_0 b_0 c_0) \gg q_0^{15/2} \sqrt{g} (q_1 q_2)^{3/2} > q_0^{37/4} > q_0^9$ (qualité *abc* `< 1`).
- **Action suivante proposée** : promouvoir `T22` en `[PROUVÉ LEAN]` en Track A (Sprint 39), puis explorer en Track B Sprint 39 soit les congruences modulaires/Eisenstein couplées sur les facteurs $\Phi_d(p)$ pour `S_1^s` à `α = 5` (`p ≡ 2 [3]` où `W ≤ 24` ne laisse que `A(S_{uv}) ≤ 3, A(S_s) ≥ 2`), soit la feuille résiduelle Axe 4 `C1 / C2(2d-iii, e_t = 1)`.

### 6.2 Blocage exploratoire `T23` — Frontière Axe 3 exposants uniformes `e_q ∈ {6, 8, 9, 11, 14, 15}` (`2e+1` premier)

- **Sous-problème visé** : compléter l'élimination inconditionnelle (`100 % ℕ`) de tous les exposants uniformes `e_q ≤ 15` en fermant les 6 cas premiers `2e + 1 ∈ {13, 17, 19, 23, 29, 31}` (`e_q ∈ {6, 8, 9, 11, 14, 15}`). Statut : **`[CONJECTURE / NON PROUVÉ]`** *(les 4 cas composites `e_q ∈ {10, 12, 16, 17}` sont **100 % `[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** !)*.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents` (`[PROUVÉ LEAN]`) : ferment `e_q ∈ {1, 2, 3, 4, 5, 7, 13}` et prouvent l'appartenance `13 ∣ n`, `{17, 19, 23, 29, 31} ⊆ m.pf`.
  2. `sprint_38_trackB_t23_lean_probes.py` (`exit 0`, `5.77 s`, `8/8` `#print axioms` purs) — **`[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** : ferme `e_q ∈ {10, 12, 16, 17}` (total `11` exposants uniformes clos, + `e_q = 25` vérifié à `74` arêtes `< 310 000`).
- **Point de rupture (le « mur »)** : lorsque `2e + 1 = ℓ` est premier (`ℓ ∈ {13, 17, 19, 23, 29, 31}`), le seul polynôme cyclotomique disponible est $\Phi_\ell(q)$ de degré $\ell - 1 \ge 12$, dont les valeurs $\Phi_\ell(\ell)$ dépassent $10^{14}$ (`13^{12}..31^{30}`) et n'ont que `0` à `2` petits facteurs premiers `< 2 × 10^6` congrus à `3 (mod 4)` (vérifié dans `sprint_38_trackB_kanold_and_t22_scout.py` : `e = 6` s'arrête à `5/14`, `e = 8` à `2/18`, `e = 9` à `0/20`, `e = 11` à `2/24`, `e = 14` à `5/30`, `e = 15` à `0/32`). Atteindre `cap + 1` premiers exige donc soit de factoriser complètement $\Phi_\ell(q)$ et de certifier des premiers `> 2^{40}` par Pocklington multi-étages (en gérant le branchement `P.p = r` quand `r ≡ 1 [4]`, comme pour `e_q = 5`), soit un argument d'abondance/ordre multiplicatif.
- **Tentatives écartées + contre-exemples exacts** :
  - *Recherche zéro-branchement pure (`r < 2 × 10^6`, expansion uniquement sur `r ≡ 3 [4]`) pour `e_q ∈ {6, 8, 9, 11, 14, 15}`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : testée dans `sprint_38_trackB_kanold_and_t22_scout.py` : échoue à `0/20` (`e = 9`), `0/32` (`e = 15`), `2/18` (`e = 8`), `2/24` (`e = 11`), `5/14` (`e = 6`), `5/30` (`e = 14`), car les facteurs premiers de $\Phi_\ell(\ell)$ sont soit trop grands (`> 2 × 10^6`) soit `≡ 1 [4]` (ex. $\sigma(17^{16}) = 10949 \cdot 1749233 \cdot 2699538733$, tous trois `≡ 1 [4]`).
- **Action suivante proposée** : promouvoir `T23` (`e_q ∈ {10, 12, 16, 17}` + 3 classes infinies) en `[PROUVÉ LEAN]` en Track A (Sprint 39) ; si l'on souhaite poursuivre l'Axe 3 en Track B ultérieur, cibler d'abord **`e_q = 6` (`M^{12}`, `2e+1 = 13`)** avec Pocklington `powModFuelK6 64` sur les facteurs exacts de $\sigma(13^{12}) = 53 \cdot 264031 \cdot 1803647$ (où `264031 ≡ 3 [4]` et `1803647 ≡ 3 [4]` !) et/ou **`e_q = 25` (`M^{50}`)** & **`e_q = 31` (`M^{62}`, `63 = 9·7`, `cap = 31`)**.
