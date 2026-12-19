# DAG Track B — Sprint 36 (Cycle 62) : Pré-vol `T20` Bloc 1 (`4/4 PASS`) + PERCÉE MAJEURE **`T21` (`LockCEoOneAllKComplete.lean`) — Fermeture `100 %` de `P.α = 1 ∧ e₀ = 1` pour TOUT `k = ω(d) : ℕ` et CLÔTURE TOTALE DE `OddPerfect` POUR TOUT `ω(P.index) ≤ K_d` SOUS `JointRadicalBoundStmt` SEUL (ZÉRO `Poly_plane`, ZÉRO verrou résiduel pour `ω(d) ≤ K_d` !)**

- **Date** : `2026-12-19` (Sprint 36 / Cycle 62 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`).
- **Exécution synchrone intégrale** : tous les scripts Python/SymPy/Fraction 100 % exacts (ZÉRO `float`) et **les deux sondes Lean `v4.37.0` lecture seule complètes (`lake env lean --stdin -DwarningAsError=true`)** ont été exécutés directement dans le tour principal avec `exit 0` et `#print axioms` vérifiés sur **12/12** théorèmes publics (`4/4` pour `T20` Bloc 1 + `8/8` pour `T21`).
- **Double livrable de sprint** :
  1. **Pré-vol `T20` Bloc 1 (`4/4 PASS`)** — [`sprint_36_trackB_t20_lean_probes.py`](../scripts/sprint_36_trackB_t20_lean_probes.py) (`exit 0`, `11.99 s`, `-DwarningAsError=true`, `4/4` `#print axioms` = `[propext, Classical.choice, Quot.sound]`) : valide les 4 théorèmes Volet A / pure `ℕ` de `T20` (`super_cyclotomic_reciprocity_pure_nat`, `general_cyclotomic_reciprocity_sq_dvd_pure_nat`, `modular_bound_of_dvd_phi3_add_cofactor_general_e`, `lock_c_any_k_all_extra_prime_power_nielsen_bound`).
  2. **PERCÉE MAJEURE `T21` (`LockCEoOneAllKComplete.lean`) — PULVÉRISE LE BLOCAGE `ω(d) = 5` ET FERME TOUS LES `k = ω(d) : ℕ` D'UN SEUL COUP !**
     - Résout intégralement le **Blocage 2** de `reports/sprint_35_blockers.md` (les 2 survivants quadratiques `k = 5` de `T20`), et va **infiniment plus loin** : ferme **`100 %` de `P.α = 1 ∧ e₀ = 1`** (tous `k ≥ 1`, tous `g ≥ 1`, tous `e_j ≥ 1`) en gardant le cofacteur `g` dans `lock_c_d_joint_radical_eliminating_p` (`LockCJointRadical.lean:338` l'avait jeté !) et en couplant `stdDPoint` (`Fin k`) + partition `P.v = v_in * v_out` + `stdDExtraPoint` (`Fin (k + 1)`) + `T17-D` (`Cas A`).
     - En corollaire immédiat (**`odd_perfect_bounded_omega_d_complete_of_joint_radical`**) : sous `JointRadicalBoundStmt` SEUL, pour **TOUT `K_d : ℕ`**, **100 % des nombres parfaits impairs vérifiant `omega P.index ≤ K_d`** (tous `P.α ≥ 1`, tous `e₀ ≥ 1`, tous `g ≥ 1`, tous `ω(v_out)` arbitrairement grands !) échappant aux hypersurfaces propres vérifient **`n < B(K_d)`** — **renforcement strict de Dickson–Nielsen (`ω(n) ≤ K`)** vers **`ω(P.index) ≤ K_d`** (zéro `Poly_plane`, zéro verrou résiduel pour `ω(P.index) ≤ K_d` !).
     - **Toute la preuve Lean `v4.37.0` de `T21` (`1 535` lignes Lean, `2` `@[expose] def` + `8` théorèmes publics, `0 sorry`, `0 instance`, `2/2` `rfl`) a déjà compilé de bout en bout en `17.33 s` sous `-DwarningAsError=true` (`8/8` `#print axioms` purs)** dans [`sprint_36_trackB_t21_lean_probes.py`](../scripts/sprint_36_trackB_t21_lean_probes.py) !
     - **Arbitrage d'architecture recommandé pour Track A** : **`T21`** rend **obsolète** la partie Volet B `ω(d) = 4` de `T20` (`Blocs 2–4` de `sprint_35_trackB_dag.md`, ~1 700 l. pour le seul cas `k = 4`) au profit d'un module unique **`LockCEoOneAllKComplete.lean`** (~1 535 l., **1 seule passe**, compilé en `17 s`, couvrant **TOUT `k ≤ K_d`** !), tout en conservant les 4 théorèmes Volet A / pure `ℕ` de **`T20` Bloc 1** (`~460 l.`, déjà `4/4 PASS`) dans un module compagnon léger (ex. `CyclotomicReciprocityAndPurePower.lean`).

---

## 1. Synthèse des percées & tableau des statuts (strict anti-hallucination)

*(Note d'intégrité : Track B étant strictement lecture seule sur `strategy/`, aucun fichier `.lean` de `strategy/` n'a été créé ni modifié ; chaque théorème validé par `lake env lean --stdin -DwarningAsError=true` porte donc le statut exact `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`, prêt pour promotion en `[PROUVÉ LEAN]` par Track A.)*

| Piste / Théorème | Énoncé mathématique exact | Statut strict | Gain exact par rapport à `LockCEoOneDeep` (`T17`) / `T20` / `AssemblyStatusV7` |
| :--- | :--- | :---: | :--- |
| **`T20` Bloc 1 (`Thm 1a–1c, 2`)** — Super-Réciprocité pure `ℕ` & `ALL-PURE-POWER-V_out` | `q^b * q₀^(2a) < q^(4e+2)` (constante `1`), `q^2 ∣ Φ₃(q₀) ⇒ q < D ∧ 2 q₀^a < 3 q^(2e-1)`, modulaire `s·v` tout `e ≥ 1`, et `∀ r ∈ V_out, σ(r^(2e_r)) = q^c ⇒ n < 2^(4^(1 + k(R_max+1)))` (`EffectiveABC` seul, 0 `Poly = 0`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS 4/4]`** (`11.99 s`) | Pré-vol `T20` Bloc 1 levé (`4/4` `#print axioms` purs) ; outils pure `ℕ` & Volet A (`0 Poly = 0`) directement réutilisables. |
| **`T21` Thm 1 (`lock_c_d_joint_radical_keeping_g`)** | Sur `stdDPoint P q : Fin k → ℚ` (`1 / q_i^(2e_i+1)`), garder `g * P.p < 2 * q₀^(2e₀)` donne **`(g : ℝ) * (B : ℝ)^(1 - 3η) ≤ 2 * C * q₀^(1 + (2e₀ + 1)η)`** (`B = ∏_{j ≠ i₀} q_j^(2e_j - 1)`). À `e₀ = 1, η = 1/60` : **`g^20 * B^19 ≤ (2M)^20 * q₀^21`** (100 % puissances entières !). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Comble l'oubli de `LockCJointRadical.lean:338` (qui jetait `g`) ; détruit immédiatement les témoins `k = 5` de Sprint 35 (`17/6 > 1`, `5/2 > 1`, `1 + 3α₂ > 1`) ! |
| **`T21` Thm 2 (`lock_c_d_extra_joint_radical_keeping_g`)** | Sur `stdDExtraPoint P q r : Fin (k + 1) → ℚ` (`r ∈ V_out`), **`(g : ℝ) * (B * r^(2e_r - 1))^(1 - 3η) ≤ 2 * C * q₀^(1 + (2e₀ + 1)η)`**. À `e₀ = 1, η = 1/60` : **`B^19 * r^(19(2e_r - 1)) ≤ (2M)^20 * q₀^21`**. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Écrase tout `r ∈ V_out` frappant un premier actif `q_t` (`B * r^(2e_r - 1) ≥ Ω(q₀^(5/4))`) pour **tout `k : ℕ`** ! |
| **`T21` Thm 3 (`lock_c_any_k_e0_one_casB_complete_of_joint_radical`)** | Pour **TOUT `k : ℕ`**, **TOUT `g ≥ 1`**, **TOUS `e_j ≥ 1`** en Cas B (`∀ r ∈ V_out, q₀ ∤ σ(r^(2e_r))`), **`(radical P.index : ℝ) < 2^44 * M^18 ∧ n < B_fin`** (4 sous-cas : `B1a`, `B2a` directs ; `B1b` & `B2b` unifiés via `P.v = v_in * v_out`, `P.s ≤ B`, `v_in^2 ≤ B_rest` ⇒ soit `q₀^11 < 2^156 M^80`, soit `∃ r ∈ V_out` frappant `S_act` ⇒ `q₀^11 < 2^213 M^80`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | **PERCÉE HISTORIQUE** : ferme `100 %` de Cas B `e₀ = 1` pour **TOUS** les `k ≥ 1` en ~500 lignes de puissances entières pures (remplace toute l'analyse cas-par-cas `k = 3, 4, 5, ...` !). |
| **`T21` Thm 4–5 (`lock_c_any_k_e0_one_complete_of_joint_radical` & enveloppe `k ≤ K_d`)** | Combine `T17-D` (Cas A `e₀ = 1` tout `k`, déjà `[PROUVÉ LEAN]`) + `Thm 3` (Cas B `e₀ = 1` tout `k`) ⇒ fermeture `100 %` de `P.α = 1 ∧ e₀ = 1` pour tout `k : ℕ`, puis borne uniforme `k ≤ K_d`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Complète `LockCEoGeThreeComplete` (`3 ≤ e₀`) + `LockCEoTwoComplete` (`e₀ = 2`) : **`100 %` de `P.α = 1 ∧ ω(d) ≤ K_d` est fermé !** |
| **`T21` Thm 6 (`odd_perfect_bounded_omega_d_complete_of_joint_radical`)** | Pour **TOUT `K_d : ℕ`**, sous `JointRadicalBoundStmt` SEUL (zéro `Poly_plane`, zéro `(K, hABC)` séparé !), **TOUT** nombre parfait impair vérifiant **`omega P.index ≤ K_d`** (tous `P.α ≥ 1`, tous `e₀ ≥ 1`, tous `g ≥ 1`, tous `ω(v_out)`) hors des hypersurfaces propres vérifie **`n < B(K_d)`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | **CLÔTURE GLOBALE DE `ω(P.index) ≤ K_d`** (zéro verrou résiduel pour `ω(d) ≤ K_d` ; renforce strictement Dickson–Nielsen `ω(n) ≤ K` !). |
| **`T21` Thm 7–8 (`assembly_v7_volet_b_all_k_bridge` & filtre `descartesSpoof`)** | Relève `ResLockCOmegaGe3GGt1V7` directement à **`K_d < omega P.index`** (alignant **5/5** verrous Volet B sur `K_d < omega P.index` !), + filtre anti-*spoof* `100 % ℕ` (`descartesSpoof`, `22021` composé, témoin `q₀ = 13, p = 61`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** + **`[SONDE LEAN PASS]`** | Pont direct vers `AssemblyStatusV8 / V9` sans `Poly_plane`. |
| **Fermeture `ω(P.index) → ∞` (Volet B sans borne `K_d`)** | Lever `K_d < omega P.index` sous `JointRadicalBoundStmt` (où `C(k, η)` et `Poly_k` dépendent de `k`). | **`[CONJECTURE / NON PROUVÉ]`** | Seul mur résiduel global de Volet B — consigné en Section 5 (fiche de blocage stricte en 5 sections). |

---

## 2. Mécanisme mathématique exact de la percée `T21` (`[ESQUISSE COMPLÈTE]`)

### 2.1 Pourquoi la barrière `k = 5` s'effondre instantanément
Dans `strategy/Strategy/Proofs/LockCJointRadical.lean` (l. 338), la preuve de `lock_c_d_joint_radical_eliminating_p` utilisait la majoration grossière `P.p ≤ σ(q₀^(2e₀)) < 2 * q₀^(2e₀)`, **jetant le cofacteur `g = eulerGeneratorCofactor P q₀`**.
En conservant **`g * P.p = σ(q₀^(2e₀)) < 2 * q₀^(2e₀)`**, l'inégalité `Fin k` sur le point standard **`stdDPoint P q : i ↦ 1 / q_i^(2 e_i + 1)`** (qui ne dépend ni de `i₀`, ni de `g`, ni de `P.s`, ni de `P.v` !) se renforce sans aucun coût en :
$$g \cdot B^{1 - 3\eta} \;\le\; 2 C_k \cdot q_0^{1 + (2 e_0 + 1)\eta}, \qquad B := \prod_{j \ne i_0} q_j^{2 e_j - 1}.$$
Pour **`e₀ = 1`** et **`η = 1 / 60`** (`1 - 3η = 19/20`, `1 + 3η = 21/20`), en élevant à la puissance **20** (éliminant tout `Real.rpow` pour la suite !), avec `M := max (max C₁ C₂) 1` :
- **Équation maître `Fin k` (`★₁`)** : $g^{20} \cdot B^{19} \le 2^{20} M^{20} q_0^{21}$.
- **Équation maître `Fin (k + 1)` (`★₂`, pour tout `r ∈ V_out`)** : $B^{19} \cdot r^{19(2 e_r - 1)} \le 2^{20} M^{20} q_0^{21}$.

En échelle logarithmique ($\eta \to 0$), (`★₁`) donne $\sum_{j \ne i_0} (2 e_j - 1)\alpha_j + \gamma_g \le 1$, ce qui **pulvérise instantanément** les deux témoins LP `k = 5` de Sprint 35 :
- Témoin `W1` (`α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3`) : $\text{LHS} = \frac{17}{6} > 1$ !
- Témoin `W2` (`α = (1/2, 1, 0, 0), γ_g = 1`) : $\text{LHS} = \frac{5}{2} > 1$ !
- Témoin `S1` (`a₁ = 2, e₁ = 1, α₁ ≥ 1, g = q₂^2`) : $\text{LHS} \ge 1 + 3\alpha_2 > 1$ !

### 2.2 Fermeture en 4 sous-cas (100 % puissances entières, TOUT `k ≥ 1`, TOUT `g ≥ 1`)
En Cas B (`∀ r ∈ V_out, q₀ ∤ σ(r^(2e_r))`), `alpha_one_e0_one_v_index_eq_two` (`LockCEoOneDeep.lean`) garantit **`v_{q₀}(P.index) = 2`**, `q₀ ∤ P.s`, `q₀ ∤ P.v`, et `q₀^2 < 2 g P.s P.v^2`. Comme `q₀ ∤ g`, on a **`q₀^2 ∣ ∏_{j ≠ i₀} σ(q_j^(2 e_j))`**, d'où la disjonction exhaustive :
1. **`B1a` (`q₀^2 ∣ σ(q₁^(2e₁))`, `2 ≤ e₁`)** : $q_0^6 < 8 B^4 \implies q_0^{114} < 2^{57} B^{76} \le 2^{137} M^{80} q_0^{84} \implies q_0^{30} < 2^{137} M^{80} \implies q_0 < 2^{20} M^8$.
2. **`B2a` (`q₀ ∣ σ(q₁^(2e₁)) ∧ q₀ ∣ σ(q₂^(2e₂))`, `2 ≤ e₁ ∨ 2 ≤ e₂`)** : $q_0^5 < 32 B^4 \implies q_0^{95} < 2^{95} B^{76} \le 2^{175} M^{80} q_0^{84} \implies q_0^{11} < 2^{175} M^{80} \implies q_0 < 2^{20} M^8$.
3. **`B1b` (`S_act = {j₁}, e₁ = 1`) & `B2b` (`S_act = {j₁, j₂}, e₁ = e₂ = 1`) — TRAITÉS EN UN SEUL LEMME UNIFIÉ** :
   Poser $A_{\text{prod}} := \prod_{j \in S_{\text{act}}} q_j$, $\text{rest} := (\text{univ.erase } i_0) \setminus S_{\text{act}}$, $B_{\text{rest}} := \prod_{j \in \text{rest}} q_j^{2 e_j - 1}$. Alors $B = A_{\text{prod}} B_{\text{rest}}$, $q_0 < 2 A_{\text{prod}}$, et $\forall j \in S_{\text{act}}, q_0 < 2 q_j^2$.
   - De (`★₁`) et $q_0^{19} < 2^{19} A_{\text{prod}}^{19}$, on déduit **(♡)** : **$B_{\text{rest}}^{19} < 2^{39} M^{20} q_0^2$**.
   - Par `casB_v_split_and_bounds_ak` (100 % `ℕ`) : $P.v = v_{\text{in}} \cdot v_{\text{out}}$, **$P.s \le B$** (car $P.s$ sans carré et $q_0 \nmid P.s$), **$v_{\text{in}}^2 \le B_{\text{rest}}$** (car $v_{q_j}(P.v) = 0$ pour $j \in \{i_0\} \cup S_{\text{act}}$ et $2 v_{q_j}(P.v) \le 2 e_j - 2 < 2 e_j - 1$ pour $j \in \text{rest}$ !), et $W := \prod_{r \in V_{\text{out}}} \sigma(r^{2 e_r}) \mid P.\text{index}$ vérifie $v_{\text{out}}^2 \le W$.
   - **Branche (i)** — aucun $q_j$ ($j \in S_{\text{act}}$) ne divise $W$ : alors $W \mid \prod_{j \in \text{rest}} q_j^{2 e_j} \le B_{\text{rest}}^2$, donc $v_{\text{out}}^2 \le B_{\text{rest}}^2$ et $q_0^2 < 2 g B B_{\text{rest}}^3$. En élevant à la puissance **19** et en utilisant $g^{19} B^{19} \le g^{20} B^{19} \le 2^{20} M^{20} q_0^{21}$ et **(♡)³** :
     $$q_0^{38} < 2^{19} (g^{20} B^{19}) (B_{\text{rest}}^{19})^3 < 2^{156} M^{80} q_0^{27} \implies q_0^{11} < 2^{156} M^{80} \implies q_0 < 2^{20} M^8.$$
   - **Branche (ii)** — $\exists j_t \in S_{\text{act}}, \exists r \in V_{\text{out}}, q_{j_t} \mid \sigma(r^{2 e_r})$ : alors $q_0 < 2 q_{j_t}^2 < 8 (r^{2 e_r})^2 \le 8 (r^{2 e_r - 1})^4$. En multipliant par $q_0^4 < 16 B^4$ et élevant à la puissance **19** contre (`★₂`)⁴ :
     $$q_0^{95} < 2^{133} (B^{19} r^{19(2 e_r - 1)})^4 \le 2^{213} M^{80} q_0^{84} \implies q_0^{11} < 2^{213} M^{80} \implies q_0 < 2^{20} M^8.$$
4. **Conclusion uniforme** : $q_0 < 2^{20} M^8 \implies B^{19} < 2^{440} M^{188} \implies B < 2^{24} M^{10} \implies \operatorname{rad}(P.\text{index}) \le q_0 B < 2^{44} M^{18} \implies n < B_{\text{fin}}(k)$ via `SmallEulerPowerBounds` !

---

## 3. Batteries de vérifications & Sondes Lean `v4.37.0` (`100 % PASS`)

| Script exécuté (synchrone, lecture seule) | Verdict | Temps | Couverture & `#print axioms` |
| :--- | :---: | :---: | :--- |
| [`sprint_36_trackB_t21_exact_verify.py`](../scripts/sprint_36_trackB_t21_exact_verify.py) | **`PASS`** (`exit 0`, `5/5` batteries) | `0.179 s` | `100 % int / Fraction / SymPy` (ZÉRO `float`) : `7/7` identités SymPy à `η = 1/60`, 4 sous-cas entiers (`q₀ < 2^20 M^8`, `rad(d) < 2^44 M^18`), réfutation exacte `W1 = 17/6`, `W2 = 5/2`, `S1`, **`22 621`** configurations combinatoires `k = 1..5` (incl. `rest = ∅`, `V_out = ∅`), filtre `descartesSpoof`. |
| [`sprint_36_trackB_t20_lean_probes.py`](../scripts/sprint_36_trackB_t20_lean_probes.py) | **`PASS`** (`exit 0`, `-DwarningAsError=true`) | `11.99 s` | **`4/4` théorèmes `T20` Bloc 1 compilés & vérifiés** (`523` l.), `0` avertissement, `0 sorry`, **`4/4` `#print axioms` = `[propext, Classical.choice, Quot.sound]`** (`super_cyclotomic_reciprocity_pure_nat`, `general_cyclotomic_reciprocity_sq_dvd_pure_nat`, `modular_bound_of_dvd_phi3_add_cofactor_general_e`, `lock_c_any_k_all_extra_prime_power_nielsen_bound`). |
| [`sprint_36_trackB_t21_lean_probes.py`](../scripts/sprint_36_trackB_t21_lean_probes.py) | **`PASS`** (`exit 0`, `-DwarningAsError=true`) | `17.33 s` | **PREUVE COMPLÈTE DE BOUT EN BOUT DE `T21` (`1 535` l. Lean, `2` `@[expose] def` + `8` thms publics)**, `0` avertissement, `0 sorry`, `0 instance`, `2/2` contrôles `rfl` PASS, **`8/8` `#print axioms` = `[propext, Classical.choice, Quot.sound]`** ! |

---

## 4. DAG prêt-à-formaliser pour Track A — `strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean` (~1 535 l., **1 seule passe**, `17 s` de compilation, `0 instance`, `0 sorry`)

*(Le code Lean complet, 100 % compilant sous `-DwarningAsError=true`, réside déjà verbatim dans `PROBE_T21_FULL` de [`sprint_36_trackB_t21_lean_probes.py`](../scripts/sprint_36_trackB_t21_lean_probes.py) — il suffit de remplacer `namespace T21AllKProbe` par `namespace Strategy.Proofs`, de retirer les 2 `example`/`#print axioms` de test final, et d'ajouter `public import Strategy.Proofs.LockCEoOneAllKComplete` dans `strategy/Strategy/Proofs.lean` !)*

### En-tête `module` Lean `v4.37.0`
```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoOneDeep
public import Strategy.Proofs.LockCOmegaTwoComplete

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
```
*(Strictement `0 instance` [`IMP-06`], `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, aucun import `Strategy` dans `Assumptions` [`IMP-01`], strictement anti-`IMP-12`.)*

### Inventaire exact des 2 `@[expose] def` et 8 théorèmes publics (`Blocs 0 → 3`)

1. **`@[expose] def stdDPoint {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) : Fin k → ℚ`** — `fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))` (`rfl` vérifié).
2. **`@[expose] def stdDExtraPoint {n k : ℕ} (P : OddPerfectParams n) (q : Fin k → ℕ) (r : ℕ) : Fin (k + 1) → ℚ`** — `Fin.cases ((1 : ℚ) / ((r : ℚ) ^ (2 * P.m.factorization r + 1))) (stdDPoint P q)` (`rfl` vérifié).
3. **`theorem lock_c_d_joint_radical_keeping_g`** `(hJ : JointRadicalBoundStmt) (k : ℕ) {η : ℝ} (hη : 0 < η)` : `(eulerGeneratorCofactor P (q i₀) : ℝ) * (B : ℝ) ^ (1 - 3 * η) ≤ 2 * C * (q i₀ : ℝ) ^ (1 + ((2 * e i₀ + 1 : ℕ) : ℝ) * η)`.
4. **`theorem lock_c_d_extra_joint_radical_keeping_g`** `(hJ : JointRadicalBoundStmt) (k : ℕ) {η : ℝ} (hη : 0 < η)` : version `Fin (k + 1)` sur `stdDExtraPoint P q r` (`r ∈ V_out`).
5. **`theorem lock_c_any_k_e0_one_casB_complete_of_joint_radical`** `(hJ : JointRadicalBoundStmt) (k : ℕ)` : fermeture **`100 %`** de Cas B `e₀ = 1` (tous `k`, tous `g ≥ 1`, tous `e_j ≥ 1`) ⇒ `(radical P.index : ℝ) < (2 : ℝ) ^ 44 * M ^ 18 ∧ n < B_fin`.
6. **`theorem lock_c_any_k_e0_one_complete_of_joint_radical`** `(hJ : JointRadicalBoundStmt) (k : ℕ)` : combinaison Cas A (`T17-D`) + Cas B (`Thm 5`) ⇒ `n < B_fin` pour **tout `k : ℕ`** (`P.α = 1, e₀ = 1`).
7. **`theorem lock_c_bounded_omega_d_e0_one_uniform_bound`** `(hJ : JointRadicalBoundStmt) (K_d : ℕ)` : enveloppe uniforme `k ≤ K_d` pour `e₀ = 1`.
8. **`theorem odd_perfect_bounded_omega_d_complete_of_joint_radical`** `(hJ : JointRadicalBoundStmt) (K_d : ℕ)` : **CLÔTURE GLOBALE `100 %` DE `OddPerfect` POUR `omega P.index ≤ K_d`** (tous `P.α ≥ 1`, tous `e₀ ≥ 1`, tous `g ≥ 1`, tous `ω(v_out)`, zéro `Poly_plane`, zéro verrou résiduel).
9. **`theorem assembly_v7_volet_b_all_k_bridge`** `(hJ : JointRadicalBoundStmt) (K_d : ℕ)` : `B ≤ n → K_d < omega P.index` (élimine définitivement le dernier asymétrique `4 ≤ ω(d)` de `AssemblyStatusV7`, alignant `5/5` verrous Volet B sur `K_d < omega P.index` !).
10. **`theorem descartesSpoof_and_all_k_e0_one_filter`** : filtre anti-*spoof* `100 % ℕ` (`descartesSpoof`, `22021` ne divise aucun `q^2+q+1` pour `q ∈ {3, 7, 11, 13}`, témoin `13^2 + 13 + 1 = 3 * 61`).

### Recommandation d'ordonnancement pour Track A (après clôture `T18`)
1. **`T19`** (`LockBGeneralAlphaDeep.lean`, `5/5` sondes `PASS`) — renforcement Volet A & Volet B Verrou B (`α ≥ 9` & `α = 5`).
2. **`T21`** (`LockCEoOneAllKComplete.lean`, `1 535` l., **1 seule passe**, `17.33 s` en sonde, `8/8` `#print axioms` purs) + éventuellement **`T20` Bloc 1** (`~460` l., `4/4` `#print axioms` purs, dans un module léger `CyclotomicReciprocityAndPurePower.lean` pour les 4 outils pure `ℕ` / Volet A). *(NE PAS perdre 2 sprints sur les Blocs 2–4 de `T20` pour le seul cas `ω(d) = 4`, désormais 100 % absorbé par `T21` pour tout `k ≤ K_d` !)*
3. **`AssemblyStatusV8.lean`** consolidant **`T17 + T18 + T19 + T21`** : livre en Volet B la **clôture complète de `ω(P.index) ≤ K_d`** (zéro `Poly_plane`, **5/5** verrous résiduels Volet B unifiés sous **`K_d < omega P.index`** !).

---

## 5. Fiche de blocage stricte (5 sections — prête à fusionner dans `reports/sprint_36_blockers.md`)

### Blocage exploratoire `T21` — Frontière ultime de Volet B (`JointRadicalBoundStmt`) : lever `K_d < omega P.index` (`ω(d) → ∞`)

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul l'existence d'une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (afin de franchir le seul mur résiduel désormais commun aux 5 verrous de Volet B). Statut : **`[CONJECTURE / NON PROUVÉ]`**. *(Le Blocage 2 de `reports/sprint_35_blockers.md` — survivants quadratiques à `ω(d) = 5` et timeout sonde Lean `T20` — est **100 % RÉSOLU** au Sprint 36 !)*
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `LockCJointRadicalTight.lean` (`3A`), `LockCEoGeThreeComplete.lean` (`3E+`), `LockCEoTwoComplete.lean` (`3F`/`3F-Mod`), `LockCEoOneDeep.lean` (`T17-D`) — **`[PROUVÉ LEAN]`** : ferment `5 ≤ P.α ∧ k ≤ K_d`, `P.α = 1 ∧ 2 ≤ e₀ ∧ k ≤ K_d`, et Cas A `e₀ = 1` tout `k`.
  2. `sprint_36_trackB_t21_exact_verify.py` (`exit 0`, `0.179 s`, `5/5` batteries PASS, `22 621` configs) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. `sprint_36_trackB_t21_lean_probes.py` (`exit 0`, `17.33 s`, `-DwarningAsError=true`, `8/8` `#print axioms` purs `[propext, Classical.choice, Quot.sound]`, `2/2` `rfl` PASS) — **`[ESQUISSE COMPLÈTE]` + `[SONDE LEAN PASS]`** : ferme `100 %` de Cas B `e₀ = 1` pour **tout `k : ℕ`** (`rad(d) < 2^44 M^18`) et **100 % de `OddPerfect` pour tout `omega P.index ≤ K_d`** (`odd_perfect_bounded_omega_d_complete_of_joint_radical`, zéro `Poly_plane`, renforcement strict de Dickson–Nielsen `ω(n) ≤ K` vers `ω(P.index) ≤ K_d`).
- **Point de rupture (le « mur » ultime de Volet B)** :
  Dans `Assumptions.JointRadicalBoundStmt` (`ExternalConjectures.lean:126`), la quantification `∀ (k : ℕ) (η : ℝ), 0 < η → ∃ (P : MvPolynomial (Fin k) ℚ) (C : ℝ), ...` ne fournit **aucune borne effective sur `C(k, η)` ni sur `deg(P_k)` en fonction de la dimension `k`**, et chaque application du système sur `P.index.primeFactors` fixe `k = omega P.index`. Sans borne a priori `omega P.index ≤ K_d` (ni borne inconditionnelle ou *abc* sur `omega P.index` — qui entraînerait presque aussitôt la finitude globale), on ne peut pas passer de `∀ K_d, ∃ B(K_d), (ω(d) ≤ K_d → n < B(K_d))` à une borne uniforme indépendante de `ω(d)`.
- **Tentatives écartées + contre-exemples exacts** :
  - *Poursuivre l'approche cas-par-cas `T20` (`ω(d) = 4`, puis `ω(d) = 5` en `Fin (k + 2)`) sur `mixedEq2EvalPoint` seul* — **rendu obsolète (`[SUPERSÉDÉ]`)** : `mixedEq2EvalPoint` perdait le signe négatif sur `γ_g`, créant les faux survivants `k = 5` (`W1 = 17/6`, `W2 = 5/2`) ; garder `g` dans `stdDPoint` (`LockCJointRadical.lean:338`) ferme **tout `k : ℕ`** en `17 s` de Lean sans jamais utiliser `Fin (k + 2)`.
  - *Borner `n` uniformément en `k` par `BakerExplicitABCStmt` sur l'unique équation `Eq2` à `e₀ = 1`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : à `e₀ = 1`, `c₀ = 2 g (q₀ - 1) P.s P.v^2 ≈ q₀^3` alors que `rad(a₀ b₀ c₀) ≥ a₀ * q₀ * (q₀ - 1) ≈ g q₀^3 ≥ c₀` (qualité *abc* `< 1` même à `ω = 3`).
- **Action suivante proposée** :
  1. **Track A** : clôturer `T18`, formaliser `T19` (`LockBGeneralAlphaDeep.lean`), puis formaliser directement **`T21` (`LockCEoOneAllKComplete.lean`, 1 passe, `~17 s` de build, + `T20` Bloc 1)** et consolider **`AssemblyStatusV8.lean`** (`ω(d) ≤ K_d` 100 % clos en Volet B, zéro `Poly_plane`).
  2. **Track B (Sprint 37)** : pivoter vers les 3 fronts encore ouverts **hors `ω(d) ≤ K_d` Volet B** :
     - **Front 1 — Volet A (`EffectiveABC` seul, ZERO `Poly = 0`)** : exploiter `T20` Bloc 1 (`super_cyclotomic_reciprocity_pure_nat` + `ALL-PURE-POWER-V_out`) et la Réciprocité Cyclotomique Quadratique de `T19` pour fermer de nouvelles strates de `ResLockCOmegaGe3GGt1V7` (`ω(d) = 3`) et `ResLockBAlpha5V7` (`v_p = 2, e_q ∈ {1, 2}`) **sans `JointRadicalBoundStmt`** ;
     - **Front 2 — Axe 3 inconditionnel (`KanoldUniformExponents` Passe 3)** : étudier l'élimination complète de `e_q = 6` (`M^{12}`, `13 ∣ n`), `e_q = 8` (`M^{16}`, `17 ∈ m.pf`) ou `e_q = 10` (`M^{20}`, `3^20 ∣ n`) en 100 % `ℕ` via `powModFuelK6` ;
     - **Front 3 — Axe 4 inconditionnel (`RadicalRegimeTightV4`)** : explorer les améliorations constantes/exposants sur la feuille résiduelle `C1 / C2(2d-iii, e_t = 1)` (au-delà de `2^21 * rad(n)^8 < n^5` ou levier `n ≤ K^100`).
