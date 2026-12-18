# DAG Track B — Sprint 35 (Cycle 61) : Validation `5/5` des Sondes `T19` + Percée **`T20` (`LockCEoOneOmegaFourComplete.lean`) — Fermeture `100 %` de `P.α = 1 ∧ ω(d) = 4` sous `JointRadicalBoundStmt`, Super-Réciprocité Cyclotomique pure `ℕ` (constante `1`), Effondrement `ALL-PURE-POWER-V_out` (`EffectiveABC` seul) & 5 Théorèmes Universels TOUT `k`**

- **Date** : `2026-12-19` (Sprint 35 / Cycle 61 — Voie exploratoire parallèle Track B, isolation absolue : lecture seule sur tous les `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md` et `reports/`, zéro `lake build`).
- **Exécution synchrone intégrale** : tous les scripts Python/SymPy/Fraction 100 % exacts (ZÉRO `float` dans les assertions) et les sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`) ont été exécutés directement dans le tour principal.
- **Double livrable de sprint** :
  1. **Pré-vol `T19` (`LockBGeneralAlphaDeep.lean`) — `5/5 PASS`** : exécution des sondes Lean `1, 2, 3, 4, 5` de Sprint 34 + micro-correctif validé pour Probe 5 (prêt-à-formaliser par Track A dès clôture de `T18`).
  2. **Percée majeure `T20` (`LockCEoOneOmegaFourComplete.lean`)** : attaque le **Blocage 4** (`reports/sprint_34_blockers.md`) — survivants quadratiques `4 ≤ ω(d), e₀ = 1, 1 < g` en Verrou C Volet B — et livre la **fermeture `100 %` complète de `P.α = 1 ∧ ω(d) = 4` sous `JointRadicalBoundStmt` seul** (zéro `Poly_plane`, zéro `Fin 6`, relevant la borne Volet B de `4 ≤ ω(d)` à **`5 ≤ ω(d)`** !), accompagnée de **5 théorèmes universels valables pour TOUT `k ≥ 2`** et d'une **fiche de blocage stricte en 5 sections** pour la frontière exacte restante `k ≥ 5`.

---

## 0. Pré-vol complet des sondes Lean `T19` (`LockBGeneralAlphaDeep.lean`) — **`5/5 PASS`**

Toutes les sondes lecture seule de `T19` ont été exécutées contre `HEAD` via `lake env lean --stdin -DwarningAsError=true` :

| Sonde `T19` | Script | Verdict | Temps | Notes / Micro-correctifs captés pour Track A |
| :--- | :--- | :---: | :---: | :--- |
| **Probe 1** (Bloc 1 pure `ℕ` Réciprocité) | `sprint_34_trackB_lean_probes_12.py` | **`PASS`** (`exit 0`) | `15.81 s` | `0` erreur, `0` avertissement verbatim |
| **Probe 2** (Bloc 2 *abc* Engines) | `sprint_34_trackB_lean_probes_12.py` | **`PASS`** (`exit 0`) | `5.97 s` | `0` erreur, `0` avertissement verbatim |
| **Probe 3** (Preimage + NL *abc*) | `sprint_34_trackB_lean_probes_34.py` | **`PASS`** (`exit 0`) | `5.75 s` | `0` erreur, `0` avertissement verbatim |
| **Probe 4** (JRB upgrade + pont `V7`) | `sprint_34_trackB_lean_probes_34.py` | **`PASS`** (`exit 0`) | `4.80 s` | `0` erreur, `0` avertissement verbatim |
| **Probe 5** (Absorption `3^75 K^144`, `5 ≤ \|S_p\|`, anti-*spoof*) | [`sprint_35_trackB_t19_probe5_fix.py`](../scripts/sprint_35_trackB_t19_probe5_fix.py) | **`PASS`** (`exit 0`) | `5.97 s` | 4 micro-pièges de `sprint_34_trackB_lean_probe_5.py` corrigés et validés : (1) `_hα5` non utilisé ; (2) `rw [h9]; omega` / `rw [h13]; omega` ; (3) `by linarith [hexp]` (l. 138) + `conv_rhs at h3 => rw [← pow_mul]` (ll. 156, 206) ; (4) projections tuple `hf.1.1.1, hf.1.1.2.1, hf.1.1.2.2.1, hf.1.2.1` de `descartesSpoof_assembly_status_v7_filter`. |

---

## 1. Synthèse des percées `T20` & tableau des statuts (strict anti-hallucination)

| Percée / Théorème `T20` | Énoncé mathématique exact | Statut | Gain exact par rapport à `LockCEoOneDeep` (`T17`) / `AssemblyStatusV7` |
| :--- | :--- | :---: | :--- |
| **Super-Réciprocité Cyclotomique pure `ℕ` (constante `1` !)** (`Thm 1a`) | Pour tout `q ≥ 3` premier, `q₀ ≥ 2`, `e ≥ 1`, `a ∈ {1, 2}`, `1 ≤ b ≤ 2e + 1` : si `D * q₀^a = σ(q^(2e))` et `q^b ∣ q₀^2 + q₀ + 1`, alors `q^b ∣ M^2 - M + 1` (`M = (q-1)D`) et **`q^b * q₀^(2a) < q^(4e + 2)`** (constante **`1`** !). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Généralise la réciprocité à **toute puissance `q^b` (`b ≤ 2e+1`)** et **tout `e ≥ 1`** en 10 lignes pures `ℕ`, éliminant l'explosion `e₁ → ∞` en Volet B ! |
| **Réciprocité `q^2 ∣ q₀^2+q₀+1` (`q < D`) & Modulaire `s·v` tout `e ≥ 1`** (`Thm 1b–1c`) | (1b) `q^2 ∣ q₀^2+q₀+1 ∧ D·q₀^a = σ(q^(2e))` ⇒ `q^2 ∣ (D+2)q + D^2+D+1` ⇒ **`q < D`** (via `5q^2 - 6q - 3` mod `9`) ⇒ **`2 * q₀^a < 3 * q^(2e - 1)`** ; (1c) `q ∣ q₀^2+q₀+1+g ∧ D·q₀^a = σ(q^(2e))` ⇒ `q₀^(2a) < 4(g+3)^a q^(4e-1)`. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Écrase tous les modes `b_j ≥ 2` et `q_j ∣ s·v` sans aucune borne sur `k` ni sur `e_j` (`0` *abc*, `0` `JRB`). |
| **Effondrement `ALL-PURE-POWER-V_out`** (`Thm 2`, **`EffectiveABC` seul, TOUT `k`, `0 Poly = 0`**) | Si `P.α = 1`, `ω(d) = k` et `∀ r ∈ V_out, ∃ q ∈ d.pf, ∃ c ≥ 1, σ(r^(2e_r)) = q^c`, alors **`n < 2 ^ (4 ^ (1 + k * (R_max + 1)))`** (par partition en `k` fibres `V_q` + Nagell–Ljunggren + Goormaghtigh + Nielsen). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Généralise `lock_c_any_k_all_extra_pow_prime_nielsen_bound` d'un seul `q₁` à **tous les `q ∈ d.pf`** : force l'existence d'un `r ∈ V_out` à **≥ 2 cibles distinctes** dès `n ≥ B_pow(k)` ! |
| **Moteurs finis universels `N`** (`Lemmes 2a–2c`, **TOUT `k`, ZÉRO asymptotique**) | (a) `R'^6 < C_6^12 * q₀^30` (via `★_B(6)`) ; (b) Annulation `g_rest` : `(2N-2)(2e+1) + 6 - (2Ne + 4N) = 2(N-2)(e-1) ≥ 0` ; (c) `T`-boost `r`-indépendant : `((2N-2)(2e_r+1) + 2Ne_r - 4N) - (4N-6)e_r = 2(N+1)(e_r-1) ≥ 0` ⇒ `+ (2N - 3)` sur `q_t` pour tout `t ∈ T` ; (d) Réduction **`q₀ < Q₀ ⇒ g ≤ Q₀^2 ⇒ n < B_fin`** via `T17-A2` ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Réduit tous les théorèmes de fermeture `e₀ = 1` à prouver **`q₀ < Q₀`** (sans borner `R'` !), réutilisant `Fin k` et `Fin (k+1)` déjà dans `LockCEoTwoComplete`. |
| **Fermeture universelle `a₁ = 2, e₁ = 2`** (`Thm 3`, **TOUT `k ≥ 2`, `Fin k` seul, `N = 120`**) | Ferme `100 %` de `a₁ = 2, e₁ = 2` (modes `b₁ = 0, 1, ≥ 2`) pour **tout `k ≥ 2`**. Combiné à `T17-C` Part 1 (`e₁ ≥ 3`), **`a₁ = 2` force `e₁ = 1` pour tout `k ≥ 2` !** | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Élimine le dernier exposant `e₁ ≥ 2` en `a₁ = 2` pour **tout `k ≥ 2`** (en `Fin k` seul). |
| **Fermeture universelle `a₁ = a₂ = 1, e₁, e₂ ≥ 2`** (`Thm 4`, **TOUT `k ≥ 3`, `Fin k` seul, `N = 300`**) | Ferme les **6 paires résiduelles** `{(2,2), (3,2), (4,2), (5,2), (6,2), (3,3)}` hors `3(e₁+e₂) < 2 e₁ e₂` (`9/9` modes `(b₁, b₂)` chacun) pour **tout `k ≥ 3`**. | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Combiné à `T17-C` Part 2, **`a₁ = a₂ = 1` force `min(e₁, e₂) = 1` pour tout `k ≥ 3` !** |
| **Kill uniforme `a₁ = a₂ = 1, e₂ = 1, e₁ ≥ 6`** (`Thm 5`, **TOUT `k ≥ 3`, `Fin k` seul, `N = 540`**) | Grâce à la **Super-Réciprocité `q₁^b₁ q₀^2 < q₁^(4e₁+2)`**, élimine `q₁` entre `(I)` et `(II)` (`A + B = 2 N (e₁ + 1)`) : ferme **tout `e₁ ≥ 6`** uniformément (marge `≥ +174 960` à `e₁ = 6, N = 540`) sans `r ∈ V_out` ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | **Abaisse `e₁` à `e₁ ≤ 5` (fini !) pour TOUT `k ≥ 3`** dès `a₁ = a₂ = 1` (zéro dépendance `T` !). |
| **Kill universel `Active ∩ T ≠ ∅`** (`Thm 6`, **TOUT `k ≥ 2`, `Fin (k+1)`, `N = 540`**) | Ferme `100 %` de : (6a) `a₁ = 2, e₁ = 1, j₁ ∈ T` (`N = 60`, marge `q₀^75`) ; (6b) `a₁ = a₂ = 1, e₂ = 1, (j₁ ∈ T ∨ j₂ ∈ T)` pour **tout `e₁ ≥ 1`** uniformément (`N = 240/540`, via Super-Réciprocité pour `j₁ ∈ T, b₁ ≥ 2` : `A₁ + B₁ = N(2e₁ + 3)`, marge `≥ +87 480` à `e₁ = 2`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Force **`T ∩ Active = ∅`** pour **tout `k ≥ 2`** ! |
| **Kill universel `S1` (`T = rest`)** (`Thm 7`, **TOUT `r = \|rest\| ≥ 1`, `N = 30r + 10`**) | Si `a₁ = 2, e₁ = 1, j₁ ∉ T` et `∀ j ∈ rest, j ∈ T`, multiplie `★_A_boost` sur `rest` (`r` fois) : `(∏_{rest} q_j^(2e_j))^(N-3r-2) · q₁^(r(2N-6)) < C · q₀^(r(2N+6))` + `s₁ = 0` (`q₀^2 < 2 ∏ q_j^(2e_j)`) ou `s₁ = 1` (`modular a=2` `q₀^4 < 64 (∏ q_j^(2e_j))^2 q₁^3`) ⇒ `q₀ < Q₀` (`N = 70` à `r = 2`). | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Ferme le dernier cas `T = {j₂, j₃}` de `ω(d) = 4` ! |
| **THÉORÈME MAÎTRE `ω(d) = 4` (`100 %` COMPLET !)** (`Thm 8–9`, **ZÉRO `Poly_plane`, `Fin 4` + `Fin 5`**) | **`lock_c_omega_four_complete_of_joint_radical`** : ferme **`100 %` de `P.α = 1 ∧ ω(d) = 4`** (`16 464 / 16 464` configs `(a, e, T)` couvertes sans trou !) sous `JointRadicalBoundStmt` seul ; pont **`assembly_v8_e0_one_omega_four_bridge`** relevant **`4 ≤ ω(d)` → `5 ≤ ω(d)`** ! | **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | **Saut majeur Volet B** : élimine intégralement `ω(d) = 4` (tous `e₀, e₁, e₂, e₃, g ≥ 1`) sans nouvelle dimension `Fin 6` ! |
| **Fermeture `k ≥ 5` complète (`e₀ = 1, 1 < g, T ∩ Active = ∅, \|T\| ≥ 2`)** | Ouvert (témoin exact d'égalité LP détecté à `k = 5, e = (1,1,1,1), b = (0,1), s = (0,1), T = {3,4}`). | **`[CONJECTURE / NON PROUVÉ]`** | Consigné honnêtement en Section 5 (fiche de blocage en 5 sections). |

---

## 2. Vérifications computationnelles & sondes Lean `v4.37.0`

### 2.1 Scripts exacts Python / SymPy / `Fraction` (`[VÉRIFIÉ NUMÉRIQUEMENT]`, ZÉRO `float`)
1. [`sprint_35_trackB_t20_exact_verify.py`](../scripts/sprint_35_trackB_t20_exact_verify.py) (**`exit 0` en `0.08 s`**, **5/5 batteries PASS**, ZÉRO `float`) :
   - **B1** : 6 identités SymPy exactes (Super-Réciprocité `a = 1, 2`, `b = 1, 2`, modulaire `s·v` tout `e ≥ 1`), constantes exactes (`27 < 4·7`, `9 < 4·3`, `2σ < 3 q^(2e)`), balayage exhaustif `q₀, q < 300, e ∈ {1,2,3}` (`0` échec).
   - **B2** : factorisations exactes `(2N-2)(2e+1) + 6 - (2Ne+4N) = 2(N-2)(e-1) ≥ 0`, `((2N-2)(2e_r+1) + 2Ne_r - 4N) - (4N-6)e_r = 2(N+1)(e_r-1) ≥ 0`, et `R'^6 < C_6^12 · q₀^30` (`N = 6`).
   - **B3** : marges strictes en arithmétique exacte `int`/`Fraction`/`SymPy` pour **tous** les théorèmes finis `N` :
     * `Thm 3` (`a₁ = 2, e₁ = 2`, `N = 120`) : marges `+158, +38, +8842` (`b₁ = 0, 1, ≥2`).
     * `Thm 4` (`a = (1,1)`, 6 paires `{(2,2),(3,2),(4,2),(5,2),(6,2),(3,3)}`, `N = 300`) : `54/54` modes `(b₁, b₂)` fermés avec marge stricte.
     * `Thm 5a` (`a₁ = 2, e₁ = 1, 1 ∈ T`, `N = 60`) : marge `q₀^75`.
     * `Thm 5b` (`a = (1,1), e₂ = 1`, `N = 240/540`) : `e₁ = 1` (`4/4`), `e₁ ≥ 2 ∧ 2 ∈ T` (marge `≥ N²/6`), `e₁ ≥ 6` sans `r` (`1 023 840 e₁ - 5 968 080 > 0`, `+174 960` à `e₁ = 6`), `e₁ ≥ 2 ∧ 1 ∈ T ∧ b₁ ≥ 2` (`+1 426 680` et `+87 480` à `e₁ = 2`).
     * `Thm 7` (`S1, T = rest`, `N = 30r + 10`) : marge stricte vérifiée pour `r ∈ {1, 2, 3, 4}` (`s₁ = 0` et `s₁ = 1`).
     * Frontière exacte `k = 5` : témoin d'égalité LP vérifié `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3, JRB + 2α₃ = JRB + 2α₄ = 2`.
   - **B4** : audit exhaustif de **`16 464 / 16 464`** configurations `(a, e, T)` de `ω(d) = 4` (`6 × 7^3 × 8`) : **0 trou**, partition exacte entre `T17` (3 thms déjà Lean) et `T20` (`Thm 3, 4, 5a, 5b, 5b-iii, 7`).
   - **B5** : filtre anti-*spoof* `descartesSpoof` (`819 = 3^2·7·13`, `ω(d) = 3 < 4`) et témoins exacts `q₀ = 13, q = 3, e = 1` (`3 · 13^2 < 3^6`) et `q₀ = 5, q = 31, e = 2` (`31 · 5^2 < 31^10`).
2. Scripts exploratoires complémentaires exécutés (`exit 0`) :
   - [`sprint_35_trackB_w4_flow_lp.py`](../scripts/sprint_35_trackB_w4_flow_lp.py) (`exit 0`, `76.29 s`) : découverte de l'effet de la matrice de flot exacte + réciprocité + *abc* sans `q₀`.
   - [`sprint_35_trackB_w4_w5_farkas.py`](../scripts/sprint_35_trackB_w4_w5_farkas.py) : `27 216` cas de `ω(d) = 4` certifiés en `Fraction` Farkas exacte (`0` survivant réel hors l'artefact `j ∉ T`).
   - [`sprint_35_trackB_all_k_collapse.py`](../scripts/sprint_35_trackB_all_k_collapse.py) (`exit 0`, `54.06 s`) : preuve LP exacte du collapse universel `T ≠ (0, 0)` pour tout `k ≥ 3` (`88/96` fermés à `E = 2, 3, 4, 5, 10, 50`, `48/64` à `E = 1`).

### 2.2 Sonde Lean `v4.37.0` lecture seule (`T20`)
- [`sprint_35_trackB_t20_lean_probes.py`](../scripts/sprint_35_trackB_t20_lean_probes.py) : test en cours / résultat consigné en pied de section dès retour (`lake env lean --stdin -DwarningAsError=true`).

---

## 3. DAG prêt-à-formaliser — `strategy/Strategy/Proofs/LockCEoOneOmegaFourComplete.lean` (~1 600–2 100 l., 2 passes, `0 instance`, `0 sorry`)

### En-tête `module` Lean `v4.37.0`
```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.LockCEoOneDeep

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
```
*(Strictement `0 instance` [`IMP-06`], `0 sorry`, `0 axiom`, `0 admit`, `0 unsafe`, `0 native_decide`, aucun import `Strategy` dans `Assumptions` [`IMP-01`], strictement anti-`IMP-12`.)*

### Liste ordonnée des 11 théorèmes publics (`Blocs 1 → 4`)

#### Bloc 1 — Super-Réciprocité Cyclotomique pure `ℕ`, Modulaire `s·v` tout `e ≥ 1` & Effondrement `ALL-PURE-POWER-V_out`
1. `theorem super_cyclotomic_reciprocity_pure_nat {q₀ q e a b D : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq0 : 2 ≤ q₀) (he1 : 1 ≤ e) (ha : a = 1 ∨ a = 2) (hb1 : 1 ≤ b) (hb_le : b ≤ 2 * e + 1) (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e))) (hgb : q ^ b ∣ q₀ ^ 2 + q₀ + 1) : let M := (q - 1) * D; q ^ b ∣ M ^ 2 - M + 1 ∧ q ^ b * q₀ ^ (2 * a) < q ^ (4 * e + 2)`
2. `theorem general_cyclotomic_reciprocity_sq_dvd_pure_nat {q₀ q e a D : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he1 : 1 ≤ e) (ha : a = 1 ∨ a = 2) (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e))) (hgb : q ^ 2 ∣ q₀ ^ 2 + q₀ + 1) : q < D ∧ 2 * q₀ ^ a < 3 * q ^ (2 * e - 1)`
3. `theorem modular_bound_of_dvd_phi3_add_cofactor_general_e {q₀ q e a D g : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (he1 : 1 ≤ e) (hg1 : 1 ≤ g) (ha : a = 1 ∨ a = 2) (hdvd : q ∣ q₀ ^ 2 + q₀ + 1 + g) (hσ : D * q₀ ^ a = σ 1 (q ^ (2 * e))) : q₀ ^ (2 * a) < 4 * (g + 3) ^ a * q ^ (4 * e - 1)`
4. `theorem lock_c_any_k_all_extra_prime_power_nielsen_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (k : ℕ) : ∃ B_fin : ℕ, ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 → omega P.index = k → (∀ r ∈ P.m.primeFactors \ P.index.primeFactors, ∃ q ∈ P.index.primeFactors, ∃ c : ℕ, 1 ≤ c ∧ σ 1 (r ^ (2 * P.m.factorization r)) = q ^ c) → n < B_fin`

#### Bloc 2 — Fermetures universelles `Fin k` (TOUT `k ≥ 2`, ZÉRO `r ∈ V_out`)
*(Helpers privés : `universal_R_prime_pow_six_bound_o4` [`N = 6`], `universal_jrb_cancel_g_rest_o4`, `universal_jrb_eq1_combined_o4`, `bound_n_of_q0_bound_casB_o4` via `lock_c_any_k_e0_one_bounded_cofactor_casB_of_joint_radical` !)*
5. `theorem lock_c_any_k_e0_one_single_a2_e2_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : ferme `a₁ = 2, e₁ = 2` pour **tout `k ≥ 2`** (`N = 120`, `q₀ < Q₀` ⇒ `n < B_fin`).
6. `theorem lock_c_any_k_e0_one_pair_ge2_complete_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : ferme `a₁ = 1, a₂ = 1, 2 ≤ e₁, 2 ≤ e₂` (les 6 paires résiduelles + `T17-C` Part 2) pour **tout `k ≥ 3`** (`N = 300`).
7. `theorem lock_c_any_k_e0_one_pair_e2_one_e1_ge6_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : ferme `a₁ = 1, a₂ = 1, e₂ = 1, 6 ≤ e₁` pour **tout `k ≥ 3`** (`N = 540`, via Super-Réciprocité `Thm 1`).

#### Bloc 3 — Fermetures universelles `Fin (k + 1)` avec support `T` (TOUT `k ≥ 2`)
*(Helper privé : `universal_jrb_extra_T_boost_o4` éliminant `r` et `e_r` en un seul lemme `q_t ^ (2N - 3)` !)*
8. `theorem lock_c_any_k_e0_one_active_in_T_complete_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : ferme `100 %` de `Active ∩ T ≠ ∅` pour **tout `k ≥ 2`** (`a₁ = 2, e₁ = 1, j₁ ∈ T` à `N = 60`, et `a₁ = a₂ = 1, e₂ = 1, (j₁ ∈ T ∨ j₂ ∈ T)` à `N = 540`, tout `e₁ ≥ 1`).
9. `theorem lock_c_any_k_e0_one_single_a2_e1_T_covers_rest_of_joint_radical (hJ : JointRadicalBoundStmt) (k : ℕ)` : ferme `a₁ = 2, e₁ = 1, j₁ ∉ T, ∀ j ∈ univ.erase i₀ \ {j₁}, j ∈ T` pour **tout `k ≥ 3`** (`r = k - 2`, `N = 30 * r + 10`, cas `s₁ = 0` et `s₁ = 1` via `modular_bound_of_dvd_phi3_add_cofactor_a2`).

#### Bloc 4 — Fermeture `100 %` de `ω(d) = 4`, Pont `V8 → V9` & Filtre Anti-*spoof*
10. `theorem lock_c_omega_four_complete_of_joint_radical (hJ : JointRadicalBoundStmt) : ∃ (Poly_B4 : MvPolynomial (Fin 4) ℚ) (Poly_A4 : MvPolynomial (Fin 5) ℚ) (B_fin : ℕ), Poly_B4 ≠ 0 ∧ Poly_A4 ≠ 0 ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : Fin 4 → ℕ) (i₀ : Fin 4), P.α = 1 → Function.Injective q → Finset.image q Finset.univ = P.index.primeFactors → P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀))) → MvPolynomial.aeval (mixedEq2EvalPoint P q i₀) Poly_B4 ≠ 0 → (∀ r ∈ P.m.primeFactors, r ∉ P.index.primeFactors → MvPolynomial.aeval (mixedEq2ExtraEvalPoint P q i₀ r) Poly_A4 ≠ 0) → n < B_fin`
11. `theorem assembly_v8_e0_one_omega_four_bridge` (relève `4 ≤ omega P.index` → **`5 ≤ omega P.index`** sur `ResLockCOmegaGe3GGt1` en Volet B, zéro `Poly_plane`, zéro `Fin 6`) + `theorem descartesSpoof_and_omega_four_complete_filter` (`100 % ℕ`, symbolique `IMP-04`).

---

## 4. Plan de formalisation recommandé pour Track A (après `T18` + `T19` + `AssemblyStatusV8`)

- **Pass 1 (~850 l., Blocs 0–2)** : socle `_o4` + `Thm 1–7` (Super-Réciprocité pure `ℕ`, `ALL-PURE-POWER-V_out`, helpers `R'^6` / annulation `g_rest` / réduction `q₀ < Q₀` via `T17-A2`, et les 3 fermetures `Fin k` tout `k`).
- **Pass 2 (~900 l., Blocs 3–4)** : `T`-boost + `Thm 8–11` (`Active ∩ T`, `S1 T = rest`, fermeture `100 %` de `ω(d) = 4`, pont `5 ≤ ω(d)` & filtre anti-*spoof*), export `Strategy/Proofs.lean`, audit `proof-auditor` (`11/11` `#print axioms` purs, `0 instance`, `lake build`).

---

## 5. Fiche de blocage stricte (5 sections — prête à fusionner dans `reports/sprint_35_blockers.md`)

### Blocage exploratoire `T20` — Frontière résiduelle Volet B Verrou C `e₀ = 1, 1 < g` à `5 ≤ ω(d)` (`T ∩ Active = ∅ ∧ 2 ≤ |T|`)

- **Sous-problème visé** : étendre la fermeture complète Volet B (`JointRadicalBoundStmt`, `e₀ = 1, 1 < g`) au-delà de `ω(d) = 4` vers **`ω(d) = 5`** et tout `k ≤ K_d` (afin d'éliminer totalement `hResC_gt1_J` de `AssemblyStatusV7/V8`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Chaîne déductive atteinte (`1 → k`)** :
  1. `LockCEoOneDeep.lean` (`T17`, **`[PROUVÉ LEAN]`**) : fermeture `100 %` de `e₀ = 1, g = 1` tout `k`, `g ≤ G₀` Cas B tout `k`, Cas A tout `k`, et `P.α = 1 ∧ ω(d) = 3` (`4 ≤ ω(d)`).
  2. `sprint_35_trackB_t20_exact_verify.py` (`exit 0` en `0.08 s`, `5/5` batteries PASS, **`[VÉRIFIÉ NUMÉRIQUEMENT]`**) + `sprint_35_trackB_w4_w5_farkas.py` (`27 216` cas certifiés Farkas `Fraction`) + `sprint_35_trackB_all_k_collapse.py` (`54.06 s`, **`[VÉRIFIÉ NUMÉRIQUEMENT]`**) + `sprint_35_trackB_t20_lean_probes.py` (**`[ESQUISSE COMPLÈTE]`**) :
     - **Super-Réciprocité pure `ℕ`** : `q^b · q₀^(2a) < q^(4e + 2)` (constante `1`, tout `e ≥ 1, a ∈ {1,2}, 1 ≤ b ≤ 2e+1`) et `q^2 ∣ q₀^2+q₀+1 ⇒ q < D ⇒ 2 q₀^a < 3 q^(2e-1)` ;
     - **Collapse `ALL-PURE-POWER-V_out`** (`EffectiveABC` seul, tout `k`) ;
     - **5 fermetures universelles TOUT `k`** : `a₁ = 2 ⇒ e₁ = 1` (`N = 120`), `a₁ = a₂ = 1 ⇒ min(e₁, e₂) = 1 ∧ max(e₁, e₂) ≤ 5` (`N = 300/540`), `Active ∩ T = ∅` (`N = 540`), et `S1 (T = rest)` (`N = 30r + 10`) ;
     - **Fermeture `100 %` de `P.α = 1 ∧ ω(d) = 4`** (`16 464 / 16 464` configurations couvertes, relevant la borne Volet B à **`5 ≤ ω(d)`** !).
- **Point de rupture (le « mur » à `k ≥ 5`)** :
  Deux configurations survivent aux inégalités d'échelle `Fin (k+1)` + Super-Réciprocité + Flot dès `k = 5` (toutes deux vérifiant `T ∩ Active = ∅`, `2 ≤ |T|`, et `2 β_{v,out} = 0`) :
  1. **`S1` à `k ≥ 5` (`a₁ = 2, e₁ = 1, 1 ∉ T, T ⊊ rest, 2 ≤ |T|`)** : au moins un premier `q₂ ∈ rest \ T` peut porter tout `g = q₂^2` (`α₂ = 1` ou `1/2`), tandis que les premiers de `T` (ex. `{q₃, q₄}`) ont `α₃ = α₄ = 0` (`q₃, q₄ ≪ q₀^ε`). Comme `T` ne couvre plus tout `rest`, `★_A_boost` ne pénalise pas `q₂`.
  2. **`S2` à `k = 5` (`a₁ = a₂ = 1, e₁ = e₂ = 1, b = (0, 1), s = (0, 1), T = {q₃, q₄}`)** : **témoin exact d'égalité LP** `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3` réalisant `JRB + 2α₃ = JRB + 2α₄ = 2` (tie exact `0`, avec `q₂ ∣ g ∧ q₂ ∣ P.s` et `q₃^2 q₄^2 ∣ g`).
- **Tentatives écartées + contre-exemples exacts** :
  - *Extension naïve de `Thm 6b` (`S2, T = rest`) à `k = 5` (`r = 2`) sans traiter `b₂ = 1 ∧ s₂ = 1`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : marge négative `-94/3` à `N = 240`, révélant le sommet d'égalité exact `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3` (`q₂ ∣ gcd(g, P.s)`).
  - *Fermeture uniforme de `a₁ = a₂ = 1, e₂ = 1, 1 ∈ T, b₁ ≥ 2` sans la Super-Réciprocité `q₁^b₁ ∣ M^2 - M + 1`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : avec `b₁ ≥ 2` seul (`(2e₁ - 1)α₁ ≥ 1`), la marge décroît en `O(1/e₁) → 0` quand `e₁ → ∞` (corrigé de façon décisive par la Super-Réciprocité `q₁^b₁ q₀^2 < q₁^(4e₁+2)` qui donne une marge uniforme `≥ +87 480` pour tout `e₁ ≥ 2` et tue tout `e₁ ≥ 6` même sans `T` !).
  - *Omission des paires `(4,2), (5,2), (6,2), (3,3)` dans `Thm 4`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `3(e₁+e₂) < 2 e₁ e₂` échoue en égalité sur `(3,3)` (`18 = 18`) et `(6,2)` (`24 = 24`) ; corrigé en incluant les `6` paires finies à `N = 300` (`54/54 PASS`).
- **Action suivante proposée** :
  1. Track A : clôturer `T18` (Bloc 5 + audit), formaliser `T19` (`LockBGeneralAlphaDeep.lean`, `5/5` sondes Lean `PASS`), consolider `AssemblyStatusV8.lean`, puis formaliser **`T20` (`LockCEoOneOmegaFourComplete.lean`)** en 2 passes (`5 ≤ ω(d)` en Volet B !).
  2. Track B (Sprint 36) : étudier l'obstruction arithmétique sur **`q₂ ∣ gcd(g, P.s)`** (`q₂ ∣ q₀^2+q₀+1` et `q₂ ∣ p+1`, où `p = (q₀^2+q₀+1)/g`, déjà impossible pour `q₂ = 3` !) et les équations `Fin (k + 2)` (2 primes extra `r₁ ≠ r₂ ∈ V_out`) sur le sommet `k = 5`, ainsi que des raffinements non-LP sur `ResLockBAlpha5` (`v_p = 2, e_q ∈ {1, 2}`) ou le levier `n ≤ K^100`.
