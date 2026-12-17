module

public import Assumptions.OddPerfect
import Assumptions.Proofs.Euler
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Preuve du théorème de Nielsen (2003) : `n < 2 ^ (4 ^ ω(n))`

Démontre `Assumptions.NielsenUpperBoundStmt` sans `sorry` ni `axiom` custom, entièrement sur `ℕ`
(sans `ℝ`, sans `ℚ`, sans logarithme), et décharge automatiquement `Assumptions.AssumeNielsenUpperBound`.

Plan de la preuve en 4 couches :
- **Couche 1** : utilitaires sur les listes et inégalités élémentaires (Bernoulli discret, préfixe minimal) ;
- **Couche 2** : lemmes arithmétiques fins pour les sous-cas du lemme fondamental de Nielsen ;
- **Couche 3** : lemme fondamental de Nielsen sur les produits de listes croissantes ;
- **Couche 4** : arithmétique de `σ`, récurrence externe sur les partitions `(U, W, Z)` de `n.primeFactors`
  et synthèse finale `n < 2 ^ (4 ^ ω(n))`.

Cf. `litterature/2003_Nielsen_Borne-superieure-omega.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-! ### Couche 1 — Utilitaires listes & arithmétique élémentaire -/

private theorem pow_sub_mono {u v k : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (_hk : 1 ≤ k) :
    v ^ k + u ^ (2 * k) ≤ u ^ k + v ^ (2 * k) := by
  have hu2 : u ^ (2 * k) = (u ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  have hv2 : v ^ (2 * k) = (v ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hu2, hv2]
  have ha : 1 ≤ u ^ k := Nat.one_le_pow k u (by omega)
  have hab : u ^ k ≤ v ^ k := Nat.pow_le_pow_left huv k
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  rw [hd]
  nlinarith

private theorem bernoulli_strict_nat {t s : ℕ} (ht : 2 ≤ t) (hs : 2 ≤ s) :
    t ^ s < (t - 1) ^ s + s * t ^ (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero =>
    simp only [add_zero]
    rw [show 2 - 1 = 1 by rfl, pow_one]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hsub : 2 + u - 1 = 1 + u := by omega
    rw [hsub]
    nlinarith
  | succ k ih =>
    have hprev : t ^ (2 + k) < (t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k - 1) := ih (by omega)
    have ht_pos : 0 < t := by omega
    have hmul : t * t ^ (2 + k) < t * ((t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k - 1)) :=
      Nat.mul_lt_mul_of_pos_left hprev ht_pos
    have hpow_l : t ^ (2 + (k + 1)) = t * t ^ (2 + k) := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    have hsub1 : (t - 1) + 1 = t := by omega
    have hpow_r1 : t * (t - 1) ^ (2 + k) = (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) := by
      calc
        t * (t - 1) ^ (2 + k) = ((t - 1) + 1) * (t - 1) ^ (2 + k) := by rw [hsub1]
        _ = (t - 1) * (t - 1) ^ (2 + k) + (t - 1) ^ (2 + k) := by ring
        _ = (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) := by
            rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    have hpow_r2 : t * ((2 + k) * t ^ (2 + k - 1)) = (2 + k) * t ^ (2 + k) := by
      have h1 : t * t ^ (2 + k - 1) = t ^ (2 + k) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc
        t * ((2 + k) * t ^ (2 + k - 1)) = (2 + k) * (t * t ^ (2 + k - 1)) := by ring
        _ = (2 + k) * t ^ (2 + k) := by rw [h1]
    have hle : (t - 1) ^ (2 + k) ≤ t ^ (2 + k) := Nat.pow_le_pow_left (Nat.sub_le t 1) (2 + k)
    have hsub_exp : 2 + (k + 1) - 1 = 2 + k := by omega
    rw [hpow_l, hsub_exp]
    rw [mul_add, hpow_r1, hpow_r2] at hmul
    calc
      t * t ^ (2 + k) < (t - 1) ^ (2 + (k + 1)) + (t - 1) ^ (2 + k) + (2 + k) * t ^ (2 + k) := hmul
      _ ≤ (t - 1) ^ (2 + (k + 1)) + t ^ (2 + k) + (2 + k) * t ^ (2 + k) := by omega
      _ = (t - 1) ^ (2 + (k + 1)) + (2 + (k + 1)) * t ^ (2 + k) := by ring

private theorem prod_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) : 0 < l.prod := by
  induction l with
  | nil => simp only [List.prod_nil]; omega
  | cons a t ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := hl a (List.mem_cons_self ..); omega)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private theorem predProd_pos_of_ge_two {l : List ℕ} (hl : ∀ x ∈ l, 2 ≤ x) :
    0 < (l.map (· - 1)).prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; omega
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by have := hl a (List.mem_cons_self ..); omega)
      (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))

private theorem predProd_le_prod (l : List ℕ) : (l.map (· - 1)).prod ≤ l.prod := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, le_refl]
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    exact Nat.mul_le_mul (Nat.sub_le a 1) ih

private theorem ratio_antitone_prefix {l : List ℕ} {A B r k : ℕ}
    (hl : ∀ x ∈ l, 2 ≤ x) (hrk : r ≤ k)
    (h : A * (l.take k).prod < B * ((l.take k).map (· - 1)).prod) :
    A * (l.take r).prod < B * ((l.take r).map (· - 1)).prod := by
  let rest := (l.take k).drop r
  have hsplit : l.take r ++ rest = l.take k := by
    have h1 : (l.take k).take r = l.take r := by rw [List.take_take, Nat.min_eq_left hrk]
    rw [← h1]
    exact List.take_append_drop r (l.take k)
  have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦
    hl x (List.mem_of_mem_take (List.mem_of_mem_drop hx))
  have hrest_pos : 0 < rest.prod := prod_pos_of_ge_two hrest_ge2
  have hrest_le : (rest.map (· - 1)).prod ≤ rest.prod := predProd_le_prod rest
  have hprod_eq : (l.take k).prod = (l.take r).prod * rest.prod := by
    rw [← hsplit, List.prod_append]
  have hpred_eq : ((l.take k).map (· - 1)).prod =
      ((l.take r).map (· - 1)).prod * (rest.map (· - 1)).prod := by
    rw [← hsplit, List.map_append, List.prod_append]
  rw [hprod_eq, hpred_eq] at h
  have hmul : (A * (l.take r).prod) * rest.prod < (B * ((l.take r).map (· - 1)).prod) * rest.prod := by
    calc
      (A * (l.take r).prod) * rest.prod
        = A * ((l.take r).prod * rest.prod) := by ring
      _ < B * (((l.take r).map (· - 1)).prod * (rest.map (· - 1)).prod) := h
      _ = (B * ((l.take r).map (· - 1)).prod) * (rest.map (· - 1)).prod := by ring
      _ ≤ (B * ((l.take r).map (· - 1)).prod) * rest.prod := Nat.mul_le_mul_left _ hrest_le
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem exists_minimal_prefix {l : List ℕ} {A B : ℕ}
    (hAB : A < B) (h : B * (l.map (· - 1)).prod ≤ A * l.prod) :
    ∃ r, 1 ≤ r ∧ r ≤ l.length ∧
      B * ((l.take r).map (· - 1)).prod ≤ A * (l.take r).prod ∧
      A * (l.take (r - 1)).prod < B * ((l.take (r - 1)).map (· - 1)).prod := by
  classical
  have hex : ∃ k, B * ((l.take k).map (· - 1)).prod ≤ A * (l.take k).prod :=
    ⟨l.length, by simpa only [List.take_length] using h⟩
  let r := Nat.find hex
  have hr_spec : B * ((l.take r).map (· - 1)).prod ≤ A * (l.take r).prod := Nat.find_spec hex
  have hr_le : r ≤ l.length := Nat.find_min' hex (by simpa only [List.take_length] using h)
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, List.take_zero, List.map_nil, List.prod_nil, mul_one, mul_one] at hr_spec
    omega
  have hr_prev : A * (l.take (r - 1)).prod < B * ((l.take (r - 1)).map (· - 1)).prod := by
    have hnot : ¬ (B * ((l.take (r - 1)).map (· - 1)).prod ≤ A * (l.take (r - 1)).prod) :=
      Nat.find_min hex (by omega)
    exact Nat.lt_of_not_ge hnot
  exact ⟨r, hr_pos, hr_le, hr_spec, hr_prev⟩

private theorem pow_pred_mul_prod_le {l : List ℕ} {x : ℕ} (hx : 2 ≤ x) (hle : ∀ y ∈ l, x ≤ y) :
    (x - 1) ^ l.length * l.prod ≤ x ^ l.length * (l.map (· - 1)).prod := by
  induction l with
  | nil => simp only [List.length_nil, pow_zero, List.prod_nil, List.map_nil, mul_one, le_refl]
  | cons y ys ih =>
    have hxy : x ≤ y := hle y (List.mem_cons_self ..)
    have hstep : (x - 1) * y ≤ x * (y - 1) := by
      have hx1 : (x - 1) + 1 = x := by omega
      have hy1 : (y - 1) + 1 = y := by omega
      have h1 : (x - 1) * y + y = x * y := by
        calc (x - 1) * y + y = ((x - 1) + 1) * y := by ring
        _ = x * y := by rw [hx1]
      have h2 : x * (y - 1) + x = x * y := by
        calc x * (y - 1) + x = x * ((y - 1) + 1) := by ring
        _ = x * y := by rw [hy1]
      omega
    have hih := ih fun z hz ↦ hle z (List.mem_cons_of_mem y hz)
    rw [List.length_cons, List.prod_cons, List.map_cons, List.prod_cons, pow_succ', pow_succ']
    calc
      (x - 1) * (x - 1) ^ ys.length * (y * ys.prod)
        = ((x - 1) * y) * ((x - 1) ^ ys.length * ys.prod) := by ring
      _ ≤ (x * (y - 1)) * (x ^ ys.length * (ys.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = x * x ^ ys.length * ((y - 1) * (ys.map (· - 1)).prod) := by ring

private theorem head_lt_mul_of_sorted_le {l : List ℕ} {x C s : ℕ}
    (hlen : l.length = s) (hs : 2 ≤ s) (hx : 2 ≤ x) (hle : ∀ y ∈ l, x ≤ y)
    (h : (C + 1) * (l.map (· - 1)).prod ≤ C * l.prod) : x < s * (C + 1) := by
  have hprod_pos : 0 < l.prod := prod_pos_of_ge_two fun y hy ↦ le_trans hx (hle y hy)
  have hpow_le : (x - 1) ^ s * l.prod ≤ x ^ s * (l.map (· - 1)).prod := by
    rw [← hlen]
    exact pow_pred_mul_prod_le hx hle
  have hmul : ((C + 1) * (x - 1) ^ s) * l.prod ≤ (C * x ^ s) * l.prod := by
    calc
      ((C + 1) * (x - 1) ^ s) * l.prod
        = (C + 1) * ((x - 1) ^ s * l.prod) := by ring
      _ ≤ (C + 1) * (x ^ s * (l.map (· - 1)).prod) := Nat.mul_le_mul_left (C + 1) hpow_le
      _ = x ^ s * ((C + 1) * (l.map (· - 1)).prod) := by ring
      _ ≤ x ^ s * (C * l.prod) := Nat.mul_le_mul_left (x ^ s) h
      _ = (C * x ^ s) * l.prod := by ring
  have hcore : (C + 1) * (x - 1) ^ s ≤ C * x ^ s := Nat.le_of_mul_le_mul_right hmul hprod_pos
  by_contra hnot
  have hge : s * (C + 1) ≤ x := Nat.le_of_not_lt hnot
  have hbern : x ^ s < (x - 1) ^ s + s * x ^ (s - 1) := bernoulli_strict_nat hx hs
  have hterm : (C + 1) * (s * x ^ (s - 1)) ≤ x ^ s := by
    calc
      (C + 1) * (s * x ^ (s - 1)) = (s * (C + 1)) * x ^ (s - 1) := by ring
      _ ≤ x * x ^ (s - 1) := Nat.mul_le_mul_right _ hge
      _ = x ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hlt : (C + 1) * x ^ s < (C + 1) * ((x - 1) ^ s + s * x ^ (s - 1)) :=
    Nat.mul_lt_mul_of_pos_left hbern (Nat.succ_pos C)
  rw [mul_add] at hlt
  have hsum_le : (C + 1) * (x - 1) ^ s + (C + 1) * (s * x ^ (s - 1)) ≤ (C + 1) * x ^ s := by
    calc
      (C + 1) * (x - 1) ^ s + (C + 1) * (s * x ^ (s - 1))
        ≤ C * x ^ s + x ^ s := Nat.add_le_add hcore hterm
      _ = (C + 1) * x ^ s := by ring
  omega

/-! ### Couche 2 — Inégalités arithmétiques pour le Lemme 1 -/

private theorem ceil_div_spec {n d : ℕ} (hd : 1 ≤ d) :
    let C := (n + d - 1) / d
    n ≤ d * C ∧ d * C ≤ n + d - 1 ∧ ∀ K, n ≤ d * K → C ≤ K := by
  dsimp only
  set C := (n + d - 1) / d
  have hdm : d * C + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have hmod : (n + d - 1) % d < d := Nat.mod_lt (n + d - 1) (by omega)
  refine ⟨by omega, by omega, fun K hK ↦ ?_⟩
  by_contra hnot
  have hge : K + 1 ≤ C := by omega
  have h1 : d * (K + 1) ≤ d * C := Nat.mul_le_mul_left d hge
  rw [mul_add, mul_one] at h1
  omega

private theorem nielsen_case_m2 {A x y : ℕ} (hA : 1 ≤ A) (hx : A + 2 ≤ x) (hxy : x ≤ y)
    (h : (A + 1) * (x - 1) * (y - 1) ≤ A * x * y) :
    A * x * y + (A + 1) ^ 2 ≤ (A + 1) ^ 4 := by
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  zify [hx1, hy1] at h hA hx hxy ⊢
  set Az : ℤ := (A : ℤ)
  set xz : ℤ := (x : ℤ)
  set yz : ℤ := (y : ℤ)
  set X : ℤ := Az + 1
  set d : ℤ := xz - X
  have hAz : 1 ≤ Az := hA
  have hX : 2 ≤ X := by omega
  have hd : 1 ≤ d := by dsimp only [X, d]; omega
  have hxyz : xz ≤ yz := hxy
  have hdy : d * yz ≤ X * (xz - 1) := by
    have hid : (Az + 1) * (xz - 1) * (yz - 1) = Az * xz * yz + d * yz - X * (xz - 1) := by
      dsimp only [X, d]
      ring
    linarith
  have hdx : d * xz ≤ X * (xz - 1) := by
    have : d * xz ≤ d * yz := mul_le_mul_of_nonneg_left hxyz (by omega)
    linarith
  have hx_ub : xz ≤ 2 * X - 1 := by
    by_contra hnot
    have hge : 2 * X ≤ xz := by omega
    have hsq : 2 * X * xz ≤ xz * xz := mul_le_mul_of_nonneg_right hge (by omega)
    have hlin : xz * xz + X ≤ 2 * X * xz := by
      have : d * xz = xz * xz - X * xz := by dsimp only [d]; ring
      linarith
    linarith
  have hx_sq : xz ≤ X ^ 2 := by nlinarith
  have h_prod_ub : d * (Az * xz * yz) ≤ Az * X * xz * (xz - 1) := by
    calc
      d * (Az * xz * yz) = (Az * xz) * (d * yz) := by ring
      _ ≤ (Az * xz) * (X * (xz - 1)) :=
          mul_le_mul_of_nonneg_left hdy (mul_nonneg (by omega) (by omega))
      _ = Az * X * xz * (xz - 1) := by ring
  have hid2 : d * (X ^ 4 - X ^ 2) - Az * X * xz * (xz - 1) =
      Az * X * (xz - (X + 1)) * (X ^ 2 - xz) := by
    dsimp only [X, d]
    ring
  have hnonneg : 0 ≤ Az * X * (xz - (X + 1)) * (X ^ 2 - xz) := by
    have h1 : 0 ≤ Az * X := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ xz - (X + 1) := by dsimp only [X]; omega
    have h3 : 0 ≤ X ^ 2 - xz := by omega
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hfinal_mul : d * (Az * xz * yz + X ^ 2) ≤ d * X ^ 4 := by linarith
  nlinarith

private theorem nielsen_subcase_s1 {A d C y : ℕ} (hA : 1 ≤ A) (hd : 2 ≤ d)
    (hC : d * C ≤ A * (A + 1 + d) + d - 1) (hy1 : A + 1 + d ≤ y) (hy2 : y ≤ C + 1) :
    A * (A + 1 + d) * y + (A + 1) ^ 2 ≤ (A + 1) ^ 4 := by
  have hsub_ok : 1 ≤ A * (A + 1 + d) + d := by omega
  zify [hsub_ok] at hC hA hd hy1 hy2 ⊢
  set Az : ℤ := (A : ℤ)
  set dz : ℤ := (d : ℤ)
  set Cz : ℤ := (C : ℤ)
  set yz : ℤ := (y : ℤ)
  set X : ℤ := Az + 1
  have hAz : 1 ≤ Az := hA
  have hdz : 2 ≤ dz := hd
  have hy1z : X + dz ≤ yz := by dsimp only [X]; linarith
  have hy2z : yz ≤ Cz + 1 := hy2
  have hdy_ub : dz * yz ≤ (X - 1) * (X + dz) + 2 * dz - 1 := by
    have h1 : dz * yz ≤ dz * (Cz + 1) := mul_le_mul_of_nonneg_left hy2z (by omega)
    have h2 : (X - 1) * (X + dz) = Az * (Az + 1 + dz) := by dsimp only [X]; ring
    linarith
  have hdXd_ub : dz * (X + dz) ≤ (X - 1) * (X + dz) + 2 * dz - 1 := by
    have h1 : dz * (X + dz) ≤ dz * yz := mul_le_mul_of_nonneg_left hy1z (by omega)
    linarith
  have hdX_lt : dz + 1 ≤ X := by
    by_contra hnot
    have hXd : X ≤ dz := by omega
    have h1 : X * (X - 1) ≤ dz * (dz - 1) :=
      mul_le_mul hXd (by omega) (by omega) (by omega)
    have h2 : dz * (dz - 1) + 1 ≤ X * (X - 1) := by nlinarith
    omega
  have hX3 : 3 ≤ X := by omega
  have h_prod_ub : dz * ((X - 1) * (X + dz) * yz) ≤
      (X - 1) * (X + dz) * ((X - 1) * (X + dz) + 2 * dz - 1) := by
    calc
      dz * ((X - 1) * (X + dz) * yz) = ((X - 1) * (X + dz)) * (dz * yz) := by ring
      _ ≤ ((X - 1) * (X + dz)) * ((X - 1) * (X + dz) + 2 * dz - 1) :=
          mul_le_mul_of_nonneg_left hdy_ub (mul_nonneg (by omega) (by omega))
  have hid : dz * (X ^ 4 - X ^ 2) - (X - 1) * (X + dz) * ((X - 1) * (X + dz) + 2 * dz - 1) =
      (X - 1) * (dz - 1) * ((X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1) := by
    ring
  have hinner : 0 ≤ (X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1 := by
    have t1 : 0 ≤ (X - 1 - dz) * (X + 1) := mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ (X - 3) * X ^ 2 := mul_nonneg (by omega) (sq_nonneg X)
    have t3 : 0 ≤ X * (X - 1) := mul_nonneg (by omega) (by omega)
    linarith
  have hnonneg :
      0 ≤ (X - 1) * (dz - 1) * ((X - 1 - dz) * (X + 1) + (X - 3) * X ^ 2 + X * (X - 1) + 1) :=
    mul_nonneg (mul_nonneg (by omega) (by omega)) hinner
  have hfinal_mul : dz * ((X - 1) * (X + dz) * yz + X ^ 2) ≤ dz * X ^ 4 := by linarith
  have hgoal_X : (X - 1) * (X + dz) * yz + X ^ 2 ≤ X ^ 4 := by nlinarith
  have heq_lhs : Az * (Az + 1 + dz) * yz + (Az + 1) ^ 2 = (X - 1) * (X + dz) * yz + X ^ 2 := by
    dsimp only [X]
    ring
  have heq_rhs : (Az + 1) ^ 4 = X ^ 4 := rfl
  linarith

private theorem small_d_exp_ratio {M : ℕ} (hM : 4 ≤ M) :
    32 * 3 ^ (M - 1) ≤ 15 * 4 ^ (M - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : 32 * 3 ^ (4 + k - 1) ≤ 15 * 4 ^ (4 + k - 1) := ih (by omega)
    have h1 : 4 + (k + 1) - 1 = (4 + k - 1) + 1 := by omega
    rw [h1, pow_succ, pow_succ]
    calc
      32 * (3 ^ (4 + k - 1) * 3) = 3 * (32 * 3 ^ (4 + k - 1)) := by ring
      _ ≤ 3 * (15 * 4 ^ (4 + k - 1)) := Nat.mul_le_mul_left 3 hprev
      _ ≤ 4 * (15 * 4 ^ (4 + k - 1)) := Nat.mul_le_mul_right _ (by omega)
      _ = 15 * (4 ^ (4 + k - 1) * 4) := by ring

private theorem nielsen_subcase_sge2_small_d {X d C s : ℕ} (hX : 2 ≤ X) (hd : 2 ≤ d)
    (hdX : d ≤ X) (hs : 2 ≤ s) (hC : C = ((X - 1) * (X + d) + d - 1) / d) :
    d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) := by
  have hspec := ceil_div_spec (n := (X - 1) * (X + d)) (d := d) (by omega)
  dsimp only at hspec
  rw [← hC] at hspec
  obtain ⟨_, hC_ub, hC_min⟩ := hspec
  have hdC1 : d * (C + 1) ≤ 2 * X ^ 2 := by
    have h1 : d * (C + 1) ≤ (X - 1) * (X + d) + 2 * d - 1 := by
      have : d * (C + 1) = d * C + d := by ring
      omega
    have h2 : (X - 1) * (X + d) + 2 * d - 1 ≤ 2 * X ^ 2 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hX
      have hsub : 2 + u - 1 = 1 + u := by omega
      rw [hsub]
      have h3 : (1 + u) * (2 + u + d) + 2 * d ≤ 2 * (2 + u) ^ 2 + 1 := by nlinarith
      omega
    exact le_trans h1 h2
  have h4C1 : 4 * (C + 1) ≤ 3 * X ^ 2 := by
    have hev : Even (X * (X + 1)) := Nat.even_mul_succ_self X
    rcases hev with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by nlinarith
    let K := m - 1
    have h2K : 2 * K + 2 = X * (X + 1) := by omega
    have hCK : C ≤ K := by
      refine hC_min K ?_
      have h2le : 2 * ((X - 1) * (X + d)) ≤ 2 * (d * K) := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hX
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hd
        have hsub : 2 + u - 1 = 1 + u := by omega
        rw [hsub]
        have h2K' : 2 * K = (2 + u) * (2 + u + 1) - 2 := by omega
        have hmul2 : 2 * ((2 + v) * K) = (2 + v) * (2 * K) := by ring
        rw [hmul2]
        have h2K_eq : 2 * K + 2 = (2 + u) * (2 + u + 1) := h2K
        have hid : (2 + v) * ((2 + u) * (2 + u + 1)) =
            2 * ((1 + u) * (2 + u + (2 + v))) + (2 + v) * 2 + v * (2 + u) * (1 + u) := by ring
        have hadd : 2 * ((1 + u) * (2 + u + (2 + v))) + (2 + v) * 2 ≤
            (2 + v) * (2 * K + 2) := by
          rw [h2K_eq, hid]
          exact Nat.le_add_right _ _
        have hdist : (2 + v) * (2 * K + 2) = (2 + v) * (2 * K) + (2 + v) * 2 := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h2le (by decide : 0 < 2)
    have h2C1 : 2 * (C + 1) ≤ X * (X + 1) := by omega
    nlinarith
  set M := 2 ^ s
  have hM4 : 4 ≤ M := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  have h2M : 2 ^ (s + 1) = 2 * M := by dsimp only [M]; rw [pow_succ']
  rw [h2M]
  have hM_split : M = (M - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hterm1 : 4 ^ (M - 1) * (d * (C + 1) ^ M) ≤ 2 * 3 ^ (M - 1) * X ^ (2 * M) := by
    have hCpow : (C + 1) ^ M = (C + 1) * (C + 1) ^ (M - 1) := by
      conv_lhs => rw [hM_split, pow_succ']
    have hXpow : X ^ (2 * M) = X ^ 2 * (X ^ 2) ^ (M - 1) := by
      calc
        X ^ (2 * M) = (X ^ 2) ^ M := by rw [pow_mul]
        _ = X ^ 2 * (X ^ 2) ^ (M - 1) := by conv_lhs => rw [hM_split, pow_succ']
    rw [hCpow, hXpow]
    calc
      4 ^ (M - 1) * (d * ((C + 1) * (C + 1) ^ (M - 1)))
        = (d * (C + 1)) * (4 * (C + 1)) ^ (M - 1) := by rw [mul_pow]; ring
      _ ≤ (2 * X ^ 2) * (3 * X ^ 2) ^ (M - 1) :=
          Nat.mul_le_mul hdC1 (Nat.pow_le_pow_left h4C1 (M - 1))
      _ = 2 * 3 ^ (M - 1) * (X ^ 2 * (X ^ 2) ^ (M - 1)) := by rw [mul_pow]; ring
  have hratio : 32 * 3 ^ (M - 1) ≤ 15 * 4 ^ (M - 1) := small_d_exp_ratio hM4
  have h16XM : 16 * X ^ M ≤ X ^ (2 * M) := by
    have h16 : 16 ≤ X ^ M := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ X ^ 4 := Nat.pow_le_pow_left hX 4
        _ ≤ X ^ M := Nat.pow_le_pow_right (by omega) hM4
    calc
      16 * X ^ M ≤ X ^ M * X ^ M := Nat.mul_le_mul_right (X ^ M) h16
      _ = X ^ (2 * M) := by rw [← pow_add, two_mul]
  have hpart1 : 16 * 4 ^ (M - 1) * (d * (C + 1) ^ M) ≤ 15 * 4 ^ (M - 1) * X ^ (2 * M) := by
    calc
      16 * 4 ^ (M - 1) * (d * (C + 1) ^ M)
        = 16 * (4 ^ (M - 1) * (d * (C + 1) ^ M)) := by ring
      _ ≤ 16 * (2 * 3 ^ (M - 1) * X ^ (2 * M)) := Nat.mul_le_mul_left 16 hterm1
      _ = (32 * 3 ^ (M - 1)) * X ^ (2 * M) := by ring
      _ ≤ (15 * 4 ^ (M - 1)) * X ^ (2 * M) := Nat.mul_le_mul_right _ hratio
  have hpart2 : 16 * 4 ^ (M - 1) * X ^ M ≤ 4 ^ (M - 1) * X ^ (2 * M) := by
    calc
      16 * 4 ^ (M - 1) * X ^ M = 4 ^ (M - 1) * (16 * X ^ M) := by ring
      _ ≤ 4 ^ (M - 1) * X ^ (2 * M) := Nat.mul_le_mul_left _ h16XM
  have htot : 16 * 4 ^ (M - 1) * (d * (C + 1) ^ M + X ^ M) ≤ 16 * 4 ^ (M - 1) * X ^ (2 * M) := by
    rw [mul_add]
    calc
      16 * 4 ^ (M - 1) * (d * (C + 1) ^ M) + 16 * 4 ^ (M - 1) * X ^ M
        ≤ 15 * 4 ^ (M - 1) * X ^ (2 * M) + 4 ^ (M - 1) * X ^ (2 * M) :=
          Nat.add_le_add hpart1 hpart2
      _ = 16 * 4 ^ (M - 1) * X ^ (2 * M) := by ring
  exact Nat.le_of_mul_le_mul_left htot (Nat.mul_pos (by decide) (pow_pos (by decide) (M - 1)))

private theorem large_d_X2_exp {s : ℕ} (hs : 4 ≤ s) :
    6 * s * 3 ^ (2 ^ s) ≤ 4 ^ (2 ^ s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : 6 * (4 + k) * 3 ^ (2 ^ (4 + k)) ≤ 4 ^ (2 ^ (4 + k)) := ih (by omega)
    have hsq : (6 * (4 + k) * 3 ^ (2 ^ (4 + k))) ^ 2 ≤ (4 ^ (2 ^ (4 + k))) ^ 2 :=
      Nat.pow_le_pow_left hprev 2
    have h3 : (3 ^ (2 ^ (4 + k))) ^ 2 = 3 ^ (2 ^ (4 + (k + 1))) := by
      rw [← pow_mul, show 2 ^ (4 + k) * 2 = 2 ^ (4 + (k + 1)) by
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ]]
    have h4 : (4 ^ (2 ^ (4 + k))) ^ 2 = 4 ^ (2 ^ (4 + (k + 1))) := by
      rw [← pow_mul, show 2 ^ (4 + k) * 2 = 2 ^ (4 + (k + 1)) by
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ]]
    have hcoef : 6 * (4 + (k + 1)) ≤ (6 * (4 + k)) ^ 2 := by nlinarith
    calc
      6 * (4 + (k + 1)) * 3 ^ (2 ^ (4 + (k + 1)))
        ≤ (6 * (4 + k)) ^ 2 * 3 ^ (2 ^ (4 + (k + 1))) := Nat.mul_le_mul_right _ hcoef
      _ = (6 * (4 + k) * 3 ^ (2 ^ (4 + k))) ^ 2 := by rw [← h3]; ring
      _ ≤ (4 ^ (2 ^ (4 + k))) ^ 2 := hsq
      _ = 4 ^ (2 ^ (4 + (k + 1))) := h4

private theorem large_d_Xge3_exp {s : ℕ} (hs : 4 ≤ s) :
    s * 2 ^ (2 ^ s + 2) ≤ 3 ^ (2 ^ s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hprev : (4 + k) * 2 ^ (2 ^ (4 + k) + 2) ≤ 3 ^ (2 ^ (4 + k) - 1) := ih (by omega)
    have hM_pos : 1 ≤ 2 ^ (4 + k) := Nat.one_le_pow _ 2 (by decide)
    have hsq : ((4 + k) * 2 ^ (2 ^ (4 + k) + 2)) ^ 2 ≤ (3 ^ (2 ^ (4 + k) - 1)) ^ 2 :=
      Nat.pow_le_pow_left hprev 2
    have h2exp : 2 ^ (4 + (k + 1)) = 2 * 2 ^ (4 + k) := by
      rw [show 4 + (k + 1) = (4 + k) + 1 by omega, pow_succ']
    have h3pow : 3 * (3 ^ (2 ^ (4 + k) - 1)) ^ 2 = 3 ^ (2 ^ (4 + (k + 1)) - 1) := by
      rw [← pow_mul, ← pow_succ', h2exp]
      congr 1
      omega
    have h2pow : (2 ^ (2 ^ (4 + k) + 2)) ^ 2 = 4 * 2 ^ (2 ^ (4 + (k + 1)) + 2) := by
      rw [← pow_mul, h2exp]
      have hsub : (2 ^ (4 + k) + 2) * 2 = 2 + (2 * 2 ^ (4 + k) + 2) := by omega
      rw [hsub, pow_add]
      norm_num
    have hcoef : 4 + (k + 1) ≤ 12 * (4 + k) ^ 2 := by nlinarith
    calc
      (4 + (k + 1)) * 2 ^ (2 ^ (4 + (k + 1)) + 2)
        ≤ (12 * (4 + k) ^ 2) * 2 ^ (2 ^ (4 + (k + 1)) + 2) := Nat.mul_le_mul_right _ hcoef
      _ = 3 * ((4 + k) ^ 2 * (4 * 2 ^ (2 ^ (4 + (k + 1)) + 2))) := by ring
      _ = 3 * ((4 + k) * 2 ^ (2 ^ (4 + k) + 2)) ^ 2 := by rw [mul_pow, h2pow]
      _ ≤ 3 * (3 ^ (2 ^ (4 + k) - 1)) ^ 2 := Nat.mul_le_mul_left 3 hsq
      _ = 3 ^ (2 ^ (4 + (k + 1)) - 1) := h3pow

private theorem nielsen_subcase_sge2_large_d {X d C s : ℕ} (hX : 2 ≤ X) (hdX : X + 1 ≤ d)
    (hs : 2 ≤ s) (hC : C = ((X - 1) * (X + d) + d - 1) / d) (hlt : X + d < s * (C + 1)) :
    d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) + d * (C + 1) ^ (2 ^ (s - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hspec := ceil_div_spec (n := (X - 1) * (X + d)) (d := d) hd1
  dsimp only at hspec
  rw [← hC] at hspec
  have hC_ub : C ≤ 2 * X - 2 := by
    refine hspec.2.2 (2 * X - 2) ?_
    have h2X : 2 * X - 2 = 2 * (X - 1) := by omega
    rw [h2X]
    have hle : X + d ≤ 2 * d := by omega
    calc
      (X - 1) * (X + d) ≤ (X - 1) * (2 * d) := Nat.mul_le_mul_left (X - 1) hle
      _ = d * (2 * (X - 1)) := by ring
  have hC1_ub : C + 1 ≤ 2 * X - 1 := by omega
  have hd_ub : d + X + 1 ≤ s * (2 * X - 1) := by
    have : s * (C + 1) ≤ s * (2 * X - 1) := Nat.mul_le_mul_left s hC1_ub
    omega
  by_cases hX2 : X = 2
  · subst hX2
    have hC1_3 : C + 1 ≤ 3 := by omega
    have hd_3s : d + 3 ≤ 3 * s := by omega
    have hmono := pow_sub_mono (u := C + 1) (v := 3) (k := 2 ^ (s - 1))
      (by omega) hC1_3 (Nat.one_le_pow _ 2 (by decide))
    have h2k : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [h2k] at hmono
    have hmono_d : d * 3 ^ (2 ^ (s - 1)) + d * (C + 1) ^ (2 ^ s) ≤
        d * (C + 1) ^ (2 ^ (s - 1)) + d * 3 ^ (2 ^ s) := by
      have := Nat.mul_le_mul_left d hmono
      rw [mul_add, mul_add] at this
      exact this
    suffices h3 : d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 2 ^ (2 ^ (s + 1)) + d * 3 ^ (2 ^ (s - 1)) by
      omega
    have hcases : s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega
    rcases hcases with rfl | rfl | hs4
    · have : d ≤ 3 := by omega
      have h1 : d * (3 ^ 4 - 3 ^ 2) ≤ 3 * (3 ^ 4 - 3 ^ 2) := Nat.mul_le_mul_right _ this
      have h2 : d * 3 ^ 4 = d * (3 ^ 4 - 3 ^ 2) + d * 3 ^ 2 := by
        rw [← mul_add, Nat.sub_add_cancel (by norm_num)]
      norm_num at h1 h2 ⊢
      linarith
    · have : d ≤ 6 := by omega
      have h1 : d * (3 ^ 8 - 3 ^ 4) ≤ 6 * (3 ^ 8 - 3 ^ 4) := Nat.mul_le_mul_right _ this
      have h2 : d * 3 ^ 8 = d * (3 ^ 8 - 3 ^ 4) + d * 3 ^ 4 := by
        rw [← mul_add, Nat.sub_add_cancel (by norm_num)]
      norm_num at h1 h2 ⊢
      linarith
    · have h4eq : 2 ^ (2 ^ (s + 1)) = 4 ^ (2 ^ s) := by
        rw [pow_succ', pow_mul]
        norm_num
      have h2le3 : 2 ^ (2 ^ s) ≤ 3 ^ (2 ^ s) := Nat.pow_le_pow_left (by omega) _
      have hd_le : d ≤ 3 * s := by omega
      have h1 : d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 6 * s * 3 ^ (2 ^ s) := by
        calc
          d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s)
            ≤ (3 * s) * 3 ^ (2 ^ s) + 3 ^ (2 ^ s) := Nat.add_le_add (Nat.mul_le_mul_right _ hd_le) h2le3
          _ = (3 * s + 1) * 3 ^ (2 ^ s) := by ring
          _ ≤ (6 * s) * 3 ^ (2 ^ s) := Nat.mul_le_mul_right _ (by omega)
      calc
        d * 3 ^ (2 ^ s) + 2 ^ (2 ^ s) ≤ 6 * s * 3 ^ (2 ^ s) := h1
        _ ≤ 4 ^ (2 ^ s) := large_d_X2_exp hs4
        _ = 2 ^ (2 ^ (s + 1)) := h4eq.symm
        _ ≤ 2 ^ (2 ^ (s + 1)) + d * 3 ^ (2 ^ (s - 1)) := Nat.le_add_right _ _
  · have hX3 : 3 ≤ X := by omega
    suffices hstrong : d * (C + 1) ^ (2 ^ s) + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) by
      exact le_trans hstrong (Nat.le_add_right _ _)
    have hcases : s = 2 ∨ s = 3 ∨ 4 ≤ s := by omega
    rcases hcases with rfl | rfl | hs4
    · by_cases hXeq3 : X = 3
      · subst hXeq3
        have hd6 : d ≤ 6 := by omega
        have hC5 : C + 1 ≤ 5 := by omega
        have h1 : d * (C + 1) ^ 4 ≤ 6 * 5 ^ 4 := Nat.mul_le_mul hd6 (Nat.pow_le_pow_left hC5 4)
        norm_num at h1 ⊢
        omega
      · have hX4 : 4 ≤ X := by omega
        have hd3X : d ≤ 3 * X := by omega
        have hC2X : C + 1 ≤ 2 * X := by omega
        have hX3_ge : 49 ≤ X ^ 3 := by
          calc
            49 ≤ 4 ^ 3 := by norm_num
            _ ≤ X ^ 3 := Nat.pow_le_pow_left hX4 3
        have hX4_le : X ^ 4 ≤ X ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          d * (C + 1) ^ (2 ^ 2) + X ^ (2 ^ 2)
            = d * (C + 1) ^ 4 + X ^ 4 := by norm_num
          _ ≤ (3 * X) * (2 * X) ^ 4 + X ^ 5 :=
              Nat.add_le_add (Nat.mul_le_mul hd3X (Nat.pow_le_pow_left hC2X 4)) hX4_le
          _ = 49 * X ^ 5 := by ring
          _ ≤ X ^ 3 * X ^ 5 := Nat.mul_le_mul_right _ hX3_ge
          _ = X ^ (2 ^ (2 + 1)) := by norm_num; ring
    · by_cases hXeq3 : X = 3
      · subst hXeq3
        have hd11 : d ≤ 11 := by omega
        have hC5 : C + 1 ≤ 5 := by omega
        have h1 : d * (C + 1) ^ 8 ≤ 11 * 5 ^ 8 := Nat.mul_le_mul hd11 (Nat.pow_le_pow_left hC5 8)
        norm_num at h1 ⊢
        omega
      · have hX4 : 4 ≤ X := by omega
        have hd6X : d ≤ 6 * X := by omega
        have hC2X : C + 1 ≤ 2 * X := by omega
        have hX7_ge : 1537 ≤ X ^ 7 := by
          calc
            1537 ≤ 4 ^ 7 := by norm_num
            _ ≤ X ^ 7 := Nat.pow_le_pow_left hX4 7
        have hX8_le : X ^ 8 ≤ X ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
        calc
          d * (C + 1) ^ (2 ^ 3) + X ^ (2 ^ 3)
            = d * (C + 1) ^ 8 + X ^ 8 := by norm_num
          _ ≤ (6 * X) * (2 * X) ^ 8 + X ^ 9 :=
              Nat.add_le_add (Nat.mul_le_mul hd6X (Nat.pow_le_pow_left hC2X 8)) hX8_le
          _ = 1537 * X ^ 9 := by ring
          _ ≤ X ^ 7 * X ^ 9 := Nat.mul_le_mul_right _ hX7_ge
          _ = X ^ (2 ^ (3 + 1)) := by norm_num; ring
    · set M := 2 ^ s
      have hM_ge : 16 ≤ M := by
        calc
          16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs4
      have h2M : 2 ^ (s + 1) = 2 * M := by dsimp only [M]; rw [pow_succ']
      rw [h2M]
      have hd2sX : d ≤ 2 * s * X := by
        have : s * (2 * X - 1) ≤ 2 * s * X := by
          calc
            s * (2 * X - 1) ≤ s * (2 * X) := Nat.mul_le_mul_left s (Nat.sub_le _ 1)
            _ = 2 * s * X := by ring
        omega
      have hC2X : C + 1 ≤ 2 * X := by omega
      have hterm1 : d * (C + 1) ^ M ≤ s * 2 ^ (M + 1) * X ^ (M + 1) := by
        calc
          d * (C + 1) ^ M ≤ (2 * s * X) * (2 * X) ^ M :=
              Nat.mul_le_mul hd2sX (Nat.pow_le_pow_left hC2X M)
          _ = s * (2 * 2 ^ M) * (X * X ^ M) := by rw [mul_pow]; ring
          _ = s * 2 ^ (M + 1) * X ^ (M + 1) := by rw [← pow_succ', ← pow_succ']
      have hterm2 : X ^ M ≤ s * 2 ^ (M + 1) * X ^ (M + 1) := by
        have h1 : 1 ≤ s * 2 ^ (M + 1) := Nat.mul_pos (by omega) (pow_pos (by decide) _)
        have h2 : X ^ M ≤ X ^ (M + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ M)
        calc
          X ^ M = 1 * X ^ M := (one_mul _).symm
          _ ≤ (s * 2 ^ (M + 1)) * X ^ (M + 1) := Nat.mul_le_mul h1 h2
      have hexp := large_d_Xge3_exp hs4
      have h3X : 3 ^ (M - 1) ≤ X ^ (M - 1) := Nat.pow_le_pow_left hX3 (M - 1)
      calc
        d * (C + 1) ^ M + X ^ M
          ≤ s * 2 ^ (M + 1) * X ^ (M + 1) + s * 2 ^ (M + 1) * X ^ (M + 1) :=
            Nat.add_le_add hterm1 hterm2
        _ = s * (2 * 2 ^ (M + 1)) * X ^ (M + 1) := by ring
        _ = s * 2 ^ (M + 2) * X ^ (M + 1) := by rw [← pow_succ']
        _ ≤ 3 ^ (M - 1) * X ^ (M + 1) := Nat.mul_le_mul_right _ hexp
        _ ≤ X ^ (M - 1) * X ^ (M + 1) := Nat.mul_le_mul_right _ h3X
        _ = X ^ (2 * M) := by rw [← pow_add, show (M - 1) + (M + 1) = 2 * M by omega]

/-! ### Couche 3 — Lemme fondamental de Nielsen -/

private theorem take_append_drop_take {α : Type*} (l : List α) {r k : ℕ} (hrk : r ≤ k) :
    l.take r ++ (l.drop r).take (k - r) = l.take k := by
  have h1 : (l.take k).take r = l.take r := by rw [List.take_take, Nat.min_eq_left hrk]
  have h2 : (l.take k).drop r = (l.drop r).take (k - r) := List.drop_take
  rw [← h1, ← h2]
  exact List.take_append_drop r (l.take k)

private theorem pairwise_take {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (k : ℕ) : (l.take k).Pairwise R := by
  rw [← List.take_append_drop k l] at h
  exact (List.pairwise_append.mp h).1

private theorem pairwise_drop {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) (k : ℕ) : (l.drop k).Pairwise R := by
  rw [← List.take_append_drop k l] at h
  exact (List.pairwise_append.mp h).2.1

private theorem combine_prefix_suffix_bound {P A' X r t : ℕ}
    (ht : 1 ≤ t) (hA' : A' + 1 ≤ X ^ (2 ^ r))
    (hP : P + (A' + 1) ^ (2 ^ (t - 1)) ≤ (A' + 1) ^ (2 ^ t)) :
    P + X ^ (2 ^ (r + t - 1)) ≤ X ^ (2 ^ (r + t)) := by
  have hk_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ 2 (by decide)
  have hmono := pow_sub_mono (u := A' + 1) (v := X ^ (2 ^ r)) (k := 2 ^ (t - 1))
    (by omega) hA' hk_pos
  have h2k : 2 * 2 ^ (t - 1) = 2 ^ t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hvk : (X ^ (2 ^ r)) ^ (2 ^ (t - 1)) = X ^ (2 ^ (r + t - 1)) := by
    rw [← pow_mul, ← pow_add, show r + (t - 1) = r + t - 1 by omega]
  have hv2k : (X ^ (2 ^ r)) ^ (2 * 2 ^ (t - 1)) = X ^ (2 ^ (r + t)) := by
    rw [h2k, ← pow_mul, ← pow_add]
  rw [hv2k, h2k, hvk] at hmono
  omega

private theorem nielsen_prod_bound (m : ℕ) (hm : 1 ≤ m) :
    ∀ (l : List ℕ) (A B : ℕ),
      l.length = m →
      (∀ x ∈ l, 2 ≤ x) →
      l.Pairwise (· ≤ ·) →
      1 ≤ A →
      A < B →
      B * (l.map (· - 1)).prod ≤ A * l.prod →
      A * (l.take (m - 1)).prod < B * ((l.take (m - 1)).map (· - 1)).prod →
      A * l.prod + (A + 1) ^ (2 ^ (m - 1)) ≤ (A + 1) ^ (2 ^ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro l A B hlen hge2 hsort hA hAB hprod hprev
    by_cases hm1 : m = 1
    · subst hm1
      rw [List.length_eq_one_iff] at hlen
      rcases hlen with ⟨x, rfl⟩
      have hx2 : 2 ≤ x := hge2 x (List.mem_cons_self ..)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod ⊢
      have hle : (A + 1) * (x - 1) ≤ A * x :=
        le_trans (Nat.mul_le_mul_right (x - 1) (by omega : A + 1 ≤ B)) hprod
      have hx_le : x ≤ A + 1 := by
        have h1 : (A + 1) * (x - 1) + (A + 1) = A * x + x := by
          have : (x - 1) + 1 = x := by omega
          calc
            (A + 1) * (x - 1) + (A + 1) = (A + 1) * ((x - 1) + 1) := by ring
            _ = (A + 1) * x := by rw [this]
            _ = A * x + x := by ring
        omega
      rw [Nat.sub_self, pow_zero, pow_one, pow_one]
      calc
        A * x + (A + 1) ≤ A * (A + 1) + (A + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left A hx_le) (A + 1)
        _ = (A + 1) ^ 2 := by ring
    · have hm2 : 2 ≤ m := by omega
      have hA1_prod : (A + 1) * (l.map (· - 1)).prod ≤ A * l.prod :=
        le_trans (Nat.mul_le_mul_right _ (by omega : A + 1 ≤ B)) hprod
      obtain ⟨r, hr1, hrm, hr_le, hr_prev⟩ :=
        exists_minimal_prefix (l := l) (A := A) (B := A + 1) (by omega) hA1_prod
      rw [hlen] at hrm
      by_cases hrl : r < m
      · -- Subcase 1 : r < m
        let l₁ := l.take r
        let l₂ := l.drop r
        have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take, hlen]; omega
        have hl₂_len : l₂.length = m - r := by dsimp only [l₂]; rw [List.length_drop, hlen]
        have hl₁_ge2 : ∀ y ∈ l₁, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_of_mem_take hy)
        have hl₂_ge2 : ∀ y ∈ l₂, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_of_mem_drop hy)
        have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hsort r
        have hl₂_sort : l₂.Pairwise (· ≤ ·) := pairwise_drop hsort r
        have hl₁_prev : A * (l₁.take (r - 1)).prod <
            (A + 1) * ((l₁.take (r - 1)).map (· - 1)).prod := by
          have : l₁.take (r - 1) = l.take (r - 1) := by
            dsimp only [l₁]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rwa [this]
        have h1 := ih r hrl hr1 l₁ A (A + 1) hl₁_len hl₁_ge2 hl₁_sort hA (by omega) hr_le hl₁_prev
        let A' := A * l₁.prod
        let B' := B * (l₁.map (· - 1)).prod
        have hA'_pos : 1 ≤ A' := Nat.mul_pos (by omega) (prod_pos_of_ge_two hl₁_ge2)
        have hA'ltB' : A' < B' :=
          ratio_antitone_prefix hge2 (by omega : r ≤ m - 1) hprev
        have hsplit : l₁ ++ l₂ = l := List.take_append_drop r l
        have hprod_split : l₁.prod * l₂.prod = l.prod := by rw [← List.prod_append, hsplit]
        have hpred_split : (l₁.map (· - 1)).prod * (l₂.map (· - 1)).prod = (l.map (· - 1)).prod := by
          rw [← List.prod_append, ← List.map_append, hsplit]
        have hl₂_prod : B' * (l₂.map (· - 1)).prod ≤ A' * l₂.prod := by
          dsimp only [A', B']
          rw [mul_assoc, hpred_split, mul_assoc, hprod_split]
          exact hprod
        have hl₂_take : l₁ ++ l₂.take (m - r - 1) = l.take (m - 1) := by
          have hsub : m - 1 - r = m - r - 1 := by omega
          rw [← hsub]
          exact take_append_drop_take l (by omega : r ≤ m - 1)
        have hl₂_prev : A' * (l₂.take (m - r - 1)).prod <
            B' * ((l₂.take (m - r - 1)).map (· - 1)).prod := by
          dsimp only [A', B']
          rw [mul_assoc, ← List.prod_append, hl₂_take,
            mul_assoc, ← List.prod_append, ← List.map_append, hl₂_take]
          exact hprev
        have h2 := ih (m - r) (by omega) (by omega) l₂ A' B' hl₂_len hl₂_ge2 hl₂_sort
          hA'_pos hA'ltB' hl₂_prod hl₂_prev
        have hA'l₂ : A' * l₂.prod = A * l.prod := by
          dsimp only [A']
          rw [mul_assoc, hprod_split]
        rw [hA'l₂] at h2
        have hA'1 : A' + 1 ≤ (A + 1) ^ (2 ^ r) := by
          have hpow1 : 1 ≤ (A + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
          dsimp only [A']
          omega
        have hcomb := combine_prefix_suffix_bound (P := A * l.prod) (A' := A') (X := A + 1)
          (r := r) (t := m - r) (by omega) hA'1 h2
        rwa [Nat.add_sub_of_le (by omega : r ≤ m)] at hcomb
      · -- Subcase 2 : r = m
        have hreq : r = m := by omega
        subst hreq
        have htake_m : l.take r = l := by rw [← hlen, List.take_length]
        rw [htake_m] at hr_le
        cases hl_eq : l with
        | nil => rw [hl_eq, List.length_nil] at hlen; omega
        | cons x xs =>
          rw [hl_eq] at hlen hge2 hsort hr_le hr_prev
          have hxs_len : xs.length = r - 1 := by simp only [List.length_cons] at hlen; omega
          have hx2 : 2 ≤ x := hge2 x (List.mem_cons_self ..)
          have hxs_ge2 : ∀ y ∈ xs, 2 ≤ y := fun y hy ↦ hge2 y (List.mem_cons_of_mem x hy)
          have hx_le_xs : ∀ y ∈ xs, x ≤ y := (List.pairwise_cons.mp hsort).1
          have hxs_sort : xs.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
          have hx_gt : A + 2 ≤ x := by
            have h1 := ratio_antitone_prefix (l := x :: xs) (A := A) (B := A + 1)
              (r := 1) (k := r - 1) hge2 (by omega) hr_prev
            simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one] at h1
            have hsub : (A + 1) * (x - 1) + (A + 1) = A * x + x := by
              have : (x - 1) + 1 = x := by omega
              calc
                (A + 1) * (x - 1) + (A + 1) = (A + 1) * ((x - 1) + 1) := by ring
                _ = (A + 1) * x := by rw [this]
                _ = A * x + x := by ring
            omega
          set X := A + 1
          set d := x - X
          have hX2 : 2 ≤ X := by omega
          have hd1 : 1 ≤ d := by omega
          have hx_eq : x = X + d := by omega
          have hAx_id : X * (x - 1) = A * x + d := by
            have h1 : x - 1 = A + d := by omega
            rw [h1, hx_eq]
            dsimp only [X]
            ring
          have hxs_prod_ineq : (A * x + d) * (xs.map (· - 1)).prod ≤ (A * x) * xs.prod := by
            simp only [List.map_cons, List.prod_cons] at hr_le
            calc
              (A * x + d) * (xs.map (· - 1)).prod
                = (X * (x - 1)) * (xs.map (· - 1)).prod := by rw [hAx_id]
              _ = (A + 1) * ((x - 1) * (xs.map (· - 1)).prod) := by dsimp only [X]; ring
              _ ≤ A * (x * xs.prod) := hr_le
              _ = (A * x) * xs.prod := by ring
          have hxs_prev_ineq : (A * x) * (xs.take (r - 2)).prod <
              (A * x + d) * ((xs.take (r - 2)).map (· - 1)).prod := by
            have htake_eq : (x :: xs).take (r - 1) = x :: xs.take (r - 2) := by
              rw [show r - 1 = (r - 2) + 1 by omega, List.take_succ_cons]
            rw [htake_eq] at hr_prev
            simp only [List.map_cons, List.prod_cons] at hr_prev
            calc
              (A * x) * (xs.take (r - 2)).prod
                = A * (x * (xs.take (r - 2)).prod) := by ring
              _ < (A + 1) * ((x - 1) * ((xs.take (r - 2)).map (· - 1)).prod) := hr_prev
              _ = (X * (x - 1)) * ((xs.take (r - 2)).map (· - 1)).prod := by dsimp only [X]; ring
              _ = (A * x + d) * ((xs.take (r - 2)).map (· - 1)).prod := by rw [hAx_id]
          by_cases hd_eq1 : d = 1
          · -- Subcase 2a : d = 1
            have hxs_bound := ih (r - 1) (by omega) (by omega) xs (A * x) (A * x + 1)
              hxs_len hxs_ge2 hxs_sort (Nat.mul_pos (by omega) (by omega)) (by omega)
              (by simpa only [hd_eq1] using hxs_prod_ineq)
              (by rw [show r - 1 - 1 = r - 2 by omega]; simpa only [hd_eq1] using hxs_prev_ineq)
            have hAx1 : A * x + 1 = X ^ 2 := by
              rw [hx_eq, hd_eq1]
              dsimp only [X]
              ring
            have hp1 : (A * x + 1) ^ (2 ^ (r - 1 - 1)) = X ^ (2 ^ (r - 1)) := by
              rw [hAx1, ← pow_mul, ← pow_succ', show r - 1 - 1 + 1 = r - 1 by omega]
            have hp2 : (A * x + 1) ^ (2 ^ (r - 1)) = X ^ (2 ^ r) := by
              rw [hAx1, ← pow_mul, ← pow_succ', show r - 1 + 1 = r by omega]
            rw [hp1, hp2] at hxs_bound
            simpa only [List.prod_cons, mul_assoc] using hxs_bound
          · have hd2 : 2 ≤ d := by omega
            by_cases hr2 : r = 2
            · -- Subcase 2b : r = 2
              subst hr2
              rw [show 2 - 1 = 1 by rfl, List.length_eq_one_iff] at hxs_len
              rcases hxs_len with ⟨y, rfl⟩
              have hxy : x ≤ y := hx_le_xs y (List.mem_cons_self ..)
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                mul_one] at hr_le ⊢
              rw [show 2 - 1 = 1 by rfl, pow_one, show 2 ^ 2 = 4 by norm_num]
              have hle2 : (A + 1) * (x - 1) * (y - 1) ≤ A * x * y := by
                dsimp only [X] at hr_le
                linarith
              have hm2_res := nielsen_case_m2 hA hx_gt hxy hle2
              calc
                A * (x * y) + (A + 1) ^ 2 = A * x * y + (A + 1) ^ 2 := by ring
                _ ≤ (A + 1) ^ 4 := hm2_res
            · -- Subcase 2c : d ≥ 2 and r ≥ 3
              have hr3 : 3 ≤ r := by omega
              let C := (A * x + d - 1) / d
              have hC_spec := ceil_div_spec (n := A * x) (d := d) hd1
              dsimp only at hC_spec
              obtain ⟨hAx_le_dC, hdC_le, _⟩ := hC_spec
              change A * x ≤ d * C at hAx_le_dC
              change d * C ≤ A * x + d - 1 at hdC_le
              have hC_pos : 1 ≤ C := by
                rcases Nat.eq_zero_or_pos C with hC0 | hCpos
                · rw [hC0, mul_zero] at hAx_le_dC
                  have : 1 ≤ A * x := Nat.mul_pos (by omega) (by omega)
                  omega
                · exact hCpos
              have hC_xs : (C + 1) * (xs.map (· - 1)).prod ≤ C * xs.prod := by
                obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_le hAx_le_dC
                have hmul : d * ((C + 1) * (xs.map (· - 1)).prod) ≤ d * (C * xs.prod) := by
                  calc
                    d * ((C + 1) * (xs.map (· - 1)).prod)
                      = (d * C + d) * (xs.map (· - 1)).prod := by ring
                    _ = (A * x + d) * (xs.map (· - 1)).prod + Δ * (xs.map (· - 1)).prod := by
                        rw [hΔ]; ring
                    _ ≤ (A * x) * xs.prod + Δ * xs.prod :=
                        Nat.add_le_add hxs_prod_ineq (Nat.mul_le_mul_left Δ (predProd_le_prod xs))
                    _ = (A * x + Δ) * xs.prod := by ring
                    _ = d * (C * xs.prod) := by rw [← hΔ]; ring
                exact Nat.le_of_mul_le_mul_left hmul (by omega)
              obtain ⟨s, hs1, hs_le_len, hs_le, hs_prev⟩ :=
                exists_minimal_prefix (l := xs) (A := C) (B := C + 1) (by omega) hC_xs
              rw [hxs_len] at hs_le_len
              let ys := xs.take s
              have hys_len : ys.length = s := by
                dsimp only [ys]; rw [List.length_take, hxs_len]; omega
              have hys_ge2 : ∀ y ∈ ys, 2 ≤ y := fun y hy ↦ hxs_ge2 y (List.mem_of_mem_take hy)
              have hx_le_ys : ∀ y ∈ ys, x ≤ y := fun y hy ↦ hx_le_xs y (List.mem_of_mem_take hy)
              have hys_sort : ys.Pairwise (· ≤ ·) := pairwise_take hxs_sort s
              have hprefix_bound : A * x * ys.prod + X ^ (2 ^ s) ≤ X ^ (2 ^ (s + 1)) := by
                by_cases hs_eq1 : s = 1
                · subst hs_eq1
                  rw [List.length_eq_one_iff] at hys_len
                  rcases hys_len with ⟨y, hys_eq⟩
                  have hy_ge : x ≤ y := hx_le_ys y (by rw [hys_eq]; exact List.mem_cons_self ..)
                  have hy_le : y ≤ C + 1 := by
                    change (C + 1) * (ys.map (· - 1)).prod ≤ C * ys.prod at hs_le
                    rw [hys_eq] at hs_le
                    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                      mul_one] at hs_le
                    have hsub : (C + 1) * (y - 1) + (C + 1) = C * y + y := by
                      have : (y - 1) + 1 = y := by omega
                      calc
                        (C + 1) * (y - 1) + (C + 1) = (C + 1) * ((y - 1) + 1) := by ring
                        _ = (C + 1) * y := by rw [this]
                        _ = C * y + y := by ring
                    omega
                  rw [hys_eq, List.prod_cons, List.prod_nil, mul_one,
                    show 2 ^ 1 = 2 by norm_num, show 2 ^ (1 + 1) = 4 by norm_num]
                  rw [hx_eq] at hdC_le hy_ge ⊢
                  exact nielsen_subcase_s1 hA hd2 hdC_le hy_ge hy_le
                · have hs2 : 2 ≤ s := by omega
                  have hys_prev : C * (ys.take (s - 1)).prod <
                      (C + 1) * ((ys.take (s - 1)).map (· - 1)).prod := by
                    have : ys.take (s - 1) = xs.take (s - 1) := by
                      dsimp only [ys]; rw [List.take_take, Nat.min_eq_left (by omega)]
                    rwa [this]
                  have hys_ih := ih s (by omega) hs1 ys C (C + 1) hys_len hys_ge2 hys_sort
                    hC_pos (by omega) hs_le hys_prev
                  have hC_eq_X : C = ((X - 1) * (X + d) + d - 1) / d := by
                    dsimp only [C]
                    rw [show X - 1 = A by omega, ← hx_eq]
                  have hmul_ih : A * x * ys.prod + d * (C + 1) ^ (2 ^ (s - 1)) ≤
                      d * (C + 1) ^ (2 ^ s) := by
                    have h1 := Nat.mul_le_mul_left d hys_ih
                    rw [mul_add] at h1
                    have h2 : A * x * ys.prod ≤ d * (C * ys.prod) := by
                      calc
                        A * x * ys.prod ≤ (d * C) * ys.prod := Nat.mul_le_mul_right _ hAx_le_dC
                        _ = d * (C * ys.prod) := by ring
                    omega
                  by_cases hdX : d ≤ X
                  · have hsmall := nielsen_subcase_sge2_small_d hX2 hd2 hdX hs2 hC_eq_X
                    omega
                  · have hdX' : X + 1 ≤ d := by omega
                    have hlt_head : X + d < s * (C + 1) := by
                      rw [← hx_eq]
                      exact head_lt_mul_of_sorted_le hys_len hs2 hx2 hx_le_ys hs_le
                    have hlarge := nielsen_subcase_sge2_large_d hX2 hdX' hs2 hC_eq_X hlt_head
                    omega
              by_cases hs_full : s = r - 1
              · have hys_eq_xs : ys = xs := by
                  dsimp only [ys]
                  rw [hs_full, ← hxs_len, List.take_length]
                rw [hys_eq_xs, hs_full, show r - 1 + 1 = r by omega] at hprefix_bound
                simpa only [List.prod_cons, mul_assoc] using hprefix_bound
              · have hs_lt : s < r - 1 := by omega
                let zs := xs.drop s
                let t := r - 1 - s
                have ht1 : 1 ≤ t := by omega
                have hzs_len : zs.length = t := by
                  dsimp only [zs, t]; rw [List.length_drop, hxs_len]
                have hzs_ge2 : ∀ y ∈ zs, 2 ≤ y := fun y hy ↦ hxs_ge2 y (List.mem_of_mem_drop hy)
                have hzs_sort : zs.Pairwise (· ≤ ·) := pairwise_drop hxs_sort s
                let A'' := A * x * ys.prod
                let B'' := (A + 1) * (x - 1) * (ys.map (· - 1)).prod
                have hA''_pos : 1 ≤ A'' :=
                  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (prod_pos_of_ge_two hys_ge2)
                have htake_s1 : (x :: xs).take (s + 1) = x :: ys := by
                  dsimp only [ys]; rw [List.take_succ_cons]
                have hA''_lt_B'' : A'' < B'' := by
                  have h1 := ratio_antitone_prefix (l := x :: xs) (A := A) (B := A + 1)
                    (r := s + 1) (k := r - 1) hge2 (by omega) hr_prev
                  rw [htake_s1] at h1
                  simp only [List.map_cons, List.prod_cons] at h1
                  dsimp only [A'', B'']
                  linarith
                have hxs_split : ys ++ zs = xs := List.take_append_drop s xs
                have hzs_prod_eq : ys.prod * zs.prod = xs.prod := by
                  rw [← List.prod_append, hxs_split]
                have hzs_pred_eq : (ys.map (· - 1)).prod * (zs.map (· - 1)).prod =
                    (xs.map (· - 1)).prod := by
                  rw [← List.prod_append, ← List.map_append, hxs_split]
                have hzs_prod : B'' * (zs.map (· - 1)).prod ≤ A'' * zs.prod := by
                  simp only [List.map_cons, List.prod_cons] at hr_le
                  dsimp only [A'', B'', X] at hr_le ⊢
                  calc
                    (A + 1) * (x - 1) * (ys.map (· - 1)).prod * (zs.map (· - 1)).prod
                      = (A + 1) * ((x - 1) * ((ys.map (· - 1)).prod * (zs.map (· - 1)).prod)) := by ring
                    _ = (A + 1) * ((x - 1) * (xs.map (· - 1)).prod) := by rw [hzs_pred_eq]
                    _ ≤ A * (x * xs.prod) := hr_le
                    _ = A * (x * (ys.prod * zs.prod)) := by rw [hzs_prod_eq]
                    _ = A * x * ys.prod * zs.prod := by ring
                have hzs_take : ys ++ zs.take (t - 1) = xs.take (r - 2) := by
                  have hsub : r - 2 - s = t - 1 := by omega
                  rw [← hsub]
                  exact take_append_drop_take xs (by omega : s ≤ r - 2)
                have hzs_prev : A'' * (zs.take (t - 1)).prod <
                    B'' * ((zs.take (t - 1)).map (· - 1)).prod := by
                  have htake_r1 : (x :: xs).take (r - 1) = x :: xs.take (r - 2) := by
                    rw [show r - 1 = (r - 2) + 1 by omega, List.take_succ_cons]
                  rw [htake_r1] at hr_prev
                  simp only [List.map_cons, List.prod_cons] at hr_prev
                  have hp_take : ys.prod * (zs.take (t - 1)).prod = (xs.take (r - 2)).prod := by
                    rw [← List.prod_append, hzs_take]
                  have hq_take : (ys.map (· - 1)).prod * ((zs.take (t - 1)).map (· - 1)).prod =
                      ((xs.take (r - 2)).map (· - 1)).prod := by
                    rw [← List.prod_append, ← List.map_append, hzs_take]
                  dsimp only [A'', B'', X] at hr_prev ⊢
                  calc
                    A * x * ys.prod * (zs.take (t - 1)).prod
                      = A * (x * (ys.prod * (zs.take (t - 1)).prod)) := by ring
                    _ = A * (x * (xs.take (r - 2)).prod) := by rw [hp_take]
                    _ < (A + 1) * ((x - 1) * ((xs.take (r - 2)).map (· - 1)).prod) := hr_prev
                    _ = (A + 1) * ((x - 1) * ((ys.map (· - 1)).prod *
                          ((zs.take (t - 1)).map (· - 1)).prod)) := by rw [hq_take]
                    _ = (A + 1) * (x - 1) * (ys.map (· - 1)).prod *
                          ((zs.take (t - 1)).map (· - 1)).prod := by ring
                have hzs_ih := ih t (by omega) ht1 zs A'' B'' hzs_len hzs_ge2 hzs_sort
                  hA''_pos hA''_lt_B'' hzs_prod hzs_prev
                have hA''zs : A'' * zs.prod = A * (x :: xs).prod := by
                  dsimp only [A'']
                  rw [mul_assoc, hzs_prod_eq, List.prod_cons, mul_assoc]
                rw [hA''zs] at hzs_ih
                have hA''1 : A'' + 1 ≤ X ^ (2 ^ (s + 1)) := by
                  have hpow1 : 1 ≤ X ^ (2 ^ s) := Nat.one_le_pow _ _ (by omega)
                  dsimp only [A'']
                  omega
                have hcomb := combine_prefix_suffix_bound (P := A * (x :: xs).prod) (A' := A'')
                  (X := X) (r := s + 1) (t := t) ht1 hA''1 hzs_ih
                rwa [show s + 1 + t = r by omega] at hcomb

/-! ### Couche 4 — Arithmétique de `σ`, récurrence externe et théorème de Nielsen -/

private theorem pred_mul_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * σ 1 (p ^ e) + 1 = p ^ (e + 1) := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, pow_one, mul_one]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [sum_range_succ, mul_add]
    have hp1 : (p - 1) + 1 = p := by have := hp.two_le; omega
    calc
      (p - 1) * ∑ i ∈ range (e + 1), p ^ i + (p - 1) * p ^ (e + 1) + 1
        = ((p - 1) * ∑ i ∈ range (e + 1), p ^ i + 1) + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = ((p - 1) + 1) * p ^ (e + 1) := by ring
      _ = p * p ^ (e + 1) := by rw [hp1]
      _ = p ^ (e + 1 + 1) := (pow_succ' p (e + 1)).symm

private theorem self_lt_sigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e < σ 1 (p ^ e) := by
  rw [sigma_one_prime_pow hp, sum_range_succ]
  have h1 : 1 ≤ ∑ i ∈ range e, p ^ i := by
    have h0 : 0 ∈ range e := mem_range.mpr (by omega)
    calc
      1 = p ^ 0 := (pow_zero p).symm
      _ ≤ ∑ i ∈ range e, p ^ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
  omega

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem odd_mem_primeFactors {n p : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p ∈ n.primeFactors) :
    p.Prime ∧ Odd p ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp_odd : Odd p := odd_of_dvd_odd hodd hp_dvd
  have hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    have := Nat.odd_iff.mp hp_odd
    omega
  have he1 : 1 ≤ n.factorization p :=
    (hp_prime.dvd_iff_one_le_factorization hperf.2.ne').mp hp_dvd
  exact ⟨hp_prime, hp_odd, hp_ge3, he1⟩

private theorem odd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact odd_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

private def partA (n : ℕ) (W Z : Finset ℕ) : ℕ :=
  (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) * (∏ p ∈ W, p)

private def partB (n : ℕ) (W Z : Finset ℕ) : ℕ :=
  2 * (∏ p ∈ Z, p ^ n.factorization p) * (∏ p ∈ W, (p - 1))

private theorem sigma_one_eq_two_mul_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf

private theorem prod_pow_primeFactors_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private theorem prod_union_three {ι : Type*} [DecidableEq ι] {U W Z : Finset ι}
    (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z) (f : ι → ℕ) :
    ∏ x ∈ U ∪ W ∪ Z, f x = (∏ x ∈ U, f x) * (∏ x ∈ W, f x) * (∏ x ∈ Z, f x) := by
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hUZ, hWZ⟩), Finset.prod_union hUW]

private theorem partition_ratio_identity {n : ℕ} (hperf : Nat.Perfect n)
    {U W Z : Finset ℕ} (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z)
    (hpart : U ∪ W ∪ Z = n.primeFactors) :
    partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
        (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) =
      partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
        (∏ p ∈ W, p ^ (n.factorization p + 1)) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hW_sub : W ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_right Finset.subset_union_left
  have hW_pred : ∏ p ∈ W, (p ^ (n.factorization p + 1) - 1) =
      (∏ p ∈ W, (p - 1)) * (∏ p ∈ W, σ 1 (p ^ n.factorization p)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hgeom := pred_mul_sigma_prime_pow (Nat.prime_of_mem_primeFactors (hW_sub hp))
      (n.factorization p)
    omega
  have hW_pow : ∏ p ∈ W, p ^ (n.factorization p + 1) =
      (∏ p ∈ W, p) * (∏ p ∈ W, p ^ n.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [pow_succ']
  have hσ_tot : (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
      (∏ p ∈ W, σ 1 (p ^ n.factorization p)) *
      (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) = 2 * n := by
    rw [← prod_union_three hUW hUZ hWZ, hpart, ← sigma_one_eq_prod_primeFactors hn0,
      sigma_one_eq_two_mul_of_perfect hperf]
  have hn_tot : (∏ p ∈ U, p ^ n.factorization p) *
      (∏ p ∈ W, p ^ n.factorization p) *
      (∏ p ∈ Z, p ^ n.factorization p) = n := by
    rw [← prod_union_three hUW hUZ hWZ, hpart, prod_pow_primeFactors_eq hn0]
  unfold partA partB
  rw [hW_pred, hW_pow]
  calc
    (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) * (∏ p ∈ W, p) *
        (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
        ((∏ p ∈ W, (p - 1)) * (∏ p ∈ W, σ 1 (p ^ n.factorization p)))
      = (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) *
          ((∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
            (∏ p ∈ W, σ 1 (p ^ n.factorization p)) *
            (∏ p ∈ Z, σ 1 (p ^ n.factorization p))) := by ring
    _ = (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) * (2 * n) := by rw [hσ_tot]
    _ = 2 * (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) * n := by ring
    _ = 2 * (∏ p ∈ W, p) * (∏ p ∈ W, (p - 1)) *
          ((∏ p ∈ U, p ^ n.factorization p) *
            (∏ p ∈ W, p ^ n.factorization p) *
            (∏ p ∈ Z, p ^ n.factorization p)) := by rw [hn_tot]
    _ = 2 * (∏ p ∈ Z, p ^ n.factorization p) * (∏ p ∈ W, (p - 1)) *
          (∏ p ∈ U, p ^ n.factorization p) *
          ((∏ p ∈ W, p) * (∏ p ∈ W, p ^ n.factorization p)) := by ring

private theorem partA_pos {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {W Z : Finset ℕ} (hW : W ⊆ n.primeFactors) (hZ : Z ⊆ n.primeFactors) :
    1 ≤ partA n W Z := by
  unfold partA
  have h1 : 0 < ∏ p ∈ Z, σ 1 (p ^ n.factorization p) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hZ hp)
    exact lt_trans (pow_pos hp_prime.pos _) (self_lt_sigma_prime_pow hp_prime he1)
  have h2 : 0 < ∏ p ∈ W, p := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact (Nat.prime_of_mem_primeFactors (hW hp)).pos
  exact Nat.mul_pos h1 h2

private theorem partB_pos {n : ℕ}
    {W Z : Finset ℕ} (hW : W ⊆ n.primeFactors) (hZ : Z ⊆ n.primeFactors) :
    1 ≤ partB n W Z := by
  unfold partB
  have h1 : 0 < ∏ p ∈ Z, p ^ n.factorization p := by
    refine Finset.prod_pos fun p hp ↦ ?_
    exact pow_pos (Nat.prime_of_mem_primeFactors (hZ hp)).pos _
  have h2 : 0 < ∏ p ∈ W, (p - 1) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have := (Nat.prime_of_mem_primeFactors (hW hp)).two_le
    omega
  exact Nat.mul_pos (Nat.mul_pos (by decide) h1) h2

private theorem partition_A_ne_B {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {U W Z : Finset ℕ} (hUW : Disjoint U W) (hUZ : Disjoint U Z) (hWZ : Disjoint W Z)
    (hpart : U ∪ W ∪ Z = n.primeFactors) (hne : U.Nonempty ∨ W.Nonempty) :
    partA n W Z ≠ partB n W Z := by
  have hU_sub : U ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_left Finset.subset_union_left
  have hW_sub : W ⊆ n.primeFactors := by
    rw [← hpart]
    exact subset_trans Finset.subset_union_right Finset.subset_union_left
  have hZ_sub : Z ⊆ n.primeFactors := by
    rw [← hpart]
    exact Finset.subset_union_right
  by_cases hWne : W.Nonempty
  · obtain ⟨p₀, hp₀W⟩ := hWne
    obtain ⟨_, hp₀_odd, _, _⟩ := odd_mem_primeFactors hodd hperf (hW_sub hp₀W)
    have h2_pred : 2 ∣ p₀ - 1 := by
      have := Nat.odd_iff.mp hp₀_odd
      omega
    have h2_prod : 2 ∣ ∏ p ∈ W, (p - 1) := dvd_trans h2_pred (Finset.dvd_prod_of_mem _ hp₀W)
    have h4_B : 4 ∣ partB n W Z := by
      unfold partB
      rcases h2_prod with ⟨k, hk⟩
      refine ⟨(∏ p ∈ Z, p ^ n.factorization p) * k, ?_⟩
      rw [hk]
      ring
    have h4_not_A : ¬ (4 ∣ partA n W Z) := by
      intro h4A
      unfold partA at h4A
      have hprodW_odd : Odd (∏ p ∈ W, p) :=
        odd_finset_prod W id fun p hp ↦ (odd_mem_primeFactors hodd hperf (hW_sub hp)).2.1
      have hcop4 : Nat.Coprime 4 (∏ p ∈ W, p) := by
        simpa only [show (4 : ℕ) = 2 ^ 2 by rfl] using hprodW_odd.coprime_two_left.pow_left 2
      have h4_Z : 4 ∣ ∏ p ∈ Z, σ 1 (p ^ n.factorization p) :=
        hcop4.dvd_of_dvd_mul_right h4A
      have hZ_dvd_2n : (∏ p ∈ Z, σ 1 (p ^ n.factorization p)) ∣ 2 * n := by
        rw [← sigma_one_eq_two_mul_of_perfect hperf, sigma_one_eq_prod_primeFactors hperf.2.ne']
        exact Finset.prod_dvd_prod_of_subset Z n.primeFactors _ hZ_sub
      have h4_2n : 4 ∣ 2 * n := dvd_trans h4_Z hZ_dvd_2n
      rcases h4_2n with ⟨k, hk⟩
      have hev : Even n := ⟨k, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    intro heq
    rw [heq] at h4_not_A
    exact h4_not_A h4_B
  · have hW_emp : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hWne
    subst hW_emp
    have hUne : U.Nonempty := hne.resolve_right hWne
    have hid := partition_ratio_identity hperf hUW hUZ hWZ hpart
    simp only [Finset.prod_empty, mul_one] at hid
    have hprod_lt : ∏ p ∈ U, p ^ n.factorization p < ∏ p ∈ U, σ 1 (p ^ n.factorization p) := by
      refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) hUne
      · exact pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
      · obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hU_sub hp)
        exact self_lt_sigma_prime_pow hp_prime he1
    have hA_pos : 0 < partA n ∅ Z := partA_pos hodd hperf hW_sub hZ_sub
    intro heq
    rw [heq] at hid hA_pos
    have hlt := Nat.mul_lt_mul_of_pos_left hprod_lt hA_pos
    omega

private theorem nielsen_outer_induction {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    ∀ m : ℕ, ∀ U W Z : Finset ℕ,
      Disjoint U W → Disjoint U Z → Disjoint W Z →
      U ∪ W ∪ Z = n.primeFactors →
      2 * U.card + W.card = m →
      2 * n ≤ (min (partA n W Z) (partB n W Z) + 1) ^ (2 ^ m) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro U W Z hUW hUZ hWZ hpart hm
    have hn0 : n ≠ 0 := hperf.2.ne'
    have hU_sub : U ⊆ n.primeFactors := by
      rw [← hpart]
      exact subset_trans Finset.subset_union_left Finset.subset_union_left
    have hW_sub : W ⊆ n.primeFactors := by
      rw [← hpart]
      exact subset_trans Finset.subset_union_right Finset.subset_union_left
    have hZ_sub : Z ⊆ n.primeFactors := by
      rw [← hpart]
      exact Finset.subset_union_right
    by_cases hm0 : m = 0
    · subst hm0
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (by omega)
      have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
      have hZ_eq : Z = n.primeFactors := by
        simpa only [hU0, hW0, Finset.empty_union] using hpart
      have hA_eq : partA n W Z = 2 * n := by
        unfold partA
        rw [hW0, Finset.prod_empty, mul_one, hZ_eq, ← sigma_one_eq_prod_primeFactors hn0,
          sigma_one_eq_two_mul_of_perfect hperf]
      have hB_eq : partB n W Z = 2 * n := by
        unfold partB
        rw [hW0, Finset.prod_empty, mul_one, hZ_eq, prod_pow_primeFactors_eq hn0]
      rw [hA_eq, hB_eq, min_self, pow_zero, pow_one]
      omega
    · have hne : U.Nonempty ∨ W.Nonempty := by
        rcases U.eq_empty_or_nonempty with rfl | hU
        · rcases W.eq_empty_or_nonempty with rfl | hW
          · simp only [Finset.card_empty, mul_zero, add_zero] at hm; omega
          · exact Or.inr hW
        · exact Or.inl hU
      have hAneB : partA n W Z ≠ partB n W Z :=
        partition_A_ne_B hodd hperf hUW hUZ hWZ hpart hne
      have hA_pos : 1 ≤ partA n W Z := partA_pos hodd hperf hW_sub hZ_sub
      have hB_pos : 1 ≤ partB n W Z := partB_pos hW_sub hZ_sub
      have hid := partition_ratio_identity hperf hUW hUZ hWZ hpart
      rcases lt_or_gt_of_ne hAneB with hAltB | hBltA
      · -- Branche 1 : partA < partB
        rw [min_eq_left (le_of_lt hAltB)]
        have hU_ineq : partB n W Z * (∏ p ∈ U, (p - 1)) ≤ partA n W Z * (∏ p ∈ U, p) := by
          have h1 : (∏ p ∈ U, (p - 1)) * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) ≤
              (∏ p ∈ U, p) * (∏ p ∈ U, p ^ n.factorization p) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
            have hgeom := pred_mul_sigma_prime_pow (Nat.prime_of_mem_primeFactors (hU_sub hp))
              (n.factorization p)
            rw [pow_succ'] at hgeom
            omega
          have h2 : ∏ p ∈ W, (p ^ (n.factorization p + 1) - 1) ≤
              ∏ p ∈ W, p ^ (n.factorization p + 1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.sub_le _ 1
          have hden_pos : 0 < (∏ p ∈ U, p ^ n.factorization p) *
              (∏ p ∈ W, p ^ (n.factorization p + 1)) := by
            refine Nat.mul_pos (Finset.prod_pos fun p hp ↦ ?_) (Finset.prod_pos fun p hp ↦ ?_)
            · exact pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
            · exact pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hp)).pos _
          have hmul :
              (partB n W Z * (∏ p ∈ U, (p - 1))) *
                  ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) ≤
                (partA n W Z * (∏ p ∈ U, p)) *
                  ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) := by
            calc
              (partB n W Z * (∏ p ∈ U, (p - 1))) *
                  ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1)))
                = (∏ p ∈ U, (p - 1)) * (partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                    (∏ p ∈ W, p ^ (n.factorization p + 1))) := by ring
              _ = (∏ p ∈ U, (p - 1)) * (partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
                    (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) := by rw [← hid]
              _ = partA n W Z *
                    (((∏ p ∈ U, (p - 1)) * (∏ p ∈ U, σ 1 (p ^ n.factorization p))) *
                      (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) := by ring
              _ ≤ partA n W Z *
                    (((∏ p ∈ U, p) * (∏ p ∈ U, p ^ n.factorization p)) *
                      (∏ p ∈ W, p ^ (n.factorization p + 1))) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
              _ = (partA n W Z * (∏ p ∈ U, p)) *
                    ((∏ p ∈ U, p ^ n.factorization p) * (∏ p ∈ W, p ^ (n.factorization p + 1))) := by
                  ring
          exact Nat.le_of_mul_le_mul_right hmul hden_pos
        let l : List ℕ := U.sort (· ≤ ·)
        have hl_nodup : l.Nodup := Finset.sort_nodup U (· ≤ ·)
        have hl_len : l.length = U.card := Finset.length_sort (· ≤ ·)
        have hl_sort : l.Pairwise (· ≤ ·) := Finset.pairwise_sort U (· ≤ ·)
        have hl_toFinset : l.toFinset = U := Finset.sort_toFinset U (· ≤ ·)
        have hl_ge2 : ∀ p ∈ l, 2 ≤ p := fun p hp ↦ by
          have hpU : p ∈ U := (Finset.mem_sort (r := (· ≤ ·))).mp hp
          exact (Nat.prime_of_mem_primeFactors (hU_sub hpU)).two_le
        have hl_prod : l.prod = ∏ p ∈ U, p := by
          have h := List.prod_toFinset (f := id) hl_nodup
          rw [hl_toFinset, List.map_id] at h
          exact h.symm
        have hl_pred : (l.map (· - 1)).prod = ∏ p ∈ U, (p - 1) := by
          have h := List.prod_toFinset (f := fun x : ℕ ↦ x - 1) hl_nodup
          rw [hl_toFinset] at h
          exact h.symm
        rw [← hl_pred, ← hl_prod] at hU_ineq
        obtain ⟨r, hr1, hrl, hr_le, hr_prev⟩ :=
          exists_minimal_prefix (l := l) (A := partA n W Z) (B := partB n W Z) hAltB hU_ineq
        let l₁ := l.take r
        have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take]; omega
        have hl₁_nodup : l₁.Nodup := hl_nodup.sublist (List.take_sublist r l)
        have hl₁_ge2 : ∀ p ∈ l₁, 2 ≤ p := fun p hp ↦ hl_ge2 p (List.mem_of_mem_take hp)
        have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hl_sort r
        have hl₁_prev : partA n W Z * (l₁.take (r - 1)).prod <
            partB n W Z * ((l₁.take (r - 1)).map (· - 1)).prod := by
          have : l₁.take (r - 1) = l.take (r - 1) := by
            dsimp only [l₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
          rwa [this]
        have hbound := nielsen_prod_bound r hr1 l₁ (partA n W Z) (partB n W Z)
          hl₁_len hl₁_ge2 hl₁_sort hA_pos hAltB hr_le hl₁_prev
        let S : Finset ℕ := l₁.toFinset
        have hS_card : S.card = r := by
          dsimp only [S]
          rw [List.toFinset_card_of_nodup hl₁_nodup, hl₁_len]
        have hS_sub_U : S ⊆ U := by
          intro p hp
          rw [List.mem_toFinset] at hp
          exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hp)
        have hS_prod : ∏ p ∈ S, p = l₁.prod := by
          have h := List.prod_toFinset (f := id) hl₁_nodup
          rw [List.map_id] at h
          exact h
        let U' := U \ S
        let W' := W ∪ S
        have hSW : Disjoint S W := Finset.disjoint_of_subset_left hS_sub_U hUW
        have hSZ : Disjoint S Z := Finset.disjoint_of_subset_left hS_sub_U hUZ
        have hU'W' : Disjoint U' W' := by
          refine Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩
          exact Finset.disjoint_of_subset_left Finset.sdiff_subset hUW
        have hU'Z : Disjoint U' Z := Finset.disjoint_of_subset_left Finset.sdiff_subset hUZ
        have hW'Z : Disjoint W' Z := Finset.disjoint_union_left.mpr ⟨hWZ, hSZ⟩
        have hpart' : U' ∪ W' ∪ Z = n.primeFactors := by
          rw [← hpart]
          have h1 : (U \ S) ∪ (W ∪ S) = U ∪ W := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨hxU, _⟩ | hxW | hxS)
              · exact Or.inl hxU
              · exact Or.inr hxW
              · exact Or.inl (hS_sub_U hxS)
            · rintro (hxU | hxW)
              · by_cases hxS : x ∈ S
                · exact Or.inr (Or.inr hxS)
                · exact Or.inl ⟨hxU, hxS⟩
              · exact Or.inr (Or.inl hxW)
          dsimp only [U', W']
          rw [h1]
        have hm' : 2 * U'.card + W'.card = m - r := by
          have hUc : U'.card = U.card - r := by
            dsimp only [U']
            rw [Finset.card_sdiff_of_subset hS_sub_U, hS_card]
          have hWc : W'.card = W.card + r := by
            dsimp only [W']
            rw [Finset.card_union_of_disjoint hSW.symm, hS_card]
          have hrU : r ≤ U.card := by omega
          omega
        have hA'_eq : partA n W' Z = partA n W Z * l₁.prod := by
          unfold partA
          dsimp only [W']
          rw [Finset.prod_union hSW.symm, hS_prod]
          ring
        have hmin_le : min (partA n W' Z) (partB n W' Z) + 1 ≤ (partA n W Z + 1) ^ (2 ^ r) := by
          have h1 : min (partA n W' Z) (partB n W' Z) ≤ partA n W' Z := min_le_left _ _
          have hpow1 : 1 ≤ (partA n W Z + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
          rw [hA'_eq] at h1
          omega
        have hih := ih (m - r) (by omega) U' W' Z hU'W' hU'Z hW'Z hpart' hm'
        have hr_le_m : r ≤ m := by omega
        calc
          2 * n ≤ (min (partA n W' Z) (partB n W' Z) + 1) ^ (2 ^ (m - r)) := hih
          _ ≤ ((partA n W Z + 1) ^ (2 ^ r)) ^ (2 ^ (m - r)) := Nat.pow_le_pow_left hmin_le _
          _ = (partA n W Z + 1) ^ (2 ^ r * 2 ^ (m - r)) := (pow_mul _ _ _).symm
          _ = (partA n W Z + 1) ^ (2 ^ m) := by
              rw [← pow_add, Nat.add_sub_of_le hr_le_m]
      · -- Branche 2 : partB < partA
        rw [min_eq_right (le_of_lt hBltA)]
        let f : ℕ → ℕ := fun p ↦ p ^ (n.factorization p + 1)
        have hW_ineq : partA n W Z * (∏ p ∈ W, (f p - 1)) ≤ partB n W Z * (∏ p ∈ W, f p) := by
          have h1 : ∏ p ∈ U, p ^ n.factorization p ≤ ∏ p ∈ U, σ 1 (p ^ n.factorization p) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦ ?_
            obtain ⟨hp_prime, _, _, he1⟩ := odd_mem_primeFactors hodd hperf (hU_sub hp)
            exact le_of_lt (self_lt_sigma_prime_pow hp_prime he1)
          have hU_pos : 0 < ∏ p ∈ U, p ^ n.factorization p :=
            Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (hU_sub hp)).pos _
          have hmul :
              (partA n W Z * (∏ p ∈ W, (f p - 1))) * (∏ p ∈ U, p ^ n.factorization p) ≤
                (partB n W Z * (∏ p ∈ W, f p)) * (∏ p ∈ U, p ^ n.factorization p) := by
            dsimp only [f]
            calc
              (partA n W Z * (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1))) *
                  (∏ p ∈ U, p ^ n.factorization p)
                = partA n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                    (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) := by ring
              _ ≤ partA n W Z * (∏ p ∈ U, σ 1 (p ^ n.factorization p)) *
                    (∏ p ∈ W, (p ^ (n.factorization p + 1) - 1)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
              _ = partB n W Z * (∏ p ∈ U, p ^ n.factorization p) *
                    (∏ p ∈ W, p ^ (n.factorization p + 1)) := hid
              _ = (partB n W Z * (∏ p ∈ W, p ^ (n.factorization p + 1))) *
                    (∏ p ∈ U, p ^ n.factorization p) := by ring
          exact Nat.le_of_mul_le_mul_right hmul hU_pos
        let leF : ℕ → ℕ → Bool := fun p q ↦ decide (f p ≤ f q)
        let wList : List ℕ := W.toList.mergeSort leF
        have hperm : wList.Perm W.toList := List.mergeSort_perm W.toList leF
        have hw_nodup : wList.Nodup := hperm.nodup_iff.mpr W.nodup_toList
        have hw_len : wList.length = W.card := by rw [hperm.length_eq, Finset.length_toList]
        have hw_mem : ∀ p, p ∈ wList ↔ p ∈ W := fun p ↦ by rw [hperm.mem_iff, Finset.mem_toList]
        have hw_toFinset : wList.toFinset = W := by
          ext p
          rw [List.mem_toFinset, hw_mem]
        have hw_pair : wList.Pairwise (fun p q ↦ f p ≤ f q) := by
          have h := List.pairwise_mergeSort (le := leF)
            (fun a b c hab hbc ↦ by
              dsimp only [leF] at hab hbc ⊢
              exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
            (fun a b ↦ by
              dsimp only [leF]
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              exact le_total (f a) (f b))
            W.toList
          exact h.imp fun hxy ↦ of_decide_eq_true hxy
        let l : List ℕ := wList.map f
        have hl_len : l.length = W.card := by dsimp only [l]; rw [List.length_map, hw_len]
        have hl_sort : l.Pairwise (· ≤ ·) := List.pairwise_map.mpr hw_pair
        have hl_ge2 : ∀ x ∈ l, 2 ≤ x := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨p, hpW, rfl⟩
          have hp_mem : p ∈ n.primeFactors := hW_sub ((hw_mem p).mp hpW)
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp_mem).two_le
          dsimp only [f]
          calc
            2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (n.factorization p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hl_prod : l.prod = ∏ p ∈ W, f p := by
          have h := List.prod_toFinset f hw_nodup
          rw [hw_toFinset] at h
          exact h.symm
        have hl_pred : (l.map (· - 1)).prod = ∏ p ∈ W, (f p - 1) := by
          have h := List.prod_toFinset (fun p ↦ f p - 1) hw_nodup
          rw [hw_toFinset] at h
          dsimp only [l]
          rw [List.map_map]
          exact h.symm
        rw [← hl_pred, ← hl_prod] at hW_ineq
        obtain ⟨r, hr1, hrl, hr_le, hr_prev⟩ :=
          exists_minimal_prefix (l := l) (A := partB n W Z) (B := partA n W Z) hBltA hW_ineq
        let l₁ := l.take r
        have hl₁_len : l₁.length = r := by dsimp only [l₁]; rw [List.length_take]; omega
        have hl₁_ge2 : ∀ x ∈ l₁, 2 ≤ x := fun x hx ↦ hl_ge2 x (List.mem_of_mem_take hx)
        have hl₁_sort : l₁.Pairwise (· ≤ ·) := pairwise_take hl_sort r
        have hl₁_prev : partB n W Z * (l₁.take (r - 1)).prod <
            partA n W Z * ((l₁.take (r - 1)).map (· - 1)).prod := by
          have : l₁.take (r - 1) = l.take (r - 1) := by
            dsimp only [l₁]; rw [List.take_take, Nat.min_eq_left (by omega)]
          rwa [this]
        have hbound := nielsen_prod_bound r hr1 l₁ (partB n W Z) (partA n W Z)
          hl₁_len hl₁_ge2 hl₁_sort hB_pos hBltA hr_le hl₁_prev
        let w₁ := wList.take r
        have hw₁_len : w₁.length = r := by
          dsimp only [w₁]; rw [List.length_take, hw_len]; omega
        have hw₁_nodup : w₁.Nodup := hw_nodup.sublist (List.take_sublist r wList)
        have hl₁_eq : l₁ = w₁.map f := by dsimp only [l₁, l, w₁]; rw [List.map_take]
        let S : Finset ℕ := w₁.toFinset
        have hS_card : S.card = r := by
          dsimp only [S]
          rw [List.toFinset_card_of_nodup hw₁_nodup, hw₁_len]
        have hS_sub_W : S ⊆ W := by
          intro p hp
          rw [List.mem_toFinset] at hp
          exact (hw_mem p).mp (List.mem_of_mem_take hp)
        have hS_prod : ∏ p ∈ S, f p = l₁.prod := by
          rw [hl₁_eq]
          exact List.prod_toFinset f hw₁_nodup
        let W' := W \ S
        let Z' := Z ∪ S
        have hSU : Disjoint S U := Finset.disjoint_of_subset_left hS_sub_W hUW.symm
        have hSZ : Disjoint S Z := Finset.disjoint_of_subset_left hS_sub_W hWZ
        have hUW' : Disjoint U W' := Finset.disjoint_of_subset_right Finset.sdiff_subset hUW
        have hUZ' : Disjoint U Z' := Finset.disjoint_union_right.mpr ⟨hUZ, hSU.symm⟩
        have hW'Z' : Disjoint W' Z' := by
          refine Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩
          exact Finset.disjoint_of_subset_left Finset.sdiff_subset hWZ
        have hpart' : U ∪ W' ∪ Z' = n.primeFactors := by
          rw [← hpart]
          have h1 : (W \ S) ∪ (Z ∪ S) = W ∪ Z := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (⟨hxW, _⟩ | hxZ | hxS)
              · exact Or.inl hxW
              · exact Or.inr hxZ
              · exact Or.inl (hS_sub_W hxS)
            · rintro (hxW | hxZ)
              · by_cases hxS : x ∈ S
                · exact Or.inr (Or.inr hxS)
                · exact Or.inl ⟨hxW, hxS⟩
              · exact Or.inr (Or.inl hxZ)
          dsimp only [W', Z']
          rw [Finset.union_assoc, h1, ← Finset.union_assoc]
        have hm' : 2 * U.card + W'.card = m - r := by
          have hWc : W'.card = W.card - r := by
            dsimp only [W']
            rw [Finset.card_sdiff_of_subset hS_sub_W, hS_card]
          have hrW : r ≤ W.card := by omega
          omega
        have hB'_le : partB n W' Z' ≤ partB n W Z * l₁.prod := by
          have hW_split : ∏ p ∈ W, (p - 1) =
              (∏ p ∈ W', (p - 1)) * (∏ p ∈ S, (p - 1)) := by
            dsimp only [W']
            rw [Finset.prod_sdiff hS_sub_W]
          have hS_pow_split : ∏ p ∈ S, f p =
              (∏ p ∈ S, p) * (∏ p ∈ S, p ^ n.factorization p) := by
            dsimp only [f]
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun p _ ↦ pow_succ' p _
          have hD_pos : 1 ≤ (∏ p ∈ S, p) * (∏ p ∈ S, (p - 1)) := by
            refine Nat.mul_pos (Finset.prod_pos fun p hp ↦ ?_) (Finset.prod_pos fun p hp ↦ ?_)
            · exact (Nat.prime_of_mem_primeFactors (hW_sub (hS_sub_W hp))).pos
            · have := (Nat.prime_of_mem_primeFactors (hW_sub (hS_sub_W hp))).two_le
              omega
          have hB_mul : partB n W Z * l₁.prod =
              partB n W' Z' * ((∏ p ∈ S, p) * (∏ p ∈ S, (p - 1))) := by
            unfold partB
            dsimp only [Z']
            rw [← hS_prod, hW_split, hS_pow_split, Finset.prod_union hSZ.symm]
            ring
          calc
            partB n W' Z' = partB n W' Z' * 1 := (mul_one _).symm
            _ ≤ partB n W' Z' * ((∏ p ∈ S, p) * (∏ p ∈ S, (p - 1))) :=
                Nat.mul_le_mul_left _ hD_pos
            _ = partB n W Z * l₁.prod := hB_mul.symm
        have hmin_le : min (partA n W' Z') (partB n W' Z') + 1 ≤ (partB n W Z + 1) ^ (2 ^ r) := by
          have h1 : min (partA n W' Z') (partB n W' Z') ≤ partB n W' Z' := min_le_right _ _
          have hpow1 : 1 ≤ (partB n W Z + 1) ^ (2 ^ (r - 1)) := Nat.one_le_pow _ _ (by omega)
          omega
        have hih := ih (m - r) (by omega) U W' Z' hUW' hUZ' hW'Z' hpart' hm'
        have hr_le_m : r ≤ m := by omega
        calc
          2 * n ≤ (min (partA n W' Z') (partB n W' Z') + 1) ^ (2 ^ (m - r)) := hih
          _ ≤ ((partB n W Z + 1) ^ (2 ^ r)) ^ (2 ^ (m - r)) := Nat.pow_le_pow_left hmin_le _
          _ = (partB n W Z + 1) ^ (2 ^ r * 2 ^ (m - r)) := (pow_mul _ _ _).symm
          _ = (partB n W Z + 1) ^ (2 ^ m) := by
              rw [← pow_add, Nat.add_sub_of_le hr_le_m]

/-- **Théorème de Nielsen (2003)** : tout nombre parfait impair `n` vérifie
`n < 2 ^ (4 ^ ω(n))`. -/
theorem nielsen_upper_bound : NielsenUpperBoundStmt := by
  intro n hodd hperf
  have hbound := nielsen_outer_induction hodd hperf (2 * omega n) n.primeFactors ∅ ∅
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_left _)
    (by simp only [Finset.union_empty])
    (by simp only [Finset.card_empty, add_zero, omega])
  have hA1 : partA n ∅ ∅ = 1 := by simp only [partA, Finset.prod_empty, mul_one]
  have hB2 : partB n ∅ ∅ = 2 := by simp only [partB, Finset.prod_empty, mul_one]
  rw [hA1, hB2, show min 1 2 = 1 by decide, show (1 : ℕ) + 1 = 2 by rfl] at hbound
  have h4 : 2 ^ (2 * omega n) = 4 ^ omega n := by
    rw [pow_mul]
    norm_num
  rw [h4] at hbound
  have hpos : 0 < n := hperf.2
  omega

/-- Décharge automatique de `AssumeNielsenUpperBound`. -/
instance : AssumeNielsenUpperBound := ⟨nielsen_upper_bound⟩

end Assumptions.Proofs
