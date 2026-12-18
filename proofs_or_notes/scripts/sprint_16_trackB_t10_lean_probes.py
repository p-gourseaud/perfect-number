#!/usr/bin/env python3
"""
Sprint 16 — Track B (T10 : LockCOmegaTwoComplete.lean)
Sondes Lean v4.37.0 lecture seule (`lake env lean --stdin -DwarningAsError=true`) :
  - Sonde A : Validation du header `module` + visibilité & signatures exactes des théorèmes amont.
  - Sonde B : Compilation réelle sans `sorry` + `#print axioms` de `goormaghtigh_prime_abc_bound`.
  - Sonde C : Compilation réelle sans `sorry` + `#print axioms` de `s2_small_w_prime_abc_bound`
              (cœur S2 Cas 1 sur `q₀^5 + (q₀ - 2) = 2(q₀ - 1) P.v^2`).
"""

import subprocess
import sys
import time

HEADER = """module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockCOmegaTwoDeep
public import Strategy.Proofs.AssemblyStatusV3
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma
"""


def run_lean_probe(name: str, code: str, warn_as_error: bool = True) -> tuple[int, float, str, str]:
    cmd = ["lake", "env", "lean", "--stdin"]
    if warn_as_error:
        cmd.append("-DwarningAsError=true")
    t0 = time.monotonic()
    proc = subprocess.run(cmd, input=code, text=True, capture_output=True)
    dt = time.monotonic() - t0
    return proc.returncode, dt, proc.stdout, proc.stderr


def sonde_a() -> bool:
    print("=" * 88)
    print("SONDE A — Visibilité d'imports & signatures exactes (T10 : LockCOmegaTwoComplete)")
    print("=" * 88)

    # A1: Clean header with -DwarningAsError=true
    code_clean = HEADER + "\npublic section\nprivate theorem _probe_t10_header_ok : True := trivial\nend\n"
    rc_h, dt_h, out_h, err_h = run_lean_probe("sonde_a_header", code_clean, warn_as_error=True)
    print(f"[A1 Header clean (-DwarningAsError=true)] rc={rc_h}, time={dt_h:.2f}s")
    if out_h.strip():
        print("  stdout:", out_h.strip())
    if err_h.strip():
        print("  stderr:", err_h.strip())

    # A2: Public upstream theorems required by T10
    public_symbols = [
        "alpha_one_omega_two_generator_collapse",
        "alpha_one_omega_two_survivor_s1_structure",
        "alpha_one_omega_two_survivor_s2_structure",
        "alpha_one_omega_two_radical_bound_or_s1_s2",
        "nagell_ljunggren_sigma_abc_bound",
        "IsLockCOmegaTwoSurvivorS1S2",
        "no_odd_perfect_of_effective_abc_and_lock_c_omega2_deep",
        "sq_sigma_three_pow_even_iff",
        "no_sq_sigma_prime_pow_even_of_prime_ge_five",
        "baker_explicit_abc_imp_effective_abc",
        "effective_abc_of_nterm_abc",
        # Auxiliary helpers useful for T10 proofs
        "one_add_pred_mul_sigma_one_prime_pow",
        "sigma_one_prime_pow",
        "radical_le_of_primeFactors_dvd",
        "radical_mul_le",
        "radical_pow_le",
        "radical_dvd_self",
        "bounded_radical_index_odd_perfect_effective_bound",
        "descartesSpoof_lock_c_omega_two_deep_filter",
    ]
    checks = "\n".join(f"#check @{s}" for s in public_symbols)
    rc_s, dt_s, out_s, err_s = run_lean_probe("sonde_a_sigs", HEADER + "\n" + checks + "\n", warn_as_error=True)
    print(f"\n[A2 Batch #check ({len(public_symbols)} symboles publics)] rc={rc_s}, time={dt_s:.2f}s")
    if err_s.strip():
        print("  stderr:\n" + err_s.strip())
    for line in out_s.splitlines():
        print(" ", line)

    # A3: Explicitly verify visibility of three_lt_K_one_twentyfourth / _lc2
    print("\n[A3 Test ciblé visibilité `three_lt_K_one_twentyfourth` / `_lc2`]")
    for sym in ("three_lt_K_one_twentyfourth", "three_lt_K_one_twentyfourth_lc2"):
        rc_q, dt_q, out_q, err_q = run_lean_probe(f"sonde_a_{sym}", HEADER + f"\n#check @{sym}\n", warn_as_error=True)
        status = "PUBLIC OK" if rc_q == 0 else "NON PUBLIC / INTROUVABLE"
        msg = (out_q.strip() or err_q.strip()).splitlines()[0] if (out_q.strip() or err_q.strip()) else ""
        print(f"  - {sym}: {status} (rc={rc_q}, {dt_q:.2f}s) -> {msg}")

    return rc_h == 0 and rc_s == 0


def sonde_b() -> bool:
    print("\n" + "=" * 88)
    print("SONDE B — Compilation réelle sans `sorry` de `goormaghtigh_prime_abc_bound` + `#print axioms`")
    print("=" * 88)

    code_b = HEADER + """
public section

theorem goormaghtigh_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {r₁ r₂ n₁ n₂ q₁ : ℕ} (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hr₁_ge3 : 3 ≤ r₁) (hr₂_ge3 : 3 ≤ r₂)
    (hn₂ : 7 ≤ n₂) (hn₁ : 11 ≤ n₁) (hn_lt : n₂ < n₁)
    (hσ₁ : σ 1 (r₁ ^ (n₁ - 1)) = q₁) (hσ₂ : σ 1 (r₂ ^ (n₂ - 1)) = q₁) :
    r₁ < r₂ ∧ ((q₁ : ℝ) ^ 13 < K (1 / 24) ^ 48) := by
  have _ := hr₂_ge3
  have hpow_lt_sigma : ∀ {r k : ℕ}, r.Prime → 1 ≤ k → r ^ k < σ 1 (r ^ k) := by
    intro r k hr hk
    rw [sigma_one_prime_pow hr, Finset.sum_range_succ]
    have hs : 0 < ∑ i ∈ Finset.range k, r ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr hk⟩
    omega
  -- 1. Monotonie stricte : n₂ < n₁ et σ(r₁^(n₁-1)) = σ(r₂^(n₂-1)) ⟹ r₁ < r₂
  have hr_lt : r₁ < r₂ := by
    by_contra hlt
    have hge : r₂ ≤ r₁ := Nat.le_of_not_lt hlt
    have hle_sum : ∑ i ∈ Finset.range n₂, r₂ ^ i ≤ ∑ i ∈ Finset.range n₂, r₁ ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left hge i
    have hlt_sum : ∑ i ∈ Finset.range n₂, r₁ ^ i < ∑ i ∈ Finset.range n₁, r₁ ^ i :=
      Finset.sum_lt_sum_of_subset (Finset.range_mono hn_lt.le)
        (Finset.mem_range.mpr (by omega : n₂ < n₁))
        (Finset.mem_range.not.mpr (by omega : ¬ (n₂ < n₂)))
        (pow_pos hr₁.pos n₂) (fun _ _ _ ↦ Nat.zero_le _)
    have h1 : σ 1 (r₁ ^ (n₁ - 1)) = ∑ i ∈ Finset.range n₁, r₁ ^ i := by
      rw [sigma_one_prime_pow hr₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)]
    have h2 : σ 1 (r₂ ^ (n₂ - 1)) = ∑ i ∈ Finset.range n₂, r₂ ^ i := by
      rw [sigma_one_prime_pow hr₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)]
    omega
  -- 2. Sommes géométriques
  have hgeom₁ : 1 + (r₁ - 1) * q₁ = r₁ ^ n₁ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₁ (n₁ - 1)
    rwa [hσ₁, Nat.sub_add_cancel (by omega : 1 ≤ n₁)] at h
  have hgeom₂ : 1 + (r₂ - 1) * q₁ = r₂ ^ n₂ := by
    have h := one_add_pred_mul_sigma_one_prime_pow hr₂ (n₂ - 1)
    rwa [hσ₂, Nat.sub_add_cancel (by omega : 1 ≤ n₂)] at h
  -- 3. Identité de Goormaghtigh à 3 termes : A + B = C
  set A : ℕ := r₂ ^ n₂ * (r₁ - 1)
  set B : ℕ := r₂ - r₁
  set C : ℕ := r₁ ^ n₁ * (r₂ - 1)
  have hABC_eq : A + B = C := by
    dsimp only [A, B, C]
    rw [← hgeom₁, ← hgeom₂]
    have hsub : (r₁ - 1) + (r₂ - r₁) = r₂ - 1 := by omega
    calc
      (1 + (r₂ - 1) * q₁) * (r₁ - 1) + (r₂ - r₁)
          = ((r₁ - 1) + (r₂ - r₁)) + (r₂ - 1) * (r₁ - 1) * q₁ := by ring
      _ = (r₂ - 1) + (r₂ - 1) * (r₁ - 1) * q₁ := by rw [hsub]
      _ = (1 + (r₁ - 1) * q₁) * (r₂ - 1) := by ring
  have hA_pos : 0 < A := Nat.mul_pos (pow_pos hr₂.pos n₂) (by omega)
  have hB_pos : 0 < B := by dsimp only [B]; omega
  have hC_pos : 0 < C := by omega
  -- 4. Réduction copremière par G = gcd(A, B)
  set G : ℕ := Nat.gcd A B
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
  have hG_dvd_A : G ∣ A := Nat.gcd_dvd_left A B
  have hG_dvd_B : G ∣ B := Nat.gcd_dvd_right A B
  have hG_dvd_C : G ∣ C := hABC_eq ▸ dvd_add hG_dvd_A hG_dvd_B
  set a : ℕ := A / G
  set b : ℕ := B / G
  set c : ℕ := C / G
  have ha_mul : G * a = A := Nat.mul_div_cancel' hG_dvd_A
  have hb_mul : G * b = B := Nat.mul_div_cancel' hG_dvd_B
  have hc_mul : G * c = C := Nat.mul_div_cancel' hG_dvd_C
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hA_pos hG_dvd_A) hG_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hG_dvd_B) hG_pos
  have hab_eq : a + b = c := by
    apply Nat.mul_left_cancel hG_pos
    rw [mul_add, ha_mul, hb_mul, hc_mul, hABC_eq]
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG_pos
  -- 5. Minoration q₁ < c
  have hG_le : G ≤ r₂ - r₁ := Nat.le_of_dvd hB_pos hG_dvd_B
  have hG_lt : G < r₂ - 1 := by omega
  have hq₁_pos : 0 < q₁ := by
    have h1 : 1 ≤ r₁ ^ (n₁ - 1) := Nat.one_le_pow (n₁ - 1) r₁ hr₁.pos
    have h2 : r₁ ^ (n₁ - 1) < q₁ := hσ₁ ▸ hpow_lt_sigma hr₁ (by omega)
    omega
  have hq₁_lt_c : q₁ < c := by
    have hGq_lt_C : G * q₁ < G * c := by
      rw [hc_mul]
      dsimp only [C]
      rw [← hgeom₁]
      have h1 : G * q₁ < (r₂ - 1) * q₁ := Nat.mul_lt_mul_of_pos_right hG_lt hq₁_pos
      have hr1_m1 : 2 ≤ r₁ - 1 := by omega
      have h2 : q₁ < 1 + (r₁ - 1) * q₁ := by nlinarith
      have h3 : (r₂ - 1) * q₁ < (1 + (r₁ - 1) * q₁) * (r₂ - 1) := by
        rw [mul_comm (r₂ - 1) q₁]
        exact Nat.mul_lt_mul_of_pos_right h2 (by omega)
      exact lt_trans h1 h3
    exact Nat.lt_of_mul_lt_mul_left hGq_lt_C
  -- 6. Majoration du radical : rad(a * b * c) < r₁ ^ 2 * r₂ ^ 3
  have habc_dvd_ABC : a * b * c ∣ A * B * C := by
    have ha_dvd : a ∣ A := ⟨G, by rw [mul_comm, ha_mul]⟩
    have hb_dvd : b ∣ B := ⟨G, by rw [mul_comm, hb_mul]⟩
    have hc_dvd : c ∣ C := ⟨G, by rw [mul_comm, hc_mul]⟩
    exact mul_dvd_mul (mul_dvd_mul ha_dvd hb_dvd) hc_dvd
  set R_bnd : ℕ := r₁ * r₂ * (r₁ - 1) * (r₂ - r₁) * (r₂ - 1)
  have hRbnd_pos : 0 < R_bnd := by
    dsimp only [R_bnd]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos) (by omega)) (by omega)) (by omega)
  have hrad_le_Rbnd : radical (a * b * c) ≤ R_bnd := by
    refine radical_le_of_primeFactors_dvd hRbnd_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ A * B * C := dvd_trans (Nat.dvd_of_mem_primeFactors hp) habc_dvd_ABC
    dsimp only [A, B, C, R_bnd] at hp_dvd ⊢
    rcases hp_prime.dvd_mul.mp hp_dvd with hAB | hC
    · rcases hp_prime.dvd_mul.mp hAB with hA | hB
      · rcases hp_prime.dvd_mul.mp hA with hr2p | hr1m
        · have hr2d : p ∣ r₂ := hp_prime.dvd_of_dvd_pow hr2p
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right hr2d _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr1m _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB _) _
    · rcases hp_prime.dvd_mul.mp hC with hr1p | hr2m
      · have hr1d : p ∣ r₁ := hp_prime.dvd_of_dvd_pow hr1p
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left hr1d _) _) _) _
      · exact dvd_mul_of_dvd_right hr2m _
  have hrad_lt : radical (a * b * c) < r₁ ^ 2 * r₂ ^ 3 := by
    have hRbnd_lt : R_bnd < r₁ ^ 2 * r₂ ^ 3 := by
      dsimp only [R_bnd]
      have h1 : r₁ - 1 < r₁ := by omega
      have h2 : r₂ - r₁ < r₂ := by omega
      have h3 : r₂ - 1 < r₂ := by omega
      have h4 : (r₁ - 1) * (r₂ - r₁) < r₁ * r₂ :=
        Nat.mul_lt_mul'' h1 h2
      have h5 : (r₁ - 1) * (r₂ - r₁) * (r₂ - 1) < r₁ * r₂ * r₂ :=
        Nat.mul_lt_mul'' h4 h3
      calc
        r₁ * r₂ * (r₁ - 1) * (r₂ - r₁) * (r₂ - 1)
            = r₁ * r₂ * ((r₁ - 1) * (r₂ - r₁) * (r₂ - 1)) := by ring
        _ < r₁ * r₂ * (r₁ * r₂ * r₂) := Nat.mul_lt_mul_of_pos_left h5 (Nat.mul_pos hr₁.pos hr₂.pos)
        _ = r₁ ^ 2 * r₂ ^ 3 := by ring
    exact lt_of_le_of_lt hrad_le_Rbnd hRbnd_lt
  -- 7. Majoration rad^10 < q₁^7 (car r₁^10 < q₁ et r₂^6 < q₁)
  have hr₁_10 : r₁ ^ 10 < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hr₁.pos (by omega)) (hσ₁ ▸ hpow_lt_sigma hr₁ (by omega))
  have hr₂_6 : r₂ ^ 6 < q₁ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hr₂.pos (by omega)) (hσ₂ ▸ hpow_lt_sigma hr₂ (by omega))
  have hrad10_lt : radical (a * b * c) ^ 10 < q₁ ^ 7 := by
    calc
      radical (a * b * c) ^ 10
          < (r₁ ^ 2 * r₂ ^ 3) ^ 10 := Nat.pow_lt_pow_left hrad_lt (by decide : 10 ≠ 0)
      _ = (r₁ ^ 10) ^ 2 * (r₂ ^ 6) ^ 5 := by ring
      _ < q₁ ^ 2 * q₁ ^ 5 :=
          Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hr₁_10 (by decide : 2 ≠ 0))
            (Nat.pow_lt_pow_left hr₂_6 (by decide : 5 ≠ 0))
      _ = q₁ ^ 7 := by rw [← pow_add]
  -- 8. Application d'abc à ε = 1 / 24 ==> q₁^13 < K(1/24)^48
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a b c ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hq₁_lt_R : (q₁ : ℝ) < K (1 / 24) * (radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24) :=
    lt_trans (Nat.cast_lt.mpr hq₁_lt_c) habc
  have hpow24 := pow_lt_pow_left₀ hq₁_lt_R (Nat.cast_nonneg _) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a * b * c) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a * b * c) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow48 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 2 ≠ 0)
  have hrad10_r : (radical (a * b * c) : ℝ) ^ 10 < (q₁ : ℝ) ^ 7 := by exact_mod_cast hrad10_lt
  have hrad50_r : (radical (a * b * c) : ℝ) ^ 50 < (q₁ : ℝ) ^ 35 := by
    have h := pow_lt_pow_left₀ hrad10_r (by positivity) (by decide : 5 ≠ 0)
    calc
      (radical (a * b * c) : ℝ) ^ 50 = ((radical (a * b * c) : ℝ) ^ 10) ^ 5 := by ring
      _ < ((q₁ : ℝ) ^ 7) ^ 5 := h
      _ = (q₁ : ℝ) ^ 35 := by ring
  have h48_lt : (q₁ : ℝ) ^ 48 < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 := by
    calc
      (q₁ : ℝ) ^ 48 = ((q₁ : ℝ) ^ 24) ^ 2 := by ring
      _ < (K (1 / 24) ^ 24 * (radical (a * b * c) : ℝ) ^ 25) ^ 2 := hpow48
      _ = K (1 / 24) ^ 48 * (radical (a * b * c) : ℝ) ^ 50 := by ring
      _ < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 :=
          mul_lt_mul_of_pos_left hrad50_r (pow_pos hK_pos 48)
  have hq₁_35_pos : (0 : ℝ) < (q₁ : ℝ) ^ 35 := pow_pos (Nat.cast_pos.mpr hq₁_pos) 35
  have h48_split : (q₁ : ℝ) ^ 13 * (q₁ : ℝ) ^ 35 < K (1 / 24) ^ 48 * (q₁ : ℝ) ^ 35 := by
    simpa [← pow_add] using h48_lt
  exact ⟨hr_lt, lt_of_mul_lt_mul_right h48_split hq₁_35_pos.le⟩

end

#print axioms goormaghtigh_prime_abc_bound
"""

    rc, dt, out, err = run_lean_probe("sonde_b_goormaghtigh", code_b, warn_as_error=True)
    print(f"[Sonde B `goormaghtigh_prime_abc_bound` (-DwarningAsError=true)] rc={rc}, time={dt:.2f}s")
    if out.strip():
        print("  stdout:\n" + out.strip())
    if err.strip():
        print("  stderr:\n" + err.strip())
    return rc == 0


def sonde_c() -> bool:
    print("\n" + "=" * 88)
    print("SONDE C — Compilation réelle sans `sorry` de `s2_small_w_prime_abc_bound` + `#print axioms`")
    print("=" * 88)

    code_c = HEADER + """
public section

theorem s2_small_w_prime_abc_bound (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {q₀ v r f : ℕ} (hq₀_odd : Odd q₀) (hq₀_ge3 : 3 ≤ q₀)
    (hv_pos : 0 < v) (h2v2 : 2 * v ^ 2 = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2)
    (hr : r.Prime) (hr3 : 3 ≤ r) (hrf_dvd : r ^ f ∣ v)
    (hq₀_dvd : q₀ ∣ σ 1 (r ^ (2 * f))) (hr4_lt : r ^ 4 < q₀) :
    ((q₀ : ℝ) ^ 5 < ((9 : ℝ) / 4) ^ 25 * K (1 / 24) ^ 96) ∧
    ((q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96) := by
  -- 1. 2 * σ(r^(2f)) < 3 * r^(2f) (car r ≥ 3)
  have h2σ_lt : 2 * σ 1 (r ^ (2 * f)) < 3 * r ^ (2 * f) := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hr (2 * f)
    have hstep : 2 * ((r - 1) * σ 1 (r ^ (2 * f))) < 3 * ((r - 1) * r ^ (2 * f)) := by
      have h1 : (r - 1) * σ 1 (r ^ (2 * f)) < r * r ^ (2 * f) := by
        rw [← pow_succ']
        omega
      have h2 : 2 * r ≤ 3 * (r - 1) := by omega
      calc
        2 * ((r - 1) * σ 1 (r ^ (2 * f)))
            < 2 * (r * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ = (2 * r) * r ^ (2 * f) := by ring
        _ ≤ (3 * (r - 1)) * r ^ (2 * f) := Nat.mul_le_mul_right _ h2
        _ = 3 * ((r - 1) * r ^ (2 * f)) := by ring
    have hre : (r - 1) * (2 * σ 1 (r ^ (2 * f))) < (r - 1) * (3 * r ^ (2 * f)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_left hre
  have hσ_pos : 0 < σ 1 (r ^ (2 * f)) := by
    rw [sigma_one_prime_pow hr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hq₀_le_σ : q₀ ≤ σ 1 (r ^ (2 * f)) := Nat.le_of_dvd hσ_pos hq₀_dvd
  have h2q₀_lt : 2 * q₀ < 3 * r ^ (2 * f) := lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq₀_le_σ) h2σ_lt
  -- 2. r^4 < q₀ force 2 ≤ f, puis 4 * q₀ < 9 * (r^(f - 1))^4
  have hf_ge2 : 2 ≤ f := by
    by_contra hlt2
    have hf_cases : f = 0 ∨ f = 1 := by omega
    rcases hf_cases with rfl | rfl
    · rw [mul_zero, pow_zero] at hq₀_dvd
      have hσ1 : σ 1 1 = 1 := by decide
      rw [hσ1] at hq₀_dvd
      have := Nat.le_of_dvd one_pos hq₀_dvd
      omega
    · have : 2 * r ^ 4 < 3 * r ^ 2 := by
        calc
          2 * r ^ 4 < 2 * q₀ := Nat.mul_lt_mul_of_pos_left hr4_lt (by decide)
          _ < 3 * r ^ 2 := h2q₀_lt
      have hr2_ge9 : 9 ≤ r ^ 2 := by nlinarith
      have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      nlinarith
  have h4q₀_lt : 4 * q₀ < 9 * (r ^ (f - 1)) ^ 4 := by
    have hexp : 2 * f ≤ (f - 1) * 4 := by omega
    have hpow : r ^ (2 * f) ≤ (r ^ (f - 1)) ^ 4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr.pos hexp
    calc
      4 * q₀ = 2 * (2 * q₀) := by ring
      _ < 2 * (3 * r ^ (2 * f)) := Nat.mul_lt_mul_of_pos_left h2q₀_lt (by decide)
      _ = 6 * r ^ (2 * f) := by ring
      _ ≤ 9 * r ^ (2 * f) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ 9 * (r ^ (f - 1)) ^ 4 := Nat.mul_le_mul_left 9 hpow
  -- 3. v < q₀^2 (pour q₀ ≥ 3) et rad(v) * r^(f - 1) ≤ v ==> 4 * rad(v)^4 < 9 * q₀^7
  have hv_lt_q₀2 : v < q₀ ^ 2 := by
    have hsq : v ^ 2 < (q₀ ^ 2) ^ 2 := by
      have hq3 : 3 ≤ q₀ := hq₀_ge3
      have hpoly : q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 4 := by
        have h1 : q₀ ^ 3 + q₀ ^ 2 + q₀ + 2 < q₀ ^ 4 := by
          have : 3 * q₀ ^ 3 ≤ q₀ ^ 4 := by
            calc 3 * q₀ ^ 3 ≤ q₀ * q₀ ^ 3 := Nat.mul_le_mul_right _ hq3
              _ = q₀ ^ 4 := by ring
          have : q₀ ^ 2 + q₀ + 2 < 2 * q₀ ^ 3 := by nlinarith
          omega
        omega
      nlinarith
    nlinarith
  have hrad_v_mul : radical v * r ^ (f - 1) ≤ v := by
    obtain ⟨k, hk⟩ := hrf_dvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk
      omega
    have hrad_le_rk : radical v ≤ r * k := by
      refine radical_le_of_primeFactors_dvd (Nat.mul_pos hr.pos hk_pos) fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ r ^ f * k := hk ▸ Nat.dvd_of_mem_primeFactors hp
      rcases hp_prime.dvd_mul.mp hp_dvd with hrf | hpk
      · exact dvd_mul_of_dvd_left (hp_prime.dvd_of_dvd_pow hrf) k
      · exact dvd_mul_of_dvd_right hpk r
    calc
      radical v * r ^ (f - 1) ≤ (r * k) * r ^ (f - 1) := Nat.mul_le_mul_right _ hrad_le_rk
      _ = (r ^ (f - 1) * r) * k := by ring
      _ = r ^ f * k := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ f)]
      _ = v := hk.symm
  have h4rad_v4 : 4 * radical v ^ 4 < 9 * q₀ ^ 7 := by
    have hrf1_pos : 0 < (r ^ (f - 1)) ^ 4 := pow_pos (pow_pos hr.pos (f - 1)) 4
    have hmul : (4 * radical v ^ 4) * (q₀ * (r ^ (f - 1)) ^ 4) <
        (9 * q₀ ^ 7) * (q₀ * (r ^ (f - 1)) ^ 4) := by
      have hrv4 : radical v ^ 4 * (r ^ (f - 1)) ^ 4 < q₀ ^ 8 := by
        calc
          radical v ^ 4 * (r ^ (f - 1)) ^ 4 = (radical v * r ^ (f - 1)) ^ 4 := by ring
          _ ≤ v ^ 4 := Nat.pow_le_pow_left hrad_v_mul 4
          _ < (q₀ ^ 2) ^ 4 := Nat.pow_lt_pow_left hv_lt_q₀2 (by decide : 4 ≠ 0)
          _ = q₀ ^ 8 := by ring
      calc
        (4 * radical v ^ 4) * (q₀ * (r ^ (f - 1)) ^ 4)
            = (4 * q₀) * (radical v ^ 4 * (r ^ (f - 1)) ^ 4) := by ring
        _ < (9 * (r ^ (f - 1)) ^ 4) * q₀ ^ 8 := Nat.mul_lt_mul'' h4q₀_lt hrv4
        _ = (9 * q₀ ^ 7) * (q₀ * (r ^ (f - 1)) ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- 4. Triplet abc copremier : q₀^5 + (q₀ - 2) = 2 * (q₀ - 1) * v^2
  set a_abc : ℕ := q₀ ^ 5
  set b_abc : ℕ := q₀ - 2
  set c_abc : ℕ := 2 * (q₀ - 1) * v ^ 2
  have ha_pos : 0 < a_abc := pow_pos (by omega) 5
  have hb_pos : 0 < b_abc := by dsimp only [b_abc]; omega
  have hab_eq : a_abc + b_abc = c_abc := by
    dsimp only [a_abc, b_abc, c_abc]
    have hmul : 2 * (q₀ - 1) * v ^ 2 = (q₀ - 1) * (2 * v ^ 2) := by ring
    rw [hmul, h2v2]
    zify [show 1 ≤ q₀ by omega, show 2 ≤ q₀ by omega]
    ring
  have hcop : Nat.Coprime a_abc b_abc := by
    dsimp only [a_abc, b_abc]
    refine Nat.Coprime.pow_left 5 ?_
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set g := Nat.gcd q₀ (q₀ - 2)
    have hp : g.minFac.Prime := Nat.minFac_prime hne1
    have hd1 : g.minFac ∣ q₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hd2 : g.minFac ∣ q₀ - 2 := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hd_sub : g.minFac ∣ 2 := by
      have hadd : (q₀ - 2) + 2 = q₀ := by omega
      exact (Nat.dvd_add_right hd2).mp (hadd ▸ hd1)
    have h2 : g.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd_sub
    have heven : 2 ∣ q₀ := h2 ▸ hd1
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- 5. rad(a_abc * b_abc * c_abc) < q₀^3 * rad(v) ==> 4 * rad^4 < 9 * q₀^19
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by
    rcases hq₀_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hrad_v_pos : 0 < radical v := (radical_dvd_self hv_pos.ne').2
  have hrad_abc_le : radical (a_abc * b_abc * c_abc) ≤ q₀ * (q₀ - 2) * (q₀ - 1) * radical v := by
    have hB_pos : 0 < q₀ * (q₀ - 2) * (q₀ - 1) * radical v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hrad_v_pos
    refine radical_le_of_primeFactors_dvd hB_pos fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ a_abc * b_abc * c_abc := Nat.dvd_of_mem_primeFactors hp
    dsimp only [a_abc, b_abc, c_abc] at hp_dvd
    rcases hp_prime.dvd_mul.mp hp_dvd with hab | hc
    · rcases hp_prime.dvd_mul.mp hab with ha | hb
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hp_prime.dvd_of_dvd_pow ha) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) _
    · rcases hp_prime.dvd_mul.mp hc with h2qm1 | hv2
      · rcases hp_prime.dvd_mul.mp h2qm1 with hp2 | hqm1
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hp2 h2_dvd_qm1) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqm1 _) _
      · have hpv : p ∣ v := hp_prime.dvd_of_dvd_pow hv2
        have hmem_v : p ∈ v.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpv, hv_pos.ne'⟩
        have hp_rad : p ∣ radical v := Finset.dvd_prod_of_mem id hmem_v
        exact dvd_mul_of_dvd_right hp_rad _
  have hrad_abc_lt : radical (a_abc * b_abc * c_abc) < q₀ ^ 3 * radical v := by
    have h1 : q₀ * (q₀ - 2) * (q₀ - 1) < q₀ ^ 3 := by
      have hlt1 : q₀ - 2 < q₀ := by omega
      have hlt2 : q₀ - 1 < q₀ := by omega
      have hmul1 : (q₀ - 2) * (q₀ - 1) < q₀ * q₀ := Nat.mul_lt_mul'' hlt1 hlt2
      calc
        q₀ * (q₀ - 2) * (q₀ - 1) = q₀ * ((q₀ - 2) * (q₀ - 1)) := by ring
        _ < q₀ * (q₀ * q₀) := Nat.mul_lt_mul_of_pos_left hmul1 (by omega)
        _ = q₀ ^ 3 := by ring
    exact lt_of_le_of_lt hrad_abc_le (Nat.mul_lt_mul_of_pos_right h1 hrad_v_pos)
  have h4rad_abc4 : 4 * radical (a_abc * b_abc * c_abc) ^ 4 < 9 * q₀ ^ 19 := by
    calc
      4 * radical (a_abc * b_abc * c_abc) ^ 4
          < 4 * (q₀ ^ 3 * radical v) ^ 4 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hrad_abc_lt (by decide : 4 ≠ 0)) (by decide)
      _ = q₀ ^ 12 * (4 * radical v ^ 4) := by ring
      _ < q₀ ^ 12 * (9 * q₀ ^ 7) := Nat.mul_lt_mul_of_pos_left h4rad_v4 (pow_pos (by omega) 12)
      _ = 9 * q₀ ^ 19 := by ring
  -- 6. Application d'abc à ε = 1 / 24 ==> q₀^5 < (9/4)^25 * K(1/24)^96 < 3^25 * K(1/24)^96
  obtain ⟨hK_pos, hABC_bound⟩ := hABC (1 / 24) (by norm_num)
  have habc := hABC_bound a_abc b_abc c_abc ha_pos hb_pos hab_eq hcop
  have h25 : (1 : ℝ) + 1 / 24 = 25 / 24 := by norm_num
  rw [h25] at habc
  have hq5_lt_c : a_abc < c_abc := by omega
  have hq5_lt_R : ((q₀ : ℝ) ^ 5) < K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24) := by
    have hcast : ((q₀ : ℝ) ^ 5) < (c_abc : ℝ) := by exact_mod_cast hq5_lt_c
    exact lt_trans hcast habc
  have hpow24 := pow_lt_pow_left₀ hq5_lt_R (by positivity) (by decide : 24 ≠ 0)
  have hR24 : (K (1 / 24) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) ^ 24 =
      K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25 := by
    rw [mul_pow, ← Real.rpow_natCast ((radical (a_abc * b_abc * c_abc) : ℝ) ^ ((25 : ℝ) / 24)) 24,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h25' : (25 : ℝ) / 24 * (24 : ℕ) = (25 : ℕ) := by norm_num
    rw [h25', Real.rpow_natCast]
  rw [hR24] at hpow24
  have hpow96 := pow_lt_pow_left₀ hpow24 (by positivity) (by decide : 4 ≠ 0)
  have h4rad4_r : (4 : ℝ) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4 < (9 : ℝ) * (q₀ : ℝ) ^ 19 := by
    exact_mod_cast h4rad_abc4
  have h4rad100_r : (4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 <
      (9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475 := by
    have h := pow_lt_pow_left₀ h4rad4_r (by positivity) (by decide : 25 ≠ 0)
    calc
      (4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100
          = ((4 : ℝ) * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 4) ^ 25 := by ring
      _ < ((9 : ℝ) * (q₀ : ℝ) ^ 19) ^ 25 := h
      _ = (9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475 := by ring
  have h480_lt : (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480 <
      (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := by
    have h1 : (q₀ : ℝ) ^ 480 < K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by
      calc
        (q₀ : ℝ) ^ 480 = (((q₀ : ℝ) ^ 5) ^ 24) ^ 4 := by ring
        _ < (K (1 / 24) ^ 24 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 25) ^ 4 := hpow96
        _ = K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100 := by ring
    calc
      (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480
          < (4 : ℝ) ^ 25 * (K (1 / 24) ^ 96 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
      _ = K (1 / 24) ^ 96 * ((4 : ℝ) ^ 25 * (radical (a_abc * b_abc * c_abc) : ℝ) ^ 100) := by ring
      _ < K (1 / 24) ^ 96 * ((9 : ℝ) ^ 25 * (q₀ : ℝ) ^ 475) :=
            mul_lt_mul_of_pos_left h4rad100_r (pow_pos hK_pos 96)
      _ = (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := by ring
  have hq475_pos : (0 : ℝ) < (q₀ : ℝ) ^ 475 := pow_pos (by positivity) 475
  have h4_q5 : (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5 < (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
    have hsplit : ((4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5) * (q₀ : ℝ) ^ 475 <
        ((9 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (q₀ : ℝ) ^ 475 := by
      calc
        ((4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 5) * (q₀ : ℝ) ^ 475 = (4 : ℝ) ^ 25 * (q₀ : ℝ) ^ 480 := by ring
        _ < (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 * (q₀ : ℝ) ^ 475 := h480_lt
    exact lt_of_mul_lt_mul_right hsplit hq475_pos.le
  have h94_lt : (q₀ : ℝ) ^ 5 < ((9 : ℝ) / 4) ^ 25 * K (1 / 24) ^ 96 := by
    rw [div_pow]
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ 25 := by positivity
    have hmul : (q₀ : ℝ) ^ 5 * (4 : ℝ) ^ 25 < ((9 : ℝ) ^ 25 / (4 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (4 : ℝ) ^ 25 := by
      have hR : ((9 : ℝ) ^ 25 / (4 : ℝ) ^ 25 * K (1 / 24) ^ 96) * (4 : ℝ) ^ 25 =
          (9 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
        field_simp [h4_pos.ne']
      rw [hR, mul_comm]
      exact h4_q5
    exact lt_of_mul_lt_mul_right hmul h4_pos.le
  have h3_lt : (q₀ : ℝ) ^ 5 < (3 : ℝ) ^ 25 * K (1 / 24) ^ 96 := by
    have h94_lt_3 : ((9 : ℝ) / 4) ^ 25 < (3 : ℝ) ^ 25 :=
      pow_lt_pow_left₀ (by norm_num : (9 : ℝ) / 4 < 3) (by positivity) (by decide : 25 ≠ 0)
    exact lt_trans h94_lt (mul_lt_mul_of_pos_right h94_lt_3 (pow_pos hK_pos 96))
  exact ⟨h94_lt, h3_lt⟩

end

#print axioms s2_small_w_prime_abc_bound
"""

    rc, dt, out, err = run_lean_probe("sonde_c_s2_cas1", code_c, warn_as_error=True)
    print(f"[Sonde C `s2_small_w_prime_abc_bound` (-DwarningAsError=true)] rc={rc}, time={dt:.2f}s")
    if out.strip():
        print("  stdout:\n" + out.strip())
    if err.strip():
        print("  stderr:\n" + err.strip())
    return rc == 0


def main() -> None:
    t0 = time.monotonic()
    ok_a = sonde_a()
    ok_b = sonde_b()
    ok_c = sonde_c()
    print("\n" + "=" * 88)
    print(f"RÉSUMÉ SONDES LEAN v4.37.0 (temps total : {time.monotonic() - t0:.2f}s) :")
    print(f"  - Sonde A (Header + 19 symboles publics + check 3_lt_K) : {'OK' if ok_a else 'KO'}")
    print(f"  - Sonde B (goormaghtigh_prime_abc_bound, 0 sorry)       : {'OK' if ok_b else 'KO'}")
    print(f"  - Sonde C (s2_small_w_prime_abc_bound, 0 sorry)         : {'OK' if ok_c else 'KO'}")
    print("=" * 88)
    sys.exit(0 if (ok_a and ok_b and ok_c) else 1)


if __name__ == "__main__":
    main()
