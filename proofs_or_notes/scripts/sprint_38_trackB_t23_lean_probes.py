#!/usr/bin/env python3
"""
Sprint 38 Track B — Full End-to-End Read-Only Lean v4.37.0 Probe for T23:
  KanoldUniformExponentsV2.lean (Axe 3 unconditional, 100 % N / ZMod, ZERO R, ZERO conjecture)
Runs `lake env lean --stdin -DwarningAsError=true` (strictly read-only, ZERO `lake build`).
Verifies 8 public theorems (0 sorry, 0 instance, 8/8 pure `#print axioms`):
  1. `three_and_seven_mem_m_of_all_mod_twentyone_eq_ten` (infinite congruence class e_q % 21 = 10)
  2. `three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen` (e_q % 33 = 16)
  3. `five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen` (e_q % 35 = 17, Sylvester 105)
  4. `no_odd_perfect_all_m_factorization_eq_ten` (e_q = 10, M^20, ZERO branching, 22 edges, max_p = 307189)
  5. `no_odd_perfect_all_m_factorization_eq_twelve` (e_q = 12, M^24, ZERO branching, 14 edges, max_p = 292661)
  6. `no_odd_perfect_all_m_factorization_eq_sixteen` (e_q = 16, M^32, ZERO branching, 37 edges, max_p = 293459)
  7. `no_odd_perfect_all_m_factorization_eq_seventeen` (e_q = 17, M^34, ZERO branching, 45 edges, max_p = 299861)
  8. `descartesSpoof_kanold_uniform_exponents_v2_filter` (100 % N anti-spoof filter)
"""

import subprocess
import sys
import time

CHAINS = {
    12: {
        "name": "no_odd_perfect_all_m_factorization_eq_twelve",
        "ell": 5, "v_ell": 2, "cap": 12, "seeds": [5],
        "chosen": [11, 31, 71, 101, 211, 251, 401, 1361, 2221, 3001, 3221, 17351, 24151, 292661],
        "edges": [
            (5, 5, 11), (11, 25, 24151), (24151, 5, 31), (5, 5, 71), (5, 25, 101),
            (71, 5, 211), (5, 25, 251), (5, 25, 401), (211, 5, 1361), (71, 5, 2221),
            (11, 25, 3001), (11, 5, 3221), (31, 5, 17351), (211, 5, 292661),
        ],
    },
    10: {
        "name": "no_odd_perfect_all_m_factorization_eq_ten",
        "ell": 3, "v_ell": 1, "cap": 20, "seeds": [3, 7],
        "chosen": [7, 13, 19, 31, 37, 43, 127, 199, 211, 307, 313, 331, 631,
                   1009, 1093, 5419, 5839, 11299, 86353, 158341, 162709, 307189],
        "edges": [
            (3, 3, 13), (7, 3, 19), (19, 3, 127), (127, 3, 5419), (5419, 3, 31),
            (5419, 7, 211), (211, 3, 37), (127, 7, 43), (5419, 7, 1499), (1499, 3, 199),
            (43, 3, 631), (631, 3, 307), (5419, 3, 313), (31, 3, 331), (5419, 3, 1009),
            (3, 7, 1093), (43, 7, 5839), (1499, 3, 11299), (127, 7, 86353),
            (43, 7, 158341), (127, 7, 162709), (211, 7, 307189),
        ],
    },
    16: {
        "name": "no_odd_perfect_all_m_factorization_eq_sixteen",
        "ell": 3, "v_ell": 1, "cap": 32, "seeds": [3],
        "chosen": [7, 13, 19, 31, 37, 43, 67, 79, 127, 199, 277, 307, 313, 331, 397,
                   433, 631, 727, 733, 1009, 1093, 1123, 2647, 2803, 3313, 5419, 5479,
                   6337, 7669, 13267, 18397, 26731, 97369, 104281],
        "edges": [
            (3, 11, 23), (23, 3, 7), (3, 3, 13), (7, 3, 19), (19, 3, 127),
            (127, 3, 5419), (5419, 3, 31), (7, 11, 1123), (1123, 11, 265871),
            (265871, 3, 37), (23, 3, 79), (79, 3, 43), (265871, 11, 67), (79, 11, 5479),
            (5479, 3, 199), (7, 11, 293459), (293459, 3, 277), (43, 3, 631),
            (631, 3, 307), (5419, 3, 313), (31, 3, 331), (31, 11, 397), (631, 3, 433),
            (199, 3, 13267), (13267, 11, 727), (307, 3, 733), (5419, 3, 1009),
            (13267, 3, 1093), (5479, 3, 2647), (265871, 3, 2803), (1123, 3, 3313),
            (2803, 11, 6337), (13267, 3, 7669), (2647, 3, 18397), (307, 11, 26731),
            (265871, 3, 97369), (19, 11, 104281),
        ],
    },
    17: {
        "name": "no_odd_perfect_all_m_factorization_eq_seventeen",
        "ell": 5, "v_ell": 1, "cap": 34, "seeds": [5],
        "chosen": [11, 31, 41, 61, 71, 101, 131, 151, 191, 211, 311, 491, 521, 631,
                   701, 911, 1051, 1361, 1511, 1871, 2221, 2591, 3221, 7841, 13001,
                   15401, 17351, 19531, 46601, 92401, 101221, 158341, 184511, 245561,
                   292661, 299861],
        "edges": [
            (5, 5, 11), (11, 7, 45319), (45319, 7, 4327), (4327, 7, 5503), (5503, 5, 31),
            (5, 7, 19531), (19531, 7, 631), (631, 5, 41), (45319, 5, 151), (151, 7, 1499),
            (1499, 5, 131), (131, 5, 61), (5, 5, 71), (71, 7, 883), (883, 5, 184511),
            (184511, 7, 491), (491, 5, 101), (19531, 5, 191), (71, 5, 211), (5503, 5, 311),
            (5503, 7, 1667), (1667, 5, 521), (191, 5, 1871), (1871, 7, 911), (911, 5, 701),
            (491, 7, 1051), (211, 5, 1361), (631, 5, 1511), (71, 5, 2221), (11, 7, 43),
            (43, 7, 5839), (5839, 5, 2591), (11, 5, 3221), (45319, 7, 7841), (191, 5, 13001),
            (1499, 7, 15401), (31, 5, 17351), (631, 5, 46601), (4327, 7, 92401),
            (4327, 7, 101221), (43, 7, 158341), (2591, 7, 239), (239, 7, 245561),
            (211, 5, 292661), (883, 5, 299861),
        ],
    },
}

# Collect all unique primes referenced so each Nat.Prime is proved ONCE!
all_primes = sorted({r for d in CHAINS.values() for (_, _, r) in d["edges"]} | {3, 5, 7, 1093, 368089})

prime_lemmas = "\n".join(
    f"private lemma pr_{p}_k2 : Nat.Prime {p} := by norm_num"
    for p in all_primes
)

def build_chain_proof(e_val: int) -> str:
    data = CHAINS[e_val]
    ell = data["ell"]
    cap = data["cap"]
    edges = data["edges"]
    chosen = data["chosen"]
    lines = []
    # Seed lines
    if e_val == 12:
        lines.append("  have h5_m : 5 ∈ P.m.primeFactors := (five_mem_m_of_all_m_factorization_eq_twelve n hodd hperf P hm).2.1")
        lines.append("  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 5 = 1)).card ≤ 12 := S5_card_le_twelve_e12_k2 hperf P hm h5_m")
    elif e_val == 10:
        lines.append("  obtain ⟨h3_m, h7_m⟩ := three_and_seven_mem_m_of_all_mod_twentyone_eq_ten n hodd hperf P (fun q hq ↦ by rw [hm q hq])")
        lines.append("  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 3 = 1)).card ≤ 20 := S_ell_card_le_k2 hperf P hm pr_3_k2 (by decide) (by have := P.hp4; omega) h3_m (by decide)")
    elif e_val == 16:
        lines.append("  have h3_m : 3 ∈ P.m.primeFactors := (three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen n hodd hperf P (fun q hq ↦ by rw [hm q hq])).1")
        lines.append("  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 3 = 1)).card ≤ 32 := S_ell_card_le_k2 hperf P hm pr_3_k2 (by decide) (by have := P.hp4; omega) h3_m (by decide)")
    elif e_val == 17:
        lines.append("  obtain ⟨h5_m, h5_nep⟩ := five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen n hodd hperf P (fun q hq ↦ by rw [hm q hq])")
        lines.append("  have hS_card : (P.m.primeFactors.filter (fun x ↦ x % 5 = 1)).card ≤ 34 := S_ell_card_le_k2 hperf P hm pr_5_k2 (by decide) h5_nep.symm h5_m (by decide)")

    lines.append(f"  set S : Finset ℕ := P.m.primeFactors.filter (fun x ↦ x % {ell} = 1)")
    known_m = set(data["seeds"])
    in_S_name = {}
    for s in data["seeds"]:
        if s % ell == 1:
            lines.append(f"  have h{s}_S : {s} ∈ S := Finset.mem_filter.mpr ⟨h{s}_m, by decide⟩")
            in_S_name[s] = f"h{s}_S"

    for (q, d, r) in edges:
        if r % 4 == 3:
            lines.append(
                f"  have h{r}_m : {r} ∈ P.m.primeFactors := step_m_of_mod4_k2 P hm h{q}_m pr_{r}_k2 (by decide) (by decide) (by decide : {d} ∣ {2*e_val+1}) (by decide) (by decide) (by decide)"
            )
            if r % ell == 1:
                lines.append(f"  have h{r}_S : {r} ∈ S := Finset.mem_filter.mpr ⟨h{r}_m, by decide⟩")
                in_S_name[r] = f"h{r}_S"
        else:
            lines.append(
                f"  have h{r}_or : {r} = P.p ∨ {r} ∈ S := step_or_S_ell_k2 P hm h{q}_m pr_{r}_k2 (by decide) (by decide) (by decide : {d} ∣ {2*e_val+1}) (by decide) (by decide) (by decide)"
            )
            in_S_name[r] = f"h{r}_or.resolve_left hne"

    L_str = ", ".join(str(x) for x in chosen)
    lines.append(f"  let L : List ℕ := [{L_str}]")
    lines.append(f"  have hL_sub : L.toFinset.erase P.p ⊆ S := by")
    lines.append(f"    intro x hx; rw [Finset.mem_erase, List.mem_toFinset] at hx")
    lines.append(f"    rcases hx with ⟨hne, hmem⟩")
    lines.append(f"    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hmem")
    rcases_pat = " | ".join(["rfl"] * len(chosen))
    lines.append(f"    rcases hmem with {rcases_pat}")
    for x in chosen:
        lines.append(f"    · exact {in_S_name[x]}")
    lines.append(f"  have hcard_ge : {cap + 1} ≤ S.card := by")
    lines.append(f"    have hL_card : L.toFinset.card = {cap + 2} := by rw [List.toFinset_card_of_nodup (by decide : L.Nodup)]; rfl")
    lines.append(f"    have her := Finset.pred_card_le_card_erase (s := L.toFinset) (a := P.p)")
    lines.append(f"    exact le_trans (by omega) (Finset.card_le_card hL_sub)")
    lines.append(f"  omega")
    return "\n".join(lines)

LEAN_T23_FULL = f'''module

public import Strategy.Proofs.KanoldUniformExponents
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

public section

namespace T23KanoldV2Probe

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy Strategy.Proofs
open scoped sigma

/-! ### Bloc 0 — Moteur générique Kanold–Fermat zéro-branchement (`100 % ℕ`) -/

{prime_lemmas}

private lemma m_pos_k2 {{n : ℕ}} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private lemma sigma_pp_pos_k2 {{q : ℕ}} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private lemma sigma_m_sq_ne_zero_k2 {{n : ℕ}} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ≠ 0 := by
  rw [P.hsigma_m]
  exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)).ne'

private lemma sigma_m_sq_dvd_two_mul_k2 {{n : ℕ}} (P : OddPerfectParams n) : σ 1 (P.m ^ 2) ∣ 2 * n := by
  rw [P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  exact ⟨2 * P.s * P.v ^ 2, by ring⟩

private lemma sigma_p_dvd_two_mul_k2 {{n : ℕ}} (P : OddPerfectParams n) : σ 1 (P.p ^ P.α) ∣ 2 * n := by
  rw [P.hsigma_p]
  conv_rhs => rw [P.hn_eq]
  exact ⟨P.p ^ P.α * P.s * P.u ^ 2, by ring⟩

private lemma sigma_m_sq_eq_prod_k2 {{n : ℕ}} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_k2 P).ne'
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private lemma prime_dvd_two_mul_n_mem_or_eq_p_k2 {{n r : ℕ}} (P : OddPerfectParams n)
    (hr : r.Prime) (hr_ne2 : r ≠ 2) (hdvd : r ∣ 2 * n) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hr_dvd_n : r ∣ n := by
    rcases hr.dvd_mul.mp hdvd with hr2 | hrn
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2) hr_ne2
    · exact hrn
  rw [P.hn_eq] at hr_dvd_n
  rcases hr.dvd_mul.mp hr_dvd_n with hrp | hrm2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp))
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_k2 P).ne'⟩)

private lemma factorization_two_mul_n_eq_two_mul_m_k2 {{n q : ℕ}} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq_prime : q.Prime) (hq_ne2 : q ≠ 2) (hq_nep : q ≠ P.p) :
    (2 * n).factorization q = 2 * P.m.factorization q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm0 : P.m ≠ 0 := (m_pos_k2 P).ne'
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have h2_q : (2 : ℕ).factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hdvd)
  have hp_q : P.p.factorization q = 0 := by
    rw [Nat.factorization_eq_zero_iff]; right; left; intro hdvd
    exact hq_nep ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp hdvd)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_q, zero_add]
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul hpα0 hm20, add_apply, Nat.factorization_pow, Nat.factorization_pow,
    smul_apply, smul_apply, hp_q, smul_zero, zero_add, smul_eq_mul]

private lemma prime_dvd_sigma_of_powMod_k2 {{q e d r : ℕ}} (hq : q.Prime) (hr : r.Prime)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∣ σ 1 (q ^ (2 * e)) := by
  have hqd : q ^ d % r = 1 := by
    rw [← powModFuelK6_eq 40 q d r hd_lt]; exact hpow
  obtain ⟨t, ht⟩ := hd_dvd
  have hq2e1 : q ^ (2 * e + 1) % r = 1 := by
    rw [ht, pow_mul, Nat.pow_mod, hqd, one_pow, Nat.mod_eq_of_lt hr.one_lt]
  have hgeom := one_add_pred_mul_sigma_one_prime_pow hq (2 * e)
  have hr_dvd_prod : r ∣ (q - 1) * σ 1 (q ^ (2 * e)) := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : (1 + (q - 1) * σ 1 (q ^ (2 * e))) % r = 1 := by rwa [hgeom]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr.one_lt] at h1
    have hlt := Nat.mod_lt ((q - 1) * σ 1 (q ^ (2 * e))) hr.pos
    by_contra hne
    have hpos : 1 ≤ ((q - 1) * σ 1 (q ^ (2 * e))) % r := by omega
    have hr2 : 2 ≤ r := hr.two_le
    by_cases hsum : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r < r
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have : 1 + ((q - 1) * σ 1 (q ^ (2 * e))) % r = r := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hr_ndvd_q1 : ¬ r ∣ q - 1 := by
    intro hdiv
    have hq1 : 1 ≤ q := hq.one_le
    have : q % r = 1 := by
      have h1 : ((q - 1) + 1) % r = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr.one_lt]
      rwa [Nat.sub_add_cancel hq1] at h1
    exact hmod1 this
  exact (hr.dvd_mul.mp hr_dvd_prod).resolve_left hr_ndvd_q1

private lemma prime_dvd_sigma_of_mod_one_k2 {{q e ℓ : ℕ}} (hq : q.Prime) (hℓ : ℓ.Prime)
    (hℓ_dvd : ℓ ∣ 2 * e + 1) (hq1 : q % ℓ = 1) : ℓ ∣ σ 1 (q ^ (2 * e)) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [sigma_one_prime_pow hq (2 * e), Finset.sum_nat_mod]
  have h1 : ∀ i ∈ Finset.range (2 * e + 1), q ^ i % ℓ = 1 := fun i _ ↦ by
    rw [Nat.pow_mod, hq1, one_pow, Nat.mod_eq_of_lt hℓ.one_lt]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  exact Nat.mod_eq_zero_of_dvd hℓ_dvd

private lemma twentyfive_dvd_sigma_twentyfour_of_mod_five_k2 {{q : ℕ}} (hq : q.Prime) (hq5 : q % 5 = 1) :
    25 ∣ σ 1 (q ^ 24) := by
  have hfac : σ 1 (q ^ 24) = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * (1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q - 1 by have := hq.two_le; omega)
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq 24
    have h1q : 1 ≤ q := hq.one_le
    zify [h1q] at hgeom ⊢
    have hid : ((q : ℤ) - 1) * ((1 + q + q ^ 2 + q ^ 3 + q ^ 4) * (1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20)) =
        (q : ℤ) ^ (24 + 1) - 1 := by ring
    linarith
  have h5a : 5 ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    apply Nat.dvd_of_mod_eq_zero
    have h2 : q ^ 2 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h3 : q ^ 3 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    omega
  have hq5_5 : q ^ 5 % 5 = 1 := by rw [Nat.pow_mod, hq5]
  have h5b : 5 ∣ 1 + q ^ 5 + q ^ 10 + q ^ 15 + q ^ 20 := by
    apply Nat.dvd_of_mod_eq_zero
    have h10 : q ^ 10 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h15 : q ^ 15 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    have h20 : q ^ 20 % 5 = 1 := by rw [Nat.pow_mod, hq5]
    omega
  rw [hfac]; exact Nat.mul_dvd_mul h5a h5b

private lemma S_ell_card_le_k2 {{n e ℓ : ℕ}} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = e)
    (hℓ_pr : ℓ.Prime) (hℓ_ne2 : ℓ ≠ 2) (hℓ_nep : ℓ ≠ P.p) (hℓ_m : ℓ ∈ P.m.primeFactors)
    (hℓ_dvd : ℓ ∣ 2 * e + 1) :
    (P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)).card ≤ 2 * e := by
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * e)) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
  have hfact_σm : (σ 1 (P.m ^ 2)).factorization ℓ =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
    rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
      (sigma_pp_pos_k2 (Nat.prime_of_mem_primeFactors hq) (2 * e)).ne']
  have hcard_le : S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ (2 * e))).factorization ℓ := by
    have h1 : S.card ≤ ∑ q ∈ S, (σ 1 (q ^ (2 * e))).factorization ℓ := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq.1
      exact (hℓ_pr.dvd_iff_one_le_factorization (sigma_pp_pos_k2 hq_pr (2 * e)).ne').mp
        (prime_dvd_sigma_of_mod_one_k2 hq_pr hℓ_pr hℓ_dvd hq.2)
    exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization ℓ ≤ (2 * n).factorization ℓ :=
    (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k2 P) (by have := hperf.2; omega)).mpr
      (sigma_m_sq_dvd_two_mul_k2 P) ℓ
  have h2n_ℓ : (2 * n).factorization ℓ = 2 * e := by
    rw [factorization_two_mul_n_eq_two_mul_m_k2 hperf P hℓ_pr hℓ_ne2 hℓ_nep, hm ℓ hℓ_m]
  omega

private lemma S5_card_le_twelve_e12_k2 {{n : ℕ}} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) (h5_m : 5 ∈ P.m.primeFactors) :
    (P.m.primeFactors.filter (fun q ↦ q % 5 = 1)).card ≤ 12 := by
  set S : Finset ℕ := P.m.primeFactors.filter (fun q ↦ q % 5 = 1)
  have h5_nep : 5 ≠ P.p := by
    intro heq
    have h5_m' : P.p ∣ P.m := heq ▸ Nat.dvd_of_mem_primeFactors h5_m
    exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5_m')
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ 24) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hm q hq]
  have hfact_σm : (σ 1 (P.m ^ 2)).factorization 5 =
      ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 24)).factorization 5 := by
    rw [hσm_prod, Nat.factorization_prod_apply fun q hq ↦
      (sigma_pp_pos_k2 (Nat.prime_of_mem_primeFactors hq) 24).ne']
  have hcard_le : 2 * S.card ≤ ∑ q ∈ P.m.primeFactors, (σ 1 (q ^ 24)).factorization 5 := by
    have h1 : 2 * S.card ≤ ∑ q ∈ S, (σ 1 (q ^ 24)).factorization 5 := by
      calc 2 * S.card = ∑ _q ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ S, (σ 1 (q ^ 24)).factorization 5 := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [Finset.mem_filter] at hq
              have hq_pr := Nat.prime_of_mem_primeFactors hq.1
              exact (pr_5_k2.pow_dvd_iff_le_factorization (sigma_pp_pos_k2 hq_pr 24).ne').mp
                (twentyfive_dvd_sigma_twentyfour_of_mod_five_k2 hq_pr hq.2)
    exact le_trans h1 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hσm_le_2n : (σ 1 (P.m ^ 2)).factorization 5 ≤ (2 * n).factorization 5 :=
    (Nat.factorization_le_iff_dvd (sigma_m_sq_ne_zero_k2 P) (by have := hperf.2; omega)).mpr
      (sigma_m_sq_dvd_two_mul_k2 P) 5
  have h2n_5 : (2 * n).factorization 5 = 24 := by
    rw [factorization_two_mul_n_eq_two_mul_m_k2 hperf P pr_5_k2 (by decide) h5_nep, hm 5 h5_m]
  omega

private lemma step_or_m_k2 {{n e q d r : ℕ}} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_m
  have hr_dvd_σq : r ∣ σ 1 (q ^ (2 * e)) := prime_dvd_sigma_of_powMod_k2 hq_pr hr hd_dvd hd_lt hpow hmod1
  have hσq_dvd : σ 1 (q ^ (2 * e)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k2 P]
    have hexp : 2 * P.m.factorization q = 2 * e := by rw [hm q hq_m]
    rw [← hexp]; exact Finset.dvd_prod_of_mem _ hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k2 P hr hr_ne2
    (dvd_trans (dvd_trans hr_dvd_σq hσq_dvd) (sigma_m_sq_dvd_two_mul_k2 P))

private lemma step_m_of_mod4_k2 {{n e q d r : ℕ}} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2) (hr4 : r % 4 = 3)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r ∈ P.m.primeFactors := by
  rcases step_or_m_k2 P hm hq_m hr hr_ne2 hd_dvd hd_lt hpow hmod1 with rfl | hmem
  · exfalso; have := P.hp4; omega
  · exact hmem

private lemma step_or_S_ell_k2 {{n e ℓ q d r : ℕ}} (P : OddPerfectParams n)
    (hm : ∀ x ∈ P.m.primeFactors, P.m.factorization x = e)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2) (hrℓ : r % ℓ = 1)
    (hd_dvd : d ∣ 2 * e + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors.filter (fun x ↦ x % ℓ = 1) := by
  rcases step_or_m_k2 P hm hq_m hr hr_ne2 hd_dvd hd_lt hpow hmod1 with h | h
  · exact Or.inl h
  · exact Or.inr (Finset.mem_filter.mpr ⟨h, hrℓ⟩)

private lemma step_or_m_mod_k2 {{n q d r : ℕ}} (P : OddPerfectParams n)
    (hq_m : q ∈ P.m.primeFactors) (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hd_dvd : d ∣ 2 * P.m.factorization q + 1) (hd_lt : d < 2 ^ 40)
    (hpow : powModFuelK6 40 q d r = 1) (hmod1 : q % r ≠ 1) :
    r = P.p ∨ r ∈ P.m.primeFactors := by
  have hq_pr := Nat.prime_of_mem_primeFactors hq_m
  have hr_dvd_σq : r ∣ σ 1 (q ^ (2 * P.m.factorization q)) :=
    prime_dvd_sigma_of_powMod_k2 hq_pr hr hd_dvd hd_lt hpow hmod1
  have hσq_dvd : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ hq_m
  exact prime_dvd_two_mul_n_mem_or_eq_p_k2 P hr hr_ne2
    (dvd_trans (dvd_trans hr_dvd_σq hσq_dvd) (sigma_m_sq_dvd_two_mul_k2 P))

/-! ### Bloc 1 — Trois classes infinies de congruences (`mod 21`, `mod 33`, `mod 35`) -/

/-- **Thm 1 (Classe infinie `e_q ≡ 10 [MOD 21]`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 21 = 10`, alors `3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors`. -/
theorem three_and_seven_mem_m_of_all_mod_twentyone_eq_ten
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 21 = 10) :
    3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors := by
  have h3_m : 3 ∈ P.m.primeFactors :=
    (four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega).1
  have h7_dvd_3 : 7 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h21_dvd_3 : 21 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h1093_or := step_or_m_mod_k2 P h3_m pr_1093_k2 (by decide) h7_dvd_3 (by decide) (by decide) (by decide)
  have h368089_or := step_or_m_mod_k2 P h3_m pr_368089_k2 (by decide) h21_dvd_3 (by decide) (by decide) (by decide)
  have h7_m : 7 ∈ P.m.primeFactors := by
    have hget : ∀ r : ℕ, r ∈ P.m.primeFactors → r % 7 = 1 → 7 ∈ P.m.primeFactors := by
      intro r hr_m hr7
      have h7_dvd_r : 7 ∣ 2 * P.m.factorization r + 1 := by have := hm r hr_m; omega
      have h7_dvd_σ : 7 ∣ σ 1 (r ^ (2 * P.m.factorization r)) :=
        prime_dvd_sigma_of_mod_one_k2 (Nat.prime_of_mem_primeFactors hr_m) pr_7_k2 h7_dvd_r hr7
      have hσ_dvd : σ 1 (r ^ (2 * P.m.factorization r)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ hr_m
      have h7_2n := dvd_trans (dvd_trans h7_dvd_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
      rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_7_k2 (by decide) h7_2n with h | h
      · exfalso; have := P.hp4; omega
      · exact h
    rcases h1093_or with h1 | h1
    · rcases h368089_or with h2 | h2
      · omega
      · exact hget 368089 h2 (by decide)
    · exact hget 1093 h1 (by decide)
  exact ⟨h3_m, h7_m⟩

/-- **Thm 2 (Classe infinie `e_q ≡ 16 [MOD 33]`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 33 = 16`, alors `{3, 7, 11, 23} ⊆ P.m.primeFactors`. -/
theorem three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 33 = 16) :
    3 ∈ P.m.primeFactors ∧ 7 ∈ P.m.primeFactors ∧ 11 ∈ P.m.primeFactors ∧ 23 ∈ P.m.primeFactors := by
  have h3_m : 3 ∈ P.m.primeFactors :=
    (four_le_m_factorization_three_of_all_mod_three_eq_one n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega).1
  have h11_dvd_3 : 11 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
  have h23_m : 23 ∈ P.m.primeFactors := by
    rcases step_or_m_mod_k2 P h3_m pr_23_k2 (by decide) h11_dvd_3 (by decide) (by decide) (by decide) with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  have h3_dvd_23 : 3 ∣ 2 * P.m.factorization 23 + 1 := by have := hm 23 h23_m; omega
  have h7_m : 7 ∈ P.m.primeFactors := by
    rcases step_or_m_mod_k2 P h23_m pr_7_k2 (by decide) h3_dvd_23 (by decide) (by decide) (by decide) with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  have h11_dvd_23 : 11 ∣ 2 * P.m.factorization 23 + 1 := by have := hm 23 h23_m; omega
  have h11_m : 11 ∈ P.m.primeFactors := by
    have h11_σ : 11 ∣ σ 1 (23 ^ (2 * P.m.factorization 23)) :=
      prime_dvd_sigma_of_mod_one_k2 pr_23_k2 pr_11_k2 h11_dvd_23 (by decide)
    have hσ_dvd : σ 1 (23 ^ (2 * P.m.factorization 23)) ∣ σ 1 (P.m ^ 2) := by
      rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ h23_m
    have h11_2n := dvd_trans (dvd_trans h11_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
    rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_11_k2 (by decide) h11_2n with h | h
    · exfalso; have := P.hp4; omega
    · exact h
  exact ⟨h3_m, h7_m, h11_m, h23_m⟩

/-- **Thm 3 (Classe infinie `e_q ≡ 17 [MOD 35]` — séparation `P.p ≠ 5` via Sylvester `105 ∤ n`)** :
Si `∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17`, alors `5 ∈ P.m.primeFactors ∧ P.p ≠ 5`. -/
theorem five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q % 35 = 17) :
    5 ∈ P.m.primeFactors ∧ P.p ≠ 5 := by
  have h5_n : 5 ∣ n :=
    five_dvd_of_all_m_factorization_mod_five_eq_two n hodd hperf P
      fun q hq ↦ by have := hm q hq; omega
  rcases prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_5_k2 (by decide) (dvd_mul_of_dvd_right h5_n 2) with h5p | h5m
  · exfalso
    have hp5 : P.p = 5 := h5p.symm
    have h3_m : 3 ∈ P.m.primeFactors := by
      have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
      have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) := one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
      have h3_dvd : 3 ∣ 2 * n :=
        dvd_trans (dvd_trans (by rw [hp5]; decide : 3 ∣ P.p + 1) hp1_dvd) (sigma_p_dvd_two_mul_k2 P)
      exact (prime_dvd_two_mul_n_mem_or_eq_p_k2 P pr_3_k2 (by decide) h3_dvd).resolve_left (by rw [hp5]; decide)
    have h7_dvd_3 : 7 ∣ 2 * P.m.factorization 3 + 1 := by have := hm 3 h3_m; omega
    have h1093_m : 1093 ∈ P.m.primeFactors :=
      (step_or_m_mod_k2 P h3_m pr_1093_k2 (by decide) h7_dvd_3 (by decide) (by decide) (by decide)).resolve_left
        (by rw [hp5]; decide)
    have h7_dvd_1093 : 7 ∣ 2 * P.m.factorization 1093 + 1 := by have := hm 1093 h1093_m; omega
    have h7_σ : 7 ∣ σ 1 (1093 ^ (2 * P.m.factorization 1093)) :=
      prime_dvd_sigma_of_mod_one_k2 pr_1093_k2 pr_7_k2 h7_dvd_1093 (by decide)
    have h7_2n : 7 ∣ 2 * n := by
      have hσ_dvd : σ 1 (1093 ^ (2 * P.m.factorization 1093)) ∣ σ 1 (P.m ^ 2) := by
        rw [sigma_m_sq_eq_prod_k2 P]; exact Finset.dvd_prod_of_mem _ h1093_m
      exact dvd_trans (dvd_trans h7_σ hσ_dvd) (sigma_m_sq_dvd_two_mul_k2 P)
    have h7_n : 7 ∣ n := (pr_7_k2.dvd_mul.mp h7_2n).resolve_left (by decide)
    have h3_n : 3 ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors h3_m) (by decide)) _
    have h15_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3_n h5_n
    have h105_n : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_n h7_n
    exact sylvester_not_dvd_105 n hodd hperf h105_n
  · have h5_nep : P.p ≠ 5 := by
      intro hp5
      have h5_m' : P.p ∣ P.m := hp5 ▸ Nat.dvd_of_mem_primeFactors h5m
      exact P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5_m')
    exact ⟨h5m, h5_nep⟩

/-! ### Bloc 2 — Quatre contradictions inconditionnelles complètes (`e_q ∈ {{10, 12, 16, 17}}`, ZERO branchement) -/

/-- **Thm 4 (Contradiction complète `e_q = 10`, `M^{{20}}`, 0 branchement, `max_p = 307189`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 10`. -/
theorem no_odd_perfect_all_m_factorization_eq_ten
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 10) : False := by
{build_chain_proof(10)}

/-- **Thm 5 (Contradiction complète `e_q = 12`, `M^{{24}}`, 0 branchement, `max_p = 292661`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 12`. -/
theorem no_odd_perfect_all_m_factorization_eq_twelve
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) : False := by
{build_chain_proof(12)}

/-- **Thm 6 (Contradiction complète `e_q = 16`, `M^{{32}}`, 0 branchement, `max_p = 293459`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 16`. -/
theorem no_odd_perfect_all_m_factorization_eq_sixteen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 16) : False := by
{build_chain_proof(16)}

/-- **Thm 7 (Contradiction complète `e_q = 17`, `M^{{34}}`, 0 branchement, `max_p = 299861`)** :
Aucun nombre parfait impair ne vérifie `∀ q ∈ P.m.primeFactors, P.m.factorization q = 17`. -/
theorem no_odd_perfect_all_m_factorization_eq_seventeen
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hm : ∀ q ∈ P.m.primeFactors, P.m.factorization q = 17) : False := by
{build_chain_proof(17)}

/-! ### Bloc 3 — Filtre anti-*spoof* (`100 % ℕ`) -/

/-- **Thm 8 (Filtre anti-*spoof* `descartesSpoof` & témoins exacts `T23`)** : -/
theorem descartesSpoof_kanold_uniform_exponents_v2_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    ¬ Nat.Prime 22021 ∧
    ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
    ¬ (23 ∣ (spoofValue descartesSpoof).natAbs) ∧
    (Nat.Prime 1093 ∧ Nat.Prime 368089 ∧ 1093 % 7 = 1 ∧ 368089 % 7 = 1) ∧
    (Nat.Prime 292661 ∧ Nat.Prime 307189 ∧ Nat.Prime 293459 ∧ Nat.Prime 299861) := by
  have h1 := descartesSpoof_kanold_uniform_exponents_filter
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.1,
    ⟨pr_1093_k2, pr_368089_k2, by decide, by decide⟩,
    ⟨pr_292661_k2, pr_307189_k2, pr_293459_k2, pr_299861_k2⟩⟩

/-! ### Contrôles `#print axioms` (8/8 théorèmes publics) -/

#print axioms three_and_seven_mem_m_of_all_mod_twentyone_eq_ten
#print axioms three_seven_eleven_twentythree_mem_m_of_all_mod_thirtythree_eq_sixteen
#print axioms five_mem_m_and_p_ne_five_of_all_mod_thirtyfive_eq_seventeen
#print axioms no_odd_perfect_all_m_factorization_eq_ten
#print axioms no_odd_perfect_all_m_factorization_eq_twelve
#print axioms no_odd_perfect_all_m_factorization_eq_sixteen
#print axioms no_odd_perfect_all_m_factorization_eq_seventeen
#print axioms descartesSpoof_kanold_uniform_exponents_v2_filter

end T23KanoldV2Probe
'''

def main() -> int:
    t0 = time.perf_counter()
    print(f"Running Sprint 38 T23 Lean v4.37.0 read-only probe ({len(LEAN_T23_FULL.splitlines())} lines)...")
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=LEAN_T23_FULL,
        text=True,
        capture_output=True,
        timeout=240,
    )
    dt = time.perf_counter() - t0
    print(f"Exit code: {res.returncode} in {dt:.2f} s")
    if res.stdout:
        print("STDOUT:\n" + res.stdout)
    if res.stderr:
        print("STDERR:\n" + res.stderr)
    return res.returncode

if __name__ == "__main__":
    sys.exit(main())
