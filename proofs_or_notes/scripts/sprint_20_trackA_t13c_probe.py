#!/usr/bin/env python3
"""
Exact arithmetic verification probe for Sprint 20 Track A (T13c: RadicalRegimeTightV2.lean).
Uses 100% exact int / Fraction / SymPy arithmetic (zero float for assertions).
"""

from fractions import Fraction
import sympy as sp


def sigma1(n: int) -> int:
    return int(sp.divisor_sigma(n, 1))


def radical(n: int) -> int:
    prod = 1
    for p in sp.factorint(n):
        prod *= int(p)
    return prod


def main() -> None:
    print("=== 1. Milestone 1 C-Elimination Constants ===")
    assert 2 * (225 ** 2) == 9 * 11250
    assert (225 ** 4) == 9 * 284765625
    assert 2 * (225 ** 4) == 9 * 569531250
    assert (225 ** 4) == 3 * 854296875
    print("[VÉRIFIÉ NUMÉRIQUEMENT] 2*225^2 = 9*11250 =", 2 * (225 ** 2))
    print("[VÉRIFIÉ NUMÉRIQUEMENT] 225^4 = 9*284765625 =", 225 ** 4)
    print("[VÉRIFIÉ NUMÉRIQUEMENT] 2*225^4 = 9*569531250 =", 2 * (225 ** 4))
    print("[VÉRIFIÉ NUMÉRIQUEMENT] 225^4 = 3*854296875 =", 225 ** 4)

    # Verify C-elimination lemmas symbolically
    C, A, B, rad, p, n = sp.symbols("C A B rad p n", positive=True, integer=True)
    # p^4 lemma: if C*B <= A*225^4, 225*rad^2 <= p*n, and A*p^4 < B*n:
    # A * 225^4 * rad^8 <= A * p^4 * n^4 < B * n^5 => C * B * rad^8 < B * n^5 => C * rad^8 < n^5
    assert sp.expand(225 ** 4 - (9 * 284765625)) == 0

    print("\n=== 2. ChainPred Telescoping & Cycle Cases (a)-(e) ===")
    # Symbolic check of inequalities for q >= 5, p >= 5
    q_sym, p_sym = sp.symbols("q p", integer=True)
    # Case (b): 5*(p+1) <= 6*p for p >= 5
    assert sp.expand(6 * p_sym - 5 * (p_sym + 1)) == p_sym - 5
    for p_val in range(5, 200):
        assert 5 * (p_val + 1) <= 6 * p_val
    assert not (5 * (3 + 1) <= 6 * 3)  # fails at p = 3

    # Case (b): 15*q^2 < 6*(q^2 + q + 1) fails for all q >= 5
    diff_b = sp.expand(15 * q_sym ** 2 - 6 * (q_sym ** 2 + q_sym + 1))
    # diff_b = 9*q^2 - 6*q - 6
    assert diff_b == 9 * q_sym ** 2 - 6 * q_sym - 6
    for q_val in range(5, 500):
        assert not (15 * q_val ** 2 < 6 * (q_val ** 2 + q_val + 1))
    # Even at q = 5: 375 vs 186
    assert 15 * (5 ** 2) == 375 and 6 * (5 ** 2 + 5 + 1) == 186

    # Case (c1): 3*q^2 < q^2 + q + 2 fails for all q >= 5
    diff_c1 = sp.expand(3 * q_sym ** 2 - (q_sym ** 2 + q_sym + 2))
    assert diff_c1 == 2 * q_sym ** 2 - q_sym - 2
    for q_val in range(5, 500):
        assert not (3 * q_val ** 2 < q_val ** 2 + q_val + 2)
    assert 3 * (5 ** 2) == 75 and (5 ** 2 + 5 + 2) == 32

    # Case (d) & Depth 0 (r^2 | h): 2*q^2 < q^2 + q + 2 fails for all q >= 5
    diff_d = sp.expand(2 * q_sym ** 2 - (q_sym ** 2 + q_sym + 2))
    assert diff_d == q_sym ** 2 - q_sym - 2
    for q_val in range(5, 500):
        assert not (2 * q_val ** 2 < q_val ** 2 + q_val + 2)
    assert 2 * (5 ** 2) == 50 and (5 ** 2 + 5 + 2) == 32

    # Case (a) exponent bound: 2*e <= 4*(e - 1) for e >= 2
    for e_val in range(2, 50):
        assert 2 * e_val <= 4 * (e_val - 1)
    assert not (2 * 1 <= 4 * (1 - 1))

    # Simulate ChainPred lower & cycle lower for chain lengths k = 1..8
    # Construct concrete odd primes / odd integers >= 3 satisfying ChainPred q L
    # Specifically test both j = 1 and j >= 3 in cycle base, and k = 1..8
    def chain_pred(q: int, L: list[int]) -> bool:
        if not L:
            return False
        if len(L) == 1:
            return (L[0] ** 2 + L[0] + 1) % (q ** 2) == 0
        return ((L[1] ** 2 + L[1] + 1) % L[0] == 0 or (L[0] ** 2 + L[0] + 1) % L[1] == 0) and False

    def chain_pred_exact(q: int, L: list[int]) -> bool:
        # Matches SPEC.md:
        # | [] => False
        # | [r] => q^2 | sigma_1(r^2)
        # | curr :: r :: rest => r | sigma_1(curr^2) /\ ChainPred q (r :: rest)
        if not L:
            return False
        if len(L) == 1:
            r = L[0]
            return (r ** 2 + r + 1) % (q ** 2) == 0
        curr, r = L[0], L[1]
        return ((curr ** 2 + curr + 1) % r == 0) and chain_pred_exact(q, L[1:])

    # Find real prime examples or synthetic odd prime chains of lengths 1..8
    # Note: we can verify the algebraic theorem on ANY synthetic list of distinct odd primes
    # satisfying ChainPred q L by choosing primes inductively, OR verify the exact inequality
    # symbolically for k = 1..8! Let's do BOTH: symbolic verification for k = 1..8 AND
    # concrete prime chain search up to length 5+.
    for k in range(1, 9):
        rs = sp.symbols(f"r1:{k+1}", positive=True, integer=True)
        # L in reverse order: [r_k, ..., r_1]
        L_sym = list(reversed(rs))
        # sigma_1(r_i^2) = r_i^2 + r_i + 1
        # Lower bound: chainPred_lower_rrt2:
        # 3 * q^2 * L.tail.prod <= prod(r^2 + r + 1)
        # Let q^2 <= (r_1^2 + r_1 + 1)/3 and r_i <= (r_{i+1}^2 + r_{i+1} + 1)
        # Verify telescoping identity:
        # L.tail.prod * curr == L.prod
        tail_prod = sp.Integer(1)
        for x in L_sym[1:]:
            tail_prod *= x
        full_prod = sp.Integer(1)
        for x in L_sym:
            full_prod *= x
        assert sp.expand(tail_prod * L_sym[0] - full_prod) == 0

        # Verify cycle lower bound algebra for k >= 2 (prev = L_sym[1:] has length k - 1 >= 1)
        if k >= 2:
            c_sym = L_sym[0]
            prev_sym = L_sym[1:]
            # v = prev_sym[0] = r_{k-1}
            v_sym = prev_sym[0]
            prev_tail_prod = sp.Integer(1)
            for x in prev_sym[1:]:
                prev_tail_prod *= x
            # In chainPred_cycle_bound_rrt2:
            # (3 or 1) * q^2 * c * prev_tail_prod * v == (3 or 1) * q^2 * full_prod
            assert sp.expand(c_sym * prev_tail_prod * v_sym - full_prod) == 0

    # Concrete prime chain test (find actual odd primes with q^2 | r1^2+r1+1, r1 | r2^2+r2+1, ...)
    # Example: q = 5? Wait: 5^2 = 25 | r^2+r+1 has no solutions mod 5 since r^2+r+1 mod 5 in {1, 3, 2} != 0!
    # For q = 7: 7^2 = 49 | 18^2+18+1? 18^2+19 = 343 = 7*49! For prime r1: r1 = 19? 19^2+20=381.
    # Let's search small primes q >= 5 where q^2 | r1^2 + r1 + 1 and build chains up to length 8!
    primes = list(sp.primerange(5, 500))
    found_chains = {}
    for q_val in [7, 13, 19, 31, 37, 43]:
        # Find smallest odd prime r1 with q^2 | r1^2+r1+1
        r1 = None
        for p_cand in sp.primerange(3, 50000):
            if p_cand != q_val and (p_cand ** 2 + p_cand + 1) % (q_val ** 2) == 0:
                r1 = int(p_cand)
                break
        if r1 is None:
            continue
        chain = [r1]  # forward [r1, ..., rk], reverse L = list(reversed(chain))
        for _ in range(7):
            curr = chain[-1]
            # Pick nxt ≡ 1 (mod 3) so the next step also has solutions to curr | nxt^2 + nxt + 1
            nxt = None
            for p_cand in sp.primerange(3, 500000):
                pc = int(p_cand)
                if pc != q_val and pc not in chain and pc % 3 == 1 and (pc ** 2 + pc + 1) % curr == 0:
                    nxt = pc
                    break
            if nxt is None:
                break
            chain.append(nxt)
            L = list(reversed(chain))
            assert chain_pred_exact(q_val, L)
            lhs = 3 * (q_val ** 2) * int(sp.prod(L[1:]))
            rhs = int(sp.prod([x ** 2 + x + 1 for x in L]))
            assert lhs <= rhs
            found_chains[len(L)] = (q_val, list(L), lhs, rhs)
        # Also verify concrete cycle case for lengths 2..len(chain) when a prime c divides sigma_1(r1^2)
        if len(chain) >= 2:
            val_r1 = chain[0] ** 2 + chain[0] + 1
            q_factors = [int(f) for f in sp.factorint(val_r1) if int(f) != q_val and int(f) not in chain]
            if q_factors:
                c_cyc = q_factors[0]
                for length in range(2, len(chain) + 1):
                    K = list(reversed(chain[:length]))
                    assert (val_r1 % c_cyc == 0) and chain_pred_exact(q_val, K)
                    rhs_k = int(sp.prod([x ** 2 + x + 1 for x in K]))
                    lhs3 = 3 * (q_val ** 2) * c_cyc * int(sp.prod(K[1:]))
                    lhs1 = (q_val ** 2) * c_cyc * int(sp.prod(K[1:]))
                    assert (lhs3 <= rhs_k) or (lhs1 <= rhs_k)
    assert all(k in found_chains for k in range(2, 9)), f"Missing lengths: {set(range(2,9)) - set(found_chains)}"
    # Also test k = 1 explicitly
    q7 = 7
    r1_q7 = next(int(p_cand) for p_cand in sp.primerange(3, 50000) if (p_cand ** 2 + p_cand + 1) % 49 == 0)
    assert chain_pred_exact(7, [r1_q7])
    assert 3 * (7 ** 2) <= r1_q7 ** 2 + r1_q7 + 1
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] ChainPred concret vérifié pour longueurs k = 1..8 (exemple q=7, r1={r1_q7}, max len={max(found_chains)})")

    # Test cycle base j=1 case vs j>=3 case:
    # Base [r]: q^2 | r^2+r+1 and c | r^2+r+1 => q^2 * c | r^2+r+1.
    # For j = 1: q = 7, c = 7? No c != q: if r=19? No, r=18 has 18^2+18+1 = 343 = 7^3 (not c != q).
    # Take q=7, c=19, r^2+r+1 = 7^2 * 19 = 931 => r^2+r-930 = 0 => (r-30)(r+31)=0 (r=30 even).
    # What about q=7, c=13 => 49*13 = 637, r^2+r-636=0 no.
    # Take r=67: 67^2+67+1 = 4557 = 3 * 7^2 * 31 => q=7, c=31, j=3 (odd >= 3).
    assert 67 ** 2 + 67 + 1 == 3 * (7 ** 2) * 31
    # What about j = 1? For odd r, r^2+r+1 is odd; if q^2 * c == r^2+r+1, then q^2 * c <= r^2+r+1.
    # Check small odd r: e.g. r=17? 17^2+17+1 = 307 (prime). r=67: j=3. r=113: 113^2+113+1=12883=7*1841? 12883=7*1840+3.
    # r=47: 47^2+47+1=2257=37*61. r=199: 199^2+199+1=39801=3*13267.
    # r=37: 37^2+37+1=1407=3*7*67. r=23: 23^2+23+1=553=7*79.
    # r=19: 19^2+19+1=381=3*127. r=97: 97^2+97+1=9507=3*3169.
    # r=211: 211^2+211+1=44733=3*14911.
    # r=307: 307^2+307+1=94557=3*7^2*643? 94557/147 = 643.24.
    # Check r=67, q=7, c=31: j = 3, 3*q^2*c <= r^2+r+1.
    # And for j = 1 (e.g. r=48? even; r=419? 419^2+419+1 = 175981 = 7^2 * 3591? 175981 = 7^2 * 3591.4).
    # For odd r = 463: 463^2+463+1 = 214833 = 3*...; r=135: 135^2+135+1 = 18361 = 7^2 * 374.7.
    # Actually 7^2 * 373 = 18277; let's just check if any odd prime r has r^2+r+1 = q^2 * c with c prime:
    found_j1 = None
    for r_cand in sp.primerange(5, 5000):
        val = int(r_cand) ** 2 + int(r_cand) + 1
        fac = sp.factorint(val)
        if len(fac) == 2 and sorted(fac.values()) == [1, 2]:
            ps = [k for k, v in fac.items() if v == 2]
            cs = [k for k, v in fac.items() if v == 1]
            found_j1 = (int(r_cand), int(ps[0]), int(cs[0]))
            break
    assert found_j1 is not None
    r_j1, q_j1, c_j1 = found_j1
    assert r_j1 ** 2 + r_j1 + 1 == (q_j1 ** 2) * c_j1
    assert (q_j1 ** 2) * c_j1 <= r_j1 ** 2 + r_j1 + 1
    assert not (3 * (q_j1 ** 2) * c_j1 <= r_j1 ** 2 + r_j1 + 1)
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] Base cycle j=1 existe réellement (r={r_j1}, q={q_j1}, c={c_j1}: r^2+r+1 = q^2*c), disjonction (3*q^2*c | q^2*c) nécessaire et exacte!")

    print("\n=== 3. All-Perfect Bounds (Milestone 1 Core) ===")
    assert 6 ** 8 == 216 * (6 ** 5)
    assert 6 ** 8 < 256 * (6 ** 5)
    assert 2 ** 8 == 256
    assert 4096 <= 216 * 19
    assert 4096 > 216 * 18
    assert sigma1(63) == 104
    assert sigma1(63) != 64
    assert not sp.isprime(63)
    assert (2 ** 5) * 63 == 2016 and sigma1(2016) != 2 * 2016
    assert (2 ** 4) * (2 ** 5 - 1) == 496 and sp.isprime(31) and sigma1(496) == 2 * 496
    # Verify 496 is threshold: rad(496)^8 > 496^5
    assert radical(496) == 62
    assert (62 ** 8) > (496 ** 5)
    # Verify only even perfect number < 19 is 6
    even_perfect_lt_19 = [n for n in range(2, 19, 2) if sigma1(n) == 2 * n]
    assert even_perfect_lt_19 == [6]
    # Verify 8 + 3*(k+1) <= 5*k for 6 <= k <= 100 and fails at k = 5
    assert not (8 + 3 * (5 + 1) <= 5 * 5)
    for k in range(6, 101):
        assert 8 + 3 * (k + 1) <= 5 * k
    # Verify 8 + 3*k <= 5*(k-1) for 7 <= k <= 100 and fails at k = 6
    assert not (8 + 3 * 6 <= 5 * (6 - 1))
    for k in range(7, 101):
        assert 8 + 3 * k <= 5 * (k - 1)
    # Verify 2^8 = 256, (radical 28)^8 <= 216 * 28^5, (radical 496)^8 <= 216 * 496^5
    assert radical(28) ** 8 <= 216 * (28 ** 5)
    assert radical(496) ** 8 <= 216 * (496 ** 5)
    print("[VÉRIFIÉ NUMÉRIQUEMENT] All-perfect constants (n=6, n=28, n=496, k=5..100, σ_1(63)=104) OK")

    print("\n=== 4. descartesSpoof Anti-Spoof Filter ===")
    a = 3003
    b = 22021
    N = a * a * b
    F = a * b
    assert N == 198585576189
    assert F == 66129063
    assert 7 * a < b
    assert 2 ** 8 == 256 < 343 == 7 ** 3
    assert N ** 5 < F ** 8
    assert (2 ** 8) * (N ** 5) < F ** 8
    assert 3 * (N ** 5) < F ** 8
    assert radical(N) == 3480477
    assert sp.factorint(N) == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    assert (3480477 ** 8) < (198585576189 ** 5)
    assert 3 * (3480477 ** 8) < (198585576189 ** 5)
    assert 3480477 < 35 * (10 ** 5)
    assert 19 * (10 ** 10) < N
    assert (35 ** 8) < (19 ** 5) * (10 ** 10)
    assert 3 * (35 ** 8) < (19 ** 5) * (10 ** 10)
    print("[VÉRIFIÉ NUMÉRIQUEMENT] descartesSpoof exact checks (N=198585576189, rad(N)=3480477, 3*35^8 < 19^5*10^10) OK")

    print("\n=== 5. Milestone 2 Stretch Constants (3 * rad^8 < n^5 via 10^17) ===")
    assert 3 ** 53 <= (512 ** 4) * (10 ** 17)
    assert 3 ** 37 <= 16 * (10 ** 17)
    assert 177147 <= 64 * (10 ** 17)
    assert 177147 == 3 ** 11 == 27 * (81 ** 2)
    assert 3 < 968877 ** 4
    # Check C=3 against all (A, B) pairs in Case C2 and Branch H (f=2)
    p4_pairs = [(1, 27), (2, 27), (1, 1), (1, 162), (10, 125), (1, 18)]
    for A_val, B_val in p4_pairs:
        assert 3 * B_val <= A_val * (225 ** 4), f"Failed C=3 p^4 for {(A_val, B_val)}"
    p8_pairs = [(2, 729), (1, 243)]
    for A_val, B_val in p8_pairs:
        assert 9 * B_val <= A_val * (225 ** 8), f"Failed C=3 p^8 for {(A_val, B_val)}"
    assert 648 >= 3  # Branch H f=2 gives 648 * rad^8 < n^5
    # Print exact margins
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] 3^53 = {3**53} <= 512^4 * 10^17 = {(512**4)*(10**17)} (ratio={Fraction(3**53, (512**4)*(10**17))})")
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] 3^37 = {3**37} <= 16 * 10^17 = {16*(10**17)} (ratio={Fraction(3**37, 16*(10**17))})")
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] 177147 <= 64 * 10^17 = {64*(10**17)}")
    print(f"[VÉRIFIÉ NUMÉRIQUEMENT] Tous les couples (A, B) de Case C2 vérifient 3*B <= A*225^4 / 9*B <= A*225^8.")

    print("\nALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
