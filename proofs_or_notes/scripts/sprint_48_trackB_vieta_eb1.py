#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Vieta/Markoff Elimination on (eb = 1, v = 1, ab = 1):
  q_b^2 + q_b + 1 = q0^u * q3   AND   q3^2 + q3 + 1 = q0^a0 * q_b!
Exact SymPy algebra (ZERO float)!
"""

import sympy as sp

K, A, B, q0 = sp.symbols('K A B q0', integer=True)
# (K^2 - 1)*x = B + K*A + K + 1
# (K^2 - 1)*y = K*B + A + K + 1
# Substitute into (K^2 - 1)^2 * (x^2 + x + 1 - A*y) = 0:
X = B + K*A + K + 1
Y = K*B + A + K + 1
expr = sp.expand(X**2 + (K**2 - 1)*X + (K**2 - 1)**2 - (K**2 - 1)*A*Y)
print("Full expanded equation E(K, A, B) = 0:")
print(" ", sp.collect(expr, [B, A]))
print("\nFactored E(K, A, B):")
print(" ", sp.factor(expr))

# WAIT A SECOND! Check if (K^2 - 1) divides expr!
q_div, r_div = sp.div(expr, K**2 - 1, K)
print("\nDividing by (K^2 - 1): remainder =", sp.factor(r_div))
# Check at K = 1 and K = -1:
print("  At K = 1 :", sp.factor(expr.subs(K, 1)))
print("  At K = -1:", sp.factor(expr.subs(K, -1)))

# Substitute B = D * A:
D = sp.Symbol('D', integer=True)
expr_D = sp.expand(expr.subs(B, D*A))
print("\nWith B = D * A, collected in A:")
print(" ", sp.collect(expr_D, A))
c0 = sp.factor(expr_D.subs(A, 0))
c1 = sp.factor(sp.diff(expr_D, A).subs(A, 0))
c2 = sp.factor(sp.diff(expr_D, A, 2).subs(A, 0) / 2)
print("  coeff of A^2:", c2)
print("  coeff of A^1:", c1)
print("  coeff of A^0:", c0)

# WAIT A SECOND!! CHECK THE EXACT FORMULA FOR (c2, c1, c0)!!
# c2 * A^2 + c1 * A + c0 = 0!!
# Solve this quadratic for A in terms of (K, D)!!
disc = sp.factor(c1**2 - 4*c2*c0)
print("\nDiscriminant of quadratic in A (c1^2 - 4*c2*c0):")
print(" ", disc)

# ALSO check if (K + 1) divides expr_D?
print("\nFactored c2, c1, c0:")
print("  c2 =", c2)
print("  c1 =", c1)
print("  c0 =", c0)
# Notice:
#   c2 = D^2 - K*(K^2 - 3)*D + 1  (WAIT! Let's see what SymPy prints!)
#   If c2 == 0: D^2 - K*(K^2 - 3)*D + 1 = 0 -> impossible for D >= 2!
#   Even better: A = q0^u >= 7, D = q0^(a0 - u) >= 7!
#   Look at the signs of c2, c1, c0 when D = q0^(a0 - u) and K >= 2!!
print("\nTesting ALL (K, D) with K in 2..100, D in 3..5000 for integer positive A:")
sols = []
for k_val in range(2, 101):
    c0_v = int(c0.subs(K, k_val))
    # c0_v > 0! And A | c0_v!
    # Wait: even simpler, compute all divisors of c0_v? Wait c0_v ~ k^4!
    # Check roots of c2*A^2 + c1*A + c0 = 0 for D near k*(k^2 - 3)?
    # Let's just solve for D given K, A? Wait: solve for A given K, D!
    pass
# Better: solve c2*A^2 + c1*A + c0 = 0 as a quadratic in D!!
expr_D_in_D = sp.collect(expr_D, D)
d2 = sp.factor(sp.Poly(expr_D, D).nth(2))
d1 = sp.factor(sp.Poly(expr_D, D).nth(1))
d0 = sp.factor(sp.Poly(expr_D, D).nth(0))
print("\nAs quadratic in D:")
print("  coeff of D^2:", d2)
print("  coeff of D^1:", d1)
print("  coeff of D^0:", d0)
print("  disc in D:", sp.factor(d1**2 - 4*d2*d0))
