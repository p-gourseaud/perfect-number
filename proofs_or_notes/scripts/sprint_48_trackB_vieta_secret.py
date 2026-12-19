#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B: Unlocking the EXACT algebraic secret behind
  x^2 + x + 1 = A * y   AND   y^2 + y + 1 = B * x   (with A = q0^u, B = q0^a0 = D * A)!
Zero float, 100% SymPy + int.
"""

import sympy as sp

A, s, t = sp.symbols('A s t', integer=True)
# Relations: s*t = A^2 + A + 1,  K = (s + t + 1)/A,  Z = t - s
K = (s + t + 1) / A
Z = t - s

for sign_name, sign in [('+Z', +1), ('-Z', -1)]:
    D_expr = sp.together((A*K**3 - 3*A*K - (K + 1)**2 + sign*(K**2 - 1)*Z) / (2*A))
    # Reduce numerator modulo (s*t - A^2 - A - 1)!
    num, den = sp.fraction(D_expr)
    # Substitute t -> ... via Polynomial division wrt s*t - (A^2+A+1)
    # Better: express in terms of u = s + t, v = s*t = A^2+A+1, and t - s!
    # Wait: compute num mod (s*t - (A^2 + A + 1)) using Groebner basis or sp.reduced!
    rem = sp.reduced(num, [s*t - (A**2 + A + 1)], s, t, A)[1]
    print(f"\nSign {sign_name}:")
    print("  D = (", sp.factor(rem), ") / (", sp.factor(den), ")")

    # Also compute x and y!
    B = D_expr * A
    x_expr = sp.together((B + K*A + K + 1) / (K**2 - 1))
    nx, dx = sp.fraction(x_expr)
    rx = sp.reduced(nx, [s*t - (A**2 + A + 1)], s, t, A)[1]
    print("  x = (", sp.factor(rx), ") / (", sp.factor(dx), ")")

    y_expr = sp.together((K*B + A + K + 1) / (K**2 - 1))
    ny, dy = sp.fraction(y_expr)
    ry = sp.reduced(ny, [s*t - (A**2 + A + 1)], s, t, A)[1]
    print("  y = (", sp.factor(ry), ") / (", sp.factor(dy), ")")

# ALSO check all integer solutions (x, y) to x^2 + x + 1 = A*y, y^2 + y + 1 = B*x
# with A in 3..50, x < y <= 5000 (not filtering by K <= 2*A + 2 just to verify!)
print("\nDirect brute-force check of x^2+x+1 = A*y, y^2+y+1 = D*A*x for A in 3..30, x < y, x <= 5000:")
bf = []
for A_v in range(3, 31):
    for x_v in range(2, 5001):
        if (x_v*x_v + x_v + 1) % A_v == 0:
            y_v = (x_v*x_v + x_v + 1) // A_v
            if y_v > x_v and (y_v*y_v + y_v + 1) % (A_v * x_v) == 0:
                D_v = (y_v*y_v + y_v + 1) // (A_v * x_v)
                K_v = (y_v + A_v + 1) // x_v
                bf.append((A_v, D_v, K_v, x_v, y_v))
print(f"  Total direct solutions (A in 3..30, x <= 5000): {len(bf)}")
for h in bf[:20]:
    print("   ", h)
