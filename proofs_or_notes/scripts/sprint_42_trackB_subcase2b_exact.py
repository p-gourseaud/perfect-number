#!/usr/bin/env python3
"""
Sprint 42 Track B — Fast 100% Exact Integer Census of Subcase 2B (c=1, q1 = sigma(q2^(2e2))).
Clears denominator (2*er) -> pure Python int, ZERO float, runs in <0.1s!
"""


def census_subcase2b_fast():
    by_e1 = {}
    by_er = {}
    by_ar = {}
    by_e1_er_ar = {}
    surv_e1_ge_3 = []
    surv_er_ge_3 = []

    for e2 in range(1, 15):
        x1 = 2 * e2
        for e1 in range(2, 15):
            for er in range(2, 10):
                den = 2 * er
                for b1 in range(0, 2 * e2 + 1):
                    x0 = 4 * e1 * e2 - b1
                    for br in range(0, 2 * e2 - b1 + 1):
                        mb = b1 if b1 < br else br
                        b1p = b1 - mb
                        brp = br - mb
                        diff_b = 1 if b1 != br else 0
                        for ar in range(0, 2 * e1):
                            A = 2 * e2 * ar + br
                            if A > x0 - 1:
                                break
                            # xr = (x0 + A) / (2*er), so den*xr = x0 + A
                            xr_d = x0 + A
                            # den * g_r = (2*er - 1)*xr_d - den*(x0 + (x1 if ar>0 else 0) + (1 if br>0 else 0))
                            gr_d = (2 * er - 1) * xr_d - den * (x0 + (x1 if ar > 0 else 0) + (1 if br > 0 else 0))
                            if gr_d > 0:
                                continue
                            # den * lhsE = xr_d + den*((2*e1 + 1 + ar)*x1 + brp)
                            lhsE_d = xr_d + den * ((2 * e1 + 1 + ar) * x1 + brp)
                            # max term inside radE:
                            m1 = xr_d + den * (ar * x1 + brp)
                            m2 = den * (x1 + b1p)
                            mx = m1 if m1 >= m2 else m2
                            radE_d = 2 * xr_d + den * (2 * x1 + diff_b) + mx
                            gE_d = lhsE_d - radE_d
                            if gE_d > 0:
                                continue
                            by_e1[e1] = by_e1.get(e1, 0) + 1
                            by_er[er] = by_er.get(er, 0) + 1
                            by_ar[ar] = by_ar.get(ar, 0) + 1
                            key = (e1, er, ar)
                            by_e1_er_ar[key] = by_e1_er_ar.get(key, 0) + 1
                            if e1 >= 3:
                                surv_e1_ge_3.append((e2, e1, er, b1, ar, br, gr_d, gE_d, den))
                            if er >= 3:
                                surv_er_ge_3.append((e2, e1, er, b1, ar, br, gr_d, gE_d, den))

    print("By e1:", sorted(by_e1.items()))
    print("By er:", sorted(by_er.items()))
    print("By ar:", sorted(by_ar.items()))
    print("By (e1, er, ar):", sorted(by_e1_er_ar.items()))
    print(f"Survivors with er >= 3 ({len(surv_er_ge_3)}):", surv_er_ge_3)
    print(f"Survivors with e1 >= 3 ({len(surv_e1_ge_3)} total):")
    for s in surv_e1_ge_3[:35]:
        print(" ", s)

    print("\n=== SYMBOLIC COEFF (2*er - 3)*(2*e1 - 1) - 4*er ===")
    for e1 in range(2, 8):
        row = []
        for er in range(2, 8):
            c = (2 * er - 3) * (2 * e1 - 1) - 4 * er
            row.append(f"er={er}:{c:+d}")
        print(f"  e1={e1}: " + "  ".join(row))


if __name__ == "__main__":
    census_subcase2b_fast()
