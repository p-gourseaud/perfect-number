#!/usr/bin/env python3
"""
Deterministic generator for publication-grade SVG figures in `docs/figures/`.

Uses only the Python standard library (`math`, `os`, `re`, `xml.sax.saxutils`)
so it runs identically anywhere without external plotting dependencies.

Generated figures:
  1. docs/figures/radical_bounds_comparison.svg
     Two-panel quantitative plot of effective exponents log(bound)/log(n)
     comparing Luca-Pomerance (2010), Acquaah-Konyagin (2012), Klurman (2016),
     this work's sharp 5/8 bound (2^21 rad(n)^8 < n^5), and Taylor (Dec. 2026),
     including even perfect sharpness points (n_5, n_6), Descartes' odd spoof
     (formal F and true rad(N)), and the exact crossover at n = 2^(401477/13).
  2. docs/figures/odd_perfect_regime_atlas.svg
     Phase-space coverage atlas of odd perfect numbers n = p^alpha m^2 matching
     `Strategy.Proofs.AssemblyStatus` (Part A effective abc: 6 flat locks vs
     Part B JointRadicalBound: 5 flat locks, and honest open frontiers).
"""

from __future__ import annotations

import math
import os
import re
from xml.sax.saxutils import escape

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_DIR = os.path.join(REPO_ROOT, "docs", "figures")

# Okabe-Ito inspired colorblind-safe palette
C_INK = "#0F172A"
C_MUTED = "#475569"
C_GRID = "#E2E8F0"
C_BORDER = "#CBD5E1"
C_BG = "#FFFFFF"
C_PANEL_BG = "#FAFCFF"

C_BLUE = "#0072B2"       # Our 5/8 bound (primary)
C_VERMILION = "#D55E00"  # Taylor (Dec. 2026) / Descartes true rad
C_CRIMSON = "#B91C1C"    # Descartes formal radical F
C_TEAL = "#009E73"       # Even perfect numbers
C_PURPLE = "#7C3AED"     # Klurman (2016) 9/14
C_SLATE = "#64748B"      # Luca-Pomerance (2010) 17/26
C_GRAY = "#94A3B8"       # Acquaah-Konyagin (2012) 2/3

# Atlas semantic fills / strokes
GREEN_BG, GREEN_STROKE, GREEN_TEXT = "#DCFCE7", "#15803D", "#14532D"
BLUE_BG, BLUE_STROKE, BLUE_TEXT = "#DBEAFE", "#1D4ED8", "#1E3A8A"
RED_BG, RED_STROKE, RED_TEXT = "#FEE2E2", "#B91C1C", "#7F1D1D"
WARN_BG, WARN_STROKE, WARN_TEXT = "#FEF3C7", "#B45309", "#78350F"

FONT_SANS = (
    "system-ui, -apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif"
)


def rich(text: str) -> str:
    """Convert lightweight ^{...} and _{...} markup into crisp SVG <tspan>s."""
    out: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] in ("^", "_") and i + 1 < n and text[i + 1] == "{":
            end = text.find("}", i + 2)
            if end != -1:
                inner = escape(text[i + 2 : end])
                shift = "super" if text[i] == "^" else "sub"
                out.append(
                    f'<tspan baseline-shift="{shift}" font-size="73%">{inner}</tspan>'
                )
                i = end + 1
                continue
        m = re.search(r"[\^_]\{", text[i:])
        if m:
            out.append(escape(text[i : i + m.start()]))
            i += m.start()
        else:
            out.append(escape(text[i:]))
            break
    return "".join(out)


def assert_mathematical_invariants() -> dict[str, float]:
    """Verify exact mathematical coordinates from the Lean-checked theorems."""
    n5 = 33_550_336
    r5 = 16_382
    n6 = 8_589_869_056
    r6 = 262_142
    n7 = (2**18) * (2**19 - 1)
    r7 = 2 * (2**19 - 1)
    n_desc = 22_021 * (3_003**2)
    f_desc = 22_021 * 3_003
    r_desc = 3_003 * 19 * 61

    assert n_desc == 198_585_576_189
    assert f_desc == 66_129_063
    assert r_desc == 3_480_477
    assert 8_195 * (r5**8) < n5**5 < 8_196 * (r5**8) < (2**21) * (r5**8)
    assert (2**21) * (r6**8) < 2_097_200 * (r6**8) < n6**5 < (2**22) * (r6**8)
    assert (2**21) * (r7**8) < n7**5
    assert 146 * (n_desc**5) < (2**21) * (r_desc**8)
    assert (r_desc**50) < (n_desc**31)
    assert (n_desc**31) < (f_desc**50)
    # New 8/13 odd-perfect Descartes anti-spoof invariants
    assert (10**11) * (n_desc**8) < (f_desc**13)
    assert (r_desc**13) < (n_desc**8) < 220_000 * (r_desc**13)
    assert 9 * (n_desc**8) < (2**21) * (r_desc**13)
    # New 11/18 odd-perfect Descartes anti-spoof invariants
    assert (10**16) * (n_desc**11) < (f_desc**18)
    assert (r_desc**18) < (n_desc**11)
    assert 29_653 * (n_desc**11) < (10**11) * (r_desc**18)
    assert 40_755 * (n_desc**11) < (2**37) * (r_desc**18)
    assert 4_882 * (n_desc**8) < (2**30) * (r_desc**13)
    assert 584 * (n_desc**5) < (2**23) * (r_desc**8)

    c_taylor = (100_049 / 122) * math.log10(2)
    c_ours_all = -(21 / 8) * math.log10(2)
    c_ours_813 = -(30 / 13) * math.log10(2)
    c_ours_1118 = -(37 / 18) * math.log10(2)
    c_lp = math.log10(2)
    c_ak = (1 / 6) * math.log10(3)

    x_cross_taylor_ours = (c_taylor - c_ours_all) / (5 / 8 - 73 / 122)
    x_cross_taylor_813 = (c_taylor - (-(21 / 13) * math.log10(2))) / (8 / 13 - 73 / 122)
    x_cross_taylor_1118 = (c_taylor - c_ours_1118) / (11 / 18 - 73 / 122)
    x_cross_taylor_triv = c_taylor / (1.0 - 73 / 122)
    x_cross_taylor_ak = (c_taylor - c_ak) / (2 / 3 - 73 / 122)
    x_cross_taylor_lp = (c_taylor - c_lp) / (17 / 26 - 73 / 122)

    assert abs(x_cross_taylor_ours - (401_477 / 13) * math.log10(2)) < 1e-9
    assert 9296.65 < x_cross_taylor_ours < 9296.67
    assert abs(x_cross_taylor_813 - (1_303_199 / 27) * math.log10(2)) < 1e-9
    assert 14529.70 < x_cross_taylor_813 < 14529.71
    assert abs(x_cross_taylor_1118 - (451_349 / 7) * math.log10(2)) < 1e-9
    assert 19409.94 < x_cross_taylor_1118 < 19409.95
    assert 614.64 < x_cross_taylor_triv < 614.66
    assert 3612.9 < x_cross_taylor_ak < 3613.1
    assert 4443.7 < x_cross_taylor_lp < 4443.9

    return {
        "c_taylor": c_taylor,
        "c_ours_all": c_ours_all,
        "c_ours_813": c_ours_813,
        "c_ours_1118": c_ours_1118,
        "c_lp": c_lp,
        "c_ak": c_ak,
        "x_cross_taylor_ours": x_cross_taylor_ours,
        "x_cross_taylor_813": x_cross_taylor_813,
        "x_cross_taylor_1118": x_cross_taylor_1118,
        "x_cross_taylor_triv": x_cross_taylor_triv,
        "x_cross_taylor_ak": x_cross_taylor_ak,
        "x_cross_taylor_lp": x_cross_taylor_lp,
        "n5_x": math.log10(n5),
        "n5_y": math.log10(r5) / math.log10(n5),
        "n6_x": math.log10(n6),
        "n6_y": math.log10(r6) / math.log10(n6),
        "n7_x": math.log10(n7),
        "n7_y": math.log10(r7) / math.log10(n7),
        "desc_x": math.log10(n_desc),
        "desc_f_y": math.log10(f_desc) / math.log10(n_desc),
        "desc_r_y": math.log10(r_desc) / math.log10(n_desc),
    }


def svg_polyline(pts: list[tuple[float, float]]) -> str:
    return " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)


def generate_radical_bounds_svg(m: dict[str, float]) -> str:
    W, H = 1180, 540
    lines: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
        f'viewBox="0 0 {W} {H}" role="img" '
        f'aria-label="Quantitative comparison of unconditional radical upper bounds for perfect numbers">',
        "<defs>",
        '  <clipPath id="clipA"><rect x="74" y="102" width="466" height="332"/></clipPath>',
        '  <clipPath id="clipB"><rect x="652" y="102" width="496" height="332"/></clipPath>',
        "</defs>",
        f'<rect x="1" y="1" width="{W - 2}" height="{H - 2}" rx="12" fill="{C_BG}" stroke="{C_GRID}" stroke-width="1.5"/>',
        f'<text x="{W / 2}" y="34" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="18" font-weight="700" fill="{C_INK}">Unconditional Radical Upper Bounds for Perfect Numbers (11/18 &amp; 8/13 Odd, 5/8 All)</text>',
        f'<text x="{W / 2}" y="55" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="12.5" fill="{C_MUTED}">{rich("Effective exponent  log(bound(n)) / log(n)  —  New odd-perfect 11/18 bound (2^{37} rad^{18} < n^{11}), 2^{30} at 8/13, and Taylor crossover at 10^{19409.9}")}</text>',
    ]

    # =========================================================================
    # PANEL A: Sharpness & Anti-Spoof Regime (log10 n in [6, 18], y in [0.48, 0.72])
    # =========================================================================
    ax0, ay0, aw, ah = 74.0, 102.0, 466.0, 332.0
    ax_min, ax_max = 6.0, 18.0
    ay_min, ay_max = 0.48, 0.72

    def map_a(x: float, y: float) -> tuple[float, float]:
        px = ax0 + (x - ax_min) / (ax_max - ax_min) * aw
        py = ay0 + (ay_max - y) / (ay_max - ay_min) * ah
        return px, py

    lines.append(
        f'<text x="{ax0 + aw / 2:.1f}" y="88" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="13.5" font-weight="600" fill="{C_INK}">{rich("A. Sharpness & Anti-Spoof Regime (10^{6} ≤ n ≤ 10^{18})")}</text>'
    )
    lines.append(
        f'<rect x="{ax0}" y="{ay0}" width="{aw}" height="{ah}" fill="{C_PANEL_BG}" stroke="{C_BORDER}" stroke-width="1"/>'
    )

    for yv in [0.50, 0.55, 0.60, 0.65, 0.70]:
        _, py = map_a(ax_min, yv)
        lines.append(f'<line x1="{ax0}" y1="{py:.2f}" x2="{ax0 + aw}" y2="{py:.2f}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(
            f'<text x="{ax0 - 8}" y="{py + 4:.2f}" text-anchor="end" font-family="{FONT_SANS}" '
            f'font-size="11" fill="{C_MUTED}">{yv:.2f}</text>'
        )
    for xv in [6, 8, 10, 12, 14, 16, 18]:
        px, _ = map_a(xv, ay_min)
        lines.append(f'<line x1="{px:.2f}" y1="{ay0}" x2="{px:.2f}" y2="{ay0 + ah}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(
            f'<text x="{px:.2f}" y="{ay0 + ah + 17}" text-anchor="middle" font-family="{FONT_SANS}" '
            f'font-size="11" fill="{C_MUTED}">{rich(f"10^{{{xv}}}")}</text>'
        )

    lines.append(
        f'<text x="{ax0 + aw / 2:.1f}" y="{ay0 + ah + 37}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="11.5" font-weight="500" fill="{C_INK}">Magnitude n</text>'
    )
    lines.append(
        f'<text x="22" y="{ay0 + ah / 2:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="11.5" font-weight="500" fill="{C_INK}" transform="rotate(-90 22 {ay0 + ah / 2:.1f})">Effective exponent  log(bound) / log(n)</text>'
    )

    lines.append('<g clip-path="url(#clipA)">')

    # Shaded permissible zone below our 2^21 curve for n > n5
    xs_a_valid = [m["n5_x"] + (ax_max - m["n5_x"]) * i / 120 for i in range(121)]
    poly_a = [map_a(x, 5 / 8 + m["c_ours_all"] / x) for x in xs_a_valid]
    poly_a.append(map_a(ax_max, ay_min))
    poly_a.append(map_a(m["n5_x"], ay_min))
    lines.append(f'<polygon points="{svg_polyline(poly_a)}" fill="{C_BLUE}" fill-opacity="0.06"/>')

    # Vertical Lean lower bound n >= 10^17 (drawn first so labels sit cleanly left of it)
    px17, _ = map_a(17.0, ay_min)
    lines.append(
        f'<line x1="{px17:.2f}" y1="{ay0}" x2="{px17:.2f}" y2="{ay0 + ah}" '
        f'stroke="#334155" stroke-width="1.2" stroke-dasharray="4,3"/>'
    )
    lines.append(
        f'<text x="{px17 - 6:.1f}" y="{ay0 + ah - 8:.1f}" text-anchor="end" font-family="{FONT_SANS}" '
        f'font-size="9.8" font-weight="600" fill="#334155">{rich("Lean bound: n ≥ 10^{17}")}</text>'
    )

    # Reference horizontal line 5/8 = 0.625
    _, py_58 = map_a(ax_min, 5 / 8)
    lines.append(
        f'<line x1="{ax0}" y1="{py_58:.2f}" x2="{ax0 + aw}" y2="{py_58:.2f}" '
        f'stroke="{C_BLUE}" stroke-opacity="0.45" stroke-width="1.2" stroke-dasharray="4,4"/>'
    )
    lines.append(
        f'<text x="{ax0 + 8}" y="{py_58 - 4:.2f}" font-family="{FONT_SANS}" font-size="10" '
        f'fill="{C_BLUE}" fill-opacity="0.85">asymptote 5/8 = 0.625</text>'
    )

    # Klurman asymptote 9/14 (right-aligned cleanly LEFT of x=17 line)
    _, py_kl = map_a(ax_min, 9 / 14)
    lines.append(
        f'<line x1="{ax0}" y1="{py_kl:.2f}" x2="{ax0 + aw}" y2="{py_kl:.2f}" '
        f'stroke="{C_PURPLE}" stroke-width="1.5" stroke-dasharray="3,3"/>'
    )
    lines.append(
        f'<text x="{px17 - 6:.1f}" y="{py_kl - 5:.2f}" text-anchor="end" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_PURPLE}">Klurman (2016) 9/14</text>'
    )

    # Luca-Pomerance (2010): 17/26 + log10(2)/x
    xs_a = [ax_min + (ax_max - ax_min) * i / 160 for i in range(161)]
    pts_lp_a = [map_a(x, 17 / 26 + m["c_lp"] / x) for x in xs_a]
    lines.append(
        f'<polyline points="{svg_polyline(pts_lp_a)}" fill="none" stroke="{C_SLATE}" '
        f'stroke-width="1.8" stroke-dasharray="7,4"/>'
    )
    lx_lp, ly_lp = map_a(14.3, 17 / 26 + m["c_lp"] / 14.3)
    lines.append(
        f'<text x="{lx_lp:.1f}" y="{ly_lp - 6:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_SLATE}">{rich("Luca–Pomerance (2010): 2n^{17/26}")}</text>'
    )

    # Even perfect curve: rad(n) ~ sqrt(8n) => 0.5 + 1.5*log10(2)/x
    pts_ev_a = [map_a(x, 0.5 + 1.5 * math.log10(2) / x) for x in xs_a]
    lines.append(
        f'<polyline points="{svg_polyline(pts_ev_a)}" fill="none" stroke="{C_TEAL}" '
        f'stroke-width="1.6" stroke-opacity="0.75"/>'
    )
    lx_ev, ly_ev = map_a(14.2, 0.5 + 1.5 * math.log10(2) / 14.2)
    lines.append(
        f'<text x="{lx_ev:.1f}" y="{ly_ev + 15:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_TEAL}">Even perfect: rad(n) ≈ √(8n)</text>'
    )

    # Our new odd-perfect 11/18 bound: 2^37 rad(n)^18 < n^11
    pts_1118_a = [map_a(x, 11 / 18 + m["c_ours_1118"] / x) for x in xs_a_valid]
    lines.append(
        f'<polyline points="{svg_polyline(pts_1118_a)}" fill="none" stroke="{C_BLUE}" '
        f'stroke-width="2.8"/>'
    )
    # Upgraded odd-perfect 8/13 bound: 2^30 rad(n)^13 < n^8
    pts_813_a = [map_a(x, 8 / 13 + m["c_ours_813"] / x) for x in xs_a_valid]
    lines.append(
        f'<polyline points="{svg_polyline(pts_813_a)}" fill="none" stroke="#2563EB" '
        f'stroke-width="1.6" stroke-dasharray="5,3"/>'
    )
    # Palomar 5/8 bound 2^21 rad(n)^8 < n^5 (all perfect n > n5)
    xs_pre = [ax_min + (m["n5_x"] - ax_min) * i / 30 for i in range(31)]
    pts_ours_pre = [map_a(x, 5 / 8 + m["c_ours_all"] / x) for x in xs_pre]
    pts_ours_post = [map_a(x, 5 / 8 + m["c_ours_all"] / x) for x in xs_a_valid]
    lines.append(
        f'<polyline points="{svg_polyline(pts_ours_pre)}" fill="none" stroke="#60A5FA" '
        f'stroke-width="1.3" stroke-dasharray="3,3" stroke-opacity="0.5"/>'
    )
    lines.append(
        f'<polyline points="{svg_polyline(pts_ours_post)}" fill="none" stroke="#60A5FA" '
        f'stroke-width="1.4" stroke-dasharray="3,3"/>'
    )
    # Curve label centered well LEFT of x=17 and BELOW Descartes true rad callout
    lx_o, ly_o = map_a(14.3, 11 / 18 + m["c_ours_1118"] / 14.3)
    lines.append(
        f'<text x="{lx_o:.1f}" y="{ly_o + 15:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10.0" font-weight="700" fill="{C_BLUE}">{rich("Odd 11/18: 2^{37} rad^{18} < n^{11}")}</text>'
    )

    # Points: n5, n6, n7
    p5x, p5y = map_a(m["n5_x"], m["n5_y"])
    p6x, p6y = map_a(m["n6_x"], m["n6_y"])
    p7x, p7y = map_a(m["n7_x"], m["n7_y"])

    # n5 marker + callout
    lines.append(f'<line x1="{p5x:.1f}" y1="{p5y:.1f}" x2="{p5x + 6:.1f}" y2="{p5y - 34:.1f}" stroke="{C_VERMILION}" stroke-width="1"/>')
    lines.append(f'<circle cx="{p5x:.2f}" cy="{p5y:.2f}" r="4.8" fill="{C_BG}" stroke="{C_VERMILION}" stroke-width="2.2"/>')
    lines.append(
        f'<text x="{p5x - 32:.1f}" y="{p5y - 39:.1f}" font-family="{FONT_SANS}" font-size="10" '
        f'font-weight="600" fill="{C_VERMILION}">{rich("n_{5} = 3.36×10^{7} (fails 2^{21})")}</text>'
    )

    # n6 marker + callout
    lines.append(f'<line x1="{p6x:.1f}" y1="{p6y:.1f}" x2="{p6x - 14:.1f}" y2="{p6y + 42:.1f}" stroke="{C_TEAL}" stroke-width="1"/>')
    lines.append(f'<circle cx="{p6x:.2f}" cy="{p6y:.2f}" r="5.2" fill="{C_TEAL}" stroke="{C_BG}" stroke-width="1.6"/>')
    lines.append(
        f'<text x="{p6x - 18:.1f}" y="{p6y + 55:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" font-weight="600" fill="{C_TEAL}">{rich("n_{6} = 8.59×10^{9}")}</text>'
    )
    lines.append(
        f'<text x="{p6x - 18:.1f}" y="{p6y + 68:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="9.5" fill="{C_MUTED}">{rich("(sharp: gap < 10^{-6})")}</text>'
    )

    # n7 marker
    lines.append(f'<circle cx="{p7x:.2f}" cy="{p7y:.2f}" r="3.5" fill="{C_TEAL}" stroke="{C_BG}" stroke-width="1.2"/>')

    # Descartes spoof connector & markers
    dfx, dfy = map_a(m["desc_x"], m["desc_f_y"])
    drx, dry = map_a(m["desc_x"], m["desc_r_y"])
    lines.append(
        f'<line x1="{dfx:.2f}" y1="{dfy:.2f}" x2="{drx:.2f}" y2="{dry:.2f}" '
        f'stroke="{C_CRIMSON}" stroke-width="1.2" stroke-dasharray="2,2"/>'
    )
    s = 5.2
    diamond = f"{dfx:.2f},{dfy - s:.2f} {dfx + s:.2f},{dfy:.2f} {dfx:.2f},{dfy + s:.2f} {dfx - s:.2f},{dfy:.2f}"
    lines.append(f'<polygon points="{diamond}" fill="{C_CRIMSON}" stroke="{C_BG}" stroke-width="1.2"/>')
    lines.append(
        f'<text x="{dfx + 10:.1f}" y="{dfy + 4:.1f}" font-family="{FONT_SANS}" font-size="10" '
        f'font-weight="600" fill="{C_CRIMSON}">Descartes formal F (0.692)</text>'
    )
    lines.append(
        f'<rect x="{drx - 4.3:.2f}" y="{dry - 4.3:.2f}" width="8.6" height="8.6" '
        f'fill="{C_VERMILION}" stroke="{C_BG}" stroke-width="1.2"/>'
    )
    # Placed comfortably higher so clear air sits above the blue curve label
    lines.append(f'<line x1="{drx + 5:.1f}" y1="{dry - 3:.1f}" x2="{drx + 26:.1f}" y2="{dry - 32:.1f}" stroke="{C_VERMILION}" stroke-width="1"/>')
    lines.append(
        f'<text x="{drx + 29:.1f}" y="{dry - 36:.1f}" font-family="{FONT_SANS}" font-size="10" '
        f'font-weight="600" fill="{C_VERMILION}">Descartes true rad(N) (0.579)</text>'
    )
    lines.append(
        f'<text x="{drx + 29:.1f}" y="{dry - 23:.1f}" font-family="{FONT_SANS}" font-size="9.3" '
        f'fill="{C_MUTED}">{rich("violates 2^{21} curve by >146×")}</text>'
    )

    lines.append("</g>")  # end clipA

    # =========================================================================
    # PANEL B: Macro Crossover Regime (log10(log10 n) in [1, 5], y in [0.55, 1.05])
    # =========================================================================
    bx0, by0, bw, bh = 652.0, 102.0, 496.0, 332.0
    bu_min, bu_max = 1.0, 5.0
    by_min, by_max = 0.55, 1.05

    def map_b(log10_n: float, y: float) -> tuple[float, float]:
        u = math.log10(log10_n)
        px = bx0 + (u - bu_min) / (bu_max - bu_min) * bw
        py = by0 + (by_max - y) / (by_max - by_min) * bh
        return px, py

    lines.append(
        f'<text x="{bx0 + bw / 2:.1f}" y="88" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="13.5" font-weight="600" fill="{C_INK}">{rich("B. Macro Crossover with Taylor (Dec. 2026)  (10 ≤ log_{10} n ≤ 10^{5})")}</text>'
    )
    lines.append(
        f'<rect x="{bx0}" y="{by0}" width="{bw}" height="{bh}" fill="{C_PANEL_BG}" stroke="{C_BORDER}" stroke-width="1"/>'
    )

    for yv in [0.60, 0.70, 0.80, 0.90, 1.00]:
        _, py = map_b(10.0, yv)
        lines.append(f'<line x1="{bx0}" y1="{py:.2f}" x2="{bx0 + bw}" y2="{py:.2f}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(
            f'<text x="{bx0 - 8}" y="{py + 4:.2f}" text-anchor="end" font-family="{FONT_SANS}" '
            f'font-size="11" fill="{C_MUTED}">{yv:.2f}</text>'
        )
    for exp_u, lbl in [(1, "10"), (2, "10^{2}"), (3, "10^{3}"), (4, "10^{4}"), (5, "10^{5}")]:
        px, _ = map_b(10**exp_u, by_min)
        lines.append(f'<line x1="{px:.2f}" y1="{by0}" x2="{px:.2f}" y2="{by0 + bh}" stroke="{C_GRID}" stroke-width="1"/>')
        lines.append(
            f'<text x="{px:.2f}" y="{by0 + bh + 17}" text-anchor="middle" font-family="{FONT_SANS}" '
            f'font-size="11" fill="{C_MUTED}">{rich(lbl)}</text>'
        )
    lines.append(
        f'<text x="{bx0 + bw / 2:.1f}" y="{by0 + bh + 37}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="11.5" font-weight="500" fill="{C_INK}">{rich("Magnitude  log_{10} n  (logarithmic scale)")}</text>'
    )

    lines.append('<g clip-path="url(#clipB)">')

    # Shaded advantage region (our new 11/18 odd bound sharper than Taylor)
    us_adv = [bu_min + (math.log10(m["x_cross_taylor_1118"]) - bu_min) * i / 160 for i in range(161)]
    poly_b_top = [map_b(10**u, min(by_max, 73 / 122 + m["c_taylor"] / (10**u))) for u in us_adv]
    poly_b_bot = [map_b(10**u, 11 / 18 + m["c_ours_1118"] / (10**u)) for u in reversed(us_adv)]
    lines.append(f'<polygon points="{svg_polyline(poly_b_top + poly_b_bot)}" fill="{C_BLUE}" fill-opacity="0.09"/>')

    # Shaded post-crossover region (Taylor sharper)
    us_post = [math.log10(m["x_cross_taylor_1118"]) + (bu_max - math.log10(m["x_cross_taylor_1118"])) * i / 60 for i in range(61)]
    poly_t_top = [map_b(10**u, 11 / 18 + m["c_ours_1118"] / (10**u)) for u in us_post]
    poly_t_bot = [map_b(10**u, 73 / 122 + m["c_taylor"] / (10**u)) for u in reversed(us_post)]
    lines.append(f'<polygon points="{svg_polyline(poly_t_top + poly_t_bot)}" fill="{C_VERMILION}" fill-opacity="0.12"/>')

    # Trivial bound y = 1.00
    _, py_triv = map_b(10.0, 1.0)
    lines.append(
        f'<line x1="{bx0}" y1="{py_triv:.2f}" x2="{bx0 + bw}" y2="{py_triv:.2f}" '
        f'stroke="#64748B" stroke-width="1.2" stroke-dasharray="5,4"/>'
    )
    lines.append(
        f'<text x="{bx0 + 10}" y="{py_triv - 5:.2f}" font-family="{FONT_SANS}" font-size="10" '
        f'fill="#64748B">Trivial bound: rad(n) = n</text>'
    )

    us_b = [bu_min + (bu_max - bu_min) * i / 240 for i in range(241)]
    xs_b = [10**u for u in us_b]

    pts_ak_b = [map_b(x, 2 / 3 + m["c_ak"] / x) for x in xs_b]
    lines.append(
        f'<polyline points="{svg_polyline(pts_ak_b)}" fill="none" stroke="{C_GRAY}" '
        f'stroke-width="1.4" stroke-dasharray="8,3,2,3"/>'
    )
    pts_lp_b = [map_b(x, 17 / 26 + m["c_lp"] / x) for x in xs_b]
    lines.append(
        f'<polyline points="{svg_polyline(pts_lp_b)}" fill="none" stroke="{C_SLATE}" '
        f'stroke-width="1.6" stroke-dasharray="6,4"/>'
    )
    _, py_kl_b = map_b(10.0, 9 / 14)
    lines.append(
        f'<line x1="{bx0}" y1="{py_kl_b:.2f}" x2="{bx0 + bw}" y2="{py_kl_b:.2f}" '
        f'stroke="{C_PURPLE}" stroke-width="1.4" stroke-dasharray="3,3"/>'
    )

    pts_ours_b = [map_b(x, 5 / 8 + m["c_ours_all"] / x) for x in xs_b]
    lines.append(f'<polyline points="{svg_polyline(pts_ours_b)}" fill="none" stroke="#60A5FA" stroke-width="1.3" stroke-dasharray="3,3"/>')

    pts_813_b = [map_b(x, 8 / 13 + m["c_ours_813"] / x) for x in xs_b]
    lines.append(f'<polyline points="{svg_polyline(pts_813_b)}" fill="none" stroke="#2563EB" stroke-width="1.6" stroke-dasharray="5,3"/>')

    pts_1118_b = [map_b(x, 11 / 18 + m["c_ours_1118"] / x) for x in xs_b]
    lines.append(f'<polyline points="{svg_polyline(pts_1118_b)}" fill="none" stroke="{C_BLUE}" stroke-width="2.8"/>')

    pts_tay_b = [map_b(x, 73 / 122 + m["c_taylor"] / x) for x in xs_b if 73 / 122 + m["c_taylor"] / x <= by_max + 0.08]
    lines.append(f'<polyline points="{svg_polyline(pts_tay_b)}" fill="none" stroke="{C_VERMILION}" stroke-width="2.6"/>')

    # Right-side asymptote labels
    rx_end = bx0 + bw - 6
    _, py_ak_r = map_b(1e5, 2 / 3)
    _, py_1118_r = map_b(1e5, 11 / 18)
    _, py_t_r = map_b(1e5, 73 / 122)
    lines.append(f'<text x="{rx_end}" y="{py_ak_r - 4:.1f}" text-anchor="end" font-family="{FONT_SANS}" font-size="9.3" fill="#64748B">2/3, 17/26, 9/14, 5/8, 8/13</text>')
    lines.append(f'<text x="{rx_end}" y="{py_1118_r - 6:.1f}" text-anchor="end" font-family="{FONT_SANS}" font-size="10" font-weight="700" fill="{C_BLUE}">11/18 (0.611)</text>')
    lines.append(f'<text x="{rx_end}" y="{py_t_r + 14:.1f}" text-anchor="end" font-family="{FONT_SANS}" font-size="10" font-weight="700" fill="{C_VERMILION}">73/122 (0.598)</text>')

    # Shaded region callout (left open area)
    cx_adv, cy_adv = map_b(85.0, 0.84)
    lines.append(
        f'<text x="{cx_adv:.1f}" y="{cy_adv:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="11.5" font-weight="700" fill="{C_BLUE}">Odd 11/18 bound strictly sharper</text>'
    )
    lines.append(
        f'<text x="{cx_adv:.1f}" y="{cy_adv + 15:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_MUTED}">+10,113 orders of magnitude over 5/8</text>'
    )
    lines.append(
        f'<text x="{cx_adv:.1f}" y="{cy_adv + 30:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_MUTED}">{rich("(n < 10^{19409.94})")}</text>'
    )

    # Landmark 1: Lean bound 10^17
    px_b17, _ = map_b(17.0, by_min)
    lines.append(
        f'<line x1="{px_b17:.2f}" y1="{by0 + bh - 46:.1f}" x2="{px_b17:.2f}" y2="{by0 + bh}" '
        f'stroke="#334155" stroke-width="1.1" stroke-dasharray="3,2"/>'
    )
    lines.append(
        f'<text x="{px_b17 + 4:.1f}" y="{by0 + bh - 8:.1f}" font-family="{FONT_SANS}" '
        f'font-size="9.5" fill="#334155">{rich("10^{17} (Lean)")}</text>'
    )

    # Landmark 2: Taylor crosses trivial at 614.65
    ptx, pty = map_b(m["x_cross_taylor_triv"], 1.0)
    lines.append(f'<circle cx="{ptx:.2f}" cy="{pty:.2f}" r="3.8" fill="{C_VERMILION}" stroke="{C_BG}" stroke-width="1.2"/>')
    lines.append(
        f'<text x="{ptx + 8:.1f}" y="{pty - 7:.1f}" font-family="{FONT_SANS}" font-size="9.8" '
        f'font-weight="600" fill="{C_VERMILION}">{rich("Taylor < n at 10^{615}")}</text>'
    )

    # Landmark 3: Ochem-Rao 10^1500 — callout placed cleanly in WIDE OPEN upper-right space!
    por_x, por_y = map_b(1500.0, 73 / 122 + m["c_taylor"] / 1500.0)
    lines.append(
        f'<line x1="{por_x:.2f}" y1="{por_y:.2f}" x2="{por_x:.2f}" y2="{by0 + bh}" '
        f'stroke="#475569" stroke-width="1.1" stroke-dasharray="3,3"/>'
    )
    lines.append(f'<circle cx="{por_x:.2f}" cy="{por_y:.2f}" r="4.2" fill="{C_VERMILION}" stroke="{C_BG}" stroke-width="1.3"/>')
    # Leader line up-right to (log10_n=3200, y=0.918) — completely clear of Exact crossover box
    olx, oly = map_b(3200.0, 0.918)
    lines.append(f'<line x1="{por_x + 3:.1f}" y1="{por_y - 4:.1f}" x2="{olx - 5:.1f}" y2="{oly + 4:.1f}" stroke="#475569" stroke-width="1"/>')
    lines.append(
        f'<text x="{olx:.1f}" y="{oly:.1f}" font-family="{FONT_SANS}" font-size="10" '
        f'font-weight="600" fill="#334155">{rich("Ochem–Rao: n > 10^{1500}")}</text>'
    )
    lines.append(
        f'<text x="{olx:.1f}" y="{oly + 13.5:.1f}" font-family="{FONT_SANS}" font-size="9.5" '
        f'fill="{C_VERMILION}">{rich("(Taylor β_{eff} = 0.763)")}</text>'
    )

    # Landmark 4: Exact 11/18 crossover 10^19409.94 — callout box cleanly positioned in right-middle open space
    cx_x, cx_y = map_b(m["x_cross_taylor_1118"], 11 / 18 + m["c_ours_1118"] / m["x_cross_taylor_1118"])
    lines.append(
        f'<line x1="{cx_x:.2f}" y1="{cx_y:.2f}" x2="{cx_x:.2f}" y2="{by0 + bh}" '
        f'stroke="{C_INK}" stroke-width="1.3" stroke-dasharray="4,3"/>'
    )
    lines.append(f'<circle cx="{cx_x:.2f}" cy="{cx_y:.2f}" r="5.5" fill="#FACC15" stroke="{C_INK}" stroke-width="1.8"/>')

    # Put box cleanly in right-middle open space (x: 944..1142, y: 248..292)
    bx_box, by_box, bw_box, bh_box = 944.0, 248.0, 198.0, 44.0
    lines.append(f'<line x1="{cx_x:.1f}" y1="{cx_y - 5:.1f}" x2="{bx_box + 88:.1f}" y2="{by_box + bh_box:.1f}" stroke="{C_INK}" stroke-width="1.2"/>')
    lines.append(
        f'<rect x="{bx_box:.1f}" y="{by_box:.1f}" width="{bw_box:.1f}" height="{bh_box:.1f}" rx="6" '
        f'fill="{C_BG}" stroke="{C_INK}" stroke-width="1.15"/>'
    )
    lines.append(
        f'<text x="{bx_box + bw_box / 2:.1f}" y="{by_box + 17.5:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10.4" font-weight="700" fill="{C_INK}">Exact 11/18 crossover</text>'
    )
    lines.append(
        f'<text x="{bx_box + bw_box / 2:.1f}" y="{by_box + 34.5:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="10" fill="{C_MUTED}">{rich("n = 2^{451349/7} ≈ 10^{19409.94}")}</text>'
    )

    lines.append("</g>")  # end clipB

    # =========================================================================
    # UNIFIED BOTTOM LEGEND BAR
    # =========================================================================
    ly = 492
    lines.append(f'<rect x="74" y="{ly - 16}" width="1074" height="36" rx="8" fill="#F8FAFC" stroke="{C_GRID}" stroke-width="1"/>')
    legend_items = [
        (88, C_BLUE, "2.8", "", "Odd 11/18: 2^{37} rad^{18} < n^{11}"),
        (316, "#2563EB", "1.6", "5,3", "Odd 8/13: 2^{30} rad^{13} < n^{8}"),
        (536, C_VERMILION, "2.6", "", "Taylor (Dec. 2026): 73/122"),
        (736, C_PURPLE, "1.6", "3,3", "Klurman: 9/14"),
        (870, C_SLATE, "1.8", "6,4", "Luca–Pomerance: 17/26"),
    ]
    for lx, col, sw, dash, text in legend_items:
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<line x1="{lx}" y1="{ly + 2}" x2="{lx + 24}" y2="{ly + 2}" stroke="{col}" stroke-width="{sw}"{da}/>')
        lines.append(
            f'<text x="{lx + 30}" y="{ly + 6}" font-family="{FONT_SANS}" font-size="11" '
            f'font-weight="500" fill="{C_INK}">{rich(text)}</text>'
        )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def draw_box(
    lines: list[str],
    x: float,
    y: float,
    w: float,
    h: float,
    fill: str,
    stroke: str,
    title: str,
    sublines: list[str],
    title_color: str,
    badge: str | None = None,
    badge_bg: str | None = None,
    badge_fg: str = "#FFFFFF",
    title_size: float = 11.4,
    sub_size: float = 10.3,
) -> None:
    lines.append(
        f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="7" '
        f'fill="{fill}" stroke="{stroke}" stroke-width="1.4"/>'
    )
    lines.append(
        f'<text x="{x + 11:.1f}" y="{y + 19.5:.1f}" font-family="{FONT_SANS}" '
        f'font-size="{title_size}" font-weight="700" fill="{title_color}">{rich(title)}</text>'
    )
    if badge and badge_bg:
        bw = max(44.0, len(badge) * 5.9 + 14.0)
        bx = x + w - bw - 8.5
        lines.append(
            f'<rect x="{bx:.1f}" y="{y + 6:.1f}" width="{bw:.1f}" height="17" rx="8.5" fill="{badge_bg}"/>'
        )
        lines.append(
            f'<text x="{bx + bw / 2:.1f}" y="{y + 17.7:.1f}" text-anchor="middle" font-family="{FONT_SANS}" '
            f'font-size="8.8" font-weight="700" fill="{badge_fg}">{escape(badge)}</text>'
        )
    for idx, sl in enumerate(sublines):
        lines.append(
            f'<text x="{x + 11:.1f}" y="{y + 36 + idx * 14.5:.1f}" font-family="{FONT_SANS}" '
            f'font-size="{sub_size}" fill="#334155">{rich(sl)}</text>'
        )


def generate_regime_atlas_svg() -> str:
    W, H = 1220, 640
    lines: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
        f'viewBox="0 0 {W} {H}" role="img" '
        f'aria-label="Conditional coverage atlas of odd perfect numbers under effective abc and JointRadicalBound">',
        f'<rect x="1" y="1" width="{W - 2}" height="{H - 2}" rx="12" fill="{C_BG}" stroke="{C_GRID}" stroke-width="1.5"/>',
        # Header
        f'<text x="{W / 2}" y="33" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="18" font-weight="700" fill="{C_INK}">{rich("Conditional Coverage Atlas of Odd Perfect Numbers (n = p^{α} m^{2})")}</text>',
        f'<text x="{W / 2}" y="53" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="12.3" fill="{C_MUTED}">Exact partition in Strategy.Proofs.AssemblyStatus — Part A (effective abc: 6 flat locks, 0 Poly = 0) vs Part B (JointRadicalBound: 5 locks, mod Poly = 0)</text>',
    ]

    # Top Legend Strip
    ly = 68
    lines.append(f'<rect x="24" y="{ly}" width="{W - 48}" height="32" rx="7" fill="#F8FAFC" stroke="{C_GRID}" stroke-width="1"/>')
    leg = [
        (46, GREEN_BG, GREEN_STROKE, GREEN_TEXT, "Closed 100% under effective abc alone (0 Poly = 0)"),
        (434, BLUE_BG, BLUE_STROKE, BLUE_TEXT, "Newly closed under JointRadicalBound (mod Poly = 0)"),
        (838, RED_BG, RED_STROKE, RED_TEXT, "Open residual lock (ω(d), |S_{p}| → ∞)"),
    ]
    for lx, bg, st, fg, txt in leg:
        lines.append(f'<rect x="{lx}" y="{ly + 8}" width="16" height="16" rx="3.5" fill="{bg}" stroke="{st}" stroke-width="1.5"/>')
        lines.append(f'<text x="{lx + 24}" y="{ly + 20}" font-family="{FONT_SANS}" font-size="11.2" font-weight="600" fill="{fg}">{rich(txt)}</text>')

    # =========================================================================
    # LEFT COLUMN: Track 1 — Dris Region (m < p^alpha, Lock B)
    # =========================================================================
    lx0, lw = 24.0, 540.0
    lines.append(f'<rect x="{lx0}" y="114" width="{lw}" height="438" rx="10" fill="#F8FAFC" stroke="{C_BORDER}" stroke-width="1.2"/>')
    lines.append(f'<rect x="{lx0}" y="114" width="{lw}" height="34" rx="10" fill="#1E293B"/>')
    lines.append(f'<rect x="{lx0}" y="136" width="{lw}" height="12" fill="#1E293B"/>')
    lines.append(
        f'<text x="{lx0 + lw / 2:.1f}" y="136" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="12.8" font-weight="700" fill="#FFFFFF">{rich("Dris Region: m < p^{α}  (Track 1 / Lock B — Euler Preimages S_{p})")}</text>'
    )

    draw_box(
        lines, lx0 + 14, 160, lw - 28, 60, GREEN_BG, GREEN_STROKE,
        "α = 1  (Dris narrow band: m < p)",
        [
            "DrisNarrowBandTight: n < K(ε)^{48/(6−11ε)}  [also Brown 2016 preprint]",
            "Unconditional forcing: s = 1, u = q^{e} (q ≥ 7, e ≥ 8), σ(q^{2e}) = p",
        ],
        GREEN_TEXT, badge="abc CLOSED", badge_bg="#15803D",
    )

    draw_box(
        lines, lx0 + 14, 230, lw - 28, 62, BLUE_BG, BLUE_STROKE,
        "α = 5  (m < p^{5})  —  ResLockBAlpha5 eliminated (6 → 5)",
        [
            "Under abc alone: residual Candidate A (3 ≤ |S_{p}| ≤ 5, score ≤ 24, pairs > S)",
            "Under JRB alone (LockBAlphaFiveJointRadical): 100% closed (even m < p^{8})",
        ],
        BLUE_TEXT, badge="JRB CLOSED", badge_bg="#1D4ED8",
    )

    draw_box(
        lines, lx0 + 14, 302, lw - 28, 60, GREEN_BG, GREEN_STROKE,
        "α ≥ 9  and  p ≡ 5 (mod 12)   [p ≡ 2 (mod 3)]",
        [
            "LockBProductMiracleAndVoletA: p^{α} < 32 v^{8} coupled with Euler-abc on 4v",
            "Explicit bounds: K(1/96)^{1220} (α≥9), K(1/48)^{113} (α≥13), K(1/24)^{121} (α≥17)",
        ],
        GREEN_TEXT, badge="abc CLOSED", badge_bg="#15803D",
    )

    # Split row 1: ResLockBNot3
    draw_box(
        lines, lx0 + 14, 372, 180, 80, BLUE_BG, BLUE_STROKE,
        "Bounded |S_{p}| or ω(d)",
        [
            "|S_{p}| ≤ K_{p}  or  ω(d) ≤ K_{d}",
            "α ≥ 9, p ≡ 1 (mod 12), 3 ∤ k",
            "Closed under JRB",
        ],
        BLUE_TEXT,
    )
    draw_box(
        lines, lx0 + 202, 372, lw - 216, 80, RED_BG, RED_STROKE,
        "ResLockBNot3  (Lock 1)",
        [
            "α ≥ 9, p ≡ 1 (mod 12), 3 ∤ (α+1)/2",
            "Part A: 3 ≤ |S_{p}| ≤ α, s_{A}, s_{B} > S",
            "Part B: K_{p} < |S_{p}|  and  K_{d} < ω(d)",
        ],
        RED_TEXT, badge="OPEN", badge_bg="#B91C1C",
    )

    # Split row 2: ResLockBAlphaGe17
    draw_box(
        lines, lx0 + 14, 460, 180, 80, BLUE_BG, BLUE_STROKE,
        "Bounded |S_{p}| or ω(d)",
        [
            "|S_{p}| ≤ K_{p}  or  ω(d) ≤ K_{d}",
            "α ≥ 17, p ≡ 1 (mod 12), 3 | k",
            "Closed under JRB",
        ],
        BLUE_TEXT,
    )
    draw_box(
        lines, lx0 + 202, 460, lw - 216, 80, RED_BG, RED_STROKE,
        "ResLockBAlphaGe17  (Lock 2)",
        [
            "α ≥ 17, p ≡ 1 (mod 12), 3 | (α+1)/2",
            "Part A: 4 ≤ |S_{p}| ≤ α, s_{0},s_{1},s_{2},s_{A},s_{B} > S",
            "Part B: K_{p} < |S_{p}|  and  K_{d} < ω(d)",
        ],
        RED_TEXT, badge="OPEN", badge_bg="#B91C1C",
    )

    # =========================================================================
    # RIGHT COLUMN: Track 2 — Non-Dris Region (p^alpha < m, Lock C)
    # =========================================================================
    rx0, rw = 580.0, 616.0
    lines.append(f'<rect x="{rx0}" y="114" width="{rw}" height="438" rx="10" fill="#F8FAFC" stroke="{C_BORDER}" stroke-width="1.2"/>')
    lines.append(f'<rect x="{rx0}" y="114" width="{rw}" height="34" rx="10" fill="#1E293B"/>')
    lines.append(f'<rect x="{rx0}" y="136" width="{rw}" height="12" fill="#1E293B"/>')
    lines.append(
        f'<text x="{rx0 + rw / 2:.1f}" y="136" text-anchor="middle" font-family="{FONT_SANS}" '
        f'font-size="12.8" font-weight="700" fill="#FFFFFF">{rich("Non-Dris Region: p^{α} < m  (Track 2 / Lock C — Index d = σ(m^{2})/p^{α})")}</text>'
    )

    # Sub-header: alpha = 1
    lines.append(
        f'<text x="{rx0 + 16}" y="167" font-family="{FONT_SANS}" font-size="11.5" '
        f'font-weight="700" fill="{C_INK}">A. Base Euler Exponent α = 1  (p &lt; m, stratified by ω(d))</text>'
    )

    # Row 1: omega(d) = 1 and omega(d) = 2
    draw_box(
        lines, rx0 + 14, 175, 166, 58, GREEN_BG, GREEN_STROKE,
        "ω(d) = 1",
        [
            "Classical / bounded rad(d)",
            "100% closed under abc",
        ],
        GREEN_TEXT, badge="abc", badge_bg="#15803D",
    )
    draw_box(
        lines, rx0 + 188, 175, rw - 202, 58, GREEN_BG, GREEN_STROKE,
        "ω(d) = 2  (unbounded d, rad(d), ω(n))",
        [
            "LockCOmegaTwoComplete: S_{1} + S_{2} survivors + Goormaghtigh abc",
            "100% finite & effectively bounded under abc alone",
        ],
        GREEN_TEXT, badge="abc CLOSED", badge_bg="#15803D",
    )

    # Row 2: omega(d) = 3 split into e0 in {1,4} vs e0 in {2,3}
    draw_box(
        lines, rx0 + 14, 241, 282, 70, GREEN_BG, GREEN_STROKE,
        "ω(d) = 3,  e_{0} ∈ {1, 4}",
        [
            "All q_{0}, all g ≥ 1 — 100% closed under abc",
            "e_{0} = 1: rad(d) < K(1/480)^{317} (5 mod splits)",
            "e_{0} = 4: product miracle + 5 abc engines",
        ],
        GREEN_TEXT, badge="abc", badge_bg="#15803D",
    )
    draw_box(
        lines, rx0 + 304, 241, rw - 318, 70, BLUE_BG, BLUE_STROKE,
        "ω(d) = 3,  e_{0} ∈ {2, 3}  (or e_{0} ≥ 5)",
        [
            "Residual under abc in ResLockCOmegaGe3*",
            "(q_{0} = q_{max} narrows to e_{0}=2 for g=1, {2,3} for g>1)",
            "100% closed under JRB (mod Poly = 0)",
        ],
        BLUE_TEXT, badge="JRB", badge_bg="#1D4ED8",
    )

    # Row 3: 4 <= omega(d) <= K_d (blue) and omega(d) > K_d (open locks 3 & 4)
    draw_box(
        lines, rx0 + 14, 319, 258, 76, BLUE_BG, BLUE_STROKE,
        "4 ≤ ω(d) ≤ K_{d}  (any K_{d})",
        [
            "LockCEoOneAllKComplete: all e_{0}, g ≥ 1",
            "Joint radical counts p·rad(d) once",
            "100% closed under JRB (0 Poly_{plane})",
        ],
        BLUE_TEXT, badge="JRB", badge_bg="#1D4ED8",
    )
    draw_box(
        lines, rx0 + 280, 319, rw - 294, 76, RED_BG, RED_STROKE,
        "ResLockCOmegaGe3G1 / GGt1",
        [
            "Open Locks 3 & 4: ω(d) > K_{d}  (ω(d) → ∞)",
            "Split by cofactor g = σ(q_{0}^{2e₀})/p : g = 1 vs g > 1",
            "ω(n) + Ω(g) ≤ Ω(d) + 2  and  4 ≤ ω(d) (Part B)",
        ],
        RED_TEXT, badge="OPEN", badge_bg="#B91C1C",
    )

    # Sub-header: alpha >= 5
    lines.append(
        f'<text x="{rx0 + 16}" y="418" font-family="{FONT_SANS}" font-size="11.5" '
        f'font-weight="700" fill="{C_INK}">{rich("B. Higher Euler Exponent α ≥ 5  (p^{α} < m)")}</text>'
    )

    # Row 4: rad(d) <= R (green) | omega(d) <= K_d (blue) | ResLockCAlphaGe5 (open lock 5)
    draw_box(
        lines, rx0 + 14, 426, 178, 114, GREEN_BG, GREEN_STROKE,
        "rad(d) ≤ R",
        [
            "SmallEulerPowerBounds",
            "S-smooth index d",
            "Bounded in R & K(1/6)",
            "All α ≥ 1, all ω(n)",
        ],
        GREEN_TEXT, badge="abc", badge_bg="#15803D",
    )
    draw_box(
        lines, rx0 + 200, 426, 178, 114, BLUE_BG, BLUE_STROKE,
        "ω(d) ≤ K_{d}",
        [
            "(k+1)-eq. JRB system",
            "eliminating p",
            "All α ≥ 5, all ω(n)",
            "(also α = 5, m < p^{8})",
        ],
        BLUE_TEXT, badge="JRB", badge_bg="#1D4ED8",
    )
    draw_box(
        lines, rx0 + 386, 426, rw - 400, 114, RED_BG, RED_STROKE,
        "ResLockCAlphaGe5",
        [
            "Open Lock 5 (ω(d) → ∞)",
            "Part B: 4 ≤ ω(d), K_{d} < ω(d)",
            "rad(n)^{50} < n^{31}",
            "759,375 · rad(n)^{5} < n^{3}",
        ],
        RED_TEXT, badge="OPEN", badge_bg="#B91C1C",
    )

    # =========================================================================
    # BOTTOM FRONTIER & OBSTRUCTIONS BAR
    # =========================================================================
    fy = 564
    lines.append(f'<rect x="24" y="{fy}" width="{W - 48}" height="62" rx="8" fill="{WARN_BG}" stroke="{WARN_STROKE}" stroke-width="1.2"/>')
    lines.append(
        f'<text x="40" y="{fy + 20}" font-family="{FONT_SANS}" font-size="11.5" font-weight="700" fill="{WARN_TEXT}">'
        f'Honest Irreducible Frontier (PerfectNumber.no_odd_perfect remains open):</text>'
    )
    lines.append(
        f'<text x="40" y="{fy + 38}" font-family="{FONT_SANS}" font-size="10.8" fill="{WARN_TEXT}">'
        f'{rich("1. Asymptotic growth ω(d) → ∞ and |S_{p}| → ∞ beyond any fixed K_{d}, K_{p}.   2. Unavoidable Poly = 0 locus for k ≥ 2 in JRB (black-box obstruction in LockCJointRadical).")}</text>'
    )
    lines.append(
        f'<text x="40" y="{fy + 54}" font-family="{FONT_SANS}" font-size="10.3" fill="#92400E">'
        f'{rich("3. Anti-spoof certified on Descartes odd spoof N = 22021 · 3003^{2} = 198,585,576,189 (descartesSpoof_assembly_status_filter) — all 74 modules compile with 0 sorry & standard axioms only.")}</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def main() -> None:
    os.makedirs(OUT_DIR, exist_ok=True)
    metrics = assert_mathematical_invariants()

    p1 = os.path.join(OUT_DIR, "radical_bounds_comparison.svg")
    with open(p1, "w", encoding="utf-8") as fh:
        fh.write(generate_radical_bounds_svg(metrics))

    p2 = os.path.join(OUT_DIR, "odd_perfect_regime_atlas.svg")
    with open(p2, "w", encoding="utf-8") as fh:
        fh.write(generate_regime_atlas_svg())

    print(f"Generated {p1} ({os.path.getsize(p1)} bytes)")
    print(f"Generated {p2} ({os.path.getsize(p2)} bytes)")
    print(f"Verified exact Taylor 5/8 crossover:   log10(n) = {metrics['x_cross_taylor_ours']:.4f}")
    print(f"Verified exact Taylor 8/13 crossover:  log10(n) = {metrics['x_cross_taylor_813']:.4f}")
    print(f"Verified exact Taylor 11/18 crossover: log10(n) = {metrics['x_cross_taylor_1118']:.4f}")


if __name__ == "__main__":
    main()
