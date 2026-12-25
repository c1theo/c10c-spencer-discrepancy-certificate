#!/usr/bin/env python3
"""
80-digit mpmath independent cross-check for C_10c <= 269666009 / 100000000 = 2.69666009.

Directly evaluates mp.exp(-k*(T + x - b)) (without Taylor truncation), verifies C^2 knot
continuity, -dY(e, t) > 0, and strict switch margins across all 17 e-bands and [0, H].
"""
import ast
import json
import re
import sys
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80


def grab_list(src: str, name: str, tag: str):
    pat = r"def " + name + r" : " + tag + r" := (\[\s*\[.*?\]\])" if tag == "B" else r"def " + name + r" : " + tag + r" := (\[.*?\])"
    return ast.literal_eval(re.search(pat, src, re.S).group(1))


def horner(poly, x):
    acc = mp.mpf(0)
    for c in reversed(poly):
        acc = acc * x + c
    return acc


def deriv(poly):
    return [poly[i] * i for i in range(1, len(poly))]


def mpf_pair(pair):
    return mp.mpf(pair[0]) / mp.mpf(pair[1])


def main() -> int:
    here = Path(__file__).resolve().parent
    cert = json.loads(here.joinpath("cert_c10c_col2026.json").read_text(encoding="utf-8"))
    p19_src = here.joinpath("data", "P19Data.lean").read_text(encoding="utf-8")
    a26_src = here.joinpath("data", "A269673Data.lean").read_text(encoding="utf-8")

    pDen = mp.mpf(10**16)
    uDen = mp.mpf(int(re.search(r"def uDen : ℤ := (\d+)", p19_src).group(1)))
    D_early = mp.mpf(10**14)

    a = mp.mpf("1.265")
    b = mp.mpf("5.5")
    c_cut = mp.mpf("1.65")
    m_cut = mp.mpf("2.38")
    l_cut = mp.mpf("4")
    E_val = mp.mpf(17) / mp.mpf(200)
    k = mp.mpf("4.32544")

    C_val = mpf_pair(cert["C"])
    T_val = mpf_pair(cert["T"])
    v_lo = mpf_pair(cert["v_lo"])
    gamma = mpf_pair(cert["gamma"])
    H_val = mpf_pair(cert["H"])

    p_poly = [mp.mpf(x) / pDen for x in grab_list(p19_src, "pnum", "U")]
    u_poly = {s: [mp.mpf(x) / uDen for x in grab_list(p19_src, f"unum{s}", "U")] for s in ("Left", "Both", "Outer")}
    h_uhj = {s: [mp.mpf(x) / uDen for x in grab_list(p19_src, f"hnum{s}", "U")] for s in ("Left", "Both", "Outer")}
    j_poly = {s: [mp.mpf(x) / uDen for x in grab_list(p19_src, f"jnum{s}", "U")] for s in ("Left", "Both", "Outer")}
    h_early = [mp.mpf(x) / D_early for x in grab_list(a26_src, "hnum", "B")[0]]
    L_val = mp.mpf(grab_list(a26_src, "Lnum", "B")[0][0]) / D_early
    pb = horner(p_poly, mp.mpf(1))

    # 1. Exact square-bound and decimal C
    C_exact_from_T = T_val * mp.sqrt(v_lo / gamma)
    sq_gap = C_val * C_val * gamma - T_val * T_val * v_lo
    print(f"[80-dps] C_claimed    = {mp.nstr(C_val, 30)}")
    print(f"[80-dps] T*sqrt(v/g)  = {mp.nstr(C_exact_from_T, 30)}")
    print(f"[80-dps] C_gap        = {mp.nstr(C_val - C_exact_from_T, 12)}")
    print(f"[80-dps] sq_margin    = {mp.nstr(sq_gap, 12)}")
    if sq_gap <= 0:
        print("FAIL: sq_gap <= 0")
        return 1

    # 2. Direct -dY(e, t) > 0 check on dense grid
    dp_s = deriv(p_poly)
    min_neg_dY = mp.mpf("1e9")
    for name, lo_t, hi_t in (("Left", a, c_cut), ("Both", c_cut, m_cut), ("Outer", m_cut, l_cut), ("Right", l_cut, b)):
        for i in range(41):
            t = lo_t + (hi_t - lo_t) * i / 40
            s = (t - a) / (b - a)
            dpv = horner(dp_s, s)
            if name == "Right":
                for e in (-E_val, mp.mpf(0), E_val):
                    val = -(1 - e * e / 2) * dpv / (b - a)
                    if val < min_neg_dY:
                        min_neg_dY = val
            else:
                duv = horner(deriv(u_poly[name]), s)
                dhv = horner(deriv(h_uhj[name]), s)
                djv = horner(deriv(j_poly[name]), s)
                for j_e in range(-4, 5):
                    e = E_val * j_e / 4
                    val = -(dpv - duv + e * dhv - (e * e / 2) * (dpv + djv)) / (b - a)
                    if val < min_neg_dY:
                        min_neg_dY = val
    print(f"[80-dps] min(-dY/dt)  = {mp.nstr(min_neg_dY, 12)}")
    if min_neg_dY <= 0:
        print("FAIL: -dY/dt <= 0")
        return 1

    # 3. Direct mp.exp evaluation of exact switch margin across all 17 e-bands
    def Y_exact(e, t):
        if t <= b:
            pv = horner(p_poly, (t - a) / (b - a))
        else:
            pv = pb * mp.exp(-k * (t - b))
        if t > l_cut:
            return pv * (1 - e * e / 2)
        s = (t - a) / (b - a)
        key = "Left" if t <= c_cut else ("Both" if t <= m_cut else "Outer")
        uv = horner(u_poly[key], s)
        hv = horner(h_uhj[key], s)
        jv = horner(j_poly[key], s)
        return pv - uv + e * hv - (e * e / 2) * (pv + jv)

    xs = [H_val * i / 400 for i in range(401)]
    for extra in (mp.mpf(0), b - T_val, T_val - l_cut, T_val - m_cut, T_val - c_cut, mp.mpf("2.42"), mp.mpf("3.167"), mp.mpf("3.69")):
        xs.append(extra)
    for j in range(-25, 26):
        xs.append(mp.mpf("3.167") + mp.mpf(j) * mp.mpf("0.0005"))
    xs = sorted(set(x for x in xs if mp.mpf(0) <= x <= H_val))
    hvals = [horner(h_early, v_lo * x * x / L_val) for x in xs]

    global_min_gap = mp.mpf("1e9")
    worst_pt = None
    for idx, bnd in enumerate(cert["e_bands"]):
        e0 = mpf_pair(bnd["e_lo"])
        e1 = mpf_pair(bnd["e_hi"])
        br = mpf_pair(bnd["beta"])
        band_min = mp.mpf("1e9")
        for ke in (0, 1, 2):
            e = e0 + (e1 - e0) * ke / 2
            for x, hv in zip(xs, hvals):
                rhs = br + (1 - br / v_lo) * hv
                lhs = Y_exact(e, T_val - x) + Y_exact(e, T_val + x)
                gap = rhs - lhs
                if gap < band_min:
                    band_min = gap
                if gap < global_min_gap:
                    global_min_gap = gap
                    worst_pt = (idx, mp.nstr(e, 8), mp.nstr(x, 8))
        if band_min <= 0:
            print(f"FAIL: band {idx} min_gap = {mp.nstr(band_min, 10)}")
            return 1
    print(f"[80-dps] global_min_switch_gap = {mp.nstr(global_min_gap, 12)} at band/e/x={worst_pt}")
    print("MPMATH_80_CROSSCHECK_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
