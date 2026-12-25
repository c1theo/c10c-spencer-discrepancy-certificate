#!/usr/bin/env python3
"""
Primary Exact Zero-Float Verifier (V1) for Spencer Discrepancy Constant Upper Bound:
    C_10c <= 269666009 / 100000000 = 2.69666009

Pure Python standard library only (`ast`, `fractions`, `hashlib`, `json`, `pathlib`, `re`, `sys`).
Zero floats, zero `/` operators, zero `assert` statements, zero `math` imports.
Runs cleanly under `python3 -B -O -I -S`.
"""
import ast
import hashlib
import json
import re
import sys
from fractions import Fraction as F
from pathlib import Path

EXPECTED_P19_SHA256 = "0cbf8d012630b31ead70975953808717462bc05fd9e8f98528f650be469c2234"
EXPECTED_A26_SHA256 = "56d1fc5a1d741c9226667956941d1537a423a820340688bba5aee442813715a7"

INCUMBENT_C = F(269668845, 100000000)
EXPECTED_V_LO = F(538041777, 10000000000)
EXPECTED_GAMMA = F(221779723, 1000000000)
EXPECTED_H = F(40933919145894, 10000000000000)


class VerifyError(ValueError):
    pass


def req(cond: bool, msg: str) -> None:
    if not cond:
        raise VerifyError(msg)


def reject_json_float(token: str) -> None:
    raise VerifyError(f"JSON float token forbidden: {token!r}")


def reject_json_const(token: str) -> None:
    raise VerifyError(f"JSON constant token forbidden: {token!r}")


def load_strict_json(path: Path) -> dict:
    raw = path.read_text(encoding="utf-8")
    obj = json.loads(raw, parse_float=reject_json_float, parse_constant=reject_json_const)
    req(isinstance(obj, dict), "certificate root must be a JSON object")
    return obj


def int_gcd(a: int, b: int) -> int:
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def int_lcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // int_gcd(a, b)) * b


def int_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def int_factorial(n: int) -> int:
    acc = 1
    for i in range(2, n + 1):
        acc *= i
    return acc


def f_div(a: F, b: F) -> F:
    req(b != 0, "division by zero")
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_rat(pair, label: str) -> F:
    req(
        isinstance(pair, list)
        and len(pair) == 2
        and type(pair[0]) is int
        and type(pair[1]) is int
        and pair[1] > 0,
        f"invalid exact rational pair for {label}",
    )
    return F(pair[0], pair[1])


def grab_list(src: str, name: str, tag: str):
    if tag == "B":
        pat = r"def " + name + r" : " + tag + r" := (\[\s*\[.*?\]\])"
    else:
        pat = r"def " + name + r" : " + tag + r" := (\[.*?\])"
    m = re.search(pat, src, re.S)
    req(m is not None, f"failed to extract {name} from Lean source")
    return ast.literal_eval(m.group(1))


def grab_scalar(src: str, name: str) -> F:
    m = re.search(r"def " + name + r" : (?:ℝ|ℤ) := ([0-9./]+)", src)
    req(m is not None, f"failed to extract scalar {name}")
    tok = m.group(1)
    if "." in tok:
        whole, frac = tok.split(".")
        return F(int(whole + frac), 10 ** len(frac))
    if "/" in tok:
        p, q = tok.split("/")
        return F(int(p), int(q))
    return F(int(tok), 1)


def poly_add(p: list[F], q: list[F]) -> list[F]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0)) for i in range(n)]


def poly_sub(p: list[F], q: list[F]) -> list[F]:
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) - (q[i] if i < len(q) else F(0)) for i in range(n)]


def poly_scale(p: list[F], s: F) -> list[F]:
    return [c * s for c in p]


def poly_mul(p: list[F], q: list[F]) -> list[F]:
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, pi in enumerate(p):
        if pi:
            for j, qj in enumerate(q):
                if qj:
                    res[i + j] += pi * qj
    return res


def poly_deriv(p: list[F]) -> list[F]:
    if len(p) <= 1:
        return [F(0)]
    return [p[i] * i for i in range(1, len(p))]


def poly_eval(p: list[F], x: F) -> F:
    acc = F(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def affine_shift(poly: list[F], u: F, w: F) -> list[F]:
    res = [F(0)]
    for c in reversed(poly):
        nxt = [F(0)] * (len(res) + 1)
        for i, r in enumerate(res):
            if r:
                nxt[i] += r * u
                nxt[i + 1] += r * w
        nxt[0] += c
        res = nxt
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def to_int_poly(poly: list[F]) -> list[int]:
    den = 1
    for c in poly:
        den = int_lcm(den, c.denominator)
    ip = [c.numerator * (den // c.denominator) for c in poly]
    while len(ip) > 1 and ip[-1] == 0:
        ip.pop()
    return ip


def horner_int(ipoly: list[int], num: int, den: int) -> int:
    n = len(ipoly) - 1
    acc = ipoly[n]
    dpow = 1
    for i in range(n - 1, -1, -1):
        dpow *= den
        acc = acc * num + ipoly[i] * dpow
    return acc


def bernstein_int_pos(ipoly: list[int], lo_num: int, hi_num: int, den: int, comb_table: list[list[int]]) -> bool:
    n = len(ipoly) - 1
    if horner_int(ipoly, lo_num, den) <= 0 or horner_int(ipoly, hi_num, den) <= 0:
        return False
    w = hi_num - lo_num
    res = [ipoly[n]]
    dpow = 1
    for i in range(n - 1, -1, -1):
        dpow *= den
        nxt = [0] * (len(res) + 1)
        for j, r in enumerate(res):
            if r:
                nxt[j] += r * lo_num
                nxt[j + 1] += r * w
        nxt[0] += ipoly[i] * dpow
        res = nxt
    for k in range(n + 1):
        bk_scaled = 0
        for j in range(k + 1):
            bk_scaled += res[j] * comb_table[n - j][k - j]
        if bk_scaled <= 0:
            return False
    return True


def make_comb_table(max_n: int) -> list[list[int]]:
    tbl: list[list[int]] = []
    for n in range(max_n + 1):
        row = [1] * (n + 1)
        for k in range(1, n):
            row[k] = tbl[n - 1][k - 1] + tbl[n - 1][k]
        tbl.append(row)
    return tbl


def certify_int_poly_pos(
    ipoly: list[int],
    lo: F,
    hi: F,
    comb_table: list[list[int]],
    depth: int = 0,
    max_depth: int = 16,
) -> int:
    req(lo < hi, "invalid interval ordering")
    d = int_lcm(lo.denominator, hi.denominator)
    lo_n = lo.numerator * (d // lo.denominator)
    hi_n = hi.numerator * (d // hi.denominator)
    if bernstein_int_pos(ipoly, lo_n, hi_n, d, comb_table):
        return 1
    if depth >= max_depth:
        raise VerifyError(f"Bernstein positivity failed at depth {depth} on [{lo}, {hi}]")
    mid = F(lo.numerator * hi.denominator + hi.numerator * lo.denominator, 2 * lo.denominator * hi.denominator)
    l1 = certify_int_poly_pos(ipoly, lo, mid, comb_table, depth + 1, max_depth)
    l2 = certify_int_poly_pos(ipoly, mid, hi, comb_table, depth + 1, max_depth)
    return l1 + l2


def verify_certificate(cert_path: Path, allow_posctrl: bool = False) -> dict:
    cert = load_strict_json(cert_path)
    req(cert.get("schema") == "c10c_legendre_switch_v1", "unexpected certificate schema")
    req(cert.get("constant") == "C_10c", "unexpected constant id")
    req(cert.get("bound_type") == "upper", "unexpected bound_type")

    data_dir = cert_path.resolve().parent.joinpath("data")
    p19_path = data_dir.joinpath("P19Data.lean")
    a26_path = data_dir.joinpath("A269673Data.lean")
    req(p19_path.is_file() and a26_path.is_file(), "missing pinned Lean data files")

    p19_bytes = p19_path.read_bytes()
    a26_bytes = a26_path.read_bytes()
    p19_sha = hashlib.sha256(p19_bytes).hexdigest()
    a26_sha = hashlib.sha256(a26_bytes).hexdigest()
    pinned = cert.get("pinned_files", {})
    req(p19_sha == EXPECTED_P19_SHA256 and pinned.get("P19Data.lean") == EXPECTED_P19_SHA256,
        "P19Data.lean SHA-256 mismatch")
    req(a26_sha == EXPECTED_A26_SHA256 and pinned.get("A269673Data.lean") == EXPECTED_A26_SHA256,
        "A269673Data.lean SHA-256 mismatch")

    p19_src = p19_bytes.decode("utf-8")
    a26_src = a26_bytes.decode("utf-8")

    p_den = int(grab_scalar(p19_src, "pDen"))
    u_den = int(grab_scalar(p19_src, "uDen"))
    a_val = grab_scalar(p19_src, "a")
    b_val = grab_scalar(p19_src, "b")
    c_cut = grab_scalar(p19_src, "c")
    m_cut = grab_scalar(p19_src, "m")
    l_cut = grab_scalar(p19_src, "l")
    E_val = grab_scalar(p19_src, "E")
    k_val = grab_scalar(p19_src, "k")

    D_early = int(grab_scalar(a26_src, "D"))
    v_lo_lean = grab_scalar(a26_src, "lo")
    H_lean = grab_scalar(a26_src, "H")

    pnum = grab_list(p19_src, "pnum", "U")
    unum = {s: grab_list(p19_src, f"unum{s}", "U") for s in ("Left", "Both", "Outer")}
    hnum = {s: grab_list(p19_src, f"hnum{s}", "U") for s in ("Left", "Both", "Outer")}
    jnum = {s: grab_list(p19_src, f"jnum{s}", "U") for s in ("Left", "Both", "Outer")}
    hnum0 = grab_list(a26_src, "hnum", "B")[0]
    Lnum0 = grab_list(a26_src, "Lnum", "B")[0][0]

    p_poly = [F(x, p_den) for x in pnum]
    u_poly = {s: [F(x, u_den) for x in unum[s]] for s in ("Left", "Both", "Outer")}
    h_uhj = {s: [F(x, u_den) for x in hnum[s]] for s in ("Left", "Both", "Outer")}
    j_poly = {s: [F(x, u_den) for x in jnum[s]] for s in ("Left", "Both", "Outer")}
    h_early = [F(x, D_early) for x in hnum0]
    L_val = F(Lnum0, D_early)

    C_val = parse_rat(cert.get("C"), "C")
    C_inc = parse_rat(cert.get("C_incumbent"), "C_incumbent")
    T_val = parse_rat(cert.get("T"), "T")
    v_lo = parse_rat(cert.get("v_lo"), "v_lo")
    gamma = parse_rat(cert.get("gamma"), "gamma")
    H_val = parse_rat(cert.get("H"), "H")
    tail_deg = cert.get("tail_deg")
    req(type(tail_deg) is int and 1 <= tail_deg <= 30, "invalid tail_deg")

    # 1. Parameter consistency against pinned Lean sources
    req(C_inc == INCUMBENT_C, "C_incumbent mismatch")
    req(v_lo == v_lo_lean and v_lo == EXPECTED_V_LO, "v_lo mismatch against A269673Data.lean")
    req(gamma == EXPECTED_GAMMA, "gamma mismatch against R295.Round.gamma")
    req(H_val == H_lean and H_val == EXPECTED_H, "H mismatch against A269673Data.lean")
    if allow_posctrl:
        req(C_val <= INCUMBENT_C, "C exceeds incumbent even in posctrl mode")
    else:
        req(C_val < INCUMBENT_C, "C does not strictly beat incumbent 269668845/100000000")

    # 2. Scalar premises of Spencer.Offset.square_of_early
    req(F(2, 1) <= C_val and F(52, 1) <= C_val ** 4, "C premise failed (2 <= C, 52 <= C^4)")
    req(F(3, 4) <= 18 * v_lo, "v premise failed (0.75 <= 18*v)")
    req(T_val * T_val * v_lo <= C_val * C_val * gamma, "square bound T^2*v <= C^2*gamma failed")
    req(0 < H_val and T_val <= b_val and a_val <= T_val - H_val, "geometry premise failed")
    req(a_val < c_cut < m_cut < l_cut < b_val, "knot ordering failed")
    req(0 < L_val and L_val <= v_lo * H_val * H_val, "L <= v*H^2 premise failed")
    req(h_early[0] == 0, "h(0) == 0 premise failed")
    pb = poly_eval(p_poly, F(1, 1))
    req(pb > 0 and k_val > 0 and E_val > 0 and E_val < F(1, 2), "tail/E positivity premise failed")

    # 3. Exact C^2 continuity of u, h, j at knots c, m, l
    s_c = f_div(c_cut - a_val, b_val - a_val)
    s_m = f_div(m_cut - a_val, b_val - a_val)
    s_l = f_div(l_cut - a_val, b_val - a_val)
    for fam_name, fam in (("u", u_poly), ("h", h_uhj), ("j", j_poly)):
        L0, B0, O0 = fam["Left"], fam["Both"], fam["Outer"]
        L1, B1, O1 = poly_deriv(L0), poly_deriv(B0), poly_deriv(O0)
        L2, B2, O2 = poly_deriv(L1), poly_deriv(B1), poly_deriv(O1)
        for ord_idx, (pL, pB, pO) in enumerate(((L0, B0, O0), (L1, B1, O1), (L2, B2, O2))):
            req(poly_eval(pL, s_c) == poly_eval(pB, s_c), f"{fam_name}^({ord_idx}) jump at c")
            req(poly_eval(pB, s_m) == poly_eval(pO, s_m), f"{fam_name}^({ord_idx}) jump at m")
            req(poly_eval(pO, s_l) == 0, f"{fam_name}^({ord_idx}) nonzero at l")

    comb_table = make_comb_table(80)

    # 4. Certify -dY(e, t) > 0 on [-E, E] x [a, b] (proving Y(e, .) strictly antitone on [a, inf))
    dp_s = poly_deriv(p_poly)
    anti_leaves = 0
    for name, lo_t, hi_t in (
        ("Left", a_val, c_cut),
        ("Both", c_cut, m_cut),
        ("Outer", m_cut, l_cut),
        ("Right", l_cut, b_val),
    ):
        s_lo = f_div(lo_t - a_val, b_val - a_val)
        s_hi = f_div(hi_t - a_val, b_val - a_val)
        if name == "Right":
            ip = to_int_poly(poly_scale(dp_s, F(-1, 1)))
            anti_leaves += certify_int_poly_pos(ip, s_lo, s_hi, comb_table)
        else:
            du_s = poly_deriv(u_poly[name])
            dh_s = poly_deriv(h_uhj[name])
            dj_s = poly_deriv(j_poly[name])
            A0 = poly_sub(du_s, dp_s)
            A1 = poly_scale(dh_s, F(-1, 1))
            A2 = poly_scale(poly_add(dp_s, dj_s), F(1, 2))
            E2 = E_val * E_val
            B0 = poly_add(poly_sub(A0, poly_scale(A1, E_val)), poly_scale(A2, E2))
            B1 = poly_sub(A0, poly_scale(A2, E2))
            B2 = poly_add(poly_add(A0, poly_scale(A1, E_val)), poly_scale(A2, E2))
            for Bi in (B0, B1, B2):
                anti_leaves += certify_int_poly_pos(to_int_poly(Bi), s_lo, s_hi, comb_table)

    # 5. Validate contiguous e_bands covering [-E, E]
    bands_raw = cert.get("e_bands")
    req(isinstance(bands_raw, list) and len(bands_raw) >= 1, "e_bands must be non-empty list")
    e_bands = []
    for idx, bnd in enumerate(bands_raw):
        req(isinstance(bnd, dict), f"e_band {idx} must be dict")
        e0 = parse_rat(bnd.get("e_lo"), f"e_bands[{idx}].e_lo")
        e1 = parse_rat(bnd.get("e_hi"), f"e_bands[{idx}].e_hi")
        br = parse_rat(bnd.get("beta"), f"e_bands[{idx}].beta")
        req(e0 < e1, f"e_band {idx} non-increasing")
        req(F(0, 1) <= br and br < v_lo, f"e_band {idx} beta out of [0, v_lo)")
        e_bands.append((e0, e1, br))
    req(e_bands[0][0] == -E_val, "e_bands does not start at -E")
    req(e_bands[-1][1] == E_val, "e_bands does not end at +E")
    for idx in range(len(e_bands) - 1):
        req(e_bands[idx][1] == e_bands[idx + 1][0], f"e_bands gap/overlap at index {idx}")

    # 6. Precompute shifted polynomials in x
    D_u = [F(1, int_factorial(j)) for j in range(tail_deg + 1)]
    D_x = affine_shift(D_u, k_val * (T_val - b_val), k_val)
    h_x = [F(0)] * (2 * (len(h_early) - 1) + 1)
    v_over_L = f_div(v_lo, L_val)
    for j, cj in enumerate(h_early):
        h_x[2 * j] = cj * (v_over_L ** j)

    s0 = f_div(T_val - a_val, b_val - a_val)
    sw_neg = f_div(F(-1, 1), b_val - a_val)
    sw_pos = f_div(F(1, 1), b_val - a_val)
    pm_x = affine_shift(p_poly, s0, sw_neg)
    pp_x = affine_shift(p_poly, s0, sw_pos)
    uhj_x = {
        name: (
            affine_shift(u_poly[name], s0, sw_neg),
            affine_shift(h_uhj[name], s0, sw_neg),
            affine_shift(j_poly[name], s0, sw_neg),
        )
        for name in ("Left", "Both", "Outer")
    }

    pieces_x = (
        ("Q1_Right", F(0, 1), b_val - T_val),
        ("Q2_Right", b_val - T_val, T_val - l_cut),
        ("Q2_Outer", T_val - l_cut, T_val - m_cut),
        ("Q2_Both", T_val - m_cut, T_val - c_cut),
        ("Q2_Left", T_val - c_cut, H_val),
    )
    for pname, xlo, xhi in pieces_x:
        req(xlo < xhi, f"degenerate x piece {pname}")

    # 7. Certify Q1(e, x) > 0 and Q2(e, x) > 0 across all e_bands via quadratic Bernstein in e
    switch_leaves = 0
    psum = poly_add(pm_x, pp_x)
    half = F(1, 2)
    half_psum = poly_scale(psum, half)
    D_pm = poly_mul(D_x, pm_x)
    A2_right = poly_add(poly_scale(D_pm, half), [pb * half])

    uhj_pre = {}
    for sub in ("Left", "Both", "Outer"):
        ux, hx, jx = uhj_x[sub]
        uhj_pre[sub] = (
            ux,
            poly_scale(poly_mul(D_x, hx), F(-1, 1)),
            poly_add(poly_scale(poly_mul(D_x, poly_add(pm_x, jx)), half), [pb * half]),
        )

    for e0, e1, br in e_bands:
        top = poly_scale(h_x, F(1, 1) - f_div(br, v_lo))
        top[0] += br
        e0_sq = e0 * e0
        e1_sq = e1 * e1
        e0_e1 = e0 * e1
        e_mid = (e0 + e1) * half

        for pname, xlo, xhi in pieces_x:
            if pname == "Q1_Right":
                A0 = poly_sub(top, psum)
                A1 = [F(0)]
                A2 = half_psum
            elif pname == "Q2_Right":
                A0 = poly_sub(poly_mul(D_x, poly_sub(top, pm_x)), [pb])
                A1 = [F(0)]
                A2 = A2_right
            else:
                sub = pname.split("_")[1]
                ux, A1, A2 = uhj_pre[sub]
                A0 = poly_sub(poly_mul(D_x, poly_add(poly_sub(top, pm_x), ux)), [pb])

            B0 = poly_add(poly_add(A0, poly_scale(A1, e0)), poly_scale(A2, e0_sq))
            B1 = poly_add(poly_add(A0, poly_scale(A1, e_mid)), poly_scale(A2, e0_e1))
            B2 = poly_add(poly_add(A0, poly_scale(A1, e1)), poly_scale(A2, e1_sq))
            for Bi in (B0, B1, B2):
                switch_leaves += certify_int_poly_pos(to_int_poly(Bi), xlo, xhi, comb_table)

    return {
        "verifier": "V1",
        "C": f"{C_val.numerator}/{C_val.denominator}",
        "T": f"{T_val.numerator}/{T_val.denominator}",
        "e_bands": len(e_bands),
        "anti_leaves": anti_leaves,
        "switch_leaves": switch_leaves,
        "sq_margin_num": (C_val * C_val * gamma - T_val * T_val * v_lo).numerator,
        "sq_margin_den": (C_val * C_val * gamma - T_val * T_val * v_lo).denominator,
    }


def main(argv: list[str]) -> int:
    here = Path(__file__).resolve().parent
    allow_posctrl = False
    args = [a for a in argv[1:] if a != "--posctrl"]
    if "--posctrl" in argv[1:]:
        allow_posctrl = True
    cert_path = Path(args[0]) if args else here.joinpath("cert_c10c_col2026.json")
    try:
        res = verify_certificate(cert_path, allow_posctrl=allow_posctrl)
    except Exception as exc:
        print(f"V1_REJECT: {exc}")
        return 1
    print(
        f"V1_PASS | C={res['C']} | T={res['T']} | e_bands={res['e_bands']} "
        f"| anti_leaves={res['anti_leaves']} | switch_leaves={res['switch_leaves']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
