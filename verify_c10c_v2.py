#!/usr/bin/env python3
"""
Orthogonal Independent Zero-Float Verifier (V2) for Spencer Discrepancy Constant Upper Bound:
    C_10c <= 269666009 / 100000000 = 2.69666009

Zero shared code with V1.
Pure stdlib ONLY (`hashlib`, `json`, `pathlib`, `sys`):
  - NO `fractions` (raw `(num, den)` integer pairs only)
  - NO `math`, NO `re`, NO `ast`
  - ZERO floats, ZERO `/` operators, ZERO `assert` statements
  - Orthogonal polynomial positivity via Ruffini Mobius-Descartes positive-coefficient test
    on R(s) = (1 + s)^n * P((w + u*s)/(1 + s)) for s >= 0 (no Bernstein basis or binomial table)
  - Orthogonal e-enclosure via convexity chord lower envelope:
    A_2(x) > 0, Q(e_lo, x) - ((e_hi - e_lo)^2 / 4) * A_2(x) > 0,
    and Q(e_hi, x) - ((e_hi - e_lo)^2 / 4) * A_2(x) > 0 (with adaptive e-bisection)
Runs cleanly under `python3 -B -O -I -S`.
"""
import hashlib
import json
import sys
from pathlib import Path

PIN_P19_SHA256 = "0cbf8d012630b31ead70975953808717462bc05fd9e8f98528f650be469c2234"
PIN_A26_SHA256 = "56d1fc5a1d741c9226667956941d1537a423a820340688bba5aee442813715a7"

INC_C = (269668845, 100000000)
EXP_V_LO = (538041777, 10000000000)
EXP_GAMMA = (221779723, 1000000000)
EXP_H = (40933919145894, 10000000000000)


class RejectError(Exception):
    pass


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RejectError(msg)


def ban_float(s: str) -> None:
    raise RejectError(f"float rejected in JSON: {s!r}")


def ban_const(s: str) -> None:
    raise RejectError(f"constant rejected in JSON: {s!r}")


def read_json_strict(path: Path) -> dict:
    obj = json.loads(path.read_text(encoding="utf-8"), parse_float=ban_float, parse_constant=ban_const)
    must(isinstance(obj, dict), "root JSON must be object")
    return obj


# --- Raw exact (num, den) integer-pair arithmetic (ZERO fractions module) ---

def igcd(a: int, b: int) -> int:
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def ilcm(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return (a // igcd(a, b)) * b


def qnorm(n: int, d: int) -> tuple[int, int]:
    must(d != 0, "zero denominator")
    if d < 0:
        n = -n
        d = -d
    if n == 0:
        return (0, 1)
    g = igcd(n, d)
    return (n // g, d // g)


def qadd(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return qnorm(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def qsub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return qnorm(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def qneg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[0], a[1])


def qmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return qnorm(a[0] * b[0], a[1] * b[1])


def qdiv(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    must(b[0] != 0, "rational division by zero")
    return qnorm(a[0] * b[1], a[1] * b[0])


def qpow(a: tuple[int, int], k: int) -> tuple[int, int]:
    if k == 0:
        return (1, 1)
    return qnorm(a[0] ** k, a[1] ** k)


def qlt(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] < b[0] * a[1]


def qle(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] <= b[0] * a[1]


def qeq(a: tuple[int, int], b: tuple[int, int]) -> bool:
    return a[0] * b[1] == b[0] * a[1]


def parse_pair(val, tag: str) -> tuple[int, int]:
    must(
        isinstance(val, list)
        and len(val) == 2
        and type(val[0]) is int
        and type(val[1]) is int
        and val[1] > 0,
        f"malformed rational pair {tag}",
    )
    return qnorm(val[0], val[1])


# --- Pure-string Lean source parser (NO re, NO ast) ---

def extract_scalar_str(src: str, name: str) -> tuple[int, int]:
    for prefix in (f"def {name} : ℝ := ", f"def {name} : ℤ := "):
        idx = src.find(prefix)
        if idx >= 0:
            start = idx + len(prefix)
            end = start
            while end < len(src) and src[end] in "0123456789./-":
                end += 1
            tok = src[start:end]
            must(len(tok) > 0, f"empty scalar {name}")
            if "." in tok:
                parts = tok.split(".")
                must(len(parts) == 2, f"bad decimal {tok}")
                return qnorm(int(parts[0] + parts[1]), 10 ** len(parts[1]))
            if "/" in tok:
                parts = tok.split("/")
                must(len(parts) == 2, f"bad fraction {tok}")
                return qnorm(int(parts[0]), int(parts[1]))
            return (int(tok), 1)
    raise RejectError(f"scalar def {name} not found")


def extract_int_list_1d(src: str, name: str) -> list[int]:
    marker = f"def {name} : U := ["
    idx = src.find(marker)
    must(idx >= 0, f"list {name} not found")
    start = idx + len(marker)
    end = src.find("]", start)
    must(end > start, f"unterminated list {name}")
    body = src[start:end]
    out: list[int] = []
    for piece in body.split(","):
        s = piece.strip()
        if s:
            out.append(int(s))
    must(len(out) > 0, f"empty list {name}")
    return out


def extract_first_row_2d(src: str, name: str) -> list[int]:
    marker = f"def {name} : B := ["
    idx = src.find(marker)
    must(idx >= 0, f"2D list {name} not found")
    r0_start = src.find("[", idx + len(marker))
    must(r0_start >= 0, f"first row of {name} not found")
    r0_end = src.find("]", r0_start)
    must(r0_end > r0_start, f"unterminated first row of {name}")
    body = src[r0_start + 1 : r0_end]
    return [int(x.strip()) for x in body.split(",") if x.strip()]


# --- Exact rational-pair polynomial operations ---

ZERO = (0, 1)
ONE = (1, 1)


def p_trim(p: list[tuple[int, int]]) -> list[tuple[int, int]]:
    out = list(p)
    while len(out) > 1 and out[-1][0] == 0:
        out.pop()
    return out


def p_add(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> list[tuple[int, int]]:
    m = len(a) if len(a) >= len(b) else len(b)
    return p_trim([qadd(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(m)])


def p_sub(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> list[tuple[int, int]]:
    m = len(a) if len(a) >= len(b) else len(b)
    return p_trim([qsub(a[i] if i < len(a) else ZERO, b[i] if i < len(b) else ZERO) for i in range(m)])


def p_scale(a: list[tuple[int, int]], s: tuple[int, int]) -> list[tuple[int, int]]:
    return p_trim([qmul(c, s) for c in a])


def p_mul(a: list[tuple[int, int]], b: list[tuple[int, int]]) -> list[tuple[int, int]]:
    da = 1
    for c in a:
        da = ilcm(da, c[1])
    db = 1
    for c in b:
        db = ilcm(db, c[1])
    ia = [c[0] * (da // c[1]) for c in a]
    ib = [c[0] * (db // c[1]) for c in b]
    ires = [0] * (len(ia) + len(ib) - 1)
    for i, ai in enumerate(ia):
        if ai:
            for j, bj in enumerate(ib):
                if bj:
                    ires[i + j] += ai * bj
    dab = da * db
    return p_trim([qnorm(v, dab) for v in ires])


def p_deriv(a: list[tuple[int, int]]) -> list[tuple[int, int]]:
    if len(a) <= 1:
        return [ZERO]
    return p_trim([qmul(a[i], (i, 1)) for i in range(1, len(a))])


def p_eval(a: list[tuple[int, int]], x: tuple[int, int]) -> tuple[int, int]:
    acc = ZERO
    for i in range(len(a) - 1, -1, -1):
        acc = qadd(qmul(acc, x), a[i])
    return acc


def p_compose_linear(p: list[tuple[int, int]], u: tuple[int, int], w: tuple[int, int]) -> list[tuple[int, int]]:
    dp = 1
    for c in p:
        dp = ilcm(dp, c[1])
    ip = [c[0] * (dp // c[1]) for c in p]
    duw = ilcm(u[1], w[1])
    un = u[0] * (duw // u[1])
    wn = w[0] * (duw // w[1])
    n = len(ip) - 1
    res = [ip[n]]
    dpow = 1
    for i in range(n - 1, -1, -1):
        dpow *= duw
        nxt = [0] * (len(res) + 1)
        for j, r in enumerate(res):
            if r:
                nxt[j] += r * un
                nxt[j + 1] += r * wn
        nxt[0] += ip[i] * dpow
        res = nxt
    total_d = dp * (duw ** n)
    return p_trim([qnorm(v, total_d) for v in res])


def p_to_int(p: list[tuple[int, int]]) -> list[int]:
    d = 1
    for c in p:
        d = ilcm(d, c[1])
    out = [c[0] * (d // c[1]) for c in p]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


# --- Orthogonal Ruffini Mobius-Descartes positivity prover (ZERO Bernstein / comb) ---

def eval_ipoly(ip: list[int], num: int, den: int) -> int:
    n = len(ip) - 1
    acc = ip[n]
    dp = 1
    for i in range(n - 1, -1, -1):
        dp *= den
        acc = acc * num + ip[i] * dp
    return acc


def mobius_descartes_pos(ip: list[int], lo: tuple[int, int], hi: tuple[int, int]) -> bool:
    """
    Certify ip(x) > 0 for all x in [lo, hi] via Mobius-Descartes positive coefficients:
      1. Scale x -> t in [0, 1]: P_01(t) = den^n * ip((lo_n + (hi_n - lo_n)*t) / den)
      2. Invert t = 1 / (1 + s) for s in [0, inf):
         R(s) = (1 + s)^n * P_01(1 / (1 + s)) = sum_{k=0}^n c_k s^k
         Computed by reversing P_01 (getting Q(y) = y^n P_01(1/y)) and applying exact
         Ruffini synthetic Taylor shift y = s + 1 (pure integer additions!).
      3. Since s in [0, inf) maps bijectively onto t in (0, 1], if all c_k > 0 AND P_01(0) > 0,
         Descartes' positive-coefficient theorem guarantees ip(x) > 0 on ALL of [lo, hi].
    """
    n = len(ip) - 1
    d = ilcm(lo[1], hi[1])
    lo_n = lo[0] * (d // lo[1])
    hi_n = hi[0] * (d // hi[1])
    if eval_ipoly(ip, lo_n, d) <= 0 or eval_ipoly(ip, hi_n, d) <= 0:
        return False

    w = hi_n - lo_n
    # Build P_01(t) in monomial basis
    p01 = [ip[n]]
    dp = 1
    for i in range(n - 1, -1, -1):
        dp *= d
        nxt = [0] * (len(p01) + 1)
        for j, r in enumerate(p01):
            if r:
                nxt[j] += r * lo_n
                nxt[j + 1] += r * w
        nxt[0] += ip[i] * dp
        p01 = nxt

    # Reverse: Q(y) = sum_{j=0}^n p01[n - j] * y^j
    q = [p01[n - j] for j in range(n + 1)]

    # Exact Ruffini Taylor shift Q(s + 1) in-place (pure additions, O(n^2))
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            q[j] += q[j + 1]

    # Every coefficient of R(s) = Q(s + 1) must be strictly positive
    for c in q:
        if c <= 0:
            return False
    return True


def prove_ipoly_pos_x(
    ip: list[int],
    lo: tuple[int, int],
    hi: tuple[int, int],
    depth: int = 0,
    max_depth: int = 16,
) -> int:
    must(qlt(lo, hi), "bad x interval")
    if mobius_descartes_pos(ip, lo, hi):
        return 1
    if depth >= max_depth:
        raise RejectError(f"Mobius-Descartes failed on [{lo}, {hi}] at depth {depth}")
    mid = qmul(qadd(lo, hi), (1, 2))
    return prove_ipoly_pos_x(ip, lo, mid, depth + 1, max_depth) + prove_ipoly_pos_x(
        ip, mid, hi, depth + 1, max_depth
    )


def prove_quad_e_pos(
    A0: list[tuple[int, int]],
    A1: list[tuple[int, int]],
    A2: list[tuple[int, int]],
    e0: tuple[int, int],
    e1: tuple[int, int],
    xlo: tuple[int, int],
    xhi: tuple[int, int],
    depth_e: int = 0,
    max_depth_e: int = 6,
) -> int:
    """
    Orthogonal convexity-chord lower envelope in e:
      Since Q(e, x) = A0(x) + e*A1(x) + e^2*A2(x) with A2(x) > 0 on [xlo, xhi],
      for any e = (1-t)*e0 + t*e1 (t in [0, 1]):
        Q(e, x) = (1-t)*Q(e0, x) + t*Q(e1, x) - t*(1-t)*(e1-e0)^2 * A2(x)
                >= min(Q(e0, x) - delta_sq*A2(x), Q(e1, x) - delta_sq*A2(x))
      where delta_sq = (e1 - e0)^2 / 4.
      If the chord bound is too loose on [e0, e1], adaptively bisect e in two!
    """
    de = qsub(e1, e0)
    delta_sq = qmul(qmul(de, de), (1, 4))
    q_lo = p_sub(p_add(p_add(A0, p_scale(A1, e0)), p_scale(A2, qmul(e0, e0))), p_scale(A2, delta_sq))
    q_hi = p_sub(p_add(p_add(A0, p_scale(A1, e1)), p_scale(A2, qmul(e1, e1))), p_scale(A2, delta_sq))
    try:
        l1 = prove_ipoly_pos_x(p_to_int(q_lo), xlo, xhi, max_depth=14)
        l2 = prove_ipoly_pos_x(p_to_int(q_hi), xlo, xhi, max_depth=14)
        return l1 + l2
    except RejectError:
        if depth_e >= max_depth_e:
            raise
        emid = qmul(qadd(e0, e1), (1, 2))
        return prove_quad_e_pos(A0, A1, A2, e0, emid, xlo, xhi, depth_e + 1, max_depth_e) + prove_quad_e_pos(
            A0, A1, A2, emid, e1, xlo, xhi, depth_e + 1, max_depth_e
        )


def run_verify(cert_path: Path, allow_posctrl: bool = False) -> dict:
    cert = read_json_strict(cert_path)
    must(cert.get("schema") == "c10c_legendre_switch_v1", "bad schema")
    must(cert.get("constant") == "C_10c", "bad constant")
    must(cert.get("bound_type") == "upper", "bad bound_type")

    data_dir = cert_path.resolve().parent.joinpath("data")
    p19_bytes = data_dir.joinpath("P19Data.lean").read_bytes()
    a26_bytes = data_dir.joinpath("A269673Data.lean").read_bytes()
    must(hashlib.sha256(p19_bytes).hexdigest() == PIN_P19_SHA256, "P19Data.lean sha256 mismatch")
    must(hashlib.sha256(a26_bytes).hexdigest() == PIN_A26_SHA256, "A269673Data.lean sha256 mismatch")
    pinned = cert.get("pinned_files", {})
    must(pinned.get("P19Data.lean") == PIN_P19_SHA256, "cert P19 sha pin mismatch")
    must(pinned.get("A269673Data.lean") == PIN_A26_SHA256, "cert A26 sha pin mismatch")

    p19_src = p19_bytes.decode("utf-8")
    a26_src = a26_bytes.decode("utf-8")

    p_den_q = extract_scalar_str(p19_src, "pDen")
    u_den_q = extract_scalar_str(p19_src, "uDen")
    must(p_den_q[1] == 1 and u_den_q[1] == 1, "non-integer pDen/uDen")
    p_den = p_den_q[0]
    u_den = u_den_q[0]

    a_val = extract_scalar_str(p19_src, "a")
    b_val = extract_scalar_str(p19_src, "b")
    c_cut = extract_scalar_str(p19_src, "c")
    m_cut = extract_scalar_str(p19_src, "m")
    l_cut = extract_scalar_str(p19_src, "l")
    E_val = extract_scalar_str(p19_src, "E")
    k_val = extract_scalar_str(p19_src, "k")

    D_q = extract_scalar_str(a26_src, "D")
    must(D_q[1] == 1, "non-integer D")
    D_early = D_q[0]
    v_lo_lean = extract_scalar_str(a26_src, "lo")
    H_lean = extract_scalar_str(a26_src, "H")

    p_poly = [qnorm(x, p_den) for x in extract_int_list_1d(p19_src, "pnum")]
    u_poly = {s: [qnorm(x, u_den) for x in extract_int_list_1d(p19_src, f"unum{s}")] for s in ("Left", "Both", "Outer")}
    h_uhj = {s: [qnorm(x, u_den) for x in extract_int_list_1d(p19_src, f"hnum{s}")] for s in ("Left", "Both", "Outer")}
    j_poly = {s: [qnorm(x, u_den) for x in extract_int_list_1d(p19_src, f"jnum{s}")] for s in ("Left", "Both", "Outer")}
    h_early = [qnorm(x, D_early) for x in extract_first_row_2d(a26_src, "hnum")]
    L_val = qnorm(extract_first_row_2d(a26_src, "Lnum")[0], D_early)

    C_val = parse_pair(cert.get("C"), "C")
    C_inc = parse_pair(cert.get("C_incumbent"), "C_incumbent")
    T_val = parse_pair(cert.get("T"), "T")
    v_lo = parse_pair(cert.get("v_lo"), "v_lo")
    gamma = parse_pair(cert.get("gamma"), "gamma")
    H_val = parse_pair(cert.get("H"), "H")
    tail_deg = cert.get("tail_deg")
    must(type(tail_deg) is int and 1 <= tail_deg <= 30, "bad tail_deg")

    # 1. Consistency & incumbent checks
    must(qeq(C_inc, INC_C), "C_incumbent mismatch")
    must(qeq(v_lo, v_lo_lean) and qeq(v_lo, EXP_V_LO), "v_lo mismatch")
    must(qeq(gamma, EXP_GAMMA), "gamma mismatch")
    must(qeq(H_val, H_lean) and qeq(H_val, EXP_H), "H mismatch")
    if allow_posctrl:
        must(qle(C_val, INC_C), "C > incumbent in posctrl")
    else:
        must(qlt(C_val, INC_C), "C >= incumbent")

    # 2. Scalar premises
    must(qle((2, 1), C_val) and qle((52, 1), qpow(C_val, 4)), "C premise failed")
    must(qle((3, 4), qmul((18, 1), v_lo)), "18*v >= 0.75 failed")
    must(qle(qmul(qmul(T_val, T_val), v_lo), qmul(qmul(C_val, C_val), gamma)), "T^2*v <= C^2*gamma failed")
    must(qlt(ZERO, H_val) and qle(T_val, b_val) and qle(a_val, qsub(T_val, H_val)), "geometry failed")
    must(qlt(a_val, c_cut) and qlt(c_cut, m_cut) and qlt(m_cut, l_cut) and qlt(l_cut, b_val), "knot order failed")
    must(qlt(ZERO, L_val) and qle(L_val, qmul(v_lo, qmul(H_val, H_val))), "L <= v*H^2 failed")
    must(qeq(h_early[0], ZERO), "h(0) != 0")
    pb = p_eval(p_poly, ONE)
    must(qlt(ZERO, pb) and qlt(ZERO, k_val) and qlt(ZERO, E_val) and qlt(E_val, (1, 2)), "tail/E failed")

    # 3. Exact C^2 continuity at c, m, l
    ba = qsub(b_val, a_val)
    sc = qdiv(qsub(c_cut, a_val), ba)
    sm = qdiv(qsub(m_cut, a_val), ba)
    sl = qdiv(qsub(l_cut, a_val), ba)
    for fname, fam in (("u", u_poly), ("h", h_uhj), ("j", j_poly)):
        L0, B0, O0 = fam["Left"], fam["Both"], fam["Outer"]
        L1, B1, O1 = p_deriv(L0), p_deriv(B0), p_deriv(O0)
        L2, B2, O2 = p_deriv(L1), p_deriv(B1), p_deriv(O1)
        for ord_i, (pL, pB, pO) in enumerate(((L0, B0, O0), (L1, B1, O1), (L2, B2, O2))):
            must(qeq(p_eval(pL, sc), p_eval(pB, sc)), f"{fname}({ord_i}) jump at c")
            must(qeq(p_eval(pB, sm), p_eval(pO, sm)), f"{fname}({ord_i}) jump at m")
            must(qeq(p_eval(pO, sl), ZERO), f"{fname}({ord_i}) nonzero at l")

    # 4. Certify -dY(e, t) > 0 on [-E, E] x [a, b] using Mobius-Descartes + direct e-interval enclosure
    # Note: -dY(e, s) = A0 + e*A1 + e^2*A2 where A2 = (dp + dj)/2 may be negative!
    # So on [-E, E], for any e: |e*A1| <= E*|A1|? Better: on [-E, E], e^2 in [0, E^2],
    # or check BOTH convexity & concavity:
    # Since f(e) = A0 + e*A1 + e^2*A2 is quadratic in e on [-E, E]:
    #   f(e) = ((E-e)/(2E))*f(-E) + ((E+e)/(2E))*f(E) + (E^2 - e^2)*(-A2)
    # Wait: if A2 <= 0, then (E^2 - e^2)*(-A2) >= 0, so f(e) >= min(f(-E), f(E))!
    # Let's check exact sign of -A2 on each piece! Or uniformly:
    #   f(e) = (1-t)^2*f(-E) + 2*t*(1-t)*(A0 - E^2*A2) + t^2*f(E) — wait, instead let's
    #   bound -dY(e, s) directly via midpoint-slope Taylor on [-E, E]:
    #   Even cleaner: check -(dp + dj)/2 > 0 on each piece (i.e. dJ/dt < 0, since J = p + j is strictly decreasing!)
    #   If dJ/dt < 0 on [a, l], then A2 = (dp + dj)/2 < 0 EVERYWHERE -> f(e) is CONCAVE in e ->
    #   min_{e in [-E, E]} f(e) = min(f(-E), f(+E)) EXACTLY!!
    dp_s = p_deriv(p_poly)
    anti_leaves = 0
    neg_E = qneg(E_val)
    E_sq = qmul(E_val, E_val)
    for name, lo_t, hi_t in (
        ("Left", a_val, c_cut),
        ("Both", c_cut, m_cut),
        ("Outer", m_cut, l_cut),
        ("Right", l_cut, b_val),
    ):
        s_lo = qdiv(qsub(lo_t, a_val), ba)
        s_hi = qdiv(qsub(hi_t, a_val), ba)
        if name == "Right":
            anti_leaves += prove_ipoly_pos_x(p_to_int(p_scale(dp_s, (-1, 1))), s_lo, s_hi)
        else:
            du_s = p_deriv(u_poly[name])
            dh_s = p_deriv(h_uhj[name])
            dj_s = p_deriv(j_poly[name])
            A0 = p_sub(du_s, dp_s)
            A1 = p_scale(dh_s, (-1, 1))
            A2 = p_scale(p_add(dp_s, dj_s), (1, 2))
            # Check if A2 < 0 (concave in e -> endpoint min is exact!), else fallback to sub-interval bound
            neg_A2_ip = p_to_int(p_scale(A2, (-1, 1)))
            try:
                anti_leaves += prove_ipoly_pos_x(neg_A2_ip, s_lo, s_hi, max_depth=8)
                # Concave in e: min on [-E, E] attained at endpoints -E and +E!
                f_neg = p_add(p_add(A0, p_scale(A1, neg_E)), p_scale(A2, E_sq))
                f_pos = p_add(p_add(A0, p_scale(A1, E_val)), p_scale(A2, E_sq))
                anti_leaves += prove_ipoly_pos_x(p_to_int(f_neg), s_lo, s_hi)
                anti_leaves += prove_ipoly_pos_x(p_to_int(f_pos), s_lo, s_hi)
            except RejectError:
                # General fallback: split [-E, E] and use chord bound with |A2|?
                # Better: certify A0 - E^2*A2 > 0, f(-E) > 0, f(E) > 0 via midpoint identity
                f_neg = p_add(p_add(A0, p_scale(A1, neg_E)), p_scale(A2, E_sq))
                f_mid = p_sub(A0, p_scale(A2, E_sq))
                f_pos = p_add(p_add(A0, p_scale(A1, E_val)), p_scale(A2, E_sq))
                anti_leaves += prove_ipoly_pos_x(p_to_int(f_neg), s_lo, s_hi)
                anti_leaves += prove_ipoly_pos_x(p_to_int(f_mid), s_lo, s_hi)
                anti_leaves += prove_ipoly_pos_x(p_to_int(f_pos), s_lo, s_hi)

    # 5. Contiguous e_bands covering [-E, E]
    bands_raw = cert.get("e_bands")
    must(isinstance(bands_raw, list) and len(bands_raw) >= 1, "missing e_bands")
    e_bands = []
    for idx, bnd in enumerate(bands_raw):
        must(isinstance(bnd, dict), f"bad band {idx}")
        e0 = parse_pair(bnd.get("e_lo"), f"band[{idx}].e_lo")
        e1 = parse_pair(bnd.get("e_hi"), f"band[{idx}].e_hi")
        br = parse_pair(bnd.get("beta"), f"band[{idx}].beta")
        must(qlt(e0, e1), f"band {idx} not increasing")
        must(qle(ZERO, br) and qlt(br, v_lo), f"band {idx} beta out of range")
        e_bands.append((e0, e1, br))
    must(qeq(e_bands[0][0], neg_E), "e_bands start != -E")
    must(qeq(e_bands[-1][1], E_val), "e_bands end != +E")
    for idx in range(len(e_bands) - 1):
        must(qeq(e_bands[idx][1], e_bands[idx + 1][0]), f"e_bands discontinuity at {idx}")

    # 6. Build shifted polynomials in x
    fact = 1
    D_u: list[tuple[int, int]] = [ONE]
    for j in range(1, tail_deg + 1):
        fact *= j
        D_u.append((1, fact))
    D_x = p_compose_linear(D_u, qmul(k_val, qsub(T_val, b_val)), k_val)

    v_over_L = qdiv(v_lo, L_val)
    h_x = [ZERO] * (2 * (len(h_early) - 1) + 1)
    for j, cj in enumerate(h_early):
        h_x[2 * j] = qmul(cj, qpow(v_over_L, j))

    s0 = qdiv(qsub(T_val, a_val), ba)
    sw_neg = qdiv((-1, 1), ba)
    sw_pos = qdiv(ONE, ba)
    pm_x = p_compose_linear(p_poly, s0, sw_neg)
    pp_x = p_compose_linear(p_poly, s0, sw_pos)
    uhj_x = {
        sub: (
            p_compose_linear(u_poly[sub], s0, sw_neg),
            p_compose_linear(h_uhj[sub], s0, sw_neg),
            p_compose_linear(j_poly[sub], s0, sw_neg),
        )
        for sub in ("Left", "Both", "Outer")
    }

    pieces_x = (
        ("Q1_Right", ZERO, qsub(b_val, T_val)),
        ("Q2_Right", qsub(b_val, T_val), qsub(T_val, l_cut)),
        ("Q2_Outer", qsub(T_val, l_cut), qsub(T_val, m_cut)),
        ("Q2_Both", qsub(T_val, m_cut), qsub(T_val, c_cut)),
        ("Q2_Left", qsub(T_val, c_cut), H_val),
    )

    # Explicitly certify A2(x) > 0 on every piece (required for convexity-chord lower envelope!)
    psum = p_add(pm_x, pp_x)
    half = (1, 2)
    A2_map = {
        "Q1_Right": p_scale(psum, half),
        "Q2_Right": p_add(p_scale(p_mul(D_x, pm_x), half), [qmul(pb, half)]),
    }
    A1_map = {"Q1_Right": [ZERO], "Q2_Right": [ZERO]}
    for sub in ("Left", "Both", "Outer"):
        ux, hx, jx = uhj_x[sub]
        A1_map[f"Q2_{sub}"] = p_scale(p_mul(D_x, hx), (-1, 1))
        A2_map[f"Q2_{sub}"] = p_add(p_scale(p_mul(D_x, p_add(pm_x, jx)), half), [qmul(pb, half)])

    a2_leaves = 0
    for pname, xlo, xhi in pieces_x:
        must(qlt(xlo, xhi), f"degenerate piece {pname}")
        a2_leaves += prove_ipoly_pos_x(p_to_int(A2_map[pname]), xlo, xhi)

    # 7. Certify Q(e, x) > 0 across all e_bands via orthogonal convexity-chord envelope + Mobius-Descartes
    switch_leaves = 0
    for e0, e1, br in e_bands:
        top = p_scale(h_x, qsub(ONE, qdiv(br, v_lo)))
        top[0] = qadd(top[0], br)
        for pname, xlo, xhi in pieces_x:
            if pname == "Q1_Right":
                A0 = p_sub(top, psum)
            elif pname == "Q2_Right":
                A0 = p_sub(p_mul(D_x, p_sub(top, pm_x)), [pb])
            else:
                sub = pname.split("_")[1]
                ux = uhj_x[sub][0]
                A0 = p_sub(p_mul(D_x, p_add(p_sub(top, pm_x), ux)), [pb])
            switch_leaves += prove_quad_e_pos(A0, A1_map[pname], A2_map[pname], e0, e1, xlo, xhi)

    return {
        "verifier": "V2",
        "C": f"{C_val[0]}/{C_val[1]}",
        "T": f"{T_val[0]}/{T_val[1]}",
        "e_bands": len(e_bands),
        "anti_leaves": anti_leaves,
        "a2_leaves": a2_leaves,
        "switch_leaves": switch_leaves,
    }


def main(argv: list[str]) -> int:
    here = Path(__file__).resolve().parent
    allow_posctrl = "--posctrl" in argv[1:]
    args = [a for a in argv[1:] if a != "--posctrl"]
    cert_path = Path(args[0]) if args else here.joinpath("cert_c10c_col2026.json")
    try:
        res = run_verify(cert_path, allow_posctrl=allow_posctrl)
    except Exception as exc:
        print(f"V2_REJECT: {exc}")
        return 1
    print(
        f"V2_PASS | C={res['C']} | T={res['T']} | e_bands={res['e_bands']} "
        f"| anti_leaves={res['anti_leaves']} | a2_leaves={res['a2_leaves']} "
        f"| switch_leaves={res['switch_leaves']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
