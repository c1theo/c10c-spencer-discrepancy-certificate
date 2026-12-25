# Certified Upper Bound for Spencer's Discrepancy Constant ($C_{10c} \le 269666009/100000000 = 2.69666009$)

## Theorem

Let $C_{10c}$ be the least constant $K$ such that for every integer $n \ge 1$ and every matrix $A \in [-1, 1]^{n \times n}$,

$$\mathrm{disc}(A) := \min_{x \in \{\pm 1\}^n} \|Ax\|_\infty \;\le\; K\sqrt{n}.$$

Then

$$C_{10c} \;\le\; \frac{269666009}{100000000} \;=\; 2.69666009.$$

This strictly improves the prior best recorded upper bound `[Smi2026-10cB]` ($269668845/100000000 = 2.69668845^*$) by

$$-\frac{2836}{100000000} \;=\; -\frac{709}{25000000} \;=\; -0.00002836 \quad (-2.836 \times 10^{-5}),$$

while inheriting Evan Sinclair Smith's Lean 4 formalization (`evnsnclr/spencer-10c-p22` at pinned commit `492897c118d30a3d674bf654d33f09f3dc0eaa20`) of the empirical-moment early descent (`A269673`), the compact terminal Legendre barrier (`P19`), the harmonic Fourier rounding (`S1130`), and the polynomial coordinate budget (`R295`) completely unmodified.

## Mathematical Sharpening: Direct Legendre-Score Antitone Transfer + Unclamped Exponential Tail

In `Spencer/Offset/Switch.lean` (`evnsnclr/spencer-10c-p22`), the transfer from the early-descent output (`R.value z = lo`, $y_i^2 \le L(\mathrm{lo})$, $\sum_{i=1}^n h(\mathrm{lo}, y_i^2/L(\mathrm{lo})) \le n\,\mathrm{lo}$) to the terminal condition `m.cost lo (margins (C*sqrt(gamma)) y) < n` loses margin in two distinct steps:

1. **Discarded Legendre duality gap (`score_le_total`):** `Barrier.transfer` bounds the terminal Legendre score
   $$m.\mathrm{score}(t) := \sum_{i} m.Y(e^*, t_i), \qquad e^* := m.\mathrm{avg}(t) = \frac{\sum_i m.h(t_i)}{\sum_i m.J(t_i)} \in [-E, E]$$
   above by $m.\mathrm{total}(t) = \sum_i m.p(t_i)$ via $m.h(t)^2 \le 2\,m.u(t)\,m.J(t)$, discarding the strictly positive gap $u(t) - h(t)^2/(2 J(t))$ (up to $\approx 1.87 \times 10^{-5}$ near the active contact $t \approx 2.31$).
2. **Clamped increasing-margin tail (`min b`):** `Barrier.comparison` freezes $m.p(T + x)$ at the constant $m.p(b)$ once $T + x > b = 5.5$, discarding the exponential decay $m.p_{\mathrm{ext}}(T + x) = m.p(b)\,e^{-k(T + x - b)}$ ($k = 4.32544$, $p(b) \approx 4.8416 \times 10^{-6}$).

We eliminate both losses simultaneously without modifying any upstream descent, terminal, coordinate, or rounding module:

### Lemma 1 (Strict Antitonicity of $t \mapsto m.Y(e, t)$ on $[a, \infty)$)

For every fixed $e \in [-E, E] = [-17/200, 17/200]$, the extended terminal Legendre potential

$$m.Y(e, t) = \begin{cases} p(t) - u(t) + e\,h(t) - \frac{e^2}{2}(p(t) + j(t)), & t \in [a, l], \\ \left(1 - \frac{e^2}{2}\right) p(t), & t \in (l, b], \\ \left(1 - \frac{e^2}{2}\right) p(b)\,e^{-k(t - b)}, & t > b, \end{cases}$$

is globally $C^2$-smooth across the internal knots $c = 1.65$, $m = 2.38$, $l = 4$, continuous at $b = 5.5$, and strictly decreasing on $[a, \infty)$.

*Proof.* In `P19` (`Compact.lean`, `P19Assemble.lean`, `Outside.lean`), `p, u, h, j` are continuously differentiable on $[a, b]$ (`dp, du_cut, dh_cut, dj_cut`) and satisfy $m.Y(e, t) > 0$ (`Y_pos`) and $m.S(e, t) = -t\,m.dY(e, t) - 2\,m.Y(e, t) > 0$ (`S_pos`) for all $e \in [-E, E]$ and $t \in [a, b]$. Since $t \ge a = 1.265 > 0$, it follows immediately that

$$m.dY(e, t) < -\frac{2\,m.Y(e, t)}{t} < 0 \qquad \forall (e, t) \in [-E, E] \times [a, b].$$

Moreover, both standalone verifiers independently certify exact $C^2$ matching of $(u, h, j)$ at $c, m, l$ and exact polynomial positivity $-m.dY(e, t) > 0$ across all four pieces $[a, c], [c, m], [m, l], [l, b] \times [-E, E]$ directly from the pinned `P19Data.lean` integer coefficients. On $[b, \infty)$, $1 - e^2/2 \ge 1 - E^2/2 > 0$, $p(b) > 0$, and $k = 4.32544 > 0$, so $(1 - e^2/2)p(b)e^{-k(t-b)}$ is strictly decreasing and matches continuously at $t = b$. $\square$

### Lemma 2 (Direct Legendre-Score Transfer)

Let $v = \mathrm{lo} = 538041777/10^{10}$, $\gamma = 221779723/10^9$, $H = 40933919145894/10^{13}$, $T = 5474937009/10^9$, and $C = 269666009/10^8$, satisfying $T^2 v \le C^2 \gamma$, $a \le T - H$, $T \le b$, and $L(v) \le v H^2$. Suppose that for every $e \in [-E, E]$ there exists $\beta(e) \in [0, v)$ such that

$$m.Y(e, T - x) + m.Y(e, T + x) \;<\; \beta(e) + \left(1 - \frac{\beta(e)}{v}\right) h\!\left(v, \frac{v x^2}{L(v)}\right) \qquad \forall x \in [0, H]. \tag{$\star$}$$

Then for any $y \in \mathbb{R}^n$ with $y_j^2 \le L(v)$ and $\sum_{j=1}^n h(v, y_j^2 / L(v)) \le n v$, setting $c = C\sqrt{\gamma}$ and $t_{(0,j)} = (c - y_j)/\sqrt{v}$, $t_{(1,j)} = (c + y_j)/\sqrt{v}$, we have $t_i \ge a$ for all $i$ and $m.\mathrm{cost}(v, \mathrm{margins}(c, y)) < n$.

*Proof.* Set $x_j := |y_j|/\sqrt{v} \in [0, H]$. Since $T \le c/\sqrt{v}$, we have $(c - |y_j|)/\sqrt{v} \ge T - x_j \ge a$ and $(c + |y_j|)/\sqrt{v} \ge T + x_j \ge a$. By `Barrier.avg_mem`, $e^* := m.\mathrm{avg}(t) \in [-E, E]$. Applying Lemma 1 at the single shared parameter $e = e^*$ to every coordinate pair $(c \pm y_j)/\sqrt{v}$ and summing $(\star)$ at $e = e^*$ yields

$$m.\mathrm{score}(t) = \sum_{j=1}^n \Big[m.Y\!\left(e^*, \tfrac{c - y_j}{\sqrt{v}}\right) + m.Y\!\left(e^*, \tfrac{c + y_j}{\sqrt{v}}\right)\Big] \le \sum_{j=1}^n \big[m.Y(e^*, T - x_j) + m.Y(e^*, T + x_j)\big] < n\beta(e^*) + \left(1 - \frac{\beta(e^*)}{v}\right) n v = n v.$$

Hence $m.\mathrm{cost}(v, \mathrm{margins}(c, y)) = m.\mathrm{score}(t)/v < n$. Substituting into `Offset.Barrier.finish` and `Offset.square_of_early` (with the unmodified fourth-moment bound for $n \le 17$) gives $C_{10c} \le C$. $\square$

### Exact Polynomial Reduction of $(\star)$

For $x \in [0, b - T]$, both $T - x \ge l$ and $T + x \le b$, so $(\star)$ is the exact polynomial inequality

$$Q_1(e, x) := \beta(e) + \left(1 - \frac{\beta(e)}{v}\right) h\!\left(v, \frac{v x^2}{L(v)}\right) - \left(1 - \frac{e^2}{2}\right)\big(p(T - x) + p(T + x)\big) > 0.$$

For $x \in [b - T, H]$, we have $u := k(T + x - b) \ge 0$, so $e^{-u} \le 1 / D_{10}(u)$ where $D_{10}(u) := \sum_{j=0}^{10} u^j / j! > 0$. Clearing the positive denominator $D_{10}(u)$ reduces $(\star)$ on each of the four exact pieces $[b - T, T - l]$, $[T - l, T - m]$, $[T - m, T - c]$, $[T - c, H]$ to the pure polynomial inequality

$$Q_2(e, x) := D_{10}(k(T + x - b)) \Big[\beta(e) + \left(1 - \frac{\beta(e)}{v}\right) h\!\left(v, \frac{v x^2}{L(v)}\right) - m.Y(e, T - x)\Big] - \left(1 - \frac{e^2}{2}\right) p(b) > 0.$$

Because both $Q_1(e, x)$ and $Q_2(e, x)$ are exact quadratics $A_0(x) + e A_1(x) + e^2 A_2(x)$ in $e$ with $A_2(x) > 0$, we partition $[-17/200, 17/200]$ into `17` contiguous exact rational bands $[e_r, e_{r+1}]$ with constant rational $\beta_r$ on each band (`cert_c10c_col2026.json`) and certify strict positivity across all `17` bands and all `5` $x$-pieces using two completely independent, zero-shared-code, zero-float pure-stdlib verifiers:

- **V1 (`verify_c10c_v1.py`, `3.87 s`):** Exact `fractions.Fraction` + exact quadratic-in-$e$ Bernstein decomposition $(B_0, B_1, B_2)$ + exact integer Bernstein subdivision in $x$ (`10` antitonicity leaves + `359` switch leaves).
- **V2 (`verify_c10c_v2.py`, `21.15 s`):** ZERO `fractions`, ZERO `math`, ZERO `re`, ZERO `ast` — raw `(num, den)` integer pairs only + pure-string Lean parser + orthogonal Ruffini Möbius–Descartes positive-coefficient transformation in $x$ (`R(s) = (1+s)^n P_{01}(1/(1+s))`) + orthogonal convexity-chord lower envelope in $e$ (`A_2(x) > 0`, `Q(e_lo) - ((e_hi - e_lo)^2/4) A_2 > 0`, `Q(e_hi) - ((e_hi - e_lo)^2/4) A_2 > 0`) (`10` antitonicity leaves + `5` $A_2$-positivity leaves + `264` switch leaves).

## Verification Receipts & Reproducibility

Run all verification checks from the repository root (`python3` 3.11+):

```bash
python3 -B audit_verifiers_ast.py
python3 -B -O -I -S verify_c10c_v1.py
python3 -B -O -I -S verify_c10c_v1.py --posctrl cert_c10c_posctrl_smi2026.json
python3 -B -O -I -S verify_c10c_v2.py
python3 -B -O -I -S verify_c10c_v2.py --posctrl cert_c10c_posctrl_smi2026.json
python3 -B crosscheck_mpmath_80.py
python3 -B test_negative_controls.py
```

### Summary of Verified Outputs

- **AST Hygiene (`audit_verifiers_ast.py`):** `AST_AUDIT_PASS` — `0` floats, `0` `/` operators, `0` `assert`s, `0` banned imports (`math` banned on both; `fractions`, `re`, `ast` banned on V2), strict JSON `parse_float`/`parse_constant` enforced on both.
- **V1 Main (`-B -O -I -S`):** `V1_PASS | C=269666009/100000000 | T=5474937009/1000000000 | e_bands=17 | anti_leaves=10 | switch_leaves=359` (`3.87 s`).
- **V1 Positive Control (`[Smi2026-10cB]`, `-B -O -I -S`):** `V1_PASS | C=53933769/20000000 | T=1368748647/250000000 | e_bands=7 | anti_leaves=10 | switch_leaves=108`.
- **V2 Main (`-B -O -I -S`):** `V2_PASS | C=269666009/100000000 | T=5474937009/1000000000 | e_bands=17 | anti_leaves=10 | a2_leaves=5 | switch_leaves=264` (`21.15 s`).
- **V2 Positive Control (`[Smi2026-10cB]`, `-B -O -I -S`):** `V2_PASS | C=53933769/20000000 | T=1368748647/250000000 | e_bands=7 | anti_leaves=10 | a2_leaves=5 | switch_leaves=72`.
- **80-Digit `mpmath` Cross-Check (`crosscheck_mpmath_80.py`):** `MPMATH_80_CROSSCHECK_PASS` — $T\sqrt{v/\gamma} = 2.6966600896229525\ldots$ (`C_gap = +3.770e-10`), `sq_margin = +4.510e-10`, $\min(-dY/dt) = +2.0865 \times 10^{-5} > 0$, direct `mp.exp` global minimum switch gap $= +1.3044 \times 10^{-11} > 0$.
- **Hostile Negative Controls (`test_negative_controls.py`):** `18/18` planted-error attacks strictly rejected by **both** V1 and V2 under `-B -O -I -S`.

## File Manifest (SHA-256)

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `audit_verifiers_ast.py` | 3,569 | `4cb69aa54619f7eea11a8c00a89679614c1d3984a04d03c37f0d51426b9cbc66` |
| `cert_c10c_col2026.json` | 3,584 | `27826e8d0ad5d579c7b1f31efb7569ceb68a81122afcda75b15243aa57fb8506` |
| `cert_c10c_posctrl_smi2026.json` | 1,941 | `28e825f94073b18c4c839731432f8628ec798339a47b96acb9feac689dfbe30c` |
| `crosscheck_mpmath_80.py` | 6,000 | `fee537684980bd0632bbd4c13c60cd60ab9876c7ff5202803b6a581a6faa6583` |
| `data/A269673Data.lean` | 12,642 | `56d1fc5a1d741c9226667956941d1537a423a820340688bba5aee442813715a7` |
| `data/P19Data.lean` | 66,680 | `0cbf8d012630b31ead70975953808717462bc05fd9e8f98528f650be469c2234` |
| `test_negative_controls.py` | 4,465 | `dc6a2b9e84c1eb749b9c84b8dc6473f5bad30921529a4a55e0303032e735bd4e` |
| `verify_c10c_v1.py` | 18,146 | `ca4e205fe0edbdd06f6f28f845da1e8483398eb57c4016826f8fcbebb6f32653` |
| `verify_c10c_v2.py` | 24,575 | `6941207aaf78d262644a7de2f6ad1cfdf1820caf7ac21cb87c6898ca3748e323` |

## Attribution & Disclosure

Prepared by Theo Coleman (BespokeWorks AI Ltd) with AI assistance for mathematical exploration, exact certificate construction, dual verifier implementation, and negative-control auditing; all analytic arguments, certificates, and verification logs were reviewed and verified by Theo Coleman. Builds directly on Evan Sinclair Smith's Lean 4 formalization `[Smi2026-10cB]` (`evnsnclr/spencer-10c-p22` @ `492897c118d30a3d674bf654d33f09f3dc0eaa20`, inherited unmodified) and earlier potential/switch methods of `[RS2026]`, `[Gu2026]`, `[Smi2026-10c]`, and `[Tir2026-10c]`. Unrefereed; independent third-party replay is welcome.
