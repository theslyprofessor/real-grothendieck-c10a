# C_10a (Real Grothendieck Constant K_G^R): Certified Upper Bound

## Certified Record

- **Constant**: $C_{10} = K_G^{\mathbb{R}}$ (the real Grothendieck constant)
- **New certified upper bound**:
  $$K_G^{\mathbb{R}} < \frac{17796664913}{10000000000} = 1.7796664913$$
  (tighter certified ceiling: $K_G^{\mathbb{R}} < 1.7796664912076$)
- **Previous live upper bound** ([NW2026-10a]):
  $K_G^{\mathbb{R}} < 1.77966652$ (exact closure $1.7796665163754417$)
- **Strict gain**:
  - $287 / 10^{10} = 2.87 \times 10^{-8}$ over the published [NW2026-10a] bound ($1.77966652$)
  - $2.517 \times 10^{-8}$ over the unrounded [NW2026-10a] bound ($1.7796665163754417$)

## Method

We retain the pinned dimension-4 Fourier kernel $D$ of [Du2026-10a] (`ed68015ea7e6`) and the pinned degree-2403 head coefficient enclosure of [NW2026-10a] (`48ea993beb8a`), and replace [Gu2026]'s smooth Gaussian stopping rule $a(x) = 2\Phi_0(3x) - 1$ with a piecewise-affine plus sign-reversing tail-dip odd function $a: \mathbb{R} \to [-1, 1]$:

$$a(x) = \begin{cases} c_0 + c_1 x, & 0 < x < \tau_1, \\ 1, & \tau_1 \le x < \tau_2, \\ v_{\text{dip}}, & \tau_2 \le x < \tau_3, \\ 1, & x \ge \tau_3, \end{cases}$$

with $a(0) = 0$, $a(-x) = -a(x)$, continuation probability $d(x) = 1 - |a(x)| \in [0, 1]$, and exact rational parameters:

- $c_0 = \frac{39}{250} = 0.156$, $\tau_1 = \frac{23}{40} = 0.575$, $c_1 = \frac{1 - c_0}{\tau_1} = \frac{844}{575}$
- $\tau_2 = \frac{17}{5} = 3.4$, $\tau_3 = \frac{19}{5} = 3.8$, $v_{\text{dip}} = -\frac{1}{2}$
- Mixing probability $p = \frac{76392}{10^{11}} = \frac{9549}{12500000000}$

In each round of the renewal scheme $R = (1 - p) D + p (L + C R)$, with probability $p$ a standard Gaussian vector $g \sim N(0, I)$ is drawn and each undecided input with projection $X$ outputs $+1$ with probability $\frac{|a(X)| + a(X)}{2}$, $-1$ with probability $\frac{|a(X)| - a(X)}{2}$, and continues with probability $d(X) = 1 - |a(X)|$. Because $a$ is odd and $d$ is even, Mehler's formula gives

$$L(t) = \frac{\pi}{2}\mathbb{E}[a(X)a(Y)] = \sum_{j=0}^{\infty} L_{2j+1} t^{2j+1}, \qquad C(t) = \mathbb{E}[d(X)d(Y)] = \sum_{m=0}^{\infty} C_{2m} t^{2m}$$

with $L_{2j+1} = \frac{\pi}{2} \alpha_{2j+1}^2 \ge 0$ and $C_{2m} = \delta_{2m}^2 \ge 0$. The nonzero origin limit $c_0 > 0$ improves the linear-to-$L^2$ trade-off, while the sign-reversing tail dip on $[17/5, 19/5]$ increases the Hermite moments around $k = 11$ (matching Du's dominant negative coefficient $D_{11} \approx -3.16028 \times 10^{-5}$) at negligible cost to $L(1)$ and $C(1) - C_0$.

All Hermite moments $\alpha_{2j+1}$ and $\delta_{2j}$ ($j = 1 \dots 110$, covering $70$ certified negative odd coefficients up to $k = 221$) are evaluated in closed form via integration by parts:

$$\int_0^{\tau_1} \mathrm{He}_n(x)\phi(x)\,dx = \mathrm{He}_{n-1}(0)\phi(0) - \mathrm{He}_{n-1}(\tau_1)\phi(\tau_1), \qquad \int_{\tau_2}^{\tau_3} \mathrm{He}_n(x)\phi(x)\,dx = \mathrm{He}_{n-1}(\tau_2)\phi(\tau_2) - \mathrm{He}_{n-1}(\tau_3)\phi(\tau_3).$$

We also tighten the Parseval tail cutoff $\tau_{\text{tail}}$ from $3251 / 10^{10}$ to $324531 / 10^{12}$ (verified via $C_4^2 < 14 \cdot 2404^7 \cdot \tau_{\text{tail}}^2$) and retain the full rational lower bound on $W(D)$ without 12-digit truncation.

## Verification

Run the standalone zero-dependency, zero-float Python 3 stdlib verifier:

```bash
python3 -W error verify_c10a.py
```

The verifier:
1. Checks SHA-256 hashes of all 4 pinned [Du2026-10a] JSON files (`du_cert/`) and the pinned [NW2026-10a] `head_2403.json` (`nw_cert/head_2403.json`).
2. Cross-checks interval overlap between `head_2403.json` and both Du engines for $k \le 1603$, verifies Du's 2048-panel $C_4$ mean-square bound, and checks the Parseval tail cutoff.
3. Encloses $\pi$, $\sqrt{2\pi}$, $e^{-\tau_i^2/2}$, and $\int_0^{\tau_i} e^{-x^2/2}\,dx$ using outward-rounded exact `Fraction` + `math.isqrt` interval arithmetic (zero floats anywhere in the AST or runtime).
4. Certifies $W(R) \ge 0.882635221012130$ and $K_G^{\mathbb{R}} < 1.7796664912076 < 1.7796664913$.
5. Rejects 8/8 planted-error negative controls (tighter claim, understated tail cutoff, $|v_{\text{dip}}| > 1$, invalid breakpoint order, zero negative coefficients, degraded $W(D)$, invalid $p = 1$, corrupted $c_{11}$).
6. Completes in under 0.2 seconds with zero warnings.

## Files

- `verify_c10a.py`: Standalone zero-float exact verifier
- `du_cert/`: Pinned [Du2026-10a] certificate JSON files (`ed68015ea7e6`)
- `nw_cert/head_2403.json`: Pinned [NW2026-10a] degree-2403 head coefficient enclosure (`48ea993beb8a`)
- `README.md`: Documentation
