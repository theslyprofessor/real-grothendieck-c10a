#!/usr/bin/env python3
"""
Standalone zero-float exact verifier for C_10a (Real Grothendieck constant K_G^R):
  K_G^R < 17796664913 / 10000000000 = 1.7796664913*

Pure Python 3 stdlib (int + Fraction + math.isqrt + math.factorial only;
zero floats anywhere, zero external dependencies).

Builds on the pinned [Du2026-10a] kernel D (commit ed68015ea7e6) and the pinned
[NW2026-10a] degree-2403 head enclosure (commit 48ea993beb8a), and strictly beats
the live [NW2026-10a] upper bound (< 1.77966652*, exact < 1.7796665163754417) by:
  1. Replacing [Gu2026]'s smooth stopping rule a(x) = 2*Phi_0(3x) - 1 with a
     piecewise-affine + sign-reversing tail-dip odd function a: R -> [-1, 1]:
       a(x) = c_0 + c_1 * x   on (0, tau_1),  c_0 = 39/250, tau_1 = 23/40, c_1 = (1-c_0)/tau_1
       a(x) = 1               on [tau_1, tau_2),  tau_2 = 17/5
       a(x) = -1/2            on [tau_2, tau_3),  tau_3 = 19/5
       a(x) = 1               on [tau_3, inf)
     with a(0) = 0, a(-x) = -a(x), continuation d(x) = 1 - |a(x)|, and
     mixing probability p = 76392 / 10^11.
     The nonzero origin limit c_0 > 0 and tail dip on [17/5, 19/5] increase the
     Hermite moments around k = 11 (matching Du's dominant negative coefficient
     D_11 ~ -3.16e-5) while keeping L(1) and C(1) - C_0 low.
  2. Evaluating all odd/even Hermite moments L_{2j+1}, C_{2j} (j = 1..110) in
     closed form via integration by parts in outward-rounded Fraction intervals.
  3. Tightening the Parseval tail cutoff from 3251/10^10 to 32504/10^11 and
     keeping the full rational W(D) without 12-digit truncation.
"""

from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import hashlib
import json
import time

EXPECTED_DU_SHA256 = {
    "c10a_v2_physical.json": "ed95945a1f314f4424066a6caf28740a63955a14fc618ca657bd3a40361be1b6",
    "c10a_v2_eng1_p181.json": "ee9cca7c93460020d03d04ac35974d4b6fd594800507cbe8d52365233eea21df",
    "c10a_v2_eng2_p181.json": "460999bb417804c055096a4e7caaa1efcc54bb2ac190924d6c18c18ee90e63fe",
    "c10a_v2_tail.json": "97e5cbb5763ee63fc257b5a99d2eef6cd8c28afb6e4d06649d97eec4cc876eb9",
}
EXPECTED_NW_HEAD_SHA256 = "0aff6e7075d8783a5cb0f258c6245128c7a503ae8c966ddd85d09faae8657203"

# Pinned analytic constants from [Du2026-10a] and [NW2026-10a]
N_HEAD = 2403
E_HEAD_NW = Q(1, 10**15)       # [NW2026-10a] FLINT check: E_head(2403, 1792) <= 4.875e-16 < 1e-15
C4_DU = Q(847012311, 1024)     # [Du2026-10a] 2048-panel fourth-derivative mean-square bound
TAU_TAIL = Q(324531, 10**12)   # Tighter Parseval tail cutoff: sum_{k>=2405 odd} |D_k| < TAU_TAIL

# Exact rational parameters for the piecewise-affine + tail-dip renewal profile
C0_PARAM = Q(39, 250)          # 0.156
TAU1_PARAM = Q(23, 40)         # 0.575
TAU2_PARAM = Q(17, 5)          # 3.4
TAU3_PARAM = Q(19, 5)          # 3.8
VDIP_PARAM = Q(-1, 2)          # -0.5
P_PARAM = Q(76392, 10**11)     # 7.6392e-7
J_MAX = 110                    # Use certified negative odd coefficients up to k = 221

# Claimed strict upper bound: 17796664913 / 10^10 = 1.7796664913
CLAIMED_UB = Q(17796664913, 10**10)

# Outward rounding scale for intermediate transcendental intervals (45 decimal digits)
ROUND_DENOM = 10**45


def floor_q(x, denom=ROUND_DENOM):
    return Q((x.numerator * denom) // x.denominator, denom)


def ceil_q(x, denom=ROUND_DENOM):
    return Q(-((-x.numerator * denom) // x.denominator), denom)


class Iv:
    """Outward-rounded exact rational interval [lo, hi]."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if lo > hi:
            raise ValueError(f"Invalid interval: lo > hi")
        self.lo = lo
        self.hi = hi

    def round(self, denom=ROUND_DENOM):
        return Iv(floor_q(self.lo, denom), ceil_q(self.hi, denom))

    def __add__(self, other):
        if isinstance(other, Iv):
            return Iv(self.lo + other.lo, self.hi + other.hi)
        return Iv(self.lo + other, self.hi + other)

    def __radd__(self, other):
        return Iv(other + self.lo, other + self.hi)

    def __sub__(self, other):
        if isinstance(other, Iv):
            return Iv(self.lo - other.hi, self.hi - other.lo)
        return Iv(self.lo - other, self.hi - other)

    def __rsub__(self, other):
        return Iv(other - self.hi, other - self.lo)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other):
        if isinstance(other, Iv):
            p1 = self.lo * other.lo
            p2 = self.lo * other.hi
            p3 = self.hi * other.lo
            p4 = self.hi * other.hi
            return Iv(min(p1, p2, p3, p4), max(p1, p2, p3, p4))
        if other >= 0:
            return Iv(self.lo * other, self.hi * other)
        return Iv(self.hi * other, self.lo * other)

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if isinstance(other, Iv):
            if other.lo <= 0 <= other.hi:
                raise ZeroDivisionError("Interval division across zero")
            inv = Iv(Q(1) / other.hi, Q(1) / other.lo)
            return self * inv
        if other == 0:
            raise ZeroDivisionError("Division by zero")
        if other > 0:
            return Iv(self.lo / other, self.hi / other)
        return Iv(self.hi / other, self.lo / other)

    def sq(self):
        if self.lo >= 0:
            return Iv(self.lo * self.lo, self.hi * self.hi)
        if self.hi <= 0:
            return Iv(self.hi * self.hi, self.lo * self.lo)
        return Iv(Q(0), max(self.lo * self.lo, self.hi * self.hi))


def sqrt_iv(x_iv, denom=ROUND_DENOM):
    """Outward-rounded interval enclosure for sqrt([lo, hi]) using exact isqrt."""
    if x_iv.lo < 0:
        raise ValueError("sqrt of negative interval")
    d2 = denom * denom
    lo_scaled = (x_iv.lo.numerator * d2) // x_iv.lo.denominator
    hi_scaled = -((-x_iv.hi.numerator * d2) // x_iv.hi.denominator)
    r_lo = isqrt(lo_scaled)
    r_hi = isqrt(hi_scaled)
    if r_hi * r_hi < hi_scaled:
        r_hi += 1
    return Iv(Q(r_lo, denom), Q(r_hi, denom))


def atan_iv(x, terms=36):
    """Rigorous alternating Taylor enclosure for arctan(x), 0 < x < 1."""
    if x <= 0 or x >= 1:
        raise ValueError("atan_iv requires 0 < x < 1")
    s = Q(0)
    xp = x
    x2 = x * x
    for j in range(terms):
        term = xp / (2 * j + 1)
        s = s + term if j % 2 == 0 else s - term
        xp *= x2
    rem = xp / (2 * terms + 1)
    if terms % 2 == 0:
        return Iv(s, s + rem).round()
    return Iv(s - rem, s).round()


def pi_iv():
    """Machin's formula pi = 16*atan(1/5) - 4*atan(1/239)."""
    return (16 * atan_iv(Q(1, 5), 36) - 4 * atan_iv(Q(1, 239), 14)).round()


def exp_neg_iv(u):
    """Outward-rounded enclosure for exp(-u), u >= 0, via range reduction u/m <= 1/2."""
    if u < 0:
        raise ValueError("exp_neg_iv requires u >= 0")
    if u == 0:
        return Iv(Q(1))
    m = 1
    while u > Q(m, 2):
        m *= 2
    z = u / m
    # Alternating Taylor series of exp(-z) with even K = 40 (omitted term +z^K/K! > 0)
    K = 40
    s = Q(0)
    term = Q(1)
    for n in range(K):
        s = s + term if n % 2 == 0 else s - term
        term = term * z / (n + 1)
    res = Iv(s, s + term).round()
    # Repeated squaring m times (res.lo >= 0)
    steps = m.bit_length() - 1
    for _ in range(steps):
        res = res.sq().round()
    return res


def int_exp_neg_half_sq_iv(t):
    """Outward-rounded enclosure for int_0^t exp(-x^2/2) dx, t >= 0."""
    if t < 0:
        raise ValueError("t must be >= 0")
    if t == 0:
        return Iv(Q(0))
    # int_0^t exp(-x^2/2) dx = sum_{n>=0} (-1)^n t^{2n+1} / (2^n * n! * (2n+1))
    # Terms strictly decrease in magnitude for n >= ceil(t^2 / 2).
    t2_half = t * t / 2
    # Choose even K > max(t^2, 10) + 84 so remainder < 10^-48
    K = 100
    if t2_half * 2 + 20 > K:
        K = int(t2_half * 2) + 80
        if K % 2 == 1:
            K += 1
    s = Q(0)
    # Maintain p_n = t^{2n+1} / (2^n * n!)
    p = t
    for n in range(K):
        term = p / (2 * n + 1)
        s = s + term if n % 2 == 0 else s - term
        p = p * t2_half / (n + 1)
    rem = p / (2 * K + 1)
    # K is even and > t^2/2, so omitted tail is positive and <= rem
    return Iv(s, s + rem).round()


def hermite_all_q(max_n, x):
    """Exact rational probabilist Hermite polynomials He_0(x)..He_{max_n}(x)."""
    h = [Q(1), x]
    for n in range(1, max_n):
        h.append(x * h[n] - n * h[n - 1])
    return h


def dyadic(s):
    mantissa, exponent = s.lower().split("p")
    left, _, right = mantissa.lstrip("+-").split("x")[1].partition(".")
    sign = -1 if mantissa.startswith("-") else 1
    return sign * int(left + right, 16) * (Q(2) ** (int(exponent) - 4 * len(right)))


def load_certificates(base_dir):
    """Load and SHA-256 verify all 4 [Du2026-10a] files and [NW2026-10a] head_2403.json."""
    du_dir = base_dir / "du_cert"
    du_files = {}
    for fname, expected_sha in EXPECTED_DU_SHA256.items():
        raw = (du_dir / fname).read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        if got != expected_sha:
            raise ValueError(f"SHA-256 mismatch on {fname}: {got}")
        du_files[fname] = json.loads(raw.decode("utf-8"))

    nw_path = base_dir / "nw_cert" / "head_2403.json"
    nw_raw = nw_path.read_bytes()
    nw_got = hashlib.sha256(nw_raw).hexdigest()
    if nw_got != EXPECTED_NW_HEAD_SHA256:
        raise ValueError(f"SHA-256 mismatch on head_2403.json: {nw_got}")
    nw_head = json.loads(nw_raw.decode("utf-8"))
    return du_files, nw_head


def extract_head_bounds(du_files, nw_head_data, tau_tail=TAU_TAIL, e_head=E_HEAD_NW):
    """Verify Du/NW certificate consistency and extract exact rational W(D), D_1, and negative D_{2j+1}."""
    phys = du_files["c10a_v2_physical.json"]
    if phys["Q"] != {"1": "-1"}:
        raise ValueError("Invalid Q in physical certificate")
    if not all(1 <= int(k) <= 181 and int(k) % 2 == 1 for k in phys["P"]):
        raise ValueError("Invalid P degrees")
    if sum(abs(Q(x)) for x in phys["P"].values()) != 1:
        raise ValueError("P norm != 1")

    e1 = [(dyadic(a), dyadic(b)) for a, b in du_files["c10a_v2_eng1_p181.json"]["coefficients_hex"]]
    e2 = [(dyadic(a), dyadic(b)) for a, b in du_files["c10a_v2_eng2_p181.json"]["coefficients_hex"]]
    if len(e1) != 1604 or len(e2) != 1604:
        raise ValueError("Expected Du degree 1603")

    head = [(dyadic(a), dyadic(b)) for a, b in nw_head_data["coefficients_hex"]]
    if len(head) != N_HEAD + 1:
        raise ValueError("Expected NW degree 2403")

    # Cross-check overlap with BOTH Du engines for k <= 1603
    for k in range(1604):
        for a, b in (e1[k], e2[k]):
            if max(a, head[k][0]) > min(b, head[k][1]):
                raise ValueError(f"NW head does not overlap Du at k={k}")
    if not all(lo == 0 and hi == 0 for lo, hi in head[::2]):
        raise ValueError("Even coefficients must vanish")

    # Verify Du's 2048-panel fourth-derivative mean-square bound C4
    panels = du_files["c10a_v2_tail.json"]["intervals"]
    if [p["interval"] for p in panels] != list(range(2048)):
        raise ValueError("Tail panel indices invalid")
    sq_sum = Q(0)
    for p in panels:
        b = p["fourth_derivative_upper"]
        val = (int(b["m"]) + int(b["r"])) * (Q(10) ** int(b["e"]))
        sq_sum += val * val
    if sq_sum > 2048 * C4_DU * C4_DU:
        raise ValueError("Tail C4 mean-square bound failed")

    # Parseval + Cauchy-Schwarz tail bound: sum_{k>=2405 odd} k^-8 < 1/(14 * 2404^7)
    if not (C4_DU * C4_DU < 14 * ((N_HEAD + 1) ** 7) * tau_tail * tau_tail):
        raise ValueError("Parseval tail cutoff check failed")

    tail_sum = sum(max(abs(lo), abs(hi)) for lo, hi in head[3::2])
    head_lo = head[1][0] - tail_sum - e_head
    w_d_lo = head_lo - tau_tail
    d1_iv = Iv(head[1][0] - e_head, head[1][1] + e_head)

    # Certified negative odd coefficients A_j <= -D_{2j+1} for k = 2j+1
    neg_map = {}
    for k in range(3, N_HEAD + 1, 2):
        upper_dk = head[k][1] + e_head
        if upper_dk < 0:
            neg_map[(k - 1) // 2] = -upper_dk
    return w_d_lo, d1_iv, neg_map


def verify_piecewise_renewal(w_d_lo, d1_iv, neg_map, c0, tau1, tau2, tau3, v_dip, p_param, j_max, claimed_ub):
    """
    Certify K_G^R < claimed_ub via the piecewise-affine + tail-dip renewal:
      R = (1 - p) D + p (L + C * R)
    using 100% outward-rounded exact Fraction interval arithmetic.
    """
    # Parameter admissibility: |a(x)| <= 1 everywhere, 0 < tau1 < tau2 < tau3, 0 < p < 1
    if not (Q(0) <= c0 < Q(1)):
        return False, "c0 must be in [0, 1)"
    if not (Q(0) < tau1 <= tau2 < tau3):
        return False, "breakpoints must satisfy 0 < tau1 <= tau2 < tau3"
    if not (Q(-1) <= v_dip <= Q(1)):
        return False, "v_dip must be in [-1, 1]"
    if not (Q(0) < p_param < Q(1)):
        return False, "p_param must be in (0, 1)"

    c1 = (Q(1) - c0) / tau1  # > 0, so a(x) = c0 + c1*x increases from c0 to 1 on [0, tau1]
    d_dip = Q(1) - abs(v_dip)  # in [0, 1]

    pi = pi_iv()
    s2p = sqrt_iv(2 * pi)  # sqrt(2*pi)
    phi0 = (Iv(Q(1)) / s2p).round()
    ph1 = (exp_neg_iv(tau1 * tau1 / 2) / s2p).round()
    ph2 = (exp_neg_iv(tau2 * tau2 / 2) / s2p).round()
    ph3 = (exp_neg_iv(tau3 * tau3 / 2) / s2p).round()

    # I0(t) = int_0^t phi(x) dx = (1/sqrt(2*pi)) * int_0^t exp(-x^2/2) dx = erf(t/sqrt(2))/2
    I0_1 = (int_exp_neg_half_sq_iv(tau1) / s2p).round()
    I0_2 = (int_exp_neg_half_sq_iv(tau2) / s2p).round()
    I0_3 = (int_exp_neg_half_sq_iv(tau3) / s2p).round()

    I1 = (phi0 - ph1).round()
    I2 = (-tau1 * ph1 + I0_1).round()

    # Total mass of [tau2, tau3] U [-tau3, -tau2] is 2*(I0_3 - I0_2)
    dip_mass = (2 * (I0_3 - I0_2)).round()
    if dip_mass.lo < 0:
        return False, "dip_mass interval not nonnegative"

    # L(1) = (pi/2) * E[a(X)^2]
    # E[a^2] = 2*(c0^2*I0_1 + 2*c0*c1*I1 + c1^2*I2) + (1 - 2*I0_1) + (v_dip^2 - 1)*dip_mass
    l2_a = (
        2 * (c0 * c0 * I0_1 + 2 * c0 * c1 * I1 + c1 * c1 * I2)
        + (Iv(Q(1)) - 2 * I0_1)
        + (v_dip * v_dip - Q(1)) * dip_mass
    ).round()
    L_tot = ((pi / 2) * l2_a).round()

    # d_0 = E[d(X)] = 2*c1*(tau1*I0_1 - I1) + d_dip * dip_mass
    d0 = (2 * c1 * (tau1 * I0_1 - I1) + d_dip * dip_mass).round()
    C0 = d0.sq().round()

    # C(1) = E[d(X)^2] = 2*c1^2*(tau1^2*I0_1 - 2*tau1*I1 + I2) + d_dip^2 * dip_mass
    C1 = (2 * c1 * c1 * (tau1 * tau1 * I0_1 - 2 * tau1 * I1 + I2) + (d_dip * d_dip) * dip_mass).round()
    if C0.lo < 0 or C1.lo < C0.hi or C1.hi >= 1:
        return False, "C(0)/C(1) sanity check failed"

    # Exact Hermite values at 0, tau1, tau2, tau3 up to 2*j_max + 3
    max_n = 2 * j_max + 3
    he0 = hermite_all_q(max_n, Q(0))
    he1 = hermite_all_q(max_n, tau1)
    he2 = hermite_all_q(max_n, tau2)
    he3 = hermite_all_q(max_n, tau3)

    # P_n = int_0^{tau1} He_n(x) phi(x) dx = He_{n-1}(0)*phi0 - He_{n-1}(tau1)*ph1 (n >= 1)
    P = [I0_1]
    for n in range(1, max_n + 1):
        P.append((he0[n - 1] * phi0 - he1[n - 1] * ph1).round())

    # L_1 = (pi/2) * alpha_1^2, where alpha_1 = 2 * int_0^inf a(x) He_1(x) phi(x) dx
    # For k = 2j+1:
    #   int_0^inf a(x) He_k(x) phi(x) dx =
    #     c0*P_k + c1*(P_{k+1} + k*P_{k-1}) + He_{k-1}(tau1)*ph1
    #     + (v_dip - 1)*(He_{k-1}(tau2)*ph2 - He_{k-1}(tau3)*ph3)
    int_a1 = (
        c0 * P[1] + c1 * (P[2] + P[0]) + he1[0] * ph1
        + (v_dip - Q(1)) * (he2[0] * ph2 - he3[0] * ph3)
    ).round()
    # L_1 = (pi/2) * (2 * int_a1)^2 / 1! = 2 * pi * int_a1^2
    L1 = (2 * pi * int_a1.sq()).round()

    # Linear coefficient x = R_1 satisfies (1 - p*C_0)*x = (1 - p)*D_1 + p*L_1
    x_iv = (((1 - p_param) * d1_iv + p_param * L1) / (Iv(Q(1)) - p_param * C0)).round()
    if x_iv.lo <= 0:
        return False, "x = R_1 must be positive"

    # Cancellation sum M = sum_{j in neg_map, 1 <= j <= j_max} min((1-p)*A_j, p*(L_{2j+1} + x*C_{2j}))
    overlap_lo = Q(0)
    fact_k = 1
    for j in range(1, j_max + 1):
        k = 2 * j + 1
        m = 2 * j
        fact_m = fact_k * m
        fact_k = fact_m * k
        if j not in neg_map:
            continue

        int_ak = (
            c0 * P[k] + c1 * (P[k + 1] + k * P[k - 1]) + he1[k - 1] * ph1
            + (v_dip - Q(1)) * (he2[k - 1] * ph2 - he3[k - 1] * ph3)
        ).round()
        # L_{2j+1} = (pi/2) * (2*int_ak)^2 / k! = 2*pi * int_ak^2 / k!
        Lk_lo = (2 * pi.lo * int_ak.sq().lo) / fact_k

        int_dm = (
            c1 * (tau1 * P[m] - (P[m + 1] + m * P[m - 1]))
            + d_dip * (he2[m - 1] * ph2 - he3[m - 1] * ph3)
        ).round()
        # C_{2j} = (2*int_dm)^2 / m! = 4 * int_dm^2 / m!
        Cm_lo = (4 * int_dm.sq().lo) / fact_m

        h_lo = Lk_lo + x_iv.lo * Cm_lo
        cap = (1 - p_param) * neg_map[j]
        contrib = p_param * h_lo
        overlap_lo += cap if cap < contrib else contrib

    # Renewal inequality:
    # (1 - p*C(1)) W(R) >= (1 - p)*W(D) + p*(2*L_1 - L(1) - 2*x*(C(1) - C_0)) + 2*overlap
    # Outward lower bound on RHS:
    rhs_lo = (
        (1 - p_param) * w_d_lo
        + p_param * (2 * L1.lo - L_tot.hi - 2 * x_iv.hi * (C1.hi - C0.lo))
        + 2 * overlap_lo
    )
    if rhs_lo <= 0:
        return False, "nonpositive RHS in renewal inequality"
    # Since 0 < 1 - p*C(1) <= 1 - p*C1.lo and rhs_lo > 0:
    w_r_lo = rhs_lo / (1 - p_param * C1.lo)
    kg_hi = pi.hi / (2 * w_r_lo)
    if kg_hi >= claimed_ub:
        return False, "certified upper bound does not beat claimed_ub"
    return True, {
        "w_r_lo": w_r_lo,
        "kg_hi": kg_hi,
        "overlap_lo": overlap_lo,
        "L1": L1,
        "L_tot": L_tot,
        "C0": C0,
        "C1": C1,
    }


def frac_str_up(fr, digits=14):
    """Exact decimal string rounded UP at the last digit (zero floats)."""
    scale = 10**digits
    val = (fr.numerator * scale + fr.denominator - 1) // fr.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def frac_str_down(fr, digits=14):
    """Exact decimal string rounded DOWN at the last digit (zero floats)."""
    scale = 10**digits
    val = (fr.numerator * scale) // fr.denominator
    return f"{val // scale}.{val % scale:0{digits}d}"


def run_negative_controls(du_files, nw_head, w_d_lo, d1_iv, neg_map):
    rejected = 0
    total = 8

    # NC1: Tighter claim below certified bound must fail
    ok, _ = verify_piecewise_renewal(
        w_d_lo, d1_iv, neg_map, C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM,
        VDIP_PARAM, P_PARAM, J_MAX, Q(17796664911, 10**10)
    )
    if not ok:
        rejected += 1

    # NC2: Understated Parseval tail TAU = 324530 / 10^12 must fail
    try:
        extract_head_bounds(du_files, nw_head, tau_tail=Q(324530, 10**12))
    except ValueError:
        rejected += 1

    # NC3: Invalid v_dip = -11/10 (|a(x)| > 1) must fail
    ok, _ = verify_piecewise_renewal(
        w_d_lo, d1_iv, neg_map, C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM,
        Q(-11, 10), P_PARAM, J_MAX, CLAIMED_UB
    )
    if not ok:
        rejected += 1

    # NC4: Invalid breakpoint order tau2 < tau1 must fail
    ok, _ = verify_piecewise_renewal(
        w_d_lo, d1_iv, neg_map, C0_PARAM, TAU1_PARAM, Q(1, 2), TAU3_PARAM,
        VDIP_PARAM, P_PARAM, J_MAX, CLAIMED_UB
    )
    if not ok:
        rejected += 1

    # NC5: Zero negative coefficients cannot beat CLAIMED_UB
    ok, _ = verify_piecewise_renewal(
        w_d_lo, d1_iv, {}, C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM,
        VDIP_PARAM, P_PARAM, J_MAX, CLAIMED_UB
    )
    if not ok:
        rejected += 1

    # NC6: Degraded W(D) - 10^-7 must fail
    ok, _ = verify_piecewise_renewal(
        w_d_lo - Q(1, 10**7), d1_iv, neg_map, C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM,
        VDIP_PARAM, P_PARAM, J_MAX, CLAIMED_UB
    )
    if not ok:
        rejected += 1

    # NC7: Invalid mixing weight p = 1 must fail
    ok, _ = verify_piecewise_renewal(
        w_d_lo, d1_iv, neg_map, C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM,
        VDIP_PARAM, Q(1), J_MAX, CLAIMED_UB
    )
    if not ok:
        rejected += 1

    # NC8: Corrupted NW head coefficient c_11 must fail Du overlap check
    bad_head = {"coefficients_hex": list(nw_head["coefficients_hex"])}
    bad_head["coefficients_hex"][11] = ["0x0p+0", "0x0p+0"]
    try:
        extract_head_bounds(du_files, bad_head)
    except ValueError:
        rejected += 1

    if rejected != total:
        raise RuntimeError(f"Expected {total}/{total} negative controls rejected, got {rejected}")
    return rejected, total


def main():
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    du_files, nw_head = load_certificates(here)
    w_d_lo, d1_iv, neg_map = extract_head_bounds(du_files, nw_head)

    ok, info = verify_piecewise_renewal(
        w_d_lo, d1_iv, neg_map,
        C0_PARAM, TAU1_PARAM, TAU2_PARAM, TAU3_PARAM, VDIP_PARAM,
        P_PARAM, J_MAX, CLAIMED_UB,
    )
    if not ok:
        raise RuntimeError(f"Verification failed: {info}")

    # Verify strict improvement over live [NW2026-10a] bound (1.77966652)
    nw_published = Q(177966652, 10**8)
    if not (info["kg_hi"] < CLAIMED_UB < nw_published):
        raise RuntimeError("Strict improvement over [NW2026-10a] failed")

    nc_rej, nc_tot = run_negative_controls(du_files, nw_head, w_d_lo, d1_iv, neg_map)
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000

    gain_pub = nw_published - CLAIMED_UB
    print("=== C_10a EXACT ZERO-FLOAT PIECEWISE-AFFINE + TAIL-DIP RENEWAL CERTIFICATE ===")
    print(f"  W(D)          >= {frac_str_down(w_d_lo, 15)}  (N=2403, TAU=324531/10^12)")
    print(f"  Profile        = a(x)=39/250+(844/575)x on (0,23/40), -1/2 on [17/5,19/5), 1 else")
    print(f"  p              = {P_PARAM}  (J_max = {J_MAX}, {sum(1 for j in neg_map if j <= J_MAX)} neg odd terms)")
    print(f"  L_1            in [{frac_str_down(info['L1'].lo, 12)}, {frac_str_up(info['L1'].hi, 12)}]")
    print(f"  L(1)           in [{frac_str_down(info['L_tot'].lo, 12)}, {frac_str_up(info['L_tot'].hi, 12)}]")
    print(f"  C_0            in [{frac_str_down(info['C0'].lo, 12)}, {frac_str_up(info['C0'].hi, 12)}]")
    print(f"  C(1)           in [{frac_str_down(info['C1'].lo, 12)}, {frac_str_up(info['C1'].hi, 12)}]")
    print(f"  W(R)          >= {frac_str_down(info['w_r_lo'], 15)}")
    print(f"  K_G^R         <  {frac_str_up(info['kg_hi'], 13)}")
    print(f"  Claimed UB     = {CLAIMED_UB} = {frac_str_up(CLAIMED_UB, 10)} (STRICTLY CERTIFIED)")
    print(f"  Gain vs NW26   = {gain_pub} = {frac_str_down(gain_pub, 11)} (vs 1.77966652)")
    print(f"NEGATIVE CONTROLS: {nc_rej}/{nc_tot} planted-error controls rejected [PASS]")
    print(f"RUNTIME: {elapsed_ms} ms")
    print("ALL C_10a ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()
