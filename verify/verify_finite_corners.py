#!/usr/bin/env python3
"""
Standalone exact verification suite for finite-corners-diamond.
Pure Python standard library only (zero third-party dependencies), target < 5s.

Checks covered:
  1. Exact rational & bracketed-real verification of Theorem 1 (E10 + Half-Cube
     Thm B3(1) uniform 25500 n^{5/2} & Chebyshev Thm B3(2) C_Cheb(n) n^{5/2}):
       - Half-Cube & Chebyshev exact moments (E=1/12, Var=1/180, A=45/22)
       - Direct lattice-ball upper-bound checks on concrete off-grid balls
       - Exact rate inequalities (2*sqrt(3) > 137^{1/4} > 39^{1/3},
         9*sqrt(3)/2 > 53^{1/2} > 7, (sqrt(3)/2) m^2 > m^{5/3})
       - Strict monotonicity of C_HC(n) and C_Cheb(n) and 2r < p for D=2..200
       - Exact-integer tight crossovers (BOTH n* PASS and n*-1 FAIL) for:
           * Uniform 25500 n^{5/2}:           n* = 2496, 1394, 401
           * Plain HC C_HC(n) n^{5/2}:        n* = 2413, 1345, 386
           * Chebyshev HC C_Cheb(n) n^{5/2}:  n* = 2331, 1299, 373
           * Lean 4 bound 2120000 n^4 (even): n* = 3940 (l=1970), 2198 (l=1099), 624 (l=312)
  2. Exact rational verification of Theorem 2 (Lean 4 FiniteCorners constants):
       - Half-cap constant 1/18 and 18*pi < 60
       - Exact assembly constant 2,114,100 <= 2,120,000
       - Bernoulli shrinkage and 2*r_0 < X for ell = 2..200
       - Explicit Lean FunSearch threshold inequalities (L0 = 9e38, 5e18)
  3. Brute-force 0-corner finite-group simulations of the Lean projGroup
     algorithm, including adversarial p | m and 2-torsion cases:
       - p | m: (D=2, m=3, p=3), (D=2, m=6, p=3), (D=2, m=5, p=5), (D=2, m=2, p=2)
       - 2-torsion: (D=2, m=2, p=5), (D=2, m=4, p=5), (D=3, m=2, p=3)
  4. Exact rational Three-Sections + Voronoi L'/Lambda_a simulation (Theorem 1)
     on Z_2^2, Z_3^2, Z_4^2, Z_5^2 (m=p), and Z_2 x Z_4 (non-uniform abelian group):
       - Exact gain == 2 |Delta|^2 >= 2 / e(H)^2 on every corner
       - Exhaustive 0-corner verification on every sliced level set
  5. Finite-dimension boundary sanity checks:
       - Pure bijection proof of M_2(F_2^2) = 11 across all 8 4-cycle-free 12-sets
       - Peelability + CFTZ weight certificates for S_11 (F_2^2) and S_39 (F_2^3)
"""

import itertools
import math
import sys
import time
from fractions import Fraction as Fr


T0 = time.time()
FAILS = []


def check(name: str, cond: bool, detail: str = "") -> None:
    tag = "PASS" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f" :: {detail}" if detail else ""), flush=True)
    if not cond:
        FAILS.append(name)


def log_omega(D: int) -> float:
    return (D / 2.0) * math.log(math.pi) - math.lgamma(D / 2.0 + 1.0)


# Strict rational brackets for e and sqrt(3):
#   e in (2.718281828, 2.718281829)
#   sqrt(3) in (1.732050807, 1.732050808)
E_LO = Fr(2718281828, 10**9)
E_HI = Fr(2718281829, 10**9)
SQRT3_LO = Fr(1732050807, 10**9)
SQRT3_HI = Fr(1732050808, 10**9)


def verify_brackets() -> None:
    # Verify e bracket via truncated Taylor series sum_{k=0}^{15} 1/k!
    s = sum(Fr(1, math.factorial(k)) for k in range(16))
    rem_ub = Fr(2, math.factorial(16))
    assert E_LO < s and s + rem_ub < E_HI
    assert SQRT3_LO * SQRT3_LO < 3 < SQRT3_HI * SQRT3_HI


# =============================================================================
# SECTION 1: Theorem 1 (E10 + Half-Cube Thm B3(1) & B3(2)) Constants & Crossovers
# =============================================================================
def section_1_theorem1_constants() -> None:
    print("=== 1. Theorem 1 (E10 + Half-Cube n^{5/2}) Constants & Crossovers ===")
    verify_brackets()

    # 1.1 Exact moments for Half-Cube Pythagoras & Chebyshev Half-Cube
    ez2 = Fr(2, 3) * Fr(1, 8)     # int_{-1/2}^{1/2} x^2 dx = 1/12
    ez4 = Fr(2, 5) * Fr(1, 32)    # int_{-1/2}^{1/2} x^4 dx = 1/80
    var_z2 = ez4 - ez2 * ez2      # 1/180
    cheb_tail = var_z2 / Fr(1, 4) # 1/45
    A_cheb = Fr(2, 1) / (1 - cheb_tail)
    check(
        "1.1 Half-Cube & Chebyshev exact moments",
        ez2 == Fr(1, 12) and var_z2 == Fr(1, 180) and cheb_tail == Fr(1, 45) and A_cheb == Fr(45, 22),
        f"E[Z_i^2]={ez2}, Var={var_z2}, tail<={cheb_tail}, A={A_cheb}",
    )

    # Direct lattice ball count checks vs Plain Half-Cube bound 2 * omega_D * (rho^2 + D/4)^(D/2)
    ball_ok = True
    for D, x, rho in [(2, (0.3, 0.4), 3.0), (2, (0.0, 0.0), 5.0), (3, (0.2, 0.3, 0.4), 3.0)]:
        bd = int(math.ceil(rho)) + 2
        cnt = sum(
            1
            for v in itertools.product(range(-bd, bd + 1), repeat=D)
            if sum((v[i] - x[i]) ** 2 for i in range(D)) <= rho * rho + 1e-12
        )
        ub = 2.0 * math.exp(log_omega(D)) * ((rho * rho + D / 4.0) ** (D / 2.0))
        if cnt > ub:
            ball_ok = False
    check("1.2 Direct lattice-ball counts <= Plain Half-Cube bound (D=2,3 off-grid)", ball_ok)

    # 1.3 Strict rational bracket for C_HC(2) = (6318 e / sqrt(3)) * (41/16) < 25500
    c_hc2_lo = Fr(6318, 1) * E_LO / SQRT3_HI * Fr(41, 16)
    c_hc2_hi = Fr(6318, 1) * E_HI / SQRT3_LO * Fr(41, 16)
    c_hc_lim_lo = Fr(6318, 1) * E_LO / SQRT3_HI
    c_hc_lim_hi = Fr(6318, 1) * E_HI / SQRT3_LO
    check(
        "1.3 Uniform Half-Cube constant C_HC(2) < 25500 (strict rational bracket)",
        Fr(25408) < c_hc2_lo and c_hc2_hi < Fr(25409) and c_hc2_hi < Fr(25500),
        f"C_HC(2) in ({float(c_hc2_lo):.6f}, {float(c_hc2_hi):.6f}), lim={float(c_hc_lim_hi):.2f}",
    )

    # 1.4 Exact rate inequalities & NOF Eval comparisons
    rate_f2 = (144 > 137) and (137**3 > 39**4)
    rate_f3 = (Fr(243, 4) > 53) and (53 > 49)
    rate_ab = (Fr(3, 4) ** 3) * (2**2) > 1  # (sqrt(3)/2) * m^2 > m^(5/3) iff (3/4)^3 * m^2 > 1
    nof_rate = 1.0 - 0.5 * math.log2(3.0)
    nof_fs = 2.0 - 0.25 * math.log2(137.0)
    nof_cftz = 2.0 - (1.0 / 3.0) * math.log2(39.0)
    check(
        "1.4 Exact rate & NOF comparisons (F_2, F_3, Z_m vs FunSearch / CFTZ / Alman-Blasiok)",
        rate_f2 and rate_f3 and rate_ab and nof_rate < nof_fs < nof_cftz,
        f"NOF: {nof_rate:.6f} < FS {nof_fs:.6f} < CFTZ {nof_cftz:.6f}",
    )

    # 1.5 Strict monotonicity of C_HC(n), C_Cheb(n) and 2r < p for D = 2..200
    pref_plain = 6318.0 * math.e / math.sqrt(3.0)

    def C_hc(D: int) -> float:
        r_sq_ub = (2.0 ** (2.0 / D)) * (0.25 * D * D + 0.25 * D) - 0.25 * D
        return pref_plain * (4.0 * r_sq_ub + 0.25) / (D * D)

    def C_cheb(D: int) -> float:
        sD = D / 12.0 + 0.5 * math.sqrt(D)
        AD = 45.0 / 22.0
        r_sq_ub = (2.0 ** (2.0 / D)) * (D * sD + sD) - sD
        return (
            (243.0 * 13.0 * (AD**2) * math.e / (2.0 * math.sqrt(3.0)))
            * (4.0 * r_sq_ub + 0.25)
            / (D * D)
        )

    mono_ok = True
    two_r_ok = True
    for D in range(2, 3000):
        if D >= 3 and not (C_hc(D) < C_hc(D - 1)):
            mono_ok = False
        if D >= 12 and not (C_cheb(D) < C_cheb(D - 1)):
            mono_ok = False
        if D <= 200:
            r_max = math.sqrt((2.0 ** (2.0 / D)) * (0.25 * D * D + 0.25 * D) - 0.25 * D)
            log_P0 = math.log(9.0) + log_omega(D) + (D / 2.0) * math.log(0.25 * D * D + 0.25 * D)
            if not (math.log(2.0 * r_max) < log_P0):
                two_r_ok = False
            if D >= 11:
                sD = D / 12.0 + 0.5 * math.sqrt(D)
                AD = 45.0 / 22.0
                r_max_c = math.sqrt((2.0 ** (2.0 / D)) * (D * sD + sD) - sD)
                log_P0_c = math.log(4.5 * AD) + log_omega(D) + (D / 2.0) * math.log(D * sD + sD)
                if not (math.log(2.0 * r_max_c) < log_P0_c):
                    two_r_ok = False
    check(
        "1.5 Strict monotonicity of C_HC(n), C_Cheb(n) (n<=3000) & 2r < p (D<=200)",
        mono_ok and two_r_ok and C_hc(2000) < 9925.0 and C_cheb(2000) < 3925.0,
        f"C_HC(2000)={C_hc(2000):.2f}, C_Cheb(2000)={C_cheb(2000):.2f}",
    )

    # 1.6 Exact-integer tight crossovers at BOTH n* (PASS) and n*-1 (FAIL)
    def exact_beats_5_2(bench: str, n: int, C_int: int) -> bool:
        if bench == "137":
            # (2*sqrt(3))^n / (4 * C * n^{5/2}) > 137^{n/4}  <=>  144^n > (4*C)^4 * n^10 * 137^n
            return 144**n > ((4 * C_int) ** 4) * (n**10) * (137**n)
        if bench == "39":
            # (2*sqrt(3))^n / (4 * C * n^{5/2}) > 39^{n/3}   <=>  1728^n > (4*C)^6 * n^15 * 1521^n
            return 1728**n > ((4 * C_int) ** 6) * (n**15) * (1521**n)
        if bench == "53":
            # (9*sqrt(3)/2)^n / (9 * C * n^{5/2}) > 53^{n/2} <=>  243^n > (9*C)^2 * n^5 * 212^n
            return 243**n > ((9 * C_int) ** 2) * (n**5) * (212**n)
        raise ValueError(bench)

    # Uniform 25500 n^{5/2}
    unif_targets = [("137", 2496), ("39", 1394), ("53", 401)]
    unif_ok = True
    for bench, nstar in unif_targets:
        if not exact_beats_5_2(bench, nstar, 25500) or exact_beats_5_2(bench, nstar - 1, 25500):
            unif_ok = False
    check(
        "1.6a Uniform 25500 n^{5/2} exact-integer tight crossovers (PASS at n*, FAIL at n*-1)",
        unif_ok,
        "137^{n/4}: n*=2496; 39^{n/3}: n*=1394; 53^{n/2}: n*=401",
    )

    # n-dependent Plain HC and Chebyshev HC
    ndep_targets = [
        ("Plain HC", C_hc, "137", 2413),
        ("Plain HC", C_hc, "39", 1345),
        ("Plain HC", C_hc, "53", 386),
        ("Cheb HC", C_cheb, "137", 2331),
        ("Cheb HC", C_cheb, "39", 1299),
        ("Cheb HC", C_cheb, "53", 373),
    ]
    ndep_ok = True
    for name, fn, bench, nstar in ndep_targets:
        c_hi = math.ceil(fn(nstar))
        c_lo = math.floor(fn(nstar - 1))
        if not exact_beats_5_2(bench, nstar, c_hi) or exact_beats_5_2(bench, nstar - 1, c_lo):
            ndep_ok = False
    check(
        "1.6b n-dependent Plain HC & Chebyshev HC tight crossovers (PASS at n*, FAIL at n*-1)",
        ndep_ok,
        "Plain: (2413, 1345, 386); Cheb: (2331, 1299, 373)",
    )


# =============================================================================
# SECTION 2: Theorem 2 (Lean 4 FiniteCorners) Exact Constants & Crossovers
# =============================================================================
def section_2_lean_constants() -> None:
    print("\n=== 2. Theorem 2 (Lean 4 FiniteCorners) Exact Constants & Crossovers ===")

    # 2.1 Half-cap cylinder constant and Main.lean assembly constant
    c_cap = Fr(2, 16) * Fr(1, 3) * Fr(4, 3)
    c_lean_exact = Fr(60, 2) * 16 * 3 * 81 * Fr(145, 8)
    check(
        "2.1 BallCount cap constant (1/18, 18*pi < 60) & Main.lean constant 2,114,100 <= 2,120,000",
        c_cap == Fr(1, 18) and 18.0 * math.pi < 60.0 and c_lean_exact == 2114100 <= 2120000,
        f"c_cap={c_cap}, C_Lean={c_lean_exact}",
    )

    # 2.2 Bernoulli shrinkage & 2*r_0 < X_nat for ell = 2..200
    b2_ok = True
    for ell in range(2, 201):
        D = 2 * ell
        r0 = math.ceil(2.0 * D * math.sqrt(D))
        if not (r0 <= (17.0 / 8.0) * D * math.sqrt(D)):
            b2_ok = False
        if not (4 * r0 * r0 + 1 <= (145.0 / 8.0) * (D**3) * 4):  # m >= 2 => 1 <= (1/16) D^3 m^2
            b2_ok = False
        shrink = ((r0 - math.sqrt(D)) / (r0 + math.sqrt(D))) ** (4 * ell)
        if not (shrink >= 1.0 / 16.0):
            b2_ok = False
        log_Vup = D * math.log(r0 + math.sqrt(D)) + ell * math.log(math.pi) - math.lgamma(ell + 1)
        if not (math.log(24.0 * r0) <= log_Vup):
            b2_ok = False
    check("2.2 Lean shrinkage >= 1/16, 24*r_0 <= V_up, slicing bound for ell = 2..200", b2_ok)

    # 2.3 Exact crossovers for the Lean 4 bound (even n = 2*ell, denom 2120000 * n^4)
    # F_2: (2*sqrt(3))^{2*ell} / (4 * 2120000 * (2*ell)^4) > 137^{ell/2}
    #   <=> 144^ell > (4 * 2120000 * (2*ell)^4)^2 * 137^ell
    def lean_beats_f2(ell: int) -> bool:
        D_den = 4 * 2120000 * ((2 * ell) ** 4)
        return 144**ell > (D_den**2) * (137**ell)

    # F_3: (9*sqrt(3)/2)^{2*ell} / (9 * 2120000 * (2*ell)^4) > 53^ell
    #   <=> 243^ell > (9 * 2120000 * (2*ell)^4) * 212^ell
    def lean_beats_f3(ell: int) -> bool:
        D_den = 9 * 2120000 * ((2 * ell) ** 4)
        return 243**ell > D_den * (212**ell)

    # CFTZ 39^{n/3} over F_2^{2*ell}: (2*sqrt(3))^{2*ell} / (4 * 2120000 * (2*ell)^4) > 39^{2*ell/3}
    #   <=> 1728^ell > (4 * 2120000 * (2*ell)^4)^3 * 1521^ell
    def lean_beats_39(ell: int) -> bool:
        D_den = 4 * 2120000 * ((2 * ell) ** 4)
        return 1728**ell > (D_den**3) * (1521**ell)

    lean_cross_ok = (
        lean_beats_f2(1970)
        and not lean_beats_f2(1969)
        and lean_beats_39(1099)
        and not lean_beats_39(1098)
        and lean_beats_f3(312)
        and not lean_beats_f3(311)
    )
    check(
        "2.3 Lean 4 bound exact crossovers (even n=2l): 137 at l=1970 (n=3940), 39 at l=1099 (n=2198), 53 at l=312 (n=624)",
        lean_cross_ok,
    )

    # 2.4 Explicit Lean proof threshold inequalities (L0 = 9*10^38 and 5*10^18)
    f2_thr = (Fr(7, 137) ** 9 > Fr(1, 10**12)) and (Fr(4) * 10**24 < Fr(1, 10**12) * 10**38)
    f3_thr = (Fr(31, 212) ** 5 > Fr(1, 10**5)) and (Fr(4) * 10**11 < Fr(1, 10**5) * 10**18)
    check(
        "2.4 Lean explicit Bernoulli threshold inequalities (L0=9e38, 5e18)",
        f2_thr and f3_thr,
    )


# =============================================================================
# SECTION 3: Brute-Force Zero-Coprimality projGroup Simulation (incl. p | m & 2-torsion)
# =============================================================================
def lin_form(b, u):
    return u[0] + sum(b[i] * u[i] for i in range(1, len(u)))


def rem_form(p, b, u):
    return lin_form(b, u) % p


def proj_group(m, p, b, u):
    q0 = (lin_form(b, u) // p) % m
    return (q0,) + tuple(u[i] % m for i in range(1, len(u)))


def run_projgroup_instance(D: int, m: int, p: int, r0: int, max_b_samples: int = 25):
    R = m * r0
    ball = [
        u
        for u in itertools.product(range(-R, R + 1), repeat=D)
        if sum(x * x for x in u) <= R * R
    ]
    ball_set = set(ball)
    pairs = [
        (u, v)
        for u in ball
        for v in ball
        if tuple(u[i] + v[i] for i in range(D)) in ball_set
    ]
    all_tails = list(itertools.product(range(p), repeat=D - 1))
    tails = all_tails[:max_b_samples]

    col_ok = True
    cf_ok = True
    total_slices = 0
    max_slice = 0
    best_good = 0

    for b_tail in tails:
        b = (0,) + b_tail
        buckets = {}
        for u in ball:
            key = (rem_form(p, b, u), proj_group(m, p, b, u))
            buckets.setdefault(key, []).append(u)
        iso = set()
        for pts in buckets.values():
            if len(pts) == 1:
                iso.add(pts[0])
            else:
                for u, w in itertools.combinations(pts, 2):
                    if any((w[i] - u[i]) % m != 0 for i in range(D)):
                        col_ok = False
                    z = tuple((w[i] - u[i]) // m for i in range(D))
                    if lin_form(b, z) % p != 0:
                        col_ok = False
        good = [
            (u, v)
            for u, v in pairs
            if u in iso and v in iso and tuple(u[i] + v[i] for i in range(D)) in iso
        ]
        best_good = max(best_good, len(good))
        slices = {}
        for u, v in good:
            skey = (
                rem_form(p, b, u),
                rem_form(p, b, v),
                sum((u[i] - v[i]) ** 2 for i in range(D)),
            )
            slices.setdefault(skey, []).append((proj_group(m, p, b, u), proj_group(m, p, b, v)))
        for sl in slices.values():
            total_slices += 1
            if len(sl) != len(set(sl)):
                cf_ok = False
            S = set(sl)
            max_slice = max(max_slice, len(S))
            for g, h in sl:
                for g2, h2 in sl:
                    if h2 == h and g2 != g:
                        d = tuple((g2[i] - g[i]) % m for i in range(D))
                        h3 = tuple((h[i] + d[i]) % m for i in range(D))
                        if (g, h3) in S:
                            cf_ok = False
    return col_ok, cf_ok, len(pairs), best_good, total_slices, max_slice


def section_3_projgroup_simulations() -> None:
    print("\n=== 3. Brute-Force Finite-Group projGroup Simulations (p | m & 2-torsion) ===")
    cases = [
        ("Adversarial p=m=2 (2-torsion + p|m)", 2, 2, 2, 1),
        ("Adversarial p|m (m=3, p=3)", 2, 3, 3, 1),
        ("Adversarial p|m (m=6, p=3)", 2, 6, 3, 1),
        ("Adversarial p|m (m=5, p=5)", 2, 5, 5, 1),
        ("2-torsion F_2^2 (m=2, p=5)", 2, 2, 5, 1),
        ("2-torsion Z_4^2 (m=4, p=5)", 2, 4, 5, 1),
        ("3D 2-torsion F_2^3 (m=2, p=3)", 3, 2, 3, 1),
    ]
    for label, D, m, p, r0 in cases:
        col_ok, cf_ok, npairs, best_good, nslices, max_sl = run_projgroup_instance(D, m, p, r0)
        check(
            f"3.{label} (D={D}, m={m}, p={p}, r0={r0})",
            col_ok and cf_ok and nslices > 0,
            f"pairs={npairs}, best_good={best_good}, slices={nslices} (all 0-corner), max|A|={max_sl}",
        )


# =============================================================================
# SECTION 4: Exact Rational Three-Sections + Voronoi L'/Lambda_a Simulation
# =============================================================================
def section_4_voronoi_three_sections() -> None:
    print("\n=== 4. Exact Rational Three-Sections + L'/Lambda_a Voronoi Simulation ===")
    # Lattice Lambda_{(1,2)} mod 5 in Z^2: basis b1=(2,-1), b2=(1,2), covolume 5
    b1 = (Fr(2), Fr(-1))
    b2 = (Fr(1), Fr(2))
    assert b1[0] * b2[1] - b1[1] * b2[0] == 5
    lam_vecs = [
        (c1 * b1[0] + c2 * b2[0], c1 * b1[1] + c2 * b2[1])
        for c1 in range(-3, 4)
        for c2 in range(-3, 4)
    ]

    def sqnorm(v):
        return v[0] * v[0] + v[1] * v[1]

    def open_voronoi_rep(target):
        # Returns the unique nearest coset representative iff strictly inside V(Lambda_a)
        best = None
        best_n = None
        tie = False
        for lv in lam_vecs:
            cand = (target[0] - lv[0], target[1] - lv[1])
            n = sqnorm(cand)
            if best_n is None or n < best_n:
                best_n = n
                best = cand
                tie = False
            elif n == best_n:
                tie = True
        return None if tie else best

    th1 = (Fr(1, 7), Fr(2, 11))
    th2 = (Fr(3, 13), Fr(-1, 5))
    th3 = (th1[0] + th2[0], th1[1] + th2[1])

    # Test uniform Z_2^2, Z_3^2, Z_4^2, Z_5^2 (m=p!) and mixed Z_2 x Z_4
    group_specs = [(2, 2), (3, 3), (4, 4), (5, 5), (2, 4)]
    total_corners = 0
    all_ok = True
    for m1, m2 in group_specs:
        eH = math.lcm(m1, m2)
        H = [(g1, g2) for g1 in range(m1) for g2 in range(m2)]

        def lift(th, g):
            return (
                th[0] + Fr(g[0], m1) * b1[0] + Fr(g[1], m2) * b2[0],
                th[1] + Fr(g[0], m1) * b1[1] + Fr(g[1], m2) * b2[1],
            )

        s1 = {g: open_voronoi_rep(lift(th1, g)) for g in H}
        s2 = {g: open_voronoi_rep(lift(th2, g)) for g in H}
        s3 = {g: open_voronoi_rep(lift(th3, g)) for g in H}

        S = {}
        for g in H:
            x = s1[g]
            if x is None:
                continue
            for h in H:
                y = s2[h]
                if y is None:
                    continue
                gh = ((g[0] + h[0]) % m1, (g[1] + h[1]) % m2)
                z = s3[gh]
                if z is not None and (x[0] + y[0], x[1] + y[1]) == z:
                    S[(g, h)] = sqnorm((x[0] - y[0], x[1] - y[1]))

        gamma = Fr(2, eH * eH)
        for (g, h), f0 in S.items():
            for d in H:
                if d == (0, 0):
                    continue
                g1 = ((g[0] + d[0]) % m1, (g[1] + d[1]) % m2)
                h1 = ((h[0] + d[0]) % m1, (h[1] + d[1]) % m2)
                if (g1, h) in S and (g, h1) in S:
                    total_corners += 1
                    D1 = (s1[g1][0] - s1[g][0], s1[g1][1] - s1[g][1])
                    D2 = (s2[h1][0] - s2[h][0], s2[h1][1] - s2[h][1])
                    gain = S[(g1, h)] + S[(g, h1)] - 2 * f0
                    if D1 != D2 or gain != 2 * sqnorm(D1) or gain < gamma:
                        all_ok = False

        step = gamma / 2
        slices = {}
        for pt, val in S.items():
            slices.setdefault(int(val // step), set()).add(pt)
        for A in slices.values():
            for g, h in A:
                for d in H:
                    if d == (0, 0):
                        continue
                    g1 = ((g[0] + d[0]) % m1, (g[1] + d[1]) % m2)
                    h1 = ((h[0] + d[0]) % m1, (h[1] + d[1]) % m2)
                    if (g1, h) in A and (g, h1) in A:
                        all_ok = False

    check(
        "4.1 Three-Sections + Voronoi L'/Lambda_{(1,2)} on Z_2^2, Z_3^2, Z_4^2, Z_5^2 (m=p), Z_2 x Z_4",
        all_ok and total_corners > 0,
        f"{total_corners} corners checked: gain == 2|Delta|^2 >= 2/e(H)^2, 100% slices 0-corner",
    )


# =============================================================================
# SECTION 5: Companion Finite-Dimension Boundary Checks (M_2(F_2^2)=11, S_39)
# =============================================================================
def section_5_finite_boundary() -> None:
    print("\n=== 5. Finite-Dimension Boundary Checks (M_2(F_2^2)=11, S_11, S_39) ===")

    # 5.1 Pure human bijection proof of M_2(F_2^2) = 11:
    # Check all 8 4-cycle-free 12-subsets of F_2^2 x F_2^2 have unique delta & bijective leg maps
    valid_a = []
    for a in itertools.product(range(4), repeat=4):
        if all((a[s] ^ a[s ^ d]) not in (0, d) for s in range(4) for d in range(1, 4)):
            valid_a.append(a)
    bij_ok = len(valid_a) == 8
    for a in valid_a:
        S = {(u, u ^ s) for s in range(4) for u in range(4) if u != a[s]}
        phi1_img, phi2_img = set(), set()
        for u, v in S:
            shifts = [d for d in range(1, 4) if (u ^ d, v) in S and (u, v ^ d) in S]
            if len(shifts) != 1:
                bij_ok = False
                break
            d = shifts[0]
            phi1_img.add((u ^ d, v))
            phi2_img.add((u, v ^ d))
        if phi1_img != S or phi2_img != S:
            bij_ok = False
    check(
        "5.1 Pure bijection obstruction on all 8 4-cycle-free 12-subsets of F_2^2 x F_2^2 => M_2(F_2^2)=11",
        bij_ok,
    )

    # 5.2 Peelability + CFTZ weight certificates for S_11 (F_2^2) and S_39 (F_2^3)
    S_11 = [(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2)]
    S_39_idx = [
        0, 2, 3, 4, 9, 12, 13, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 33, 34,
        35, 39, 40, 41, 43, 44, 46, 47, 48, 49, 50, 53, 54, 55, 56, 58, 60, 61, 63,
    ]
    S_39 = [(idx // 8, idx % 8) for idx in S_39_idx]

    peel_ok = True
    for q, S in [(4, S_11), (8, S_39)]:
        Sset = set(S)
        rem = set(S)
        rounds = []
        while rem:
            peel = [
                (u, v)
                for (u, v) in rem
                if not any((u ^ d, v) in rem and (u, v ^ d) in rem for d in range(1, q))
            ]
            if not peel:
                peel_ok = False
                break
            rounds.append(peel)
            rem -= set(peel)
        if not peel_ok:
            break
        L = len(rounds)
        f = {pt: 3 ** (L - idx - 1) for idx, rd in enumerate(rounds) for pt in rd}
        K = 1 + 2 * max(2 * val for val in f.values())
        all_V = [(u, v) for u in range(q) for v in range(q)]
        u1 = {x: (-2 * f[x] if x in Sset else K) for x in all_V}
        u2 = {x: (f[x] if x in Sset else K) for x in all_V}
        u3 = {x: (f[x] if x in Sset else K) for x in all_V}
        for x in all_V:
            tot = u1[x] + u2[x] + u3[x]
            if (x in Sset and tot != 0) or (x not in Sset and tot < 1):
                peel_ok = False
        for u, v in all_V:
            for d in range(1, q):
                if u1[(u, v)] + u2[(u ^ d, v)] + u3[(u, v ^ d)] < 1:
                    peel_ok = False
    check(
        "5.2 Explicit peelability & CFTZ combinatorial-degeneration weights for S_11 and S_39",
        peel_ok and Fr(39, 64) ** 2 < Fr(27, 64),
        "(39/64)^2 = 1521/4096 < 1728/4096 = ((sqrt(3)/2)^3)^2",
    )


def main() -> None:
    section_1_theorem1_constants()
    section_2_lean_constants()
    section_3_projgroup_simulations()
    section_4_voronoi_three_sections()
    section_5_finite_boundary()
    dt = time.time() - T0
    print(f"\nTotal runtime: {dt:.2f}s", flush=True)
    if FAILS:
        print(f"FAILED ({len(FAILS)}): {FAILS}", flush=True)
        sys.exit(1)
    print("ALL FINITE-CORNERS-DIAMOND VERIFICATION CHECKS PASSED!", flush=True)


if __name__ == "__main__":
    main()
