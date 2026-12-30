#!/usr/bin/env python3
"""Finite checks for Erdős problem 568.

These tests cover multipartite array counts, rational exponent recurrences,
selected dependent random choice parameters, independent sets in sample
graphs, and the spectrum of an Alon-type graph on 32³ vertices. Floating
point values are for display. See the README for scope and references.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import os
import subprocess
import sys

VIOLATION_EXIT = 10


class ViolationError(Exception):
    pass


def _fail(msg):
    raise ViolationError(msg)


def _popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# 1. K_{q,...,q} count-ratio & bad-array verification
# ---------------------------------------------------------------------------

def _gen_multisets_bitmask(adj, n, mask, q):
    verts = [i for i in range(n) if (mask >> i) & 1]
    m = len(verts)
    out = []
    if q == 2:
        for a in range(m):
            va = verts[a]
            ma = adj[va] & mask
            for b in range(a, m):
                vb = verts[b]
                mult = 1 if a == b else 2
                out.append(((va, vb), mult, ma & adj[vb]))
    elif q == 3:
        for a in range(m):
            va = verts[a]
            ma = adj[va] & mask
            for b in range(a, m):
                vb = verts[b]
                mab = ma & adj[vb]
                for c in range(b, m):
                    vc = verts[c]
                    if a == b == c:
                        mult = 1
                    elif a == b or b == c:
                        mult = 3
                    else:
                        mult = 6
                    out.append(((va, vb, vc), mult, mab & adj[vc]))
    else:
        _fail(f"unsupported q={q} in exact bitmask enumeration")
    return out


def _hom_kqq_exact(adj, n, mask, q):
    w = _popcount(mask)
    if w == 0:
        return 0
    ms = _gen_multisets_bitmask(adj, n, mask, q)
    tot = 0
    for _verts, mult, cn in ms:
        tot += mult * (_popcount(cn) ** q)
    two_e = 0
    for u in range(n):
        if (mask >> u) & 1:
            two_e += _popcount(adj[u] & mask)
    # Exact integer two-step Jensen: hom(K_{q,q}, G[W]) >= |W|^{2q} * (2E / |W|^2)^{q^2}
    # Multiply both sides by |W|^{2 q^2 - 2 q}:
    lhs = tot * (w ** (2 * q * q - 2 * q))
    rhs = two_e ** (q * q)
    if lhs < rhs:
        _fail(f"Jensen inequality violated on mask size {w}, q={q}: {lhs} < {rhs}")
    return tot


def _audit_small_graph_ck(name, adj, n, q, expect_c4_zero=False):
    full = (1 << n) - 1
    ms1 = _gen_multisets_bitmask(adj, n, full, q)
    c2_w = sum(mult * (_popcount(cn) ** q) for _v, mult, cn in ms1)
    c2_hom = _hom_kqq_exact(adj, n, full, q)
    if c2_w != c2_hom:
        _fail(f"{name}: C2 identity mismatch {c2_w} != {c2_hom}")

    c3_hom = 0
    c3_w = 0
    c4_hom = 0
    for _v1, m1, w1 in ms1:
        if w1 == 0:
            continue
        c3_hom += m1 * _hom_kqq_exact(adj, n, w1, q)
        ms2 = _gen_multisets_bitmask(adj, n, w1, q)
        for _v2, m2, w2 in ms2:
            m12 = m1 * m2
            c3_w += m12 * (_popcount(w2) ** q)
            if w2 != 0:
                c4_hom += m12 * _hom_kqq_exact(adj, n, w2, q)

    if c3_hom != c3_w:
        _fail(f"{name}: C3 identity mismatch {c3_hom} != {c3_w}")
    if expect_c4_zero and c4_hom != 0:
        _fail(f"{name}: expected C4 == 0 on 3-partite control, got {c4_hom}")
    if (not expect_c4_zero) and c4_hom <= 0:
        _fail(f"{name}: expected C4 > 0, got {c4_hom}")
    return {"c2": c2_hom, "c3": c3_hom, "c4": c4_hom}


def _audit_bad_array_exhaustive(name, adj, n, q, r, h):
    full = (1 << n) - 1
    # All subsets Q of size <= r
    q_masks = [0]
    if r >= 1:
        for a in range(n):
            q_masks.append(1 << a)
    if r >= 2:
        for a in range(n):
            for b in range(a + 1, n):
                q_masks.append((1 << a) | (1 << b))
    nq_masks = []
    for qm in q_masks:
        nb = full
        for v in range(n):
            if (qm >> v) & 1:
                nb &= adj[v]
        nq_masks.append(nb)

    ms_all = _gen_multisets_bitmask(adj, n, full, q)
    c3 = 0
    c4 = 0
    bad4 = 0
    bad_any = 0
    good4 = 0
    for v1, m1, w1 in ms_all:
        if not w1:
            continue
        ms2 = _gen_multisets_bitmask(adj, n, w1, q)
        for v2, m2, w2 in ms2:
            if not w2:
                continue
            ms3 = _gen_multisets_bitmask(adj, n, w2, q)
            for v3, m3, a4 in ms3:
                m123 = m1 * m2 * m3
                c3 += m123
                if not a4:
                    continue
                ms4 = _gen_multisets_bitmask(adj, n, a4, q)
                nb1 = full
                nb2 = full
                nb3 = full
                for x in v1:
                    nb1 &= adj[x]
                for x in v2:
                    nb2 &= adj[x]
                for x in v3:
                    nb3 &= adj[x]
                for v4, m4, _ in ms4:
                    m1234 = m123 * m4
                    c4 += m1234
                    nb4 = full
                    for x in v4:
                        nb4 &= adj[x]
                    parts = (nb2 & nb3 & nb4, nb1 & nb3 & nb4, nb1 & nb2 & nb4, nb1 & nb2 & nb3)
                    is_bad = [False, False, False, False]
                    for side in range(4):
                        union_other = 0
                        for j in range(4):
                            if j != side:
                                union_other |= parts[j]
                        a_side = parts[side]
                        for qm, nq in zip(q_masks, nq_masks):
                            if (qm & ~union_other) == 0 and _popcount(nq & a_side) < h:
                                is_bad[side] = True
                                break
                    if is_bad[3]:
                        bad4 += m1234
                    if any(is_bad):
                        bad_any += m1234
                    else:
                        good4 += m1234

    bound4 = c3 * len(q_masks) * ((h - 1) ** q)
    bound_any = 4 * bound4
    if bad4 > bound4:
        _fail(f"{name}: bad4 {bad4} > bound {bound4}")
    if bad_any > bound_any:
        _fail(f"{name}: bad_any {bad_any} > bound {bound_any}")
    return {"c3": c3, "c4": c4, "bad4": bad4, "bound4": bound4, "bad_any": bad_any, "bound_any": bound_any, "good4": good4}


def count_ratio_delta(k_parts, q_size, r_deg, lam, e_kappa):
    """Exact rational saving delta_max from K_{q,...,q} count-ratio recurrence."""
    if q_size <= r_deg:
        return Fraction(0)
    a = 0
    for _ in range(1, k_parts):
        a = (1 + lam * q_size) * a + q_size
    exp_alpha = q_size * a
    # Need N^{q - r} * m^{-lam * exp_alpha * delta} >> 1 with N = m^{e_kappa - delta}
    # => (q - r)*(e_kappa - delta) - lam * exp_alpha * delta > 0
    # => delta < (q - r) * e_kappa / ((q - r) + lam * exp_alpha)
    gap = q_size - r_deg
    return Fraction(gap) * e_kappa / (gap + lam * exp_alpha)


def verify_k4444_count_ratio(claimed_delta_general=Fraction(3, 994)):
    # Small exact graph tests
    k7 = [((1 << 7) - 1) ^ (1 << i) for i in range(7)]
    t4_12 = [0] * 12
    for i in range(12):
        for j in range(12):
            if i // 3 != j // 3:
                t4_12[i] |= (1 << j)
    t3_9 = [0] * 9
    for i in range(9):
        for j in range(9):
            if i // 3 != j // 3:
                t3_9[i] |= (1 << j)
    # Deterministic pseudorandom G(9, ~0.8) via LCG
    g9 = [0] * 9
    state = 20260568
    for i in range(9):
        for j in range(i + 1, 9):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            if (state % 10) < 8:
                g9[i] |= (1 << j)
                g9[j] |= (1 << i)

    r_k7 = _audit_small_graph_ck("K_7", k7, 7, 3, expect_c4_zero=False)
    r_t4 = _audit_small_graph_ck("T_4(12)", t4_12, 12, 3, expect_c4_zero=False)
    r_t3 = _audit_small_graph_ck("T_3(9)", t3_9, 9, 3, expect_c4_zero=True)
    r_g9 = _audit_small_graph_ck("G(9,0.8)", g9, 9, 3, expect_c4_zero=False)

    b_k7 = _audit_bad_array_exhaustive("K_7", k7, 7, q=2, r=1, h=3)
    b_t3 = _audit_bad_array_exhaustive("T_3(9)", t3_9, 9, q=2, r=1, h=2)
    if b_t3["c4"] != 0 or b_t3["bad_any"] != 0:
        _fail("T_3(9) negative control failed bad-array check")

    # Exact rational exponent checks
    d_gen_q4 = count_ratio_delta(4, 4, 3, 1, Fraction(3, 2))
    d_gen_q5 = count_ratio_delta(4, 5, 3, 1, Fraction(3, 2))
    d_3col = count_ratio_delta(3, 4, 3, 1, Fraction(3, 2))
    d_2deg = count_ratio_delta(3, 3, 2, 1, Fraction(3, 2))
    d_k32 = count_ratio_delta(3, 3, 2, 2, Fraction(9, 8))

    if d_gen_q4 != Fraction(3, 994):
        _fail(f"general k=4,q=4 delta mismatch: {d_gen_q4} != 3/994")
    if claimed_delta_general > d_gen_q4:
        _fail(f"claimed delta {claimed_delta_general} exceeds exact K4444 ceiling {d_gen_q4}")
    if d_gen_q5 >= d_gen_q4:
        _fail(f"q=4 optimality failed: q=5 gave {d_gen_q5} >= {d_gen_q4}")
    if d_3col != Fraction(3, 194):
        _fail(f"3-colorable delta mismatch: {d_3col} != 3/194")
    if d_2deg != Fraction(3, 92):
        _fail(f"2-degenerate delta mismatch: {d_2deg} != 3/92")
    if d_k32 != Fraction(9, 1160):
        _fail(f"kappa=3/2 delta mismatch: {d_k32} != 9/1160")

    return {
        "k7_c4": r_k7["c4"],
        "t4_12_c4": r_t4["c4"],
        "t3_9_c4": r_t3["c4"],
        "g9_c4": r_g9["c4"],
        "bad_k7_any": b_k7["bad_any"],
        "bad_k7_bound": b_k7["bound_any"],
        "delta_k4444_general": str(d_gen_q4),
        "delta_k4444_general_float": round(float(d_gen_q4), 8),
        "delta_k4444_q5": str(d_gen_q5),
        "delta_k4444_3col": str(d_3col),
        "delta_k4444_3col_float": round(float(d_3col), 8),
        "delta_k4444_2deg3col": str(d_2deg),
        "delta_k4444_kappa32": str(d_k32),
    }


# ---------------------------------------------------------------------------
# 2. Exact Fourier-Motzkin LP audit of Fox-Sudakov nested DRC
# ---------------------------------------------------------------------------

def solve_drc_fm_k4(t1, t2, t3, q1, q2, q3, r=3, lam=1, z1=Fraction(1, 4),
                    drop_step1_loss=False, first_fit_q=False):
    d1 = t1
    d2 = (1 + lam * t2) * d1 + t2
    d3 = (1 + lam * t3) * d2 + t3
    ineqs = [
        (Fraction(-1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(0), Fraction(-1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(1)),
        (Fraction(q2), Fraction(q3), Fraction(q1 * d3 - q2 * d2 - q3 * d1), Fraction(q1 - r)),
        (Fraction(q2), Fraction(q3), Fraction(-q3 * d1 - (d3 if first_fit_q else 0)), Fraction(q2 - r)),
        (Fraction(0), Fraction(q3), Fraction(-(d2 + d3) if first_fit_q else 0), Fraction(q3 - r)),
        (Fraction(q2), Fraction(q3), Fraction(q1 * d3 + (0 if drop_step1_loss else d1)), Fraction(t1 - r)),
        (Fraction(-t3), Fraction(0), Fraction((q1 if drop_step1_loss else q1 + 1) * (d3 - d2) + t3 * d2), Fraction(0)),
        (Fraction(q2), Fraction(-t2), Fraction(q1 * (d3 - d1) - q2 * d1 + (0 if drop_step1_loss else d2 - d1) + t2 * d1), Fraction(0)),
    ]
    pos3, neg3, zero3 = [], [], []
    for a, b, c, rhs in ineqs:
        if b > 0:
            pos3.append((a / b, c / b, rhs / b))
        elif b < 0:
            neg3.append((a / (-b), c / (-b), rhs / (-b)))
        else:
            zero3.append((a, c, rhs))
    ineqs2 = list(zero3)
    for ap, cp, rp in pos3:
        for an, cn, rn in neg3:
            ineqs2.append((ap + an, cp + cn, rp + rn))
    pos2, neg2, zero2 = [], [], []
    for a, c, rhs in ineqs2:
        if a > 0:
            pos2.append((c / a, rhs / a))
        elif a < 0:
            neg2.append((c / (-a), rhs / (-a)))
        else:
            zero2.append((c, rhs))
    ineqs1 = list(zero2)
    for cp, rp in pos2:
        for cn, rn in neg2:
            ineqs1.append((cp + cn, rp + rn))
    c_hi = z1 / d3
    c_lo = Fraction(0)
    for c, rhs in ineqs1:
        if c > 0:
            val = rhs / c
            if val < c_hi:
                c_hi = val
        elif c < 0:
            val = rhs / c
            if val > c_lo:
                c_lo = val
        elif rhs <= 0:
            return Fraction(0)
    return c_hi if c_hi > c_lo else Fraction(0)


def verify_drc_lp_ceiling():
    c_base = solve_drc_fm_k4(5, 4, 1, 5, 5, 4, drop_step1_loss=False, first_fit_q=False)
    c_drop = solve_drc_fm_k4(5, 4, 1, 5, 5, 4, drop_step1_loss=True, first_fit_q=False)
    c_ff = solve_drc_fm_k4(5, 3, 1, 5, 5, 4, drop_step1_loss=True, first_fit_q=True)

    # Confirm no nearby integer tuple beats c_ff on tight neighborhood around optimum
    best_ff = Fraction(0)
    for t1 in range(4, 7):
        for t2 in range(2, 6):
            for t3 in range(1, 3):
                for q1 in range(4, 7):
                    for q2 in range(4, 7):
                        for q3 in range(4, 6):
                            val = solve_drc_fm_k4(t1, t2, t3, q1, q2, q3,
                                                  drop_step1_loss=True, first_fit_q=True)
                            if val > best_ff:
                                best_ff = val

    if c_base != Fraction(2, 2679):
        _fail(f"DRC baseline mismatch: {c_base} != 2/2679")
    if c_drop != Fraction(1, 1175):
        _fail(f"DRC drop-Step-1 mismatch: {c_drop} != 1/1175")
    if c_ff != Fraction(1, 1150) or best_ff != Fraction(1, 1150):
        _fail(f"DRC drop-Step-1 + First-Fit mismatch: {c_ff}, best={best_ff}")

    d_base = Fraction(3, 2) * c_base / (1 + c_base)
    d_drop = Fraction(3, 2) * c_drop / (1 + c_drop)
    d_ff = Fraction(3, 2) * c_ff / (1 + c_ff)
    ratio_vs_base = Fraction(3, 994) / d_base
    ratio_vs_ff = Fraction(3, 994) / d_ff
    if ratio_vs_ff <= Fraction(23, 10):
        _fail(f"expected K4444 to beat DRC+FF by >2.3x, got {float(ratio_vs_ff):.4f}")

    return {
        "drc_baseline_c": str(c_base),
        "drc_baseline_delta": str(d_base),
        "drc_drop_step1_c": str(c_drop),
        "drc_drop_step1_delta": str(d_drop),
        "drc_firstfit_c": str(c_ff),
        "drc_firstfit_delta": str(d_ff),
        "k4444_over_baseline_ratio": str(ratio_vs_base),
        "k4444_over_baseline_float": round(float(ratio_vs_base), 4),
        "k4444_over_firstfit_ratio": str(ratio_vs_ff),
        "k4444_over_firstfit_float": round(float(ratio_vs_ff), 4),
    }


# ---------------------------------------------------------------------------
# 3. Exact algebraic Omega(D) independent sets in sample Brown and norm graphs
# ---------------------------------------------------------------------------

def _find_nonsquare(q):
    sq = {(x * x) % q for x in range(1, q)}
    for a in range(1, q):
        if a not in sq:
            return a
    _fail(f"no non-square mod {q}")


def _check_k33_free_bitmask(adj, n, name):
    for u in range(n):
        cand = [v for v in range(u + 1, n) if _popcount(adj[u] & adj[v]) >= 3]
        for i, v in enumerate(cand):
            uv = adj[u] & adj[v]
            for x in cand[i + 1:]:
                if _popcount(uv & adj[x]) >= 3:
                    _fail(f"{name}: found K_{{3,3}} on ({u},{v},{x})")


def check_brown_plane(q, force_bad_radius=False):
    ns = _find_nonsquare(q)
    a = (q - ns) % q  # -a = ns is non-square
    if force_bad_radius:
        # Planted violation: choose -a to be a nonzero square (1) so -(c2 dx - c1 dy)^2 = a has solutions
        a = (q - 1) % q
    sphere = [
        (dx, dy, dz)
        for dx in range(q) for dy in range(q) for dz in range(q)
        if (dx * dx + dy * dy + dz * dz) % q == a
    ]
    c1 = c2 = None
    for x in range(q):
        for y in range(q):
            if (1 + x * x + y * y) % q == 0:
                c1, c2 = x, y
                break
        if c1 is not None:
            break
    if c1 is None:
        _fail(f"Brown_{q}: failed to solve 1 + c1^2 + c2^2 = 0 mod {q}")
    bad = 0
    for dx in range(q):
        for dy in range(q):
            dz = (c1 * dx + c2 * dy) % q
            if (dx * dx + dy * dy + dz * dz) % q == a:
                bad += 1
    if bad != 0:
        _fail(f"Brown_{q} (a={a}): affine 2-plane is NOT independent ({bad} internal edges)")
    if (not force_bad_radius) and len(sphere) != q * q - q:
        _fail(f"Brown_{q}: unexpected degree {len(sphere)} != {q * q - q}")
    return len(sphere), q * q


def check_ng3_indep(q):
    ns = _find_nonsquare(q)
    sq = sorted({(x * x) % q for x in range(1, q)})
    u0 = u1 = None
    for x0 in range(q):
        for x1 in range(q):
            if (x0 * x0 - ns * x1 * x1) % q == ns:
                u0, u1 = x0, x1
                break
        if u0 is not None:
            break
    if u0 is None:
        _fail(f"NG({q},3): failed to find u with N(u)=ns")
    pts = [((t * u0) % q, (t * u1) % q, a) for t in range(q) for a in sq]
    for i, (x0, x1, a) in enumerate(pts):
        for y0, y1, b in pts[i + 1:]:
            nv = ((x0 + y0) ** 2 - ns * (x1 + y1) ** 2) % q
            if nv == (a * b) % q:
                _fail(f"NG({q},3): edge found inside algebraic independent set")
    expected_sz = q * (q - 1) // 2
    if len(pts) != expected_sz:
        _fail(f"NG({q},3): size mismatch {len(pts)} != {expected_sz}")
    return expected_sz


def verify_algebraic_indep_sets():
    brown_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    ng_primes = [3, 5, 7, 11, 13, 17, 19]
    for q in brown_primes:
        check_brown_plane(q)
    for q in ng_primes:
        check_ng3_indep(q)

    # Direct exact K_{3,3}-freeness verification on Brown_3 (27), Brown_5 (125), NG(3,3) (18), NG(5,3) (100)
    for q in [3, 5]:
        ns = _find_nonsquare(q)
        a = (q - ns) % q
        n = q ** 3
        sp = [(dx, dy, dz) for dx in range(q) for dy in range(q) for dz in range(q)
              if (dx * dx + dy * dy + dz * dz) % q == a]
        adj = [0] * n
        for x in range(q):
            for y in range(q):
                for z in range(q):
                    u = (x * q + y) * q + z
                    for dx, dy, dz in sp:
                        v = (((x + dx) % q) * q + ((y + dy) % q)) * q + ((z + dz) % q)
                        if u != v:
                            adj[u] |= (1 << v)
        _check_k33_free_bitmask(adj, n, f"Brown_{q}")

        n_ng = q * q * (q - 1)
        adj_ng = [0] * n_ng
        def idx(x0, x1, aa):
            return (x0 * q + x1) * (q - 1) + (aa - 1)
        for x0 in range(q):
            for x1 in range(q):
                for aa in range(1, q):
                    u = idx(x0, x1, aa)
                    inv_a = pow(aa, q - 2, q)
                    for y0 in range(q):
                        for y1 in range(q):
                            nv = ((x0 + y0) ** 2 - ns * (x1 + y1) ** 2) % q
                            if nv == 0:
                                continue
                            bb = (nv * inv_a) % q
                            v = idx(y0, y1, bb)
                            if u != v:
                                adj_ng[u] |= (1 << v)
        _check_k33_free_bitmask(adj_ng, n_ng, f"NG({q},3)")

    return {
        "brown_primes_verified": len(brown_primes),
        "brown_max_q": brown_primes[-1],
        "ng3_primes_verified": len(ng_primes),
        "ng3_max_q": ng_primes[-1],
        "k33_free_exact_checked": 4,
    }


# ---------------------------------------------------------------------------
# 4. Spectral example following Alon (1994) K_3-free expander on F_{32}^3 + ER_q
# ---------------------------------------------------------------------------

def _gf32_mul(a, b):
    res = 0
    for _ in range(5):
        if b & 1:
            res ^= a
        b >>= 1
        hi = (a >> 4) & 1
        a = (a << 1) & 31
        if hi:
            a ^= 5  # x^5 + x^2 + 1
    return res


def _gf32_pow(x, e):
    r = 1
    for _ in range(e):
        r = _gf32_mul(r, x)
    return r


def check_alon94_k5(plant_triangle=False):
    # Deterministic non-affine balanced 16+16 partition of F_32 (exact lam2 = 100)
    w0 = [1, 3, 6, 9, 11, 12, 16, 20, 21, 22, 23, 25, 26, 27, 28, 30]
    w1 = [x for x in range(32) if x not in w0]
    if len(w0) != 16 or len(w1) != 16:
        _fail("Alon94 partition size mismatch")

    gens = []
    for x in w0:
        x3, x5 = _gf32_pow(x, 3), _gf32_pow(x, 5)
        for y in w1:
            y3, y5 = _gf32_pow(y, 3), _gf32_pow(y, 5)
            gens.append(((x ^ y) << 10) | ((x3 ^ y3) << 5) | (x5 ^ y5))

    if plant_triangle:
        # Planted violation: force gens[0] ^ gens[1] into S so (0, g0, g0^g1) is a triangle
        gens.append(gens[0] ^ gens[1])

    s_set = set(gens)
    if (not plant_triangle) and len(s_set) != 256:
        _fail(f"Alon94 generator collision: |S|={len(s_set)} != 256")
    if 0 in s_set:
        _fail("Alon94 contains 0 generator (self-loop)")

    # Exact triangle-freeness: S cap (S xor S) == empty
    gen_list = sorted(s_set)
    for i, a in enumerate(gen_list):
        for b in gen_list[i + 1:]:
            if (a ^ b) in s_set:
                _fail(f"Alon94 contains triangle on generators ({a}, {b}, {a ^ b})")

    # Exact integer Fast Walsh-Hadamard Transform over N = 32768
    n = 1 << 15
    f = [0] * n
    for g in gen_list:
        f[g] = 1
    h = 1
    while h < n:
        step = h << 1
        for i in range(0, n, step):
            for j in range(i, i + h):
                u = f[j]
                v = f[j + h]
                f[j] = u + v
                f[j + h] = u - v
        h = step

    d = f[0]
    lam2 = max(abs(x) for x in f[1:])
    eml_half_num = d - 2 * lam2  # 2 * EML(N/2) = d - 2*lam2
    if d != 256:
        _fail(f"Alon94 degree mismatch: {d} != 256")
    if eml_half_num <= 0:
        _fail(f"Alon94 EML(N/2) not positive: d={d}, lam2={lam2}")
    return {"alon_n": n, "alon_d": d, "alon_lam2": lam2, "alon_eml_half": Fraction(eml_half_num, 2)}


def verify_barrier2_alon_and_er():
    alon = check_alon94_k5(plant_triangle=False)

    # Verify exact C_4-freeness of ER_5 (31) and ER_7 (57)
    for q in [5, 7]:
        pts = [(1, x, y) for x in range(q) for y in range(q)] + [(0, 1, y) for y in range(q)] + [(0, 0, 1)]
        n = len(pts)
        adj = [0] * n
        for i, (x1, y1, z1) in enumerate(pts):
            for j in range(i + 1, n):
                x2, y2, z2 = pts[j]
                if (x1 * x2 + y1 * y2 + z1 * z2) % q == 0:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
        for u in range(n):
            for v in range(u + 1, n):
                if _popcount(adj[u] & adj[v]) >= 2:
                    _fail(f"ER_{q}: found C_4 on ({u},{v})")

    # Exact Barrier-II exponent identity: at N = m^{9/8}, N^{4/3} = m^{3/2}
    barrier2_exp = Fraction(9, 8)
    if barrier2_exp * Fraction(4, 3) != Fraction(3, 2):
        _fail("Barrier-II exponent identity failed")

    return {
        "alon_n": alon["alon_n"],
        "alon_d": alon["alon_d"],
        "alon_lam2": alon["alon_lam2"],
        "alon_eml_half": str(alon["alon_eml_half"]),
        "alon_eml_half_float": round(float(alon["alon_eml_half"]), 3),
        "barrier2_exponent": str(barrier2_exp),
        "er_c4_free_checked": 2,
    }


# ---------------------------------------------------------------------------
# 5. Exact Barrier-I recurrence e(kappa) & finite-G appearance thresholds
# ---------------------------------------------------------------------------

def _exact_e_kappa(kappa):
    beta = kappa - 1
    b_val = Fraction(1, 1) / beta
    p_prev = Fraction(0)
    p_cur = b_val
    for _ in range(1, 100):
        p_next = b_val * (p_cur - p_prev)
        if p_next <= p_cur:
            return Fraction(1, 1) + Fraction(1, 2) / p_cur
        p_prev, p_cur = p_cur, p_next
    _fail(f"e({kappa}) recurrence did not terminate")


def verify_barrier1_and_finite_g_thresholds():
    e2 = _exact_e_kappa(Fraction(2, 1))
    e32 = _exact_e_kappa(Fraction(3, 2))
    e43 = _exact_e_kappa(Fraction(4, 3))
    if e2 != Fraction(3, 2) or e32 != Fraction(9, 8) or e43 != Fraction(55, 54):
        _fail(f"Barrier-I e(kappa) mismatch: {e2}, {e32}, {e43}")

    # Canonical finite graphs with e(J) <= 2v(J) - 3
    test_graphs = [
        ("K_3", 3, 3),
        ("C_4", 4, 4),
        ("K_4-e", 4, 5),
        ("K_{2,3}", 5, 6),
        ("K_{3,3}", 6, 9),
        ("triangular prism", 6, 9),
        ("Moser", 7, 11),
        ("Q_3", 8, 12),
    ]
    min_margin_r2 = None
    for gname, v, e in test_graphs:
        if e > 2 * v - 3:
            _fail(f"{gname} violates e <= 2v - 3")
        # Multipartite perturbation obstruction: (e - 1)/(v - 2) <= 2
        if Fraction(e - 1, v - 2) > Fraction(2, 1):
            _fail(f"{gname} violates the edge ratio test")
        # Exponent test for selected parameters in Seijo's construction: (3r - 2)v - e > 0
        for r in [2, 3, 4, 10]:
            margin = (3 * r - 2) * v - e
            if margin <= 0:
                _fail(f"{gname} failed finite-G appearance at r={r}: margin={margin}")
            if r == 2 and (min_margin_r2 is None or margin < min_margin_r2):
                min_margin_r2 = margin

    return {
        "barrier1_e2": str(e2),
        "barrier1_e32": str(e32),
        "barrier1_e43": str(e43),
        "finite_g_graphs_checked": len(test_graphs),
        "finite_g_min_margin_r2": min_margin_r2,
    }


def run_all_checks():
    c1 = verify_k4444_count_ratio()
    c2 = verify_drc_lp_ceiling()
    c3 = verify_algebraic_indep_sets()
    c4 = verify_barrier2_alon_and_er()
    c5 = verify_barrier1_and_finite_g_thresholds()
    merged = {}
    for d in (c1, c2, c3, c4, c5):
        merged.update(d)
    return merged


def run_planted_fault(fault_id):
    if fault_id == 1:
        # Direction-aware fault: tighten K4444 delta claim upward past exact 3/994 ceiling
        verify_k4444_count_ratio(claimed_delta_general=Fraction(3, 993))
    elif fault_id == 2:
        # Direction-aware fault: mutate Brown_7 sphere radius so -a is a square (breaks independence)
        check_brown_plane(7, force_bad_radius=True)
    elif fault_id == 3:
        # Direction-aware fault: plant a triangle in Alon94 generator set S
        check_alon94_k5(plant_triangle=True)
    else:
        _fail(f"unknown fault_id={fault_id}")


def run_self_test():
    script_path = os.path.abspath(__file__)
    for fault_id in (1, 2, 3):
        proc = subprocess.run(
            [sys.executable, script_path, "--self-test-fault", str(fault_id)],
            capture_output=True,
            text=True,
        )
        if proc.returncode != VIOLATION_EXIT or "VIOLATION:" not in proc.stdout:
            sys.stdout.write(
                f"SELF_TEST_FAILURE: fault {fault_id} returned {proc.returncode}, stdout={proc.stdout!r}\n"
            )
            return 1
        sys.stdout.write(f"SELF_TEST_FAULT_{fault_id}_CAUGHT: exit={proc.returncode} {proc.stdout.strip()}\n")

    # Positive control: run full real verifier
    _ = run_all_checks()
    sys.stdout.write("CONTROL_OK\n")
    return 0


def main():
    parser = argparse.ArgumentParser(description="Erdos #568 Gate-0 Verifier")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted faults + positive control")
    parser.add_argument("--self-test-fault", type=int, default=0, help="Run a single planted fault (exits 10 + VIOLATION:)")
    parser.add_argument("--write-constants", type=str, default="", help="Write constants.json to given path")
    args = parser.parse_args()

    if args.self_test_fault:
        try:
            run_planted_fault(args.self_test_fault)
        except ViolationError as exc:
            sys.stdout.write(f"VIOLATION: fault_{args.self_test_fault}: {exc}\n")
            return VIOLATION_EXIT
        sys.stdout.write(f"UNEXPECTED_PASS: fault_{args.self_test_fault} did not trigger violation\n")
        return 1

    if args.self_test:
        return run_self_test()

    try:
        consts = run_all_checks()
    except ViolationError as exc:
        sys.stdout.write(f"VIOLATION: {exc}\n")
        return VIOLATION_EXIT

    with open(os.path.abspath(__file__), "rb") as fh:
        script_sha = hashlib.sha256(fh.read()).hexdigest()
    consts["script_sha256"] = script_sha

    if args.write_constants:
        with open(args.write_constants, "w", encoding="utf-8") as fh:
            json.dump(consts, fh, indent=2, sort_keys=True)
            fh.write("\n")

    sys.stdout.write(f"K4444_GENERAL_DELTA={consts['delta_k4444_general']} ({consts['delta_k4444_general_float']:.6f})\n")
    sys.stdout.write(f"K4444_3COL_DELTA={consts['delta_k4444_3col']} ({consts['delta_k4444_3col_float']:.6f})\n")
    sys.stdout.write(f"DRC_FIRSTFIT_DELTA={consts['drc_firstfit_delta']} | RATIO={consts['k4444_over_firstfit_float']:.4f}x\n")
    sys.stdout.write(f"ALON94_K5_N={consts['alon_n']} d={consts['alon_d']} lam2={consts['alon_lam2']} EML_HALF={consts['alon_eml_half_float']:.3f}\n")
    sys.stdout.write(f"BROWN_PRIMES={consts['brown_primes_verified']} NG3_PRIMES={consts['ng3_primes_verified']}\n")
    sys.stdout.write("RESULT: PASS\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
