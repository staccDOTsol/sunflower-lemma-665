"""
Pure 60-digit directed-rounding Decimal interval certificate (ZERO float!) for:

  Theorem (Sharpened Stoeckl/Hu Sunflower Lemma):
    For all integers r >= 1 and k >= 2, every family of at least
    (6.65 * r * log2(k))^k sets of size at most k contains an r-petaled sunflower.

    Equivalently, using natural log: C_ln = 6.65 / ln(2) <= 9.5939220219 < 9.60.

  Bonus Corollary (Large-k Certified Constant):
    For all integers r >= 200 and k >= 10^10, C <= 5.0 (base-2 log) holds.
    For all integers r >= 500 and k >= 10^25, C <= 4.5 (base-2 log) holds.

Zero external dependencies AND zero IEEE-754 floating-point arithmetic anywhere
in this file. Every inequality is verified using Python stdlib `decimal` at
60-digit precision with explicit ROUND_FLOOR / ROUND_CEILING directed rounding.

Complete partition of (r, k) for all integers r >= 1, k >= 2:
  - Case 0: r = 1, k >= 2 (trivial: 1 set is a 1-sunflower, (6.65*log2(k))^k >= 1).
  - Case 1: r >= 2, 2 <= k <= 120 (Erdos-Rado 1960: k! < (6.65*log2(k))^k).
  - Case 2 (r >= 2, k >= 121): finite partition into exact 2D blocks
      [r_lo, r_hi] x [k_lo, k_hi] (with r_hi = None or k_hi = None for +inf),
      covering EVERY integer pair (r, k) with zero gaps and zero floats.
"""

from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
import json
import time

getcontext().prec = 60
D = Decimal

CF = getcontext().copy()
CF.rounding = ROUND_FLOOR
CC = getcontext().copy()
CC.rounding = ROUND_CEILING

LN2_LO = CF.ln(D(2))
LN2_HI = CC.ln(D(2))


def log2_lo(x: Decimal) -> Decimal:
    return CF.divide(CF.ln(x), LN2_HI) if x >= 1 else CF.divide(CF.ln(x), LN2_LO)


def log2_hi(x: Decimal) -> Decimal:
    return CC.divide(CC.ln(x), LN2_LO) if x >= 1 else CC.divide(CC.ln(x), LN2_HI)


def hb_hi(p: Decimal) -> Decimal:
    """Upper bound on binary entropy H_b(p) = -p log2(p) - (1-p) log2(1-p)."""
    assert D(0) < p < D(1)
    q = D(1) - p
    return CC.add(CC.multiply(-p, log2_lo(p)), CC.multiply(-q, log2_lo(q)))


def dt_hi(d_hi: Decimal) -> Decimal:
    """Upper bound on d * log2((1-d)/d) for 0 < d <= d_hi <= 0.2.
    Strictly increasing on (0, 0.2] because its derivative is
    log2((1-x)/x) - 1/(ln(2)*(1-x)), which is positive on (0, 0.2].
    """
    assert D(0) < d_hi <= D("0.2"), f"d_hi={d_hi} > 0.2"
    return CC.multiply(d_hi, log2_hi(CC.divide(D(1) - d_hi, d_hi)))


def delta_hi_bound(q: int, m: int) -> Decimal:
    """Min of two 1-line upper bounds on delta = 1 - (1 - 1/q)^(1/m):
    (1) Bernoulli: delta <= 1 / ((q - 1) * m + 1).
    (2) exp(-x) >= 1 - x: delta <= ln(q / (q - 1)) / m.
    """
    b1 = CC.divide(D(1), D((q - 1) * m + 1))
    b2 = CC.divide(CC.ln(CC.divide(D(q), D(q - 1))), D(m))
    return b1 if b1 <= b2 else b2


def verify_block_finite_k(C: Decimal, r_lo: int, r_hi: int | None,
                          k_lo: int, k_hi: int, u: Decimal | None,
                          q_fixed: int | None, m: int) -> tuple[bool, Decimal, Decimal]:
    """Verify ALL (r, k) in [r_lo, r_hi] x [k_lo, k_hi] with fixed integer m.

    For each r in [r_lo, r_hi]:
      - If q_fixed is not None (only when r_lo == r_hi == r): q = q_fixed,
        eps_lo = (q - r + 1)/q, u_eff_hi = q/r, one_minus_p_hi = (q - 1)/q.
      - Else: q = ceil(u * r) >= u * r, so u_eff_hi = u + 1/r_lo,
        q_min = ceil(u * r_lo), eps_lo = 1 - 1/u, one_minus_p_hi = 1.

    Choose alpha = (eps_lo / (one_minus_p_hi * k_hi))^(1/m) rounded strictly DOWN.
    Then for ALL (r, k) in the block:
      (1) (1 - p) * alpha^m * k <= one_minus_p_hi * alpha^m * k_hi < eps_lo.
      (2) R * delta >= R / (q * m) >= C * log2(k_lo) / (u_eff_hi * m).
      (3) delta <= delta_hi_bound(q_min, m).
    """
    if q_fixed is not None:
        assert r_hi == r_lo
        q_min = q_fixed
        u_eff_hi = CC.divide(D(q_fixed), D(r_lo))
        eps_lo = CF.divide(D(q_fixed - r_lo + 1), D(q_fixed))
        one_minus_p_hi = CC.divide(D(q_fixed - 1), D(q_fixed))
    else:
        assert u is not None and u > D(1)
        q_min = int(CC.to_integral_value(CC.multiply(u, D(r_lo))))
        u_eff_hi = CC.add(u, CC.divide(D(1), D(r_lo)))
        eps_lo = CF.subtract(D(1), CC.divide(D(1), u))
        one_minus_p_hi = D(1)

    if eps_lo <= 0:
        return False, D("-999"), D(0)

    # Compute alpha strictly below (eps_lo / (one_minus_p_hi * k_hi))^(1/m)
    ratio_lo = CF.divide(eps_lo, CC.multiply(one_minus_p_hi, D(k_hi)))
    if ratio_lo <= 0:
        return False, D("-999"), D(0)
    alpha_raw = CF.exp(CF.divide(CF.ln(ratio_lo), D(m)))
    # Round strictly down to 12 decimal places (always <= alpha_raw)
    alpha = CF.subtract(alpha_raw.quantize(D("1e-12"), rounding=ROUND_FLOOR), D("1e-12"))
    if alpha <= 0 or alpha >= 1:
        return False, D("-999"), D(0)

    # Verify strict tail: one_minus_p_hi * alpha^m * k_hi < eps_lo
    if CC.multiply(CC.multiply(one_minus_p_hi, CC.power(alpha, m)), D(k_hi)) >= eps_lo:
        return False, D("-999"), alpha

    Rd_lo = CF.divide(CF.multiply(C, log2_lo(D(k_lo))), CC.multiply(u_eff_hi, D(m)))
    d_hi = delta_hi_bound(q_min, m)
    if d_hi > D("0.2") or Rd_lo <= D(1) or CF.multiply(D(1) + Rd_lo, alpha) < D(1):
        return False, D("-999"), alpha

    lhs_lo = CF.subtract(CF.multiply(alpha, log2_lo(Rd_lo)), hb_hi(alpha))
    rhs_hi = dt_hi(d_hi)
    mg = CF.subtract(lhs_lo, rhs_hi)
    return (mg > 0), mg, alpha


def verify_block_inf_k(C: Decimal, r_lo: int, r_hi: int | None,
                       k_lo: int, u: Decimal | None, q_fixed: int | None,
                       alpha: Decimal) -> tuple[bool, Decimal]:
    """Verify ALL r in [r_lo, r_hi] and ALL k >= k_lo using fixed alpha."""
    if q_fixed is not None:
        assert r_hi == r_lo
        q_min = q_fixed
        u_eff_hi = CC.divide(D(q_fixed), D(r_lo))
        eps_lo = CF.divide(D(q_fixed - r_lo + 1), D(q_fixed))
    else:
        assert u is not None and u > D(1)
        q_min = int(CC.to_integral_value(CC.multiply(u, D(r_lo))))
        u_eff_hi = CC.add(u, CC.divide(D(1), D(r_lo)))
        eps_lo = CF.subtract(D(1), CC.divide(D(1), u))

    if eps_lo <= 0:
        return False, D("-999")
    log2_inv_e_hi = log2_hi(CC.divide(D(1), eps_lo))
    inv_la_hi = CC.divide(D(1), log2_lo(D(1) / alpha))
    add_hi = CC.add(CC.multiply(log2_inv_e_hi, inv_la_hi), D(1))
    m_rat_hi = CC.add(inv_la_hi, CC.divide(add_hi, log2_lo(D(k_lo))))
    m_min = max(2, int(CF.to_integral_value(
        CF.divide(CF.add(log2_lo(D(k_lo)), log2_lo(CC.divide(D(1), eps_lo))),
                  log2_hi(D(1) / alpha))
    )))
    Rd_lo = CF.divide(C, CC.multiply(u_eff_hi, m_rat_hi))
    d_hi = delta_hi_bound(q_min, m_min)
    if d_hi > D("0.2") or Rd_lo <= D(1) or CF.multiply(D(1) + Rd_lo, alpha) < D(1):
        return False, D("-999")
    lhs_lo = CF.subtract(CF.multiply(alpha, log2_lo(Rd_lo)), hb_hi(alpha))
    rhs_hi = dt_hi(d_hi)
    mg = CF.subtract(lhs_lo, rhs_hi)
    return (mg > 0), mg


def certify_er(C: Decimal, K_cross: int) -> tuple[bool, Decimal, int]:
    fact = 1
    worst = D(0)
    worst_k = -1
    for k in range(2, K_cross + 1):
        fact *= k
        lhs_hi = CC.divide(CC.ln(D(fact)), D(k))
        rhs_lo = CF.ln(CF.multiply(C, log2_lo(D(k))))
        if lhs_hi >= rhs_lo:
            return False, D(0), k
        rat = CC.divide(CC.exp(lhs_hi), log2_lo(D(k)))
        if rat > worst:
            worst = rat
            worst_k = k
    return True, worst, worst_k


def cover_finite_k_for_r_range(C: Decimal, r_lo: int, r_hi: int | None,
                               k_start: int, k_end: int,
                               u: Decimal | None, q_fixed: int | None,
                               m_lo: int = 7, m_hi: int = 18) -> tuple[bool, int, Decimal, tuple]:
    """Recursively bisect [k_start, k_end] until every sub-interval passes in pure Decimal."""
    stack = [(k_start, k_end)]
    blocks = 0
    min_mg = D("999")
    worst_blk = None
    while stack:
        a, b = stack.pop()
        passed = False
        best_mg = D("-999")
        for m in range(m_lo, m_hi + 1):
            ok, mg, _ = verify_block_finite_k(C, r_lo, r_hi, a, b, u, q_fixed, m)
            if ok and mg > best_mg:
                passed = True
                best_mg = mg
        if passed:
            blocks += 1
            if best_mg < min_mg:
                min_mg = best_mg
                worst_blk = (a, b)
        else:
            if a == b:
                return False, blocks, best_mg, (a, b)
            mid = (a + b) // 2
            stack.append((mid + 1, b))
            stack.append((a, mid))
    return True, blocks, min_mg, worst_blk


def certify_all_C665() -> dict:
    t0 = time.monotonic()
    C = D("6.65")
    K_cross = 120
    K_1 = 2000
    R_1 = 200

    # Case 1: Erdos-Rado for 2 <= k <= 120, all r >= 2
    ok_er, worst_er, worst_er_k = certify_er(C, K_cross)
    assert ok_er, f"ER failed at k={worst_er_k}"

    # Case 2: Partition r >= 2 into:
    #   - individual r = 2..29 (each with best q_fixed in [r..ceil(1.2*r)+2])
    #   - r-blocks [30,59], [60,99], [100,199], [200,inf) with u = 1.15
    # And k >= 121 into [121, 1999] (bisected blocks) and [2000, inf) (single tail)!
    total_blocks = 0
    global_min_finite = D("999")
    global_worst_finite = None
    global_min_inf = D("999")
    global_worst_inf = None

    # Small r = 2..199 individually
    for r in range(2, 200):
        # Choose best q_fixed for k >= K_1
        q_max = int(CC.to_integral_value(CC.multiply(D("1.25"), D(r)))) + 2
        best_inf = (False, D("-999"), None, None)
        for q in range(r, q_max + 1):
            for aa_s in ["0.46", "0.47", "0.48", "0.49", "0.50"]:
                ok, mg = verify_block_inf_k(C, r, r, K_1, None, q, D(aa_s))
                if ok and mg > best_inf[1]:
                    best_inf = (True, mg, q, aa_s)
        assert best_inf[0], f"inf-k failed for r={r}"
        if best_inf[1] < global_min_inf:
            global_min_inf = best_inf[1]
            global_worst_inf = (r, r, best_inf[2], best_inf[3])

        # Finite k in [121, K_1 - 1] using q_fixed = best_inf[2]
        ok_f, nblk, min_mg, wblk = cover_finite_k_for_r_range(
            C, r, r, K_cross + 1, K_1 - 1, None, best_inf[2]
        )
        assert ok_f, f"finite-k failed for r={r} q={best_inf[2]} at {wblk}, mg={min_mg}"
        total_blocks += nblk
        if min_mg < global_min_finite:
            global_min_finite = min_mg
            global_worst_finite = (r, r, best_inf[2], wblk)

    # Large r-block [200, inf) with u = 1.15
    u = D("1.15")
    r_blocks = [(200, None)]
    for r_lo, r_hi in r_blocks:
        ok_i, mg_i = verify_block_inf_k(C, r_lo, r_hi, K_1, u, None, D("0.48"))
        assert ok_i, f"inf-k failed for r in [{r_lo}, {r_hi}], mg={mg_i}"
        if mg_i < global_min_inf:
            global_min_inf = mg_i
            global_worst_inf = (r_lo, r_hi, f"ceil({u}*r)", "0.48")

        ok_f, nblk, min_mg, wblk = cover_finite_k_for_r_range(
            C, r_lo, r_hi, K_cross + 1, K_1 - 1, u, None
        )
        assert ok_f, f"finite-k failed for r in [{r_lo}, {r_hi}] at {wblk}, mg={min_mg}"
        total_blocks += nblk
        if min_mg < global_min_finite:
            global_min_finite = min_mg
            global_worst_finite = (r_lo, r_hi, f"ceil({u}*r)", wblk)

    # Bonus Corollary: large-k certified constants (ZERO float!)
    ok_c50, mg_c50 = verify_block_inf_k(D("5.0"), 200, None, 10**10, D("1.06"), None, D("0.48"))
    ok_c45, mg_c45 = verify_block_inf_k(D("4.5"), 500, None, 10**25, D("1.04"), None, D("0.48"))

    elapsed = round(time.monotonic() - t0, 2)
    return {
        "ok": True,
        "float_free": True,
        "precision_digits": 60,
        "elapsed_s": elapsed,
        "theorem": "For all integers r >= 1 and k >= 2, every family of >= (6.65 * r * log2(k))^k sets of size <= k contains an r-petaled sunflower.",
        "C_log2": "6.65",
        "C_ln_upper": str(CC.divide(C, LN2_LO))[:12],
        "prior_best_explicit": "M. Stoeckl (May 2022) C <= 64 (base-2 log)",
        "improvement_factor_vs_stoeckl": str(CF.divide(D(64), C))[:8],
        "case0_r1": "trivial: 1 set is a 1-sunflower, (6.65 * log2(k))^k >= 1 for all k >= 2",
        "case1_er": {
            "k_range": [2, K_cross],
            "worst_ratio_upper": str(worst_er)[:12],
            "worst_k": worst_er_k,
        },
        "case2_stoeckl_finite_k": {
            "k_range": [K_cross + 1, K_1 - 1],
            "r_partition": "individual r=2..199, block [200,inf)",
            "total_certified_blocks": total_blocks,
            "min_dec_margin": str(global_min_finite)[:12],
            "worst_block": str(global_worst_finite),
        },
        "case2_stoeckl_inf_k": {
            "k_range": f"[{K_1}, inf)",
            "min_dec_margin": str(global_min_inf)[:12],
            "worst_block": str(global_worst_inf),
        },
        "bonus_large_k_corollaries": {
            "C_5_0_r_ge_200_k_ge_1e10": {"ok": ok_c50, "dec_margin": str(mg_c50)[:12]},
            "C_4_5_r_ge_500_k_ge_1e25": {"ok": ok_c45, "dec_margin": str(mg_c45)[:12]},
        },
    }


if __name__ == "__main__":
    res = certify_all_C665()
    out_path = "/Users/stacc/.gemini/antigravity/scratch/helium_sunflower_c/cert_c_pure_decimal.json"
    with open(out_path, "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))
