"""Emit the C=133/20 numerical certificate to stdout without writing files.

Search for sufficient witnesses. Split an unresolved finite box in two or
fail at a singleton. See REPORT.md for the reduction and replay_certificate.py
for an independent check using integer log bounds.
"""
import json
import sys
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR
from functools import cache
from typing import NamedTuple

if not __debug__:
    raise SystemExit("optimized Python is not supported")

PRECISION = 60
CF = Context(prec=PRECISION, rounding=ROUND_FLOOR)
CC = Context(prec=PRECISION, rounding=ROUND_CEILING)
SCALE = 10**12
C = D("6.65")
ER_END, TAIL_START, LARGE_R = 120, 2000, 200
ONE, TWO = D(1), D(2)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


# Decimal ln and exp round to nearest even in directed contexts. Widen
# by one representable step. All other nonexact operations use CF or CC.
def ln_lo(x):
    return CF.next_minus(CF.ln(x))


def ln_hi(x):
    return CC.next_plus(CC.ln(x))


def exp_hi(x):
    return CC.next_plus(CC.exp(x))


LN2_LO, LN2_HI = ln_lo(TWO), ln_hi(TWO)


@cache
def log2_lo(x):
    if x == ONE:
        return D(0)
    return CF.divide(ln_lo(x), LN2_HI if x > ONE else LN2_LO)


@cache
def log2_hi(x):
    if x == ONE:
        return D(0)
    return CC.divide(ln_hi(x), LN2_LO if x > ONE else LN2_HI)


@cache
def hb_hi(a):
    require(0 < a < 1, "bad entropy input")
    b = CF.subtract(ONE, a)
    require(b == CC.subtract(ONE, a), "inexact entropy complement")
    return CC.add(CC.multiply(a.copy_negate(), log2_lo(a)),
                  CC.multiply(b.copy_negate(), log2_lo(b)))


@cache
def dt_hi(d):
    require(0 < d <= D("0.2"), "delta outside monotone region")
    return CC.multiply(d, log2_hi(CC.divide(CC.subtract(ONE, d), d)))


@cache
def delta_hi_bound(q, m):
    require(q >= 2 and m >= 1, "invalid q or m")
    bernoulli = CC.divide(ONE, D((q - 1) * m + 1))
    logarithmic = CC.divide(ln_hi(CC.divide(D(q), D(q - 1))), D(m))
    return min(bernoulli, logarithmic)


class Bounds(NamedTuple):
    q_min: int
    u_hi: D
    eps_num: int
    omp_num: int  # eps and (1-p) bounds have a common denominator
    den: int


def fixed(r, q):
    require(2 <= r <= q, "invalid fixed q")
    return Bounds(q, CC.divide(D(q), D(r)), q - r + 1, q - 1, q)


def unbounded(r_lo, num, den):
    """For q=ceil(r*num/den), eps >= 1-den/num and q/r <= num/den+1/r_lo."""
    require(r_lo >= 2 and num > den > 0, "invalid unbounded range")
    return Bounds((r_lo * num + den - 1) // den,
                  CC.divide(D(num * r_lo + den), D(den * r_lo)),
                  num - den, num, num)


@cache
def alpha_num(eps, omp, k_hi, m):
    """Find floor(SCALE * (eps/(omp*k_hi))^(1/m)) by integer bisection."""
    lo, hi = 0, SCALE
    limit = eps * SCALE**m // (omp * k_hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**m <= limit:
            lo = mid
        else:
            hi = mid
    return lo - 1  # preserve a strict gap even for an exact root


def margin(rd_lo, d_hi, a):
    if (d_hi > D("0.2") or rd_lo <= ONE or
            CF.multiply(CF.add(ONE, rd_lo), a) < ONE):
        return None
    lhs = CF.subtract(CF.multiply(a, log2_lo(rd_lo)), hb_hi(a))
    gap = CF.subtract(lhs, dt_hi(d_hi))
    return gap if gap > 0 else None


def finite(bounds, lo, hi, m):
    a = alpha_num(bounds.eps_num, bounds.omp_num, hi, m)
    if not (0 < a < SCALE and
            bounds.omp_num * a**m * hi < bounds.eps_num * SCALE**m):
        return None
    rd = CF.divide(CF.multiply(C, log2_lo(D(lo))), CC.multiply(bounds.u_hi, D(m)))
    gap = margin(rd, delta_hi_bound(bounds.q_min, m), CF.divide(D(a), D(SCALE)))
    return (gap, m, a) if gap is not None else None


def infinite(c, bounds, k0, hundredths):
    """Use m=floor(log_(1/alpha)(k/eps_lo))+1, including at exact powers.

    Bound m/log2(k) above using k0. The floor at k0 alone is a safe
    lower bound on m. Compute it exactly by integer multiplication.
    """
    require(0 < hundredths < 100, "bad alpha")
    a = CF.divide(D(hundredths), D(100))
    la_lo = log2_lo(CF.divide(ONE, a))
    inv_eps_hi = CC.divide(D(bounds.den), D(bounds.eps_num))
    inv_la_hi = CC.divide(ONE, la_lo)
    overhead = CC.add(ONE, CC.multiply(log2_hi(inv_eps_hi), inv_la_hi))
    ratio = CC.add(inv_la_hi, CC.divide(overhead, log2_lo(D(k0))))
    m_min = 0
    left, right = bounds.eps_num, k0 * bounds.den
    while left * 100 <= right * hundredths:
        left *= 100
        right *= hundredths
        m_min += 1
    rd = CF.divide(c, CC.multiply(bounds.u_hi, ratio))
    gap = margin(rd, delta_hi_bound(bounds.q_min, m_min), a)
    return (gap, bounds.q_min, hundredths, m_min) if gap is not None else None


def cover(bounds):
    stack = [(ER_END + 1, TAIL_START - 1)]
    blocks = []
    cursor = ER_END + 1
    while stack:
        lo, hi = stack.pop()
        require(lo == cursor and lo <= hi, "broken k partition")
        best = None
        for m in range(7, 19):
            trial = finite(bounds, lo, hi, m)
            if trial and (not best or trial[0] > best[0]):
                best = trial
        if best:
            gap, m, a = best
            blocks.append([lo, hi, m, a, lower(gap)])
            cursor = hi + 1
        else:
            require(lo < hi, f"unresolved k={lo} at {bounds}")
            mid = (lo + hi) // 2
            stack.extend([(mid + 1, hi), (lo, mid)])
    require(cursor == TAIL_START, "incomplete finite cover")
    return blocks


def lower(x):
    result = CF.quantize(x, D("1e-16"))
    require(result > 0, "unresolved serialized lower bound")
    return format(result, "f")


def upper(x):
    return format(CC.quantize(x, D("1e-10")), "f")


def factorial_case():
    fact, largest, worst_k = 1, D(0), None
    for k in range(2, ER_END + 1):
        fact *= k
        lk = log2_lo(D(k))
        root_hi = exp_hi(CC.divide(ln_hi(D(fact)), D(k)))
        ratio = CC.divide(root_hi, lk)
        require(ratio < C, f"factorial failure k={k}")
        if ratio > largest:
            largest, worst_k = ratio, k
    return {"k_range": [2, ER_END], "worst_k": worst_k, "worst_ratio_upper": upper(largest)}


def bonus(c, r0, k0, num, den):
    trial = infinite(D(c), unbounded(r0, num, den), k0, 48)
    require(trial is not None, f"bonus C={c} failed")
    gap, q_min, alpha, m_min = trial
    return {"ok": True, "C": c, "r_min": r0, "k_min": k0, "u": [num, den],
            "q_min": q_min, "alpha_percent": alpha, "m_min": m_min, "dec_margin": lower(gap)}


def certify_all_C665():
    er = factorial_case()
    rows = []
    for r in range(2, LARGE_R + 1):
        if r < LARGE_R:
            # Individually cover 2..199. Search q=r..ceil(5r/4)+2 and
            # alpha=46..50 percent for a sufficient tail witness.
            best = None
            for q in range(r, (5 * r + 3) // 4 + 3):
                for a in range(46, 51):
                    trial = infinite(C, fixed(r, q), TAIL_START, a)
                    if trial and (not best or trial[0] > best[0]):
                        best = trial
            require(best is not None, f"no tail witness at r={r}")
            bounds = fixed(r, best[1])
            q_rule, hi = best[1], r
        else:
            bounds = unbounded(r, 23, 20)
            best = infinite(C, bounds, TAIL_START, 48)
            require(best is not None, "unbounded r tail failed")
            q_rule, hi = [23, 20], None
        gap, _, a, m_min = best
        rows.append({"r": [r, hi], "q": q_rule, "finite": cover(bounds),
                     "tail": [a, m_min, lower(gap)]})

    bonuses = {
        "C_5_0_r_ge_200_k_ge_1e10": bonus("5.0", 200, 10**10, 53, 50),
        "C_4_5_r_ge_500_k_ge_1e25": bonus("4.5", 500, 10**25, 26, 25),
    }
    require(len(rows) == 199 and all(b["ok"] for b in bonuses.values()), "incomplete result")
    gaps = [D(block[-1]) for row in rows for block in row["finite"]]
    return {
        "ok": True, "float_free": True, "precision_digits": PRECISION,
        "C_log2": str(C), "C_ln_upper": upper(CC.divide(C, LN2_LO)),
        "case0_r1": {"k_min": 2, "sets_needed": 1},
        "case1_er": er,
        "case2_stoeckl_finite_k": {
            "k_range": [ER_END + 1, TAIL_START - 1], "alpha_den": SCALE,
            "total_certified_blocks": len(gaps), "min_dec_margin": lower(min(gaps))},
        "case2_stoeckl_inf_k": {
            "k_min": TAIL_START, "total_certified_blocks": len(rows),
            "min_dec_margin": lower(min(D(row["tail"][-1]) for row in rows))},
        "bonus_large_k_corollaries": bonuses,
        "witnesses": rows,
    }


if __name__ == "__main__":
    require(len(sys.argv) == 1, "usage: python3 certify_c_pure_decimal.py")
    result = certify_all_C665()
    require(result["ok"] is True, "certificate rejected")
    print(json.dumps(result, separators=(",", ":")).replace('},{"r":', '},\n{"r":'))
