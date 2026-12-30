"""Independently check all Decimal and Lean witnesses using integers and rationals.

This file never imports the search. CI first equates the two inputs to
fresh stdout and the export from the newly compiled Lean modules.
"""
from fractions import Fraction as F
from functools import cache
import json
from math import ceil, factorial
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("optimized Python is not supported")

C = F(133, 20)
SLACK = F(1, 10**8)
UNIT = 10**32
ROOT = Path(__file__).resolve().parent


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def unique(pairs):
    obj = dict(pairs)
    check(len(obj) == len(pairs), "duplicate field")
    return obj


def reject(x):
    raise ValueError(f"invalid token {x}")


def read(name):
    return json.loads((ROOT / name).read_bytes(), object_pairs_hook=unique,
                      parse_float=reject, parse_constant=reject)


def atanh2(z):
    """Bound 2 atanh(z) in units of 10^-32. All terms are nonnegative.

    Propagate the odd powers by directed integer division. After 32
    terms the remaining sum before doubling is at most
    z^65 / (65 * (1-z^2)) <= (9/8) z^65 / 65.
    """
    check(0 <= z <= F(1, 3), "atanh domain")
    n, d = z.numerator, z.denominator
    lo, hi = UNIT * n // d, -(-UNIT * n // d)
    n2, d2 = n*n, d*d
    low = high = 0
    for i in range(1, 65, 2):
        low += lo // i
        high += -(-hi // i)
        lo, hi = lo * n2 // d2, -(-hi * n2 // d2)
    high += -(-9 * hi // (8 * 65))
    return F(2 * low, UNIT), F(2 * high, UNIT)


LN2 = atanh2(F(1, 3))


@cache
def ln(x):
    x = F(x)
    check(x >= 1, "expected log of x >= 1")
    j = (x.numerator // x.denominator).bit_length() - 1
    y = x / (1 << j)
    a, b = atanh2((y - 1) / (y + 1))
    return j * LN2[0] + a, j * LN2[1] + b


def lb(x):
    return ln(x)[0] / LN2[1]


def ub(x):
    return ln(x)[1] / LN2[0]


def margin(c, factor, a, q, m, saved):
    """Check the reported margin and the slack needed for integer rounding."""
    d = min(F(1, (q - 1)*m + 1), ln(F(q, q - 1))[1] / m)
    check(0 < d <= F(1, 5) and 0 < a < 1, "margin domain")
    rhs = (1-a)*ub(1/(1-a)) + d*ub((1-d)/d)
    check(re.fullmatch(r"0\.[0-9]{16}", saved), "margin format")
    check(a*lb(a*c*factor) - rhs >= F(saved) > 0, f"margin {saved}")
    rd = (c-SLACK)*factor
    check(rd > 1 and a*(1+rd) >= 1 and a*lb(a*rd) > rhs, "integer slack")
    return F(saved)


def infinite(c, k, q, u, eps, tail):
    percent, m, saved = tail
    check(46 <= percent <= 50 and 1 <= m <= 100, "tail parameters")
    a = F(percent, 100)
    check((1/a)**m <= k/eps < (1/a)**(m+1), "tail floor")
    ratio = 1/lb(1/a) + (1 + ub(1/eps)/lb(1/a))/lb(k)
    return margin(c, 1/(u*ratio), a, q, m, saved)


def replay_python(cert):
    check(cert["ok"] is True and cert["float_free"] is True
          and cert["precision_digits"] == 60 and F(cert["C_log2"]) == C, "spec")
    check(C / LN2[0] <= F(cert["C_ln_upper"]) <= F("9.5939220220"), "natural log")
    check(cert["case0_r1"] == {"k_min": 2, "sets_needed": 1} and C > 1, "r=1")
    er = cert["case1_er"]
    limit = F(er["worst_ratio_upper"])
    check(er["k_range"] == [2, 120] and er["worst_k"] == 120 and limit < C, "ER")
    for k in range(2, 121):
        check(factorial(k) <= (limit * lb(k))**k, f"factorial {k}")
        # The largest ratio is in (6.57, limit], uniquely at 120.
        check((factorial(k) > (F("6.57") * ub(k))**k) if k == 120
              else factorial(k) < (F("6.57") * lb(k))**k, f"ER maximum {k}")

    rows = cert["witnesses"]
    check(len(rows) == 199, "row count")
    gaps, tails = [], []
    scale = 10**12
    for r, row in enumerate(rows, 2):
        check(row.keys() == {"r", "q", "finite", "tail"}, "row fields")
        if r < 200:
            q = row["q"]
            check(row["r"] == [r, r] and r <= q <= ceil(F(5*r, 4))+2, f"r={r}")
            u, eps, omp = F(q, r), F(q-r+1, q), F(q-1, q)
        else:
            check(row["r"] == [200, None] and row["q"] == [23, 20]
                  and row["tail"][0] == 48, "unbounded r")
            q, u, eps, omp = 230, F(231, 200), F(3, 23), F(1)
        tails.append(infinite(C, 2000, q, u, eps, row["tail"]))
        start = 121
        for lo, hi, m, num, saved in row["finite"]:
            check(start == lo <= hi <= 1999 and 7 <= m <= 18, f"k partition r={r}")
            start = hi + 1
            a = F(num, scale)
            check(0 < a < 1 and omp*a**m*hi < eps, f"finite tail r={r}, k={hi}")
            check((num+1)**m <= eps*scale**m/(omp*hi) < (num+2)**m, "root bracket")
            gaps.append(margin(C, lb(lo)/(u*m), a, q, m, saved))
        check(start == 2000, f"k endpoint r={r}")
    finite, tail = cert["case2_stoeckl_finite_k"], cert["case2_stoeckl_inf_k"]
    check(finite["k_range"] == [121, 1999] and finite["alpha_den"] == scale and
          len(gaps) == finite["total_certified_blocks"] == 2550 and
          min(gaps) == F(finite["min_dec_margin"]), "finite summary")
    check(tail["k_min"] == 2000 and len(tails) == tail["total_certified_blocks"] == 199
          and min(tails) == F(tail["min_dec_margin"]), "tail summary")

    bonuses = cert["bonus_large_k_corollaries"]
    expected = {"C_5_0_r_ge_200_k_ge_1e10": (F(5), 200, 10**10, F(53, 50)),
                "C_4_5_r_ge_500_k_ge_1e25": (F(9, 2), 500, 10**25, F(26, 25))}
    check(bonuses.keys() == expected.keys(), "bonus inventory")
    for name, (c, r, k, v) in expected.items():
        b = bonuses[name]
        check(b["ok"] is True and F(b["C"]) == c and b["r_min"] == r and b["k_min"] == k
              and F(*b["u"]) == v and b["q_min"] == ceil(v*r)
              and b["alpha_percent"] == 48, name)
        infinite(c, k, b["q_min"], v + F(1, r), 1 - 1/v, [48, b["m_min"], b["dec_margin"]])


def replay_er():
    # The nine literal er_interval invocations in the kernel-checked proof.
    text = (ROOT / "SunflowerC665Tails.lean").read_text(encoding="utf-8")
    rows = re.findall(r"^ +er_interval (\d+) (\d+) (\d+) (\d+) ", text, re.MULTILINE)
    check(len(rows) == 9, "ER intervals")
    start = 2
    for row in rows:
        lo, hi, a, b = map(int, row)
        check(start == lo <= hi <= 120 and b >= 1, "ER coverage")
        for k in range(lo, hi+1):
            check(2**a <= k**b and factorial(k)*(20*b)**k <= (133*a)**k, f"ER {k}")
        start = hi+1
    check(start == 121, "ER endpoint")


# Reproduce the finite Lean checker exactly, including its supplied
# normalization exponents, five-term series, and one-term delta bound.
def series(z, n):
    check(0 <= z <= F(1, 3), "series domain")
    s = 2*sum(z**j / j for j in range(1, 2*n, 2))
    return s, s + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))


LO2, HI2 = F(693145, 10**6), F(693148, 10**6)


def lean_log(x, e):
    check(0 <= e <= 16, "invalid shift")
    y = F(x) / (1 << e)
    check(1 <= y < 2, "incorrect log exponent")
    l, h = series((y-1)/(y+1), 5)
    return e*LO2 + l, e*HI2 + h


def replay_finite(rows):
    l, h = series(F(1, 3), 5)
    check(LO2 <= l < h <= HI2 and len(rows) == 24, "Lean log2 or row count")
    first, count = 2, 0
    for index, (params, *blocks) in enumerate(rows, 1):
        r, end, q, un, ud, en, ed, wn, wd = params
        check(r == first and (r <= end if index < 24 else end == 0), "r partition")
        first = end + 1
        u, eps, omp = F(un, ud), F(en, ed), F(wn, wd)
        if index <= 22:
            t = q-r
            check(t >= 0 and u == F(q, r) and eps == F(t+1, end+t)
                  and omp == F(end+t-1, end+t), "fixed-offset range")
        else:
            check(r == (160 if index == 23 else 200) and q == ceil(F(23*r, 20))
                  and u == F(23, 20)+F(1, r) and eps == F(3, 23) and omp == 1,
                  "ceil(23r/20) range")
        start = 121
        for lo, hi, m, num, ek, ep, eneg, er in blocks:
            check(start == lo <= hi <= 1999 and 7 <= m <= 18, "Lean k partition")
            start = hi+1
            count += 1
            a = F(num, 100000)
            check(0 < a < 1 and omp * a**m * hi < eps, "Lean finite tail")
            rd = C * lean_log(lo, ek)[0] / (HI2*u*m)
            d = min(F(1, (q-1)*m+1), series(F(1, 2*q-1), 1)[1]/m)
            check(rd > 1 and a*rd > 1 and a*(1+rd) >= 1 and 0 < d <= F(1, 5),
                  "Lean slope or delta bound")
            lhs = a*lean_log(a*rd, ep)[0] - (1-a)*lean_log(1/(1-a), eneg)[1]
            check(lhs > d*lean_log((1-d)/d, er)[1], "Lean finite margin")
        check(start == 2000, "Lean finite endpoint")
    check(count == 384, "Lean block count")


def replay_tail(rows):
    check(len(rows) == 6 and 2**274 <= 2000**25, "tail blocks")
    start = 2
    for row, last in zip(rows, [2, 3, 5, 15, 29, 0]):
        (r, end, q, m, un, ud, inv, ie, ib, mn, md, rn, rb,
         dn, db, xn, xb, p, b, t, s) = row
        check(r == start and end == last and all(v > 0 for v in row[2:]), "tail range")
        start = end + 1
        u, d, rd4 = F(un, ud), F(dn, db), F(rn, rb)
        if end:
            check(q == r and inv == end and u == 1, "tail q=r")
        else:
            check(r == 30 and q == 33 and inv == 11 and u == F(17, 15), "tail q=ceil(11r/10)")
        check(inv**ib <= 2**ie and F(mn, md) >= 1 + (1+F(ie, ib))*F(25, 274),
              "tail overhead")
        check(2**m <= 2000*inv and mn >= md and (2*inv)**md <= 2000**(mn-md),
              "tail m bounds")
        check(d <= F(1, 5) and q*(db-dn)**m <= (q-1)*db**m, "tail delta")
        check(1 < rd4 <= C/(4*u*F(mn, md)) and F(xn, xb) >= (1-d)/d, "tail ratios")
        check(2**p <= rd4**b and F(xn, xb)**s < 2**t and F(p, 2*b) > d*F(t, s),
              "tail half-alpha margin")


if __name__ == "__main__":
    check(len(sys.argv) == 1, "usage: python3 replay_certificate.py")
    replay_python(read("cert_c_pure_decimal.json"))
    witnesses = read("ci/lean_witnesses.json")
    check(witnesses.keys() == {"finite", "tail"}, "unexpected Lean fields")
    replay_er()
    replay_finite(witnesses["finite"])
    replay_tail(witnesses["tail"])
    print("C=133/20 r>=1 k>=2 | ER=119 | Decimal=2550+199 bonuses=2 slack=1e-8"
          " | Lean=9+384+6 ranges=24 | rational replay OK")
