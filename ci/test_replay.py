"""Regression checks on real certificate data. Run separately from the full replay."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import runpy
import subprocess
import sys

if not __debug__ or len(sys.argv) != 1:
    raise SystemExit("run python3 -I -B ci/test_replay.py")

root = Path(__file__).resolve().parents[1]
gen = runpy.run_path(str(root / "certify_c_pure_decimal.py"))
replay = runpy.run_path(str(root / "replay_certificate.py"))
check, read = replay["check"], replay["read"]


def test_enclosures():
    # ln(2) = 2 atanh(1/3). Bound exp(1) by summing up to 1/60!
    # and majorizing the remainder by (1/61!) * (1 + 1/62 + ...).
    l, h = replay["series"](F(1, 3), 70)
    check(F(gen["LN2_LO"]) <= l <= h <= F(gen["LN2_HI"]), "ln2 enclosure")
    e = sum(F(1, factorial(k)) for k in range(61))
    check(e + F(62, 61*factorial(61)) <= F(gen["exp_hi"](gen["ONE"])), "exp enclosure")
    a = gen["D"]("0.25")
    # H(1/4) = 1/2 + (3/4) log2(4/3). The slope term at 1/5 is 2/5.
    _, upper = replay["series"](F(1, 7), 50)
    check(F(gen["hb_hi"](a)) >= F(1, 2) + F(3, 4)*upper/l, "entropy")
    check(F(gen["dt_hi"](gen["D"]("0.2"))) >= F(2, 5), "delta slope")
    for q, m in [(2, 11), (194, 10), (230, 14), (520, 82)]:
        d = F(gen["delta_hi_bound"](q, m))
        check(q*(1-d)**m <= q-1, "delta enclosure")
    # k/eps = 4096 is an exact power. The chosen count must strictly exceed 12.
    check(gen["infinite"](gen["C"], gen["fixed"](2, 2), 2048, 50)[3] == 12,
          "power of two boundary")


def reject(fn, obj, change, error):
    change(obj)
    try:
        fn(obj)
    except ValueError as exc:
        check(error in str(exc), f"unexpected rejection {exc}")
        return
    raise ValueError(f"accepted corruption: {error}")


def test_corruptions():
    for change, error in [
        (lambda c: c.update(C_ln_upper="9.5939220219"), "natural log"),
        (lambda c: c["witnesses"].pop(), "row count"),
        (lambda c: c["witnesses"][0]["finite"].pop(0), "k partition"),
        (lambda c: c["witnesses"][0]["tail"].__setitem__(1, 12), "tail floor"),
        (lambda c: c["witnesses"][0]["finite"][0].__setitem__(3, 10**12), "finite tail"),
        (lambda c: c["witnesses"][0]["finite"][0].__setitem__(4, "0.9900000000000000"), "margin"),
        (lambda c: c["bonus_large_k_corollaries"]["C_4_5_r_ge_500_k_ge_1e25"].update(ok=False),
         "C_4_5_r_ge_500_k_ge_1e25"),
    ]:
        reject(replay["replay_python"], read("cert_c_pure_decimal.json"), change, error)
    for key, change, error in [
        ("finite", lambda rows: rows[0][0].__setitem__(0, 3), "r partition"),
        ("finite", lambda rows: rows[0][0].__setitem__(6, 2), "fixed-offset range"),
        ("finite", lambda rows: rows[0][1].__setitem__(4, 7), "incorrect log exponent"),
        ("finite", lambda rows: rows[-1].pop(), "finite endpoint"),
        ("tail", lambda rows: rows[-1].__setitem__(1, 200), "tail range"),
        ("tail", lambda rows: rows[0].__setitem__(13, 1), "tail delta"),
    ]:
        reject(replay["replay_" + key], read("ci/lean_witnesses.json")[key], change, error)


if __name__ == "__main__":
    test_enclosures()
    test_corruptions()
    for source in ["certify_c_pure_decimal.py", "replay_certificate.py"]:
        run = subprocess.run([sys.executable, "-I", "-B", "-O", str(root / source)],
                             capture_output=True, timeout=20)
        check(run.returncode != 0 and not run.stdout and b"optimized" in run.stderr, source)
    print("Enclosures and exact power boundary OK | rejected 13 corruptions and 2 optimized runs")
