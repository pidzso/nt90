"""Corollary 2 for k = 1..2000, the printed small bases, and the sharpness remark (Remark 10).

Corollary 2: for every k the set used in its proof (the interval [0,k-1] for
k <= 15, the stride-6 bases for k = 16, 17, 18, B_G(1,k-19) for 19 <= k <= 43,
B_G(h, k-2s-1) with h = ceil((s*-5)/8) for k >= 44) has k elements, contains
0, is symmetric, has B + B = [0, 2 max B] (bit-mask sumset), and
7n >= 2k^2 + 10k - 404. Also: the rule for h gives s* - 4 <= s < s* + 4 and
q >= 0 for every k >= 25; the smallest value of n - (2k^2+10k)/7 over
44 <= k <= 2000 is exactly -404/7; the conditions (C0)-(C2) for the preamble
P_6 = {0,1,3,4,5,8,14}, with the representations printed in the proof; the
three printed bases for k = 16, 17, 18 and their ranges 92, 104, 116.
Remark 10: for every k = 15 (mod 28), 43 <= k <= 2000, every member of B_G
with k elements has n <= theta(k), with equality exactly for s = s* +- 4
(when q >= 0); the family F stays below (2k^2+6k-6)/7, which is below
theta(k) for k >= 100 and not for k = 99; for k = 43 the members B_G(1,24)
and B_G(2,8) have n = 532.
Negative controls: a printed base with one element changed, a wrong choice
of h, and the constant -403 in place of -404 must each be rejected.
Exit code 0 iff every check passes and every control is rejected.
"""
import math
import sys

sys.dont_write_bytecode = True
from fractions import Fraction  # noqa: E402

import families as fm  # noqa: E402

FAIL = []
KMAX = 2000

SMALL = {  # printed in the proof of Corollary 2
    16: [0, 1, 3, 4, 5, 8, 14, 20, 26, 32, 38, 41, 42, 43, 45, 46],
    17: [0, 1, 3, 4, 5, 8, 14, 20, 26, 32, 38, 44, 47, 48, 49, 51, 52],
    18: [0, 1, 3, 4, 5, 8, 14, 20, 26, 32, 38, 44, 50, 53, 54, 55, 57, 58],
}
SMALL_N = {16: 92, 17: 104, 18: 116}
P6 = {0, 1, 3, 4, 5, 8, 14}


def check(cond, msg, sink=None):
    sink = FAIL if sink is None else sink
    if not cond:
        sink.append(msg)
        if sink is FAIL and len(FAIL) <= 20:
            print("FAIL:", msg)


def choose_h(k):
    sstar = Fraction(2 * k + 5, 7)
    return math.ceil((sstar - 5) / 8)


def corollary_set(k, h_rule=choose_h, small=SMALL):
    if k <= 15:
        return set(range(k))
    if k <= 18:
        return set(small[k])
    if k <= 43:
        return fm.member("G", 1, k - 19)[0]
    h = h_rule(k)
    q = k - 2 * (8 * h + 1) - 1
    if h < 1 or q < 0:
        return None
    return fm.member("G", h, q)[0]


def check_k(k, sink, const=-404, **kw):
    B = corollary_set(k, **kw)
    if B is None:
        check(False, "k=%d: no set" % k, sink)
        return None
    m = max(B)
    n = 2 * m
    check(len(B) == k and 0 in B, "k=%d: size or 0" % k, sink)
    check(fm.is_symmetric(B), "k=%d: not symmetric" % k, sink)
    check(fm.sumset_is_interval(B, n), "k=%d: B+B != [0,2m]" % k, sink)
    check(7 * n >= 2 * k * k + 10 * k + const, "k=%d: bound fails" % k, sink)
    return n


def check_P6(sink):
    s, A = 6, 14
    PP = {a + b for a in P6 for b in P6}
    PD = {a - b for a in P6 for b in P6}
    cols = {}
    for p in P6:
        cols.setdefault(p % s, []).append(p)
    check(sorted(cols) == list(range(6)) and sorted(cols[2]) == [8, 14] and
          all(len(v) == 1 for c, v in cols.items() if c != 2), "P6: column structure", sink)
    reps = {2: (1, 1), 6: (1, 5), 7: (3, 4), 9: (4, 5), 10: (5, 5), 11: (3, 8), 12: (4, 8), 13: (5, 8)}
    for x in range(A):
        if x in P6:
            continue
        a, b = reps.get(x, (None, None))
        check(a in P6 and b in P6 and a + b == x, "P6 (C0): %d" % x, sink)
    below = [y for y in range(A + 1) if y < min(cols[y % s])]
    check(below == [2] and 2 + 14 == 8 + 8, "P6 (C1)", sink)
    above = [t for t in range(A + 1) if t > max(cols[t % s])]
    check(sorted(above) == sorted([6, 12, 7, 13, 9, 10, 11]), "P6 (C2): the points above the profile", sink)
    printed = {6: (8, 0), 12: (3, 1), 7: (8, 1), 13: (1, 0), 9: (5, 0), 10: (4, 0), 11: (3, 0)}
    for t, (a, b) in printed.items():
        check(a in P6 and b in P6 and a - b == A - t, "P6 (C2): t=%d" % t, sink)
    check(all(x in PP for x in range(A)) and all(A - t in PD for t in above), "P6: Lemma 6 directly", sink)
    for k, L in SMALL.items():
        B = set(L)
        Bst, mst = fm.stride_set(P6, 14, 6, k - 13)
        check(len(L) == len(B) == k, "k=%d printed: size" % k, sink)
        check(B == Bst, "k=%d printed: differs from the stride-6 construction" % k, sink)
        check(2 * max(B) == SMALL_N[k] and fm.sumset_is_interval(B, SMALL_N[k]), "k=%d printed: range" % k, sink)


def main():
    worst = None
    for k in range(1, KMAX + 1):
        n = check_k(k, FAIL)
        if k >= 25:
            sstar = Fraction(2 * k + 5, 7)
            h = choose_h(k)
            s = 8 * h + 1
            check(h >= 1 and sstar - 4 <= s < sstar + 4 and k - 2 * s - 1 >= 0, "k=%d: choice of h" % k)
            check(sum(1 for hh in range(1, k) if sstar - 4 <= 8 * hh + 1 < sstar + 4) == 1, "k=%d: h unique" % k)
        if 19 <= k <= 43:
            check(n == 18 * k - 242, "k=%d: n = 18k-242" % k)
        if k >= 44 and n is not None:
            d = Fraction(7 * n - 2 * k * k - 10 * k, 7)
            worst = d if worst is None or d < worst else worst
    check(worst == Fraction(-404, 7), "smallest n - (2k^2+10k)/7 is %s, not -404/7" % worst)
    for k in range(1, 16):
        check(7 * (2 * k - 2) >= 2 * k * k + 10 * k - 404, "interval bound k=%d" % k)
    check(fm.theta(18) == Fraction(424, 7) and 92 > fm.theta(18), "theta(18)")
    print("Corollary 2 checked for k = 1..%d; smallest n - (2k^2+10k)/7 for k >= 44: %s" % (KMAX, worst))
    check_P6(FAIL)
    print("P_6 conditions and the bases for k = 16, 17, 18 checked")

    # Remark 10
    count = 0
    for k in range(43, KMAX + 1, 28):
        sstar = Fraction(2 * k + 5, 7)
        vals = {}
        for h in range(1, k):
            s = 8 * h + 1
            q = k - 2 * s - 1
            if q >= 0:
                vals[s] = 4 * (8 * h * h + 16 * h + 1) + 2 * s * q
                check(Fraction(vals[s]) == fm.n_G(s, k), "Remark 10 k=%d s=%d: count" % (k, s))
        best = max(vals.values())
        check(best == fm.theta(k), "Remark 10 k=%d: best G member %d != theta" % (k, best))
        eq = sorted(s for s, v in vals.items() if v == fm.theta(k))
        want = sorted(s for s in (sstar - 4, sstar + 4) if s in vals)
        check(eq == want, "Remark 10 k=%d: equality at %s, expected %s" % (k, eq, want))
        fv = [4 * (8 * h * h + 20 * h + 9) + 2 * (8 * h + 5) * (k - 16 * h - 11)
              for h in range(1, k) if k - 16 * h - 11 >= 0]
        for v in fv:
            check(7 * v <= 2 * k * k + 6 * k - 6, "Remark 10 k=%d: F above its bound" % k)
        if k >= 100:
            check(Fraction(2 * k * k + 6 * k - 6, 7) < fm.theta(k), "Remark 10 k=%d: F bound" % k)
        count += 1
    check(Fraction(2 * 99 * 99 + 6 * 99 - 6, 7) - fm.theta(99) == Fraction(2, 7), "F bound at k = 99")
    check(fm.member("G", 1, 24)[1] * 2 == 532 and fm.member("G", 2, 8)[1] * 2 == 532 and
          len(fm.member("G", 1, 24)[0]) == len(fm.member("G", 2, 8)[0]) == 43, "k = 43 example")
    print("Remark 10 checked for %d values of k = 15 (mod 28), 43 <= k <= %d" % (count, KMAX))

    # negative controls
    rejected = 0
    sink = []
    bad = dict(SMALL)
    bad[17] = [x if x != 44 else 45 for x in SMALL[17]]
    check_k(17, sink, small=bad)
    rejected += bool(sink)
    print("control printed base k=17 with 44 -> 45: %s" % ("rejected" if sink else "ACCEPTED"))
    sink = []
    for k in range(44, 400):
        check_k(k, sink, h_rule=lambda kk: choose_h(kk) + 1)
    rejected += bool(sink)
    print("control h one too large: %s" % ("rejected" if sink else "ACCEPTED"))
    sink = []
    for k in range(1, 200):
        check_k(k, sink, const=-403)
    rejected += bool(sink)
    print("control constant -403: %s" % ("rejected" if sink else "ACCEPTED"))
    check(rejected == 3, "a negative control was accepted")
    return fm.finish("check_corollary", FAIL, "k = 1..%d, %d negative controls rejected" % (KMAX, rejected))


if __name__ == "__main__":
    sys.exit(main())
