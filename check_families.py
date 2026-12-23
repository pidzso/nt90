"""Families G and F built from the formulas of the paper and checked by brute force.

For h = 1..20 and every progression parameter q = 0..30h, for both families:
  - the piece structure: |P| = s+1, min P = 0, max P = A, one element of
    P minus {A} in each column, A one level above the element of its column,
    the profile equal to the printed formula, the printed coincidences;
  - B = m - B, |B| = 2s + q + 1 (= 16h+3+q for G, 16h+11+q for F);
  - B + B = [0, 2m] by a bit-mask sumset;
  - the counts: n = 2m = 4A + 2sq equals the polynomial in s and k of
    equation (4) (G) or (6) (F), in both printed forms;
  - the main members: G with q = 12h-2 has k = 28h+1, n = 224h^2+56h =
    (2k^2+10k-12)/7; F with q = 12h+5 has k = 28h+16, n = 224h^2+280h+86 =
    (2k^2+6k-6)/7.
Negative controls: a member with one element removed, members built from
perturbed preambles and a wrong count formula must each be rejected.
Exit code 0 iff every check passes and every control is rejected.
"""
import sys

sys.dont_write_bytecode = True
from fractions import Fraction  # noqa: E402

import families as fm  # noqa: E402

FAIL = []


def check(cond, msg, sink=None):
    sink = FAIL if sink is None else sink
    if not cond:
        sink.append(msg)
        if sink is FAIL and len(FAIL) <= 20:
            print("FAIL:", msg)


def check_structure(fam, h, sink):
    s, A, pcs = fm.pieces(fam, h)
    P = fm.preamble(pcs)
    prof = fm.profile_G if fam == "G" else fm.profile_F
    cA = 7 * h if fam == "G" else 7 * h + 4
    if fam == "G":
        check(A == (h + 1) * s + 7 * h and 8 * A == s * s + 14 * s - 7, "%s h=%d: A" % (fam, h), sink)
        check(pcs["alpha"][h] == pcs["beta"][h] == h * s + 3 * h - 1, "G h=%d: apex" % h, sink)
    else:
        check(A == (h + 1) * s + 7 * h + 4 and 8 * A == s * s + 10 * s - 3, "%s h=%d: A" % (fam, h), sink)
        check(pcs["gamma"][h] == pcs["delta"][h] == h * s + 7 * h + 4, "F h=%d: apex" % h, sink)
    check(pcs["alpha"][0] in pcs["V1"] and pcs["beta"][0] in pcs["V2"] and pcs["gamma"][0] in pcs["V2"],
          "%s h=%d: coincidences at index 0" % (fam, h), sink)
    check(len(P) == s + 1 and min(P) == 0 and max(P) == A, "%s h=%d: |P|, min, max" % (fam, h), sink)
    for c in range(s):
        col = sorted(p for p in P if p % s == c)
        want = [c + prof(h, c) * s]
        if c == cA:
            want.append(want[0] + s)
        check(col == want, "%s h=%d: column %d is %s, expected %s" % (fam, h, c, col, want), sink)
    check(A % s == cA and A // s == h + 1, "%s h=%d: A in column c_A, level h+1" % (fam, h), sink)
    return s, A, P


def check_member(fam, h, s, A, P, q, sink, n_formula=None):
    B, m = fm.stride_set(P, A, s, q)
    k = len(B)
    n = 2 * m
    check(B == {m - b for b in B}, "%s h=%d q=%d: B = m - B" % (fam, h, q), sink)
    check(k == 2 * s + q + 1, "%s h=%d q=%d: |B| = 2s+q+1" % (fam, h, q), sink)
    check(k == (16 * h + 3 + q if fam == "G" else 16 * h + 11 + q), "%s h=%d q=%d: size formula" % (fam, h, q), sink)
    check(fm.sumset_is_interval(B, n), "%s h=%d q=%d: B+B = [0,2m]" % (fam, h, q), sink)
    check(n == 4 * A + 2 * s * q, "%s h=%d q=%d: n = 4A+2sq" % (fam, h, q), sink)
    if n_formula is None:
        n_formula = fm.n_G if fam == "G" else fm.n_F
    check(Fraction(n) == n_formula(s, k), "%s h=%d q=%d: count polynomial" % (fam, h, q), sink)
    if fam == "G":
        sq = Fraction((2 * k + 5) ** 2, 14) - Fraction(7, 2) - Fraction(7, 2) * (s - Fraction(2 * k + 5, 7)) ** 2
    else:
        sq = Fraction((2 * k + 3) ** 2, 14) - Fraction(3, 2) - Fraction(7, 2) * (s - Fraction(2 * k + 3, 7)) ** 2
    check(Fraction(n) == sq, "%s h=%d q=%d: completed square" % (fam, h, q), sink)
    if fam == "G" and q == 12 * h - 2:
        check(k == 28 * h + 1 and n == 224 * h * h + 56 * h and 7 * n == 2 * k * k + 10 * k - 12,
              "G h=%d: main member" % h, sink)
    if fam == "F" and q == 12 * h + 5:
        check(k == 28 * h + 16 and n == 224 * h * h + 280 * h + 86 and 7 * n == 2 * k * k + 6 * k - 6,
              "F h=%d: main member" % h, sink)


def main():
    HMAX = 20
    nsets = 0
    for fam in ("G", "F"):
        for h in range(1, HMAX + 1):
            s, A, P = check_structure(fam, h, FAIL)
            for q in range(0, 30 * h + 1):
                check_member(fam, h, s, A, P, q, FAIL)
                nsets += 1
    print("sets built and checked: %d (families G and F, h = 1..%d, q = 0..30h)" % (nsets, HMAX))

    # negative controls: each must produce at least one failure
    results = []
    s, A, pcs = fm.pieces_G(2)
    P = fm.preamble(pcs)
    B, m = fm.stride_set(P, A, s, 5)
    results.append(("B_G(2,5) minus {1}", not fm.sumset_is_interval(B - {1}, 2 * m)))
    bad = (P - {pcs["gamma"][1]}) | {pcs["gamma"][1] + 1}
    sink = []
    check_member("G", 2, s, A, bad, 5, sink)
    results.append(("B_G(2,5) with gamma_1 + 1", len(sink) > 0))
    sink = []
    check_member("G", 2, s, A, P, 5, sink, n_formula=lambda s_, k_: fm.n_G(s_, k_) + 2)
    results.append(("count polynomial + 2", len(sink) > 0))
    s, A, pcs = fm.pieces_F(1)
    bad = (fm.preamble(pcs) - {pcs["beta"][1]}) | {pcs["beta"][1] - 1}
    sink = []
    check_member("F", 1, s, A, bad, 3, sink)
    results.append(("B_F(1,3) with beta_1 - 1", len(sink) > 0))
    for name, rejected in results:
        print("control %s: %s" % (name, "rejected" if rejected else "ACCEPTED"))
        check(rejected, "control %s was accepted" % name)
    nrej = sum(1 for _, r in results if r)
    return fm.finish("check_families", FAIL, "%d sets, %d negative controls rejected" % (nsets, nrej))


if __name__ == "__main__":
    sys.exit(main())
