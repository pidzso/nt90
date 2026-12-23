"""Figure 1: the coordinates of the preamble P_G(2) in the column/level plane.

P_G(2) is built from the formulas of the paper (s = 17, A = 65). The element
c + l*s is drawn at (c, l); the open circles are the points strictly below the
profile. The program prints the coordinates and the TikZ commands for the
dots, the circles and the two tents, and checks that
  - P_G(2) equals the set printed in the caption of Figure 1;
  - the filled dots and open circles drawn in the figure (typed below from
    the TikZ code of the paper) are exactly these points;
  - the tents pass through alpha_i, beta_i (first tent) and gamma_i, delta_i
    (second tent).
Negative control: a set with one element moved must be rejected.
Exit code 0 iff every check passes and the control is rejected.
"""
import sys

sys.dont_write_bytecode = True
import families as fm  # noqa: E402

FAIL = []
CAPTION = [0, 1, 2, 3, 7, 8, 9, 10, 11, 16, 21, 23, 29, 32, 39, 47, 48, 65]
DRAWN_DOTS = {(0, 0), (1, 0), (2, 0), (3, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (16, 0), (4, 1),
              (6, 1), (12, 1), (15, 1), (5, 2), (13, 2), (14, 2), (14, 3)}
DRAWN_CIRCLES = {(4, 0), (5, 0), (5, 1), (6, 0), (12, 0), (13, 0), (13, 1), (14, 0), (14, 1), (15, 0)}
DRAWN_TENTS = [[(3, 0), (4, 1), (5, 2)], [(7, 0), (6, 1), (5, 2)], [(11, 0), (12, 1), (13, 2)],
               [(16, 0), (15, 1), (14, 2)]]


def points(P, s):
    dots = {(p % s, p // s) for p in P}
    circles = set()
    for c in range(s):
        col = [p for p in P if p % s == c]
        if col:
            circles |= {(c, l) for l in range(min(col) // s)}
    return dots, circles


def check_figure(P, s, pcs, sink):
    dots, circles = points(P, s)
    ok = sorted(P) == CAPTION and dots == DRAWN_DOTS and circles == DRAWN_CIRCLES
    tents = [[(x % s, x // s) for x in pcs[name]] for name in ("alpha", "beta", "gamma", "delta")]
    ok = ok and tents == DRAWN_TENTS
    if not ok:
        sink.append("figure")
    return dots, circles, tents


def main():
    s, A, pcs = fm.pieces_G(2)
    P = fm.preamble(pcs)
    dots, circles, tents = check_figure(P, s, pcs, FAIL)
    print("P_G(2) =", sorted(P), " s =", s, " A =", A)
    print("filled dots (column, level):", sorted(dots))
    print("open circles (column, level):", sorted(circles))
    for line in tents:
        print("\\draw[thick] " + " -- ".join("(%d,%d)" % pt for pt in line) + ";")
    for c, l in sorted(circles):
        print("\\draw[lo] (%d,%d) circle (2.2pt);" % (c, l))
    for c, l in sorted(dots, key=lambda pt: (pt[1], pt[0])):
        print("\\fill[el] (%d,%d) circle (2.6pt);" % (c, l))
    if FAIL:
        print("FAIL: the figure or its caption differs from P_G(2)")
    sink = []
    bad = (P - {pcs["gamma"][1]}) | {pcs["gamma"][1] + 1}
    check_figure(bad, s, pcs, sink)
    print("control gamma_1 moved by one: %s" % ("rejected" if sink else "ACCEPTED"))
    if not sink:
        FAIL.append("control")
    return fm.finish("figure_coordinates", FAIL, "Figure 1 matches P_G(2); 1 negative control rejected")


if __name__ == "__main__":
    sys.exit(main())
