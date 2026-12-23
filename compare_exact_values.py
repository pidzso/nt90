"""Section 7: the exact maxima, the families, Table 4, Proposition 3, and the stride-table numbers.

Data (data_tables.py): r(k) for k <= 48 from OEIS A006638 (Kohonen's
searches), and the rows of Table 3 of Challis and Robinson (2010).
Checks:
  - for 19 <= k <= 48: the largest range of a member of B_G or B_F with k
    elements (from the counts n = 4A + 2sq) and every member attaining it;
    Table 4 as printed (typed below) agrees; the families are extremal exactly
    for 27 <= k <= 31; the differences r(k) - n stated in Section 7; the
    members of F are the best for 40 <= k <= 47, at k = 47 together with
    B_G(2,12);
  - Proposition 3: for 27 <= k <= 31, B_G(1,k-19) has range 18k-242 = r(k)
    and coincides with the stride-9 basis of Kohonen (2014, Table 3), whose
    first nine and last nine elements are typed below;
  - the stride-6, -8 and -9 bases of Kohonen (2014, Tables 2 and 3) are
    restricted with range r(k) on the stated ranges of k, their tops are
    floor((s^2+14s-7)/8), r(k) equals the count of equation (4) minus 1/2 for
    s = 6, 8, and the preambles for s = 6, 8 have one and three columns above
    level 0;
  - the Challis-Robinson rows: Table 5 of the paper (typed below) equals
    them shifted to k = k'+1; n = 2(k-1)s + 4a_s - 4s^2; for 32 <= k <= 42
    the best row equals r(k), and it agrees with r(k) up to k = 48; for
    32 <= k <= 83 it exceeds the best member of the families by 4 to 68;
    the preamble tops exceed (s^2+14s-7)/8 by 0 (s = 13) to 6.875 (s = 22);
    (n - 2k^2/7)/k lies between 1.36 and 1.78; at k = 32 the extremal stride
    is 11 with top 35 and (s^2+14s-7)/8 = 33.5 at s = 11.
With --bfile PATH, the typed r(k) are also compared with an OEIS b-file of
A006638 (lines "j a(j)").
Negative controls: a mutated value of r(k) and a mutated Table 4 entry must
each be rejected.
Exit code 0 iff every check passes and every control is rejected.
"""
import math
import sys

sys.dont_write_bytecode = True
from fractions import Fraction  # noqa: E402

import families as fm  # noqa: E402
from data_tables import CR_TABLE3, R_EXACT  # noqa: E402

FAIL = []

# Table 4 of the paper: k -> (r(k), family value, member)
TABLE4 = {
    19: (128, 100, "G(1,0)"), 20: (140, 118, "G(1,1)"), 21: (152, 136, "G(1,2)"), 22: (164, 154, "G(1,3)"),
    23: (180, 172, "G(1,4)"), 24: (196, 190, "G(1,5)"), 25: (212, 208, "G(1,6)"), 26: (228, 226, "G(1,7)"),
    27: (244, 244, "G(1,8)"), 28: (262, 262, "G(1,9)"), 29: (280, 280, "G(1,10)"), 30: (298, 298, "G(1,11)"),
    31: (316, 316, "G(1,12)"), 32: (338, 334, "G(1,13)"), 33: (360, 352, "G(1,14)"), 34: (382, 370, "G(1,15)"),
    35: (404, 388, "G(1,16)"), 36: (426, 406, "G(1,17)"), 37: (448, 424, "G(1,18)"), 38: (470, 442, "G(1,19)"),
    39: (492, 460, "G(1,20)"), 40: (514, 486, "F(1,13)"), 41: (536, 512, "F(1,14)"), 42: (562, 538, "F(1,15)"),
    43: (588, 564, "F(1,16)"), 44: (614, 590, "F(1,17)"), 45: (644, 616, "F(1,18)"), 46: (674, 642, "F(1,19)"),
    47: (704, 668, "F(1,20)"), 48: (734, 702, "G(2,13)"),
}

# Table 5 of the paper: s, a_s, first k, last k (None: open), constant of the range s*2(k-1) - constant
TABLE5 = [(11, 35, 31, 41, 344), (13, 43, 41, 44, 504), (15, 56, 44, 53, 676), (16, 61, 53, 57, 780),
          (17, 66, 57, 59, 892), (19, 80, 59, 63, 1124), (20, 88, 63, 68, 1248), (22, 105, 68, 81, 1516),
          (24, 117, 81, 83, 1836), (26, 135, 83, None, 2164)]

# Kohonen (2014), Table 3: the stride-9 bases of lengths 26..30 (k = 27..31)
KOHONEN_HEAD9 = [0, 1, 3, 4, 5, 8, 11, 15, 16]
KOHONEN_TAIL9 = {
    27: [106, 107, 111, 114, 117, 118, 119, 121, 122],
    28: [115, 116, 120, 123, 126, 127, 128, 130, 131],
    29: [124, 125, 129, 132, 135, 136, 137, 139, 140],
    30: [133, 134, 138, 141, 144, 145, 146, 148, 149],
    31: [142, 143, 147, 150, 153, 154, 155, 157, 158],
}
# Kohonen (2014), Tables 2 and 3: stride bases (preamble, stride, k-range)
KOHONEN_STRIDE = [
    ([0, 1, 3, 4, 5, 8, 14], 6, 15, 22),
    ([0, 1, 3, 4, 6, 10, 13, 15, 21], 8, 22, 27),
    ([0, 1, 3, 4, 5, 8, 11, 15, 16, 25], 9, 27, 31),
]


def check(cond, msg, sink=None):
    sink = FAIL if sink is None else sink
    if not cond:
        sink.append(msg)
        if sink is FAIL and len(FAIL) <= 20:
            print("FAIL:", msg)


def family_members(k):
    """Every member of B_G or B_F with k elements: list of (n, label)."""
    out = []
    for h in range(1, k):
        for fam, s, A, base in (("G", 8 * h + 1, 8 * h * h + 16 * h + 1, 16 * h + 3),
                                ("F", 8 * h + 5, 8 * h * h + 20 * h + 9, 16 * h + 11)):
            q = k - base
            if q >= 0:
                out.append((4 * A + 2 * s * q, "%s(%d,%d)" % (fam, h, q)))
    return out


def best_family(k):
    mem = family_members(k)
    if not mem:
        return None, []
    best = max(n for n, _ in mem)
    return best, sorted(lab for n, lab in mem if n == best)


def cr_best(k):
    kp = k - 1
    vals = [(c1 * kp - c0, s) for s, a, lo, hi, c1, c0 in CR_TABLE3 if lo <= kp and (hi is None or kp <= hi)]
    return max(vals) if vals else (None, None)


def check_table4(table, rex, sink):
    for k, (r, fv, lab) in table.items():
        best, labs = best_family(k)
        check(r == rex[k], "Table 4 k=%d: r(k) printed %d, data %d" % (k, r, rex[k]), sink)
        check(fv == best, "Table 4 k=%d: family value printed %d, computed %s" % (k, fv, best), sink)
        check(lab in labs, "Table 4 k=%d: member %s not among %s" % (k, lab, labs), sink)


def main():
    args = sys.argv[1:]
    if args[:1] == ["--bfile"] and len(args) == 2:
        with open(args[1], encoding="ascii") as fh:
            bfile = {}
            for line in fh:
                parts = line.split()
                if len(parts) == 2 and not line.startswith("#"):
                    bfile[int(parts[0])] = int(parts[1])
        same = all(bfile.get(k - 1) == v for k, v in R_EXACT.items() if k >= 2)
        check(same and len(bfile) >= 47, "typed r(k) differ from the b-file")
        print("typed r(k), k = 2..48, against the b-file (%d terms): %s" % (len(bfile), "equal" if same else "DIFFERENT"))
    elif args:
        print("usage: compare_exact_values.py [--bfile PATH]")
        return 2

    # Table 4 and its paragraph
    print("k  r(k)  family  members  difference")
    diff = {}
    for k in range(19, 49):
        best, labs = best_family(k)
        diff[k] = R_EXACT[k] - best
        print("%2d %4d %5d  %-18s %3d" % (k, R_EXACT[k], best, " ".join(labs), diff[k]))
    for k in range(1, 19):
        check(best_family(k)[0] is None, "a family member with k=%d < 19 elements" % k)
    check_table4(TABLE4, R_EXACT, FAIL)
    check([k for k in range(19, 49) if diff[k] == 0] == list(range(27, 32)), "extremal exactly for 27..31")
    check([diff[k] for k in range(19, 27)] == [28, 22, 16, 10, 8, 6, 4, 2], "differences for 19..26")
    check([diff[k] for k in range(32, 40)] == list(range(4, 33, 4)), "differences for 32..39")
    check(min(diff[k] for k in range(40, 49)) == 24 and max(diff[k] for k in range(40, 49)) == 36,
          "differences for 40..48")
    for k in range(40, 48):
        check(any(lab.startswith("F") for lab in best_family(k)[1]), "k=%d: F not best" % k)
    check(best_family(47)[1] == ["F(1,20)", "G(2,12)"], "k=47: tie of F(1,20) and G(2,12)")
    ties = [(k, best_family(k)[1]) for k in range(19, 49) if len(best_family(k)[1]) > 1]
    print("values of k <= 48 attained by more than one member:", ties)

    # Proposition 3
    for k in range(27, 32):
        B, m = fm.member("G", 1, k - 19)
        Bs = sorted(B)
        check(len(B) == k and 2 * m == 18 * k - 242 == R_EXACT[k], "Proposition 3 k=%d: range" % k)
        check(fm.sumset_is_interval(B, 2 * m), "Proposition 3 k=%d: B+B" % k)
        check(Bs[:9] == KOHONEN_HEAD9 and Bs[-9:] == KOHONEN_TAIL9[k], "Proposition 3 k=%d: head/tail" % k)
        mid = Bs[8:-8]
        check(all(b - a == 9 for a, b in zip(mid, mid[1:])), "Proposition 3 k=%d: progression" % k)
    check(sorted(fm.preamble(fm.pieces_G(1)[2])) == [0, 1, 3, 4, 5, 8, 11, 15, 16, 25], "P_G(1)")
    print("Proposition 3: B_G(1,k-19) = Kohonen's stride-9 basis with range r(k) for k = 27..31")

    # stride-6, -8, -9 bases of Kohonen
    for P, s, klo, khi in KOHONEN_STRIDE:
        A = max(P)
        check(A == math.floor(Fraction(s * s + 14 * s - 7, 8)), "s=%d: top" % s)
        above = {p % s for p in P if p >= s and p != A}
        check(len(above) == {6: 1, 8: 3, 9: 3}[s], "s=%d: columns above level 0" % s)
        for k in range(klo, khi + 1):
            B, m = fm.stride_set(set(P), A, s, k - 2 * len(P) + 1)
            check(len(B) == k and fm.sumset_is_interval(B, 2 * m) and 2 * m == R_EXACT[k],
                  "stride %d, k=%d: range %d vs r(k) %d" % (s, k, 2 * m, R_EXACT[k]))
            corr = Fraction(1, 2) if s in (6, 8) else 0
            check(R_EXACT[k] == fm.n_G(s, k) - corr, "stride %d, k=%d: count of equation (4)" % (s, k))
    print("stride-6, -8, -9 bases: ranges equal r(k); tops 14, 21, 25")

    # Challis-Robinson rows
    for s, a, lo, hi, c1, c0 in CR_TABLE3:
        check(c1 == 2 * s and c0 == 4 * s * s - 4 * a, "CR row s=%d: formula" % s)
    shifted = [(s, a, lo + 1, None if hi is None else hi + 1, c0) for s, a, lo, hi, c1, c0 in CR_TABLE3]
    check(shifted == TABLE5, "Table 5 of the paper differs from the Challis-Robinson rows")
    print("Challis-Robinson rows used, k = 32..83 (k = k'+1):")
    used = {}
    excess, lin = [], []
    for k in range(32, 84):
        v, s = cr_best(k)
        best, labs = best_family(k)
        excess.append(v - best)
        lin.append((Fraction(v) - Fraction(2 * k * k, 7)) / k)
        used.setdefault(s, []).append(k)
        if k <= 42:
            check(v == R_EXACT[k], "k=%d: CR value %d != r(k) %d" % (k, v, R_EXACT[k]))
        if k <= 48:
            check(v == R_EXACT[k], "k=%d: CR value disagrees with r(k)" % k)
    for s in sorted(used):
        print("  s=%d: best for k = %d..%d" % (s, min(used[s]), max(used[s])))
    print("excess over the families, k = 32..83: %d .. %d" % (min(excess), max(excess)))
    print("(n - 2k^2/7)/k, k = 32..83: %.3f .. %.3f ; 10/7 = %.3f" % (min(lin), max(lin), 10 / 7))
    check(min(excess) == 4 and max(excess) == 68, "excess 4..68")
    check(round(float(min(lin)), 2) == 1.36 and round(float(max(lin)), 2) == 1.78, "linear term 1.36..1.78")
    tops = [(Fraction(a) - Fraction(s * s + 14 * s - 7, 8), s) for s, a, lo, hi, c1, c0 in CR_TABLE3]
    for d, s in tops:
        print("  s=%d: a_s - (s^2+14s-7)/8 = %s" % (s, float(d)))
    check(len(tops) == 10 and min(tops) == (0, 13) and max(tops) == (Fraction(55, 8), 22), "preamble tops 0..6.875")
    check(cr_best(32)[1] == 11 and Fraction(11 * 11 + 14 * 11 - 7, 8) == Fraction(67, 2), "k = 32: stride 11, 33.5")

    # negative controls
    rejected = 0
    bad = dict(R_EXACT)
    bad[30] += 2
    sink = []
    check_table4(TABLE4, bad, sink)
    rejected += bool(sink)
    print("control r(30) + 2: %s" % ("rejected" if sink else "ACCEPTED"))
    badt = dict(TABLE4)
    badt[47] = (704, 668, "G(2,11)")
    sink = []
    check_table4(badt, R_EXACT, sink)
    rejected += bool(sink)
    print("control Table 4 member G(2,11) at k=47: %s" % ("rejected" if sink else "ACCEPTED"))
    check(rejected == 2, "a negative control was accepted")
    return fm.finish("compare_exact_values", FAIL, "Table 4, Proposition 3, Section 7 numbers; %d negative controls rejected"
                     % rejected)


if __name__ == "__main__":
    sys.exit(main())
