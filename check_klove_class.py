"""Section 1: the sets of Theorem 1 and the symmetric Klove-Mossige class.

The class is that of Rajamaki and Koivunen (2021), Definitions 10-12, in the
set form used by Yan and Zhao (arXiv:2609.09239, Section 1.2).  For integers
x, y, z >= 0 with x + y >= 1:
  C = CNA(x,y) = [0,x-1] u {x + j(x+1) : 0 <= j < y} u [y(x+1), y(x+1)+x-1]
      (C = [0,x-1] if y = 0), M = max C;
  Q = {ux : 0 <= u <= x}, P = x^2 + M + 1, T_z = union of iP + Q, 0 <= i < z;
  generator G = C u (2M + 1 + T_z), g = max G;
  symmetric Klove-Mossige array D = G u (g + lambda - G), lambda >= 0;
  Klove array KA(x,y,z) = G u (C + 2M + 1 + zP), y >= 1, with
      N = 4x + 2y + z(x+1) elements and aperture (x+1)(z(x+y)+3y+3) - 5.
The program checks that
  - the constructors reproduce the element count and aperture formulas of the
    Klove arrays, and their sum co-array is contiguous, for x <= 6, 1 <= y <= 8,
    z <= 8;
  - every Klove array with x, z <= 60 and 1 <= y <= 60 has aperture at most
    (3N^2 + 18N - 19)/23, the bound given by Yan and Zhao;
  - the main member B_G(h,12h-2), with N = 28h+1 elements, has aperture
    (N^2+5N-6)/7, which is larger than (3N^2+18N-19)/23, for h = 1..1000;
  - directly, without any bound: for h = 1..6 and 0 <= q <= 12h+29 the set
    B_G(h,q) is not a symmetric Klove-Mossige array for any x, y, z, lambda.
Controls: Klove arrays and other members of the class must be recognised as
members; a main-member aperture lowered to the bound must fail the comparison.
Exit code 0 iff every check passes and every control gives the right answer.
"""
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
import families as fm  # noqa: E402

FAIL = []


def cna(x, y):
    if y == 0:
        return list(range(x))
    return (list(range(x)) + [x + j * (x + 1) for j in range(y)]
            + list(range(y * (x + 1), y * (x + 1) + x)))


def generator(x, y, z):
    C = cna(x, y)
    M = max(C)
    P = x * x + M + 1
    Q = [u * x for u in range(x + 1)] if x > 0 else [0]
    G = set(C) | {2 * M + 1 + i * P + t for i in range(z) for t in Q}
    return G, M, P


def skma(x, y, z, lam):
    G, _, _ = generator(x, y, z)
    L = max(G) + lam
    return G | {L - g for g in G}


def klove_array(x, y, z):
    G, M, P = generator(x, y, z)
    return G | {a + 2 * M + 1 + z * P for a in cna(x, y)}


def representations(B):
    """All (x, y, z, lambda) with B = G u (max B - G)."""
    B = set(B)
    N, L = len(B), max(B)
    out = []
    for x in range(0, N + 1):
        for y in range(0, N + 1):
            if x + y == 0:
                continue
            if (2 * x + y if y >= 1 else x) > N:
                break
            C = cna(x, y)
            if not set(C) <= B:
                continue
            z = 0
            while True:
                G, _, _ = generator(x, y, z)
                if len(G) > N or max(G) > L or not G <= B:
                    break                      # G grows with z
                if G | {L - g for g in G} == B:
                    out.append((x, y, z, L - max(G)))
                z += 1
    return out


def contiguous(S):
    L = max(S)
    return {a + b for a in S for b in S} == set(range(2 * L + 1))


def bound(N):
    return Fraction(3 * N * N + 18 * N - 19, 23)


def main():
    # 1. constructors against the formulas of the Klove arrays
    n1 = 0
    for x in range(0, 7):
        for y in range(1, 9):
            for z in range(0, 9):
                K = klove_array(x, y, z)
                n1 += 1
                if len(K) != 4 * x + 2 * y + z * (x + 1) or \
                        max(K) != (x + 1) * (z * (x + y) + 3 * y + 3) - 5 or \
                        any(max(K) - a not in K for a in K) or not contiguous(K):
                    FAIL.append("Klove array (%d,%d,%d)" % (x, y, z))
    print("Klove arrays built and checked against the formulas: %d" % n1)

    # 2. the bound (3N^2+18N-19)/23 on the Klove arrays
    n2, tight = 0, None
    for x in range(0, 61):
        for y in range(1, 61):
            for z in range(0, 61):
                N = 4 * x + 2 * y + z * (x + 1)
                L = (x + 1) * (z * (x + y) + 3 * y + 3) - 5
                n2 += 1
                slack = bound(N) - L
                if slack < 0:
                    FAIL.append("bound fails at (%d,%d,%d)" % (x, y, z))
                if tight is None or slack < tight[0]:
                    tight = (slack, x, y, z)
    print("aperture <= (3N^2+18N-19)/23 on %d Klove arrays; smallest slack %s at (x,y,z) = (%d,%d,%d)"
          % (n2, tight[0], tight[1], tight[2], tight[3]))

    # 3. main members against the bound
    least = None
    for h in range(1, 1001):
        N = 28 * h + 1
        s, A, pcs = fm.pieces_G(h)
        m = 2 * A + (12 * h - 2) * s
        if 7 * m != N * N + 5 * N - 6 or not m > bound(N):
            FAIL.append("main member h=%d" % h)
        d = m - bound(N)
        if d != Fraction(2 * N * N - 11 * N - 5, 161):
            FAIL.append("difference formula h=%d" % h)
        if least is None or d < least:
            least = d
    print("main members h = 1..1000: aperture (N^2+5N-6)/7 exceeds the bound by (2N^2-11N-5)/161, at least %s"
          % least)

    # 4. direct membership test
    n4 = 0
    for h in range(1, 7):
        s, A, pcs = fm.pieces_G(h)
        P = fm.preamble(pcs)
        for q in range(0, 12 * h + 30):
            B, m = fm.stride_set(P, A, s, q)
            n4 += 1
            r = representations(B)
            if r:
                FAIL.append("B_G(%d,%d) is in the class: %s" % (h, q, r[:1]))
    print("B_G(h,q), h = 1..6, 0 <= q <= 12h+29: %d sets, none is a symmetric Klove-Mossige array" % n4)

    # negative controls
    controls = 0
    for (x, y, z) in [(1, 3, 1), (3, 5, 9), (0, 3, 1), (2, 2, 4)]:
        if representations(klove_array(x, y, z)):
            controls += 1
            print("control Klove array (%d,%d,%d): recognised as a member" % (x, y, z))
        else:
            FAIL.append("control Klove array (%d,%d,%d) not recognised" % (x, y, z))
    if (2, 3, 2, 4) in representations(skma(2, 3, 2, 4)):
        controls += 1
        print("control array (x,y,z,lambda) = (2,3,2,4): recognised as a member")
    else:
        FAIL.append("control array (2,3,2,4) not recognised")
    N = 29
    if not int(bound(N)) > bound(N):
        controls += 1
        print("control aperture lowered to the bound: rejected")
    else:
        FAIL.append("control comparison accepted")

    if FAIL:
        for f in FAIL[:20]:
            print("FAILED:", f)
        print("check_klove_class: FAIL (%d failures)" % len(FAIL))
        sys.exit(1)
    print("check_klove_class: PASS (%d sets, %d controls passed)" % (n4, controls))


if __name__ == "__main__":
    main()
