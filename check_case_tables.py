"""The case tables of the proofs replayed row by row, with coverage of the stated regions.

For h = 1..40, family G (Lemmas 7, 8, 9; Tables 2 and 3) and family F
(Appendix A; Tables 7 and 8 and the paragraph on condition (C2)):
  (C0) level 0 by the printed interval sums; every row of the level table:
       both summands are elements of the named pieces (index in [0, h], or
       the value in the named interval), and the sum is the target l*s + c;
       the targets cover [0, A-1];
  (C1) the regions T1, T2 equal the set of points strictly below the profile,
       computed from the set itself; every row of the table is an identity
       with indices in [0, h];
  (C2) the pairs (g, e) required by the points strictly above the profile,
       computed from the set itself, lie in the printed region; every printed
       difference is a difference of two elements of the named pieces, and
       the printed differences cover the printed region.
The hypotheses (C0)-(C2) of Lemma 6 are also checked directly on P.
Negative controls: three mutated cases (a wrong summand in row (c), a wrong
region bound in T1, a missing difference row in (C2)) and a perturbed
preamble must each be rejected.
Exit code 0 iff every check passes and every control is rejected.
"""
import sys

sys.dont_write_bytecode = True
import families as fm  # noqa: E402

FAIL = []


def check(cond, msg, sink):
    if not cond:
        sink.append(msg)
        if sink is FAIL and len(FAIL) <= 20:
            print("FAIL:", msg)


def elem(pcs, name, i):
    """Element of a piece; for V1, V2 the argument is the value itself."""
    if name in ("V1", "V2"):
        return i if i in pcs[name] else None
    if 0 <= i < len(pcs[name]):
        return pcs[name][i]
    return None


def below_profile(P, s, A):
    out = set()
    for c in range(s):
        low = min(p for p in P if p % s == c)
        out |= set(range(c, low, s))
    return out


def above_profile(P, s, A):
    out = set()
    for c in range(s):
        high = max(p for p in P if p % s == c)
        out |= set(range(high + s, A + 1, s))
    return out


def lemma6_conditions(P, A, s):
    if not all(any(p % s == c for p in P) for c in range(s)):
        return False
    PP = {a + b for a in P for b in P}
    PD = {a - b for a in P for b in P}
    c0 = all(x in PP for x in range(A))
    c1 = all(y + A in PP for y in below_profile(P, s, A))
    c2 = all(A - t in PD for t in above_profile(P, s, A))
    cols = all(any(p % s == c for p in P) for c in range(s))
    return cols and c0 and c1 and c2


# ------------------------------------------------------------------ family G
def rows_C0_G(h, mut):
    s = 8 * h + 1
    out = []
    for l in range(1, h + 2):
        def add(case, c, p1, i1, p2, i2):
            out.append((case, l, c, p1, i1, p2, i2))
        for c in range(0, 2 * h - 1 - l + 1):                               # (a)
            add("a", c, "delta", l - 1, "V1", c + l)
        for i in range(1, l - 1):                                            # (b)
            add("b", 2 * h - 1 - l + 2 * i, "alpha", i, "delta", l - 1 - i)
            add("b", 2 * h - 4 + l - 2 * i, "beta", i, "gamma", l - 1 - i)
        off = 2 * h + 2 - l if mut == "C0" else 2 * h + 3 - l
        for c in range(2 * h - 4 + l, 4 * h - 4 + l + 1):                    # (c)
            add("c", c, "gamma", l - 1, "V2", c + off)
        for c in range(4 * h - 1 - l, 6 * h - 1 - l + 1):                    # (d)
            add("d", c, "delta", l - 1, "V2", c + l)
        for i in range(1, l):                                                # (e)
            add("e", 6 * h - 2 - l + 2 * i, "alpha", i, "beta", l - i)
            add("e", 6 * h - 1 - l + 2 * i, "gamma", i, "delta", l - 1 - i)
        if l <= h:                                                           # (f)
            for c in range(6 * h - 2 + l, min(8 * h, 8 * h - 2 + l) + 1):
                add("f", c, "alpha", l, "V2", c - 2 * h + 1 - l)
        if l == 1:                                                           # (g)
            add("g", 8 * h, "delta", 1, "V1", 1)
        if l == h + 1:                                                       # (h)
            add("h", 7 * h - 1, "delta", h, "delta", 0)
    return s, out


def check_G(h, sink, mut=None, P_override=None):
    s, A, pcs = fm.pieces_G(h)
    P = fm.preamble(pcs) if P_override is None else P_override
    V1, V2 = set(pcs["V1"]), set(pcs["V2"])
    # (C0) level 0
    check({a + b for a in V1 for b in V1} == set(range(0, 4 * h - 1)), "G h=%d: V1+V1" % h, sink)
    check({a + b for a in V1 for b in V2} == set(range(4 * h - 1, 8 * h - 1)), "G h=%d: V1+V2" % h, sink)
    check({a + b for a in V2 for b in V2} == set(range(8 * h - 2, 12 * h - 1)), "G h=%d: V2+V2" % h, sink)
    covered = set(range(0, 8 * h + 1))
    _, rows = rows_C0_G(h, mut)
    for case, l, c, p1, i1, p2, i2 in rows:
        cmax = 8 * h if l <= h else 7 * h - 1
        if not 0 <= c <= cmax:
            continue  # only columns c in [0, 8h] ([0, 7h-1] for l = h+1) are needed
        a, b = elem(pcs, p1, i1), elem(pcs, p2, i2)
        ok = a is not None and b is not None and a in P and b in P and a + b == l * s + c
        check(ok, "G h=%d (C0) case (%s) l=%d c=%d" % (h, case, l, c), sink)
        if ok:
            covered.add(l * s + c)
    check(set(range(A)) <= covered, "G h=%d: (C0) rows do not cover [0, A-1]" % h, sink)
    # (C1)
    claimed = set()
    t1bound = (lambda u: h - abs(u)) if mut == "C1" else (lambda u: h - 1 - abs(u))
    for u in range(-(h - 1), h):
        for l in range(0, t1bound(u) + 1):
            y = 3 * h - 1 + u + l * s
            tgt = (l + h + 2) * s + 2 * h - 2 + u
            check(y + A == tgt, "G h=%d T1 target" % h, sink)
            if (l + h + u) % 2 == 1:
                a, b = elem(pcs, "alpha", (l + h + 1 + u) // 2), elem(pcs, "delta", (l + h + 1 - u) // 2)
            else:
                a, b = elem(pcs, "beta", (l + h - u) // 2), elem(pcs, "gamma", (l + h + 2 + u) // 2)
            check(a is not None and b is not None and a + b == tgt, "G h=%d (C1) T1 u=%d l=%d" % (h, u, l), sink)
            claimed.add(y)
    for u in range(1 - h, h + 1):
        lmax = h - 1 + u if u <= 0 else h - u
        for l in range(0, lmax + 1):
            y = 7 * h - 1 + u + l * s
            tgt = (l + h + 2) * s + 6 * h - 2 + u
            check(y + A == tgt, "G h=%d T2 target" % h, sink)
            if u >= 1 and l == h - u:
                a, b = elem(pcs, "delta", h), elem(pcs, "delta", h + 1 - u)
            elif (l + h + u) % 2 == 0:
                a, b = elem(pcs, "alpha", (l + h + 2 + u) // 2), elem(pcs, "beta", (l + h + 2 - u) // 2)
            else:
                a, b = elem(pcs, "gamma", (l + h + 1 + u) // 2), elem(pcs, "delta", (l + h + 1 - u) // 2)
            check(a is not None and b is not None and a + b == tgt, "G h=%d (C1) T2 u=%d l=%d" % (h, u, l), sink)
            claimed.add(y)
    check(claimed == below_profile(P, s, A), "G h=%d: T1 u T2 differs from the points below the profile" % h, sink)
    # (C2)
    diffs = set()

    def dif(x, y):
        check(x is not None and y is not None and x in P and y in P, "G h=%d (C2) difference of non-elements" % h, sink)
        if x is not None and y is not None:
            diffs.add(x - y)
    for v in V1:
        dif(v, 0)
    for e in range(2 * h, 6 * h):
        v2 = max(4 * h - 1, e)
        dif(elem(pcs, "V2", v2), elem(pcs, "V1", v2 - e))
    dif(pcs["beta"][1], pcs["gamma"][0])
    check(pcs["beta"][1] - pcs["gamma"][0] == 6 * h, "G h=%d: beta_1 - gamma_0 = 6h" % h, sink)
    for e in range(6 * h + 1, 8 * h + 1):
        dif(pcs["delta"][0], elem(pcs, "V1", 8 * h - e))
    for g in range(1, h + 1):
        for v in V1:
            dif(pcs["alpha"][g], v)
            dif(pcs["gamma"][g], v)
            dif(pcs["delta"][g], v)
        if mut != "C2":
            for v in V2:
                dif(pcs["delta"][g], v)
    for e in range(0, 8 * h + 1):
        check(e in diffs, "G h=%d (C2) g=0 e=%d not covered" % (h, e), sink)
    for g in range(1, h + 1):
        for e in list(range(g, 4 * h + 2 - g)) + list(range(4 * h + g, 8 * h - g + 1)):
            check(g * s + e in diffs, "G h=%d (C2) g=%d e=%d not covered" % (h, g, e), sink)
    for t in above_profile(P, s, A):
        g, e = divmod(A - t, s)
        if g >= 1:
            check(g + 1 <= e <= 4 * h + 1 - g or 4 * h + 1 + g <= e <= 8 * h - g,
                  "G h=%d (C2) required pair (%d,%d) outside the printed region" % (h, g, e), sink)
        check(A - t in diffs, "G h=%d (C2) t=%d not covered" % (h, t), sink)
    check(lemma6_conditions(P, A, s), "G h=%d: Lemma 6 hypotheses fail" % h, sink)


# ------------------------------------------------------------------ family F
def check_F(h, sink):
    s, A, pcs = fm.pieces_F(h)
    P = fm.preamble(pcs)
    V1, V2 = set(pcs["V1"]), set(pcs["V2"])
    check({a + b for a in V1 for b in V1} == set(range(0, 4 * h + 3)), "F h=%d: V1+V1" % h, sink)
    check({a + b for a in V1 for b in V2} == set(range(4 * h + 2, 8 * h + 6)), "F h=%d: V1+V2" % h, sink)
    covered = set(range(0, 8 * h + 5))
    for l in range(1, h + 2):
        cmax = 8 * h + 4 if l <= h else 7 * h + 3
        rows = []
        for c in range(0, 2 * h + 1 - l + 1):
            rows.append(("a", c, "delta", l - 1, "V1", c + l))
        for i in range(1, l):
            rows.append(("b", 2 * h + 1 - l + 2 * i, "alpha", i, "delta", l - 1 - i))
            rows.append(("b", 2 * h + l - 2 * i, "beta", i, "gamma", l - 1 - i))
        for c in range(2 * h + l, 4 * h + 2 + l + 1):
            rows.append(("c", c, "gamma", l - 1, "V2", c + 2 * h + 2 - l))
        for c in range(4 * h + 2 - l, 6 * h + 4 - l + 1):
            rows.append(("d", c, "delta", l - 1, "V2", c + l))
        for i in range(1, l):
            rows.append(("e", 6 * h + 3 - l + 2 * i, "alpha", i, "beta", l - i))
            rows.append(("e", 6 * h + 4 - l + 2 * i, "gamma", i, "delta", l - 1 - i))
        if l <= h:
            for c in range(6 * h + 3 + l, 8 * h + 5):
                rows.append(("f", c, "alpha", l, "V2", c - 2 * h - 1 - l))
        for case, c, p1, i1, p2, i2 in rows:
            if not 0 <= c <= cmax:
                continue
            a, b = elem(pcs, p1, i1), elem(pcs, p2, i2)
            ok = a is not None and b is not None and a + b == l * s + c
            check(ok, "F h=%d (C0) case (%s) l=%d c=%d" % (h, case, l, c), sink)
            if ok:
                covered.add(l * s + c)
    check(set(range(A)) <= covered, "F h=%d: (C0) rows do not cover [0, A-1]" % h, sink)
    claimed = set()
    for u in range(1 - h, h + 1):
        lmax = h - 1 + u if u <= 0 else h - u
        for l in range(0, lmax + 1):
            y = 3 * h + 1 + u + l * s
            tgt = (l + h + 2) * s + 2 * h + u
            check(y + A == tgt, "F h=%d T1 target" % h, sink)
            if (l + h + u) % 2 == 1:
                a, b = elem(pcs, "alpha", (l + h + 1 + u) // 2), elem(pcs, "delta", (l + h + 1 - u) // 2)
            else:
                a, b = elem(pcs, "beta", (l + h + 2 - u) // 2), elem(pcs, "gamma", (l + h + u) // 2)
            check(a is not None and b is not None and a + b == tgt, "F h=%d (C1) T1 u=%d l=%d" % (h, u, l), sink)
            claimed.add(y)
    for u in range(-(h - 1), h):
        for l in range(0, h - abs(u)):
            y = 7 * h + 4 + u + l * s
            tgt = (l + h + 2) * s + 6 * h + 3 + u
            check(y + A == tgt, "F h=%d T2 target" % h, sink)
            if (l + h + u) % 2 == 0:
                a, b = elem(pcs, "alpha", (l + h + 2 + u) // 2), elem(pcs, "beta", (l + h + 2 - u) // 2)
            else:
                a, b = elem(pcs, "gamma", (l + h + 1 + u) // 2), elem(pcs, "delta", (l + h + 1 - u) // 2)
            check(a is not None and b is not None and a + b == tgt, "F h=%d (C1) T2 u=%d l=%d" % (h, u, l), sink)
            claimed.add(y)
    check(claimed == below_profile(P, s, A), "F h=%d: T1 u T2 differs from the points below the profile" % h, sink)
    diffs = set(V1) | {a - b for a in V2 for b in V1} | {pcs["delta"][0] - v for v in V1}
    for g in range(1, h + 1):
        for v in V1:
            for nm in ("alpha", "beta", "gamma", "delta"):
                diffs.add(pcs[nm][g] - v)
    for e in range(0, 8 * h + 5):
        check(e in diffs, "F h=%d (C2) g=0 e=%d not covered" % (h, e), sink)
    for g in range(1, h + 1):
        for e in list(range(g, 4 * h + 3 - g)) + list(range(4 * h + 3 + g, 8 * h + 5 - g)):
            check(g * s + e in diffs, "F h=%d (C2) g=%d e=%d not covered" % (h, g, e), sink)
    for t in above_profile(P, s, A):
        g, e = divmod(A - t, s)
        if g >= 1:
            check(g <= e <= 4 * h + 2 - g or 4 * h + 3 + g <= e <= 8 * h + 4 - g,
                  "F h=%d (C2) required pair (%d,%d) outside the printed region" % (h, g, e), sink)
        check(A - t in diffs, "F h=%d (C2) t=%d not covered" % (h, t), sink)
    check(lemma6_conditions(P, A, s), "F h=%d: Lemma 6 hypotheses fail" % h, sink)


def main():
    HMAX = 40
    for h in range(1, HMAX + 1):
        check_G(h, FAIL)
        check_F(h, FAIL)
    print("case tables replayed for families G and F, h = 1..%d" % HMAX)
    controls = {
        "C0": "row (c) with summand v = c+2h+2-l",
        "C1": "region T1 with bound l <= h-|u|",
        "C2": "(C2) without the differences delta_g - V2",
    }
    rejected = 0
    for mut, text in controls.items():
        sink = []
        for h in range(1, 6):
            check_G(h, sink, mut=mut)
        if sink:
            rejected += 1
        else:
            check(False, "control %s (%s) was accepted" % (mut, text), FAIL)
        print("control %s (%s): %s" % (mut, text, "rejected" if sink else "ACCEPTED"))
    s, A, pcs = fm.pieces_G(3)
    bad = (fm.preamble(pcs) - {pcs["alpha"][2]}) | {pcs["alpha"][2] + s}
    ok = lemma6_conditions(bad, A, s)
    print("control perturbed preamble (alpha_2 moved up one level, h = 3): %s" % ("ACCEPTED" if ok else "rejected"))
    if ok:
        check(False, "control perturbed preamble was accepted", FAIL)
    else:
        rejected += 1
    return fm.finish("check_case_tables", FAIL, "h = 1..%d, %d negative controls rejected" % (HMAX, rejected))


if __name__ == "__main__":
    sys.exit(main())
