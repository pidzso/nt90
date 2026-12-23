"""Shared definitions for the supplementary programs.

The sets are built from the formulas of the paper: the piece table of the
family G (Table 1, Section 3) and of the family F (Table 6, Appendix A).
Nothing here is checked; the programs check it.
"""
from fractions import Fraction


def pieces_G(h):
    """Pieces of the preamble P_G(h); returns (s, A, pieces)."""
    s = 8 * h + 1
    A = 8 * h * h + 16 * h + 1
    idx = range(h + 1)
    pieces = {
        "V1": list(range(0, 2 * h)),                      # [0, 2h-1]
        "V2": list(range(4 * h - 1, 6 * h)),              # [4h-1, 6h-1]
        "alpha": [2 * h - 1 + i * (s + 1) for i in idx],
        "beta": [4 * h - 1 + i * (s - 1) for i in idx],
        "gamma": [6 * h - 1 + i * (s + 1) for i in idx],
        "delta": [(i + 1) * (s - 1) for i in idx],
        "A": [A],
    }
    return s, A, pieces


def pieces_F(h):
    """Pieces of the preamble P_F(h); returns (s, A, pieces)."""
    s = 8 * h + 5
    A = 8 * h * h + 20 * h + 9
    idx = range(h + 1)
    pieces = {
        "V1": list(range(0, 2 * h + 2)),                  # [0, 2h+1]
        "V2": list(range(4 * h + 2, 6 * h + 5)),          # [4h+2, 6h+4]
        "alpha": [2 * h + 1 + i * (s + 1) for i in idx],
        "beta": [4 * h + 2 + i * (s - 1) for i in idx],
        "gamma": [6 * h + 4 + i * (s + 1) for i in idx],
        "delta": [(i + 1) * (s - 1) for i in idx],
        "A": [A],
    }
    return s, A, pieces


def pieces(fam, h):
    return pieces_G(h) if fam == "G" else pieces_F(h)


def preamble(pcs):
    out = set()
    for v in pcs.values():
        out |= set(v)
    return out


def stride_set(P, A, s, q):
    """B = P u {A + js : 0 <= j <= q} u (m - P), m = 2A + qs (equation (2))."""
    m = 2 * A + q * s
    B = set(P) | {A + j * s for j in range(q + 1)} | {m - p for p in P}
    return B, m


def member(fam, h, q):
    s, A, pcs = pieces(fam, h)
    return stride_set(preamble(pcs), A, s, q)


def profile_G(h, c):
    """lambda(c) of equation (3)."""
    if 0 <= c <= 2 * h - 1:
        return 0
    if 2 * h - 1 <= c <= 3 * h - 1:
        return c - 2 * h + 1
    if 3 * h - 1 <= c <= 4 * h - 1:
        return 4 * h - 1 - c
    if 4 * h - 1 <= c <= 6 * h - 1:
        return 0
    if 6 * h - 1 <= c <= 7 * h - 1:
        return c - 6 * h + 1
    if 7 * h <= c <= 8 * h:
        return 8 * h - c
    raise ValueError(c)


def profile_F(h, c):
    """The profile of P_F(h) as printed in Appendix A."""
    if 0 <= c <= 2 * h + 1:
        return 0
    if 2 * h + 1 <= c <= 3 * h + 1:
        return c - 2 * h - 1
    if 3 * h + 2 <= c <= 4 * h + 2:
        return 4 * h + 2 - c
    if 4 * h + 2 <= c <= 6 * h + 4:
        return 0
    if 6 * h + 4 <= c <= 7 * h + 4:
        return c - 6 * h - 4
    if 7 * h + 4 <= c <= 8 * h + 4:
        return 8 * h + 4 - c
    raise ValueError(c)


def sumset_mask(B):
    """Bit mask of B + B."""
    base = 0
    for b in B:
        base |= 1 << b
    out = 0
    for b in B:
        out |= base << b
    return out


def sumset_is_interval(B, n):
    """True iff B + B is exactly the interval [0, n]."""
    return sumset_mask(B) == (1 << (n + 1)) - 1


def range_of(B):
    """The largest n with [0, n] contained in B + B (the range n(B))."""
    S = sumset_mask(B)
    return ((~S) & (S + 1)).bit_length() - 2


def is_symmetric(B):
    m = max(B)
    return set(B) == {m - b for b in B}


def n_G(s, k):
    """Equation (4): the range of B_G with stride s and k elements."""
    return Fraction(-7, 2) * s * s + 2 * s * k + 5 * s - Fraction(7, 2)


def n_F(s, k):
    """Equation (6): the range of B_F with stride s and k elements."""
    return Fraction(-7, 2) * s * s + 2 * s * k + 3 * s - Fraction(3, 2)


def theta(k):
    """theta(k) = (2k^2 + 10k - 404)/7 of Corollary 2."""
    return Fraction(2 * k * k + 10 * k - 404, 7)


def finish(name, failures, summary):
    """Print the final line and return the exit code."""
    if failures:
        print("%s: FAIL (%d failed checks)" % (name, len(failures)))
        return 1
    print("%s: PASS (%s)" % (name, summary))
    return 0
