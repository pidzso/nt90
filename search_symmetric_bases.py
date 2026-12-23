"""Exhaustive search for the largest range of a symmetric 2-basis with k elements, compared with r(k).

A symmetric set B with max B = m is determined by L = B n [0, m/2], and
B + B = [0, 2m] holds iff every y in [0, m] lies in L + L or m - y lies in
L - L (Lemma 4 and B = m - B). For each k the program tries every m from an
upper bound downwards and searches L by depth-first search: the elements of L
are added in increasing order, and the next element is at most the least
integer y not yet covered, since a larger element cannot cover y. A counting
bound prunes the search: adding an element to a set of t elements covers at
most 2t + 1 new integers. The first m for which a set exists is the maximum,
so the program finds n_s(k) = 2m, the largest range of a symmetric basis with
k elements, and compares it with r(k) of data_tables.py (r(k) >= n_s(k); for
k <= 48 equality is known).
The upper bound used for m is the elementary one: B + B = [0, 2m] needs
2m + 1 <= k(k+1)/2 sums.
Usage: search_symmetric_bases.py [KMAX]   (default KMAX = 28)
Negative control: the search must find no symmetric basis with k elements
and range r(k) + 2 for the small k.
Exit code 0 iff every maximum equals r(k) and the control finds nothing.
"""
import sys
import time

sys.dont_write_bytecode = True
import families as fm  # noqa: E402
from data_tables import R_EXACT  # noqa: E402

FAIL = []


def popcount(x):
    return bin(x).count("1")


def exists(k, m):
    """Is there a symmetric set with k elements, max m, and B + B = [0, 2m]? Returns L or None."""
    full = (1 << (m + 1)) - 1
    if k % 2 == 1:
        if m % 2 == 1:
            return None
        t, middle = (k + 1) // 2, m // 2   # L contains m/2 as its largest element
    else:
        t, middle = k // 2, None
    if k == 1:
        return [0] if m == 0 else None
    half = m // 2
    top = half if middle is None else half - 1
    if middle is None and m % 2 == 0:
        top = half - 1                    # m/2 not in B when k is even

    def add(cov, lmask, x):
        cov |= ((lmask | (1 << x)) << x) | (lmask << (m - x))
        return cov & full, lmask | (1 << x)

    found = []

    def dfs(cov, lmask, last, size, chosen):
        remaining = t - size
        if middle is not None and remaining == 1:
            c2, _ = add(cov, lmask, middle)
            if c2 == full:
                found.append(chosen + [middle])
                return True
            return False
        if remaining == 0:
            if cov == full:
                found.append(list(chosen))
                return True
            return False
        missing = m + 1 - popcount(cov)
        if missing > remaining * (2 * size + remaining):
            return False
        u = ((~cov) & (cov + 1)).bit_length() - 1
        hi = min(u, top)
        for x in range(hi, last, -1):
            c2, l2 = add(cov, lmask, x)
            if dfs(c2, l2, x, size + 1, chosen + [x]):
                return True
        return False

    cov0, l0 = add(0, 0, 0)
    cov0 |= 1 << m                        # m = 0 + m
    dfs(cov0, l0, 0, 1, [0])
    return found[0] if found else None


def max_range(k):
    mmax = (k * (k + 1) // 2 - 1) // 2
    for m in range(mmax, -1, -1):
        L = exists(k, m)
        if L is not None:
            B = set(L) | {m - x for x in L}
            return 2 * m, sorted(B)
    return None, None


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 28
    total = time.time()
    print("k  n_s(k)  r(k)  seconds  a symmetric basis attaining n_s(k)")
    for k in range(1, kmax + 1):
        t0 = time.time()
        n, B = max_range(k)
        dt = time.time() - t0
        ok = n == R_EXACT[k] and len(B) == k and fm.is_symmetric(B) and fm.sumset_is_interval(B, n)
        if not ok:
            FAIL.append(k)
        print("%2d %5s %5d %8.2f  %s%s" % (k, n, R_EXACT[k], dt, B, "" if ok else "   MISMATCH"))
        sys.stdout.flush()
    rejected = 0
    ctrl = [k for k in range(2, 13) if exists(k, R_EXACT[k] // 2 + 1) is not None]
    if ctrl:
        FAIL.append("control")
        print("control: a symmetric basis with range r(k)+2 was found for k =", ctrl)
    else:
        rejected = 1
        print("control: no symmetric basis with range r(k)+2 for k = 2..12 (rejected)")
    print("total time %.1f s" % (time.time() - total))
    return fm.finish("search_symmetric_bases", FAIL,
                     "n_s(k) = r(k) for k = 1..%d, %d negative control rejected" % (kmax, rejected))


if __name__ == "__main__":
    sys.exit(main())
