"""Published values typed in as data, with their sources.

R_EXACT[k] is r(k), the largest range of a restricted additive 2-basis with k
elements (the element 0 counted), for 2 <= k <= 48. Source: OEIS A006638,
whose j-th term is r(j+1); the values come from the exhaustive searches of
J. Kohonen, J. Integer Seq. 17 (2014), Article 14.6.8 (k <= 42) and
arXiv:1503.03416 (k <= 48). r(1) = 0 (the set {0}) is added by hand.

CR_TABLE3 lists the rows of Table 3 ("Best n_2(A_k) for the symmetric bases")
of M. F. Challis and J. P. Robinson, J. Integer Seq. 13 (2010), Article 10.2.3:
(stride s, preamble top a_s, first k', last k' or None for an open range,
c1, c0), meaning range n = c1*k' - c0, where k' = k - 1 is the number of
nonzero elements.
"""

R_EXACT = {
    1: 0, 2: 2, 3: 4, 4: 8, 5: 12, 6: 16, 7: 20, 8: 26, 9: 32, 10: 40,
    11: 44, 12: 54, 13: 64, 14: 72, 15: 80, 16: 92, 17: 104, 18: 116, 19: 128, 20: 140,
    21: 152, 22: 164, 23: 180, 24: 196, 25: 212, 26: 228, 27: 244, 28: 262, 29: 280, 30: 298,
    31: 316, 32: 338, 33: 360, 34: 382, 35: 404, 36: 426, 37: 448, 38: 470, 39: 492, 40: 514,
    41: 536, 42: 562, 43: 588, 44: 614, 45: 644, 46: 674, 47: 704, 48: 734,
}

CR_TABLE3 = [
    (11, 35, 30, 40, 22, 344),
    (13, 43, 40, 43, 26, 504),
    (15, 56, 43, 52, 30, 676),
    (16, 61, 52, 56, 32, 780),
    (17, 66, 56, 58, 34, 892),
    (19, 80, 58, 62, 38, 1124),
    (20, 88, 62, 67, 40, 1248),
    (22, 105, 67, 80, 44, 1516),
    (24, 117, 80, 82, 48, 1836),
    (26, 135, 82, None, 52, 2164),
]
