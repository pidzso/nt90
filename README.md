# Supplementary programs for "Symmetric additive 2-bases with range (2/7)k^2"

This folder holds the paper (`nt90.tex`, `nt90.pdf`), its supplementary programs and, in `lean/`, a Lean 4 formalization of Theorem 1 and Corollary 2. The package checks the computational statements of the paper and checks the statements proved by hand on many instances. The proofs in the paper do not use these programs. Statement, table, figure and equation numbers refer to the paper.

Requirements: Python 3.8 or later, standard library only; nothing to install. Run every command from this folder. The programs write nothing to disk.

Each program prints its results and ends with one line, either "<name>: PASS (...)" with exit code 0, or "<name>: FAIL (...)" with exit code 1. Each program also runs controls: mutated sets or cases that a correct check must reject (in check_klove_class.py also known members of the Klove-Mossige class that the membership test must recognise); the program fails if a control gives the wrong answer.

Files: families.py holds the definitions shared by the programs (the pieces of P_G(h) and P_F(h) from Tables 1 and 6, the stride sets of equation (2), sumsets as bit masks, the counts of equations (4) and (6)). data_tables.py holds published values typed in as data, with their sources: r(k) for k <= 48 from OEIS A006638 (Kohonen's exhaustive searches) and the rows of Table 3 of Challis and Robinson (2010), which are also Table 5 of the paper.

| Statement | Command | What it checks | Expected final line | Run time |
|---|---|---|---|---|
| Theorem 1, Proposition 11, equations (4), (6) | `python check_families.py` | B_G(h,q) and B_F(h,q) built from the formulas for h = 1..20 and q = 0..30h (12640 sets): piece structure and profile, B = m - B, size 2s+q+1, B+B = [0,2m] by brute force, n = 4A+2sq and both forms of the count polynomial, the main members | `check_families: PASS (12640 sets, 4 negative controls rejected)` | about 30 s |
| Lemmas 7, 8, 9 (Tables 2, 3), Appendix A (Tables 7, 8) | `python check_case_tables.py` | for h = 1..40 every row of the case tables: summands in the named pieces with indices in [0,h], the identity, coverage of [0,A-1]; regions T1, T2 equal to the points below the profile; the (C2) pairs required by the set lie in the printed region and are covered; the hypotheses of Lemma 6 directly | `check_case_tables: PASS (h = 1..40, 4 negative controls rejected)` | about 5 s |
| Corollary 2, Remark 10 | `python check_corollary.py` | the set of the proof for every k = 1..2000 (B_G(1,k-19) for 19 <= k <= 43, the general construction for k >= 44): size, symmetry, B+B = [0,n] by brute force, 7n >= 2k^2+10k-404; the choice of h for every k >= 25; the smallest value of n - (2k^2+10k)/7 over 44 <= k <= 2000 is -404/7; the conditions for P_6 and the printed bases for k = 16, 17, 18; for k = 15 mod 28 up to 2000 the best member of B_G has n = theta(k) = (2k^2+10k-404)/7, attained exactly at s = s* +- 4, with s* = (2k+5)/7, and B_F stays below theta(k) for k >= 100 | `check_corollary: PASS (k = 1..2000, 3 negative controls rejected)` | about 70 s |
| Proposition 3, Table 4, Table 5, Section 7 | `python compare_exact_values.py` | Table 4 against r(k) and the computed family values, with every member attaining the best value; the differences stated in Section 7; Proposition 3 against Kohonen's stride-9 bases; the stride-6, -8, -9 bases; the Challis-Robinson rows: agreement with r(k) for k <= 48, excess 4..68 over the families for 32 <= k <= 83, preamble tops 0..6.875 above (s^2+14s-7)/8, linear term 1.36..1.78 | `compare_exact_values: PASS (Table 4, Proposition 3, Section 7 numbers; 2 negative controls rejected)` | under 1 s |
| r(k) data | `python compare_exact_values.py --bfile b006638.txt` | as above, and the typed r(k) against the OEIS b-file of A006638 (download it from https://oeis.org/A006638/b006638.txt into this folder first) | `compare_exact_values: PASS (Table 4, Proposition 3, Section 7 numbers; 2 negative controls rejected)` | under 1 s |
| Section 7 (symmetric maxima) | `python search_symmetric_bases.py 28` | exhaustive search for the largest range n_s(k) of a symmetric basis with k elements, k = 1..28, compared with r(k) | `search_symmetric_bases: PASS (n_s(k) = r(k) for k = 1..28, 1 negative control rejected)` | about 3 min |
| Section 1 (Yan and Zhao) | `python check_klove_class.py` | the Klove arrays of the symmetric Klove-Mossige class built for x <= 6, 1 <= y <= 8, z <= 8 against their element count and aperture formulas and a contiguous sum co-array; the aperture bound (3N^2+18N-19)/23 on every Klove array with x, z <= 60 and 1 <= y <= 60; the main members B_G(h,12h-2) above that bound for h = 1..1000; directly, B_G(h,q) for h = 1..6 and 0 <= q <= 12h+29 is not a member of the class | `check_klove_class: PASS (432 sets, 6 controls passed)` | about 20 s |
| Figure 1 | `python figure_coordinates.py` | the coordinates and TikZ commands of Figure 1 from the formulas; the caption set, the drawn dots, circles and tents equal P_G(2), its points below the profile and its progressions | `figure_coordinates: PASS (Figure 1 matches P_G(2); 1 negative control rejected)` | under 1 s |

Run times were measured on a laptop with one core in use. The search program accepts a larger KMAX as its argument; the time for each k grows by a factor of about five to six for every two units of k (from k = 23 on, an odd k takes longer than the next even k).

The search uses only the elementary bound 2m+1 <= k(k+1)/2 for the largest element m. It describes a symmetric set B with largest element m by its lower half L, adds the elements of L in increasing order, never adds an element larger than the least integer not yet covered, and prunes by counting how many integers the remaining elements can still cover.

## Lean formalization

The folder `lean/` holds `NT90.lean` (one file, namespace `NT90`) and the project files `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`. Versions: Lean 4.36.0 (`leanprover/lean4:v4.36.0`) and Mathlib at tag `v4.36.0` (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). To check the file, run `lake exe cache get` and `lake build` in `lean/`, or `lake env lean NT90.lean` inside any project that has this Mathlib built. The expected output is one `#print axioms` line for each of the four theorems below, each listing only `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit`, `axiom` or `native_decide`. Checking takes about one minute.

What is formalized. All variables are integers; `P h` is the preamble P_G(h) of equation (1) as a finite set, `A h = 8h^2+16h+1`, `m h q = 2A+q(8h+1)` and `B h q = P ∪ {A+j(8h+1) : 0 <= j <= q} ∪ (m - P)`; the stride s is written out as `8h+1`, so that s+1 and s-1 appear as `8h+2` and `8h`.

| Lean theorem | Statement |
|---|---|
| `theorem1` | Theorem 1 for every h >= 1 and q >= 0: 0 and m lie in B, B lies in [0,m] (so max B = m), x is in B if and only if m - x is in B, B has 16h+3+q elements, and B + B = [0,2m] as finite sets |
| `theorem1_sums` | the same sumset statement in elementwise form: every integer x with 0 <= x <= 2m is a + b with a, b in B |
| `main_member` | for q = 12h-2: 28h+1 elements, 2m = 224h^2+56h, and 7(2m) = 2k^2+10k-12 with k = 28h+1 |
| `corollary2` | Corollary 2: for every integer k >= 1 there are a finite set S of k integers and integers M, n with 0 and M in S, S in [0,M], S = M - S, S + S = [0,n] and 7n >= 2k^2+10k-404 |

The proof of `theorem1` follows the paper. `C0_level` and `C0` are Lemma 7, with one case for each sum of level 0 and each row (a)-(h) of Table 2; `C1_T1`, `C1_T2` and `C1` are Lemma 8 with the five rows of Table 3; `C2_cover` and `C2` are Lemma 9; `lam`, `prof_mem` and `mem_P_iff_prof` are the profile (3) and the statement that P consists of A and one element in each column; `cover_low` and `B_add_B` are Lemmas 6 and 4 for this preamble; `card_P` and `card_B` are the counts of Section 3 and Lemma 5. Lemma 6 is not stated for a general preamble: its four cases are carried out for P_G(h), with the profile in place of p_- and p_+. The proof of `corollary2` uses the four constructions of the paper, the interval for k <= 15, the stride-6 sets for 16 <= k <= 18 (their properties are decided by evaluation), B_G(1,k-19) for 19 <= k <= 43 and B_G(h,q) with h = floor((2k+25)/56) for k >= 44; the paper uses the last construction from k = 25 on.

What is not formalized: Proposition 3, Proposition 11 (the family F) with Appendix A, Remark 10, the comparison of Section 7, and the statements of Section 8.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The paper is not covered by it.
