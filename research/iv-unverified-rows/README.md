# Checks of three complexity rows for Paper IV

These scripts were written to check, independently, three rows of the complexity table that the Paper IV outline listed as unverified. Each is a bounded test: it supports the hand proofs and replaces none of them. They use the Python standard library only (3.10 or later; run on 3.14).

| Row | Source of the hand proof | Script |
|---|---|---|
| One variable, weighted finiteness is PosSLP-complete | CR4 studies 7 and 8 on issue 660 | `check_cr48_compiler.py`, `check_cr48_bounds.py` |
| Two variables, weighted finiteness is in PSPACE | H4 pruning lemma (`research/balanced-wiring-complexity/balanced-wirings.tex`), CR4 study 6 | `check_h4_pruning.py` |
| Deciding the rank (caps two and three) | CR5 and `research/compositional-resources/CR5-compiler-verification.md` | rerun of `research/compositional-resources/cr5_public_compiler.py` at 7cfbd17c (stdout SHA-256 a05962e1bbdfbb2c…) |

## `check_cr48_compiler.py`

Random root-rule systems with zero or one variable (once on each side, at the same depth), compiled into the canonical stack representation of CR4 study 8. The script compares:

1. **Solvability of cyclic indexed words, three ways:** symbolic cyclic unification with occurs check; closed walks in the truncated ground support of height H; closed macro paths of the compiler over every stack with at most H frames.
2. **The macros:**
   - every macro on a canonical stack gives the canonical stack of the actual result, or fails exactly when the rule does not apply;
   - every completed macro on any stack, canonical or not, denotes an actual step;
   - following the micro graph edge by edge gives the same result as the macro function.
3. **Finiteness at weights just below and just above the threshold:** ρ(M_S) < 1 on the truncated ground support, by an exact M-matrix test (Bareiss) on each strongly connected component, against the type-shared stack-tree Schur pivot test on the micro graph (exact rationals).
4. **For small cases:** the expanded micro graph's spectral radius, by a floating-point Collatz–Wielandt bracket, against the Schur test.

Usage: `python3 -I -B check_cr48_compiler.py [mutation] [scale]`.

- The default (scale 1) runs 360 systems in about 20 s.
- `none 8` produced `check_cr48_compiler-output.txt`: 2,880 systems in about 140 s.

Negative controls: each of the mutations `noG`, `nocollapse`, `nobasepop` and `schur_noexcl` must end in an assertion failure, and each does.

- `noG` drops the sibling pairs from the dictionary.
- `nocollapse` drops the base collapse on push.
- `nobasepop` forbids pops from a base.
- `schur_noexcl` drops the base exclusion in the Schur recursion.

The first three are caught by the faithfulness test, the fourth by the finiteness comparison.

## `check_cr48_bounds.py`

1. **The single-query sign filter.**
   - The maps R_j(x) = (x/B_{j−1} + B_{j−1}/x)/2, with B_i = 2^(2^i), take [1, B_j] into [1, B_{j−1}] with the sign kept.
   - ⌈log₂ 4k⌉ + 1 Newton steps then give 1 ≤ |y| ≤ 1 + 1/(4k).
   - "All N_j > 0" holds exactly when Σ y_j > k − 1.
   - Also checked: the bound |2N − 1| ≤ B_{s+1} for an SLP with s gates.
2. **The lower bound.**
   - A signed SLP is split into A − B, layered with copy gates and normalised (q_0 = 1/2, q_{d+1} = q_d²/2) with complements. E = (1 − p_A) + p_B then satisfies E < 1 exactly when N > 0.
   - The nonnegative circuit for E is compiled into padded pending-gate root rules (one variable, same depth, size preserving, weights 1/2 and 1).
   - A memoised search over actual ground states sums the weights of all rule paths from the reset output back to the empty stack. The sum equals E exactly.

Output: `check_cr48_bounds-output.txt`.

## `check_h4_pruning.py`

For linear nonerasing root rules with at most two variables, it checks three properties:

- t → t′ implies prune(t) → prune(t′) by the same rule;
- no two disjoint forks survive pruning;
- |prune(t)| ≤ (1 + 2M)(h + 1)² + M.

Here M bounds the size of every rule side; a fork is a pair with two children of more than M nodes, and it is protected when another fork is disjoint from it. The negative control uses three variables, where commutation must fail somewhere; it fails 12,698 times.

Output: `check_h4_pruning-output.txt`.
