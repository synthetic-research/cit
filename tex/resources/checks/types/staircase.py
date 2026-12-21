# Cover numbers of the staircases and of the other relations with nested rows
# of Section 8 (Theorem types:thm-ferrers):
#   T_n = {(i, j) : 1 <= i, j <= n, i + j >= n + 1}.
# Exact search, no floating point.  Run: python3 -I -B staircase.py
#
# A set S of pairs of a relation E is feasible when no pair (i, j) of S has
# both a row-blocker (a pair (i', j') of S with i' != i and (i', j) in E) and
# a column-blocker (a pair (i', j') of S with j' != j and (i, j') in E).
# Every subset of a feasible set is feasible, so E is covered by k feasible
# sets exactly when its pairs can be divided into k parts that are all
# feasible.  The script decides this by a complete backtracking search (a pair
# opens a new part only as the least unused one, so each division is met once
# up to the order of the parts), and checks:
#  - the n rows of T_n are feasible, so cov(T_n) <= n;
#  - no division of T_n into n - 1 feasible parts exists, for 3 <= n <= 7,
#    so cov(T_n) = n;
#  - R_nn, the pairs of E in the rows N(d_n) and the columns N(c_n), is T_n
#    itself, so lb(T_n) = 2 + max cov(R_ij) = 2 + cov(T_n) = n + 2;
#  - for 3 <= n <= 5, a second count from the definitions: all feasible sets
#    (grown one pair at a time, as subsets of feasible sets are feasible), the
#    maximal ones, and that no n - 1 maximal feasible sets cover T_n;
#  - for every relation with nested rows within six rows and six columns,
#    E = {(i, j) : j <= lambda_i} with 6 >= lambda_1 >= ... >= lambda_m >= 1
#    and m <= 6 (923 relations), the formula of the theorem: E is the union
#    of f := min_r (r + lambda_{r+1}) feasible sets (the r longest rows and
#    the pairs of the other rows, column by column, for a best r) and of no
#    f - 1; and R_1j = E for the full row 1 and a full column j, so that
#    lb(E) = 2 + f.
# A failed comparison stops the script with an AssertionError.
import sys
from itertools import combinations


def staircase(n):
    return [(i, j) for i in range(1, n + 1) for j in range(1, n + 1)
            if i + j >= n + 1]


def blockers(E):
    """Bit masks rb[e], cb[e]: the pairs of E that would be a row-blocker,
    or a column-blocker, of e in any set holding them."""
    Nc, Nd = {}, {}
    for (i, j) in E:
        Nc.setdefault(i, set()).add(j)
        Nd.setdefault(j, set()).add(i)
    idx = {e: k for k, e in enumerate(E)}
    rb, cb = [], []
    for (i, j) in E:
        r = c = 0
        for (i2, j2) in E:
            if i2 != i and i2 in Nd[j]:
                r |= 1 << idx[(i2, j2)]
            if j2 != j and j2 in Nc[i]:
                c |= 1 << idx[(i2, j2)]
        rb.append(r)
        cb.append(c)
    return rb, cb, Nc, Nd


def feasible_mask(S, rb, cb):
    k = 0
    T = S
    while T:
        if T & 1 and (rb[k] & S) and (cb[k] & S):
            return False
        T >>= 1
        k += 1
    return True


def divisible(E, parts):
    """Can the pairs of E be divided into `parts` feasible sets?"""
    m = len(E)
    rb, cb, _, _ = blockers(E)
    touch = [[e for e in range(m) if (rb[e] >> p) & 1 or (cb[e] >> p) & 1]
             for p in range(m)]

    def fits(S, p):
        T = S | (1 << p)
        if (rb[p] & T) and (cb[p] & T):
            return False
        for e in touch[p]:
            if (T >> e) & 1 and (rb[e] & T) and (cb[e] & T):
                return False
        return True

    side = [0] * parts
    where = [-1] * m
    nodes = [0]

    def rec(done, used):
        nodes[0] += 1
        if done == m:
            return True
        # the unplaced pair with the fewest parts open to it
        best, best_opts = -1, None
        for p in range(m):
            if where[p] >= 0:
                continue
            opts = [t for t in range(min(used + 1, parts)) if fits(side[t], p)]
            if best_opts is None or len(opts) < len(best_opts):
                best, best_opts = p, opts
                if not opts:
                    return False
        for t in best_opts:
            side[t] |= 1 << best
            where[best] = t
            if rec(done + 1, max(used, t + 1)):
                return True
            side[t] &= ~(1 << best)
            where[best] = -1
        return False

    ok = rec(0, 0)
    if ok:
        for t in range(parts):
            assert feasible_mask(side[t], rb, cb)
        assert sum(bin(s).count('1') for s in side) == m
    return ok, nodes[0]


def all_feasible(E):
    m = len(E)
    rb, cb, _, _ = blockers(E)
    seen = set()
    frontier = [0]
    while frontier:
        new = []
        for S in frontier:
            for p in range(m):
                if (S >> p) & 1:
                    continue
                T = S | (1 << p)
                if T not in seen and feasible_mask(T, rb, cb):
                    seen.add(T)
                    new.append(T)
        frontier = new
    return seen


def main():
    sys.stdout.reconfigure(line_buffering=True)
    for n in range(3, 8):
        E = staircase(n)
        assert len(E) == n * (n + 1) // 2
        rb, cb, Nc, Nd = blockers(E)
        idx = {e: k for k, e in enumerate(E)}
        rows = [sum(1 << idx[(i, j)] for j in range(1, n + 1) if (i, j) in idx)
                for i in range(1, n + 1)]
        for S in rows:
            assert feasible_mask(S, rb, cb)
        R = [(i, j) for (i, j) in E if i in Nd[n] and j in Nc[n]]
        assert sorted(R) == sorted(E)
        ok_n, nodes_n = divisible(E, n)
        ok_less, nodes_less = divisible(E, n - 1)
        assert ok_n and not ok_less
        print('T_%d: %d pairs; the %d rows are feasible; no division into %d '
              'feasible sets (%d search nodes); cov = %d; R_nn = T_%d; '
              'lb = %d' % (n, len(E), n, n - 1, nodes_less, n, n, n + 2))
        if n <= 5:
            F = all_feasible(E)
            maximal = [S for S in F
                       if not any(T != S and (T & S) == S for T in F)]
            full = (1 << len(E)) - 1
            assert not any(
                (lambda U: U == full)(sum_or(c))
                for c in combinations(maximal, n - 1))
            print('  second count: %d nonempty feasible sets, %d maximal; '
                  'no %d maximal ones cover T_%d' % (len(F), len(maximal),
                                                     n - 1, n))
    count, pairs_max, nodes_max = ferrers(6)
    print('relations with nested rows within 6 rows and 6 columns: %d; for '
          'each, cov = min_r (r + lambda_(r+1)), by the cover of the proof '
          'and no division into one set fewer (at most %d search nodes); '
          'R_1j = E at a full column j, so lb = 2 + cov; the largest has %d '
          'pairs' % (count, nodes_max, pairs_max))
    print('all checks passed')


def shapes(box):
    """The sequences box >= lambda_1 >= ... >= lambda_m >= 1, m <= box."""
    out = []

    def rec(prefix, cap):
        if prefix:
            out.append(tuple(prefix))
        if len(prefix) == box:
            return
        for x in range(cap, 0, -1):
            rec(prefix + [x], x)
    rec([], box)
    return out


def ferrers(box):
    count = pairs_max = nodes_max = 0
    for lam in shapes(box):
        m = len(lam)
        E = [(i + 1, j) for i in range(m) for j in range(1, lam[i] + 1)]
        rb, cb, Nc, Nd = blockers(E)
        idx = {e: k for k, e in enumerate(E)}
        for i in range(1, m + 1):
            for i2 in range(1, m + 1):
                assert Nc[i] <= Nc[i2] or Nc[i2] <= Nc[i]
        lamx = list(lam) + [0]
        f, r = min((r + lamx[r], r) for r in range(m + 1))
        # the cover of the proof: the r longest rows, and the pairs of the
        # rows r + 1 to m column by column
        sets = [[(i, j) for (i, j) in E if i == i0] for i0 in range(1, r + 1)]
        sets += [[(i, j) for (i, j) in E if i > r and j == j0]
                 for j0 in range(1, lamx[r] + 1)]
        assert len(sets) == f
        assert sorted(e for S in sets for e in S) == sorted(E)
        for S in sets:
            assert feasible_mask(sum(1 << idx[e] for e in S), rb, cb)
        if f > 1:
            less, nodes = divisible(E, f - 1)
            assert not less, lam
            nodes_max = max(nodes_max, nodes)
        # the full row 1 and a full column j meet in a pair with R = E
        j = lam[-1]
        assert Nd[j] == set(range(1, m + 1))
        assert Nc[1] == set(range(1, lam[0] + 1))
        R = [(a, b) for (a, b) in E if a in Nd[j] and b in Nc[1]]
        assert sorted(R) == sorted(E)
        count += 1
        pairs_max = max(pairs_max, len(E))
    assert count == 923
    return count, pairs_max, nodes_max


def sum_or(c):
    U = 0
    for S in c:
        U |= S
    return U


if __name__ == '__main__':
    main()
