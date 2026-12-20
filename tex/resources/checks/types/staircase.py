# Cover numbers of the staircases of Section 8
# (Proposition types:prop-small-relations(3)):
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
#    maximal ones, and that no n - 1 maximal feasible sets cover T_n.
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
    print('all checks passed')


def sum_or(c):
    U = 0
    for S in c:
        U |= S
    return U


if __name__ == '__main__':
    main()
