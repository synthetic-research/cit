# Upper bounds on the test numbers of the ground points of Section 8.7
# (Proposition types:prop-small-relations).  Run: python3 -I -B upper_bound.py
# It reads the functions of feasible_cov.py, which must lie in the same folder.
#
# Construction counted (proof of the proposition): one test x_B for each block B
# of a partition of E into feasible blocks, the two halves x+ and x- (x- with the
# probes of all pairs inside components), and further tests made of lifts only.
# A pair inside a component that is not in E (a gap) is removed by a lift
# [a+(c_i), b-(d_j)] of weight infinity placed in one of these tests:
#   - in x_B with a set L of lifts: allowed when the digraph
#       a_i -> b_j for pairs of E, b_j -> a_i for lifts in L,
#       sigma -> a_r for rows r of B, b_c -> tau for columns c of B
#     has no sigma-tau path and no cycle that uses an arc of L;
#   - in x+ or in a test of lifts only: allowed when E + L has no cycle through L.
# ub2 = 2 + (number of blocks) + (number of further tests), minimised by
# exhaustive search over the partitions into cov(E) blocks.  The script checks
# that lb(E) <= ub2 for every relation.
import os
import sys
from itertools import product, combinations

ns = {}
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'feasible_cov.py')).read()
src = src.replace('\nmain()\n', '\n')
exec(compile(src, 'feasible_cov.py', 'exec'), ns)
feasible, cov, lower_bound, components, canon = ns['feasible'], ns['cov'], ns['lower_bound'], ns['components'], ns['canon']


def bad(E, L, rows, cols):
    # True if some sigma-tau path or cycle uses an arc of L
    adj = {}
    def add(u, w, lab):
        adj.setdefault(u, []).append((w, lab))
    for (i, j) in E:
        add(('a', i), ('b', j), 0)
    for (i, j) in L:
        add(('b', j), ('a', i), 1)
    for r in rows:
        add('sigma', ('a', r), 0)
    for c in cols:
        add(('b', c), 'tau', 0)
    # state = (node, used_lift); search for path sigma->tau with used_lift, or cycle with a lift arc
    nodes = set(adj) | {w for u in adj for (w, _) in adj[u]}
    # reachability with flag
    from collections import deque
    def reach(start, flag0):
        seen = {(start, flag0)}
        dq = deque([(start, flag0)])
        while dq:
            u, f = dq.popleft()
            for (w, lab) in adj.get(u, []):
                st = (w, f or lab == 1)
                if st not in seen:
                    seen.add(st)
                    dq.append(st)
        return seen
    if ('tau', True) in reach('sigma', False):
        return True
    # cycle through a lift arc (b_j -> a_i): a_i reaches b_j
    for (i, j) in L:
        if (('b', j), True) in reach(('a', i), False) or (('b', j), False) in reach(('a', i), False):
            return True
    return False


def partitions_into_feasible(E, k):
    E = sorted(E)
    res = []
    def rec(idx, blocks):
        if idx == len(E):
            if len(blocks) == k:
                res.append([frozenset(b) for b in blocks])
            return
        e = E[idx]
        for b in blocks:
            b.add(e)
            if feasible(b, set(E)):
                rec(idx + 1, blocks)
            b.remove(e)
        if len(blocks) < k:
            blocks.append({e})
            rec(idx + 1, blocks)
            blocks.pop()
    rec(0, [])
    return res


def nonedges_within(E):
    out = []
    for comp in components(E):
        R = sorted({i for (i, _) in comp})
        C = sorted({j for (_, j) in comp})
        out += [(i, j) for i in R for j in C if (i, j) not in comp]
    return out


def ub2(E):
    k = cov(E, E)
    N = nonedges_within(E)
    if not N:
        return 2 + k
    best = None
    for P in partitions_into_feasible(E, k):
        nb = len(P)
        # slots: 0..nb-1 fan blocks, nb = x+, nb+1.. extra classes
        n = len(N)
        for extra in range(0, n + 1):
            if best is not None and 2 + k + extra >= best:
                break
            found = False
            for assign in product(range(nb + 1 + extra), repeat=n):
                ok = True
                for s in range(nb + 1 + extra):
                    L = [N[t] for t in range(n) if assign[t] == s]
                    if not L:
                        continue
                    if s < nb:
                        rows = {i for (i, _) in P[s]}
                        cols = {j for (_, j) in P[s]}
                    else:
                        rows, cols = set(), set()
                    if bad(E, L, rows, cols):
                        ok = False
                        break
                if ok:
                    found = True
                    break
            if found:
                best = 2 + k + extra if best is None else min(best, 2 + k + extra)
                break
    return best


def main():
    seen = set()
    rows_out = []
    for m in range(1, 4):
        for n in range(1, 4):
            allpairs = [(i, j) for i in range(m) for j in range(n)]
            for mask in range(1, 1 << len(allpairs)):
                E = {allpairs[t] for t in range(len(allpairs)) if mask >> t & 1}
                if {i for (i, _) in E} != set(range(m)) or {j for (_, j) in E} != set(range(n)):
                    continue
                key = (m, n, ns['canon'](E, m, n))
                if key in seen:
                    continue
                seen.add(key)
                lb = lower_bound(E)
                u = ub2(E)
                assert u is not None and lb <= u, (m, n, sorted(E))
                rows_out.append((lb, u, m, n, sorted(E)))
    exact = sum(1 for r in rows_out if r[0] == r[1])
    print('graphs:', len(rows_out), 'with lb == ub2:', exact)
    for r in rows_out:
        if r[0] != r[1]:
            print('  open: lb', r[0], 'ub2', r[1], 'shape', r[2], 'x', r[3], 'E', r[4])
    named = {
        'P5 (4 edges)': {(0, 0), (0, 1), (1, 1), (1, 2)},
        'P6 (5 edges)': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)},
        'P7 (6 edges)': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)},
        'C6': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)},
        'C8': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)},
    }
    for name, E in named.items():
        print(name, 'lb', lower_bound(E), 'ub2', ub2(E))


main()
