# Feasible sets, cover numbers and lb(E) of the ground points of Section 8.7
# (Theorem types:thm-joint-critical, Proposition types:prop-small-relations).
# Exact enumeration, no floating point.  Run: python3 -I -B feasible_cov.py
#
# For a relation E (pairs (i, j): rows i for the terms c_i, columns j for d_j):
#  - a set S of pairs is FEASIBLE when every pair (i, j) of S has no row-blocker
#      (N(d_j) & rows(S) == {i}) or no column-blocker (N(c_i) & cols(S) == {j});
#  - cov(A) = least number of feasible sets (with respect to E) covering A;
#  - lb(E) = 2 + max over pairs (i, j) of cov(E & (N(d_j) x N(c_i))), at least 3;
#  - when every component of E is complete, Theorem types:thm-bases-fin(3)
#    gives 2 + max over components of min(rows, columns); the script checks
#    that lb equals it;
#  - nonedge clash number: least number of classes into which the pairs inside
#    components that are not in E split so that each class, read as arcs
#    b_j -> a_i, together with E read as arcs a_i -> b_j, has no directed cycle.
# It also checks the identity of Lemma types:lem-all-pairs:
#   sum over nonnegative integer matrices n with row sums r, column sums c of
#   prod 1/n_ij!  ==  K! / (prod r_i! prod c_j!),  K = sum r = sum c.
# A failed comparison stops the script with an AssertionError.
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def nbrs(E):
    rows = {}
    cols = {}
    for (i, j) in E:
        rows.setdefault(i, set()).add(j)
        cols.setdefault(j, set()).add(i)
    return rows, cols


def feasible(S, E):
    Nc, Nd = nbrs(E)
    R = {i for (i, _) in S}
    C = {j for (_, j) in S}
    for (i, j) in S:
        bsafe = (Nd[j] & R) == {i}
        asafe = (Nc[i] & C) == {j}
        if not (bsafe or asafe):
            return False
    return True


def cov(A, E):
    A = sorted(A)
    if not A:
        return 0
    # feasibility is hereditary, so maximal feasible subsets of A suffice
    feas = []
    for r in range(1, len(A) + 1):
        for S in combinations(A, r):
            if feasible(set(S), E):
                feas.append(frozenset(S))
    target = frozenset(A)
    for k in range(1, len(A) + 1):
        for fam in combinations(feas, k):
            if frozenset().union(*fam) == target:
                return k
    return None


def components(E):
    E = set(E)
    seen = set()
    comps = []
    for e in sorted(E):
        if e in seen:
            continue
        comp = {e}
        stack = [e]
        while stack:
            (i, j) = stack.pop()
            for f in E:
                if f not in comp and (f[0] == i or f[1] == j):
                    comp.add(f)
                    stack.append(f)
        seen |= comp
        comps.append(comp)
    return comps


def complete_formula(E):
    best = 0
    for comp in components(E):
        R = {i for (i, _) in comp}
        C = {j for (_, j) in comp}
        if len(comp) != len(R) * len(C):
            return None
        best = max(best, min(len(R), len(C)))
    return 2 + best


def lower_bound(E):
    Nc, Nd = nbrs(E)
    best = 0
    for (i, j) in E:
        Rij = {(p, q) for (p, q) in E if p in Nd[j] and q in Nc[i]}
        best = max(best, cov(Rij, E))
    assert best >= 1
    return 2 + best


def has_cycle(E, lifts):
    # arcs a_i -> b_j for pairs of E, b_j -> a_i for lifts
    adj = {}
    for (i, j) in E:
        adj.setdefault(('a', i), []).append(('b', j))
    for (i, j) in lifts:
        adj.setdefault(('b', j), []).append(('a', i))
    state = {}

    def dfs(u):
        state[u] = 1
        for w in adj.get(u, []):
            c = state.get(w, 0)
            if c == 1:
                return True
            if c == 0 and dfs(w):
                return True
        state[u] = 2
        return False

    for u in list(adj):
        if state.get(u, 0) == 0 and dfs(u):
            return True
    return False


def nonedge_clash_number(E):
    comps = components(E)
    nonedges = []
    for comp in comps:
        R = sorted({i for (i, _) in comp})
        C = sorted({j for (_, j) in comp})
        nonedges += [(i, j) for i in R for j in C if (i, j) not in comp]
    if not nonedges:
        return 0
    n = len(nonedges)
    for k in range(1, n + 1):
        for assign in product(range(k), repeat=n):
            ok = True
            for c in range(k):
                cls = [nonedges[t] for t in range(n) if assign[t] == c]
                if cls and has_cycle(E, cls):
                    ok = False
                    break
            if ok:
                return k
    return None


def canon(E, m, n):
    best = None
    for pr in permutations(range(m)):
        for pc in permutations(range(n)):
            key = tuple(sorted((pr[i], pc[j]) for (i, j) in E))
            if best is None or key < best:
                best = key
    return best


def check_transport_identity():
    cases = [((1, 1), (1, 1)), ((2, 1), (1, 2)), ((2, 2), (3, 1)),
             ((3, 1, 2), (2, 2, 2)), ((4, 2), (1, 2, 3))]
    for r, c in cases:
        K = sum(r)
        assert K == sum(c)
        total = Fraction(0)
        m, n = len(r), len(c)
        def rec(i, colleft, acc):
            nonlocal total
            if i == m:
                if all(x == 0 for x in colleft):
                    total += acc
                return
            # distribute r[i] over columns
            def dist(j, left, cl, a):
                if j == n - 1:
                    if left <= cl[j]:
                        cl2 = list(cl)
                        cl2[j] -= left
                        rec(i + 1, cl2, a * Fraction(1, factorial(left)))
                    return
                for x in range(0, min(left, cl[j]) + 1):
                    cl2 = list(cl)
                    cl2[j] -= x
                    dist(j + 1, left - x, cl2, a * Fraction(1, factorial(x)))
            dist(0, r[i], list(colleft), acc)
        rec(0, list(c), Fraction(1))
        rhs = Fraction(factorial(K))
        for x in r:
            rhs /= factorial(x)
        for x in c:
            rhs /= factorial(x)
        print('transport identity', r, c, 'lhs', total, 'rhs', rhs, 'OK' if total == rhs else 'MISMATCH')
        assert total == rhs, (r, c)


def main():
    check_transport_identity()
    named = {
        'P4 (3 edges)': {(0, 0), (0, 1), (1, 1)},
        'P5 (4 edges)': {(0, 0), (0, 1), (1, 1), (1, 2)},
        'P6 (5 edges)': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)},
        'P7 (6 edges)': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)},
        'C6 = K33 minus matching': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)},
        'C8': {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 0)},
        'two disjoint edges': {(0, 0), (1, 1)},
        'K22': {(0, 0), (0, 1), (1, 0), (1, 1)},
        'K23': {(i, j) for i in range(2) for j in range(3)},
        'K33': {(i, j) for i in range(3) for j in range(3)},
        'K22 + K11': {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)},
        'K13 (one row)': {(0, 0), (0, 1), (0, 2)},
    }
    for name, E in named.items():
        print(name, 'pairs', len(E), 'cov', cov(E, E), 'lb', lower_bound(E),
              'complete-formula', complete_formula(E),
              'nonedge-clash', nonedge_clash_number(E))
    # all bipartite graphs with at most 3 rows and 3 columns, no empty row/column, up to isomorphism
    seen = set()
    stats = {}
    mism = []
    for m in range(1, 4):
        for n in range(1, 4):
            allpairs = [(i, j) for i in range(m) for j in range(n)]
            for mask in range(1, 1 << len(allpairs)):
                E = {allpairs[t] for t in range(len(allpairs)) if mask >> t & 1}
                if {i for (i, _) in E} != set(range(m)) or {j for (_, j) in E} != set(range(n)):
                    continue
                key = (m, n, canon(E, m, n))
                if key in seen:
                    continue
                seen.add(key)
                c = cov(E, E)
                lb = lower_bound(E)
                cf = complete_formula(E)
                ne = nonedge_clash_number(E)
                stats[(c, lb, cf is not None, ne)] = stats.get((c, lb, cf is not None, ne), 0) + 1
                if cf is not None and cf != lb:
                    mism.append((m, n, sorted(E), cf, lb))
                if cf is None and lb < 2 + c:
                    print('gap 2+cov > lb:', m, n, sorted(E), 'cov', c, 'lb', lb, 'nonedge-clash', ne)
    print('graphs up to isomorphism (rows, cols <= 3, no empty line):', len(seen))
    for k in sorted(stats):
        print('  (cov, lb, all components complete, nonedge-clash) =', k, ':', stats[k])
    print('complete-component formula vs lb mismatches:', mism)
    assert not mism, mism


main()
