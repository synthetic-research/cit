# Test bases from feasible sets, halves and lifts, for the families of
# Section 8 (Proposition types:prop-small-relations(2), (3) and Theorem
# types:thm-spider).  Exact, no floating point.  Run: python3 -I -B designs.py
#
# The construction (proof of Proposition types:prop-small-relations): the
# halves x_+ and x_- (x_- with probes at all pairs inside components), one test
# x_B for each set B of a division of E into feasible sets, and the lifts of the
# gaps (pairs (i, j) not in E with i a row and j a column of one component),
# each given to some x_B, to x_+, or to one of q tests of lifts only.  Read E
# as arcs a_i -> b_j and the lifts (i, j) of one test as arcs b_j -> a_i.  A
# chain is a walk a_i1 -> b_j1 -> a_i2 -> ... -> b_jn through at least one
# lift; it closes up when the lift of (i1, jn) is in the test too.  The test
# x_B with lifts passes v exactly when no chain of its lifts runs from a row of
# B to a column of B and none closes up; x_+ with lifts, or a test of lifts
# only, exactly when none closes up.  For each design the script checks:
#  - every set B is feasible (no pair with a row-blocker and a column-blocker
#    in B), and the sets cover E;
#  - every gap is lifted, and only gaps are;
#  - the chain criterion for every test that carries lifts;
#  - the number of tests 2 + p + q;
# and it computes lb(E) = 2 + max cov(R_ij) and cov(E) by exhaustive search
# over the subsets of the small sets involved (paths, cycles, the trees).
# Controls: seven wrong designs must be rejected, each by the check named.
# A failed comparison stops the script with an AssertionError.
import sys
from itertools import combinations


def nbrs(E):
    Nc, Nd = {}, {}
    for (i, j) in E:
        Nc.setdefault(i, set()).add(j)
        Nd.setdefault(j, set()).add(i)
    return Nc, Nd


def feasible(S, E):
    Nc, Nd = nbrs(E)
    R = {i for (i, _) in S}
    C = {j for (_, j) in S}
    for (i, j) in S:
        if (Nd[j] & R) != {i} and (Nc[i] & C) != {j}:
            return False
    return True


def cov(A, E):
    A = sorted(A)
    feas = [frozenset(S) for r in range(1, len(A) + 1)
            for S in combinations(A, r) if feasible(S, E)]
    maximal = [S for S in feas if not any(S < T for T in feas)]
    for k in range(1, len(A) + 1):
        for c in combinations(maximal, k):
            if frozenset().union(*c) == frozenset(A):
                return k
    raise AssertionError('no cover')


def lb(E):
    Nc, Nd = nbrs(E)
    best = 0
    for (i, j) in E:
        R = [(i2, j2) for (i2, j2) in E if i2 in Nd[j] and j2 in Nc[i]]
        best = max(best, cov(R, E))
    return 2 + best


def components(E):
    Nc, Nd = nbrs(E)
    seen, comps = set(), []
    for start in sorted(Nc):
        if ('a', start) in seen:
            continue
        stack, rows, cols = [('a', start)], set(), set()
        seen.add(('a', start))
        while stack:
            kind, x = stack.pop()
            if kind == 'a':
                rows.add(x)
                nxt = [('b', j) for j in Nc[x]]
            else:
                cols.add(x)
                nxt = [('a', i) for i in Nd[x]]
            for y in nxt:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        comps.append((rows, cols))
    return comps


def gaps(E):
    Es = set(E)
    return {(i, j) for (rows, cols) in components(E) for i in rows
            for j in cols if (i, j) not in Es}


def chain_ok(E, lifts, B=None):
    """No chain of the lifts closes up; with B, none runs from a row of B to
    a column of B."""
    Nc, _ = nbrs(E)
    lift_to = {}
    for (i, j) in lifts:
        lift_to.setdefault(j, set()).add(i)
    # rows reached from row i through at least one lift
    def after_lift(starts):
        reached, stack = set(), []
        for i in starts:
            for j in Nc.get(i, ()):
                for i2 in lift_to.get(j, ()):
                    if i2 not in reached:
                        reached.add(i2)
                        stack.append(i2)
        while stack:
            i = stack.pop()
            for j in Nc.get(i, ()):
                for i2 in lift_to.get(j, ()):
                    if i2 not in reached:
                        reached.add(i2)
                        stack.append(i2)
        return reached
    rows = set(Nc)
    for i in rows:
        if i in after_lift([i]):
            return False          # a chain from row i back to row i: closes up
    if B is not None:
        Brows = {i for (i, _) in B}
        Bcols = {j for (_, j) in B}
        for i in after_lift(Brows):
            if Nc.get(i, set()) & Bcols:
                return False
    return True


def check_design(name, E, sets, plus, others, expect_tests):
    """sets: list of (B, lifts of x_B); plus: lifts of x_+; others: list of
    lift sets of the tests of lifts only."""
    Es = set(E)
    assert len(Es) == len(E)
    for (B, _) in sets:
        assert set(B) <= Es and feasible(B, E), (name, 'set not feasible', B)
    assert set().union(*[set(B) for (B, _) in sets]) == Es, (name, 'cover')
    all_lifts = [l for (_, D) in sets for l in D] + list(plus) + \
        [l for D in others for l in D]
    assert len(all_lifts) == len(set(all_lifts)), (name, 'lift twice')
    assert set(all_lifts) == gaps(E), (name, 'gaps', set(all_lifts) ^ gaps(E))
    for (B, D) in sets:
        assert chain_ok(E, D, B), (name, 'chain at x_B', B)
    assert chain_ok(E, plus), (name, 'chain at x_+')
    for D in others:
        assert chain_ok(E, D), (name, 'chain at a lift test')
    tests = 2 + len(sets) + len(others)
    assert tests == expect_tests, (name, tests)
    return tests


def path(n):
    """The first n terms of (1,1), (2,1), (2,2), (3,2), (3,3), ..."""
    E = []
    for t in range(1, n + 1):
        E.append(((t + 1) // 2, (t + 1) // 2) if t % 2 else (t // 2 + 1, t // 2))
    return E


def path_design(n):
    E = path(n)
    G = gaps(E)
    odd = [(i, j) for (i, j) in E if j % 2 == 1]
    even = [(i, j) for (i, j) in E if j % 2 == 0]
    sets = [(odd, [])] + ([(even, [])] if even else [])
    plus = [(i, j) for (i, j) in G if j <= i - 2]
    upper = [(i, j) for (i, j) in G if j >= i + 1]
    assert len(plus) + len(upper) == len(G)
    return E, sets, plus, [upper] if upper else []


def cycle(k):
    return [(i, i) for i in range(1, k + 1)] + \
        [(i + 1, i) for i in range(1, k)] + [(1, k)]


def cycle_design(k):
    E = cycle(k)
    G = gaps(E)
    B1 = [(i, j) for (i, j) in E if j <= k - 1 and j % 2 == 1]
    B2 = [(i, j) for (i, j) in E if j <= k - 1 and j % 2 == 0]
    B3 = [(k, k), (1, k)]
    D2 = [(1, j) for j in range(2, k)]
    D3 = [(i, j) for i in range(2, k + 1) for j in range(i + 1, k + 1)]
    plus = [(i, j) for i in range(1, k + 1) for j in range(1, k + 1)
            if j <= i - 2]
    assert set(D2 + D3 + plus) == G
    return E, [(B1, []), (B2, D2), (B3, D3)], plus, []


def staircase(n):
    return [(i, j) for i in range(1, n + 1) for j in range(1, n + 1)
            if i + j >= n + 1]


def staircase_design(n):
    E = staircase(n)
    sets = [([(i, j) for (i, j) in E if i == r], []) for r in range(1, n + 1)]
    return E, sets, sorted(gaps(E)), []


def pairs(s):
    return [(int(t[0]), int(t[1])) for t in s.split()]


SPIDER = pairs('11 12 13 21 24 32 43')
SPIDER_SETS = [(pairs('11 12 13'), []), (pairs('21 24 32 43'), [])]
SPIDER_PLUS = pairs('14 31 33 34 41 44')
SPIDER_LIFT = pairs('22 23 42')
NINE = SPIDER + pairs('15 16')
NINE_SETS = [(pairs('11 12 13 15 16'), []), (pairs('21 24 32 43'), [])]
NINE_PLUS = SPIDER_PLUS + pairs('35 36 45 46')
NINE_LIFT = SPIDER_LIFT + pairs('25 26')


def controls():
    """Wrong designs, each with the check that must reject it."""
    wrong = []
    E, sets, plus, others = cycle_design(4)
    (B1, _), (B2, D2), (B3, D3) = sets
    wrong.append(('chain at x_B', 'cycle 4, the lifts of row 1 with B_1',
                  E, [(B1, D2), (B2, []), (B3, D3)], plus, others, 5))
    E = path(4)
    wrong.append(('chain at x_+', 'path 4, every gap in x_+', E,
                  [([(1, 1), (2, 1)], []), ([(2, 2), (3, 2)], [])],
                  sorted(gaps(E)), [], 4))
    E = cycle(3)
    wrong.append(('set not feasible', 'hexagon as one set', E, [(E, [])],
                  sorted(gaps(E)), [], 3))
    E, sets, plus, others = cycle_design(5)
    wrong.append(('gaps', 'cycle 5, one gap not lifted', E, sets,
                  sorted(plus)[1:], others, 5))
    (B1, _), (B2, D2), (B3, D3) = sets
    wrong.append(('chain at x_+', 'cycle 5, the lifts of B_3 in x_+', E,
                  [(B1, []), (B2, D2), (B3, [])], plus + D3, others, 5))
    wrong.append(('chain at x_+', 'nine pairs, the lift of 22 in x_+', NINE,
                  NINE_SETS, NINE_PLUS + [(2, 2)],
                  [[l for l in NINE_LIFT if l != (2, 2)]], 5))
    E, sets, plus, others = staircase_design(4)
    wrong.append(('chain at x_B', 'staircase 4, every gap with the row 4', E,
                  sets[:-1] + [(sets[-1][0], plus)], [], others, 6))
    for (reason, name, E, sets, plus, others, expect) in wrong:
        try:
            check_design(name, E, sets, plus, others, expect)
        except AssertionError as err:
            assert err.args and err.args[0][1] == reason, (name, err.args)
        else:
            raise AssertionError(('not rejected', name))
    return len(wrong)


def main():
    sys.stdout.reconfigure(line_buffering=True)
    t = check_design('spider', SPIDER, SPIDER_SETS, SPIDER_PLUS,
                     [SPIDER_LIFT], 5)
    assert cov(SPIDER, SPIDER) == 2 and lb(SPIDER) == 4
    print('spider: lb = 2 + cov = 4; design with %d tests' % t)
    t = check_design('nine pairs', NINE, NINE_SETS, NINE_PLUS, [NINE_LIFT], 5)
    assert cov(NINE, NINE) == 2 and lb(NINE) == 4
    assert set(SPIDER) <= set(NINE)
    print('spider + 15, 16: lb = 2 + cov = 4; design with %d tests; '
          'contains the spider' % t)
    for n in range(1, 41):
        E, sets, plus, others = path_design(n)
        expect = 2 + len(sets) + len(others)
        t = check_design('path %d' % n, E, sets, plus, others, expect)
        assert t <= 5
        if 3 <= n <= 12:
            assert lb(E) == 4
    print('paths of 1 to 40 pairs: designs with at most 5 tests; '
          'lb = 4 for 3 to 12 pairs')
    for n in range(3, 41):
        E, sets, plus, others = cycle_design(n)
        t = check_design('cycle %d' % n, E, sets, plus, others, 5)
        if n <= 10:
            assert lb(E) == 4
    print('cycles of 2n pairs, 3 <= n <= 40: designs with 5 tests; '
          'lb = 4 for n <= 10')
    for n in range(1, 13):
        E, sets, plus, others = staircase_design(n)
        t = check_design('staircase %d' % n, E, sets, plus, others, n + 2)
    print('staircases T_1 to T_12: designs with n + 2 tests')
    print('controls: %d wrong designs rejected, each by the check named'
          % controls())
    print('all checks passed')


if __name__ == '__main__':
    main()
