# Assignment numbers of ground relations of Section 8 (Propositions
# types:prop-assignments and types:prop-assignment-numbers, Remark
# types:rem-heawood).  Exact and exhaustive, no floating point.
# Run: python3 -I -B assignments.py
#
# Rows i and columns j of a relation E (pairs (i, j), numbered from 1).  N(c_i)
# is the set of the columns of the row i, N(d_j) the set of the rows of the
# column j.  A set S of pairs is feasible when no pair (i, j) of S has both a
# row-blocker (a pair (i', j') of S with i' != i and (i', j) in E) and a
# column-blocker (a pair (i', j') of S with j' != j and (i, j') in E).  An
# assignment of E on m tests gives each row i a test A_i, each column j a test
# B_j and each pair e a test t_e, all in {0, ..., m - 1}, such that
#   (1) A_i != B_j for every (i, j) in E;
#   (2) t_(i', j') differs from A_i for every row i in N(d_j') and from B_j
#       for every column j in N(c_i');
#   (3) the pairs with one test form a feasible set.
# lb2(E) is the least m with an assignment.  The search gives the rows and the
# columns their tests (a test is opened only as the least unused one, so each
# assignment is met once up to the names of the tests), drops a partial choice
# as soon as some pair has every test excluded by (2), and then places the
# pairs on their admitted tests, keeping every test feasible.  It is complete:
# a test is refused only when (1), (2) or (3) fails.  Every assignment found is
# checked against (1) to (3) directly.  cov(E) is found by a complete search
# for divisions into feasible sets, and lb(E) = 2 + max over (i, j) in E of
# cov(R_ij), R_ij = E cap (N(d_j) x N(c_i)).
# Controls: a second search, by plain enumeration of all the maps of the rows
# and columns and then of all the placements of the pairs, agrees on four tests
# for Y_7 and for the spider with 34 and 44 (none) and for the spider (some);
# without rule (2), Y_7 has an assignment on three tests, and without rule
# (3), the hexagon has one on three tests, so that each rule takes part.
# A failed comparison stops the script with an AssertionError.
import sys
from itertools import product


class Relation:
    def __init__(self, pairs, rule2=True, rule3=True):
        self.E = sorted(set(pairs))
        rows = sorted({i for i, _ in self.E})
        cols = sorted({j for _, j in self.E})
        self.ri = {r: k for k, r in enumerate(rows)}
        self.ci = {c: k for k, c in enumerate(cols)}
        self.R, self.C = len(rows), len(cols)
        self.P = [(self.ri[i], self.ci[j]) for i, j in self.E]
        self.Nc = [0] * self.R          # the columns of each row, a bit mask
        self.Nd = [0] * self.C          # the rows of each column, a bit mask
        for i, j in self.P:
            self.Nc[i] |= 1 << j
            self.Nd[j] |= 1 << i
        self.rule2, self.rule3 = rule2, rule3
        # the vertices (rows 0..R-1, columns R..R+C-1) whose tests a pair avoids
        self.forb = []
        for i, j in self.P:
            vs = [a for a in range(self.R) if self.Nd[j] >> a & 1]
            vs += [self.R + b for b in range(self.C) if self.Nc[i] >> b & 1]
            self.forb.append(vs if rule2 else [])

    def feasible(self, S):
        if not self.rule3:
            return True
        rm = cm = 0
        for i, j in S:
            rm |= 1 << i
            cm |= 1 << j
        for i, j in S:
            if rm & self.Nd[j] & ~(1 << i) and cm & self.Nc[i] & ~(1 << j):
                return False
        return True

    def divisible(self, S, k):
        """Can the pairs S be divided into at most k feasible sets?"""
        S = list(S)
        parts = []

        def rec(idx):
            if idx == len(S):
                return True
            e = S[idx]
            for p in parts:
                p.append(e)
                if self.feasible(p) and rec(idx + 1):
                    return True
                p.pop()
            if len(parts) < k:
                parts.append([e])
                if rec(idx + 1):
                    return True
                parts.pop()
            return False
        return rec(0)

    def cov(self, S=None):
        S = self.P if S is None else S
        k = 1
        while not self.divisible(S, k):
            k += 1
        return k

    def lb(self):
        best = 0
        for i, j in self.P:
            Rij = [(a, b) for a, b in self.P
                   if self.Nd[j] >> a & 1 and self.Nc[i] >> b & 1]
            best = max(best, self.cov(Rij))
        return 2 + best

    def adjacency(self):
        adj = [[] for _ in range(self.R + self.C)]
        for i, j in self.P:
            adj[i].append(self.R + j)
            adj[self.R + j].append(i)
        return adj

    def placements(self, col, m, allowed):
        """Place the pairs on their allowed tests, each test feasible."""
        P = self.P
        idx = sorted(range(len(P)), key=lambda e: bin(allowed[e]).count('1'))
        tests = [[] for _ in range(m)]
        where = [None] * len(P)

        def rec(k):
            if k == len(idx):
                return True
            e = idx[k]
            for t in range(m):
                if not allowed[e] >> t & 1:
                    continue
                tests[t].append(P[e])
                if self.feasible(tests[t]):
                    where[e] = t
                    if rec(k + 1):
                        return True
                tests[t].pop()
            return False
        return list(where) if rec(0) else None

    def assignment(self, m):
        """An assignment on m tests, or None; complete search."""
        nv = self.R + self.C
        adj = self.adjacency()
        watch = [[] for _ in range(nv)]
        for e, vs in enumerate(self.forb):
            for v in vs:
                watch[v].append(e)
        order, seen = [], set()       # breadth-first order of the vertices
        for s in range(nv):
            if s in seen:
                continue
            seen.add(s)
            queue = [s]
            while queue:
                v = queue.pop(0)
                order.append(v)
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w)
                        queue.append(w)
        full = (1 << m) - 1
        col = [-1] * nv
        nodes = [0]

        def excluded(e):
            mask = 0
            for v in self.forb[e]:
                if col[v] >= 0:
                    mask |= 1 << col[v]
            return mask

        def rec(k, used):
            nodes[0] += 1
            if k == nv:
                allowed = [full & ~excluded(e) for e in range(len(self.P))]
                where = self.placements(col, m, allowed)
                return None if where is None else (list(col), where)
            v = order[k]
            for c in range(min(used + 1, m)):
                if any(col[w] == c for w in adj[v]):
                    continue
                col[v] = c
                if all(excluded(e) != full for e in watch[v]):
                    res = rec(k + 1, max(used, c + 1))
                    if res is not None:
                        return res
                col[v] = -1
            return None
        res = rec(0, 0)
        self.nodes = nodes[0]
        return res

    def check(self, m, sol):
        """Check an assignment against (1) to (3) directly."""
        col, where = sol
        for e, (i, j) in enumerate(self.P):
            assert col[i] != col[self.R + j]
            t = where[e]
            assert 0 <= t < m
            if self.rule2:
                for a in range(self.R):
                    if self.Nd[j] >> a & 1:
                        assert t != col[a]
                for b in range(self.C):
                    if self.Nc[i] >> b & 1:
                        assert t != col[self.R + b]
        for t in range(m):
            assert self.feasible([self.P[e] for e in range(len(self.P))
                                  if where[e] == t])

    def lb2(self, start, stop):
        """The least m in [start, stop] with an assignment."""
        for m in range(start, stop + 1):
            sol = self.assignment(m)
            if sol is not None:
                self.check(m, sol)
                return m
            print('    no assignment on %d tests (%d search nodes for the tests '
                  'of the rows and columns)' % (m, self.nodes))
        raise AssertionError('no assignment up to %d tests' % stop)

    def plain_count(self, m):
        """Assignments on m tests by plain enumeration (control)."""
        nv = self.R + self.C
        found = 0
        for col in product(range(m), repeat=nv):
            if any(col[i] == col[self.R + j] for i, j in self.P):
                continue
            allowed = []
            for e in range(len(self.P)):
                bad = {col[v] for v in self.forb[e]}
                allowed.append([t for t in range(m) if t not in bad])
            for where in product(*allowed):
                if all(self.feasible([self.P[e] for e in range(len(self.P))
                                      if where[e] == t]) for t in range(m)):
                    found += 1
                    break
        return found


def pairs(s):
    return [(int(t[0]), int(t[1])) for t in s.split()]


def cycle(n):
    return [(i, i) for i in range(1, n + 1)] + \
        [(i % n + 1, i) for i in range(1, n + 1)]


def path(n):
    E = []
    for t in range(1, n + 1):
        E.append(((t + 1) // 2, (t + 1) // 2) if t % 2 else (t // 2 + 1, t // 2))
    return E


Y7 = pairs('11 12 13 21 24 31 42')
SPIDER = pairs('11 12 13 21 24 32 43')
SPIDER_34_44 = SPIDER + pairs('34 44')
HEAWOOD = [(i, k) for i in range(1, 8) for k in range(1, 8)
           if (i - k) % 7 in (0, 1, 3)]


def main():
    sys.stdout.reconfigure(line_buffering=True)
    cases = [
        ('Y_7', Y7, 3, 4, 5),
        ('spider', SPIDER, 2, 4, 4),
        ('spider + 34, 44', SPIDER_34_44, 3, 4, 5),
        ('path of six pairs', path(6), 2, 4, 4),
    ]
    for n in range(3, 9):
        cases.append(('cycle, n = %d' % n, cycle(n), 3 if n % 2 else 2, 4, 4))
    for name, E, cv, lbv, lb2v in cases:
        rel = Relation(E)
        c, l = rel.cov(), rel.lb()
        print('%s: %d pairs, cov %d, lb %d' % (name, len(E), c, l))
        assert (c, l) == (cv, lbv), (name, c, l)
        m = rel.lb2(l, 2 + c)
        print('    lb2 = %d (an assignment found and checked)' % m)
        assert m == lb2v, (name, m)
    rel = Relation(HEAWOOD)
    assert len(rel.E) == 21
    for k in range(1, 8):
        for k2 in range(k + 1, 8):
            assert len([i for i in range(1, 8) if (i, k) in rel.E
                        and (i, k2) in rel.E]) == 1
    c, l = rel.cov(), rel.lb()
    assert not rel.divisible(rel.P, 3)
    print('Heawood relation: 21 pairs, two columns share exactly one row; '
          'cov %d (no division into 3 feasible sets), lb %d' % (c, l))
    assert c == 4 and l == 4
    theta = pairs('11 21 22 17 37 32 15 55 52')
    assert set(theta) <= set(rel.E)
    print('    holds the pairs 11 21 22, 17 37 32, 15 55 52: three paths from '
          'the row 1 to the column 2')
    m = rel.lb2(4, 6)
    print('    lb2 = %d (an assignment found and checked)' % m)
    assert m == 6
    # controls
    for name, E, expect in (('Y_7', Y7, 0), ('spider + 34, 44', SPIDER_34_44, 0)):
        assert Relation(E).plain_count(4) == expect
    assert Relation(SPIDER).plain_count(4) > 0
    print('controls: plain enumeration on 4 tests finds no assignment for Y_7 '
          'and for the spider + 34, 44, and some for the spider')
    assert Relation(Y7, rule2=False).assignment(3) is not None
    assert Relation(cycle(3), rule3=False).assignment(3) is not None
    assert Relation(cycle(3)).assignment(3) is None
    print('controls: without rule (2) Y_7 has an assignment on 3 tests; '
          'without rule (3) the hexagon has one on 3 tests, and with it none')
    print('all checks passed')


if __name__ == '__main__':
    main()
