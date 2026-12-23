# Exclusion of test bases with m tests for the ground points of Section 8.7 of Paper IV
# (Proposition types:prop-small-relations, Theorem types:thm-spider).  A library for census.py;
# run alone, it decides the relation of Theorem types:thm-spider at m = 3 and m = 4, and checks
# that at m = 5, where the construction of Proposition types:prop-small-relations gives a test
# basis, it does not exclude every placement (nor for the hexagon at m = 5).
#
# A placement puts every role A_i (source killer for c_i), B_j (sink killer for d_j) and every pair
# of E (a test critical there) on one of m tests, under the rules of the proof of Proposition
# types:prop-lower-bound: no test carries A_i and B_j with (i, j) in E; a test carrying A_i is critical
# at no pair in a column of N(c_i), one carrying B_j at no pair in a row of N(d_j); the pairs of each
# test form a feasible set.  A critical pair takes the hub side b only if it has no row-blocker in its
# test, and a only if it has no column-blocker (proof of Theorem types:thm-joint-critical).
# Facts of a test, Lemma types:lem-survival: forbidden pieces (S_i = 0 at forbidden rows, K_j = 0 at
# forbidden columns), saturation and two pairs in a line (items 4 and 5), with their mirrors.
# A test does not kill a clause when it has a scheme (item 3) or a dead row or column (item 6),
# in every branch of the unknown signs of S_i and K_j; non-edges also by item 7.
# Sealed tests (Lemma types:lem-sealed): a killed clause is weak (balanced, at least two literals
# of each symbol, h >= 0 on a transport support) or strong (h > 0), for one potential h of the test
# with h <= 0 on E.  A placement is excluded when some bad clause of a family survives every test,
# or when the kills cannot be distributed.  The kills are distributed for the non-edges and for at
# most 32 further bad clauses, in a fixed order, balanced clauses with few literals first: a
# smaller family of clauses only weakens the exclusion.  Exact arithmetic: integers, sets and
# fractions.
import sys
from fractions import Fraction
from itertools import product, combinations



class Graph:
    def __init__(self, prs):
        self.E = frozenset(prs)
        self.rows = sorted({i for i, _ in self.E})
        self.cols = sorted({j for _, j in self.E})
        self.Nc = {i: frozenset(j for (a, j) in self.E if a == i) for i in self.rows}
        self.Nd = {j: frozenset(i for (i, b) in self.E if b == j) for j in self.cols}
        self.nonedges = [(p, q) for p in self.rows for q in self.cols if (p, q) not in self.E]

    def b_safe(self, S, c):
        i, j = c
        return not any(r != i and r in self.Nd[j] for (r, _) in S)

    def a_safe(self, S, c):
        i, j = c
        return not any(s != j and s in self.Nc[i] for (_, s) in S)

    def feasible(self, S):
        return all(self.b_safe(S, c) or self.a_safe(S, c) for c in S)


# ------------------------------------------------------------------ placements
def placements(g, m):
    items = [('X', c) for c in sorted(g.E)] + [('A', i) for i in g.rows] + [('B', j) for j in g.cols]
    tests = []
    out = []

    def can_add(t, it):
        A, B, X = t
        kind, v = it
        if kind == 'X':
            i, j = v
            if any(j in g.Nc[r] for r in A):
                return False
            if any(i in g.Nd[s] for s in B):
                return False
            return g.feasible(X | {v})
        if kind == 'A':
            if any((v, s) in g.E for s in B):
                return False
            return not any(c[1] in g.Nc[v] for c in X)
        if any((r, v) in g.E for r in A):
            return False
        return not any(c[0] in g.Nd[v] for c in X)

    def put(t, it, add):
        idx = {'A': 0, 'B': 1, 'X': 2}[it[0]]
        if add:
            t[idx].add(it[1])
        else:
            t[idx].discard(it[1])

    def rec(k):
        if k == len(items):
            out.append(tuple((frozenset(t[0]), frozenset(t[1]), frozenset(t[2])) for t in tests))
            return
        it = items[k]
        for t in tests:
            if can_add(t, it):
                put(t, it, True)
                rec(k + 1)
                put(t, it, False)
        if len(tests) < m:
            t = [set(), set(), set()]
            if can_add(t, it):
                put(t, it, True)
                tests.append(t)
                rec(k + 1)
                tests.pop()
    rec(0)
    return out


def side_options(g, X):
    prs = sorted(X)
    opts = []
    for c in prs:
        o = []
        if g.b_safe(X, c):
            o.append('b')
        if g.a_safe(X, c):
            o.append('a')
        opts.append(o)
    return [dict(zip(prs, ch)) for ch in product(*opts)]


# ------------------------------------------------------------------ facts of one test
class Facts:
    def __init__(self, g, test, sides):
        A, B, X = test
        self.g = g
        self.A, self.B, self.X, self.h = A, B, X, sides
        self.Forb_b = set().union(*[g.Nc[i] for i in A]) if A else set()
        self.Forb_a = set().union(*[g.Nd[j] for j in B]) if B else set()
        self.Close_b = set().union(*[g.Nc[i] for (i, j) in X]) if X else set()
        self.Close_a = set().union(*[g.Nd[j] for (i, j) in X]) if X else set()
        rc, cc = {}, {}
        for (i, j) in X:
            rc[i] = rc.get(i, 0) + 1
            cc[j] = cc.get(j, 0) + 1
        self.rtwo = {i for i in rc if rc[i] >= 2}
        self.ctwo = {j for j in cc if cc[j] >= 2}
        S0, S1 = set(self.Forb_a), set()
        K0, K1 = set(self.Forb_b), set()
        self.Ssat, self.Ksat = {}, {}
        for (i, j) in X:
            if sides[(i, j)] == 'b':
                S1.add(i)
                S0 |= (g.Nd[j] - {i})
                self.Ssat.setdefault(i, []).append((i, j))
            else:
                K1.add(j)
                K0 |= (g.Nc[i] - {j})
                self.Ksat.setdefault(j, []).append((i, j))
        for (i, j) in X:
            if i in self.rtwo:
                K1.add(j)
            if j in self.ctwo:
                S1.add(i)
        self.S0, self.S1, self.K0, self.K1 = S0, S1, K0, K1
        self.ok = not (S0 & S1) and not (K0 & K1)
        self.sealed = set(g.cols) <= self.Forb_b or set(g.rows) <= self.Forb_a
        self.blank = not A and not B and not X
        self._dead_cache = {}

    # --- statuses in a branch: dicts S[i], K[j] in {0, 1}
    def branches(self, rows_needed, cols_needed):
        ur = sorted(i for i in rows_needed if i not in self.S0 and i not in self.S1)
        uc = sorted(j for j in cols_needed if j not in self.K0 and j not in self.K1)
        for bits in product((0, 1), repeat=len(ur) + len(uc)):
            S = {i: (0 if i in self.S0 else 1) for i in rows_needed if i in self.S0 or i in self.S1}
            K = {j: (0 if j in self.K0 else 1) for j in cols_needed if j in self.K0 or j in self.K1}
            for i, b in zip(ur, bits[:len(ur)]):
                S[i] = b
            for j, b in zip(uc, bits[len(ur):]):
                K[j] = b
            yield S, K

    def dead_any(self, R, C):
        """True if in every branch some row of R or column of C is dead for clauses fitting (R, C)."""
        key = (R, C)
        if key in self._dead_cache:
            return self._dead_cache[key]
        g = self.g
        rows_needed = set(R) | set().union(*[g.Nd[j] for j in C]) if C else set(R)
        cols_needed = set(C) | set().union(*[g.Nc[i] for i in R]) if R else set(C)
        res = True
        for S, K in self.branches(rows_needed, cols_needed):
            if not any(self._dead_row(p, R, C, S, K) for p in R) and \
               not any(self._dead_col(q, R, C, S, K) for q in C):
                res = False
                break
        self._dead_cache[key] = res
        return res

    def _Ta(self, i, K):
        return any(K.get(j, 0) == 1 for j in self.g.Nc[i])

    def _Tb(self, j, S):
        return any(S.get(i, 0) == 1 for i in self.g.Nd[j])

    def _Nset(self, R, C, S, K):
        return [('a', i) for i in R if not self._Ta(i, K)] + [('b', j) for j in C if not self._Tb(j, S)]

    def _P1(self, lit):
        kind, v = lit
        return (v in self.Close_a) if kind == 'a' else (v in self.Close_b)

    def _dead_row(self, p, R, C, S, K):
        if S.get(p) != 0:
            return False
        N = self._Nset(R, C, S, K)
        if not all(self._P1(l) for l in N):
            return False
        if self._Ta(p, K):
            for (kind, v) in N:
                if kind == 'b':
                    if not (K.get(v) == 0 or any(i != p for (i, _) in self.Ksat.get(v, []))):
                        return False
                else:
                    if not (S.get(v) == 0 or self.Ssat.get(v)):
                        return False
        return True

    def _dead_col(self, q, R, C, S, K):
        if K.get(q) != 0:
            return False
        N = self._Nset(R, C, S, K)
        if not all(self._P1(l) for l in N):
            return False
        if self._Tb(q, S):
            for (kind, v) in N:
                if kind == 'a':
                    if not (S.get(v) == 0 or any(j != q for (_, j) in self.Ssat.get(v, []))):
                        return False
                else:
                    if not (K.get(v) == 0 or self.Ksat.get(v)):
                        return False
        return True

    # --- non-edges (Lemma types:lem-survival(7)), in every branch
    def nonedge_rule(self, p, q):
        g = self.g
        rows_needed = {p} | set(g.Nd[q])
        cols_needed = {q} | set(g.Nc[p])
        for S, K in self.branches(rows_needed, cols_needed):
            Ta, Tb = self._Ta(p, K), self._Tb(q, S)
            ok = False
            if self.Ksat.get(q) and (Ta or p in self.Close_a):   # column q, hub side a
                ok = True
            elif self.Ssat.get(p) and (Tb or q in self.Close_b):   # row p, hub side b
                ok = True
            elif p in self.rtwo and Ta and (not Tb) and q in self.Close_b:   # contained in the rules above
                ok = True
            elif q in self.ctwo and Tb and (not Ta) and p in self.Close_a:   # contained in the rules above
                ok = True
            if not ok:
                return False
        return True


# ------------------------------------------------------------------ schemes (Lemma types:lem-survival(3)) by bounded flow
def _maxflow(n, cap, s, t):
    flow = 0
    while True:
        prev = [-1] * n
        prev[s] = s
        queue = [s]
        for u in queue:
            for v in range(n):
                if prev[v] < 0 and cap[u][v] > 0:
                    prev[v] = u
                    queue.append(v)
        if prev[t] < 0:
            return flow
        aug = None
        v = t
        while v != s:
            u = prev[v]
            aug = cap[u][v] if aug is None else min(aug, cap[u][v])
            v = u
        v = t
        while v != s:
            u = prev[v]
            cap[u][v] -= aug
            cap[v][u] += aug
            v = u
        flow += aug


def bounded_transport(R, C, pairs, lo_r, hi_r, lo_c, hi_c):
    """Integer y >= 0 on pairs (i in R, j in C) with row sums in [lo_r, hi_r], column sums in [lo_c, hi_c]."""
    nr, nc = len(R), len(C)
    s, t = 0, nr + nc + 1
    SS, TT = t + 1, t + 2
    n = t + 3
    cap = [[0] * n for _ in range(n)]
    exc = [0] * n
    BIG = 10 ** 6
    ri = {r: 1 + k for k, r in enumerate(R)}
    ci = {c: 1 + nr + k for k, c in enumerate(C)}

    def arc(u, v, lo, hi):
        cap[u][v] += hi - lo
        exc[v] += lo
        exc[u] -= lo
    for r in R:
        if lo_r[r] > hi_r[r]:
            return False
        arc(s, ri[r], lo_r[r], hi_r[r])
    for c in C:
        if lo_c[c] > hi_c[c]:
            return False
        arc(ci[c], t, lo_c[c], hi_c[c])
    for (i, j) in pairs:
        if i in ri and j in ci:
            arc(ri[i], ci[j], 0, BIG)
    arc(t, s, 0, BIG)
    need = 0
    for v in range(t + 1):
        if exc[v] > 0:
            cap[SS][v] += exc[v]
            need += exc[v]
        elif exc[v] < 0:
            cap[v][TT] += -exc[v]
    return _maxflow(n, cap, SS, TT) == need


def has_scheme(g, da, db, F):
    R = [i for i in g.rows if da.get(i, 0) > 0]
    C = [j for j in g.cols if db.get(j, 0) > 0]
    CA = F.Close_a | F.Forb_a
    CB = F.Close_b | F.Forb_b
    forb = [('a', i) for i in R if i in F.Forb_a] + [('b', j) for j in C if j in F.Forb_b]
    for (kind, k) in forb:
        lo_r = {i: (0 if i in CA else da[i]) for i in R}
        hi_r = {i: da[i] for i in R}
        lo_c = {j: (0 if j in CB else db[j]) for j in C}
        hi_c = {j: db[j] for j in C}
        if kind == 'a':
            hi_r[k] -= 1
        else:
            hi_c[k] -= 1
        if bounded_transport(R, C, g.E, lo_r, hi_r, lo_c, hi_c):
            return True
    return False


def fs_known(g, da, db, F):
    """A dead row or column whose literals all close by trees, known signs only."""
    R = [i for i in g.rows if da.get(i, 0) > 0]
    C = [j for j in g.cols if db.get(j, 0) > 0]
    if not all(g.Nc[i] & F.K1 for i in R) or not all(g.Nd[j] & F.S1 for j in C):
        return False
    return any(i in F.S0 for i in R) or any(j in F.K0 for j in C)


def survives(g, da, db, F, use_dead=True):
    """True if test F provably does not kill the clause (da | db)."""
    if F.blank:
        return False
    if has_scheme(g, da, db, F):
        return True
    if fs_known(g, da, db, F):
        return True
    if use_dead:
        R = tuple(i for i in g.rows if da.get(i, 0) > 0)
        C = tuple(j for j in g.cols if db.get(j, 0) > 0)
        if F.dead_any(R, C):
            return True
    return False


def nonedge_survives(g, p, q, F, use_new=True):
    da, db = {p: 1}, {q: 1}
    if survives(g, da, db, F, use_dead=use_new):
        return True
    if F.blank:
        return False
    if use_new:
        return F.nonedge_rule(p, q)
    # weaker rules with known signs only (not used: use_new is True)
    Ta = bool(g.Nc[p] & F.K1)
    Tb = bool(g.Nd[q] & F.S1)
    if p in F.rtwo and Ta and (Tb or q in F.Close_b):
        return True
    if q in F.ctwo and Tb and (Ta or p in F.Close_a):
        return True
    return False


# ------------------------------------------------------------------ clauses
def clause_family(g, bound, maxside):
    out = []
    for va in product(range(bound + 1), repeat=len(g.rows)):
        if sum(va) > maxside:
            continue
        for vb in product(range(bound + 1), repeat=len(g.cols)):
            if sum(vb) > maxside or sum(va) + sum(vb) == 0:
                continue
            da = {i: v for i, v in zip(g.rows, va) if v}
            db = {j: v for j, v in zip(g.cols, vb) if v}
            if is_bad(g, da, db):
                out.append((sum(va) + sum(vb), da, db))
    out.sort(key=lambda x: (x[0], sorted(x[1].items()), sorted(x[2].items())))
    return [(da, db) for (_, da, db) in out]


def is_bad(g, da, db):
    sa, sb = sum(da.values()), sum(db.values())
    if sa == 1 and sb == 1:
        (i,) = list(da)
        (j,) = list(db)
        return (i, j) not in g.E
    return sa + sb > 0


def cname(da, db):
    return ''.join(('a%d' % i) * da[i] for i in sorted(da)) + '|' + ''.join(('b%d' % j) * db[j] for j in sorted(db))


def transport_supports(da, db, pairs):
    """Minimal supports of integer transports of (da|db) using the given pairs."""
    R = sorted(i for i in da if da[i] > 0)
    C = sorted(j for j in db if db[j] > 0)
    P = [(i, j) for (i, j) in sorted(pairs) if i in da and j in db]
    sups = set()

    def rec(k, rr, cc, sup):
        if all(rr[i] == 0 for i in R) and all(cc[j] == 0 for j in C):
            sups.add(frozenset(sup))
            return
        if k == len(P):
            return
        (i, j) = P[k]
        for x in range(min(rr[i], cc[j]), -1, -1):
            rr[i] -= x
            cc[j] -= x
            rec(k + 1, rr, cc, sup + ([(i, j)] if x else []))
            rr[i] += x
            cc[j] += x
    rec(0, {i: da[i] for i in R}, {j: db[j] for j in C}, [])
    return [S for S in sups if not any(T < S for T in sups)]


# ------------------------------------------------------------------ exact LP feasibility (two-phase simplex)
def lp_feasible(n, ineq, eq):
    """Is there x in Q^n with a.x <= b for (a, b) in ineq and a.x == b for (a, b) in eq?
    a are dicts var -> coefficient (ints/Fractions); exact simplex with Bland's rule."""
    # variables x = u - w, u, w >= 0 : columns 0..n-1 (u), n..2n-1 (w), then slacks, then artificials
    rows = []
    for (a, b) in ineq:
        rows.append((a, Fraction(b), 'le'))
    for (a, b) in eq:
        rows.append((a, Fraction(b), 'eq'))
    m = len(rows)
    nslack = sum(1 for r in rows if r[2] == 'le')
    ncol = 2 * n + nslack + m
    T = []
    basis = []
    si = 0
    for k, (a, b, typ) in enumerate(rows):
        row = [Fraction(0)] * (ncol + 1)
        for v, c in a.items():
            row[v] += c
            row[n + v] -= c
        if typ == 'le':
            row[2 * n + si] = Fraction(1)
            si += 1
        row[ncol] = b
        if b < 0:
            row = [-x for x in row]
        row[2 * n + nslack + k] = Fraction(1)
        T.append(row)
        basis.append(2 * n + nslack + k)
    # phase 1 objective: minimise sum of artificials -> reduced costs
    obj = [Fraction(0)] * (ncol + 1)
    for k in range(m):
        for c in range(ncol + 1):
            obj[c] -= T[k][c]
    for k in range(m):
        obj[2 * n + nslack + k] += 1
    while True:
        enter = None
        for c in range(ncol):
            if obj[c] < 0:
                enter = c
                break
        if enter is None:
            break
        leave, best = None, None
        for k in range(m):
            if T[k][enter] > 0:
                ratio = T[k][ncol] / T[k][enter]
                if best is None or ratio < best or (ratio == best and basis[k] < basis[leave]):
                    best, leave = ratio, k
        if leave is None:
            return True  # unbounded phase-1 cannot happen; be safe
        piv = T[leave][enter]
        T[leave] = [x / piv for x in T[leave]]
        for k in range(m):
            if k != leave and T[k][enter] != 0:
                f = T[k][enter]
                T[k] = [x - f * y for x, y in zip(T[k], T[leave])]
        f = obj[enter]
        obj = [x - f * y for x, y in zip(obj, T[leave])]
        basis[leave] = enter
    return obj[ncol] == 0


# ------------------------------------------------------------------ sealed tests: a potential for the kills
class SealedTest:
    """Kill options for a sealed test: each clause gets 'strong' (h >= 1) or 'weak' with a support (h >= 0 on it)."""
    def __init__(self, g):
        self.g = g
        self.var = {('r', i): k for k, i in enumerate(g.rows)}
        for k, j in enumerate(g.cols):
            self.var[('c', j)] = len(g.rows) + k
        self.n = len(g.rows) + len(g.cols)
        self.base = [({self.var[('r', i)]: 1, self.var[('c', j)]: 1}, 0) for (i, j) in sorted(g.E)]
        self.cache = {}

    def hvec(self, da, db):
        a = {}
        for i, v in da.items():
            a[self.var[('r', i)]] = a.get(self.var[('r', i)], 0) + v
        for j, v in db.items():
            a[self.var[('c', j)]] = a.get(self.var[('c', j)], 0) + v
        return a

    def _difference_feasible(self, choices):
        """All constraints are differences x_i - z_j (z_j = -y_j): Bellman-Ford, exact integers.
        x_i - z_j <= 0 on E: arc z_j -> x_i (0); weak support pair (probe): h >= 0, i.e. z_j - x_i <= 0:
        arc x_i -> z_j (0) (with the E arc this is equality on pairs of E);
        strong single pair (p,q): z_q - x_p <= -1: arc x_p -> z_q (-1). Feasible iff no negative cycle.
        (A weak kill gives h >= 0 on the probes of its support, not h = 0.)"""
        g = self.g
        nodes = [('x', i) for i in g.rows] + [('z', j) for j in g.cols]
        arcs = [(('z', j), ('x', i), 0) for (i, j) in g.E]
        for (kind, obj) in choices:
            if kind == 'w':
                for (i, j) in obj:
                    arcs.append((('x', i), ('z', j), 0))
            else:
                (da, db) = obj
                (p, _), = da
                (q, _), = db
                arcs.append((('x', p), ('z', q), -1))
        dist = {v: 0 for v in nodes}
        for _ in range(len(nodes)):
            changed = False
            for (u, v, w) in arcs:
                if dist[u] + w < dist[v]:
                    dist[v] = dist[u] + w
                    changed = True
            if not changed:
                return True
        return False

    def feasible(self, choices):
        """choices: tuple of ('s', clause) or ('w', support)."""
        key = frozenset(choices)
        if key in self.cache:
            return self.cache[key]
        if all(kind == 'w' or (len(obj[0]) == 1 and len(obj[1]) == 1 and obj[0][0][1] == 1 and obj[1][0][1] == 1)
               for (kind, obj) in choices):
            res = self._difference_feasible(choices)
            self.cache[key] = res
            return res
        ineq = list(self.base)
        eq = []
        for (kind, obj) in choices:
            if kind == 's':
                da, db = obj
                a = self.hvec(dict(da), dict(db))
                ineq.append(({v: -c for v, c in a.items()}, -1))
            else:
                for (i, j) in obj:
                    # probe pair of a weak kill: h(i,j) >= 0 (equality only on pairs of E, via base)
                    ineq.append(({self.var[('r', i)]: -1, self.var[('c', j)]: -1}, 0))
        res = lp_feasible(self.n, ineq, eq)
        self.cache[key] = res
        return res


def clause_options(g, da, db):
    """Kill options for a sealed test: list of ('s', key) and ('w', support)."""
    sa, sb = sum(da.values()), sum(db.values())
    key = (tuple(sorted(da.items())), tuple(sorted(db.items())))
    opts = []
    if sa == sb and sa >= 2:
        allpairs = [(i, j) for i in da for j in db]
        for sup in transport_supports(da, db, allpairs):
            opts.append(('w', tuple(sorted(sup))))
    opts.append(('s', key))
    return opts


def pl_distribute_mrv(g, items, sealed_tests, other_tests, limit=200000):
    """Distribute the kills of the items over their possible killers; a sealed test must keep a
    potential, the other tests take any item they may kill.  Fail-first: branch on the item with fewest
    options.  Returns (True, witness), (False, None), or (None, None) at the node limit."""
    solver = {t: SealedTest(g) for t in sealed_tests}
    chosen = {t: [] for t in sealed_tests}
    remaining = list(range(len(items)))
    nodes = [0]

    def options_of(idx):
        name, opts, killers, ne = items[idx]
        res = []
        for t in killers:
            if t in solver:
                for o in opts:
                    chosen[t].append(o)
                    ok = solver[t].feasible(tuple(chosen[t]))
                    chosen[t].pop()
                    if ok:
                        res.append((t, o))
            else:
                res.append((t, None))
        return res

    def rec():
        nodes[0] += 1
        if nodes[0] > limit:
            raise TimeoutError
        if not remaining:
            return True
        best, best_opts = None, None
        for idx in remaining:
            op = options_of(idx)
            if not op:
                return False
            if best is None or len(op) < len(best_opts):
                best, best_opts = idx, op
                if len(op) == 1:
                    break
        remaining.remove(best)
        for (t, o) in best_opts:
            if t in solver:
                chosen[t].append(o)
            if rec():
                return True
            if t in solver:
                chosen[t].pop()
        remaining.append(best)
        return False
    try:
        ok = rec()
    except TimeoutError:
        return (None, None)
    wit = None
    if ok:
        wit = {t: list(chosen[t]) for t in sealed_tests}
    return (ok, wit)


def analyse3(g, asg, m, fam_surv, fam_pl, limit=200000, cap=32):
    tests = list(asg) + [(frozenset(), frozenset(), frozenset())] * (m - len(asg))
    reasons = []
    for sides in product(*[side_options(g, t[2]) for t in tests]):
        Fs = [Facts(g, t, h) for t, h in zip(tests, sides)]
        if not all(F.ok for F in Fs):
            reasons.append(('sides inconsistent', None))
            continue
        surv = None
        for (da, db) in fam_surv:
            if all(survives(g, da, db, F) for F in Fs):
                surv = (da, db)
                break
        if surv:
            reasons.append(('survivor', cname(*surv)))
            continue
        killers = {}
        bad_ne = None
        for (p, q) in g.nonedges:
            ks = [k for k, F in enumerate(Fs) if not nonedge_survives(g, p, q, F)]
            killers[(p, q)] = ks
            if not ks:
                bad_ne = (p, q)
                break
        if bad_ne:
            reasons.append(('nonedge survives', bad_ne))
            continue
        sealed_ids = [k for k, F in enumerate(Fs) if F.sealed]
        other_tests = [k for k, F in enumerate(Fs) if not F.sealed]
        items = []
        for (p, q) in g.nonedges:
            items.append(('%d%d' % (p, q), [('s', (((p, 1),), ((q, 1),)))], killers[(p, q)], (p, q)))
        other = []
        for (da, db) in fam_pl:
            if sum(da.values()) == 1 and sum(db.values()) == 1:
                continue
            ks = [k for k, F in enumerate(Fs) if not survives(g, da, db, F)]
            if ks and all(k in sealed_ids for k in ks):
                other.append((cname(da, db), clause_options(g, da, db), ks, None))

        def rank(it):
            a, b = it[0].split('|')
            sa, sb = len(a) // 2, len(b) // 2
            if sa != sb:
                return (2, sa + sb, it[0])
            weak = any(o[0] == 'w' for o in it[1])
            return (0 if weak else 1, sa + sb, it[0])
        other.sort(key=rank)
        sizes = []
        n = 0
        while n < min(len(other), cap):
            n = min(len(other), cap, max(16, 2 * n))
            sizes.append(n)
        if not sizes:
            sizes = [0]
        verdict = None
        wit = None
        for n in sizes:
            ok, wit = pl_distribute_mrv(g, items + other[:n], sealed_ids, other_tests, limit=limit)
            if ok is False:
                verdict = ('potentials', len(items) + n)
                break
            if ok is None:
                verdict = ('limit', len(items) + n)
                break
        if verdict is None:
            return ('open', (sides, 'distribution', wit))
        if verdict[0] == 'limit':
            return ('open', (sides, 'limit', verdict[1]))
        reasons.append(verdict)
    return ('excluded', reasons)


def decide(prs, m, sb=3, sm=6, limit=200000, cap=32):
    """Exclude every placement of E on m tests; survivors from the bad clauses with entries <= sb
    and <= sm literals of each symbol; kills distributed for the non-edges and at most cap of the
    bad clauses with entries <= 2 and <= 3 literals of each symbol."""
    g = Graph(prs)
    asgs = placements(g, m)
    fam_pl = clause_family(g, 2, 3)
    fam_surv = clause_family(g, sb, sm)
    reasons = {}
    for k, a in enumerate(asgs):
        res, info = analyse3(g, a, m, fam_surv, fam_pl, limit=limit, cap=cap)
        if res != 'excluded':
            return ('open', len(asgs), k, reasons)
        for r in info:
            reasons[r[0]] = reasons.get(r[0], 0) + 1
    return ('excluded', len(asgs), None, reasons)


def main():
    tree = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (3, 2)]
    for m in (3, 4):
        verdict, n, k, reasons = decide(tree, m)
        print('pairs {11,12,13,21,24,32,43}, m = %d: %d placements, %s; reasons %s'
              % (m, n, verdict, sorted(reasons.items())))
        assert verdict == 'excluded'
    print('all placements on 3 and on 4 tests excluded')
    hexagon = [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)]
    for name, prs in (('{11,12,13,21,24,32,43}', tree), ('the hexagon', hexagon)):
        verdict, n, k, reasons = decide(prs, 5)
        print('control: %s, m = 5: %d placements, %s at placement %s' % (name, n, verdict, k))
        assert verdict == 'open'


if __name__ == '__main__':
    main()
