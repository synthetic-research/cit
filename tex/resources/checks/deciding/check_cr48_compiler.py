#!/usr/bin/env python3
"""Independent check of the one-hole stack compiler (weighted finiteness, one variable).

Stdlib only.  Rules act at the root: either ground u -> v, or C[X] -> D[X]
with one-hole contexts C, D of equal depth whose siblings are ground.

For random rule systems it compares:
  (1) solvability of cyclic indexed words three ways: symbolic cyclic
      unification (with occurs check), the truncated ground support S_H,
      and closed macro paths of the canonical stack compiler;
  (2) macro faithfulness on canonical representations, soundness of every
      completed macro on every stack, and agreement of the macro function
      with the micro graph;
  (3) finiteness, rho(M_S) < 1 on S_H (exact Bareiss M-matrix test per
      strongly connected component) against the type-shared Schur pivot
      test on the compiled micro graph (exact Fractions), at weights just
      below and just above the threshold;
  (4) for small cases, the micro graph's spectral radius by a float
      Collatz-Wielandt bracket on its expanded strongly connected components.
"""
import random
import sys
from fractions import Fraction
from math import lcm

FB = '_'  # fallback constant, never a source constant
MUT = sys.argv[1] if len(sys.argv) > 1 else ''  # mutation for negative controls
SCALE = int(sys.argv[2]) if len(sys.argv) > 2 else 1


def height(t):
    if isinstance(t, tuple):
        return 1 + max(height(t[0]), height(t[1]))
    return 0


def subterms(t, acc):
    acc.add(t)
    if isinstance(t, tuple):
        subterms(t[0], acc)
        subterms(t[1], acc)
    return acc


def wrap1(f, t):
    side, sib = f
    return (t, sib) if side == 0 else (sib, t)


def wrap(frames, t):
    for f in reversed(frames):  # frames[0] is outermost
        t = wrap1(f, t)
    return t


def unwrap1(f, t):
    if not isinstance(t, tuple):
        return None
    side, sib = f
    if side == 0:
        return t[0] if t[1] == sib else None
    return t[1] if t[0] == sib else None


class Rule:
    def __init__(self, kind, a, b, w):
        self.kind = kind
        if kind == 'one':
            self.C, self.D = list(a), list(b)
            assert len(self.C) == len(self.D)
        else:
            self.u, self.v = a, b
        self.w = w

    def step(self, t):
        if self.kind == 'gr':
            return self.v if t == self.u else None
        for f in self.C:
            t = unwrap1(f, t)
            if t is None:
                return None
        return wrap(self.D, t)

    def side_height(self):
        if self.kind == 'gr':
            return max(height(self.u), height(self.v))

        def h(frames):
            best = len(frames)
            for i, (_, sib) in enumerate(frames):
                best = max(best, i + 1 + height(sib))
            return best
        return max(h(self.C), h(self.D))

    def sym(self, var):
        if self.kind == 'gr':
            return self.u, self.v
        return wrap(self.C, var), wrap(self.D, var)


# ---------------------------------------------------------------- unification
def walk(t, s):
    while isinstance(t, int) and t in s:
        t = s[t]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    if isinstance(t, int):
        return t == x
    if isinstance(t, tuple):
        return occurs(x, t[0], s) or occurs(x, t[1], s)
    return False


def unify(a, b, s):
    todo = [(a, b)]
    while todo:
        x, y = todo.pop()
        x = walk(x, s)
        y = walk(y, s)
        if isinstance(x, int):
            if isinstance(y, int) and x == y:
                continue
            if occurs(x, y, s):
                return False
            s[x] = y
        elif isinstance(y, int):
            if occurs(y, x, s):
                return False
            s[y] = x
        elif isinstance(x, tuple):
            if not isinstance(y, tuple):
                return False
            todo.append((x[0], y[0]))
            todo.append((x[1], y[1]))
        elif x != y:
            return False
    return True


def sym_solvable(rules, word):
    n = len(word)
    inst = [rules[r].sym(k) for k, r in enumerate(word)]
    s = {}
    for k in range(n):
        if not unify(inst[k][1], inst[(k + 1) % n][0], s):
            return False
    return True


# ---------------------------------------------------------------- the compiler
class Compiler:
    def __init__(self, rules):
        self.rules = rules
        self.H = max(r.side_height() for r in rules)
        g0 = {FB}
        frames = set()
        for r in rules:
            if r.kind == 'gr':
                subterms(r.u, g0)
                subterms(r.v, g0)
            else:
                for f in r.C + r.D:
                    frames.add(f)
                    subterms(f[1], g0)
        sibs = {f[1] for f in frames}
        G = set(g0)
        if MUT != 'noG':
            for s1 in sibs:
                for s2 in sibs:
                    G.add((s1, s2))
        for t in list(G):  # subterm closure (should already hold)
            acc = subterms(t, set())
            assert acc <= G, 'G not subterm-closed'
        self.G = G
        self.F = sorted(frames, key=repr)
        self.Glist = sorted(G, key=repr)

    # canonical representation: (g, f_k, ..., f_1), top last
    def canon(self, t):
        frames = []
        while t not in self.G:
            if not isinstance(t, tuple):
                return None
            cands = []
            f0 = (0, t[1])
            f1 = (1, t[0])
            if f0 in self.Fset:
                cands.append((f0, t[0]))
            if f1 in self.Fset:
                cands.append((f1, t[1]))
            if MUT != 'noG':
                assert len(cands) <= 1, 'ambiguity outside G'
            if not cands:
                return None
            f, t = cands[0]
            frames.append(f)
        return (t,) + tuple(reversed(frames))

    @property
    def Fset(self):
        if not hasattr(self, '_Fset'):
            self._Fset = set(self.F)
        return self._Fset

    @staticmethod
    def denote(stack):
        t = stack[0]
        for f in stack[1:]:
            t = wrap1(f, t)
        return t

    def is_canonical(self, stack):
        return len(stack) == 1 or wrap1(stack[1], stack[0]) not in self.G

    def pop(self, stack, f, ev):
        if len(stack) > 1:
            return stack[:-1] if stack[-1] == f else None
        if MUT == 'nobasepop':
            return None
        a = unwrap1(f, stack[0])
        if a is None:
            return None
        assert a in self.G
        ev['basepop'] += 1
        return (a,)

    def push(self, stack, f, ev):
        if len(stack) == 1:
            t = wrap1(f, stack[0])
            if t in self.G and MUT != 'nocollapse':
                ev['basepush'] += 1
                return (t,)
        if len(stack) - 1 >= self.H:
            return None
        return stack + (f,)

    def macro(self, stack, r, ev):
        if r.kind == 'gr':
            if stack == (r.u,):
                ev['ground'] += 1
                return (r.v,)
            return None
        for f in r.C:
            stack = self.pop(stack, f, ev)
            if stack is None:
                return None
        for f in reversed(r.D):
            stack = self.push(stack, f, ev)
            if stack is None:
                return None
        return stack

    def universe(self):
        out = []
        layer = [(g,) for g in self.Glist]
        out.extend(layer)
        for _ in range(self.H):
            layer = [s + (f,) for s in layer for f in self.F]
            out.extend(layer)
        return out


# ---------------------------------------------------------------- micro graph
def controls(rules):
    Q = ['*']
    for i, r in enumerate(rules):
        if r.kind == 'one':
            d = len(r.C)
            Q += [(i, 'p', k) for k in range(d)]
            Q += [(i, 'q', j) for j in range(d)]
    return Q


def nextpop(rules, i, k):
    d = len(rules[i].C)
    return (i, 'p', k + 1) if k + 1 < d else (i, 'q', d - 1)


def nextpush(i, j):
    return (i, 'q', j - 1) if j > 0 else '*'


def solve_pos(K, R, m):
    """Gaussian elimination without pivoting; None unless every pivot > 0."""
    n = len(K)
    A = [K[i][:] + (R[i][:] if m else []) for i in range(n)]
    for k in range(n):
        p = A[k][k]
        if p <= 0:
            return None
        rowk = A[k]
        nz = [j for j in range(k, n + m) if rowk[j] != 0]
        for i in range(k + 1, n):
            f = A[i][k]
            if f != 0:
                f = f / p
                rowi = A[i]
                for j in nz:
                    rowi[j] -= f * rowk[j]
    if not m:
        return []
    X = [[Fraction(0)] * m for _ in range(n)]
    for i in reversed(range(n)):
        row = A[i]
        for c in range(m):
            s = row[n + c]
            for j in range(i + 1, n):
                if row[j] != 0:
                    s -= row[j] * X[j][c]
            X[i][c] = s / row[i]
    return X


def fin_micro(comp, lam):
    """Type-shared stack-tree Schur elimination; True iff every pivot > 0."""
    rules, G, F, H = comp.rules, comp.Glist, comp.F, comp.H
    Q = controls(rules)
    qi = {q: k for k, q in enumerate(Q)}
    n = len(Q)
    Z = Fraction(0)

    def zeros(a, b):
        return [[Z] * b for _ in range(a)]

    L = zeros(n, n)
    for k in range(n):
        L[k][k] = Fraction(1)
    for i, r in enumerate(rules):
        if r.kind == 'one':
            tgt = '*' if not r.C else (i, 'p', 0)
            L[qi['*']][qi[tgt]] -= lam * r.w

    def V_frame(y):
        V = zeros(n, n)
        for i, r in enumerate(rules):
            if r.kind == 'one':
                for k, f in enumerate(r.C):
                    if f == y:
                        V[qi[(i, 'p', k)]][qi[nextpop(rules, i, k)]] += 1
        return V

    def U_push(y, base=None):
        U = []  # sparse list (parent q, child q', w)
        if base is not None and wrap1(y, base) in comp.G and MUT != 'schur_noexcl':
            return U
        for i, r in enumerate(rules):
            if r.kind == 'one':
                for j, f in enumerate(r.D):
                    if f == y:
                        U.append((qi[(i, 'q', j)], qi[nextpush(i, j)], 1))
        return U

    def sub_UX(K, U, X):
        for (p, c, w) in U:
            row = X[c]
            Kp = K[p]
            for col in range(len(row)):
                if row[col] != 0:
                    Kp[col] -= w * row[col]

    KinvV = {}
    for r in range(H):  # frame nodes with remaining capacity r
        for y in F:
            K = [row[:] for row in L]
            if r >= 1:
                for y2 in F:
                    sub_UX(K, U_push(y2), KinvV[(y2, r - 1)])
            X = solve_pos(K, V_frame(y), n)
            if X is None:
                return False
            KinvV[(y, r)] = X
    # base nodes and their links to the root
    rootq = {}

    def rq(key):
        if key not in rootq:
            rootq[key] = len(rootq)
        return rootq[key]

    Vg = {}
    Ug = {}
    for g in G:
        V = []  # sparse (base q, root key, w)
        for i, r in enumerate(rules):
            if r.kind == 'one':
                for k, f in enumerate(r.C):
                    a = unwrap1(f, g)
                    if a is not None:
                        V.append((qi[(i, 'p', k)], ('rp', i, k, a), Fraction(1)))
                for j, f in enumerate(r.D):
                    t = wrap1(f, g)
                    if t in comp.G:
                        V.append((qi[(i, 'q', j)], ('rq', i, j, t), Fraction(1)))
            elif r.u == g:
                V.append((qi['*'], ('g', i), lam * r.w))
        Vg[g] = V
        for (_, key, _) in V:
            rq(key)
    for key in list(rootq):
        tag = key[0]
        if tag == 'rp':
            _, i, k, a = key
            Ug.setdefault(a, []).append((key, qi[nextpop(rules, i, k)]))
        elif tag == 'rq':
            _, i, j, t = key
            Ug.setdefault(t, []).append((key, qi[nextpush(i, j)]))
        else:
            _, i = key
            Ug.setdefault(rules[i].v, []).append((key, qi['*']))
    m = len(rootq)
    Kroot = zeros(m, m)
    for k in range(m):
        Kroot[k][k] = Fraction(1)
    for g in G:
        K = [row[:] for row in L]
        if H >= 1:
            for y in F:
                sub_UX(K, U_push(y, base=g), KinvV[(y, H - 1)])
        Vd = zeros(n, m) if m else [[] for _ in range(n)]
        for (q, key, w) in Vg[g]:
            Vd[q][rootq[key]] += w
        X = solve_pos(K, Vd, m)
        if X is None:
            return False
        for (key, q) in Ug.get(g, []):
            row = X[q]
            Kr = Kroot[rootq[key]]
            for col in range(m):
                if row[col] != 0:
                    Kr[col] -= row[col]
    return solve_pos(Kroot, None, 0) is not None


def micro_graph(comp, lam):
    """Expanded micro graph: vertices (control, stack), stack () is the root."""
    rules, H = comp.rules, comp.H
    edges = {}
    root_out = {}

    def add(u, v, w):
        edges.setdefault(u, []).append((v, w))

    def root(key, tgt):
        assert root_out.get(key, tgt) == tgt
        root_out[key] = tgt
    for st in comp.universe():
        top = st[-1]
        isbase = len(st) == 1
        for i, r in enumerate(rules):
            if r.kind == 'one':
                tgt = '*' if not r.C else (i, 'p', 0)
                add(('*', st), (tgt, st), lam * r.w)
                for k, f in enumerate(r.C):
                    src = ((i, 'p', k), st)
                    if not isbase:
                        if top == f:
                            add(src, (nextpop(rules, i, k), st[:-1]), 1)
                    else:
                        a = unwrap1(f, top)
                        if a is not None:
                            key = ('rp', i, k, a)
                            add(src, (key, ()), 1)
                            root(key, (nextpop(rules, i, k), (a,)))
                for j, f in enumerate(r.D):
                    src = ((i, 'q', j), st)
                    if isbase:
                        t = wrap1(f, top)
                        if t in comp.G:
                            key = ('rq', i, j, t)
                            add(src, (key, ()), 1)
                            root(key, (nextpush(i, j), (t,)))
                            continue
                    if len(st) - 1 < H:
                        add(src, (nextpush(i, j), st + (f,)), 1)
            elif isbase and r.u == top:
                key = ('g', i)
                add(('*', st), (key, ()), lam * r.w)
                root(key, ('*', (r.v,)))
    for key, tgt in root_out.items():
        add((key, ()), tgt, 1)
    return edges


def micro_macro(comp, edges, stack, i, lam):
    """Follow the deterministic micro run of macro i from ('*', stack)."""
    r = comp.rules[i]
    first = ('*', stack)
    if r.kind == 'gr':
        nxt = [v for v, w in edges.get(first, []) if v[0] == ('g', i)]
    else:
        tgt = '*' if not r.C else (i, 'p', 0)
        nxt = [v for v, w in edges.get(first, []) if v == (tgt, stack)]
    if not nxt:
        return None
    cur = nxt[0]
    steps = 0
    while cur[0] != '*':
        succ = edges.get(cur, [])
        assert len(succ) <= 1, ('nondeterministic micro step', cur, succ)
        if not succ:
            return None
        cur = succ[0][0]
        steps += 1
        assert steps < 1000
    return cur[1]


# ---------------------------------------------------------------- linear algebra helpers
def sccs(nodes, succ):
    index, low, onst, st, out = {}, {}, set(), [], []
    c = 0
    for root in nodes:
        if root in index:
            continue
        index[root] = low[root] = c
        c += 1
        st.append(root)
        onst.add(root)
        work = [(root, iter(succ(root)))]
        while work:
            v, it = work[-1]
            adv = False
            for w in it:
                if w not in index:
                    index[w] = low[w] = c
                    c += 1
                    st.append(w)
                    onst.add(w)
                    work.append((w, iter(succ(w))))
                    adv = True
                    break
                if w in onst:
                    low[v] = min(low[v], index[w])
            if adv:
                continue
            work.pop()
            if work:
                u = work[-1][0]
                low[u] = min(low[u], low[v])
            if low[v] == index[v]:
                comp = []
                while True:
                    w = st.pop()
                    onst.discard(w)
                    comp.append(w)
                    if w == v:
                        break
                out.append(comp)
    return out


def cyclic_components(nodes, adj):
    comps = sccs(nodes, lambda u: [v for v, _ in adj.get(u, [])])
    res = []
    for cp in comps:
        s = set(cp)
        if len(cp) > 1 or any(v == cp[0] for v, _ in adj.get(cp[0], [])):
            res.append((cp, s))
    return res


def bareiss_ok(cp, s, adj):
    idx = {u: k for k, u in enumerate(cp)}
    n = len(cp)
    den = 1
    for u in cp:
        for v, w in adj.get(u, []):
            if v in s:
                den = lcm(den, Fraction(w).denominator)
    A = [[0] * n for _ in range(n)]
    for k in range(n):
        A[k][k] = den
    for u in cp:
        for v, w in adj.get(u, []):
            if v in s:
                A[idx[u]][idx[v]] -= int(Fraction(w) * den)
    prev = 1
    for k in range(n):
        if A[k][k] <= 0:
            return False
        akk = A[k][k]
        rk = A[k]
        for i in range(k + 1, n):
            ri = A[i]
            aik = ri[k]
            for j in range(k + 1, n):
                ri[j] = (ri[j] * akk - aik * rk[j]) // prev
        prev = akk
    return True


def rho_bracket(cp, s, adj, iters=20000, tol=1e-11):
    idx = {u: k for k, u in enumerate(cp)}
    n = len(cp)
    lst = [[(idx[v], float(w)) for v, w in adj.get(u, []) if v in s] for u in cp]
    x = [1.0] * n
    lo, hi = 0.0, float('inf')
    for _ in range(iters):
        y = [x[k] + sum(w * x[j] for j, w in lst[k]) for k in range(n)]
        rat = [y[k] / x[k] for k in range(n)]
        lo, hi = min(rat) - 1.0, max(rat) - 1.0
        mx = max(y)
        x = [v / mx for v in y]
        if hi - lo < tol:
            break
    return lo, hi


def rho_max(nodes, adj):
    lo, hi = 0.0, 0.0
    for cp, s in cyclic_components(nodes, adj):
        a, b = rho_bracket(cp, s, adj)
        lo, hi = max(lo, a), max(hi, b)
    return lo, hi


def fin_exact(nodes, adj):
    return all(bareiss_ok(cp, s, adj) for cp, s in cyclic_components(nodes, adj))


# ---------------------------------------------------------------- random systems
WEIGHTS = [Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3),
           Fraction(3, 4), Fraction(1)]


def rand_ground(rng, consts, h):
    if h == 0 or rng.random() < 0.45:
        return rng.choice(consts)
    return (rand_ground(rng, consts, h - 1), rand_ground(rng, consts, h - 1))


def rand_system(rng, consts, hcap):
    pool = [rand_ground(rng, consts, hcap - 1) for _ in range(rng.randint(2, 4))]
    gpool = [rand_ground(rng, consts, hcap) for _ in range(rng.randint(2, 4))]
    rules = []
    for _ in range(rng.randint(2, 5)):
        if rng.random() < 0.25:
            rules.append(Rule('gr', rng.choice(gpool), rng.choice(gpool),
                              rng.choice(WEIGHTS)))
            continue
        d = 0 if rng.random() < 0.08 else rng.randint(1, hcap)

        def frames():
            out = []
            for i in range(d):
                cands = [p for p in pool if height(p) <= hcap - i - 1] or consts
                out.append((rng.randrange(2), rng.choice(cands)))
            return out
        rules.append(Rule('one', frames(), frames(), rng.choice(WEIGHTS)))
    return rules


def ground_support(rules, H):
    consts = set()
    for r in rules:
        sides = [r.u, r.v] if r.kind == 'gr' else [f[1] for f in r.C + r.D]
        for t in sides:
            for x in subterms(t, set()):
                if not isinstance(x, tuple):
                    consts.add(x)
    consts = sorted(consts) + [FB]
    level = list(consts)
    for _ in range(H):
        level = list(consts) + [(x, y) for x in level for y in level]
    return level


def words(k, n):
    if n == 0:
        yield ()
        return
    for w in words(k, n - 1):
        for i in range(k):
            yield w + (i,)


def main():
    stats = dict(systems=0, words=0, solvable=0, faithful_tests=0, sound_tests=0,
                 representable=0, terms=0, cyclic=0, near_tests=0, acyclic=0,
                 basepop=0, basepush=0, ground=0, micro_float=0, max_mult=0,
                 micro_macro_tests=0, max_S=0, max_universe=0)
    configs = [(['a', 'b'], 2, 260 * SCALE, 6601), (['a'], 3, 40 * SCALE, 6602),
               (['a', 'b', 'c'], 2, 60 * SCALE, 6603)]
    for consts, hcap, trials, seed in configs:
        rng = random.Random(seed)
        for _ in range(trials):
            rules = rand_system(rng, consts, hcap)
            comp = Compiler(rules)
            H = comp.H
            S = ground_support(rules, H)
            stats['systems'] += 1
            stats['max_S'] = max(stats['max_S'], len(S))
            for t in S:
                assert height(t) <= H
            ev = dict(basepop=0, basepush=0, ground=0)
            # (2) faithfulness on canonical representations
            for t in S:
                stats['terms'] += 1
                c = comp.canon(t)
                if c is None:
                    continue
                stats['representable'] += 1
                assert comp.denote(c) == t and comp.is_canonical(c)
                assert len(c) - 1 <= H
                for r in rules:
                    d = r.step(t)
                    if d is not None:
                        assert height(d) <= H
                    m = comp.macro(c, r, ev)
                    stats['faithful_tests'] += 1
                    assert (d is None) == (m is None), (rules, t, c)
                    if m is not None:
                        assert m == comp.canon(d), (t, c, m, d)
            # soundness on every stack, and the macro tables
            U = comp.universe()
            stats['max_universe'] = max(stats['max_universe'], len(U))
            T = []
            ev2 = dict(basepop=0, basepush=0, ground=0)
            for r in rules:
                tab = {}
                for st in U:
                    m = comp.macro(st, r, ev2)
                    if m is not None:
                        stats['sound_tests'] += 1
                        assert r.step(comp.denote(st)) == comp.denote(m)
                        tab[st] = m
                T.append(tab)
            for k in ev:
                stats[k] += ev[k]
            # ground support transitions
            Sset = set(S)
            ST = []
            for r in rules:
                tab = {}
                for t in S:
                    d = r.step(t)
                    if d is not None:
                        assert d in Sset
                        tab[t] = d
                ST.append(tab)
            # (1) word-level comparison
            nmax = 4 if len(rules) <= 4 else 3
            for n in range(1, nmax + 1):
                for w in words(len(rules), n):
                    stats['words'] += 1
                    a = sym_solvable(rules, w)
                    b = False
                    for t in S:
                        x = t
                        for i in w:
                            x = ST[i].get(x)
                            if x is None:
                                break
                        if x == t:
                            b = True
                            break
                    mult = 0
                    for st in U:
                        x = st
                        for i in w:
                            x = T[i].get(x)
                            if x is None:
                                break
                        if x == st:
                            mult += 1
                    c = mult > 0
                    assert a == b == c, (rules, w, a, b, c)
                    stats['solvable'] += a
                    stats['max_mult'] = max(stats['max_mult'], mult)
            # micro graph against macro function (small cases)
            if len(U) <= 400:
                edges = micro_graph(comp, Fraction(1))
                for i in range(len(rules)):
                    for st in U:
                        stats['micro_macro_tests'] += 1
                        assert micro_macro(comp, edges, st, i, 1) == T[i].get(st)
            # (3) finiteness near the threshold
            adjS = {}
            for i, r in enumerate(rules):
                for t, d in ST[i].items():
                    adjS.setdefault(t, []).append((d, r.w))
            cyc = cyclic_components(S, adjS)
            if not cyc:
                stats['acyclic'] += 1
                for lam in (Fraction(1), Fraction(8)):
                    assert fin_micro(comp, lam), (rules, 'acyclic but micro infinite')
                continue
            stats['cyclic'] += 1
            lo, hi = rho_max(S, adjS)
            if hi - lo > 1e-8:
                stats['skipped_noconv'] = stats.get('skipped_noconv', 0) + 1
                continue
            rho = (lo + hi) / 2
            for sgn in (-1, 1):
                lam = Fraction((1 + sgn * 1e-3) / rho).limit_denominator(10 ** 5)
                adjL = {u: [(v, lam * w) for v, w in lst] for u, lst in adjS.items()}
                fs = fin_exact(S, adjL)
                assert fs == (sgn < 0), ('float threshold wrong', rho, lam)
                fm = fin_micro(comp, lam)
                stats['near_tests'] += 1
                assert fm == fs, (rules, lam, fs, fm)
                # (4) float spectral radius of the expanded micro graph
                if len(U) <= 150:
                    edges = micro_graph(comp, lam)
                    nodes = list(edges.keys())
                    mlo, mhi = rho_max(nodes, edges)
                    if mhi < 1 - 1e-9 or mlo > 1 + 1e-9:
                        stats['micro_float'] += 1
                        assert (mhi < 1) == fm, ('micro float vs Schur', mlo, mhi, fm)
    for k, v in stats.items():
        print(f'{k}={v}')
    print('PASS')


if __name__ == '__main__':
    sys.setrecursionlimit(10000)
    main()
