"""Largest residuals at rank at most 2: a bounded check.

Statements checked: Theorem "Largest residuals" (label comp:residual-size)
and Corollary "Two closed forms" (label comp:closed-forms).  For h >= 1 and
m >= 2h + 1, with m_o the largest odd number <= m, the largest argument of
a residual of a path of balanced flows of rank <= 2 whose arguments have at
most m nodes and height at most h has exactly
    M(m, h) = 2h + 1 + sum_{d=1}^{h-1} d * a(d),  a(d) = min(m_o - 1 - 2d, 2^(h-d)),
nodes.  This script checks, from the definitions (Robinson unification with
the occurs check; the principal product of a path computed all at once):
 (1) the witness path below is a path of such flows, and the left argument
     of its residual has exactly M(m, h) nodes, for h <= 8 and
     2h + 1 <= m <= 2h + 24;
 (2) for (m, h) in SMALL, the maximum over all such paths of flows over one
     symbol c equals M(m, h): the gain of a step depends only on the right
     argument of the product so far, so the maximum is a longest path in a
     finite graph, computed by value iteration;
 (3) M(m, h) = 2^(h+1) - 1 exactly when m >= 2^(h-1) + 3 (2 <= h <= 14,
     all m up to 2^h + 2), and M(2h + 1, h) = (h^3 + 5h + 3)/3 (h <= 60).
It does not check the upper bound for larger (m, h); the paper proves it.
The witness, with P_0(z) = z, P_{k+1}(z) = (P_k(z), c), and X_d a ground
term of height <= h - d - 1 with a(d) - 1 nodes:
    F_k     = [P_k((y0, y1)), P_k((y1, y0))]                    0 <= k <= h-2
    C_{k,d} = [P_k((y0, P_{d-k-1}((y1, X_d)))), P_k((y0, P_{d-k}(y1)))]
                                                                k < d <= h-2
    J_k     = [P_k((y0, P_{h-k-2}((c, c)))), P_{k+1}(y0)]       0 <= k <= h-2
    Z       = [P_{h-1}((c, c)), c]
in the order F_0 C_{0,1} .. C_{0,h-2} J_0 F_1 C_{1,2} .. J_1 ... F_{h-2} J_{h-2} Z.
"""
import itertools

SMALL = [(3, 1), (5, 1), (5, 2), (7, 2), (7, 3), (9, 3)]


def is_var(t): return isinstance(t, int)
def size(t): return 1 + size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1
def height(t): return 1 + max(height(t[0]), height(t[1])) if isinstance(t, tuple) else 0


def occ(t, d=0):
    if is_var(t): return [(t, d)]
    if isinstance(t, tuple): return occ(t[0], d + 1) + occ(t[1], d + 1)
    return []


def balanced(f, m, h):
    a, b = occ(f[0]), occ(f[1])
    return (len(a) <= 2 and sorted(a) == sorted(b) and len({v for v, _ in a}) == len(a)
            and all(size(t) <= m and height(t) <= h for t in f))


def walk(t, s):
    while is_var(t) and t in s: t = s[t]
    return t


def resolve(t, s):
    t = walk(t, s)
    return (resolve(t[0], s), resolve(t[1], s)) if isinstance(t, tuple) else t


def occurs(v, t, s):
    t = walk(t, s)
    return t == v if is_var(t) else isinstance(t, tuple) and (occurs(v, t[0], s) or occurs(v, t[1], s))


def unify(eqs):
    s, stack = {}, list(eqs)
    while stack:
        a, b = stack.pop()
        a, b = walk(a, s), walk(b, s)
        if a == b: continue
        if is_var(a) or is_var(b):
            v, t = (a, b) if is_var(a) else (b, a)
            if occurs(v, t, s): return None
            s[v] = t
        elif isinstance(a, tuple) and isinstance(b, tuple):
            stack += [(a[0], b[0]), (a[1], b[1])]
        else: return None
    return s


def shift(t, k):
    if is_var(t): return t + k
    return (shift(t[0], k), shift(t[1], k)) if isinstance(t, tuple) else t


def canon(t, names=None):
    names = {} if names is None else names
    if is_var(t): return names.setdefault(t, len(names))
    return (canon(t[0], names), canon(t[1], names)) if isinstance(t, tuple) else t


def product(path):
    fl = [(shift(a, 10 * i), shift(b, 10 * i)) for i, (a, b) in enumerate(path)]
    s = unify([(fl[j][1], fl[j + 1][0]) for j in range(len(fl) - 1)])
    return None if s is None else (resolve(fl[0][0], s), resolve(fl[-1][1], s))


def M(m, h):
    mo = m if m % 2 else m - 1
    return 2 * h + 1 + sum(d * min(mo - 1 - 2 * d, 2 ** (h - d)) for d in range(1, h))


def P(k, z):
    for _ in range(k): z = (z, 'c')
    return z


def ground(n, K):
    """A ground term with n (odd) nodes and height <= K: grow shallowest leaf."""
    t = 'c'
    while size(t) < n:
        def grow(u, d, depth):
            if u == 'c' and d == depth: return ('c', 'c'), True
            if isinstance(u, tuple):
                l, ok = grow(u[0], d + 1, depth)
                if ok: return (l, u[1]), True
                r, ok = grow(u[1], d + 1, depth)
                if ok: return (u[0], r), True
            return u, False
        for depth in range(K):
            t, ok = grow(t, 0, depth)
            if ok: break
        else: raise AssertionError('no room')
    return t


def witness(m, h):
    mo = m if m % 2 else m - 1
    y, y2, x, z = 0, 1, 2, 3
    path = []
    for k in range(h - 1):
        path.append((P(k, (y, y2)), P(k, (y2, y))))
        for d in range(k + 1, h - 1):
            X = ground(min(mo - 2 * d, 2 ** (h - d) + 1) - 2, h - d - 1)
            path.append((P(k, (x, P(d - k - 1, (z, X)))), P(k, (x, P(d - k, z)))))
        path.append((P(k, (x, P(h - k - 2, ('c', 'c')))), P(k + 1, x)))
    path.append((P(h - 1, ('c', 'c')), 'c'))
    return path


def terms(m, h):
    out = ['c', 0, 1]
    if h > 0:
        sub = terms(m, h - 1)
        out += [(a, b) for a in sub for b in sub
                if size((a, b)) <= m and not (set(occ(a)) and {v for v, _ in occ(a)} & {v for v, _ in occ(b)})]
    return out


def exhaustive(m, h):
    flows = {(canon(a, n), canon(b, n)) for a in terms(m, h) for b in terms(m, h)
             for n in [{}] if balanced((a, b), m, h)}
    lefts = {}
    for a, b in flows: lefts.setdefault(a, []).append(b)
    states, todo, edges = set(), [canon(b) for _, b in flows], {}
    while todo:
        s = todo.pop()
        if s in states: continue
        states.add(s)
        edges[s] = []
        for a, bs in lefts.items():
            th = unify([(s, shift(a, 10))])
            if th is None: continue
            gain = size(resolve(s, th)) - size(s)
            for b in bs:
                n = canon(resolve(shift(b, 10), th))
                assert height(n) <= h
                edges[s].append((gain, n))
                todo.append(n)
    V = dict.fromkeys(states, 0)
    for it in itertools.count():
        new = {s: max([V[s]] + [g + V[n] for g, n in edges[s]]) for s in states}
        if new == V: break
        assert it <= len(states) + 5, 'positive cycle'
        V = new
    return len(flows), max(size(a) + V[canon(b)] for a, b in flows)


cases = 0
for h in range(1, 9):
    for m in range(2 * h + 1, 2 * h + 25):
        path = witness(m, h)
        assert all(balanced(f, m, h) for f in path), (m, h)
        res = product(path)
        assert res is not None and size(res[0]) == M(m, h), (m, h)
        cases += 1
print('witness: %d cases (h <= 8, 2h+1 <= m <= 2h+24), residual = M(m,h) in each: PASS' % cases)
for m, h in SMALL:
    n, best = exhaustive(m, h)
    assert best == M(m, h), (m, h, best)
    print('exhaustive m=%d h=%d: %d flows, maximum %d = M(m,h): PASS' % (m, h, n, best))
for h in range(2, 15):
    for m in range(2 * h + 1, 2 ** h + 3):
        assert (M(m, h) == 2 ** (h + 1) - 1) == (m >= 2 ** (h - 1) + 3), (m, h)
assert all(3 * M(2 * h + 1, h) == h ** 3 + 5 * h + 3 for h in range(1, 61))
print('complete-tree threshold (h <= 14) and M(2h+1,h) = (h^3+5h+3)/3 (h <= 60): PASS')
print('M(15,4) = %d; the bound (1+m)h(h+1)/2+m of Theorem "Polynomial residuals" at (15,4) = %d' % (M(15, 4), 16 * 4 * 5 // 2 + 15))
