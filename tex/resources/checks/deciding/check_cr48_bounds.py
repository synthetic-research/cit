#!/usr/bin/env python3
"""Checks for the two arithmetic halves of one-variable PosSLP-completeness.

Stdlib only.
  (A) the single-query sign filter: R_j(x) = (x/B_{j-1} + B_{j-1}/x)/2 maps
      [1, B_j] into [1, B_{j-1}] with the sign kept; Newton steps then bring
      |y| into [1, 1 + 1/(4k)]; and "all N_j > 0" iff sum y_j > k - 1.
      Also the magnitude bound |2N-1| <= B_{s0+1} for an SLP with s0 gates.
  (B) the lower bound: a signed SLP is split into A - B, layered with copy
      gates, normalised (q_0 = 1/2, q_{d+1} = q_d^2/2) with complements, and
      E = (1 - p_A) + p_B satisfies E < 1 iff N > 0.  The nonnegative circuit
      for E is compiled into padded pending-gate root rules (one variable,
      same depth, size preserving), and the total weight of all ground rule
      paths from the reset output back to the empty stack is computed by
      memoised search over actual ground states; it must equal E exactly.
"""
import random
import sys
from fractions import Fraction
from math import ceil, log2

# ---------------------------------------------------------------- SLPs
def rand_slp(rng, ngates):
    gates = [('c', 0), ('c', 1)]
    for _ in range(ngates):
        op = rng.choice(['+', '-', '*', '*'])
        a = rng.randrange(len(gates))
        b = rng.randrange(len(gates))
        gates.append((op, a, b))
    return gates


def eval_slp(gates):
    val = []
    for g in gates:
        if g[0] == 'c':
            val.append(g[1])
        else:
            op, a, b = g
            x, y = val[a], val[b]
            val.append(x + y if op == '+' else x - y if op == '-' else x * y)
    return val


# ---------------------------------------------------------------- (A) sign filter
def B(i):
    return 1 << (1 << i)


def sign_filter(xs, s):
    k = len(xs)
    ys = []
    for x in xs:
        assert x != 0 and abs(x) <= B(s)
        y = Fraction(x)
        sg = 1 if x > 0 else -1
        for j in range(s, 0, -1):
            b = B(j - 1)
            assert 1 <= abs(y) <= B(j)
            y = (y / b + b / y) / 2
            assert 1 <= abs(y) <= b and (y > 0) == (sg > 0)
        r = ceil(log2(4 * k)) + 1
        for _ in range(r):
            assert 1 <= abs(y) <= 2
            y = (y + 1 / y) / 2
            assert (y > 0) == (sg > 0)
        assert 1 <= abs(y) <= 1 + Fraction(1, 4 * k), (x, y)
        ys.append(y)
    return sum(ys) > k - 1


def check_A(rng, stats):
    # magnitude bound for SLP outputs
    for _ in range(3000):
        n = rng.randint(1, 7)
        g = rand_slp(rng, n)
        v = eval_slp(g)
        s0 = len(g)
        for N in v:
            assert abs(2 * N - 1) <= B(s0 + 1)
        stats['slp_bound'] += 1
    # filter on random integers with every magnitude scale
    for _ in range(400):
        s = rng.randint(1, 5)
        k = rng.randint(1, 5)
        xs = []
        for _ in range(k):
            mode = rng.random()
            if mode < 0.2:
                m = 1
            elif mode < 0.4:
                m = B(s)
            else:
                m = rng.randint(1, B(s))
            xs.append(m if rng.random() < 0.6 else -m)
        assert sign_filter(xs, s) == all(x > 0 for x in xs)
        stats['filter_cases'] += 1
        stats['filter_values'] += k
    # filter on actual SLP outputs N_j via x_j = 2N_j - 1
    for _ in range(200):
        k = rng.randint(1, 4)
        Ns, s = [], 0
        for _ in range(k):
            g = rand_slp(rng, rng.randint(1, 3))
            Ns.append(eval_slp(g)[-1])
            s = max(s, len(g) + 1)
        xs = [2 * N - 1 for N in Ns]
        assert sign_filter(xs, s) == all(N > 0 for N in Ns)
        stats['filter_slp_cases'] += 1


# ---------------------------------------------------------------- (B) lower bound
def split(gates):
    """Signed SLP -> nonnegative circuit; each gate g gives (A_g, B_g)."""
    nn = []  # nonnegative gates: ('c', v) | ('+', a, b) | ('*', a, b)

    def new(g):
        nn.append(g)
        return len(nn) - 1
    zero, one = new(('c', 0)), new(('c', 1))
    pair = []
    for g in gates:
        if g[0] == 'c':
            pair.append((one if g[1] == 1 else zero, zero))
            continue
        op, a, b = g
        (A1, B1), (A2, B2) = pair[a], pair[b]
        if op == '+':
            pair.append((new(('+', A1, A2)), new(('+', B1, B2))))
        elif op == '-':
            pair.append((new(('+', A1, B2)), new(('+', B1, A2))))
        else:
            pair.append((new(('+', new(('*', A1, A2)), new(('*', B1, B2)))),
                         new(('+', new(('*', A1, B2)), new(('*', B1, A2))))))
    return nn, pair[-1]


def eval_nn(nn):
    v = []
    for g in nn:
        v.append(g[1] if g[0] == 'c' else
                 v[g[1]] + v[g[2]] if g[0] == '+' else v[g[1]] * v[g[2]])
    return v


def layer(nn, outs):
    """Insert copy gates: returns levels[d] = list of (kind, args) and the
    positions of the outputs at the final level."""
    lev = [0] * len(nn)
    for i, g in enumerate(nn):
        lev[i] = 0 if g[0] == 'c' else 1 + max(lev[g[1]], lev[g[2]])
    D = max(lev[o] for o in outs)
    # node (i, d) = gate i carried to level d by copies
    nodes = {}
    levels = [[] for _ in range(D + 1)]

    def at(i, d):
        key = (i, d)
        if key in nodes:
            return nodes[key]
        if d == lev[i]:
            g = nn[i]
            if g[0] == 'c':
                item = ('c', g[1])
            else:
                item = (g[0], at(g[1], d - 1), at(g[2], d - 1))
        else:
            assert d > lev[i]
            item = ('copy', at(i, d - 1))
        levels[d].append(item)
        nodes[key] = (d, len(levels[d]) - 1)
        return nodes[key]
    res = [at(o, D) for o in outs]
    return levels, res, D


def normalise(levels, D):
    """Exact normalised values p and complements c, and scale q_d."""
    q = [Fraction(1, 2)]
    for d in range(D):
        q.append(q[d] * q[d] / 2)
    p = [[None] * len(levels[d]) for d in range(D + 1)]
    val = [[None] * len(levels[d]) for d in range(D + 1)]
    for d in range(D + 1):
        for k, item in enumerate(levels[d]):
            if item[0] == 'c':
                val[d][k] = item[1]
                p[d][k] = Fraction(item[1], 2)
                continue
            if item[0] == 'copy':
                (d1, k1), = item[1:]
                val[d][k] = val[d1][k1]
                p[d][k] = p[d1][k1] * q[d - 1] / 2
            elif item[0] == '+':
                (d1, k1), (d2, k2) = item[1:]
                val[d][k] = val[d1][k1] + val[d2][k2]
                p[d][k] = q[d - 1] * (p[d1][k1] + p[d2][k2]) / 2
            else:
                (d1, k1), (d2, k2) = item[1:]
                val[d][k] = val[d1][k1] * val[d2][k2]
                p[d][k] = p[d1][k1] * p[d2][k2] / 2
            assert p[d][k] == q[d] * val[d][k]
            assert 0 <= p[d][k] <= 1
    return p, q, val


class Circ:
    """Nonnegative circuit with gate kinds: one, half, zero, sum, avg, prod."""
    def __init__(self):
        self.g = []

    def add(self, *g):
        self.g.append(g)
        return len(self.g) - 1

    def value(self):
        v = []
        for g in self.g:
            k = g[0]
            v.append(Fraction(1) if k == 'one' else Fraction(1, 2) if k == 'half'
                     else Fraction(0) if k == 'zero'
                     else v[g[1]] + v[g[2]] if k == 'sum'
                     else (v[g[1]] + v[g[2]]) / 2 if k == 'avg'
                     else v[g[1]] * v[g[2]])
        return v


def build_E(levels, D, outA, outB):
    """Nonnegative circuit for E = (1 - p_A) + p_B with complements."""
    C = Circ()
    one, half, zero = C.add('one'), C.add('half'), C.add('zero')
    qg = [(half, half)]  # (q_d gate, complement gate)
    for d in range(D):
        a, ca = qg[d]
        t = C.add('prod', a, half)                       # q_d / 2
        ct = C.add('sum', ca, C.add('prod', a, half))    # 1 - q_d/2 = (1-q_d) + q_d (1 - 1/2)
        g = C.add('prod', a, t)
        cg = C.add('sum', ca, C.add('prod', a, ct))
        qg.append((g, cg))
    pg = [[None] * len(levels[d]) for d in range(D + 1)]

    def prod_c(x, cx, y, cy):
        return C.add('prod', x, y), C.add('sum', cx, C.add('prod', x, cy))
    for d in range(D + 1):
        for k, item in enumerate(levels[d]):
            if item[0] == 'c':
                pg[d][k] = (half, half) if item[1] == 1 else (zero, one)
                continue
            if item[0] == 'copy':
                (d1, k1), = item[1:]
                x, cx = pg[d1][k1]
                y, cy = prod_c(x, cx, *qg[d - 1])
                pg[d][k] = prod_c(y, cy, half, half)
            elif item[0] == '+':
                (d1, k1), (d2, k2) = item[1:]
                a, ca = pg[d1][k1]
                b, cb = pg[d2][k2]
                av, cav = C.add('avg', a, b), C.add('avg', ca, cb)
                pg[d][k] = prod_c(*qg[d - 1], av, cav)
            else:
                (d1, k1), (d2, k2) = item[1:]
                a, ca = pg[d1][k1]
                b, cb = pg[d2][k2]
                y, cy = prod_c(a, ca, b, cb)
                pg[d][k] = prod_c(y, cy, half, half)
    (dA, kA), (dB, kB) = outA, outB
    E = C.add('sum', pg[dA][kA][1], pg[dB][kB][0])
    return C, E, pg


# ---- the padded pending-gate rules (H4 study 26 layout)
PAD, NIL = 'pad', 'nil'


def P(t, k):
    for _ in range(k):
        t = (PAD, t)
    return t


def rec(j, payload):
    return (('q', j), payload)


def gate_sym(i):
    return ('g', i)


def size(t):
    return 1 + size(t[0]) + size(t[1]) if isinstance(t, tuple) and len(t) == 2 \
        and not (isinstance(t[0], str) and t[0] in ('q', 'g')) else 1


def compile_pending(C, out):
    """Rules (lhs, rhs, weight) with the variable 'X'; m = number of gates."""
    m = len(C.g)
    rules = []
    X = 'X'
    for j in range(1, m + 1):
        p = m - j
        for i, g in enumerate(C.g):
            lhs = rec(j, P((gate_sym(i), X), p))
            k = g[0]
            if k in ('one', 'half'):
                rules.append((lhs, rec(j - 1, P(X, p + 1)),
                              Fraction(1) if k == 'one' else Fraction(1, 2)))
            elif k in ('sum', 'avg'):
                w = Fraction(1) if k == 'sum' else Fraction(1, 2)
                for c in (g[1], g[2]):
                    rules.append((lhs, rec(j, P((gate_sym(c), X), p)), w))
            elif k == 'prod' and j < m:
                rules.append((lhs, rec(j + 1, P((gate_sym(g[1]), (gate_sym(g[2]), X)), p - 1)),
                              Fraction(1)))
    reset = (rec(0, P(NIL, m)), rec(1, P((gate_sym(out), NIL), m - 1)), Fraction(1))
    return rules, reset


def leaf(t):
    return not (isinstance(t, tuple) and len(t) == 2 and not (
        isinstance(t[0], str) and t[0] in ('q', 'g')))


def var_depths(t, d=0, acc=None):
    acc = [] if acc is None else acc
    if t == 'X':
        acc.append(d)
    elif not leaf(t):
        var_depths(t[0], d + 1, acc)
        var_depths(t[1], d + 1, acc)
    return acc


def nodes(t):
    return 1 if leaf(t) else 1 + nodes(t[0]) + nodes(t[1])


def match(pat, t, s):
    if pat == 'X':
        s['X'] = t
        return True
    if leaf(pat):
        return pat == t
    if leaf(t):
        return False
    return match(pat[0], t[0], s) and match(pat[1], t[1], s)


def subst(pat, s):
    if pat == 'X':
        return s['X']
    if leaf(pat):
        return pat
    return (subst(pat[0], s), subst(pat[1], s))


def excursion_weight(rules, reset):
    start, stop = reset[1], reset[0]
    memo = {}
    sys.setrecursionlimit(100000)

    def W(t):
        if t == stop:
            return Fraction(1)
        if t in memo:
            return memo[t]
        memo[t] = None  # cycle guard
        tot = Fraction(0)
        for lhs, rhs, w in rules:
            s = {}
            if match(lhs, t, s):
                nt = subst(rhs, s)
                assert nodes(nt) == nodes(t)
                sub = W(nt)
                assert sub is not None, 'cycle avoiding the reset'
                tot += w * sub
        memo[t] = tot
        return tot
    return W(start), len(memo)


def check_B(rng, stats):
    for trial in range(120):
        g = rand_slp(rng, rng.randint(1, 2))
        N = eval_slp(g)[-1]
        nn, (oA, oB) = split(g)
        v = eval_nn(nn)
        assert v[oA] - v[oB] == N and v[oA] >= 0 and v[oB] >= 0
        levels, (posA, posB), D = layer(nn, [oA, oB])
        p, q, val = normalise(levels, D)
        pA, pB = p[posA[0]][posA[1]], p[posB[0]][posB[1]]
        E = (1 - pA) + pB
        assert (E < 1) == (N > 0)
        assert E == 1 - q[D] * N
        stats['norm_cases'] += 1
        C, Eg, pg = build_E(levels, D, posA, posB)
        cv = C.value()
        for d in range(D + 1):
            for k in range(len(levels[d])):
                x, cx = pg[d][k]
                assert cv[x] == p[d][k] and cv[cx] == 1 - p[d][k]
        assert cv[Eg] == E
        stats['circuit_cases'] += 1
        stats['max_circuit'] = max(stats['max_circuit'], len(C.g))
        if len(C.g) > 70:
            continue
        rules, reset = compile_pending(C, Eg)
        for lhs, rhs, w in rules + [reset]:
            dl, dr = var_depths(lhs), var_depths(rhs)
            assert len(dl) == len(dr) <= 1 and dl == dr
            assert nodes(lhs) == nodes(rhs)
            assert w in (Fraction(1), Fraction(1, 2))
        W, states = excursion_weight(rules, reset)
        assert W == E, (W, E)
        stats['excursion_cases'] += 1
        stats['excursion_states'] += states
        stats['finite_cases'] += (N > 0)


def main():
    rng = random.Random(66048)
    stats = dict(slp_bound=0, filter_cases=0, filter_values=0, filter_slp_cases=0,
                 norm_cases=0, circuit_cases=0, max_circuit=0, excursion_cases=0,
                 excursion_states=0, finite_cases=0)
    check_A(rng, stats)
    check_B(rng, stats)
    for k, v in stats.items():
        print(f'{k}={v}')
    print('PASS')


if __name__ == '__main__':
    main()
