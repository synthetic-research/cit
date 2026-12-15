"""The check C9: the coefficient of two clauses of degree 1 on one symbol.

    python3 -I -B complexity.py

For P = [c+(t_1), ..., c+(t_n)] and Q = [c-(u_1), ..., c-(u_n)], each of
degree 1 and weight 1, executed under closure on {c}, the lemma on two clauses
says that the coefficient of z^2 [ ] in (zP + zQ)_c is the number of
permutations s of 1..n for which the equations t_i = u_s(i), with P and Q
renamed apart, have a common unifier; that every class of degree 2 has the
residual [ ] and no automorphism but the identity; and that nothing has
degree 1.  The theorem on computing a coefficient gives closed forms:

  (1) ground terms: prod over t of m_t! if the lists agree up to order,
      and 0 otherwise;
  (2) separated variables: the permanent of the 0/1 matrix M, on the
      construction t_i = <m_i1, ..., m_in> with symbols 0 and 1, and
      u_j = <y_j1, ..., 1 at position j, ..., y_jn>;
  (3) shared variables: (k!)^|E| chi_q(G), with chi_q(G) the number of proper
      colourings of G with q colours, for the construction with q colours and
      k = q(q - 1) - 1 padding literals per edge (q = 3 in the paper; q = 2
      is a smaller instance of the same construction).

Four computations are compared:
  - the algebra side, tsalg.execute, for n <= 6;
  - the enumeration side, interactions.weighted_image, for n <= 6, which also
    reports the classes and their automorphism groups;
  - a count of the solvable permutations by backtracking, for every case,
    with its own unification algorithm (test code, which shares no code with
    terms.unify);
  - the closed form, computed by brute force: multiplicities, the permanent
    over all permutations, and colourings over all maps.

Terms are those of terms.py: ('var', x), ('sym', f) and ('pair', t, u);
<s_1, ..., s_n> is (s_1, (s_2, ... (s_n, nil))).
"""

import itertools
import math
import os
import random
import sys
import time
from collections import Counter
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import tsalg as alg                                              # noqa: E402
from interactions import weighted_image                          # noqa: E402
from terms import NIL, lit, pair, rename, sym, var               # noqa: E402

ROWS = []
SMALL = 6          # the algebra and enumeration sides run for n <= SMALL


def row(check, what, ok, cases, seconds, note=''):
    ROWS.append((check, what, 'pass' if ok else 'FAIL', str(cases),
                 '%.1f' % seconds, note))
    print('  => %s %s: %s' % (check, what, 'pass' if ok else 'FAIL'))


def tup(*entries):
    """The term <s_1, ..., s_n> = (s_1, (s_2, ... (s_n, nil)))."""
    t = NIL
    for s in reversed(entries):
        t = pair(s, t)
    return t


# ------------------------------------------------ test code: backtracking

class Bindings:
    """Unification with the occurs check and an undo trail.  Test code,
    written separately from terms.unify."""

    def __init__(self):
        self.value = {}
        self.trail = []

    def walk(self, t):
        while t[0] == 'var' and t[1] in self.value:
            t = self.value[t[1]]
        return t

    def occurs(self, name, t):
        t = self.walk(t)
        if t[0] == 'var':
            return t[1] == name
        if t[0] == 'pair':
            return self.occurs(name, t[1]) or self.occurs(name, t[2])
        return False

    def bind(self, name, t):
        self.value[name] = t
        self.trail.append(name)

    def unify(self, a, b):
        stack = [(a, b)]
        while stack:
            s, t = stack.pop()
            s, t = self.walk(s), self.walk(t)
            if s == t:
                continue
            if s[0] == 'var':
                if self.occurs(s[1], t):
                    return False
                self.bind(s[1], t)
            elif t[0] == 'var':
                if self.occurs(t[1], s):
                    return False
                self.bind(t[1], s)
            elif s[0] == 'pair' and t[0] == 'pair':
                stack.append((s[1], t[1]))
                stack.append((s[2], t[2]))
            else:
                return False
        return True

    def undo(self, mark):
        while len(self.trail) > mark:
            del self.value[self.trail.pop()]


def count_solvable(ts, us):
    """The number of permutations s with t_i = u_s(i) solvable for all i, the
    two lists renamed apart, by backtracking over the positions of Q."""
    ts = [rename(t, lambda x: ('P', x)) for t in ts]
    us = [rename(u, lambda x: ('Q', x)) for u in us]
    n = len(ts)
    assert len(us) == n
    b = Bindings()
    used = [False] * n

    def extend(j):
        if j == n:
            return 1
        total = 0
        for i in range(n):
            if used[i]:
                continue
            mark = len(b.trail)
            if b.unify(us[j], ts[i]):
                used[i] = True
                total += extend(j + 1)
                used[i] = False
            b.undo(mark)
        return total

    return extend(0)


# ------------------------------------------------------ the two sides

def both_sides(ts, us):
    """The coefficient of z^2 [ ] by the algebra side and by the enumeration
    side, with the further claims of the lemma checked on each side."""
    P = [lit('c', '+', t) for t in ts]
    Q = [lit('c', '-', u) for u in us]
    S = alg.element((1, 1, P), (1, 1, Q))
    X = alg.execute({'c'}, S, 2)
    algebra = X.get((2, alg.ONE), Fraction(0))
    algebra_ok = all(n == 2 and C == alg.ONE for n, C in X)
    image, counts = weighted_image({'c'}, [(1, 1, P), (1, 1, Q)], 2)
    enumeration = image.get((2, ()), Fraction(0))
    enumeration_ok = (all(n == 2 and C == () for n, C in image)
                      and counts['solvable classes with |Aut| > 1'] == 0
                      and counts['solvable classes'] == enumeration)
    return algebra, enumeration, algebra_ok and enumeration_ok


def compare(ts, us, closed, sides):
    """Compare the backtracking count, the closed form and, if asked, the two
    sides.  Returns (agree, count)."""
    count = count_solvable(ts, us)
    agree = count == closed
    if sides:
        algebra, enumeration, ok = both_sides(ts, us)
        agree = agree and ok and algebra == count and enumeration == count
    return agree, count


# ------------------------------------------------------ the constructions

def permanent(M):
    n = len(M)
    return sum(all(M[i][s[i]] for i in range(n))
               for s in itertools.permutations(range(n)))


def separated_instance(M):
    """t_i = <m_i1, ..., m_in>, ground; u_j = <y_j1, ..., 1, ..., y_jn>."""
    n = len(M)
    ts = [tup(*[sym('1' if M[i][k] else '0') for k in range(n)]) for i in range(n)]
    us = [tup(*[sym('1') if k == j else var('y%d_%d' % (j, k)) for k in range(n)])
          for j in range(n)]
    return ts, us


def colouring_instance(E, q):
    """The construction of part (3) with q colours: for each edge r = (a, b),
    P has c+<g_r, i, j> for the ordered pairs of distinct colours, and Q has
    c-<g_r, x_a, x_b> and q(q - 1) - 1 padding literals c-<g_r, y, y'>."""
    colours = [sym('k%d' % i) for i in range(1, q + 1)]
    ts, distinguished, padding = [], [], []
    for r, (a, b) in enumerate(E):
        g = sym('g%d' % r)
        for i in colours:
            for j in colours:
                if i != j:
                    ts.append(tup(g, i, j))
        distinguished.append(tup(g, var('x%s' % a), var('x%s' % b)))
        for s in range(q * (q - 1) - 1):
            padding.append(tup(g, var('y%d_%d' % (r, s)), var('z%d_%d' % (r, s))))
    return ts, distinguished + padding


def chi(V, E, q):
    """The number of proper colourings of the graph (V, E) with q colours."""
    return sum(all(colour[a] != colour[b] for a, b in E)
               for colour in (dict(zip(V, c))
                              for c in itertools.product(range(q), repeat=len(V))))


def random_graph(rng, vertices, p, max_edges=None):
    """A random graph without isolated vertices, as (V, E), or None."""
    E = [(a, b) for a in range(vertices) for b in range(vertices)
         if a < b and rng.random() < p]
    if max_edges is not None:
        rng.shuffle(E)
        E = sorted(E[:max_edges])
    V = sorted({a for e in E for a in e})
    return (V, E) if E else None


# ------------------------------------------------------ the check

def check_ground(rng, cases=200):
    begin = time.perf_counter()
    alphabet = [sym('p'), sym('q'), sym('r'), pair(sym('g'), sym('p')),
                pair(sym('g'), sym('q'))]
    ok, nonzero, sided = True, 0, 0
    for _ in range(cases):
        n = rng.randint(1, SMALL)
        ts = [rng.choice(alphabet) for _ in range(n)]
        if rng.random() < 0.5:
            us = ts[:]
            rng.shuffle(us)
        else:
            us = [rng.choice(alphabet) for _ in range(n)]
        if Counter(ts) == Counter(us):
            closed = math.prod(math.factorial(m) for m in Counter(ts).values())
        else:
            closed = 0
        agree, count = compare(ts, us, closed, sides=True)
        ok = ok and agree
        nonzero += count != 0
        sided += 1
    row('C9a', 'ground: coefficient = prod m_t! or 0', ok,
        '%d (%d nonzero), n <= %d, all four computations' % (cases, nonzero, SMALL),
        time.perf_counter() - begin)


def check_separated(rng, cases=120):
    begin = time.perf_counter()
    ok, nonzero = True, 0
    for _ in range(cases):
        n = rng.randint(1, SMALL)
        M = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
        ts, us = separated_instance(M)
        agree, count = compare(ts, us, permanent(M), sides=True)
        ok = ok and agree
        nonzero += count != 0
    row('C9b', 'separated: coefficient = perm(M)', ok,
        '%d random 0/1 matrices (%d nonzero), n <= %d, all four computations'
        % (cases, nonzero, SMALL), time.perf_counter() - begin)


def check_shared(rng):
    begin = time.perf_counter()
    ok, small, large, nonzero = True, 0, 0, 0
    # q = 2, at most three edges: n = 2|E| <= 6, all four computations
    tries = 0
    while small < 40 and tries < 1000:
        tries += 1
        graph = random_graph(rng, rng.randint(2, 4), 0.6, max_edges=3)
        if graph is None:
            continue
        V, E = graph
        ts, us = colouring_instance(E, 2)
        agree, count = compare(ts, us, chi(V, E, 2), sides=True)
        ok = ok and agree
        small += 1
        nonzero += count != 0
    row('C9c', 'shared, 2 colours: coefficient = chi_2(G)', ok,
        '%d random graphs with at most 3 edges (%d 2-colourable), all four computations'
        % (small, nonzero), time.perf_counter() - begin)
    begin = time.perf_counter()
    ok2, nonzero2 = True, 0
    for _ in range(60):
        graph = random_graph(rng, rng.randint(2, 6), 0.45)
        if graph is None:
            continue
        V, E = graph
        ts, us = colouring_instance(E, 2)
        agree, count = compare(ts, us, chi(V, E, 2), sides=False)
        ok2 = ok2 and agree
        large += 1
        nonzero2 += count != 0
    row('C9c', 'shared, 2 colours, larger graphs', ok2,
        '%d random graphs with up to 6 vertices (%d 2-colourable), count and closed form'
        % (large, nonzero2), time.perf_counter() - begin)
    graphs = [
        ('P2', [0, 1], [(0, 1)], True),
        ('P3', [0, 1, 2], [(0, 1), (1, 2)], False),
        ('K3', [0, 1, 2], [(0, 1), (1, 2), (0, 2)], False),
        ('K4', [0, 1, 2, 3], [(a, b) for a in range(4) for b in range(4) if a < b], False),
    ]
    for name, V, E, sides in graphs:
        begin = time.perf_counter()
        ts, us = colouring_instance(E, 3)
        closed = math.factorial(5) ** len(E) * chi(V, E, 3)
        agree, count = compare(ts, us, closed, sides=sides)
        row('C9d', 'shared, 3 colours, %s: coefficient = (5!)^|E| chi_3(G)' % name, agree,
            'n = %d, count %d%s' % (len(ts), count,
                                    ', all four computations' if sides else
                                    ', count and closed form'),
            time.perf_counter() - begin)


def main():
    begin = time.perf_counter()
    check_ground(random.Random(91))
    check_separated(random.Random(92))
    check_shared(random.Random(93))
    headers = ('check', 'what', 'result', 'cases', 'seconds', 'note')
    widths = [max(len(r[i]) for r in ROWS + [headers]) for i in range(len(headers))]
    print()
    print(' | '.join(h.ljust(wd) for h, wd in zip(headers, widths)))
    print('-+-'.join('-' * wd for wd in widths))
    for r in ROWS:
        print(' | '.join(c.ljust(wd) for c, wd in zip(r, widths)))
    print('\nall passed: %s; total %.1f s' % (all(r[2] == 'pass' for r in ROWS),
                                             time.perf_counter() - begin))


if __name__ == '__main__':
    main()
