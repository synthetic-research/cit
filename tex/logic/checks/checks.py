"""Run the checks of the paper's claims and print a table.

    python3 -I checks.py            run every check
    python3 -I checks.py C1 C3      run only the named checks

The algebra side is tsalg.py and the enumeration side interactions.py; they
share only terms.py.  The power series, the graph walks, the brute-force
canonical form and the second unification algorithm in this file are test
code, independent of both sides.
"""

import os
import random
import sys
import time
from fractions import Fraction as Q
from itertools import permutations
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import tsalg as alg                                              # noqa: E402
from interactions import execution                               # noqa: E402
from terms import (NIL, app, canonical, lit, pair, rename,      # noqa: E402
                   show_configuration, sym, unify, substitute, var)

ROWS = []


def row(check, what, ok, degrees, cases, seconds, note=''):
    ROWS.append((check, what, 'pass' if ok else 'FAIL', degrees, str(cases),
                 '%.1f' % seconds, note))
    print('  => %s %s: %s' % (check, what, 'pass' if ok else 'FAIL'))


def clauses_of(S):
    """The clause list of a graded element, for the enumeration side."""
    return [(c, n, C) for (n, C), c in sorted(S.items())]


def mu_execution(A, S, N, groupoid_weight=True):
    """mu(P_A) by enumeration, for the programme P of the clauses of S."""
    return execution(A, clauses_of(S), N, groupoid_weight)[0]


def show_element(F, indent='      ', limit=12):
    if not F:
        return indent + '0'
    lines = ['%s%s z^%d %s' % (indent, c, n, show_configuration(C))
             for (n, C), c in sorted(F.items())]
    if len(lines) > limit:
        lines = lines[:limit] + ['%s... (%d terms in all)' % (indent, len(F))]
    return '\n'.join(lines)


def show_series(s):
    terms = ['%s z^%d' % (c, n) for n, c in enumerate(s) if c]
    return ' + '.join(terms) if terms else '0'


def coefficient(F, items, N):
    """The series in z of the coefficients of the configuration [items] in F."""
    C = canonical(items)
    return [F.get((n, C), Q(0)) for n in range(N + 1)]


def names_of(t):
    """Variable names of a term or literal (test code)."""
    if t[0] == 'var':
        return {t[1]}
    if t[0] == 'pair':
        return names_of(t[1]) | names_of(t[2])
    if t[0] == 'lit':
        return names_of(t[3])
    return set()


def random_variant(rng, items):
    """A random permutation and renaming of a list of items."""
    names = sorted({v for item in items for v in names_of(item)}, key=repr)
    fresh = ['v%d' % i for i in range(len(names))]
    rng.shuffle(fresh)
    new = dict(zip(names, fresh))
    result = [rename(item, lambda v: new[v]) for item in items]
    rng.shuffle(result)
    return result


# ======================================================= random series

WEIGHTS = [Q(1), Q(1), Q(1, 2), Q(2, 3), Q(3), Q(1, 5)]


def random_term(rng, depth=2):
    """Variables x, y; constants p, q; the unary function symbol f."""
    if depth == 0 or rng.random() < 0.6:
        return rng.choice([var('x'), var('y'), sym('p'), sym('q')])
    return app('f', random_term(rng, depth - 1))


def random_item(rng, symbols):
    if symbols and rng.random() < 0.8:
        argument = NIL if rng.random() < 0.2 else random_term(rng)
        return lit(rng.choice(symbols), rng.choice('+-'), argument)
    return random_term(rng)


def random_series(rng, symbols, clauses=(2, 3), items=(1, 3), degree_two=0.15):
    terms = []
    for _ in range(rng.randint(*clauses)):
        listing = [random_item(rng, symbols) for _ in range(rng.randint(*items))]
        degree = 2 if rng.random() < degree_two else 1
        terms.append((rng.choice(WEIGHTS), degree, listing))
    return alg.element(*terms)


def has_pair(A, S):
    """Has some symbol of A both a + and a - occurrence in S?"""
    signs = {(e[1], e[2]) for (_, C) in S for e in C if e[0] == 'lit' and e[1] in A}
    return any((f, '+') in signs and (f, '-') in signs for f in A)


def series_with_pairs(rng, symbols, groups, tries=50, **options):
    """A random series with a possible pair on each set of symbols in
    `groups`, if one turns up within `tries` attempts."""
    for _ in range(tries):
        S = random_series(rng, symbols, **options)
        if all(has_pair(G, S) for G in groups):
            break
    return S


def size(S):
    return sum(len(C) for (_, C) in S)


def nonempty_subsets(symbols):
    result = []
    for mask in range(1, 2 ** len(symbols)):
        result.append(frozenset(s for i, s in enumerate(symbols) if mask >> i & 1))
    return result


# ================================================ C0: the shared code

def serialise(items):
    """Number the variables in order of first appearance (test code)."""
    numbering = {}

    def walk(t):
        if t[0] == 'var':
            numbering.setdefault(t[1], len(numbering))
            return ('var', numbering[t[1]])
        if t[0] == 'pair':
            left = walk(t[1])
            return ('pair', left, walk(t[2]))
        if t[0] == 'lit':
            return ('lit', t[1], t[2], walk(t[3]))
        return t
    return tuple(walk(item) for item in items)


def naive_canonical(items):
    """The definition by brute force: the least serialisation over all orderings."""
    return min(serialise(order) for order in permutations(items))


def unify_by_elimination(equations):
    """A second unification algorithm (Martelli and Montanari): each solved
    equation x = t is applied at once to all the other equations."""
    def replace(name, s, t):
        if t[0] == 'var':
            return s if t[1] == name else t
        if t[0] == 'pair':
            return ('pair', replace(name, s, t[1]), replace(name, s, t[2]))
        return t
    todo, solved = list(equations), {}
    while todo:
        t, u = todo.pop()
        if t == u:
            continue
        if t[0] != 'var' and u[0] == 'var':
            t, u = u, t
        if t[0] == 'var':
            if t[1] in names_of(u):
                return None
            todo = [(replace(t[1], u, l), replace(t[1], u, r)) for l, r in todo]
            solved = {n: replace(t[1], u, s) for n, s in solved.items()}
            solved[t[1]] = u
        elif t[0] == 'pair' and u[0] == 'pair':
            todo += [(t[1], u[1]), (t[2], u[2])]
        else:
            return None
    return solved


def apply_solved(solved, t):
    if t[0] == 'var':
        return solved.get(t[1], t)
    if t[0] == 'pair':
        return ('pair', apply_solved(solved, t[1]), apply_solved(solved, t[2]))
    return t


def check_C0(rng):
    print('C0. The shared code: canonical form and unification')
    start = time.perf_counter()
    x, y, w = var('x'), var('y'), var('w')
    small = [x, y, w, sym('a'), app('f', x), app('f', y), pair(x, y), pair(y, x), pair(x, x)]

    def small_item():
        if rng.random() < 0.6:
            return lit('c', rng.choice('+-'), rng.choice(small))
        return rng.choice(small)
    pool = [[small_item() for _ in range(rng.randint(1, 6))] for _ in range(400)]
    canon = [canonical(L) for L in pool]
    naive = [naive_canonical(L) for L in pool]
    ok = True
    for L, c, nv in zip(pool, canon, naive):
        if naive_canonical(list(c)) != nv:          # canonical(L) represents L
            ok = False
        if canonical(random_variant(rng, L)) != c:  # and is invariant
            ok = False
    equal_pairs, pairs = 0, 0
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            if len(pool[i]) == len(pool[j]):
                pairs += 1
                if (canon[i] == canon[j]) != (naive[i] == naive[j]):
                    ok = False
                equal_pairs += naive[i] == naive[j]
    # long lists, too long for brute force: invariance under random variants,
    # and lists that cannot be variants of L get a different canonical form:
    # L with two of its variables made equal (one variable fewer), and L with
    # the sign of one literal flipped (other signs)
    long_lists = [[small_item() for _ in range(rng.randint(7, 15))] for _ in range(300)]
    for L in long_lists:
        c = canonical(L)
        if any(canonical(random_variant(rng, L)) != c for _ in range(3)):
            ok = False
        if len(c) != len(L) or canonical(list(c)) != c:
            ok = False
        names = sorted({v for item in L for v in names_of(item)}, key=repr)
        if len({v for item in c for v in names_of(item)}) != len(names):
            ok = False
        if len(names) >= 2:
            u, v = rng.sample(names, 2)
            if canonical([rename(item, lambda n: u if n == v else n) for item in L]) == c:
                ok = False
        literals = [i for i, item in enumerate(L) if item[0] == 'lit']
        if literals:
            i = rng.choice(literals)
            flipped = list(L)
            flipped[i] = ('lit', L[i][1], '-' if L[i][2] == '+' else '+', L[i][3])
            if canonical(flipped) == c:
                ok = False
    print('    %d short lists against brute force: %d pairs of equal length, %d of them the same '
          'configuration; %d long lists (7-15 items): 3 random variants each, one merge of two '
          'variables, one sign flip' % (len(pool), pairs, equal_pairs, len(long_lists)))
    row('C0a', 'canonical form = least serialisation (brute force)', ok, '-',
        '%d short lists, %d pairs, %d long lists' % (len(pool), pairs, len(long_lists)),
        time.perf_counter() - start)

    start = time.perf_counter()

    def unif_term(depth):
        if depth == 0 or rng.random() < 0.4:
            return rng.choice([x, y, w, sym('a'), sym('b')])
        if rng.random() < 0.5:
            return app('f', unif_term(depth - 1))
        return pair(unif_term(depth - 1), unif_term(depth - 1))
    ok, solvable, cases = True, 0, 3000
    for _ in range(cases):
        equations = [(unif_term(3), unif_term(3)) for _ in range(rng.randint(1, 3))]
        theta, solved = unify(equations), unify_by_elimination(equations)
        if (theta is None) != (solved is None):
            ok = False
            continue
        if theta is None:
            continue
        solvable += 1
        sides = [s for eq in equations for s in eq]
        if any(substitute(theta, t) != substitute(theta, u) for t, u in equations):
            ok = False
        if any(apply_solved(solved, t) != apply_solved(solved, u) for t, u in equations):
            ok = False
        whole1, whole2 = sym('nil'), sym('nil')
        for s in sides:
            whole1 = pair(substitute(theta, s), whole1)
            whole2 = pair(apply_solved(solved, s), whole2)
        if serialise([whole1]) != serialise([whole2]):   # equal up to renaming
            ok = False
    print('    %d equation lists, %d solvable' % (cases, solvable))
    row('C0b', 'unification = second algorithm, up to renaming', ok, '-',
        '%d lists (%d solvable)' % (cases, solvable), time.perf_counter() - start)


# ================================================ C1: small examples

def check_C1():
    print('C1. Small examples')
    start = time.perf_counter()
    N = 6
    x, a, b = var('x'), sym('a'), sym('b')
    P = alg.element((1, 1, [lit('c', '+', x), app('d', x)]), (1, 1, [lit('c', '-', a)]))
    Pb = alg.add(P, alg.element((1, 1, [lit('c', '-', b)])))
    J = alg.element((1, 1, [lit('c', '+', x), lit('e', '+', x)]),
                    (1, 1, [lit('c', '-', a)]), (1, 1, [lit('e', '-', b)]))
    L = alg.element((1, 1, [lit('b', '+', x), lit('b', '-', x)]))
    cases = [
        ('S = [c+(x), d(x)] + [c-(a)], on c', {'c'}, P,
         alg.element((1, 2, [app('d', a)]))),
        ('S + [c-(b)], on c', {'c'}, Pb,
         alg.element((1, 2, [app('d', a)]), (1, 2, [app('d', b)]))),
        ('J = [c+(x), e+(x)] + [c-(a)] + [e-(b)], on c', {'c'}, J,
         alg.element((1, 2, [lit('e', '+', a)]), (1, 1, [lit('e', '-', b)]))),
        ('J, on e', {'e'}, J,
         alg.element((1, 2, [lit('c', '+', b)]), (1, 1, [lit('c', '-', a)]))),
        ('J, on {c, e}', {'c', 'e'}, J, {}),
        ('[b+(x), b-(x)], on b', {'b'}, L,
         alg.element(*[(Q(1, n), n, []) for n in range(1, N + 1)])),
    ]
    ok = True
    for name, A, S, expected in cases:
        SA = alg.execute(A, S, N)
        E = mu_execution(A, S, N)
        good = SA == expected and E == expected
        ok = ok and good
        print('    %-45s S_A = mu(P_A) = expected: %s' % (name, good))
        print(show_element(SA))
    eps = alg.augmentation(alg.execute({'b'}, L, N))
    good = eps == {n: Q(1, n) for n in range(1, N + 1)}
    print('    epsilon([b+(x), b-(x)]_b) = -log(1 - z): %s' % good)
    ok = ok and good
    row('C1', 'small examples: S_A = mu(P_A) = hand value', ok, 'z^1..z^%d' % N,
        len(cases) + 1, time.perf_counter() - start)


# =============================================== C2: executing twice

def truncate(F, N):
    return {key: c for key, c in F.items() if key[0] <= N}


def check_C2(N=10, N_enumeration=8):
    print('C2. Executing twice')
    a, d = sym('a'), sym('d')
    bp, bm, ep, em = lit('b', '+'), lit('b', '-'), lit('e', '+'), lit('e', '-')
    X = alg.element((1, 1, [bp, bm, ep]), (1, 1, [em, a]), (1, 1, [em, d]))

    def closed_form(w):
        """By hand: S_{b,e} = -log(1 - w z) [] - log(1 - z^2 ([a] + [d]) / (1 - w z)),
        so z^(2n+m) [a^k d^(n-k)] has C(n,k) C(n+m-1,m) w^m / n."""
        terms = [(w ** m / m, m, []) for m in range(1, N + 1) if w]
        for n in range(1, N // 2 + 1):
            for k in range(n + 1):
                for m in range(N - 2 * n + 1):
                    c = Q(comb(n, k) * comb(n + m - 1, m)) * w ** m / n
                    if c:
                        terms.append((c, 2 * n + m, [a] * k + [d] * (n - k)))
        return alg.element(*terms)

    for w in (Q(0), Q(1, 3)):
        start = time.perf_counter()
        S = X if not w else alg.add(X, alg.element((w, 1, [bp, bm])))
        after_b, after_e = alg.execute({'b'}, S, N), alg.execute({'e'}, S, N)
        both = alg.execute({'b', 'e'}, S, N)
        e_after_b = alg.execute({'e'}, after_b, N)
        b_after_e = alg.execute({'b'}, after_e, N)
        expected = closed_form(w)
        ok = both == e_after_b == b_after_e == expected
        label = 'X' if not w else 'X + %s z [b+, b-]' % w
        print('    S = %s: S_{b,e} = (S_b)_e = (S_e)_b = closed form: %s (%d terms)'
              % (label, ok, len(both)))
        for name, F in (('S_{b,e}', both), ('(S_b)_e', e_after_b),
                        ('(S_e)_b', b_after_e)):
            print('      %s  [a, d]: %s' % (name, show_series(coefficient(F, [a, d], N))))
            print('      %s  [a, a, d]: %s' % (name, show_series(coefficient(F, [a, a, d], N))))
        row('C2', 'executing twice, S = ' + label, ok, 'z^1..z^%d' % N, 3,
            time.perf_counter() - start, 'all three = closed form')
        # the same with the enumeration, also on the staged series,
        # whose clauses have degrees above 1 and weights 1/n
        start = time.perf_counter()
        M = N_enumeration
        pairs = [('mu(P_{b,e})', mu_execution({'b', 'e'}, S, M), both),
                 ('mu(P_b)', mu_execution({'b'}, S, M), after_b),
                 ('mu(P_e)', mu_execution({'e'}, S, M), after_e),
                 ('mu((P_b)_e)', mu_execution({'e'}, truncate(after_b, M), M), e_after_b),
                 ('mu((P_e)_b)', mu_execution({'b'}, truncate(after_e, M), M), b_after_e)]
        good = all(E == truncate(SA, M) for _, E, SA in pairs)
        print('      enumeration: %s; S_b has %d clauses, S_e has %d'
              % (', '.join('%s = S_A: %s' % (name, E == truncate(SA, M)) for name, E, SA in pairs),
                 len(truncate(after_b, M)), len(truncate(after_e, M))))
        row('C2', 'same, by enumeration (5 mu(P_A) = S_A)', good, 'z^1..z^%d' % M, 5,
            time.perf_counter() - start)


# ================================================== C3: correspondence

def hand_picked(N):
    x, y = var('x'), var('y')
    a, b = sym('a'), sym('b')

    def d(t):
        return app('d', t)

    def e(t):
        return app('e', t)

    def f(t):
        return app('f', t)

    def c(s, t=NIL):
        return lit('c', s, t)
    return [
        ('loop, shared x: [c+(x), c-(x), d(x)]', {'c'},
         alg.element((1, 1, [c('+', x), c('-', x), d(x)])),
         alg.element(*[(Q(1, n), n, [d(x)] * n) for n in range(1, N + 1)])),
        ('loop, constant: [c+(x), c-(a), d(x)]', {'c'},
         alg.element((1, 1, [c('+', x), c('-', a), d(x)])),
         alg.element(*[(Q(1, n), n, [d(a)] * n) for n in range(1, N + 1)])),
        ('parallel pairs: [c+, c+] + [c-, c-]', {'c'},
         alg.element((1, 1, [c('+'), c('+')]), (1, 1, [c('-'), c('-')])),
         alg.element(*[(Q(4 ** k, 2 * k), 2 * k, []) for k in range(1, N // 2 + 1)])),
        ('parallel pairs: [c+(x), c+(y), (x, y)] + [c-(a), c-(b)]', {'c'},
         alg.element((1, 1, [c('+', x), c('+', y), pair(x, y)]), (1, 1, [c('-', a), c('-', b)])),
         None),
        ('shared x: [a+(x), b+(x)] + [a-(y), b-(y)]', {'a', 'b'},
         alg.element((1, 1, [lit('a', '+', x), lit('b', '+', x)]),
                     (1, 1, [lit('a', '-', y), lit('b', '-', y)])),
         alg.element(*[(Q(1, k), 2 * k, []) for k in range(1, N // 2 + 1)])),
        ('shared x, kept literal: [c+(x), e+(x)] + [c-(f(y)), y]', {'c'},
         alg.element((1, 1, [c('+', x), lit('e', '+', x)]), (1, 1, [c('-', f(y)), y])),
         alg.element((1, 2, [lit('e', '+', f(y)), y]))),
        ('occurs check, loop: [c+(x), c-(f(x))]', {'c'},
         alg.element((1, 1, [c('+', x), c('-', f(x))])), {}),
        ('occurs check, cycles: [a+(x), b+(f(x))] + [a-(y), b-(y)]', {'a', 'b'},
         alg.element((1, 1, [lit('a', '+', x), lit('b', '+', f(x))]),
                     (1, 1, [lit('a', '-', y), lit('b', '-', y)])), {}),
        ('weights 2/3, 5, 1/2', {'c'},
         alg.element((Q(2, 3), 1, [c('+', x), d(x)]), (5, 1, [c('-', a)]),
                     (Q(1, 2), 1, [c('-', f(y)), e(y)])),
         alg.element((Q(10, 3), 2, [d(a)]), (Q(1, 3), 2, [d(f(y)), e(y)]))),
        ('degree 2: 1/2 z^2 [c+(x), c-(x), d(x)]', {'c'},
         alg.element((Q(1, 2), 2, [c('+', x), c('-', x), d(x)])),
         alg.element(*[(Q(1, 2 ** n * n), 2 * n, [d(x)] * n) for n in range(1, N // 2 + 1)])),
        ('loops and links: [c+(x), c-(a), d(x)] + [c-(y), c+(f(y))]', {'c'},
         alg.element((1, 1, [c('+', x), c('-', a), d(x)]), (1, 1, [c('-', y), c('+', f(y))])),
         None),
        ('mixed: 2 [a+(x), a-(f(y)), (x, y)] + 1/3 [a+(f(p)), a-(q)]', {'a'},
         alg.element((2, 1, [lit('a', '+', x), lit('a', '-', f(y)), pair(x, y)]),
                     (Q(1, 3), 1, [lit('a', '+', f(sym('p'))), lit('a', '-', sym('q'))])),
         None),
    ]


RANDOM_BATCHES = [('2-3 clauses of 1-3 items', 600, 6, (2, 3), (1, 3)),
                  ('3 clauses of 3 items', 150, 6, (3, 3), (3, 3))]


def check_C3(rng, batches=RANDOM_BATCHES):
    print('C3. Correspondence S_A = mu(P_A)')
    start = time.perf_counter()
    N = 6
    ok = True
    for name, A, S, expected in hand_picked(N):
        SA = alg.execute(A, S, N)
        E, counts = execution(A, clauses_of(S), N)
        good = SA == E and (expected is None or SA == expected)
        ok = ok and good
        print('    %-58s %s  (%d classes, %d solvable, %d of them with |Aut| > 1)'
              % (name, 'S_A = mu(P_A)' + (' = hand value' if expected is not None else '')
                 if good else 'MISMATCH', counts['classes'], counts['solvable classes'],
                 counts['solvable classes with |Aut| > 1']))
        print(show_element(SA, limit=6))
    row('C3a', 'S_A = mu(P_A), hand-picked cases', ok, 'z^1..z^%d' % N, len(hand_picked(N)),
        time.perf_counter() - start)

    for title, wanted, N, clauses, items in batches:
        start = time.perf_counter()
        ok, smallest, done = True, None, 0
        nontrivial, symmetric, classes = 0, 0, 0
        while done < wanted:
            A = rng.choice(nonempty_subsets(['a', 'b']))
            S = random_series(rng, ['a', 'b'], clauses=clauses, items=items)
            if not has_pair(A, S):
                continue
            done += 1
            SA = alg.execute(A, S, N)
            E, counts = execution(A, clauses_of(S), N)
            nontrivial += SA != alg.pi(A, S)
            symmetric += counts['solvable classes with |Aut| > 1'] > 0
            classes += counts['classes']
            if SA != E:
                ok = False
                if smallest is None or size(S) < size(smallest[1]):
                    smallest = (A, S, SA, E)
        print('    %s: %d random series, %d with some pair contracted in S_A, '
              '%d with a solvable class with |Aut| > 1; %d connected complete classes in all'
              % (title, done, nontrivial, symmetric, classes))
        note = ''
        if smallest:
            A, S, SA, E = smallest
            print('    smallest mismatch, A = %s:\n%s\n    S_A:\n%s\n    mu(P_A):\n%s'
                  % (sorted(A), show_element(S), show_element(SA), show_element(E)))
            note = 'see output'
        row('C3b', 'S_A = mu(P_A), random: ' + title, ok, 'z^1..z^%d' % N,
            '%d (%d nontrivial, %d with |Aut| > 1)' % (done, nontrivial, symmetric),
            time.perf_counter() - start, note)


# ======================================================= C4: staging

def check_C4(rng, N=5, repeats=6):
    print('C4. Staging')
    symbols = ['a', 'b', 'c']
    subsets = nonempty_subsets(symbols)

    def kind(A, B):
        return ('disjoint' if not A & B else 'equal' if A == B
                else 'nested' if A < B or B < A else 'overlapping')

    def staged_case(A, B, with_test, tries=15):
        """A random S (and a random T without A-literals); unless B is inside
        A, where the second stage has nothing to execute, try for a case where
        both stages contract some pair.  Returns S, T, S_A, (S_A + T)_B
        and whether both stages contracted."""
        for _ in range(tries):
            S = series_with_pairs(rng, symbols, [A, B])
            Tt = {}
            if with_test:
                Tt = random_series(rng, [s for s in symbols if s not in A], clauses=(1, 2))
            first = alg.execute(A, S, N)
            second_input = alg.add(first, Tt)
            second = alg.execute(B, second_input, N)
            both = first != alg.pi(A, S) and second != alg.pi(B, second_input)
            if both or B <= A:
                break
        return S, Tt, first, second, both

    for label, with_test in (('C4a', False), ('C4b', True)):
        start = time.perf_counter()
        ok, cases, kinds, nontrivial, both_stages = True, 0, {}, 0, 0
        for A in subsets:
            for B in subsets:
                for _ in range(repeats):
                    S, Tt, first, staged, both = staged_case(A, B, with_test)
                    kinds[kind(A, B)] = kinds.get(kind(A, B), 0) + 1
                    cases += 1
                    at_once = alg.execute(A | B, alg.add(S, Tt), N)
                    nontrivial += at_once != alg.pi(A | B, alg.add(S, Tt))
                    both_stages += both
                    if staged != at_once:
                        ok = False
                        print('    MISMATCH for A = %s, B = %s:\n%s\n    T:\n%s'
                              % (sorted(A), sorted(B), show_element(S), show_element(Tt)))
        if with_test:
            what = '(S_A + T)_B = (S + T)_{A u B}, T A-free'
        else:
            what = '(S_A)_B = S_{A u B}'
        print('    %s: %d cases %s; %d with some pair contracted, %d with pairs contracted '
              'at both stages' % (what, cases, kinds, nontrivial, both_stages))
        row(label, what, ok, 'z^1..z^%d' % N,
            '%d (%s; %d nontrivial, %d at both stages)'
            % (cases, ', '.join('%d %s' % (v, k) for k, v in sorted(kinds.items())),
               nontrivial, both_stages),
            time.perf_counter() - start)

    start = time.perf_counter()
    x, a = var('x'), sym('a')
    S = alg.element((1, 1, [lit('c', '+', x), lit('e', '+', x)]))
    Tt = alg.element((1, 1, [lit('c', '-', a)]), (1, 1, [lit('e', '-', a)]))
    left = alg.execute({'e'}, alg.add(alg.execute({'c'}, S, N), Tt), N)
    right = alg.execute({'c', 'e'}, alg.add(S, Tt), N)
    fails = left != right
    print('    counterexample: S = z [c+(x), e+(x)], T = z [c-(a)] + z [e-(a)], A = {c}, B = {e}')
    print('      (S_c + T)_e:\n%s\n      (S + T)_{c,e}:\n%s' % (show_element(left), show_element(right)))
    failures, tried = 0, 0
    for A in subsets:
        for B in subsets:
            S = random_series(rng, symbols)
            Tt = random_series(rng, symbols, clauses=(1, 2))
            if not any(e[0] == 'lit' and e[1] in A for (_, C) in Tt for e in C):
                continue
            tried += 1
            failures += alg.execute(B, alg.add(alg.execute(A, S, N), Tt), N) != alg.execute(A | B, alg.add(S, Tt), N)
    print('    random T with an A-literal: the identity fails in %d of %d cases' % (failures, tried))
    row('C4c', 'counterexample when T has an A-literal', fails, 'z^1..z^%d' % N,
        '1 shown; random: fails %d/%d' % (failures, tried), time.perf_counter() - start,
        'identity fails, as it should')


# ============================================ C5: operator identities

def random_element(rng, symbols, paired=(), one_of=(), extra=(0, 2)):
    """A sum of 1 to 3 random configurations of degree 1 with random
    coefficients.  Each configuration holds f^+(.) and f^-(.) for every f in
    `paired`, one literal of random sign for some f in `one_of`, and a few
    random items whose literals have symbols in `symbols`."""
    x, y, w = var('x'), var('y'), var('w')
    arguments = [x, y, w, x, y, sym('p'), app('f', x), app('f', y), pair(x, y), NIL]
    small = [x, y, sym('p'), app('f', x), pair(y, sym('p'))]

    def item():
        if symbols and rng.random() < 0.7:
            return lit(rng.choice(symbols), rng.choice('+-'), rng.choice(arguments))
        return rng.choice(small)
    terms = []
    for _ in range(rng.randint(1, 3)):
        listing = []
        for f in paired:
            listing += [lit(f, '+', rng.choice(arguments)), lit(f, '-', rng.choice(arguments))]
        if one_of:
            listing.append(lit(rng.choice(one_of), rng.choice('+-'), rng.choice(arguments)))
        listing += [item() for _ in range(rng.randint(*extra))]
        terms.append((rng.choice([Q(1), Q(-1, 2), Q(2, 3), Q(3)]), 1, listing))
    return alg.element(*terms)


def check_C5(rng, cases=150):
    print('C5. Operator identities on random elements')
    N = 3
    symbols = ['a', 'b', 'c']
    disjoint = [(A, B) for A in nonempty_subsets(symbols) for B in nonempty_subsets(symbols)
                if not A & B]
    any_pair = [(A, B) for A in nonempty_subsets(symbols) for B in nonempty_subsets(symbols)]
    D, mul, sub, add = alg.D, alg.multiply, alg.subtract, alg.add

    def run(name, test):
        start = time.perf_counter()
        ok, nonzero = True, 0
        for _ in range(cases):
            holds, interesting = test()
            ok = ok and holds
            nonzero += interesting
        print('    %-55s %s (%d of %d cases with nonzero sides)'
              % (name, 'holds' if ok else 'FAILS', nonzero, cases))
        row('C5', name, ok, 'elements of degree 1, N = %d' % N,
            '%d (%d nonzero)' % (cases, nonzero), time.perf_counter() - start)

    def commute():
        A, B = rng.choice(any_pair)
        F = random_element(rng, symbols, paired=[rng.choice(sorted(A)), rng.choice(sorted(B))])
        left = D(A, D(B, F))
        return left == D(B, D(A, F)), bool(left)

    def projection():
        A, B = rng.choice(disjoint)
        F = alg.add(random_element(rng, symbols, paired=[rng.choice(sorted(B))]),
                    random_element(rng, [s for s in symbols if s not in A],
                                   paired=[rng.choice(sorted(B))]))
        left = alg.pi(A, D(B, F))
        return left == D(B, alg.pi(A, F)), bool(left)

    def free_factor():
        A = rng.choice(nonempty_subsets(symbols))
        rest = [s for s in symbols if s not in A]
        F = random_element(rng, symbols, paired=[rng.choice(sorted(A))])
        G = random_element(rng, rest, paired=rest[:1])
        left = D(A, mul(F, G, N))
        return left == mul(D(A, F), G, N), bool(left)

    def second_order():
        A = rng.choice(nonempty_subsets(symbols))
        F, G, H = (random_element(rng, symbols, one_of=sorted(A)) for _ in range(3))
        total = D(A, mul(mul(F, G, N), H, N))
        total = sub(total, mul(D(A, mul(F, G, N)), H, N))
        total = sub(total, mul(D(A, mul(F, H, N)), G, N))
        total = sub(total, mul(D(A, mul(G, H, N)), F, N))
        total = add(total, mul(mul(D(A, F), G, N), H, N))
        total = add(total, mul(mul(D(A, G), F, N), H, N))
        total = add(total, mul(mul(D(A, H), F, N), G, N))
        return total == {}, bool(D(A, mul(mul(F, G, N), H, N)))

    def derivation():
        A = rng.choice(nonempty_subsets(symbols))
        F, G, H = (random_element(rng, symbols, one_of=sorted(A)) for _ in range(3))
        left = alg.bracket(A, F, mul(G, H, N), N)
        right = add(mul(alg.bracket(A, F, G, N), H, N), mul(G, alg.bracket(A, F, H, N), N))
        return left == right, bool(left)

    run('D_A D_B = D_B D_A (any A, B)', commute)
    run('pi_A D_B = D_B pi_A (A, B disjoint)', projection)
    run('D_A(F G) = D_A(F) G (G A-free)', free_factor)
    run('second-order identity for D_A', second_order)
    run('{F, GH}_A = {F, G}_A H + G {F, H}_A', derivation)
    start = time.perf_counter()
    ok = all(D(A, {(0, alg.ONE): Q(1)}) == {} for A in nonempty_subsets(symbols))
    print('    D_A [ ] = 0: %s' % ok)
    row('C5', 'D_A [ ] = 0', ok, '-', 7, time.perf_counter() - start)


# ==================================================== C6: the flow

def check_C6(rng, random_cases=150, N=5):
    print('C6. Flow recursion: pi_A(sum of Psi_k) = S_A')
    start = time.perf_counter()
    ok, cases, uses_bracket = True, 0, 0
    largest_k = {n: 0 for n in range(1, N + 1)}    # largest k with Psi_k != 0 in degree n
    cases_list = [(A, S) for _, A, S, _ in hand_picked(N)]
    while len(cases_list) < len(hand_picked(N)) + random_cases:
        A = rng.choice(nonempty_subsets(['a', 'b']))
        S = random_series(rng, ['a', 'b'])
        if has_pair(A, S):
            cases_list.append((A, S))
    for A, S in cases_list:
        Psi = alg.flow(A, S, N)
        total = {}
        for Psik in Psi:
            total = alg.add(total, Psik)
        good = Psi[-1] == {} and alg.pi(A, total) == alg.execute(A, S, N)
        ok = ok and good
        cases += 1
        for k, Psik in enumerate(Psi):
            for n, _ in Psik:
                largest_k[n] = max(largest_k[n], k)
        uses_bracket += alg.bracket(A, S, S, N) != {}
    print('    %d series (hand-picked and random), %d with {S, S}_A != 0' % (cases, uses_bracket))
    print('    largest k with Psi_k != 0, by degree: %s; the last Psi_k computed (from the bound) '
          'was 0 every time' % ', '.join('z^%d: %d' % (n, k) for n, k in sorted(largest_k.items())))
    row('C6', 'flow: pi_A(sum Psi_k) = S_A', ok, 'z^1..z^%d' % N,
        '%d (%d with fusion)' % (cases, uses_bracket), time.perf_counter() - start)


# ======================================================= C7: graphs

def series_mul(a, b, N):
    c = [Q(0)] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j <= N:
                    c[i + j] += x * y
    return c


def series_log(f, N):
    """log f for a power series with f[0] = 1, from f' = f (log f)'."""
    assert f[0] == 1
    g = [Q(0)] * (N + 1)
    for n in range(1, N + 1):
        g[n] = f[n] - sum(k * g[k] * f[n - k] for k in range(1, n)) / Q(n)
    return g


def series_det(M, N):
    """The determinant of a matrix of power series, by the Leibniz formula."""
    k = len(M)
    total = [Q(0)] * (N + 1)
    for perm in permutations(range(k)):
        sign = 1
        for i in range(k):
            for j in range(i + 1, k):
                if perm[i] > perm[j]:
                    sign = -sign
        term = [Q(1)] + [Q(0)] * N
        for i in range(k):
            term = series_mul(term, M[i][perm[i]], N)
        total = [t + sign * c for t, c in zip(total, term)]
    return total


def owners_of(graphs):
    owners = {}
    for X, edges in graphs.items():
        for t, h, _ in edges:
            owners.setdefault(t, set()).add(X)
            owners.setdefault(h, set()).add(X)
    assert all(len(o) <= 2 for o in owners.values())     # no vertex in three graphs
    return owners


def graph_series(graphs, names):
    """z (sum of the edges) of the graphs in `names`.  An X-edge t -> h is
    [tail-, head+]: the tail is (t_YX)^- if t is also in Y, else out_t^-;
    the head is (h_XY)^+ if h is also in Y, else in_h^+."""
    owners = owners_of(graphs)
    S = {}
    for X in names:
        for t, h, w in graphs[X]:
            Y = (owners[t] - {X} or {None}).pop()
            tail = lit('%s_%s%s' % (t, Y, X), '-') if Y else lit('out_' + t, '-')
            Y = (owners[h] - {X} or {None}).pop()
            head = lit('%s_%s%s' % (h, X, Y), '+') if Y else lit('in_' + h, '+')
            S = alg.add(S, alg.element((w, 1, [tail, head])))
    return S


def cut(graphs, X, Y):
    """The symbols v_XY, v_YX of the vertices shared by the graphs X and Y."""
    owners = owners_of(graphs)
    shared = [v for v in owners if owners[v] == {X, Y}]
    return {'%s_%s%s' % (v, X, Y) for v in shared} | {'%s_%s%s' % (v, Y, X) for v in shared}


def matrix(edges, vertices):
    M = [[Q(0)] * len(vertices) for _ in vertices]
    for t, h, w in edges:
        if t in vertices and h in vertices:
            M[vertices.index(t)][vertices.index(h)] += w
    return M


def minus_log_det_two(F, G, vertices, N):
    """-log det(1 - z^2 F_c G_c) for the cut `vertices`."""
    Fc, Gc = matrix(F, vertices), matrix(G, vertices)
    k = len(vertices)
    M = [[[Q(1 if i == j else 0)] + [Q(0)] * N for j in range(k)] for i in range(k)]
    for i in range(k):
        for j in range(k):
            M[i][j][2] -= sum(Fc[i][l] * Gc[l][j] for l in range(k))
    return [-c for c in series_log(series_det(M, N), N)]


def minus_log_det_states(graphs, N):
    """-log det(1 - T), T the transfer matrix on the states (v, X): at a shared
    vertex v, the next edge is in X.  This counts the alternating cycles."""
    owners = owners_of(graphs)
    states = [(v, X) for v in sorted(owners) if len(owners[v]) == 2 for X in sorted(owners[v])]
    k = len(states)
    M = [[[Q(1 if i == j else 0)] + [Q(0)] * N for j in range(k)] for i in range(k)]
    for i, (v, X) in enumerate(states):
        for t, h, w in graphs[X]:
            if t == v and len(owners[h]) == 2:
                j = states.index((h, (owners[h] - {X}).pop()))
                M[i][j][1] -= w
    return [-c for c in series_log(series_det(M, N), N)]


def walk_sums(graphs, N):
    """The walks from a vertex of one graph only to a vertex of one graph only
    that go on in the other graph at every shared vertex, as the element
    sum of (product of weights) z^length [out_v-, in_h+]."""
    owners = owners_of(graphs)
    terms = []
    for v in sorted(owners):
        if len(owners[v]) != 1:
            continue
        frontier = {(v, min(owners[v])): Q(1)}       # (vertex, graph of the next edge)
        for length in range(1, N + 1):
            new = {}
            for (u, X), c in frontier.items():
                for t, h, w in graphs[X]:
                    if t != u:
                        continue
                    if len(owners[h]) == 2:
                        Y = (owners[h] - {X}).pop()
                        new[(h, Y)] = new.get((h, Y), 0) + c * w
                    else:
                        terms.append((c * w, length, [lit('out_' + v, '-'), lit('in_' + h, '+')]))
            frontier = new
    return alg.element(*terms)


def split_parts(F, N):
    """The [ ] coefficient of F as a series up to z^N, and the rest of F."""
    empty = [F.get((n, alg.ONE), Q(0)) for n in range(N + 1)]
    rest = {key: c for key, c in F.items() if key[1] != alg.ONE}
    return empty, rest


def check_C7(with_three=True):
    print('C7. Graphs (ground)')
    start = time.perf_counter()
    N = 6
    two = {'F': [('p', 'c1', Q(1, 2)), ('c1', 'c2', Q(1, 3)), ('c2', 'c1', Q(2)),
                 ('c2', 'p', Q(1)), ('c1', 'p', Q(1, 4))],
           'G': [('c1', 'c2', Q(1, 5)), ('c2', 'c1', Q(3, 2)), ('c1', 'c1', Q(1, 7)),
                 ('q', 'c2', Q(2, 3)), ('c2', 'q', Q(1))]}
    S = graph_series(two, ['F', 'G'])
    SA = alg.execute(cut(two, 'F', 'G'), S, N)
    empty, rest = split_parts(SA, N)
    logdet = minus_log_det_two(two['F'], two['G'], ['c1', 'c2'], N)
    walks = walk_sums(two, N)
    ok1 = empty == logdet == minus_log_det_states(two, N)
    ok2 = rest == walks
    print('    [ ] coefficient:         %s' % show_series(empty))
    print('    -log det(1 - z^2 F G):   %s' % show_series(logdet))
    print('    two-literal part = alternating walks: %s (%d terms)' % (ok2, len(rest)))
    print(show_element(rest, limit=8))
    row('C7a', 'two graphs: [ ] = -log det(1 - z^2 F_c G_c)', ok1, 'z^1..z^%d' % N, 1,
        time.perf_counter() - start)
    row('C7a', 'two graphs: rest = alternating walks', ok2, 'z^1..z^%d' % N,
        '%d configurations' % len(walks), 0.0)
    start = time.perf_counter()
    ok3 = mu_execution(cut(two, 'F', 'G'), S, N) == SA
    print('    S_A = mu(P_A) on the two graphs: %s' % ok3)
    row('C7a', 'two graphs: S_A = mu(P_A)', ok3, 'z^1..z^%d' % N, 1, time.perf_counter() - start)
    if not with_three:
        return

    start = time.perf_counter()
    N = 6
    three = {'F': [('p', 'u1', Q(1, 2)), ('u1', 'u2', Q(1, 3)), ('w', 'u1', Q(2)), ('u2', 'w', Q(1))],
             'G': [('u2', 'u1', Q(1, 5)), ('u1', 'v', Q(3, 2)), ('v', 'u2', Q(1, 4)),
                   ('v', 'q', Q(1)), ('v', 'v', Q(1, 7))],
             'K': [('v', 'w', Q(1, 3)), ('w', 'v', Q(2, 3)), ('r', 'v', Q(1, 2)),
                   ('w', 'r', Q(3)), ('v', 'v', Q(1, 6))]}
    SF, SG, SK = (graph_series(three, [X]) for X in 'FGK')
    A_FG, A_GK, A_FK = cut(three, 'F', 'G'), cut(three, 'G', 'K'), cut(three, 'F', 'K')
    FG = alg.execute(A_FG, alg.add(SF, SG), N)                 # F::G with its [ ] part
    GK = alg.execute(A_GK, alg.add(SG, SK), N)                 # G::K with its [ ] part
    FG_empty, FG_rest = split_parts(FG, N)
    GK_empty, GK_rest = split_parts(GK, N)
    order1 = alg.execute(A_FK | A_GK, alg.add(FG_rest, SK), N)       # (F::G)::K
    order2 = alg.execute(A_FG | A_FK, alg.add(SF, GK_rest), N)       # F::(G::K)
    E1, R1 = split_parts(order1, N)
    E2, R2 = split_parts(order2, N)
    left = [p + q for p, q in zip(FG_empty, E1)]
    right = [p + q for p, q in zip(GK_empty, E2)]
    whole = alg.execute(A_FG | A_GK | A_FK, alg.add(alg.add(SF, SG), SK), N)
    W_empty, W_rest = split_parts(whole, N)
    checks = [
        ('<<F,G>> + <<F::G,K>> = <<G,K>> + <<F,G::K>>', left == right),
        ('remaining graphs agree', R1 == R2),
        ('both = executing all cuts at once', left == W_empty and R1 == W_rest),
        ('<<F,G>> = -log det(1 - z^2 F_c G_c)',
         FG_empty == minus_log_det_two(three['F'], three['G'], ['u1', 'u2'], N)),
        ('<<G,K>> = -log det(1 - z^2 G_c K_c)',
         GK_empty == minus_log_det_two(three['G'], three['K'], ['v'], N)),
        ('total [ ] = -log det(1 - T) over all cuts', left == minus_log_det_states(three, N)),
        ('remaining graph = walks through all cuts', R1 == walk_sums(three, N)),
        ('mu(P_A) on all cuts at once = S_A', mu_execution(A_FG | A_GK | A_FK, alg.add(alg.add(SF, SG), SK), N) == whole),
        ('mu(P_A) on the second stage of each order = S_A',
         mu_execution(A_FK | A_GK, alg.add(FG_rest, SK), N) == order1
         and mu_execution(A_FG | A_FK, alg.add(SF, GK_rest), N) == order2),
    ]
    print('    <<F,G>> = %s' % show_series(FG_empty))
    print('    <<F::G,K>> = %s' % show_series(E1))
    print('    <<G,K>> = %s' % show_series(GK_empty))
    print('    <<F,G::K>> = %s' % show_series(E2))
    print('    sum, both orders: %s' % show_series(left))
    for name, good in checks:
        print('    %-50s %s' % (name, good))
    ok = all(good for _, good in checks)
    row('C7b', 'three graphs, both orders (%d identities)' % len(checks), ok, 'z^1..z^%d' % N,
        len(checks), time.perf_counter() - start)


# ======================================= C8: presentation invariance

def check_C8(rng, random_cases=60, N=5):
    print('C8. Presentation invariance: a clause split into two labels')
    start = time.perf_counter()
    x, y = var('x'), var('y')
    C = canonical([lit('b', '+', x), lit('b', '-', x)])
    variant = [lit('b', '-', y), lit('b', '+', y)]
    lines, ok = [], True
    for w1, w2 in ((Q(1), Q(1)), (Q(1, 2), Q(1, 3))):
        split = [(w1, 1, variant), (w2, 1, C)]
        merged = [(w1 + w2, 1, C)]
        good = execution({'b'}, split, N)[0] == execution({'b'}, merged, N)[0]
        plain_split = execution({'b'}, split, N, groupoid_weight=False)[0]
        plain_merged = execution({'b'}, merged, N, groupoid_weight=False)[0]
        ok = ok and good
        print('    [b+(x), b-(x)] as two labels, w1 = %s, w2 = %s: mu(P_A), split = merged: %s'
              % (w1, w2, good))
        print('      plain class counts, [ ] coefficient: split %s' % show_series(coefficient(plain_split, [], N)))
        print('                                        merged %s' % show_series(coefficient(plain_merged, [], N)))
        lines.append(plain_split != plain_merged)
    done, broken = 0, 0
    while done < random_cases:
        A = rng.choice(nonempty_subsets(['a', 'b']))
        S = random_series(rng, ['a', 'b'])
        if not has_pair(A, S):
            continue
        done += 1
        clauses = clauses_of(S)
        i = rng.randrange(len(clauses))
        w, n, items = clauses[i]
        w1 = w * rng.choice([Q(1, 3), Q(1, 2), Q(3, 4)])
        split = clauses[:i] + clauses[i + 1:] + [(w1, n, random_variant(rng, list(items))), (w - w1, n, items)]
        good = execution(A, split, N)[0] == execution(A, clauses, N)[0] == alg.execute(A, S, N)
        ok = ok and good
        broken += (execution(A, split, N, groupoid_weight=False)[0]
                   != execution(A, clauses, N, groupoid_weight=False)[0])
    print('    random series, one clause split into two labels: %d cases; '
          'plain class counts differ in %d' % (done, broken))
    row('C8', 'mu(P_A), split labels = merged clause', ok, 'z^1..z^%d' % N,
        2 + done, time.perf_counter() - start)
    row('C8', 'plain class counts break presentation invariance', all(lines),
        'z^1..z^%d' % N,
        '2 shown; random: %d/%d differ' % (broken, done), 0.0, 'breaks, as it should')


# ============================================== C9: the category Prog
# Section 2.  A morphism X -> Y has its literals on X with the opposite
# signs and on Y with their signs; composition executes Y; identities are wires
# [x^-s(V), x'^s(V)].  With the grading each wire used adds one to the
# degree, so the formal identities hold after raising the degree of each
# clause by its number of literals that meet a wire (Remark rem:why-one).

def flip(s):
    return '-' if s == '+' else '+'


def relabel(S, mapping):
    """Relabel the symbols of literals by `mapping`; terms are unchanged."""
    out = {}
    for (n, C), c in S.items():
        items = [('lit', mapping.get(e[1], e[1]), e[2], e[3]) if e[0] == 'lit' else e
                 for e in C]
        key = (n, canonical(items))
        out[key] = out.get(key, 0) + c
    return alg.clean(out)


def raise_degree(S, counted):
    """Raise the degree of each clause by its number of literals that satisfy `counted`."""
    out = {}
    for (n, C), c in S.items():
        k = sum(1 for e in C if e[0] == 'lit' and counted(e))
        out[(n + k, C)] = out.get((n + k, C), 0) + c
    return alg.clean(out)


def wires(ends):
    """The sum of the wires [a^s(V), b^t(V)] over (a, s, b, t), weight 1, degree 1."""
    return alg.element(*[(1, 1, [lit(a, s, var('V')), lit(b, t, var('V'))])
                         for a, s, b, t in ends])


def identity_wires(X, copy_in, copy_out):
    """id_X from the copy copy_in(X) to the copy copy_out(X)."""
    return wires([(copy_in[x], flip(s), copy_out[x], s) for x, s in X.items()])


def morphism_term(rng, depth=2):
    if depth == 0 or rng.random() < 0.55:
        return rng.choice([var('x'), var('y'), sym('p'), sym('q')])
    return app('f', morphism_term(rng, depth - 1))


def random_morphism(rng, dom, cod, clauses=(1, 3), items=(1, 3), plain=0.15):
    """A random morphism dom -> cod, with plain terms now and then."""
    ports = [(x, flip(s)) for x, s in dom.items()] + [(y, s) for y, s in cod.items()]
    terms = []
    for _ in range(rng.randint(*clauses)):
        listing = []
        for _ in range(rng.randint(*items)):
            if rng.random() < plain or not ports:
                listing.append(morphism_term(rng))
            else:
                f, s = rng.choice(ports)
                listing.append(lit(f, s, NIL if rng.random() < 0.2 else morphism_term(rng)))
        terms.append((rng.choice([Q(1), Q(1, 2), Q(2), Q(1, 3)]), 1, listing))
    return alg.element(*terms)


def soft_morphism(rng, dom, cod, clauses=(1, 2), items=(1, 3)):
    """A random morphism whose arguments mostly unify."""
    ports = [(x, flip(s)) for x, s in dom.items()] + [(y, s) for y, s in cod.items()]
    terms = []
    for _ in range(rng.randint(*clauses)):
        listing = [lit(*rng.choice(ports),
                       rng.choice([var('x'), var('y'), var('x'), app('f', var('x')), sym('p')]))
                   for _ in range(rng.randint(*items))]
        terms.append((rng.choice([Q(1), Q(1, 2), Q(2)]), 1, listing))
    return alg.element(*terms)


def check_C9(rng):
    print('C9. The category Prog (Section 2)')
    on = lambda names: (lambda e: e[1] in names)                   # noqa: E731

    # identity laws, on both sides
    start, ok, cases, on_X, on_Y = time.perf_counter(), True, 0, 0, 0
    for _ in range(60):
        X = {'x1': rng.choice('+-'), 'x2': rng.choice('+-')}
        Y = {'y1': rng.choice('+-'), 'y2': rng.choice('+-')}
        F = random_morphism(rng, X, Y)
        N = max(n for n, _ in F) + max(len(C) for _, C in F)
        Xp = {x: x + "'" for x in X}
        S1 = alg.add(identity_wires(X, Xp, {x: x for x in X}), F)
        want1 = truncate(raise_degree(relabel(F, Xp), on(set(Xp.values()))), N)
        Ypp = {y: y + "''" for y in Y}
        S2 = alg.add(F, identity_wires(Y, {y: y for y in Y}, Ypp))
        want2 = truncate(raise_degree(relabel(F, Ypp), on(set(Ypp.values()))), N)
        good = (alg.execute(set(X), S1, N) == want1 == mu_execution(set(X), S1, N)
                and alg.execute(set(Y), S2, N) == want2 == mu_execution(set(Y), S2, N))
        ok = ok and good
        cases += 1
        on_X += any(e[0] == 'lit' and e[1] in X for _, C in F for e in C)
        on_Y += any(e[0] == 'lit' and e[1] in Y for _, C in F for e in C)
    row('C9', 'identity laws: S_A = mu(P_A) = F relabelled', ok, 'z^1..z^4',
        '%d (%d with literals on X, %d on Y)' % (cases, on_X, on_Y),
        time.perf_counter() - start, 'degree raised by the wires used')

    # execution is the trace: S_b = cap o split(S)
    start, ok, cases = time.perf_counter(), True, 0
    for _ in range(40):
        terms = []
        for _ in range(rng.randint(1, 3)):
            listing = []
            for _ in range(rng.randint(1, 3)):
                r = rng.random()
                if r < 0.6:
                    listing.append(lit('b', rng.choice('+-'),
                                       NIL if rng.random() < 0.3 else morphism_term(rng)))
                elif r < 0.85:
                    listing.append(lit('e', '+', morphism_term(rng)))
                else:
                    listing.append(morphism_term(rng))
            terms.append((rng.choice([Q(1), Q(1, 2), Q(2)]), 1, listing))
        S = alg.element(*terms)
        split = {}
        for (n, C), c in S.items():
            items = [('lit', 'b1' if e[2] == '+' else 'b2', e[2], e[3])
                     if e[0] == 'lit' and e[1] == 'b' else e for e in C]
            key = (n, canonical(items))
            split[key] = split.get(key, 0) + c
        left = alg.execute({'b1', 'b2'}, alg.add(alg.clean(split), wires([('b1', '-', 'b2', '+')])), 6)
        right = alg.execute({'b'}, raise_degree(S, lambda e: e[1] == 'b' and e[2] == '+'), 6)
        ok = ok and left == right
        cases += 1
    row('C9', 'S_b = (cap on b1, b2) o split(S)', ok, 'z^1..z^6', cases,
        time.perf_counter() - start, 'degree raised by the b+ literals')

    # zigzag identities
    start, ok = time.perf_counter(), True
    for s in '+-':
        got = alg.execute({'x1', 'x2', 'x3'},
                       alg.add(alg.add(wires([('x0', flip(s), 'x1', s)]), wires([('x2', flip(s), 'x3', s)])),
                               alg.add(wires([('x1', flip(s), 'x2', s)]), wires([('x3', flip(s), 'x4', s)]))), 8)
        ok = ok and got == alg.element((1, 4, [lit('x0', flip(s), var('V')), lit('x4', s, var('V'))]))
    row('C9', 'zigzag: a path of four wires executes to one wire', ok, 'z^1..z^8', 2,
        time.perf_counter() - start)

    # dimension
    start = time.perf_counter()
    got = alg.augmentation(alg.execute({'a', 'b'}, wires([('a', '-', 'b', '+'), ('b', '-', 'a', '+')]), 10))
    row('C9', 'dimension: two wires joined at both ends', got == {2 * m: Q(1, m) for m in range(1, 6)},
        'z^1..z^10', 1, time.perf_counter() - start, 'sum of z^2m / m')

    # associativity
    for label, make, cases_wanted, deep in (
            ('random arguments', lambda X, Y, items: random_morphism(rng, X, Y, clauses=(1, 2), items=items, plain=0.05), 150, 2),
            ('mostly unifiable arguments', lambda X, Y, items: soft_morphism(rng, X, Y, items=items), 60, 3)):
        start, ok, cases, linked = time.perf_counter(), True, 0, 0
        for _ in range(cases_wanted):
            if deep == 2:
                X, Y = {'x1': rng.choice('+-')}, {'y1': rng.choice('+-'), 'y2': rng.choice('+-')}
                Z, W = {'z1': rng.choice('+-'), 'z2': rng.choice('+-')}, {'w1': rng.choice('+-')}
                F, G, K = make(X, Y, (1, 3)), make(Y, Z, (2, 3)), make(Z, W, (1, 3))
            else:
                X, Y = {'x1': rng.choice('+-')}, {'y1': rng.choice('+-')}
                Z, W = {'z1': rng.choice('+-')}, {'w1': rng.choice('+-')}
                F, G, K = make(X, Y, (1, 3)), make(Y, Z, (2, 2)), make(Z, W, (1, 3))
            a = alg.execute(set(Y), alg.add(F, alg.execute(set(Z), alg.add(G, K), 5)), 5)
            b = alg.execute(set(Z), alg.add(alg.execute(set(Y), alg.add(F, G), 5), K), 5)
            c = alg.execute(set(Y) | set(Z), alg.add(alg.add(F, G), K), 5)
            ok = ok and a == b == c
            cases += 1
            linked += any(n >= deep for n, _ in c)
        row('C9', 'associativity, %s' % label, ok, 'z^1..z^5',
            '%d (%d with a composite of %d or more clauses)' % (cases, linked, deep),
            time.perf_counter() - start)

    # tensor
    start, ok, cases, linked = time.perf_counter(), True, 0, 0
    for _ in range(25):
        X, Y, Z = {'x1': '+'}, {'y1': rng.choice('+-')}, {'z1': '-'}
        Xp, Yp, Zp = {'u1': '-'}, {'v1': rng.choice('+-')}, {'t1': '+'}
        F, Fp = random_morphism(rng, X, Y, clauses=(1, 2)), random_morphism(rng, Y, Z, clauses=(1, 2))
        G, Gp = random_morphism(rng, Xp, Yp, clauses=(1, 2)), random_morphism(rng, Yp, Zp, clauses=(1, 2))
        a = alg.execute(set(Y) | set(Yp), alg.add(alg.add(F, G), alg.add(Fp, Gp)), 5)
        b = alg.add(alg.execute(set(Y), alg.add(F, Fp), 5), alg.execute(set(Yp), alg.add(G, Gp), 5))
        ok = ok and a == b
        cases += 1
        linked += any(n >= 2 for n, _ in a)
    row('C9', "(F' + G') o (F + G) = (F' o F) + (G' o G)", ok, 'z^1..z^5',
        '%d (%d with a composite of 2 or more clauses)' % (cases, linked), time.perf_counter() - start)


# =================================================== C10: examples of types

def set_partitions(elements):
    if not elements:
        yield []
        return
    first, rest = elements[0], elements[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def incidence_components(p, q, n):
    """Components of the multigraph with the blocks as vertices and one edge per element."""
    parent = {}

    def find(v):
        while parent.setdefault(v, v) != v:
            v = parent[v]
        return v
    where_p = {i: ('p', k) for k, b in enumerate(p) for i in b}
    where_q = {i: ('q', k) for k, b in enumerate(q) for i in b}
    for v in list(where_p.values()) + list(where_q.values()):
        find(v)
    for i in range(1, n + 1):
        parent[find(where_p[i])] = find(where_q[i])
    comps = {}
    for v in set(where_p.values()) | set(where_q.values()):
        comps.setdefault(find(v), {'vertices': 0, 'edges': 0})['vertices'] += 1
    for i in range(1, n + 1):
        comps[find(where_p[i])]['edges'] += 1
    return list(comps.values())


def at_one(S):
    """A series without loops at z = 1: the coefficients summed over degrees."""
    out = {}
    for (n, C), c in S.items():
        out[C] = out.get(C, 0) + c
    return {C: c for C, c in out.items() if c != 0}


def check_C10():
    print('C10. Partitions, constructors and addresses (Section 4 and the companion note)')
    N = 6
    start, bad, cases, cyclic = time.perf_counter(), [], 0, 0
    for n in (1, 2, 3):
        for p in set_partitions(list(range(1, n + 1))):
            for q in set_partitions(list(range(1, n + 1))):
                u = alg.element(*[(1, 1, [lit('a%d' % i, '+') for i in b]) for b in p])
                x = alg.element(*[(1, 1, [lit('a%d' % i, '-') for i in b]) for b in q])
                series = alg.augmentation(alg.execute({'a%d' % i for i in range(1, n + 1)}, alg.add(u, x), N))
                comps = incidence_components(p, q, n)
                if all(c['edges'] == c['vertices'] - 1 for c in comps):
                    trees = {}
                    for c in comps:
                        trees[c['vertices']] = trees.get(c['vertices'], 0) + 1
                    good = series == trees and sum(series.values()) == len(comps)
                else:
                    cyclic += 1
                    good = all(series.get(2 * c['vertices'], 0) > 0 for c in comps
                               if c['edges'] != c['vertices'] - 1 and 2 * c['vertices'] <= N)
                cases += 1
                if not good:
                    bad.append((p, q, series))
    row('C10', 'partitions: x_q o u_p = components of a forest, else a double cover', not bad,
        'z^1..z^%d' % N, '%d pairs on up to 3 elements (%d with a cycle)' % (cases, cyclic),
        time.perf_counter() - start)

    start = time.perf_counter()
    X, Y, V = var('x'), var('y'), var('V')
    prog = lambda *clauses: alg.element(*[(1, 1, list(c)) for c in clauses])   # noqa: E731
    f, l, r = (lambda t: app('f', t)), (lambda t: app('l', t)), (lambda t: app('r', t))
    s, s2 = app('g', sym('p')), sym('q')
    M = prog([lit('a', '-', X), lit('b', '+', f(X))])
    Nd = prog([lit('b', '-', f(Y)), lit('c', '+', Y)])
    eps1 = lambda S: sum(alg.augmentation(S).values(), Q(0))                    # noqa: E731
    results = [
        at_one(alg.execute({'a'}, alg.add(prog([lit('a', '+', s)]), M), N))
        == at_one(prog([lit('b', '+', f(s))])),
        at_one(alg.execute({'b'}, alg.add(M, prog([lit('b', '-', f(s))])), N))
        == at_one(prog([lit('a', '-', s)])),
        at_one(alg.execute({'b'}, alg.add(M, Nd), N)) == at_one(prog([lit('a', '-', V), lit('c', '+', V)])),
        at_one(alg.execute({'c'}, alg.add(Nd, prog([lit('c', '-', X), lit("b'", '+', f(X))])), N))
        == at_one(prog([lit('b', '-', f(Y)), lit("b'", '+', f(Y))])),
    ]
    points = [prog([lit('a', '+', s)]), prog([lit('a', '+', X)]), prog([lit('a', '+', s2)], [sym('d')])]
    for pt in points:
        before = eps1(alg.execute({'a'}, alg.add(pt, prog([lit('a', '-', s)])), N))
        image = alg.execute({'a'}, alg.add(pt, M), N)
        after = eps1(alg.execute({'b'}, alg.add(image, prog([lit('b', '-', f(s))])), N))
        results.append(before == 1 and after == 1)
    results.append(eps1(alg.execute({'a'}, alg.add(prog([lit('a', '+', s2)]), prog([lit('a', '-', s)])), N)) == 0)
    row('C10', 'constructor M and destructor N: N o M = id, M o N is not', all(results), 'at 1',
        '%d identities' % len(results), time.perf_counter() - start)

    start = time.perf_counter()
    P = prog([lit('a', '-', X), lit('c', '+', l(X))], [lit('b', '-', Y), lit('c', '+', r(Y))])
    Qm = prog([lit('c', '-', l(X)), lit("a'", '+', X)], [lit('c', '-', r(Y)), lit("b'", '+', Y)])
    QP = at_one(alg.execute({'c'}, alg.add(P, Qm), N))
    Pp = prog([lit("a'", '-', X), lit("c'", '+', l(X))], [lit("b'", '-', Y), lit("c'", '+', r(Y))])
    PQ = at_one(alg.execute({"a'", "b'"}, alg.add(Qm, Pp), N))
    good = (QP == at_one(prog([lit('a', '-', V), lit("a'", '+', V)], [lit('b', '-', V), lit("b'", '+', V)]))
            and PQ == at_one(prog([lit('c', '-', l(X)), lit("c'", '+', l(X))],
                                  [lit('c', '-', r(Y)), lit("c'", '+', r(Y))]))
            and PQ != at_one(prog([lit('c', '-', V), lit("c'", '+', V)])))
    row('C10', "addresses: N' o M' = id, M' o N' is a projection", good, 'at 1', 2,
        time.perf_counter() - start)


# ============================================================ main

def main():
    wanted = set(sys.argv[1:])
    checks = [('C0', lambda: check_C0(random.Random(0))), ('C1', check_C1), ('C2', check_C2),
              ('C3', lambda: check_C3(random.Random(3))), ('C4', lambda: check_C4(random.Random(4))),
              ('C5', lambda: check_C5(random.Random(5))), ('C6', lambda: check_C6(random.Random(6))),
              ('C7', check_C7), ('C8', lambda: check_C8(random.Random(8))),
              ('C9', lambda: check_C9(random.Random(9))), ('C10', check_C10)]
    begin = time.perf_counter()
    for name, check in checks:
        if not wanted or name in wanted:
            check()
            print()
    headers = ('check', 'what', 'result', 'degrees', 'cases', 'seconds', 'note')
    widths = [max(len(r[i]) for r in ROWS + [headers]) for i in range(len(headers))]
    print(' | '.join(h.ljust(wd) for h, wd in zip(headers, widths)))
    print('-+-'.join('-' * wd for wd in widths))
    for r in ROWS:
        print(' | '.join(c.ljust(wd) for c, wd in zip(r, widths)))
    print('\nall passed: %s; total %.1f s' % (all(r[2] == 'pass' for r in ROWS),
                                             time.perf_counter() - begin))


if __name__ == '__main__':
    main()
