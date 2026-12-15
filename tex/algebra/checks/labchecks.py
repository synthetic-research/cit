"""Checks of the labelled configuration algebra: the checks L0 to L7.

    python3 -I -B labchecks.py            every check
    python3 -I -B labchecks.py L1 L4      only the named checks

The algebra side is labalg.py (with tsalg.py for products, exp and log); the
enumeration side is labinter.py.  They share terms.py and labterms.py.  The
brute-force canonical form, the brute-force matching sums and the second
unification algorithm used here are test code.
"""

import gc
import os
import random
import sys
import time
from fractions import Fraction as Q
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import labalg as la                                              # noqa: E402
import labinter as li                                            # noqa: E402
import labterms as lt                                            # noqa: E402
import tsalg                                                     # noqa: E402
from checks import apply_solved, unify_by_elimination            # noqa: E402
from labterms import (decode, frozen_label, lcanonical, obligation_set,   # noqa: E402
                      show_frozen, show_lconfiguration, show_obligations, thaw)
from terms import (NIL, app, canonical, lit, pair, rename, show,  # noqa: E402
                   show_configuration, substitute, sym, var, variable_names)

ROWS = []


def row(check, what, ok, degrees, cases, seconds, note=''):
    ROWS.append((check, what, 'pass' if ok else 'FAIL', degrees, str(cases),
                 '%.1f' % seconds, note))
    print('  => %s %s: %s' % (check, what, 'pass' if ok else 'FAIL'))
    sys.stdout.flush()


def show_element(F, indent='      ', limit=14):
    if not F:
        return indent + '0'
    lines = ['%s%s z^%d %s' % (indent, c, n, show_lconfiguration(C))
             for (n, C), c in sorted(F.items())]
    if len(lines) > limit:
        lines = lines[:limit] + ['%s... (%d terms in all)' % (indent, len(F))]
    return '\n'.join(lines)


def show_programme(X, indent='      '):
    lines = ['%s%s z^%d %s' % (indent, w, n, show_lconfiguration(C)) for w, n, C in X.clauses]
    lines.append('%ssupport %s' % (indent, show_obligations(X.support)))
    return '\n'.join(lines)


def nonempty_subsets(symbols):
    return [frozenset(s for i, s in enumerate(symbols) if mask >> i & 1)
            for mask in range(1, 2 ** len(symbols))]


def kind(A, B):
    return ('disjoint' if not A & B else 'equal' if A == B
            else 'nested' if A < B or B < A else 'overlapping')


def flip(s):
    return '-' if s == '+' else '+'


# ================================================== random generation

U, V = var('u'), var('v')                     # label variables
X_, Y_, W_ = var('x'), var('y'), var('w')     # value variables
P, Qc = sym('p'), sym('q')
WEIGHTS = [Q(1), Q(1), Q(1, 2), Q(2, 3), Q(3), Q(1, 5)]


def random_label_term(rng, depth=2):
    """Label terms: variables u, v; constants p, q; f(t); pairs."""
    r = rng.random()
    if depth == 0 or r < 0.55:
        return rng.choice([U, V, U, P, Qc])
    if r < 0.85:
        return app('f', random_label_term(rng, depth - 1))
    return pair(random_label_term(rng, depth - 1), random_label_term(rng, depth - 1))


def random_label(rng, symbols, literal=0.85):
    """A label: mostly a literal over `symbols`, else a term."""
    if symbols and rng.random() < literal:
        argument = NIL if rng.random() < 0.15 else random_label_term(rng)
        return lit(rng.choice(symbols), rng.choice('+-'), argument)
    return random_label_term(rng)


def random_value_term(rng, variables=(X_, Y_, W_)):
    r = rng.random()
    if r < 0.55:
        return rng.choice(list(variables))
    if r < 0.7:
        return rng.choice([P, Qc])
    if r < 0.9:
        return app('f', rng.choice(list(variables) + [P]))
    return pair(rng.choice(list(variables)), rng.choice(list(variables) + [Qc]))


def instance_of(rng, label, variables=(X_, Y_, W_)):
    """A value satisfying (W1) for the (ordinary or frozen) label: sigma(label)
    for a random substitution sigma into the value variables."""
    label = thaw(label, 'lab')
    names = sorted(set(variable_names(label)), key=repr)
    theta = {n: random_value_term(rng, variables) for n in names}
    return substitute(theta, label)


def random_obligations(rng, symbols, size=(2, 5), partner=0.6, terms=0.15):
    """A random obligation set: literals over `symbols`, often with a literal of
    the same symbol and opposite sign (which may or may not complement it)."""
    O = set()
    for _ in range(rng.randint(*size)):
        label = random_label(rng, symbols, literal=1 - terms)
        O.add(frozen_label(label))
        if label[0] == 'lit' and rng.random() < partner:
            argument = NIL if rng.random() < 0.15 else random_label_term(rng)
            O.add(frozen_label(lit(label[1], flip(label[2]), argument)))
    return frozenset(O)


def random_litems(rng, labels, count):
    """count labelled items with labels drawn from `labels` (frozen), values
    instances of them sharing the value variables."""
    chosen = [rng.choice(labels) for _ in range(count)]
    return [(instance_of(rng, label), thaw(label, 'own')) for label in chosen]


def random_lconfiguration(rng, O, items=(1, 5)):
    return lcanonical(random_litems(rng, sorted(O), rng.randint(*items)))


def complementary_pairs(labels, B=None):
    """The pairs of complementary elements of `labels` (frozen), on B if given."""
    labels = sorted(labels)
    return [(l1, l2) for i, l1 in enumerate(labels) for l2 in labels[i + 1:]
            if lt.complementary(l1, l2) and (B is None or l1[1] in B)]


def paired_litems(rng, labels, B, pairs=(1, 3), extra=(0, 3)):
    """Labelled items with some pairs of complementary labels on B (when the
    pool has any) and a few random ones; values are instances of the labels."""
    candidates = complementary_pairs(labels, B)
    chosen = []
    if candidates:
        for _ in range(rng.randint(*pairs)):
            chosen += list(rng.choice(candidates))
    chosen += [rng.choice(sorted(labels)) for _ in range(rng.randint(*extra))]
    rng.shuffle(chosen)
    return [(instance_of(rng, label), thaw(label, 'own')) for label in chosen]


def random_lelement(rng, O, configurations=(1, 3), items=(1, 4), degree=1, labels=None,
                    B=None, paired=0.0):
    """A sum of random labelled configurations with random coefficients; with
    probability `paired` a configuration gets pairs of complementary labels on B."""
    pool = sorted(labels if labels is not None else O)
    terms = []
    for _ in range(rng.randint(*configurations)):
        if B is not None and rng.random() < paired:
            litems = paired_litems(rng, pool, B, pairs=(1, 2), extra=(0, items[1] - 2))
            if not litems:
                litems = random_litems(rng, pool, rng.randint(*items))
        else:
            litems = random_litems(rng, pool, rng.randint(*items))
        terms.append((rng.choice([Q(1), Q(-1, 2), Q(2, 3), Q(3)]), degree, litems))
    return la.element(*terms)


# =================================== test code: a second algorithm for everything

def complementary2(l1, l2):
    """Complementarity by the second unification algorithm (test code)."""
    if l1[0] != 'lit' or l2[0] != 'lit' or l1[1] != l2[1] or l1[2] == l2[2]:
        return False
    return unify_by_elimination([(thaw(l1[3], 'A'), thaw(l2[3], 'B'))]) is not None


def required2(B, O, label):
    return label[0] == 'lit' and label[1] in B and any(complementary2(label, o) for o in O)


def matchings_of_positions(n):
    """All sets of disjoint unordered pairs of 0..n-1 (test code)."""
    def rec(rest):
        if not rest:
            yield []
            return
        first, others = rest[0], rest[1:]
        yield from rec(others)
        for i, second in enumerate(others):
            for m in rec(others[:i] + others[i + 1:]):
                yield [(first, second)] + m
    yield from rec(list(range(n)))


def expectation_by_matchings(B, O, F):
    """The right side of L1: sum over the matchings M on B that are admissible,
    jointly solvable and cover every required occurrence, of C/M.  Computed
    from the definitions with the second unification algorithm (test code)."""
    result = {}
    for (n, C), c in F.items():
        items = decode(C)
        needed = {p for p, (_, l) in enumerate(items) if required2(B, O, l)}
        for M in matchings_of_positions(len(items)):
            if not all(items[p][1][0] == 'lit' and items[p][1][1] in B
                       and complementary2(items[p][1], items[q][1]) for p, q in M):
                continue
            if not needed <= {e for pq in M for e in pq}:
                continue
            if not all(items[p][0][0] == 'lit' and items[q][0][0] == 'lit' for p, q in M):
                continue
            solved = unify_by_elimination([(items[p][0][3], items[q][0][3]) for p, q in M])
            if solved is None:
                continue
            linked = {e for pq in M for e in pq}
            rest = [('pair', apply_solved_item(solved, v), l)
                    for r, (v, l) in enumerate(items) if r not in linked]
            key = (n, canonical(rest))
            result[key] = result.get(key, 0) + c
    return {key: c for key, c in result.items() if c != 0}


def apply_solved_item(solved, item):
    if item[0] == 'lit':
        return ('lit', item[1], item[2], apply_solved(solved, item[3]))
    return apply_solved(solved, item)


def configurations_have_required2(B, O, F):
    return any(required2(B, O, l) for (_, C) in F for _, l in decode(C))


# ================================================ L0: the canonical form

def serialise_labelled(order):
    """Values numbered jointly in order of first appearance, each label on
    its own (test code, independent of terms.py)."""
    numbering = {}

    def walk(t, table):
        if t[0] == 'var':
            table.setdefault(t[1], len(table))
            return ('var', table[t[1]])
        if t[0] == 'pair':
            left = walk(t[1], table)
            return ('pair', left, walk(t[2], table))
        if t[0] == 'lit':
            return ('lit', t[1], t[2], walk(t[3], table))
        return t
    return tuple((walk(v, numbering), walk(l, {})) for v, l in order)


def naive_lcanonical(litems):
    """The definition by brute force: the least serialisation over all orders."""
    return min(serialise_labelled(order) for order in permutations(litems))


def raw(C):
    """An encoded configuration back to a list of (value, ordinary label)."""
    return [(v, thaw(l, ('own', i))) for i, (v, l) in enumerate(decode(C))]


def names_in(item):
    return sorted(set(variable_names(item)), key=repr)


def random_lvariant(rng, litems):
    """Joint renaming of the values, an independent renaming of each label, a
    permutation."""
    names = sorted({n for v, _ in litems for n in variable_names(v)}, key=repr)
    fresh = ['v%d' % i for i in range(len(names))]
    rng.shuffle(fresh)
    joint = dict(zip(names, fresh))
    result = []
    for v, l in litems:
        own = names_in(l)
        new = ['l%d' % i for i in range(len(own))]
        rng.shuffle(new)
        if len(fresh) >= len(own) and rng.random() < 0.3:
            new = rng.sample(fresh, len(own))   # value-variable names: labels are separate
        mapping = dict(zip(own, new))
        result.append((rename(v, lambda n: joint[n]), rename(l, lambda n: mapping[n])))
    rng.shuffle(result)
    return result


def check_L0(rng):
    print('L0. The canonical form of labelled configurations')
    start = time.perf_counter()
    x, y = var('x'), var('y')
    small_values = [x, y, sym('a'), app('f', x), pair(x, y), pair(x, x)]
    small_labels = [U, V, sym('a'), app('f', U), pair(U, V), pair(U, U)]

    def small_litem():
        # a label and a value that is an instance of it, from small pieces;
        # one item in five breaks (W1): the canonical form must not rely on it
        if rng.random() < 0.65:
            s = rng.choice('+-')
            label = lit('c', s, rng.choice(small_labels))
        else:
            label = rng.choice(small_labels)
        if rng.random() < 0.8:
            theta = {n: rng.choice(small_values) for n in names_in(label)}
            value = substitute(theta, label)
        else:
            value = rng.choice(small_values + [lit('c', '+', x), lit('c', '-', y)])
        return value, label

    pool = [[small_litem() for _ in range(rng.randint(1, 5))] for _ in range(400)]
    pool += [random_lvariant(rng, L) for L in pool[:150]]
    canon = [lcanonical(L) for L in pool]
    naive = [naive_lcanonical(L) for L in pool]
    ok, problems = True, []
    for L, c, nv in zip(pool, canon, naive):
        if naive_lcanonical(raw(c)) != nv:
            ok = False
            problems.append(('represents', L))
        for _ in range(3):
            if lcanonical(random_lvariant(rng, L)) != c:
                ok = False
                problems.append(('invariance', L))
    equal_pairs, pairs = 0, 0
    for i in range(len(pool)):
        for j in range(i + 1, len(pool)):
            if len(pool[i]) == len(pool[j]):
                pairs += 1
                if (canon[i] == canon[j]) != (naive[i] == naive[j]):
                    ok = False
                    problems.append(('pair', pool[i], pool[j]))
                equal_pairs += naive[i] == naive[j]
    # long lists: invariance, and lists that are not variants get other forms:
    # two value variables merged; one label sign flipped; two label variables
    # merged; a label variable made a constant
    long_lists = [[small_litem() for _ in range(rng.randint(7, 12))] for _ in range(200)]
    negative = 0
    for L in long_lists:
        c = lcanonical(L)
        if any(lcanonical(random_lvariant(rng, L)) != c for _ in range(3)):
            ok = False
            problems.append(('long invariance', L))
        names = sorted({n for v, _ in L for n in variable_names(v)}, key=repr)
        if len(names) >= 2:
            a, b = rng.sample(names, 2)
            merged = [(rename(v, lambda n: a if n == b else n), l) for v, l in L]
            negative += 1
            if lcanonical(merged) == c:
                ok = False
                problems.append(('merge values', L))
        literal_labels = [i for i, (_, l) in enumerate(L) if l[0] == 'lit']
        if literal_labels:
            i = rng.choice(literal_labels)
            changed = list(L)
            v, l = L[i]
            changed[i] = (v, ('lit', l[1], flip(l[2]), l[3]))
            negative += 1
            if lcanonical(changed) == c:
                ok = False
                problems.append(('flip label', L))
        two = [i for i, (_, l) in enumerate(L) if len(names_in(l)) >= 2]
        if two:
            i = rng.choice(two)
            v, l = L[i]
            a, b = names_in(l)[:2]
            changed = list(L)
            changed[i] = (v, rename(l, lambda n: a if n == b else n))
            negative += 1
            if lcanonical(changed) == c:
                ok = False
                problems.append(('merge label variables', L))
        one = [i for i, (_, l) in enumerate(L) if names_in(l)]
        if one:
            i = rng.choice(one)
            v, l = L[i]
            n0 = names_in(l)[0]
            changed = list(L)
            changed[i] = (v, substitute({n0: sym('a')}, l))
            negative += 1
            if lcanonical(changed) == c:
                ok = False
                problems.append(('label variable to constant', L))
    print('    %d short lists (150 of them variants of others) against brute force: '
          '%d pairs of equal length, %d of them the same configuration; %d long lists '
          '(7-12 items): 3 random variants each, %d changed lists that must differ'
          % (len(pool), pairs, equal_pairs, len(long_lists), negative))
    for p in problems[:5]:
        print('    PROBLEM', p)
    row('L0a', 'labelled canonical form = brute force; invariant under the 3 changes', ok, '-',
        '%d short lists, %d pairs (%d equal), %d long lists, %d must-differ'
        % (len(pool), pairs, equal_pairs, len(long_lists), negative),
        time.perf_counter() - start)

    # complementarity and requirement against the second unification algorithm
    start = time.perf_counter()
    ok, cases, positive, req_cases, req_positive = True, 0, 0, 0, 0
    symbols = ['a', 'b']
    for _ in range(3000):
        l1 = frozen_label(random_label(rng, symbols, literal=0.95))
        l2 = frozen_label(random_label(rng, symbols, literal=0.95))
        if l1[0] == 'lit' and l2[0] == 'lit' and rng.random() < 0.7:
            l2 = ('lit', l1[1], flip(l1[2]), l2[3])
        cases += 1
        c1 = lt.complementary(l1, l2)
        positive += c1
        if c1 != complementary2(l1, l2) or c1 != lt.complementary(l2, l1):
            ok = False
    for _ in range(1000):
        O = random_obligations(rng, symbols)
        B = rng.choice(nonempty_subsets(symbols))
        label = frozen_label(random_label(rng, symbols))
        req_cases += 1
        r = lt.required(B, O, label)
        req_positive += r
        if r != required2(B, O, label):
            ok = False
    print('    complementary: %d label pairs (%d complementary); required: %d cases (%d required)'
          % (cases, positive, req_cases, req_positive))
    row('L0b', 'complementary and required = second unification algorithm', ok, '-',
        '%d pairs (%d compl.), %d requirement tests (%d req.)'
        % (cases, positive, req_cases, req_positive), time.perf_counter() - start)


# ================================================ L1: matching identity

def check_L1(rng, cases=4000):
    print('L1. Matching identity: E_{B,O}[K] = sum over complete admissible solvable matchings')
    symbols = ['a', 'b', 'c']
    for title, inside in (('labels in O', True), ('labels not all in O', False)):
        start = time.perf_counter()
        ok, nontrivial, contracted, loops, deep, bad = True, 0, 0, 0, 0, None
        sizes = {}
        for _ in range(cases):
            O = random_obligations(rng, symbols)
            B = rng.choice(nonempty_subsets(symbols))
            if inside:
                pool = sorted(O)
            else:
                extra = random_obligations(rng, symbols, size=(1, 3))
                pool = sorted(O | extra)
                # O loses one of its elements at random half of the time
                if len(O) > 1 and rng.random() < 0.5:
                    O = frozenset(sorted(O)[1:])
            if rng.random() < 0.6:
                litems = paired_litems(rng, pool, B, pairs=(1, 3), extra=(0, 3))
            else:
                litems = []
            if len(litems) < 2:
                litems = random_litems(rng, pool, rng.randint(2, 8))
            C = lcanonical(litems)
            sizes[len(C)] = sizes.get(len(C), 0) + 1
            F = {(1, C): Q(1)}
            left = la.expectation(B, O, F)
            right = expectation_by_matchings(B, O, F)
            if left != right:
                ok = False
                if bad is None or len(C) < len(bad[2]):
                    bad = (B, O, C, left, right)
            nontrivial += left != la.pi(B, O, F)
            contracted += bool(la.D(B, F))
            deep += any(len(C2) <= len(C) - 4 for (_, C2) in left)
            # pairs inside the configuration whose labels are complementary on B
            # (the same configuration is one clause: these are loops)
            items = decode(C)
            loops += any(items[p][1][0] == 'lit' and items[p][1][1] in B
                         and lt.complementary(items[p][1], items[q][1])
                         for p in range(len(items)) for q in range(p + 1, len(items)))
        print('    %s: %d configurations of 2-9 items (sizes %s); %d with D_B K != 0, %d with '
              'E != pi, %d with two complementary labels on B, %d where E has a term with 2 or '
              'more pairs contracted'
              % (title, cases, dict(sorted(sizes.items())), contracted, nontrivial, loops, deep))
        if bad:
            B, O, C, left, right = bad
            print('    smallest mismatch: B = %s, O = %s, K = %s\n    operator:\n%s\n    matchings:\n%s'
                  % (sorted(B), show_obligations(O), show_lconfiguration(C),
                     show_element(left), show_element(right)))
        row('L1', 'E_{B,O}[K] = sum over matchings (brute force), ' + title, ok, '-',
            '%d (%d with D_B K != 0, %d with E != pi, %d with 2+ pairs)' % (cases, contracted, nontrivial, deep),
            time.perf_counter() - start, 'see output' if bad else '')


# ============================================ L2: conditional expectation

def free_labels(B, O):
    """The elements of O that are not required on B relative to O."""
    return sorted(o for o in O if not lt.required(frozenset(B), O, o))


def check_L2(rng, cases=2000, N=2):
    print('L2. Conditional expectation')
    symbols = ['a', 'b', 'c']
    start = time.perf_counter()
    ok_a, ok_b, ok_c, done = True, True, True, 0
    nontrivial_F, contracted_FG, bad = 0, 0, None
    while done < cases:
        O = random_obligations(rng, symbols, size=(2, 6))
        B = rng.choice(nonempty_subsets(symbols))
        free = free_labels(B, O)
        if not free:
            continue
        done += 1
        F = random_lelement(rng, O, items=(1, 5), B=B, paired=0.7)
        G = random_lelement(rng, O, items=(1, 3), labels=free)
        assert not configurations_have_required2(B, O, G)
        EG = la.expectation(B, O, G)
        if EG != G:
            ok_a = False
        EF = la.expectation(B, O, F)
        if configurations_have_required2(B, O, EF):
            ok_b = False
        left = la.expectation(B, O, la.multiply(F, G, N))
        right = la.multiply(EF, G, N)
        if left != right:
            ok_c = False
            if bad is None:
                bad = (B, O, F, G, left, right)
        nontrivial_F += EF != la.pi(B, O, F)
        contracted_FG += bool(la.D(B, la.multiply(F, G, N)))
    seconds = time.perf_counter() - start
    print('    %d cases: F with labels in O, G with labels in O and no required occurrence; '
          '%d with E[F] != pi(F), %d with D_B(FG) != 0' % (done, nontrivial_F, contracted_FG))
    if bad:
        B, O, F, G, left, right = bad
        print('    MISMATCH (c): B = %s, O = %s\n    F:\n%s\n    G:\n%s\n    E[FG]:\n%s\n    E[F]G:\n%s'
              % (sorted(B), show_obligations(O), show_element(F), show_element(G),
                 show_element(left), show_element(right)))
    cases_text = '%d (%d with E[F] != pi F, %d with D(FG) != 0)' % (done, nontrivial_F, contracted_FG)
    row('L2a', 'E_{B,O}[G] = G, G with no required occurrence (labels in O)', ok_a,
        'degree 1', cases_text, seconds)
    row('L2b', 'E_{B,O}[F] has no required occurrence (labels in O)', ok_b, 'degree 1',
        cases_text, 0.0)
    row('L2c', 'E_{B,O}[FG] = E_{B,O}[F] G, G no required occurrence (labels in O)', ok_c,
        'degree 1, N = %d' % N, cases_text, 0.0, 'see output' if bad else '')

    # counterexamples to (c) when a label of F or G is not in O
    start = time.perf_counter()
    c, a = lit('c', '+'), lit('c', '-')
    O = frozenset()
    F = la.element((1, 1, [(c, c)]))
    G = la.element((1, 1, [(a, a)]))
    left = la.expectation({'c'}, O, la.multiply(F, G, N))
    right = la.multiply(la.expectation({'c'}, O, F), G, N)
    shown = left != right
    print('    counterexample 1 (a label of F outside O): B = {c}, O = {}, F = z [(c+ | c+)], '
          'G = z [(c- | c-)]; G has no required occurrence')
    print('      E[FG]:\n%s\n      E[F] G:\n%s' % (show_element(left), show_element(right)))
    O2 = frozenset({frozen_label(lit('c', '-', sym('q')))})
    F2 = la.element((1, 1, [(lit('c', '+', sym('p')), lit('c', '+', sym('p')))]))
    G2 = la.element((1, 1, [(lit('c', '-', sym('p')), lit('c', '-', U))]))
    left2 = la.expectation({'c'}, O2, la.multiply(F2, G2, N))
    right2 = la.multiply(la.expectation({'c'}, O2, F2), G2, N)
    print('    counterexample 2 (O nonempty; F label c+(p) not in O; G label c-(u) not in O '
          'and not complementary to c-(q)): B = {c}, O = {c-(q)}')
    print('      E[FG]:\n%s\n      E[F] G:\n%s' % (show_element(left2), show_element(right2)))
    shown = shown and left2 != right2 and not configurations_have_required2({'c'}, O2, G2)
    O3 = frozenset({frozen_label(app('d', U))})
    F3 = la.element((1, 1, [(app('d', sym('p')), app('d', U))]))
    G3 = la.element((1, 1, [(c, c), (a, a)]))
    left3 = la.expectation({'c'}, O3, la.multiply(F3, G3, N))
    right3 = la.multiply(la.expectation({'c'}, O3, F3), G3, N)
    print('    counterexample 3 (the labels of F in O, two labels of G outside O): B = {c}, '
          'O = {d(u)}, F = z [(d(p) | d(u))], G = z [(c+ | c+), (c- | c-)]')
    print('      E[FG]:\n%s\n      E[F] G:\n%s' % (show_element(left3), show_element(right3)))
    shown = shown and left3 != right3 and not configurations_have_required2({'c'}, O3, G3)
    # random search: labels drawn from a pool larger than O
    tried, failed, kinds, smallest = 0, 0, {'F': 0, 'G': 0}, None
    while tried < cases:
        O = random_obligations(rng, symbols, size=(1, 4))
        B = rng.choice(nonempty_subsets(symbols))
        pool = sorted(O | random_obligations(rng, symbols, size=(1, 3)))
        free_pool = [l for l in pool if not lt.required(frozenset(B), O, l)]
        if not free_pool:
            continue
        F = random_lelement(rng, O, items=(1, 3), labels=pool, configurations=(1, 2))
        G = random_lelement(rng, O, items=(1, 3), labels=free_pool, configurations=(1, 2))
        outside = {l for (_, C) in F for l in lt.labels_of(C)} | {l for (_, C) in G for l in lt.labels_of(C)}
        if outside <= O:
            continue
        tried += 1
        left = la.expectation(B, O, la.multiply(F, G, N))
        right = la.multiply(la.expectation(B, O, F), G, N)
        if left != right:
            failed += 1
            size = sum(len(C) for (_, C) in F) + sum(len(C) for (_, C) in G)
            if smallest is None or size < smallest[0]:
                smallest = (size, B, O, F, G, left, right)
    print('    random F, G with some label outside O (G with no required occurrence): '
          '(c) fails in %d of %d' % (failed, tried))
    if smallest:
        size, B, O, F, G, left, right = smallest
        print('    smallest random failure: B = %s, O = %s\n    F:\n%s\n    G:\n%s\n    E[FG]:\n%s\n    E[F]G:\n%s'
              % (sorted(B), show_obligations(O), show_element(F), show_element(G),
                 show_element(left), show_element(right)))
    row('L2c-ctrl', '(c) fails when a label of F or G is not in O', shown and failed > 0,
        'degree 1, N = %d' % N, '3 shown; random: fails %d/%d' % (failed, tried),
        time.perf_counter() - start, 'identity fails, as it should')


# ================================================== L3: tower property

def staged_lelement(rng, O, groups, configurations=(1, 3), extra=(0, 2)):
    """Random configurations, each with one or two complementary pairs on each
    set of symbols in `groups` (when O has any) and a few random items."""
    terms = []
    for _ in range(rng.randint(*configurations)):
        chosen = []
        for G in groups:
            candidates = complementary_pairs(O, G)
            if candidates:
                for _ in range(rng.randint(1, 2)):
                    chosen += list(rng.choice(candidates))
        chosen += [rng.choice(sorted(O)) for _ in range(rng.randint(*extra))]
        if not chosen:
            chosen = [rng.choice(sorted(O))]
        rng.shuffle(chosen)
        litems = [(instance_of(rng, label), thaw(label, 'own')) for label in chosen]
        terms.append((rng.choice([Q(1), Q(-1, 2), Q(2, 3), Q(3)]), 1, litems))
    return la.element(*terms)


def check_L3(rng, repeats=20):
    print("L3. Tower property: E_{B',O}[E_{B,O}[F]] = E_{B u B',O}[F]")
    symbols = ['a', 'b', 'c']
    subsets = nonempty_subsets(symbols)
    start = time.perf_counter()
    ok, cases, kinds, both, nonzero, bad = True, 0, {}, 0, 0, None
    for B in subsets:
        for Cs in subsets:
            for _ in range(repeats):
                # try for an F where both stages contract something
                for _ in range(20):
                    O = random_obligations(rng, symbols, size=(3, 6), partner=0.8)
                    F = staged_lelement(rng, O, [B, Cs - B or Cs])
                    first = la.expectation(B, O, F)
                    second = la.expectation(Cs, O, first)
                    busy = bool(la.D(B, F)) and bool(la.D(Cs, first))
                    if busy or Cs <= B:
                        break
                cases += 1
                kinds[kind(B, Cs)] = kinds.get(kind(B, Cs), 0) + 1
                both += busy
                at_once = la.expectation(B | Cs, O, F)
                nonzero += bool(at_once)
                if second != at_once:
                    ok = False
                    if bad is None:
                        bad = (B, Cs, O, F, second, at_once)
    print("    %d cases %s; %d with contractions at both stages; %d with E_{B u B'}[F] != 0"
          % (cases, kinds, both, nonzero))
    if bad:
        B, Cs, O, F, second, at_once = bad
        print("    MISMATCH: B = %s, B' = %s, O = %s\n    F:\n%s\n    staged:\n%s\n    at once:\n%s"
              % (sorted(B), sorted(Cs), show_obligations(O), show_element(F),
                 show_element(second), show_element(at_once)))
    row('L3', "E_{B'} E_B = E_{B u B'} (labels in O)", ok, 'degree 1',
        '%d (%s; %d at both stages, %d nonzero)'
        % (cases, ', '.join('%d %s' % (v, k) for k, v in sorted(kinds.items())), both, nonzero),
        time.perf_counter() - start, 'see output' if bad else '')

    # a control: the same identity with labels outside O
    start = time.perf_counter()
    c, a = lit('c', '+'), lit('c', '-')
    F = la.element((1, 1, [(c, c), (a, a)]))
    staged = la.expectation({'c'}, frozenset(), la.expectation({'c'}, frozenset(), F))
    at_once = la.expectation({'c'}, frozenset(), F)
    print("    with labels outside O: B = B' = {c}, O = {}, F = z [(c+ | c+), (c- | c-)]")
    print("      E_{B'} E_B F:\n%s\n      E_{B u B'} F:\n%s" % (show_element(staged), show_element(at_once)))
    failures, tried = 0, 0
    for B in subsets:
        for Cs in subsets:
            for _ in range(3):
                O = random_obligations(rng, symbols, size=(2, 6), partner=0.8)
                extra = random_obligations(rng, symbols, size=(1, 3), partner=0.8)
                pool = sorted(O | extra)
                F = staged_lelement(rng, frozenset(pool), [B, Cs - B or Cs])
                if all(l in O for (_, C) in F for l in lt.labels_of(C)):
                    continue
                tried += 1
                failures += la.expectation(Cs, O, la.expectation(B, O, F)) != la.expectation(B | Cs, O, F)
    print('    random F with some label outside O: the tower identity fails in %d of %d' % (failures, tried))
    row('L3-ctrl', 'tower with labels outside O', staged != at_once,
        'degree 1', '1 shown; random: fails %d/%d' % (failures, tried), time.perf_counter() - start,
        'identity fails: labels in O is needed')


# ================================================ L6: uncolouring

def uncolour_configuration(O, C):
    """Unc_O: keep the value of each item whose label is a literal complementary
    to some element of O; a value f^s(t) of any other item becomes the term
    unc:f:s(t) (never linked); drop the labels."""
    out = []
    for value, label in decode(C):
        if lt.complementary_to_some(O, label):
            out.append(value)
        elif value[0] == 'lit':
            out.append(app('unc:%s:%s' % (value[1], value[2]), value[3]))
        else:
            out.append(value)
    return canonical(out)


def uncolour(O, F):
    H = {}
    for (n, C), c in F.items():
        key = (n, uncolour_configuration(O, C))
        H[key] = H.get(key, 0) + c
    return tsalg.clean(H)


def satisfies_W1(value, label):
    """(W1): both terms, or both literals with the same symbol and sign, and
    value = sigma(label) for some sigma (one-sided matching, test code)."""
    if (value[0] == 'lit') != (label[0] == 'lit'):
        return False
    if value[0] == 'lit':
        if value[1:3] != label[1:3]:
            return False
        value, label = value[3], label[3]
    binding = {}

    def match(pattern, term):
        if pattern[0] == 'fvar':
            if pattern[1] in binding:
                return binding[pattern[1]] == term
            binding[pattern[1]] = term
            return True
        if pattern[0] == 'pair':
            return term[0] == 'pair' and match(pattern[1], term[1]) and match(pattern[2], term[2])
        return pattern == term
    return match(label, value)


def check_L6(rng, cases=2000):
    print('L6. Uncolouring intertwines (W1), labels in O')
    symbols = ['a', 'b', 'c']
    start = time.perf_counter()
    ok1 = ok2 = ok3 = True
    nonzero_D, nonzero_E, kept_and_dropped, w1_ok, bad = 0, 0, 0, True, None
    for _ in range(cases):
        O = random_obligations(rng, symbols, size=(2, 6))
        B = rng.choice(nonempty_subsets(symbols))
        F = random_lelement(rng, O, items=(1, 6), B=B, paired=0.7)
        for (_, C) in F:
            w1_ok = w1_ok and all(satisfies_W1(v, l) for v, l in decode(C))
        U_F = uncolour(O, F)
        left1, right1 = uncolour(O, la.D(B, F)), tsalg.D(B, U_F)
        left2, right2 = uncolour(O, la.pi(B, O, F)), tsalg.pi(B, U_F)
        left3, right3 = uncolour(O, la.expectation(B, O, F)), tsalg.expectation(B, U_F)
        if left1 != right1:
            ok1 = False
            bad = bad or ('D', B, O, F, left1, right1)
        if left2 != right2:
            ok2 = False
            bad = bad or ('pi', B, O, F, left2, right2)
        if left3 != right3:
            ok3 = False
            bad = bad or ('E', B, O, F, left3, right3)
        nonzero_D += bool(right1)
        nonzero_E += right3 != right2
        kept_and_dropped += any(lt.complementary_to_some(O, l) for (_, C) in F for _, l in decode(C)) and \
            any(not lt.complementary_to_some(O, l) and v[0] == 'lit' for (_, C) in F for v, l in decode(C))
    seconds = time.perf_counter() - start
    print('    %d random elements (1-3 configurations of 1-6 items, values satisfy (W1): %s); '
          '%d with D_B Unc F != 0, %d with E_B Unc F != pi_B Unc F, %d with both kept and '
          'uncoloured literals' % (cases, w1_ok, nonzero_D, nonzero_E, kept_and_dropped))
    if bad:
        what, B, O, F, left, right = bad
        print('    MISMATCH (%s): B = %s, O = %s\n    F:\n%s\n    left:  %s\n    right: %s'
              % (what, sorted(B), show_obligations(O), show_element(F), left, right))
    text = '%d (%d with D != 0, %d with E != pi)' % (cases, nonzero_D, nonzero_E)
    row('L6', 'Unc_O(D_B K) = D_B(Unc_O K)', ok1 and w1_ok, 'degree 1', text, seconds)
    row('L6', 'Unc_O(pi_{B,Req(O)} K) = pi_B(Unc_O K)', ok2 and w1_ok, 'degree 1', text, 0.0)
    row('L6', 'Unc_O(E_{B,O}[K]) = E_B[Unc_O K]', ok3 and w1_ok, 'degree 1', text, 0.0)

    # without (W1): a systematic search for a smallest failure of the first identity
    start = time.perf_counter()
    c_args = [NIL, sym('p'), sym('q')]
    label_pool = [frozen_label(lit(f, s, t)) for f in ('c', 'd') for s in '+-' for t in c_args]
    label_pool += [frozen_label(lit('c', s, U)) for s in '+-']
    value_pool = [lit(f, s, t) for f in ('c', 'd') for s in '+-' for t in c_args]
    found = None
    from itertools import combinations, product as cartesian
    for size_O in range(1, 4):
        for O in combinations(label_pool, size_O):
            O = frozenset(O)
            for labels in cartesian(sorted(O), repeat=2):
                for values in cartesian(value_pool, repeat=2):
                    pairs = list(zip(values, labels))
                    if all(satisfies_W1(v, l) for v, l in pairs):
                        continue
                    C = lcanonical([(v, thaw(l, 'own')) for v, l in pairs])
                    for B in (frozenset({'c'}), frozenset({'c', 'd'})):
                        F = {(1, C): Q(1)}
                        left, right = uncolour(O, la.D(B, F)), tsalg.D(B, uncolour(O, F))
                        if left != right:
                            found = (B, O, C, left, right)
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        if found:
            break
    shown = found is not None
    if found:
        B, O, C, left, right = found
        print('    without (W1), smallest failure found (2 items, |O| = %d): B = %s, O = %s, K = %s'
              % (len(O), sorted(B), show_obligations(O), show_lconfiguration(C)))
        print('      Unc_O(D_B K) = %s;  D_B(Unc_O K) = %s;  Unc_O K = %s'
              % ({show_configuration(k[1]): str(v) for k, v in left.items()},
                 {show_configuration(k[1]): str(v) for k, v in right.items()},
                 show_configuration(uncolour_configuration(O, C))))
    # a second example: same symbol and sign, but the value is not an instance
    O2 = frozenset({frozen_label(lit('c', '+', sym('p'))), frozen_label(lit('c', '-', sym('q'))),
                    frozen_label(lit('c', '-', U)), frozen_label(lit('c', '+', U))})
    C2 = lcanonical([(lit('c', '+', sym('p')), lit('c', '+', sym('p'))),
                     (lit('c', '-', sym('p')), lit('c', '-', sym('q')))])
    F2 = {(1, C2): Q(1)}
    left2, right2 = uncolour(O2, la.D({'c'}, F2)), tsalg.D({'c'}, uncolour(O2, F2))
    print('    second example (value not an instance of its label): B = {c}, O = %s, K = %s'
          % (show_obligations(O2), show_lconfiguration(C2)))
    print('      Unc_O(D_B K) = %s;  D_B(Unc_O K) = %s'
          % ({show_configuration(k[1]): str(v) for k, v in left2.items()},
             {show_configuration(k[1]): str(v) for k, v in right2.items()}))
    shown = shown and left2 != right2
    row('L6-ctrl', 'first identity fails without (W1)', shown, 'degree 1',
        'smallest of a systematic search + 1 more', time.perf_counter() - start,
        'identity fails, as it should')


# ================================================ L4: correspondence

def random_programme(rng, symbols, clauses=(2, 3), items=(1, 3), support=(0, 2),
                    pool_size=(2, 4), loops=0.3):
    """A random programme with trivial groups: degree-1 clauses whose labels come from a
    small random pool (often with complementary pairs), values instances of
    the labels; sometimes a clause gets a complementary pair of its own (a
    loop); a random support over the same symbols."""
    pool = sorted(random_obligations(rng, symbols, size=pool_size, partner=0.7))
    pairs = complementary_pairs(pool)
    clause_list = []
    for _ in range(rng.randint(*clauses)):
        labels = [rng.choice(pool) for _ in range(rng.randint(*items))]
        if pairs and rng.random() < loops:
            labels = labels[:max(0, len(labels) - 2)] + list(rng.choice(pairs))
        litems = [(instance_of(rng, label), thaw(label, 'own')) for label in labels]
        clause_list.append((rng.choice(WEIGHTS), 1, lcanonical(litems)))
    support_set = set()
    for _ in range(rng.randint(*support)):
        support_set.add(frozen_label(random_label(rng, symbols)))
    return li.Programme(clause_list, frozenset(support_set))


def hand_picked_programmes():
    x, y = var('x'), var('y')
    a, b = sym('a'), sym('b')

    def c(s, t=NIL):
        return lit('c', s, t)

    def L(*pairs):
        return lcanonical(list(pairs))

    def X(clauses, support=()):
        return li.Programme([(w, 1, C) for w, C in clauses], obligation_set(support))
    return [
        ('cross links: [(c+(x)|c+(u))] + [(c-(a)|c-(u))]', {'c'},
         X([(1, L((c('+', x), c('+', U)))), (1, L((c('-', a), c('-', U))))])),
        ('loop, shared x: [(c+(x)|c+(u)), (c-(x)|c-(u)), (d(x)|d(u))]', {'c'},
         X([(1, L((c('+', x), c('+', U)), (c('-', x), c('-', U)), (app('d', x), app('d', U))))])),
        ('labels complementary, values not: [(c+(a)|c+(u))] + [(c-(b)|c-(u))]', {'c'},
         X([(1, L((c('+', a), c('+', U)))), (Q(1, 2), L((c('-', b), c('-', U))))])),
        ('values complementary, labels not: [(c+(a)|c+(p))] + [(c-(a)|c-(q))]', {'c'},
         X([(1, L((c('+', a), c('+', P)))), (Q(2, 3), L((c('-', a), c('-', Qc))))])),
        ('support makes c+(a) required: [(c+(a)|c+(a))], support {c-(u)}', {'c'},
         X([(1, L((c('+', a), c('+', a))))], [c('-', U)])),
        ('parallel links: [(c+|c+), (c+|c+)] + [(c-|c-), (c-|c-)]', {'c'},
         X([(1, L((c('+'), c('+')), (c('+'), c('+')))), (1, L((c('-'), c('-')), (c('-'), c('-'))))])),
        ('labels more general than values: [(c+(f(x))|c+(u)), (d(x)|d(u))] + [(c-(f(a))|c-(f(u)))]',
         {'c'}, X([(1, L((c('+', app('f', x)), c('+', U)), (app('d', x), app('d', U)))),
                   (3, L((c('-', app('f', a)), c('-', app('f', U)))))])),
        ('occurs check in values: [(c+(x)|c+(u)), (c-(f(x))|c-(v))]', {'c'},
         X([(1, L((c('+', x), c('+', U)), (c('-', app('f', x)), c('-', V))))])),
        ('two symbols: [(a+(x)|a+(u)), (b+(x)|b+(u))] + [(a-(y)|a-(u)), (b-(y)|b-(u))]', {'a', 'b'},
         X([(1, L((lit('a', '+', x), lit('a', '+', U)), (lit('b', '+', x), lit('b', '+', U)))),
            (1, L((lit('a', '-', y), lit('a', '-', U)), (lit('b', '-', y), lit('b', '-', U))))])),
    ]


def l4_compare(B, O, X, N):
    S = X.presented()
    executed = la.execute(B, O, S, N)
    enumerated, counts = li.weighted_image(B, O, X.clauses, N)
    return executed, enumerated, counts


def check_L4(rng, N=5, cases=300):
    print('L4. Correspondence S(X)_{B,O} = mu_{B,O}(X)')
    symbols = ['a', 'b']
    start = time.perf_counter()
    ok = True
    for name, B, X in hand_picked_programmes():
        B = frozenset(B)
        for label, O in (('O = ob(X)', X.ob()),):
            executed, enumerated, counts = l4_compare(B, O, X, N)
            good = executed == enumerated
            ok = ok and good
            print('    %-90s %s (%d accepted classes, %d with |Aut| > 1)'
                  % (name, 'S = mu' if good else 'MISMATCH', counts['accepted classes'],
                     counts['accepted classes with |Aut| > 1']))
            print(show_element(executed, limit=4))
    row('L4', 'S_{B,O} = mu_{B,O}, hand-picked, O = ob(X)', ok, 'z^1..z^%d' % N, len(hand_picked_programmes()),
        time.perf_counter() - start)

    for title, mode in (('O = ob(X)', 'ob'), ('O strictly larger than ob(X)', 'larger'),
                        ('O arbitrary (labels may be outside O)', 'any')):
        start = time.perf_counter()
        ok, done, nontrivial, symmetric, loops, smallest = True, 0, 0, 0, 0, None
        accepted, required_extra, non_ground = 0, 0, 0
        while done < cases:
            B = rng.choice(nonempty_subsets(symbols))
            X = random_programme(rng, symbols)
            if not complementary_pairs(X.labels(), B):
                continue
            O = X.ob()
            if mode == 'larger':
                extra = set(random_obligations(rng, symbols, size=(1, 2)))
                literal_labels = [l for l in sorted(X.labels()) if l[0] == 'lit' and l[1] in B
                                  and not lt.required(B, X.ob(), l)]
                if literal_labels and rng.random() < 0.7:
                    # an element with the opposite sign of a label: it may make it required
                    l = rng.choice(literal_labels)
                    argument = rng.choice([NIL, random_label_term(rng), U, thaw(l[3], 'e')])
                    extra.add(frozen_label(lit(l[1], flip(l[2]), argument)))
                extra = frozenset(extra) - O
                if not extra:
                    continue
                O = O | extra
                # does the extra obligation make some occurrence required?
                required_extra += any(lt.required(B, O, l) and not lt.required(B, X.ob(), l)
                                      for l in X.labels())
            elif mode == 'any':
                keep = [o for o in sorted(O) if rng.random() < 0.6]
                O = frozenset(keep) | random_obligations(rng, symbols, size=(0, 2))
            done += 1
            executed, enumerated, counts = l4_compare(B, O, X, N)
            S = X.presented()
            nontrivial += executed != la.pi(B, O, S)
            symmetric += counts['accepted classes with |Aut| > 1'] > 0
            accepted += counts['accepted classes']
            loops += any(lt.complementary(l1, l2) and l1[1] in B
                         for _, _, C in X.clauses
                         for i, (_, l1) in enumerate(decode(C)) for (_, l2) in decode(C)[i + 1:])
            non_ground += any(variable_names(v) for _, _, C in X.clauses for v, _ in decode(C))
            if executed != enumerated:
                ok = False
                size = sum(len(C) for _, _, C in X.clauses)
                if smallest is None or size < smallest[0]:
                    smallest = (size, B, O, X, executed, enumerated)
        print('    %s: %d random programmes (2-3 clauses of 1-3 items, support 0-2), %d with some '
              'link contracted in S_{B,O}, %d with a class with |Aut| > 1, %d with a loop pair (two '
              'complementary labels on B in one clause), %d with a non-ground value; %d '
              'accepted classes in all%s'
              % (title, done, nontrivial, symmetric, loops, non_ground, accepted,
                 ('; %d where the extra obligations make an occurrence required' % required_extra)
                 if mode == 'larger' else ''))
        if smallest:
            size, B, O, X, executed, enumerated = smallest
            print('    smallest mismatch: B = %s, O = %s\n%s\n    S_{B,O}:\n%s\n    mu:\n%s'
                  % (sorted(B), show_obligations(O), show_programme(X), show_element(executed),
                     show_element(enumerated)))
        row('L4', 'S_{B,O} = mu_{B,O}, random, ' + title, ok, 'z^1..z^%d' % N,
            '%d (%d nontrivial, %d with |Aut| > 1, %d with loops)' % (done, nontrivial, symmetric, loops)
            + ('; %d with a new requirement' % required_extra if mode == 'larger' else ''),
            time.perf_counter() - start, 'see output' if smallest else '')


# ===================================================== L5: weighted staging

def symbols_of_programme(X):
    """The symbols of the literals of X: in values, labels and support."""
    found = set()
    for _, _, C in X.clauses:
        for v, l in decode(C):
            for e in (v, l):
                if e[0] == 'lit':
                    found.add(e[1])
    for o in X.support:
        if o[0] == 'lit':
            found.add(o[1])
    return found


def partner_programme(rng, X, symbols, clauses=(1, 2), items=(1, 3), support=(0, 1)):
    """A random programme over `symbols` whose labels are often complementary to
    labels of X: opposite signs of X's labels with symbols in `symbols`, with
    their argument kept or replaced, and random labels."""
    targets = [l for l in sorted(X.labels()) if l[0] == 'lit' and l[1] in symbols]
    pool = set(random_obligations(rng, symbols, size=(1, 2), partner=0.5)) if symbols else set()
    for l in targets:
        argument = rng.choice([thaw(l[3], 'k'), thaw(l[3], 'k'), U, random_label_term(rng), NIL])
        pool.add(frozen_label(lit(l[1], flip(l[2]), argument)))
    if not pool:
        pool = {frozen_label(app('g', U))}
    pool = sorted(pool)
    clause_list = []
    for _ in range(rng.randint(*clauses)):
        labels = [rng.choice(pool) for _ in range(rng.randint(*items))]
        litems = [(instance_of(rng, label), thaw(label, 'own')) for label in labels]
        clause_list.append((rng.choice(WEIGHTS), 1, lcanonical(litems)))
    support_set = {frozen_label(random_label(rng, symbols)) for _ in range(rng.randint(*support))}
    return li.Programme(clause_list, frozenset(support_set))


def staged_programmes(rng, A, B, symbols):
    """X and Y built to interact: X's clauses carry pairs of complementary
    labels on A (across clauses or as loops) and literals on B - A; Y's
    clauses carry literals of the opposite sign on B - A (often
    complementary to X's) and no literal on A."""
    rest = [x for x in symbols if x not in A]
    outer = sorted(B - A) or rest
    a_pairs = []
    for _ in range(rng.randint(1, 2)):
        f = rng.choice(sorted(A))
        t = random_label_term(rng)
        u = rng.choice([t, U, random_label_term(rng)])
        a_pairs.append((frozen_label(lit(f, '+', t)), frozen_label(lit(f, '-', u))))
    outer_labels = []
    for _ in range(rng.randint(1, 2)):
        f = rng.choice(outer)
        outer_labels.append(frozen_label(lit(f, rng.choice('+-'), rng.choice([U, random_label_term(rng), NIL]))))
    clauses = []
    for _ in range(rng.randint(2, 3)):
        labels = []
        plus, minus = rng.choice(a_pairs)
        labels.append(rng.choice([plus, minus]))
        if rng.random() < 0.3:
            labels.append(minus if labels[0] == plus else plus)     # a loop
        if rng.random() < 0.7:
            labels.append(rng.choice(outer_labels))
        if rng.random() < 0.2:
            labels.append(frozen_label(app('d', U)))
        litems = [(instance_of(rng, l), thaw(l, 'own')) for l in labels]
        clauses.append((rng.choice(WEIGHTS), 1, lcanonical(litems)))
    support_X = {frozen_label(random_label(rng, symbols)) for _ in range(rng.randint(0, 1))}
    X = li.Programme(clauses, frozenset(support_X))
    clause_list = []
    for _ in range(rng.randint(1, 2)):
        labels = []
        for _ in range(rng.randint(1, 2)):
            l = rng.choice(outer_labels)
            argument = rng.choice([thaw(l[3], 'k'), thaw(l[3], 'k'), U, random_label_term(rng)])
            labels.append(frozen_label(lit(l[1], flip(l[2]), argument)))
        if rng.random() < 0.3 and rest:
            labels.append(frozen_label(random_label(rng, rest)))
        litems = [(instance_of(rng, l), thaw(l, 'own')) for l in labels]
        clause_list.append((rng.choice(WEIGHTS), 1, lcanonical(litems)))
    support_Y = {frozen_label(random_label(rng, rest)) for _ in range(rng.randint(0, 1))} if rest else set()
    return X, li.Programme(clause_list, frozenset(support_Y))


L5_TAGS = []      # for each call of l5_sides: the tag sets of the accepted classes on the left


def l5_sides(A, B, X, Y, N, keep_support=True):
    """The three sides of L5: mu_{B,O'}(X_A + Y) with O' = ob(X_A + Y),
    mu_{B,O}(X + Y) and (S(X)_{A,O} + S(Y))_{B,O} with O = ob(X + Y)."""
    XA, _ = li.residual_programme(A, X, N, keep_support=keep_support)
    O = (X + Y).ob()
    O_left = (XA + Y).ob()
    tags = ['R%d' % min(n, 2) for _, n, _ in XA.clauses] + ['Y'] * len(Y.clauses)
    left, counts = li.mu(B, O_left, XA + Y, N, tags=tags)
    L5_TAGS.append(counts['tag sets'])
    right = li.mu(B, O, X + Y, N)
    algebra = la.execute(B, O, la.add(la.execute(A, O, X.presented(), N), Y.presented()), N)
    return XA, O, O_left, left, right, algebra


L5_BATCHES = [(5, 600), (6, 150)]


def check_L5(rng, batches=None):
    print('L5. Weighted staging: mu((X_A + Y)_B) = mu((X + Y)_B) '
          '= (S(X)_{A,O} + S(Y))_{B,O}, O = ob(X + Y), A <= B')
    for N, cases in (batches or L5_BATCHES):
        clear_caches()
        l5_batch(rng, N, cases)


def l5_batch(rng, N, cases):
    symbols = ['a', 'b', 'c']
    start = time.perf_counter()
    ok1, ok2, ok_ob, ok_residual = True, True, True, True
    done, kinds, nontrivial, interacting, linked_Y, bad = 0, {}, 0, 0, 0, None
    residual_sizes, loops, non_ground = [], 0, 0
    while done < cases:
        A = rng.choice([S for S in nonempty_subsets(symbols) if len(S) <= 2])
        rest = [x for x in symbols if x not in A]
        B = A | frozenset(x for x in rest if rng.random() < 0.6)
        if done % 2:
            X, Y = staged_programmes(rng, A, B, symbols)
        else:
            X = random_programme(rng, symbols, clauses=(2, 3), items=(1, 3), support=(0, 2))
            Y = partner_programme(rng, X, rest)
        if not complementary_pairs(X.labels(), A):
            continue
        assert not (symbols_of_programme(Y) & A)
        done += 1
        loops += any(lt.complementary(l1, l2) for _, _, C in X.clauses
                     for i, (_, l1) in enumerate(decode(C)) for (_, l2) in decode(C)[i + 1:])
        non_ground += any(variable_names(v) for _, _, C in (X + Y).clauses for v, _ in decode(C))
        kinds['A = B' if A == B else 'A < B'] = kinds.get('A = B' if A == B else 'A < B', 0) + 1
        XA, O, O_left, left, right, algebra = l5_sides(A, B, X, Y, N)
        residual_sizes.append(len(XA.clauses))
        if O_left != O:
            ok_ob = False
        # S(X_A) = S(X)_{A,ob(X)} = S(X)_{A,O} (Y is free of A)
        SA = la.execute(A, X.ob(), X.presented(), N)
        if not (XA.presented() == SA == la.execute(A, O, X.presented(), N)):
            ok_residual = False
        nontrivial += SA != la.pi(A, X.ob(), X.presented())
        alone = la.add(li.mu(B, O, X, N), li.mu(B, O, Y, N))
        interacting += right != alone
        linked_Y += any({'R2', 'Y'} <= t for t in L5_TAGS[-1])
        if left != right:
            ok1 = False
        if left != algebra:
            ok2 = False
        if (left != right or left != algebra) and bad is None:
            bad = (A, B, X, Y, XA, left, right, algebra)
    seconds = time.perf_counter() - start
    print('    %d cases %s: half random (X 2-3 clauses of 1-3 items, support 0-2, with an A-pair; '
          'Y 1-2 clauses free of A), half built to interact on B - A; %d with the first stage nontrivial (S(X)_A != pi_A S(X)), %d where X and '
          'Y interact (mu(X+Y) != mu(X) + mu(Y)), %d with an accepted class on the left joining Y '
          'and a residual clause of degree >= 2; X_A has %d to %d clauses (mean %.1f); '
          '%d with a clause of X holding two complementary labels, %d with a non-ground value'
          % (done, kinds, nontrivial, interacting, linked_Y, min(residual_sizes), max(residual_sizes),
             sum(residual_sizes) / len(residual_sizes), loops, non_ground))
    print('    ob(X_A + Y) = ob(X + Y): %s; S(X_A) = S(X)_{A,ob X} = S(X)_{A,O}: %s'
          % (ok_ob, ok_residual))
    if bad:
        A, B, X, Y, XA, left, right, algebra = bad
        print('    MISMATCH: A = %s, B = %s\n    X:\n%s\n    Y:\n%s\n    X_A:\n%s\n'
              '    mu(X_A + Y):\n%s\n    mu(X + Y):\n%s\n    (S(X)_A + S(Y))_B:\n%s'
              % (sorted(A), sorted(B), show_programme(X), show_programme(Y), show_programme(XA),
                 show_element(left), show_element(right), show_element(algebra)))
    text = '%d (%s; %d nontrivial first stage, %d X-Y interacting, %d Y joined to a residual class)' % (
        done, ', '.join('%d %s' % (v, k) for k, v in sorted(kinds.items())), nontrivial, interacting,
        linked_Y)
    row('L5', 'mu((X_A + Y)_B) = mu((X + Y)_B)', ok1 and ok_ob, 'z^1..z^%d' % N, text,
        seconds, 'see output' if bad else '')
    row('L5', 'mu((X_A + Y)_B) = (S(X)_{A,O} + S(Y))_{B,O}', ok2, 'z^1..z^%d' % N, text,
        0.0, 'see output' if bad else '')
    row('L5', 'S(X_A) = S(X)_{A,ob X} = S(X)_{A,O}', ok_residual, 'z^1..z^%d' % N, text, 0.0)


# ======================================================= L7: controls

def small_programmes(items_pool, support_pool, max_items, max_clauses, max_support):
    """All programmes (as (clauses, support)) built from a pool of
    labelled items, by size: clauses are multisets of items, programmes are
    multisets of clauses (weight 1), supports are subsets of support_pool."""
    from itertools import combinations, combinations_with_replacement
    clause_shapes = []
    for n in range(1, max_items + 1):
        clause_shapes += list(combinations_with_replacement(range(len(items_pool)), n))
    result = []
    for k in range(1, max_clauses + 1):
        for clause_list in combinations_with_replacement(range(len(clause_shapes)), k):
            size = sum(len(clause_shapes[i]) for i in clause_list)
            if size > max_items:
                continue
            for t in range(0, max_support + 1):
                for support in combinations(support_pool, t):
                    clauses = [[items_pool[j] for j in clause_shapes[i]] for i in clause_list]
                    result.append((size + t, clauses, frozenset(support)))
    result.sort(key=lambda r: r[0])
    return result


def make_programme(clauses, support):
    return li.Programme([(1, 1, lcanonical(c)) for c in clauses], obligation_set(support))


def l7_search(condition_Y, keep_support, N, max_total=6):
    """Smallest (X, Y, A, B) in a small universe where mu(X_A + Y) !=
    mu(X + Y), for the variant of L5 given by condition_Y and keep_support.
    Symbols: c in A, d in B - A; nullary literals (value = label) and
    c(p), c(q) literals."""
    items = [(lit(f, s), lit(f, s)) for f in ('c', 'd') for s in '+-']
    supports = [lit(f, s) for f in ('c', 'd') for s in '+-']
    programmes = small_programmes(items, supports, max_items=3, max_clauses=2, max_support=1)
    A = frozenset({'c'})
    searched = 0
    for total in range(2, max_total + 1):
        for sx, cx, supx in programmes:
            for sy, cy, supy in programmes:
                if sx + sy != total:
                    continue
                X, Y = make_programme(cx, supx), make_programme(cy, supy)
                if not condition_Y(X, Y):
                    continue
                searched += 1
                for B in (frozenset({'c'}), frozenset({'c', 'd'})):
                    XA, O, O_left, left, right, algebra = l5_sides(A, B, X, Y, N, keep_support)
                    if left != right:
                        print('    (searched %d pairs (X, Y) up to size %d)' % (searched, total))
                        return (total, A, B, X, Y, XA, O, O_left, left, right, algebra)
    print('    (searched %d pairs (X, Y) up to size %d, no failure)' % (searched, max_total))
    return None


def report_l7(title, best):
    if not best:
        print('    %s: no failure found in the search' % title)
        return
    size, A, B, X, Y, XA, O, O_left, left, right, algebra = best
    print('    %s: smallest failure (size %d = items + support elements):' % (title, size))
    print('      A = %s, B = %s\n      X:\n%s\n      Y:\n%s\n      X_A:\n%s'
          % (sorted(A), sorted(B), show_programme(X, '        '), show_programme(Y, '        '),
             show_programme(XA, '        ')))
    print('      O = ob(X + Y) = %s; obligations of the left side %s'
          % (show_obligations(O), show_obligations(O_left)))
    print('      mu(X_A + Y):\n%s\n      mu(X + Y):\n%s\n      (S(X)_{A,O} + S(Y))_{B,O}:\n%s'
          % (show_element(left, '        '), show_element(right, '        '),
             show_element(algebra, '        ')))
    print('      second identity mu(X_A + Y) = (S(X)_A + S(Y))_B: %s'
          % ('holds' if left == algebra else 'fails'))


def check_L7(rng, N=4, cases=150):
    print('L7. Controls')
    symbols = ['a', 'b', 'c']
    # (a): L5 with the support of X_A dropped
    start = time.perf_counter()

    def a_free(X, Y):
        return not (symbols_of_programme(Y) & {'c'})
    best_a = l7_search(a_free, keep_support=False, N=N)
    report_l7('(a) support of X_A dropped', best_a)
    failed, failed2, done = 0, 0, 0
    while done < cases:
        A = rng.choice([S for S in nonempty_subsets(symbols) if len(S) <= 2])
        rest = [x for x in symbols if x not in A]
        B = A | frozenset(x for x in rest if rng.random() < 0.6)
        X = random_programme(rng, symbols, clauses=(2, 3), items=(1, 3), support=(0, 2))
        if not complementary_pairs(X.labels(), A):
            continue
        Y = partner_programme(rng, X, rest)
        done += 1
        XA, O, O_left, left, right, algebra = l5_sides(A, B, X, Y, N, keep_support=False)
        failed += left != right
        failed2 += left != algebra
    print('    (a) random cases as in L5: mu(X_A + Y) != mu(X + Y) in %d of %d; '
          '!= (S(X)_A + S(Y))_B in %d' % (failed, done, failed2))
    row('L7a', 'L5 with the support of X_A dropped', best_a is not None and failed > 0,
        'z^1..z^%d' % N, 'smallest of a search; random: fails %d/%d' % (failed, done),
        time.perf_counter() - start, 'identity fails, as it should')

    # (b): Y has a literal on A complementary to a label of X
    start = time.perf_counter()

    def b_condition(X, Y):
        A = {'c'}
        return any(l[0] == 'lit' and l[1] in A and any(lt.complementary(l, m) for m in X.labels())
                   for _, _, C in Y.clauses for _, l in decode(C))
    best_b = l7_search(b_condition, keep_support=True, N=N)
    report_l7('(b) Y has an A-literal complementary to a label of X', best_b)
    failed, failed2, done = 0, 0, 0
    differs, fixed_ok, both_explained = 0, True, True
    while done < cases:
        A = rng.choice([S for S in nonempty_subsets(symbols) if len(S) <= 2])
        rest = [x for x in symbols if x not in A]
        B = A | frozenset(x for x in rest if rng.random() < 0.6)
        X = random_programme(rng, symbols, clauses=(2, 3), items=(1, 3), support=(0, 2))
        if not complementary_pairs(X.labels(), A):
            continue
        Y = partner_programme(rng, X, symbols)      # may use A
        if not b_condition_general(A, X, Y):
            continue
        done += 1
        XA, O, O_left, left, right, algebra = l5_sides(A, B, X, Y, N)
        failed += left != right
        failed2 += left != algebra
        # the mechanism of the second failure: executing relative to ob(X) and to O differ
        inner_X = la.execute(A, X.ob(), X.presented(), N)
        differs += inner_X != la.execute(A, O, X.presented(), N)
        fixed_ok = fixed_ok and left == la.execute(B, O, la.add(inner_X, Y.presented()), N)
        both_explained = both_explained and ((left != algebra) <= (inner_X != la.execute(A, O, X.presented(), N)))
    print('    (b) random cases with such a Y: mu(X_A + Y) != mu(X + Y) in %d of %d; '
          '!= (S(X)_A + S(Y))_B in %d' % (failed, done, failed2))
    print('    (b) S(X)_{A,ob X} != S(X)_{A,O} in %d of them; the second identity fails only '
          'there: %s; with S(X)_{A,ob X} in place of S(X)_{A,O} it holds in all %d: %s'
          % (differs, both_explained, done, fixed_ok))
    row('L7b', 'L5 with Y having an A-literal complementary to a label of X',
        best_b is not None and failed > 0, 'z^1..z^%d' % N,
        'smallest of a search; random: fails %d/%d' % (failed, done),
        time.perf_counter() - start, 'identity fails, as it should')


def b_condition_general(A, X, Y):
    """Has Y a label on A complementary to a label of X?"""
    return any(l[0] == 'lit' and l[1] in A and any(lt.complementary(l, m) for m in X.labels())
               for _, _, C in Y.clauses for _, l in decode(C))


# ================================================== main

def clear_caches():
    """Empty the memo tables between checks: they only grow, and a large
    heap slows Python's garbage collector (performance only)."""
    for f in (tsalg.times, tsalg.contract_once, la.contract_once, la.has_required,
              lt.complementary, lt.required, lt.complementary_to_some):
        f.cache_clear()
    gc.collect()


def main():
    wanted = set(sys.argv[1:])
    checks = [('L0', lambda: check_L0(random.Random(100))),
              ('L1', lambda: check_L1(random.Random(101))),
              ('L2', lambda: check_L2(random.Random(102))),
              ('L3', lambda: check_L3(random.Random(103))),
              ('L4', lambda: check_L4(random.Random(104))),
              ('L5', lambda: check_L5(random.Random(105))),
              ('L6', lambda: check_L6(random.Random(106))),
              ('L7', lambda: check_L7(random.Random(107)))]
    begin = time.perf_counter()
    for name, check in checks:
        if not wanted or name in wanted:
            clear_caches()
            check()
            print()
    headers = ('check', 'what', 'result', 'degrees', 'cases', 'seconds', 'note')
    widths = [max(len(r[i]) for r in ROWS + [headers]) for i in range(len(headers))]
    print('| ' + ' | '.join(h for h in headers) + ' |')
    print('| ' + ' | '.join('---' for _ in headers) + ' |')
    for r in ROWS:
        print('| ' + ' | '.join(r) + ' |')
    print('\nall passed: %s; total %.1f s' % (all(r[2] == 'pass' for r in ROWS),
                                             time.perf_counter() - begin))


if __name__ == '__main__':
    main()
