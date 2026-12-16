#!/usr/bin/env python3
"""Structural staging for programmes with groups, checked by enumeration.

Ground programmes: an item is a literal (symbol, sign) or a constant; labels equal
values, so links and requirement read the items, and solvability is trivial.

An interaction is a list of instances (one clause each) and a matching of their
occurrences (instance, position). It is accepted on a selection `sel` relative to
obligations `O` when every link joins complementary literals with symbol in `sel`,
the instances are connected by links, and every occurrence required on `sel`
(a literal with symbol in `sel`, complementary to an element of `O`) is linked.

A clause carries a finite group: its order (the abstract order, kernel included)
and the set of permutations of positions by which it acts (its image; each keeps
the items, so it is a variant map). An isomorphism of interactions is a bijection
of instances keeping clauses, with a group element at each instance, carrying
links onto links. For a vector t of multiplicities, the group
H_t = prod_j (G_j wr S_{t_j}) acts on the accepted interactions with that instance
list; classes are orbits and automorphism groups are stabilisers, so
|Aut| = |H_t| / |orbit|.

Execution on A kept as a programme (the residual programme X_A): one clause per
class, with the items at its unlinked occurrences, its automorphism group (order
|Aut|, acting on those positions), its leaves (the leaf clauses of X it expands
to), and the obligations of X.

Everything is truncated at N leaves in total; expansion keeps leaves, so the
comparisons are exact below the bound.
"""
import itertools
import random
import sys
from collections import defaultdict
from fractions import Fraction
from math import factorial


def item(s):
    """'b+' -> ('L', 'b', '+'); 'a' -> ('T', 'a')."""
    if s[-1] in '+-':
        return ('L', s[:-1], s[-1])
    return ('T', s)


def show(x):
    return x[1] + x[2] if x[0] == 'L' else x[1]


def comp(x, y):
    return x[0] == 'L' and y[0] == 'L' and x[1] == y[1] and x[2] != y[2]


def required(x, sel, O):
    return x[0] == 'L' and x[1] in sel and any(comp(x, o) for o in O)


class Clause:
    def __init__(self, items, order=1, perms=None, leaves=None, name=None):
        self.items = tuple(items)
        n = len(self.items)
        ident = tuple(range(n))
        ps = set(perms or []) | {ident}
        for p in ps:
            assert sorted(p) == list(range(n)), p
            assert all(self.items[p[i]] == self.items[i] for i in range(n)), (p, self.items)
        self.perms = sorted(ps)
        self.order = order
        assert _is_group(self.perms), self.perms
        assert order % len(self.perms) == 0, (order, len(self.perms))
        self.name = name
        self.leaves = tuple(sorted(leaves if leaves is not None else (name,)))

    def __repr__(self):
        return '[%s]/%d' % (', '.join(show(x) for x in self.items), self.order)


def _is_group(perms):
    s = set(perms)
    return all(tuple(a[b[i]] for i in range(len(a))) in s for a in s for b in s)


def compose(a, b):
    """(a o b)(i) = a[b[i]]."""
    return tuple(a[b[i]] for i in range(len(a)))


def closure(gens, n):
    ident = tuple(range(n))
    group = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = compose(h, g)
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
    return sorted(group)


def vectors(prog, N):
    """Multiplicity vectors with at most N leaves in total, and at least one instance."""
    sizes = [len(c.leaves) for c in prog]

    def rec(j, budget):
        if j == len(prog):
            yield ()
            return
        s = sizes[j]
        top = budget // s if s > 0 else 0
        for k in range(top + 1):
            for rest in rec(j + 1, budget - k * s):
                yield (k,) + rest

    for t in rec(0, N):
        if sum(t) > 0:
            yield t


def matchings(occs, item_of, sel, O):
    n = len(occs)
    req = [required(item_of[o], sel, O) for o in occs]
    linkable = [item_of[o][0] == 'L' and item_of[o][1] in sel for o in occs]
    used = [False] * n
    cur = []
    out = []

    def rec(k):
        while k < n and used[k]:
            k += 1
        if k == n:
            out.append(frozenset(cur))
            return
        used[k] = True
        if not req[k]:
            rec(k + 1)
        if linkable[k]:
            for m in range(k + 1, n):
                if not used[m] and linkable[m] and comp(item_of[occs[k]], item_of[occs[m]]):
                    used[m] = True
                    cur.append(frozenset((occs[k], occs[m])))
                    rec(k + 1)
                    cur.pop()
                    used[m] = False
        used[k] = False

    rec(0)
    return out


def connected(ninst, links):
    parent = list(range(ninst))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for l in links:
        (i, _), (j, _) = tuple(l)
        a, b = find(i), find(j)
        if a != b:
            parent[a] = b
    return len({find(i) for i in range(ninst)}) == 1


def act(links, sigma, local):
    """Image of a link set under instance map sigma and local position maps."""
    return frozenset(frozenset((sigma[i], local[i][p]) for (i, p) in l) for l in links)


FCAP = 400000


class TooLarge(Exception):
    """The formal group of a class is too large to enumerate; the case is skipped."""


def interaction_classes(prog, O, sel, N, keep=False):
    """Classes of accepted interactions over prog on sel relative to O, up to N leaves.

    Returns (classes, residual_clauses): classes maps (residual, leaves) to a
    list of (|Aut|, t); residual_clauses (when keep) lists the clauses of the
    residual programme.
    """
    classes = defaultdict(list)
    residual_clauses = []
    for t in vectors(prog, N):
        inst = [j for j, k in enumerate(t) for _ in range(k)]
        occs = [(i, p) for i, j in enumerate(inst) for p in range(len(prog[j].items))]
        item_of = {(i, p): prog[inst[i]].items[p] for (i, p) in occs}
        T = [m for m in matchings(occs, item_of, sel, O) if connected(len(inst), m)]
        if not T:
            continue
        index = {m: k for k, m in enumerate(T)}
        parent = list(range(len(T)))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        ninst = len(inst)
        ident_local = [tuple(range(len(prog[j].items))) for j in inst]
        gens = []
        for a in range(ninst - 1):
            if inst[a] == inst[a + 1]:
                sigma = list(range(ninst))
                sigma[a], sigma[a + 1] = a + 1, a
                gens.append((sigma, ident_local))
        for a in range(ninst):
            for p in prog[inst[a]].perms:
                if p != ident_local[a]:
                    local = list(ident_local)
                    local[a] = p
                    gens.append((list(range(ninst)), local))
        for k, m in enumerate(T):
            for sigma, local in gens:
                y = act(m, sigma, local)
                assert y in index, 'acceptance not invariant'
                ra, rb = find(k), find(index[y])
                if ra != rb:
                    parent[ra] = rb
        orbits = defaultdict(list)
        for k in range(len(T)):
            orbits[find(k)].append(k)
        H = 1
        for j, k in enumerate(t):
            H *= factorial(k) * prog[j].order ** k
        leaves = tuple(sorted(x for j in inst for x in prog[j].leaves))
        for members in orbits.values():
            assert H % len(members) == 0
            aut = H // len(members)
            rep = T[min(members)]
            linked = {o for l in rep for o in l}
            free = [o for o in occs if o not in linked]
            residual = tuple(sorted(show(item_of[o]) for o in free))
            classes[(residual, leaves)].append((aut, t))
            if keep:
                residual_clauses.append(residual_clause(prog, inst, rep, free, item_of, aut, leaves))
    return classes, residual_clauses


def residual_clause(prog, inst, rep, free, item_of, aut, leaves):
    """The clause of a class: items at its unlinked occurrences, with Aut acting."""
    ninst = len(inst)
    types = sorted(set(inst))
    instances_of = {j: [i for i in range(ninst) if inst[i] == j] for j in types}
    size = 1
    for j in types:
        size *= factorial(len(instances_of[j])) * len(prog[j].perms) ** len(instances_of[j])
    if size > FCAP:
        raise TooLarge(size)
    pos = {o: k for k, o in enumerate(free)}
    perms = set()
    count = 0
    per_type = []
    for j in types:
        b = instances_of[j]
        opts = []
        for order in itertools.permutations(b):
            for locs in itertools.product(prog[j].perms, repeat=len(b)):
                opts.append((dict(zip(b, order)), dict(zip(b, locs))))
        per_type.append(opts)
    for combo in itertools.product(*per_type):
        sigma = [None] * ninst
        local = [None] * ninst
        for smap, lmap in combo:
            for i, v in smap.items():
                sigma[i] = v
            for i, v in lmap.items():
                local[i] = v
        if act(rep, sigma, local) == rep:
            count += 1
            perms.add(tuple(pos[(sigma[i], local[i][p])] for (i, p) in free))
    kernel = 1
    for i in range(ninst):
        c = prog[inst[i]]
        assert c.order % len(c.perms) == 0
        kernel *= c.order // len(c.perms)
    assert count * kernel == aut, (count, kernel, aut)
    return Clause([item_of[o] for o in free], order=aut, perms=sorted(perms), leaves=leaves)


def execute(prog, O, A, N):
    """The residual programme X_A: one clause per class, with its group."""
    return interaction_classes(prog, O, A, N, keep=True)[1]


def labels(prog):
    return {x for c in prog for x in c.items if x[0] == 'L'}


def auts(classes):
    return {k: sorted(a for a, _ in v) for k, v in classes.items()}


def first_difference(c1, c2):
    a1, a2 = auts(c1), auts(c2)
    for k in sorted(set(a1) | set(a2)):
        if a1.get(k) != a2.get(k):
            return k, a1.get(k), a2.get(k)
    return None


# ---------------------------------------------------------------- tests

SYMS = ['b', 'c', 'e']
CONSTS = ['a', 'd']


def random_clause(rng, syms, name, maxlen=3, groups=True):
    n = rng.randint(1, maxlen)
    pool = [s + g for s in syms for g in '+-'] + CONSTS
    items = [item(rng.choice(pool)) for _ in range(n)]
    order, perms = 1, []
    if groups:
        variant = [p for p in itertools.permutations(range(n))
                   if all(items[p[i]] == items[i] for i in range(n))]
        g = rng.choice(variant)
        perms = closure([g], n)
        order = len(perms) * rng.choice([1, 1, 1, 2, 3])
    return Clause(items, order=order, perms=perms, name=name)


def random_programme(rng, syms, prefix, k, groups):
    return [random_clause(rng, syms, '%s%d' % (prefix, i), groups=groups) for i in range(k)]


def check_staging(X, W, A, B, N, support=()):
    """(X_A + W)_B against (X + W)_{A u B}, and (X_A + W)_B against (X_A + W)_{A u B}."""
    OX = labels(X) | set(support)
    O = OX | labels(W)
    XA = execute(X, OX, A, N)
    staged, _ = interaction_classes(XA + W, O, B, N)
    staged_union, _ = interaction_classes(XA + W, O, A | B, N)
    direct, _ = interaction_classes(X + W, O, A | B, N)
    return first_difference(staged, direct), first_difference(staged, staged_union), staged


def check_three(X, C, A, B, N):
    """((X_C)_A)_B against X_{C u A u B}."""
    OX = labels(X)
    XC = execute(X, OX, C, N)
    XCA = execute(XC, OX, A, N)
    staged, _ = interaction_classes(XCA, OX, B, N)
    direct, _ = interaction_classes(X, OX, C | A | B, N)
    return first_difference(staged, direct), staged


def check_weights(prog, O, sel, N):
    """Weights: the sum of 1/|Aut| with the groups equals the sum with trivial
    groups and weights 1/|G_j|."""
    sym, _ = interaction_classes(prog, O, sel, N)
    plain_prog = [Clause(c.items, order=1, perms=[], leaves=c.leaves) for c in prog]
    plain, _ = interaction_classes(plain_prog, O, sel, N)
    s1 = defaultdict(Fraction)
    for k, v in sym.items():
        for a, _ in v:
            s1[k] += Fraction(1, a)
    s2 = defaultdict(Fraction)
    for k, v in plain.items():
        for a, t in v:
            w = Fraction(1, a)
            for j, m in enumerate(t):
                w /= Fraction(prog[j].order) ** m
            s2[k] += w
    for k in sorted(set(s1) | set(s2)):
        if s1.get(k, 0) != s2.get(k, 0):
            return k, s1.get(k), s2.get(k)
    return None


def check_private(X, Y, A, B, N, supportY):
    """P1 only: Y has no occurrence on A but may have obligations on A.

    Compares (X_A + Y)_B, with X_A executed relative to ob(X) alone, against
    (X + Y)_{A u B}. Expected to agree when A lies within B.
    """
    OX = labels(X)
    O = OX | labels(Y) | set(supportY)
    XA = execute(X, OX, A, N)
    staged, _ = interaction_classes(XA + Y, O, B, N)
    direct, _ = interaction_classes(X + Y, O, A | B, N)
    return first_difference(staged, direct), staged


def named(items, order=1, perms=(), name=None):
    return Clause([item(s) for s in items], order=order, perms=list(perms), name=name)


def hand_tests(N):
    out = []
    # Two stages, on b and then on e: X = [b+, b-, e+], W = [e-, a] + [e-, d].
    X = [named(['b+', 'b-', 'e+'], name='x')]
    W = [named(['e-', 'a'], name='w1'), named(['e-', 'd'], name='w2')]
    d1, d2, st = check_staging(X, W, {'b'}, {'b', 'e'}, N)
    out.append(('two stages, A={b}, B={b,e}', d1, d2, sum(len(v) for v in st.values())))
    d1, d2, st = check_staging(X, W, {'b'}, {'e'}, N)
    out.append(('two stages, A={b}, B={e} (A not in B)', d1, d2, sum(len(v) for v in st.values())))
    # With the clause [b+, b-] added: cycles of every length.
    X2 = X + [named(['b+', 'b-'], name='y')]
    d1, d2, st = check_staging(X2, W, {'b'}, {'e'}, N)
    out.append(('two stages with [b+, b-], A={b}, B={e}', d1, d2, sum(len(v) for v in st.values())))
    # Three stages through a programme with groups.
    X3 = [named(['b+', 'b-', 'e+', 'c+'], name='x'), named(['e-', 'c-'], name='z'),
          named(['c-', 'a'], name='u')]
    d, st = check_three(X3, {'b'}, {'e'}, {'c'}, N)
    out.append(('three stages b, e, c', d, None, sum(len(v) for v in st.values())))
    # A clause with a group and a kernel: [c+, c+, e+] with C2 on the c's, order 4.
    X4 = [named(['c+', 'c+', 'e+'], order=4, perms=[(1, 0, 2)], name='g'),
          named(['c-'], name='cap'), named(['e-', 'a'], name='t')]
    d1, d2, st = check_staging(X4, [], {'c'}, {'e'}, N)
    out.append(('[c+,c+,e+] with C2 x C2, A={c}, B={e}', d1, d2, sum(len(v) for v in st.values())))
    out.append(('weights on [c+,c+,e+] with C2 x C2', check_weights(X4, labels(X4), {'c', 'e'}, N),
                None, None))
    # P1 only: in X, c+ has no partner, so it survives execution on c unrequired.
    # Y = [e-, a] has no occurrence on c, and its support c- makes c+ required.
    X5 = [named(['c+', 'e+'], name='p'), named(['e+', 'e+'], order=2, perms=[(1, 0)], name='q')]
    Y5 = [named(['e-', 'a'], name='y')]
    d, st = check_private(X5, Y5, {'c'}, {'c', 'e'}, N, [item('c-')])
    out.append(('P1 only, A={c}, B={c,e}', d, None, sum(len(v) for v in st.values())))
    d, st = check_private(X5, Y5, {'c'}, {'e'}, N, [item('c-')])
    out.append(('P1 only, A={c}, B={e} (A not in B: expected to differ)', d, None,
                sum(len(v) for v in st.values())))
    return out


def random_tests(seed, trials, N):
    rng = random.Random(seed)
    stats = defaultdict(int)
    failures = []
    for trial in range(trials):
        A = set(rng.sample(SYMS, rng.randint(1, 2)))
        B = set(rng.sample(SYMS, rng.randint(1, 3)))
        X = random_programme(rng, SYMS, 'x', rng.randint(1, 3), groups=True)
        free = [s for s in SYMS if s not in A]
        W = random_programme(rng, free, 'w', rng.randint(0, 2), groups=True) if free else []
        support = [item(rng.choice([s + g for s in SYMS for g in '+-']))
                   for _ in range(rng.randint(0, 1))]
        try:
            d1, d2, st = check_staging(X, W, A, B, N, support)
            C = set(rng.sample(SYMS, 1))
            d3, st3 = check_three(X, C, A, B, N)
            d4 = check_weights(execute(X, labels(X), A, N), labels(X), B, N)
        except TooLarge:
            stats['skipped: group too large'] += 1
            continue
        stats['run'] += 1
        stats['classes'] += sum(len(v) for v in st.values())
        stats['classes3'] += sum(len(v) for v in st3.values())
        stats['A not in B'] += not A <= B
        stats['nontrivial groups'] += any(len(c.perms) > 1 or c.order > 1 for c in X + W)
        stats['kernels'] += any(c.order > len(c.perms) for c in X + W)
        # P1 only, with A within B: a context with no occurrence on A, obligations on A.
        B2 = A | B
        Y = random_programme(rng, free, 'y', rng.randint(1, 2), groups=True) if free else []
        supY = [item(s + g) for s in sorted(A) for g in '+-' if rng.random() < 0.5]
        try:
            d5, st5 = check_private(X, Y, A, B2, N, supY)
        except TooLarge:
            stats['skipped P1: group too large'] += 1
            d5, st5 = None, {}
        stats['classes P1'] += sum(len(v) for v in st5.values())
        stats['P1 with obligations on A'] += bool(supY)
        for name, d in (('staging', d1), ('inert survivors', d2), ('three', d3), ('weights', d4), ('P1', d5)):
            if d is not None:
                failures.append((trial, name, X, W, A, B, d))
    return stats, failures


if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for row in hand_tests(N):
        print('HAND', row)
    stats, failures = random_tests(seed, trials, N)
    print('RANDOM', dict(stats))
    for f in failures[:10]:
        print('FAIL', f)
    print('failures', len(failures))
