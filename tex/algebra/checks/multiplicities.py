#!/usr/bin/env python3
"""The checks M1 to M3: staging adds multiplicities.

    python3 -I -B multiplicities.py SEED TRIALS N [bias]

The programmes here have trivial groups, and their obligations O are fixed in
every stage and need not contain their labels: this is the setting of the
section on multiplicities, where a link on a symbol f is free when neither of
its labels is required, and forced otherwise.  With multiplicities m, the
execution gives each accepted interaction the product of m_f over its free
links; executing on A and then on B is the case m = 1_A + 1_B.

Model, read literally from the definitions of the paper:
- terms: a variable is a str; a compound is a tuple (f, arg1, ...); a constant
  is (c,).
- literals: (symbol, sign, term).  A labelled item is (value, label), the
  value an instance of the label.
- a programme is a list of (clause, weight, degree), a clause a tuple of
  labelled items.
- a label is required on A when its symbol is in A and it is complementary to
  an element of O.
- an interaction: instances with their values renamed apart, and links between
  occurrences whose labels are complementary literals on the selected symbols;
  it is accepted when it is connected, complete (every required occurrence is
  linked) and solvable.

Checks:
 M1 the clause [c+(x), c-(x)] with O empty, executed in 1, 2 and 3 stages on
    {c}: the coefficients of z^d [ ] are those of -log(1 - n z), to z^5.
 M2 stagings: every accepted interaction G on C = A u B of degree at most N is
    the union of the links of exactly 2^k(G) stagings (L1, L2), where k(G) is
    the number of free links of G on A n B; a staging is a first stage L1 on A
    whose components are all accepted, and a second stage L2 on B over their
    residuals that is accepted.  Every staging expands to an accepted
    interaction on C.
 M3 series: the execution in two stages A and B, and in three stages A, B and
    a third set, computed through the residual programmes, equals the sum over
    the classes accepted on the union, each with the product of m_f over its
    free links, m_f the number of stages that contain f.
Standard library only.
"""
import itertools
import random
import sys
from fractions import Fraction
from collections import defaultdict

# ---------------------------------------------------------------- terms


def is_var(t):
    return isinstance(t, str)


def walk(t, s):
    while is_var(t) and t in s:
        t = s[t]
    return t


def occurs(v, t, s):
    t = walk(t, s)
    if is_var(t):
        return t == v
    return any(occurs(v, a, s) for a in t[1:])


def unify(eqs, s=None):
    s = dict(s or {})
    stack = list(eqs)
    while stack:
        a, b = stack.pop()
        a, b = walk(a, s), walk(b, s)
        if is_var(a) and is_var(b) and a == b:
            continue
        if is_var(a):
            if occurs(a, b, s):
                return None
            s[a] = b
            continue
        if is_var(b):
            if occurs(b, a, s):
                return None
            s[b] = a
            continue
        if a[0] != b[0] or len(a) != len(b):
            return None
        stack.extend(zip(a[1:], b[1:]))
    return s


def subst(t, s):
    t = walk(t, s)
    if is_var(t):
        return t
    return (t[0],) + tuple(subst(a, s) for a in t[1:])


def rename(t, suf):
    if is_var(t):
        return t + suf
    return (t[0],) + tuple(rename(a, suf) for a in t[1:])


def lit_map(l, fn):
    return (l[0], l[1], fn(l[2]))


def complementary(l1, l2):
    if l1[0] != l2[0] or l1[1] == l2[1]:
        return False
    return unify([(rename(l1[2], '#1'), rename(l2[2], '#2'))]) is not None


def required(label, A, O):
    return label[0] in A and any(complementary(label, o) for o in O)

# ---------------------------------------------------------------- canonical forms


def anon(t):
    if is_var(t):
        return '_'
    return (t[0],) + tuple(anon(a) for a in t[1:])


def canon_term(t, m):
    if is_var(t):
        if t not in m:
            m[t] = 'v%d' % len(m)
        return m[t]
    return (t[0],) + tuple(canon_term(a, m) for a in t[1:])


def canon_label(l):
    return lit_map(l, lambda t: canon_term(t, {}))


def canon_clause(items):
    """Labelled clause up to Aut_R: permutations of positions, one renaming of the values,
    a renaming of each label separately."""
    keyed = [((it[0][0], it[0][1], anon(it[0][2])), canon_label(it[1]), it) for it in items]
    keyed.sort(key=lambda k: repr((k[0], k[1])))
    groups = []
    for k in keyed:
        if groups and (groups[-1][0][0], groups[-1][0][1]) == (k[0], k[1]):
            groups[-1].append(k)
        else:
            groups.append([k])
    best = None
    for choice in itertools.product(*[itertools.permutations(g) for g in groups]):
        m = {}
        out = tuple((lit_map(k[2][0], lambda t: canon_term(t, m)), k[1])
                    for g in choice for k in g)
        r = repr(out)
        if best is None or r < best[0]:
            best = (r, out)
    return best[1] if best else ()

# ---------------------------------------------------------------- interactions


def matchings(pairs):
    """All sets of pairwise disjoint pairs from the list."""
    out = []

    def rec(i, used, acc):
        if i == len(pairs):
            out.append(tuple(acc))
            return
        rec(i + 1, used, acc)
        p, q = pairs[i]
        if p not in used and q not in used:
            rec(i + 1, used | {p, q}, acc + [pairs[i]])
    rec(0, frozenset(), [])
    return out


def components(n, links, vert):
    parent = list(range(n))

    def f(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for (p, q) in links:
        a, b = f(vert[p]), f(vert[q])
        if a != b:
            parent[a] = b
    return [f(i) for i in range(n)]


def instances_of(counts):
    inst = []
    for j, n in enumerate(counts):
        for k in range(n):
            inst.append(j)
    return inst


class Inst:
    """Labelled instances of a plain programme, with occurrences renamed apart."""

    def __init__(self, prog, counts):
        self.prog = prog
        self.inst = instances_of(counts)
        self.occ = []          # (instance, position)
        self.val = {}          # occurrence -> renamed value literal
        self.lab = {}          # occurrence -> label literal
        for v, j in enumerate(self.inst):
            for r, (value, label) in enumerate(prog[j][0]):
                o = (v, r)
                self.occ.append(o)
                self.val[o] = lit_map(value, lambda t, v=v: rename(t, '@%d' % v))
                self.lab[o] = label

    def adm_pairs(self, syms, occs=None):
        occs = self.occ if occs is None else occs
        out = []
        for i in range(len(occs)):
            for k in range(i + 1, len(occs)):
                p, q = occs[i], occs[k]
                if self.lab[p][0] in syms and complementary(self.lab[p], self.lab[q]):
                    out.append((p, q))
        return out


def eqs_of(links, val, s=None):
    return [(subst(val[p][2], s or {}), subst(val[q][2], s or {})) for (p, q) in links]


def accepted(I, links, syms, O):
    """Accepted on syms relative to O: connected, complete, solvable. Returns the mgu or None."""
    n = len(I.inst)
    comp = components(n, links, {o: o[0] for o in I.occ})
    if len(set(comp)) != 1:
        return None
    linked = {o for l in links for o in l}
    for o in I.occ:
        if o not in linked and required(I.lab[o], syms, O):
            return None
    return unify(eqs_of(links, I.val))


def residual(I, links, s):
    linked = {o for l in links for o in l}
    return canon_clause([(lit_map(I.val[o], lambda t: subst(t, s)), I.lab[o])
                         for o in I.occ if o not in linked])


def free_link(I, link, inter, O):
    p, q = link
    return I.lab[p][0] in inter and not required(I.lab[p], inter, O) \
        and not required(I.lab[q], inter, O)

# ---------------------------------------------------------------- (F) fibres


def staged_structures(I, A, B, O):
    """All (L1, L2): first stage on A with every component accepted, second stage on B over
    the residuals, accepted. Returns a dict: union of links -> number of (L1, L2)."""
    n = len(I.inst)
    vert = {o: o[0] for o in I.occ}
    out = defaultdict(int)
    for L1 in matchings(I.adm_pairs(A)):
        comp = components(n, L1, vert)
        linked1 = {o for l in L1 for o in l}
        if any(o not in linked1 and required(I.lab[o], A, O) for o in I.occ):
            continue
        s1 = unify(eqs_of(L1, I.val))
        if s1 is None:
            continue
        rest = [o for o in I.occ if o not in linked1]
        val2 = {o: lit_map(I.val[o], lambda t: subst(t, s1)) for o in rest}
        pairs2 = [(p, q) for i, p in enumerate(rest) for q in rest[i + 1:]
                  if I.lab[p][0] in B and complementary(I.lab[p], I.lab[q])]
        for L2 in matchings(pairs2):
            # connected over the components
            roots = sorted(set(comp))
            idx = {r: i for i, r in enumerate(roots)}
            c2 = components(len(roots), L2, {o: idx[comp[o[0]]] for o in rest})
            if len(set(c2)) != 1:
                continue
            linked2 = {o for l in L2 for o in l}
            if any(o not in linked2 and required(I.lab[o], B, O) for o in rest):
                continue
            if unify(eqs_of(L2, val2)) is None:
                continue
            out[frozenset(L1) | frozenset(L2)] += 1
    return out


def check_fibres(prog, O, A, B, N, log):
    C, inter = A | B, A & B
    bad = 0
    total = 0
    for counts in itertools.product(*[range(N + 1)] * len(prog)):
        if not 0 < sum(counts) <= N:
            continue
        I = Inst(prog, counts)
        st = staged_structures(I, A, B, O)
        direct = {}
        for L in matchings(I.adm_pairs(C)):
            if accepted(I, L, C, O) is not None:
                direct[frozenset(L)] = sum(1 for l in L if free_link(I, l, inter, O))
        for G, k in direct.items():
            total += 1
            if st.get(G, 0) != 2 ** k:
                bad += 1
                log.append(('fibre', counts, sorted(G), st.get(G, 0), k))
        for G in st:
            if G not in direct:
                bad += 1
                log.append(('not accepted on C', counts, sorted(G)))
    return total, bad

# ---------------------------------------------------------------- (M) series


def mu(prog, syms, O, N, weight_fn=None):
    """mu of the execution on syms rel O, truncated at degree N:
    dict (degree, canonical residual) -> Fraction. weight_fn(I, links) multiplies weights."""
    out = defaultdict(Fraction)
    degs = [d for (_, _, d) in prog]
    ranges = [range(N // d + 1) for d in degs]
    for counts in itertools.product(*ranges):
        deg = sum(c * d for c, d in zip(counts, degs))
        if not 0 < deg <= N:
            continue
        I = Inst(prog, counts)
        w = Fraction(1)
        for c, (_, wt, _) in zip(counts, prog):
            w *= Fraction(wt) ** c
            for i in range(2, c + 1):
                w /= i
        for L in matchings(I.adm_pairs(syms)):
            s = accepted(I, L, syms, O)
            if s is None:
                continue
            f = weight_fn(I, L) if weight_fn else 1
            out[(deg, residual(I, L, s))] += w * f
    return {k: v for k, v in out.items() if v != 0}


def as_programme(series):
    return [(tuple(res), wt, deg) for (deg, res), wt in sorted(series.items(), key=repr)]


def staged_mu(prog, stages, O, N):
    s = mu(prog, stages[0], O, N)
    for A in stages[1:]:
        s = mu(as_programme(s), A, O, N)
    return s


def predicted_mu(prog, stages, O, N):
    C = frozenset().union(*stages)
    m = {f: sum(1 for A in stages if f in A) for f in C}

    def wf(I, L):
        out = 1
        for l in L:
            f = I.lab[l[0]][0]
            if m[f] > 1 and not required(I.lab[l[0]], C, O) and not required(I.lab[l[1]], C, O):
                out *= m[f]
        return out
    return mu(prog, C, O, N, wf)

# ---------------------------------------------------------------- examples


def L(f, s, t):
    return (f, s, t)


def item(v, l=None):
    return (v, l if l is not None else v)


X, Y = 'x', 'y'
BIAS = False
a0, b0 = ('a0',), ('b0',)


def random_programme(rng):
    syms = ['a', 'b', 'c']
    terms = [X, Y, a0, b0, ('g', X)]
    prog = []
    for _ in range(rng.randint(1, 3)):
        items = []
        for _ in range(rng.randint(1, 3)):
            f = rng.choice(syms)
            s = rng.choice('+-')
            lab_t = rng.choice([X, Y, a0, ('g', X)])
            # value: an instance of the label
            if is_var(lab_t):
                val_t = rng.choice([lab_t, a0, b0, ('g', Y)]) if rng.random() < 0.5 else lab_t
            elif lab_t == ('g', X):
                val_t = rng.choice([('g', X), ('g', a0)])
            else:
                val_t = lab_t
            items.append(item(L(f, s, val_t), L(f, s, lab_t)))
        prog.append((tuple(items), 1, 1))
    if BIAS:
        O = [L(rng.choice(syms), rng.choice('+-'), rng.choice([a0, b0]))
             for _ in range(rng.randint(0, 1))]
        A = frozenset(['c'] + rng.sample(['a', 'b'], rng.randint(0, 1)))
        B = frozenset(['c'] + rng.sample(['a', 'b'], rng.randint(0, 1)))
        return prog, O, A, B
    O = [L(rng.choice(syms), rng.choice('+-'), rng.choice([X, a0, b0]))
         for _ in range(rng.randint(0, 3))]
    A = frozenset(rng.sample(syms, rng.randint(1, 3)))
    B = frozenset(rng.sample(syms, rng.randint(1, 3)))
    return prog, O, A, B


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    global BIAS
    BIAS = len(sys.argv) > 4 and sys.argv[4] == 'bias'
    rng = random.Random(seed)
    log = []
    # known series: the wire [c+, c-] with O empty, A = B = {c}
    wire = [((item(L('c', '+', X)), item(L('c', '-', X))), 1, 1)]
    c = frozenset('c')
    for n in (1, 2, 3):
        s = staged_mu(wire, [c] * n, [], 5)
        got = [s.get((d, ()), 0) for d in range(1, 6)]
        want = [Fraction(n ** d, d) for d in range(1, 6)]
        print('wire, %d stages, closed coefficients' % n, got, 'expected -log(1-%dz):' % n, want,
              'OK' if got == want else 'FAIL')
    fib_total = fib_bad = mu_bad = mu_total = defect_cases = 0
    for t in range(trials):
        prog, O, A, B = random_programme(rng)
        tot, bad = check_fibres(prog, O, A, B, N, log)
        fib_total += tot
        fib_bad += bad
        st = staged_mu(prog, [A, B], O, N)
        pr = predicted_mu(prog, [A, B], O, N)
        plain = mu(prog, A | B, O, N)
        mu_total += 1
        if st != pr:
            mu_bad += 1
            log.append(('mu', prog, O, sorted(A), sorted(B)))
        if st != plain:
            defect_cases += 1
        # three stages
        C3 = frozenset(rng.sample(['a', 'b', 'c'], rng.randint(1, 3)))
        st3 = staged_mu(prog, [A, B, C3], O, N)
        pr3 = predicted_mu(prog, [A, B, C3], O, N)
        mu_total += 1
        if st3 != pr3:
            mu_bad += 1
            log.append(('mu3', prog, O, sorted(A), sorted(B), sorted(C3)))
    print('seed %d, %d trials, degree <= %d' % (seed, trials, N))
    print('fibres: %d accepted interactions on C checked, %d failures' % (fib_total, fib_bad))
    print('series: %d comparisons (two and three stages), %d failures; '
          'two-stage cases where staging differs from direct execution: %d'
          % (mu_total, mu_bad, defect_cases))
    for e in log[:10]:
        print('LOG', e)


if __name__ == '__main__':
    main()
