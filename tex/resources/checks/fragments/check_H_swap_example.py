"""One flow and the swap: an open case (Section 9.3).

For f = [b-((((y, y), y'), (y'', x))), b+(((y'', x), (z, (y, z))))], written
below with the variables V0 = y, V1 = y', V2 = y'', V3 = x and V4 = z, and
the swap S = [b-((Y1, Y2)), b+((Y2, Y1))], the script checks:

- the shape: no symbols, both arguments pairs and nonlinear, neither set of
  variables containing the other, and a variable at two depths inside the
  positive argument;
- (H): the flows of the words of f + S, closed under right products with
  f and with S, are all defined and all close, and there are 17 of them,
  up to renaming. In f + S every negative position is a partner of every
  positive one, so Proposition "Route flows"(3) gives (H);
- Proposition "Disjoint flows"(3) holds at no N: there are products
  f S^e1 f ... S^e(N-1) f, defined and not disjoint, for every N;
- the rows: neither f + S nor, for any of the six orders of the three
  common variables of f, the programme of the two shared-value flows of
  Lemma "Shared values" lies in one of the rows 1 to 7 and 9 to 15 of
  Table 5, nor in row 15 with weighted depths. The rows are tested on their
  definitions, for programmes without symbols in which every negative
  position is a partner of every positive one, row 10 on the step graph;
  row 8 is not a condition on the arguments.

Controls: for [b-((((y, y), y'), (y'', x))), b+((((y', y'), z), (y'', x)))],
with 17 flows of words too, the row tests find that the two shared-value
flows, with the common variables in the order y'', y', x, lie in rows 14
and 15; and for
[b-((y, (y', y'))), b+((y', (y, (y'', y''))))] with the swap, the flow of a
word does not close, so (H) fails.

Standard library only; exact arithmetic; a mismatch raises an exception.
"""

import itertools
from fractions import Fraction

LIMIT = 5000
EXAMPLE = ('(((V0,V0),V1),(V2,V3))', '((V2,V3),(V4,(V0,V4)))', 17)


def parse(s):
    pos = 0

    def term():
        nonlocal pos
        if s[pos] == '(':
            pos += 1
            a = term()
            assert s[pos] == ','
            pos += 1
            b = term()
            assert s[pos] == ')'
            pos += 1
            return ('p', a, b)
        j = pos
        while pos < len(s) and s[pos].isalnum():
            pos += 1
        name = s[j:pos]
        assert name
        return ('v', name) if name[0].isupper() else ('s', name)

    t = term()
    assert pos == len(s)
    return t


def walk(t, sub):
    while t[0] == 'v' and t[1] in sub:
        t = sub[t[1]]
    return t


def occurs(v, t, sub):
    t = walk(t, sub)
    if t[0] == 'v':
        return t[1] == v
    if t[0] == 'p':
        return occurs(v, t[1], sub) or occurs(v, t[2], sub)
    return False


def unify(pairs, sub=None):
    sub = dict(sub or {})
    stack = list(pairs)
    while stack:
        x, y = stack.pop()
        x, y = walk(x, sub), walk(y, sub)
        if x == y:
            continue
        if x[0] == 'v':
            if occurs(x[1], y, sub):
                return None
            sub[x[1]] = y
        elif y[0] == 'v':
            if occurs(y[1], x, sub):
                return None
            sub[y[1]] = x
        elif x[0] == 'p' and y[0] == 'p':
            stack.append((x[1], y[1]))
            stack.append((x[2], y[2]))
        else:
            return None
    return sub


def resolve(t, sub):
    t = walk(t, sub)
    if t[0] == 'p':
        return ('p', resolve(t[1], sub), resolve(t[2], sub))
    return t


def variables(t, acc):
    if t[0] == 'v':
        if t[1] not in acc:
            acc.append(t[1])
    elif t[0] == 'p':
        variables(t[1], acc)
        variables(t[2], acc)
    return acc


def rename(t, f):
    if t[0] == 'v':
        return ('v', f(t[1]))
    if t[0] == 'p':
        return ('p', rename(t[1], f), rename(t[2], f))
    return t


def canon(flow):
    names = variables(flow[1], variables(flow[0], []))
    m = {n: 'V%d' % i for i, n in enumerate(names)}
    return (rename(flow[0], m.__getitem__), rename(flow[1], m.__getitem__))


def copy(flow, tag):
    return (rename(flow[0], lambda n: n + '_' + tag),
            rename(flow[1], lambda n: n + '_' + tag))


def product(f, g):
    f, g = copy(f, 'l'), copy(g, 'r')
    sub = unify([(f[1], g[0])])
    if sub is None:
        return None
    return canon((resolve(f[0], sub), resolve(g[1], sub)))


def closing_value(flow):
    sub = unify([(flow[0], flow[1])])
    return None if sub is None else resolve(flow[0], sub)


def places(t, addr=(), acc=None):
    """The addresses of the places of each variable (0 left, 1 right)."""
    if acc is None:
        acc = {}
    if t[0] == 'v':
        acc.setdefault(t[1], []).append(addr)
    elif t[0] == 'p':
        places(t[1], addr + (0,), acc)
        places(t[2], addr + (1,), acc)
    return acc


def leaves(t):
    return leaves(t[1]) + leaves(t[2]) if t[0] == 'p' else 1


def symbols(t):
    if t[0] == 'p':
        return symbols(t[1]) + symbols(t[2])
    return 1 if t[0] == 's' else 0


def steps(a):
    return (a.count(0), a.count(1))


def weights(flow):
    """The weights (wL, wR) >= 1 for which the flow is shift-graded, with
    weighted depths: None if there are none, 'any' if all pairs work, or
    the ratio wL / wR that they must have."""
    pl, pr = places(flow[0]), places(flow[1])
    cons = []
    for pp in (pl, pr):
        for addrs in pp.values():
            l0, r0 = steps(addrs[0])
            for a in addrs[1:]:
                l1, r1 = steps(a)
                cons.append((l1 - l0, r1 - r0))
    moves = []
    for v in pl:
        if v in pr:
            (a, b), (c, d) = steps(pl[v][0]), steps(pr[v][0])
            moves.append((c - a, d - b))
    for (a1, b1), (a2, b2) in zip(moves, moves[1:]):
        cons.append((a2 - a1, b2 - b1))
    ratio = None
    for a, b in cons:
        if a == 0 and b == 0:
            continue
        if a == 0 or b == 0 or (a > 0) == (b > 0):
            return None
        r = Fraction(-b, a)
        if ratio is None:
            ratio = r
        elif ratio != r:
            return None
    return 'any' if ratio is None else ratio


def shift_graded(flow):
    w = weights(flow)
    return w == 'any' or w == 1


def graded(flow):
    pl, pr = places(flow[0]), places(flow[1])
    return all(len({len(a) for a in pl.get(v, []) + pr.get(v, [])}) == 1
               for v in set(pl) | set(pr))


def linear(t):
    return all(len(a) == 1 for a in places(t).values())


def shallow(t):
    return t[0] != 'p' or (t[1][0] != 'p' and t[2][0] != 'p')


def shape(t):
    return ('p', shape(t[1]), shape(t[2])) if t[0] == 'p' else 'leaf'


def nvars(t):
    return len(variables(t, []))


def rows(prog):
    """The rows 1 to 7 and 9 to 15 of Table 5 that contain a one-symbol
    programme without symbols, given by the flows (negative argument,
    positive argument) of its clauses, in which every negative position is
    a partner of every positive one; '15w' for row 15 with weights."""
    for n, p in prog:
        assert symbols(n) == 0 and symbols(p) == 0
    args = [a for fl in prog for a in fl]
    out = set()
    if all(a[0] == 'v' for a in args):
        out |= {1, 2}
    if len({shape(a) for a in args}) == 1:
        out.add(3)
    if all(linear(a) for a in args):
        out.add(4)
    if all(nvars(a) <= 1 for a in args):
        out |= {5, 6}
    ok = True
    for _, p in prog:
        for n, _ in prog:
            sub = unify([(rename(p, lambda s: s + '_a'),
                          rename(n, lambda s: s + '_b'))])
            assert sub is not None
            if any(nvars(resolve(('v', v), sub)) != 1 for v in sub):
                ok = False
    if ok:
        out.add(7)
    if all(set(variables(n, [])) == set(variables(p, [])) for n, p in prog):
        out.add(9)
    if row10(prog):
        out.add(10)
    if all(linear(n) for n, _ in prog) or all(linear(p) for _, p in prog):
        out.add(11)
    vs = [(set(variables(n, [])), set(variables(p, []))) for n, p in prog]
    if all(b <= a for a, b in vs) or all(a <= b for a, b in vs):
        out.add(12)
    if all(shallow(a) for a in args):
        out.add(13)
    if all(graded(fl) for fl in prog):
        out.add(14)
    if all(shift_graded(fl) for fl in prog):
        out.add(15)
    ws = [weights(fl) for fl in prog]
    if all(w is not None for w in ws) and len({w for w in ws if w != 'any'}) <= 1:
        out.add('15w')
    return out


def row10(prog):
    """Row 10: no two different cycles of the step graph share a step. A
    step (i, 0) enters clause i at its negative position and leaves it at
    the positive one, and (i, 1) the other way; there is an edge from one
    step to the next when the position left by the first is a partner of
    the position entered by the second, here when one is negative and the
    other positive. Cycles are found as closed walks that visit no step
    twice, each from its least step."""
    steps = [(i, e) for i in range(len(prog)) for e in (0, 1)]

    def edge(s1, s2):
        return s1[1] == s2[1]

    cycles = []

    def walk_from(start, path):
        for s in steps:
            if s < start or not edge(path[-1], s):
                continue
            if s == start:
                cycles.append(frozenset(path))
            elif s not in path:
                walk_from(start, path + [s])

    for s in steps:
        walk_from(s, [s])
    for a, b in itertools.combinations(range(len(cycles)), 2):
        if cycles[a] & cycles[b]:
            return False
    return True


def tup(items):
    return items[0] if len(items) == 1 else ('p', items[0], tup(items[1:]))


def shared_value_flows(f, order):
    """K_0 and K_1 of Lemma "Shared values", for k = 2, with the common
    variables of f in the given order."""
    t, tp = f
    to = rename(t, lambda s: s + '_o')
    out = []
    for tpe in (tp, ('p', tp[2], tp[1])):
        sub = unify([(tpe, to)])
        assert sub is not None, 'a shared-value flow is undefined'
        xs = tup([('v', x) for x in order])
        xo = tup([('v', x + '_o') for x in order])
        out.append(canon((resolve(xs, sub), resolve(xo, sub))))
    return out


SWAP = (parse('(Y1,Y2)'), parse('(Y2,Y1)'))


def saturate(f):
    gens = [canon(f), canon(SWAP)]
    for g in gens:
        if closing_value(g) is None:
            raise AssertionError('a flow that does not close: (H) fails')
    seen = set(gens)
    queue = list(gens)
    i = 0
    while i < len(queue):
        e = queue[i]
        i += 1
        for g in gens:
            p = product(e, g)
            if p is None:
                raise AssertionError('an undefined product: (H) fails')
            if p not in seen:
                if closing_value(p) is None:
                    raise AssertionError('a flow that does not close: (H) fails')
                seen.add(p)
                queue.append(p)
                if len(queue) > LIMIT:
                    raise AssertionError('no saturation within the limit')
    return len(queue)



def disjoint(flow):
    return not set(variables(flow[0], [])) & set(variables(flow[1], []))


def certificate_levels(f):
    """Proposition "Disjoint flows"(3), with B = {S}, asks that every product
    f G_1 f ... G_{N-1} f, with each G_i a power of S or left out, be
    undefined or disjoint; as S S changes no flow between pairs, G_i is S or
    left out. Let L_j be the set of the flows, up to renaming, of these
    products with j letters f that are defined and not disjoint; then
    L_{j+1} is the set of the defined products p f and p S f, for p in L_j,
    that are not disjoint. Returns (i, j) with i < j and L_i = L_j, both
    nonempty, so that L_n is nonempty for every n and (3) holds at no N; or
    raises if some L_j is empty."""
    f, s = canon(f), canon(SWAP)
    level = frozenset() if disjoint(f) else frozenset([f])
    seen = {}
    j = 1
    while level:
        if level in seen:
            return seen[level], j
        seen[level] = j
        nxt = set()
        for p in level:
            ps = product(p, s)
            for q in (product(p, f), None if ps is None else product(ps, f)):
                if q is not None and not disjoint(q):
                    nxt.add(q)
        level = frozenset(nxt)
        j += 1
        if j > LIMIT:
            raise AssertionError('no repetition within the limit')
    raise AssertionError('L_%d is empty: (3) holds at N = %d' % (j, j))


def main():
    h, r, size = EXAMPLE
    f = (parse(h), parse(r))
    if f[0][0] != 'p' or f[1][0] != 'p' or symbols(f[0]) + symbols(f[1]):
        raise AssertionError('not a flow between pairs without symbols')
    if linear(f[0]) or linear(f[1]):
        raise AssertionError('an argument is linear')
    vl, vr = set(variables(f[0], [])), set(variables(f[1], []))
    if vl <= vr or vr <= vl:
        raise AssertionError('one set of variables contains the other')
    if not any(len({len(a) for a in addrs}) > 1 for addrs in places(f[1]).values()):
        raise AssertionError('no variable at two depths in the positive argument')
    n = saturate(f)
    if n != size:
        raise AssertionError('%d flows of words, expected %d' % (n, size))
    print('f = [b-(%s), b+(%s)]: f + S satisfies (H), with %d flows of words'
          % (h, r, n))
    found = rows([f, SWAP])
    if found:
        raise AssertionError('f + S lies in the rows %r' % sorted(found, key=str))
    common = [v for v in variables(f[0], []) if v in variables(f[1], [])]
    orders = 0
    for order in itertools.permutations(common):
        found = rows(shared_value_flows(f, list(order)))
        if found:
            raise AssertionError('order %r: rows %r' % (order, sorted(found, key=str)))
        orders += 1
    i, j = certificate_levels(f)
    print('certificate: the sets L_n of the defined products f S^e1 f ... f with n '
          'letters f that are not disjoint repeat, L_%d = L_%d, so none is empty '
          'and (3) holds at no N' % (i, j))
    print('rows: f + S, and for each of the %d orders of the %d common variables '
          'the programme of the two shared-value flows, lie in none of the rows '
          '1 to 7 and 9 to 15, nor in row 15 with weights' % (orders, len(common)))
    other = (parse('(((V0,V0),V1),(V2,V3))'), parse('(((V1,V1),V4),(V2,V3))'))
    if saturate(other) != 17:
        raise AssertionError('control flow: wrong number of flows')
    found = rows(shared_value_flows(other, ['V2', 'V1', 'V3']))
    if not {14, 15} <= found or 13 in found:
        raise AssertionError('control flow: rows %r' % sorted(found, key=str))
    print('control: for [b-((((V0,V0),V1),(V2,V3))), b+((((V1,V1),V4),(V2,V3)))], '
          'with the common variables in the order V2, V1, V3, the two '
          'shared-value flows lie in rows %s' % ', '.join(
              str(x) for x in sorted(found, key=str)))
    bad = (parse('(V0,(V1,V1))'), parse('(V1,(V0,(V2,V2)))'))
    try:
        saturate(bad)
    except AssertionError as err:
        print('control: [b-((V0,(V1,V1))), b+((V1,(V0,(V2,V2))))] with the swap '
              'is rejected (%s)' % err)
    else:
        raise AssertionError('the control that violates (H) was accepted')
    print('all checks agree')


main()
