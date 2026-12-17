"""One flow and the swap: an open case (Section 9.3).

For f = [b-(((((y, y'), y), z), (u, x))), b+(((u, v), (x, x)))], written
below with the variables Y = y, Y1 = y', Z = z, U = u, X = x and V = v, and
the swap S = [b-((Y1, Y2)), b+((Y2, Y1))], the script checks:

- the shape: no symbols, both arguments pairs and nonlinear, neither set of
  variables containing the other, and a variable at two depths inside one
  argument (here y, in the negative argument);
- (H): the flows of the words of f + S, closed under right products with
  f and with S, are all defined and all close, and there are 34 of them,
  up to renaming. In f + S every negative position is a partner of every
  positive one, so Proposition "Route flows"(3) gives (H);
- the shared-value flows of Lemma "Shared values": in the order (u, x) of
  the common variables, K_0 = [b-((((a, b), a), c)), b+((c, c))] and
  K_1 = [b-((a, ((b, c), b))), b+((a, d))], up to renaming;
- the rows: neither f + S nor, for either order of the common variables,
  K_0 + K_1 lies in one of the rows 1 to 7 and 9 to 15 of Table 5, nor in
  row 15 with weighted depths. The rows are tested on their definitions,
  for programmes without symbols in which every negative position is a
  partner of every positive one, row 10 on the step graph; row 8 is not a
  condition on the arguments;
- Proposition "Disjoint flows"(3) holds at no N, for f + S and for K_0 +
  K_1 in either order, with either of the two flows as g and the other as
  B. For each choice the products over B are computed, finitely many, and
  then the sets L_j of the flows, up to renaming, of the products g G_1 g
  ... G_{j-1} g, with each G_i a product over B or left out, that are
  defined and not disjoint; L_{j+1} is the set of the defined products
  p g and p G g, for p in L_j and G a product over B, that are not
  disjoint, as a disjoint product stays disjoint. The sets repeat, so none
  is empty.

Controls:
- for [b-((((y, y), y'), (y'', x))), b+((((y', y'), z), (y'', x)))], with
  17 flows of words, the two shared-value flows in the order y'', y', x
  lie in rows 14 and 15;
- for [b-((((y, y), y'), (y'', x))), b+(((y'', x), (z, (y, z))))], with 17
  flows of words, the shared-value flows in the order y, y'', x satisfy
  (3) with g = K_0 and B = {K_1} at N = 3;
- [b-((y, (y', y'))), b+((y', (y, (y'', y''))))] with the swap: the flow
  of a word does not close, so (H) fails.

Standard library only; exact arithmetic; a mismatch raises an exception.
"""

import itertools
from fractions import Fraction

LIMIT = 5000
EXAMPLE = ('((((Y,Y1),Y),Z),(U,X))', '((U,V),(X,X))', 34)
K_STATED = (('(((A,B),A),C)', '(C,C)'), ('(A,((B,C),B))', '(A,D)'))
CONTROL_ROWS = ('(((Y,Y),Y1),(Y2,X))', '(((Y1,Y1),Z),(Y2,X))', ['Y2', 'Y1', 'X'])
CONTROL_CERT = ('(((Y,Y),Y1),(Y2,X))', '((Y2,X),(Z,(Y,Z)))', ['Y', 'Y2', 'X'])
CONTROL_BAD = ('(Y,(Y1,Y1))', '(Y1,(Y,(Y2,Y2)))')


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


def products_over(flows):
    """The defined products of one or more of the given flows, up to
    renaming; they must be finitely many."""
    flows = [canon(e) for e in flows]
    seen = set(flows)
    queue = list(flows)
    i = 0
    while i < len(queue):
        p = queue[i]
        i += 1
        for e in flows:
            q = product(p, e)
            if q is not None and q not in seen:
                seen.add(q)
                queue.append(q)
                if len(queue) > LIMIT:
                    raise AssertionError('products over B: no saturation')
    return queue


def certificate(g, others):
    """Proposition "Disjoint flows"(3) with this g and B = others: returns
    ('holds', N) for the least N at which every product g G_1 g ... g with
    N letters g is undefined or disjoint, or ('no N', i, j) when L_i = L_j
    for some i < j, so that every L_n is nonempty."""
    g = canon(g)
    between = products_over(others)
    level = frozenset() if disjoint(g) else frozenset([g])
    seen = {}
    j = 1
    while True:
        if not level:
            return ('holds', j)
        if level in seen:
            return ('no N', seen[level], j)
        seen[level] = j
        nxt = set()
        for p in level:
            candidates = [product(p, g)]
            for h in between:
                ph = product(p, h)
                if ph is not None:
                    candidates.append(product(ph, g))
            for q in candidates:
                if q is not None and not disjoint(q):
                    nxt.add(q)
        level = frozenset(nxt)
        j += 1
        if j > LIMIT:
            raise AssertionError('no repetition within the limit')


def two_depths(t):
    return sorted(v for v, addrs in places(t).items()
                  if len({len(a) for a in addrs}) > 1)


def show(t):
    return '(%s,%s)' % (show(t[1]), show(t[2])) if t[0] == 'p' else t[1]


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
    neg, pos = two_depths(f[0]), two_depths(f[1])
    if neg != ['Y'] or pos != []:
        raise AssertionError('variables at two depths: %r, %r' % (neg, pos))
    print('f = [b-(%s), b+(%s)]: no symbols, both arguments nonlinear pairs, '
          'incomparable sets of variables; at two depths inside the negative '
          'argument: %s' % (h, r, ', '.join(neg)))
    n = saturate(f)
    if n != size:
        raise AssertionError('%d flows of words, expected %d' % (n, size))
    print('(H): the flows of the words of f + S are all defined and close; '
          '%d of them' % n)

    common = [v for v in variables(f[0], []) if v in variables(f[1], [])]
    if common != ['U', 'X']:
        raise AssertionError('common variables %r' % common)
    stated = [canon((parse(a), parse(b))) for a, b in K_STATED]
    if shared_value_flows(f, ['U', 'X']) != stated:
        raise AssertionError('the shared-value flows differ from the stated ones')
    print('shared-value flows, order (U, X): K_0 = [b-(%s), b+(%s)], '
          'K_1 = [b-(%s), b+(%s)]' % tuple(show(t) for k in stated for t in k))

    found = rows([f, SWAP])
    if found:
        raise AssertionError('f + S lies in the rows %r' % sorted(found, key=str))
    kprogs = []
    for order in itertools.permutations(common):
        ks = shared_value_flows(f, list(order))
        found = rows(ks)
        if found:
            raise AssertionError('order %r: rows %r' % (order, sorted(found, key=str)))
        kprogs.append((order, ks))
    print('rows: f + S, and K_0 + K_1 in each of the %d orders of the common '
          'variables, lie in none of the rows 1 to 7 and 9 to 15, nor in row '
          '15 with weights' % len(kprogs))

    tests = [('f + S, g = f, B = {S}', f, [SWAP]),
             ('f + S, g = S, B = {f}', SWAP, [f])]
    for order, (k0, k1) in kprogs:
        name = 'K_0 + K_1 in the order (%s), ' % ', '.join(order)
        tests.append((name + 'g = K_0, B = {K_1}', k0, [k1]))
        tests.append((name + 'g = K_1, B = {K_0}', k1, [k0]))
    for name, g, others in tests:
        res = certificate(g, others)
        if res[0] != 'no N':
            raise AssertionError('%s: (3) holds at N = %d' % (name, res[1]))
        m = len(products_over(others))
        print('(3), %s: %d product%s over B; L_%d = L_%d, so (3) holds at no N'
              % (name, m, '' if m == 1 else 's', res[1], res[2]))

    c = (parse(CONTROL_ROWS[0]), parse(CONTROL_ROWS[1]))
    if saturate(c) != 17:
        raise AssertionError('control: wrong number of flows')
    found = rows(shared_value_flows(c, CONTROL_ROWS[2]))
    if not {14, 15} <= found or 13 in found:
        raise AssertionError('control: rows %r' % sorted(found, key=str))
    print('control: [b-(%s), b+(%s)], 17 flows of words; in the order (%s) its '
          'shared-value flows lie in rows %s' % (
              CONTROL_ROWS[0], CONTROL_ROWS[1], ', '.join(CONTROL_ROWS[2]),
              ', '.join(str(x) for x in sorted(found, key=str))))
    c = (parse(CONTROL_CERT[0]), parse(CONTROL_CERT[1]))
    if saturate(c) != 17:
        raise AssertionError('control: wrong number of flows')
    k0, k1 = shared_value_flows(c, CONTROL_CERT[2])
    res = certificate(k0, [k1])
    if res != ('holds', 3):
        raise AssertionError('control: certificate %r' % (res,))
    print('control: [b-(%s), b+(%s)], 17 flows of words; in the order (%s), '
          '(3) with g = K_0 and B = {K_1} holds at N = %d' % (
              CONTROL_CERT[0], CONTROL_CERT[1], ', '.join(CONTROL_CERT[2]), res[1]))
    bad = (parse(CONTROL_BAD[0]), parse(CONTROL_BAD[1]))
    try:
        saturate(bad)
    except AssertionError as err:
        print('control: [b-(%s), b+(%s)] with the swap is rejected (%s)'
              % (CONTROL_BAD[0], CONTROL_BAD[1], err))
    else:
        raise AssertionError('the control that violates (H) was accepted')
    print('all checks agree')


main()
