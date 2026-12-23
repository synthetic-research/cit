"""Ring witnesses for the heights of two clauses (Section 7).

Three programmes of two clauses on one symbol b, of heights 2, 3 and 4.
For each, the script checks condition (H) and computes the least height
of the matching of one closed route, the cycle of the instances of a
given word.

(H). On a programme of this shape the connected matchings are paths and
cycles, read as routes and closed routes. The script saturates the
triples (flow of a route, first index, last index), up to renaming,
under one more step; every product met must be defined, and the flow of
every closed route must close. This is compared with a direct
unification of every path and every cycle of at most LMAX instances.

Least height. The matching of the cycle of the word is unified directly,
and the largest height of an argument under the principal unifier is
compared with the largest height of the closing value of the flows of
the rotations of the word.

Standard library only; a mismatch raises an exception.
"""

import itertools

LMAX = 9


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


def height(t):
    return 1 + max(height(t[1]), height(t[2])) if t[0] == 'p' else 0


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


def saturate(clauses, partner):
    n = len(clauses)
    seen, todo = set(), []

    def add(state):
        flow, first, last = state
        if state in seen:
            return
        if partner[last][first] and closing_value(flow) is None:
            raise AssertionError('a closed route does not close: (H) fails')
        seen.add(state)
        todo.append(state)
        if len(seen) > 200000:
            raise AssertionError('no saturation')

    for j in range(n):
        add((canon(clauses[j]), j, j))
    while todo:
        flow, first, last = todo.pop()
        for j in range(n):
            if not partner[last][j]:
                continue
            new = product(flow, clauses[j])
            if new is None:
                raise AssertionError('a route has no flow: (H) fails')
            add((new, first, j))
    return seen


def matching(clauses, word, cyclic):
    inst = [copy(clauses[j], str(i)) for i, j in enumerate(word)]
    eqs = [(inst[i][1], inst[i + 1][0]) for i in range(len(word) - 1)]
    if cyclic:
        eqs.append((inst[-1][1], inst[0][0]))
    sub = unify(eqs)
    if sub is None:
        return None
    return max(height(resolve(t, sub)) for f in inst for t in f)


def ring_height_by_flows(clauses, word):
    best = 0
    for r in range(len(word)):
        rot = word[r:] + word[:r]
        flow = canon(clauses[rot[0]])
        for j in rot[1:]:
            flow = product(flow, clauses[j])
        best = max(best, height(closing_value(flow)))
    return best


def check(name, h, v, texts, word, expected):
    clauses = [(parse(a), parse(b)) for a, b in texts]
    for a, b in clauses:
        if max(height(a), height(b)) > h:
            raise AssertionError('height')
        if len(variables(b, variables(a, []))) > v:
            raise AssertionError('variables')
    n = len(clauses)
    partner = [[unify([(copy(clauses[i], 'l')[1], copy(clauses[j], 'r')[0])])
                is not None for j in range(n)] for i in range(n)]
    states = saturate(clauses, partner)
    words = 0
    for length in range(1, LMAX + 1):
        for w in itertools.product(range(n), repeat=length):
            if not all(partner[w[i]][w[i + 1]] for i in range(length - 1)):
                continue
            words += 1
            if matching(clauses, list(w), False) is None:
                raise AssertionError('path not solvable')
            if partner[w[-1]][w[0]] and matching(clauses, list(w), True) is None:
                raise AssertionError('cycle not solvable')
    direct = matching(clauses, word, True)
    by_flows = ring_height_by_flows(clauses, word)
    if direct != by_flows or direct != expected:
        raise AssertionError((name, direct, by_flows, expected))
    rel = ''.join('1' if partner[i][j] else '0' for i in range(n) for j in range(n))
    print('%s: h = %d, v = %d, partners %s, %d route states saturated, '
          '%d paths up to %d instances solvable, cycle of %s: least height %d'
          % (name, h, v, rel, len(states), words, LMAX,
             ''.join(str(j + 1) for j in word), direct))


SWAP = ('(Y1,Y2)', '(Y2,Y1)')

check('height 2', 2, 4,
      [('(X,(Y,Z))', '(Y,(X,X))'), ('((X,Y),Y)', '((X,X),(Z,W))')],
      [0, 1, 1], 6)
check('height 3', 3, 5,
      [('(((X,Y),Y),(Z,(W,W)))', '(((V,W),Z),V)'), SWAP],
      [0, 0, 1, 0, 1, 0, 1], 10)
check('height 4', 4, 7,
      [('((A,(B,(C,C))),((D,(A,D)),D))', '(((E,(B,F)),(B,(G,C))),G)'), SWAP],
      [0, 0, 1], 14)
try:
    check('control', 1, 2, [('(Y,Z)', 'Y'), SWAP], [0], 0)
except AssertionError as error:
    print('control: [b-((Y,Z)), b+(Y)] with the swap is rejected (%s)' % error)
else:
    raise AssertionError('the control was accepted')
print('all comparisons agree')
