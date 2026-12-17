"""Bounded check of Proposition "A tape test" (Paper IV, Section 4.8).

The pair, all weights 1, a pair (t, t') standing for the flow
[a-(t), b+(t')]:

    u = ((y, c), (y, c)) + ((y, d), (y, d)),
    v = (y, y) + ((y, y'), y'),

and the test with the two clauses, k(t) := (k, t),

    right move: [a+((((k(y), y0), y1), y)), b-(((y0, (k(y), y1)), y'))],
    left move:  [a+(((y0, (k(y), y1)), y)), b-((((k(y), y0), y1), y'))].

Against a point, an accepted interaction is a cycle X_1 F_1 ... X_n F_n in
which the flow instance F_j meets the output of X_j (the argument of its
literal a+) and the input of X_{j+1} (that of its literal b-), indices
modulo n. A word is a sequence of n letters (clause of X_j, flow of F_j);
it is solvable when the equations of its cycle, with every instance
renamed apart, have a unifier, which the script decides by unifying all of
them at once, with the occurs check.

The script checks:
 1. for every word of length n <= 8 over the four letters of u, and over
    those of v, that it is solvable exactly when the proof says:
      v: every flow is (y, y) and the walk of its clauses is closed;
      u: the walk is closed, and the slots after the instances that cross
         one edge carry the same letter;
    and the counts W_n(v) = C(n, n/2) (0 for odd n) and
    W_n(u) = sum over the closed walks of 2^(number of edges crossed);
 2. for the probe [a+(y), b-(y)] and n <= 6, that the solvable words of
    flows are the 2 constant words for u and the 1 word (y, y) ... (y, y)
    for v;
 3. the steps of the lower bound: the closed walks of length n <= 12 that
    reach the level h >= 1 number C(n, n/2 + h), and
    W_6t(u) >= 2^t C(6t, 2t) >= (729/8)^t / (6t + 1) for t = 1, 2, 3;
 4. condition (4) of Theorem "The flow order" for the pair, on explicit
    rectangles and on a seeded random sample: the weight of u on a
    rectangle is at most that of v; a rectangle that meets a flow of u
    meets (y, y); one that meets both flows of u meets ((y, y'), y').

It reads and writes no files, uses exact integer and rational arithmetic,
and stops with an AssertionError at the first disagreement.
"""

import random
from fractions import Fraction
from itertools import product
from math import comb


# Terms: ('v', name) a variable, ('s', name) a symbol, ('p', t, t') a pair.
def var(name):
    return ('v', name)


def sym(name):
    return ('s', name)


def pair(t1, t2):
    return ('p', t1, t2)


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def rename(t, tag):
    if t[0] == 'v':
        return ('v', (t[1], tag))
    if t[0] == 'p':
        return ('p', rename(t[1], tag), rename(t[2], tag))
    return t


def find(t, s):
    while t[0] == 'v' and t[1] in s:
        t = s[t[1]]
    return t


def occurs(name, t, s):
    stack = [t]
    while stack:
        t = find(stack.pop(), s)
        if t[0] == 'v':
            if t[1] == name:
                return True
        elif t[0] == 'p':
            stack.append(t[1])
            stack.append(t[2])
    return False


def unifiable(equations):
    """Robinson unification with the occurs check, on a list of pairs."""
    s = {}
    stack = list(equations)
    while stack:
        a, b = stack.pop()
        a, b = find(a, s), find(b, s)
        if a == b:
            continue
        if a[0] == 'v':
            if occurs(a[1], b, s):
                return False
            s[a[1]] = b
        elif b[0] == 'v':
            if occurs(b[1], a, s):
                return False
            s[b[1]] = a
        elif a[0] == 'p' and b[0] == 'p':
            stack.append((a[1], b[1]))
            stack.append((a[2], b[2]))
        else:
            return False
    return True


Y, Y1, Y0, YP = var('y'), var('y1'), var('y0'), var("y'")
C, D, K = sym('c'), sym('d'), sym('k')


def cell(t):
    return pair(K, t)


# The tape with the cell k(y) on top of the right stack, and on top of the
# left stack.
TAPE_R = pair(Y0, pair(cell(Y), Y1))
TAPE_L = pair(pair(cell(Y), Y0), Y1)
# Each clause as (output, input): the argument of a+, the argument of b-.
TAPE_TEST = {
    'right': (pair(TAPE_L, Y), pair(TAPE_R, YP)),
    'left': (pair(TAPE_R, Y), pair(TAPE_L, YP)),
}
STEP = {'right': 1, 'left': -1}
# The probe [a+(y), b-(y)].
PROBE = {'probe': (Y, Y)}
# Each flow as (left argument, right argument).
POINT_U = {
    'c': (pair(Y, C), pair(Y, C)),
    'd': (pair(Y, D), pair(Y, D)),
}
POINT_V = {
    'id': (Y, Y),
    'tail': (pair(Y, YP), YP),
}


def cycle_solvable(word, clauses, flows):
    n = len(word)
    equations = []
    for j, (clause, flow) in enumerate(word):
        following = (j + 1) % n
        output_j = rename(clauses[clause][0], ('X', j))
        input_next = rename(clauses[word[following][0]][1], ('X', following))
        left, right = flows[flow]
        equations.append((rename(left, ('F', j)), output_j))
        equations.append((rename(right, ('F', j)), input_next))
    return unifiable(equations)


def positions(steps):
    p = [0]
    for s in steps:
        p.append(p[-1] + s)
    return p


def edges_crossed(steps):
    """The edge {h - 1, h} crossed by each step, named by h."""
    p = positions(steps)
    return [max(p[j], p[j + 1]) for j in range(len(steps))]


def predicted_u(word):
    steps = [STEP[clause] for clause, _ in word]
    if sum(steps):
        return False
    letter = {}
    for edge, (_, flow) in zip(edges_crossed(steps), word):
        if letter.setdefault(edge, flow) != flow:
            return False
    return True


def predicted_v(word):
    steps = [STEP[clause] for clause, _ in word]
    return sum(steps) == 0 and all(flow == 'id' for _, flow in word)


def closed_walk_weight(n):
    total = 0
    for steps in product((1, -1), repeat=n):
        if sum(steps) == 0:
            p = positions(steps)
            total += 2 ** (max(p) - min(p))
    return total


def check_words(max_length):
    print('Words of the tape test, every word of each length:')
    for n in range(1, max_length + 1):
        counts = {}
        for name, flows, predicted in (('u', POINT_U, predicted_u),
                                       ('v', POINT_V, predicted_v)):
            letters = [(c, f) for c in TAPE_TEST for f in flows]
            solvable = 0
            for word in product(letters, repeat=n):
                answer = cycle_solvable(word, TAPE_TEST, flows)
                check(answer == predicted(word), name, word, answer)
                solvable += answer
            counts[name] = solvable
        check(counts['v'] == (comb(n, n // 2) if n % 2 == 0 else 0), n, counts)
        check(counts['u'] == closed_walk_weight(n), n, counts)
        print(f'  n = {n}: {4 ** n} words each; W_n(u) = {counts["u"]}, '
              f'W_n(v) = {counts["v"]}')


def check_probe(max_length):
    print('Words of the probe [a+(y), b-(y)]:')
    for n in range(1, max_length + 1):
        counts = {}
        for name, flows in (('u', POINT_U), ('v', POINT_V)):
            solvable = []
            for flow_word in product(sorted(flows), repeat=n):
                word = [('probe', f) for f in flow_word]
                if cycle_solvable(word, PROBE, flows):
                    solvable.append(flow_word)
            counts[name] = len(solvable)
            if name == 'u':
                check(solvable == [('c',) * n, ('d',) * n], n, solvable)
            else:
                check(solvable == [('id',) * n], n, solvable)
        print(f'  n = {n}: u {counts["u"]}, v {counts["v"]}')


def check_lower_bound():
    print('Reflection and the lower bound:')
    for n in range(2, 13, 2):
        for h in range(1, n // 2 + 1):
            reaching = sum(1 for steps in product((1, -1), repeat=n)
                           if sum(steps) == 0 and max(positions(steps)) >= h)
            check(reaching == comb(n, n // 2 + h), n, h, reaching)
    print('  closed walks of length n <= 12 reaching h: C(n, n/2 + h), all agree')
    for t in (1, 2, 3):
        n = 6 * t
        weight = closed_walk_weight(n)
        middle = 2 ** t * comb(n, 2 * t)
        lower = Fraction(729, 8) ** t / (n + 1)
        check(weight >= middle >= lower, t, weight, middle, lower)
        print(f'  t = {t}: W_{n}(u) = {weight} >= 2^t C(6t, 2t) = {middle} '
              f'>= (729/8)^t/(6t + 1) = {lower}')


def meets(flow, t, t2):
    left, right = flow
    return unifiable([(rename(left, 'F'), t), (rename(right, 'F'), t2)])


def check_rectangle(t, t2, tally):
    met_u = [meets(f, t, t2) for f in POINT_U.values()]
    met_id = meets(POINT_V['id'], t, t2)
    met_tail = meets(POINT_V['tail'], t, t2)
    check(sum(met_u) <= met_id + met_tail, t, t2)
    if any(met_u):
        check(met_id, t, t2)
    if all(met_u):
        check(met_tail, t, t2)
    key = (sum(met_u), met_id + met_tail)
    tally[key] = tally.get(key, 0) + 1


def random_term(rng, depth, names):
    if depth == 0 or rng.random() < 0.3:
        if rng.random() < 0.55:
            return var(rng.choice(names))
        return sym(rng.choice('cdkf'))
    return pair(random_term(rng, depth - 1, names),
                random_term(rng, depth - 1, names))


def check_rectangles(seed, samples):
    print("Condition (4) on rectangles (t, t'):")
    a1, a2, b1, b2 = var('a1'), var('a2'), var('b1'), var('b2')
    explicit = [
        (a1, b1), (a1, C), (pair(a1, a2), b1), (pair(a1, a1), b1),
        (pair(pair(a1, C), a1), b1), (pair(pair(a1, a2), a2), pair(b1, b2)),
        (pair(pair(K, a1), a1), b1), (pair(C, a1), pair(b1, C)),
        (pair(a1, C), pair(a2, C)), (pair(a1, C), pair(b1, C)),
    ]
    tally = {}
    for t, t2 in explicit:
        check_rectangle(t, t2, tally)
    print(f'  {len(explicit)} explicit rectangles: all agree')
    rng = random.Random(seed)
    tally = {}
    for _ in range(samples):
        t = random_term(rng, 4, ['a1', 'a2', 'a3'])
        t2 = random_term(rng, 4, ['b1', 'b2', 'b3'])
        check_rectangle(t, t2, tally)
    print(f'  {samples} random rectangles, seed {seed}, depth at most 4; '
          f'(weight of u, weight of v): count')
    for key in sorted(tally):
        print(f'    {key}: {tally[key]}')
    print('  no rectangle with a larger weight in u')


if __name__ == '__main__':
    check_words(8)
    check_probe(6)
    check_lower_bound()
    check_rectangles(seed=2026, samples=40000)
    print('All comparisons agree.')
