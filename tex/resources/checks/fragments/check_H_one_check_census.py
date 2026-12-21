"""Doubling machines with one flow that has one check (Section 7).

A check-and-double flow f of depth r with one check that drops no slot is
given, up to the names of its variables and the order of its checked pair,
by
- its checked slot c, a pair slot (y, y'), and the slot e of y, a whole
  slot, with c != e;
- the slot o of the double (y', y') and the slot new of its new variable,
  with o != new;
- a bijection pi from the other slots of the left argument onto the other
  slots of the right argument: the slot s holds a variable that pi moves to
  the slot pi(s).
So there are (n(n-1))^2 (n-2)! of them at depth r, with n = 2^r slots.
Its map is T_f(k)_o = g(k_c, k_e), T_f(k)_pi(s) = k_s and T_f(k)_new = 0,
with g(a, b) = max(a, b + 1) for a >= 1 and g(0, b) = 1.

The machine f + S has no halving slot. By Theorem "Doubling machines", it
satisfies (H) exactly when no cycle of its token graph G(P) has an edge of
weight 1, and then L is 1 plus the largest weight of a walk of G(P). Here
Phi_f(Omega) = {o} + pi(Omega - {c, e}); from (Omega, s), f gives an edge of
weight 0 to (Phi_f(Omega), pi(s)) for a move slot s, and, when c is in
Omega, edges to (Phi_f(Omega), o) of weight 0 from c and of weight 1 from
e (the piece {c, e} holds y'); e has no edge when c is not in Omega; and S
gives an edge of weight 0 to (Omega + m, s + m), with m = n/2.

The script
- checks this model against the level map of Lemma "Levels" and the token
  graph computed from the terms themselves (pieces by union-find), with
  both orders of the checked pair, on all flows of depth 2 and on a sample
  at depth 3;
- checks the verdict and L of the token graph against a search of the
  vectors T_w(0) on all flows of depth 2: under (H) the search closes with
  the same L, and otherwise it finds a level above n 2^(n-2), the bound of
  the remark after Theorem "Doubling machines";
- depth 2: all 288 flows;
- depth 3: a permutation of the slots that commutes with the swap renames a
  machine into one with the same levels (checked on a sample); the script
  groups the 3,136 choices of (c, e, o, new) into orbits under the 384 such
  permutations, evaluates every pi for one choice of each orbit, and
  weights by the sizes of the orbits, for all 2,257,920 flows; it then
  collects the flows of the largest level, orbit by orbit, and compares
  them with the orbits of the twisted registers;
- the twisted register R(r, t), for 1 <= t <= n - 1, checks y at the slot
  t + 1 against the slot 1, doubles y' into the slot t + 2, moves every
  other slot s to s + 1, modulo n, and has its new variable at the slot 2;
  R(r, n - 1) is the conveyor K_r. The script computes (H) and L for every
  t at depths 2, 3 and 4.

Standard library only; a mismatch raises an exception.
"""

import random
from itertools import permutations
from math import gcd


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def g(a, b):
    return max(a, b + 1) if a >= 1 else 1


# ---------------------------------------------------------------------------
# The model

def level_map(n, flow, k):
    c, e, o, new, pi = flow
    out = [0] * n
    for s in range(n):
        if s != c and s != e:
            out[pi[s]] = k[s]
    out[o] = g(k[c], k[e])
    out[new] = 0
    return tuple(out)


def swap(n, k):
    m = n // 2
    return tuple(k[(s + m) % n] for s in range(n))


def evaluate(n, flow):
    """(satisfies (H), L) for f + S, from the token graph G(P)."""
    c, e, o, new, pi = flow
    m = n // 2
    full = (1 << n) - 1
    ce = (1 << c) | (1 << e)
    obit = 1 << o
    image = [0] * n
    for s in range(n):
        if s != c and s != e:
            image[s] = 1 << pi[s]
    index = {0: 0}
    sets = [0]
    succ_f, succ_s = [], []
    i = 0
    while i < len(sets):
        mask = sets[i]
        a = obit
        x = mask & ~ce
        while x:
            low = x & -x
            a |= image[low.bit_length() - 1]
            x ^= low
        b = ((mask << m) | (mask >> m)) & full
        for y in (a, b):
            if y not in index:
                index[y] = len(sets)
                sets.append(y)
        succ_f.append(index[a])
        succ_s.append(index[b])
        i += 1
    count = len(sets) * n
    adj = [()] * count
    for i, mask in enumerate(sets):
        jf = succ_f[i] * n
        js = succ_s[i] * n
        c_in = (mask >> c) & 1
        x = mask
        while x:
            low = x & -x
            s = low.bit_length() - 1
            x ^= low
            if s == c:
                adj[i * n + s] = ((jf + o, 0), (js + (s + m) % n, 0))
            elif s == e:
                if c_in:
                    adj[i * n + s] = ((jf + o, 1), (js + (s + m) % n, 0))
                else:
                    adj[i * n + s] = ((js + (s + m) % n, 0),)
            else:
                adj[i * n + s] = ((jf + pi[s], 0), (js + (s + m) % n, 0))
    comp, order = tarjan(adj)
    for v in range(count):
        for u, w in adj[v]:
            if w == 1 and comp[u] == comp[v]:
                return False, None
    best = [0] * len(order)
    for ci, members in enumerate(order):
        top = 0
        for v in members:
            for u, w in adj[v]:
                cu = comp[u]
                if cu != ci and w + best[cu] > top:
                    top = w + best[cu]
        best[ci] = top
    return True, 1 + max(best)


def tarjan(adj):
    """Strongly connected components, iteratively; they come out in reverse
    topological order."""
    count = len(adj)
    num = [-1] * count
    low = [0] * count
    comp = [-1] * count
    on = [False] * count
    stack, order = [], []
    counter = 0
    for root in range(count):
        if num[root] != -1:
            continue
        num[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on[root] = True
        work = [(root, 0)]
        while work:
            v, i = work[-1]
            edges = adj[v]
            if i < len(edges):
                work[-1] = (v, i + 1)
                u = edges[i][0]
                if num[u] == -1:
                    num[u] = low[u] = counter
                    counter += 1
                    stack.append(u)
                    on[u] = True
                    work.append((u, 0))
                elif on[u] and num[u] < low[v]:
                    low[v] = num[u]
            else:
                work.pop()
                if low[v] == num[v]:
                    members = []
                    while True:
                        u = stack.pop()
                        on[u] = False
                        comp[u] = len(order)
                        members.append(u)
                        if u == v:
                            break
                    order.append(members)
                if work:
                    p = work[-1][0]
                    if low[v] < low[p]:
                        low[p] = low[v]
    return comp, order


def all_flows(n):
    for c in range(n):
        for e in range(n):
            if e == c:
                continue
            for o in range(n):
                for new in range(n):
                    if new == o:
                        continue
                    yield from flows_at(n, (c, e, o, new))


def flows_at(n, quad):
    c, e, o, new = quad
    sources = [s for s in range(n) if s != c and s != e]
    targets = [j for j in range(n) if j != o and j != new]
    for image in permutations(targets):
        pi = [-1] * n
        for s, j in zip(sources, image):
            pi[s] = j
        yield (c, e, o, new, tuple(pi))


def twisted(n, t):
    c, e, o, new = (t + 1) % n, 1, (t + 2) % n, 2
    pi = [-1] * n
    for s in range(n):
        if s != c and s != e:
            pi[s] = (s + 1) % n
    return (c, e, o, new, tuple(pi))


def conveyor(n):
    """K_r as Proposition "The conveyor" describes it."""
    pi = [-1] * n
    for s in range(2, n):
        pi[s] = (s + 1) % n
    return (0, 1, 1, 2, tuple(pi))


# ---------------------------------------------------------------------------
# The terms: the level map and the token graph of Lemma "Levels" and
# Theorem "Doubling machines", computed from the slots of the flow

def terms(n, flow, flipped):
    c, e, o, new, pi = flow
    left, right = [None] * n, [None] * n
    left[c] = ('pair', "y'", 'y') if flipped else ('pair', 'y', "y'")
    left[e] = ('var', 'y')
    right[o] = ('dbl', "y'")
    right[new] = ('var', 'w')
    for s in range(n):
        if s != c and s != e:
            left[s] = ('var', 'x%d' % s)
            right[pi[s]] = ('var', 'x%d' % s)
    return left, right


def finder(left, active):
    parent = {}

    def find(v):
        parent.setdefault(v, v)
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for s, slot in enumerate(left):
        if slot[0] == 'pair' and s in active:
            a, b = find(slot[1]), find(slot[2])
            if a != b:
                parent[a] = b
    return find


def term_level_map(n, left, right, k):
    active = {s for s in range(n) if k[s] >= 1}
    find = finder(left, active)
    value = {}
    for s, slot in enumerate(left):
        if slot[0] == 'pair' and s not in active:
            continue
        pr = 1 if slot[0] == 'pair' else 0
        root = find(slot[1])
        value[root] = max(value.get(root, 0), k[s] - pr)
    return tuple((1 if right[j][0] == 'dbl' else 0) + value.get(find(right[j][1]), 0)
                 for j in range(n))


def term_token_edges(n, left, right, omega):
    """The edges of f from the vertices (omega, s), as {s: [(j, weight)]},
    and Phi_f(omega)."""
    where = {slot[1]: j for j, slot in enumerate(right) if slot[0] == 'var'}
    moves = {s: where[slot[1]] for s, slot in enumerate(left)
             if slot[0] == 'var' and slot[1] in where}
    new = frozenset(j for j in range(n) if right[j][0] == 'dbl') | \
        frozenset(j for s, j in moves.items() if s in omega)
    find = finder(left, omega)
    out = {}
    for s in omega:
        if s in moves:
            out[s] = [(moves[s], 0)]
            continue
        pr = 1 if left[s][0] == 'pair' else 0
        root = find(left[s][1])
        out[s] = [(j, 1 - pr) for j in range(n)
                  if right[j][0] == 'dbl' and find(right[j][1]) == root]
    return out, new


def model_token_edges(n, flow, omega):
    c, e, o, new, pi = flow
    out = {}
    for s in omega:
        if s == c:
            out[s] = [(o, 0)]
        elif s == e:
            out[s] = [(o, 1)] if c in omega else []
        else:
            out[s] = [(pi[s], 0)]
    phi = frozenset([o]) | frozenset(pi[s] for s in omega if s != c and s != e)
    return out, phi


def compare_with_terms(n, flow, rng, vectors, sets):
    for flipped in (False, True):
        left, right = terms(n, flow, flipped)
        for _ in range(vectors):
            k = tuple(rng.randrange(4) for _ in range(n))
            require(term_level_map(n, left, right, k) == level_map(n, flow, k),
                    (n, flow, k, 'level map differs from the terms'))
        for _ in range(sets):
            omega = frozenset(s for s in range(n) if rng.random() < 0.5)
            got = term_token_edges(n, left, right, omega)
            want = model_token_edges(n, flow, omega)
            require(got == want, (n, flow, sorted(omega), 'token edges differ from the terms'))


def search(n, flow, cap):
    """The vectors T_w(0): (closed, largest level), or (False, None) once a
    level exceeds cap."""
    zero = tuple([0] * n)
    seen = {zero}
    todo = [zero]
    top = 0
    while todo:
        k = todo.pop()
        for k2 in (level_map(n, flow, k), swap(n, k)):
            if max(k2) > cap:
                return False, None
            if k2 not in seen:
                seen.add(k2)
                top = max(top, max(k2))
                todo.append(k2)
    return True, top


# ---------------------------------------------------------------------------
# The permutations of the slots that commute with the swap

def centraliser(n):
    m = n // 2
    group = []
    for p in permutations(range(m)):
        for bits in range(1 << m):
            tau = [0] * n
            for i in range(m):
                b = (bits >> i) & 1
                tau[i] = p[i] + b * m
                tau[i + m] = p[i] + (1 - b) * m
            group.append(tuple(tau))
    return group


def rename(n, tau, flow):
    c, e, o, new, pi = flow
    pi2 = [-1] * n
    for s in range(n):
        if pi[s] >= 0:
            pi2[tau[s]] = tau[pi[s]]
    return (tau[c], tau[e], tau[o], tau[new], tuple(pi2))


def orbit(n, group, flow):
    return frozenset(rename(n, tau, flow) for tau in group)


# ---------------------------------------------------------------------------

def depth_two(rng):
    n = 4
    flows = list(all_flows(n))
    require(len(flows) == 288, ('depth 2: number of flows', len(flows)))
    tally = {}
    for flow in flows:
        compare_with_terms(n, flow, rng, 40, 16)
        holds, L = evaluate(n, flow)
        closed, top = search(n, flow, n * 2 ** (n - 2))
        require(closed == holds, (flow, holds, closed, 'G(P) and the search disagree on (H)'))
        if holds:
            require(top == L, (flow, L, top, 'G(P) and the search disagree on L'))
        tally[L if holds else 'fails'] = tally.get(L if holds else 'fails', 0) + 1
    good = sum(v for key, v in tally.items() if key != 'fails')
    require(good == 208, ('depth 2: flows with (H)', good))
    top = max(key for key in tally if key != 'fails')
    require(top == 3, ('depth 2: largest level', top))
    print('depth 2: all %d flows; the model agrees with the level map and the token graph '
          'computed from the terms, with both orders of the checked pair, and G(P) agrees with '
          'the search of the vectors T_w(0) on (H) and on L; %d flows satisfy (H), and their '
          'largest level is %d = m + 1; levels: %s'
          % (len(flows), good, top,
             ', '.join('L = %d: %d' % (key, tally[key]) for key in sorted(k for k in tally if k != 'fails'))))


def depth_three(rng):
    n, m = 8, 4
    group = centraliser(n)
    require(len(group) == 384, ('centraliser', len(group)))
    require(all(tuple((tau[s] + m) % n for s in range(n)) ==
                tuple(tau[(s + m) % n] for s in range(n)) for tau in group),
            'a permutation that does not commute with the swap')
    # the model against the terms, and renaming, on a sample
    sample = []
    for _ in range(300):
        c, e = rng.sample(range(n), 2)
        o, new = rng.sample(range(n), 2)
        flows = list(flows_at(n, (c, e, o, new)))
        sample.append(rng.choice(flows))
    for flow in sample[:150]:
        compare_with_terms(n, flow, rng, 20, 20)
    for flow in sample:
        tau = rng.choice(group)
        require(evaluate(n, rename(n, tau, flow)) == evaluate(n, flow),
                (flow, tau, 'renaming changed the verdict or L'))
    # orbits of the quadruples
    quads = [(c, e, o, new) for c in range(n) for e in range(n) if e != c
             for o in range(n) for new in range(n) if new != o]
    require(len(quads) == 3136, ('quadruples', len(quads)))
    reps = {}
    for q in quads:
        key = min(tuple(tau[x] for x in q) for tau in group)
        reps.setdefault(key, []).append(q)
    require(len(reps) == 30, ('orbits of quadruples', len(reps)))
    tally = {}
    best_flows = []
    four_up = []
    total = 0
    for key, members in sorted(reps.items()):
        weight = len(members)
        for flow in flows_at(n, key):
            holds, L = evaluate(n, flow)
            label = L if holds else 'fails'
            tally[label] = tally.get(label, 0) + weight
            total += weight
            if holds and L >= 4:
                four_up.append((L, flow))
    require(total == 2257920, ('depth 3: number of flows', total))
    expected = {1: 678912, 2: 13824, 3: 19968, 4: 4608, 5: 1536, 'fails': 1539072}
    require(tally == expected, ('depth 3: distribution', tally))
    # the flows of the largest level, by orbits
    top = max(key for key in tally if key != 'fails')
    require(top == m + 1, ('depth 3: largest level', top))
    classes = {}
    for L, flow in four_up:
        cls = orbit(n, group, flow)
        classes[cls] = L
    best = [cls for cls, L in classes.items() if L == top]
    require(sum(len(cls) for cls in best) == expected[top], 'depth 3: the flows of level 5')
    require(len(classes) == 20 and len(best) == 4, ('depth 3: classes', len(classes), len(best)))
    registers = {}
    for t in range(1, n):
        cls = orbit(n, group, twisted(n, t))
        if cls in best:
            registers[cls] = t
    require(sorted(registers.values()) == [1, 3, 5, 7] and len(registers) == len(best),
            ('depth 3: the classes of level 5 and the twisted registers', sorted(registers.values())))
    print('depth 3: %d flows, in %d orbits of the choices of (c, e, o, new) under the %d '
          'permutations of the slots that commute with the swap; renaming by them keeps the '
          'verdict and L on a sample of %d flows, and the model agrees with the terms on %d; '
          '%d flows satisfy (H), with levels %s; the largest level is %d = m + 1; up to the '
          'renamings, %d classes reach a level of at least 4, and the %d classes of level %d '
          'are those of the twisted registers R(3, t) with t = %s'
          % (total, len(reps), len(group), len(sample), 150, total - tally['fails'],
             ', '.join('L = %d: %d' % (key, tally[key]) for key in sorted(k for k in tally if k != 'fails')),
             top, len(classes), len(best), top,
             ', '.join(str(t) for t in sorted(registers.values()))))


def registers():
    for r in (2, 3, 4):
        n, m = 2 ** r, 2 ** (r - 1)
        require(twisted(n, n - 1) == conveyor(n), (r, 'R(r, n - 1) is not the conveyor'))
        values = []
        for t in range(1, n):
            holds, L = evaluate(n, twisted(n, t))
            want = 1 if t == m else 1 + m // gcd(t, m)
            require(holds and L == want, (r, t, holds, L, want, 'twisted register'))
            values.append(L)
        print('twisted registers at depth %d: all satisfy (H); L for t = 1 to %d: %s '
              '(1 + m/gcd(t, m) for t != m = %d, and 1 for t = m); R(%d, %d) is the conveyor, '
              'with L = %d'
              % (r, n - 1, ' '.join(map(str, values)), m, r, n - 1, values[-1]))


def main():
    rng = random.Random(2026)
    depth_two(rng)
    depth_three(rng)
    registers()
    print('all comparisons agree')


if __name__ == '__main__':
    main()
