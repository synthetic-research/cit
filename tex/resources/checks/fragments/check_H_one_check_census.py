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

One check that commutes with the swap. For every flow, the script computes
the completion pi-hat of f (c -> o, e -> new, and pi on the other slots),
the orbit O of e under pi-hat and the swap sigma (s -> s + m), whether the
two commute on O (condition (C)) and whether they commute on all slots,
m_O = |O|/2, and, under (C) with c in O, the group G_O that they induce on
O (checked to act regularly: as many elements as O has slots), the element
tau of G_O with tau(e) = c, its order n_tau and its order m_tau modulo
sigma, the least i >= 1 with tau^i the identity or sigma on O. On all flows
of depths 2 and 3 (weighted by the sizes of the orbits at depth 3), it
checks
- Proposition "One check commuting with the swap": under (C), f + S
  satisfies (H), with L = 1 when c lies outside O and L = 1 + min(m_tau,
  n_tau - 2) otherwise;
- Corollary "Least uniform height of one check", through Corollary
  "Check-and-double flows": under (C), a search of the vectors T_w(0) finds
  one with the level L at e exactly when c lies in O;
- that every flow with c outside O, commuting or not, satisfies (H) with
  L = 1;
- that every flow with (H) has L <= 1 + m_O, and L <= m_O when it does not
  satisfy (C);
and it counts the flows that satisfy (C), and those that commute with the
swap on all slots (96 at depth 2, 21,504 at depth 3). At depth 3 it checks
on a sample that renaming by a permutation that commutes with the swap
keeps these data, and that the flows with (C) of level m + 1 are renamings
of the twisted registers R(3, t) with t odd (Corollary "Who reaches
m + 1"). For the twisted registers at depths 2 to 6 it checks (C) on all
slots, O = all slots, n_tau = n/gcd(t, n) and m_tau = m/gcd(t, m), so that
the proposition gives L = 1 + m/gcd(t, m) for t != m and L = 1 for t = m,
which is 1 + m exactly for t odd (Corollaries "Twisted registers" and "Who
reaches m + 1").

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


# ---------------------------------------------------------------------------
# One check that commutes with the swap

def completion(n, flow):
    c, e, o, new, pi = flow
    hat = list(pi)
    hat[c] = o
    hat[e] = new
    require(sorted(hat) == list(range(n)), (flow, 'the completion is not a permutation'))
    return tuple(hat)


def group_data(n, flow):
    """The orbit O of e under the completion and the swap; (C) on O and on
    all slots; m_O; and, under (C) with c in O, n_tau and m_tau."""
    c, e = flow[0], flow[1]
    m = n // 2
    hat = completion(n, flow)
    sigma = tuple((s + m) % n for s in range(n))
    orb = {e}
    todo = [e]
    while todo:
        x = todo.pop()
        for y in (hat[x], sigma[x]):
            if y not in orb:
                orb.add(y)
                todo.append(y)
    require(len(orb) % 2 == 0, (flow, 'an orbit of odd size'))
    data = {'m_O': len(orb) // 2, 'c_in_O': c in orb,
            'C': all(hat[sigma[x]] == sigma[hat[x]] for x in orb),
            'global': all(hat[sigma[x]] == sigma[hat[x]] for x in range(n))}
    if not (data['C'] and data['c_in_O']):
        return data
    ident = tuple(range(n))
    gens = (tuple(hat[x] if x in orb else x for x in range(n)),
            tuple(sigma[x] if x in orb else x for x in range(n)))
    group = {ident}
    todo = [ident]
    while todo:
        p = todo.pop()
        for q in gens:
            qp = tuple(q[p[x]] for x in range(n))
            if qp not in group:
                group.add(qp)
                todo.append(qp)
    require(len(group) == len(orb), (flow, 'G_O does not act regularly on O'))
    taus = [p for p in group if p[e] == c]
    require(len(taus) == 1, (flow, 'tau is not unique'))
    tau = taus[0]
    power, i, m_tau = tau, 1, None
    while True:
        if m_tau is None and power in (ident, gens[1]):
            m_tau = i
        if power == ident:
            break
        power = tuple(tau[power[x]] for x in range(n))
        i += 1
    data.update(n_tau=i, m_tau=m_tau)
    return data


def predicted(data):
    if not data['c_in_O']:
        return 1
    return 1 + min(data['m_tau'], data['n_tau'] - 2)


def level_at_e(n, flow, L):
    """Whether some vector T_w(0) has the level L at the slot e; the search
    ends, as the levels are bounded under (H)."""
    e = flow[1]
    zero = tuple([0] * n)
    seen = {zero}
    todo = [zero]
    while todo:
        k = todo.pop()
        if k[e] == L:
            return True
        for k2 in (level_map(n, flow, k), swap(n, k)):
            if k2 not in seen:
                seen.add(k2)
                todo.append(k2)
    return False


def check_commuting(n, flow, holds, L, tally, weight):
    m = n // 2
    data = group_data(n, flow)
    if not data['c_in_O']:
        require(holds and L == 1, (flow, 'c outside O, but not (H) with L = 1'))
        tally['outside'] = tally.get('outside', 0) + weight
    if holds:
        require(L <= 1 + data['m_O'], (flow, L, data['m_O'], 'L above 1 + m_O'))
        if not data['C']:
            require(L <= data['m_O'], (flow, L, data['m_O'], 'L above m_O without (C)'))
    if data['global']:
        tally['global'] = tally.get('global', 0) + weight
    if not data['C']:
        return data
    tally['C'] = tally.get('C', 0) + weight
    require(holds, (flow, '(C), but (H) fails'))
    require(L == predicted(data), (flow, L, data, 'L differs from the proposition'))
    require(L <= 1 + m, (flow, L, 'L above 1 + m'))
    require(level_at_e(n, flow, L) == data['c_in_O'],
            (flow, L, data, 'the level L at e and c in O disagree'))
    tally['searched'] = tally.get('searched', 0) + 1
    return data


def commuting_two():
    n = 4
    tally = {}
    for flow in all_flows(n):
        holds, L = evaluate(n, flow)
        check_commuting(n, flow, holds, L, tally, 1)
    require(tally.get('global') == 96, ('depth 2: flows commuting on all slots', tally))
    print('one check commuting with the swap, depth 2: %d of the 288 flows satisfy (C), %d of '
          'them commuting with the swap on all slots; each satisfies (H), with L = 1 if c lies '
          'outside O and L = 1 + min(m_tau, n_tau - 2) otherwise, G_O acts regularly on O, and '
          'a search finds a vector T_w(0) with the level L at e exactly when c lies in O; the '
          '%d flows with c outside O, with (C) or not, satisfy (H) with L = 1; every flow with '
          '(H) has L <= 1 + m_O, and L <= m_O when it does not satisfy (C)'
          % (tally['C'], tally['global'], tally['outside']))


def commuting_three(rng):
    n, m = 8, 4
    group = centraliser(n)
    keys = ('m_O', 'c_in_O', 'C', 'global', 'n_tau', 'm_tau')
    for _ in range(300):
        c, e = rng.sample(range(n), 2)
        o, new = rng.sample(range(n), 2)
        flow = rng.choice(list(flows_at(n, (c, e, o, new))))
        psi = rng.choice(group)
        d1, d2 = group_data(n, flow), group_data(n, rename(n, psi, flow))
        require(all(d1.get(key) == d2.get(key) for key in keys),
                (flow, psi, 'renaming changed the data of the orbit'))
    quads = [(c, e, o, new) for c in range(n) for e in range(n) if e != c
             for o in range(n) for new in range(n) if new != o]
    reps = {}
    for q in quads:
        key = min(tuple(tau[x] for x in q) for tau in group)
        reps.setdefault(key, []).append(q)
    tally = {}
    top_weight = 0
    top_flows = []
    for key, members in sorted(reps.items()):
        weight = len(members)
        for flow in flows_at(n, key):
            holds, L = evaluate(n, flow)
            data = check_commuting(n, flow, holds, L, tally, weight)
            if data['C'] and L == m + 1:
                top_flows.append(flow)
                top_weight += weight
    require(tally.get('global') == 21504, ('depth 3: flows commuting on all slots', tally))
    odd = set()
    for t in (1, 3, 5, 7):
        odd |= orbit(n, group, twisted(n, t))
    require(all(flow in odd for flow in top_flows),
            'depth 3: a flow with (C) of level 5 that is not a twisted register')
    require(top_weight == 1536, ('depth 3: flows with (C) of level 5', top_weight))
    print('one check commuting with the swap, depth 3: renaming by the permutations that '
          'commute with the swap keeps O, m_O, (C), n_tau and m_tau on a sample of 300 flows; '
          '%d of the 2257920 flows satisfy (C), %d of them commuting with the swap on all '
          'slots; each satisfies (H), with L = 1 if c lies outside O and L = 1 + min(m_tau, '
          'n_tau - 2) otherwise, G_O acts regularly on O, and a search of the vectors T_w(0), '
          'one for each of the %d evaluated flows with (C), finds the level L at e exactly when '
          'c lies in O; the %d flows with c outside O satisfy (H) with L = 1; every flow with '
          '(H) has L <= 1 + m_O, and L <= m_O when it does not satisfy (C); the %d flows with '
          '(C) of level 5 = m + 1 are renamings of R(3, t) with t = 1, 3, 5, 7'
          % (tally['C'], tally['global'], tally['searched'], tally['outside'], top_weight))


def commuting_registers():
    for r in range(2, 7):
        n, m = 2 ** r, 2 ** (r - 1)
        for t in range(1, n):
            data = group_data(n, twisted(n, t))
            require(data['C'] and data['global'] and data['c_in_O'] and data['m_O'] == m,
                    (r, t, data, 'twisted register: (C), O'))
            require(data['n_tau'] == n // gcd(t, n) and data['m_tau'] == m // gcd(t, m),
                    (r, t, data, 'twisted register: n_tau, m_tau'))
            want = 1 if t == m else 1 + m // gcd(t, m)
            require(predicted(data) == want, (r, t, data, want, 'twisted register: L'))
            require((want == 1 + m) == (t % 2 == 1), (r, t, want, 'twisted register: 1 + m'))
    print('twisted registers at depths 2 to 6: each commutes with the swap on all slots, O is '
          'all the slots, n_tau = n/gcd(t, n) and m_tau = m/gcd(t, m), so the proposition gives '
          'L = 1 + m/gcd(t, m) for t != m and L = 1 for t = m, which is 1 + m exactly for t odd')


def main():
    rng = random.Random(2026)
    depth_two(rng)
    depth_three(rng)
    registers()
    commuting_two()
    commuting_three(rng)
    commuting_registers()
    print('all comparisons agree')


if __name__ == '__main__':
    main()
