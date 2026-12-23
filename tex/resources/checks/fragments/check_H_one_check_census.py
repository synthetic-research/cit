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

One check without (C). For every flow of depths 2 and 3 (weighted by the
sizes of the orbits at depth 3), the script computes the live set Lambda
(the least set of slots that contains o, contains sigma(x) with each slot
x, and pi-hat(x) with each slot x != e), all the token sets, the relays (a
search over the states (p, q) of Theorem "One check, decided"), the ready
pairs (a search back from (e, c), checked against a search forward on all
pairs at depth 2 and on some at depth 3), and, with c and e in Lambda, the
group G_Lambda that the reduced completion pi-hat_Lambda and sigma generate
on Lambda, the pairs (g(e), g(c)) for g in G_Lambda, and tau when these
pairs form the graph of a function. It checks
- Lemma "Live set": Lambda is a union of lanes and holds every token set;
  with e in Lambda, pi-hat misses exactly one slot o'_Lambda of Lambda on
  Lambda - {e}, which is o' when o' lies in Lambda, pi-hat_Lambda is a
  permutation, G_Lambda sends o to every slot of Lambda, and Lambda lies in
  O; with c also in Lambda, o != o'_Lambda, no token set reached right
  after a letter f holds o'_Lambda, and Phi_f is the same with
  pi-hat_Lambda; with c outside Lambda, o'_Lambda = o;
- Theorem "One check, decided": f + S satisfies (H) exactly when f has no
  relay, the search visits at most n^2 states, (H) holds with L = 1 when c
  or e lies outside Lambda, and L <= |Lambda| - 1 under (H);
- Corollary "Ready pairs": f has a relay exactly when some pair (s, o)
  with s in Lambda - {o, o'_Lambda} is ready;
- Corollary "Functional flows": the ready pairs inside Lambda lie among the
  pairs (g(e), g(c)); a commutative G_Lambda makes f functional and holds
  tau; a functional f satisfies (H) with L <= n_tau - 1, each orbit of tau
  has n_tau slots, and, when G_Lambda is not commutative, n_tau <=
  |Lambda|/2 and L <= |Lambda|/2 - 1, while, when it is commutative, L =
  1 + min(m_tau, n_tau - 2); L <= 1 + |Lambda|/2 <= 1 + m_O, and L <= m_O
  without (C); under (C) with c in O, Lambda = O, o'_Lambda = o', G_Lambda
  is commutative and tau, n_tau and m_tau are those of the proposition; it
  counts the functional flows with G_Lambda not commutative in which
  2 n_tau does not divide |Lambda|, and checks that tau and sigma then
  generate a group with fixed points;
- that every flow that is not functional and satisfies (H) has L <=
  |Lambda|/2;
- that renaming by a permutation that commutes with the swap keeps these
  data, on a sample at depth 3, and that the twisted registers of depth 4
  have no relay;
- Example "A dead lane": the flow K_3 with the moves of the slots 5 and 6
  changed to 5 -> 7 and 6 -> 6 agrees with its terms and has L = 4 from
  G(P), Lambda = {0, 1, 3, 4, 5, 7}, o'_Lambda = 3, pi-hat_Lambda the cycle
  (0 1 3 4 5 7) with sigma its cube on Lambda, tau its inverse, n_tau = 6,
  m_tau = 3, O all the slots, m_O = 4, and fails (C).
Sums f_1 + ... + f_q + S of such flows: the token graph (bitmask, checked
against the single-flow one on all flows of depth 2), and the relay graph
(a search over the states (p, q) from o_i, for each i). It checks
Proposition "Relays of sums" on all sums of two different flows with (H)
at depth 2 and on a sample of 600 at depth 3: a cycle of the relay graph
makes (H) fail; and Example "Relays do not decide sums": f_1 and f_2
against their terms and their printed maps, L = 1 for each alone with e
outside its live set ({0, 4} and {1, 2, 5, 6}), the relay graph
{f_2 -> f_1} with the relay S f_1 S f_2 S, the failure of (H) for the sum
from its token graph, the word y = f_1 f_2 S f_2 f_1 S f_2 S on
(1, x, 1, 0, 0, 1, 1, 0) for x = 1 to 50, the vectors T_y(0) and T_yy(0),
the levels at the slot 1 after 1 to 6 laps, and, following the tokens
through y^6, that the token that receives each jump of f_2 was made before
the token that makes it: from the third lap on, in the lap two before,
against the lap before.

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


# ---------------------------------------------------------------------------
# One check without (C): the live set, relays, ready pairs, functional flows

def orbit_of(start, maps):
    """The closure of {start} under the maps (dicts or tuples)."""
    out = {start}
    todo = [start]
    while todo:
        x = todo.pop()
        for h in maps:
            y = h[x]
            if y not in out:
                out.add(y)
                todo.append(y)
    return frozenset(out)


def live_set(n, flow):
    """The least set of slots that contains o, contains sigma(x) with each
    of its slots x, and the completion of each of its slots other than e."""
    e, o = flow[1], flow[2]
    m = n // 2
    hat = completion(n, flow)
    live = {o}
    todo = [o]
    while todo:
        x = todo.pop()
        nexts = [(x + m) % n]
        if x != e:
            nexts.append(hat[x])
        for y in nexts:
            if y not in live:
                live.add(y)
                todo.append(y)
    return frozenset(live)


def token_sets(n, flow):
    """The token sets Phi_w(empty), and those reached right after a letter f."""
    e, o = flow[1], flow[2]
    m = n // 2
    hat = completion(n, flow)
    start = frozenset()
    seen = {start}
    after_f = set()
    todo = [start]
    while todo:
        omega = todo.pop()
        a = frozenset(hat[x] for x in omega if x != e) | {o}
        b = frozenset((x + m) % n for x in omega)
        after_f.add(a)
        for y in (a, b):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen, after_f


def live_data(n, flow):
    """Lemma "Live set": Lambda, o'_Lambda and the reduced completion."""
    c, e, o, new, pi = flow
    m = n // 2
    hat = completion(n, flow)
    sigma = tuple((s + m) % n for s in range(n))
    live = live_set(n, flow)
    require(all(sigma[x] in live for x in live), (flow, 'Lambda is not a union of lanes'))
    sets, after_f = token_sets(n, flow)
    require(all(omega <= live for omega in sets), (flow, 'a token set outside Lambda'))
    data = {'live': live, 'size': len(live), 'c_in': c in live, 'e_in': e in live}
    if e not in live:
        return data
    image = frozenset(hat[x] for x in live if x != e)
    require(image <= live and len(image) == len(live) - 1, (flow, 'pi-hat on Lambda - {e}'))
    missed = live - image
    require(len(missed) == 1, (flow, "o'_Lambda"))
    new_live = next(iter(missed))
    require((new_live == new) == (new in live), (flow, "o'_Lambda and o'"))
    hat_live = {x: (hat[x] if x != e else new_live) for x in live}
    require(sorted(hat_live.values()) == sorted(live), (flow, 'pi-hat_Lambda is not a permutation'))
    sig_live = {x: sigma[x] for x in live}
    require(orbit_of(o, (hat_live, sig_live)) == live, (flow, 'G_Lambda does not send o everywhere'))
    orb = orbit_of(e, (hat, sigma))
    require(live <= orb, (flow, 'Lambda is not inside O'))
    data.update(new_live=new_live, hat_live=hat_live, sig_live=sig_live, orbit=orb)
    if c in live:
        require(o != new_live, (flow, "o = o'_Lambda with c in Lambda"))
        require(all(new_live not in omega for omega in after_f),
                (flow, "a token at o'_Lambda right after a letter f"))
        for omega in sets:
            a = frozenset(hat_live[x] for x in (omega - {e}) | {c})
            require(a == frozenset(hat[x] for x in omega if x != e) | {o},
                    (flow, 'Phi_f differs with pi-hat_Lambda'))
    else:
        require(new_live == o, (flow, "c outside Lambda, but o'_Lambda is not o"))
    return data


def relay(n, flow):
    """Whether f has a relay: a search over the states (p, q), with p the slot
    of the token at o before the relay and q that of the token that its
    middle letter puts at o, or None before that letter."""
    c, e, o = flow[0], flow[1], flow[2]
    m = n // 2
    hat = completion(n, flow)
    start = (o, None)
    seen = {start}
    todo = [start]
    found = False
    while todo:
        p, q = todo.pop()
        if p == e and q == c:
            found = True
        nexts = [((p + m) % n, None if q is None else (q + m) % n)]
        if p != e and q != e:
            nexts.append((hat[p], None if q is None else hat[q]))
            if q is None and p != c:
                nexts.append((hat[p], o))
        for state in nexts:
            if state not in seen:
                seen.add(state)
                todo.append(state)
    require(len(seen) <= n * n, (flow, len(seen), 'more than n^2 states'))
    return found


def ready_pairs(n, flow):
    """The pairs (x, y), x != y, that some word sparing both carries to
    (e, c): a search back from (e, c)."""
    c, e = flow[0], flow[1]
    m = n // 2
    hat = completion(n, flow)
    inv = [0] * n
    for x in range(n):
        inv[hat[x]] = x
    ready = {(e, c)}
    todo = [(e, c)]
    while todo:
        x, y = todo.pop()
        preds = [((x + m) % n, (y + m) % n)]
        if inv[x] != e and inv[y] != e:
            preds.append((inv[x], inv[y]))
        for pair in preds:
            if pair not in ready:
                ready.add(pair)
                todo.append(pair)
    return ready


def ready_forward(n, flow, x, y):
    """Whether (x, y) is ready, by a search forward from it."""
    c, e = flow[0], flow[1]
    m = n // 2
    hat = completion(n, flow)
    seen = {(x, y)}
    todo = [(x, y)]
    while todo:
        p, q = todo.pop()
        if (p, q) == (e, c):
            return True
        nexts = [((p + m) % n, (q + m) % n)]
        if p != e and q != e:
            nexts.append((hat[p], hat[q]))
        for pair in nexts:
            if pair not in seen:
                seen.add(pair)
                todo.append(pair)
    return False


def functional_data(n, flow, data):
    """With c and e in Lambda: whether G_Lambda is commutative; the pairs
    (g(e), g(c)) for g in G_Lambda; whether they form the graph of a
    function tau (f functional); tau, n_tau and m_tau; whether tau and
    sigma generate a group without fixed points."""
    c, e = flow[0], flow[1]
    live, hat_live, sig_live = data['live'], data['hat_live'], data['sig_live']
    gens = (hat_live, sig_live)
    commutative = all(hat_live[sig_live[x]] == sig_live[hat_live[x]] for x in live)
    pairs = {(e, c)}
    todo = [(e, c)]
    while todo:
        x, y = todo.pop()
        for h in gens:
            pair = (h[x], h[y])
            if pair not in pairs:
                pairs.add(pair)
                todo.append(pair)
    image = {}
    functional = True
    for x, y in pairs:
        if image.setdefault(x, y) != y:
            functional = False
    require(set(image) == set(live), (flow, 'G_Lambda does not send e to every slot'))
    out = {'commutative': commutative, 'functional': functional, 'pairs': pairs}
    if not functional:
        return out
    tau = image
    require(sorted(tau.values()) == sorted(live), (flow, 'tau is not a permutation'))
    require(all(tau[h[x]] == h[tau[x]] for h in gens for x in live),
            (flow, 'tau does not commute with G_Lambda'))
    ident = {x: x for x in live}
    power, i, m_tau = dict(tau), 1, None
    while True:
        if m_tau is None and (power == ident or power == sig_live):
            m_tau = i
        if power == ident:
            break
        power = {x: tau[power[x]] for x in live}
        i += 1
    for x in live:
        y, j = tau[x], 1
        while y != x:
            y, j = tau[y], j + 1
        require(j == i, (flow, 'an orbit of tau with fewer than n_tau slots'))
    free = True
    power = dict(ident)
    for j in range(i):
        if any(sig_live[power[x]] == x for x in live):
            free = False
        power = {x: tau[power[x]] for x in live}
    out.update(tau=tau, n_tau=i, m_tau=m_tau, free=free)
    if commutative:
        group = {tuple(sorted(ident.items()))}
        todo = [ident]
        while todo:
            p = todo.pop()
            for h in gens:
                hp = {x: h[p[x]] for x in live}
                key = tuple(sorted(hp.items()))
                if key not in group:
                    group.add(key)
                    todo.append(hp)
        require(len(group) == len(live), (flow, 'G_Lambda commutative but not regular'))
        require(tuple(sorted(tau.items())) in group, (flow, 'tau outside G_Lambda'))
    return out


def check_decided(n, flow, holds, L, tally, weight):
    c, e, o, new = flow[0], flow[1], flow[2], flow[3]

    def add(key):
        tally[key] = tally.get(key, 0) + weight

    data = live_data(n, flow)
    found = relay(n, flow)
    require(holds == (not found), (flow, holds, found, '(H) and the relays disagree'))
    add('flows')
    if found:
        add('relay')
    size = data['size']
    gd = group_data(n, flow)
    if gd['C'] and gd['c_in_O']:
        require(data['c_in'] and data['e_in'], (flow, '(C) with c in O, but c or e outside Lambda'))
    if not (data['c_in'] and data['e_in']):
        require(holds and L == 1, (flow, 'c or e outside Lambda, but not (H) with L = 1'))
        add('outside')
        return
    add('inside')
    require(gd['c_in_O'], (flow, 'c and e in Lambda, c outside O'))
    if holds:
        require(L <= size - 1, (flow, L, size, 'L above |Lambda| - 1'))
    live, new_live = data['live'], data['new_live']
    ready = ready_pairs(n, flow)
    pair_form = any((s, o) in ready for s in live if s != o and s != new_live)
    require(pair_form == found, (flow, 'the ready pairs and the relays disagree'))
    fd = functional_data(n, flow, data)
    require(all(pair in fd['pairs'] for pair in ready if pair[0] in live and pair[1] in live),
            (flow, 'a ready pair in Lambda that is not (g(e), g(c))'))
    if fd['commutative']:
        require(fd['functional'], (flow, 'G_Lambda commutative, f not functional'))
    if gd['C']:
        require(fd['functional'] and fd['commutative'] and live == data['orbit'] and new_live == new
                and fd['n_tau'] == gd['n_tau'] and fd['m_tau'] == gd['m_tau'],
                (flow, fd, gd, '(C) with c in O: Lambda, o\'_Lambda, tau'))
    if fd['functional']:
        add('functional')
        n_tau, m_tau = fd['n_tau'], fd['m_tau']
        require(holds, (flow, 'functional, but (H) fails'))
        require(L <= n_tau - 1, (flow, L, n_tau, 'L above n_tau - 1'))
        require(size % n_tau == 0, (flow, 'n_tau does not divide |Lambda|'))
        if fd['commutative']:
            add('commutative')
            if not gd['C']:
                add('commutative, without (C)')
            require(L == 1 + min(m_tau, n_tau - 2), (flow, L, fd, 'commutative: L'))
        else:
            add('functional, not commutative')
            require(n_tau <= size // 2 and L <= size // 2 - 1,
                    (flow, L, n_tau, size, 'functional, not commutative: n_tau or L'))
            if size % (2 * n_tau) != 0:
                add('2 n_tau not dividing |Lambda|')
                require(not fd['free'], (flow, '<tau, sigma> free, but 2 n_tau does not divide'))
            if not fd['free']:
                add('<tau, sigma> with fixed points')
        require(L <= 1 + size // 2 <= 1 + gd['m_O'], (flow, L, size, gd, 'L above 1 + |Lambda|/2'))
        if not gd['C']:
            require(L <= gd['m_O'], (flow, L, gd, 'functional without (C): L above m_O'))
    else:
        add('not functional')
        if holds:
            add('not functional, (H)')
            require(L <= size // 2, (flow, L, size, 'not functional: L above |Lambda|/2'))
            tally['largest L, not functional'] = max(tally.get('largest L, not functional', 0), L)


def decided(rng):
    # depth 2: all flows, and the ready pairs forward on all pairs
    n = 4
    tally = {}
    for flow in all_flows(n):
        holds, L = evaluate(n, flow)
        check_decided(n, flow, holds, L, tally, 1)
        ready = ready_pairs(n, flow)
        for x in range(n):
            for y in range(n):
                if x != y:
                    require(((x, y) in ready) == ready_forward(n, flow, x, y),
                            (flow, x, y, 'ready pairs: forward and back disagree'))
    require(tally['flows'] == 288, ('depth 2: flows', tally))
    print('one check, decided, depth 2: all %d flows; Lemma "Live set" holds; (H) holds exactly '
          'when there is no relay (%d flows have one), the search visiting at most n^2 states; '
          '%d flows have c or e outside Lambda, all with (H) and L = 1; the others have L <= '
          '|Lambda| - 1 under (H), and a relay exactly when some (s, o), s in Lambda - {o, '
          "o'_Lambda}, is ready; the ready pairs agree with a forward search on all pairs; %d "
          'flows are functional (%d with G_Lambda commutative, %d of these without (C)), all '
          'with the bounds of Corollary "Functional flows"; %d are not functional, %d of these '
          'with (H), all with L <= |Lambda|/2'
          % (tally['flows'], tally.get('relay', 0), tally.get('outside', 0),
             tally.get('functional', 0), tally.get('commutative', 0),
             tally.get('commutative, without (C)', 0), tally.get('not functional', 0),
             tally.get('not functional, (H)', 0)))
    # depth 3: renaming keeps the data, on a sample
    n, m = 8, 4
    group = centraliser(n)
    for _ in range(200):
        c, e = rng.sample(range(n), 2)
        o, new = rng.sample(range(n), 2)
        flow = rng.choice(list(flows_at(n, (c, e, o, new))))
        psi = rng.choice(group)
        other = rename(n, psi, flow)
        d1, d2 = live_data(n, flow), live_data(n, other)
        require(d1['size'] == d2['size'] and d1['c_in'] == d2['c_in'] and d1['e_in'] == d2['e_in']
                and relay(n, flow) == relay(n, other), (flow, psi, 'renaming changed the live data'))
        if d1['c_in'] and d1['e_in']:
            f1, f2 = functional_data(n, flow, d1), functional_data(n, other, d2)
            require(all(f1.get(key) == f2.get(key) for key in
                        ('commutative', 'functional', 'n_tau', 'm_tau', 'free')),
                    (flow, psi, 'renaming changed the functional data'))
        ready = ready_pairs(n, flow)
        for x in range(n):
            y = (x + 1 + rng.randrange(n - 1)) % n
            require(((x, y) in ready) == ready_forward(n, flow, x, y),
                    (flow, x, y, 'depth 3: ready pairs, forward and back'))
    quads = [(c, e, o, new) for c in range(n) for e in range(n) if e != c
             for o in range(n) for new in range(n) if new != o]
    reps = {}
    for q in quads:
        key = min(tuple(tau[x] for x in q) for tau in group)
        reps.setdefault(key, []).append(q)
    tally = {}
    for key, members in sorted(reps.items()):
        weight = len(members)
        for flow in flows_at(n, key):
            holds, L = evaluate(n, flow)
            check_decided(n, flow, holds, L, tally, weight)
    require(tally['flows'] == 2257920, ('depth 3: flows', tally))
    require(tally['flows'] - tally.get('relay', 0) == 718848, ('depth 3: flows with (H)', tally))
    print('one check, decided, depth 3: renaming keeps the live data on a sample of 200 flows, '
          'where the ready pairs agree with a forward search; of the %d flows, %d have a relay '
          'and violate (H), and the others satisfy it, the search visiting at most n^2 states; '
          '%d have c or e outside Lambda, all with (H) and L = 1; the others have L <= |Lambda| '
          '- 1 under (H), and a relay exactly when some (s, o), s in Lambda - {o, o\'_Lambda}, is '
          'ready; %d flows are functional, %d with G_Lambda commutative (%d of these without (C)) '
          'and %d not, all with (H), L <= n_tau - 1, L = 1 + min(m_tau, n_tau - 2) in the '
          'commutative case, and n_tau <= |Lambda|/2 and L <= |Lambda|/2 - 1 in the other; in %d '
          'of the latter 2 n_tau does not divide |Lambda|, and tau and sigma generate a group with '
          'fixed points; under (C) with c in O, Lambda = O and tau is that of the proposition; %d '
          'flows are not functional, %d of these with (H), all with L <= |Lambda|/2'
          % (tally['flows'], tally.get('relay', 0), tally.get('outside', 0),
             tally.get('functional', 0), tally.get('commutative', 0),
             tally.get('commutative, without (C)', 0),
             tally.get('functional, not commutative', 0),
             tally.get('2 n_tau not dividing |Lambda|', 0),
             tally.get('not functional', 0), tally.get('not functional, (H)', 0)))
    # twisted registers at depth 4: no relay
    n = 16
    for t in range(1, n):
        flow = twisted(n, t)
        require(not relay(n, flow), (t, 'twisted register at depth 4 with a relay'))
        require(live_set(n, flow) == frozenset(range(n)), (t, 'twisted register: Lambda'))
    print('twisted registers at depth 4: no relay, and Lambda holds all the slots')


def dead_lane(rng):
    n = 8
    pi = [-1] * n
    for s, j in ((2, 3), (3, 4), (4, 5), (5, 7), (6, 6), (7, 0)):
        pi[s] = j
    flow = (0, 1, 1, 2, tuple(pi))
    k3 = conveyor(n)
    require(flow[:4] == k3[:4] and [s for s in range(n) if flow[4][s] != k3[4][s]] == [5, 6]
            and k3[4][5] == 6 and k3[4][6] == 7, 'the dead lane is not K_3 with two moves changed')
    compare_with_terms(n, flow, rng, 40, 20)
    holds, L = evaluate(n, flow)
    require(holds and L == 4, ('dead lane: (H) and L', holds, L))
    data = live_data(n, flow)
    require(data['live'] == frozenset({0, 1, 3, 4, 5, 7}) and data['new_live'] == 3,
            ('dead lane: Lambda', data['live'], data.get('new_live')))
    cycle = (0, 1, 3, 4, 5, 7)
    hat_live = data['hat_live']
    require(all(hat_live[cycle[i]] == cycle[(i + 1) % 6] for i in range(6)), 'dead lane: pi-hat_Lambda')
    require(all(data['sig_live'][cycle[i]] == cycle[(i + 3) % 6] for i in range(6)),
            'dead lane: sigma is not the cube of pi-hat_Lambda')
    fd = functional_data(n, flow, data)
    require(fd['commutative'] and fd['functional'] and fd['n_tau'] == 6 and fd['m_tau'] == 3
            and all(fd['tau'][cycle[i]] == cycle[(i - 1) % 6] for i in range(6)),
            ('dead lane: tau', fd.get('n_tau'), fd.get('m_tau')))
    require(L == 1 + min(fd['m_tau'], fd['n_tau'] - 2) == 1 + len(data['live']) // 2, 'dead lane: L')
    gd = group_data(n, flow)
    require(gd['m_O'] == 4 and not gd['C'] and gd['c_in_O'] and len(data['orbit']) == 8,
            ('dead lane: O and (C)', gd))
    require(not relay(n, flow), 'dead lane: a relay')
    print('a dead lane: K_3 with the moves 5 -> 7 and 6 -> 6 has L = 4 from G(P); O holds all 8 '
          "slots, m_O = 4, and (C) fails; Lambda = {0, 1, 3, 4, 5, 7}, o'_Lambda = 3, "
          'pi-hat_Lambda is the cycle (0 1 3 4 5 7), sigma its cube on Lambda, tau its inverse, '
          'n_tau = 6, m_tau = 3, so L = 1 + min(3, 4) = 4 = 1 + |Lambda|/2 = m_O')


# ---------------------------------------------------------------------------
# Sums of flows with one check

def evaluate_sum(n, flows):
    """(satisfies (H), L) for f_1 + ... + f_q + S, from the token graph."""
    m = n // 2
    full = (1 << n) - 1
    data = []
    for c, e, o, new, pi in flows:
        image = [0] * n
        for s in range(n):
            if s != c and s != e:
                image[s] = 1 << pi[s]
        data.append((c, e, o, pi, (1 << c) | (1 << e), 1 << o, image))
    index = {0: 0}
    sets = [0]
    succ = []
    i = 0
    while i < len(sets):
        mask = sets[i]
        row = []
        for c, e, o, pi, ce, obit, image in data:
            a = obit
            x = mask & ~ce
            while x:
                low = x & -x
                a |= image[low.bit_length() - 1]
                x ^= low
            row.append(a)
        row.append(((mask << m) | (mask >> m)) & full)
        for y in row:
            if y not in index:
                index[y] = len(sets)
                sets.append(y)
        succ.append([index[y] for y in row])
        i += 1
    count = len(sets) * n
    adj = [()] * count
    for i, mask in enumerate(sets):
        x = mask
        while x:
            low = x & -x
            s = low.bit_length() - 1
            x ^= low
            edges = []
            for (c, e, o, pi, ce, obit, image), j in zip(data, succ[i]):
                if s == c:
                    edges.append((j * n + o, 0))
                elif s == e:
                    if (mask >> c) & 1:
                        edges.append((j * n + o, 1))
                else:
                    edges.append((j * n + pi[s], 0))
            edges.append((succ[i][-1] * n + (s + m) % n, 0))
            adj[i * n + s] = tuple(edges)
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


def relay_graph(n, flows):
    """The pairs (i, k) such that a relay goes from f_i to f_k."""
    m = n // 2
    hats = [completion(n, flow) for flow in flows]
    edges = set()
    for i, flow in enumerate(flows):
        start = (flow[2], None)
        seen = {start}
        todo = [start]
        while todo:
            p, q = todo.pop()
            for k, other in enumerate(flows):
                if p == other[1] and q == other[0]:
                    edges.add((i, k))
            nexts = [((p + m) % n, None if q is None else (q + m) % n)]
            for l, other in enumerate(flows):
                if p != other[1] and q != other[1]:
                    nexts.append((hats[l][p], None if q is None else hats[l][q]))
                    if q is None and p != other[0]:
                        nexts.append((hats[l][p], other[2]))
            for state in nexts:
                if state not in seen:
                    seen.add(state)
                    todo.append(state)
    return edges


def has_cycle(count, edges):
    reach = {i: {k for j, k in edges if j == i} for i in range(count)}
    changed = True
    while changed:
        changed = False
        for i in range(count):
            more = set(reach[i])
            for k in reach[i]:
                more |= reach[k]
            if more != reach[i]:
                reach[i] = more
                changed = True
    return any(i in reach[i] for i in range(count))


def carry(n, flows, word, x):
    """The slot that word carries x to, and whether it spares x (letters:
    flow indices and 'S')."""
    m = n // 2
    spared = True
    for letter in word:
        if letter == 'S':
            x = (x + m) % n
            continue
        if x == flows[letter][1]:
            spared = False
        x = completion(n, flows[letter])[x]
    return x, spared


def follow_tokens(n, flows, word):
    """Tokens named by the index of the letter that made them; for each
    letter f_l at which e_l and c_l hold tokens, (l, index, maker of the
    token at e_l, maker of the token at c_l)."""
    m = n // 2
    hats = [completion(n, flow) for flow in flows]
    where = {}
    jumps = []
    for t, letter in enumerate(word):
        if letter == 'S':
            where = {(s + m) % n: token for s, token in where.items()}
            continue
        c, e, o = flows[letter][0], flows[letter][1], flows[letter][2]
        if e in where and c in where:
            jumps.append((letter, t, where[e], where[c]))
        moved = {hats[letter][s]: token for s, token in where.items() if s != e}
        if c not in where:
            moved[o] = t
        where = moved
    return jumps


def sums(rng):
    # depth 2: the single-flow token graph and relays agree with the sums code
    n = 4
    good = []
    for flow in all_flows(n):
        holds, L = evaluate(n, flow)
        require(evaluate_sum(n, [flow]) == (holds, L), (flow, 'sums code: one flow'))
        require((relay_graph(n, [flow]) == {(0, 0)}) == relay(n, flow), (flow, 'relay graph: one flow'))
        if holds:
            good.append(flow)
    require(len(good) == 208, ('depth 2: flows with (H)', len(good)))
    tally = {}
    for i in range(len(good)):
        for j in range(i + 1, len(good)):
            pair = [good[i], good[j]]
            holds, L = evaluate_sum(n, pair)
            cyclic = has_cycle(2, relay_graph(n, pair))
            if cyclic:
                require(not holds, (pair, 'a cycle of relays, but (H) holds'))
            key = ('cycle' if cyclic else 'no cycle', '(H)' if holds else 'fails')
            tally[key] = tally.get(key, 0) + 1
    require(sum(tally.values()) == 21528, ('depth 2: pairs', tally))
    print('sums at depth 2: the sums code agrees with the single-flow token graph and relays on '
          'all 288 flows; of the 21528 sums of two different flows with (H), %d have a cycle of '
          'relays and all of these violate (H); of the others, %d satisfy (H) and %d violate it'
          % (tally.get(('cycle', 'fails'), 0), tally.get(('no cycle', '(H)'), 0),
             tally.get(('no cycle', 'fails'), 0)))
    # depth 3: a sample of sums of two flows with (H)
    n = 8
    good = []
    while len(good) < 300:
        c, e = rng.sample(range(n), 2)
        o, new = rng.sample(range(n), 2)
        sources = [s for s in range(n) if s != c and s != e]
        targets = [j for j in range(n) if j != o and j != new]
        rng.shuffle(targets)
        pi = [-1] * n
        for s, j in zip(sources, targets):
            pi[s] = j
        flow = (c, e, o, new, tuple(pi))
        if evaluate(n, flow)[0]:
            good.append(flow)
    tally = {}
    for _ in range(600):
        pair = rng.sample(good, 2)
        holds, L = evaluate_sum(n, pair)
        cyclic = has_cycle(2, relay_graph(n, pair))
        if cyclic:
            require(not holds, (pair, 'depth 3: a cycle of relays, but (H) holds'))
        key = ('cycle' if cyclic else 'no cycle', '(H)' if holds else 'fails')
        tally[key] = tally.get(key, 0) + 1
    print('sums at depth 3, a sample of 600 sums of two flows with (H): %d have a cycle of relays '
          'and all of these violate (H); of the others, %d satisfy (H) and %d violate it'
          % (tally.get(('cycle', 'fails'), 0), tally.get(('no cycle', '(H)'), 0),
             tally.get(('no cycle', 'fails'), 0)))
    # Example "Relays do not decide sums"
    pi1 = [-1] * n
    for s in range(2, n):
        pi1[s] = s
    f1 = (0, 1, 0, 1, tuple(pi1))
    pi2 = [-1] * n
    for s in (1, 2, 3, 4, 7):
        pi2[s] = s
    pi2[6] = 5
    f2 = (5, 0, 6, 0, tuple(pi2))
    flows = [f1, f2]
    require(completion(n, f1) == tuple(range(n)), 'f_1: completion')
    require(completion(n, f2) == (0, 1, 2, 3, 4, 6, 5, 7), 'f_2: completion')
    for flow in flows:
        compare_with_terms(n, flow, rng, 40, 20)
    for _ in range(300):
        k = tuple(rng.randrange(5) for _ in range(n))
        require(level_map(n, f1, k) == (g(k[0], k[1]), 0) + k[2:], (k, 'f_1: printed map'))
        require(level_map(n, f2, k) == (0, k[1], k[2], k[3], k[4], k[6], g(k[5], k[0]), k[7]),
                (k, 'f_2: printed map'))
    require(live_set(n, f1) == frozenset({0, 4}) and live_set(n, f2) == frozenset({1, 2, 5, 6}),
            'the live sets of f_1 and f_2')
    require(evaluate(n, f1) == (True, 1) and evaluate(n, f2) == (True, 1), 'f_1, f_2 alone')
    require(evaluate_sum(n, flows)[0] is False, 'f_1 + f_2 + S satisfies (H)')
    require(relay_graph(n, flows) == {(1, 0)}, ('relay graph', relay_graph(n, flows)))
    word = ['S', 0, 'S', 1, 'S']
    require(carry(n, flows, word, 6) == (1, True), 'the relay: the token from o_2')
    require(carry(n, flows, word[:1], 6) == (2, True) and 2 != f1[0],
            'the relay: at its middle letter the token from o_2 is not at c_1')
    require(carry(n, flows, word[2:], 0) == (0, True), 'the relay: the token from o_1')
    y = [0, 1, 'S', 1, 0, 'S', 1, 'S']

    def run(k, letters):
        for letter in letters:
            k = swap(n, k) if letter == 'S' else level_map(n, flows[letter], k)
        return k

    for x in range(1, 51):
        require(run((1, x, 1, 0, 0, 1, 1, 0), y) == (1, x + 2, 1, 0, 0, 1, 1, 0), (x, 'the period'))
    zero = tuple([0] * n)
    require(run(zero, y) == (1, 1, 1, 0, 0, 0, 1, 0), 'T_y(0)')
    require(run(zero, y + y) == (1, 1, 1, 0, 0, 1, 1, 0), 'T_yy(0)')
    levels = []
    k = zero
    for _ in range(6):
        k = run(k, y)
        levels.append(k[1])
    require(levels == [1, 1, 3, 5, 7, 9], ('levels at the slot 1', levels))
    jumps = follow_tokens(n, flows, y * 6)
    second = [(t, at_e, at_c) for l, t, at_e, at_c in jumps if l == 1]
    require(all(at_c < at_e for t, at_e, at_c in second), 'a jump of f_2 received by a younger token')
    steady = [(t // 8, t % 8, at_e - 8 * (t // 8), at_c - 8 * (t // 8)) for t, at_e, at_c in second
              if t >= 16]
    require(steady and all(item[1:] == (1, -4, -10) for item in steady),
            ('the jumps of f_2 in the laps 3 to 6', steady))
    per_lap = [sum(1 for l, t, a, b in jumps if t // 8 == i) for i in range(6)]
    require(per_lap[2:] == [2, 2, 2, 2], ('jumps per lap', per_lap))
    print('relays do not decide sums: f_1 and f_2 agree with their terms and printed maps; '
          'alone, each satisfies (H) with L = 1, with e outside its live set {0, 4} and {1, 2, 5, '
          '6}; the relay graph of f_1 + f_2 + S is {f_2 -> f_1}, with the relay S f_1 S f_2 S, and '
          'its token graph has a cycle with an edge of weight 1; y = f_1 f_2 S f_2 f_1 S f_2 S '
          'takes (1, x, 1, 0, 0, 1, 1, 0) to (1, x + 2, 1, 0, 0, 1, 1, 0) for x = 1 to 50, and 0 '
          'to (1, 1, 1, 0, 0, 0, 1, 0) and then (1, 1, 1, 0, 0, 1, 1, 0); the levels at the slot '
          '1 after 1 to 6 laps are %s; in y^6 every jump of f_2 is received by a token made '
          'before the token that makes it, and from the lap 3 on each lap has 2 jumps, and the '
          'jump of f_2 at its second letter is made by a token made at the fifth letter of the '
          'lap before and received by one made at the seventh letter of the lap two before'
          % ', '.join(map(str, levels)))


def main():
    rng = random.Random(2026)
    depth_two(rng)
    depth_three(rng)
    registers()
    commuting_two()
    commuting_three(rng)
    commuting_registers()
    decided(rng)
    dead_lane(rng)
    sums(rng)
    print('all comparisons agree')


if __name__ == '__main__':
    main()
