"""Single flows with one check: pairs joined to the check, partial
injections and blocks (Section 7).

A check-and-double flow f of depth r with one check (c, e, o) that drops no
slot is given by c, e, o, the slot new of its new variable and its moves
pi, a bijection from the slots other than c and e onto the slots other than
o and new; its completion pihat sends c to o, e to new and every other slot
s to pi(s). The swap sends s to s + m, modulo n = 2^r, with m = n/2.

From the definitions of Section 7, the script computes
- the live set Lambda (the least set of slots holding o, closed under the
  swap and under pihat at the slots other than e), o'_Lambda and the reduced
  completion pihat_Lambda;
- the ready pairs, by a search back from (e, c) over the pairs of different
  slots, with the moves (x, y) -> (x + m, y + m) and, when x != e and
  y != e, (x, y) -> (pihat(x), pihat(y));
- the set W of the pairs of slots of Lambda reached from (e, c) by these
  moves and their reverses, the orbit Gamma of (e, c) under the group
  G_Lambda, and whether W is the graph of a partial injection;
- whether f is functional, by building the permutation tau that commutes
  with pihat_Lambda and the swap and sends e to c, slot by slot;
- the least partition of Lambda that G_Lambda keeps and that has c and e in
  one block (the components of the graph with the edges of Gamma);
- (H) and the largest level L of f + S from the token graph G(P) of Theorem
  "Doubling machines": its vertices are the pairs (Omega, s) of a token set
  reached from the empty set and a slot s of Omega; f gives an edge of
  weight 0 from (Omega, s) to (Phi_f(Omega), pihat(s)) when s != e, and of
  weight 1 from (Omega, e) to (Phi_f(Omega), o) when c is in Omega, where
  Phi_f(Omega) = {o} + pihat(Omega - {c, e}); S gives an edge of weight 0 to
  (Omega + m, s + m). (H) holds exactly when no cycle has an edge of weight
  1, and then L is 1 plus the largest weight of a walk;
- the vectors T_w(0) of the levels, with T_f(k)_o = g(k_c, k_e),
  T_f(k)_pi(s) = k_s, T_f(k)_new = 0, g(a, b) = max(a, b + 1) for a >= 1 and
  g(0, b) = 1, and T_S moving the level of each slot s to s + m;
- the ready tuples and the lineage starts of Proposition "Lineage starts".
  The letters move a tuple (x_0, ..., x_m) of different slots of Lambda: S
  applies the swap to each member; f applies pihat_Lambda to each member
  when no member is at e, and, when x_0 is at e and x_1 at c, makes a jump:
  it drops x_0 and applies pihat_Lambda to the others. A tuple is ready when
  some word moves it with m jumps, and a lineage start is a ready tuple with
  x_0 = o and no member at o'_Lambda. A tuple of m + 1 members is ready
  exactly when the moves lead it to a tuple (e, c, x_2, ..., x_m) whose jump
  gives a lineage start (o, y_2, ..., y_m) with m members; so the script
  finds the ready tuples with m + 1 members by a search back from these
  tuples, for m = 1, 2, ..., until no lineage start is found.

Flows given by their live set alone (slots with their own pairing into
lanes, a permutation p, and c, e) are placed on the lanes of a depth r by the
construction of Lemma "Prescribed live sets", and the script checks that the
flow built has the live set, o'_Lambda and pihat_Lambda of the lemma.

It checks Proposition "Block systems through the check", Proposition "Ready
pairs that form a partial injection" and parts (1) to (4) and (6) of
Proposition "Lineage starts" on all flows of depth 2 and on all flows of
depth 3 with (c, e, o, new) = (0, 1, 2, 3) or (0, 4, 1, 2), and the claims
of the examples "Ready pairs that do not form a partial injection", "Levels
that grow" and "Outside both cases": for family (2) of "Levels that grow",
the token sets of the proof of L = p letter by letter and the walk of its
last letters; for "Outside both cases", the cycle of three slots, the parity
of pihat_Lambda and the conjugates of that cycle; and the lineage starts of
the three examples, for k = 3, 5 and p = 2, 3, 4 in "Levels that grow".
"""


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def g(a, b):
    return max(a, b + 1) if a >= 1 else 1


# ---------------------------------------------------------------------------
# Flows

def check_flow(n, flow):
    c, e, o, new, pi = flow
    require(c != e and o != new, "slots of the check")
    moved = sorted(pi[s] for s in range(n) if s not in (c, e))
    require(moved == [s for s in range(n) if s not in (o, new)],
            "the moves are one to one onto the other slots")


def completion(n, flow):
    c, e, o, new, pi = flow
    ph = list(pi)
    ph[c] = o
    ph[e] = new
    require(sorted(ph) == list(range(n)), "completion")
    return ph


def bar(n, s):
    return (s + n // 2) % n


def all_flows(n):
    for c in range(n):
        for e in range(n):
            if e == c:
                continue
            for o in range(n):
                for new in range(n):
                    if new != o:
                        yield from flows_at(n, (c, e, o, new))


def flows_at(n, quad):
    c, e, o, new = quad
    sources = [s for s in range(n) if s not in (c, e)]
    targets = [s for s in range(n) if s not in (o, new)]
    for perm in permutations(targets):
        pi = [None] * n
        for s, t in zip(sources, perm):
            pi[s] = t
        yield (c, e, o, new, pi)


def permutations(items):
    if not items:
        yield []
        return
    for i, x in enumerate(items):
        for rest in permutations(items[:i] + items[i + 1:]):
            yield [x] + rest


# ---------------------------------------------------------------------------
# Live set, pairs, functional flows, blocks

def live_data(n, flow):
    """(Lambda, o'_Lambda, pihat_Lambda), or None when c or e is not live."""
    c, e, o, new, pi = flow
    ph = completion(n, flow)
    lam = {o}
    todo = [o]
    while todo:
        x = todo.pop()
        steps = [bar(n, x)]
        if x != e:
            steps.append(ph[x])
        for y in steps:
            if y not in lam:
                lam.add(y)
                todo.append(y)
    if c not in lam or e not in lam:
        return None
    images = {ph[x] for x in lam if x != e}
    require(images <= lam, "pihat keeps Lambda off e")
    rest = sorted(lam - images)
    require(len(rest) == 1, "o'_Lambda")
    ou = rest[0]
    pl = {x: ph[x] for x in lam if x != e}
    pl[e] = ou
    require(sorted(pl.values()) == sorted(lam), "pihat_Lambda is a permutation")
    return lam, ou, pl


def ready_pairs(n, flow):
    """All ready pairs, by a search back from (e, c)."""
    c, e, o, new, pi = flow
    ph = completion(n, flow)
    inv = [0] * n
    for s in range(n):
        inv[ph[s]] = s
    seen = {(e, c)}
    todo = [(e, c)]
    while todo:
        x, y = todo.pop()
        back = [(bar(n, x), bar(n, y))]
        if inv[x] != e and inv[y] != e:
            back.append((inv[x], inv[y]))
        for q in back:
            if q not in seen:
                seen.add(q)
                todo.append(q)
    return seen


def carries(n, flow, word, x, y):
    """The pair that a word carries (x, y) to, or None if it does not spare
    both slots."""
    c, e, o, new, pi = flow
    ph = completion(n, flow)
    for letter in word:
        if letter == "S":
            x, y = bar(n, x), bar(n, y)
        else:
            if x == e or y == e:
                return None
            x, y = ph[x], ph[y]
    return x, y


def pair_sets(n, flow, data):
    """(W, Gamma) for a flow with c and e live."""
    c, e, o, new, pi = flow
    lam, ou, pl = data
    inv = {v: x for x, v in pl.items()}
    seen = {(e, c)}
    todo = [(e, c)]
    while todo:
        x, y = todo.pop()
        steps = [(bar(n, x), bar(n, y))]
        if x != e and y != e:
            steps.append((pl[x], pl[y]))
        if x != ou and y != ou:
            steps.append((inv[x], inv[y]))
        for q in steps:
            require(q[0] != q[1] and q[0] in lam and q[1] in lam, "a pair of Lambda")
            if q not in seen:
                seen.add(q)
                todo.append(q)
    orbit = {(e, c)}
    todo = [(e, c)]
    while todo:
        x, y = todo.pop()
        for q in ((bar(n, x), bar(n, y)), (pl[x], pl[y])):
            if q not in orbit:
                orbit.add(q)
                todo.append(q)
    return seen, orbit


def injective(pairs):
    firsts = [x for x, y in pairs]
    seconds = [y for x, y in pairs]
    return len(set(firsts)) == len(firsts) and len(set(seconds)) == len(seconds)


def tau_of(n, flow, data):
    """The permutation tau of a functional flow, or None."""
    c, e, o, new, pi = flow
    lam, ou, pl = data
    tau = {e: c}
    todo = [e]
    while todo:
        x = todo.pop()
        for hx, ht in ((pl[x], pl[tau[x]]), (bar(n, x), bar(n, tau[x]))):
            if hx in tau:
                if tau[hx] != ht:
                    return None
            else:
                tau[hx] = ht
                todo.append(hx)
    require(set(tau) == lam, "G_Lambda sends e to every slot of Lambda")
    require(sorted(tau.values()) == sorted(lam), "tau is a permutation")
    return tau


def blocks_of(n, data, joined):
    """The least partition of Lambda kept by G_Lambda with the pairs of
    `joined` inside blocks: components of the graph of their orbits."""
    lam, ou, pl = data
    parent = {x: x for x in lam}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    edges = set(joined)
    todo = list(edges)
    while todo:
        x, y = todo.pop()
        for q in ((bar(n, x), bar(n, y)), (pl[x], pl[y])):
            if q not in edges:
                edges.add(q)
                todo.append(q)
    for x, y in edges:
        a, b = find(x), find(y)
        if a != b:
            parent[a] = b
    groups = {}
    for x in lam:
        groups.setdefault(find(x), set()).add(x)
    blocks = [frozenset(b) for b in groups.values()]
    where = {x: b for b in blocks for x in b}
    for h in (pl, {x: bar(n, x) for x in lam}):
        for b in blocks:
            image = frozenset(h[x] for x in b)
            require(image in blocks, "G_Lambda permutes the blocks")
    require(len({len(b) for b in blocks}) == 1, "blocks of one size")
    return blocks, where


# ---------------------------------------------------------------------------
# Ready tuples and lineage starts

def lineage_starts(n, flow, data):
    """(ready, starts, words): ready[m] is the set of the ready tuples with
    m + 1 members, and starts[m] that of the lineage starts with m + 1
    members, for m = 0, 1, ... until starts[m] is empty; words[t] is a word
    that moves the lineage start t with its jumps, read off the search."""
    c, e, o, new, pi = flow
    lam, ou, pl = data
    inv = {v: x for x, v in pl.items()}
    ready = [{(x,) for x in lam}]
    starts = [{(o,)}]
    toward = [{}]
    while starts[-1]:
        nxt = {}
        for t in starts[-1]:
            require(t[0] == o and ou not in t, "a lineage start")
            nxt[(e, c) + tuple(inv[y] for y in t[1:])] = ("jump", t)
        todo = list(nxt)
        while todo:
            t = todo.pop()
            require(len(set(t)) == len(t) and all(x in lam for x in t),
                    "different slots of Lambda")
            back = [("S", tuple(bar(n, x) for x in t))]
            if ou not in t:
                back.append(("f", tuple(inv[x] for x in t)))
            for letter, q in back:
                if q not in nxt:
                    nxt[q] = (letter, t)
                    todo.append(q)
        toward.append(nxt)
        ready.append(set(nxt))
        starts.append({t for t in nxt if t[0] == o and ou not in t})
    words = {}
    for m in range(1, len(starts)):
        for t0 in starts[m]:
            word, t, k = [], t0, m
            while k >= 1:
                letter, t = toward[k][t]
                word.append("f" if letter == "jump" else letter)
                if letter == "jump":
                    k -= 1
            words[t0] = "".join(word)
    return ready, starts, words


def moves_tuple(n, flow, data, word, t):
    """The tuple after the word and the number of its jumps, or None when a
    letter f meets a member at e outside a jump."""
    c, e, o, new, pi = flow
    lam, ou, pl = data
    jumps = 0
    for letter in word:
        if letter == "S":
            t = tuple(bar(n, x) for x in t)
        elif e not in t:
            t = tuple(pl[x] for x in t)
        elif len(t) >= 2 and t[0] == e and t[1] == c:
            t = tuple(pl[x] for x in t[1:])
            jumps += 1
        else:
            return None
    return t, jumps


def lineage_check(n, flow, data, ready_lam, L):
    """Parts (1) to (4) and (6) of Proposition "Lineage starts" for a flow
    with c and e live that satisfies (H) with the largest level L; returns
    (bound of (1), lanes different in every lineage start, numbers of
    lineage starts by members)."""
    c, e, o, new, pi = flow
    lam, ou, pl = data
    ready, starts, words = lineage_starts(n, flow, data)
    require(ready[1] == ready_lam, "ready tuples of two members = ready pairs")
    for m in range(1, len(starts)):
        for t in starts[m]:
            moved = moves_tuple(n, flow, data, words[t], t)
            require(moved is not None and moved[1] == m and len(moved[0]) == 1,
                    "the word of a lineage start makes its jumps")
    for tuples in ready:
        for t in tuples:
            require(all((t[j], t[j + 1]) in ready_lam for j in range(len(t) - 1)),
                    "(2): consecutive members form ready pairs")
    top = max(m for m in range(len(starts)) if starts[m])
    bound = 1 + top
    require(L <= bound, "(1): L <= 1 + the largest m")
    lanes_ok = all(len({min(x, bar(n, x)) for x in t}) == len(t)
                   for tuples in starts for t in tuples)
    if (ou, o) not in ready_lam:
        require(all(bar(n, x) != o for tuples in starts for t in tuples
                    for x in t[1:]), "(4): no member in the lane of o")
        if injective(ready_lam):
            require(lanes_ok, "(3): different lanes")
    if lanes_ok:
        require(2 * L <= len(lam), "(6): L <= |Lambda|/2")
    return bound, lanes_ok, [len(s) for s in starts if s], starts


# ---------------------------------------------------------------------------
# The token graph G(P) and the levels

def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def evaluate(n, flow):
    """(satisfies (H), L, number of token sets) from the token graph."""
    c, e, o, new, pi = flow
    ph = completion(n, flow)
    m = n // 2
    full = (1 << n) - 1
    index = {0: 0}
    sets = [0]
    succ_f, succ_s = [], []
    i = 0
    while i < len(sets):
        mask = sets[i]
        a = 1 << o
        for s in bits(mask):
            if s != c and s != e:
                a |= 1 << ph[s]
        b = ((mask << m) | (mask >> m)) & full
        for y in (a, b):
            if y not in index:
                index[y] = len(sets)
                sets.append(y)
        succ_f.append(index[a])
        succ_s.append(index[b])
        i += 1
    vid = {}
    verts = []
    for i, mask in enumerate(sets):
        for s in bits(mask):
            vid[(i, s)] = len(verts)
            verts.append((i, s))
    adj = []
    for i, s in verts:
        mask = sets[i]
        edges = [(vid[(succ_s[i], bar(n, s))], 0)]
        if s != e:
            edges.append((vid[(succ_f[i], ph[s])], 0))
        elif (mask >> c) & 1:
            edges.append((vid[(succ_f[i], o)], 1))
        adj.append(edges)
    comp, order = tarjan(adj)
    for v, edges in enumerate(adj):
        for u, w in edges:
            if w == 1 and comp[u] == comp[v]:
                return False, None, len(sets)
    best = [0] * len(order)
    for ci, members in enumerate(order):
        top = 0
        for v in members:
            for u, w in adj[v]:
                if comp[u] != ci and w + best[comp[u]] > top:
                    top = w + best[comp[u]]
        best[ci] = top
    return True, 1 + max(best), len(sets)


def tarjan(adj):
    """Strongly connected components, iteratively, in reverse topological
    order."""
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
            if i < len(adj[v]):
                work[-1] = (v, i + 1)
                u = adj[v][i][0]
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


def level_step(n, flow, k, letter):
    c, e, o, new, pi = flow
    if letter == "S":
        return tuple(k[bar(n, s)] for s in range(n))
    out = [0] * n
    for s in range(n):
        if s != c and s != e:
            out[pi[s]] = k[s]
    out[o] = g(k[c], k[e])
    out[new] = 0
    return tuple(out)


def replay(n, flow, word):
    """(level at o at the end, largest level along the word)."""
    k = (0,) * n
    top = 0
    for letter in word:
        k = level_step(n, flow, k, letter)
        top = max(top, max(k))
    return k[flow[2]], top


def vector_search(n, flow, cap):
    """(number of vectors T_w(0), largest level), or None above the cap."""
    start = (0,) * n
    seen = {start}
    todo = [start]
    top = 0
    while todo:
        k = todo.pop()
        for letter in "fS":
            y = level_step(n, flow, k, letter)
            if y not in seen:
                if max(y) > cap:
                    return None
                top = max(top, max(y))
                seen.add(y)
                todo.append(y)
    return len(seen), top


# ---------------------------------------------------------------------------
# Lemma "Prescribed live sets": flows from a live set

def realise(r, shape):
    """Place a live set on the lanes of depth r by the construction of the
    lemma. `shape` = (N, sig, p, c, e) on the names 0..N-1."""
    size, sig, p, c, e = shape
    n = 1 << r
    m = n // 2
    require(r >= 2 and size <= n and size % 2 == 0, "room for the live set")
    require(all(sig[sig[x]] == x and sig[x] != x for x in range(size)), "lanes")
    require(sorted(p) == list(range(size)) and c != e, "p, c, e")
    reach = {p[c]}
    todo = [p[c]]
    while todo:
        x = todo.pop()
        for y in ([sig[x], p[x]] if x != e else [sig[x]]):
            if y not in reach:
                reach.add(y)
                todo.append(y)
    require(len(reach) == size, "every name reached from p(c)")
    place = [None] * size
    lane = 0
    for x in range(size):
        if place[x] is None:
            place[x] = lane
            place[sig[x]] = lane + m
            lane += 1
    live = set(place)
    outside = [s for s in range(n) if s not in live]
    pi = [None] * n
    for x in range(size):
        if x not in (c, e):
            pi[place[x]] = place[p[x]]
    if outside:
        new = outside[0]
        pi[new] = place[p[e]]
        for s in outside[1:]:
            pi[s] = s
    else:
        new = place[p[e]]
    flow = (place[c], place[e], place[p[c]], new, pi)
    check_flow(n, flow)
    data = live_data(n, flow)
    require(data is not None, "c and e live")
    lam, ou, pl = data
    require(lam == live, "the live set is the given set")
    require(ou == place[p[e]], "o'_Lambda = p(e)")
    require(all(pl[place[x]] == place[p[x]] for x in range(size)),
            "pihat_Lambda = p")
    return n, flow, data, place


def cycles_to_perm(size, cycles):
    p = list(range(size))
    for cyc in cycles:
        for i, x in enumerate(cyc):
            p[x] = cyc[(i + 1) % len(cyc)]
    return p


def lanes_to_sig(size, lanes):
    sig = [None] * size
    for x, y in lanes:
        sig[x], sig[y] = y, x
    require(None not in sig, "every name in a lane")
    return sig


def depth_for(size):
    r = 2
    while (1 << r) < size:
        r += 1
    return r


# ---------------------------------------------------------------------------
# The two propositions on many flows

def check_propositions(n, flow, tally):
    check_flow(n, flow)
    data = live_data(n, flow)
    if data is None:
        return
    c, e, o, new, pi = flow
    lam, ou, pl = data
    holds, L, _ = evaluate(n, flow)
    ready = {q for q in ready_pairs(n, flow) if q[0] in lam and q[1] in lam}
    W, orbit = pair_sets(n, flow, data)
    require(ready <= W <= orbit, "ready pairs in W in Gamma")
    tau = tau_of(n, flow, data)
    require((tau is not None) == injective(orbit), "functional = Gamma a function")
    tally["live"] += 1
    # Proposition "Ready pairs that form a partial injection"
    if injective(W):
        tally["injective"] += 1
        require(holds, "(1): a partial injection gives (H)")
        if (ou, o) in W:
            tally["injective with (o', o)"] += 1
            require(tau is not None and W == set(tau.items()), "(2)")
        if tau is None:
            tally["injective, not functional"] += 1
            require(2 * L <= len(lam), "(3): L <= |Lambda|/2")
            delta = dict(ready)
            chain = [o]
            while chain[-1] in delta:
                chain.append(delta[chain[-1]])
                require(len(chain) <= len(lam), "a path from o")
            lanes = {min(x, bar(n, x)) for x in chain}
            require(len(lanes) == len(chain), "(3): different lanes")
    # Proposition "Block systems through the check"
    blocks, where = blocks_of(n, data, [(e, c)])
    b = len(blocks[0])
    if holds:
        require(L <= b - 1, "L <= b - 1")
        home = where[o]
        require(ou in home, "o'_Lambda in the block of o")
        reach = {o}
        todo = [o]
        while todo:
            x = todo.pop()
            for x1, y1 in ready:
                if x1 == x and y1 not in reach:
                    reach.add(y1)
                    todo.append(y1)
        require(reach <= home, "ready chains from o stay in its block")
        if b < len(lam):
            tally["blocks, (H)"] += 1
            if frozenset(bar(n, x) for x in home) != home:
                tally["blocks moved by the swap, (H)"] += 1
                require(all(bar(n, x) not in home for x in home), "lanes")
    if tau is not None:
        tally["functional"] += 1
        orbits, _ = blocks_of(n, data, list(tau.items()))
        order = 1
        x = tau[e]
        while x != e:
            x = tau[x]
            order += 1
        require(all(len(t) == order for t in orbits), "tau-orbits of n_tau slots")
        require(all(any(blk <= t for t in orbits) for blk in blocks),
                "tau-orbits are blocks through the check")
    if holds:
        tally["(H)"] += 1
        tally["largest L"] = max(tally["largest L"], L)
        # Proposition "Lineage starts"
        bound, lanes_ok, counts, starts = lineage_check(n, flow, data, ready, L)
        if bound == L:
            tally["(H), bound of the lineage starts = L"] += 1
        if tau is None and lanes_ok:
            tally["not functional, lineage starts in different lanes"] += 1


def propositions():
    for r, quads in ((2, None), (3, [(0, 1, 2, 3), (0, 4, 1, 2)])):
        n = 1 << r
        tally = {"flows": 0, "live": 0, "(H)": 0, "largest L": 0,
                 "injective": 0, "injective with (o', o)": 0,
                 "injective, not functional": 0, "functional": 0,
                 "blocks, (H)": 0, "blocks moved by the swap, (H)": 0,
                 "(H), bound of the lineage starts = L": 0,
                 "not functional, lineage starts in different lanes": 0}
        source = all_flows(n) if quads is None else (
            flow for quad in quads for flow in flows_at(n, quad))
        for flow in source:
            tally["flows"] += 1
            check_propositions(n, flow, tally)
        print("Depth %d, %s:" % (r, "all flows" if quads is None
                                  else "(c, e, o, new) = (0, 1, 2, 3), (0, 4, 1, 2)"),
              ", ".join("%s %d" % (k, v) for k, v in tally.items()))


# ---------------------------------------------------------------------------
# Example "Ready pairs that do not form a partial injection"

def example_pairs():
    n = 16
    pi = [None] * n
    for s, t in ((2, 1), (3, 0), (4, 7), (5, 4), (6, 5), (7, 6), (8, 13),
                 (9, 14), (10, 10), (11, 15), (12, 12), (13, 8), (14, 9),
                 (15, 11)):
        pi[s] = t
    flow = (0, 1, 2, 3, pi)
    check_flow(n, flow)
    ph = completion(n, flow)
    require(ph == cycles_to_perm(16, [(0, 2, 1, 3), (4, 7, 6, 5), (8, 13),
                                      (9, 14), (11, 15)]), "the completion")
    shape = (16, [bar(16, x) for x in range(16)], ph, 0, 1)
    n2, flow2, data2, place = realise(4, shape)
    require(flow2 == flow and place == list(range(16)), "the lemma builds the flow")
    data = live_data(n, flow)
    lam, ou, pl = data
    require(len(lam) == 16 and ou == 3, "Lambda and o'_Lambda")
    base = [(0, 4), (1, 0), (2, 3), (2, 7), (3, 1), (3, 5), (4, 3), (4, 7),
            (5, 4), (6, 5), (7, 0), (7, 6)]
    expected = set(base) | {(x + 8, y + 8) for x, y in base}
    ready = ready_pairs(n, flow)
    require(ready == expected, "the 24 ready pairs")
    require(all(y not in (2,) for x, y in ready), "no ready pair ends at o")
    require(carries(n, flow, "f", 2, 3) == (1, 0), "(2, 3) by f")
    require(carries(n, flow, "SfSf", 2, 7) == (1, 0), "(2, 7) by S f S f")
    W, orbit = pair_sets(n, flow, data)
    require(not injective(W) and tau_of(n, flow, data) is None, "W, functional")
    copies = [frozenset(range(8)), frozenset(range(8, 16))]
    for h in (pl, {x: bar(n, x) for x in lam}):
        require({frozenset(h[x] for x in b) for b in copies} == set(copies),
                "G_Lambda permutes the copies")
    require(all(bar(n, x) in copies[1] for x in copies[0]), "the swap exchanges them")
    blocks, where = blocks_of(n, data, [(1, 0)])
    holds, L, count = evaluate(n, flow)
    require(holds and L == 3, "(H) and L = 3 by the token graph")
    vectors = vector_search(n, flow, 40)
    require(vectors is not None and vectors[1] == 3, "the vectors T_w(0)")
    bound, lanes_ok, counts, starts = lineage_check(n, flow, data, ready, L)
    require(bound == L and lanes_ok, "lineage starts: different lanes, bound L")
    require(all(x < 8 for tuples in starts for t in tuples for x in t),
            "lineage starts in the half of o")
    print("Example \"Ready pairs that do not form a partial injection\": Lambda"
          " = all 16 slots, o'_Lambda = 3, the 24 ready pairs, none ending at"
          " o = 2; (2, 3) and (2, 7) ready (f, S f S f); |W| = %d, |Gamma| = %d,"
          " W not a partial injection; not functional; the copies are blocks"
          " exchanged by the swap; least blocks through the check: %d of %d"
          " slots; (H), L = 3 (%d token sets; %d vectors T_w(0), largest level"
          " %d); lineage starts with 1, 2, ... members: %s, all in the slots 0"
          " to 7, in different lanes; bound of (1): %d." % (
              len(W), len(orbit), len(blocks), len(blocks[0]), count,
              vectors[0], vectors[1], ", ".join(map(str, counts)), bound))


# ---------------------------------------------------------------------------
# Example "Levels that grow"

def phi_shape(k):
    """u_j = j for 0 <= j <= 2k, v_j = 2k + 1 + (j - 1)/2 for odd j."""
    size = 3 * k + 1

    def v(j):
        return 2 * k + 1 + (j - 1) // 2

    lanes = [(j, j + k + 1) for j in range(0, k, 2)]
    lanes += [(j, v(j)) for j in range(1, 2 * k, 2)]
    p = list(range(size))
    for j in range(2 * k):
        p[j] = j + 1
    p[2 * k] = 0
    cert = {(j, 0 if j == 2 * k else j + 2) for j in range(0, 2 * k + 1, 2)}
    cert |= {(j, j + 2) for j in range(1, 2 * k - 2, 2)}
    cert |= {(v(j), v(j + 2)) for j in range(1, 2 * k - 2, 2)}
    return (size, lanes_to_sig(size, lanes), p, 0, 2 * k), cert


def psi_shape(q):
    """u_x = x for 0 <= x <= 3q + 1, v_t = 3q + 2 + t for 0 <= t < q."""
    size = 4 * q + 2
    top = 3 * q + 2

    def v(t):
        return top + t

    lanes = [(0, 2), (1, v(0)), (3, 4)]
    for t in range(1, q):
        lanes += [(3 * t + 2, 3 * t + 4), (3 * t + 3, v(t))]
    p = list(range(size))
    for x in range(top):
        p[x] = (x + 1) % top
    cert = {(0, 3 * q - 1), (1, 3 * q), (2, 3 * q + 1), (3, 0), (4, 2), (5, 3)}
    cert |= {(x, x - 3) for x in range(7, 3 * q + 2)}
    cert |= {(v(0), v(q - 1))} | {(v(t), v(t - 1)) for t in range(2, q)}
    return (size, lanes_to_sig(size, lanes), p, 0, 3), cert


def phi_word(k):
    return "f" * (2 * k) + "Sf" + ("f" * (k - 2) + "Sf") * ((k - 1) // 2)


def psi_word(q):
    x = "Sf" * (q - 2) + "S"
    return "fff" + (x + "ffff") * (q - 2) + x + "f" * (3 * q - 1)


def family_case(r, shape, cert, word):
    n, flow, data, place = realise(r, shape)
    lam, ou, pl = data
    c, e, o, new, pi = flow
    mapped = {(place[x], place[y]) for x, y in cert}
    ready = {q for q in ready_pairs(n, flow) if q[0] in lam and q[1] in lam}
    W, orbit = pair_sets(n, flow, data)
    require(ready == mapped and W == mapped, "ready pairs = W = the certificate")
    require(injective(mapped), "a partial injection")
    require(all(y != o for x, y in mapped), "no pair ends at o")
    require(tau_of(n, flow, data) is None and not injective(orbit), "not functional")
    delta = dict(mapped)
    chain = [o]
    while chain[-1] in delta:
        chain.append(delta[chain[-1]])
    end, top = replay(n, flow, word)
    return n, flow, len(chain), end, top


def psi_sets(q):
    """The token sets of the proof of L = p in family (2), after each letter
    of f^3 (X f^4)^(p-2) X, on the names of psi_shape (p = q)."""
    v0 = 3 * q + 2

    def U(a, b):
        return {3 * s + 2 for s in range(a, b + 1)}

    def U1(a, b):
        return {3 * s + 4 for s in range(a, b + 1)}

    def T(d):
        return {0, 1, 2, 3, v0} | U(q - d, q - 1)

    def omega(d, j):
        if j <= d:
            return {0, 1, 2, 3, v0} | U(1, j) | U(q - d + j, q - 1)
        if j == d + 1:
            return {1, 2, 3, v0} | U(1, d + 1)
        return {1, 2, v0} | U(j - d - 1, j)

    def s_omega(d, j):
        """The set after the letter S that follows Omega_j."""
        if j + 1 <= d:
            return {0, 1, 2, 4, v0} | U1(1, j) | U1(q - d + j, q - 1)
        if j == d:
            return {0, 1, 2, 4, v0} | U1(1, d)
        if j == d + 1:
            return {0, 1, 4, v0} | U1(1, d + 1)
        return {0, 1, v0} | U1(j - d - 1, j)

    out = [{1}, {1, 2}, {1, 2, 3}]
    if q == 2:
        return out + [{0, 4, v0}]
    out += [{0, 4, v0}, {1, 5, v0}, {1, 7, v0}]
    if q >= 4:
        out.append({1, 2, 8, v0})
        for j in range(2, q - 2):
            out += [{0, 1, 3 * j + 4, v0}, {1, 2, 3 * j + 5, v0}]
        out.append({0, 1, 3 * q - 2, v0})
    out += [{1, 2, 3 * q - 1, v0}, {1, 2, 3, 3 * q, v0},
            {1, 2, 3, 3 * q + 1, v0}, T(0)]
    for d in range(0, q - 2):
        for j in range(0, q - 2):
            out += [s_omega(d, j), omega(d, j + 1)]
        out.append(s_omega(d, q - 2))
        if d <= q - 4:
            third = range(q - d - 2, q)
            out += [{1, 2, v0} | U(q - d - 2, q - 1),
                    {1, 2, 3, v0} | {3 * s + 3 for s in third},
                    {1, 2, 3, v0} | {3 * s + 4 for s in third}, T(d + 1)]
    return out


def psi_tokens(q):
    """The token sets of the word of family (2) on the placed flow, against
    psi_sets, and the walk of its last letters f^(3p-1)."""
    shape, cert = psi_shape(q)
    n, flow, data, place = realise(depth_for(4 * q + 2), shape)
    c, e, o, new, pi = flow
    ph = completion(n, flow)
    word = psi_word(q)
    expected = psi_sets(q)
    head = len(word) - (3 * q - 1)
    require(len(expected) == head and word[head:] == "f" * (3 * q - 1),
            "one set for each letter before f^(3p-1)")
    omega = set()
    sets = []
    for letter in word:
        if letter == "S":
            omega = {bar(n, s) for s in omega}
        else:
            omega = {o} | {ph[s] for s in omega if s not in (c, e)}
        sets.append(omega)
    for i in range(head):
        require(sets[i] == {place[x] for x in expected[i]},
                "the token set after letter %d" % (i + 1))
    before = sets[head - 1]
    v0 = 3 * q + 2
    last = {0, 4, v0} if q == 2 else {0, 1, 4, v0} | {3 * s + 4 for s in range(1, q - 1)}
    require(before == {place[x] for x in last}, "the set before f^(3p-1)")
    require({place[3 * t + 1] for t in range(1, q)} <= before, "tokens at u_(3t+1)")
    for s in range(1, q):
        x = place[3 * (q - s) + 1]
        for _ in range(3 * s + 1):
            require(x != e, "the token does not pass e")
            x = ph[x]
        require(x == c, "the token at u_(3(p-s)+1) reaches c after 3s + 1 letters")
    walk, jumps = o, []
    for i in range(head + 2, len(word)):
        omega = sets[i - 1]
        require(walk in omega, "the walk follows a token")
        if walk == e:
            require(c in omega, "a jump needs a token at c")
            walk = o
            jumps.append(i + 1 - head)
        else:
            walk = ph[walk]
    require(walk == o and jumps == list(range(5, 3 * q, 3)),
            "jumps at the letters 5, 8, ..., 3p - 1 of f^(3p-1), ending at o")
    return len(jumps)


def example_levels():
    out = []
    for k in range(3, 42, 2):
        shape, cert = phi_shape(k)
        word = phi_word(k)
        require(len(word) == 2 * k + 2 + k * (k - 1) // 2, "length of the word")
        n, flow, chain, end, top = family_case(depth_for(3 * k + 1), shape, cert, word)
        require(chain == k, "the path from o has k slots")
        require(end == (k + 3) // 2 and top == (k + 3) // 2, "the word reaches (k + 3)/2")
        if k <= 5:
            for r in sorted({depth_for(3 * k + 1), depth_for(3 * k + 1) + 1}):
                n, flow, data, place = realise(r, shape)
                holds, L, count = evaluate(n, flow)
                require(holds and L == (k + 3) // 2, "exact L of family (1)")
                ready = {q for q in ready_pairs(n, flow)
                         if q[0] in data[0] and q[1] in data[0]}
                bound, lanes_ok, counts, starts = lineage_check(n, flow, data, ready, L)
                require(bound == L and lanes_ok, "lineage starts of family (1)")
                out.append("k = %d at depth %d: (H), L = %d (%d token sets),"
                           " lineage starts with 1, 2, ... members: %s, in"
                           " different lanes, bound of (1): %d"
                           % (k, r, L, count, ", ".join(map(str, counts)), bound))
    print("Example \"Levels that grow\" (1): for k = 3, 5, ..., 41, the live set"
          " has 3k + 1 slots, the ready pairs and W are the certificate, a"
          " partial injection with no pair ending at o, whose path from o has k"
          " slots; f is not functional; the word f^(2k) S f (f^(k-2) S f)^((k-1)/2)"
          " ends with the level (k + 3)/2 at o and never goes above it; by the"
          " token graph, " + "; ".join(out) + ".")
    out = []
    for q in range(2, 41):
        shape, cert = psi_shape(q)
        word = psi_word(q)
        require(len(word) == (q - 2) * (2 * q + 1) + 5 * q - 1, "length of the word of family (2)")
        n, flow, chain, end, top = family_case(depth_for(4 * q + 2), shape, cert, word)
        require(chain == q, "the path from o has p slots")
        require(end == q and top == q, "the word of family (2) reaches p")
        require(psi_tokens(q) == q - 1, "the token sets of the proof and p - 1 jumps")
        if q <= 4:
            holds, L, count = evaluate(n, flow)
            require(holds and L == q, "exact L of family (2)")
            data = live_data(n, flow)
            ready = {x for x in ready_pairs(n, flow)
                     if x[0] in data[0] and x[1] in data[0]}
            bound, lanes_ok, counts, starts = lineage_check(n, flow, data, ready, L)
            require(bound == L and lanes_ok, "lineage starts of family (2)")
            out.append("p = %d at depth %d: (H), L = %d (%d token sets),"
                       " lineage starts with 1, 2, ... members: %s, in"
                       " different lanes, bound of (1): %d"
                       % (q, depth_for(4 * q + 2), L, count,
                          ", ".join(map(str, counts)), bound))
    print("Example \"Levels that grow\" (2): for p = 2, ..., 40, the live set"
          " has 4p + 2 slots, the ready pairs and W are the certificate, a"
          " partial injection with no pair ending at o, whose path from o has p"
          " slots; f is not functional; the word f^3 (X f^4)^(p-2) X f^(3p-1),"
          " with X = (S f)^(p-2) S, ends with the level p at o and never goes"
          " above it; its token sets before f^(3p-1) are those of the proof,"
          " letter by letter, and its last letters move a walk from o with p - 1"
          " jumps, at their letters 5, 8, ..., 3p - 1, back to o; by the token"
          " graph, " + "; ".join(out) + ".")


# ---------------------------------------------------------------------------
# Example "Outside both cases"

def example_outside():
    p = cycles_to_perm(20, [(0, 2, 17, 16, 19, 1, 3), (4, 7, 6, 5), (8, 13),
                            (9, 14), (10, 18), (11, 15)])
    lanes = [(x, x + 8) for x in range(8)] + [(16, 17), (18, 19)]
    shape = (20, lanes_to_sig(20, lanes), p, 0, 1)
    n, flow, data, place = realise(5, shape)
    lam, ou, pl = data
    c, e, o, new, pi = flow
    name = {place[x]: x for x in range(20)}
    sig = shape[1]
    q = [sig[p[p[p[p[p[x]]]]]] for x in range(20)]
    seen, lengths = set(), []
    for x in range(20):
        if x not in seen:
            y, length = x, 0
            while y not in seen:
                seen.add(y)
                y = q[y]
                length += 1
            lengths.append(length)
    require(sorted(lengths) == [3, 4, 13], "cycle type of sigma pihat^5")
    power = list(range(20))
    for _ in range(52):
        power = [q[y] for y in power]
    require(power == cycles_to_perm(20, [(10, 19, 16)]),
            "(sigma pihat^5)^52 is the cycle (10 19 16)")
    seen, cycles = set(), 0
    for x in range(20):
        if x not in seen:
            cycles += 1
            y = x
            while y not in seen:
                seen.add(y)
                y = p[y]
    require(cycles == 7 and (20 - cycles) % 2 == 1, "pihat_Lambda is odd")

    def rotated(t):
        i = t.index(min(t))
        return t[i:] + t[:i]

    conj = {rotated((10, 19, 16))}
    todo = list(conj)
    while todo:
        t = todo.pop()
        for h in (p, sig):
            u = rotated(tuple(h[x] for x in t))
            if u not in conj:
                conj.add(u)
                todo.append(u)
    require(len(conj) == 2 * (20 * 19 * 18 // 6), "every cycle of three slots")
    expected = {(0, 4), (1, 0), (2, 7), (3, 1), (3, 5), (4, 3), (4, 7), (5, 4),
                (6, 5), (7, 0), (7, 6), (8, 12), (9, 8), (10, 15), (11, 9),
                (11, 13), (12, 11), (12, 15), (13, 12), (14, 13), (15, 8),
                (15, 14), (18, 11), (19, 3)}
    ready = {(name[x], name[y]) for x, y in ready_pairs(n, flow)
             if x in lam and y in lam}
    require(ready == expected, "the 24 ready pairs")
    require(all(y != 2 for x, y in ready), "no ready pair ends at o")
    require(carries(n, flow, "ffSfSf", place[3], place[5]) == (e, c), "(3, 5)")
    require(carries(n, flow, "SfSfSfS", place[3], place[1]) == (e, c), "(3, 1)")
    W, orbit = pair_sets(n, flow, data)
    require(not injective(W) and tau_of(n, flow, data) is None, "W, functional")
    for x in lam:
        for y in lam:
            if x < y:
                blocks, where = blocks_of(n, data, [(x, y)])
                require(len(blocks) == 1, "G_Lambda is primitive")
    holds, L, count = evaluate(n, flow)
    require(holds and L == 3, "(H) and L = 3")
    ready_lam = {(x, y) for x, y in ready_pairs(n, flow) if x in lam and y in lam}
    bound, lanes_ok, counts, starts = lineage_check(n, flow, data, ready_lam, L)
    require(bound == L and lanes_ok, "lineage starts: different lanes, bound L")
    require(all(name[x] < 8 for tuples in starts for t in tuples for x in t),
            "lineage starts among u_0, ..., u_7")
    print("Example \"Outside both cases\": placed at depth 5 by the lemma;"
          " sigma pihat^5 has cycles of lengths 3, 4 and 13, and its 52-th power"
          " is the cycle (10 19 16); pihat_Lambda has 7 cycles and is odd; the"
          " conjugates of (10 19 16) under G_Lambda are all %d cycles of three"
          " of the 20 slots; no partition of the 20 slots other than the trivial"
          " ones is kept by G_Lambda; the 24 ready pairs, none ending at o, with"
          " (3, 1) and (3, 5); |W| = %d, not a partial injection; not"
          " functional; (H), L = 3 (%d token sets); lineage starts with 1, 2,"
          " ... members: %s, all among u_0, ..., u_7, in different lanes; bound"
          " of (1): %d." % (len(conj), len(W), count,
                            ", ".join(map(str, counts)), bound))


def main():
    propositions()
    example_pairs()
    example_levels()
    example_outside()
    print("All checks passed.")


main()
