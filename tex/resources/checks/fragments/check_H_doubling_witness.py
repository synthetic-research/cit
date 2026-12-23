"""Doubling machines: levels 7 and 9 at depth 2, the level graph, and a pop at
exponential level (Section 7).

A doubling machine of depth r has n = 2^r slots, numbered 0 to n - 1, and
the swap S moves the slot s to s + n/2 modulo n. A machine flow is given by
its slots: on the left a variable ('var', v) or a pair of variables
('pair', v, w); on the right a variable ('var', v) or a double ('dbl', v).

The script
- checks that each flow is a machine flow (the variables of different
  slots of the right argument lie in different components of the graph
  that joins each slot of the left argument to its variables);
- computes the level map T_f(k) of Lemma "Levels" from the pieces, and the
  set V of the level vectors T_w(0) by a breadth-first search;
- builds the token graph G(P) of Theorem "Doubling machines" for machines
  without halving slots, and compares its verdict and 1 plus the largest
  weight of its walks with the search;
- builds the level graph Pi(P) of Theorem "Doubling machines with halving":
  the vertices (k, s) for k in V, an edge for each arrow s -> j open at k,
  with its surplus, and the edges of S; checks Lemma "Surplus" on every edge;
  and reads the theorem's verdict: the levels are bounded and no cycle of
  Pi(P) passes through an edge of positive surplus;
- unifies the matchings of closed words directly (union-find with an
  occurs check): when the verdict is a failure, the word of a cycle of
  Pi(P) through an edge of positive surplus must not unify; when it is (H),
  every closed word of at most four letters must unify, with arguments of
  height at most r + (L + 1)(n |V| + 2);
- among the random machines that meet the criterion, counts those with a
  halving slot (none at depth 1, by Proposition "Halving slots"(1)) and
  those whose arrow graph Delta(P) has a cycle of negative weight; and,
  by Theorem "Doubling machines without negative cycles", checks that no
  random machine whose arrow graph has no cycle of negative weight has
  bounded levels and fails the criterion.

Machines: the depth-2 witnesses A + B + C + S of Example "A level 7 at
depth 2" and f_0 + ... + f_4 + S of Example "A level 9 at depth 2" (their
printed maps and words are followed step by step), the flow g of
Example "Halving", the flow C_2 of Proposition "Halving slots"(3), the
counter Q_r and the machine Q_r + pop of Example "A pop at exponential
level" at depths 2 and 3, and random machines with halving slots at depths
1 and 2 (fixed seeds). For the counter, the script checks the printed maps
of its flows against Lemma "Levels" on small vectors; that pop has the
halving slot 0 and the arrow 0 -> 0 of weight -1, so that the arrow graph
has a cycle of negative weight, while Q_r has no halving slot; that the
vectors T_w(0) of Q_r and of Q_r + pop are finitely many, with the largest
level 2^(n-2) - 1 for both and levels at most 1 at the bits, and that
T_pop <= T_count0 at each of them; G(P) for Q_r; the verdict of Pi(P) for
Q_r + pop; and the word of the example that reaches the vector with
2^(n-2) - 2 at the slot 0 and 1 at the bit b_0, where the arrow 0 -> 0 of
pop is open.

Standard library only; a mismatch raises an exception.
"""

import random
from collections import deque


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def g(a, b):
    return max(a, b + 1) if a >= 1 else 1


class Flow:
    def __init__(self, name, n, left, right):
        require(len(left) == n and len(right) == n, (name, 'wrong number of slots'))
        self.name = name
        self.n = n
        self.left = [tuple(s) for s in left]
        self.right = [tuple(s) for s in right]
        self.pr = [1 if s[0] == 'pair' else 0 for s in self.left]
        self.dbl = [1 if s[0] == 'dbl' else 0 for s in self.right]
        self.left_vars = {v for s in self.left for v in s[1:]}
        find = self.joined(set(range(n)))
        roots = [find(s[1]) for s in self.right]
        require(len(set(roots)) == n, (name, 'two slots of the right argument in one component'))
        pair_vars = {v for s in self.left if s[0] == 'pair' for v in s[1:]}
        self.halving = [j for j, s in enumerate(self.right)
                        if s[0] == 'var' and s[1] in pair_vars]
        # the arrow map: the slot j whose variable lies in the component of s
        self.arrow = {}
        for s in range(n):
            root = find(self.left[s][1])
            js = [j for j in range(n) if self.right[j][1] in self.left_vars
                  and find(self.right[j][1]) == root]
            require(len(js) <= 1, (name, 'arrow map not a partial map'))
            if js:
                self.arrow[s] = js[0]

    def joined(self, active, extra=None):
        """Union-find on variables, joined by the pair slots in active and
        by the slot extra."""
        parent = {}

        def find(v):
            parent.setdefault(v, v)
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for s in range(self.n):
            slot = self.left[s]
            if slot[0] == 'pair' and (s in active or s == extra):
                a, b = find(slot[1]), find(slot[2])
                if a != b:
                    parent[a] = b
        return find

    def level_map(self, k):
        active = {s for s in range(self.n) if k[s] >= 1}
        find = self.joined(active)
        value = {}
        for s in range(self.n):
            slot = self.left[s]
            if slot[0] == 'pair' and s not in active:
                continue
            root = find(slot[1])
            value[root] = max(value.get(root, 0), k[s] - self.pr[s])
        return tuple(self.dbl[j] + value.get(find(self.right[j][1]), 0)
                     for j in range(self.n))

    def is_open(self, s, j, k):
        """The arrow s -> j is open at k: a path from s to v_j through no
        pair slot other than s with level 0."""
        if self.arrow.get(s) != j:
            return False
        active = {t for t in range(self.n) if k[t] >= 1}
        find = self.joined(active, extra=s)
        return find(self.left[s][1]) == find(self.right[j][1])

    # token graph data (machines without halving slots)
    def move_targets(self):
        where = {s[1]: j for j, s in enumerate(self.right) if s[0] == 'var'}
        return {s: where[slot[1]] for s, slot in enumerate(self.left)
                if slot[0] == 'var' and slot[1] in where}

    def phi(self, omega):
        moves = self.move_targets()
        return frozenset(j for j in range(self.n) if self.dbl[j]) | \
            frozenset(j for s, j in moves.items() if s in omega)

    def token_edges(self, omega):
        moves = self.move_targets()
        new = self.phi(omega)
        find = self.joined(omega)
        out = {}
        for s in omega:
            if s in moves:
                out[s] = [((new, moves[s]), 0)]
                continue
            root = find(self.left[s][1])
            out[s] = [((new, j), 1 - self.pr[s]) for j in range(self.n)
                      if self.dbl[j] and find(self.right[j][1]) == root]
        return out


class Machine:
    def __init__(self, name, r, flows):
        self.name = name
        self.r = r
        self.n = 2 ** r
        self.m = self.n // 2
        self.flows = [Flow(fname, self.n, left, right) for fname, left, right in flows]
        self.by_name = {f.name: f for f in self.flows}
        self.letters = [f.name for f in self.flows] + ['S']

    def swap(self, k):
        return tuple(k[(s + self.m) % self.n] for s in range(self.n))

    def apply(self, letter, k):
        return self.swap(k) if letter == 'S' else self.by_name[letter].level_map(k)

    def orbit(self, cap):
        """The vectors T_w(0), with a word for each; None when a level
        exceeds cap."""
        zero = tuple([0] * self.n)
        word = {zero: ()}
        queue = deque([zero])
        while queue:
            k = queue.popleft()
            for letter in self.letters:
                k2 = self.apply(letter, k)
                if max(k2) > cap:
                    return None
                if k2 not in word:
                    word[k2] = word[k] + (letter,)
                    queue.append(k2)
        return word


def components(adj):
    """Tarjan's algorithm, iterative; adj[v] is a list of (u, ...)."""
    count = len(adj)
    num = [-1] * count
    low = [0] * count
    comp = [-1] * count
    stack, on = [], [False] * count
    order = []
    counter = 0
    for root in range(count):
        if num[root] != -1:
            continue
        work = [(root, 0)]
        num[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on[root] = True
        while work:
            v, i = work.pop()
            if i < len(adj[v]):
                work.append((v, i + 1))
                u = adj[v][i][0]
                if num[u] == -1:
                    num[u] = low[u] = counter
                    counter += 1
                    stack.append(u)
                    on[u] = True
                    work.append((u, 0))
                elif on[u]:
                    low[v] = min(low[v], num[u])
            else:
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
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[v])
    return comp, order


def token_graph(machine):
    """G(P): (has a cycle with an edge of weight 1, 1 + largest weight of a
    walk, or 0 without vertices)."""
    empty = frozenset()
    sets = {empty}
    queue = deque([empty])
    while queue:
        omega = queue.popleft()
        nexts = [f.phi(omega) for f in machine.flows]
        nexts.append(frozenset((s + machine.m) % machine.n for s in omega))
        for o2 in nexts:
            if o2 not in sets:
                sets.add(o2)
                queue.append(o2)
    vertices = sorted(((omega, s) for omega in sets for s in omega),
                      key=lambda x: (sorted(x[0]), x[1]))
    index = {v: i for i, v in enumerate(vertices)}
    adj = [[] for _ in vertices]
    for omega in sets:
        edges = [f.token_edges(omega) for f in machine.flows]
        swapped = frozenset((t + machine.m) % machine.n for t in omega)
        for s in omega:
            i = index[(omega, s)]
            for per_flow in edges:
                for target, w in per_flow[s]:
                    adj[i].append((index[target], w))
            adj[i].append((index[(swapped, (s + machine.m) % machine.n)], 0))
    comp, order = components(adj)
    if any(w == 1 and comp[v] == comp[u] for v in range(len(adj)) for u, w in adj[v]):
        return True, None
    best = [0] * len(order)
    for ci, members in enumerate(order):
        for v in members:
            for u, w in adj[v]:
                if comp[u] != ci:
                    best[ci] = max(best[ci], w + best[comp[u]])
    return False, (1 + max(best)) if vertices else 0


def level_graph(machine, vectors):
    """Pi(P) on the vectors V: returns (a word of a cycle through an edge of
    positive surplus, or None; the number of edges). Checks Lemma "Surplus"."""
    n = machine.n
    verts = [(k, s) for k in sorted(vectors) for s in range(n)]
    index = {v: i for i, v in enumerate(verts)}
    adj = [[] for _ in verts]
    edges = 0
    for k in vectors:
        for f in machine.flows:
            k2 = f.level_map(k)
            require(k2 in vectors, (machine.name, 'V not closed'))
            for s, j in f.arrow.items():
                if not f.is_open(s, j, k):
                    continue
                surplus = k2[j] - (k[s] - f.pr[s] + f.dbl[j])
                require(surplus >= 0, (machine.name, f.name, k, s, 'negative surplus'))
                if f.pr[s] and k[s] == 0:
                    require(surplus >= 1, (machine.name, f.name, k, s, 'surplus 0 from an empty pair slot'))
                adj[index[(k, s)]].append((index[(k2, j)], surplus, f.name))
                edges += 1
        k2 = machine.swap(k)
        for s in range(n):
            adj[index[(k, s)]].append((index[(k2, (s + machine.m) % n)], 0, 'S'))
            edges += 1
    comp, _ = components(adj)
    for v in range(len(adj)):
        for u, surplus, letter in adj[v]:
            if surplus >= 1 and comp[u] == comp[v]:
                # a path from u back to v inside the component
                back = {u: None}
                queue = deque([u])
                while queue and v not in back:
                    x = queue.popleft()
                    for y, _, lt in adj[x]:
                        if comp[y] == comp[v] and y not in back:
                            back[y] = (x, lt)
                            queue.append(y)
                letters = []
                x = v
                while back[x] is not None:
                    x, lt = back[x]
                    letters.append(lt)
                return [letter] + letters[::-1], edges
    return None, edges


class Unifier:
    """Union-find on term nodes: a node is a variable or a pair; no symbols
    occur, so only the occurs check can fail."""

    def __init__(self):
        self.parent = []
        self.kids = []

    def var(self):
        self.parent.append(len(self.parent))
        self.kids.append(None)
        return len(self.parent) - 1

    def pair(self, a, b):
        self.parent.append(len(self.parent))
        self.kids.append((a, b))
        return len(self.parent) - 1

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a, b):
        stack = [(a, b)]
        while stack:
            x, y = stack.pop()
            x, y = self.find(x), self.find(y)
            if x == y:
                continue
            kx, ky = self.kids[x], self.kids[y]
            if kx is None:
                self.parent[x] = y
            elif ky is None:
                self.parent[y] = x
            else:
                self.parent[x] = y
                stack.append((kx[0], ky[0]))
                stack.append((kx[1], ky[1]))

    def heights(self, nodes):
        """Heights of the classes of nodes, variables at 0; None on a cycle."""
        height = {}
        state = {}
        for start in nodes:
            root = self.find(start)
            if root in height:
                continue
            work = [(root, False)]
            while work:
                x, done = work.pop()
                if done:
                    kids = self.kids[x]
                    height[x] = 0 if kids is None else 1 + max(
                        height[self.find(kids[0])], height[self.find(kids[1])])
                    state[x] = 2
                    continue
                if state.get(x) == 2:
                    continue
                if state.get(x) == 1:
                    return None
                state[x] = 1
                work.append((x, True))
                kids = self.kids[x]
                if kids is not None:
                    for c in (self.find(kids[0]), self.find(kids[1])):
                        if state.get(c) == 1:
                            return None
                        if state.get(c) != 2:
                            work.append((c, False))
        return [height[self.find(x)] for x in nodes]


def cycle_height(machine, word):
    """The matching of the word closed into a cycle: None when it is not
    solvable, else the largest height of an argument under its principal
    unifier, with the variables sent to nil."""
    u = Unifier()
    args = []
    for letter in word:
        if letter == 'S':
            x, y = u.var(), u.var()
            args.append((u.pair(x, y), u.pair(y, x)))
            continue
        f = machine.by_name[letter]
        names = {}

        def var(v):
            if v not in names:
                names[v] = u.var()
            return names[v]

        def slot(spec):
            if spec[0] == 'var':
                return var(spec[1])
            if spec[0] == 'pair':
                return u.pair(var(spec[1]), var(spec[2]))
            return u.pair(var(spec[1]), var(spec[1]))

        def full(slots):
            level = [slot(s) for s in slots]
            while len(level) > 1:
                level = [u.pair(level[i], level[i + 1]) for i in range(0, len(level), 2)]
            return level[0]

        args.append((full(f.left), full(f.right)))
    for i in range(len(args)):
        u.union(args[i][1], args[(i + 1) % len(args)][0])
    hs = u.heights([a for pair in args for a in pair])
    return None if hs is None else max(hs)


def theorem_h(machine, cap, max_letters):
    """Theorem "Doubling machines with halving" against unification."""
    orbit = machine.orbit(cap)
    if orbit is None:
        return 'unbounded', None
    vectors = set(orbit)
    word, edges = level_graph(machine, vectors)
    if word is not None:
        require(cycle_height(machine, word) is None,
                (machine.name, word, 'a cycle of Pi(P) with positive surplus, but the word unifies'))
        return 'fails', word
    L = max(max(k) for k in vectors)
    D = machine.r + (L + 1) * (machine.n * len(vectors) + 2)
    words = [()]
    for _ in range(max_letters):
        words = [w + (a,) for w in words for a in machine.letters]
        for w in words:
            if all(a == 'S' for a in w):
                continue
            h = cycle_height(machine, w)
            require(h is not None, (machine.name, w, 'Pi(P) gives (H), but the word does not unify'))
            require(h <= D, (machine.name, w, h, D, 'height above the bound of the theorem'))
    return 'holds', (L, len(vectors), D)


def witness():
    """Example "A level 7 at depth 2"."""
    A = ('A', [('var', 'x'), ('var', 'y'), ('var', "x'"), ('var', 'y')],
         [('dbl', 'y'), ('dbl', 'w'), ('dbl', "w'"), ('dbl', "w''")])
    B = ('B', [('pair', 'y', "y'"), ('var', 'u'), ('var', 'y'), ('var', 'v')],
         [('var', 'w'), ('var', 'v'), ('dbl', "y'"), ('var', 'u')])
    C = ('C', [('var', 'x'), ('var', 'u'), ('var', "y'"), ('pair', 'y', "y'")],
         [('dbl', 'w'), ('var', 'u'), ('dbl', 'y'), ('var', "w'")])
    P = Machine('A + B + C + S', 2, [A, B, C])
    for f in P.flows:
        require(not f.halving, (f.name, 'a halving slot'))
    printed = {
        'A': lambda k: (1 + max(k[1], k[3]), 1, 1, 1),
        'B': lambda k: (0, k[3], g(k[0], k[2]), k[1]),
        'C': lambda k: (1, k[1], g(k[3], k[2]), 0),
    }
    orbit = P.orbit(64)
    require(orbit is not None, 'witness: levels above 64')
    for k in orbit:
        for name, fmap in printed.items():
            require(P.by_name[name].level_map(k) == fmap(k), (name, k, 'printed map differs'))
    word = ['A', 'A', 'S', 'B', 'C', 'B', 'C', 'B']
    expected = [(1, 1, 1, 1), (2, 1, 1, 1), (1, 1, 2, 1), (0, 1, 3, 1),
                (1, 1, 4, 0), (0, 0, 5, 1), (1, 0, 6, 0), (0, 0, 7, 0)]
    k = (0, 0, 0, 0)
    for letter, e in zip(word, expected):
        k = P.apply(letter, k)
        require(k == e, (letter, k, e, 'trace differs'))
    L = max(max(k) for k in orbit)
    require(L == 7, ('witness: largest level', L))
    bad, value = token_graph(P)
    require(not bad and value == 7, ('witness: G(P)', bad, value))
    verdict, data = theorem_h(P, 64, 4)
    require(verdict == 'holds' and data[0] == 7, ('witness: level graph', verdict, data))
    print('witness A + B + C + S: no halving slot; the printed maps agree with Lemma "Levels" '
          'on every vector T_w(0); the word A A S B C B C B gives the eight printed vectors; '
          'the vectors T_w(0) are finitely many, with largest level L = 7; G(P) has no cycle '
          'through an edge of weight 1, and 1 plus its largest walk weight is 7; Pi(P) agrees, '
          'and every closed word of at most 4 letters unifies within the height of the theorem')


def witness_nine():
    """Example "A level 9 at depth 2"."""
    f0 = ('f0', [('pair', 'y1', 'y0'), ('var', 'y0'), ('var', 'y3'), ('var', 'y4')],
          [('dbl', 'w'), ('var', 'y3'), ('var', "w'"), ('dbl', 'y1')])
    f1 = ('f1', [('var', 'y5'), ('var', 'y0'), ('var', 'y3'), ('pair', 'y1', 'y0')],
          [('var', 'y3'), ('dbl', 'y1'), ('var', 'y5'), ('var', 'w')])
    f2 = ('f2', [('pair', 'y3', 'y1'), ('var', 'y0'), ('var', 'y1'), ('var', 'y6')],
          [('var', 'w'), ('dbl', 'y2'), ('dbl', 'y3'), ('dbl', "w'")])
    f3 = ('f3', [('var', 'y4'), ('pair', 'y2', 'y3'), ('var', 'y7'), ('pair', 'y6', 'y3')],
          [('dbl', 'w'), ('dbl', "w'"), ('dbl', 'y1'), ('dbl', 'y7')])
    f4 = ('f4', [('pair', 'y4', 'y0'), ('var', 'y5'), ('pair', 'y6', 'y2'), ('var', 'y4')],
          [('var', 'w'), ('dbl', 'y0'), ('var', "w'"), ('dbl', 'y3')])
    P = Machine('f0 + f1 + f2 + f3 + f4 + S', 2, [f0, f1, f2, f3, f4])
    for f in P.flows:
        require(not f.halving, (f.name, 'a halving slot'))
    require(not negative_cycle(P), 'f0 + ... + f4 + S: a cycle of negative weight')
    printed = {
        'f0': lambda k: (1, k[2], 0, g(k[0], k[1])),
        'f1': lambda k: (k[2], g(k[3], k[1]), k[0], 0),
        'f2': lambda k: (0, 1, g(k[0], k[2]), 1),
        'f3': lambda k: (1, 1, 1, k[2] + 1),
        'f4': lambda k: (0, g(k[0], k[3]), 0, 1),
    }
    for k in [(a, b, c, d) for a in range(6) for b in range(6) for c in range(6) for d in range(6)]:
        for name, fmap in printed.items():
            require(P.by_name[name].level_map(k) == fmap(k), (name, k, 'printed map differs'))
    orbit = P.orbit(64)
    require(orbit is not None, 'witness nine: levels above 64')
    word = ['f3', 'f2', 'f3', 'S', 'f1', 'f0', 'S', 'f1', 'f0', 'f4', 'f1']
    expected = [(1, 1, 1, 1), (0, 1, 2, 1), (1, 1, 1, 3), (1, 3, 1, 1), (1, 4, 1, 0),
                (1, 1, 0, 5), (0, 5, 1, 1), (1, 6, 0, 0), (1, 0, 0, 7), (0, 8, 0, 1),
                (0, 9, 0, 0)]
    k = (0, 0, 0, 0)
    for letter, e in zip(word, expected):
        k = P.apply(letter, k)
        require(k == e, (letter, k, e, 'trace differs'))
    L = max(max(k) for k in orbit)
    require(L == 9 and len(orbit) == 95, ('witness nine: largest level and vectors', L, len(orbit)))
    bad, value = token_graph(P)
    require(not bad and value == 9, ('witness nine: G(P)', bad, value))
    verdict, data = theorem_h(P, 64, 4)
    require(verdict == 'holds' and data[0] == 9, ('witness nine: level graph', verdict, data))
    print('witness f0 + f1 + f2 + f3 + f4 + S: no halving slot, and no cycle of negative weight '
          'in the arrow graph; the printed maps agree with Lemma "Levels" on [0, 5]^4; the word '
          'f3 f2 f3 S f1 f0 S f1 f0 f4 f1 gives the eleven printed vectors; the vectors T_w(0) '
          'are finitely many, %d with the zero vector, with largest level L = 9; G(P) has no '
          'cycle through an edge of weight 1, and 1 plus its largest walk weight is 9; Pi(P) '
          'agrees, and every closed word of at most 4 letters unifies within the height of the '
          'theorem' % len(orbit))


def controls():
    g_flow = ('g', [('pair', 'u', 'w'), ('var', 'y')], [('var', 'u'), ('var', 'y')])
    P = Machine('g + S', 1, [g_flow])
    require(P.flows[0].halving == [0], 'g: halving slot')
    verdict, word = theorem_h(P, 64, 4)
    require(verdict == 'fails' and word == ['g'], ('g + S', verdict, word))
    print('Example "Halving", g + S: levels all 0; Pi(P) has a loop of surplus 1 at the arrow '
          '0 -> 0, and the cycle of the word g does not unify')
    # C_2: left (a_s, x_s) at the slots s < m = 2, variables at 2 and 3;
    # right x_0 at the slot 1, new variables elsewhere
    c2 = ('C', [('pair', 'a0', 'x0'), ('pair', 'a1', 'x1'), ('var', 'p'), ('var', 'q')],
          [('var', 'w0'), ('var', 'x0'), ('var', 'w2'), ('var', 'w3')])
    P = Machine('C_2 + S', 2, [c2])
    verdict, data = theorem_h(P, 64, 4)
    require(verdict == 'holds' and data[0] == 0, ('C_2 + S', verdict, data))
    print('Proposition "Halving slots"(3), C_2 + S: levels all 0; Pi(P) gives (H), and every '
          'closed word of at most 4 letters unifies within the height of the theorem')


def negative_cycle(machine):
    """The arrow graph Delta(P) has a cycle of negative weight (Bellman-Ford
    from a virtual source)."""
    n = machine.n
    edges = [(s, (s + machine.m) % n, 0) for s in range(n)]
    for f in machine.flows:
        for s, j in f.arrow.items():
            edges.append((s, j, f.dbl[j] - f.pr[s]))
    dist = [0] * n
    for _ in range(n):
        for a, b, w in edges:
            if dist[a] + w < dist[b]:
                dist[b] = dist[a] + w
    return any(dist[a] + w < dist[b] for a, b, w in edges)


def random_flow(rng, name, n):
    while True:
        pool = ['v%d' % i for i in range(n + 1)]
        left = []
        for s in range(n):
            if rng.random() < 0.5:
                left.append(('pair', rng.choice(pool), rng.choice(pool)))
            else:
                left.append(('var', rng.choice(pool)))
        right = []
        for j in range(n):
            v = rng.choice(pool + ['new%d' % j])
            right.append(('dbl', v) if rng.random() < 0.4 else ('var', v))
        try:
            Flow(name, n, left, right)
        except AssertionError:
            continue
        return (name, left, right)


def random_tests(r, seed, count, cap, max_letters):
    rng = random.Random(seed)
    tally = {'unbounded': 0, 'fails': 0, 'holds': 0}
    halving = 0
    holds_halving = 0
    holds_negative = 0
    in_n = 0
    in_n_holds = 0
    for i in range(count):
        p = rng.choice([1, 2])
        flows = [random_flow(rng, 'f%d' % t, 2 ** r) for t in range(p)]
        P = Machine('random %d/%d' % (seed, i), r, flows)
        if any(f.halving for f in P.flows):
            halving += 1
        verdict, _ = theorem_h(P, cap, max_letters)
        tally[verdict] += 1
        if not negative_cycle(P):
            in_n += 1
            require(verdict != 'fails', (P.name, 'no cycle of negative weight and bounded '
                                         'levels, but the criterion fails'))
            if verdict == 'holds':
                in_n_holds += 1
        if verdict == 'holds' and any(f.halving for f in P.flows):
            require(r >= 2, (P.name, 'a halving slot at depth 1 under (H)'))
            holds_halving += 1
            if negative_cycle(P):
                holds_negative += 1
    print('random machines at depth %d (seed %d): %d machines, %d with a halving slot; '
          '%d with a level above %d (skipped); %d fail, each with a cycle of Pi(P) whose word '
          'does not unify; %d satisfy the criterion, %d of them with a halving slot and %d with '
          'a cycle of negative weight in the arrow graph, and every closed word of at most %d '
          'letters unifies within the height of the theorem; %d machines have no cycle of '
          'negative weight in the arrow graph, and none of them fails: %d satisfy the criterion '
          'and the others reach a level above %d'
          % (r, seed, count, halving, tally['unbounded'], cap, tally['fails'],
             tally['holds'], holds_halving, holds_negative, max_letters, in_n, in_n_holds, cap))


def counter_flows(r, with_pop):
    """The flows fill, count_0, ..., count_{n-3} (and pop) of the counter."""
    n, m = 2 ** r, 2 ** (r - 1)
    bits = [s for s in range(n) if s not in (0, m)]
    flows = []
    left = [('var', 'a%d' % s) for s in range(n)]
    right = [('var', 'z0') if s == 0 else ('var', 'zm') if s == m else ('dbl', 'd%d' % s)
             for s in range(n)]
    flows.append(('fill', left, right))
    for i, bi in enumerate(bits):
        left, right = [None] * n, [None] * n
        left[0], left[bi], right[0] = ('var', 'y'), ('pair', 'y', "y'"), ('dbl', "y'")
        for j, bj in enumerate(bits):
            if j > i:
                left[bj] = right[bj] = ('var', 'k%d' % j)
            elif j < i:
                left[bj], right[bj] = ('var', 'x%d' % j), ('dbl', 'd%d' % j)
        right[bi] = ('var', 'nb')
        left[m], right[m] = ('var', 'xm'), ('var', 'nm')
        flows.append(('count%d' % i, left, right))
    if with_pop:
        left, right = [None] * n, [None] * n
        left[0], left[bits[0]], right[0] = ('pair', 'u', 'w'), ('pair', 'u', 'x'), ('var', 'x')
        for j, bj in enumerate(bits):
            if j > 0:
                left[bj] = right[bj] = ('var', 'k%d' % j)
        right[bits[0]] = ('var', 'nb')
        left[m], right[m] = ('var', 'xm'), ('var', 'nm')
        flows.append(('pop', left, right))
    return flows, bits


def counter():
    """Example "A pop at exponential level", at depths 2 and 3."""
    for r, cap, letters in ((2, 12, 4), (3, 70, 3)):
        n, m = 2 ** r, 2 ** (r - 1)
        top = 2 ** (n - 2) - 1
        flows, bits = counter_flows(r, False)
        Q = Machine('Q_%d' % r, r, flows)
        QP = Machine('Q_%d + pop' % r, r, counter_flows(r, True)[0])
        pop, count0 = QP.by_name['pop'], QP.by_name['count0']
        # the printed maps
        grid = [()]
        for _ in range(n):
            grid = [k + (a,) for k in grid for a in range(3 if r == 3 else 4)]
        for k in grid:
            want = [1 if s in bits else 0 for s in range(n)]
            require(QP.by_name['fill'].level_map(k) == tuple(want), ('fill', k))
            for i, bi in enumerate(bits):
                want = [0] * n
                want[0] = g(k[bi], k[0])
                for j, bj in enumerate(bits):
                    want[bj] = k[bj] if j > i else (1 if j < i else 0)
                require(QP.by_name['count%d' % i].level_map(k) == tuple(want), ('count', i, k))
            want = [0] * n
            want[0] = max(0, k[bits[0]] - 1, k[0] - 1) if k[bits[0]] >= 1 else 0
            for j, bj in enumerate(bits):
                if j > 0:
                    want[bj] = k[bj]
            require(pop.level_map(k) == tuple(want), ('pop', k))
        require(pop.halving == [0], ('pop: halving slots', pop.halving))
        require(all(not f.halving for f in Q.flows), 'Q_r: a halving slot')
        require(pop.arrow.get(0) == 0 and pop.dbl[0] - pop.pr[0] == -1, 'pop: the arrow 0 -> 0')
        require(negative_cycle(QP), 'Q_r + pop: no cycle of negative weight')
        orbit_q, orbit_qp = Q.orbit(cap), QP.orbit(cap)
        require(orbit_q is not None and orbit_qp is not None, (r, 'levels above the cap'))
        vq, vqp = set(orbit_q), set(orbit_qp)
        require(max(max(k) for k in vq) == top and max(max(k) for k in vqp) == top,
                (r, 'largest levels', top))
        require(all(k[b] <= 1 for k in vqp for b in bits), (r, 'a bit above 1'))
        for k in vqp:
            require(all(a <= b for a, b in zip(pop.level_map(k), count0.level_map(k))),
                    (r, k, 'T_pop above T_count0'))
        bad, value = token_graph(Q)
        require(not bad and value == top, ('Q_r: G(P)', bad, value))
        verdict, data = theorem_h(QP, cap, letters)
        require(verdict == 'holds' and data[0] == top, ('Q_r + pop: level graph', verdict, data))
        # the word of the example: fill, then the count of the lowest bit at 1
        k = Q.apply('fill', tuple([0] * n))
        for _ in range(top - 1):
            i = min(j for j, bj in enumerate(bits) if k[bj] == 1)
            k = Q.apply('count%d' % i, k)
        want = [0] * n
        want[0], want[bits[0]] = top - 1, 1
        require(k == tuple(want) and k in vq, (r, k, 'the vector of the pop'))
        require(pop.is_open(0, 0, k) and pop.level_map(k)[0] == top - 2, (r, 'the pop'))
        require(Q.apply('count0', k)[0] == top, (r, 'one more count0'))
        print('counter at depth %d: the printed maps agree with Lemma "Levels" on [0, %d]^%d; '
              'pop has the halving slot 0 and the arrow 0 -> 0 of weight -1, so Delta(P) has a '
              'cycle of negative weight, and Q_%d has no halving slot; the vectors T_w(0) are '
              'finitely many for Q_%d and for Q_%d + pop, with largest level 2^(n-2) - 1 = %d for '
              'both, the bits at most 1, and T_pop <= T_count0 at each vector of Q_%d + pop; G(P) '
              'of Q_%d gives (H) and L = %d; Pi(P) gives (H) for Q_%d + pop, and every closed word '
              'of at most %d letters unifies within the height of the theorem; fill and %d letters '
              'count_i, each for the lowest bit at 1, reach the vector with %d at the slot 0 and 1 '
              'at b_0, where the arrow 0 -> 0 of pop is open and lowers the level to %d'
              % (r, 2 if r == 3 else 3, n, r, r, r, top, r, r, top, r, letters, top - 1, top - 1,
                 top - 2))


def main():
    witness()
    witness_nine()
    controls()
    counter()
    random_tests(1, 61, 200, 12, 4)
    random_tests(2, 62, 600, 12, 4)
    print('all comparisons agree')


if __name__ == '__main__':
    main()
