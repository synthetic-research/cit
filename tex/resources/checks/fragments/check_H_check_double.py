"""Check-and-double flows: largest levels, least heights and a reduction (Section 7).

A doubling machine of depth r has n = 2^r slots, numbered 0 to n - 1, and
the swap S moves the slot s to s + n/2 modulo n. A check-and-double flow is
given by its checks (c, e, o) and its moves s -> j: its left argument has
the pair (y, y') at c and y at e, its right argument has (y', y') at o, a
moved slot keeps its variable, the other slots of the left argument hold
variables that do not occur in the right one (dropped), and the other slots
of the right argument hold new variables.

For each machine the script
- checks that every flow is a check-and-double flow;
- computes the set of the level vectors T_w(0) by a breadth-first search,
  with the map of the checks, g(a, b) = max(a, b + 1) for a >= 1 and
  g(0, b) = 1, and compares it on every vector and every flow with the
  level map of Lemma "Levels", computed from the pieces of the terms;
- builds the token graph G(P) of Theorem "Doubling machines" from the
  terms, and compares its verdict (no cycle with an edge of weight 1) and
  1 plus the largest weight of its walks with the search;
- compares the two conditions for the height r + L + 1: some vector T_w(0)
  has the level L at a slot e of a check (Corollary "Check-and-double
  flows"), and a_k(u) = L for a variable u of a pair slot (Theorem
  "Doubling machines"(2));
- unifies the path of a word w f that meets that condition, directly, and
  compares its least height with r + L + 1.
The depth-2 word of Example "Sums of check-and-double flows" is followed
step by step. Controls: the conveyors K_2 and K_3, the example after
the corollary, and the reduction of Theorem "Deciding (H) with checks" on
two pairs of injective automata, one pair with a common word (its levels
grow by k = 2 per round, G(P) has a cycle with an edge of weight 1, and the
cycle of the word does not unify) and one without (bounded levels).

Standard library only; a mismatch raises an exception.
"""

from collections import deque


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def g(a, b):
    return max(a, b + 1) if a >= 1 else 1


class Flow:
    def __init__(self, name, n, checks, moves):
        self.name = name
        self.n = n
        self.checks = list(checks)
        self.moves = dict(moves)
        cs = [c for c, e, o in self.checks]
        es = [e for c, e, o in self.checks]
        os_ = [o for c, e, o in self.checks]
        used = cs + es
        require(len(self.checks) >= 1, (name, 'no check'))
        require(all(0 <= s < n for s in used + os_ + list(self.moves)
                    + list(self.moves.values())), (name, 'slot out of range'))
        require(len(set(used)) == len(used), (name, 'c and e slots not all different'))
        require(len(set(os_)) == len(os_), (name, 'o slots not all different'))
        require(not set(self.moves) & set(used), (name, 'a move from a check slot'))
        targets = list(self.moves.values())
        require(len(set(targets)) == len(targets), (name, 'moves not injective'))
        require(not set(targets) & set(os_), (name, 'a move into a double'))
        # the terms: left slots ('var', v) or ('pair', v, v'), right slots
        # ('var', v) or ('dbl', v)
        left = [None] * n
        right = [None] * n
        for i, (c, e, o) in enumerate(self.checks):
            left[c] = ('pair', 'y%d' % i, "y'%d" % i)
            left[e] = ('var', 'y%d' % i)
            right[o] = ('dbl', "y'%d" % i)
        for s, j in self.moves.items():
            left[s] = ('var', 'x%d' % s)
            right[j] = ('var', 'x%d' % s)
        for s in range(n):
            if left[s] is None:
                left[s] = ('var', 'd%d' % s)
            if right[s] is None:
                right[s] = ('var', 'w%d' % s)
        self.left = left
        self.right = right
        where = {v: j for j, (kind, v) in enumerate(right) if kind == 'var'}
        self.move_targets = {s: where[slot[1]] for s, slot in enumerate(left)
                             if slot[0] == 'var' and slot[1] in where}
        self.doubles = frozenset(j for j, (kind, v) in enumerate(right) if kind == 'dbl')

    def cd_map(self, k):
        out = [0] * self.n
        for c, e, o in self.checks:
            out[o] = g(k[c], k[e])
        for s, j in self.moves.items():
            out[j] = k[s]
        return tuple(out)

    def classes(self, active):
        """Union-find on the variables of the left argument, joined by the
        slots whose index is active (pair slots outside are taken out)."""
        parent = {}

        def find(v):
            parent.setdefault(v, v)
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for s in range(self.n):
            slot = self.left[s]
            if slot[0] == 'pair' and s in active:
                a, b = find(slot[1]), find(slot[2])
                if a != b:
                    parent[a] = b
        return find

    def piece_value(self, k, v):
        """a_k(v) of Lemma "Levels": the largest k_s - pr_s over the piece
        of v at k, and 0."""
        active = {s for s in range(self.n) if k[s] >= 1}
        find = self.classes(active)
        target = find(v)
        best = 0
        for s in range(self.n):
            slot = self.left[s]
            if slot[0] == 'pair':
                if s in active and find(slot[1]) == target:
                    best = max(best, k[s] - 1)
            elif find(slot[1]) == target:
                best = max(best, k[s])
        return best

    def level_map(self, k):
        active = {s for s in range(self.n) if k[s] >= 1}
        find = self.classes(active)
        value = {}
        for s in range(self.n):
            slot = self.left[s]
            if slot[0] == 'pair':
                if s in active:
                    root = find(slot[1])
                    value[root] = max(value.get(root, 0), k[s] - 1)
            else:
                root = find(slot[1])
                value[root] = max(value.get(root, 0), k[s])
        out = []
        for j in range(self.n):
            kind, v = self.right[j]
            out.append((1 if kind == 'dbl' else 0) + value.get(find(v), 0))
        return tuple(out)

    def pair_variables(self):
        return [v for slot in self.left if slot[0] == 'pair' for v in slot[1:]]

    def phi(self, omega):
        """The doubles, and the targets of the move slots in omega (a move
        slot is a whole slot whose variable is a variable slot of the right
        argument, its target)."""
        return self.doubles | frozenset(j for s, j in self.move_targets.items()
                                        if s in omega)

    def token_edges(self, omega):
        """The edges of G(P) that this flow gives from the vertices
        (omega, s), s in omega, as a dict s -> [((omega', j), weight)]."""
        new = self.phi(omega)
        find = self.classes(omega)
        out = {}
        for s in omega:
            if s in self.move_targets:
                out[s] = [((new, self.move_targets[s]), 0)]
                continue
            slot = self.left[s]
            root = find(slot[1])
            pr = 1 if slot[0] == 'pair' else 0
            out[s] = [((new, j), 1 - pr) for j, (kind, v) in enumerate(self.right)
                      if kind == 'dbl' and find(v) == root]
        return out


class Machine:
    def __init__(self, name, r, flows):
        self.name = name
        self.r = r
        self.n = 2 ** r
        self.m = self.n // 2
        self.flows = [Flow(fname, self.n, checks, moves)
                      for fname, checks, moves in flows]
        self.by_name = {f.name: f for f in self.flows}

    def swap(self, k):
        return tuple(k[(s + self.m) % self.n] for s in range(self.n))

    def apply(self, letter, k):
        return self.swap(k) if letter == 'S' else self.by_name[letter].cd_map(k)

    def run(self, word, k=None):
        k = tuple([0] * self.n) if k is None else k
        out = []
        for letter in word:
            k = self.apply(letter, k)
            out.append(k)
        return out

    def orbit(self, cap):
        """The level vectors T_w(0), with a word for each; None when a level
        exceeds cap. Each flow's map is compared with Lemma "Levels"."""
        zero = tuple([0] * self.n)
        word = {zero: ()}
        queue = deque([zero])
        while queue:
            k = queue.popleft()
            for f in self.flows:
                image = f.cd_map(k)
                require(image == f.level_map(k), (self.name, f.name, k, 'maps differ'))
            for letter in [f.name for f in self.flows] + ['S']:
                k2 = self.apply(letter, k)
                if max(k2) > cap:
                    return None
                if k2 not in word:
                    word[k2] = word[k] + (letter,)
                    queue.append(k2)
        return word

    def token_graph(self):
        """G(P): returns (has a cycle with an edge of weight 1, 1 + largest
        weight of a walk, or 0 without vertices, number of vertices)."""
        empty = frozenset()
        sets = {empty}
        queue = deque([empty])
        while queue:
            omega = queue.popleft()
            nexts = [f.phi(omega) for f in self.flows]
            nexts.append(frozenset((s + self.m) % self.n for s in omega))
            for o2 in nexts:
                if o2 not in sets:
                    sets.add(o2)
                    queue.append(o2)
        vertices = sorted(((omega, s) for omega in sets for s in omega),
                          key=lambda x: (sorted(x[0]), x[1]))
        index = {v: i for i, v in enumerate(vertices)}
        adj = [[] for _ in vertices]
        for omega in sorted(sets, key=sorted):
            edges = [f.token_edges(omega) for f in self.flows]
            swapped = frozenset((t + self.m) % self.n for t in omega)
            for s in sorted(omega):
                i = index[(omega, s)]
                for per_flow in edges:
                    for target, w in per_flow[s]:
                        adj[i].append((index[target], w))
                adj[i].append((index[(swapped, (s + self.m) % self.n)], 0))
        # Tarjan's algorithm, iterative; components come out in reverse
        # topological order
        count = len(vertices)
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
        bad = any(w == 1 and comp[v] == comp[u]
                  for v in range(count) for u, w in adj[v])
        if bad:
            return True, None, count
        best = [0] * len(order)
        for ci, members in enumerate(order):
            for v in members:
                for u, w in adj[v]:
                    if comp[u] != ci:
                        best[ci] = max(best[ci], w + best[comp[u]])
        return False, (1 + max(best)) if count else 0, count


class Cells:
    """Unification on the nodes of a matching (Lemma "Clashes and cycles"):
    union-find of the nodes, a class keeping one pair; no symbols occur."""

    def __init__(self):
        self.parent = []
        self.pair = []

    def var(self):
        self.parent.append(len(self.parent))
        self.pair.append(None)
        return len(self.parent) - 1

    def make_pair(self, a, b):
        node = self.var()
        self.pair[node] = (a, b)
        return node

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a, b):
        todo = [(a, b)]
        while todo:
            a, b = todo.pop()
            ra, rb = self.find(a), self.find(b)
            if ra == rb:
                continue
            self.parent[rb] = ra
            if self.pair[ra] is None:
                self.pair[ra] = self.pair[rb]
            elif self.pair[rb] is not None:
                todo.append((self.pair[ra][0], self.pair[rb][0]))
                todo.append((self.pair[ra][1], self.pair[rb][1]))

    def heights(self, nodes):
        """Largest height of the classes of the nodes; None on a cycle."""
        memo, colour = {}, {}

        def height(x):
            x = self.find(x)
            if x in memo:
                return memo[x]
            if self.pair[x] is None:
                memo[x] = 0
                return 0
            if colour.get(x) == 'grey':
                raise ValueError('cycle')
            colour[x] = 'grey'
            a, b = self.pair[x]
            memo[x] = 1 + max(height(a), height(b))
            colour[x] = 'black'
            return memo[x]

        try:
            return max(height(x) for x in nodes)
        except ValueError:
            return None


def build(cells, machine, slots, names):
    def slot_node(slot):
        if slot[0] == 'var':
            return names.setdefault(slot[1], cells.var())
        if slot[0] == 'dbl':
            v = names.setdefault(slot[1], cells.var())
            return cells.make_pair(v, v)
        return cells.make_pair(names.setdefault(slot[1], cells.var()),
                               names.setdefault(slot[2], cells.var()))

    layer = [slot_node(slot) for slot in slots]
    while len(layer) > 1:
        layer = [cells.make_pair(layer[i], layer[i + 1]) for i in range(0, len(layer), 2)]
    return layer[0]


def matching_height(machine, word, closed):
    """Least height of the path (or cycle) of the instances of the word:
    the largest height of an argument under a principal unifier."""
    cells = Cells()
    instances = []
    for letter in word:
        if letter == 'S':
            a, b = cells.var(), cells.var()
            instances.append((cells.make_pair(a, b), cells.make_pair(b, a)))
        else:
            f = machine.by_name[letter]
            names = {}
            instances.append((build(cells, machine, f.left, names),
                              build(cells, machine, f.right, names)))
    for i in range(len(instances) - 1):
        cells.union(instances[i][1], instances[i + 1][0])
    if closed:
        cells.union(instances[-1][1], instances[0][0])
    return cells.heights([x for pair in instances for x in pair])


def examine(machine, expected_l, expected_h, cap=64):
    word = machine.orbit(cap)
    require(word is not None, (machine.name, 'levels exceed the cap'))
    big_l = max(max(k) for k in word)
    bad, l_graph, vertices = machine.token_graph()
    require(not bad, (machine.name, 'G(P) has a cycle with an edge of weight 1'))
    require(l_graph == big_l, (machine.name, 'L from G(P)', l_graph, big_l))
    require(big_l == expected_l, (machine.name, 'L', big_l, expected_l))
    # the two conditions for the height r + L + 1, and a witness for each
    by_checks = None
    by_pieces = None
    for k in sorted(word, key=lambda k: (len(word[k]), word[k])):
        for f in machine.flows:
            if by_checks is None and any(k[e] == big_l for c, e, o in f.checks):
                by_checks = (k, f)
            if by_pieces is None and any(f.piece_value(k, u) == big_l
                                         for u in f.pair_variables()):
                by_pieces = (k, f)
    require((by_checks is None) == (by_pieces is None),
            (machine.name, 'the two height conditions differ'))
    h = machine.r + big_l + (0 if by_checks is None else 1)
    require(h == expected_h, (machine.name, 'h', h, expected_h))
    if by_checks is not None:
        k, f = by_checks
        path = word[k] + (f.name,)
        direct = matching_height(machine, path, False)
        require(direct == h, (machine.name, 'path height', direct, h))
        note = 'path of a word of %d letters then %s: height %d' % (
            len(word[k]), f.name, direct)
    else:
        k = next(k for k in word if max(k) == big_l)
        direct = matching_height(machine, word[k], False)
        require(direct == h, (machine.name, 'path height', direct, h))
        note = 'path of a word of %d letters: height %d' % (len(word[k]), direct)
    print('%s: depth %d, %d flows; %d level vectors (with 0), G(P) with %d '
          'vertices and no cycle through an edge of weight 1; L = %d; level L '
          'at a slot e: %s; least uniform height %d; %s'
          % (machine.name, machine.r, len(machine.flows), len(word), vertices,
             big_l, 'yes' if by_checks else 'no', h, note))
    return word


def conveyor(r):
    n = 2 ** r
    moves = {s: s + 1 for s in range(2, n - 1)}
    moves[n - 1] = 0
    return Machine('K_%d' % r, r, [('K', [(0, 1, 1)], moves)])


def reduction(name, automata, alphabet):
    """The machine of the proof of Theorem "Deciding (H) with checks"(1).
    An automaton is (states, initial, final, transitions {(q, a): q'})."""
    k = len(automata)
    slot = {}
    for i, (states, q0, fin, delta) in enumerate(automata):
        for q in states:
            slot[(i, q)] = len(slot)
    base = len(slot)
    a = [base + i for i in range(k)]
    t = [base + k + i for i in range(k)]
    z = [base + 2 * k + i for i in range(k)]
    j = base + 3 * k
    r = 1
    while 2 ** (r - 1) < base + 3 * k + 1:
        r += 1
    m = 2 ** (r - 1)
    flows = [('start', [(z[i], z[i] + m, slot[(i, automata[i][1])]) for i in range(k)],
              {t[0]: t[0]})]
    for letter in alphabet:
        moves = {t[0]: t[0]}
        for i, (states, q0, fin, delta) in enumerate(automata):
            for q in states:
                if (q, letter) in delta:
                    moves[slot[(i, q)]] = slot[(i, delta[(q, letter)])]
        flows.append(('read_' + letter, [(z[0], z[0] + m, j)], moves))
    moves = {t[0]: t[0]}
    for i, (states, q0, fin, delta) in enumerate(automata):
        moves[slot[(i, fin)]] = a[i]
    flows.append(('collapse', [(z[0], z[0] + m, j)], moves))
    for i in range(k):
        check = (a[i], t[i], t[(i + 1) % k])
        flows.append(('test_%d' % (i + 1), [check],
                      {s: s for s in range(2 * m) if s not in check}))
    return Machine(name, r, flows), t[0]


def main():
    # controls with values proved by hand in the paper
    for r in (2, 3):
        m = 2 ** (r - 1)
        examine(conveyor(r), m + 1, r + m + 2)
    example = Machine('example after the corollary', 2, [('f', [(0, 3, 1)], {1: 0, 2: 3})])
    word = examine(example, 1, 4)
    require(set(word) - {(0, 0, 0, 0)} == {(0, 1, 0, 0), (1, 1, 0, 0), (0, 0, 0, 1),
                                          (0, 0, 1, 1), (0, 1, 0, 1)},
            'the five vectors of the example')

    # Example "Sums of check-and-double flows", depth 2
    d2 = Machine('depth 2, f1 + f2 + f3 + S', 2, [
        ('f1', [(0, 1, 0)], {2: 2, 3: 3}),
        ('f2', [(0, 1, 1)], {2: 2, 3: 3}),
        ('f3', [(1, 2, 1)], {0: 0, 3: 3})])
    for f in d2.flows:
        require(len(f.checks) == 1 and len(f.moves) == d2.n - 2,
                (f.name, 'one check, nothing dropped'))
    vectors = d2.run(['f1', 'f3', 'S', 'f1', 'S', 'f3', 'f1', 'S', 'f2', 'f3'])
    printed = [(1, 0, 0, 0), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 1), (1, 1, 1, 0),
               (1, 2, 0, 0), (3, 0, 0, 0), (0, 0, 3, 0), (0, 1, 3, 0), (0, 4, 0, 0)]
    require(vectors == printed, ('the depth-2 word', vectors))
    print('depth 2: the word f1 f3 S f1 S f3 f1 S f2 f3 gives the ten printed vectors')
    examine(d2, 4, 7)

    # depth 3
    examine(Machine('P6, one flow with two checks', 3, [
        ('f', [(3, 1, 3), (5, 6, 6)], {7: 4, 2: 5, 4: 2, 0: 0})]), 6, 10)
    examine(Machine('P9, two flows with one check each', 3, [
        ('f1', [(1, 2, 6)], {4: 3, 5: 2, 6: 5, 0: 1, 7: 7, 3: 0}),
        ('f2', [(0, 4, 3)], {3: 4, 7: 5})]), 9, 13)
    examine(Machine('P15, three flows with one check each', 3, [
        ('f1', [(6, 5, 2)], {2: 7, 7: 4, 4: 0, 1: 1, 3: 3}),
        ('f2', [(0, 4, 0)], {6: 4, 1: 5, 3: 3, 5: 1, 7: 7}),
        ('f3', [(1, 0, 5)], {})]), 15, 19)

    # the reduction, on two pairs of injective automata over {a, b}
    first = ((0, 1), 0, 1, {(0, 'a'): 1})
    second_common = ((0, 1), 0, 1, {(0, 'a'): 1, (0, 'b'): 1})
    second_apart = ((0, 1), 0, 1, {(0, 'b'): 1})
    machine, cnt = reduction('reduction, common word a', [first, second_common], 'ab')
    y = ['start', 'read_a', 'collapse', 'test_1', 'test_2']
    k = None
    for rounds in range(1, 5):
        k = machine.run(y, k)[-1]
        require(k[cnt] == 2 * rounds, ('the counter', rounds, k[cnt]))
    bad, l_graph, vertices = machine.token_graph()
    require(bad, 'G(P) of the reduction with a common word')
    require(matching_height(machine, y, True) is None, 'the cycle of the word unifies')
    print('%s: depth %d, %d flows; the word start read_a collapse test_1 test_2 '
          'raises the counter by 2 in each of 4 rounds; G(P) with %d vertices has a '
          'cycle through an edge of weight 1; the cycle of the word does not unify'
          % (machine.name, machine.r, len(machine.flows), vertices))
    machine, cnt = reduction('reduction, no common word', [first, second_apart], 'ab')
    word = machine.orbit(64)
    require(word is not None, 'the reduction without a common word: levels exceed the cap')
    big_l = max(max(k) for k in word)
    bad, l_graph, vertices = machine.token_graph()
    require(not bad and l_graph == big_l, ('the reduction without a common word', l_graph, big_l))
    print('%s: depth %d, %d flows; %d level vectors (with 0), G(P) with %d vertices '
          'and no cycle through an edge of weight 1; L = %d'
          % (machine.name, machine.r, len(machine.flows), len(word), vertices, big_l))
    print('all comparisons agree')


main()
