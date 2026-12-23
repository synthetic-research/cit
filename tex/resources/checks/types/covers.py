# Cover numbers of small relations and of trees, for Section 8 (Lemma
# types:lem-cover-numbers (4) and (5), Proposition types:prop-seven-tests and
# Lemma types:lem-trees).  Exact search, no floating point.
# Run: python3 -I -B covers.py   (it reads staircase.py, which must lie beside it)
#
# Feasible sets, divisions into feasible sets and lb(E) are those of
# staircase.py: a set S of pairs of E is feasible when no pair of S has both a
# row-blocker and a column-blocker in S, and E is the union of k feasible
# sets exactly when its pairs can be divided into k feasible parts, which a
# complete search decides.  The script checks:
#  - the connected relations with at most six pairs, up to permutations of the
#    rows and of the columns and transposition (1, 1, 2, 4, 7 and 17 with 1 to
#    6 pairs): only two have a cover number of 3 or more, the hexagon and the
#    staircase T_3, both with six pairs and the cover number 3; in particular
#    every tree among them has the cover number 2 at most;
#  - a feasible subset of the hexagon has at most two pairs;
#  - the relation G of the row 5 with four pairs and the hexagon
#    {22, 32, 33, 43, 44, 24} has the cover number 4, and so has its transpose;
#  - T_5' = G with the column 5 added, {(i, 5), (5, i) : i <= 5} and that
#    hexagon, has 15 pairs, the cover number 5, R_55 = T_5' and lb = 7; T_5
#    has the cover number 5 and lb = 7;
#  - trees: for the trees among the relations above, the complete trees
#    U_{d,h} with d, h <= 4 and at most 200 pairs, and 300 random trees with
#    at most 40 pairs (fixed seed), rooted at a row, the pairs whose levels
#    (the distance of the end nearer to the root) agree modulo 3 form three
#    feasible sets, and each R_ij is the union of the row i and the column j,
#    two feasible sets, so that lb(E) <= 4.
# A failed comparison stops the script with an AssertionError.
import os
import random
import sys
from itertools import combinations, permutations

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    ns = {'__file__': os.path.join(HERE, name), '__name__': 'library'}
    src = open(os.path.join(HERE, name)).read()
    exec(compile(src, name, 'exec'), ns)
    return ns


st = load('staircase.py')
blockers, feasible_mask, divisible = st['blockers'], st['feasible_mask'], st['divisible']


def feasible(S, E):
    rb, cb, _, _ = blockers(E)
    idx = {e: k for k, e in enumerate(E)}
    return feasible_mask(sum(1 << idx[e] for e in S), rb, cb)


def cov(E):
    E = sorted(E)
    k = 1
    while not divisible(E, k)[0]:
        k += 1
    return k


def lb(E):
    E = sorted(E)
    _, _, Nc, Nd = blockers(E)
    return 2 + max(cov([(a, b) for (a, b) in E if a in Nd[j] and b in Nc[i]])
                   for (i, j) in E)


def canon(E):
    best = None
    for F in (E, [(j, i) for (i, j) in E]):
        rows = sorted({i for i, _ in F})
        cols = sorted({j for _, j in F})
        for pr in permutations(range(len(rows))):
            rm = dict(zip(rows, pr))
            for pc in permutations(range(len(cols))):
                cm = dict(zip(cols, pc))
                t = tuple(sorted((rm[i], cm[j]) for (i, j) in F))
                if best is None or t < best:
                    best = t
    return best


def connected_relations(kmax):
    level = {canon([(0, 0)])}
    out = {1: sorted(level)}
    for k in range(2, kmax + 1):
        nxt = set()
        for E in level:
            R = 1 + max(i for i, _ in E)
            C = 1 + max(j for _, j in E)
            cand = [(i, j) for i in range(R) for j in range(C) if (i, j) not in E]
            cand += [(i, C) for i in range(R)] + [(R, j) for j in range(C)]
            for p in cand:
                nxt.add(canon(list(E) + [p]))
        level = nxt
        out[k] = sorted(level)
    return out


def pairs(s):
    return [(int(t[0]), int(t[1])) for t in s.split()]


HEXAGON = pairs('22 32 33 43 44 24')
G = [(5, j) for j in range(1, 5)] + HEXAGON
T5P = sorted(set(G) | {(i, 5) for i in range(1, 6)})
T5 = [(i, j) for i in range(1, 6) for j in range(1, 6) if i + j >= 6]
T3 = [(i, j) for i in range(1, 4) for j in range(1, 4) if i + j >= 4]


def is_tree(E):
    return len(E) == len({i for i, _ in E}) + len({j for _, j in E}) - 1


def check_tree(E):
    """E a tree (pairs (i, j)); root it at a row and check the lemma."""
    adj = {}
    for (i, j) in E:
        adj.setdefault(('r', i), []).append(('c', j))
        adj.setdefault(('c', j), []).append(('r', i))
    root = ('r', min(i for i, _ in E))
    depth = {root: 0}
    queue = [root]
    while queue:
        u = queue.pop(0)
        for w in adj[u]:
            if w not in depth:
                depth[w] = depth[u] + 1
                queue.append(w)
    assert len(depth) == len(adj)
    classes = [[], [], []]
    for (i, j) in E:
        level = min(depth[('r', i)], depth[('c', j)])
        assert abs(depth[('r', i)] - depth[('c', j)]) == 1
        classes[level % 3].append((i, j))
    for S in classes:
        assert feasible(S, E)
    _, _, Nc, Nd = blockers(sorted(E))
    for (i, j) in E:
        R = sorted((a, b) for (a, b) in E if a in Nd[j] and b in Nc[i])
        row = [(a, b) for (a, b) in R if a == i]
        col = [(a, b) for (a, b) in R if b == j]
        assert sorted(set(row) | set(col)) == R
        assert feasible(row, E) and feasible(col, E)


def complete_tree(d, h):
    """U_{d,h}: rows at even and columns at odd distances from a row root."""
    E, frontier, nxt_id = [], [('r', 1)], {'r': 2, 'c': 1}
    for _ in range(h):
        new = []
        for (kind, x) in frontier:
            other = 'c' if kind == 'r' else 'r'
            for _ in range(d):
                y = nxt_id[other]
                nxt_id[other] += 1
                E.append((x, y) if kind == 'r' else (y, x))
                new.append((other, y))
        frontier = new
    return E


def random_tree(rng, n_pairs):
    E, verts, nxt_id = [], [('r', 1)], {'r': 2, 'c': 1}
    for _ in range(n_pairs):
        kind, x = verts[rng.randrange(len(verts))]
        other = 'c' if kind == 'r' else 'r'
        y = nxt_id[other]
        nxt_id[other] += 1
        E.append((x, y) if kind == 'r' else (y, x))
        verts.append((other, y))
    return E


def main():
    sys.stdout.reconfigure(line_buffering=True)
    rel = connected_relations(6)
    counts = [len(rel[k]) for k in range(1, 7)]
    assert counts == [1, 1, 2, 4, 7, 17], counts
    print('connected relations with 1..6 pairs:', counts)
    big = []
    trees = 0
    for k in range(1, 7):
        for E in rel[k]:
            c = cov(E)
            if is_tree(E):
                trees += 1
                assert c <= 2
                check_tree(E)
            if c >= 3:
                big.append((k, E, c))
    assert sorted(E for (_, E, _) in big) == sorted([canon(HEXAGON), canon(T3)])
    assert all(k == 6 and c == 3 for (k, _, c) in big)
    print('cover number 3 or more: only the hexagon and T_3, with six pairs '
          'and the cover number 3; %d trees, each with the cover number at '
          'most 2' % trees)
    for r in range(3, 7):
        for S in combinations(HEXAGON, r):
            assert not feasible(S, HEXAGON)
    print('hexagon: no feasible set of three pairs or more')
    GT = [(j, i) for (i, j) in G]
    assert cov(G) == 4 and cov(GT) == 4
    assert not divisible(sorted(G), 3)[0]
    print('G = {51, 52, 53, 54} with the hexagon: cov 4, and cov 4 for its '
          'transpose')
    assert len(T5P) == 15 and len(T5) == 15
    _, _, Nc, Nd = blockers(T5P)
    R55 = sorted((a, b) for (a, b) in T5P if a in Nd[5] and b in Nc[5])
    assert R55 == sorted(T5P)
    assert cov(T5P) == 5 and lb(T5P) == 7
    assert cov(T5) == 5 and lb(T5) == 7
    print("T_5': 15 pairs, cov 5, R_55 = T_5', lb 7; T_5: cov 5, lb 7")
    sizes = []
    for d in range(1, 5):
        for h in range(1, 5):
            E = complete_tree(d, h)
            if len(E) > 200:
                continue
            assert is_tree(E)
            check_tree(E)
            sizes.append(len(E))
    rng = random.Random(20261221)
    for _ in range(300):
        E = random_tree(rng, rng.randrange(1, 41))
        assert is_tree(E)
        check_tree(E)
    print('trees: %d complete trees U_{d,h} (up to %d pairs) and 300 random '
          'trees: the three classes of levels modulo 3 are feasible, and '
          'each R_ij is a row and a column' % (len(sizes), max(sizes)))
    print('all checks passed')


if __name__ == '__main__':
    main()
