"""Targeted tests: first-stage clauses carry ports, so classes of several leaves
formed in the first stage are linked again in the second stage, with nontrivial
groups."""
import itertools
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import staging_check as S
from collections import defaultdict

N = int(sys.argv[1]) if len(sys.argv) > 1 else 6
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 200
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 11

# Pools: inner symbols b (and c), port symbol e; caps and constants close ports.
X_POOL = [['b+', 'b-', 'e+'], ['b+', 'b-'], ['b+', 'b+', 'e+'], ['b-', 'b-', 'e-'],
          ['b-', 'e+'], ['b+', 'e-'], ['b+', 'b-', 'c+'], ['c-', 'e+'], ['c+', 'c-', 'e-'],
          ['e+', 'e+'], ['b+', 'b-', 'e+', 'e+'], ['b-', 'a'], ['c+', 'c+', 'e+']]
W_POOL = [['e-', 'a'], ['e-', 'd'], ['e-', 'e-'], ['e+', 'e-'], ['e+', 'a'], ['e-']]


def with_group(rng, items, name):
    its = [S.item(s) for s in items]
    n = len(its)
    variant = [p for p in itertools.permutations(range(n))
               if all(its[p[i]] == its[i] for i in range(n))]
    g = rng.choice(variant)
    perms = S.closure([g], n)
    order = len(perms) * rng.choice([1, 1, 2])
    return S.Clause(its, order=order, perms=perms, name=name)


rng = random.Random(seed)
stats = defaultdict(int)
fails = []
for trial in range(trials):
    X = [with_group(rng, rng.choice(X_POOL), 'x%d' % i) for i in range(rng.randint(1, 3))]
    W = [with_group(rng, rng.choice(W_POOL), 'w%d' % i) for i in range(rng.randint(0, 2))]
    A = rng.choice([{'b'}, {'b', 'c'}, {'c'}])
    B = rng.choice([{'e'}, {'b', 'e'}, {'c', 'e'}, {'e', 'b', 'c'}])
    try:
        d1, d2, st = S.check_staging(X, W, A, B, N)
        XA = S.execute(X, S.labels(X), A, N)
        d3, st3 = S.check_three(X, {'b'}, {'c'}, {'e'}, N)
        d4 = S.check_weights(XA + W, S.labels(X) | S.labels(W), B, N)
    except S.TooLarge:
        stats['skipped: group too large'] += 1
        continue
    stats['run'] += 1
    stats['A not in B'] += not A <= B
    for (res, leaves), v in st.items():
        for aut, t in v:
            stats['staged classes'] += 1
            insts = [j for j, k in enumerate(t) for _ in range(k)]
            prog = XA + W
            if len(insts) >= 2 and any(len(prog[j].leaves) >= 2 for j in insts):
                stats['genuinely staged classes'] += 1
                stats['genuinely staged, |Aut| > 1'] += aut > 1
                stats['genuinely staged, instance of X_A with a group'] += any(
                    len(prog[j].leaves) >= 2 and prog[j].order > 1 for j in insts)
    stats['three-stage classes'] += sum(len(v) for v in st3.values())
    for name, d in (('staging', d1), ('inert survivors', d2), ('three', d3), ('weights', d4)):
        if d is not None:
            fails.append((trial, name, X, W, A, B, d))
print(dict(stats))
print('failures', len(fails))
for f in fails[:5]:
    print(f)
