"""Mutation tests: the staging check must fail when the theorem's data are removed."""
import os
import random
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import staging_check as S
from collections import defaultdict

N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
rng = random.Random(7)
stats = defaultdict(int)
for trial in range(trials):
    A = set(rng.sample(S.SYMS, rng.randint(1, 2)))
    B = set(rng.sample(S.SYMS, rng.randint(1, 3)))
    X = S.random_programme(rng, S.SYMS, 'x', rng.randint(1, 3), groups=True)
    free = [s for s in S.SYMS if s not in A]
    W = S.random_programme(rng, free, 'w', rng.randint(0, 2), groups=True) if free else []
    OX = S.labels(X)
    O = OX | S.labels(W)
    try:
        XA = S.execute(X, OX, A, N)
    except S.TooLarge:
        stats['skipped: group too large'] += 1
        continue
    stats['run'] += 1
    direct, _ = S.interaction_classes(X + W, O, A | B, N)
    staged, _ = S.interaction_classes(XA + W, O, B, N)
    ok = S.first_difference(staged, direct) is None
    stats['theorem holds'] += ok
    # Nontriviality: staged classes with a nontrivial automorphism group, and with an
    # instance of a clause of X_A of two or more leaves linked in the second stage.
    for (res, leaves), v in staged.items():
        for aut, t in v:
            stats['staged classes'] += 1
            stats['staged classes with |Aut| > 1'] += aut > 1
            insts = [j for j, k in enumerate(t) for _ in range(k)]
            if len(insts) >= 2 and any(len((XA + W)[j].leaves) >= 2 for j in insts):
                stats['staged classes, 2+ instances, one of 2+ leaves'] += 1
    flat = [S.Clause(c.items, order=1, perms=[], leaves=c.leaves) for c in XA]
    s_flat, _ = S.interaction_classes(flat + W, O, B, N)
    stats['groups forgotten: differs'] += S.first_difference(s_flat, direct) is not None
    nokernel = [S.Clause(c.items, order=len(c.perms), perms=c.perms, leaves=c.leaves) for c in XA]
    s_nok, _ = S.interaction_classes(nokernel + W, O, B, N)
    stats['kernels dropped: differs'] += S.first_difference(s_nok, direct) is not None
    stats['residual clauses with kernels'] += any(c.order > len(c.perms) for c in XA)
    if not A <= B:
        stats['A not in B'] += 1
        d_onB, _ = S.interaction_classes(X + W, O, B, N)
        stats['A not in B, direct on B instead of A u B: differs'] += S.first_difference(staged, d_onB) is not None
print(dict(stats))
