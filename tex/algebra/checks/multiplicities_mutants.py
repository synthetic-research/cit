#!/usr/bin/env python3
"""The check M4: staging commutes, and two mistaken predictions are told apart.

    python3 -I -B multiplicities_mutants.py SEED TRIALS N

For random programmes, biased towards free links on the shared symbol c,
checks:
 (C) mu((X_A)_B) == mu((X_B)_A), with the obligations fixed, in every regime;
 (P) the prediction with m_f on the free links only (the theorem) matches the
     series executed in two stages;
 and counts the cases in which two mistaken predictions differ from the series
 executed in two stages, as they must whenever the theorem tells them apart:
 (M1) m_f on every link on a symbol of both stages, forced links included;
 (M2) the weight 1 on every link: the execution on A u B in one stage.
"""
import os
import sys
import random
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiplicities as sc  # noqa: E402


def predicted_all(prog, stages, O, N):
    C = frozenset().union(*stages)
    m = {f: sum(1 for A in stages if f in A) for f in C}

    def wf(I, L):
        out = 1
        for l in L:
            out *= m[I.lab[l[0]][0]]
        return out
    return sc.mu(prog, C, O, N, wf)


def main():
    seed, trials, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    sc.BIAS = True
    rng = random.Random(seed)
    stats = dict(comm_bad=0, pred_bad=0, m1_caught=0, m2_caught=0, defect=0, cases=0)
    for t in range(trials):
        prog, O, A, B = sc.random_programme(rng)
        st = sc.staged_mu(prog, [A, B], O, N)
        st_rev = sc.staged_mu(prog, [B, A], O, N)
        pr = sc.predicted_mu(prog, [A, B], O, N)
        m1 = predicted_all(prog, [A, B], O, N)
        m2 = sc.mu(prog, A | B, O, N)
        stats['cases'] += 1
        stats['comm_bad'] += st != st_rev
        stats['pred_bad'] += st != pr
        stats['m1_caught'] += st != m1
        stats['m2_caught'] += st != m2
        stats['defect'] += pr != m2
    print('seed %d, %d trials, degree <= %d' % (seed, trials, N))
    for k, v in stats.items():
        print(k, v)


if __name__ == '__main__':
    main()
