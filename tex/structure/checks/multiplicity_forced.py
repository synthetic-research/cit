#!/usr/bin/env python3
"""multiplicity_forced.py: like multiplicity_mutations.py, with obligations on the overlap
symbol c, so that forced links on the overlap are common and mutant M1 (m_s on forced links
too) gets a fair test."""
import os
import sys
import random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import multiplicity_check as sc  # noqa: E402
import multiplicity_mutations as mc  # noqa: E402


def random_programme_forced(rng):
    prog, _, _, _ = sc.random_programme(rng)
    O = [sc.L('c', rng.choice('+-'), rng.choice([sc.X, sc.a0, sc.b0]))]
    A = frozenset(['c'] + rng.sample(['a', 'b'], rng.randint(0, 1)))
    B = frozenset(['c'] + rng.sample(['a', 'b'], rng.randint(0, 1)))
    return prog, O, A, B


def main():
    seed, trials, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    stats = dict(comm_bad=0, pred_bad=0, m1_caught=0, m2_caught=0, defect=0, cases=0)
    for t in range(trials):
        prog, O, A, B = random_programme_forced(rng)
        st = sc.staged_mu(prog, [A, B], O, N)
        st_rev = sc.staged_mu(prog, [B, A], O, N)
        pr = sc.predicted_mu(prog, [A, B], O, N)
        m1 = mc.predicted_all(prog, [A, B], O, N)
        m2 = sc.mu(prog, A | B, O, N)
        stats['cases'] += 1
        stats['comm_bad'] += st != st_rev
        stats['pred_bad'] += st != pr
        stats['m1_caught'] += st != m1
        stats['m2_caught'] += st != m2
        stats['defect'] += pr != m2
    print('seed %d, %d trials, degree <= %d, obligations on c' % (seed, trials, N))
    for k, v in stats.items():
        print(k, v)


if __name__ == '__main__':
    main()
