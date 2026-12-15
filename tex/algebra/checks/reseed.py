"""Rerun checks L1 to L7 of labchecks.py with other seeds: the seed of each
check plus an offset.

    python3 -I -B reseed.py 1000 L4 L5 L7
"""
import os, sys, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import labchecks as lc
offset = int(sys.argv[1])
names = sys.argv[2:]
fns = {'L1': lc.check_L1, 'L2': lc.check_L2, 'L3': lc.check_L3, 'L4': lc.check_L4,
       'L5': lc.check_L5, 'L6': lc.check_L6, 'L7': lc.check_L7}
seed = {'L1': 101, 'L2': 102, 'L3': 103, 'L4': 104, 'L5': 105, 'L6': 106, 'L7': 107}
t = time.perf_counter()
for n in names:
    lc.clear_caches()
    fns[n](random.Random(seed[n] + offset))
for r in lc.ROWS:
    print(' | '.join(r[:6]))
print('all pass: %s; %.1f s' % (all(r[2] == 'pass' for r in lc.ROWS), time.perf_counter() - t))
