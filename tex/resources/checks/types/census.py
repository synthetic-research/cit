# Census of the connected ground relations E with at most seven pairs, up to permutations of the
# rows and of the columns and transposition (Section 8.7 of Paper IV, Proposition
# types:prop-small-relations), with two relations of eight and nine pairs.  For each relation:
#   lb  = lb(E), the lower bound of Proposition types:prop-lower-bound (feasible_cov.py);
#   ub  = the least number of tests of the construction in the proof of Proposition
#         types:prop-small-relations (upper_bound.py), an upper bound on the test number;
#   and, when ub > lb, the verdict of exclusion.py on the placements of E on lb tests: when every
#   placement is excluded, the test number is at least lb + 1.
# Pairs are printed with rows and columns numbered from 1, as in the paper.
# Run: python3 -I -B census.py   (it reads feasible_cov.py, upper_bound.py and exclusion.py beside it)
import os
import sys
from itertools import permutations

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    ns = {'__file__': os.path.join(HERE, name), '__name__': 'library'}
    src = open(os.path.join(HERE, name)).read().replace('\nmain()\n', '\n')
    exec(compile(src, name, 'exec'), ns)
    return ns


ub = load('upper_bound.py')       # loads feasible_cov.py itself
ex = load('exclusion.py')         # its main runs only as a script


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


def name(E):
    return '{' + ','.join('%d%d' % (i + 1, j + 1) for (i, j) in sorted(E)) + '}'


def study(E):
    S = set(E)
    lb = ub['lower_bound'](S)
    c = ub['cov'](S, S)
    u = ub['ub2'](S)
    assert lb <= u
    if u == lb:
        return c, lb, u, 'tn = lb', 'tn = %d' % lb
    verdict, n, k, reasons = ex['decide'](sorted(E), lb)
    if verdict == 'excluded':
        lo = lb + 1
        why = 'all %d placements on %d tests excluded %s' % (n, lb, sorted(reasons.items()))
    else:
        lo = lb
        why = 'placement %d of %d on %d tests not excluded' % (k, n, lb)
    if lo == u:
        return c, lb, u, why, 'tn = %d' % u
    return c, lb, u, why, '%d <= tn <= %d' % (lo, u)


def main():
    sys.stdout.reconfigure(line_buffering=True)
    rel = connected_relations(7)
    counts = [len(rel[k]) for k in range(1, 8)]
    print('connected relations with 1..7 pairs:', counts, 'total', sum(counts))
    assert counts == [1, 1, 2, 4, 7, 17, 36]
    tally = {}
    for k in range(1, 8):
        for E in rel[k]:
            c, lb, u, why, res = study(E)
            print('%d %s cov %d lb %d ub %d: %s; %s' % (k, name(E), c, lb, u, res, why))
            kind = 'tn = lb' if res == 'tn = %d' % lb else ('tn = lb + 1' if res == 'tn = %d' % (lb + 1)
                                                              else 'open')
            tally[(k, kind)] = tally.get((k, kind), 0) + 1
    for k in range(1, 8):
        print('pairs %d:' % k, ', '.join('%s %d' % (kind, tally.get((k, kind), 0))
                                         for kind in ('tn = lb', 'tn = lb + 1', 'open')))
    print('total:', ', '.join('%s %d' % (kind, sum(v for (kk, kd), v in tally.items() if kd == kind))
                              for kind in ('tn = lb', 'tn = lb + 1', 'open')))
    extra = [('octagon', [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (0, 3)]),
             ('spider+{34,44}', [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (2, 3), (3, 2), (3, 3)])]
    for nm, E in extra:
        c, lb, u, why, res = study(E)
        print('%s %s cov %d lb %d ub %d: %s; %s' % (nm, name(E), c, lb, u, res, why))


if __name__ == '__main__':
    main()
