"""The exact-conditions check: the conditions of the laws of expectation and
execution, on random label pools L that need not lie in O.  E_B is E_{B,O},
and the regimes are those of the contraction graph G_B[L] for B and Req(O).

  T1 disjoint B, B': E_{B'} E_B = E_{B u B'}, every O
  T2 G with no occurrence on B: E_B[FG] = E_B[F] G, every O
  T3 tower E_{B'} E_B = E_{B u B'} on Lambda_L iff L is in the covering
     regime for B n B' (every edge of G_{B n B'}[L] has a required end)
  T4 module law for G in the image F_{B,Req(O)} on Lambda_L iff L is in the
     full regime for B (every vertex of G_B[L] with an edge is required)
  T5 full regime for B iff the requirement on B of the labels of L is the
     same relative to O u L as relative to O
  T6 staging (S_B + T)_{B'} = (S + T)_{B u B'}, T with no occurrence on B,
     in the covering regime for B n B' (B n B' empty: every O)

    python3 -I -B conditions.py 2001 2002 2003
"""
import os, sys, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import labchecks as lc
la, lt, tsalg = lc.la, lc.lt, lc.tsalg
from labchecks import (random_obligations, random_label, complementary_pairs,
                       random_lelement, staged_lelement, nonempty_subsets, thaw,
                       frozen_label, lit, satisfies_W1)
from fractions import Fraction as Q
from terms import sym, app
BIAS = 0.5

SYM = ['a', 'b', 'c']
SUBSETS = nonempty_subsets(SYM)


def req(B, O, l):
    return lt.required(frozenset(B), O, l)


def edges(L, B):
    return complementary_pairs(L, B)


def covering(L, O, B):
    return all(req(B, O, p) or req(B, O, q) for p, q in edges(L, B))


def full(L, O, B):
    return all(req(B, O, p) and req(B, O, q) for p, q in edges(L, B))


def all_instances(L, O):
    return all(any(satisfies_W1(thaw(l, 't'), o) for o in O) for l in L)


def pool(rng):
    O = random_obligations(rng, SYM, size=(2, 5), partner=0.7)
    extra = set()
    for _ in range(rng.randint(1, 4)):
        extra.add(frozen_label(random_label(rng, SYM)))
    if rng.random() < BIAS:
        f = rng.choice(SYM)
        R = sym('r') if rng.random() < 0.5 else app('f', sym('r'))
        extra |= {frozen_label(lit(f, '+', R)), frozen_label(lit(f, '-', R))}
    L = sorted(set(rng.sample(sorted(O), rng.randint(1, len(O)))) | extra)
    return O, L


def one(l, tag):
    """the labelled item (l | l), its value renamed with tag"""
    return (thaw(l, tag), thaw(l, 'own'))


def E(B, O, F):
    return la.expectation(frozenset(B), O, F)


def main(seed):
    rng = random.Random(seed)
    out = {}
    t = time.perf_counter()

    # T1 disjoint tower, any O
    ok = n = busy = not_covering = 0
    for B in SUBSETS:
        for C in SUBSETS:
            if B & C:
                continue
            for _ in range(60):
                O, L = pool(rng)
                F = staged_lelement(rng, frozenset(L), [B, C])
                n += 1
                good = E(C, O, E(B, O, F)) == E(B | C, O, F)
                ok += good
                both = bool(la.D(B, F)) and bool(la.D(C, F))
                busy += both
                not_covering += both and not covering(L, O, B | C)
    out['T1 disjoint tower, any O'] = (ok, n, "both stages contract: %d; of these, pool not in the covering regime for B u B': %d" % (busy, not_covering))

    # T2 module law, G with no occurrence on B, any O
    ok = n = inter = not_covering = 0
    for B in SUBSETS:
        for _ in range(150):
            O, L = pool(rng)
            Gpool = [l for l in L if not (l[0] == 'lit' and l[1] in B)]
            if not Gpool:
                continue
            F = random_lelement(rng, O, labels=L, B=B, paired=0.6)
            G = random_lelement(rng, O, labels=Gpool, items=(1, 3))
            n += 1
            ok += E(B, O, tsalg.multiply(F, G, 2)) == tsalg.multiply(E(B, O, F), G, 2)
            nt = E(B, O, F) != la.pi(B, O, F)
            inter += nt
            not_covering += nt and not covering(L, O, B)
    out['T2 module law, G with no occurrence on B, any O'] = (ok, n, 'E[F] != pi F: %d; of these, pool not in the covering regime for B: %d' % (inter, not_covering))

    # T3 tower iff the covering regime for B n B'
    ok = n = strict = w_fail = w_n = 0
    for B in SUBSETS:
        for C in SUBSETS:
            if not B & C:
                continue
            for _ in range(40):
                O, L = pool(rng)
                K = B & C
                if covering(L, O, K):
                    F = staged_lelement(rng, frozenset(L), [B, C])
                    n += 1
                    ok += E(C, O, E(B, O, F)) == E(B | C, O, F)
                    strict += (not full(L, O, K)) and not set(L) <= set(O)
                else:
                    p, q = next((p, q) for p, q in edges(L, K)
                                if not req(K, O, p) and not req(K, O, q))
                    F = la.element((1, 1, [one(p, 'x'), one(q, 'y')]))
                    w_n += 1
                    w_fail += E(C, O, E(B, O, F)) != E(B | C, O, F)
    out["T3a tower in the covering regime for B n B'"] = (ok, n, 'covering but not full regime, L not in O: %d' % strict)
    out['T3b witness fails outside the covering regime'] = (w_fail, w_n, '')

    # T4 module law for G in the image F_{B,O} iff the full regime for B
    ok = n = strict = nontriv = c_fail = c_n = 0
    for B in SUBSETS:
        for _ in range(150):
            O, L = pool(rng)
            free = [l for l in L if not req(B, O, l)]
            if full(L, O, B):
                if not free:
                    continue
                F = random_lelement(rng, O, labels=L, B=B, paired=0.6)
                G = random_lelement(rng, O, labels=free, items=(1, 3))
                n += 1
                ok += E(B, O, tsalg.multiply(F, G, 2)) == tsalg.multiply(E(B, O, F), G, 2)
                strict += not all_instances(L, O)
                nontriv += any(l[0] == 'lit' and l[1] in B for l in free)
            else:
                p, q = next((p, q) if not req(B, O, q) else (q, p) for p, q in edges(L, B)
                            if not (req(B, O, p) and req(B, O, q)))
                F = la.element((1, 1, [one(p, 'x')]))
                G = la.element((1, 1, [one(q, 'y')]))
                c_n += 1
                c_fail += E(B, O, tsalg.multiply(F, G, 2)) != tsalg.multiply(E(B, O, F), G, 2)
    out['T4a module law in the full regime for B'] = (ok, n, 'L not all instances of O: %d; G with unrequired occurrences on B possible: %d' % (strict, nontriv))
    out['T4b witness fails outside the full regime'] = (c_fail, c_n, '')

    # T5 the full regime iff requirement unchanged by adding L to O
    ok = n = in_full = 0
    for B in SUBSETS:
        for _ in range(300):
            O, L = pool(rng)
            OL = frozenset(O) | frozenset(L)
            same = all(req(B, O, l) == req(B, OL, l) for l in L)
            n += 1
            in_full += full(L, O, B)
            ok += same == full(L, O, B)
    out['T5 full regime iff requirement unchanged by O u L'] = (ok, n, 'full regime: %d' % in_full)

    # T6 staging at the series level, N = 3
    N = 3
    ok = n = disj = strict = 0
    for B in SUBSETS:
        for C in SUBSETS:
            for _ in range(6):
                O, L = pool(rng)
                K = B & C
                if K and not covering(L, O, K):
                    continue
                Tpool = [l for l in L if not (l[0] == 'lit' and l[1] in B)]
                if not Tpool:
                    continue
                S = random_lelement(rng, O, labels=L, B=B | C, paired=0.6, configurations=(1, 2), items=(1, 3))
                T = random_lelement(rng, O, labels=Tpool, configurations=(1, 2), items=(1, 2))
                left = la.execute(frozenset(C), O, tsalg.add(la.execute(frozenset(B), O, S, N), T), N)
                right = la.execute(frozenset(B | C), O, tsalg.add(S, T), N)
                n += 1
                ok += left == right
                disj += not K
                strict += (left != la.pi(frozenset(B | C), O, tsalg.add(S, T))) and not (full(L, O, B | C) if K else covering(L, O, B | C))
    out["T6 staging, T with no occurrence on B, covering on B n B'"] = (ok, n, "disjoint: %d; nontrivial outside the full regime for B u B' (covering, if B n B' is empty): %d" % (disj, strict))

    for k, (a, b, note) in out.items():
        print('%-50s %4d / %4d   %s' % (k, a, b, note))
    print('seed %d, %.1f s' % (seed, time.perf_counter() - t))


if __name__ == '__main__':
    # a small example: O = {c-}, F = [(c+|c+)], G = [(c-|c-)], B = {c}
    cp, cm = lit('c', '+'), lit('c', '-')
    O = frozenset({frozen_label(cm)})
    F = la.element((1, 1, [(cp, cp)]))
    G = la.element((1, 1, [(cm, cm)]))
    B = {'c'}
    print('example: E[FG] =', E(B, O, tsalg.multiply(F, G, 2)), '; E[F] G =', tsalg.multiply(E(B, O, F), G, 2))
    FG = tsalg.multiply(F, G, 2)
    print('example: tower holds on FG:', E(B, O, E(B, O, FG)) == E(B, O, FG))
    for s in map(int, sys.argv[1:]):
        lc.clear_caches()
        main(s)
