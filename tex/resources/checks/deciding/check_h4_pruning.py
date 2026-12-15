#!/usr/bin/env python3
"""Check of the two-variable pruning lemma (H4, 'Two variables: protected forks').

Stdlib only.  For linear nonerasing root rules with at most two variables:
  * prune(t) -> prune(t') by the same rule whenever t -> t' (commutation);
  * after pruning no two disjoint forks remain;
  * |prune(t)| <= (1 + 2M)(h + 1)^2 + M for terms of height h,
where M bounds the size of every rule side, a subtree is large when it has
more than M nodes, a fork is a pair with two large children, a fork is
protected when some fork is disjoint from it, and pruning replaces every
outermost protected subtree by a fallback constant.
Negative control: with three variables commutation must fail somewhere.
"""
import random
import sys

FB = '_'


def is_var(t):
    return isinstance(t, str) and t.startswith('$')


def size(t):
    return 1 + size(t[0]) + size(t[1]) if isinstance(t, tuple) else 1


def height(t):
    return 1 + max(height(t[0]), height(t[1])) if isinstance(t, tuple) else 0


def match(p, t, s):
    if is_var(p):
        s[p] = t
        return True
    if isinstance(p, tuple):
        return isinstance(t, tuple) and match(p[0], t[0], s) and match(p[1], t[1], s)
    return p == t


def subst(p, s):
    if is_var(p):
        return s[p]
    if isinstance(p, tuple):
        return (subst(p[0], s), subst(p[1], s))
    return p


def step(rule, t):
    u, v = rule
    s = {}
    return subst(v, s) if match(u, t, s) else None


def forks(t, M):
    """Positions (tuples of 0/1) of forks, with subtree sizes."""
    out = []

    def go(x, pos):
        if not isinstance(x, tuple):
            return 1
        a = go(x[0], pos + (0,))
        b = go(x[1], pos + (1,))
        if a > M and b > M:
            out.append(pos)
        return 1 + a + b
    go(t, ())
    return out


def disjoint(p, q):
    n = min(len(p), len(q))
    return p[:n] != q[:n]


def prune(t, M):
    fk = forks(t, M)
    prot = [p for p in fk if any(disjoint(p, q) for q in fk)]
    pset = set(prot)
    outer = [p for p in prot if not any(p[:k] in pset for k in range(len(p)))]
    oset = set(outer)

    def go(x, pos):
        if pos in oset:
            return FB
        if not isinstance(x, tuple):
            return x
        return (go(x[0], pos + (0,)), go(x[1], pos + (1,)))
    return go(t, ())


def rand_term(rng, n, consts):
    """Random binary tree with about n internal nodes."""
    if n <= 0:
        return rng.choice(consts)
    k = rng.randint(0, n - 1)
    return (rand_term(rng, k, consts), rand_term(rng, n - 1 - k, consts))


def rand_context(rng, nvars, internal, consts):
    t = rand_term(rng, internal, consts)
    # choose nvars distinct leaves for the variables
    leaves = []

    def go(x, pos):
        if isinstance(x, tuple):
            go(x[0], pos + (0,))
            go(x[1], pos + (1,))
        else:
            leaves.append(pos)
    go(t, ())
    while len(leaves) < nvars:
        t = (t, rng.choice(consts))
        leaves = []
        go(t, ())
    chosen = rng.sample(leaves, nvars)
    names = ['$X', '$Y', '$Z', '$W'][:nvars]
    rng.shuffle(names)
    assign = dict(zip(chosen, names))

    def put(x, pos):
        if pos in assign:
            return assign[pos]
        if isinstance(x, tuple):
            return (put(x[0], pos + (0,)), put(x[1], pos + (1,)))
        return x
    return put(t, ())


def run(rng, nvars, trials, stats, expect_ok):
    consts = ['a', 'b']
    failures = 0
    for _ in range(trials):
        u = rand_context(rng, nvars, rng.randint(0, 4), consts)
        v = rand_context(rng, nvars, rng.randint(0, 4), consts)
        M = max(size(u), size(v))
        rule = (u, v)
        vars_ = sorted({x for x in ['$X', '$Y', '$Z', '$W'] if x in repr(u)})
        for _ in range(6):
            s = {x: rand_term(rng, rng.randint(0, 30), consts) for x in vars_}
            t = subst(u, s)
            t2 = subst(v, s)
            assert step(rule, t) == t2
            pt, pt2 = prune(t, M), prune(t2, M)
            got = step(rule, pt)
            ok = (got == pt2)
            if expect_ok:
                assert ok, (u, v, M, t)
                fk = forks(pt, M)
                assert not any(disjoint(p, q) for p in fk for q in fk)
                h = height(pt)
                assert size(pt) <= (1 + 2 * M) * (h + 1) ** 2 + M
                stats['steps'] += 1
                stats['pruned'] += (pt != t)
                stats['max_saved'] = max(stats['max_saved'], size(t) - size(pt))
            elif not ok:
                failures += 1
    return failures


def main():
    sys.setrecursionlimit(10000)
    rng = random.Random(66049)
    stats = dict(steps=0, pruned=0, max_saved=0)
    for nv in (0, 1, 2):
        run(rng, nv, 4000, stats, True)
    # size bound on arbitrary terms of bounded height
    for _ in range(4000):
        M = rng.randint(1, 9)
        t = rand_term(rng, rng.randint(0, 80), ['a', 'b'])
        pt = prune(t, M)
        assert size(pt) <= (1 + 2 * M) * (height(pt) + 1) ** 2 + M
        stats['bound_terms'] = stats.get('bound_terms', 0) + 1
    fails3 = run(rng, 3, 4000, stats, False)
    stats['three_var_commutation_failures'] = fails3
    assert fails3 > 0, 'negative control did not fail'
    for k, v in stats.items():
        print(f'{k}={v}')
    print('PASS')


if __name__ == '__main__':
    main()
