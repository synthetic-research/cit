# decomposable.py -- the check U1: property (F) modulo idempotency (I) and modulo commutativity
# with a unit (CU). For TH in {'I', 'CU'}, terms are ('v',n) variables, ('c',n) constants,
# ('f',a,b) the binary symbol f (with f(x, x) = x for I; commutative with the unit constant e
# for CU), ('g',a,b) a free binary symbol and ('h',a) a free unary one. R(F,V) follows the
# induction of the proof of the theorem "Decomposable theories", on the first equation of a sorted
# system: it drops an equation that holds, eliminates a variable,
# or splits an equation into finite sets of smaller equations by inclusion-exclusion,
# and returns an integer combination of solved unifiers on V (called NV forms below: idempotent,
# with values whose variables are variables of V that the unifier fixes). The check: for every
# ground eta in U^V, with U a finite set of ground normal forms, the sum of the coefficients of the
# unifiers through which eta factors is 1 if eta solves F and 0 otherwise; and every order of
# splitting gives the same combination. Exact integer arithmetic.
# Usage: python3 -I -B decomposable.py TH SEED NSYS
import sys, random, itertools
sys.setrecursionlimit(10000)
TH = sys.argv[1]; SEED = int(sys.argv[2]); NSYS = int(sys.argv[3])
E = ('c', 'e')

def key(t):
    return repr(t)

def nf(t):
    if t[0] in ('v', 'c'):
        return t
    if t[0] == 'h':
        return ('h', nf(t[1]))
    a, b = nf(t[1]), nf(t[2])
    if t[0] == 'g':
        return ('g', a, b)
    if TH == 'I':
        return a if a == b else ('f', a, b)
    if a == E:
        return b
    if b == E:
        return a
    a, b = sorted((a, b), key=key)
    return ('f', a, b)

def tvars(t, acc=None):
    if acc is None:
        acc = set()
    if t[0] == 'v':
        acc.add(t[1])
    elif t[0] != 'c':
        for s in t[1:]:
            tvars(s, acc)
    return acc

def sub(t, s):
    if t[0] == 'v':
        return s.get(t[1], t)
    if t[0] == 'c':
        return t
    return (t[0],) + tuple(sub(u, s) for u in t[1:])

def nsub(t, s):
    return nf(sub(t, s))

def dec(s, t):
    """One step for the equation s = t (both normal). Returns ('drop',), ('fail',), ('elim', x, u),
    or ('union', [list of equation lists]) -- a sound and complete finite decomposition."""
    if s == t:
        return ('drop',)
    if t[0] == 'v' and s[0] != 'v':
        s, t = t, s
    if s[0] == 'v':
        x = s[1]
        if x not in tvars(t):
            return ('elim', x, t)
        # x occurs in t, t != x
        if t[0] == 'f':
            if TH == 'I':
                return ('union', [[(t[1], s), (t[2], s)]])
            return ('union', [[(t[1], E), (s, t[2])], [(t[2], E), (s, t[1])]])
        return ('fail',)
    # both non-variable
    if s[0] == 'f' or t[0] == 'f':
        if t[0] == 'f' and s[0] != 'f':
            s, t = t, s
        s1, s2 = s[1], s[2]
        if t[0] == 'f':
            t1, t2 = t[1], t[2]
            if TH == 'I':
                return ('union', [[(s1, t1), (s2, t2)], [(s1, s2), (s1, t)], [(t1, t2), (t1, s)]])
            return ('union', [[(s1, E), (s2, t)], [(s2, E), (s1, t)], [(t1, E), (t2, s)],
                              [(t2, E), (t1, s)], [(s1, t1), (s2, t2)], [(s1, t2), (s2, t1)]])
        if TH == 'I':
            return ('union', [[(s1, s2), (s1, t)]])
        if t == E:
            return ('union', [[(s1, E), (s2, E)]])
        return ('union', [[(s1, E), (s2, t)], [(s2, E), (s1, t)]])
    if s[0] != t[0]:
        return ('fail',)
    if s[0] == 'c':
        return ('fail',)          # distinct constants (s != t)
    return ('union', [list(zip(s[1:], t[1:]))])

def canon_eqs(F):
    out = []
    for (s, t) in F:
        a, b = nf(s), nf(t)
        a, b = sorted((a, b), key=key)
        out.append((a, b))
    return tuple(sorted(set(out), key=key))

def canon_images(imgs):
    """Rename the variables of a tuple of image terms to w0, w1, ... in order of first appearance:
    a canonical form of a unifier on V up to renaming of its new variables (variant class)."""
    ren = {}
    def walk(t):
        if t[0] == 'v':
            if t[1] not in ren:
                ren[t[1]] = ('v', 'w%d' % len(ren))
        elif t[0] != 'c':
            for u in t[1:]:
                walk(u)
    for t in imgs:
        walk(t)
    return tuple(nsub(t, ren) for t in imgs)

MEMO = {}
def R(F, V):
    """F: tuple of normal equations; V: tuple of variable names. Returns dict theta -> coefficient,
    theta = canonical tuple of the images of the variables of V (variant class of the unifier)."""
    F = canon_eqs(F)
    k = (F, V)
    if k in MEMO:
        return MEMO[k]
    if not F:
        res = {canon_images(tuple(('v', x) for x in V)): 1}
        MEMO[k] = res
        return res
    (s, t), rest = F[0], F[1:]
    d = dec(s, t)
    res = {}
    if d[0] == 'drop':
        res = dict(R(rest, V))
    elif d[0] == 'fail':
        res = {}
    elif d[0] == 'elim':
        x, u = d[1], d[2]
        sig = {x: u}
        F2 = tuple((nsub(a, sig), nsub(b, sig)) for (a, b) in rest)
        V2 = tuple(y for y in V if y != x)
        for rho, c in R(F2, V2).items():
            rd = dict(zip(V2, rho))
            th = canon_images(tuple(nsub(u, rd) if y == x else rd[y] for y in V))
            res[th] = res.get(th, 0) + c
    else:
        parts = d[1]
        m = len(parts)
        for r in range(1, m + 1):
            for J in itertools.combinations(range(m), r):
                G = list(rest)
                for j in J:
                    G.extend(parts[j])
                sign = 1 if r % 2 == 1 else -1
                for th, c in R(tuple(G), V).items():
                    res[th] = res.get(th, 0) + sign * c
    res = {th: c for th, c in res.items() if c != 0}
    MEMO[k] = res
    return res

def Rfirst(F, V, i):
    """Process equation i of the canonical system FIRST (instead of the canonical first equation),
    then evaluate all subsystems with R. If Rfirst(F, V, i) == R(F, V) for every system and every i
    (subsystems included, by induction), every processing order gives the same combination of NV
    classes. Tested on each random system and on every subsystem reached by R (via MEMO keys)."""
    F = canon_eqs(F)
    if not F:
        return R(F, V)
    (s, t) = F[i]
    rest = F[:i] + F[i + 1:]
    d = dec(s, t)
    res = {}
    if d[0] == 'drop':
        return dict(R(rest, V))
    if d[0] == 'fail':
        return {}
    if d[0] == 'elim':
        x, u = d[1], d[2]
        sig = {x: u}
        F2 = tuple((nsub(a, sig), nsub(b, sig)) for (a, b) in rest)
        V2 = tuple(y for y in V if y != x)
        for rho, c in R(F2, V2).items():
            rd = dict(zip(V2, rho))
            th = canon_images(tuple(nsub(u, rd) if y == x else rd[y] for y in V))
            res[th] = res.get(th, 0) + c
    else:
        parts = d[1]
        m = len(parts)
        for r in range(1, m + 1):
            for J in itertools.combinations(range(m), r):
                G = list(rest)
                for j in J:
                    G.extend(parts[j])
                sign = 1 if r % 2 == 1 else -1
                for th, c in R(tuple(G), V).items():
                    res[th] = res.get(th, 0) + sign * c
    return {th: c for th, c in res.items() if c != 0}

def order_check():
    """Run Rfirst on every system stored in MEMO (all subsystems reached so far), every first choice."""
    n_sys = 0; n_bad = 0
    for (F, V) in list(MEMO.keys()):
        if len(F) < 2:
            continue
        n_sys += 1
        base = MEMO[(F, V)]
        for i in range(len(F)):
            if Rfirst(F, V, i) != base:
                n_bad += 1
                if n_bad <= 3:
                    print('ORDER-DEPENDENT', F, V, i)
                break
    return n_sys, n_bad

def mu(th, V, eta, U):
    """mu_theta(eta) = #{gamma : W -> U : theta gamma = eta on V}, by brute force over U^W.
    Exact for unifiers whose new variables are determined by eta (true for the NV forms produced
    here, each w_i being the image of a non-eliminated variable)."""
    W = sorted(set().union(*[tvars(t) for t in th])) if th else []
    forced = {}
    for x, t in zip(V, th):
        if t[0] == 'v' and t[1] not in forced:
            forced[t[1]] = eta[x]
    if all(w in forced for w in W):
        # NV form: gamma is determined by eta; mu is 0 or 1
        return 1 if all(nsub(t, forced) == eta[x] for x, t in zip(V, th)) else 0
    n = 0
    for vals in itertools.product(U, repeat=len(W)):
        g = dict(zip(W, vals))
        if all(nsub(t, g) == eta[x] for x, t in zip(V, th)):
            n += 1
    return n

def solves(F, eta):
    return all(nsub(a, eta) == nsub(b, eta) for (a, b) in F)

def rand_term(rng, V, depth, consts):
    r = rng.random()
    if depth == 0 or r < 0.35:
        if rng.random() < 0.75:
            return ('v', rng.choice(V))
        return ('c', rng.choice(consts))
    r = rng.random()
    if r < 0.6:
        return ('f', rand_term(rng, V, depth - 1, consts), rand_term(rng, V, depth - 1, consts))
    if r < 0.85:
        return ('g', rand_term(rng, V, depth - 1, consts), rand_term(rng, V, depth - 1, consts))
    return ('h', rand_term(rng, V, depth - 1, consts))

def universe():
    a, b = ('c', 'a'), ('c', 'b')
    base = [a, b] + ([E] if TH == 'CU' else [])
    U = list(base)
    U += [nf(('f', a, b)), nf(('g', a, b)), nf(('h', a)), nf(('f', ('f', a, b), a)), nf(('g', a, a))]
    out = []
    for u in U:
        if u not in out:
            out.append(u)
    return out

def named():
    x, y, u, v = ('v', 'x'), ('v', 'y'), ('v', 'u'), ('v', 'v')
    a = ('c', 'a')
    tests = [((( ('f', x, y), ('f', u, v)),), ('x', 'y', 'u', 'v')),
             (((x, ('f', x, y)),), ('x', 'y')),
             ((( ('f', x, y), a),), ('x', 'y'))]
    for F, V in tests:
        Rv = R(tuple((nf(s), nf(t)) for s, t in F), V)
        print('NAMED', TH, F, 'on', V, '->')
        for th, c in sorted(Rv.items(), key=lambda kv: key(kv[0])):
            print('   ', c, list(zip(V, th)))

def main():
    rng = random.Random(SEED)
    U = universe()
    print('theory', TH, 'seed', SEED, 'universe size', len(U))
    named()
    consts = ['a', 'b'] + (['e'] if TH == 'CU' else [])
    tot_eta = 0; bad = 0; nontriv = 0; negs = 0; maxsupp = 0
    orderdiff = [0]
    def leaf(V):
        return ('v', rng.choice(V)) if rng.random() < 0.8 else ('c', rng.choice(consts))
    def ftop(V):
        # an f-headed side with leaves or one more f/g level: makes non-unitary cases frequent
        def arg():
            r = rng.random()
            if r < 0.6:
                return leaf(V)
            if r < 0.85:
                return ('f', leaf(V), leaf(V))
            return ('g', leaf(V), leaf(V))
        return ('f', arg(), arg())
    for n in range(NSYS):
        nv = rng.choice([2, 3, 3, 4])
        V = tuple(['x', 'y', 'z', 'w'][:nv])
        ne = rng.choice([1, 1, 2])
        F = []
        for _ in range(ne):
            r = rng.random()
            if r < 0.55:
                s, t = ftop(V), ftop(V)
            elif r < 0.75:
                s, t = leaf(V), ftop(V)
            else:
                s, t = rand_term(rng, V, 2, consts), rand_term(rng, V, 2, consts)
            F.append((nf(s), nf(t)))
        F = tuple(F)
        Rv = R(F, V)
        maxsupp = max(maxsupp, len(Rv))
        if any(c < 0 for c in Rv.values()):
            negs += 1
        if len(Rv) > 1 or any(c != 1 for c in Rv.values()):
            nontriv += 1
        for vals in itertools.product(U, repeat=len(V)):
            eta = dict(zip(V, vals))
            lhs = sum(c * mu(th, V, eta, U) for th, c in Rv.items())
            rhs = 1 if solves(F, eta) else 0
            tot_eta += 1
            if lhs != rhs:
                bad += 1
                if bad <= 5:
                    print('MISMATCH', F, V, eta, lhs, rhs)
    n_sys, n_bad = order_check()
    print('systems', NSYS, 'ground substitutions', tot_eta, 'mismatches', bad,
          'non-unitary', nontriv, 'with negative coefficient', negs, 'max support', maxsupp)
    print('order check: systems with >= 2 equations reached', n_sys, 'order-dependent', n_bad)
    if bad or n_bad:
        raise AssertionError('check U1 failed: %d mismatches, %d order-dependent systems' % (bad, n_bad))

main()
