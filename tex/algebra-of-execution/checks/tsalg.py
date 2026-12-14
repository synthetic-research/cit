"""The configuration algebra and its operators: the algebra side of the checker.

A graded element is a dict {(n, C): coefficient}.  Here n is the degree in z,
which counts clause uses when every degree is 1, C a canonical configuration
(a tuple of items, see terms.py) and the coefficient a Fraction.  Every
operation drops the terms of degree above a maximum degree N.

This side shares only terms.py (unification and the canonical form) with
the enumeration side, interactions.py.
"""

from fractions import Fraction
from functools import lru_cache

from terms import canonical, rename, substitute, unify

ONE = ()        # the empty configuration [ ], the unit of the algebra


def element(*terms):
    """The graded element sum of c z^n [items] over the triples (c, n, items)."""
    F = {}
    for c, n, items in terms:
        key = (n, canonical(items))
        F[key] = F.get(key, 0) + Fraction(c)
    return clean(F)


def clean(F):
    """Drop the zero coefficients."""
    return {key: c for key, c in F.items() if c != 0}


def add(F, G):
    H = dict(F)
    for key, c in G.items():
        H[key] = H.get(key, 0) + c
    return clean(H)


def scale(c, F):
    return clean({key: c * d for key, d in F.items()})


def subtract(F, G):
    return add(F, scale(-1, G))


# ---------------------------------------------------------------- product

@lru_cache(maxsize=None)
def times(C, D):
    """The product C D of two configurations: concatenate representatives,
    with the variables of D renamed apart from those of C."""
    left = [rename(item, lambda v: ('left', v)) for item in C]
    right = [rename(item, lambda v: ('right', v)) for item in D]
    return canonical(left + right)


def multiply(F, G, N):
    """The product of two graded elements, up to degree N."""
    H = {}
    for (n, C), c in F.items():
        for (m, D), d in G.items():
            if n + m <= N:
                key = (n + m, times(C, D))
                H[key] = H.get(key, 0) + c * d
    return clean(H)


# ------------------------------------------------- the contraction operator

@lru_cache(maxsize=None)
def contract_once(A, C):
    """D_A on one configuration C, as a tuple of pairs (configuration, count).

    D_A C is the sum, over the unordered pairs of positions {p, q} of the
    representative C such that p holds f^+(t) and q holds f^-(u) with f in A,
    and t and u unify with principal unifier theta, of C/{p,q}: the list
    without p and q, with theta applied to the rest.  The items of C share
    their variables: p and q are not renamed apart."""
    result = {}
    for p, ell in enumerate(C):
        if not (ell[0] == 'lit' and ell[1] in A and ell[2] == '+'):
            continue
        for q, m in enumerate(C):
            if not (m[0] == 'lit' and m[1] == ell[1] and m[2] == '-'):
                continue
            theta = unify([(ell[3], m[3])])
            if theta is None:
                continue
            rest = [substitute(theta, C[r]) for r in range(len(C)) if r != p and r != q]
            D = canonical(rest)
            result[D] = result.get(D, 0) + 1
    return tuple(result.items())


def D(A, F):
    """The contraction operator D_A, extended linearly; it keeps degrees."""
    A = frozenset(A)
    H = {}
    for (n, C), c in F.items():
        for C2, count in contract_once(A, C):
            H[(n, C2)] = H.get((n, C2), 0) + c * count
    return clean(H)


def is_free(A, C):
    """Is the configuration C A-free: no literal with its symbol in A?"""
    return not any(item[0] == 'lit' and item[1] in A for item in C)


def pi(A, F):
    """The closure projection: pi_A C = C if C is A-free, 0 otherwise."""
    return {(n, C): c for (n, C), c in F.items() if is_free(A, C)}


# --------------------------------------------- exponential and logarithm

def exp(S, N):
    """e^S = sum of S^k / k!, for S of positive degree, up to degree N."""
    assert all(n >= 1 for n, _ in S)
    result = {(0, ONE): Fraction(1)}
    power = {(0, ONE): Fraction(1)}                # S^k / k!
    for k in range(1, N + 1):
        power = scale(Fraction(1, k), multiply(power, S, N))
        result = add(result, power)
    return result


def log_one_plus(X, N):
    """log(1 + X) = sum of (-1)^(k+1) X^k / k, for X of positive degree."""
    assert all(n >= 1 for n, _ in X)
    result = {}
    power = {(0, ONE): Fraction(1)}                # X^k
    for k in range(1, N + 1):
        power = multiply(power, X, N)
        result = add(result, scale(Fraction((-1) ** (k + 1), k), power))
    return result


# --------------------------------------------- expectation and execution

def expectation(A, F):
    """E_A[F] = pi_A(sum of D_A^k F / k!).  The sum is finite on each
    configuration: every application of D_A removes two literals."""
    total, term, k = dict(F), F, 0
    while term:
        k += 1
        term = scale(Fraction(1, k), D(A, term))
        total = add(total, term)
    return pi(A, total)


def execute(A, S, N):
    """Execution: S_A = log E_A[e^S], for S of positive degree, up to degree N."""
    E = expectation(A, exp(S, N))
    assert E.get((0, ONE)) == 1
    X = {key: c for key, c in E.items() if key != (0, ONE)}
    return log_one_plus(X, N)


# --------------------------------------------- fusion bracket and flow

def bracket(A, F, G, N):
    """The fusion bracket {F, G}_A = D_A(FG) - D_A(F) G - F D_A(G)."""
    return subtract(subtract(D(A, multiply(F, G, N)), multiply(D(A, F), G, N)),
                    multiply(F, D(A, G), N))


def flow(A, S, N):
    """The coefficients Psi_0, Psi_1, ... of Psi_tau(S) = log(e^{tau D_A} e^S),
    from

        Psi_0 = S,    (k+1) Psi_{k+1} = D_A Psi_k + 1/2 sum_{i+j=k} {Psi_i, Psi_j}_A.

    Psi_k has k pairs contracted.  If a clause of degree n has at most r n
    literals with symbol in A, then Psi_k vanishes up to degree N once 2k > r N.
    The list returned ends with the first such Psi_k, which should be 0."""
    r = max((Fraction(sum(1 for e in C if e[0] == 'lit' and e[1] in A), n)
             for n, C in S), default=0)
    last = int(r * N / 2) + 1
    Psi = [S]
    for k in range(last):
        step = D(A, Psi[k])
        for i in range(k + 1):
            step = add(step, scale(Fraction(1, 2), bracket(A, Psi[i], Psi[k - i], N)))
        Psi.append(scale(Fraction(1, k + 1), step))
    return Psi


# ------------------------------------------------------------ augmentation

def augmentation(F):
    """The augmentation, epsilon(C) = 1 for every configuration C, applied
    degree by degree: the series {n: sum of the coefficients in degree n}."""
    series = {}
    for (n, _), c in F.items():
        series[n] = series.get(n, 0) + c
    return {n: c for n, c in series.items() if c != 0}
