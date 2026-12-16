"""The labelled configuration algebra: the algebra side.

A graded element is a dict {(n, C): coefficient} as in tsalg.py, where C is
now an encoded canonical labelled configuration (see labterms.py).  The
product, exp and log of tsalg.py work unchanged on encoded configurations
(the product renames the variables of the values apart; frozen labels have
no variables).  This file adds the labelled operators:

    D_B          contraction: admissible by the labels, solvable by the values
    pi_{B,Req(O)} keeps the configurations with no occurrence on B that is
                 required relative to O
    E_{B,O}      = pi_{B,Req(O)} e^{D_B}
    S_{B,O}      = log E_{B,O}[e^S], the execution of S on B relative to O

It shares terms.py and labterms.py with the enumeration side (labinter.py),
and never imports it.
"""

from fractions import Fraction
from functools import lru_cache

import labterms                                     # noqa: F401  (sets sys.path)
import tsalg
from labterms import complementary, decode, lcanonical, required
from terms import canonical, substitute, unify

ONE = tsalg.ONE
add, scale, subtract, clean = tsalg.add, tsalg.scale, tsalg.subtract, tsalg.clean
multiply, exp, log_one_plus = tsalg.multiply, tsalg.exp, tsalg.log_one_plus


def element(*terms):
    """sum of c z^n [litems] over triples (c, n, litems); litems a list of
    pairs (value, label)."""
    F = {}
    for c, n, litems in terms:
        key = (n, lcanonical(litems))
        F[key] = F.get(key, 0) + Fraction(c)
    return clean(F)


# ------------------------------------------------- the contraction operator

@lru_cache(maxsize=None)
def contract_once(B, C):
    """D_B on one encoded configuration C, as a tuple of pairs (configuration, count).

    The sum runs over the unordered pairs of positions {p, q} whose labels
    are complementary literals with their symbol in B (one label is +, the
    other -), and whose values' arguments unify, the values sharing their
    variables (not renamed apart).  Each contributes C/{p,q}: the list without
    p and q, the principal unifier applied to the other values, the labels
    unchanged.  A value that is not a literal has no argument: such a pair is
    not solvable (this can only happen when (W1) fails)."""
    items = decode(C)
    result = {}
    for p, (vp, lp) in enumerate(items):
        if not (lp[0] == 'lit' and lp[1] in B and lp[2] == '+'):
            continue
        for q, (vq, lq) in enumerate(items):
            if q == p or not (lq[0] == 'lit' and lq[1] == lp[1] and lq[2] == '-'):
                continue
            if not complementary(lp, lq):
                continue                     # not admissible
            if vp[0] != 'lit' or vq[0] != 'lit':
                continue                     # no arguments to equate
            theta = unify([(vp[3], vq[3])])
            if theta is None:
                continue                     # not solvable
            rest = [('pair', substitute(theta, v), l)
                    for r, (v, l) in enumerate(items) if r != p and r != q]
            D2 = canonical(rest)
            result[D2] = result.get(D2, 0) + 1
    return tuple(result.items())


def D(B, F):
    """The contraction operator D_B, extended linearly; it keeps degrees."""
    B = frozenset(B)
    H = {}
    for (n, C), c in F.items():
        for C2, count in contract_once(B, C):
            H[(n, C2)] = H.get((n, C2), 0) + c * count
    return clean(H)


# ------------------------------------------------------------- projection

@lru_cache(maxsize=None)
def has_required(B, O, C):
    """Has the encoded configuration C an occurrence required on B relative to O?"""
    return any(required(B, O, label) for _, label in decode(C))


def pi(B, O, F):
    """pi_{B,Req(O)}: keep the configurations with no required occurrence."""
    B, O = frozenset(B), frozenset(O)
    return {(n, C): c for (n, C), c in F.items() if not has_required(B, O, C)}


# ---------------------------------------------- expectation and execution

def expectation(B, O, F):
    """E_{B,O}[F] = pi_{B,Req(O)}(sum of D_B^k F / k!).  The sum is finite: each
    application of D_B removes two items."""
    total, term, k = dict(F), F, 0
    while term:
        k += 1
        term = scale(Fraction(1, k), D(B, term))
        total = add(total, term)
    return pi(B, O, total)


def execute(B, O, S, N):
    """S_{B,O} = log E_{B,O}[e^S], for S of positive degree, up to degree N."""
    E = expectation(B, O, exp(S, N))
    assert E.get((0, ONE)) == 1
    X = {key: c for key, c in E.items() if key != (0, ONE)}
    return log_one_plus(X, N)
