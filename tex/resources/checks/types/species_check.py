# Exact check of the decomposition of Lemma types:lem-rank-one(1) (Section 8.7).
#   Psi(u) = sum_N u^N N! [al^N be^N] e^{H(al,be)}   (Lemma types:lem-pairing, one flow of weight u)
#   log Psi = C0 + C1 when every class has cycle rank <= 1, where
#   S = H_x(uK,uS), K = H_y(uK,uS) (planted trees), C0 = H(uK,uS) - u S K,
#   J = [[u H_xy, u H_xx], [u H_yy, u H_xy]] at (uK,uS), C1 = sum_n tr(J^n)/(2n).
# Exact rationals, power series in u truncated at order NMAX.  Run: python3 -I -B species_check.py
# The last case, with classes of cycle rank 2, must differ.  A failed comparison
# stops the script with an AssertionError.
from fractions import Fraction as Fr

NMAX = 7


def smul(a, b):
    c = [Fr(0)] * (NMAX + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(NMAX + 1 - i):
                c[i + j] += x * b[j]
    return c


def sadd(a, b):
    return [x + y for x, y in zip(a, b)]


def sscale(a, s):
    return [x * s for x in a]


def ushift(a):  # multiply by u
    return [Fr(0)] + a[:-1]


def const(c):
    return [Fr(c)] + [Fr(0)] * NMAX


def spow(a, n):
    r = const(1)
    for _ in range(n):
        r = smul(r, a)
    return r


def evalpoly(P, x, y):  # P: dict (k,l)->coef ; x,y power series
    r = const(0)
    for (k, l), c in P.items():
        if c:
            r = sadd(r, sscale(smul(spow(x, k), spow(y, l)), c))
    return r


def deriv(P, var):
    Q = {}
    for (k, l), c in P.items():
        if var == 'x' and k > 0:
            Q[(k - 1, l)] = Q.get((k - 1, l), 0) + c * k
        if var == 'y' and l > 0:
            Q[(k, l - 1)] = Q.get((k, l - 1), 0) + c * l
    return Q


def psi_direct(H):
    # e^H truncated to degree <= NMAX in each variable
    def mul2(A, B):
        C = {}
        for (a1, b1), c1 in A.items():
            for (a2, b2), c2 in B.items():
                a, b = a1 + a2, b1 + b2
                if a <= NMAX and b <= NMAX:
                    C[(a, b)] = C.get((a, b), 0) + c1 * c2
        return C
    res = {(0, 0): Fr(1)}
    term = {(0, 0): Fr(1)}
    for n in range(1, 2 * NMAX + 1):
        term = mul2(term, H)
        term = {k: v / n for k, v in term.items()}
        for k, v in term.items():
            res[k] = res.get(k, 0) + v
    fact = 1
    out = []
    for N in range(NMAX + 1):
        if N > 0:
            fact *= N
        out.append(fact * res.get((N, N), Fr(0)))
    return out


def sexp(a):
    assert a[0] == 0
    r = const(1)
    term = const(1)
    for n in range(1, NMAX + 1):
        term = sscale(smul(term, a), Fr(1, n))
        r = sadd(r, term)
    return r


def psi_species(H):
    Hx, Hy = deriv(H, 'x'), deriv(H, 'y')
    Hxx, Hxy, Hyy = deriv(Hx, 'x'), deriv(Hx, 'y'), deriv(Hy, 'y')
    S, K = const(0), const(0)
    for _ in range(NMAX + 3):
        x, y = ushift(K), ushift(S)
        S, K = evalpoly(Hx, x, y), evalpoly(Hy, x, y)
    x, y = ushift(K), ushift(S)
    C0 = sadd(evalpoly(H, x, y), sscale(ushift(smul(S, K)), -1))
    J = [[ushift(evalpoly(Hxy, x, y)), ushift(evalpoly(Hxx, x, y))],
         [ushift(evalpoly(Hyy, x, y)), ushift(evalpoly(Hxy, x, y))]]
    def mmul(A, B):
        return [[sadd(smul(A[i][0], B[0][j]), smul(A[i][1], B[1][j])) for j in range(2)] for i in range(2)]
    C1 = const(0)
    P = J
    for n in range(1, NMAX + 1):
        C1 = sadd(C1, sscale(sadd(P[0][0], P[1][1]), Fr(1, 2 * n)))
        P = mmul(P, J)
    return sexp(sadd(C0, C1))


CASES = [
    ('x + y + xy', {(1, 0): Fr(1), (0, 1): Fr(1), (1, 1): Fr(1, 2)}, True),
    ('x + 2y^2', {(1, 0): Fr(1), (0, 2): Fr(2)}, True),
    ('x + y^3/3 + xy', {(1, 0): Fr(1), (0, 3): Fr(1, 3), (1, 1): Fr(1)}, True),
    ('x + x y^2 (cycle-type b-hubs)', {(1, 0): Fr(1), (1, 2): Fr(1, 3)}, True),
    ('x^2 + y^2 + xy + x + y', {(2, 0): Fr(1), (0, 2): Fr(1), (1, 1): Fr(1), (1, 0): Fr(1), (0, 1): Fr(1)}, True),
    ('x + y + x^2 y', {(1, 0): Fr(1), (0, 1): Fr(1), (2, 1): Fr(1, 2)}, True),
    # excess: n10 = 2 n02 + 2 n13 in a balanced multiset, so the excess sum is -n02 <= 0: rank <= 1
    ('x + y^2/2 + x y^3/5 (fan + b-hub)', {(1, 0): Fr(1), (0, 2): Fr(1, 2), (1, 3): Fr(1, 5)}, True),
    ('CONTROL x + y + x^2 y^2 (rank-2 classes)', {(1, 0): Fr(1), (0, 1): Fr(1), (2, 2): Fr(1)}, False),
]

for name, H, expect in CASES:
    a, b = psi_direct(H), psi_species(H)
    ok = (a == b)
    print(name, '| match:', ok, '| expected match:', expect)
    assert ok == expect, name
    if not ok:
        print('   direct :', [str(t) for t in a])
        print('   species:', [str(t) for t in b])
