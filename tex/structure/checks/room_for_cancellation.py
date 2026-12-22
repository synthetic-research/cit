#!/usr/bin/env python3
"""room_for_cancellation.py: the numbers in the proof of Proposition "Room for
cancellation" (label one-partner:room, Appendix B of Paper I).

For K <= 8 the proof computes, by hand, from recursions that it states:

  a_2(n), n = 1..8, by
      a_2(n) = n n! - sum_{k=1}^{n-1} (n-k)! a_2(k);
  beta_2(N), N = 1..8, by
      N beta_2(N) = a_2(N) - sum_{d | N, d < N} d beta_2(d);
  beta_r(2) = 2^(r-1) - 1, from the coefficient of z^2 in the definition of
      the Witt exponents;
  delta_{K,K}, K = 2..8, by the definition in the statement:
      delta_{1,1} = -1, delta_{1,2} = 1,
      delta_{K,K} = - sum_{V | K, V < K} sum_{r >= 2} delta_{V,r} beta_r(K/V),
      and delta_{V,r} = 0 for every other pair;
  and it compares |delta_{K,K}| with n_{K,K} = 2 a_2(K - 1).

Part 1 recomputes every one of these numbers from the same recursions and
compares each with the value printed in the proof. Part 2 checks the
recursions against the definitions, for small arguments:

  (A) the Witt exponents beta_r(N), for r, N = 1..8, from their definition,
      sum_{n >= 0} (n!)^(r-1) z^n = prod_{N >= 1} (1 - z^N)^(-beta_r(N)),
      solved coefficient by coefficient; with them, the display of the
      statement for K = 1..8;
  (B) tr_2(n), the number of pairs of permutations of {1, ..., n} that act
      transitively, for n = 1..6, by enumeration, and a_2(n) = tr_2(n)/(n-1)!.

The arithmetic is exact, on integers. Any mismatch raises an exception, so the
script then stops with a traceback and a nonzero exit status. Standard library
only; no arguments.
"""
import itertools
import math

K_MAX = 8        # the proof's table runs over K = 2..8, so n, N <= 8
R_MAX = 8        # Witt exponents beta_r(N) from the definition for r <= R_MAX
TR_MAX = 6       # tr_2(n) by enumeration for n <= TR_MAX: (6!)^2 pairs

# The values printed in the proof of Proposition "Room for cancellation".
PRINTED_A2 = [1, 3, 13, 71, 461, 3447, 29093, 273343]      # a_2(1..8)
PRINTED_BETA2 = [1, 1, 4, 17, 92, 572, 4156, 34159]       # beta_2(1..8)
PRINTED_DELTA = {4: -16, 6: -556, 8: -34030}              # delta_{K,K}
PRINTED_ABS_DELTA = [1, 4, 16, 92, 556, 4156, 34030]      # |delta_{K,K}|, K = 2..8
PRINTED_BOUND = [2, 6, 26, 142, 922, 6894, 58186]         # 2 a_2(K-1), K = 2..8
PRIMES = [2, 3, 5, 7]          # where the proof says delta_{K,K} = -beta_2(K)
# n_{1,1} and n_{1,2}, from Lemma "Minimal interactions of the largest rank",
# as the proof quotes it.
N_11, N_12 = 2, 1


class Mismatch(Exception):
    """A computed number differs from the printed one, or a recursion from a
    definition."""


class Checker:
    def __init__(self):
        self.count = 0

    def equal(self, what, computed, expected, source):
        """Compare a computed value with the expected one, which source names."""
        if computed != expected:
            raise Mismatch('%s = %r, but %s is %r'
                           % (what, computed, source, expected))
        self.count += 1
        print('%s = %r, equal to %s' % (what, computed, source))

    def at_most(self, what, small, bound, large):
        """Check small <= large, where bound names large."""
        if not small <= large:
            raise Mismatch('%s = %r exceeds %s = %r'
                           % (what, small, bound, large))
        self.count += 1
        print('%s = %r <= %s = %r' % (what, small, bound, large))


def exact_quotient(num, den, what):
    q, rem = divmod(num, den)
    if rem:
        raise Mismatch('%s: %r is not a multiple of %r' % (what, num, den))
    return q


# ---------------------------------------------------------------------------
# Part 1: the recursions as the proof states them

def a2_by_recursion(n_max):
    """a_2(n) = n n! - sum_{k=1}^{n-1} (n-k)! a_2(k), for n = 1..n_max."""
    a = {}
    for n in range(1, n_max + 1):
        a[n] = n * math.factorial(n) - sum(
            math.factorial(n - k) * a[k] for k in range(1, n))
    return a


def beta2_by_recursion(a, n_max):
    """N beta_2(N) = a_2(N) - sum_{d | N, d < N} d beta_2(d), N = 1..n_max."""
    b = {}
    for N in range(1, n_max + 1):
        rest = a[N] - sum(d * b[d] for d in range(1, N) if N % d == 0)
        b[N] = exact_quotient(rest, N, 'N beta_2(N) at N = %d' % N)
    return b


def deltas(beta, k_max):
    """delta_{V,r} as defined in the statement, for V <= k_max; beta(r, m)
    gives beta_r(m). Pairs not in the dictionary have delta 0."""
    delta = {(1, 1): -1, (1, 2): 1}
    for K in range(2, k_max + 1):
        total = 0
        for (V, r), d in sorted(delta.items()):
            if V < K and K % V == 0 and r >= 2:
                total += d * beta(r, K // V)
        delta[(K, K)] = -total
    return delta


def part1(check):
    print('Part 1: the numbers of the proof, from its recursions')
    ns = range(1, K_MAX + 1)
    a = a2_by_recursion(K_MAX)
    b2 = beta2_by_recursion(a, K_MAX)
    check.equal('a_2(1..8)', [a[n] for n in ns], PRINTED_A2,
                'the printed values')
    check.equal('beta_2(1..8)', [b2[N] for N in ns], PRINTED_BETA2,
                'the printed values')

    used = set()

    def beta(r, m):
        # The two sources of Witt exponents in the proof: the recursion for
        # r = 2, and beta_r(2) = 2^(r-1) - 1 from the coefficient of z^2.
        used.add((r, m))
        if r == 2:
            return b2[m]
        if m == 2:
            return 2 ** (r - 1) - 1
        raise Mismatch('the proof gives no value for beta_%d(%d)' % (r, m))

    delta = deltas(beta, K_MAX)
    print('Witt exponents beta_r(m) used, as (r, m): %s' % sorted(used))
    for K in PRIMES:
        check.equal('delta_{%d,%d}' % (K, K), delta[(K, K)], -b2[K],
                    '-beta_2(%d)' % K)
    # The three displays of the proof, as printed, with beta_3(2) = 2^2 - 1
    # and beta_4(2) = 2^3 - 1.
    d22, d33, d44 = delta[(2, 2)], delta[(3, 3)], delta[(4, 4)]
    shown = {
        4: -(b2[4] + d22 * b2[2]),
        6: -(b2[6] + d22 * b2[3] + d33 * (2 ** 2 - 1)),
        8: -(b2[8] + d22 * b2[4] + d44 * (2 ** 3 - 1)),
    }
    for K in sorted(PRINTED_DELTA):
        check.equal('delta_{%d,%d} by the definition' % (K, K),
                    delta[(K, K)], PRINTED_DELTA[K], 'the printed value')
        check.equal('delta_{%d,%d} by the display of the proof' % (K, K),
                    shown[K], PRINTED_DELTA[K], 'the printed value')
    ks = range(2, K_MAX + 1)
    check.equal('|delta_{K,K}|, K = 2..8', [abs(delta[(K, K)]) for K in ks],
                PRINTED_ABS_DELTA, 'the printed values')
    check.equal('2 a_2(K - 1), K = 2..8', [2 * a[K - 1] for K in ks],
                PRINTED_BOUND, 'the printed values')
    check.at_most('|delta_{1,1}|', abs(delta[(1, 1)]), 'n_{1,1}', N_11)
    check.at_most('|delta_{1,2}|', abs(delta[(1, 2)]), 'n_{1,2}', N_12)
    for K in ks:
        check.at_most('|delta_{%d,%d}|' % (K, K), abs(delta[(K, K)]),
                      '2 a_2(%d)' % (K - 1), 2 * a[K - 1])
    nonzero = sorted(p for p, d in delta.items() if d)
    check.equal('the pairs (V, r) with delta_{V,r} nonzero', nonzero,
                [(1, 1), (1, 2)] + [(K, K) for K in ks],
                '(1, 1), (1, 2) and the (K, K), K = 2..8')
    return a, b2, delta


# ---------------------------------------------------------------------------
# Part 2: the recursions against the definitions

def inverse_power(beta, step, n_max):
    """The coefficients of (1 - z^step)^(-beta) up to z^n_max: the
    coefficient of x^j in (1 - x)^(-beta) is beta (beta+1) ... (beta+j-1) / j!,
    for every integer beta."""
    c = [0] * (n_max + 1)
    for j in range(n_max // step + 1):
        num = 1
        for i in range(j):
            num *= beta + i
        c[j * step] = exact_quotient(num, math.factorial(j), 'binomial')
    return c


def multiply(f, g, n_max):
    return [sum(f[i] * g[n - i] for i in range(n + 1)) for n in range(n_max + 1)]


def witt_by_definition(r, n_max):
    """beta_r(1..n_max) from sum_n (n!)^(r-1) z^n = prod_N (1-z^N)^(-beta_r(N)).

    The coefficient of z^N on the right is beta_r(N) plus that of the product
    over N' < N, as (1 - z^N)^(-beta) = 1 + beta z^N + ...; so each beta_r(N)
    is solved in turn, and the whole product is compared with the series."""
    series = [math.factorial(n) ** (r - 1) for n in range(n_max + 1)]
    beta = {}
    product = [1] + [0] * n_max
    for N in range(1, n_max + 1):
        beta[N] = series[N] - product[N]
        product = multiply(product, inverse_power(beta[N], N, n_max), n_max)
    if product != series:
        raise Mismatch('r = %d: the product differs from the series' % r)
    return beta


def transitive_pairs(n):
    """The number of pairs (s, t) of permutations of {0, ..., n-1} under which
    the orbit of 0 is everything. The group that s and t generate is finite,
    so the orbit is the closure of {0} under s and t."""
    perms = list(itertools.permutations(range(n)))
    count = 0
    for s in perms:
        for t in perms:
            seen = {0}
            todo = [0]
            while todo:
                v = todo.pop()
                for w in (s[v], t[v]):
                    if w not in seen:
                        seen.add(w)
                        todo.append(w)
            count += len(seen) == n
    return count


def part2(check, a, b2, delta):
    print('Part 2: the recursions against the definitions')
    beta = {r: witt_by_definition(r, K_MAX) for r in range(1, R_MAX + 1)}
    ns = range(1, K_MAX + 1)
    rs = range(1, R_MAX + 1)
    check.equal('beta_2(1..8) by the definition', [beta[2][N] for N in ns],
                [b2[N] for N in ns], 'the recursion')
    check.equal('sum_{N | n} N beta_2(N) by the definition, n = 1..8',
                [sum(N * beta[2][N] for N in range(1, n + 1) if n % N == 0)
                 for n in ns],
                [a[n] for n in ns], 'a_2(1..8) by the recursion')
    check.equal('beta_r(2) by the definition, r = 1..8',
                [beta[r][2] for r in rs], [2 ** (r - 1) - 1 for r in rs],
                '2^(r-1) - 1')
    check.equal('beta_r(1) by the definition, r = 1..8',
                [beta[r][1] for r in rs], [1] * R_MAX, '1')
    check.equal('beta_1(1..8) by the definition', [beta[1][N] for N in ns],
                [1] + [0] * (K_MAX - 1), '1, then 0')
    # The display of the statement, with every beta from the definition.
    sums = [sum(d * beta[r][K // V] for (V, r), d in delta.items()
                if K % V == 0 and r >= 1)
            for K in range(1, K_MAX + 1)]
    check.equal('sum_{V | K} sum_{r >= 1} delta_{V,r} beta_r(K/V), K = 1..8',
                sums, [0] * K_MAX, '0')
    tr = [transitive_pairs(n) for n in range(1, TR_MAX + 1)]
    print('tr_2(1..%d) by enumeration = %r' % (TR_MAX, tr))
    check.equal('tr_2(n)/(n-1)!, n = 1..%d' % TR_MAX,
                [exact_quotient(tr[n - 1], math.factorial(n - 1), 'tr_2(n)')
                 for n in range(1, TR_MAX + 1)],
                [a[n] for n in range(1, TR_MAX + 1)],
                'a_2(1..%d) by the recursion' % TR_MAX)


def main():
    check = Checker()
    a, b2, delta = part1(check)
    part2(check, a, b2, delta)
    print('%d comparisons, all agree' % check.count)


if __name__ == '__main__':
    main()
