"""The series mu(P_A) of an execution, by enumeration of interactions: the
combinatorial side of the checker.

A programme P, which presents the series mu(P) = sum of w_i z^(n_i) C_i,
is given as a list of clauses (w_i, n_i, items_i).  Each position in the
list is a clause label, and items_i is the fixed representative list of its
configuration.  Two labels
may carry the same configuration: they are still different clauses.

This side shares only terms.py (unification and the canonical form) with
the algebra side, tsalg.py.  It never forms products of configurations,
applies D_A, or takes exponentials or logarithms.
"""

from fractions import Fraction
from itertools import permutations, product

from terms import canonical, rename, substitute, unify


def multiplicity_vectors(degrees, N):
    """All vectors m, not all zero, with sum of m_i * degrees[i] <= N."""
    def extend(i, budget):
        if i == len(degrees):
            yield ()
            return
        for m in range(budget // degrees[i] + 1):
            for rest in extend(i + 1, budget - m * degrees[i]):
                yield (m,) + rest
    for m in extend(0, N):
        if any(m):
            yield m


def renamed_apart(items, j):
    """Instance number j of a clause: its variables x_v become x_(j, v)."""
    return [rename(item, lambda v: (j, v)) for item in items]


def same_clause_bijections(labels):
    """The bijections g of the instances 0, ..., k-1 that keep the clause:
    labels[g[j]] == labels[j]."""
    blocks = {}
    for j, label in enumerate(labels):
        blocks.setdefault(label, []).append(j)
    blocks = list(blocks.values())
    result = []
    for images in product(*[permutations(block) for block in blocks]):
        g = [None] * len(labels)
        for block, image in zip(blocks, images):
            for j, gj in zip(block, image):
                g[j] = gj
        result.append(tuple(g))
    return result


def is_connected(k, matching):
    """Do the pairs connect the instances 0, ..., k-1?"""
    neighbours = {j: set() for j in range(k)}
    for (j, _), (l, _) in matching:
        neighbours[j].add(l)
        neighbours[l].add(j)
    reached, frontier = {0}, [0]
    while frontier:
        j = frontier.pop()
        for l in neighbours[j] - reached:
            reached.add(l)
            frontier.append(l)
    return len(reached) == k


def execution(A, clauses, N, groupoid_weight=True):
    """mu(P_A) up to degree N, as {(degree, residual): coefficient}, with counts.

    An interaction is a list of instances (clauses, renamed apart) with a
    matching: disjoint pairs of occurrences (instance, position) holding
    f^+(.) and f^-(.) with the same f in A.  For each multiset of clauses
    the instances are listed clause by clause; the complete matchings on A are
    the choices, for each f in A, of a bijection from the f^+ occurrences to
    the f^- occurrences.  The connected ones are sorted into isomorphism
    classes by applying every bijection of same-clause instances, which also
    counts Aut.  Each solvable class adds w z^deg / |Aut| R, where R is the
    residual: the unmatched occurrences with the principal unifier applied.
    With groupoid_weight=False a class adds w z^deg R instead (for C8)."""
    A = set(A)
    result = {}
    counts = {'complete matchings': 0, 'classes': 0, 'solvable classes': 0,
              'solvable classes with |Aut| > 1': 0}
    for m in multiplicity_vectors([n for _, n, _ in clauses], N):
        labels = [i for i, mi in enumerate(m) for _ in range(mi)]
        instances = [renamed_apart(clauses[i][2], j) for j, i in enumerate(labels)]
        plus, minus = {}, {}
        for j, items in enumerate(instances):
            for p, item in enumerate(items):
                if item[0] == 'lit' and item[1] in A:
                    side = plus if item[2] == '+' else minus
                    side.setdefault(item[1], []).append((j, p))
        symbols = sorted(set(plus) | set(minus))
        if any(len(plus.get(f, [])) != len(minus.get(f, [])) for f in symbols):
            continue            # no matching on A is complete
        if len(labels) > 1 and any(not any(item[0] == 'lit' and item[1] in A for item in items)
                                   for items in instances):
            continue            # an instance with no literal on A is isolated
        weight = Fraction(1)
        for (w, _, _), mi in zip(clauses, m):
            weight *= Fraction(w) ** mi
        degree = sum(n * mi for (_, n, _), mi in zip(clauses, m))
        group = same_clause_bijections(labels)
        seen = set()
        for images in product(*[permutations(minus[f]) for f in symbols]):
            matching = frozenset(pq for f, image in zip(symbols, images)
                                 for pq in zip(plus[f], image))
            counts['complete matchings'] += 1
            if matching in seen or not is_connected(len(labels), matching):
                continue
            orbit, automorphisms = set(), 0
            for g in group:
                image = frozenset(((g[j], p), (g[l], q)) for (j, p), (l, q) in matching)
                orbit.add(image)
                if image == matching:
                    automorphisms += 1
            assert automorphisms * len(orbit) == len(group)
            seen |= orbit
            counts['classes'] += 1
            theta = unify([(instances[j][p][3], instances[l][q][3])
                           for (j, p), (l, q) in matching])
            if theta is None:
                continue        # not solvable
            counts['solvable classes'] += 1
            counts['solvable classes with |Aut| > 1'] += automorphisms > 1
            matched = {occurrence for pq in matching for occurrence in pq}
            residual = canonical([substitute(theta, item)
                                  for j, items in enumerate(instances)
                                  for p, item in enumerate(items)
                                  if (j, p) not in matched])
            if groupoid_weight:
                c = weight / automorphisms
            else:
                c = weight
            key = (degree, residual)
            result[key] = result.get(key, 0) + c
    return {key: c for key, c in result.items() if c != 0}, counts
