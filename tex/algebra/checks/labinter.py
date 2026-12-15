"""Execution of programmes relative to a set of obligations, by enumeration
of interactions: the enumeration side for the labelled algebra.

A programme X with trivial groups is given as a Programme: a list of
clauses (w, n, C), C an encoded canonical labelled configuration
(labterms.py), w > 0 its weight and n its degree, and a support, a
frozenset of frozen items: the obligations that are not labels.  Its
obligations are ob(X) = labels(X) u support.

This side shares only terms.py and labterms.py with the algebra side
(labalg.py, tsalg.py): it never forms products, applies D_B, or takes
exponentials or logarithms.
"""

from fractions import Fraction
from itertools import permutations, product

import labterms                                     # noqa: F401  (sets sys.path)
from labterms import complementary, decode, required
from terms import canonical, rename, substitute, unify


class Programme:
    """A programme with trivial groups: clauses (w, n, C) and a support (frozen items)."""

    def __init__(self, clauses, support=frozenset()):
        self.clauses = [(Fraction(w), n, C) for w, n, C in clauses]
        self.support = frozenset(support)

    def labels(self):
        return frozenset(label for _, _, C in self.clauses for _, label in decode(C))

    def ob(self):
        return self.labels() | self.support

    def __add__(self, other):
        return Programme(self.clauses + other.clauses, self.support | other.support)

    def presented(self):
        """The series S(X) = sum of w z^n [C]."""
        S = {}
        for w, n, C in self.clauses:
            S[(n, C)] = S.get((n, C), 0) + w
        return {key: c for key, c in S.items() if c != 0}


# ------------------------------------------------------------- helpers

def same_clause_bijections(indices):
    """The bijections g of the instances 0, ..., k-1 with indices[g[j]] == indices[j]."""
    blocks = {}
    for j, index in enumerate(indices):
        blocks.setdefault(index, []).append(j)
    blocks = list(blocks.values())
    result = []
    for images in product(*[permutations(block) for block in blocks]):
        g = [None] * len(indices)
        for block, image in zip(blocks, images):
            for j, gj in zip(block, image):
                g[j] = gj
        result.append(tuple(g))
    return result


def is_connected(k, links):
    neighbours = {j: set() for j in range(k)}
    for (j, _), (l, _) in links:
        neighbours[j].add(l)
        neighbours[l].add(j)
    reached, frontier = {0}, [0]
    while frontier:
        j = frontier.pop()
        for l in neighbours[j] - reached:
            reached.add(l)
            frontier.append(l)
    return len(reached) == k


def vectors(sizes, budget, allowed):
    """All vectors m over the clauses with sum m_i sizes[i] <= budget,
    m_i = 0 unless allowed[i].  The recursion runs over the allowed clauses
    only (and only those with sizes[i] <= budget), so its depth stays small."""
    free = [i for i in range(len(sizes)) if allowed[i] and sizes[i] <= budget]

    def extend(k, left):
        if k == len(free):
            yield {}
            return
        i = free[k]
        for m in range(left // sizes[i] + 1):
            for rest in extend(k + 1, left - m * sizes[i]):
                if m:
                    rest = dict(rest)
                    rest[i] = m
                yield rest
    for chosen in extend(0, budget):
        yield tuple(chosen.get(i, 0) for i in range(len(sizes)))


def matchings(occurrences, partners, needed):
    """All sets of disjoint links (each a pair (plus end, minus end)) that
    link every occurrence in `needed`.  occurrences is an ordered list;
    partners[o] lists the possible other ends of a link at o that come later
    in the order.  Each set is produced once: at the first undecided
    occurrence we either leave it unlinked for good (if it is not needed) or
    link it to a later free partner."""
    order = {o: i for i, o in enumerate(occurrences)}
    used = set()
    links = []

    def search(i):
        while i < len(occurrences) and occurrences[i] in used:
            i += 1
        if i == len(occurrences):
            yield frozenset(links)
            return
        o = occurrences[i]
        if o not in needed:
            yield from search(i + 1)
        used.add(o)
        for o2 in partners[o]:
            if o2 in used or order[o2] < i:
                continue
            used.add(o2)
            links.append((o, o2) if o[2] == '+' else (o2, o))
            yield from search(i + 1)
            links.pop()
            used.discard(o2)
        used.discard(o)

    yield from search(0)


# ------------------------------------------------------- weighted execution

def weighted_image(B, O, clauses, N, keep_classes=False, tags=None):
    """mu_{B,O}(X) up to degree N, X the programme with these clauses: the
    sum, over the classes of accepted interactions over X on B relative to
    O, of w / |Aut| z^deg times the residual.  With O = ob(X) it is the
    series of mu(X_B).

    Returns ({(degree, residual): coefficient}, counts), and with
    keep_classes=True also the list of accepted classes as triples
    (degree, residual, w / |Aut|).  With `tags` (one per clause), counts also
    records the sets of tags of the instances of the accepted classes.

    An interaction: instances (copies of clauses, values renamed apart per
    instance, labels as they are) and disjoint links between occurrences
    whose labels are complementary literals with their symbol in B (loops in
    one instance and parallel links allowed).  Accepted: also solvable (the
    value arguments at the ends of the links have a common unifier),
    complete (every occurrence required on B relative to O is linked) and
    connected.  Classes are orbits under bijections of instances that keep
    the clause; the residual is the unlinked occurrences, values under the
    principal unifier, labels unchanged."""
    B, O = frozenset(B), frozenset(O)
    info = []
    for w, n, C in clauses:
        items = decode(C)
        linkable = [p for p, (_, l) in enumerate(items) if l[0] == 'lit' and l[1] in B]
        needed = [p for p in linkable if required(B, O, items[p][1])]
        info.append((items, linkable, needed))
    all_linkable = [info[i][0][p][1] for i in range(len(clauses)) for p in info[i][1]]

    def has_partner(label):
        return any(complementary(label, other) for other in all_linkable)

    # a clause with a required occurrence that no label of the clauses can
    # complement is never in an accepted interaction; a clause none of whose
    # occurrences can be linked appears only alone
    alive = [all(has_partner(items[p][1]) for p in needed) for items, _, needed in info]
    linkable_somewhere = [alive[i] and any(has_partner(info[i][0][p][1]) for p in info[i][1])
                          for i in range(len(clauses))]

    result, classes = {}, []
    counts = {'multisets': 0, 'matchings': 0, 'classes': 0, 'accepted classes': 0,
              'accepted classes with |Aut| > 1': 0, 'largest class size': 0,
              'tag sets': set()}
    sizes = [n for _, n, _ in clauses]
    candidates = []
    for i in range(len(clauses)):
        if alive[i] and sizes[i] <= N:
            candidates.append(tuple(1 if j == i else 0 for j in range(len(clauses))))
    for m in vectors(sizes, N, linkable_somewhere):
        if sum(m) >= 2:
            candidates.append(m)

    for m in candidates:
        indices = [i for i, mi in enumerate(m) for _ in range(mi)]
        k = len(indices)
        instances = []
        for j, i in enumerate(indices):
            items = info[i][0]
            instances.append([(rename(v, lambda name, j=j: (j, name)), l) for v, l in items])
        # occurrences (j, p, sign) of linkable positions
        occurrences, needed = [], set()
        for j, i in enumerate(indices):
            for p in info[i][1]:
                o = (j, p, instances[j][p][1][2])
                occurrences.append(o)
                if p in info[i][2]:
                    needed.add(o)
        # quick count test: each needed + needs a distinct - of its symbol, and back
        ok = True
        for f in {instances[j][p][1][1] for j, p, _ in occurrences}:
            for s, t in (('+', '-'), ('-', '+')):
                need = sum(1 for o in needed if o[2] == s and instances[o[0]][o[1]][1][1] == f)
                have = sum(1 for o in occurrences if o[2] == t and instances[o[0]][o[1]][1][1] == f)
                if need > have:
                    ok = False
        if not ok:
            continue
        position = {o: i for i, o in enumerate(occurrences)}
        partners = {}
        for o in occurrences:
            lo = instances[o[0]][o[1]][1]
            partners[o] = [o2 for o2 in occurrences
                           if position[o2] > position[o]
                           and complementary(lo, instances[o2[0]][o2[1]][1])]
        if k > 1:
            touched = {o for o in occurrences if partners[o]}
            touched |= {o2 for o in occurrences for o2 in partners[o]}
            if any(not any(o[0] == j for o in touched) for j in range(k)):
                continue    # an instance with no possible link is isolated
        counts['multisets'] += 1
        weight = Fraction(1)
        for (w, _, _), mi in zip(clauses, m):
            weight *= w ** mi
        degree = sum(n * mi for (_, n, _), mi in zip(clauses, m))
        group = None
        seen = set()
        for links in matchings(occurrences, partners, needed):
            counts['matchings'] += 1
            plain = frozenset(((a[0], a[1]), (b[0], b[1])) for a, b in links)
            if plain in seen or not is_connected(k, plain):
                continue
            if group is None:
                group = same_clause_bijections(indices)
            orbit, automorphisms = set(), 0
            for g in group:
                image = frozenset(((g[j], p), (g[l], q)) for (j, p), (l, q) in plain)
                orbit.add(image)
                if image == plain:
                    automorphisms += 1
            assert automorphisms * len(orbit) == len(group)
            seen |= orbit
            counts['classes'] += 1
            equations = []
            solvable = True
            for (j, p), (l, q) in plain:
                vp, vq = instances[j][p][0], instances[l][q][0]
                if vp[0] != 'lit' or vq[0] != 'lit':
                    solvable = False         # a value with no argument ((W1) fails)
                    break
                equations.append((vp[3], vq[3]))
            theta = unify(equations) if solvable else None
            if theta is None:
                continue
            counts['accepted classes'] += 1
            counts['accepted classes with |Aut| > 1'] += automorphisms > 1
            counts['largest class size'] = max(counts['largest class size'], k)
            if tags is not None:
                counts['tag sets'].add(frozenset(tags[i] for i in indices))
            linked = {end for pq in plain for end in pq}
            residual = canonical([('pair', substitute(theta, v), l)
                                  for j, items in enumerate(instances)
                                  for p, (v, l) in enumerate(items)
                                  if (j, p) not in linked])
            c = weight / automorphisms
            key = (degree, residual)
            result[key] = result.get(key, 0) + c
            if keep_classes:
                classes.append((degree, residual, c))
    result = {key: c for key, c in result.items() if c != 0}
    if keep_classes:
        return result, counts, classes
    return result, counts


def mu(B, O, X, N, tags=None):
    """mu_{B,O}(X) up to degree N, for a Programme X."""
    if tags is not None:
        return weighted_image(B, O, X.clauses, N, tags=tags)
    return weighted_image(B, O, X.clauses, N)[0]


def residual_programme(A, X, N, keep_support=True):
    """The residual programme X_A, up to degree N, with each group Aut
    replaced by the trivial group and the weight w by w/|Aut|, which keeps
    the series: one clause per class kappa of accepted interactions over X
    on A relative to ob(X), with its residual, the weight w/|Aut| and the
    total degree of its instances (the number of instances for degree-1
    clauses).  Support: ob(X), so that ob(X_A) = ob(X).  With
    keep_support=False the support is empty (the control L7a)."""
    _, counts, classes = weighted_image(A, X.ob(), X.clauses, N, keep_classes=True)
    clauses = [(c, degree, residual) for degree, residual, c in classes]
    support = (X.support | X.labels()) if keep_support else frozenset()
    return Programme(clauses, support), counts
