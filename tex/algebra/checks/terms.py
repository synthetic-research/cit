"""Terms, items, unification and the canonical form of configurations.

This file is the only code that the two sides of the checker share:
tsalg.py (the algebra) and interactions.py (the enumeration) both import
it, and neither imports the other.

    terms     t ::= x | f | (t, u)        f(t) is the pair (f, t)
    literals  f^s(t) with s in {+, -}     f^s means f^s(nil)
    items     a term or a literal

Items are nested tuples, so that they can be hashed and compared:

    ('var', name)          the variable x_name
    ('sym', 'f')           the symbol f
    ('pair', t, u)         the pair (t, u)
    ('lit', 'f', s, t)     the literal f^s(t), with s = '+' or '-'

A configuration is a finite list of items taken up to renaming of
variables and permutation of positions; a list is a representative.
canonical() picks one representative of each configuration.
"""


def var(name):
    return ('var', name)


def sym(name):
    return ('sym', name)


def pair(t, u):
    return ('pair', t, u)


def app(f, t):
    """The application f(t), which is the pair (f, t)."""
    return ('pair', ('sym', f), t)


NIL = sym('nil')


def lit(f, sign, t=NIL):
    """The literal f^sign(t); with no argument, f^sign(nil)."""
    return ('lit', f, sign, t)


# ------------------------------------------------------------- variables

def variable_names(item):
    """The names of the variables of a term or literal, left to right."""
    tag = item[0]
    if tag == 'var':
        return [item[1]]
    if tag == 'pair':
        return variable_names(item[1]) + variable_names(item[2])
    if tag == 'lit':
        return variable_names(item[3])
    return []


def rename(item, new_name):
    """Rename every variable x_v of a term or literal to x_new_name(v)."""
    tag = item[0]
    if tag == 'var':
        return ('var', new_name(item[1]))
    if tag == 'pair':
        return ('pair', rename(item[1], new_name), rename(item[2], new_name))
    if tag == 'lit':
        return ('lit', item[1], item[2], rename(item[3], new_name))
    return item


# ----------------------------------------------------------- unification

def walk(t, theta):
    """Follow the bindings of theta from t to an unbound variable or a non-variable."""
    while t[0] == 'var' and t[1] in theta:
        t = theta[t[1]]
    return t


def occurs(name, t, theta):
    """Does the variable x_name occur in t once theta is applied?"""
    t = walk(t, theta)
    if t[0] == 'var':
        return t[1] == name
    if t[0] == 'pair':
        return occurs(name, t[1], theta) or occurs(name, t[2], theta)
    return False


def unify(equations):
    """Robinson unification with the occurs check.

    equations is a list of pairs (t, u) of terms.  The result is a principal
    (most general) unifier theta, a dict from variable names to terms that
    substitute() applies; or None when the equations have no unifier."""
    theta = {}
    todo = list(equations)
    while todo:
        t, u = todo.pop()
        t, u = walk(t, theta), walk(u, theta)
        if t == u:
            continue
        if t[0] == 'var':
            if occurs(t[1], u, theta):
                return None
            theta[t[1]] = u
        elif u[0] == 'var':
            if occurs(u[1], t, theta):
                return None
            theta[u[1]] = t
        elif t[0] == 'pair' and u[0] == 'pair':
            todo.append((t[1], u[1]))
            todo.append((t[2], u[2]))
        else:
            return None        # two different symbols, or a symbol and a pair
    return theta


def substitute(theta, item):
    """Apply a unifier to a term or a literal.  It never changes the sign or
    the symbol of a literal, only its argument."""
    if item[0] == 'lit':
        return ('lit', item[1], item[2], substitute(theta, item[3]))
    t = walk(item, theta)
    if t[0] == 'pair':
        return ('pair', substitute(theta, t[1]), substitute(theta, t[2]))
    return t


# -------------------------------------------------------- canonical form

def number_variables(item, numbering):
    """Serialise an item: each variable becomes its number in `numbering`;
    a variable not met before gets the next number (in order of first
    appearance), and `numbering` is extended in place."""
    tag = item[0]
    if tag == 'var':
        if item[1] not in numbering:
            numbering[item[1]] = len(numbering)
        return ('var', numbering[item[1]])
    if tag == 'pair':
        left = number_variables(item[1], numbering)
        right = number_variables(item[2], numbering)
        return ('pair', left, right)
    if tag == 'lit':
        return ('lit', item[1], item[2], number_variables(item[3], numbering))
    return item


def connected_pieces(items):
    """Split a list of items into the pieces linked by shared variables.
    They are the connected factors of the configuration, which is their
    product; an item without variables is a piece on its own."""
    pieces = []                      # pairs (set of variable names, items)
    for item in items:
        names = set(variable_names(item))
        joined_names, joined_items = set(names), [item]
        for piece in [p for p in pieces if p[0] & names]:
            pieces.remove(piece)
            joined_names |= piece[0]
            joined_items += piece[1]
        pieces.append((joined_names, joined_items))
    return [piece_items for _, piece_items in pieces]


def least_serialisation(items):
    """The least serialisation of a list of items over all its orderings,
    with variables numbered in order of first appearance.

    The search builds an ordering one item at a time.  Serialisations are
    compared item by item, so only the items whose serialisation is least
    at the current step can come next in a least ordering; the search
    branches over those, once per distinct item (equal items can be swapped
    without changing anything)."""
    best = None

    def search(done, rest, numbering):
        nonlocal best
        if best is not None and done > best[:len(done)]:
            return                   # cannot lead to a smaller serialisation
        if not rest:
            best = done
            return
        options = []
        for i, item in enumerate(rest):
            extended = dict(numbering)
            options.append((number_variables(item, extended), i, extended))
        least = min(form for form, _, _ in options)
        tried = []
        for form, i, extended in options:
            if form == least and rest[i] not in tried:
                tried.append(rest[i])
                search(done + (form,), rest[:i] + rest[i + 1:], extended)

    search((), list(items), {})
    return best


def canonical(items):
    """The canonical representative of the configuration of a list of items.

    Each connected piece is put in its least serialisation (its variables
    numbered from 0); the pieces are sorted and concatenated, the variables
    of each piece numbered after those of the pieces before it.  The result
    is a representative of the configuration and depends only on the
    configuration, so two lists represent the same configuration exactly
    when their canonical forms are equal."""
    forms = sorted(least_serialisation(piece) for piece in connected_pieces(items))
    result = []
    offset = 0
    for form in forms:
        result += [rename(item, lambda v: v + offset) for item in form]
        offset += len({v for item in form for v in variable_names(item)})
    return tuple(result)


# -------------------------------------------------------------- printing

def show(item):
    tag = item[0]
    if tag == 'var':
        return 'x%s' % (item[1],)
    if tag == 'sym':
        return item[1]
    if tag == 'pair':
        if item[1][0] == 'sym':
            return '%s(%s)' % (item[1][1], show(item[2]))
        return '(%s, %s)' % (show(item[1]), show(item[2]))
    if item[3] == NIL:
        return item[1] + item[2]
    return '%s%s(%s)' % (item[1], item[2], show(item[3]))


def show_configuration(items):
    return '[' + ', '.join(show(item) for item in items) + ']'
