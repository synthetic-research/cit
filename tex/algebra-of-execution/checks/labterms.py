"""Labelled items and labelled configurations: the code both sides share.

A labelled item (e | e') is a pair of items: its value e and its label e'.
In a list of labelled items the values share variables; each label has
variables of its own and is taken up to renaming on its own.

Representation.  A label is stored *frozen*: it is put in its canonical form
on its own (variables numbered 0, 1, ... in order of first appearance) and
each variable ('var', k) is replaced by the constant ('fvar', k).  terms.py
treats ('fvar', k) as a constant: rename, number_variables and
variable_names do not see it, unify treats it as a symbol.  A labelled item
is encoded as the item

    ('pair', value, frozen label)

so that the canonical form of terms.py, applied to the encoded items,
renames only the variables of the values (jointly) and permutes the items.
Since a frozen label is the same for every renaming of the label, this is a
canonical form of labelled configurations up to the three changes that
define them: joint renaming of values, independent renaming of each label,
permutation.  The product of tsalg.py (concatenate, rename values apart,
canonical form) therefore works unchanged on encoded configurations.

The obligation set O is a frozenset of frozen canonical items.
"""

import os
import sys
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from terms import (NIL, canonical, number_variables, show, unify,   # noqa: E402
                   variable_names)


# ------------------------------------------------------------ labels

def freeze(item):
    """Replace every variable ('var', k) by the constant ('fvar', k)."""
    tag = item[0]
    if tag == 'var':
        return ('fvar', item[1])
    if tag == 'pair':
        return ('pair', freeze(item[1]), freeze(item[2]))
    if tag == 'lit':
        return ('lit', item[1], item[2], freeze(item[3]))
    return item


def thaw(item, tag):
    """Undo freeze, with each frozen variable k becoming the variable (tag, k)."""
    head = item[0]
    if head == 'fvar':
        return ('var', (tag, item[1]))
    if head == 'pair':
        return ('pair', thaw(item[1], tag), thaw(item[2], tag))
    if head == 'lit':
        return ('lit', item[1], item[2], thaw(item[3], tag))
    return item


def frozen_label(label):
    """The canonical form of an item on its own, frozen.  Two items are
    renamings of each other exactly when their frozen labels are equal."""
    return freeze(number_variables(label, {}))


def is_frozen(item):
    """Has the item no variable (only frozen ones)?"""
    return not variable_names(item)


# -------------------------------------------------- configurations

def encode(value, label):
    """The encoded item of the labelled item (value | label); `label` is
    an ordinary item (its variables are its own) or already frozen."""
    return ('pair', value, frozen_label(label))


def lcanonical(litems):
    """The canonical form of the labelled configuration of a list of pairs
    (value, label)."""
    return canonical([encode(value, label) for value, label in litems])


def decode(C):
    """The pairs (value, frozen label) of an encoded configuration."""
    return [(item[1], item[2]) for item in C]


def labels_of(C):
    return [item[2] for item in C]


# --------------------------------------------- complementarity

def is_literal(item):
    return item[0] == 'lit'


@lru_cache(maxsize=None)
def complementary(l1, l2):
    """Are the frozen items l1, l2 complementary literals: same symbol,
    opposite signs, arguments that unify once renamed apart?"""
    if not (is_literal(l1) and is_literal(l2)):
        return False
    if l1[1] != l2[1] or l1[2] == l2[2]:
        return False
    return unify([(thaw(l1[3], 'L'), thaw(l2[3], 'R'))]) is not None


def obligation_set(items):
    """The obligation set of a collection of items (ordinary or frozen)."""
    return frozenset(frozen_label(item) for item in items)


@lru_cache(maxsize=None)
def required(B, O, label):
    """Is an occurrence with the frozen label `label` required on B relative
    to O: a literal with its symbol in B, complementary to an element of O?"""
    return (is_literal(label) and label[1] in B
            and any(complementary(label, o) for o in O))


@lru_cache(maxsize=None)
def complementary_to_some(O, label):
    """Is `label` a literal complementary to some element of O (any symbol)?"""
    return is_literal(label) and any(complementary(label, o) for o in O)


# --------------------------------------------------------- printing

def show_frozen(item):
    """Print a frozen item with its variables as u0, u1, ..."""
    def strip(t):
        head = t[0]
        if head == 'fvar':
            return ('var', 'u%d' % t[1])
        if head == 'pair':
            return ('pair', strip(t[1]), strip(t[2]))
        if head == 'lit':
            return ('lit', t[1], t[2], strip(t[3]))
        return t
    return show(strip(item)).replace('xu', 'u')


def show_lconfiguration(C):
    """Print an encoded labelled configuration as [(value | label), ...]."""
    return '[' + ', '.join('(%s | %s)' % (show(value), show_frozen(label))
                           for value, label in decode(C)) + ']'


def show_obligations(O):
    return '{' + ', '.join(sorted(show_frozen(o) for o in O)) + '}'


__all__ = ['NIL', 'freeze', 'thaw', 'frozen_label', 'encode', 'lcanonical', 'decode',
           'labels_of', 'complementary', 'required', 'complementary_to_some',
           'obligation_set', 'show_lconfiguration', 'show_frozen', 'show_obligations',
           'is_literal', 'is_frozen']
