"""Mutation tests: break one piece of the checker at a time and see which
checks notice.

    python3 -I mutations.py

Each mutation replaces one function, as the modules that call it see it,
then reruns a quick version of the checks.  A mutation that no check
notices would be a way for the two sides to agree falsely, so this tests
the checks themselves.  It is not part of the reference implementation.
"""

import contextlib
import io
import os
import random
import signal
import sys
import time
from functools import lru_cache

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import checks                       # noqa: E402
import interactions as inter        # noqa: E402
import terms                        # noqa: E402
import tsalg as alg                 # noqa: E402

ORIGINAL = {'unify': terms.unify, 'canonical': terms.canonical,
            'times': alg.times, 'contract_once': alg.contract_once,
            'pi': alg.pi, 'log_one_plus': alg.log_one_plus,
            'renamed_apart': inter.renamed_apart, 'is_connected': inter.is_connected,
            'weighted_image': inter.weighted_image}


# ------------------------------------------------------------ mutations

def ground(t):
    if t[0] == 'var':
        return terms.sym('p')
    if t[0] == 'pair':
        return ('pair', ground(t[1]), ground(t[2]))
    return t


def unify_not_principal(equations):
    """A unifier, but not a most general one: free variables become p."""
    theta = ORIGINAL['unify'](equations)
    if theta is None:
        return None
    names = {v for t, u in equations for v in terms.variable_names(t) + terms.variable_names(u)}
    return {v: ground(terms.substitute(theta, terms.var(v))) for v in names}


def unify_without_occurs_check(equations):
    theta, todo = {}, list(equations)
    while todo:
        t, u = todo.pop()
        t, u = terms.walk(t, theta), terms.walk(u, theta)
        if t == u:
            continue
        if t[0] == 'var':
            theta[t[1]] = u
        elif u[0] == 'var':
            theta[u[1]] = t
        elif t[0] == 'pair' and u[0] == 'pair':
            todo += [(t[1], u[1]), (t[2], u[2])]
        else:
            return None
    return theta


def canonical_blind(items):
    """Up to permutation, but blind to which variables are equal."""
    return tuple(sorted(terms.rename(item, lambda v: 0) for item in items))


@lru_cache(maxsize=None)
def times_shared(C, D):
    return ORIGINAL['canonical'](list(C) + list(D))


@lru_cache(maxsize=None)
def contract_once_apart(A, C):
    """A likely misreading: p and q renamed apart."""
    result = {}
    for p, ell in enumerate(C):
        if not (ell[0] == 'lit' and ell[1] in A and ell[2] == '+'):
            continue
        for q, m in enumerate(C):
            if not (m[0] == 'lit' and m[1] == ell[1] and m[2] == '-'):
                continue
            theta = ORIGINAL['unify']([(ell[3], terms.rename(m[3], lambda v: ('apart', v)))])
            if theta is None:
                continue
            rest = [terms.substitute(theta, C[r]) for r in range(len(C)) if r not in (p, q)]
            key = ORIGINAL['canonical'](rest)
            result[key] = result.get(key, 0) + 1
    return tuple(result.items())


@lru_cache(maxsize=None)
def contract_once_twice(A, C):
    return tuple((D, 2 * k) for D, k in ORIGINAL['contract_once'](A, C))


def weighted_image_plain(A, clauses, N, groupoid_weights=True):
    return ORIGINAL['weighted_image'](A, clauses, N, groupoid_weights=False)


def connected_without_loops(k, matching):
    return (ORIGINAL['is_connected'](k, matching)
            and all(j != l for (j, _), (l, _) in matching))


SHARED_UNIFY = [(terms, 'unify'), (alg, 'unify'), (inter, 'unify'), (checks, 'unify')]
SHARED_CANONICAL = [(terms, 'canonical'), (alg, 'canonical'), (inter, 'canonical'),
                    (checks, 'canonical')]

MUTATIONS = [
    ('shared', 'unifier not most general', [(place, unify_not_principal) for place in SHARED_UNIFY]),
    ('shared', 'no occurs check', [(place, unify_without_occurs_check) for place in SHARED_UNIFY]),
    ('shared', 'canonical form blind to variable identity',
     [(place, canonical_blind) for place in SHARED_CANONICAL]),
    ('algebra', 'products not renamed apart', [((alg, 'times'), times_shared)]),
    ('algebra', 'D_A renames p and q apart', [((alg, 'contract_once'), contract_once_apart)]),
    ('algebra', 'D_A counts each pair twice', [((alg, 'contract_once'), contract_once_twice)]),
    ('algebra', 'no closure projection', [((alg, 'pi'), lambda A, F: dict(F))]),
    ('algebra', 'X instead of log(1 + X)', [((alg, 'log_one_plus'), lambda X, N: dict(X))]),
    ('enumeration', 'instances not renamed apart',
     [((inter, 'renamed_apart'), lambda items, j: list(items))]),
    ('enumeration', 'no 1/|Aut|', [((checks, 'weighted_image'), weighted_image_plain)]),
    ('enumeration', 'disconnected interactions kept',
     [((inter, 'is_connected'), lambda k, matching: True)]),
    ('enumeration', 'pairs inside one instance forbidden',
     [((inter, 'is_connected'), connected_without_loops)]),
]

QUICK = [
    ('C0', lambda: checks.check_C0(random.Random(0))),
    ('C1', checks.check_C1),
    ('C2', lambda: checks.check_C2(N=6, N_enumeration=6)),
    ('C3', lambda: checks.check_C3(random.Random(3),
                                   batches=[('quick', 150, 4, (2, 3), (1, 3))])),
    ('C4', lambda: checks.check_C4(random.Random(4), N=4, repeats=1)),
    ('C5', lambda: checks.check_C5(random.Random(5), cases=30)),
    ('C6', lambda: checks.check_C6(random.Random(6), random_cases=30, N=4)),
    ('C7', lambda: checks.check_C7(with_three=False)),
    ('C8', lambda: checks.check_C8(random.Random(8), random_cases=20, N=4)),
]


def clear_caches():
    for f in (ORIGINAL['times'], ORIGINAL['contract_once'], times_shared,
              contract_once_apart, contract_once_twice):
        f.cache_clear()


LIMIT = 90          # seconds for one quick check; a mutation can make a check run away


class TimeOut(Exception):
    pass


def on_alarm(signum, frame):
    raise TimeOut()


def run_quick_checks():
    """Run the quick checks.  Return the ids of the rows that failed or
    crashed, and the names of the checks that ran out of time."""
    noticed, timed_out = [], []
    for name, check in QUICK:
        checks.ROWS.clear()
        signal.alarm(LIMIT)
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                check()
        except TimeOut:
            timed_out.append(name)
            continue
        except Exception as error:
            noticed.append('%s (crash: %s)' % (name, type(error).__name__))
            continue
        finally:
            signal.alarm(0)
            clear_caches()
        noticed += sorted({r[0] for r in checks.ROWS if r[2] != 'pass'})
    return noticed, timed_out


def main():
    sys.setrecursionlimit(3000)
    signal.signal(signal.SIGALRM, on_alarm)
    start = time.perf_counter()
    baseline, slow = run_quick_checks()
    print('unmutated: %s%s' % ('every quick check passes' if not baseline else 'FAILS ' + ', '.join(baseline),
                               '; timed out: ' + ', '.join(slow) if slow else ''))
    print('%-12s %-42s %s' % ('side', 'mutation', 'noticed by'))
    unnoticed = 0
    for side, title, patches in MUTATIONS:
        saved = [(module, name, getattr(module, name)) for (module, name), _ in patches]
        for (module, name), replacement in patches:
            setattr(module, name, replacement)
        clear_caches()
        noticed, timed_out = run_quick_checks()
        for module, name, original in saved:
            setattr(module, name, original)
        clear_caches()
        unnoticed += not noticed
        print('%-12s %-42s %s%s' % (side, title, ', '.join(noticed) if noticed else 'NOTHING',
                                    ' (timed out after %d s: %s)' % (LIMIT, ', '.join(timed_out))
                                    if timed_out else ''))
        sys.stdout.flush()
    print('\n%d mutations, %d not noticed; %.1f s' % (len(MUTATIONS), unnoticed, time.perf_counter() - start))


if __name__ == '__main__':
    main()
