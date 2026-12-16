"""Independent bounded matching enumeration vs finite alternating graph.

Ground arguments represented by strings c,d; x,y denote variables local
to an instance. Only syntactic ground identity matters in this fragment.
Run: python3 check_flat_H.py
"""
from collections import deque
from itertools import product
import random

def partner(p, q):
    _, _, h, s, t = p
    _, _, k, v, u = q
    return h == k and s != v and (t in "xy" or u in "xy" or t == u)

def positions(clauses):
    return [(i, j, *lit) for i, cl in enumerate(clauses) for j, lit in enumerate(cl)]

def graph_bad(clauses):
    P = positions(clauses)
    n = len(P)
    for i, p in enumerate(P):
        if p[-1] in "xy":
            continue
        seen = {(i, 0)}
        todo = deque(seen)
        while todo:
            j, phase = todo.popleft()
            q = P[j]
            if phase == 1 and q[-1] in "cd" and q[-1] != p[-1]:
                return True
            for k, r in enumerate(P):
                ok = (partner(q, r) if phase == 0 else
                      q[0] == r[0] and j != k and q[-1] in "xy" and q[-1] == r[-1])
                state = (k, 1-phase)
                if ok and state not in seen:
                    seen.add(state)
                    todo.append(state)
    return False

def brute_bad(clauses, copies=2):
    P = [(i, copy, j, h, s, t)
         for i, cl in enumerate(clauses) for copy in range(copies)
         for j, (h, s, t) in enumerate(cl)]
    n = len(P)
    def key(i):
        c, copy, _, _, _, t = P[i]
        return (c, copy, t) if t in "xy" else (t,)
    adj = [[j for j in range(i+1,n)
            if partner((P[i][0],P[i][2],*P[i][3:]),
                       (P[j][0],P[j][2],*P[j][3:]))] for i in range(n)]
    def search(mask, eq):
        if not mask:
            return False
        i = (mask & -mask).bit_length()-1
        rest = mask ^ (1<<i)
        if search(rest, eq):
            return True
        for j in adj[i]:
            if not (rest & (1<<j)):
                continue
            e = eq+[(key(i), key(j))]
            # independent connectivity oracle on the actual equation graph
            reachable = {("c",)}
            while True:
                nxt = reachable | {b for a,b in e if a in reachable} | {a for a,b in e if b in reachable}
                if nxt == reachable:
                    break
                reachable = nxt
            if ("d",) in reachable or search(rest ^ (1<<j), e):
                return True
        return False
    return search((1<<n)-1, [])

def main():
    rng = random.Random(671)
    alphabet = list(product(range(2), range(2), "xycd"))
    total = bad = 0
    for _ in range(3000):
        clauses = [[rng.choice(alphabet) for _ in range(rng.randrange(1,3))]
                   for _ in range(2)]
        a, b = graph_bad(clauses), brute_bad(clauses)
        # bounded search is not a proof of completeness in general.
        # A graph-positive instance may need more copies; these samples do not.
        assert a == b, (clauses,a,b)
        total += 1
        bad += a
    print(f"{total} random cases; {bad} violations; no discrepancy (two copies per clause)")
    alphabet = list(product([0], range(2), "xycd"))
    total = bad = 0
    for lits in product(alphabet, repeat=4):
        clauses = [list(lits[:2]), list(lits[2:])]
        a, b = graph_bad(clauses), brute_bad(clauses)
        assert a == b, (clauses, a, b)
        total += 1
        bad += a
    print(f"{total} exhaustive one-head two-clause two-position cases; {bad} violations; no discrepancy")
    for m in range(1,7):
        clauses = [[(0,1,"c")]] + [[(i,0,"x"),(i+1,1,"x")] for i in range(m)] + [[(m,0,"d")]]
        assert graph_bad(clauses)
        assert brute_bad(clauses,1)
        for j in range(len(clauses)):
            assert not graph_bad(clauses[:j]+clauses[j+1:])
    print("chain family: 6 lengths; deleting any clause destroys all violations")

if __name__ == "__main__":
    main()
