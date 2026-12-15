"""Finite sanity check of C5.2's multigraph orientation certificate.

No external dependencies. Does not check the execution semantics.
"""
from itertools import combinations_with_replacement, product


def is_forest(n, edges):
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for u, v in edges:
        a, b = root(u), root(v)
        if a == b:
            return False
        parent[a] = b
    return True


def has_all_root_certificates(n, edges):
    for r in range(n):
        for orientation in product((0, 1), repeat=len(edges)):
            indegree = [0] * n
            for edge, k in zip(edges, orientation):
                indegree[edge[k]] += 1
            if indegree[r] == 0 and max(indegree) <= 1:
                break
        else:
            return False
    return True


def main():
    checked = 0
    for n in range(1, 5):
        pairs = list(combinations_with_replacement(range(n), 2))
        for m in range(6):
            for edges in combinations_with_replacement(pairs, m):
                assert is_forest(n, edges) == has_all_root_certificates(n, edges), (n, edges)
                checked += 1
    print(f"Checked {checked} multigraphs; no mismatches.")


if __name__ == "__main__":
    main()
