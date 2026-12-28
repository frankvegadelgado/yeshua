#!/usr/bin/env python3
"""Counts quoted in the "Finite checks" paragraphs of doc/paper.tex.

Pure Python 3, no installation of the repository is needed. Run:  python experiments/finite_checks.py

1. The labeled inputs: for 2 <= s <= 6 and 1 <= b <= floor(s/2), all subsets of the edges between
   the first b and the last s - b vertices, keeping the connected graphs. The paper says 299.
2. The dominating sets of these inputs. The paper says 9,289 input dominating sets. Both the number
   of all dominating sets and the number of inclusion-minimal ones are printed, with the number
   of inputs, so that the quoted total can be compared with either reading.
3. The graph on one edge (two vertices, one colour) and its expansion, defined as `bexp` in
   Mwds/Expansion.lean. The paper says 42,319 dominating sets of the expansion.
4. The cyclic graphs: the number of pairs (m, k) with 3 <= m <= 95 and 2 <= k < m. The paper says
   4,371 cases.
"""
from itertools import combinations, product


def connected(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    seen, stack = 1, [0]
    while stack:
        u = stack.pop()
        new = adj[u] & ~seen
        seen |= new
        for v in range(n):
            if new >> v & 1:
                stack.append(v)
    return seen == (1 << n) - 1, adj


def inputs():
    for s in range(2, 7):
        for b in range(1, s // 2 + 1):
            cand = [(u, v) for u in range(b) for v in range(b, s)]
            for mask in range(1 << len(cand)):
                edges = [cand[i] for i in range(len(cand)) if mask >> i & 1]
                ok, adj = connected(s, edges)
                if ok:
                    yield s, b, adj


def dominating_sets(n, adj):
    full = (1 << n) - 1
    result = []
    for D in range(1 << n):
        cover = D
        for v in range(n):
            if D >> v & 1:
                cover |= adj[v]
        if cover == full:
            result.append(D)
    return result


def check_inputs():
    count = total = total_min = 0
    for s, b, adj in inputs():
        count += 1
        doms = dominating_sets(s, adj)
        total += len(doms)
        dset = set(doms)
        total_min += sum(
            1 for D in doms
            if all((D & ~(1 << v)) not in dset for v in range(s) if D >> v & 1))
    print(f"labeled inputs: {count} (paper: 299)")
    print(f"dominating sets of all inputs: {total}; inclusion-minimal ones: {total_min} (paper: 9,289)")


# The expansion of a coloured graph, as in Mwds/Expansion.lean.
def expansion_edges(vertices, edge_color, d):
    """vertices: list of vertex names; edge_color: dict {(u, v): colour} symmetric, colours in range(d)."""
    def paired(u, j):
        return any(edge_color.get((u, v)) == j for v in vertices)

    nodes = [(u, j, s, i) for u in vertices for j in range(d) for s in (False, True) for i in range(4)]

    def rel(x, y):
        xo, xc, xs, xi = x
        yo, yc, ys, yi = y
        if (xo == yo and xc == yc and xs != ys and not (xi == 0 and yi == 0)
                and not (xi == yi and xi in (1, 2) and paired(xo, xc))):
            return True
        if xo == yo and xs is True and ys is False and xi == 0 and yi == 0 and yc == xc + 1:
            return True
        if xo == yo and xs is False and ys is True and xi == 0 and yi == 0 and xc == yc + 1:
            return True
        if ((xo, yo) in edge_color and edge_color[(xo, yo)] == xc and yc == xc and xs != ys
                and xi == yi and xi in (1, 2)):
            return True
        return False

    return nodes, rel


def check_expansion():
    vertices = [0, 1]
    edge_color = {(0, 1): 0, (1, 0): 0}
    nodes, rel = expansion_edges(vertices, edge_color, 1)
    n = len(nodes)
    sym = all(rel(x, y) == rel(y, x) for x in nodes for y in nodes)
    irrefl = not any(rel(x, x) for x in nodes)
    # nb[x] = bit set of the y with rel(y, x), together with x itself
    nb = [1 << a for a in range(n)]
    for a, x in enumerate(nodes):
        for b, y in enumerate(nodes):
            if rel(y, x):
                nb[a] |= 1 << b
    full = (1 << n) - 1
    count = 0
    for D in range(1 << n):
        ok = True
        for a in range(n):
            if not (nb[a] & D):
                ok = False
                break
        if ok:
            count += 1
    print(f"expansion of the graph on one edge: {n} vertices, symmetric={sym}, loopless={irrefl}")
    print(f"dominating sets of the expansion: {count} (paper: 42,319)")


def check_cyclic():
    print(f"cyclic cases (3 <= m <= 95, 2 <= k < m): {sum(m - 2 for m in range(3, 96))} (paper: 4,371)")


if __name__ == "__main__":
    check_inputs()
    check_expansion()
    check_cyclic()
