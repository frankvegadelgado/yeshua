# Version: v0.0.1
# Author: Frank Vega

"""
Building blocks of the yeshua algorithm.

``adj[v]`` is the list of neighbours of the vertex ``v`` (``0 <= v < n``, no self-loops).

* :func:`two_colouring` -- breadth-first 2-colouring; it returns None when the graph is
  not bipartite. ``O(n + m)``.
* :func:`edge_colouring` -- proper edge colouring of a bipartite graph with ``Delta``
  colours (Koenig's theorem), by alternating-path exchanges. ``O(n m)``.
* :func:`occurrence_graph` -- the occurrence graph ``B(G)``. The vertices are the pairs
  ``(u, c)`` (stored as ``u * k + c``) for every vertex ``u`` and every colour ``c``, with
  ``k = max(Delta, 3)`` colours taken modulo ``k``. For an edge ``u - v`` of colour ``j`` the
  edges of ``B(G)`` are ``(u, j) - (v, j)``, ``(u, j + 1) - (v, j)``, ``(v, j + 1) - (u, j)``
  and ``(u, j - 1) - (v, j - 1)``. ``B(G)`` is bipartite with maximum degree at most four.
* :func:`maximal_independent_set` -- greedy maximal independent set (vertices by
  non-decreasing degree). Every maximal independent set is a ``Delta``-approximation of
  the minimum independent dominating set, so on ``B(G)`` it is a 4-approximation.
* :func:`decode` -- the decoder: the vertices of ``G`` by decreasing number of occurrences
  ``(v, c)`` in the independent set of ``B(G)``; a vertex is taken when it is independent
  of those already taken. The result is an independent dominating set of ``G``.
"""

from __future__ import annotations

from collections import deque


def two_colouring(adj: list[list[int]]) -> list[int] | None:
    """Sides (0 or 1) of the vertices of ``adj``, or None if the graph is not bipartite."""
    n = len(adj)
    side = [-1] * n
    for s in range(n):
        if side[s] != -1:
            continue
        side[s] = 0
        queue = deque([s])
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if side[y] == -1:
                    side[y] = 1 - side[x]
                    queue.append(y)
                elif side[y] == side[x]:
                    return None
    return side


def edge_colouring(adj: list[list[int]]) -> dict[tuple[int, int], int]:
    """Proper edge colouring of the bipartite graph ``adj`` with ``Delta`` colours.

    Returns ``colour[(u, v)]`` for ``u < v``, a colour in ``0 .. Delta - 1``. Every edge
    ``u - v`` takes a colour ``a`` free at ``u`` and a colour ``b`` free at ``v``; when ``a``
    is used at ``v``, the path from ``v`` alternating the colours ``a`` and ``b`` is
    exchanged (it does not reach ``u`` in a bipartite graph), which frees ``a`` at ``v``.
    """
    n = len(adj)
    at: list[dict[int, int]] = [dict() for _ in range(n)]  # at[v][c] = neighbour of v by colour c
    for u in range(n):
        for v in adj[u]:
            if u > v:
                continue
            a = 0
            while a in at[u]:
                a += 1
            b = 0
            while b in at[v]:
                b += 1
            if a not in at[v]:
                at[u][a] = v
                at[v][a] = u
                continue
            path = [v]
            colours = [a, b]
            x, i = v, 0
            while colours[i % 2] in at[x]:
                x = at[x][colours[i % 2]]
                path.append(x)
                i += 1
            edges = [(path[k], path[k + 1], colours[k % 2]) for k in range(len(path) - 1)]
            for x, y, c in edges:
                del at[x][c]
                del at[y][c]
            for x, y, c in edges:
                d = b if c == a else a
                at[x][d] = y
                at[y][d] = x
            at[u][a] = v
            at[v][a] = u
    colour: dict[tuple[int, int], int] = {}
    for u in range(n):
        for c, v in at[u].items():
            if u < v:
                colour[(u, v)] = c
    return colour


def palette_size(adj: list[list[int]]) -> int:
    """Number of colours ``k = max(Delta, 3)`` of the occurrence graph."""
    return max(max((len(a) for a in adj), default=0), 3)


def occurrence_graph(adj: list[list[int]], colour: dict[tuple[int, int], int]) -> list[list[int]]:
    """The occurrence graph ``B(G)`` of ``adj`` for the edge colouring ``colour``.

    The vertex ``(u, c)`` is the index ``u * k + c`` with ``k = palette_size(adj)``.
    """
    n = len(adj)
    k = palette_size(adj)
    big: list[list[int]] = [[] for _ in range(n * k)]

    def link(x: int, y: int) -> None:
        big[x].append(y)
        big[y].append(x)

    for (u, v), j in colour.items():
        link(u * k + j, v * k + j)
        link(u * k + (j + 1) % k, v * k + j)
        link(v * k + (j + 1) % k, u * k + j)
        link(u * k + (j - 1) % k, v * k + (j - 1) % k)
    return big


def maximal_independent_set(adj: list[list[int]]) -> list[bool]:
    """Greedy maximal independent set: vertices by non-decreasing degree (ties by index)."""
    n = len(adj)
    free = [True] * n
    chosen = [False] * n
    for v in sorted(range(n), key=lambda x: len(adj[x])):
        if free[v]:
            chosen[v] = True
            free[v] = False
            for y in adj[v]:
                free[y] = False
    return chosen


def decode(adj: list[list[int]], count: list[int]) -> list[bool]:
    """Greedy decoder of ``adj`` by ``count``: the vertices by decreasing ``count[v]`` (ties by
    index); a vertex is taken when no vertex taken before is adjacent to it. The result is an
    independent dominating set of ``adj``."""
    n = len(adj)
    blocked = [False] * n
    taken = [False] * n
    for v in sorted(range(n), key=lambda x: (-count[x], x)):
        if not blocked[v]:
            taken[v] = True
            blocked[v] = True
            for y in adj[v]:
                blocked[y] = True
    return taken
