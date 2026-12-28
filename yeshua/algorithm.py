# Version: v0.0.1
# Author: Frank Vega

"""
Approximate Minimum Independent Dominating Set on bipartite graphs (yeshua, version 0.0.1).

An independent dominating set is exactly a maximal independent set. The algorithm works on
bipartite graphs only: a graph that is not bipartite is rejected with ``ValueError``.

For a bipartite graph ``G`` with maximum degree ``Delta``:

1. a proper edge colouring of ``G`` with ``Delta`` colours is computed (Koenig's theorem),
   and the number of colours is raised to ``k = max(Delta, 3)``;
2. the occurrence graph ``B(G)`` is built: the vertices ``(u, c)`` for every vertex ``u``
   and colour ``c``, and for an edge ``u - v`` of colour ``j`` the edges ``(u, j) - (v, j)``,
   ``(u, j + 1) - (v, j)``, ``(v, j + 1) - (u, j)`` and ``(u, j - 1) - (v, j - 1)``.
   ``B(G)`` is bipartite with maximum degree at most four;
3. the greedy strategy computes a maximal independent set ``M`` of ``B(G)``; as ``B(G)`` has
   maximum degree at most four, ``M`` is a 4-approximation of the minimum independent
   dominating set of ``B(G)``;
4. the decoder visits the vertices of ``G`` by decreasing number of occurrences ``(v, c)``
   in ``M`` and takes a vertex when it is independent of those already taken.

The decoder always returns an independent dominating set of ``G``, and it returns ``D``
when ``M`` contains all the occurrences of an independent dominating set ``D`` of ``G``.
The running time is ``O(n m)`` for the edge colouring and ``O(k n log(k n))`` for the rest.
"""

from __future__ import annotations

import itertools
from typing import Any, Dict, List, Optional, Set

import networkx as nx

from . import bipartite


def _clean_graph(graph: nx.Graph) -> nx.Graph:
    if not isinstance(graph, nx.Graph) or graph.is_directed():
        raise ValueError("Input must be an undirected NetworkX Graph.")
    G = nx.Graph(graph)
    G.remove_edges_from(nx.selfloop_edges(G))
    return G


def is_bipartite(graph: nx.Graph) -> bool:
    """True iff the graph (self-loops ignored) is bipartite."""
    G = _clean_graph(graph)
    nodes = list(G.nodes())
    index = {v: i for i, v in enumerate(nodes)}
    adj = [[index[u] for u in G.adj[v]] for v in nodes]
    return bipartite.two_colouring(adj) is not None


def verify_independent_dominating_set(G: nx.Graph, S: Optional[Set[Any]]) -> bool:
    """Return True iff S is an independent dominating set of G, in O(n+m)."""
    if S is None:
        return False
    S = set(S)
    if not S.issubset(G.nodes):
        return False
    adj = G.adj
    for v in S:
        for u in adj[v]:
            if u in S:
                return False
    for v in G.nodes():
        if v in S:
            continue
        for u in adj[v]:
            if u in S:
                break
        else:
            return False
    return True


def solve(graph: nx.Graph, info: Optional[dict] = None) -> Set[Any]:
    """The yeshua algorithm. Raises ``ValueError`` if the graph is not bipartite.

    ``info`` (optional) receives ``colours`` (the number of colours of ``B(G)``), ``big_vertices``
    and ``big_edges`` (the size of ``B(G)``) and ``big_set`` (the size of its maximal independent
    set).
    """
    G = _clean_graph(graph)
    nodes = list(G.nodes())
    index = {v: i for i, v in enumerate(nodes)}
    n = len(nodes)
    adj = [[index[u] for u in G.adj[v]] for v in nodes]
    if bipartite.two_colouring(adj) is None:
        raise ValueError("The graph is not bipartite: Yeshua only accepts bipartite graphs.")
    if n == 0:
        return set()
    colour = bipartite.edge_colouring(adj)
    k = bipartite.palette_size(adj)
    big = bipartite.occurrence_graph(adj, colour)
    chosen = bipartite.maximal_independent_set(big)
    count = [sum(chosen[u * k:(u + 1) * k]) for u in range(n)]
    taken = bipartite.decode(adj, count)
    if info is not None:
        info.update({"colours": k, "big_vertices": n * k, "big_edges": len(colour) * 4,
                     "big_set": sum(chosen)})
    return {nodes[v] for v in range(n) if taken[v]}


def find_independent_dominating_set(graph: nx.Graph) -> Set[Any]:
    """
    Approximate the minimum independent dominating set of a bipartite graph with the
    yeshua algorithm (see the module docstring).

    Raises ``ValueError`` if the graph is not bipartite.

    Returns a set that is always independent and dominating in ``graph``.
    """
    G = _clean_graph(graph)
    S = solve(G)
    if not verify_independent_dominating_set(G, S):
        raise RuntimeError("internal error: the result is not an independent dominating set")
    return S


# ---------------------------------------------------------------------------
# Comparison baselines
# ---------------------------------------------------------------------------


def find_independent_dominating_set_approximation(graph: nx.Graph) -> Set[Any]:
    """Baseline: greedy maximal independent set of the graph (vertices by non-decreasing
    degree), a ``Delta``-approximation."""
    G = _clean_graph(graph)
    solution: Set[Any] = set()
    alive = set(G.nodes())
    for v in sorted(G.nodes(), key=G.degree):
        if v in alive:
            solution.add(v)
            alive.discard(v)
            alive.difference_update(G.neighbors(v))
    return solution


def find_independent_dominating_set_brute_force(graph: nx.Graph) -> Optional[Set[Any]]:
    """Exact exponential solver for tiny tests only."""
    G = _clean_graph(graph)
    if G.number_of_nodes() == 0:
        return set()
    nodes = list(G.nodes())
    for r in range(1, len(nodes) + 1):
        for cand in itertools.combinations(nodes, r):
            S = set(cand)
            if verify_independent_dominating_set(G, S):
                return S
    return None
