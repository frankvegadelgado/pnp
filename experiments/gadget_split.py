#!/usr/bin/env python3
"""Gadget test for (H2): Psi -> G_Psi with mu(G_Psi) = lambda * Viol(Psi).

For every small instance Psi of MAX CSP({x or y, not x}) (unit weights, clauses may repeat)
the script computes

  * Viol(Psi) = min over assignments of the number of violated clauses,
  * G0 = the prototype gadget (4-cycle per variable, chained, pendant clause vertices),
  * G1 = the degree-3 split of G0 (every vertex of degree d > 3 is replaced by a path of
         d - 2 vertices of degree 3),
  * mu(G) = exact minimum maximal matching (exhaustive search, no heuristic),
  * the output of nx.approximation.min_maximal_matching, for comparison with mu.

and reports, for G0 and G1, whether mu is a function of Viol, whether it is affine in Viol
(mu = alpha + lambda * Viol) inside each group of instances of the same shape, the maximum
degree, how many vertices have degree different from 3, and connectivity.

The script needs only networkx and works without any package of this repository.
Usage:  python experiments/gadget_split.py [max_vars] [max_clauses]

Mode "yg" tests the Yannakakis-Gavril edge-dominating-set gadget (SIAM J. Appl. Math. 38 (1980),
Theorem 1, Fig. 1) on the vertex-cover form of the BHZ problem: for a graph H of maximum degree 3,
Psi_H has one clause (x_u or x_v) per edge and one clause (not x_v) per vertex, so
Viol(Psi_H) = tau(H).  Each vertex becomes the path u-w1-w2-m-w3-w4-p with pendant s1,s3,s4 at
w1,w3,w4, and the three edges of H at the vertex are attached to u, m, p (no edge joins two m's).
The paper proves mu(G') = 2|V(H)| + tau(H) for this construction; the script checks it by exact
search and reports the compression of the gap caused by the baseline 2|V(H)|.
Usage:  python experiments/gadget_split.py yg [max_vertices]
"""
import itertools
import sys
from collections import defaultdict
from fractions import Fraction

import networkx as nx


# ---------------------------------------------------------------- instances and Viol
def clause_universe(n):
    """All clause types over n variables.
    ('not', i): violated iff x_i is True.
    ('or', i, j): violated iff x_i and x_j are both False (i < j)."""
    cl = [("not", i) for i in range(n)]
    cl += [("or", i, j) for i in range(n) for j in range(i + 1, n)]
    return cl


def violated(clause, assign):
    if clause[0] == "not":
        return 1 if assign[clause[1]] else 0
    return 1 if (not assign[clause[1]] and not assign[clause[2]]) else 0


def viol(n, clauses):
    return min(
        sum(violated(c, a) for c in clauses)
        for a in itertools.product([False, True], repeat=n)
    )


# ---------------------------------------------------------------- gadget builders
def build_proto(n, clauses):
    """Prototype gadget: a 4-cycle (a,b,c,d) per variable, consecutive variables joined by
    the edge c_{i-1} a_i, and for each clause a pendant vertex joined to the anchor(s)
    of the falsifying literal(s)."""
    G = nx.Graph()
    for i in range(n):
        a, b, c, d = (f"{t}_{i}" for t in "abcd")
        G.add_edges_from([(a, b), (b, c), (c, d), (d, a)])
        if i > 0:
            G.add_edge(f"c_{i-1}", a)
    for idx, cl in enumerate(clauses):
        p = f"p_{idx}"
        if cl[0] == "not":
            G.add_edge(p, f"a_{cl[1]}")
        else:
            i, j = cl[1], cl[2]
            G.add_edge(p, f"b_{i}")
            G.add_edge(f"b_{i}", f"b_{j}")
    return G


def split_degree3(G):
    """Replace every vertex v of degree d > 3 by a path v#0 .. v#(d-3) of d - 2 vertices:
    the two end vertices take two neighbours each, interior vertices take one."""
    H = nx.Graph()
    H.add_nodes_from(G.nodes())
    big = [v for v in G.nodes() if G.degree(v) > 3]
    slot = {}  # (v, neighbour) -> replacement vertex of v that carries this edge
    for v in big:
        nbrs = sorted(G.neighbors(v), key=str)
        d = len(nbrs)
        path = [f"{v}#{k}" for k in range(d - 2)]
        for u, w in zip(path, path[1:]):
            H.add_edge(u, w)
        owners = [path[0], path[0]] + [p for p in path[1:-1]] + [path[-1], path[-1]]
        for u, own in zip(nbrs, owners):
            slot[(v, u)] = own
    for u, v in G.edges():
        a = slot.get((u, v), u)
        b = slot.get((v, u), v)
        H.add_edge(a, b)
    H.remove_nodes_from([v for v in big if v in H and H.degree(v) == 0])
    return H


def build_A(n, clauses):
    """Design A: 4-cycle per variable, chained; a pendant vertex per clause joined to the
    anchors b_i (and b_j for an 'or' clause)."""
    G = nx.Graph()
    for i in range(n):
        a, b, c, d = (f"{t}_{i}" for t in "abcd")
        G.add_edges_from([(a, b), (b, c), (c, d), (d, a)])
        if i > 0:
            G.add_edge(f"c_{i-1}", a)
    for idx, cl in enumerate(clauses):
        p = f"p_{idx}"
        if cl[0] == "not":
            G.add_edge(p, f"a_{cl[1]}")
        else:
            G.add_edge(p, f"b_{cl[1]}")
            G.add_edge(p, f"b_{cl[2]}")
    return G


def build_B(n, clauses, consistency=False):
    """Design B: two independent paths s-t-u per variable, direct clause edges:
    'not i'  -> edge s_{i,1} s_{i,2};   'or i j' -> edge u_{i,1} u_{j,1}.
    Distinct clauses only (a repeated clause would give the same simple-graph edge)."""
    G = nx.Graph()
    for i in range(n):
        for k in (1, 2):
            G.add_edge(f"s_{i}_{k}", f"t_{i}_{k}")
            G.add_edge(f"t_{i}_{k}", f"u_{i}_{k}")
        if consistency:
            G.add_edge(f"t_{i}_1", f"t_{i}_2")
    for cl in clauses:
        if cl[0] == "not":
            G.add_edge(f"s_{cl[1]}_1", f"s_{cl[1]}_2")
        else:
            G.add_edge(f"u_{cl[1]}_1", f"u_{cl[2]}_1")
    return G


def cycle_split(G):
    """Replace every vertex v of degree d > 3 by a d-cycle; each cycle vertex keeps one of the
    original neighbours, so every cycle vertex has degree 3."""
    G = G.copy()
    for v in [v for v in G.nodes() if G.degree(v) > 3]:
        nbrs = sorted(G.neighbors(v), key=str)
        d = len(nbrs)
        G.remove_node(v)
        cyc = [f"{v}__c{k}" for k in range(d)]
        for k in range(d):
            G.add_edge(cyc[k], cyc[(k + 1) % d])
            G.add_edge(cyc[k], nbrs[k])
    return G


# name -> (builder, repeated clauses allowed)
BUILDERS = {
    "G0 (prototype)": (build_proto, True),
    "A (pendant clause vertices)": (build_A, True),
    "B (double P3, direct clause edges)": (build_B, False),
    "B + consistency edge t1-t2": (lambda n, c: build_B(n, c, True), False),
}

VARIANTS = {
    "as built": lambda G: G,
    "degree-3 split (paths)": split_degree3,
    "cycle split": cycle_split,
}


# ---------------------------------------------------------------- exact mu
def exact_mu(G):
    """Exact minimum maximal matching by branching: an edge with both ends unmatched must be
    dominated, so some edge touching one of its ends enters the matching."""
    edges = [tuple(e) for e in G.edges()]
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append((u, v))
        adj[v].append((u, v))
    best = [len(G.nodes()) // 2 + 1]

    def rec(matched, size):
        if size >= best[0]:
            return
        free = next(((u, v) for u, v in edges if u not in matched and v not in matched), None)
        if free is None:
            best[0] = size
            return
        u, v = free
        tried = set()
        for w in (u, v):
            for (a, b) in adj[w]:
                if (a, b) in tried or a in matched or b in matched:
                    continue
                tried.add((a, b))
                rec(matched | {a, b}, size + 1)

    rec(frozenset(), 0)
    return best[0]


def approx_mu(G):
    return len(nx.approximation.min_maximal_matching(G))


# ---------------------------------------------------------------- analysis
def affine_fit(points):
    """points: list of (viol, mu). Return (alpha, lam) if mu = alpha + lam*viol exactly, else None."""
    pts = sorted(set(points))
    vs = sorted({v for v, _ in pts})
    if len({m for v, m in pts if v == vs[0]}) > 1:
        return None
    if any(len({m for vv, m in pts if vv == v}) > 1 for v in vs):
        return None
    if len(vs) == 1:
        return (Fraction(pts[0][1]), Fraction(0))
    m = {v: next(mm for vv, mm in pts if vv == v) for v in vs}
    lam = Fraction(m[vs[1]] - m[vs[0]], vs[1] - vs[0])
    alpha = Fraction(m[vs[0]]) - lam * vs[0]
    return (alpha, lam) if all(Fraction(m[v]) == alpha + lam * v for v in vs) else None


# ---------------------------------------------------------------- Yannakakis-Gavril gadget
def build_yg(H):
    """G' of Yannakakis-Gavril Theorem 1 for a graph H of maximum degree <= 3."""
    verts = sorted(H.nodes())
    inc = {v: sorted(H.edges(v), key=lambda e: sorted(map(str, e))) for v in verts}
    B = nx.Graph()
    ev = [("e", tuple(sorted(e))) for e in H.edges()]
    B.add_nodes_from(("v", v) for v in verts)
    B.add_nodes_from(ev)
    for v in verts:
        for e in H.edges(v):
            B.add_edge(("v", v), ("e", tuple(sorted(e))))
    top = [("v", v) for v in verts]
    mate = nx.bipartite.hopcroft_karp_matching(B, top_nodes=top)
    port = {}  # (v, edge) -> 'u' | 'm' | 'p'
    for v in verts:
        es = [tuple(sorted(e)) for e in H.edges(v)]
        free = ["u", "m", "p"]
        mv = mate.get(("v", v))
        if mv is not None:
            port[(v, mv[1])] = "m"
            free.remove("m")
            es.remove(mv[1])
        for e, t in zip(es, [t for t in free if t != "m"] + ["m"]):
            port[(v, e)] = t
    G = nx.Graph()
    for v in verts:
        path = [f"{t}_{v}" for t in ("u", "w1", "w2", "m", "w3", "w4", "p")]
        nx.add_path(G, path)
        G.add_edges_from([(f"w1_{v}", f"s1_{v}"), (f"w3_{v}", f"s3_{v}"), (f"w4_{v}", f"s4_{v}")])
    for a, b in H.edges():
        e = tuple(sorted((a, b)))
        G.add_edge(f"{port[(a, e)]}_{a}", f"{port[(b, e)]}_{b}")
    return G


def tau(H):
    nodes = list(H.nodes())
    for k in range(len(nodes) + 1):
        for S in itertools.combinations(nodes, k):
            s = set(S)
            if all(a in s or b in s for a, b in H.edges()):
                return k


def psi_of_graph(H):
    idx = {v: i for i, v in enumerate(sorted(H.nodes()))}
    cl = [("not", i) for i in idx.values()]
    cl += [("or",) + tuple(sorted((idx[a], idx[b]))) for a, b in H.edges()]
    return len(idx), cl


def yg_main(max_n):
    from networkx.generators.atlas import graph_atlas_g
    print("Yannakakis-Gavril gadget on graphs H with max degree <= 3 (all graphs up to "
          f"{max_n} vertices, no isolated vertices)")
    rows = defaultdict(list)
    for H in graph_atlas_g():
        n = H.number_of_nodes()
        if n < 2 or n > max_n or H.number_of_edges() == 0:
            continue
        if min(d for _, d in H.degree()) == 0 or max(d for _, d in H.degree()) > 3:
            continue
        nv, cl = psi_of_graph(H)
        V = viol(nv, cl)
        t = tau(H)
        G = build_yg(H)
        mu = exact_mu(G)
        rows[n].append((V, t, mu, nx.is_connected(H), max(d for _, d in G.degree())))
    for n, rs in sorted(rows.items()):
        ok = all(V == t for V, t, *_ in rs)
        resid = sorted({mu - V for V, _, mu, *_ in rs})
        print(f"|V(H)|={n}: graphs={len(rs)}, Viol==tau: {ok}, mu(G') - Viol takes values {resid} "
              f"(paper: 2n = {2 * n}), max degree of G' = {max(r[4] for r in rs)}")
        vs = sorted({V for V, *_ in rs})
        lo, hi = vs[0], vs[-1]
        if lo > 0 and hi > lo:
            print(f"   gap compression: Viol ratio {hi}/{lo} = {hi / lo:.3f} becomes "
                  f"mu ratio {2 * n + hi}/{2 * n + lo} = {(2 * n + hi) / (2 * n + lo):.3f}")
    print("\nBHZ needs a violation ratio (1-s)/(1-c) = 1.505415 to beat 25/18 = 1.388889 after the map. "
          "For this gadget the map is mu = 2|V(H)| + Viol with Viol >= |V(H)|/2 on cubic H, so the ratio of "
          "mu-values is at most (2+1.505*a)/(2+a) with a = Viol/|V(H)| >= 1/2, i.e. at most about 1.10: "
          "the baseline 2|V(H)| is far above the tolerance lam*K/50 of Realization.offset_tolerance_bhz.")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "yg":
        yg_main(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
        return
    max_vars = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    max_cl = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    for name, (build, repeats) in BUILDERS.items():
        for variant, transform in VARIANTS.items():
            print(f"\n=== {name}, {variant} ===")
            for n in range(1, max_vars + 1):
                groups = defaultdict(list)  # shape (n, #clauses) -> [(viol, mu)]
                stats = {"maxdeg": 0, "non3": 0, "disconnected": 0, "inst": 0, "ratio": 0.0}
                for k in range(1, max_cl + 1):
                    pick = itertools.combinations_with_replacement if repeats else itertools.combinations
                    for cl in pick(clause_universe(n), k):
                        G = transform(build(n, cl))
                        v = viol(n, cl)
                        mu = exact_mu(G)
                        groups[(n, k)].append((v, mu))
                        stats["inst"] += 1
                        stats["maxdeg"] = max(stats["maxdeg"], max(d for _, d in G.degree()))
                        stats["non3"] = max(stats["non3"], sum(1 for _, d in G.degree() if d != 3))
                        stats["disconnected"] += 0 if nx.is_connected(G) else 1
                        stats["ratio"] = max(stats["ratio"], approx_mu(G) / mu)
                print(f"n_vars={n}: instances={stats['inst']}, max degree={stats['maxdeg']}, "
                      f"max #vertices with degree != 3={stats['non3']}, "
                      f"disconnected={stats['disconnected']}, "
                      f"max approx/mu={stats['ratio']:.3f}")
                for (nn, k), pts in sorted(groups.items()):
                    fit = affine_fit(pts)
                    byv = defaultdict(set)
                    for v, m in pts:
                        byv[v].add(m)
                    func = all(len(s) == 1 for s in byv.values())
                    fit_s = "none" if fit is None else f"mu = {fit[0]} + {fit[1]} * Viol"
                    resid = sorted({m - v for v, m in pts})
                    print(f"   clauses={k}: mu - Viol takes values {resid}; "
                          f"mu function of Viol: {func}; affine: {fit_s}; "
                          f"Viol -> mu values: { {v: sorted(s) for v, s in sorted(byv.items())} }")
    print("\nThe realization (H2) needs: connected, every vertex of degree 3, and mu = lambda*Viol "
          "with zero offset for all instances. Any 'none' or any nonzero alpha above is a failure.")


if __name__ == "__main__":
    main()
