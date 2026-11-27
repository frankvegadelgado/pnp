"""Exhaustively verify the degree-three vertex-splitting construction.

For a vertex x, partition N(x)=Y union Z with |Y|=2 and replace x by the
path y-x0-z, attaching Y to y and Z to z.  Every split has

    alpha(G') = alpha(G) + 1,
    |V(G')| = |V(G)| + 2,
    |E(G')| = |E(G)| + 2.

Repeated splitting removes all degree above three.  The script exhaustively
checks every simple graph through five vertices and evaluates the rational
graph-Horn endpoint for original regular degrees 4 through 10.
"""

from fractions import Fraction
from itertools import combinations


Edge = tuple[int, int]


def canonical(u: int, v: int) -> Edge:
    return (u, v) if u < v else (v, u)


def neighbors(vertices: int, edges: set[Edge], vertex: int) -> list[int]:
    result = []
    for u, v in edges:
        if u == vertex:
            result.append(v)
        elif v == vertex:
            result.append(u)
    return sorted(result)


def independence_number(vertices: int, edges: set[Edge]) -> int:
    best = 0
    for mask in range(1 << vertices):
        if all(not ((mask >> u) & 1 and (mask >> v) & 1) for u, v in edges):
            best = max(best, mask.bit_count())
    return best


def split_vertex(vertices: int, edges: set[Edge], vertex: int) -> tuple[int, set[Edge]]:
    ns = neighbors(vertices, edges, vertex)
    assert len(ns) > 3
    left = ns[:2]
    right = ns[2:]
    y, middle, z = vertex, vertices, vertices + 1

    new_edges = {edge for edge in edges if vertex not in edge}
    new_edges.update(canonical(y, u) for u in left)
    new_edges.update(canonical(z, u) for u in right)
    new_edges.add(canonical(y, middle))
    new_edges.add(canonical(middle, z))
    return vertices + 2, new_edges


def reduce_to_subcubic(vertices: int, edges: set[Edge]) -> tuple[int, set[Edge], int]:
    splits = 0
    while True:
        high = next(
            (v for v in range(vertices) if len(neighbors(vertices, edges, v)) > 3),
            None,
        )
        if high is None:
            return vertices, edges, splits
        before_alpha = independence_number(vertices, edges)
        before_vertices, before_edges = vertices, len(edges)
        vertices, edges = split_vertex(vertices, edges, high)
        assert independence_number(vertices, edges) == before_alpha + 1
        assert vertices == before_vertices + 2
        assert len(edges) == before_edges + 2
        splits += 1


def exhaustive_graph_check(max_vertices: int = 5) -> int:
    checked = 0
    for vertices in range(1, max_vertices + 1):
        possible = list(combinations(range(vertices), 2))
        for edge_mask in range(1 << len(possible)):
            edges = {
                edge for bit, edge in enumerate(possible) if (edge_mask >> bit) & 1
            }
            alpha = independence_number(vertices, edges)
            reduced_vertices, reduced_edges, splits = reduce_to_subcubic(vertices, edges)
            assert independence_number(reduced_vertices, reduced_edges) == alpha + splits
            assert max(
                (len(neighbors(reduced_vertices, reduced_edges, v)) for v in range(reduced_vertices)),
                default=0,
            ) <= 3
            checked += 1
    return checked


def endpoint(d: int) -> Fraction:
    padding = Fraction(5 * d - 12, 2 * d - 5)
    return (padding + Fraction(5, 6)) / (padding + 1)


def main() -> None:
    checked = exhaustive_graph_check()
    threshold = Fraction(94_615_981, 100_000_000)
    for d in range(4, 11):
        value = endpoint(d)
        expected = Fraction(40 * d - 97, 42 * d - 102)
        assert value == expected
        assert value > Fraction(20, 21) > threshold
        print(f"d={d}: split endpoint={value} ({float(value):.9f})")
    print(f"verified vertex splitting on all {checked} simple graphs through 5 vertices")


if __name__ == "__main__":
    main()
