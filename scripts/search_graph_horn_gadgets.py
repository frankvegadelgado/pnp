"""Exhaustively search graph-Horn surplus gadgets with two fixed terminals.

The search is independent evidence for the direct bridge: all four predicate
types used by MAX-{1,2}-HORN-SAT occur as tiny graph-Horn surplus tables.  The
global reduction uses the composable conflict graph proved in the manuscript.
"""

from itertools import combinations


TARGETS = {
    "x_or_y": (0, 1, 1, 1),
    "not_x_or_y": (1, 1, 0, 1),
    "x": (0, 0, 1, 1),
    "not_x": (1, 1, 0, 0),
}


def surplus_table(n: int, edge_mask: int) -> tuple[int, int, int, int]:
    edges = list(combinations(range(n), 2))
    table = []
    for x, y in ((0, 0), (0, 1), (1, 0), (1, 1)):
        best = -10**9
        for aux_mask in range(1 << (n - 2)):
            selected = x | (y << 1) | (aux_mask << 2)
            value = selected.bit_count()
            value -= sum(
                (edge_mask >> bit) & 1 and (selected >> u) & 1 and (selected >> v) & 1
                for bit, (u, v) in enumerate(edges)
            )
            best = max(best, value)
        table.append(best)
    return tuple(table)


def main(max_vertices: int = 6) -> None:
    found: dict[str, tuple[int, list[tuple[int, int]], tuple[int, ...]]] = {}
    for n in range(2, max_vertices + 1):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            table = surplus_table(n, mask)
            base = min(table)
            normalized = tuple(value - base for value in table)
            for name, target in TARGETS.items():
                if name not in found and normalized == target:
                    chosen = [edge for bit, edge in enumerate(edges) if (mask >> bit) & 1]
                    found[name] = (n, chosen, table)
        if len(found) == len(TARGETS):
            break

    for name in TARGETS:
        if name not in found:
            raise AssertionError(f"{name} not found through {max_vertices} vertices")
        n, edges, table = found[name]
        print(f"{name}: n={n}, edges={edges}, surplus={table}")


if __name__ == "__main__":
    main()
