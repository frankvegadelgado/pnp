"""Exhaustively verify the clause-occurrence conflict-graph bridge on small formulas.

A literal is a nonzero integer; `v` denotes x_v and `-v` denotes not x_v.
Each clause is a tuple of one or two literals.  The conflict graph has one
vertex per literal occurrence, an edge inside every binary clause, and an edge
between every pair of complementary occurrences.  The script checks

    alpha(H_phi) = OPT(phi)
    OPT(F_{H_phi}) = |E(H_phi)| + OPT(phi)

and checks the constructive decoding inequality for every graph-Horn
assignment on every enumerated formula.
"""

from itertools import combinations, combinations_with_replacement, product


Clause = tuple[int, ...]
Formula = tuple[Clause, ...]


def satisfies_literal(assignment: tuple[bool, ...], literal: int) -> bool:
    value = assignment[abs(literal) - 1]
    return value if literal > 0 else not value


def formula_value(formula: Formula, assignment: tuple[bool, ...]) -> int:
    return sum(any(satisfies_literal(assignment, lit) for lit in clause) for clause in formula)


def formula_optimum(formula: Formula, variables: int) -> int:
    return max(formula_value(formula, a) for a in product((False, True), repeat=variables))


def conflict_graph(formula: Formula) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    occurrences: list[tuple[int, int]] = []
    for clause_index, clause in enumerate(formula):
        for literal in clause:
            occurrences.append((clause_index, literal))

    edges: set[tuple[int, int]] = set()
    for u, v in combinations(range(len(occurrences)), 2):
        clause_u, literal_u = occurrences[u]
        clause_v, literal_v = occurrences[v]
        if clause_u == clause_v or literal_u == -literal_v:
            edges.add((u, v))
    return occurrences, sorted(edges)


def is_independent(mask: int, edges: list[tuple[int, int]]) -> bool:
    return all(not ((mask >> u) & 1 and (mask >> v) & 1) for u, v in edges)


def independence_number(vertices: int, edges: list[tuple[int, int]]) -> int:
    return max(mask.bit_count() for mask in range(1 << vertices) if is_independent(mask, edges))


def graph_horn_value(mask: int, vertices: int, edges: list[tuple[int, int]]) -> int:
    violated_edges = sum((mask >> u) & 1 and (mask >> v) & 1 for u, v in edges)
    return mask.bit_count() + len(edges) - violated_edges


def decode_selected_occurrences(
    mask: int, occurrences: list[tuple[int, int]], edges: list[tuple[int, int]], variables: int
) -> tuple[bool, ...]:
    selected = {v for v in range(len(occurrences)) if (mask >> v) & 1}
    for u, v in edges:
        if u in selected and v in selected:
            selected.remove(v)
    assignment = [False] * variables
    for vertex in selected:
        literal = occurrences[vertex][1]
        assignment[abs(literal) - 1] = literal > 0
    return tuple(assignment)


def verify_formula(formula: Formula, variables: int) -> None:
    occurrences, edges = conflict_graph(formula)
    source_opt = formula_optimum(formula, variables)
    alpha = independence_number(len(occurrences), edges)
    assert alpha == source_opt, (formula, alpha, source_opt)

    horn_opt = max(
        graph_horn_value(mask, len(occurrences), edges)
        for mask in range(1 << len(occurrences))
    )
    assert horn_opt == len(edges) + source_opt, (formula, horn_opt, len(edges), source_opt)

    for mask in range(1 << len(occurrences)):
        horn_value = graph_horn_value(mask, len(occurrences), edges)
        decoded = decode_selected_occurrences(mask, occurrences, edges, variables)
        assert formula_value(formula, decoded) >= horn_value - len(edges), (
            formula,
            mask,
            horn_value,
            decoded,
        )


def main() -> None:
    variables = 2
    literals = tuple(range(1, variables + 1)) + tuple(range(-variables, 0))
    units = [(lit,) for lit in literals]
    binaries = [
        pair
        for pair in combinations(literals, 2)
        if pair[0] != -pair[1]
    ]
    clause_types = units + binaries

    checked = 0
    for clause_count in range(1, 5):
        for formula in combinations_with_replacement(clause_types, clause_count):
            verify_formula(formula, variables)
            checked += 1
    print(f"verified {checked} formulas; conflict bridge and decoder are exact")


if __name__ == "__main__":
    main()
