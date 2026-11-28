"""Exhaustively check w_2(9;9)=59 from Table 3 of Maran et al."""

from functools import cache


def main():
    length, board, budget = 9, 59, 8
    edges = [
        tuple(start + i * step for i in range(length))
        for step in range(1, (board - 1) // (length - 1) + 1)
        for start in range(1, board - (length - 1) * step + 1)
    ]
    lower = {1, 9, 16, 23, 30, 37, 44, 51}
    assert len(lower) == budget and max(lower) < board
    assert all(lower.intersection(edge) for edge in edges if edge[-1] < board)

    site_masks = [sum(1 << x for x in edge) for edge in edges]
    incident = [0] * (board + 1)
    for i, edge in enumerate(edges):
        for x in edge:
            incident[x] |= 1 << i

    @cache
    def can_hit(unhit, remaining):
        if not unhit:
            return True
        if remaining == 0:
            return False
        # Disjoint progressions need distinct marks. Any disjoint family is
        # sufficient to justify pruning when its size exceeds the budget.
        occupied = count = 0
        pending = unhit
        while pending:
            bit = pending & -pending
            mask = site_masks[bit.bit_length() - 1]
            pending ^= bit
            if not occupied & mask:
                occupied |= mask
                count += 1
                if count > remaining:
                    return False
        first = (unhit & -unhit).bit_length() - 1
        # Every extension must put a mark at some position in this edge.
        return any(can_hit(unhit & ~incident[x], remaining - 1) for x in edges[first])

    assert not can_hit((1 << len(edges)) - 1, budget)
    print(f"w_2(9;9)=59 verified over {can_hit.cache_info().currsize} search states.")


if __name__ == "__main__":
    main()
