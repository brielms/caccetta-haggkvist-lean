"""Exact integer certificate against the tight two-step pruning inequality at q = 3."""

# Type i has WEIGHTS[i] independent vertices. A set bit j denotes all arcs i -> j.
ROWS = (928, 96, 74, 66, 66, 896, 33, 284, 28, 28)
WEIGHTS = (2, 2, 1, 1, 4, 4, 4, 1, 1, 4)

# Columns of P and rows of Q, in type order, lifted by taking whole fibers.
PSI_PAIR = (
    (33, 66, 28, 24, 28, 32, 64, 896, 768, 896),
    (97, 90, 28, 24, 28, 32, 64, 896, 768, 896),
)
MIX_PAIR = (
    (1, 26, 4, 8, 16, 33, 64, 128, 384, 640),
    (1, 66, 772, 8, 276, 32, 66, 160, 256, 672),
)


def main():
    n = len(ROWS)
    full = (1 << n) - 1
    forward = [0] * (full + 1)
    mass = [0] * (full + 1)
    for mask in range(1, full + 1):
        bit = mask & -mask
        i = bit.bit_length() - 1
        forward[mask] = forward[mask ^ bit] | ROWS[i]
        mass[mask] = mass[mask ^ bit] + WEIGHTS[i]

    second = [forward[s] for s in forward]
    third = [forward[s] for s in second]
    slacks = []
    for i in range(n):
        root = 1 << i
        ball = forward[root] | second[root] | third[root]
        assert not ball & root
        reached = root
        for _ in range(n):
            reached |= forward[reached]
        assert reached == full
        slacks.append(mass[ball] - 3 * mass[forward[root]])
    assert mass[full] == 24
    assert slacks == [-8, -2, -2, 0, 0, 0, 0, -2, 0, 0]
    # A set meeting every type has full image. Every other set is at most as
    # large as the union of the fibers it meets and has exactly the same image.
    assert forward[full] == full
    assert min(mass[forward[s]] - mass[s] for s in range(1, full)) == 1

    def psi(s):
        return mass[s] - mass[forward[s]]

    def mix_column(s):
        return mass[second[s]] - mass[third[s]]

    def mix_row(s):
        return mass[forward[s]] - mass[second[s]]

    def c3(s):
        return 2 * mass[s] + mass[third[s]] - 3 * mass[forward[s]]

    def scores(columns, rows):
        for i in range(n):
            assert (columns[i] & rows[i]) & (1 << i)
            for j, column in enumerate(columns):
                row = rows[i]
                column1 = bool(forward[column] & (1 << i))
                column2 = bool(second[column] & (1 << i))
                row1 = bool(forward[row] & (1 << j))
                row2 = bool(second[row] & (1 << j))
                assert not ((column1 or column2) and row1 or column1 and row2)
        return (
            sum(w * (psi(p) + psi(r)) for w, p, r in zip(WEIGHTS, columns, rows)),
            sum(w * (mix_column(p) + mix_row(r)) for w, p, r in zip(WEIGHTS, columns, rows)),
            sum(w * (c3(p) + c3(r)) for w, p, r in zip(WEIGHTS, columns, rows)),
        )

    # The diagonal conditions apply even to choices of individual copies inside a fiber.
    psi_upper = mix_upper = 0
    for i, w in enumerate(WEIGHTS):
        root = 1 << i
        choices = [s for s in range(1, full + 1)
                   if s & root and not (second[s] | third[s]) & root]
        pairs = [(s, t) for s in choices for t in choices
                 if not forward[s] & forward[t] & root]
        psi_upper += w * max(psi(s) + psi(t) for s, t in pairs)
        mix_upper += w * max(mix_column(s) + mix_row(t) for s, t in pairs)

    psi_val, _, psi_c3 = scores(*PSI_PAIR)
    _, mix_val, _ = scores(*MIX_PAIR)
    assert (psi_upper, mix_upper) == (psi_val, mix_val) == (-78, -73)
    assert psi_c3 == 156
    print(f"Order 24, max Psi = {psi_val}, max MIX = {mix_val}, "
          f"sum c3 at the supplied Psi maximizer = {psi_c3}")


if __name__ == "__main__":
    main()
