"""Exact integer checks of the original and corrected pruning scores at q = 3."""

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

    def retained(s):
        return mass[(forward[s] | second[s]) & ~third[s]]

    def symmetric_cost(s):
        return mix_column(s) + mix_row(s) - retained(s)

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
    psi_upper = mix_upper = symmetric_upper = 0
    for i, w in enumerate(WEIGHTS):
        root = 1 << i
        choices = [s for s in range(1, full + 1)
                   if s & root and not (second[s] | third[s]) & root]
        pairs = [(s, t) for s in choices for t in choices
                 if not forward[s] & forward[t] & root]
        psi_upper += w * max(psi(s) + psi(t) for s, t in pairs)
        mix_upper += w * max(mix_column(s) + mix_row(t) for s, t in pairs)
        symmetric_upper += w * max(symmetric_cost(s) + symmetric_cost(t) for s, t in pairs)

    psi_val, _, psi_c3 = scores(*PSI_PAIR)
    _, mix_val, _ = scores(*MIX_PAIR)
    assert (psi_upper, mix_upper) == (psi_val, mix_val) == (-78, -73)
    assert psi_c3 == 156
    for (columns, rows), expected in [(PSI_PAIR, (-161, -151, 264, -576)),
                                       (MIX_PAIR, (-73, -198, 309, -580))]:
        _, direct, _ = scores(columns, rows)
        _, reverse, _ = scores(rows, columns)
        restored = sum(w * (retained(p) + retained(r)) for w, p, r in zip(WEIGHTS, columns, rows))
        assert (direct, reverse, restored, direct + reverse - restored) == expected
    assert symmetric_upper == -576
    assert 2 * psi_val - symmetric_upper == 420

    child = (1 << 0) | (1 << 9)
    outside = full ^ child
    assert mass[outside] == 18 and mass[forward[child] & outside] == 12
    assert [mass[ROWS[i] & outside] for i in (0, 9)] == [6, 6]
    assert [WEIGHTS[i] + 3 * mass[ROWS[i]] for i in (0, 9)] == [32, 22]
    print(f"Order 24, max Psi = {psi_val}, max MIX = {mix_val}, "
          f"max corrected symmetric score = {symmetric_upper}, "
          f"corrected margin on the MIX pair = {2 * psi_val + 580}")


def check_tightness_transfer():
    # Six-vertex seed from the two-step experiments. Enumerate all compatible
    # P,Q on the seed. The terminal four-cycle preserves the optima.
    from itertools import product

    seed = (20, 9, 48, 21, 32, 2)
    n = len(seed)
    full = (1 << n) - 1
    f = [0] * (full + 1)
    for s in range(1, full + 1):
        bit = s & -s
        f[s] = f[s ^ bit] | seed[bit.bit_length() - 1]
    ff = [f[s] for s in f]
    fff = [f[s] for s in ff]
    choices = [[s for s in range(full + 1)
                if s & (1 << i) and not (ff[s] | fff[s]) & (1 << i)] for i in range(n)]
    options = list(product(*choices))
    assert len(options) == 256
    max_psi = max_mix = max_c3 = None
    for p in options:
        # For fixed columns of P each row of Q can be selected independently.
        psi = sum(s.bit_count() - f[s].bit_count() for s in p)
        mix = sum(ff[s].bit_count() - fff[s].bit_count() for s in p)
        def c3(s):
            return 2 * s.bit_count() + fff[s].bit_count() - 3 * f[s].bit_count()
        total_c3 = sum(map(c3, p))
        for i, row_choices in enumerate(choices):
            allow = [t for t in row_choices if all(
                not (((f[s] | ff[s]) & (1 << i) and f[t] & (1 << j))
                     or (f[s] & (1 << i) and ff[t] & (1 << j))) for j, s in enumerate(p))]
            best = max(t.bit_count() - f[t].bit_count() for t in allow)
            psi += best
            mix += max(f[t].bit_count() - ff[t].bit_count() for t in allow)
            total_c3 += max(c3(t) for t in allow if t.bit_count() - f[t].bit_count() == best)
        if max_psi is None or psi > max_psi:
            max_psi, max_c3 = psi, total_c3
        elif psi == max_psi:
            max_c3 = max(max_c3, total_c3)
        if max_mix is None or mix > max_mix:
            max_mix = mix
    assert (max_psi, max_mix, max_c3) == (-6, -5, -2)
    # Each new cycle vertex has zero slack. Each seed vertex gains four
    # neighbours and four vertices in its ball, decreasing its slack by eight.
    for i in range(n):
        root = 1 << i
        ball = f[root] | ff[root] | fff[root]
        assert not ball & root
        assert ball.bit_count() - 3 * f[root].bit_count() - 8 <= 0
    print("Order 10, max Psi = -6, max MIX = -5, best maximizing sum c3 = -2")

if __name__ == "__main__":
    main()
    check_tightness_transfer()
