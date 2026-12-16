"""Exact unit-price controls for LoadPrices. Run on Colab with Python 3."""

from fractions import Fraction
from functools import cache


class Instance:
    def __init__(self, rows):
        self.full = (1 << len(rows)) - 1
        self.out = rows
        assert all(0 <= row <= self.full for row in rows)
        self.gaps, self.low = [], []
        for i, row in enumerate(rows):
            back = sum(1 << j for j in self.ids(self.full) if rows[j] >> i & 1)
            assert not ((row | back) & (1 << i)) and not (row & back)
            assert not (self.heads(row) & back)
            self.gaps.append(self.full ^ (row | back | (1 << i)))
            self.low.append(1 + 3 * min(rows[j].bit_count() for j in self.ids(row | (1 << i))))
        self.q = len(rows) + 3 * sum(z.bit_count() for z in self.gaps)

    @staticmethod
    def ids(bits):
        while bits:
            yield (bits & -bits).bit_length() - 1
            bits &= bits - 1

    def heads(self, group):
        out = 0
        for j in self.ids(group):
            out |= self.out[j]
        return out

    def across(self):
        for i in self.ids(self.full):
            seen = 1 << i
            while True:
                new = seen | self.heads(seen)
                if new == seen:
                    break
                seen = new
            if seen != self.full:
                return False
        return True

    @cache
    def cost(self, group):
        """Return four times the least charge, then twice the price."""
        rows = list(self.ids(group))
        # Every permitted head is usable simultaneously within this group.
        free = [self.gaps[i] & ~group & ~self.heads(group & self.out[i]) for i in rows]
        lo = max(0, max(self.low[i] - 3 * z.bit_count() for i, z in zip(rows, free)))
        # The breakpoints are integers. Between them the derivative of the
        # group objective is twice the price minus an integer in [0, |group|].
        return min((h*h + 2 * sum(max(0, 2*self.low[i]-h) for i in rows), h)
                   for h in range(2*lo, 2*max(self.low[i] for i in rows) + 1))

    def margin(self, blocks):
        seen = total = 0
        for group in blocks:
            assert group and group != self.full and not (group & seen)
            seen |= group
            total += self.cost(group)[0]
        assert seen == self.full
        return Fraction(total, 4) - self.q

    def optimum(self):
        @cache
        def solve(s):
            if not s:
                return 0
            first = s & -s
            g = s
            best = None
            while g:
                if g & first and g != self.full:
                    v = self.cost(g)[0] + solve(s ^ g)
                    if best is None or v < best:
                        best = v
                g = (g - 1) & s
            return best

        return Fraction(solve(self.full), 4) - self.q


def check_controls():
    nine = Instance([2, 156, 504, 496, 288, 65, 129, 272, 33])
    assert nine.across() and nine.q == 69
    assert nine.margin([1 << i for i in range(9)]) == Fraction(19, 4)
    plan = [[6, 1], [5, 0], [7, 4, 3, 2], [8]]
    groups = [sum(1 << j for j in part) for part in plan]
    assert [nine.cost(g)[1] for g in groups] == [2, 2, 8, 1]
    assert nine.margin(groups) == Fraction(-81, 4)
    print("Nine-vertex control, best proper partition", nine.optimum())
    for rows in ([4, 125, 16, 117, 32, 1, 53], [4, 61, 16, 53, 32, 1, 63]):
        small = Instance(rows)
        assert not small.across() and small.optimum() == 1
        print("One-way cut with optimal excess one", rows)
    for r in range(1, 11):
        n = 3*r + 1
        tight = Instance([sum(1 << ((i+j) % n) for j in range(1, r+1)) for i in range(n)])
        assert tight.margin([1 << i for i in range(n)]) == 0
    print("Tight circulants through order 31 passed at equality")


if __name__ == "__main__":
    check_controls()
