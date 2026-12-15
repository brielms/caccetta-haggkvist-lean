"""Exact integral routing and price checks for RimAlternating.md. Run on Colab."""
from fractions import Fraction as F


def vertices(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length()-1
        mask ^= x


def prime(out, incoming):
    full = (1 << len(out))-1

    def extend(i, j):
        used, queue = (1 << i), (1 << j)
        while queue:
            x = queue & -queue
            q = x.bit_length()-1
            used |= x
            new = (out[q] ^ out[i]) | (incoming[q] ^ incoming[i])
            queue = ((queue ^ x) | new) & ~used
            if (used | queue) == full:
                return True
        return False

    # Rotation by five vertices is an automorphism.
    return all(extend(i, j) for i in range(5) for j in range(i+1, len(out)))


def check(t):
    r = 5*t+2
    m = 3*t+2
    n = 5*m
    V = range(n)

    def H(i):
        a = (5*i) % n
        return list(range(a, a+4))

    def L(i):
        return (5*i+4) % n

    def mask(A):
        return sum(1 << x for x in A)

    out = []
    for i in range(m):
        common = mask(v for j in range(i+1, i+t+1) for v in H(j)+[L(j)])
        for j in range(4):
            out.append(common | mask([H(i)[(j+1) % 4], L(i)]))
        out.append(common | mask(H(i+t+1)[:2]))
    assert all(s.bit_count() == r for s in out)
    incoming = [0]*n
    for i, row in enumerate(out):
        for j in vertices(row):
            incoming[j] |= 1 << i
    for i in V:
        assert incoming[i].bit_count() == [r, r, r-1, r-1, r+2][i % 5]
        assert not (out[i] & (incoming[i] | (1 << i)))
    assert all(not (incoming[i] & out[j]) for i in range(5) for j in vertices(out[i]))
    if t <= 10:
        assert prime(out, incoming)
    gap = [((1 << n)-1) ^ (out[i] | incoming[i] | (1 << i)) for i in V]
    reached = []
    for i in V:
        b = 0
        for j in vertices(out[i]):
            b |= out[j]
        reached.append(b & gap[i])
    missing = sum(1 for i in V for j in vertices(gap[i])
                  if not ((reached[i] >> j) & (reached[j] >> i) & 1))
    assert missing == 20*m

    # Each row has a separate injection from the retained heads to gaps.
    # Also assign disjoint pools for the shared fractional price test.
    zero = []
    for j in range(5):
        pools = []
        # A pair (singleton, quartet) gets the four at its far end and the singleton after them.
        def group(a):
            return [L(a)]+H(a+1), H(a+t+1)+[L(a+t+1)]

        if j < 4:
            pools.append(([H(0)[(j+1) % 4]], [H(0)[(j+2) % 4]]))
            pools.extend(group(a) for a in range(t))
            pools.append(([L(t)], H(2*t+1)[:2]))
            omitted = None
            tight = 0
        else:
            tight = mask(H(t+1)[2:]+[L(t+1)])
            assert sum(head in H(1) for head in vertices(out[j])) == 4
            assert (gap[j] & out[H(1)[0]]) == tight
            assert all(gap[j] & out[v] == tight for v in H(1))
            omitted = H(1)[2]
            pools.append((H(1), list(vertices(tight))))
            pools.extend(group(a) for a in range(1, t))
            pools.append(([L(t)]+H(t+1)[:2], H(2*t+1)+[L(2*t+1)]))
        zero.append(tight)
        used_heads, used_targets = 0, 0
        for heads, targets in pools:
            assert not used_heads & mask(heads)
            assert not used_targets & mask(targets)
            used_heads |= mask(heads)
            used_targets |= mask(targets)
            assert used_targets & ~gap[j] == 0
            # Check every cut of this small block. The pools are disjoint.
            for u in range(1, 1 << len(heads)):
                chosen = [v for a, v in enumerate(heads) if u >> a & 1]
                neighborhood = 0
                for v in chosen:
                    neighborhood |= out[v]
                cap = (neighborhood & mask(targets)).bit_count()
                assert len(chosen) - int(omitted in chosen) <= cap
                demand = sum(4 if v % 5 == 4 else 3 for v in chosen)
                if mask(targets) == tight:
                    assert demand <= 4*cap
                else:
                    assert 5*demand <= 16*cap
        assert used_heads == out[j]

    def raw(x):
        return m*sum(2*x[i]*(incoming[i].bit_count()-gap[i].bit_count())
                     + x[i]*sum(x[j] for j in vertices(gap[i])) for i in range(5))

    assert raw([0, 0, 1, 0, 0]*m) == (t-9)*m
    x = [F(1, 4)]*4+[F(0)]
    bill = raw(x*m)
    assert bill == (t-F(27, 4))*m
    credit = F(sum(row.bit_count() for row in gap)-2*m*sum(z.bit_count() for z in zero), 25)
    assert bill-credit == -F(751, 100)*m
    print(f't={t} n={n} r={r} shared={(t-9)*m} '
          f'arc={2*m-missing} shared_with_reserves_at_most={bill-credit}')


if __name__ == '__main__':
    for t in [1, 2, 3, 10, 20, 40, 80]:
        check(t)
