"""Exact checks for GroupExits.md. Run on Colab with assertions enabled."""
import numpy as np

from check_neighborhood_weights import circulant
from check_prime_transfers import is_prime


def example(k, modify):
    block = circulant(10, 3)
    if modify:
        for i in (0, 1):
            block[i, i+4] = 1
            block[i+4, i+7] = 0
    c, j = np.divmod(np.arange(30*k), 10)
    d = (c[None, :] - c[:, None]) % (3*k)
    opposite = (j[:, None] + j[None, :]) % 2
    a = ((d > 0) & (d < k)).astype(int)
    a += (d == k)*opposite + (d == 0)*block[j[:, None], j[None, :]]
    f = ((c+k) % (3*k))*10 + 1 - j % 2
    return a, c, f


def evaluate(a, c, f, w):
    """Use p = c ∘ f and the external exits of f."""
    q = c[f]
    same = np.equal.outer(c, c)
    repeat = np.equal.outer(q, q)
    holes = 1 - a - a.T - np.eye(len(a), dtype=int)
    assert holes.min() >= 0
    e = a[f, :]*(c[None, :] != q[:, None])
    tails = a*(~same)*repeat
    assert np.all(e <= holes*(~same)*(~repeat))
    assert not ((tails@a)*(1-a)*(same | e.astype(bool))).any()
    spare = (holes*(~same) - e)@w
    own = same@w
    chosen = (c[None, :] == q[:, None])@w
    inside = w + 3*(a*same)@w
    score = w + 3*a@w
    bill = 4*(inside-own) + 2*(score[f]-3*e@w-chosen) - spare
    assert np.array_equal(score[f]-3*e@w, inside[f])
    surplus = score-w.sum()
    net = 4*surplus + 2*surplus[f] + 2*(own-chosen) + 5*spare
    assert w@bill == w@net
    return int(w@bill), int(w@spare), int(np.max(inside-own))


def check(k, modify):
    a, c, f = example(k, modify)
    n = len(a)
    assert is_prime(a)
    assert not (np.trace(a) or np.trace(a@a) or np.trace(a@a@a))
    for b in (a, a.T):
        assert b.sum(axis=1).min() > 0
        # Every arc has a common successor of its endpoints.
        assert np.all((b@b.T)[b == 1] > 0)
    w = np.ones(n, dtype=object)
    high = evaluate(a, c, f, w)
    low = evaluate(a, c, f+4, w)
    if modify:
        assert high == (n, 5*n, 3)
        assert low == (-11*n, 5*n, 3)
    else:
        assert high == low == (-5*n, 5*n, 0)
        assert np.all(a@w == 10*k-2)
    # Unequal weights exercise the signed accounting identity.
    evaluate(a, c, f, np.array([i % 17 + 1 for i in range(n)], dtype=object))
    print(n, int(modify), high[0], low[0])


def rank_example(k, high):
    a, c, f = example(k, not high)
    if high:
        # Increase the score at vertex zero to 19 within every class.
        for i in range(0, len(a), 10):
            a[i, i+4:i+7] = 1
            a[i+4:i+7, i+7:i+10] = 0
    else:
        # Change the two sets at distance k from 5+5 to 3+7.
        # Relabel the interior to put a high-score vertex in each set.
        u = np.arange(len(a)) % 10
        far = (c[None, :] - c[:, None]) % (3*k) == k
        a[far] = ((u[:, None] < 3) != (u[None, :] < 3))[far]
        perm = np.array([0, 3, 2, 1, 4, 5, 6, 7, 8, 9])
        for i in range(0, len(a), 10):
            a[i:i+10, i:i+10] = a[np.ix_(i+perm, i+perm)]
        f = ((c+k) % (3*k))*10 + 3*(u < 3)
    return a, c, f


def rank_check(k, high):
    a, c, f = rank_example(k, high)
    n = len(a)
    assert is_prime(a)
    assert not (np.trace(a) or np.trace(a@a) or np.trace(a@a@a))
    same = np.equal.outer(c, c)
    holes = 1 - a - a.T - np.eye(n, dtype=int)
    alpha = 1 + 3*(a*same).sum(axis=1)
    b = same.sum(axis=1)
    u = (same*(alpha[None, :] < alpha[:, None])).sum(axis=1)
    assert np.all((a*(~same)).sum(axis=1) > 0)
    assert alpha.sum() <= b.sum() and alpha.max() > 10
    assert np.all((2*(alpha-b) <= u) | (alpha <= 3*u))
    if high:
        assert np.all((alpha == 19) == (2*(alpha-b) > u))

    def price(p, e):
        repeat = np.equal.outer(p, p)
        tails = a*(~same)*repeat
        assert np.all(e <= holes*(~same)*(~repeat))
        assert not ((tails@a)*(1-a)*(same | e.astype(bool))).any()
        left = (holes*(~same)-e).sum(axis=1)
        dest = (p[:, None] == c[None, :]).sum(axis=1)
        score = 1 + 3*a[f].sum(axis=1)
        charge = 4*(alpha-b) + 2*(score-3*e.sum(axis=1)-dest) - left
        return charge, 5*left - 2*dest

    p = c[f].copy()
    e = a[f, :]*(c[None, :] != p[:, None])
    initial, gain = price(p, e)
    leave = gain > 0
    p[leave] = n + np.flatnonzero(leave)
    e[leave] = (holes*(~same))[leave]
    final, _ = price(p, e)
    assert np.array_equal(initial-final, np.maximum(0, gain))
    stats = (int(initial.sum()), int(final.sum()), int(leave.sum()))
    assert stats == ((12*k, -138*k, 30*k) if high else (6*k, -309*k, 21*k))
    print(n, int(alpha.max()), *stats)


def critical(r):
    """Check the exit count in the proof for the triangular circulant."""
    a = circulant(3*r, r)
    z = 1 - a - a.T - np.eye(len(a), dtype=int)
    for i in range(len(a)):
        for d in range(1, r+1):
            assert z[i]@a[(i+d) % len(a)] == min(d, r-1)


if __name__ == "__main__":
    assert __debug__
    print("order modified first second")
    for k in (2, 3, 4, 6):
        for variant in (False, True):
            check(k, variant)
    print("order max-score before after released")
    for k in (2, 3, 4):
        for high in (False, True):
            rank_check(k, high)
    for r in range(2, 31):
        critical(r)
    print("critical exit counts verified")
