"""Unrestricted simulated annealing on directed, saturated, q-free graphs."""
from math import exp, isfinite, log1p
from random import Random

import numpy as np

from dag_controls import controls, circulant


def prime(A):
    """Close every pair under vertices distinguishing it in either direction.

    For a fixed anchor a, any module containing it and b contains every vertex
    distinguishing a from b. Iteration yields the least module of this pair.
    """
    n = len(A)
    if n <= 62:
        bits = 1 << np.arange(n, dtype=np.int64)
        out, inc = (A @ bits).tolist(), (A.T @ bits).tolist()
    else:
        out, inc = (
            [sum(1 << int(i) for i in np.flatnonzero(row)) for row in M]
            for M in (A, A.T)
        )
    full = (1 << n) - 1
    for a in range(n - 1):
        diffs = [(out[a] ^ x) | (inc[a] ^ y) for x, y in zip(out, inc)]
        for b in range(a + 1, n):
            closure = (1 << a) | (1 << b)
            pending = diffs[b] & ~closure
            while pending and (closure | pending) != full:
                low = pending & -pending
                closure |= low
                pending = (pending | diffs[low.bit_length() - 1]) & ~closure
            if (closure | pending) != full:
                return False
    return True


def _paths(A, q):
    # For n<=127 and q<=5 all walk counts fit comfortably into int32.
    power = A @ A
    paths = power
    for _ in range(3, q):
        power = power @ A
        paths = paths + power
    return paths


def saturated(A, q):
    """Check orientation, girth >q and maximality for each ordered gap."""
    A = np.asarray(A, dtype=np.int32)
    free = 1 - np.eye(len(A), dtype=np.int32) - A - A.T
    paths = _paths(A, q)
    return bool(
        np.all((A == 0) | (A == 1))
        and free.min() >= 0
        and not np.any(paths * A.T)
        and not np.any((paths == 0) & (free == 1))
    )


def _saturate(A, q, rng):
    # Additions can only remove candidates. Recheck every candidate against
    # the updated graph, even if there was no short return path initially.
    paths = _paths(A, q)
    np.fill_diagonal(paths, 1)
    choices = np.argwhere((A + A.T == 0) & (paths.T == 0)).tolist()
    rng.shuffle(choices)
    for i, j in choices:
        if A[j, i]:
            continue
        v = A[j]
        for k in range(2, q):
            if v @ A[:, i]:
                break
            if k + 1 < q:
                v = v @ A
        else:
            A[i, j] = 1
    return A


def _force(A, q, i, j, rng):
    """Remove a random edge from each still-existing short return, add i→j."""
    A[j, i] = 0
    for k in np.flatnonzero(A[j] & A[:, i]):
        edge = (j, k) if rng.getrandbits(1) else (k, i)
        A[edge] = 0
    if q >= 4:
        for k, l in np.argwhere(A & A[j, :, None] & A[:, i]).tolist():
            if A[j, k] and A[k, l] and A[l, i]:
                A[rng.choice(((j, k), (k, l), (l, i)))] = 0
    if q >= 5:
        for k in np.flatnonzero(A[j]):
            for l, m in np.argwhere(A & A[k, :, None] & A[:, i]).tolist():
                if A[j, k] and A[k, l] and A[l, m] and A[m, i]:
                    A[rng.choice(((j, k), (k, l), (l, m), (m, i)))] = 0
    A[i, j] = 1


def _choices(A, q):
    paths = _paths(A, q)
    weak = np.argwhere((paths.T == 1) & (A + A.T == 0)).tolist()
    flips = np.argwhere((paths.T == 0) & (A.T == 1)).tolist()
    return weak, flips


def _mutate(A, q, rng, choices):
    a = A.copy()
    for step in range(rng.choice((1, 1, 1, 1, 1, 1, 1, 1, 2, 3))):
        # Prefer a gap with one blocking path or an arc with no alternate
        # short path. Every missing ordered edge retains positive probability.
        u = rng.random()
        weak, flips = choices
        if step == 0 and u < 0.58 and weak:
            i, j = rng.choice(weak)
        elif step == 0 and u < 0.78 and flips:
            i, j = rng.choice(flips)
        else:
            i, j = rng.sample(range(len(a)), 2)
            if a[i, j]:
                i, j = j, i
        _force(a, q, i, j, rng)
    if rng.random() < 0.13:
        a = a.T.copy()
    return _saturate(a, q, rng)


# Saturated circulants chosen by screening small step sets containing one.
# Only the seed is cyclic. A mutation can force any missing ordered arc.
_STEPS = {
    3: {11: (1,2,4), 12: (1,3,7), 14: (1,2,3,5), 15: (1,2,4,8),
        16: (1,3,5,9), 17: (1,2,7,11), 18: (1,2,3,5,7), 19: (1,2,4,5,8),
        20: (1,2,3,5,11), 21: (1,2,9,13,15), 22: (1,2,13,16,17),
        23: (1,2,7,13,17,18), 24: (1,4,5,11,17,21), 25: (1,2,6,9,11,20),
        26: (1,2,7,9,11,21), 27: (1,2,4,7,11,17), 28: (1,2,9,11,12,20,23)},
    4: {17: (1,2,6), 18: (1,3,10), 19: (1,3,7), 23: (1,3,4,7), 25: (1,3,5,9),
        26: (1,3,14,18), 27: (1,3,7,11), 29: (1,2,3,5,15), 30: (1,2,3,5,16),
        31: (1,2,3,8,16), 33: (1,2,6,8,14), 34: (1,2,19,20,25),
        35: (1,3,14,22,27), 36: (1,4,10,19,20), 37: (1,2,9,23,29)},
    5: {23: (1,2,6), 24: (1,3,13), 26: (1,3,7), 27: (1,4,10), 28: (1,3,10),
        29: (1,2,3,4,6), 30: (1,5,17), 31: (1,2,4,8), 32: (1,2,3,5,7),
        33: (1,4,7,10), 34: (1,3,5,9), 35: (1,2,3,4,18), 36: (1,4,7,19),
        37: (1,2,6,20)},
}


def _start(n, q, rng):
    names = {(3, 10): "Mirror10", (3, 31): "Z31edit", (4, 63): "Z63extra"}
    if n in _STEPS[q]:
        A = circulant(n, _STEPS[q][n])
    elif (q, n) in names:
        A = next(A for name, _, A in controls() if name == names[q, n])
    else:
        d = (n - 1) // q
        steps = list(range(1, d + 1))
        if n == 2 ** (q + 1) - 1:
            steps = [1 << k for k in range(q + 1)]
        elif q == 3 and n == q * d + 2 and d >= 2:
            steps[-1] = d + 1
        A = circulant(n, steps)
    return _saturate(A.astype(np.int32), q, rng)


def _solve(A, q, stats):
    n = len(A)
    B = np.eye(n) + q * A
    e = np.ones(n)
    p, r = np.linalg.solve(B, e), np.linalg.solve(B.T, e)
    m = float(min(p.min(), r.min()))
    if abs(m) < 1e-10 or (m > 0 and np.max(abs(p - r)) < 1e-10):
        if np.ptp(A.sum(0)) == np.ptp(A.sum(1)) == 0:
            return None, -0.005
        from sympy import Matrix, ones
        stats["exact_fallback"] += 1
        inv = Matrix(B.astype(int)).inv(method="DM")
        pp, rr = inv * ones(n, 1), inv.T * ones(n, 1)
        if min(min(pp), min(rr)) <= 0:
            return None, -0.02
        if pp == rr:
            return None, -0.005
        p, r = np.array(pp, float).ravel(), np.array(rr, float).ravel()
    elif m <= 0:
        return None, -0.02 - 0.05 * log1p(-n * m)
    if not prime(A):
        return None, -0.01
    return (p, r), 0.0


def search(q, n, seed, steps, score, visit, *, initial=None):
    """Maximize score(A,p,r). Visit each distinct eligible labelled input once.

    The initial graph counts as one proposal in addition to 'steps' mutations.
    Before a feasible hit, anneal a penalty for infeasibility. After the first
    hit, the chain stays in the feasible set, restarting from visited graphs.
    """
    if q not in (3, 4, 5) or not q < n <= 127 or steps < 0:
        raise ValueError("require q in {3,4,5}, q < n <= 127, steps >= 0")
    rng = Random(seed)
    stats = dict(q=q, n=n, seed=seed, steps=steps, eligible=0, distinct=0,
                 accepted=0, uphill=0, downhill=0, exact_fallback=0,
                 distinct_degree_lists=0, distinct_weight_lists=0)
    cache = {}
    pool = []
    best = None

    def evaluate(A):
        nonlocal best
        tag = np.packbits(A).tobytes()
        if tag in cache:
            return cache[tag]
        stats["distinct"] += 1
        equalizers, penalty = _solve(A, q, stats)
        if equalizers is None:
            result = (False, penalty)
        else:
            assert saturated(A, q)
            p, r = equalizers
            stats["eligible"] += 1
            stats["distinct_degree_lists"] += int(
                not np.array_equal(np.sort(A.sum(0)), np.sort(A.sum(1)))
            )
            stats["distinct_weight_lists"] += int(np.max(abs(np.sort(p) - np.sort(r))) > 1e-9)
            visit(A, p, r)
            s = float(score(A, p, r))
            if not isfinite(s):
                raise ValueError("score must be finite")
            result = (True, s)
            pool.append((A, result))
            if best is None or s > best[1][1]:
                best = pool[-1]
        cache[tag] = result
        return result

    A = _start(n, q, rng) if initial is None else initial.astype(np.int32).copy()
    assert A.shape == (n, n)
    assert saturated(A, q)
    anchor = A
    current = evaluate(A)
    anchor_choices = _choices(anchor, q)
    choices = anchor_choices
    period = max(250, min(2000, (steps + 3) // 4))
    for k in range(steps):
        if k and k % period == 0 and pool:
            A, current = best if rng.random() < 0.4 else rng.choice(pool)
            choices = _choices(A, q)
        if not pool and rng.random() < 0.8:
            candidate = _mutate(anchor, q, rng, anchor_choices)
        else:
            candidate = _mutate(A, q, rng, choices)
        state = evaluate(candidate)
        if current[0] and not state[0]:
            continue
        T = 0.12 * (0.001 ** ((k % period) / period))
        delta = state[1] - current[1]
        if state[0] != current[0] or delta >= 0 or rng.random() < exp(delta / T):
            stats["accepted"] += 1
            stats["uphill"] += int(state[0] and current[0] and delta > 1e-12)
            stats["downhill"] += int(state[0] and current[0] and delta < -1e-12)
            A, current = candidate, state
            choices = _choices(A, q)
    return stats
