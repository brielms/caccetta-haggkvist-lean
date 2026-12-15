"""Exact tests of the free and normalized head prices. Run on Colab without -O."""
import argparse
from collections import Counter
from fractions import Fraction as F

import numpy as np

from check_graph_discounts import data, levels
from check_neighborhood_weights import circulant, matrix, substitute
from check_pivot_routing import flat_weights, square_candidates


NEAR = [126, 228, 232, 496, 482, 960, 1920, 3840, 7680, 15360, 30720,
        28673, 24583, 16415, 63]
SEEDS = [836, 21801, 804133, 541, 48946, 7694, 7299, 15713, 796423, 1782]


def compare_prices(a, w, c):
    """Test the homogeneous sufficient criterion, dropping both positive margins.

    These are controls with c <= W. On a shifted failure c = W+1 the Lean
    test keeps both margins, so a nonpositive score here would suffice.
    """
    n, W = len(w), sum(w)
    gaps, both = data(a)
    assert (gaps == both).all() and not ((a @ a) * a.T).any()
    assert min(w) > 0 and all(w[i]+3*sum(w[int(k)] for k in np.flatnonzero(a[i])) == c
                              for i in range(n))
    h, spare = levels(a, w, w)
    if min(h.values()) <= F(2,3):
        return None
    incoming = [[int(i) for i in np.flatnonzero(a[:,j])] for j in range(n)]
    N, U = {}, {}
    for i,j in h:
        values = [F(0)] + [spare[k,i] for k in np.flatnonzero(a[j]) if (k,i) in spare]
        N[i,j], U[i,j] = -min(values), max(values)
    scores = Counter()
    segments = []
    for j, parents in enumerate(incoming):
        diff = sum(w[i] for i in parents) - (c-w[j])//3
        initial = sum(w[i]*h[i,j]*N[i,j] for i in parents)
        slope = -2*diff - sum(w[i]*N[i,j] for i in parents)
        first = min((h[i,j] for i in parents), default=F(0))

        def cost(t):
            return sum(w[i]*max((t-h[i,j])*U[i,j], (h[i,j]-t)*N[i,j])
                       for i in parents) - 2*t*diff

        assert cost(0) == initial and cost(first) == initial + first*slope
        scores['zero'] += w[j]*initial
        scores['two'] += w[j]*(initial + first*min(0, slope))
        scores['fixed'] += w[j]*cost(F(2,3) if diff >= 0 else F(0))
        knots = {h[i,j] for i in parents} | {F(0)}
        scores['best'] += w[j]*min(map(cost, knots))
        # The normalized LP allocates W units of weighted mass. Every head
        # has nondecreasing marginal cost per unit of this mass.
        end, old = F(W,w[j]), F(0)
        piece = initial
        for t in sorted({x for x in knots if 0 < x < end} | {end}):
            segments.append((slope, w[j]*(t-old)))
            piece += slope*(t-old)
            assert piece == cost(t)
            slope += sum(w[i]*(N[i,j]+U[i,j]) for i in parents if h[i,j] == t)
            old = t
    remaining = W
    scores['normalized'] = scores['zero']
    for rate, length in sorted(segments):
        used = min(remaining, length)
        scores['normalized'] += rate*used
        remaining -= used
    assert remaining == 0 and scores['best'] <= scores['two'] <= scores['zero']
    return scores


def controls():
    a = matrix(NEAR)
    for i in range(3):
        w, c = flat_weights(a, 3)
        scores = compare_prices(a, w, c)
        unit = sum(w)*(sum(w)-c)
        assert unit > 0
        if i == 0:
            assert scores['best'] < scores['two'] < scores['normalized'] < 0
        if i > 0:
            assert scores['fixed'] > 0 and scores['two'] < 0
            assert scores['normalized'] < scores['best']
        print(len(a), {k: round(float(v/unit),6) for k,v in scores.items()})
        a = substitute(circulant(4,1), [a] + [np.zeros((1,1), dtype=int)]*3)


def sample(attempts):
    counts, failures = Counter(), Counter()
    for seed in SEEDS:
        for a,w,c in square_candidates(attempts, counts, 3, seed):
            if c == sum(w):
                continue
            try:
                scores = compare_prices(a, w, c)
            except ValueError as exc:
                if str(exc) != 'A first arc has no continuation to a gap':
                    raise
                continue
            if scores is None:
                continue
            counts['eligible'] += 1
            if min(flat_weights(a.T,3)[0]) > 0:
                counts['positive_reverse'] += 1
            for k in ('best', 'two', 'normalized', 'fixed'):
                if scores[k] > 0:
                    failures[k] += 1
                    if failures[k] == 1:
                        print('first positive', k, [sum(1 << int(j) for j in np.flatnonzero(row))
                                                    for row in a])
    print('sample visits', counts, 'positive scores', failures)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--attempts', type=int, default=0, help='proposals per seed')
    args = parser.parse_args()
    controls()
    if args.attempts:
        sample(args.attempts)
