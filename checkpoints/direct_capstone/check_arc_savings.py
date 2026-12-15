"""Exact tests of the free and normalized head prices. Run on Colab without -O."""
import argparse
from collections import Counter
from fractions import Fraction as F

import numpy as np

from check_graph_discounts import data, levels
from check_neighborhood_weights import circulant, matrix, substitute
from check_pivot_routing import flat_weights, square_candidates
from check_prime_transfers import is_prime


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
    N, U, reserve = {}, {}, {}
    for i,j in h:
        values = [spare[k,i] for k in np.flatnonzero(a[j]) if (k,i) in spare]
        reserve[i,j] = min(values)
        N[i,j], U[i,j] = -min(F(0), reserve[i,j]), max([F(0)] + values)
    scores = Counter()
    segments = []
    for j, parents in enumerate(incoming):
        diff = sum(w[i] for i in parents) - (c-w[j])//3
        initial = sum(w[i]*h[i,j]*N[i,j] for i in parents)
        slope = -2*diff - sum(w[i]*N[i,j] for i in parents)
        first = min((h[i,j] for i in parents), default=F(0))

        # Signed lower endpoint. The actual shifted budget at this head
        # is 2*diff+c-W, even on controls with c < W.
        signed = -sum(w[i]*h[i,j]*reserve[i,j] for i in parents)
        head = sum(w[i]*reserve[i,j] for i in parents) - 2*diff
        assert head >= c-W
        scores['signed'] += w[j]*signed
        scores['signed_two'] += w[j]*(signed + first*min(0,head))

        def cost(t):
            return sum(w[i]*max((t-h[i,j])*U[i,j], (h[i,j]-t)*N[i,j])
                       for i in parents) - 2*t*diff

        assert cost(0) == initial and cost(first) == initial + first*slope
        scores['zero'] += w[j]*initial
        scores['two'] += w[j]*(initial + first*min(0, slope))
        scores['fixed'] += w[j]*cost(F(2,3) if diff >= 0 else F(0))
        knots = {h[i,j] for i in parents} | {F(0)}
        scores['best'] += w[j]*min(map(cost, knots))
        assert all(signed + (c-W)*t <= cost(t) for t in knots)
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
    assert scores['signed'] >= W*(c-W)
    assert scores['signed_two'] <= scores['two']
    return scores


def mixed_charge(a, u, v):
    """Use endpoints u, heads v. Return the signed sum and its Hall lower bound."""
    h, spare = levels(a,u,v)
    signed = raw = F(0)
    for i,j in h:
        credit = min(spare[k,i] for k in np.flatnonzero(a[j]) if (k,i) in spare)
        signed -= u[i]*v[j]*h[i,j]*credit
        raw += u[i]*v[j]*(1-h[i,j])
    assert raw <= signed
    return signed, raw


def compare_pair(a, w, c, b):
    W = sum(w)
    b = [F(y*W,sum(b)) for y in b]
    allowance = sum((x-y)**2 for x,y in zip(w,b))/3
    x, low = mixed_charge(a,b,w)
    y, rev = mixed_charge(a.T,w,b)
    assert low+rev == 2*W*(c-W) + allowance
    return x+y-allowance


def paired_controls():
    """The two homogeneous global tests fail on different prime graphs."""
    nine = [6,12,24,336,480,67,129,259,33]
    eighteen = [62,124,888,2032,4064,8128,16256,63744,31232,
                31744,63616,126976,253952,245761,229379,196615,131087,31]
    for rows in (nine,eighteen):
        a = matrix(rows)
        assert is_prime(a)
        w,c = flat_weights(a,3)
        b,d = flat_weights(a.T,3)
        assert min(w+b) > 0 and c < sum(w) and d < sum(b)
        fwd = compare_prices(a,w,c)
        rev = compare_prices(a.T,b,d)
        mixed = compare_pair(a,w,c,b)
        assert fwd['signed_two'] < 0 and rev['signed_two'] < 0
        if len(a) == 9:
            assert min(fwd['signed'],rev['signed']) > 0 and mixed < 0
        else:
            assert max(fwd['signed'],rev['signed']) < 0 and mixed > 0
        unit = sum(w)*(sum(w)-c)
        print('paired control',len(a),'global',float(fwd['signed']/unit),
              'paired',float(mixed/unit))


def four_blocks():
    """An exact separation for the homogeneous test in one orientation."""
    def block(n, steps):
        return matrix([sum(1 << ((i+j)%n) for j in steps) for i in range(n)])

    fibers = [block(20,[1,2,3,5,11]), block(22,[1,2,3,5,6,9]),
              block(21,[1,2,5,6,12]), block(1,[])]
    a = substitute(circulant(4,1), fibers)
    assert flat_weights(a,3) == ([1]*63+[22], 82)
    scores = compare_prices(a,[1]*63+[22],82)
    assert scores['two'] == scores['best'] == 2
    assert scores['normalized'] == -128 and scores['signed'] == -255
    w,c = flat_weights(a.T,3)
    assert compare_prices(a.T,w,c)['two'] < 0
    print('four blocks', scores)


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
            b,_ = flat_weights(a.T,3)
            if min(b) > 0:
                counts['positive_reverse'] += 1
                if compare_pair(a,w,c,b) > 0:
                    failures['mixed'] += 1
            for k in ('best', 'two', 'normalized', 'fixed', 'signed', 'signed_two'):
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
    four_blocks()
    paired_controls()
    if args.attempts:
        sample(args.attempts)
