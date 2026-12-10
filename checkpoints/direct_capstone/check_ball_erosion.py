"""Compare all forward deletion cuts with closed reverse cuts using integer masks."""

from check_ball_blowup_envelope import ball_relation
from check_completed_pivots import PRIME, SEVEN, check_support
from check_cyclic_overlap import members
from check_cyclic_pivots import bit_rows, prime_by_distinguishers
from check_neighborhood_weights import circulant, matrix, substitute
from check_separator_transport import NINE


FRAGMENT_NINE = [6, 68, 72, 400, 35, 199, 392, 257, 17]


def all_images(rows):
    images = [0] * (1 << len(rows))
    for s in range(1, len(images)):
        first = s & -s
        images[s] = rows[first.bit_length()-1] | images[s ^ first]
    return images


def check_case(rows, q):
    n = len(rows)
    full = (1 << n)-1
    rows = [int(row) for row in rows]
    reverse = [sum(1 << j for j in range(n) if rows[j] >> i & 1) for i in range(n)]
    assert all(reverse) and all(rows)
    forward = all_images(rows)
    backward = all_images(reverse)
    ball = all_images(ball_relation(rows, q-1))
    full_balls = ball_relation(rows, q)
    rev_balls = ball_relation(reverse, n-1)
    assert all(not (full_balls[i] >> i & 1) for i in range(n))
    assert all((rev_balls[i] | (1 << i)) == full for i in range(n))
    completed = all(ball[1 << i] == (full ^ (reverse[i] | (1 << i))) for i in range(n))
    r = min(row.bit_count() for row in rows)
    eta = n-q*r

    best_forward = -q*n
    for s in range(1, full):
        x = forward[s]
        reached = ball[x] & ~x
        if completed:
            parents = sum(1 << i for i, row in enumerate(rows) if not (x & ~row))
            weak_parents = sum(1 << i for i, row in enumerate(rows) if not (x & ~(row | (1 << i))))
            assert ball[x] == (full ^ weak_parents) and reached == (full ^ (x | parents))
            assert (weak_parents & ~parents).bit_count() <= 1
        e = (x & ~s).bit_count()
        score = reached.bit_count()-(q-1)*e
        assert score <= eta-1
        inside = s & x
        if inside:
            equality = reached == (full ^ x) and inside.bit_count() == q*(r-e)+1
            if equality:
                assert min((rows[i] & inside).bit_count() for i in members(inside)) == r-e
        else:
            equality = s.bit_count() == 1 and e == r and full_balls[s.bit_length()-1] == (full ^ s)
        assert (score == eta-1) == equality
        if x == full:
            assert score < 0
            continue
        w = full ^ x
        assert w == full ^ forward[full ^ backward[w]]
        best_forward = max(best_forward, score)

    def erode(w):
        return w & ~forward[full ^ w]

    best_reverse = -q*n
    rooted = [n]*n
    minimum = n
    minimizers = []
    for w in range(1, full):
        image = backward[w]
        if image == full:
            continue
        boundary = image & ~w
        k = boundary.bit_count()
        if k < minimum:
            minimum = k
            minimizers = []
        if k == minimum:
            minimizers.append(w)
        for v in members(w & ~image):
            rooted[v] = min(rooted[v], k)
        if k < r:
            j = full ^ (w | boundary)
            assert j and not (forward[j] & w)
            assert j.bit_count() >= q*(r-k)+1
            assert w.bit_count() <= (q-1)*k+eta-1
        s = full ^ image
        if full ^ forward[s] != w:
            continue
        interior = w
        for _ in range(q-1):
            interior = erode(interior)
        assert w ^ interior == ball[forward[s]] & w
        score = w.bit_count()-interior.bit_count()-(q-1)*k
        best_reverse = max(best_reverse, score)
        assert score == (ball[forward[s]] & ~forward[s]).bit_count()-(q-1)*(forward[s] & ~s).bit_count()
    assert best_forward == best_reverse
    for v in range(n):
        assert n >= 1+rows[v].bit_count()+reverse[v].bit_count()+(q-2)*rooted[v]
        w = full ^ rows[v]
        for _ in range(q-1):
            new = erode(w)
            assert new >> v & 1 and (w ^ new).bit_count() >= minimum
            w = new
        assert n >= 1+rows[v].bit_count()+(q-1)*minimum
    for w in minimizers:
        if w.bit_count() < (q-1)*minimum or forward[full ^ backward[w]] != (full ^ w):
            continue
        interior = w
        for _ in range(q-1):
            interior = erode(interior)
        assert (w ^ interior).bit_count() >= (q-1)*minimum

    if rows == FRAGMENT_NINE:
        a = matrix(rows)
        check_support(a, q, prime=False)
        assert prime_by_distinguishers(a)
        assert minimum == 1 and minimizers == [32] and erode(32) == 0
        assert backward[102] & ~102 == 17 and erode(102) == 64 and erode(64) == 0
        assert (full ^ backward[102]) == sum(1 << i for i in (3, 6, 7, 8))
    return minimum, max(w.bit_count() for w in minimizers), best_reverse


def main():
    c4 = circulant(4, 1)
    cases = [
        ("C4", bit_rows(c4), 3), ("C7(1,2)", bit_rows(circulant(7, 2)), 3),
        ("C10(1,2,3)", bit_rows(circulant(10, 3)), 3),
        ("C4[C4]", bit_rows(substitute(c4, [c4]*4)), 3),
        ("SEVEN", SEVEN, 3), ("NINE", NINE, 3), ("PRIME11", PRIME, 3),
        ("minimum-fragment control", FRAGMENT_NINE, 3),
        ("C9(1,2)", bit_rows(circulant(9, 2)), 4),
        ("C11(1,2)", bit_rows(circulant(11, 2)), 5),
    ]
    for name, rows, q in cases:
        k, size, score = check_case(rows, q)
        print(name, "minimum boundary", k, "largest minimizing side", size, "best score", score)


if __name__ == "__main__":
    main()
