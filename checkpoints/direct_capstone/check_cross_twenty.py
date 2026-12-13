"""Run in Colab. All checks use integers."""
from itertools import combinations

STEPS = (3, 5, 7, 9, 16, 18)
N = 20
SCALE = 40000


def weight(i):
    return (7, 13)[i % 2]


def price(i, step):
    if i % 2 == 0:
        t = -14 if step in (7, 9) else 9
    else:
        t = 14 if step in (3, 5, 7) else -9
    return SCALE + 1 + 20*t


def main():
    V = set(range(N))
    out = [{(i+d) % N for d in STEPS} for i in V]
    inc = [{(i-d) % N for d in STEPS} for i in V]
    def mass(T):
        return sum(weight(i) for i in T)
    # Every pair generates the entire vertex set under outside
    # distinguishers, so no proper nonsingleton module exists.
    for i, j in combinations(V, 2):
        block = {i, j}
        while block != V:
            diff = set().union(*((out[x] ^ out[i]) | (inc[x] ^ inc[i]) for x in block))
            assert diff - block
            block |= diff
    cuts, links, row_slack, gap = [], [], [], []
    for i in V:
        assert i not in out[i] and not out[i] & inc[i]
        two = set().union(*(out[j] for j in out[i]))
        assert not two & inc[i]
        assert {i} | two | out[i] | inc[i] == V
        E = V - {i} - out[i] - inc[i]
        assert E <= two
        for size in range(1, len(out[i])+1):
            for T in combinations(out[i], size):
                R = E.intersection(set().union(*(out[j] for j in T)))
                cuts.append(3*mass(R)-2*mass(T)-weight(i))
        O, I = mass(out[i]), mass(inc[i])
        assert O == I > 0
        gap.append(weight(i)+3*O-mass(V))
        for d in STEPS:
            assert 3*O*price(i,d) > SCALE*(2*O+weight(i))
        for sign in (1, -1):
            cost = sum(weight(i+sign*d)*price(i,d) for d in STEPS)
            row_slack.append(SCALE*(2*O-I)-cost)
        for j in out[i]:
            for k in out[j]:
                for l in out[k] & inc[i]:
                    h, g = price(i,(j-i) % N), price(l,(l-k) % N)
                    assert h+g > 2*SCALE
                    links.append(h*g-SCALE*SCALE)
    assert min(cuts)>0 and min(links)>0 and min(row_slack)>0
    assert set(gap) == {-25, 5}
    # The failure of the full-row cost identity is independent of
    # the bounded price optimization.
    assert mass(V - {1} - out[1] - inc[1]) == 79
    assert mass(out[1]) == mass(inc[1]) == 54
    print("First-band cuts",len(cuts),min(cuts),"links",len(links),min(links),
          "budget slack",min(row_slack),"shifted margins",sorted(set(gap)))


if __name__ == "__main__":
    main()
