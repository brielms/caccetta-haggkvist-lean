"""Independent integer replay of class certificates and aggregate checks of exact searches."""
import gzip
import itertools
import json
from collections import Counter
from pathlib import Path


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def masks(rows):
    n = len(rows)
    full = (1 << n) - 1
    incoming = [sum(1 << i for i, r in enumerate(rows) if r >> j & 1) for j in range(n)]
    assert all(not ((rows[i] | incoming[i]) >> n or rows[i] & ((1 << i) | incoming[i]))
               for i in range(n))
    missing = [full ^ (rows[i] | incoming[i] | (1 << i)) for i in range(n)]
    second = []
    for i, out in enumerate(rows):
        reachable = 0
        for j in indices(out):
            reachable |= rows[j]
        second.append(reachable & ~(out | (1 << i)))
    return incoming, missing, second


def replay_census(family):
    stats = Counter()
    with gzip.open(f"{family}_census.jsonl.gz", "rt") as stream:
        for rows, witnesses in map(json.loads, stream):
            n = len(rows)
            incoming, missing, second = masks(rows)
            if family == "fork":
                assert all(not (rows[u] & missing[x]) for u in range(n) for x in indices(rows[u]))
            else:
                assert sum(s.bit_count() for s in missing) == 2
            for c, field in enumerate(("S", "L")):
                p = witnesses[field]
                assert len(p) == n and all(type(x) is int and x >= 0 for x in p) and sum(p) > 0
                balance = [0] * n
                for i, mass in enumerate(p):
                    for j in indices(second[i]):
                        balance[j] += mass
                    for j in indices(incoming[i]):
                        balance[j] += c * mass
                    for j in indices(rows[i]):
                        balance[j] -= (1 + c) * mass
                assert min(balance) >= 0
            stats[n] += 1
    recorded = json.loads(Path(f"{family}_census.json").read_text())
    assert dict(stats) == {int(n): s["graphs"] for n, s in recorded.items()}
    return stats


def replay_nash():
    groups = Counter()
    seen = set()
    alpha_two = 0
    with gzip.open("nash_pivot_cases.jsonl.gz", "rt") as stream:
        for r in map(json.loads, stream):
            rows, q = r["rows"], r["q"]
            key = (tuple(rows), q)
            assert key not in seen
            seen.add(key)
            _, missing, second = masks(rows)
            if "literal_no_directed_four_cycle" in r["groups"]:
                assert len(rows) == 3 and all(u.bit_count() == 1 for u in rows)
                assert all(a["equalizer"] == a["max"] == a["min"] == "sat" for a in r["results"].values())
            else:
                assert all(a["equalizer"] == "unsat" for a in r["results"].values())
                for i in range(len(rows)):
                    frontier = 1 << i
                    for _ in range(q):
                        reached = 0
                        for j in indices(frontier):
                            reached |= rows[j]
                        assert not (reached >> i & 1)
                        frontier = reached
                if "saturated_q3" in r["groups"]:
                    assert missing == second
                    alpha_two += not any(missing[u] & missing[v] for u in range(len(rows))
                                         for v in indices(missing[u]))
                if "nonsaturated_q3" in r["groups"]:
                    assert missing != second
            groups.update(r["groups"])
    return dict(groups=groups, saturated_alpha_at_most_two=alpha_two)


if __name__ == "__main__":
    report = {k: replay_census(k) for k in ("fork", "hole")}
    report["nash"] = replay_nash()
    Path("pivot_replay.json").write_text(json.dumps(report, indent=2) + "\n")
    print(report)
