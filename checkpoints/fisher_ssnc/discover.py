"""Exact primal/dual certificates for Fisher and weighted Sullivan experiments.

Run with Python, NumPy, SciPy and SymPy. A[i,j] is the arc i -> j.
Every saved margin has an integer row strategy and column strategy certifying it.
"""
import gzip
import itertools
import json
import math
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SEED = 19961203
rng = random.Random(SEED)


def cycle(n, step=1):
    a = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(1, step + 1):
            a[i, (i + j) % n] = 1
    return a


def empty(n):
    return np.zeros((n, n), dtype=int)


def substitute(a, blocks):
    indices = np.repeat(np.arange(len(a)), [len(b) for b in blocks])
    result = a[np.ix_(indices, indices)].copy()
    start = 0
    for b in blocks:
        end = start + len(b)
        result[start:end, start:end] = b
        start = end
    return result


def matrices(a):
    n = len(a)
    paths = a @ a
    missing = 1 - a - a.T - np.eye(n, dtype=int)
    assert np.all(missing >= 0) and not np.any(a.diagonal())
    second = ((paths > 0) & (a == 0)).astype(int)
    np.fill_diagonal(second, 0)
    seymour = second - a
    return seymour, seymour + a.T - a, second, missing, paths


def vector(values):
    fractions = [Fraction(float(x)).limit_denominator(1000000) for x in values]
    d = math.lcm(*(f.denominator for f in fractions))
    return np.array([int(f * d) for f in fractions], dtype=object)


def score(p, matrix):
    return Fraction(int(min(p @ matrix)), int(sum(p)))


def basis_vector(matrix, approximate, value):
    """Recover a basic strategy and its value from active integer equations."""
    import sympy as sp
    support = np.flatnonzero(approximate > 1e-9)
    tight = np.flatnonzero(np.abs(approximate @ matrix - value) < 1e-7)
    equations = [[1]*len(support)+[0]]
    equations.extend([[int(matrix[i,j]) for i in support]+[-1] for j in tight])
    system = sp.Matrix(equations)
    independent = list(system.T.rref()[1])
    assert len(independent) == len(support)+1 and independent[0] == 0
    square = system[independent,:]
    solution = square.inv()[:,0]
    den = math.lcm(*(int(x.q) for x in solution[:-1]))
    p = np.zeros(len(approximate), dtype=object)
    for i, x in zip(support, solution[:-1]):
        p[i] = int(den*x)
    return p


def game(matrix):
    m, n = matrix.shape
    result = linprog([0] * m + [-1],
                     A_ub=np.column_stack((-matrix.T, np.ones(n))), b_ub=np.zeros(n),
                     A_eq=[[1] * m + [0]], b_eq=[1],
                     bounds=[(0, None)] * m + [(None, None)], method="highs-ds")
    if not result.success:
        raise ArithmeticError(result.message)
    p = vector(result.x[:-1])
    w = vector(-result.ineqlin.marginals)
    assert min(p) >= 0 and sum(p) > 0 and min(w) >= 0 and sum(w) > 0
    t = score(p, matrix)
    if Fraction(int(max(matrix @ w)), int(sum(w))) != t:
        p = basis_vector(matrix, result.x[:-1], result.x[-1])
        w = basis_vector(-matrix.T, -result.ineqlin.marginals, -result.x[-1])
        assert min(p) >= 0 and sum(p) > 0 and min(w) >= 0 and sum(w) > 0
        t = score(p, matrix)
        assert Fraction(int(max(matrix @ w)), int(sum(w))) == t
    return p, w, t


def record(solution):
    p, w, t = solution
    return dict(p=p.tolist(), w=w.tolist(), t=str(t))


def packed(a):
    return [sum(int(v) << j for j, v in enumerate(row)) for row in a]


def random_graph(n, density):
    a = empty(n)
    for x, y in itertools.combinations(range(n), 2):
        if rng.random() < density:
            if rng.randrange(2):
                x, y = y, x
            a[x, y] = 1
    return a


def maximal(n, initial=None):
    a = empty(n) if initial is None else initial.copy()
    pairs = list(itertools.combinations(range(n), 2))
    rng.shuffle(pairs)
    for x, y in pairs:
        if a[x,y] or a[y,x]:
            continue
        if rng.randrange(2):
            x, y = y, x
        if not (a[y] @ a[:,x]):
            a[x,y] = 1
        elif not (a[x] @ a[:,y]):
            a[y,x] = 1
    return a


def edit(a, triangle_free):
    n = len(a)
    pairs = list(itertools.combinations(range(n), 2))
    rng.shuffle(pairs)
    for x, y in pairs:
        b = a.copy()
        old = a[x,y] - a[y,x]
        direction = rng.choice([d for d in (-1, 0, 1) if d != old])
        b[x,y], b[y,x] = int(direction == 1), int(direction == -1)
        if not triangle_free or not np.trace((b @ b) @ b):
            return b
    raise AssertionError("no legal edit")


def families():
    for size, step in [(4,1), (7,2), (10,3), (13,4), (16,5)]:
        yield "extremal", f"C{size}(1..{step})", cycle(size, step)
    blocks = [[empty(k) for k in (1,1,2,3)],
              [empty(1), empty(1), empty(1), cycle(7,2)], [cycle(4)] * 4]
    for name, b in zip(["C4[1,1,2,3]", "C4[1,1,1,C7(1,2)]", "C4[C4,C4,C4,C4]"], blocks):
        yield "extremal", name, substitute(cycle(4), b)
    fixture = [[1,7,14,15],[3,6,11,12],[0,7,10,14],[2,4,9,10],[0,9,10,14],
               [1,3,6,11],[2,3,4,9],[5,12,13,15],[7,13,14,15],[0,8,10,14],
               [0,7,8,14],[3,4,6,9],[3,6,11,15],[1,5,6,15],[1,5,12,15],[3,5,6,11]]
    a = empty(16)
    for i, row in enumerate(fixture):
        a[i,row] = 1
    yield "corpus", "FisherLosingDensityControl", a
    for n in range(5,17):
        for j in range(8):
            yield "oriented", f"{n}.{j}", random_graph(n, (j+2)/11)
            # Keeping the directed Hamilton cycle guarantees strong connectivity.
            yield "maximal-C3-free", f"{n}.{j}", maximal(n, cycle(n))
            yield "perturbed", f"{n}.{j}", edit(cycle(n, max(1, (n-1)//3)), True)
        for j in range(3):
            a = random_graph(n, 1)
            edges = list(zip(*np.where(a)))
            rng.shuffle(edges)
            for k in range(0, min(8, len(edges))+1):
                yield "nested", f"{n}.{j}.{k}", a.copy()
                if k < min(8, len(edges)):
                    a[edges[k]] = 0
    # Score-guided one-edge walks. Score every distinct proposal, including rejected edits.
    visited = set()
    for chain in itertools.count():
        n = 5 + chain % 12
        triangle_free = (chain // 12) % 2 == 0
        a = maximal(n, cycle(n)) if triangle_free else random_graph(n, rng.uniform(.6,1))
        current = fisher_score(a)
        for k in range(14):
            b = edit(a, triangle_free)
            key = tuple(packed(b))
            if key in visited:
                continue
            visited.add(key)
            yield "hill-C3-free" if triangle_free else "hill-oriented", f"{chain}.{k}", b
            proposal = fisher_score(b)
            if proposal <= current or rng.random() < .12:
                a, current = b, proposal
            if len(visited) == 2200:
                return


def fisher_score(a):
    m, _, _, _, _ = matrices(a)
    p = game(a.T-a)[0]
    return score(p, m)


def exact_defect(a, m, second, missing, p):
    # R contains z and all vertices with neither a first nor an exact second arc into z.
    for z in range(len(a)):
        s = a[:,z]
        r = 1-s-second[:,z]
        loss = int(p @ s) - int(p @ second[:,z])
        cross = int((p*r) @ missing @ (p*s))
        assert int(p @ r)*loss <= cross
        if p @ r == 0 or cross == 0:
            assert loss <= 0


def dominating(a, p):
    support = p > 0
    return bool(np.all(support | ((support.astype(int) @ a) > 0)))


def cyclic_support(a, p):
    idx = np.flatnonzero(p)
    b = a[np.ix_(idx,idx)].astype(bool)
    reach = b.copy()
    for k in range(len(b)):
        reach |= reach[:,k,None] & reach[k,None,:]
    return bool(np.all(np.diag(reach)))


def deletion(a, z, mats, failures, tag):
    indices = np.delete(np.arange(len(a)), z)
    smaller = matrices(a[np.ix_(indices,indices)])
    for k, label in enumerate(("S", "L")):
        child = game(smaller[k])[0]
        p = np.insert(child, z, 0)
        values = p @ mats[k]
        assert min(values[indices]) >= min(child @ smaller[k])
        valid = min(values) >= 0
        if min(child @ smaller[k]) >= 0:
            assert valid == (values[z] >= 0)
        failures[f"{tag}-{label}"] += int(not valid)


def twin_test(a, m, l, solutions, vertex):
    # Replace a vertex by two independent twins, placing 1/3 and 2/3 of its mass.
    idx = np.r_[np.arange(len(a)), vertex]
    b = a[np.ix_(idx,idx)]
    for target, base, (p, _, _) in zip(matrices(b)[:2], (m,l), solutions):
        lift = np.append(3*p, 2*p[vertex])
        lift[vertex] = p[vertex]
        assert (lift @ target == (3*(p @ base))[idx]).all()


def distance_to_face(matrix, reference, t):
    # Exact rational L1 distance from a specified distribution to the optimal face.
    n = len(reference)
    scale = int(sum(reference))
    r = np.array(reference, dtype=float)/scale
    eye = np.eye(n)
    constraints = np.vstack((np.column_stack((-matrix.T, 0*eye)),
                             np.column_stack((eye, -eye)), np.column_stack((-eye, -eye))))
    rhs = np.r_[np.full(n, -float(t)), r, -r]
    objective = [0]*n + [1]*n
    res = linprog(objective, A_ub=constraints, b_ub=rhs, A_eq=[[1]*n+[0]*n],
                  b_eq=[1], bounds=(0,None), method="highs-ds")
    assert res.success
    rational = lambda x: Fraction(float(x)).limit_denominator(1000000)
    x = list(map(rational, res.x))
    u = list(map(rational, res.ineqlin.marginals))
    v = rational(res.eqlin.marginals[0])
    rhs_exact = [-t]*n + [Fraction(a,scale) for a in reference] + [Fraction(-a,scale) for a in reference]
    coeff = constraints.astype(int)
    def certified():
        return (min(x) >= 0 and max(u) <= 0 and sum(x[:n]) == 1
                and all(sum(c*int(a) for c,a in zip(x,row)) <= limit for row,limit in zip(coeff,rhs_exact))
                and all(sum(h*int(c) for h,c in zip(u,coeff[:,j])) + (v if j<n else 0) <= cost
                        for j,cost in enumerate(objective))
                and sum(x[n:]) == sum(h*c for h,c in zip(u,rhs_exact)) + v)
    if not certified():
        import sympy as sp
        def solve_active(eqs, rhs):
            mat = sp.Matrix(eqs)
            basis = list(mat.T.rref()[1])
            assert len(basis) == mat.cols
            result = mat[basis,:].inv()*sp.Matrix([rhs[i] for i in basis])
            return [Fraction(int(f.p),int(f.q)) for f in result]
        pos = np.flatnonzero(res.x>1e-9)
        tight = np.flatnonzero(res.ineqlin.residual<1e-7)
        eqs = [[int(j<n) for j in pos]] + [coeff[i,pos].tolist() for i in tight]
        primal = solve_active(eqs,[1]+[rhs_exact[i] for i in tight])
        x = [Fraction(0)]*(2*n)
        for j,val in zip(pos,primal):
            x[j] = val
        support = np.flatnonzero(res.ineqlin.marginals < -1e-9)
        dual_tight = np.flatnonzero(np.abs(res.lower.marginals)<1e-7)
        free = abs(res.eqlin.marginals[0])>1e-9
        eqs = [coeff[support,j].tolist()+([int(j<n)] if free else []) for j in dual_tight]
        u = [Fraction(0)]*(3*n)
        v = Fraction(0)
        if len(support) or free:
            dual = solve_active(eqs,[objective[j] for j in dual_tight])
            for i,val in zip(support,dual):
                u[i] = val
            if free:
                v = dual[-1]
        assert certified()
    return str(sum(x[n:]))


def entropy_faces(m, t):
    # Enumerate optimal-face vertices for the small named examples.
    n = len(m)
    constraints = np.vstack((np.eye(n, dtype=int), m.T))
    rhs = [Fraction(0)]*n + [t]*n
    vertices = set()
    for active in itertools.combinations(range(2*n), n-1):
        mat = np.vstack((np.ones(n),constraints[list(active)]))
        try:
            values = np.linalg.solve(mat,[1]+[float(rhs[i]) for i in active])
        except np.linalg.LinAlgError:
            continue
        if min(values) < -1e-8 or abs(sum(values)-1)>1e-7:
            continue
        p = vector(values)
        if min(p)<0 or sum(p)<=0 or score(p,m)!=t:
            continue
        d = int(sum(p))
        if all(sum(int(a)*b for a,b in zip(constraints[i],p))==rhs[i]*d for i in active):
            vertices.add(tuple(Fraction(x,d) for x in p))
    entropy = lambda p: -sum(float(x)*math.log2(float(x)) for x in p if x)
    return dict(vertices=len(vertices), min_bits=min(map(entropy,vertices)),
                minimizer=list(map(str,min(vertices,key=lambda p:(entropy(p),p)))))


def run():
    groups = {}
    results = []
    examples = {}
    for kind, name, a in families():
        m, l, second, missing, paths = matrices(a)
        s, sl = game(m), game(l)
        p = game(a.T-a)[0]
        joint = game(np.column_stack((a.T-a,m)))
        assert score(p, a.T-a) == 0
        exact_defect(a,m,second,missing,p)
        n = len(a)
        item = dict(kind=kind, name=name, rows=packed(a), S=record(s), L=record(sl),
                    fisher=p.tolist(), fisher_S=str(score(p,m)), fisher_L=str(score(p,l)),
                    common=record(joint), missing=int(missing.sum()//2),
                    fisher_missing=str(Fraction(int(p@missing@p), int(sum(p))**2)))
        count = groups.setdefault(kind, Counter())
        count["graphs"] += 1
        count["triangles"] += int(bool(np.trace(paths@a)))
        for label, matrix, sol in [("S",m,s),("L",l,sl)]:
            count[label+"-negative"] += int(sol[2]<0)
            count[label+"-positive"] += int(sol[2]>0)
            count[label+"-Fisher-fail"] += int(score(p,matrix)<0)
            count[label+"-Fisher-suboptimal"] += int(score(p,matrix)<sol[2])
            count[label+"-support-not-out-dominating"] += int(not dominating(a,sol[0]))
            count[label+"-support-not-cyclic"] += int(not cyclic_support(a,sol[0]))
            tight = np.array([Fraction(v, int(sum(sol[0])))==sol[2] for v in sol[0]@matrix])
            assert all(tight[i] for i in np.flatnonzero(sol[1]))
            count[label+"-row-support-not-tight"] += int(not np.all(tight[np.flatnonzero(sol[0])]))
        count["no-common-Fisher-S"] += int(joint[2]<0)
        if joint[2]<0 and ("no-common" not in examples or n<len(examples["no-common"]["rows"])):
            examples["no-common"] = item
        candidates = {"winning":game(a-a.T)[0], "uniform":np.ones(n,dtype=object)}
        for label, extra in [("exact",second), ("paths",paths)]:
            for alpha in (1,2):
                skew = a-a.T + alpha * missing*(extra-extra.T)
                candidates[f"{label}-{alpha}"] = game(-skew)[0]
        pi, w, _ = game(np.eye(n,dtype=int)+3*a.T)
        candidates.update(CH_pi=pi, CH_w=w)
        for label, mu in candidates.items():
            count[label+"-S-fail"] += int(score(mu,m)<0)
            count[label+"-L-fail"] += int(score(mu,l)<0)
        z = int(np.argmin(a.sum(axis=1)))
        deletion(a,z,(m,l),count,"minOut")
        nbrs = np.flatnonzero(a[np.argmax(a.sum(axis=1))])
        sinks = [v for v in nbrs if not np.any(a[v,nbrs])]
        if sinks:
            count["out-sink-eligible"] += 1
            deletion(a,sinks[0],(m,l),count,"outSink")
        twin_test(a,m,l,(s,sl),int(np.argmax(s[0])))
        if kind=="nested":
            item["distance_F_to_S"] = distance_to_face(m,p,s[2])
            item["distance_F_to_L"] = distance_to_face(l,p,sl[2])
        if kind=="extremal" and n<=7:
            item["S_entropy"] = entropy_faces(m,s[2])
            item["L_entropy"] = entropy_faces(l,sl[2])
        results.append(item)
        if len(results)%200==0:
            print(len(results),kind,name,flush=True)
    with open("duals.jsonl.gz","wb") as target:
        with gzip.GzipFile(filename="",fileobj=target,mode="wb",mtime=0) as out:
            for item in results:
                out.write((json.dumps(item,separators=(",",":"))+"\n").encode())
    summary = dict(seed=SEED, groups=groups, examples=examples,
                   named=[v for v in results if v["kind"] in ("extremal","corpus")])
    Path("summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("completed",len(results),flush=True)


if __name__ == "__main__":
    run()
