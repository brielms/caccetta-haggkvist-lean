"""Exact finite certificates for astra_sat_report.md, without output files."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "gpu_attack2_sat_rigidity"
LOGS = ROOT / "gpu_attack1_flag_oai"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), parse_float=F)


def total(x, group):
    return sum((x[i] for i in group), F(0))


def stars(a):
    return [frozenset(j for j in range(a.cols) if a[i, j]) for i in range(a.rows)]


def inspect_graph(a, *, saturated=True, prime=False):
    n = a.rows
    assert a.shape == (n, n) and set(a) <= {0, 1} and a.trace() == 0
    g = sp.ones(n) - sp.eye(n) - a - a.T
    assert min(g) >= 0
    paths = a*a
    assert (paths*a).trace() == 0
    if saturated:
        assert all(path > 0 for path, gap in zip(paths, g, strict=True) if gap)
    if prime:
        skew = a-a.T
        for u, v in combinations(range(n), 2):
            seen, queue = {u, v}, [v]
            while queue:
                j = queue.pop()
                for k in range(n):
                    if k not in seen and skew[k, u] != skew[k, j]:
                        seen.add(k)
                        queue.append(k)
            assert len(seen) == n
    return g


def equalizer(a, t):
    n = a.rows
    c = sp.eye(n) + (2+t)*a + (1-t)*a.T
    inv, one = c.inv(), sp.ones(n, 1)
    lam = 1/sum(inv)
    x, p = lam*inv*one, lam*inv.T*one
    assert c*x == c.T*p == lam*one and min(x) > 0 and min(p) > 0
    assert sum(x) == sum(p) == 1
    slope = p.dot((a-a.T)*x)
    bonus = (1-t)*slope/3 + (p-x).dot(p-x)/6
    g = sp.ones(n) - sp.eye(n) - a - a.T
    assert p.dot(a*x) - (x.dot(g*x)+p.dot(g*p))/2 == lam - 1 + bonus
    return lam, slope, bonus, x, p


# The upper certificate. Each row is (column, subset of predecessors, gap endpoint).
CHARGES = [(0, (4, 5), 6), (2, (3, 11), 10), (6, (7,), 3),
           (9, (6, 7), 11), (10, (0, 4, 5), 9), (11, (3,), 0)]
POS = {0: (10,), 3: (2, 8, 11), 4: (0, 7, 10), 5: (0, 10),
       6: (1, 9), 9: (1,), 11: (2, 8)}
REV = [11, 7, 5, 10, 8, 2, 9, 1, 4, 6, 3, 0]
T = sp.Symbol("t")
END = sp.Rational(21, 50)


def positive(expr, end=END, *, strict=False):
    """Exact sign on the closed interval [0,end] by polynomial subdivision."""
    pol = sp.Poly(expr, T, domain="QQ")
    if pol.is_zero:
        assert not strict
        return
    # Signs of the Bernstein coefficients, scaled by positive binomial factors.
    from math import comb
    co = pol.all_coeffs()[::-1]
    n = len(co)-1
    bern = [sum(co[j]*end**j*comb(i, j)/comb(n, j) for j in range(i+1))
            for i in range(n+1)]

    def check(b, depth):
        assert min(b[0], b[-1]) >= 0 and (not strict or min(b[0], b[-1]) > 0), pol
        if min(b) >= 0:
            return
        assert depth, pol
        left, right = [b[0]], [b[-1]]
        while len(b) > 1:
            b = [(x+y)/2 for x, y in zip(b, b[1:])]
            left.append(b[0])
            right.append(b[-1])
        check(left, depth-1)
        check(right[::-1], depth-1)
    check(bern, 10)


def all_cuts(i, out, gap, x, y):
    for num in range(len(out[i])+1):
        for sub in combinations(sorted(out[i]), num):
            shadow = gap[i].intersection(set().union(*(out[j] for j in sub)))
            yield sub, sp.expand(total(x, sub)-total(y, shadow))


def continuum(a):
    """Denominator-free polynomial identities for the leading graph."""
    g = inspect_graph(a, prime=True)
    assert a.extract(REV, REV) == a.T
    c = sp.eye(12)+(2+T)*a+(1-T)*a.T
    mat = sp.polys.matrices.DomainMatrix.from_Matrix(c)
    vec = sp.polys.matrices.DomainMatrix.from_Matrix(sp.ones(12, 1)).convert_to(mat.domain)
    h, det = mat.solve_den(vec)
    X = -h.to_Matrix()
    N = -det.as_expr()
    P = sp.Matrix([X[j] for j in REV])
    D = sp.expand(sum(X))
    assert (c*X - N*sp.ones(12, 1)).applyfunc(sp.expand).is_zero_matrix
    assert (c.T*P - N*sp.ones(12, 1)).applyfunc(sp.expand).is_zero_matrix
    assert sp.expand(c.det(method="domain-ge")-N) == 0
    for pol in [N, D-N, *X]:
        positive(pol, 1, strict=True)
    slope = sp.expand(P.dot((a-a.T)*X))
    assert sp.expand(slope - N.diff(T)*D + N*D.diff(T)) == 0
    assert sp.Poly(slope, T).count_roots(0, 1) == 1
    assert slope.subs(T, F(41, 100)) > 0 > slope.subs(T, F(411, 1000))
    print("12v branch, factored value and derivative", sp.factor(N/D), sp.factor(slope/D**2))
    bonus = sp.expand(((1-T)*slope+(P-X).dot(P-X)/2)/3)
    out, inc, gap = stars(a), stars(a.T), stars(g)
    fwd = [dict(all_cuts(i, out, gap, X, P)) for i in range(12)]
    back = [dict(all_cuts(i, inc, gap, P, X)) for i in range(12)]
    alpha = [fwd[i][POS.get(i, ())] for i in range(12)]
    for i, table in enumerate(fwd):
        for v in table.values():
            positive(alpha[i]-v)
    charge = [sp.Integer(0)]*12
    for s, group, k in CHARGES:
        assert k in out[s] and set(group) <= gap[k]
        charge[k] = back[s][group]
        positive(charge[k])
    # Specify p_i Q_is rather than Q_is. Only one positive level per row.
    pay = {(4, 0): charge[6], (4, 10): charge[6], (11, 2): charge[10],
           (11, 8): charge[10], (7, 6): charge[3], (6, 9): charge[11],
           (3, 11): charge[0]}
    for (i, s), v in pay.items():
        assert s in out[i]
        positive(P[i]-v)
    for s, table in enumerate(back):
        for group, need in table.items():
            positive(sum(pay.get((i, s), 0) for i in group)-need)
    used = {(i, k) for i, js in POS.items() for j in js for k in out[j] & gap[i]}
    covered = {}
    for (i, s), level in pay.items():
        for k in out[s] & gap[i]:
            assert (k, i) not in used
            assert (i, k) not in covered or covered[i, k] == level
            covered[i, k] = level
    assert sp.expand(sum(P[k]*v for (i, k), v in covered.items())-P.dot(sp.Matrix(charge))) == 0
    R = sp.expand(P.dot(sp.Matrix(alpha)-sp.Matrix(charge)))
    excess = sp.expand(R-bonus)
    residuals = [sp.expand(q) for q in sp.Matrix(alpha)-sp.Matrix(charge)-a*X+g*P]
    support = [i for i, r in enumerate(residuals) if r != 0]
    assert support == [2, 5, 7, 8]
    print("residual support", support)
    for i in support:
        positive(sp.cancel(residuals[i]/T) if residuals[i].subs(T,0)==0 else residuals[i], strict=True)
    assert sp.expand(P.dot(sp.Matrix(residuals))-excess+(N-D)*D) == 0
    positive(-excess-sp.Rational(89, 100000)*D**2, strict=True)
    for t in [F(1,20), F(1,4), F(41,100)]:
        v, s, b, x, p = equalizer(a, t)
        val = sp.cancel((R/D**2).subs(T, t))
        assert N.subs(T,t)/D.subs(T,t) == v and val-b == excess.subs(T,t)/D.subs(T,t)**2
        if t == F(1, 20):
            assert val-b == -F(1231799258588414351701898, 913598187751535676747837601)
        if t == F(1, 4):
            assert v == F(301207157, 303142023)
            assert val-b == -F(30761871684286, 30631695369510843)
        print("12v", t, "v", v, "slope", s, "R", val, "B", b, "R-B", val-b, float(val-b))


def scores(a, x, g):
    d, l, gap = a*x, a.T*x, g*x
    assert min(d) > 0 and min(x) > 0
    vals = []
    for u, v, w, y in zip(d, l, gap, x, strict=True):
        assert 4*(u*u-v*w) == (3*u+y-sum(x))*(2*u+v+w)+(v-w)**2
        vals.append((v*w-u*u)/(u*u))
    return max(vals), sum(1 for val in vals if val >= 0)


def dossier():
    # These assertions check the transcription only. No solver status is a proof.
    old = read(LOGS/"attack1_results.json")["results"]
    assert any(r["n"] == 5 and r["mode"] == "outreg" for r in old)
    res = read(LOGS/"attack1_n6_results.json")["results"]
    for row, bracket in zip(res, [(341887, 341897), (341345, 341354)], strict=True):
        assert row["N_H"] == 6583 and row["n"] == 6
        assert (row["c_lo_feas"], row["c_hi_infeas"]) == tuple(F(i, 10**6) for i in bracket)
        assert any(it["feas"] and it["res"] > 0 for it in row["history"])
    log = (LOGS/"attack1_autopsy.log").read_text(encoding="utf-8")
    assert all(token in log for token in ["c=0.341755", "TT=0.057079", "Var(l)=0.000105"])
    data = read(DATA/"attack2_p4_checkpoint.json")
    assert len(data["wave_history"]) == data["waves_completed"] == 20
    for key, count in [("best_unweighted_gp", 25), ("best_fs_gp", 7), ("best_raw_gp", 7)]:
        row = data[key]
        a = sp.Matrix(row["A"])
        g = inspect_graph(a)
        x = sp.Matrix(row.get("x", [1]*a.rows))
        rel, good = scores(a, x/sum(x), g)
        assert abs(rel-row["min_rel"]) <= F(1, 10**6) and good == count
        print(key, a.rows, rel, good)
    atlas = data["top_sat_prime"]
    assert len(atlas) == 7
    for j, row in enumerate(atlas):
        a = sp.Matrix(row["A"])
        g = inspect_graph(a, prime=True)
        assert sum(a.multiply_elementwise(a*a)) == row["tt"]
        v, s, _, x, p = equalizer(a, 1)
        rel, good = scores(a, x, g)
        d, l = a*x, a.T*x
        var = sum(r*(u-x.dot(d))**2 for r, u in zip(x, l, strict=True))
        imbal = sum(r*abs(u-w) for r, u, w in zip(x, l, d, strict=True))
        assert abs(v-row["lam"]) <= F(1, 2*10**6)
        assert abs(var-row["var_din_x"]) <= F(1, 2*10**6)
        assert abs(imbal-row["imbal_w"]) <= F(1, 2*10**5)
        assert v < 1 and rel > 0
        assert good == [11, 7, 9, 11, 7, 9, 7][j]
        print("atlas", j, "n", a.rows, "v", v, "Var(l)", var, "best GP", rel, "good", good)
        if j == 0:
            assert good == 11 and v == F(88837, 89496)
            assert rel == F(5555881, 210522387)
            assert var == F(18441414317124587, 64152635153461088256)
            assert row["tt"] == 54
            assert equalizer(a, 0)[0] == F(401, 404)
            assert equalizer(a, F(11, 10))[0] < v and s == -F(56059, 15169572)
            xa = sp.diag(*x)*a
            tt = sum((xa*xa*sp.diag(*x)).multiply_elementwise(a))
            print("weighted edge, TT, C4, C5", x.dot(d), tt, (xa**4).trace(), (xa**5).trace())
        if j == 3:
            vals = [equalizer(a, F(i, 10))[0] for i in (5, 6, 7)]
            assert vals[0]+vals[2] > 2*vals[1]
            assert vals[0]+vals[2]-2*vals[1] == F(165330750386189554479901, 24572102030422020974462787198)
            print("nonconcavity", vals, "second difference", vals[0]+vals[2]-2*vals[1])
    return sp.Matrix(atlas[0]["A"])


def historical():
    for k, mass, deletions in [
        (1, [13, 12, 6], ["2"]),
        (2, [24, 47, 13], ["2"]),
        (1, [1]*10, ["222211", "221010", "111000"]),
        (1, [1]*15, ["222222111", "222211110", "221111100", "211110000", "111000000"]),
    ]:
        m, h = len(mass), 3*k+1
        n = m*h
        x = sp.Matrix(mass*h)
        full = sp.zeros(n)
        for i in range(n):
            for j in range(n):
                step = (j//m-i//m) % h
                full[i, j] = int(1 <= step <= k or (step == 0 and i < j))
        a = full.copy()
        for layer in range(h):
            for b, digits in enumerate(deletions):
                for i, char in enumerate(digits):
                    for off in range(0 if char == "2" else 1, k+1):
                        if char != "0":
                            a[layer*m+i, ((layer+off) % h)*m+m-1-b] = 0
        g = inspect_graph(a, saturated=False)
        paths = a*a
        second = g.multiply_elementwise(paths.applyfunc(lambda u: int(bool(u > 0))))
        assert min(g-second) >= 0 and sum(g-second) > 0
        sg, ng = scores(a, x, g)
        sf, nf = scores(full, x, inspect_graph(full))
        ds = [u*u-v*w for u, v, w in zip(a*x, a.T*x, second*x, strict=True)]
        assert min(ds) > 0 and sg >= 0 and sf >= 0
        assert (min(ds), ng, nf) == {12: (5,4,4), 21: (168,7,7), 40: (1,12,12), 60: (15,20,20)}[n]
        print("prior", n, "min d^2-ls", min(ds), "full-gap good before/after", ng, nf)


def compensator():
    # Direct group computations cover sample parameters. The proof handles all k,f.
    tests = 0
    for f in range(1, 26):
        for k in [4*f+2, 4*f+3, 7*f+11]:
            t, e, n = k+f, 2*f-1, 3*k+1+f
            steps = {t-b for b in range(t) if b == 0 or f <= b < e or b > e}
            opp = {n-j for j in steps}
            sums = {(j+i) % n for j in steps for i in steps}
            assert len(steps) == k and 1 in steps and 0 not in steps
            assert not steps & opp and not sums & opp
            assert set(range(1, n))-steps-opp <= sums
            tests += 1
    print("regular saturated compensators", tests)


def block_identities():
    # Formal identities, with no hypothetical graph manufactured as data.
    m, h, ell, d, eta, w2 = sp.symbols("m h ell d eta w2")
    closed = 3*d+1
    w1 = (closed-h*ell)/3
    sizes = [m*ell, w1, w2, (h-m)*ell+2*w1-w2+eta]
    assert sp.expand(sum(sizes)-closed-eta) == 0
    deficits = [sizes[j]+3*sizes[(j+1) % 4]-closed for j in range(4)]
    assert sp.expand(sum(deficits)-4*eta) == 0
    assert sp.expand(deficits[0]+(h-m)*ell) == 0
    a, b, c = sp.symbols("a b c")
    e = a+2*b-c
    f1, f2, f3 = 3*c-2*b-1-a, 3*b-2*c-1+2*a, 2-b-c
    assert sp.expand(f1+f2+f3-a) == sp.expand(5*(e-b)-2*a+f1-f2) == 0
    assert sp.Matrix([f1, f2]).jacobian([b, c]).det() == -5
    print("four-block equations and cut displacement verified symbolically")


if __name__ == "__main__":
    lead = dossier()
    historical()
    compensator()
    block_identities()
    continuum(lead)
    print("All exact certificates passed.")
