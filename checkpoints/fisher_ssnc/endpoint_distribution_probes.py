"""Exact tests of corrected-inverse cuts on a directed cycle and a fractional substitution.

SciPy proposes supports for small feasibility problems. All accepted primal and dual
certificates and every matrix inequality are checked over the rationals with SymPy.
"""
import itertools
import json
from fractions import Fraction

import numpy as np
import sympy as sp
from scipy.optimize import linprog


def circulant(r):
    n = 3 * r + 1
    return sp.Matrix(n, n, lambda i, j: int(0 < (int(j)-int(i)) % n <= r))


def sparse_graph(n, arcs):
    a = sp.zeros(n)
    for i, j in arcs:
        a[i, j] = 1
    return a


def support(a):
    return a.applyfunc(lambda z: int(bool(z > 0)))


def substitute(outer, inner):
    fibers = [0] * inner.rows + list(range(1, outer.rows))
    return sp.Matrix(len(fibers), len(fibers), lambda i, j:
                     inner[i, j] if fibers[i] == fibers[j] == 0 else outer[fibers[i], fibers[j]])


def verify_kernel(a):
    n = a.rows
    unit = sp.ones(n, 1)
    ident = sp.eye(n)
    m = ident + 3 * a.T
    b = m.inv()
    x, y = b*unit, b.T*unit
    s = sum(x)
    h = 1-s
    e = h*b + x*y.T
    assert sum(y) == s and min(x) > 0 and min(y) > 0 and min(e) >= 0
    assert e*unit == x and e.T*unit == y
    assert e*m == h*ident + x*unit.T and m*e == h*ident + unit*y.T
    p = support(a)
    missing = sp.ones(n) - ident-p-p.T
    assert min(missing) == 0
    lcut = 9*e*missing - 2*x*unit.T-e+h*ident
    rcut = 9*missing*e - 2*unit*y.T-e+h*ident
    sym = sp.Rational(5,2)*h*(e+e.T)
    lmoment = x*x.T-4*e*e.T-sym
    rmoment = y*y.T-4*e.T*e-sym
    for i in range(n):
        w, z = e[i,:].T/x[i], e[:,i]/y[i]
        assert sum(w) == sum(z) == 1
        assert m.T*w == unit+h*ident[:,i]/x[i] and m*z == unit+h*ident[:,i]/y[i]
    return {
        "mass":str(s), "value":str(1/s), "min_E":str(min(e)),
        "raw_moment_slack":[str(9*s*s-8*s-4*v.dot(v)) for v in [x,y]],
        "boolean_missing_matrix_minima":[str(min(lcut)),str(min(rcut))],
        "quadratic_form_entry_minima":[str(min(lmoment)),str(min(rmoment))],
    }


def exact_game(m):
    n = m.rows
    unit = sp.ones(n, 1)
    real = np.array(m, dtype=float)
    def rational(v):
        return sp.Matrix([sp.Rational(Fraction(float(z)).limit_denominator(10**7)) for z in v])
    opt = linprog(np.zeros(n), A_ub=real, b_ub=np.ones(n),
                  A_eq=np.ones((1,n)), b_eq=[1.0])
    if opt.success:
        p = rational(opt.x)
        assert min(p) >= 0 and sum(p) == 1 and max(m*p) <= 1
        return True
    # A nonnegative y with M^T y >= 1 and sum(y) < 1 proves strict infeasibility.
    opp = linprog(np.ones(n), A_ub=-real.T, b_ub=-np.ones(n))
    assert opp.success
    y = rational(opp.x)
    assert min(y) >= 0 and sum(y) < 1 and min(m.T*y-unit) >= 0
    return False


def principal_tests(a):
    n = a.rows
    counts = dict(mixed=0, endpoint=0)
    minimal = [[], []]
    failures = [[], []]
    for k in range(1,n+1):
        for idx in itertools.combinations(range(n),k):
            g = a.extract(idx,idx)
            for m in [2*g+g.T,2*g.T+g]:
                assert exact_game(sp.eye(k)+m)
                counts["mixed"] += 1
            for side,m in enumerate([3*g,3*g.T]):
                if not exact_game(sp.eye(k)+m):
                    failures[side].append(idx)
                    if not any(set(prev).issubset(idx) for prev in minimal[side]):
                        minimal[side].append(idx)
                counts["endpoint"] += 1
    p = support(a)
    universe = set(range(n))
    tested = {}
    # A pointwise outgoing row is dual to feasibility of I + 3 A^T.
    for name,graph,side in [('out',p,1),('in',p.T,0)]:
        masks = [set(t) for t in failures[side]]
        rejected = [[], []]
        exclusions = 0
        for i in universe:
            first={j for j in universe if graph[i,j]}
            second=first|{k for j in first for k in universe if graph[j,k]}
            if first in masks:
                rejected[0].append(i)
            if second in masks:
                rejected[1].append(i)
            exclusions += i not in second and all(not graph[j,i] for j in second)
        tested[name] = dict(first_failed_at=rejected[0], first_two_failed_at=rejected[1],
                            first_two_avoid_root_and_return=exclusions)
    bag = [0,1,2,3]
    inner = a.extract(bag,bag)
    m = sp.eye(n)+3*a.T
    b = m.inv()
    unit = sp.ones(n,1)
    x, y = b*unit, b.T*unit
    e = (1-sum(x))*b+x*y.T
    gap = sp.Rational(6,1975)
    for i in range(4,n):
        for h, row in [(inner,e[i,:].T),(inner.T,e[:,i])]:
            z = row.extract(bag,[0])
            z /= sum(z)
            assert (sp.eye(4)+3*h)*z == (1+gap)*sp.ones(4,1)
    return dict(exterior_spikes_failing_on_bag_per_direction=n-4,
                normalized_bag_excess=str(gap), tests=counts, inclusion_minimal_endpoint_failures=minimal,
                endpoint_failures_by_order=[[sum(len(t)==k for t in f) for k in range(1,n+1)] for f in failures],
                vertex_deletions_feasible=[n-sum(len(t)==n-1 for t in f) for f in failures],
                neighborhood_children=tested)


def main():
    bag_parts = [(1,[(1,3),(2,3),(3,0)]),
                 (2,[(0,1),(1,2),(2,3),(3,0)]),
                 (2,[(0,1),(0,2),(1,2),(1,3),(2,3)])]
    bags = [(sp.Rational(w,5),sparse_graph(4,arcs)) for w,arcs in bag_parts]
    bag = sum((w*a for w,a in bags),sp.zeros(4))
    results = {"directed_four_cycle":verify_kernel(circulant(1)), "four_vertex_fractional":verify_kernel(bag)}
    for r in [1,2]:
        outer = circulant(r)
        a = substitute(outer,bag)
        assert a == sum((w*substitute(outer,b) for w,b in bags),sp.zeros(a.rows))
        for _,b in bags:
            g=substitute(outer,b)
            assert g.multiply_elementwise(g.T) == sp.zeros(g.rows) and (g**3).trace()==0
        result = verify_kernel(a)
        if all(sp.Rational(t)>0 for t in result["boolean_missing_matrix_minima"]+result["quadratic_form_entry_minima"]):
            result.update(principal_tests(a))
            assert all(minimals == [(0,1,2,3)] for minimals in result["inclusion_minimal_endpoint_failures"])
        results["substitution_order_"+str(a.rows)] = result
    control = results["directed_four_cycle"]
    assert control["raw_moment_slack"] == control["boolean_missing_matrix_minima"] == ["0","0"]
    assert all(sp.Rational(t) < 0 for t in results["four_vertex_fractional"]["raw_moment_slack"])
    assert "tests" in results["substitution_order_10"]
    print(json.dumps(results,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
