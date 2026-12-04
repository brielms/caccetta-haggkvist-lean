"""Project the eleven-row growth inequalities onto the nine column margins."""
from itertools import combinations, product
from ortools.sat.python import cp_model


def solve(rho, excluded=(), row_ranks=False, target_margins=False, saturated=False):
    model = cp_model.CpModel()
    cols = range(9)
    x = {(i,j): model.new_bool_var("") for i in cols for j in cols if i != j}
    for i,j in combinations(cols,2):
        model.add(x[i,j]+x[j,i]<=1)
    for i,j,k in combinations(cols,3):
        model.add(x[i,j]+x[j,k]+x[k,i]<=2)
        model.add(x[i,k]+x[k,j]+x[j,i]<=2)
    omit = [model.new_int_var(0,10,"") for _ in cols]
    u = [model.new_int_var(int(c<rho),10 if c<rho else 0,"") for c in cols]
    p = [sum(x[j,c] for j in cols if c!=j) for c in cols]
    q = [sum(x[c,j] for j in cols if c!=j) for c in cols]
    total = sum(omit)
    model.add(total <= 28)
    weights = []
    for c in cols:
        if c and c != rho:
            model.add(omit[c-1] >= omit[c])
        model.add(p[c] <= omit[c]+2)
        if c<rho:
            f = model.new_int_var(0,3,"")
            model.add_division_equality(f,u[c]-1,3)
            model.add(3+u[c]+p[c]<=omit[c]+f)
            if target_margins:
                for j in cols:
                    if j!=c:
                        model.add(omit[j]>=u[c]).only_enforce_if(x[j,c])
        w = model.new_int_var(0,11,"")
        model.add(w==u[c]+q[c])
        weights.append(w)
        # For hitting rows, 3D >= 8 - 3w + 2e; also D >= 3-w.
        # For each other column j, at least (delta_j-delta_c)^+ of
        # its omissions are on rows that hit c. Each missing row has e <= 8.
        room = model.new_int_var(0,99,"")
        allowed = []
        for dc,wt in product(range(11),range(12)):
            if (11-dc)*max(0,3-wt) > 9:
                continue
            bound = (27-(11-dc)*(8-3*wt))//2
            if bound >= 0:
                allowed.append((dc,wt,min(99,bound)))
        model.add_allowed_assignments([omit[c],w,room],allowed)
        model.add(total-8*omit[c] <= room)
        unavoidable = []
        for j in cols:
            if j == c:
                continue
            v = model.new_int_var(0,10,"")
            model.add(v >= omit[j]-omit[c])
            unavoidable.append(v)
        model.add(sum(unavoidable)<=room)
    if row_ranks:
        order = [model.new_int_var(0,8,"") for _ in cols]
        model.add_all_different(order)
        rank = [model.new_int_var(0,11,"") for _ in cols]
        for j in cols:
            model.add_element(order[j],weights,rank[j])
            if j:
                model.add(rank[j-1]<=rank[j])
        maxreturn = model.new_int_var(0,11,"")
        model.add_max_equality(maxreturn,weights[:rho])
        row_e, row_d, requirements, floors, zeros = [],[],[],[],[]
        for a in range(11):
            e=model.new_int_var(0,8,"")
            d=model.new_int_var(0,9,"")
            k=model.new_int_var(0,3,"")
            model.add_division_equality(k,e+1,3)
            need=model.new_int_var(-6,11,"")
            model.add(need==3+e-k-d)
            cheap=model.new_int_var(0,11,"")
            model.add_element(e,rank,cheap)
            model.add(need<=cheap)
            zero=model.new_bool_var("")
            model.add(d==0).only_enforce_if(zero)
            model.add(d>=1).only_enforce_if(zero.Not())
            model.add(need<=maxreturn).only_enforce_if(zero)
            if a:
                model.add(12*row_e[-1]+row_d[-1]>=12*e+d)
            row_e.append(e)
            row_d.append(d)
            requirements.append(need)
            floors.append(k)
            zeros.append(zero)
        model.add(sum(row_e)==total)
        model.add(2*total<=44+sum(floors))
        model.add(sum(row_d)<=9)
        model.add(sum(zeros)<=sum(11-omit[c] for c in range(rho)))
        for c in cols:
            forced=[]
            for need in requirements:
                low=model.new_bool_var("")
                model.add(need<=weights[c]).only_enforce_if(low.Not())
                forced.append(low)
            model.add(sum(forced)<=omit[c])
        if target_margins:
            for c in range(rho):
                possible=[]
                for e in row_e:
                    eligible=model.new_bool_var("")
                    model.add(e>=p[c]+1).only_enforce_if(eligible)
                    model.add(e+3<=omit[c]).only_enforce_if(eligible)
                    possible.append(eligible)
                model.add(sum(possible)>=u[c])
        if saturated:
            add_saturated_parents(model, row_e, row_d, floors, u, rank)
    for pattern in excluded:
        model.add_forbidden_assignments(omit,[pattern])
    solver=cp_model.CpSolver()
    solver.parameters.num_workers=2
    solver.parameters.max_time_in_seconds=40
    status=solver.solve(model)
    print(f"rho={rho} {solver.status_name(status)} {solver.wall_time:.2f}s",flush=True)
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        val=solver.value
        print("  delta,u,q,p",[(val(omit[c]),val(u[c]),val(q[c]),val(p[c])) for c in cols],flush=True)
        return [val(v) for v in omit]


def add_saturated_parents(model, omissions, deficits, floors, returns, ranked_weights):
    """At order 33 the other twelve vertices are precisely the parents of the root."""
    def count_at_least(values, threshold):
        bits = []
        for value in values:
            bit = model.new_bool_var("")
            model.add(value >= threshold).only_enforce_if(bit)
            model.add(value < threshold).only_enforce_if(bit.Not())
            bits.append(bit)
        count = model.new_int_var(0, len(values), "")
        model.add(count == sum(bits))
        return count

    # If c -> b -> a, row a must miss c. Consequently j(b) <= e(a).
    col_parents = [model.new_int_var(0, 9, "") for _ in range(12)]
    for previous, current in zip(col_parents, col_parents[1:]):
        model.add(previous >= current)
    model.add(sum(col_parents) == 99-sum(ranked_weights))
    row_tail = [count_at_least(omissions, t) for t in range(10)]
    parent_tail = [count_at_least(col_parents, t) for t in range(11)]
    for t in range(1, 10):
        # The t columns with most arcs to B require this many distinct incidences.
        model.add(sum(parent_tail[1:t+1]) >= 11*t-sum(ranked_weights[:t]))
        # Each member of B_t has at least 1+t-row_tail[t] heads in B.
        # Within B_t a low-outdegree vertex has at most floor((|B_t|-1)/3) heads.
        allowed = [(h, r) for h in range(13) for r in range(12)
                   if h == 0 or h+1+t <= 12+r+(h-1)//3]
        h = model.new_int_var(0, 12, "")
        r = model.new_int_var(0, 11, "")
        model.add(h == parent_tail[t])
        model.add(r == row_tail[t])
        model.add_allowed_assignments([h,r], allowed)
    # An incoming row parent can only come from the first e(a) thresholds.
    bounds = [12-parent_tail[t+1] for t in range(9)]
    required_returns = []
    available = []
    for e, deficit, floor in zip(omissions, deficits, floors):
        cap = model.new_int_var(0, 12, "")
        model.add_element(e, bounds, cap)
        available.append(cap)
        need = model.new_int_var(0, 9, "")
        model.add(need >= 4+e-floor-deficit-cap)
        required_returns.append(need)
    model.add(sum(required_returns) <= sum(returns))
    # The incoming arcs of A come from y, A, returning columns, and these parents.
    model.add(sum(available)+sum(returns)+sum(omissions)+sum(deficits) >= 88)


if __name__=="__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rho", type=int, nargs="+")
    parser.add_argument("--row-ranks", action="store_true")
    parser.add_argument("--target-margins", action="store_true")
    parser.add_argument("--saturated", action="store_true")
    args = parser.parse_args()
    for rho in args.rho:
        solve(rho, row_ranks=args.row_ranks or args.target_margins or args.saturated,
              target_margins=args.target_margins or args.saturated, saturated=args.saturated)
