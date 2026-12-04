# Weighted triangle-free flags and radius-three growth

## The radius-three experiment

On each of the 4,551 archived triangle-free graphs, every nonnegative weighting admits a vertex with \(w(B_3^+(u)\setminus\{u\})\ge 3w(N^+(u))\). A nonnegative rational combination of the rows of \(B_3-3A\) certifies this for every weight on that graph. Exactly 1,560 hosts have a global sink. Uniform weights on \(C_4\) show that the best coefficient over this archive is exactly **3**. The result concerns these hosts. The all-order growth problem remains open. [Archive](homotopy_cases.jsonl.gz) · [Code](radius_three_probe.py) · [Counts and witnesses](radius_three_results.json)

For a sink-free host we tested the strict deletion inequalities that an arc-minimal failure would need. The sets were singletons, open out-neighborhoods, their terminal strongly connected components, and those components together with the root. Sets with empty external boundary were excluded. For \(O=N^+(S)\), the integer row of the test is \(\mathbf1_{B_2^+(O)\setminus O}-2\mathbf1_{O\setminus S}\). All 2,991 sink-free hosts admit a nonnegative row combination with nonnegative entries. Removing all singleton sets gives **1,440 passes and 1,551 failures** of this restricted test. A strict separating weighting certifies each failure. [Deletion lemma](GrowthDeletion.lean#L197) · [Replay](radius_three_probe.py)

Two exact examples identify where the local argument loses mass.

- Blow up a directed \(C_4\), in cyclic order, into independent parts of sizes \(1,1,2,3\). Every out-neighborhood has a sink. The entries of the outgoing equalizer by part are \((146,113,62,47)/485\), each repeated according to the part size. Even the lightest allowable sink \(v(u)\) at each root gives \(\sum_u y_u(y_u-y_{v(u)})/3=-506/235225\). The actual sum \(s(s-1)\) is \(20436/235225\). Thus choosing the best sink separately at every root cannot justify a nonnegative sum.
- Fractionally pack the open successor sets of vertices in \(B_2^+(u)\), including the root, with capacity one at each target. The optimum on \(C_7[1,2]\) and \(C_{10}[1,2,3]\) is 3. On the two- and three-level lexicographic powers of \(C_4\) it is \(41/16\) and \(633/256\), although both genuine ball ratios are 3. In general, if the inner regular block has order \(m\), degree \(d\), and \(\delta=d/m\), the accessible outer blocks carry packing masses \(a,b,c\). Averaging capacities gives \(a+\delta b\le1,\ b+\delta c\le1,\ c\le1\). The optimum \(3-2\delta+\delta^2\) is attained by placing \(a\) on the root and distributing \(b,c\) uniformly in their respective blocks. For iterated \(C_4\), this tends to \(22/9\). The open one-third circle has a limiting right endpoint in each out-neighborhood. Its finite cyclic approximants have literal sinks. [Control values](radius_three_results.json)

## Four-vertex cuts with OAI roots inside the outgoing measure

Let \(\nu=y/s,\ \mu=x/s\), where \((I+3A)y=(I+3A^\top)x=\mathbf1\). In the atomless flag model write \(\rho=1/(3s)\) for the constant outgoing \(\nu\)-degree and incoming \(\mu\)-degree. Write \(c_{\rm flag}=1/\rho\) for the reciprocal threshold of this relaxation. Finite diagonal terms can be retained at coefficient 3 by filling each vertex with a copy of the open one-third circle. A fiber at \(u\) contributes exactly \(\nu_u/3\) to the outgoing degree and \(\mu_u/3\) to the incoming degree. The color construction below gives moment functionals. Realizing them on a finite common-support host would be an additional requirement.

A marked root is drawn from a probability law \(Q\). It satisfies \(d^-_\nu\le1-2\rho\), a consequence of pointwise weighted Seymour and triangle exclusion for an outgoing equalizer. The program enforces this against every available rooted flag and its order-four positive semidefinite localizer. If \(P^\bullet\) is the ordinary law with its first \(\nu\)-sample distinguished, the program requires positivity and all admissible rooted Gram matrices for both \(Q\) and \(P^\bullet-\varepsilon Q\). The other three labels have exactly the ordinary joint \(\nu\)-law. Thus \(\varepsilon Q\) occupies a positive share of the outgoing measure in these moments. This is a one-distinguished-root test of the pointwise OAI consequence. The untested stronger alternatives include a common-support dual satisfying the OAI row at every vertex and simultaneous marks at several vertices.

All four active three-root masks are read from the repository's \(17/49\) certificate. We use the saturated distance labels \((1,3),(3,1),(2,2)\) for forward, backward and missing pairs. Every admissible marked-root position receives the subset cuts for the ordinary law, the marked law and the complement. A feasible table on this restricted distance face is sufficient for an obstruction. The table consists of 32 ordinary and 105 distinguished-root coordinates. [DistFlag masks](../dist_flag_univ_20261203/DistFlagUniv_q3Data.lean#L112) · [Model](flag_support_model.py)

| At \(\rho=34651/100000\) | Exact outcome |
|---|---|
| OAI roots occupy at least \(1/100\) of \(\nu\) | Feasible. All 186 raw equalities, 282 strict inequalities, and 12 full Gram tests pass. |
| OAI roots occupy at least \(1/4\) of \(\nu\) | Infeasible. The rational separating certificate has right-hand side strictly below \(-1/100000\). |

The first row puts \(c_{\rm flag}\le100000/34651=2.88591959827999\ldots\), short of HKN. The second row means that a quantitative lower bound on the mass of good roots would supply information beyond their existence. It excludes the stated share at this one density. The two rational certificates do not determine the exact critical share. [Primal data](flag_support_data.json) · [Dual data](flag_support_dual_data.json) · [Hladký, Král’ and Norin](https://arxiv.org/abs/0908.2791)

Under the extra hypothesis \(\mu=\nu\), the marked root has \(d^-_\nu=\rho\), hence \(3\rho\le1\). The one-third circle attains equality and passes the four cuts and every full Gram check. The balanced model therefore has exact reciprocal 3. For arbitrary measures the same root gives \(\|\mu-\nu\|_{\rm TV}\ge3\rho-1\), by testing its incoming set. The inverse equations alone do not identify \(\mu\) and \(\nu\). [Circle replay](flag_support_verify.py)

## Uncoupled three- and four-vertex optima

The columns in the table apply separately to an outgoing equalizer alone, to both equalizers, and to both equalizers with two unrestricted OAI dual measures. They concern the ordinary adjacency flags before the three-root subset cuts.

| Order | Maximum \(\rho\) | Minimum \(s\) | \(c_{\rm flag}\) |
|---|---:|---:|---:|
| 3 | \(2/5\) | \(5/6\) | \(5/2\) |
| 4 | \(\theta=0.35866389939156813114\ldots\) | \(1/(3\theta)=0.9293752002886123\ldots\) | \(1/\theta=2.788125600865837\ldots\) |

For three labels let \(\tau=\Pr(u\to v,u\to z,v\to z)\). Outdegree equalization gives \(2\tau\le\rho^2\). A path \(u\to v\to z\) either closes transitively or has nonadjacent endpoints, so \(\rho^2-\tau\le\rho(1-2\rho)\). These imply \(\rho\le2/5\). A matching distribution assigns \(1/25\) to the empty triple and \(2/25\) to each labelled directed path and each transitive tournament. All remaining masses vanish.

For four labels, \(\theta\) is defined exactly as the first coordinate of the unique root of nine rational equations in the published rational box of radius \(10^{-45}\). On the maximizing face, 12 of the 32 host masses vanish. The singleton-root, missing-pair and ordered-arc Gram matrices have ranks 2, 2 and 5. Four Schur-complement equations impose the ranks. Five stationarity equations determine the remaining coordinates and dual multipliers. Interval arithmetic verifies a contraction with norm below \(1/4\), its center displacement below \(5\cdot10^{-46}\), strict positivity of the other host masses and positive semidefiniteness of the primal and dual blocks. The dual forces every feasible table at \(\theta\) to assign zero probability to the four-vertex host with a single arc. Independently thinning arcs from any larger feasible density down to \(\theta\) would give that host positive mass, while preserving the degree equations, triangle exclusion and Gram positivity. This proves global optimality. A second rational primal/dual pair brackets \(\theta\) between \(35866389/10^8\) and \(35866391/10^8\). [Equations](flag_exact_boundary.py) · [Isolating box](flag_algebraic_seed.json) · [Primal and dual verifier](flag_boundary_verify.py) · [Rational brackets](flag_rational_data.json)

To extend a one-measure table, place a reversed copy in \(X\), an independent set in \(P\), and the original copy in \(Y\). Each cross-pair independently receives a forward arc with probability \(\rho\) in the order \(X,P,Y\). Sample \(\mu\) in \(X\), both OAI duals in \(P\), and \(\nu\) in \(Y\). Outgoing \(\nu\)-degree and incoming \(\mu\)-degree equal \(\rho\) at every root sort. The two OAI residuals across the three root sorts are respectively \((1-2\rho,1,1-\rho)\) and \((1-\rho,1,1-2\rho)\). Every directed triangle would have to be internal to a block. Given the root sorts and their relations, rooted Gram forms come from tensor products of within-block forms, with independent cross-arc probabilities and a change of flag basis. This extends each feasible ordinary table at the same order. Restriction to \(Y\) gives the reverse implication. The four-vertex rational replay checks 4,164 colored degree equations, 4,164 OAI inequalities, 30 rooted Gram blocks and 729 independent pair products. [Colored verification](flag_colored_certificate.py)

## Reproduction

Run in this directory with Python, NumPy, SciPy, SymPy and CVXPY installed. Clarabel is used for numerical discovery. The stored primal/dual replays use exact integer or rational arithmetic for feasibility and separation. The algebraic boundary uses outward-rounded integer intervals.

~~~sh
python radius_three_probe.py
python flag_support_verify.py
python flag_support_dual.py
python flag_colored_certificate.py
python flag_boundary_verify.py
python flag_rational.py
~~~

Colab ran the radius-three benchmark, numerical SDPs and exact certificate checks. Local replay independently checked the outputs and additionally tested deletion using only sets of size at least two.
