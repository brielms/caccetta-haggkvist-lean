# Geometric second neighborhoods and the directed triangle problem

**PROVED.** Both proposed universal inequalities are false, even for strongly connected oriented graphs without directed triangles. A weighted example at \(t=1\) has twelve vertices. There is a direct forty-vertex unweighted example. For **every fixed real \(t>0\)** there are graphs on which even the arithmetic inequality
\[
                       (1+t)d_i\le t l_i+s_i
\]
fails at every vertex. At one, sixty vertices suffice for strict arithmetic failure with unit weights. The failure persists at arbitrarily large orders with minimum outdegree \(n/3-5\). In these examples the constant potential \(1\) certifies failure of the cycle inequality.

**OPEN.** Unrestricted CH(3) is not resolved here. The missing term is the mass of nonneighbors that cannot be reached in two steps. Section 8 proves a local theorem for the inequality with *all* nonneighbors, and a necessary rigidity condition for that approach. At \(t=0\), the vertex assertion is the vendored second-neighborhood theorem. Section 7 proves the cycle assertion for an additional class and a longer-distance variant in general. The general square assertion at zero remains open here.

**PROVED — Conventions.** All statements and arguments under a labeled heading carry that label unless explicitly relabeled. Orientations are finite, nonempty, loopless and have no opposite pair. Triangle-free always refers to **directed** triangles. For a positive mass vector \(x\), write \(X=\sum_i x_i\). Rescaling all masses by the same positive factor preserves the signs of the neighborhood inequalities and their ratios, so the integer tables give probability laws after division by \(X\). Use
\[
 O_i=N^+(i),\quad I_i=N^-(i),\quad
 S_i=\bigcup_{j\in O_i}O_j\setminus O_i,\quad
 G_i=V\setminus(\{i\}\cup O_i\cup I_i).
\]
The difference in the definition of \(S_i\) applies to the whole union. Orientation excludes a two-step return to \(i\). Write \(d_i,l_i,s_i,g_i\) for the masses of these four sets, \(H_i=O_i\cup S_i\), and \(H\) for the directed square. On a nontrivial strongly connected graph all three of \(d_i,l_i,s_i\) are positive. Indeed, a nonempty \(O_i\) with \(S_i=\varnothing\) would be a proper set without an exit. Put
\[
 R_i(t)=\frac{l_i^t s_i}{d_i^{1+t}},\qquad
 M_i(t)=(1+t)d_i-tl_i-s_i,\qquad K_i=3d_i+x_i-X.
\]
Lead A at \(t\) asks for \(R_i(t)\ge1\), and Lead B at \(t\) asks for a directed cycle in \(H\) with product at least one. Concavity of \(\log\) gives \(R_i(t)\ge1\Rightarrow M_i(t)\le0\). A cycle with product at least one contains a vertex with ratio at least one. At zero the vertex test is simply \(s_i\ge d_i\), including at sinks.

## 1. PROVED — A twelve-vertex counterexample and its exact cycle optimum

Use four layers indexed by \(\mathbb Z/4\). Layer \(a\) has vertices \(E_a,F_a,L_a\) of masses \(13,12,6\). Within it draw just
\[
                         E_a\longrightarrow F_a\longrightarrow L_a .
\]
From layer \(a\) to \(a+1\) draw all nine arcs **except** \(E_a\to L_{a+1}\). There are no other arcs. Every vertex goes to the next \(F\) and every \(F\) goes to every vertex of the next layer. This gives strong connectivity. A closed walk of length at most three must stay in one layer, since otherwise it advances by one to three modulo four. The layer is acyclic.

The strict second set of **each** vertex contains all of layer \(a+2\) via \(F_{a+1}\). Only \(E_a\) has extra targets, precisely \(L_a,L_{a+1}\), both reached via \(F_a\). Direct summation gives the following table, with \(X=124\).

| Type | \(d\) | \(l\) | \(s\) | \(d^2-ls\) | \(2d-l-s\) | \(g\) | \(K\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(E\) | 37 | 31 | 43 | 36 | 0 | 43 | 0 |
| \(F\) | 37 | 44 | 31 | 5 | −1 | 31 | −1 |
| \(L\) | 31 | 30 | 31 | 31 | 1 | 57 | −25 |

In particular
\[
 \max_i R_i(1)=\frac{1364}{1369}<1,\qquad
 \max_{C\subset H}\frac1{|C|}\sum_{i\in C}\log R_i(1)
                 =\log\frac{1364}{1369}<0 .
\]
The upper bound holds term by term. The four \(F\)'s form a directed cycle attaining it. No walk, deterministic or randomized, can give a nonnegative average of these log scores.

The \(L\) row illustrates why CH survives. Its missing predecessors \(E_a,E_{a-1}\) are gaps of total mass \(26\) outside \(S_{L_a}\). The product with the full gap mass is \(30\cdot57>31^2\). Completing the two kinds of missing arcs in the original forward directions is legal and changes the scores. In particular the graph is not saturated.

**PROVED — Two variants.** With only three cyclic layers all three triples stay the same. The three \(F\)'s now form a directed triangle, giving a nine-vertex example with triangles. For a triangle-free example with weight ratio exactly \(10^6\), keep four layers, multiply the original masses by 80000 and split each \(E\) into independent twins of masses \(10^6,39999,1\). Their sum is \(1040000\), and the other two masses are \(960000,480000\). The twenty-vertex example has the same ratios by the fiber calculation in §2.

## 2. PROVED — One construction for each positive exponent

**Theorem.** For every real \(t>0\) there is a strongly connected triangle-free oriented graph with positive integer masses and \(M_i(t)>0\) for all \(i\). There is also such an example containing directed triangles. Both assertions hold with unit masses if the graph order is allowed to increase.

**Proof.** Choose an integer \(k>t\). Use \(h=3k+1\) cyclic layers for the triangle-free version or \(h=2k+1\) for the other version. Put the same chain \(E\to F\to L\) in each layer. For every offset \(1,\ldots,k\) use the complete forward join except for \(E\to L\). The masses per layer are \(a,f,b\), in that order, of sum \(W\). Strong connectivity follows as in §1. Since \(2k<h\), there are no loops or opposite arcs. For \(h=3k+1\) a directed triangle cannot wrap around. For \(h=2k+1\) the \(F\)'s at offsets \(0,k,2k\) form a directed triangle.

Every offset \(k+1,\ldots,2k\) is reached in full by a two-step path via an \(F\). Within offsets \(0,\ldots,k\), the only extra strict targets are the \(k+1\) omitted \(L\)'s from an \(E\), reached through the internal \(F\). This gives

| Type | \(d\) | \(l\) | \(s\) |
|---|---|---|---|
| \(E\) | \(kW+f-kb\) | \(kW\) | \(kW+(k+1)b\) |
| \(F\) | \(kW+b\) | \(kW+a\) | \(kW\) |
| \(L\) | \(kW\) | \(kW+f-ka\) | \(kW\) |

Choose
\[
 a=1+t,\quad f=k(1+t)-\eta,\quad b=t+\eta,\qquad
 0<\eta<\frac{k-t}{(k+1)(2+t)} .
\]
These are positive. Substitution gives exactly
\[
 \boxed{\begin{aligned}
 M_E(t)&=k-t-(k+1)(2+t)\eta,\\
 M_F(t)&=(1+t)\eta,\\
 M_L(t)&=t\eta .
 \end{aligned}}
\]
All are positive. For example the first expression follows from
\((1+t)f-[(2+t)k+1]b\). By strictness one may keep \(t\) fixed and approximate the three masses by positive rationals, then clear denominators. The twin argument below finishes the proof. \(\square\)

**PROVED — Mechanism.** The omissions lower the incoming mass of the last type without raising its second mass. The middle type remains a two-step route to every omitted target. The early type pays for the omissions in both its first and its second neighborhoods. The interval for \(\eta\) is precisely a range where the three arithmetic deficits are simultaneously positive. The balance identity \(\sum_i x_i(l_i-d_i)=0\) still holds by exchanging the endpoints in the arc sum. The example may depend on \(t\).

**PROVED — Twin transfer and components.** Replace a vertex of integer mass \(w\) by \(w\) independent twins, and each arc by a complete forward join. First and incoming sets are exactly the corresponding unions of fibers. A two-step return to the starting fiber would require opposite quotient arcs. Thus strict second sets also lift exactly. Strong connectivity in the nontrivial case follows by lifting paths and, for two clones in one fiber, a positive-length closed walk. A directed triangle projects to a directed triangle. A square cycle projects to a closed square walk whose log sum is the sum of the log sums of directed simple cycles, by repeatedly splitting at repeated vertices. Conversely any simple cycle lifts. Together with continuity of the finitely many row or simple-cycle products, this proves the universal unweighted/weighted equivalences at each fixed \(t\).

For arbitrary graphs a terminal strongly connected component has no outgoing arc, so first and second sets there are unchanged by restriction. Incoming mass can only increase when the other vertices are restored. A singleton terminal component is a sink and settles the unnormalized vertex assertion. For the cycle assertion the terminal-component reduction applies to sinkless graphs. An acyclic graph may have no cycle at all, and scores with zero denominators are undefined. A single strongly connected vertex has the same caveat. A concrete non-strong sinkless failure results by multiplying the masses of §1 by 50 and adjoining a source of mass one with sole arc to \(E_0\). At the source \(l=0,d>0\). At \(E_0\) the product deficit becomes \(50^2\cdot36-50\cdot43>0\). Other old rows do not change except for scaling. No square cycle uses the source.

## 3. PROVED — Direct unweighted certificates

Take four cyclic layers, each with \(m\) vertices \(0,\ldots,m-1\) in transitive order, smaller pointing to larger. Begin with complete joins to the next layer. A digit in column \(i\) and row \(j\) below specifies deletions from \(i\) to position \(m-1-j\). Index both starting at zero. Digit 1 removes the next-layer arc, digit 2 removes both that arc and the within-layer arc. All unspecified entries are zero. Repeat identically in all four layers.

~~~text
m = 10               m = 15
222211               222222111
221010               222211110
111000               221111100
                     211110000
                     111000000
~~~

The undeleted position 6 or 9 respectively is a common next-layer target and sends to the entire following layer. This proves strong connectivity. Triangle exclusion follows from the layer increments. With \(r_i\) the column sum and \(c_i\) the row sum assigned to target \(i\), one has
\[
 d_i=2m-1-i-r_i,\qquad l_i=m+i-c_i,\qquad s_i\le m+r_i .
\]
Indeed deletion can only add formerly direct targets to the old strict second set, which was the entire layer two ahead. Here equality holds because every deleted target can be reached via the undeleted middle position in the starting layer.

At \(m=10\) the list of \(d_i^2-l_i s_i\) is
\[
                 (46,4,1,40,1,4,9,4,1,10).
\]
At \(m=15\) the source counts on positions \(0,\ldots,9\) are \(9-i\), and the incoming deletions on \(10,\ldots,14\) are \(3(i-9)\). Hence \(2d_i-l_i-s_i=1\) on every row. The respective minimum outdegrees are 10 and 15, below one third of the order. Both graphs refute the two product assertions at one. The second also refutes the arithmetic assertion.

**PROVED — An exact game consequence.** Write \(A,N_2\) for the incidence matrices of \(O,S\), and \(M=2A-A^T-N_2\). On the sixty-vertex example \(M\mathbf1=\mathbf1\), hence the value \(\max_{x\in\Delta}\min_i(Mx)_i\) is at least \(1/60\). This resolves the sign question in [the earlier skew report, §11](../astra_skew_oai/astra_skew_oai_report.md) adversely. This calculation leaves open the corresponding game for \(I+3A-J\).

### 3.1. PROVED — Arbitrarily large examples near the CH threshold

For each \(r\ge1\) there is a strongly connected triangle-free orientation of order \(n=60(3r+1)\) with
\[
 \min_i d_i=n/3-5,\qquad \max_i d_i=n/3,\qquad
                 2d_i-l_i-s_i=1\quad\text{for every }i .
\]
Moreover \(g_i-s_i\le15\) everywhere, and one can saturate it by adding at most nine outgoing and fifteen incoming arcs at each vertex.

**Proof.** Substitute the sixty-vertex graph into every vertex of \(C_{3r+1}^{1,\ldots,r}\), using all arcs in each prescribed join. The quotient is strongly connected and no three steps can wrap around. Crossing triangles would project to a nonempty closed walk of length at most three, and each block is triangle-free. Each vertex gains \(60r\) in each of \(d,l,s,g\). Indeed the exterior first, second and incoming blocks lie at offsets \(1,\ldots,r\), \(r+1,\ldots,2r\) and \(2r+1,\ldots,3r\), respectively. There is no external two-step return. The original outdegrees range from 15 to 20, giving the formulas. In §3 the original gap and second counts are \(15+r_i+c_i\) and \(15+r_i\), so their difference is at most 15. Restoring the digit-table deletions costs at most nine outgoing and fifteen incoming arcs per vertex. It restores full transitive layers with complete forward joins around four layers. Every remaining internal gap is then at layer distance two in both directions. Every gap between blocks is likewise at quotient distance two in both directions. Hence the result is saturated. \(\square\)

**BARRIER.** Thus even bounding all degree deviations from \(n/3\) and the number of missed gaps per vertex by absolute constants cannot in general ensure either proposed conclusion at one. Exact saturation is a separate hypothesis.

## 4. PROVED — The dual formulations and where they fail

### 4.1. PROVED — A single law and a two-point certificate

Fix the graph and masses. Write \(a_i=\log(s_i/d_i)\), \(b_i=\log(l_i/d_i)\) in this subsection only. The following are equivalent.

1. For each \(t\ge0\), some \(a_i+t b_i\ge0\).
2. Some probability law \(\pi\) has \(\pi a\ge0\) and \(\pi b\ge0\).
3. Such a law exists on at most two vertices.

Indeed if the compact convex hull of the points \((a_i,b_i)\) misses the closed nonnegative quadrant, a closest pair exists by compactness and restricting the quadrant to a sufficiently large ball. The vector from the hull point to the quadrant point separates strictly, by differentiating squared distance on segments from those points. Its coordinates are nonnegative by unboundedness of the quadrant, and the separating linear form has strictly negative maximum on the hull since its minimum on the quadrant is zero. If its first coefficient is zero, perturb that coefficient slightly upward, retaining strictness by finiteness. Normalize the first coefficient to one to refute 1. This proves \(1\Rightarrow2\). For \(2\Rightarrow3\), if the hull is two-dimensional, move a feasible point in direction \((1,1)\) until it reaches the boundary. An edge or vertex suffices. Smaller-dimensional hulls are segments or points. Finally averaging proves \(3\Rightarrow1\).

Absent a single good vertex for both coordinates, a feasible segment must have endpoints \(u,v\) with \(b_u>0>a_u\) and \(a_v>0>b_v\). Solving the two inequalities for the mixing weight gives \(b_u a_v\ge(-a_u)(-b_v)\). For the graph of §1, \(a_i+b_i<0\) for every \(i\). The normal \((1,1)\) is an explicit strict separator. No probability law \(\pi\) can satisfy the joint test for those masses.

### 4.2. PROVED — Potential, walks, and row reweighting

For positive ratios \(R_i\), every directed simple cycle in \(H\) has product strictly below one if and only if
\[
                  R_i\psi_j<\psi_i\qquad(j\in H_i)
                  \tag{1}
\]
for some \(\psi>0\). Multiplication proves one direction. For the converse add a small \(\epsilon>0\) to every edge cost \(\log R_i\), keeping all simple-cycle sums negative by finiteness. The maximum cost \(h_i\) of a walk starting at \(i\), allowing length zero, is finite and attained because removing a cycle increases the cost. Prepending one edge gives \(h_i\ge\log R_i+\epsilon+h_j\). Take \(\psi_i=\exp h_i\).

A stationary walk with nonnegative log average exists exactly when a nonnegative log cycle exists. A cycle gives a deterministic walk with uniform stationary law on it. Conversely the edge masses \(\pi_iP_{ij}\) have equal incoming and outgoing marginals. Follow positive edges to a cycle and subtract the minimum edge mass along it. This preserves balance, deletes at least one positive edge, and iterates to a finite cycle decomposition. Thus some cycle has nonnegative sum if the total is nonnegative.

**BARRIER.** In §1 take \(\psi=\mathbf1\). Summing (1) with weights \(x_j\) first on \(S_i\), then on \(O_i\), at \(t=1\) gives
\[
 \sum_{j\in S_i}x_j\psi_j<\psi_i d_i^2/l_i,\qquad
 \sum_{j\in O_i}x_j\psi_j<\psi_i d_i^3/(l_i s_i).
\]
Both inequalities hold in the example. For **every** real \(\gamma\), the law proportional to \(x_i\psi_i^\gamma\) is unchanged. The second-neighborhood theorem can return \(E\) or \(L\). For example on \(E\) it is consistent to have \(37\le43<37^2/31\). More generally every row-stochastic \(P\) gives
\[
                \rho(\operatorname{diag}(R(1))P)
                  \le\max_i R_i(1)=1364/1369.
\]
For any eigenpair take a largest-modulus coordinate of the eigenvector and apply the triangle inequality to its row. This obstruction even allows transitions outside the square.

### 4.3. PROVED — An exact entropy identity on the square

Let \(P\) be any walk supported on \(H\), with stationary law \(\pi\), and let \(T_{ji}=\pi_iP_{ij}/\pi_j\) on positive-mass states. Put \(h_i=x(H_i)\), \(m_j=x(\{i:j\in H_i\})\) and use the two reference laws
\[
 U_{ij}=\mathbf1_{j\in H_i} x_j/h_i,\qquad
 V_{ji}=\mathbf1_{j\in H_i} x_i/m_j .
\]
Write \({\cal D}_f=\sum_i\pi_i D(P_i\Vert U_i)\) and
\({\cal D}_r=\sum_j\pi_j D(T_j\Vert V_j)\), omitting zero masses. Here \(D(p\Vert q)=\sum_{p_i>0}p_i\log(p_i/q_i)\ge0\) by \(-\log z\ge1-z\). Expanding the difference of divergences, the logarithm on an edge is
\(\log(\pi_i/x_i)-\log(\pi_j/x_j)+\log m_j-\log h_i\).
The first two terms cancel in stationary average. Consequently
\[
 \boxed{\displaystyle
 \sum_i\pi_i\log R_i(t)
 =t({\cal D}_r-{\cal D}_f)
 +t\sum_i\pi_i\log\frac{l_i h_i}{d_i m_i}
 +\sum_{ij}\pi_iP_{ij}\log\frac{s_i}{d_j}.}                    \tag{2}
\]
The last term uses stationarity once more. All equalities also hold with any support relation of positive in- and out-masses replacing \(H\) in the reference laws and in \(h,m\). In particular, for \(O\) and \(P_{ij}=\mathbf1_{i\to j}x_j/d_i\), both the forward divergence and the middle correction vanish. This recovers [§9, equation (15)](../astra_skew_oai/astra_skew_oai_report.md).

If there is no transitive triple, \(O_j\subseteq S_i\) along every arc, so (2) for the latter walk is nonnegative at every \(t\ge0\). A stationary law exists by taking a convergent subsequence of Cesàro averages, whose difference from their one-step shifts tends to zero. Cycle decomposition proves B even on the original arcs for this class. Directed triangles are allowed. For the graph of §1 the entire right side of (2) is strictly negative for every walk at one.

### 4.4. PROVED — Triangle-free multipartite tournaments

Every nontrivial strongly connected triangle-free orientation of a complete multipartite graph is bipartite. Thus both leads hold for it with arbitrary positive weights at every \(t\ge0\), by §4.3 since a bipartite graph has no transitive triple.

**Proof.** A shortest directed cycle is chordless, since either orientation of a chord shortens it. Its length is at least four. In a complete multipartite graph a chordless cycle of length at least four alternates between two parts and has length four. Indeed at length at least five a vertex would be nonadjacent to two consecutive vertices, which would force them into the same part. Let \(W\) be an inclusion-maximal strongly connected set using just the two parts of this four-cycle and containing its vertices.

Every exterior vertex with an incoming arc from \(W\) has no arc back to \(W\). For a vertex in the two parts this follows by maximality. A vertex in another part is adjacent to all of \(W\), and a path in \(W\) from a vertex it beats to one beating it would give a directed triangle at the first transition. Write \(U\) for the exterior vertices receiving an arc from \(W\). If \(u\in U\) sends to an exterior \(v\notin U\), then every core vertex adjacent to both would yield a triangle \(w\to u\to v\to w\). Such a common neighbor in \(W\) exists unless \(u,v\) are in the two distinct parts used by \(W\). In that exceptional case \(W\cup\{u,v\}\) is strongly connected, since \(v\) beats every vertex of \(W\) in the other part. This also contradicts maximality. Thus \(U\) has no exit. Strong connectivity forces \(U=\varnothing\), then \(W=V\). \(\square\)

## 5. PROVED — Why whole-block substitutions can hide the obstruction

Let \(F_t(l,s)=l^{t/(1+t)}s^{1/(1+t)}\) for \(t>0\), and \(F_0(l,s)=s\). This function is superadditive on nonnegative pairs. To see this when both coordinate totals are positive, divide the summands by their coordinate totals, apply weighted AM–GM to each normalized pair and sum. Zero totals and \(t=0\) are immediate.

Replace each vertex of an oriented quotient by an arbitrary nonempty oriented block, using complete forward joins on quotient arcs and no other external arcs. At a vertex in block \(i\) the triple \((d,l,s)\) is the sum of its internal triple and the quotient triple \((D_i,L_i,S_i^*)\) evaluated at the block masses. A two-step path using external arcs cannot return to the starting block. A mixed internal and external path lands in a direct target block. Thus the strict second set is the disjoint union of the internal strict second set and the blocks at quotient distance two. First and incoming sets split directly. Choosing a good quotient vertex and a good vertex of that block, superadditivity proves A for the substitution whenever it holds for the factors at this exponent. In particular a least-order weighted failure of A at a fixed exponent has no nontrivial proper homogeneous block, since one could contract it and apply the result to both smaller graphs, using the terminal-component reduction.

**Theorem.** In \(C_n^{1,\ldots,k}\), with cyclic steps \(1,\ldots,k\) and \(2k<n\), replace each vertex independently by an acyclic graph or a regular tournament. With arbitrary positive vertex weights, the resulting graph satisfies B for every \(t\ge0\). Regularity here refers to the unweighted internal tournament.

**Proof.** On the quotient,
\(S_i^*=D_{i+k}\) and \(L_i=D_{i-k-1}\), with indices cyclic. The step-one Hamiltonian cycle therefore has product one for every \(t\).

In a regular tournament every incoming vertex is a strict second neighbor. Otherwise that vertex beats the given vertex and all its successors, contrary to equal outdegrees. Thus internally \(s_u=l_u\) with any masses. We first prove that for a regular tournament of order at least three and any \(h\ge0\), there are distinct \(u,v\) with
\[
                 (h+l_u)(h+l_v)\ge(h+d_u)(h+d_v).              \tag{3}
\]
Choose \(v\) with \(a=l_v\ge b=d_v\) by equality of the mass-weighted sums. Let \(c=x_v\), \(M\) the block mass. The sum over \(u\ne v\) of the left side minus right side of (3), weighted by \(x_u\), is
\[
 (a-b)\left(\sum_{u\ne v}x_u d_u-ca+h(M-2c)\right).
\]
This follows by substituting \(\sum_{u\ne v}x_u(l_u-d_u)=-c(a-b)\). If \(c\le M/2\) the bracket is nonnegative, since the sum counts at least the arcs into \(v\). If \(c>M/2\), any successor \(u\) of \(v\) has \(l_u\ge c>d_u\). This proves (3).

Call a quotient block good when \(F_t(L_i,S_i^*)\ge D_i\). If any good block is a nonsingleton regular tournament, apply (3) with \(h=D_i\). Superadditivity gives
\[
 F_t(L_i+l_u,S_i^*+s_u)\ge D_i+l_u.
\]
The two vertices of (3) form a square two-cycle, and multiplication proves the result. Otherwise choose a sink in every acyclic block, including singleton blocks. Its full ratio is at least the quotient ratio. In each remaining regular block the quotient is bad. Choose \(u\) with \(l_u\ge d_u\) internally. Writing \(B=F_t(L_i,S_i^*)<D_i\), the full \(F_t/d\) at \(u\) is at least
\((B+d_u)/(D_i+d_u)\ge B/D_i\).
Raising to \(1+t\) compares the ratios. The selected representatives lift the quotient Hamiltonian cycle, proving the theorem. \(\square\)

**BARRIER.** The omission \(E_a\not\to L_{a+1}\) in §1 breaks the complete join. Varying the block sizes or taking weight ratios as large as desired while preserving complete joins in the theorem cannot reveal this failure.

## 6. PROVED — Failure near an exactly balanced law

There is even a **fixed** triangle-free graph on 28 vertices with positive laws violating both geometric assertions for all sufficiently large \(t\), where the law is allowed to depend on \(t\) and tends to the uniform law.

Use four layers of seven transitive positions \(0,\ldots,6\), with complete joins to the next layer. For every \(j-i>3\) omit both the internal arc and the next-layer arc from position \(i\) to \(j\). The middle position 3 ensures strong connectivity and supplies two-step paths to the omitted targets. With unit masses the lists in a layer are
\[
 d=l=(7,8,9,10,9,8,7),\qquad s=(13,11,9,7,7,7,7).
\]
They follow by subtracting \(2(3-i)_+\) outgoing and \(2(i-3)_+\) incoming arcs from the original counts. In particular \(\sum s_i=61>58=\sum d_i\), but
\[
          \prod_i s_i^{d_i}<\prod_i d_i^{d_i}.
\]
This last integer inequality reduces to
\(13^7 11^8 7^{34}<7^{14}8^{16}9^9 10^{10}\)
by cancelling \(9^9\) on both sides. The lab compares these integers directly.

Give each layer the same mass vector \(y\). Then \(d(y)-l(y)=Uy\), where \(U\) is the skew adjacency of \(C_7^{1,2,3}\). Indeed the complete external joins cancel before deletion and a far pair changes a \(+1\) into a \(-1\). Its kernel consists of constants. Adjacent subtraction in \(Uz=0\) gives \(2z_{i+4}=z_i+z_{i+1}\), so a maximum propagates by subtracting 4 cyclically. By skew symmetry and rank the image is precisely the zero-sum space. With \(c_i=d_i\log(s_i/d_i)\) and \(\bar c=\sum_i c_i/7<0\), solve \(Uz=c-\bar c\mathbf1\). Take \(y=\mathbf1+z/t\), positive for large \(t\). Differentiability of \(\log\) at positive arguments gives
\[
 \log R_i(t;y)\longrightarrow
 \log(s_i/d_i)-(Uz)_i/d_i=\bar c/d_i<0 .
\]
There are only seven rows to control. This proves the assertion and explains why exact balance at the limiting law does not give uniform control for large finite exponents.

## 7. PROVED — The zero endpoint, a simultaneous expansion law, and deletion

### 7.1. PROVED — Expansion from the vendored theorem

The external mathematical input used here is the [finite second-neighborhood theorem in Main.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Main.lean), with [the definitions in Model.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Model.lean). It states that every nonempty finite oriented graph has a vertex with at least as many strict second as first neighbors. Its weighted version follows from §2. The following argument uses that theorem only in unweighted form.

Write \(I(T)=\bigcup_{j\in T}I_j\). There exists **one** probability law \(p\), possibly with zeros, such that
\[
          p(I(T)\setminus T)\ \ge\ p(T)
          \qquad\text{for every }k\text{ and every }T\subseteq I_k.       \tag{4}
\]
To prove this, form the column vectors
\(v_{k,T}=\mathbf1_{I(T)\setminus T}-\mathbf1_T\).
If their convex hull is disjoint from the open strictly negative orthant, finite-dimensional convex separation gives a nonzero functional bounded above on that orthant and bounded below on the hull by the same separating level. Its coefficients must be nonnegative, and the supremum on the orthant is zero. Normalization proves (4).

Otherwise there is a strictly negative convex combination, hence by approximation and scaling a strictly negative sum with nonnegative integer multiplicities \(m_{k,T}\). Make \(m_{k,T}\) vertices of type \((k,T)\). Draw an arc from any \((i,U)\) to any \((k,T)\) exactly when \(i\in T\). Arcs project to original arcs, so the new nonempty graph is oriented. The first count at a copy of \(i\) is \(\sum_{k,T:i\in T}m_{k,T}\). A strict second copy of type \((k,T)\) requires \(i\notin T\) and \(i\to j\) for some \(j\in T\). Consequently second minus first is at most the \(i\)-th entry of the strictly negative sum. Missing intermediate types can only improve this upper bound. This contradicts the finite theorem and proves (4).

### 7.2. PROVED — A cycle at zero under an incoming-neighborhood hypothesis

Suppose that for every \(k\), whenever two vertices in \(D[I_k]\) are connected by a directed path there, they are connected there by a path of length at most \(b\), where \(b\ge1\) is an integer. For every positive law on a nontrivial strongly connected \(D\) there is a directed cycle in the graph of distances \(1,\ldots,b+1\) with \(\prod_{i\in C}s_i/d_i\ge1\). In particular **B at zero holds in the square when every \(D[I_k]\) is transitively closed**. For a transitive relation the latter path condition follows by successively shortening a path.

**Proof.** For \(T\subseteq I_k\) let \(U\) be its ancestors in \(D[I_k]\), including \(T\). Every \(i\in I(U)\setminus U\) is outside \(I_k\) by ancestor closure. It reaches \(k\) in exactly two steps and reaches \(T\) in one to \(b+1\) steps. A vertex outside \(I_k\) pointing to an element of \(I_k\) cannot itself be \(k\), by orientation. Write \(H_i^{(b+1)}\) for the vertices at those positive distances. By (4),
\[
 p\big(\{i:k\in S_i,\ H_i^{(b+1)}\cap T\ne\varnothing\}\big)
 \ \ge\ p(I(U)\setminus U)\ \ge\ p(U)\ \ge\ p(T).
\]
Take \(T=\{j\in I_k:\psi_j>r\}\) and integrate over \(r\ge0\) for any \(\psi>0\). These are finite step functions. On the left, bounding the maximum over \(I_k\cap H_i^{(b+1)}\) by the unrestricted maximum over \(H_i^{(b+1)}\), then multiplying by \(x_k\) and summing over \(k\), gives
\[
     \sum_i p_i s_i \max_{j\in H_i^{(b+1)}}\psi_j
                \ \ge\ \sum_i p_i d_i\psi_i .
\]
This rules out (1) on the indicated relation at \(t=0\). The potential proof of §4 works on any of these relations. \(\square\)

Another sufficient hypothesis at zero is that every \(D[O_i]\) has a sink \(j(i)\). Then \(O_{j(i)}\subseteq S_i\). Iterating \(i\mapsto j(i)\) gives a directed cycle on the original arcs, and \(s_i\ge d_{j(i)}\) telescopes multiplicatively. This includes the construction of §1, where the last-type cycle has product one at zero.

**OPEN.** For general \(D[I_k]\), ancestors can be deeper. To use this proof in the square it suffices to produce a law \(p\) satisfying
\[
 p\big(\{i:k\in S_i,\ H_i\cap T\ne\varnothing\}\big)\ge p(T)
           \qquad(T\subseteq I_k)
\]
simultaneously. Equation (4) with the full ancestor set gives paths without the requisite two-step bound.

### 7.3. PROVED — Exact loss under pruning the outgoing arcs

The source chain inspected for the zero case is [Reduction.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Reduction.lean), [Deletion.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Deletion.lean), [SubsetDeficit.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/SubsetDeficit.lean), [Pruning.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Pruning.lean) and [ExtremalContradiction.lean](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/ExtremalContradiction.lean). The first part turns arc minimality into a strict subset deficit and uses a transitive blowup. The last part prunes incompatible pairs, retaining the diagonal, and contradicts maximality of the sum of the two retained sizes and the uncovered count. The following computations identify what changes in the initial deletion step. No new Lean verification is asserted.

Fix \(t>0\) and choose an order-minimal, then arc-minimal, weighted failure of A, minimizing either among all oriented graphs or among triangle-free ones. Such a graph exists by §2. For every strictly failing positive mass vector on this graph, every \(i\), and every proper \(T\subsetneq O_i\), one has
\[
                   x(T)^{1+t}\le l_i^t x(N^+(T)\setminus T).       \tag{5}
\]
Indeed delete just the outgoing arcs from \(i\) to \(O_i\setminus T\). Every other first set is unchanged and its incoming and strict second sets only shrink. Hence a good vertex, which must exist by minimality and the component reduction, must be \(i\). The outgoing relation on \(T\) has not changed. This proves (5). By continuity it also holds on the closure of the strict witness set. In particular \(O_j\subsetneq O_i\) implies \(l_j<l_i\), by comparing (5) with strict failure at \(j\).

At one, write \(\Delta=d^2-ls>0\) for a row. If an arbitrary deletion removes first mass \(q\), incoming mass \(h\) and signed second mass \(L=s-s'\), then
\[
       (d-q)^2-(l-h)(s-L)=\Delta-2dq+q^2+hs+(l-h)L .
\]
A row that becomes good in a balanced deletion \(h=q<l\) must therefore satisfy
\[
               L\le q-\frac{(l-q)\Delta+q(d-l)^2}{l(l-q)}.
\]
This follows by substituting \(s=(d^2-\Delta)/l\) and collecting terms. If \(h=l\), goodness requires \(d=q\). For a one-tail deletion \(h=0\) the actual upper bound is \(L\le(2dq-q^2-\Delta)/l\), with no general unit coefficient on \(q\).

**BARRIER.** Even the full collection of (5) and the balanced inequalities forced by minimality is consistent with strict product failure, by choosing the indicated minimum from the nonempty family. The original extremal contradiction cannot follow from these valid necessary conditions alone.

## 8. PROVED — What remains available for the triangle problem

### 8.1. PROVED — The gap term and a rigidity consequence

On a triangle-free orientation \(S_i\subseteq G_i\). A maximal triangle-free completion can be obtained by adding legal arcs until none remains. At saturation every gap \(i,j\) has a two-step path in each direction, since otherwise one could add the reverse of a missing path. Hence \(S_i=G_i\) at saturation. Exactly
\[
          K_i=2d_i-l_i-g_i=M_i(1)-(g_i-s_i),\qquad
          4(d_i^2-l_i g_i)=K_i(2d_i+l_i+g_i)+(l_i-g_i)^2.       \tag{6}
\]
The first identity uses the partition of \(V\), the second is a difference of squares. A row \(d_i^2\le l_i g_i\) forces \(K_i\le0\). Proving the product claim **only at saturation** would suffice for weighted CH, because \(K_i\) is nondecreasing when arcs are added at fixed weights. At unit weights \(K_i\le0\) gives \(3d_i\le n-1\). Loops and opposite pairs already give shorter cycles in the unrestricted digraph problem.

For completeness, if every \(K_i>0\) under a positive law, approximate \(Lx_i\) by positive integers \(m_i\equiv1\bmod3\) with bounded error as \(L\to\infty\). Substitute the steps \(1,\ldots,(m_i-1)/3\) on a cycle of order \(m_i\) inside block \(i\) and use complete joins. No internal triangle can wrap, and a crossing triangle would project to a closed walk of length at most three with an arc. The new outdegree multiplied by three is \(m_i-1+3\sum_{j\in O_i}m_j\), strictly greater than the new order for all large \(L\). Thus the weighted and literal problems are equivalent.

**PROVED — Rigidity test.** Let a triangle-free graph have positive vectors \(x,p\) with
\[
                Bx=B^Tp=\mathbf1,\quad
                \mathbf1^Tx=\mathbf1^Tp=1,\quad B=I+3A .
\]
If \(l_i\ne d_i\) anywhere at \(x\), there are arbitrarily close positive probability laws with \(d_i^2>l_i g_i\) **everywhere**. This also refutes the saturated product at a nearby law if the given graph is saturated.

**Proof.** At \(x\) one has \(K=0\) and \(d_i^2-l_i g_i=(l_i-d_i)^2\) by (6). If every row is already strict there is nothing to perturb. Otherwise choose \(v_i=1\) on all balanced rows, and a single negative constant on all unbalanced rows making \(p^Tv=0\), possible since both sets have positive \(p\)-mass. The integer matrix \(B\) is invertible since its determinant is 1 modulo 3. Set \(z=B^{-1}v\). Then \(\mathbf1^Tz=p^TBz=0\). For sufficiently small \(\epsilon>0\), \(x+\epsilon z\) is positive, its \(K\) equals \(\epsilon v\), and the previously strict rows remain strict by continuity. The previously balanced rows are now strict by (6). \(\square\)

This identifies a necessary balance conclusion for a universal gap-product proof. The test by itself supplies no unbalanced tight graph.

### 8.2. PROVED — Local validity near regular triangle-free cores

**Theorem.** Let \(J\) be a fixed triangle-free oriented graph of order \(n=3k+1\), \(k\ge1\), with all in- and outdegrees \(k\). Assume deleting fewer than \(k\) vertices leaves it strongly connected. There is a constant \(\eta_J>0\) with the following property. Let any triangle-free orientation contain \(J\) as an induced subgraph. Normalize the mass on \(J\) to one and write
\[
 \epsilon=x(V\setminus J),\qquad
 \theta=\max_{i\in J}|x_i-1/n|,\qquad \eta=\epsilon+\theta.
\]
If \(\eta<\eta_J\), some vertex satisfies \(d_i^2\le l_i g_i\). The threshold does not depend on the number of exterior vertices. This includes \(J=C_{3k+1}^{1,\ldots,k}\), since after deleting fewer than \(k\) vertices consecutive survivors in cyclic order are at forward distance at most \(k\).

**Proof.** Suppose all \(d_i^2>l_i g_i\), so all \(d_i>0\). Throughout the proof quantities required to be sufficiently small depend only on \(J\). For an exterior \(v\), put \(P=O_v\cap J,\ Q=I_v\cap J\). If both sets are nonempty, no arc goes from \(P\) to \(Q\), since that would make a triangle through \(v\). The core gaps separate the two sets, so there are at least \(k\) such gaps. If \(|Q|\ge k+1\), then \(|P|\le k\). At uniform core weights and zero exterior mass this would give
\(l_v g_v-d_v^2\ge k/n^2\).
The gap persists for small \(\eta\), since each of the three masses changes by at most \(n\theta+\epsilon\). This contradicts the assumed strict failure. If \(P\) is empty and \(Q\) is a nonempty proper subset, at least one incoming vertex and one gap in the core give \(l_v g_v\ge(1/n-\theta)^2\), whereas \(d_v\le\epsilon\). Thus all exterior vertices have \(|Q|\le k\) except possibly those in
\[
 B_0=\{v:P=\varnothing,\ Q=J\}.
\]
Write \(C_0=\{v:P=Q=\varnothing\}\). For \(v\in B_0\) we have \(g_v<d_v^2\) since \(l_v\ge1\). For \(c\in C_0\) we have \(l_c<d_c^2\) since \(g_c\ge1\). Also \(O_v\subseteq B_0\cup C_0\) for \(v\in B_0\). Indeed every successor has no outgoing arc to \(J\) by triangle exclusion, and the proper nonempty \(Q\) case was excluded.

We claim that \(x(B_0)\le100\epsilon^2\) for \(\epsilon\le10^{-3}\). Set
\(b(r)=x(\{u\in B_0:d_u\le r\})\).
Induct on positive attained values \(r=d_v\) in \(B_0\) to prove \(b(r)\le100r^2\). In the induction step \(b(t)\le100t^2\) for all \(0\le t<r\), by constancy between attained values. Let \(T=O_v,\ U=T\cap B_0,\ W=T\cap C_0\) and \(u=x(U)\). For every \(j\in T\), \(O_j\subseteq T\cup G_v\) by triangle exclusion, so \(d_j\le r+r^2\). In particular \(l_c<2r^2\) on \(W\). Count the weighted arcs leaving \(U\). Their heads in \(U\) contribute at most \(u^2/2\) by orientation, those in \(W\) at most \(2r^2 x(W)\), and those in \(G_v\) at most \(r^2u\). Consequently
\[
 ru-\frac{100}3r^3
 \le ru-\int_0^r b(t)\,dt
 \le\sum_{j\in U}x_j d_j
 \le u^2/2+3r^3.
\]
The middle inequality follows by integrating the weighted count of \(j\in U\) with \(d_j\le t\), which bounds the sum of their shortfalls below \(r\). Since \(u\le r\), this gives \(u\le73r^2\), whence \(x(W)\ge0.9r\). A member of \(W\) receives from \(v\), so \(x_v\le2r^2\).

For each \(j\in B_0\cap I_v\) with \(d_j\le r\), every member of \(W\) is an out-neighbor or a gap of \(j\), by the path through \(v\). Thus \(x(O_j\cap W)\ge x(W)-r^2\). Counting arcs into \(W\) bounds the total mass of these \(j\)'s by
\(2r^2 x(W)/(x(W)-r^2)\le3r^2\).
Partitioning by \(O_v,I_v,G_v,\{v\}\) now gives \(b(r)\le(73+3+1+2)r^2<100r^2\). This proves the induction. Every \(d_v\) in \(B_0\) is at most \(\epsilon\), proving the claim.

The sum of the \(K_i\)'s over the core is therefore
\[
 \sum_{i\in J}K_i
 =\sum_{v\notin J}(3|I_v\cap J|-n)x_v
 \le-\epsilon+3(n-k)x(B_0)\le-\epsilon/2                       \tag{7}
\]
for sufficiently small \(\epsilon\). The equality uses regularity and core mass one. On the core \(l_i=g_i=k/n\) at the limiting law, so \(|l_i-g_i|\le2(n\theta+\epsilon)\). Also \(2d_i+l_i+g_i\) is bounded below by a positive constant depending only on \(J\). Equation (6) and strict failure give \(K_i\ge-C_J\eta^2\) for some fixed \(C_J\). Equation (7) then gives \(\epsilon\le 2n C_J\eta^2\) and \(K_i\le(n-1)C_J\eta^2\) on the core. Finally
\[
 (I+3A_J)(x|_J-\mathbf1/n)
       =K|_J+\epsilon\mathbf1-3\big(x(O_i\setminus J)\big)_{i\in J}.
\]
The fixed matrix on the left is invertible modulo 3 and hence over the reals. Multiplication by its inverse bounds \(\theta\) by a constant times \(\eta^2\). We obtain \(\eta\le C'_J\eta^2\), impossible for sufficiently small positive \(\eta\). At zero the core rows are equalities. This completes the proof. \(\square\)

**PROVED — A simpler explicit region for CH itself.** Under the same core assumptions it suffices that
\[
                     k(1/n+\theta)+\epsilon\le1/3 .
\]
Indeed if every \(K_i>0\), then every exterior \(v\) satisfies \(d_v>(1+\epsilon-x_v)/3\ge1/3\), hence \(|P|\ge k+1\). The separation argument gives \(|Q|\le k\), even if \(Q\) is empty. The sum in (7) is then at most \(-\epsilon\), a contradiction. For an empty exterior the sum is zero, also impossible.

**OPEN.** These neighborhoods of regular cores do not cover arbitrary triangle-free weighted graphs by any argument given here. Neither the local theorem nor the rigidity test establishes the universal saturated product statement.

## 9. PROVED — Reproducible finite audit

The [verification lab](astra_geom_lab.py) uses integer arithmetic and rational numbers from the Python standard library. Run from the repository root with

~~~bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error research/dag_ch/astra_geom_skew_oai/astra_geom_lab.py
~~~

The lab builds outgoing sets, verifies orientation and reachability in both directions, computes second sets by unions and differences, tests directed triangles by \(S_i\cap I_i\), and compares integer products. For \(t=p/q\) it tests \(l_i^p s_i^q\) against \(d_i^{p+q}\). All cycle certificates check the directed incidences including the closing edge.

**PROVED — Explicit checks.** The run completed with exit code 0 and warnings promoted to errors. The direct examples in §§1–3, including the nine- and twenty-vertex variants, twin blowups, the non-strong cases, and the balanced example in §6 passed. The near-threshold lifts of §3.1 were checked at orders 240, 420 and 600, including their saturated completions. The family in §2 was checked with both layer counts at \(t=1/100,1/2,1,2,5/2,5,10,37\). For comparison the lab also checks the following alternative constructions.

* Use seven layers with joins of lengths one and two, retaining the internal transitive order. Omit just the external \(E\to L\) joins with masses \(23,22,11\). The three product deficits are \(121,9,112\). Using the digit tables of §3 with digit 2 deleting the two external offsets gives unit examples of orders 70 and 105. Their minimum product deficits are 1 and 30, respectively. At order 105 every arithmetic deficit is 1.
* With masses \(13,25,7\), use either §2 at \(k=2\), or ten layers with full internal transitive order and omissions \(E\to L\) on the three external offsets \(1,2,3\). All arithmetic deficits are 1 in both cases.
* An initial larger construction used seven transitive layers \(E_0,\ldots,E_{m-1},L_0,\ldots,L_{m-1}\) of respective per-vertex masses 27 and 13. Omit the two external offsets \(E_i\to L_j\) whenever \(j\ge i\). Counting the deleted heads and tails as in §3 gives \((d,l,s_{\rm upper})=(94m-27-i,80m+27i,106m-26i)\) and \((93m-13(i+1),107m-41i-54,80m)\). The lab checks the resulting polynomial lower bounds for \(m=300\), with minima 414954 and 8580769. It does not expand this large graph. A balanced alternative to §6 uses seven layers, fifteen positions, and the same two external deletions for \(j-i>7\). The layer sums of \(s,d\) are 506 and 499 and the degree-weighted log sum is negative, checked by integer products.

**PROVED — Recorded cases and their quantifiers.** I inspected the [consolidated dossier](../colab_proof_dossier/PROOF_DISCOVERY_DOSSIER.md) and the lab reads [v1](../colab_proof_dossier/dossier_data.json), [v2](../colab_proof_dossier/dossier_v2_data.json), [v3](../colab_proof_dossier/dossier_v3_data.json), [v4](../colab_proof_dossier/dossier_v4_data.json) and [v5](../colab_proof_dossier/dossier_v5_data.json). It parses stored decimal weights as exact fractions and clears denominators. It checks the recorded counts of 60 and 86 workers in v2 and v3, and 28 and 24 square-cycle workers in v4 and v5. The following finite checks concern the saved lists and decimal weights. The intermediate GPU iterates and the unrounded search history are not reconstructed.

For a simple square cycle \(C\) set \(a(C)=\prod_C s_i/d_i,\ b(C)=\prod_C l_i/d_i\). A single certificate has both products at least one. A two-cycle certificate consists of *two possibly different cycles* \(C,D\) and positive integers \(r,s\) with
\(a(C)^r a(D)^s\ge1,\ b(C)^r b(D)^s\ge1\).
For each \(t\ge0\) at least one of the two cycles then works, by multiplying the first inequality by the \(t\)-th power of the second. The search only needs simple cycles of lengths two through six and small multipliers on these inputs. Exhaustion without a certificate would raise an error. The counts describe the certificates returned. No minimality claim is made.

| Input collection | Graph–law instances | One cycle | Two cycles |
|---|---:|---:|---:|
| Saved dossier pairs | 111 | 93 | 18 |
| All strongly connected labeled orientations of \(K_{2,2,2}\), three laws each | 5586 | 5584 | 2 |
| Additional strongly connected multipartite samples, two laws each | 256 | 253 | 3 |

The saved pairs comprise one v1 weighted irregular case, two v2 geometric records, two v3 six-vertex records, six v3 extrema, all 28 v4 square records, and all 72 v5 records. This tests their square certificates without re-running the failed original-arc or overlap conjectures. The multipartite enumeration tries all \(2^{12}\) orientations with fixed parts. The three laws are all ones, \((1,10^6,2,10^4,5,997)\), and \((10^6,1,1,1,1,1)\). Additional part sizes are \((3,5),(3,4,6),(1,3,4,5),(2,2,3,5,7)\), with 32 accepted orientations each, seed 198611, and one unit and one million-to-one law. The bipartite cases are triangle-free.

**PROVED — Asymmetric substitutions.** The lab constructs 80 graph–law instances on \(C_3,C_4,C_5,C_7^{1,2}\) using initial segments of block sizes \(3,9,51,5,11,7,31\). The four choices are transitive, regular tournament, mixed, and independent. Directed triangle reversals preserve each internal regular degree by removing and adding one outgoing edge at each affected vertex. One unit and four million-to-one laws are used per graph. For each of \(0,1/100,1/2,1,2,10,100\), the lab constructs and verifies a square cycle as in §5, giving 560 checks. The all-real result for these substitutions comes from the proof in §5.

**OPEN.** The case of arbitrary weighted multipartite tournaments with directed triangles remains unsettled here. The principal universal positive-exponent targets already fail within the triangle-free class. The remaining CH question is whether every triangle-free graph and positive law admit a row with \(K_i\le0\).
