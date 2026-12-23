# Saturation, two opposing Hall deficits, and the unrestricted directed triangle problem

**OPEN — Goal 2.** I do not have a proof of unrestricted CH(3). In particular, I have no proof that the two deficits in Theorem 1 cannot coexist. I found no counterexample to CH(3), saturated gap-product, or tight-balance rigidity.

**PROVED — Main reductions.** A strict failure forces a root with *both* kinds of Hall deficiency in the same two-step incidence graph. In an integral lift one side contains an induced subgraph of minimum outdegree at least half the global closed-degree excess. Its external boundary has a strict family of cut inequalities. Separately, a strict failure would produce saturated, positive bilateral equalizers with a macroscopic gap at **every** indegree, even at exactly \(n=3d+2\) and for **every sufficiently large** \(d\). The latter reduction also works at \(n=3d+1\). Consequently even a subsequential, rate-free variance result in the former regime would suffice.

**PROVED — Finite result.** On the leading prime graph in the Phase 4 archive, six incoming cuts and a matching primal solution prove the directed Coffee Drop bound with strict room on the entire rising interval. The graph game in general fails concavity, already on another prime in the same archive.

**PROVED — Conventions and inputs.** A label covers the statement and proof in its subsection until the next label. Graphs are finite, nonempty, loopless, oriented, and free of directed triangles. Tails index rows of \(A\). Write \(O_i,I_i,G_i\) for the out-, in- and non-neighbors, excluding the root. Set
\[
 G=J-I-A-A^T,\quad B=I+3A,\quad K=B-J,\quad L=A-A^T,
 \qquad C_t=I+(2+t)A+(1-t)A^T .
\]
Here \(J=\mathbf1\mathbf1^T\). Write \(O(W),I(W)\) for unions, \(x(W)\) for mass, and \(d_i,l_i,g_i\) for the masses of \(O_i,I_i,G_i\). A saturated graph has a two-step path in both directions across each gap. This is equivalent to maximality under legal arc additions, since an arc creates a triangle exactly when a return two-path already exists. Write \(v(M)=\max_{x\in\Delta}\min_i(Mx)_i\). A right and a left law giving constant scores certify this value by pairing against arbitrary opposing laws. The only graph theorems used as inputs are the supplied [OAI second-neighborhood and pruning results](../../../checkpoints/shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/) and their explicitly indicated weighted forms. The arguments below give the other reductions. Finite LP duality is used in its ordinary finite-dimensional form.

## 1. PROVED — Minimality and its two orientations

Suppose \(Kx>0\) with a positive probability law on a graph of least possible order. Add legal arcs until saturated. The strict witness persists. Every smaller graph satisfies the desired non-strict upper bound for **every** law, including laws with zeros by restriction to their support. Call this fact minimality. A proper terminal strong component would itself be a failure after restriction and normalization, so the graph is strongly connected.

If \(Kh\ge0\) and \(h\) has a negative coordinate, add a positive multiple of \(h\) to the witness until the first zero coordinate. The resulting vector has strictly positive scores, is nonzero and gives a smaller failure. Thus \(Kh\ge0\) implies \(h\ge0\). Applying this to both signs of a kernel vector and to inverse columns proves
\[
 H=K^{-1}\ge0,\qquad
 \delta=(\mathbf1^TH\mathbf1)^{-1}>0,\quad
 x=\delta H\mathbf1,\quad p=\delta H^T\mathbf1,\quad
 Bx=B^Tp=\lambda\mathbf1,\qquad\lambda=1+\delta .
\]
We now use these laws. Both are positive because an invertible matrix has no zero row or column. Off-diagonal entries of \(H\) are positive since the adjugate reduces modulo three to \(\operatorname{adj}(I-J)=(1-n)I+J\), by direct inversion of \(I-J\) for \(n>1\). In particular \(\Pi=\delta H\) couples \(x,p\) and \(K\Pi=\Pi K=\delta I\). The reversed graph with \(p\) also has least order.

For every nonempty proper \(U\) there is a probability \(q\) on \(U\) with \(B_U^Tq\le\mathbf1\), by minimax and minimality. At least one row therefore has internal score at most \(x(U)\). A proper module of size at least two could be replaced by one such row with the entire module mass, since all exterior contacts are identical. This preserves or improves every surviving score and gives a smaller failure. Thus the graph is prime.

**BARRIER — The singular endpoint.** At a tight equalizer \(Bx=\mathbf1\), \(Kx=0\). There is no inverse \(H\) there. The matrix \(B\) itself is always invertible since its determinant is \(1\bmod 3\). If also \(B^Tp=\mathbf1\), then \(l=d\) is equivalent to \(x=p\) by uniqueness, and it implies \(g=d\). The strict inverse argument does not prove this equality.

## 2. PROVED — A global obstruction inside one out-neighborhood

### 2.1. PROVED — Theorem 1, simultaneous deficits

This part works for **any** strictly positive law with \(Kx>0\), even before minimizing the order. Put \(\kappa_i=(Kx)_i=2d_i-l_i-g_i\). Define
\[
 X_i(S)=G_i\cap O(S),\quad Y_i(W)=G_i\cap I(W),
 \quad a_i=\max_{S\subseteq O_i}\{x(S)-x(X_i(S))\},
 \quad b_i=\max_{W\subseteq I_i}\{x(W)-x(Y_i(W))\}.
\]
Let \(e_i=a_i-d_i+g_i\) and \(b_i'=b_i-l_i+g_i\). These are the maximum deficits on the gap side of the two incidence graphs. For example
\[
 e_i=\max_{T\subseteq G_i}\{x(T)-x(O_i\cap I(T))\}.
\]
Indeed, for any \(S\) put \(T=G_i\setminus X_i(S)\). Its neighbors in \(O_i\) avoid \(S\). Conversely take \(S=O_i\setminus I(T)\). These two substitutions give both inequalities, and transposition gives the second formula. All four deficits are nonnegative.

There exists a root \(v\) with
\[
 \boxed{\quad 2a_v-b_v\ge\kappa_v,\qquad
 a_v\ge\kappa_v/2,\qquad e_v\ge b_v'/2,\qquad e_v>0 .\quad}                 \tag{1}
\]
In fact
\[
 \sum_i x_i(2a_i-b_i-\kappa_i)\ge0,\qquad
 2a_i-b_i-\kappa_i=2e_i-b_i'.                               \tag{2}
\]

**Proof.** Use the supplied weighted pruning inequality in [§7.2–7.3](../astra_skew_oai/astra_skew_oai_report.md). For clarity, its application here is as follows. Take all arcs as the transposed left seed and on the right use the arcs entering each \(i\) from a maximizing \(W_i\) for \(b_i\). Give each ordered pair mass \(x_jx_k\). A conflict is a directed four-cycle, whose diagonals must be gaps by triangle exclusion. Its second corner lies in the reverse image of the right seed, of mass at most \(\sum_i x_i x(Y_i(W_i))\). If \(u\) is the mass of uncovered first corners, the pruning deletion bound gives retained arc sets \(P,Q\) of combined mass at least \(x^TAx+\sum_i x_i b_i-u\). Their forward gap images, one transposed, are disjoint by conflict exclusion and have total mass at most \(x^TGx-u\). Subtracting image costs leaves at most \(2\sum_i x_i a_i\) by the row maxima and at least \(x^T(A-G)x+\sum_i x_i b_i\). Since \(x^T(A-G)x=x^TKx\), this proves (2). The weighted form follows also by independent integer cloning on the four axes, sampling one representative per label per axis, then continuity. An uncovered sampled corner stays uncovered upon restriction, so the expected allowance can only increase.

If some summand in (2) is positive we are done. Otherwise all vanish and \(a_i=(\kappa_i+b_i)/2>0\) at every root. By OAI some root has \(d_i\le g_i\) (the strict second set is contained in \(G_i\)). At such a root \(e_i\ge a_i>0\). This proves (1).

There is a quantitative form. Set \(u_i=d_i-g_i\) and \(h_i=\min(a_i,e_i)=a_i-(u_i)_+\). Since \(b_i\ge(2u_i-\kappa_i)_+\), (2) gives
\[
 2\sum x_i h_i\ \ge\ \sum x_i\left[\kappa_i+(2u_i-\kappa_i)_+-2(u_i)_+\right]
 \ \ge\ \sum_{u_i\le0} x_i\kappa_i>0 .                       \tag{3}
\]
The middle bracket equals \(\kappa_i\) for \(u_i\le0\), and \((\kappa_i-2u_i)_+\) otherwise. For a generic law with \(Kx>0\), the first three comparisons in (1) can be taken strict. Indeed avoid zeros of every nonzero linear form \(2[x(S)-x(X_i(S))]-[x(W)-x(Y_i(W))]-\kappa_i\). If all summands in (2) vanished, the corresponding forms at maximizing sets would vanish identically. Comparing coefficients on \(O_i,I_i,G_i\) in that order gives \(S=O_i,W=I_i,X_i(S)=Y_i(W)=G_i\). This contradicts \(a_i>0\) at an OAI root. This generic argument does not presume that an equalizer avoids those hyperplanes.

### 2.2. PROVED — The two sets and the sink obstruction

Fix a root in (1), a maximizing \(S\), and let
\[
 X=X_v(S),\quad T=G_v\setminus X,\quad E=O_v\setminus S .
\]
Then \(S,T\) are both nonempty, there is no arc \(S\to T\), and
\[
 x(S)-x(X)=a_v,\quad x(T)-x(E)=e_v,\quad E=O_v\cap I(T).
\]
The last equality follows since adding any omitted vertex with no exit to \(T\) strictly improves the maximum. If the graph is saturated, \(E\ne\varnothing\) because each \(t\in T\) has a predecessor in \(O_v\).

Return to the least-order equalizer. Every exit from \(S\) lands in \(E\cup X\), by triangle exclusion. For **every** \(j\in S\),
\[
 x_j+3x(O_j\cap S)\ \ge\ \lambda-3x(E\cup X)=x_v+3a_v.       \tag{4}
\]
Every terminal strong component \(C\) of \(S\) therefore has \(x(C)\ge x_v+3a_v\) by minimality applied inside \(C\). If it is a singleton \(j\), then \(x_j\ge x_v+3\delta/2\). Thus choosing a sink in a weighted out-neighborhood need not give a contradiction. The larger atom can pay its entire score.

For a uniform out-regular failure use counting units and write \(\Delta=1+3d-n>0\). Now every vertex of \(S\) has at least \(a_v\ge\lceil\Delta/2\rceil\) exits within \(S\), since at most \(d-a_v\) exits lie outside. Thus no sink is possible, and \(S\) contains a directed cycle of length at least four. If minimality holds on sets inside \(O_v\), each terminal component has at least \(1+3a_v\) vertices. This use of induction is legitimate on the strict integral lift of §3.1. Indeed \(O_v\) projects into one root and its successors, a proper set of the original graph by strong connectivity. For any law on any subset of these fibers, aggregate it on the quotient. Choose a positive-mass block with quotient closed score at most the total mass by minimality on the quotient support. In that block a row of positive mass has internal score at most the block mass. The following argument covers partially occupied cyclic intervals of size \(3k+1\).

Write \(D_j\) for the mass of the next \(k\) positions on that circle. The previous \(k\) and intervening \(k\) masses are each a translate of the list \(D_j\). At a minimum \(D_j\), both are at least \(D_j\), giving the desired score if \(j\) is occupied. If \(j\) is empty, moving one step backward loses the mass at \(j+k\) and gains zero. Continue backward to the first occupied position. It too is a minimum. This proves the positive-support assertion, including a one-position circle.

### 2.3. PROVED — The full cut and the assembled dual laws

Set \(\partial W=O(W)\setminus W\) and \(\sigma(W)=x(\partial W)\). For each root take a maximizing \(S_v\) as above, using \(O_v\) instead when the chosen set is empty. Inside \(S_v\) choose an inclusion-minimal minimizer \(U_v\) of \(\sigma\) over nonempty subsets. Write \(U=U_v,\ F=\partial U,\ D_v=\lambda-3x(F)\). When \(a_v>0\),
\[
 D_v\ge x_v+3a_v
\]
because \(\partial S_v\subseteq (O_v\setminus S_v)\cup X_v(S_v)\). In all cases \(D_v\ge\max_{j\in S_v}x_j\) by the singleton competitors. A proper terminal component of \(U\) would have boundary contained in \(F\), contradicting the choice. Hence \(U\) is strongly connected.

For each nonempty proper set \(U\), put \(q=q^U\) as in §1, \(r_j=1-(B_U^Tq)_j\) on \(U\). Set \(m_j=x(F\setminus O_j)\). The exact cost is
\[
 \boxed{\quad x(U)=\lambda-3x(F)+3\sum_{j\in U}q_jm_j+
                         \sum_{j\in U}x_jr_j .\quad}              \tag{5}
\]
Indeed the internal scores are \(\lambda-3x(F)+3m_j\). If \(|U|>1\), then \(x(U)>\lambda-3x(F)\). Otherwise \(B_U^Tq=\mathbf1\), so every \(q_j\ne0\) since the solution reduces to \(\mathbf1\bmod3\) with denominator prime to three. Thus all \(m_j=0\). Contract \(U\) to a vertex with exits \(F\) and with all predecessors of \(U\) outside \(U\) retained. No digon is created since every \(j\in U\) hits all of \(F\). Any triangle through the contracted vertex lifts using a member receiving the entering arc. The new score is \(\lambda\), and exterior scores do not fall. This contradicts least order.

There is also a simultaneous matrix identity. Let \(Q\) have rows \(q^{U_v}\) extended by zero. Define a matrix \(M\) whose row \(v\) is
\[
 \chi_{U_v}^T+3\chi_{F_v}^T-\mathbf1^T-r_v^T
             -3\sum_{j\in U_v}q^{U_v}_j\chi_{F_v\setminus O_j}^T ,
\]
where \(r_v\) is extended by zero. Then \(M=QK\) by expanding each row, so \(M\Pi=\delta Q\). This holds with **arbitrary** nonempty proper sets as rows, including \(I_v,G_v\) when nonempty. Reversing all arcs gives the corresponding equations with \(p,\Pi^T\). In particular at a root of (1), with \(U_v\) as above, the coupling retains both the missing exits and the dual slack. If instead the minimization is over all of \(O_v\) at every root, summing (5) with weights \(x_v\) gives
\[
 \sum_v x_v\left[x(U_v)-3\sum_jq^{U_v}_jm_{vj}-\sum_j x_j r_{vj}\right]
 =\|x\|^2+3\delta+3\sum_v x_v\bigl(g_v-x(F_v)\bigr).             \tag{6}
\]
Here \(m_{vj}\) refers to \(F_v\), with zeros outside \(U_v\). To check the identity use \(g_v=d_v-\delta-(l_v-d_v)\) and \(\sum x_v(l_v-d_v)=0\). All final differences are nonnegative since \(\partial O_v\subseteq G_v\).

### 2.4. PROVED — Strict cut inequalities and routing through internal gaps

Use either minimization above. For every nonempty \(W\subsetneq U\),
\[
 x(F\setminus O(W))< x\bigl((O(W)\cap U)\setminus W\bigr).       \tag{7}
\]
This is precisely \(\sigma(W)>\sigma(U)\). For a fixed \(u\in U\) it permits routing demand \(x_s\) from \(u\) to every \(s\in F\) through \(U\), with strictly less than capacity \(x_j\) at each \(j\in U\setminus\{u\}\). Split each such vertex into an entrance and an exit joined by its capacity, give the graph arcs infinite capacity, and join the targets to a sink with capacities \(x_s\). A finite cut with reachable exits \(W\ni u\) pays at least \(x(F\cap O(W))\) plus the right side of (7). When \(W=U\) it pays for all targets. There are finitely many proper cuts of the indicated form, so the internal capacities can be reduced by a common positive fraction. The cut criterion follows by taking a maximum flow, which exists by compactness after replacing infinity by a number larger than all finite capacities combined. If the flow fell short, the vertices reachable on positive residual arcs would give a cut of that same smaller capacity. This proves the assertion separately for each \(u\).

There is a second assignment that uses saturation. For each \(s\in F\setminus O_u\) choose \(k_s=s\) if \(s\to u\), and otherwise choose any \(s\to k_s\to u\). The latter case is a gap. Demand \(x_s\) can be assigned fractionally to vertices in \(G_{k_s}\cap U\) with **strict** slack at every internal capacity \(x_j\). To see this, take any nonempty demand subset \(Z\), put \(P=\{k_s:s\in Z\}\) and \(W=U\cap\bigcap_{k\in P} O_k\). Then \(u\in W\), and \(W\) hits no member of \(Z\), by orientation or the forbidden triangle. Since every \(s\in F\) is hit from \(U\), \(W\) is proper. Every internal exit from \(W\) outside \(W\) is neither a member nor a predecessor of any \(k\in P\), again by orientation and triangle exclusion. It fails to be a successor of some \(k\in P\), so it belongs to \(\bigcup_{s\in Z}(G_{k_s}\cap U)\). Equation (7) proves strict Hall inequalities. As above, shrink capacities slightly and apply the same cut argument in the bipartite demand graph.

### 2.5. PROVED — A quantitative cost of nonuniform exterior contacts

For any proper \(U\) of size at least two put \(Z=\bigcap_{j\in U}O_j\), \(Y=V\setminus(U\cup Z)\). Then
\[
 x(U)+3x(Z)\le1-\max\{\delta/2,\ \delta x(Y)/(\lambda-x(Y))\}.
\]
Contract \(U\) to a vertex of mass \(x(U)\) retaining every exterior predecessor and exactly the exits \(Z\). As for (5), every triangle through the new vertex lifts, and exterior scores are at least \(\lambda\). Discard mass only from \(Y\), comparing scores with the new total before normalizing. Discarding any total \(b<\delta/2\) leaves exterior scores at least \(\lambda-3b>1-b\). The contracted score is unchanged. There is at least \(\delta/2\) mass available in \(Y\). Indeed if \(Z\) is empty and \(x(Y)<\delta/2\), restricting the original law to \(U\) leaves all surviving scores strictly above \(1-x(Y)\), contradicting minimality. If \(Z\) is nonempty and \(x(Y)<\delta/2\), removing all of \(Y\) after contraction leaves the contracted score \(1-x(Y)+2x(Z)>1-x(Y)\), also impossible.

Alternatively discard a common fraction \(\theta<\delta/(\lambda-x(Y))\) of the masses in \(Y\). The threshold is below one since \(x(Y)<1\). Every exterior score remains at least \((1-\theta)\lambda>1-\theta x(Y)\). In both arguments the unchanged contracted score must be at most the new total by minimality. Taking limits proves the bound.

Combining it with (5) gives the strict separation
\[
 \sum_{j\in U}q_j x\bigl(O_j\cap(F\setminus Z)\bigr)
 \ \ge\ \delta/2+\tfrac13\sum_{j\in U}x_jr_j.
\]
Indeed the left side is \(x(F)-x(Z)-\sum_jq_jm_j\). In the saturated case each of these noncommon targets has at least one missing incidence obstructed by an opposite arc or a return two-path. This puts a positive lower bound on the contacts for which the assignments in §2.4 matter.

**OPEN — Remaining obstruction.** Equations (1)–(7) apply in both orientations. The strict routings are per source. They do not give one routing with shared capacities for all sources. The weighted argument has not excluded singleton minimizers. Neither the assembled matrix identity nor (7) has yielded an upper bound contradicting (3).

## 3. PROVED — Failure would persist as a bimodal gap at all large orders

### 3.1. PROVED — Theorem 2 and the strict integral lift

If unrestricted CH(3) fails, then for every \(\epsilon>0\) there exist constants \(\gamma,\rho>0\) with the following property. For **each** \(\eta\in\{0,1,2\}\) and **every sufficiently large integer** \(d\) there is a saturated strongly connected graph of order \(n=3d+1+\eta\) with

* all outdegrees \(d\) and positive right and left equalizers for \(B\), the right law uniform and the value \(1-\eta/n\),
* \(\gamma n\le|\deg^-(i)-d|\le\epsilon n\) for every vertex, with at least \(\rho n\) vertices of each sign,
* \(l_i g_i<d_i^2\) at every vertex and \(\operatorname{Var}_{x}(l)\ge\gamma^2\) for the uniform law.

To prove the theorem, first lift the minimal example of §1, as in [the integral construction in the foundation notes](../dag_foundation.md). For \(t\equiv1\bmod3\) clearing the denominators of \(B^{-1}\mathbf1=x/\lambda\), the vector \(m_i=t x_i/\lambda\) is positive integral and \(m_i\equiv1\bmod3\). Such a \(t\) exists since \(\det B\equiv1\bmod3\). Replace each vertex by the cyclic interval on \(m_i\) points with steps \(1,\ldots,(m_i-1)/3\), and every exterior arc by the complete join. Write \(n_0=\sum m_i\). Each closed degree \(1+3\deg^+\) equals \(t>n_0\), as \(Bm=t\mathbf1\). The uniform law and the law giving block \(i\) mass \(p_i\) uniformly are equalizers of value \(t/n_0=\lambda\). Indeed the internal row and column sums of \(B\) are \(m_i\), and the exterior contributions are the corresponding quotient sums.

For clarity, a cyclic interval of order \(3r+1\) is triangle-free because at most three steps advance at most \(3r\). Every gap offset is between \(r+1\) and \(2r\), and both it and its negative modulo the order are sums of two steps if there is a gap. In a substitution a triangle crossing blocks would project after dropping internal arcs to a nonempty closed walk of length at most three. Saturation inside and between blocks follows by lifting the requisite paths separately. Strong connectivity follows from the complete joins and connectivity of the outer graph. These observations justify all substitutions used below.

We may first make the relative excess and relative indegree errors as small as desired. Put identical copies of this strict graph at all positions of the interval on \(3q+1\) vertices. The resulting graph \(D_0\) has order \(m=(3q+1)n_0\), closed degree \(h=3qn_0+t=1+3r_0\), and
\[
 a=h/m-1>0,\qquad b_j=\deg^-_{D_0}(j)-r_0 .
\]
The \(b_j\)'s repeat the old deviations, so both \(a\) and \(\max_j|b_j|/m\) tend to zero as \(q\) grows. The left equalizer is the previous one distributed over copies of equal mass. If every vertex of \(D_0\) is subsequently replaced by an interval of common size \(L\equiv1\bmod3\), its order, closed degree and each indegree deviation become \(mL,hL,Lb_j\).

### 3.2. PROVED — Saturated regular graphs with a prescribed shortfall

For integers \(f\ge1,\ k\ge4f+2\), there is a saturated strongly connected graph on \(N=3k+1+f\) vertices with both degrees \(k\). Put
\[
 t=k+f,\quad e=2f-1,\quad N=3t-e,\qquad
 D=\{0\}\cup [f,2f-2]_{\mathbb Z}\cup[2f,t-1]_{\mathbb Z}.
\]
Use the steps \(t-b\) for \(b\in D\) modulo \(N\). Exactly \(f\) deficits are omitted, namely \(1,\ldots,f-1,e\). Thus the degree is \(k\), and step one ensures connectivity. Since \(2t<N\) there are no opposite arcs. Three steps sum to less than \(2N\), and their sum cannot equal \(N\) since three allowed deficits cannot sum to \(e\). A single positive deficit cannot equal \(e\), and two are already too large.

The steps include \([1,t-2f]\) and \(t\). Adding the interval to itself and to \(t\) covers \([2,2t-2f]=[2,N-t-1]\), because \(2(t-2f)\ge t\). This covers both directions of the middle gaps. A missing positive offset \(y=t-b\le t\) has \(y\ge2\), and the reverse \(N-y=2t-(e-b)\) is a two-step sum since \(0,e-b\in D\). Reflecting takes care of offsets above the middle. This proves saturation. For \(f=0\) use the ordinary tight cyclic interval.

### 3.3. PROVED — Four blocks and independent choice of the final degree

Use a directed four-cycle of blocks, with complete joins only to the next block. The first is the lift of \(D_0\) by \(L\) just described. Denote the four sizes by \(w_0,w_1,w_2,w_3\), where \(w_0=mL\). Let \(T=3d+1\). To give every vertex closed degree \(T\) and total order \(T+\eta\), impose
\[
 w_1=(T-hL)/3,\qquad w_3=(h-m)L+2w_1-w_2+\eta .
\]
In the other blocks we need internal degrees \(k_j=d-w_{j+1}\) and shortfalls
\[
 f_j=w_j-(1+3k_j)=w_j+3w_{j+1}-T,\qquad j=1,2,3
\]
with indices modulo four.

First choose real ratios \((w_0,w_1,w_2,w_3)/(mL)\to(1,b,c,e')\), where \(e'=a+2b-c\). The three normalized shortfalls approach
\[
 3c-2b-1-a,\qquad 3b-2c-1+2a,\qquad 2-b-c .                  \tag{8}
\]
Their sum is \(a\). The first two have coefficient determinant \(-5\) in \(b,c\), so setting both to \(a/3\) gives all three equal and \(b,c=1+O(a)\). Vary the solution in a sufficiently small open disk of radius at most \(a\), keeping each shortfall between \(a/6\) and \(a/2\). Avoid the finitely many lines
\[
 c=1,\qquad e'=b,\qquad e'-b=-b_j/m\quad(j\in D_0).
\]
This is possible because no finite union of proper lines contains an open disk. As \(a\) decreases the normalized internal degrees tend to \(1/3\), so by choosing \(q\) sufficiently large first, the limiting \(k_j/(mL)\) are strictly greater than four times the respective limits in (8).

For each prescribed large \(d\), take \(L\equiv1\bmod3\) nearest to \(T/(h+3bm)\), and \(w_2=\lfloor cmL\rfloor\). The rounding error of \(L\) is bounded, so all the stated limits hold. The congruence makes \(w_1\) integral. All sizes are positive, \(f_j\ge1\) and \(k_j\ge4f_j+2\) eventually. Apply §3.2 in those blocks. The graph has the required order and degrees exactly. It is saturated, since opposite blocks have both two-step paths, and the only other gaps are internal.

For the left equalizer, the aggregate matrix on the four blocks is
\[
 M=\operatorname{diag}\bigl(h/m,(1+3k_1)/w_1,(1+3k_2)/w_2,
                      (1+3k_3)/w_3\bigr)+3A_{C_4}.
\]
The row law of block sizes \(w_j/n\), regarded as a column, solves \(M(w/n)=(T/n)\mathbf1\). For \(a\) sufficiently small and \(d\) sufficiently large, \(M\) is arbitrarily close to \(I+3A_{C_4}\). The latter is invertible modulo three and its inverse transpose sends \(\mathbf1\) to \(\mathbf1/4\). Continuity of the inverse gives a strictly positive normalized left equalizer, whose value equals \(T/n\) by pairing. Distribute its masses according to the internal left laws. This works because the internal values are exactly the four diagonal entries of \(M\).

In units of \(mL\) the limiting indegree deviations are
\[
 b_j/m+e'-b,\qquad 1-c,\qquad b-e',\qquad c-1
\]
respectively. All are nonzero. Blocks one and three have opposite signs and positive limiting proportions. The largest absolute deviation divided by the order can be made less than \(\epsilon\) by the initial choice of \(q\). With that choice fixed, the smallest limiting absolute deviation divided by order is positive, so half of it supplies \(\gamma\). Choose \(\rho\) smaller than both limiting proportions. In counting units, writing \(z=\deg^--d\), the product difference is
\[
 (d+z)(d+\eta-z)-d^2=\eta d+\eta z-z^2<0
\]
eventually. The mean indegree is \(d\), so the normalized variance is at least \(\gamma^2\). This proves Theorem 2.

### 3.4. PROVED — What would suffice for the unrestricted theorem

Fix any \(\epsilon>0\). For \(n=3d+2\) take the supremum of the uniform indegree variance over the saturated, strongly connected, out-regular graphs with positive left equalizer and \(|\deg^--d|\le\epsilon n\). Use zero for an empty class. If the **liminf** of these suprema as \(d\to\infty\) is zero, then CH(3) holds. This follows directly from the uniform positive lower bound in Theorem 2. The same conclusion follows from just one vertex with \(|\deg^--d|=o(n)\) uniformly on an unbounded subsequence in this class. At \(n=3d+1\) the existence of even one exactly balanced vertex in every graph of this class for unbounded \(d\) also suffices.

**BARRIER — Minimality after substitution.** The four-block graphs have a proper induced strict failure in block zero. They are not prime. A proof using minimality on every proper subset of these graphs would be circular. The earlier integral lift and the later four-block construction serve different purposes. In particular a variance assertion confined to the prime archive does not by itself supply the liminf statement above.

### 3.5. PROVED — An exact equivalence for tight balance and a transfer to strictly subcritical values

The universal positive bilateral tight-balance assertion is equivalent to the following restricted one. Every **saturated**, uniformly out-regular graph of order \(3d+1\) with a positive left equalizer is in-regular. Moreover, if universal tight balance fails, there are arbitrarily large saturated out-regular graphs at \(n=3d+2\), with positive left equalizers, on which the normalized indegree variance is bounded away from zero.

**Proof.** Necessity of the restricted assertion follows by taking the uniform right law. For the converse, first consider a tight graph with a legal insertion \(i\to j\). Set \(u=B^{-1}(\mathbf1-e_i/p_i)\), where \(e_i\) is the coordinate vector. Then \(\mathbf1^Tu=p^TBu=0\). For small \(\theta>0\), \(x+\theta u\) is a positive law whose old scores away from \(i\) equal \(1+\theta\). The inserted arc adds \(3(x_j+\theta u_j)\) at \(i\), so its new score too is strictly above one by continuity. This gives a strict failure. Theorem 2 then contradicts the restricted assertion and also proves the variance conclusion at \(3d+2\).

It remains to treat an unbalanced saturated tight graph directly. Take \(t\equiv1\bmod3\) so the numbers \(m_i=t x_i\) are positive integers congruent to one modulo three, as in §3.1. For \(f=0\) or \(1\) and large \(L\equiv1+f\bmod3\), replace vertex \(i\) by a regular saturated graph of order \(N_i=Lm_i\) and degree \((N_i-1-f)/3\) from §3.2. The order is \(n=Lt\) and the closed outdegree is \(n-f\) in every row. The left equalizer exists and is positive for all large \(L\). Indeed the aggregate matrix is \(B-\operatorname{diag}(f/N_i)\), which tends to the invertible \(B\) with positive inverse-transpose image of \(\mathbf1\). Normalize that image for the perturbed matrix, pair against the right law of block masses \(x\), and spread uniformly within blocks.

At every vertex of fiber \(i\), the normalized difference of indegree and outdegree equals exactly \(l_i-d_i\) from the original tight law. The internal degrees cancel and each external fiber contributes its original mass. Consequently both lifts have normalized indegree variance
\[
                         \sum_i x_i(l_i-d_i)^2>0 .
\]
The case \(f=0\) contradicts the restricted assertion, and \(f=1\) gives the promised strictly subcritical sequence. This also explains why a uniform rate-free variance bound at \(3d+2\) over all such saturated graphs would prove both CH and tight balance.

## 4. PROVED — Saturation and the historical examples

### 4.1. PROVED — Saturated weighted gap-product is equivalent to full-gap product on all graphs

Write GP for the assertion that some vertex satisfies \(l_i g_i\ge d_i^2\). With arbitrary positive laws, a failure of GP on any graph implies a failure on a saturated graph, allowing additional vertices.

**Proof.** Work with unnormalized masses. A failure is sinkless, hence has a directed cycle and at least four vertices. First arrange that no mass exceeds one third of the total. If necessary choose a cap \(c>0\) such that \(\sum\min(x_i,c)=3c\). Existence follows by continuity, since the difference is positive near zero and negative at the initial maximum when capping is needed. A row losing outgoing mass still sends to a capped vertex of mass one third of the new total. Its incoming and gap masses have sum strictly less than twice that third, so the product remains strictly below \(d_i^2\). Other rows cannot get worse.

Insert a legal arc \(j\to i\) whenever \(l_i\ge g_i\). The head product changes by \(x_j(g_i-l_i)-x_j^2<0\), and the tail gains outgoing mass and loses gap mass. Stop when this is impossible. For each \(i\) with a gap \(j\) lacking a path \(i\to *\to j\), the arc \(j\to i\) would be legal. Therefore \(l_i<g_i\), and \(l_i<d_i\) by strict failure. In normalized units,
\[
 d_i+g_i>2(1-x_i)/3\ge4/9.
\]
For each such \(i\) add one vertex \(z_i\), drawing \(i\to z_i\) and all arcs \(z_i\to O_i\cup G_i\) using the old sets. The new vertices are independent. A triangle through \(z_i\) would require a return arc to \(i\) from \(O_i\cup G_i\), which is impossible. Now every old gap has both two-paths. Complete the graph to saturation by arbitrary legal additions. No old-old pair can change. At zero auxiliary masses every old inequality is still strict and every new vertex has outgoing mass greater than one third, also giving strictness by AM–GM. Give all auxiliaries sufficiently small positive masses by continuity. This proves the implication. The converse follows by inclusion.

In particular the extra paths from saturation by themselves cannot distinguish the two universal weighted GP statements. The construction preserves neither out-regularity nor minimality. A strict CH failure is a GP failure immediately from
\[
 4(d_i^2-l_i g_i)=(2d_i-l_i-g_i)(2d_i+l_i+g_i)+(l_i-g_i)^2 .
\]
An imbalance alone can also make the product fail when \(2d_i-l_i-g_i\le0\), as quantified by the square term.

### 4.2. PROVED — The earlier omissions and a whole family of completions

In the [earlier constructions, §§1–3](../astra_geom_skew_oai/astra_geom_report.md), restore the forward joins and the transitive order in every layer. The resulting graph is saturated by the cyclic interval calculation of §3.1. For **every** positive law this completion satisfies GP. More generally the same holds if each layer has a sink. Indeed on \(3k+1\) layers the three lists of exterior outgoing, incoming and gap masses are cyclic translates of one another, each a sum over \(k\) consecutive positions. Hence the product over layers of the ratios \(l_i^{\rm ext} g_i^{\rm ext}/(d_i^{\rm ext})^2\) is one for \(k\ge1\). Take a layer of ratio at least one and its sink, which has unchanged outgoing mass and weakly larger other masses. This proves the claim.

The lab rebuilds the original digraphs using mass triples \((13,12,6)\), \((24,47,13)\) and the two unit-mass deletion tables. Here \(s\) denotes strict second mass and the integer column uses the unnormalized masses.

| order | minimum \(d^2-ls\) | GP rows before completion | GP rows after completion |
|---:|---:|---:|---:|
| 12 | 5 | 4 | 4 |
| 21 | 168 | 7 | 7 |
| 40 | 1 | 12 | 12 |
| 60 | 15 | 20 | 20 |

**OPEN.** The calculation covers these completions and the indicated family. It does not classify arbitrary maximal extensions or rule out a different saturated mechanism.

## 5. PROVED — Interpolation and its limits

### 5.1. PROVED — Local analytic branch, including the side \(t>1\)

Whenever \(C_t\) is invertible with strictly positive bilateral equalizers of positive value, in a neighborhood one has
\[
 \lambda(t)=1/(\mathbf1^TC_t^{-1}\mathbf1),\quad
 x=\lambda C_t^{-1}\mathbf1,\quad p=\lambda C_t^{-T}\mathbf1,\qquad
 \lambda'=s=p^TLx .
\]
The denominator is nonzero at the given point, and positivity persists by continuity. Pairing certifies the game value, and differentiation of \(C_tx=\lambda\mathbf1\) against \(p\) gives the derivative since \(\mathbf1^Tx'=0\). This covers both sides of a positive tight equalizer at one, where \(B\) is invertible. In general, on any real interval the game is continuous and piecewise rational. Indeed each change in value is bounded by the maximum entrywise change in the matrix. Vertices of the maximin LP come from finitely many active bases with polynomial coefficients in \(t\). Cramer's rule and the finitely many polynomial signs for feasibility and comparison give the assertion, with identically zero polynomials ignored. Outside the positive branch a different basis may be necessary.

Let \(m=(x+p)/2,\ w=p-x,\ D=I+3G,\ k=1+2t\) and \(\delta=\lambda-1\). Put \(K_t=C_t-J=(J-D+kL)/2\). Expanding \(w^TK_tw\) by the two equalizer equations gives \(\delta-x^TK_tp=k s\), while its symmetric part is \(-w^TDw/2\). Thus
\[
 s=-w^TDw/(2k)\quad (k\ne0).
\]
In particular \(v'(1^-)=-w^TDw/6=v'(1^+)\) at a positive tight point. One cannot infer its sign from entrywise nonnegativity of \(D\) on a signed vector.

For a second parameter \(u\), set \(j=1+2u,\ y=m-jw/(2k),\ z=m+jw/(2k)\) with \(k\ne0\). There is an exact simultaneous identity
\[
 K_u y=K_u^Tz=(j/k)^2\delta\mathbf1+
                (1-(j/k)^2)(\mathbf1-Dm)/2 .                    \tag{9}
\]
Indeed subtracting and adding the equalizer equations gives \(Dw=-2kLm\) and \((\mathbf1-Dm)/2-kLw/4=\delta\mathbf1\). Substitution proves (9). For \(t>0,u=0\) both new vectors are laws. By supplied OAI, \(v(C_0)\le1\) since \(K_0=A-G\), with the same result for the reversed graph. For **each** dual law \(q\) with \(K_0^Tq\le0\) or \(K_0q\le0\), pairing the respective identity gives
\[
 q^TDm\ge 1+\frac{\delta}{2t(1+t)} .
\]
At a tight point the lower bound is one. OAI alone supplies an upper bound for \(v(C_0)\), with no deduction of equality from \(v(C_1)=1\) in this argument.

### 5.2. BARRIER — Concavity fails on a prime saturated graph

**PROVED.** For zero-based entry 3 of the [Phase 4 prime list](../gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json), the values at \(1/2,3/5,7/10\) are respectively
\[
 \frac{3951589}{4082884},\qquad
 \frac{10350178669}{10712916691},\qquad
 \frac{4334457222749}{4494253114836}.
\]
The first plus the third minus twice the second is
\(165330750386189554479901/24572102030422020974462787198>0\).
The lab inverts the three rational matrices, checks both equalities, normalization and strict positivity, and verifies primality and saturation. These certificates disprove concavity over \([0,1]\). They make no assertion of a tight unbalanced example.

## 6. PROVED — A cut bound and an exact interval certificate for Coffee Drop

### 6.1. PROVED — General upper bound

Use [Directed Coffee Drop, §1](../astra_directed_coffee_drop/astra_directed_cd_report.md). For completeness, take variables \(P,Q\in[0,1]\) on arcs and \(U,V\in[0,1]\) on ordered gaps. Impose
\[
 P_{ij}\le U_{ik},\quad Q_{ij}\le V_{ik}
 \quad(i\to j\to k,\ k\in G_i),\qquad U_{ik}+V_{ki}\le1,
\]
\[
 \sum_{i\in T}p_iQ_{is}\ge b_s(T):=p(T)-x(Y_s(T)),\qquad T\subseteq I_s.
\]
The objective for \(R_A(x,p;p)\) is the maximum of
\[
 \sum_k p_k\left[\sum_{j\in O_k}x_jP_{kj}-
                   \sum_{i\in G_k}p_i(U_{ki}+V_{ik})\right].
\]
For each \(k\) let \(\alpha_k=\max_{S\subseteq O_k}[x(S)-p(X_k(S))]\). Choose a column \(s\to k\) and \(T\subseteq I_s\cap G_k\) with \(c_k=b_s(T)\ge0\), or take \(c_k=0\). Then
\[
 R_A(x,p;p)\le\sum_k p_k(\alpha_k-c_k),\qquad
 r_k:=\alpha_k-c_k-(Ax-Gp)_k\ge0.                               \tag{10}
\]
For the first claim integrate the indicators \(P_{kj}\ge u\) over \(0<u\le1\). Their gap image is covered by the corresponding level of \(U_{ki}\), so the forward gain is bounded by \(\alpha_k\). The reverse cost is at least the chosen quota because \(V_{ik}\ge Q_{is}\) for \(i\in T\). For the second claim take \(E=O_k\cap I(T)\). If \(h\in E\), there is \(i\in T\) with \(h\to i\to s\), and \(s\to k\to h\). Thus \(h,s\) are gaps and \(E\subseteq Y_s(T)\). The set \(O_k\setminus E\) has image avoiding \(T\), giving the claimed lower bound on \(\alpha_k\). With zero charge simply use \(O_k\).

Put
\[
 \mathcal R=\tfrac12(R_A(x,p;p)+R_{A^T}(p,x;x)),\qquad
 \mathcal B=(1-t)s/3+\|p-x\|^2/6 ,
\]
where \(s=p^TLx\) as in §5. The bilateral baseline is
\[
 p^TAx-\tfrac12(x^TGx+p^TGp)=\delta+\mathcal B .
\]
Indeed \(K_t=A-G+tL\) gives the left side as \(\delta-ts-w^TGw/2\), and §5.1 gives the result. Apply (10) and its reverse with residuals \(\bar r\). Together with the supplied [pruning lower bound](../neon_ch3_proof/report.md) this yields
\[
 \delta\le\mathcal R-\mathcal B
      \le\delta+\tfrac12(p^Tr+x^T\bar r).                        \tag{11}
\]
The difference above \(\delta\) is the mean of the two LP optima minus their respective baselines. The upper bound uses only one incoming cut per gap endpoint. Distinct endpoints may use the same column since the costs are charged to different endpoints.

### 6.2. PROVED — The leading 12-vertex graph

Use zero-based entry 0 of the same checkpoint in its saved order. For \(0\le t\le1\) it has a positive bilateral branch with value strictly less than one. Its derivative has exactly one zero \(\tau\) there, with \(41/100<\tau<411/1000\), and is positive to its left. The exact LP certificate below proves
\[
 \boxed{\qquad \mathcal R-\mathcal B<-89/100000
                   \quad\text{for all }0\le t\le21/50.\qquad}   \tag{12}
\]
The interval extends past the maximum. Some exact values are
\[
 \lambda(0)=401/404,\quad \lambda(1/4)=301207157/303142023,\quad
 \lambda(1)=88837/89496,\quad \lambda'(1)=-56059/15169572 .
\]
At \(11/10\) both equalizers remain positive and the value is below \(\lambda(1)\).

Choose the following forward maximizers, with empty sets at all unlisted roots.

| \(k\) | chosen \(S_k\) |
|---:|---|
| 0 | 10 |
| 3 | 2, 8, 11 |
| 4 | 0, 7, 10 |
| 5 | 0, 10 |
| 6 | 1, 9 |
| 9 | 1 |
| 11 | 2, 8 |

Use the following charges, with zero at all other endpoints.

| \(s\) | \(T\) | \(k\) charged |
|---:|---|---:|
| 0 | 4, 5 | 6 |
| 2 | 3, 11 | 10 |
| 6 | 7 | 3 |
| 9 | 6, 7 | 11 |
| 10 | 0, 4, 5 | 9 |
| 11 | 3 | 0 |

For the matching lower certificate let \(P\) indicate these \(S_k\), take minimal coverages \(U,V\) (maxima over intermediate vertices, with empty maximum zero), and use only the following payments.
\[
 p_4Q_{4,0}=p_4Q_{4,10}=c_6,\quad
 p_{11}Q_{11,2}=p_{11}Q_{11,8}=c_{10},\quad
 p_7Q_{7,6}=c_3,\quad p_6Q_{6,9}=c_{11},\quad p_3Q_{3,11}=c_0 .
\]
All unlisted payments vanish. As verified below the coverages are compatible, every quota holds, and the reverse cost equals \(\sum p_k c_k\). Thus equality holds in (10)'s upper bound. The involution with image list
\((11,7,5,10,8,2,9,1,4,6,3,0)\) reverses the arcs and swaps the laws, so the other LP has the same optimum. For \(0<t\le21/50\) precisely rows \(2,5,7,8\) have \(r_k>0\). The total cost of those four residuals stays strictly below \(1-\lambda\).

| \(t\) | exact \(\mathcal R-\mathcal B\) |
|---:|---:|
| \(1/20\) | \(-1231799258588414351701898/913598187751535676747837601\) |
| \(1/4\) | \(-30761871684286/30631695369510843\) |

### 6.3. PROVED — Verification of the interval certificate

The function **continuum** in [the exact lab](astra_sat_lab.py) is part of the finite proof. With indeterminate \(t\), compute \(N=\det C_t\), a polynomial vector \(X\) with \(C_tX=N\mathbf1\), its permuted vector \(P_0\), and \(D_0=\sum X_i\). The lab verifies both matrix identities and strict positivity of \(N,D_0-N,X_i\) on \([0,1]\). Thus the laws are \(X/D_0,P_0/D_0\). The derivative numerator is verified to be both \(N'D_0-ND_0'\) and \(P_0^TLX\). Exact polynomial real-root counting gives one root, with the two bracketing signs above.

On \([0,21/50]\), the script enumerates **all** forward subsets and subtracts their scores from the selected score. It checks all differences are nonnegative after clearing \(D_0\). It also checks nonnegative charges, the payment boxes, and every incoming quota on every subset. The positive payment levels in each row coincide, so minimal reverse coverage has that same level on the union of its gap images. The script checks disjointness from the transposed forward coverage and the reverse cost polynomial identity after clearing \(D_0^2\). It then verifies the four residual signs, the bilateral baseline and strict positivity of
\[
 D_0^2\bigl(\mathcal B-\mathcal R-89/100000\bigr).
\]
Every interval sign check uses rational arithmetic. If \(f(t)=\sum_{j=0}^n a_jt^j\) on \([0,h]\), its Bernstein coefficients are \(\sum_{j\le i}a_jh^j\binom ij/\binom nj\), by expanding powers in the binomial basis. The basis functions are nonnegative and sum to one. Nonnegative coefficients suffice, with strict positivity throughout when both endpoint coefficients are positive. Subdivision at the midpoint uses repeated adjacent averaging, which follows from applying the binomial theorem to the two half intervals. Any unresolved sign raises an assertion. Display conversions to floating point play no role.

**OPEN — General Coffee Drop.** Formula (11) gives no contradiction at a putative rising point of positive excess. There one must rule out the graph or prove the required LP inequality by a further structural argument. No universal optimality of the six-cut method is claimed.

## 7. PROVED — The two indegree cuts can both pass the minimax tests in Theorem 2

This is a further conclusion of the construction, conditional on a strict failure. Let \(P_+,P_-\) be its two indegree classes, with signs measured relative to \(d\). They also agree with the signs relative to the midpoint \(d+\eta/2\) for large \(d\). Then for **each** class \(P\)
\[
 v(B_P)\le1,\qquad v(B_P^T)\le1 .                              \tag{13}
\]
Thus both sets admit fixed dual laws against arbitrary reweightings of the respective cut in both orientations. They are separated by a macroscopic net flow, and every cross-gap still has two-paths in both directions.

**Proof.** Denote the first two limits in (8) by \(F_1,F_2\). Direct subtraction gives
\[
 e'-b=(2a-F_1+F_2)/5\in(a/5,3a/5).
\]
Within each copy of the original strict integral lift, some indegree deviation is at most minus its closed-degree excess. Indeed OAI at uniform weights gives \(d\le g\) somewhere in counting units, and \(d-g=(1+3d-n)+(\deg^--d)\). Another deviation is positive because the sum is zero. Neither sign changes in these two rows when forming block zero, since the normalized common shift \(e'-b\) lies strictly between zero and \(a\). The deviations in each original vertex fiber are constant. Consequently each sign class in block zero projects in every copy to a proper subset of the original minimal graph.

Each such subset satisfies the induced bound for every law and every support in both orientations by minimality. The same holds after substituting the tight intervals and forming the outer cyclic interval of copies. To check this, aggregate an arbitrary law, choose a positive-mass quotient row of closed score at most the total mass, then use the corresponding internal assertion in that block. This is the argument of §2.2 and works also for the reversed intervals. Thus each sign slice of block zero has both required minimax bounds.

The other three blocks each have a single sign and are regular in both directions. The uniform dual on any whole one of them gives every column score \((1+3k_j)/w_j\le1\) in either orientation. Since blocks one and three have opposite signs, the quotient on each class is a proper induced subgraph of a directed four-cycle and has a terminal block. A dual supported on that block sees zero in columns of the other blocks in the class. For the transpose use an initial block. This proves (13). For the uniform law write \(F(P,Q)=\sum_{i\in P,j\in Q}x_ix_j A_{ij}\). Cancellation of internal arcs gives
\[
 F(P_-,P_+)-F(P_+,P_-)=\sum_{i\in P_+}x_i(l_i-d_i)\ge\rho\gamma.
\]
The path assertion follows from saturation in §3.3.

**BARRIER — Scope of the cut argument.** A dual law for an entire regular block can put weight outside the support of a new law. The hereditary bound on every subgraph does not follow from such a dual. Theorem 2 and (13) show that proving the *absence* of a macroscopic split even with these cut constraints would suffice for CH. They do not exhibit the split unconditionally.

## 8. PROVED — Reproducibility and data checks

The [lab](astra_sat_lab.py) reads the supplied files relative to its own location, interprets saved decimals as exact rationals, normalizes the saved probability vectors, and recomputes both equalizers at \(t=1\) for the seven prime records from their binary matrices. It tests orientation, zero triangle trace and a positive two-path count at every ordered gap. To check primality it starts with every pair and adds every outside vertex distinguishing a current member from the first member by its signed adjacency. Every module containing the pair must contain all added vertices. Reaching the whole graph for every pair therefore certifies primality.

| Phase 4 record | order | maximum \((lg-d^2)/d^2\), rounded | rows with \(lg\ge d^2\) |
|---|---:|---:|---:|
| uniform | 60 | \(8/27\) | 25 |
| full support search | 21 | 0.085735 | 7 |
| unconstrained search | 10 | 0.017695 | 7 |
| leading prime at \(t=1\) | 12 | \(5555881/210522387\) | 11 |

For the leading prime the lab checks 54 transitive triples and obtains
\[
 \operatorname{Var}_x(l)=18441414317124587/64152635153461088256.
\]
The variance here is around \(x^Tl=x^Td\). The exact positive GP row counts in archive order, counting ties as passes, are \(11,7,9,11,7,9,7\). The lab also verifies 75 parameter pairs of the auxiliary circulant construction directly by modular sumsets. The general proof is in §3.2.

**BARRIER — Numerical evidence.** The [dossier](../DUAL_COLAB_PROOF_DOSSIER.md), [earlier solver results](../gpu_attack1_flag_oai/attack1_results.json), [order-six solver history](../gpu_attack1_flag_oai/attack1_n6_results.json), and [autopsy](../gpu_attack1_flag_oai/attack1_autopsy.log) motivate the global tests. The saved order-six statuses report brackets \(0.341887\)–\(0.341897\) and \(0.341345\)–\(0.341354\). The histories contain nonzero numerical residuals, and the autopsy prints nonzero indegree variance even for its Eulerian run. These files alone do not establish an exact feasible pseudo-distribution or an impossibility theorem about all local proofs. The [Phase 4 checkpoint](../gpu_attack2_sat_rigidity/attack2_p4_checkpoint.json) contains 20 wave records. The larger cumulative count in the dossier is not independently certified here. The [audit](../gpu_attack2_sat_rigidity/audit_phase4_exact.py) and [moment](../gpu_attack2_sat_rigidity/inspect_12v_moments.py) and [GP](../gpu_attack2_sat_rigidity/inspect_phase4_gp.py) inspection scripts are numerical. The moment script points to Phase 3. The lab uses the Phase 4 adjacency directly for every result in §§5–8.

**PROVED — Reproduction command.** From the repository root run

~~~bash
OPENBLAS_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -B -W error research/dag_ch/astra_sat_closure/astra_sat_lab.py
~~~

**OPEN — Final status.** The unrestricted implication still missing is a contradiction from minimality and the simultaneous deficits in §2, or a general exclusion of the separated indegrees in §§3 and 7, or a universal bound in §6. No claim of a Lean proof or of an unconditional unbalanced tight graph is made.
