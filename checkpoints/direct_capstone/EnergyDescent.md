# Signed descent and vector bounds for the nonedge energy

Let $E=J-I-A-A^\top$ on an oriented graph, $C=J-I$ and $\rho=q(q-2)$. The [nonedge energy](NonedgeEnergy.md) has two versions. For scalar $x,t\ge0$ use
$$
K^+(x,t)=x^\top E x+\rho\left(\sum_i(t-(Ax)_i)_+^2-t^2\right).
$$
For vector prices use $K$ without clipping, replacing products with inner products and squares with squared norms. Inner products on nonedges must be nonnegative. The signed scalar direction proof below concerns $K^+$. The vector proof gives `SliceNonedgeSPN` directly.

## A linear step with a signed direction

[EnergyDirection.lean](DirectCH/EnergyDirection.lean) proves the following descent rule for $q\ge3$. Choose $d$ real, $v\ge0$ and $r$ with
$$
 \rho r=\sum_i v_i,\qquad \rho A d\le C v,\qquad E d\ge A^\top v .
$$
Require $r>0$ or some $d_i>0$. Then $K^+(x,t)$ cannot increase as we subtract a nonnegative multiple of $(d,r)$, up to the first zero among the decreasing coordinates. Negative entries of $d$ give **increases** in those vertex prices. The choice $r=0$ is useful even when a positive shift is impossible.

Indeed let $y=x+hd$, $s=t+hr$ with both endpoints nonnegative and $h\ge0$. For $a_i=t-(Ax)_i$, $b_i=s-(Ay)_i$ one has $\rho(b_i-a_i)\ge hv_i\ge0$. Hence
$$
 \rho((b_i)_+^2-(a_i)_+^2)\ge hv_i(a_i+b_i).
$$
When $a_i+b_i\le0$ this follows by monotonicity. Otherwise $b_i\ge0$ and $(a_i)_+^2\le a_i^2$. Summation yields at least $\rho(s^2-t^2)-h v^\top A(x+y)$. The remaining cost is paid by
$$
 y^\top E y-x^\top E x=h(x+y)^\top E d\ge h v^\top A(x+y).
$$

At $t=0$ nonnegativity is immediate. At $x_i=0$ delete $i$, losing just a nonnegative row cost. Consequently **only the deletions with $d_i>0$ need child proofs**. One can also restrict to any induced subgraph containing all positive successors of the retained vertices. [EnergyDescent.lean](DirectCH/EnergyDescent.lean) proves `literal_CH_of_energy_directions`. It suffices to supply directions on the strongly connected, maximal $q$-free graphs of order at least two. The next refinement is essential, since the plain direction can fail.

### Ten-vertex test

[EnergyExample.lean](DirectCH/EnergyExample.lean) proves `Ten.safe` and `Ten.corrected` for the [prime obstruction](NonedgeSPN.md) to the unpenalized all-shift nonedge-only SPN question. Its first direction is
$$
 d=(1,-1,0,-1,0,0,0,1,0,0),\qquad v=0,\qquad r=0 .
$$
Zeroing coordinate 0 leaves a closed set on labels 2 through 9. Zeroing coordinate 7 leaves labels 2 through 6. In the first child, in increasing order of labels, take $d=(-1,0,0,0,1,1,0,0)$ and $v=(0,0,1,0,0,0,0,0)$. This leaves the four- or five-vertex cases. Lean checks each signed direction with integers and the implications for arbitrary real prices. This proves the corrected scalar inequality at every free shift. The negative value of the original unpenalized signed test is unchanged.

## An obstruction and its repair

The plain inequalities above **cannot hold universally**. [OrderedExample.lean](DirectCH/OrderedExample.lean) proves `Eleven.no_plain` for a strongly connected, maximal, prime 3-free orientation. Its bit rows, numbered from zero, are
$$
(16,1765,1785,2033,352,576,1536,33,1762,1025,129).
$$
The following positive prices certify failure of the rule.
$$
\begin{aligned}
x&=(96,3,3,3,96,111,63,111,3,111,111),\\
z&=(79,1,1,32,1,1,1,1,33,1,23).
\end{aligned}
$$
They satisfy $Ex=3A^\top z$ and $Ax>Cz$ entrywise. A plain direction would imply
$$
 v^\top Ax\le x^\top E d=3z^\top A d\le z^\top C v\le v^\top Ax .
$$
The strict gap forces $v=0$. Positivity then gives $Ad=Ed=0$, and the two matrices have trivial common kernel. This obstruction concerns the proof step alone.

The repair uses the fact that a row with more successors has a smaller clipped shortfall. [EnergySecant.lean](DirectCH/EnergySecant.lean) proves the elementary properties of
$$
 m(a,b)=\frac{b_+^2-a_+^2}{2(b-a)},\qquad m(a,a)=a_+.
$$
It is increasing in both arguments, nonnegative, and satisfies $m(a,b)-m(-a,-b)=(a+b)/2$. For two endpoints $(x,t)$ and $(y,s)=(x+hd,t+hr)$ let $w=x+y$, $T=t+s$, and
$$
 z_i=2m(t-(Ax)_i,s-(Ay)_i).
$$
Then $z_i\ge0$, $z_i\ge T-(Aw)_i$ and
$$
 z_i-z_j\le w(O_j\setminus O_i).
$$
The cost change is exactly $h$ times
$$
 w^\top E d + \rho\sum_i (r-(Ad)_i)z_i-\rho rT .
$$
The new `Motion` certificate requires this expression to be nonnegative for all $w\ge0,T,z$ under the displayed linear constraints. On a fixed graph that is nonnegativity of a linear functional on a polyhedral cone. `literal_CH_of_energy_motions` reduces full CH to providing a motion on each strong maximal support of order at least two. This revised existence question remains open.

Often we can use just the consequences $z_i\le z_j$ when $O_j\subseteq O_i$. In `motion_of_order` the row inequalities of a plain direction need only hold after summing against every such nonnegative $z$. The eleven-vertex example admits $d=e_1$, $v=e_0$, $r=1/3$. Its column test holds since $O_0=\{4\}$ is disjoint from both neighborhoods of 1 and omits 1. Row 8 needs two extra units. Its successors include those of rows 5 and 6, giving $2z_8\le z_5+z_6$. This leaves only deletion of vertex 1 to check, after which labels $0,4,5,6,7,8,9,10$ form a closed set. `Eleven.safe` completes the induction with integer certificates for every remaining case. `Eleven.corrected` gives the free-shift corrected scalar inequality on the same graph.

## A vector certificate at three

[TriangleFreeEnergy.lean](DirectCH/TriangleFreeEnergy.lean) proves the vector nonedge bound at $q=3$ for every nonempty orientation whose **underlying undirected graph** has no triangle. This excludes transitive triples as well as directed triangles. The proof permits arbitrary real vector shifts. [EnergyBlocks.lean](DirectCH/EnergyBlocks.lean) also gives a separate two-block proof for bipartite graphs using a pair of minimax distributions.

For a general certificate choose $0\le p_i\le1$ with $\sum p_i=4$, and a real matrix $B$ with $B^\top\mathbf1=A^\top(3\mathbf1+p)$. Put
$$
 Q=B^\top B-A^\top\operatorname{diag}(9\mathbf1+p)A .
$$
It suffices that $Q_{ii}\le0$, $Q_{ij}=0$ on arcs and $Q_{ij}\le6$ on nonedges. For a scalar coordinate write $y=Ax$, $z=Bx$, $e_i=t-y_i$. The identity
$$
 z_i^2-(9+p_i)y_i^2+18e_i^2-\tfrac92p_i t^2-6t(z_i-(3+p_i)y_i)
 =(z_i-3t)^2+9(1-p_i)e_i^2+\tfrac12p_i(t-4e_i)^2
$$
gives $18(t^2-\|e\|^2)\le x^\top Qx$ by summation. The upper bound from $6E$ holds after summing the coordinates by the sign requirement on nonedges.

If there is no sink, weighted Mantel and minimax give such $p$ with $r=A^\top p\le\mathbf1$. Here the input to minimax is the estimate $w^\top A w\le1/4$ for every probability $w$. Choose any one successor $s(j)$ of each $j$ and put
$$
 B_{ij}=3A_{ij}+r_j\mathbf1_{i=s(j)} .
$$
The column sums match. The diagonal of $Q$ is $r_j^2-r_j$. On an arc $j\to h$, triangle exclusion rules out a common successor, a common predecessor and either routed two-step contribution. On nonedges, either the routed successors coincide and the positive contribution is at most one, or the two path terms contribute at most three each. A sink pays for the entire negative shift term by itself.

## Composition

[EnergyVectors.lean](DirectCH/EnergyVectors.lean) proves `VectorBound.subst`. The contracted vector is the sum of the vectors in the module. Every inner product required at a new nonedge is a sum of permitted inner products. The free shift left for the module is the original shift minus the contracted vertex's outgoing load. Thus both factors can use their own nonnegative vector energy.

The resulting class includes arbitrary iterated substitutions of interval circulants with $n\ge qr+1$ for each $q\ge3$. At $q=3$ it can also include arbitrary orientations of triangle-free graphs at any level. For every such graph `VectorBound.corrected` gives the free-shift inequality with the quadratic correction, `VectorBound.aligned` gives every ratio $\lambda^2+1\le q\lambda$, and `VectorBound.slice` gives the requested nonedge-only SPN test at the total. Universal vector nonnegativity remains open.

## A partition need not consist of modules

[EnergyPartitions.lean](DirectCH/EnergyPartitions.lean) extends the vector result at three. Take an orientation $Q$ of a nonempty triangle-free undirected graph. Replace each label $i$ by a class with its own vector bound. For each arc $i\to j$ in $Q$ choose **any** subset of the class at $j$. Every vertex of class $i$ points to that subset, and there are no other cross-class arcs. Different incoming classes can specify different subsets. `VectorBound.partition` proves the vector bound on the resulting graph.

In the proof the outgoing load in a class is split into its internal part and a common external part. Apply the internal inequality at the residual shift. In the quotient estimate the label seen in the target class can depend on the source. The difference within that class is controlled by the weighted sum of squares over incoming rows, whose total weight is at most one. Between nonadjacent classes all the required products are on nonedges of the full graph.

`VectorBound.of_representatives` gives a second version with one selected source for each quotient row. Here it suffices to check the target condition at those sources and to check adjacency of distinct quotient classes only for adjacent targets reached from selected rows. All other row costs are nonnegative.
