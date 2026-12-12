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

At $t=0$ nonnegativity is immediate. At $x_i=0$ delete $i$, losing just a nonnegative row cost. Consequently **only the deletions with $d_i>0$ need child proofs**. One can also restrict to any induced subgraph containing all positive successors of the retained vertices. [EnergyDescent.lean](DirectCH/EnergyDescent.lean) proves `literal_CH_of_energy_directions`. It suffices to supply directions on the strongly connected, maximal $q$-free graphs of order at least two. A proof of existence in general is open.

### Ten-vertex test

[EnergyExample.lean](DirectCH/EnergyExample.lean) proves `Ten.safe` and `Ten.corrected` for the [prime obstruction](NonedgeSPN.md) to the unpenalized all-shift nonedge-only SPN question. Its first direction is
$$
 d=(1,-1,0,-1,0,0,0,1,0,0),\qquad v=0,\qquad r=0 .
$$
Zeroing coordinate 0 leaves a closed set on labels 2 through 9. Zeroing coordinate 7 leaves labels 2 through 6. In the first child, in increasing order of labels, take $d=(-1,0,0,0,1,1,0,0)$ and $v=(0,0,1,0,0,0,0,0)$. This leaves the four- or five-vertex cases. Lean checks each signed direction with integers and the implications for arbitrary real prices. This proves the corrected scalar inequality at every free shift. The negative value of the original unpenalized signed test is unchanged.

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
