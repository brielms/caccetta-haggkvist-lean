# Consequences of the two minimality assumptions

[`UnitLoads.Tight`](DirectCH/ExactSupport.lean) keeps the least cutoff $q$, then the least order $m$, of a [weighted failure](InverseMass.md). Throughout, $A$ is binary adjacency, $Aa=A^{\mathsf T}b=\mathbf 1$, $a,b>0$, $W=\sum a_i=\sum b_i\le q$ and $\delta=q-W$. The arguments below include $\delta=0$ and do not bound $m$ from above.

## Lowering the cutoff

[`Prior.outward`](DirectCH/PriorCutoff.lean) gives the full one-sided inequality on a $k$-free graph at every $k<q$, even if that graph has more vertices than the original one. If all rows strictly violated the inequality, rounding followed by a cyclic blowup would give a weighted failure at $k$.

For $2\le k<q$ the inequality is rigid. If every row has $z_i+k(Az)_i\ge\sum z$ at a positive weighting, all rows attain equality. Suppose instead one row $v$ has strict slack in this direction. Prescribe a gain of one at every other row using a vector $c$ of total zero. To construct it, solve
$$
(I+kB)d=\mathbf 1,\qquad B_{ij}=A_{ij}-A_{iv},
\qquad c=d-\Big(\sum_j d_j\Big)e_v .
$$
The determinant is one modulo $k$, so the system is nonsingular. Adding $c$ to a sufficiently large multiple of $z$ preserves positivity and makes every inequality strict, a contradiction. See [LoadRigidity](DirectCH/LoadRigidity.lean).

### Retaining an arbitrary proper set

Suppose $T\subsetneq V$ and every positive closed walk visits $T$ at least $k+1$ times, counting arrivals. The graph recording consecutive visits to $T$ is $k$-free. Every row contains all exits of some original vertex. Indeed, when a step leaves $T$, follow the discarded vertices to a reachable sink in their induced graph. There are no cycles entirely outside $T$.

The discarded vertices also have a source. Its original indegree is at least two, and all of its predecessors are retained. These two predecessors inherit a common exit set of mass at least one. It follows that
$$
\boxed{\quad \exists i\in T,\qquad a(T)> k+a_i .\quad}
$$
Otherwise complete the graph on $T$ to a maximal $k$-free graph and apply rigidity. Every row must have load exactly one. The two rows sharing a unit of mass are now identical, which is impossible in a maximal graph. A missing edge between these two vertices would require a short path in the opposite direction, and duplicating its first step would give a short closed walk. This proves [`First.strict_visit`](DirectCH/VisitBound.lean).

### Concentration on cycles

Write $S=V\setminus T$. If $S\ne\varnothing$ and $a(S)+a_i+k\ge W$ for every $i\notin S$, there is a simple directed cycle $C$ with
$$
|C|\ge q+1,\qquad |C\setminus S|\le k.
$$
Take a shortest closed walk with at most $k$ visits to $T$. A repeated position would give a shorter such walk. This is [`First.cycle_concentration`](DirectCH/CycleConcentration.lean).

* If $2\le |S|<q$ and $a(S)+a_i\ge |S|-1-\delta$ for all $i\notin S$, take $k=q+1-|S|$. A single shortest cycle contains all of $S$.
* For every $x$, taking $S=\{x\}$ and $k=q-1$ gives $a_x+\min_{i\ne x}a_i<1-\delta$. In particular every predecessor of a vertex priced at most $\min a+\delta$ has outdegree at least three.
* In any successor set one can remove targets of total price at most $\min a+\delta$. A simple cycle still meets the remaining targets in at least two vertices and has at most $q-1$ vertices elsewhere.

All three statements hold for incoming loads by reversing the graph.

## Lowering the order

For a signed load change $c$, put $d=A^{-1}c$. Consider the change from $ta$ to $ta-d$ for $t>0$. Discard all nonpositive coordinates. Assume there are both discarded and surviving coordinates, and that all $i$ with $c_i>0$ are discarded. Every surviving row still receives at least $t$. Order minimality forces
$$
\sum_j(d_j-ta_j)_+ > b^{\mathsf T}c+t\delta.
$$
In particular for nonnegative $c\ne0$, the maximum of $d_i/a_i$ can occur at **every** positive coordinate of $c$ only when $c$ is constant. See [InverseCuts](DirectCH/InverseCuts.lean).

### Exchanges through a shortest cycle

Fix a directed $(q+1)$-cycle $(v_i)$ and let $t(z)$ count how many $v_i$ point to $z$. For a nonempty set $X$ outside the cycle, delete $X$ and add $a_z$ at $v_{i+1}$ for every $v_i\to z$ with $z\in X$. Call an arc $u\to z$ unpaired if there is no $i$ with both $v_i\to z$ and $u\to v_{i+1}$. If no unpaired arc enters $X$, every retained row recovers its lost weight. Therefore
$$
\sum_{z\in X}(t(z)-1)a_z>\delta.
$$
The surplus over the entire exterior is $q+1-W=1+\delta$. A proper part with no unpaired arc leaving it thus has surplus strictly below one. In particular, every exterior vertex can be reached along unpaired arcs from a vertex receiving at least two contacts, and it can reach one sending at least two contacts. [LoadExterior](DirectCH/LoadExterior.lean) also allows arbitrary replacement pairs and compensation between several deleted coordinates.

### Parity of spanning cycle covers

[`Tight.det_negative`](DirectCH/InverseSign.lean) proves $\det(-A)<0$. The proof uses a [signed count of cones](DirectCH/ConeSigns.lean). Start with the columns of $M=-A$ and take their positive average $u=M(a/W)=-\mathbf 1/W$. For each subset $S$ use the centered columns $M_i-u$ on $S$ and the columns $-e_i$ elsewhere. A strictly negative test vector in the positive cone of a nonempty proper mixture would give a smaller weighted failure on $S$. Such mixtures therefore contribute zero.

For the signed count, split each cone by replacing one column at a time with $u$. Replacements paired across subsets differing at that column cancel. A positive separating functional for each proper mixture comes from slightly reducing one demand in the transposed system. At the full subset, centering does not affect the replacement signs or their membership test. This leaves only the all-negative-coordinate cone and the original columns of $M$, forcing the determinant sign.

In the determinant expansion a supported permutation contributes $(-1)^{\#\mathrm{cycles}}$. Thus the number of spanning covers with an odd number of directed cycles is **strictly greater** than the number with an even count. [CycleCoverParity](DirectCH/CycleCoverParity.lean) derives a Hamiltonian cycle whenever three disjoint cycles cannot fit by order.

## Two prices at cutoff three

The following constraints apply to the same least failure for $q=3$, at every order.

### Heavy pairs

Call $x,y$ a heavy pair when $a_x+a_y\ge W-2$. [IndependentPair](DirectCH/IndependentPair.lean) proves that they must be adjacent. Otherwise partition the other vertices into parents assigned to $x$, parents assigned to $y$, and untouched vertices. Write $g,h$ for the first two masses and $A=W-a_x-a_y\le2$. Each untouched vertex hit by $x$ cannot point to any parent assigned to $x$, and similarly for $y$. If the untouched set is nonempty, summing the unit row bounds and the internal weighted arc bound gives
$$
A(2-A)+(g-h)^2<0.
$$
If the untouched set is empty, both groups must have mass one and are anticomplete to one another. Each must supply its unit loads internally and through its assigned vertex. The internal arc bound forces $a_x,a_y>1/2$, also impossible.

For a heavy pair $x\to y$, the same count shows that $a_y$ is strictly greater than twice the total price of the common predecessors. In particular there are at most two vertices priced at least $(W-2)/2$. Three of them would form a transitive triple and violate this last inequality. Every degree-two row points to such a vertex and its two heads are adjacent. Following the later head more than doubles the price. If $R$ is the set of two-out rows, then $a(R)\le W/2$, $b(R)<2$, and at least one of $a(R),b(R)$ is at most one.

### Weighted Seymour

Let $M=\tfrac12\sum_i|a_i-b_i|$, $z_i=\max(a_i,b_i)$ and $m_0=\min_i z_i$. The two orientations have to differ. More precisely,
$$
M < (8+6M)(M-\delta-m_0).
$$
This still requires positive separation at exact mass $W=3$. [SeymourPressure](DirectCH/SeymourPressure.lean) also gives a strict test for each scaled maximum $\max(a_i,tb_i)$ whenever $tb$ exceeds $a$ at some coordinate.

For the estimate, weighted Seymour and minimax give a probability $p$ with $\ell_i=1-p_i-u_i-2v_i\ge0$, where $u_i=p(N^+(i))$, $v_i=p(N^-(i))$. Set $h_i=2v_i+\ell_i$ and $L=\sum b_i\ell_i$. Along an edge $x\to y$ the parents of $x$, the two endpoints and the children of $y$ are disjoint. Thus $p_x+v_x\le h_y$ and $u_x+\ell_x\ge1-2h_y$.

In the first incoming layer $P=N^-(y)$ the total $b$-mass is one. Averaging over $x\in P$ with weights $b_x$, the mass of $N^-(x)\setminus P$ exceeds $1/2$ by the internal arc bound on $P$. On that second layer $u+\ell\ge1-4h_y-2\ell_x$. Comparing the two layers to $\sum b_i(u_i+\ell_i)=1+L$ gives $8h_y+6L>1$ for every $y$.

Now let $Y_i=z_i-a_i$, so $\sum Y_i=M$. By the two exact load equations
$$
\sum z_i-3-\sum p_i z_i
=\sum_i\big(2Y_i v_i+(z_i-b_i)u_i+z_i\ell_i\big).
$$
The right side bounds both $\sum Y_i h_i$ and $L$ from above. Multiply the layer inequality by $Y_i$ and sum to obtain the stated result. The [Lean proof](DirectCH/SeymourLayers.lean) keeps the same probability for all relative scales.

These are necessary conditions. The remaining challenge includes the case of many small prices with a substantial difference between the two vectors. The unrestricted conjecture remains open here.
