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

These are necessary conditions on the same hypothetical failure. A proof that they are incompatible for all $q$ and $m$ is still missing.
