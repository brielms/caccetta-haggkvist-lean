# Neighborhood rows on completed supports

## An exact all-cutoff reduction

Extend a finite $q$-free digraph on the same vertices by greedily adding arcs that preserve $q$-freeness. A missing arc $j\to i$ in the resulting graph must have an old return walk $i\leadsto j$ of length less than $q$. Indeed, a shortest cycle using the newly added arc uses it once. For $q\ge2$ this gives, at each root $i$,

$$
B^+_{\le q-1}(i)\ \dot\cup\ N^-(i)=V\setminus\{i\}.
$$

The ball contains positive distances only. The two sets are disjoint by $q$-freeness. Consequently the neighborhood score matrix on a completed support is exactly $J-I-qA$. For literal CH it suffices to prove the unrestricted weighted neighborhood row test on these supports. To descend to the original graph use $w_i+q(Aw)_i\le\sum_j w_j$ at the selected root. Deleting arcs only decreases its left-hand side. Conversely literal CH implies the supported integer row test on every completed graph by the cyclic-block reduction. Lean checks both directions in `literal_CH_iff_shortReturnComplete_neighborhood`.

For $q=3$ every missing unordered pair has a two-step path in each direction. Their internal vertices are distinct, and the four vertices form an induced directed square. Thus $B_2=J-I-A-A^\top$.

## Choosing roots on opposite corners

Let $p$ be a mixture of measures that give mass $1/2$ to each end of a nonedge. Seek $p+3A^\top p\le\mathbf1$. By finite minimax such a mixture exists exactly when every price vector $w\ge0$ admits a nonedge $\{i,j\}$ with

$$
c_i+c_j\le2\sum_v w_v,\qquad c_i=w_i+3(Aw)_i.
$$

This is a sufficient open target on strongly connected, prime, completed supports with more than one vertex. Here a module is a set whose vertices have identical incidences with every outside vertex, and prime excludes proper modules of size at least two. To see sufficiency, take a smallest support without an ordinary one-sided root distribution at cutoff three and complete it. In a proper sink component a certificate extends by zero. If the support has a proper module, take ordinary certificates $p$ on the quotient and $p^i$ inside each fiber. The mass $p_i p^i_x$ at vertex $x$ of fiber $i$ has head load at most $p_i+3\sum_{k\to i}p_k\le1$. Both reductions contradict minimality. A singleton has its own certificate. The same calculation preserves the pair construction when the quotient uses pairs, by choosing an internal root independently at each end.

**Why use opposite corners?** On the six-vertex graph with zero-based outgoing bitmasks $(2,20,8,17,32,5)$, every cycle alternates between even and odd vertices. Price the three even vertices at $1/3$ each and the others at zero. Then $c_i=1/3$ on even vertices and $2$ on odd vertices. Every mixture of uniform cycle measures has price $7/6$. Uniform mass on the three even vertices satisfies all six head bounds and is a mixture of opposite corners. Another restriction asks the two roots to have disjoint successor sets. On parts $X,Y$ indexed by $\mathbb Z/7$, orient $x_i\to y_j$ for $j-i\in\{0,1,3\}$ and orient the remaining cross edges the other way. Every pair within either part shares a successor. There are no disjoint-successor nonedges. Uniform mass has maximum head load $13/14$. Allowing shared successors retains the construction below.

### The bipartite case at all orders

Every strongly connected oriented bipartite graph with at least two vertices admits the pair certificate. Complete its cross edges in either direction. Let $R_{ij}=1$ for $x_i\to y_j$ and $0$ for $y_j\to x_i$. Take optimal strategies in the finite matrix game with the row player minimizing. For distributions $a,b$ and value $v$ we have $R^\top a\le v\mathbf1$ and $Rb\ge v\mathbf1$. Each $x_i$ has an outgoing edge, so $a_i\le v$. Each $y_j$ has one, so $b_j\le1-v$. In particular $0<v<1$.

We can also require every atom of both strategies to be at most $1/2$. If $v\le1/2$, the row strategy already qualifies. If a column atom exceeds $1/2$, lower it to $1/2$ and distribute the excess proportionally to the other atoms. Every row missing the heavy column gains or stays fixed, and every row seeing it still gets at least $1/2\ge v$. The new column strategy obeys both atom bounds. For $v>1/2$ apply the same argument with the parts interchanged to the game $1-R^\top$, of value $1-v$.

Give root mass $(1-v)a_i$ to $x_i$ and $v b_j$ to $y_j$. At every head its own mass is at most $v(1-v)$ and its incoming mass is at most $v(1-v)$. Its total load is at most $4v(1-v)\le1$. Within each part, a probability vector with atoms at most $1/2$ is a mixture of uniform pairs. Indeed the extreme points of the capped simplex have two coordinates $1/2$, since two coordinates strictly between their bounds can be perturbed in opposite directions. Mixing the part distributions gives the claimed pair certificate. Deleting the extra cross arcs preserves it.

## Balanced weights and transport between layers

Write $d_i=(Aw)_i$, $b_i=w(N_k^+(i))$, and $\mu_i=w_i d_i$. If a nonnegative matrix $F$ has both marginals $\mu$ and its positive entries satisfy $d_j\le b_i$, then

$$
\sum_i w_i b_i\ \ge\ \sum_i w_i d_i.
$$

For positive $d_i$, multiply $b_i/d_i\ge d_j/d_i\ge 1+\log d_j-\log d_i$ by $F_{ij}$ and sum. Equal marginals cancel the logarithms. Lean checks this in `weighted_layer_of_transport`. For a balanced positive support, vertices with zero outgoing weight also have zero incoming weight and can be discarded. For a Fisher lottery, skew symmetry makes the Fisher inequality an equality at every positive atom. Passing to positive support preserves all one-step weights. For layer two extra intermediate vertices can only increase the second-neighborhood weight.

For balanced weights on an oriented graph with no transitive triangles, take $F_{ij}=w_i A_{ij} w_j$. On every arc $i\to j$, every successor of $j$ is an exact second neighbor of $i$. This proves the balanced quadratic inequality on this class, including nonregular Eulerian graphs. More generally, suppose every walk of length $k$ in the weighted support has endpoints at distance exactly $k$ in the graph where the layer is measured. Start the chain $P_{ij}=A_{ij}w_j/d_i$ with mass $\mu$. Balance gives $\mu P=\mu$. The joint mass of its initial and $(k-1)$-st vertices satisfies the transport hypothesis. This proves the inequality separately for each such layer.

**A failed strengthening and its repair.** The single transport test would force $b_i\ge r$ at every vertex of a regular graph of degree $r$ with unit weights. For every $r\ge4$, substitute independent parts of size $r-1$ and directed $r$-cycles alternately into a directed four-cycle. The graph is 3-free with in- and out-degree $r$ everywhere. Roots in small parts have $b_i=r-1$ and roots in large parts have $b_i=r+1$.

Apply transport on the quotient and add the internal inequalities. At the alternating sizes $(r,r-1,r,r-1)$ as quotient weights, all four $\mu_i=r(r-1)$, and $b_i=d_{i+1}$. Send $\mu_i$ one step clockwise. Each directed cycle fiber has equal adjacent and second-neighborhood mass at unit weights. The independent fibers contribute zero. The total second-neighborhood surplus is exactly $2$.

This repair works for arbitrary iterated substitutions at layer two. The quadratic surplus is the sum of the quotient surplus at the fiber masses and the individual fiber surpluses. An exact two-step walk within a fiber cannot use an external vertex, and external second neighbors are determined by the quotient. Balanced weights on the parent are balanced on every positive-mass fiber and on the positive quotient. The difference between the incoming and outgoing internal weights is constant on the positive vertices of each fiber. Its weighted sum is zero by skew symmetry, forcing the constant to vanish. Thus transport may be discharged independently on the quotient and fibers, including when no parent transport exists.

## A vertex inequality without balance

For positive weights write $d_i=w(N^+(i))$, $e_i=w(N^-(i))$ and $b_i=w(N_2^+(i))$. A sink immediately satisfies $e_i+b_i\ge2d_i$. Otherwise all $d_i>0$ and at least one arc $i\to j$ satisfies

$$
e_i d_j\ \ge\ d_i^2 .
$$

Indeed, the sums of $w_i w_j e_i/d_i^2$ and $w_iw_j/d_j$ over arcs both equal $\sum_i w_i e_i/d_i$. Lean checks the general flow statement in `exists_arc_degree_product`. In an oriented graph without transitive triangles, every successor of $j$ is an exact second neighbor of $i$. Hence $b_i\ge d_j$, and $e_i+b_i\ge e_i+d_j\ge2d_i$. This proves the weighted vertex form of Target 1 on this class, including unequal in- and out-degrees. Lean checks the graph theorem in `vertex_sum_of_no_transitive_triangle`. For nonnegative weights restrict to the positive support and then restore vertices. Restoring a vertex can add a two-step route, and direct adjacency between supported vertices stays fixed.

With transitive triangles, use the same arc but allow overlap. It suffices to find an arc satisfying both

$$
e_i d_j\ge d_i^2,\qquad (d_j-b_i)d_j\le(d_j-d_i)^2.
$$

The second bound gives $b_i\ge2d_i-d_i^2/d_j$, precisely what the first bound can pay. In neighborhood terms $d_j-b_i$ is the common-successor weight of $i,j$ less the weight of second neighbors of $i$ missed by $j$. Thus the square of the degree difference absorbs some uncovered overlap. This test permits transitive triangles even when $d_i=d_j$, provided the missed second neighbors cover the overlap. It is exact on the tight circulants with uniform weights. An eleven-vertex strong prime completion with positive integer prices separates the two bounds at every arc. Its fair-pair certificate pays every head. The same account proves the pair theorem for disconnected nonedge graphs and gives a return-path construction using proper induced certificates. [Proofs and exact witnesses](CompletedPivots.md)

## From quadratic inequalities in the fibers to a vertex inequality in the parent

Let a quotient have positive fiber masses $s_i$, outgoing mass $d_i>0$, second-neighborhood mass $b_i$ and incoming mass $e_i$. Set $H_i=d_i/\sum_{i\to j}s_j/d_j$, the weighted harmonic mean of the successor degrees. On the full substituted graph give each vertex $x$ in fiber $i$ root weight $w_x/d_i$. Write $\Delta_i=(w^i)^\top(B_2^i-A_i)w^i$. The following is an exact identity, with no balance assumption on the quotient:

$$
\sum_{i,x}\frac{w_x}{d_i}\big((B_2+A^\top-2A)w\big)_x
=\sum_i\frac{\Delta_i}{d_i}
+\sum_i\frac{s_i}{d_i}
\left[b_i-H_i+\frac{(d_i-H_i)^2}{H_i}\right].
$$

Split each row into its internal and external contributions. The weighted internal skew sum is zero. On the quotient, reversing the order of summation gives $\sum_i s_i e_i/d_i=\sum_{i\to j}s_i s_j/d_j=\sum_i s_i d_i/H_i$. Completing the square gives the formula. Thus balanced layer transport inside the fibers supplies the first term. For example, if every quotient arc $i\to j$ satisfies $b_i\ge d_j$, the second term is nonnegative for every positive price vector. This proves an actual vertex inequality on the parent with potentially unequal in- and out-degrees. The square term also allows $b_i<H_i$.

**All cutoffs on cyclic blowups.** Let the quotient be a directed cycle of length at least $q+1$. Take $q$-free fibers and use the aggregate internal surplus $\Delta_i^{(q)}=(w^i)^\top(B_2^i+\cdots+B_{q-1}^i-(q-2)A_i)w^i$. Set

$$
h_i=\prod_{\ell=1}^{q-2}s_{i+\ell}^{-(q-1-\ell)}
$$

and give each vertex $x$ root weight $w_xh_i$. External distances follow the cycle, and no walk of length at most $q-1$ can exit and return to its fiber. Moving the incoming term forward by one index, the total weighted parent score is

$$
\sum_i h_i\Delta_i^{(q)}
+\sum_i s_i h_i s_{i+1}
\left[\frac{h_{i+1}}{h_i}+\sum_{k=2}^{q-1}\frac{s_{i+k}}{s_{i+1}}-(q-1)\right].
$$

The $q-1$ positive entries inside each arithmetic mean have product one by the choice of $h_i$. Each bracket is nonnegative. At $q=3$ the external term is exactly $\sum_i s_i(s_{i+1}-s_{i+2})^2/(s_{i+1}s_{i+2})$. For unit-weight cyclic fibers with steps $1,\ldots,a_i$ and $q a_i<s_i$, every internal layer through $q-1$ has size $a_i$, so $\Delta_i^{(q)}=0$. This gives an explicit root average at the exact cutoff on the entire imbalanced regularization family, for all degrees and all $q\ge3$.

**Branching quotients.** The same construction proves the weighted vertex inequality at every cutoff on any oriented graph where all forward walks through length $q-1$ are geodesic. In fact it suffices that, for every walk $i=v_0\to\cdots\to v_{q-2}$,

$$
\prod_{t=1}^{q-2}d_{v_t}\ \le\ \prod_{k=2}^{q-1} b_{k,i},\qquad
b_{k,i}=w(N_k^+(i)).
$$

The geodesic assumption puts every successor of $v_t$ in layer $t+1$ of $i$, giving this bound factor by factor. Work on positive weights and handle a sink immediately. Define $h_i$ as the minimum over walks $i=v_0\to\cdots\to v_{q-3}$ of $\prod_{t=0}^{q-3}d_{v_t}^{-(q-2-t)}$. On an arc $i\to j$, prepend $i$ to a minimizing walk at $j$ and discard its last vertex to bound $h_i$ from above. Cancellation gives

$$
\frac{h_j}{h_i}\ \ge\ \frac{d_i^{q-2}}{\prod_{t=1}^{q-2}d_{v_t}}
\ \ge\ \frac{d_i^{q-2}}{\prod_{k=2}^{q-1} b_{k,i}}.
$$

The first term in the following sum is a weighted average of these ratios. Its product with the other $q-2$ terms is at least one. Therefore

$$
\frac{\sum_{i\to j}w_j h_j}{d_i h_i}+\sum_{k=2}^{q-1}\frac{b_{k,i}}{d_i}\ \ge\ q-1.
$$

Multiply by $w_i d_i h_i$ and sum over $i$. Exchanging the endpoints in the first double sum gives $\sum_i w_i h_i w(N^-(i))$. Thus some root satisfies the all-cutoff vertex inequality with its actual incoming mass. All root multipliers are rational for rational prices. The same proof on a quotient adds $\sum_i h_i\Delta_i^{(q)}$ for the fibers when the quotient is $q$-free.

## The remaining price inequality on one square

Write $X,Y$ for the two diagonals of an induced directed square $C$. For $z$ outside the square put $k_X(z)=|N^-(z)\cap X|$, $k_Y(z)=|N^-(z)\cap Y|$, and $k=k_X+k_Y$. One of its diagonals is affordable exactly when

$$
\sum_{z\notin C}(3k(z)-4)w_z
\ \le\
\left|2\big(w(Y)-w(X)\big)+3\sum_{z\notin C}\big(k_X(z)-k_Y(z)\big)w_z\right|.
$$

Indeed the two diagonal prices are $s_X=\sum_{i\in X}c_i$ and $s_Y=\sum_{i\in Y}c_i$. Their sum on internal vertex weights is exactly $4w(C)$, and their difference gives the expression inside the absolute value. Use $2\min(s_X,s_Y)=s_X+s_Y-|s_X-s_Y|$. The left side is the excess charge from outside vertices under uniform square averaging. The correction is precisely the gain from choosing the cheaper diagonal.

Every nonedge in a completed graph occurs on a square, so it suffices to find one square satisfying this inequality for each price vector on a nonbipartite strongly connected prime completion. Under a strict failure on all squares, the vertices with $c_i\le\sum_v w_v$ form a clique, hence a transitive tournament. Relative to its transitive order every outside vertex adjacent to the whole clique fits at a single cut, since an inversion would make a directed triangle. This gives a constrained set of vertices on which to search for a redistribution of price.
