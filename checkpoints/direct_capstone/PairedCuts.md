# Weighted degree products at every cutoff

Fix $q\ge3$. For a digraph $D$ of order at least two and positive vertex weights $w,r$, write $W=\sum w_i$ and $R=\sum r_i$. The [Lean definition](DirectCH/PairedCuts.lean) of `DegreeProduct D q` asks for vertices $i,j$ with

$$
 q^2 w(N^+(i))\,r(N^-(j)) \le (R-r_i)(W-w_j).
$$

The quantifier is over **all** independent choices of $w,r$. The witnesses can coincide and need not be adjacent. The denominators in the equivalent minimum-ratio formulation are positive.

## What Lean proves

For every $M$, the following statements are equivalent by `frac_iff_degreeProduct`.

* The fractional matrix condition `MSubFracCopos q k` holds for every $2\le k\le M$.
* The degree product test holds for every $q$-free digraph at every such order.

The restriction to an initial segment matters in the backwards direction. A first failure of fractional copositivity gives a `PurePSDCriticalCore` on the same adjacency, with positive $w,r$ and $2\le q_0<q$ satisfying

$$
 q_0 w(N^+(i))= R-r_i,\qquad q_0 r(N^-(j))=W-w_j.
$$

Every pair then fails the test at $q$. The established reduction to a maximal critical obstruction gives `literal_CH_of_degreeProduct`. Proving the product test universally would imply the literal conjecture. **Universal validity remains open.**

### From the fractional condition to the two witnesses

Write $B(w)=W^2-\sum_i w_i^2$. This equals the total weight of ordered pairs of distinct vertices and is strictly positive. The clipped fractional inequality at shift $R$ gives

$$
  R^2 \le B(w)+\sum_i \max(0,R-q\,w(N^+(i)))^2.
$$

If $B(w)\le B(r)$, at least one term inside the squares must be at least $r_i$ at its own index. Otherwise the right side is strictly less than $B(r)+\sum r_i^2=R^2$. This yields the forward witness.

Rescale $r$ by $\sqrt{B(w)/B(r)}$. With equal pair masses the forward and reverse arguments both apply. Multiply the two bounds and cancel the common scale. This proves the product inequality for the original weights.

### An individual vertex on every cut

In a critical core the displayed balance equations hold on the full graph, while every proper induced subgraph with at least two vertices satisfies the degree product test by smaller-order induction. Let $S$ be such a vertex set and put $T=V\setminus S$. The theorem `PurePSDCriticalCore.strict_cut` gives either an $i\in S$ with

$$
q_0 w(N^+(i)\cap T)>r(T),\qquad
q\,w(N^+(i)\cap T)\ge r(T)+(q-q_0)w(N^+(i)),
$$

or a $j\in S$ with

$$
q_0 r(N^-(j)\cap T)>w(T),\qquad
q\,r(N^-(j)\cap T)\ge w(T)+(q-q_0)r(N^-(j)).
$$

Indeed, the product bound in $S$ forces at least one of its two factors to be at most the corresponding reference mass. For example, if $q\,w(N^+(i)\cap S)\le r(S)-r_i$, the right side is positive, so the inequality is strict at $q_0$. Subtract from the full balance at $i$ to obtain both bounds. The same reasoning applies in reverse. No bound on the number of vertices of low indegree is used.

## Exact alternatives on one fixed graph

The following equivalences need no freeness hypothesis. By `DegreeProduct.fail_iff_linear` and `fail_iff_integer`, the test fails exactly when there are **positive integers** $w_i,r_i$ with

$$
 r_i + q\,w(N^+(i)) > R\quad\text{for every }i,\qquad
 w_j + q\,r(N^-(j)) > W\quad\text{for every }j .
$$

If every product fails for given real weights, then
$$
\max_j\frac{W-w_j}{q\,r(N^-(j))}
<
\min_i\frac{q\,w(N^+(i))}{R-r_i}.
$$
Multiplying $r$ by any intermediate number makes both systems strict. Now increase both weights by the same scale until the smallest margin exceeds the graph order. Rounding each entry up preserves every strict inequality. This gives the integer-only target `literal_CH_of_integer_pair`.

Conversely, `DegreeProduct.iff_certificate` proves that **passing** the test is equivalent to existence of nonnegative real vectors $p,v$ with $\sum p_i+\sum v_i>0$ and

$$
 p_i + q\,v(N^+(i))\le \sum_a p_a,\qquad
 v_j + q\,p(N^-(j))\le \sum_b v_b.
$$

The two totals may differ. If $A$ is the adjacency matrix, these inequalities say $H(p,v)^\top\ge0$ for the symmetric matrix
$$
 H=\begin{pmatrix}J-I&-qA\\-qA^\top&J-I\end{pmatrix}.
$$
Failure requires $H(r,w)^\top<0$. Pairing with a nonzero nonnegative certificate rules this out by symmetry. For the converse use finite minimax. A nonnegative strict failure can be made positive by scaling up and adding one to every coordinate.

## Reproduction and scope

[The checker](check_degree_product.py) takes adjacency rows as integer bit masks. SciPy proposes vectors, and the checker recomputes the inequalities with Python integers. It tries strict margins first and can reconstruct a boundary ray using exact linear algebra. Failure to reconstruct either witness raises an error. A solver status alone gives no conclusion. Run `python check_degree_product.py` in an environment with NumPy, SciPy and SymPy.

The Colab run verified 240 seeded maximal graph samples at cutoffs three through eight, 30 tight circulants, the order-eight deletion example and CE13 through CE16. Six forbidden cycles of length $q$ exercised the strict overload branch. These are finite checks and the sampled graphs may repeat.

The order-eight masks are $(44,1,24,176,130,208,6,66)$. Colab returned
$$
 p=(9,9,1,1,3,7,2,4),\qquad v=(9,9,2,4,7,3,1,1).
$$
`DegreeProduct.prime_eight` uses `of_integer_certificate` and kernel reduction to check these vectors and conclude the product inequality for all positive real weights on that graph. The other sample certificates are checked by the Python script only.
