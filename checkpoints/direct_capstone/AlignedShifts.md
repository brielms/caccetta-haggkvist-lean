# Signed prices at shifts proportional to total mass

For a binary adjacency matrix $A$, write $W=\sum_i x_i$ and
$$
\Phi_q(A,x,t)=\sum_i(t-q(Ax)_i)^2-t^2+W^2-\sum_i x_i^2.
$$

**Equivalence.** Fix $q\ge3$ and any order bound $M$. [AlignedScalar.lean](DirectCH/AlignedScalar.lean) proves `frac_iff_alignedScalar`. The following conditions are equivalent on all $q$-free digraphs of orders $2$ through $M$.

1. For every fractional matrix $0\le B\le A$, every $x\ge0$ and every real $t$, one has $\Phi_q(B,x,t)\ge0$.
2. For every real $x$ with $x_i x_j\ge0$ whenever $i,j$ are nonadjacent, and every $\lambda$ with $\lambda^2+1\le q\lambda$, one has $\Phi_q(A,x,\lambda W)\ge0$.

The first condition is the usual minimized form on the simplex by homogeneity and minimization in $t$. The second uses the full binary matrix. It includes the [fixed slice](SliceNonedgeSPN.md) $\lambda=1$. The [ten-vertex example](NonedgeSPN.md) has $W=4$, $t=-5$, so its failing ratio is outside the interval. All the signed tests in the second condition hold unconditionally through order $2q+2$.

## Why signs can be removed

[SignedSlice.lean](DirectCH/SignedSlice.lean) proves the first implication by extracting a clipped scalar failure from any signed failure. Discard zero coordinates. Opposite signs must be adjacent. For each remaining vertex $i$ let $b_i$ be the absolute mass of its opposite-sign successors. On an arc $i\to j$ of the same sign, every opposite-sign successor $k$ of $j$ must also be a successor of $i$. Otherwise $k\to i\to j\to k$ is a triangle. Thus $b_i\ge b_j$.

Group vertices with the same sign $\sigma_c$ and the same $b_c$. Write $m_c=\sum_{i\in c}|x_i|$, $B=\sum_c m_c^2$, and put
$$
t_c=\sigma_c\lambda W+q\left(b_c-\sum_{d:\,\sigma_d=\sigma_c,\, b_d<b_c}m_d\right).
$$
For a vertex in class $c$, the clipped residual on that class, with prices $|x_i|$ and shift $(t_c)_+$, is at most $|\lambda W-q(Ax)_i|$. Indeed we have charged every lower class of the same sign as a successor, and counted the opposite-sign successors exactly.

Counting each pair between different classes once gives
$$
2\sum_c m_c t_c=qB-(q-2\lambda)W^2.
$$
Consequently $\sum_c(t_c)_+^2+W^2\ge B+\lambda^2 W^2$. If $B\ge W^2$, sum $2\lambda m_c t_c\le\lambda^2 m_c^2+(t_c)_+^2$ and use $(q\lambda-\lambda^2-1)(B-W^2)\ge0$. If $B<W^2$, choose a vertex of the sign of $W$ minimizing $b_i$ among that sign. Its class has $t_c\ge\lambda|W|$.

Summing the residual estimates now gives a negative clipped value on one class of at least two vertices. The clipped value uses $\max(0,t-q(Ax)_i)$ in each square and is attained by thinning the rows individually. Mixed signs force a strict reduction in order.

## Why the interval is sufficient

At the first fractional failure the critical binary matrix has $s=q_0\in[2,q)$, $w>0$ of total one and $p>0$ of total $P$ satisfying
$$
sAw=P\mathbf1-p,\qquad sA^\top p=\mathbf1-w,\qquad
1-\|w\|^2=P^2-\|p\|^2>0.
$$
Every vertex has a parent, so $w_i\le P/2$ and $1\le P^2+P/2$. Hence $P>3/4$. Reversing the critical core replaces $P$ by $1/P$, giving $P<4/3$. For $\lambda=qP/s$ this implies $3/4<\lambda<2q/3$ and $\lambda^2+1<q\lambda$. The residuals at the integer cutoff are exactly $(q/s)p$, still strictly positive, with total $\lambda$. Therefore
$$
\Phi_q(A,w,\lambda)=\big(1-(q/s)^2\big)(1-\|w\|^2)<0.
$$
This proves the converse and locates a positive rank-one witness strictly inside the interval.

## Vector prices

Let $C=J-I$, $E=C-A-A^\top$, and $\Delta=q\lambda-\lambda^2-1$. The matrix of the form at this ratio has the identity
$$
M_\lambda=(\lambda C-qA)^\top(\lambda C-qA)+\lambda q E-\Delta C.
$$
[AlignedVector.lean](DirectCH/AlignedVector.lean) tests this on Gram matrices of vectors $v_i$ whose inner products are nonnegative on nonedges. This holds at both endpoints for every oriented graph. Throughout the interval a strict failure requires
$$
\sum_i\|v_i\|^2<\|V\|^2,\qquad
\left\|\lambda V-q\sum_{j\in O_i}v_j\right\|^2<\lambda^2\|V\|^2
\quad\text{for every }i,\qquad V=\sum_i v_i .
$$
In particular a sink rules it out. So does a universal source $s$. For the upper endpoint $L$, replace $v_s$ by $v_s-(1-\lambda/L)V$ and the ratio by $L$. The shift and all row residuals stay fixed. The trace bound ensures that the objective cannot increase. All required inner products stay nonnegative, since the source has no nonneighbors. This contradicts endpoint positivity.

[AlignedClosure.lean](DirectCH/AlignedClosure.lean) gives the implications to the fractional condition and literal CH. On a critical core, at **any** fixed ratio, nonnegativity on strictly positive scalar prices implies full PSD. Indeed a negative coordinate of a vector test is also negative after free minimization of the shift, so the sign-change theorem makes it strictly one sign on the entire support. The converse from the scalar to the vector test on arbitrary graphs is open. So is the universal scalar inequality.
