# Paying for ordered pairs with nonedges

Let $A$ be a binary adjacency matrix, $C=J-I$, $E=C-A-A^\top$ and $B(z)=(\sum z_i)^2-\sum z_i^2$. The entries of $E$ mark ordered nonedges in an oriented graph. Set $\rho=q(q-2)$.

## The question

For a $q$-free graph, $q\ge3$, do all nonnegative $x,z$ satisfy
$$
 Ax\ge Cz\qquad\Longrightarrow\qquad x^\top E x\ge \rho B(z)\,?
$$

[EnergySubstitution.lean](DirectCH/EnergySubstitution.lean) proves `literal_CH_of_pairBound`. A proof on all strongly connected graphs suffices for full literal CH. The universal inequality remains open. It is sharp on $C_{qr+1}(1,\ldots,r)$ with $x=q\mathbf1$, $z=\mathbf1$. For the constant prices $x=(n-1)\mathbf1$, $z=r\mathbf1$, the hypothesis just asks that every outdegree be at least $r$. Then the conclusion bounds the number of arcs $e$ by
$$
 (n-1)(n(n-1)-2e)\ge q(q-2)n r^2.
$$
Using $e\ge nr$ gives $(n-1-qr)(n-1+(q-2)r)\ge0$.

## Equivalent minimization on one graph

Define
$$
 K^+(x,t)=\rho\left(\sum_i(t-(Ax)_i)_+^2-t^2\right)+x^\top E x .
$$
For $n\ge2$, [PairEnergy.lean](DirectCH/PairEnergy.lean) proves `pairBound_iff_clipped`. The two-price inequality is equivalent to $K^+\ge0$ for all $x,t\ge0$. In one direction take $t=\sum z_i$. The row deficits are at most $z_i$. In the other, fix $x$ and write $d=Ax$. Take a root $a$ of
$$
 \sum_i (a-d_i)_+=a
$$
between $\min_i d_i$ and $\sum_i d_i$. The saved quantity $t^2-\sum_i(t-d_i)_+^2$ is maximal there. To see this, increase $t$ to at least $\min_i d_i$, then compare each clipped square with its tangent at $a$. The row attaining $\min_i d_i$ contributes the entire quadratic remainder $(t-a)^2$. Now use $z_i=(a-d_i)_+$. Homogeneity leaves only the test at $t=1$.

The bound survives **arc deletion** and **modular substitution**. For a substitution at vertex $i$, contract the module to a vertex of price equal to the sum of its prices. Let $s$ be $t$ minus the outgoing load at the contracted vertex. The exact decomposition is
$$
 K^+_{\rm full}(x,t)=K^+_{\rm contracted}(\bar x,t)+K^+_{\rm module}(x|_{\rm module},s_+).
$$
For the unclipped energy $K$ the same identity uses $s$ in place of $s_+$. These rules apply repeatedly. In particular the bound holds on arbitrary iterated substitutions of the interval circulants below and their spanning subgraphs.

## Relation to the signed and vector problems

Let $\lambda^2+1\le q\lambda$, $d=\lambda(q-\lambda)$, $X=\sum x_i$. For a free shift $u$, define
$$
 G_\lambda(x,u)=\Phi_q(A,x,u)+\frac{(u-\lambda X)^2}{d}.
$$
[CorrectedScalar.lean](DirectCH/CorrectedScalar.lean) proves `frac_iff_strong_corrected`. Through any fixed order, the original fractional condition is equivalent to $G_\lambda\ge0$ on **strongly connected** $q$-free graphs, for every admissible $\lambda$, free $u$ and signed scalar $x$ with $x_i x_j\ge0$ on nonedges. Here $A$ is binary. The correction vanishes at the [proportional shifts](AlignedShifts.md).

The reduction uses two identities. First, with $R=u\mathbf1-qAx$,
$$
 dG_\lambda+(d-1)u^2=
 \|R-\lambda x\|^2+(d-1)\|R\|^2+q\lambda x^\top E x .
$$
Under restriction to a terminal strongly connected component, the retained residuals stay fixed and every omitted cost is nonnegative. [AlignedClosed.lean](DirectCH/AlignedClosed.lean) proves this even after summing over vector coordinates provided that the inner products on nonedges are nonnegative. Second, for the sign classes used in [SignedSlice.lean](DirectCH/SignedSlice.lean), the free shift gives $2\sum_c m_c t_c=q(\sum_c m_c^2-X^2)+2uX$. At a failure some $x_i$ has the sign of $u$ unless $u=0$. The class minimizing the opposite-sign outgoing mass on that side gives $\sum_c(t_c)_+^2\ge u^2$. The bound $2\lambda\sum m_ct_c\le\lambda^2\sum m_c^2+\sum(t_c)_+^2$ gives the complementary estimate. Together they pay for all class terms after adding the correction.

[EnergyComparison.lean](DirectCH/EnergyComparison.lean) proves the exact identity
$$
 (q-2)d\,G_\lambda(x,qt)=
 (q-2)\|q(t\mathbf1-Ax)-\lambda x\|^2+
 q(d-1)K(x,t)+q(\lambda-1)^2x^\top E x .
$$
For signed scalar prices flip both signs if needed so that $t\ge0$. Replacing $x$ by $x_+$ and clipping the residuals gives $K^+(x_+,t)\le K(x,t)$ when the products on nonedges are nonnegative. This explains sufficiency. No equivalence between $K^+\ge0$ and the original fractional condition is asserted.

## Unconditional families

[NonedgePacking.lean](DirectCH/NonedgePacking.lean) uses two families of permutations. For each label $i$ pack $q$ disjoint outgoing neighborhoods avoiding $i$ and $q-2$ disjoint outgoing neighborhoods contained in the nonneighbors of $i$. For each position in either family the row index must run through all labels once as $i$ varies. Write $p_a,r_b$ for the permutations and $Z=\sum z_i$. Then
$$
 x_i\le X-qZ+\sum_a z_{p_a(i)},\qquad
 (Ex)_i\ge(q-2)Z-\sum_b z_{r_b(i)} .
$$
Multiplying the second inequality by $x_i$ and applying the first one to the subtracted term gives the result by $\sum_i z_{p_a(i)}z_{r_b(i)}\le\sum_i z_i^2$.

[IntervalPacking.lean](DirectCH/IntervalPacking.lean) supplies these permutations on $C_n(1,\ldots,r)$ for **every** $n\ge qr+1$. [VectorPacking.lean](DirectCH/VectorPacking.lean) proves the unclipped $K$ bound at every vector shift with signs required only on nonedges. Partition each cyclic translation into $q$ blocks of length $r$ and $n-qr$ singletons. Every singleton is nonadjacent to every vertex of each of the middle $q-2$ blocks. [NonedgeCirculant.lean](DirectCH/NonedgeCirculant.lean) additionally proves pure PSD at the sharp order, even without the sign restriction, by covering each complementary row with $q-1$ permuted outgoing rows. A fractional cover with the same row and column totals also suffices.
