# One coherent coordinate and the weighted directed girth game

**Directed Algebraic and Topological Graph Theory · Pillar 69**

## Abstract

On every interval substitution used in Pillar 60, including its prime extensions at equality and strict slack, the one-coordinate entropy is exactly \(\log q\). This holds over the complex field. With two real coordinates it is strictly smaller on the examples of that paper. Thus neither phases nor simultaneous retuning of all matrix entries on those graphs can absorb the second coordinate. The proof bounds a diagonal entry of a compressed exponential by a resolvent whose pole is chosen from the total trace.

We give a transfer theorem for cyclic substitution, equality rigidity, a supermodular certificate for weighted CH, a differential classification of supermodularity up to any prescribed matrix order, and an exact four-site classification for a specified majorization method. Nonnegative operator-convex functions pass the hereditary game even when they fail the four-site test. The unrestricted \(Q_1\) question remains open here. At each fixed cutoff it is equivalent to the assertion on strong prime irregular nonnormal graphs of strict scalar slack. It is also equivalent to each of the three sufficiency arrows from \(W,E,F_1\).

## 1. Games, compressions and supermodular tests

Throughout, \(q\ge2\) is integral, \(g=q+1\), and \(D=(V,E(D))\) is finite, simple and nonempty. Freeness excludes closed directed walks of positive length at most \(q\). Write \(A\) for tail-row adjacency, \(O_i,I_i\) for successors and predecessors, \(C_i=V\setminus\{i\}\), \(J\) for the all-ones matrix and \(\Delta\) for the probability simplex. Our conventions follow [Pillar 52, §7](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) and [Pillar 60, §§2–3 and 6](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md). Put
\[
 M=I+qA,\qquad v=\max_{w\in\Delta}\min_i(Mw)_i
 =\min_{p\in\Delta}\max_j(M^\top p)_j,\qquad W=[v\le1].
 \tag{1.1}
\]
A hyperplane separating the convex hull of the columns from the open orthant strictly above the first value has a nonnegative normal, which normalizes to \(p\). The reverse bound is averaging. Hereditary \(W\) means this test passes on every nonempty induced subgraph. Also \(\det M\equiv1\bmod q\).

We compress before applying functional calculus. On a direct sum with \(a\) coordinates per vertex put
\[
 Z_H(S)=\operatorname{tr}\exp H[S],\qquad
 \exp\Gamma_a=\inf_{H=H^*}\max_i Z_H(C_i)/Z_H(O_i),\qquad
 Q_a=[\Gamma_a\ge\log q].
 \tag{1.2}
\]
The empty trace is zero. Ratios are used on sinkless graphs. Inequalities without division also cover sinks. Superscripts \(\mathbb R,\mathbb C\) indicate the allowed field, with complex the default. We use the variational identity of Pillar 52, Theorem 7, as the definition of the value here. Testing diagonal \(H_{ii}=\log w_i\) for all positive \(w\) gives \(Q_1^{\mathbb R}\Rightarrow W\) by continuity of the linear scores.

For a nonnegative convex scalar function \(f\) on an interval containing the spectra, write \(F(S)=\operatorname{tr} f(H[S])\). Whenever \(S\subseteq B\),
\[
 F(S)\le\operatorname{tr}(\Pi_S f(H[B])).
 \tag{1.3}
\]
Expand each eigenvector of the smaller matrix in an eigenbasis of the larger and use scalar Jensen. For strictly convex \(f\), equality means exactly that the smaller subspace reduces the larger compression. Thus disjoint sets have total trace at most the trace on their union. The argument applies to fractional packings with coordinate loads at most one. Pinching into orthogonal blocks can only decrease the trace.

The packing condition \(K\) requires \(p\in\Delta\), \(\lambda\ge0\) with
\[
 \lambda_{hi}=0\quad(h\in O_i),\qquad
 \sum_{i:j\in O_i}\lambda_{hi}\le p_h,\qquad
 \sum_h\lambda_{hi}=q p_i.
 \tag{1.4}
\]
Apply (1.3) inside \(C_h\), weight by \(\lambda_{hi}\), and sum to obtain \(q\sum p_i F(O_i)\le\sum p_i F(C_i)\). This works for all block sizes.

We record [Pillar 60, Proposition A](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md), including the quantifier needed below. A normalized function has value zero on the empty set. A supermodular function satisfies \(h(X)+h(Y)\le h(X\cup Y)+h(X\cap Y)\).

**Proposition 1.** Under hereditary \(W\) there exists a single probability \(p\) with
\[
 \sum_i p_i\big(h(C_i)-qh(O_i)\big)\ge0
 \quad\text{for every normalized monotone supermodular }h.
 \tag{1.5}
\]
In particular for \(I_T=\bigcap_{j\in T}I_j\),
\[
 \ell(T)=1-p(T)-q p(I_T)\ge0\qquad(\varnothing\ne T\subseteq V).
 \tag{1.6}
\]

**Proof.** First prove existence of one good row for a given \(h\). Take a smallest induced failure, allowing restriction of the graph and a fresh choice of function. Subtract the modular singleton terms from \(h\). The remainder is supermodular and monotone by increasing one-element increments, and vanishes on singletons. Use as generators the singleton indicators and this remainder if nonzero. Minimize \(b(V)\) over nonnegative combinations subject to \(qb(O_i)+b(V)-b(C_i)\ge1\) for all \(i\). Rescaling \(h\) gives cost below one. Every generator has positive cost, so a compact sublevel contains an optimum. One with fewest positive terms uses at most \(|V|\) terms. Otherwise a dependence among its constraint columns allows perturbations of both signs at constant cost by optimality, up to a vanishing coefficient. If a singleton \(j\) is missing, \(b(\{j\})=0\), and \(b'(S)=b(S\cup\{j\})\) on the remaining graph preserves normalization and the strict failure. The one-point graph cannot fail. Hence all singletons occur, leaving only a modular function, contrary to \(W\). Finally take the compact polytope of these functions normalized by \(h(V)=1\). Finite minimax against its vertices gives (1.5), since mixtures are again admissible. Apply it to \([T\subseteq S]\) for (1.6). \(\square\)

Thus any such \(h\) with \(h(O_i)\ge F(O_i)\) and \(h(C_i)\le F(C_i)\) suffices. The two directions of comparison matter. Nothing in Proposition 1 assumes that the weighted conjecture is true for all free graphs.


## 2. A single shared coordinate

### 2.1. A compression bound at half the trace

**Theorem 2.** Let \(B=B^*\) have a distinguished **one-dimensional** coordinate \(y\), with nonempty complement \(U\). Define \(d=Z_B(U)\), \(t=Z_B(U+y)-d\), and \(m=\max\{t,(d+t)/2\}\), where \(+y\) means adjoining \(y\). For every \(S\) containing \(y\),
\[
 \big(e^{B[S]}\big)_{yy}
 \ \le\ m\,\big((1+\log m)I-B\big)^{-1}_{yy}
 \ \le\ m .
 \tag{2.1}
\]
When \(d=t\), equality between the extremes requires that \(e_y\) be an eigenvector of \(B\) with eigenvalue \(\log t\). This condition suffices as well. The constant at \(d=t\) is sharp already on a diagonal matrix.

**Proof.** Subtract \((\log m)I\) and denote the resulting matrix by \(L\). The trace of \(e^L\) is at most two, and \(\lambda_{\max}(L)\le\log2<1\). The inequality \(e^x\le(1-x)^{-1}\) for \(x<1\) follows from \(\log(1-x)\le-x\). The inverse of the compression of a positive definite matrix is bounded above by the compression of its inverse, by completing the square in the eliminated coordinates. These facts give the first bound.

Let \(a_1\ge\cdots\ge a_N\) be the exponential eigenvalues of \(L\), and \(b_1\ge\cdots\ge b_{N-1}\) those of \(L[U]\). Put \(b_N=0\). By codimension-one interlacing the intervals in \(E_*=\bigcup_{j=1}^N[b_j,a_j]\) have disjoint interiors. Their total length is \(t/m\). The cofactor formula gives
\[
 \log ((I-L)^{-1})_{yy}
 =\int_0^2\big({\bf1}_{E_*}-{\bf1}_{[0,1]}\big)\,
       \frac{du}{u(1-\log u)} .
 \tag{2.2}
\]
At zero the indicators cancel. Integrating with primitive \(-\log(1-\log u)\) gives the log of the complementary determinant divided by the full determinant.

Write \(a=(a_1-1)_+<1\), \(s=|E_*\cap(1,2]|\). The missing length below one is \(1-t/m+s\), at least \(a\). Indeed for \(a>0\), only \(a_1\) exceeds one, and \(a-s=(b_1-1)_+\le(d/m-1)_+\le1-t/m\). The density \(G(u)=1/[u(1-\log u)]\) decreases to one on \((0,1]\). Thus the missing part costs at least \(\int_{1-a}^1G\), and the added part costs at most \(\int_1^{1+a}G\). For \(0<x<1\),
\[
 (1+x)(1-\log(1+x))-(1-x)(1-\log(1-x))
   =\int_0^x-\log(1-r^2)\,dr>0.
 \tag{2.3}
\]
Consequently \(G(1+x)<G(1-x)\). This proves (2.1), strictly if \(a>0\). Otherwise \(L\le0\) and equality in the inverse bound implies that \(e_y\) belongs to its zero eigenspace, proving rigidity. \(\square\)

The count of missing intervals is essential. A multi-coordinate deletion need not give disjoint intervals in (2.2).

### 2.2. Exact elimination of the exterior rows

Take a directed \(g\)-cycle with one position replaced by a digraph \(U\) and the remaining positions \(y_1=y,y_2,\ldots,y_q\) in forward order. Send all of \(U\) to \(y\) and \(y_q\) to all of \(U\). Inside \(U\) use \(O_i^U,C_i^U\). Call this graph \(D(U)\). It is free if \(U\) is free, by projecting any closed walk crossing cells and dropping internal steps.

Pinch \(H\) into \(B=H[U+y]\) and the remaining singleton blocks. Every successor trace stays unchanged and every deletion trace weakly decreases. Thus the existence of a strict breach is equivalent to its existence in this form. Write \(z_i=e^{H_{y_i y_i}}\) for \(i\ge2\), set \(z_1=t,\ z_{q+1}=d\) using Theorem 2, and put
\[
 R=\sum_{i=2}^q z_i,\quad T=d+t+R,\quad
 r_i=q z_{i+1}+z_i-T,\quad k=\sum_{i=1}^q r_i=R-(q-1)t.
 \tag{2.4}
\]
The \(r_i\) are exactly the exterior surpluses. If \(\rho=(-1/q)^q\), iteration of \(z_{i+1}-T/g=-(z_i-T/g)/q+r_i/q\) gives
\[
 (q+\rho)(d-t)=(1-\rho)k+\frac gq\sum_{i=1}^q(-1/q)^{q-i}r_i .
 \tag{2.5}
\]
For positive \(r_i\), each coefficient on the right is nonnegative and the largest is \(1-\rho+g/q\), at the last index. Indeed \(1-\rho-g/q^2\ge1-(q+2)/q^2\ge0\). Hence
\[
 d>t,\qquad k>L_q(d-t),\qquad
 L_q=\frac{q+\rho}{1-\rho+g/q}>\frac{q-1}{2}.
 \tag{2.6}
\]
The last comparison follows after clearing the denominator from \(g(1/q+\rho)>0\). In particular \(R>(q-1)m\). For nonnegative surpluses weak inequalities hold, and \(R=(q-1)m\) forces \(d=t,\ k=0\), hence every \(z_i=t\).

For fixed \(B\), a strict breach is possible by choosing the exterior diagonal **if and only if** \(d>t\) and
\[
 \min_{i\in U}\big\{qZ_B(O_i^U+y)-Z_B(C_i^U+y)\big\}
     >(q-1)t+L_q(d-t).
 \tag{2.7}
\]
Necessity was just proved. For sufficiency choose positive proportions for \(r_i\) summing to one and arbitrarily concentrated at \(i=q\), then scale them by (2.5). This makes \(k\) arbitrarily close to the lower bound from above. Set \(T=d+qt+k\) and generate the \(z_i\) by the recurrence. Equation (2.5) gives the correct last endpoint. Each generated entry lies in \((0,T)\) by induction since \(0<r_i\le k<T\) and \(q\ge2\). Summing recovers (2.4). Now (2.7) makes all interior surpluses positive. This is a finite choice with strict inequalities.

### 2.3. Transfer through the shared coordinate

**Theorem 3.** If \(U\) admits (1.4) at \(q\), then \(D(U)\) satisfies \(Q_1^{\mathbb C}\). More generally it suffices to have (1.4) supported on designated rows of \(U\), testing all its columns. The other interior rows may be discarded in the proof. The conclusion still holds if some exterior successors are removed.

**Proof.** A strict failure on the tested rows survives restoring exterior arcs and pinching. Define \(P(S)=Z_B(S+y)-m\) for \(S\subseteq U\). Equations (2.4)–(2.6) imply
\[
 qP(O_i^U)>P(C_i^U),\qquad P(O_i^U)>0
 \tag{2.8}
\]
on the tested interior rows, since \(P(C_i^U)\ge P(O_i^U)\). Set \(l_h=\sum_i\lambda_{hi}\). When \(l_h<p_h\) increase \(\lambda_{hh}\) by \(p_h-l_h\). This is feasible since no load exceeded \(l_h\) and there are no loops. Column sums are now at least \(q p_i\), still supported on tested rows. Write \(T_h=(e^{B[C_h^U+y]})_{yy}\). Jensen on \(C_h^U+y\) bounds the ordinary coordinates with load \(p_h\), while the shared coordinate has load \(l_h\). Thus
\[
 \sum_i\lambda_{hi}P(O_i^U)
 \le p_h P(C_h^U)+(l_h-p_h)(T_h-m)\le p_h P(C_h^U).
 \tag{2.9}
\]
The second inequality is Theorem 2. Summing contradicts (2.8). \(\square\)

The same argument with weak reverse inequalities gives \(P(O_i^U)\ge0\). Every row of positive \(p\) must be tight, \(R=(q-1)m\), and each used Jensen comparison in (2.9) is an equality. If some \(l_h>p_h\), Theorem 2 forces \(y\) to decouple from \(U\). These observations also apply with the original unpinched deletion traces wherever the tested row binds after pinching.


## 3. Exact separation of one and two coordinates

### 3.1. The graphs and their scalar values

Let \(n=qb+1\), \(b\ge1\), and \(U_0=I(n,b)\) with increments \(1,\ldots,b\) modulo \(n\). Write \(D_0=D(U_0)\). Fix \(u\in U_0\). In \(D_+\) add a vertex \(z\) with precisely the incidences
\[
                    u\longrightarrow z,\qquad z\longrightarrow y_1,y_2 .
 \tag{3.1}
\]
In \(D_-\) first replace \(u\) by two independent copies with identical old incidences, then add (3.1) using just the designated copy. We also use the split core without \(z\).

**Theorem 4.** All these graphs are strong, free and hereditarily \(W\). The two extensions are prime, irregular on both sides and nonnormal. Their values satisfy
\[
 v(D_0)=v(D_+)=1,\qquad v(D_-)<1,\qquad
 \Gamma_1^{\mathbb R}=\Gamma_1^{\mathbb C}=\log q
 \quad\text{on all four graphs}.
 \tag{3.2}
\]
The core \(D_0\) has exactly the following finite minimizers up to adding a scalar matrix. They are diagonal with exponential weights \(1/n\) on each interval vertex and 1 at each exterior position. No other graph in this list attains the infimum at a finite matrix. For the explicit choice \(k=10000q,\ b=q2^{k+20}\), all four graphs satisfy
\[
                 \Gamma_a^{\mathbb C}\le\Gamma_a^{\mathbb R}<\log q
                    \qquad(a\ge2).
 \tag{3.3}
\]

**Graph proof.** At most \(q\) internal steps advance between 1 and \(qb<n\). Splitting projects every walk to one in the old graph. A cycle through \(z\) uses its entrance, one exit and at least \(q-1\) more steps. Strength follows from the joins. At \(z\) the two degrees differ, giving unequal diagonal entries of \(AA^\top\) and \(A^\top A\). The large indegree at \(y_1\) and outdegree at \(y_q\) give both irregularities.

For hereditary \(W\) on the interval, extend a nonnegative weight by zero to all residues, with total \(s>0\). If every positive site scores above \(s\), start at one of largest weight \(w_*\) and repeatedly take the last positive successor in the window. The next \(q\) windows starting at the initial site and its first \(q-1\) choices have disjoint positive parts, since each overlaps its successor window only after the last positive site. They miss the initial site. Each weighs more than \((s-w_*)/q\), impossible. Splitting preserves the bound by merging weights and observing that a copy has no larger diagonal term. On an induced part of the cyclic substitution a gap permits choosing a last occupied cell before a gap. With no gap, minimize internally in each cell and average the resulting bounds \(s_i+q s_{i+1}\) over the \(g\) cyclic cell masses \(s_i\).

To include \(z\), use a dual law on the induced core, extended by zero. The only new requirement is \(q p_u\le1\) when the designated copy is present. This follows from any surviving core successor of \(u\). If there is none, \(y_1\) is absent. A missing position among \(y_2,\ldots,y_q\) now yields a sink at the first break along \(z,y_2,\ldots,y_q\). Otherwise use the uniform law on \(u,z,y_2,\ldots,y_q\). Each of these has one predecessor there, and each other interval point receives only from \(y_q\) on this support. The singleton case is immediate.

A module is a vertex set with identical incidence in both directions to each outside vertex. For the interval take a shortest cyclic gap between members of a nonsingleton module. It is at most \(n/2\). If greater than one, the first point in the gap receives from the first endpoint and misses the second as a predecessor, impossible. Consecutive members \(i,i+1\) force \(i+b+1\) by their distinct exits, then \(i+2\) by its reception from \(i+1\) but not \(i+b+1\), unless already included. Iteration proves primality. A module in a split interval meeting different residues projects to a module, hence meets all residues, and no copy can be omitted because of its nonconstant incidence with them. In the cyclic core a module meeting different outer positions must meet them all, since an untouched successor of a touched position would distinguish two members. An omitted vertex would then distinguish its neighboring positions. The only proper nonsingleton core modules are therefore the interval cell and, if present, the split pair. The point \(z\) distinguishes both and has nonconstant incidence with the core. For a module containing \(z\) its core intersection is itself a core module. A single core point cannot suffice since it has a core predecessor other than \(u\) missing \(z\). The split pair is excluded by \(y_q\), and the interval by \(y_2\). This proves primality of both extensions.

The core law \(\pi\) has mass \(1/g\) at each exterior position and \(1/(gn)\) at each interval point. It solves \(M\pi=M^\top\pi=\mathbf1\), by \(1+qb=n\). Extend the dual by zero on \(z\) and split its mass equally between copies where applicable. The new column costs at most \(q/(gn)\), and split columns lose half their old diagonal term. Without splitting, the primal extended by zero scores \(2q/g>1\) on \(z\), so equality holds. With splitting, equality would force zero primal mass on the copies and on \(z\) if present, and all core rows would bind. Merging the zero copy masses gives a core equalizer with a zero entry, contrary to invertibility of \(M\).

### 3.2. The one-coordinate value and its equality cases

For each interval deletion \(h\), use the \(q\) tails \(h,h+b,\ldots,h+(q-1)b\). Their successor intervals partition \(U_0\setminus\{h\}\). The uniform law and coefficient \(1/n\) on each such choice give (1.4), since each tail occurs \(q\) times. With splitting, use only designated representatives as tails and deletions, with the same coefficients. A duplicated target occurs in just the tile of its residue or is uncovered. In the extensions take \(z\) as an additional interior point for the comparison, with only \(u\) sending to it internally. This adds at most one load per tiling. Ignore its own row and enlarge the output of \(y_q\) to include \(z\). On the tested rows this is precisely the setting of Theorem 3. Hence every graph in (3.2) passes complex \(Q_1\).

On \(D_0\) the diagonal equalizer attains the bound. In any finite equality case all tested rows satisfy the weak reverse inequalities. By §2.3, \(l_h=q p_h>p_h\), so \(y\) decouples and all exterior masses equal \(d=t\). All pinched deletion traces agree with their originals. Every pair of coordinates survives some deletion, so strict Jensen equality kills all the couplings removed by pinching. In the interval every tile reduces its deletion compression. For \(i\ne j\), the first tile after deleting \(i-1\) starts at \(i\), and the first tile after deleting \(i-b\) ends at \(i\). Their intersection consists just of \(i\). For \(b>1\) and \(j=i-1\), use the tile ending at \(i-1\), which excludes \(i\) and does not delete it. For \(b>1\) and \(j=i-b\), the first deletion keeps \(j\) outside its tile. For \(b=1\) delete any third point. This proves diagonality, and solving the core equalizer yields the asserted weights. With \(z\) the enlarged output of \(y_q\) strictly increases by (1.3) and positivity on the added coordinate, precluding equality. With splitting alone the deletion of the representative of \(u\) leaves the sibling uncovered, making (2.9) strict by positive definiteness.

To attain the limiting upper bound use the stated diagonal weights, and at the split pair put the old exponent on its normalized sum and \(-P\) on the difference. A full pair contributes \(1/n+e^{-P}\), a single copy contributes \(e^{-P/2}/\sqrt n\). Give \(z\) exponent \(-P\). Every core ratio tends to \(q\). The ratio at \(z\) tends to \(g/2<q\). This proves (3.2), including nonattainment.

### 3.3. Verifying the dimension separation

We give the details of the input from [Pillar 60, Theorems A and A′](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) so the comparison uses the same graphs and the same order of quantifiers. Use the matrix (6.10) below with its parameter replaced by \(k=10000q\), and write \(K_0\) for that matrix divided by \(\log c\), \(c=11/10\). Write \(F(J)=\operatorname{tr}c^{K_0[J]}\). The spectral computations of (6.11)–(6.12) give
\[
 G=F(24)+F(34)+(q-2)F(4)-F(234)
      -(q-1)(F(1234)-F(123))>1/250-1/600 .
 \tag{3.4}
\]
Mark interval positions \(b,2b\) by 2 and 3, and \(y\) by 4. Label 1 stands for the remaining interval set \(R_0\), of size \(m_0=n-2\). In an ideal set function retain label 1 only when all of \(R_0\) is present, and the other labels when present. The mean surplus \(qF(O_i)-F(C_i)\) against \(\pi\), multiplied by \(g\), is
\[
 qF(123)+\frac{qb}{n}(F(24)+F(34))
 +q(1-2b/n) F(4)-F(123)-(q-1)F(1234)
 -\frac{(n-2)F(234)+F(134)+F(124)}n.
 \tag{3.5}
\]
Indeed the internal predecessor windows of the two marks are disjoint of length \(b\), and only \(y_q\) sees all of \(R_0\). Since \(qb=n-1\) and each trace is at most \(4\cdot2^k\) by interlacing, this is at least \(G-16\cdot2^k/n\).

Let \(W_0\) send the first basis vector to the unit constant on \(R_0\) and the others to their marked sites. For \(N=n+q,\ \eta=1/(qb)\) take
\[
 P_0=m_0(1+(k+1)^2/\eta+8N),\qquad
 H_0=(\log c)(W_0K_0W_0^*-P_0(I-W_0W_0^*)).
 \tag{3.6}
\]
On retaining a nonempty proper fraction \(\sigma\) of \(R_0\), its constant direction has diagonal \(\sigma-P_0(1-\sigma)\le1-P_0/m_0\) in base \(c\) and coupling norm at most \(k+1\) by the full spectrum in §6.2. Bound the mixed term by \(\eta\|v\|^2+(k+1)^2|x|^2/\eta\) for ordinary vector \(v\) and constant coefficient \(x\). Thus the compressed matrix is bounded above by the ideal block plus \(\eta I\) and a remaining block at most \(-8N I\). If the whole set is kept or omitted the same upper bound is immediate. Compression to the ideal space gives the lower bound. By eigenvalue monotonicity the trace error is between zero and
\[
 4\cdot2^k\eta/10+N2^{-N}\le2/(q^2 2^{20}),
 \tag{3.7}
\]
using \(c^8>2,\ N^2\le2^N\) and \(qb=q^2 2^{k+20}\). The errors from (3.5) and (3.7) together are less than \(9/2^{20}\) on the scale of (3.4). Hence the actual surplus vector \(s\) has \(\alpha=\pi^\top s>0\).

Set \(u'=M^{-1}(\alpha\mathbf1-s)\). Its sum is zero by the dual equalizer. For large \(T\), \(z'=u'+T\pi>0\). A second coordinate with diagonal \(\log z'_j\) adds \((M-J)z'=\alpha\mathbf1-s\). Every surplus is now positive. For an extension increase \(T\) until the additional row, with its own mass omitted, is also strict, since its slope is \(2q/g-1>0\). Embed each old split coordinate on the normalized sum of its copies and put \(-P\) on all differences and new coordinates. On keeping a single copy its diagonal block is \((H_{uu}-PI)/2\) with bounded couplings. Bounding the mixed term by \(\epsilon\|v\|^2+C_\epsilon\|x\|^2\) as above shows convergence to the trace with the whole pair omitted, by first taking \(P\) large and then \(\epsilon\) small. All other traces converge directly. Thus finitely many strict inequalities persist for some finite \(P\), also without the extension. Extra coordinates of sufficiently negative constant exponent preserve them. This proves (3.3). \(\square\)

### 3.4. Where the scalar correction fails

Theorem 3 prohibits every single matrix on this graph, regardless of its spectrum or support. There is also a local obstruction to doubling the vertices of \(R_0\) and mixing a collective mode with independent diagonal weights. If \(r\) orthogonal modes have exponents at least \(L\), deletion of one scalar coordinate leaves at least \(r-1\) eigenvalues at least \(L\), by intersecting their span with the deletion hyperplane. More specifically, suppose a mode \(v\) of exponent \(k'\) and an orthogonal filler mode \(w\) of exponent \(s'\) have entries \(a,b'\) at the deleted coordinate. The vector \(b'v-aw\) survives. Its Rayleigh quotient is
\[
 \frac{|b'|^2 k'+|a|^2s'}{|b'|^2+|a|^2}
 \tag{3.8}
\]
when the denominator is nonzero. If \(|a|^2\le |b'|^2/m_0\) and \(s'\ge k'\), the surviving quotient is at least \(k'\). A large negative penalty on the orthogonal complement cannot change it. This calculation explains why a collective coordinate and a scalar correction cannot simply be counted as simultaneously lost under a one-coordinate deletion.


## 4. A certificate from unions, intersections and determinants

A certificate in this section can be verified directly on \(D\), with no prior assumption about \(W\) on its subgraphs. Take nonnegative integers \(m_i\), not all zero. Start with \(q m_i\) copies of \(O_i\) and finish with \(m_i\) copies of \(C_i\), allowing empty sets for padding. The moves are
\[
 (X,Y)\longmapsto(X\cup Y,X\cap Y),\qquad
 X\longmapsto X'\supseteq X .
 \tag{4.1}
\]
A common auxiliary multiset is allowed if returned exactly.

**Theorem 4.1.** Such a list of moves certifies \(W\). Allowing auxiliaries, existence is equivalent to the existence of a common law in (1.5). The following equality criteria hold.

* For an input \(w\in\Delta\) to have minimum score one, it is necessary and sufficient that every enlargement add only vertices of weight zero, every row of positive \(m_i\) score one, and all remaining rows score at least one.
* For \(h(S)=-\log\det X[S]\), \(0\prec X\prec I\), the averaged inequality is an equality exactly when all enlargements are trivial and at every first move in (4.1)
\[
 X_{A,B}-X_{A,L}X[L]^{-1}X_{L,B}=0,\quad
 L=X_1\cap X_2,\quad A=X_1\setminus L,\quad B=X_2\setminus L ,
 \tag{4.2}
\]
where \(X_1,X_2\) denote the two input sets of that move. The term through \(L\) is zero for \(L=\varnothing\). To have \(qh(O_i)\ge h(C_i)\) everywhere one must in addition have equality in each positive-multiplicity row and the indicated inequalities elsewhere, and these conditions suffice.

**Proof.** Every move increases the sum of any normalized monotone supermodular function weakly. Cancel the auxiliary terms. For \(h(S)=w(S)\) the resulting inequality reads \(\sum m_i(Mw)_i\le\sum m_i\). Unions paired with intersections preserve the modular sum exactly and enlargements have the stated loss, proving the first assertion and its rigidity.

For the converse take formal coordinates \(e_S\) with \(e_\varnothing=0\). The cone of differences of outputs minus inputs of single moves is finitely generated and hence closed. Its dual consists exactly of the normalized monotone supermodular functions. Separation gives membership of \(\sum p_i(e_{C_i}-q e_{O_i})\) in this cone from (1.5). The joint feasible system for a probability and move coefficients is rational and linear. Elimination gives a rational solution, so clear denominators. Add the multiset of every prescribed input to both ends. The reserved inputs permit all moves to be executed, and the vector equality ensures the required final multiset after padding. This establishes the equivalence.

For determinants, adding one coordinate multiplies the determinant by its strictly positive Schur complement, bounded above by its diagonal entry, strictly below one. For the union move eliminate the common part. In the remaining positive definite block matrix with diagonal blocks \(P,Q\) and cross block \(B'\), the determinant equals \(\det P\det(Q-B'^*P^{-1}B')\le\det P\det Q\), with equality exactly for \(B'=0\), by conjugating by \(Q^{-1/2}\). This is (4.2). Nonnegative losses sum to zero precisely when each vanishes. \(\square\)

### 4.1. An explicit family separated from fractional packing

On \(D_0\) use \(m_i=1\) internally and \(m_{y_j}=n\) externally. In each deletion tiling of §3.2 the \(q\) sets are the tiles with the common point \(y\) adjoined. Successive union and intersection give \(C_h^U+y\) and \(q-1\) copies of \(\{y\}\). Each interior tail has been used exactly \(q\) times across the tilings. Append one singleton each of \(y_2,\ldots,y_q\) by disjoint unions to each of these \(n\) large sets. This gives all \(n\) interior deletions. There remain \(qn\) copies of the whole interval and \((q-1)n\) copies of every exterior singleton. These assemble into exactly \(n\) copies of each exterior deletion. In the split graph use representatives as before and include both copies in each full tile containing their residue. Enlarge by the missing sibling at the representative deletion. For \(z\) keep it in the one tile with tail \(u\) when that tile occurs, and insert it into each final deletion missing it. Give any extra point zero multiplicity. This is a certificate without auxiliaries on all the graphs in Theorem 4.

On the unsplit core, equality in the determinant average is exactly diagonality of \(X\). Indeed the final disjoint unions in the exterior deletions separate each outer singleton from the interval and from every other outer singleton that occurs together with it. For any pair of exterior points the interior deletions also separate them, since all but \(y\) are added individually. With \(y\) decoupled, (4.2) now separates the interval tiles, forcing diagonality by the tile argument in §3.2. The converse follows from modularity. Equality in every row then requires and suffices that the diagonal vector \((-\log X_{ii})\) be proportional to \(\pi\), by (1.1) and invertibility. In the extensions at least one enlargement is strict. Theorem 4 together with \(K\Rightarrow Q_2\) already separates this certificate from \(K\) on strong prime irregular nonnormal graphs at both scalar values. Section 8 gives a direct obstruction as well.

The construction also composes. If \(U\) has such a certificate, append \(y\) to each internal set, including each blank. Intersection and union commute with this operation. After canceling the common auxiliaries there are \((q-1)\sum_{i\in U}m_i\) extra singletons \(y\) from padding, and the preceding construction completes the certificate with exterior multiplicities \(\sum_{i\in U}m_i\). Here a blank retained on both sides is simply another common auxiliary after adjoining \(y\). This proves a closure rule for the certificate itself.

### 4.2. What a minimal repair can mean

For arbitrary normalized monotone \(F\), take discrete differences
\(\Delta_{ij}F(S)=F(S+i+j)-F(S+i)-F(S+j)+F(S)\)
for distinct \(i,j\notin S\). Define
\[
 a_r=\max_{|S|=r,\ i\ne j\notin S}(-\Delta_{ij}F(S))_+,\quad
 c(k)=\sum_{r=0}^{k-2}(k-1-r)a_r,\quad
 \widehat F(S)=F(S)+c(|S|).
 \tag{4.3}
\]
The second differences of \(c\) are precisely \(a_r\). Therefore \(\widehat F\) passes Proposition 1. This is the pointwise least correction among convex cardinality corrections vanishing at zero and one, since each second difference must be at least \(a_r\). It changes no singleton and does nothing when \(F\) is already supermodular. It certifies the **modified** game. It need not preserve deletion values, and §6 gives impossibility results for that stronger requirement.

There is no general least supermodular majorant in unrestricted pointwise order. On three sites take \(F(S)=[12\subseteq S\ \text{or}\ 13\subseteq S]\). Both \([1\in S]\) and \([12\subseteq S]+[13\subseteq S]\) majorize it and are supermodular. Their minimum equals \(F\), which fails the square at 1. A different modification, \(\operatorname{tr}(\Pi_S e^H)\), is modular and testing it for all matrices is equivalent to \(W\) by the diagonal test. The distinctions explain why a minimality assertion must name its order and admissible changes.


## 5. Which functions survive compression?

Let \(I\) be an open real interval and let \(H\) have spectrum in \(I\). Put
\[
 F(S)=\operatorname{tr}f(H[S]),\qquad F(\varnothing)=0.
 \tag{5.1}
\]
Supermodularity makes sense for real-valued \(f\). For the ratio game we take \(f>0\), or use the undivided inequality \(qF(O_i)\le F(C_i)\) when \(f\ge0\) can vanish. All statements on open intervals extend to included endpoints where the functions are continuous, by moving the spectrum slightly towards an interior point.

[Friedland and Gaubert](https://arxiv.org/abs/1007.3478) proved supermodularity in all dimensions when \(f\) is a primitive of an operator-monotone function. We give a fixed-dimension criterion with a real witness for every failure. We then prove the game inequality for the entire nonnegative operator-convex class. The inverse function illustrates the distinction between these results.

### 5.1. A sharp local criterion

**Theorem 5.1.** Let \(m\ge2\) and \(f\in C^{2m-2}(I)\). Supermodularity of (5.1) for all Hermitian matrices of order at most \(m\) is equivalent to
\[
 \mathcal D_m(f,x)=
 \left[\frac{f^{(i+j+2)}(x)}{(i+j+1)!}\right]_{i,j=0}^{m-2}
 \succeq0\qquad(x\in I).
 \tag{5.2}
\]
Real symmetric matrices give exactly the same criterion. In particular the complete four-vertex test is
\[
 \begin{pmatrix}
 f''&f'''/2&f^{(4)}/6\\
 f'''/2&f^{(4)}/6&f^{(5)}/24\\
 f^{(4)}/6&f^{(5)}/24&f^{(6)}/120
 \end{pmatrix}\succeq0.
 \tag{5.3}
\]
For continuous \(f\) the criterion is that (5.2) hold for all sufficiently small smooth mollifications on every relatively compact subinterval.

**Proof.** It suffices to check a base together with two additional indices. These inequalities compare the increment at one index before and after inserting another. Iteration compares that increment on nested bases, and summation gives the general supermodular inequality.

Suppose the union has order \(r\le m\). Use monic characteristic polynomials \(P,B,L,R\) of the full matrix, the common base and the two single deletions, respectively. An empty determinant is one. Let \(p\) be the off-diagonal cofactor between the two added indices in \(zI-H\), of degree at most \(r-2\). Write \(p^*(z)=\overline{p(\bar z)}\). Taking the two-by-two Schur complement of the base, multiplying out its determinant and extending the identity polynomially gives
\[
 LR=PB+pp^*,\qquad D_t=PB+tpp^*=(1-t)PB+tLR,\quad 0\le t\le1.
 \tag{5.4}
\]
All \(2r-2\) roots of \(D_t\) are real and in the spectral interval of \(H\). Indeed, \(LB\) interlaces both endpoints. For \(PB\) this follows by inserting the common roots of \(B\) into the interlacing of \(L\) and \(P\), and for \(LR\) by inserting those of \(L\) into the interlacing of \(B\) and \(R\). Here principal compression interlacing follows from the min-max principle by intersection with a hyperplane. For a common interlacer the endpoint polynomials have the same weak alternating signs at its ordered roots. With strict interlacing these signs locate one root of the convex combination in each gap, including the two outer gaps. Weak interlacing follows by approximating the three ordered lists by strictly interlacing lists, for example by convexly mixing their entries with any fixed strict configuration. No root can lie beyond the extreme endpoint roots because both monic polynomials have the same strict sign there.

First suppose \(PB\) has simple roots. The discriminant of \(D_t\) is then a nonzero polynomial in \(t\), so only finitely many parameters have multiple roots. At every other parameter, label the roots \(x_1,\dots,x_{2r-2}\) locally and differentiate (5.4) at a root. This gives
\[
 -\frac{d}{dt}\sum_j f(x_j(t))
 =\sum_j\frac{f'(x_j)|p(x_j)|^2}{\prod_{k\ne j}(x_j-x_k)}
 =[x_1,\dots,x_{2r-2}]\big(f'pp^*\big).
 \tag{5.5}
\]
The bracket is the leading coefficient of the polynomial of degree at most \(2r-3\) interpolating the indicated function at the nodes, by Lagrange interpolation. Subtracting that polynomial and applying Rolle's theorem repeatedly identifies the coefficient with the derivative of order \(2r-3\) at some intermediate point, divided by \((2r-3)!\).

For any real \(x\), expand \(p(x+h)=\sum_{i=0}^{r-2} a_i h^{r-2-i}\). The coefficient of \(h^{2r-3}\) in the Taylor expansion of \(f'(x+h)|p(x+h)|^2\) is precisely \(a^*\mathcal D_r(f,x)a\). This is nonnegative by the leading principal submatrix of (5.2). The root sum in (5.5) decreases weakly on each interval of simplicity, and is continuous across the exceptional parameters. Its value at zero minus its value at one is the desired supermodular difference. The simple-root assumption can be removed by density. The discriminant of \(PB\) is polynomial in the real matrix parameters and is nonzero for a diagonal base with distinct entries, a first added index coupled nontrivially to each base entry, and a second isolated index with a new eigenvalue. The strict interlacing for the first addition follows also from the construction below.

Conversely let \(r=m\). Choose any \(2m-2\) distinct nodes in \(I\), set one aside as \(b\), and assign the others alternately in increasing order to the roots of monic \(L\) and \(B\), starting and ending with \(L\). The base is diagonal with entries \(\beta_j\), the roots of \(B\). Since the roots strictly interlace,
\[
 \frac{L(z)}{B(z)}
 =z-c-\sum_j\frac{u_j^2}{z-\beta_j},
 \qquad u_j^2=-L(\beta_j)/B'(\beta_j)>0 .
 \tag{5.6}
\]
This realizes \(L\) by adjoining the diagonal entry \(c\) with real couplings \(u_j\). Adjoin \(b\) with couplings \(\varepsilon v_0\) to \(c\) and \(\varepsilon v_j\) to the base. Up to an irrelevant sign the cofactor becomes
\[
 p(z)=\varepsilon B(z)
       \left(v_0+\sum_j\frac{u_j v_j}{z-\beta_j}\right).
 \tag{5.7}
\]
Thus \(p=\varepsilon h\) for any prescribed real polynomial \(h\) of degree at most \(m-2\), by partial fractions. At \(\varepsilon=0\), all \(D_t\) equal \((z-b)LB\), with the chosen simple roots. For sufficiently small \(\varepsilon\) the roots remain simple in \(I\), uniformly for \(0\le t\le1\), by continuity and compactness. Integrate (5.5) and divide by \(\varepsilon^2\). Supermodularity for these real matrices and passage to zero now give
\[
 [x_1,\ldots,x_{2m-2}](f'h^2)\ge0
 \tag{5.8}
\]
at every set of distinct nodes. Coalescing the nodes at \(x\) and using the Rolle formula yields (5.2) on each real coefficient vector, which suffices for a real symmetric matrix. This also covers \(m=2\) with an empty base.

Finally, convolution with a nonnegative smooth approximate identity of compact support preserves each compression inequality on smaller intervals, since translating the argument amounts to translating \(H\) by a scalar matrix. Conversely local uniform convergence recovers the inequalities. This proves the continuous version, which includes all finite convex functions on open intervals. \(\square\)

### 5.2. Explicit failures and the whole real line

The two-index criterion is convexity. At three indices the determinant condition becomes
\[
 2 f'' f^{(4)}-3(f''')^2\ge0 .
 \tag{5.9}
\]
A direct family of witnesses clarifies the scale of the failure. Set
\[
 H=xI+
 \begin{pmatrix}0&ct^2&t\\ct^2&0&t\\t&t&0\end{pmatrix}.
 \tag{5.10}
\]
In \(F(123)+F(3)-F(13)-F(23)\) the constant and linear terms cancel. In the trace powers of the perturbation the quadratic, cubic and quartic differences have leading terms \(2c^2t^4,6ct^4,4t^4\), respectively. These follow by multiplying along closed walks visiting both 1 and 2. The resulting difference is
\[
 t^4\left(f''(x)c^2+f'''(x)c+f^{(4)}(x)/6\right)+o(t^4).
 \tag{5.11}
\]
If (5.9) fails and \(f''(x)>0\), choose \(c=-f'''(x)/(2f''(x))\). An independent fourth index may be included in the base without changing the difference.

For \(e^x\), the left side of (5.9) is \(-e^{2x}\). For \(x^p\) on \((0,\infty)\), it equals \(p(2-p)(f'')^2/x^2\). This excludes every \(p<0\) and every \(p>2\). It also excludes all nonconstant positive affine resolvents \(1/(a+bx)\) on their positive branch by the case \(p=-1\) and an affine change of variable.

On the whole real line, **only convex quadratics, including affine functions, pass even the three-index test**. Indeed, smooth by convolution and add \(\delta x^2\) with \(\delta>0\). This preserves the inequalities since the trace square is a sum of diagonal singleton terms and pair terms \(2|H_{ij}|^2\). For the resulting smooth function \(u\), (5.9) says exactly that \((u'')^{-1/2}\) is concave. This positive function on the line must be constant, since any nonzero secant slope forces a negative value on one side by concavity. The approximants are quadratic, and passing to the limit preserves this conclusion by interpolation at three fixed points. The trace-square calculation proves the converse in every dimension.

### 5.3. The operator-convex game

A function is operator convex on \(I\) if the usual convexity inequality holds in positive semidefinite order for Hermitian matrices of every size with spectra in \(I\).

**Theorem 5.2.** Let \(f\ge0\) be operator convex. On every graph satisfying hereditary \(W\) and for every Hermitian \(H\) with spectrum in \(I\), the undivided game inequality holds in some row. There is a nonnegative sum of functions \([T\subseteq S]\), \(T\ne\varnothing\), majorizing \(F\) with equality at the full set and each deletion.

**Proof.** For \(S\subseteq R\), reflect the coordinates of \(R\setminus S\) by a minus sign and average \(H[R]\) with its reflected conjugate. This removes the cross terms. Applying operator convexity at the midpoint and restricting to \(S\) gives
\[
 f(H[S])\preceq f(H[R])[S].
 \tag{5.12}
\]
Set \(b_{ii}=0\), \(b_{ij}=f(H[C_j])_{ii}\) for \(j\ne i\), and \(b_{i*}=f(H)_{ii}\). Define
\[
 G(S)=\sum_i\min\big(\{b_{i*}\}\cup\{b_{ij}:j\notin S\}\big).
 \tag{5.13}
\]
For \(i\notin S\) the term vanishes. For \(i\in S\) each number in the minimum dominates \(f(H[S])_{ii}\) by (5.12). Equality holds in the sum at \(V\) and at each \(C_j\). The \(i\)-th minimum equals
\[
 \int_0^{b_{i*}} [\{j:b_{ij}<s\}\subseteq S]\,ds .
 \tag{5.14}
\]
The integrand changes only at finitely many levels and the required set contains \(i\) for \(s>0\). This proves the asserted representation. Proposition 1 applied to \(G\) gives \(qF(O_i)\le qG(O_i)\le G(C_i)=F(C_i)\) in some row. \(\square\)

Formula (5.13) is the largest possible majorant **term by term** among monotone coordinate functions with the prescribed full and deletion values. Every such term is bounded by all the entries in its minimum. Moreover, operator convexity is exact for this coordinate argument. If each diagonal compression inequality holds in every basis and size, changes of basis on the retained subspace give (5.12) in quadratic-form order. Compressing \(X\oplus Y\) by the isometry \(u\mapsto(\sqrt t\,u,\sqrt{1-t}\,u)\) then gives operator convexity for each \(0\le t\le1\). This equivalence concerns the coordinate inequalities. A failure of those inequalities alone does not decide the graph game.

For an inverse there is a geometric expression. Let \(K\succ0\), \(B=K^{-1}\), \(u_i=B^{1/2}e_i\), and let \(P_T\) project onto the span of \(u_j\) for \(j\in T\). Block Gaussian elimination gives
\[
 K[S]^{-1}=B[S]-B[S,T]B[T]^{-1}B[T,S],
 \qquad T=V\setminus S .
 \tag{5.15}
\]
The right side is the Gram matrix on \(S\) of \((I-P_T)u_i\), with the second term zero for \(T=\varnothing\). Its trace is at most
\[
 \sum_i\|u_i\|^2
 \left(1-\max_{j\notin S}\frac{|\langle u_i,u_j\rangle|^2}
 {\|u_i\|^2\|u_j\|^2}\right)
 \tag{5.16}
\]
with empty maximum zero, by projecting separately onto each line. Equality holds at every deletion. This is (5.13) for the inverse and proves the game bound directly for \(K=aI+bH\succ0\). The inverse also satisfies operator convexity since
\(v^*K^{-1}v=\max_x(2\operatorname{Re}v^*x-x^*Kx)\)
by completing the square, a supremum of affine functions of \(K\).

### 5.4. Powers and determinants

For clarity the remaining positive cases can be established by scalar integration.

* For \(f(x)=-\log x\) on \((0,\infty)\), the derivative entries in (5.2) are \((-1)^{i+j}x^{-i-j-2}\), a rank-one Gram matrix. Thus \(-\log\det H[S]\) is supermodular. On \(0\prec H\preceq I\) it is also monotone, since supermodularity bounds each increment below by its nonnegative singleton value. Proposition 1 applies. On a general bounded spectral interval one can instead use \(-\log(x/M)\) for a spectral upper bound \(M\), with the corresponding modular shift in the game.
* The powers \(p=0,1,2\) follow by inspection. For \(1<p<2\), set \(c_p=p/(\int_0^\infty u^{p-2}/(1+u)\,du)>0\). The substitution \(t=xu\) gives
\[
 p x^{p-1}=c_p\int_0^\infty \frac{x}{x+t}t^{p-2}\,dt.
 \tag{5.17}
\]
Integrating from a fixed positive base point to \(x\) represents \(x^p\) up to a constant as a positive integral of differences of \(x-t\log(x+t)\) from their base values. The integrals converge locally uniformly by the bounds at zero and infinity in (5.17). Each integrand gives a supermodular trace by the preceding logarithm calculation, so all these powers pass in every dimension. Nonnegative singleton values give monotonicity and hence the game result.
* For \(-1<p<0\), substitution gives
\[
 x^p=\frac{\displaystyle\int_0^\infty t^p(x+t)^{-1}\,dt}
 {\displaystyle\int_0^\infty u^p(1+u)^{-1}\,du}.
 \tag{5.18}
\]
Both endpoints are integrable. Thus all powers \(-1\le p<0\) pass the game by Theorem 5.2, although their supermodularity fails on triples.
* With the opposite sign, \(\log\det\) is submodular. Even with positive denominators it can fail the game. On the directed \(g\)-cycle take \(H=I+J\). A nonempty set of size \(s\) has trace function \(f(1+s)+(s-1)f(1)\). For every strictly concave \(f\) on \([1,q+1]\), strict concavity at \(2=(1-1/q)1+(1/q)(q+1)\) gives \(qf(2)>f(q+1)+(q-1)f(1)\). This applies to \(\log x\) and to all \(0<p<1\) powers. The cycle is hereditarily \(W\) by uniform averaging on the cycle and a sink on each proper induced subgraph.

Consequently the exact supermodular power range on the positive half-line is \(\{0\}\cup[1,2]\). The game conclusions proved here include the additional interval \([-1,0)\). The test (5.9) alone gives no game exclusion for \(p<-1\) or \(p>2\).

For comparison, the exact operator-convex power range is \([-1,0]\cup[1,2]\). To finish the positive direction, \(-\log x\) is operator convex by integrating \((x+t)^{-1}-(1+t)^{-1}\) over \(0<t<\infty\), using the inverse argument above. The integral converges uniformly on compact positive spectral intervals. Formula (5.17) now gives operator convexity for \(1<p<2\), and the square follows by expanding the positive square of the difference of two Hermitian matrices in the convexity inequality.

For necessity, scalar convexity already excludes \(0<p<1\). For any function analytic near \(x\), write \(c_k=f^{(k)}(x)/k!\). Apply (5.12) to the first two coordinates of
\[
 xI+\begin{pmatrix}0&0&\varepsilon\\0&h&\varepsilon\\
 \varepsilon&\varepsilon&0\end{pmatrix}.
 \tag{5.19}
\]
The right side minus the left side, divided by \(\varepsilon^2\), tends as \(\varepsilon\to0\) to the matrix with entries
\(\sum_{u,v\ge0} c_{u+v+2}h_i^u h_j^v\), where \(h_1=0\) and \(h_2=h\). Indeed the convergent power series counts paths with exactly two transitions through the last index and all other steps on the diagonal. Thus the upper left entry is \(c_2\), the off-diagonal is \(c_2+c_3 h+c_4 h^2+O(h^3)\), and the lower right is \(c_2+2c_3 h+3c_4 h^2+O(h^3)\). Positivity of the determinant requires
\[
 144(c_2 c_4-c_3^2)=3 f'' f^{(4)}-4(f''')^2\ge0 .
 \tag{5.20}
\]
For powers the expression is \(-(p-2)(p+1)(f'')^2/x^2\), excluding all remaining exponents. It is also strictly negative for the exponential. Thus the exponential lies outside the operator-convex class even on arbitrarily short nondegenerate intervals.

## 6. Four interacting vertices and a lower bound on the order

### 6.1. Which values must a supermodular comparison preserve?

Let a summand of the Hamiltonian meet a set \(T\) of vertices. Each of these vertices may carry a subspace of any positive finite dimension in the summand. Write \(F(S)=\operatorname{tr} f(H[S])\) on \(S\subseteq T\), where \(f\) is scalar convex and nonnegative on an interval containing the spectrum. Write \(F(\varnothing)=0\). The required outgoing sets of this summand form the family
\[
 \mathcal E=\{O_i\cap T:i\in V\}.
 \tag{6.1}
\]
Call a normalized monotone supermodular function \(h\) on \(T\) a comparison if
\[
 h(E)\ge F(E)\quad(E\in\mathcal E),\qquad
 h(B)\le F(B)\quad(B=T\text{ or }B=T\setminus\{j\},\ j\in T).
 \tag{6.2}
\]
These are the directions needed in Proposition A of Pillar 60. Indeed, for an orthogonal sum respecting the vertex spaces, add the functions \(h(S\cap T)\) over the summands. The sum is normalized, monotone and supermodular. On a graph with hereditary \(W\), Proposition A supplies a row in which \(q\) times this sum on \(O_i\) is at most its value on \(C_i\). By (6.2) the same row works for the original traces.

We repeatedly use the following form of Jensen's inequality. For \(X_a\subseteq B\) and \(\lambda_a\ge0\) with \(\sum_{a:j\in X_a}\lambda_a\le1\) at each \(j\in B\), one has
\[
 \sum_a\lambda_a F(X_a)\le F(B).
 \tag{6.3}
\]
In an eigenbasis of \(H[X_a]\), apply scalar Jensen to the expansion of each vector in an eigenbasis of \(H[B]\). The resulting bound is the trace of \(f(H[B])\) against the projection onto \(X_a\). The weighted projections sum to at most the identity, and \(f(H[B])\) is positive semidefinite. The residual function obtained by subtracting \(\sum_{j\in S} F(\{j\})\) also satisfies (6.3). To see this, fill the unused weight at every vertex with its singleton before subtracting. In particular this residual is nonnegative and monotone.

**Laminar families.** In any dimension a comparison exists if two members of \(\mathcal E\) are always disjoint or nested. For each distinct nonempty member \(E\), give the function \([E\subseteq S]\) coefficient \(F(E)-\sum_U F(U)\), where \(U\) runs over the maximal proper nonempty members inside \(E\). The children are disjoint, so (6.3) makes the coefficient nonnegative. Each indicator is normalized, monotone and supermodular, as one checks by considering which of two sets contain \(E\). Their weighted sum at any \(S\) telescopes to the sum of \(F\) over the maximal nonempty members contained in \(S\). This equals \(F(S)\) for a required set and is at most \(F(S)\) everywhere by disjointness.

### 6.2. The exact incidence criterion on four vertices

**Theorem 6.1.** Let \(|T|=4\). A comparison exists for every nonnegative convex trace if and only if \(\mathcal E\) contains neither of the following configurations, up to relabeling the four distinct sites \(i,j,k,l\). Concatenation denotes a set.
\[
 \begin{array}{ll}
 \mathrm{I}  & ij,\ ik,\ jkl,\\
 \mathrm{II} & ik,\ ij,\ jl.
 \end{array}
 \tag{6.4}
\]
The same characterization holds if the tests are restricted to the exponential of real symmetric matrices with one coordinate per site. In particular, the condition concerns exact intersections with the summand. A superset of a displayed pair need not impose the pair constraint.

**Proof of sufficiency.** Subtract the singleton modular part as in (6.3), continuing to write \(F\) for the residual. We add that part back at the end. Put
\[
 A=F(T),\qquad B_i=F(T\setminus\{i\}),\qquad
 P_{ij}=\begin{cases}F(ij)&ij\in\mathcal E,\\0&ij\notin\mathcal E.\end{cases}
 \tag{6.5}
\]
The graph of required pairs has no path of three edges on distinct vertices by II. It is a matching, a star with at least two edges, or a triangle with an isolated vertex. Indeed, given two incident edges, any further edge either completes their triangle or joins their common vertex to the fourth vertex, since the remaining choices give a path of three edges. A triangle admits no further edge, and neither does the three-edge star.

Here is a construction used in the first two cases. Choose values \(0\le b_i\le B_i\), taking \(b_i=B_i\) for required triples. Prescribe \(h(T)=A\), \(h(T\setminus\{i\})=b_i\), \(h(\varnothing)=0\). For complementary pairs \(ij,kl\) define
\[
 \begin{aligned}
 d_{ij}&=\max\{P_{ij},b_k+b_l-A\},\\
 s_i&=\max\big(\{0\}\cup\{d_{ij}+d_{ik}-b_l:\{j,k,l\}=T\setminus\{i\}\}\big),\\
 h(i)&=s_i,\qquad h(ij)=\max\{d_{ij},s_i+s_j\}.
 \end{aligned}
 \tag{6.6}
\]
It suffices to check
\[
                  s_i+d_{jk}\le b_l\qquad(i,j,k,l\text{ distinct}).
 \tag{6.7}
\]
In fact (6.7) implies \(s_i+s_j+s_k\le b_l\). Otherwise each pair in this triple has \(d_{ij}<s_i+s_j\), and similarly for the other two. At least one singleton, say \(s_i\), is positive. Its maximizing expression in (6.6) involves at least one other member of the triple, say \(j\), and has the form \(d_{ij}+d_{ir}-b_t\). By (6.7) it is at most \(d_{ij}-s_j<s_i\), a contradiction. Expanding the two maxima now gives \(h(ij)+h(ik)\le b_l+s_i\). The terms using two \(d\)'s are covered by (6.6), the mixed terms by (6.7), and the term using only singletons by the triple sum bound. The other elementary supermodular inequalities are \(h(ij)\ge s_i+s_j\) and \(A+h(ij)\ge b_k+b_l\), both by construction. These elementary squares imply supermodularity by successively increasing the base set of each one-element increment. Since the increments from the empty set are nonnegative, they also give monotonicity.

For a matching take \(b_i=B_i\). To check (6.7), every candidate for \(s_i\) must be bounded above by \(A-B_i\) and by \(B_r-P_{uv}\) for each \(\{r,u,v\}=T\setminus\{i\}\). All bounds are nonnegative. A candidate \(d_{ij}+d_{ik}-B_l\) using two \(P\)'s is nonpositive because at most one of the two pairs is required. A mixed candidate has the form \(P_{ik}+B_k-A\) after interchanging \(j,k\) if needed. It is at most \(A-B_i\) by \(P_{ik}+B_i+B_k\le 2A\), an instance of (6.3). If \(P_{ik}=0\) it is nonpositive. Otherwise it is at most \(B_k-P_{jl}\) by the disjoint pair bound \(P_{ik}+P_{jl}\le A\). The other two upper bounds are \(B_j,B_l\), both at least \(P_{ik}\). Finally the candidate \(B_j+B_k+B_l-2A\) passes by \(\sum_r B_r\le3A\) and \(B_u+B_v+P_{uv}\le2A\), again by (6.3).

For a star with center \(i\), configuration I excludes the triple opposite \(i\). Set \(b_i=0\) and keep the other triple values. Then \(d_{jk}=0\) for leaves and \(d_{ij}\le\min(B_k,B_l)\) for each spoke, including a possible unrequired spoke. Consequently every leaf singleton in (6.6) is zero. Each expression \(d_{ij}+d_{ik}-B_l\) is bounded by \(\min(d_{ij},d_{ik})\), hence by each of the three retained triple values. This gives (6.7).

For a triangle \(ijk\), each of its vertices is the center of a pair of incident edges. Thus I excludes all triples except possibly \(ijk\). On that triangle preserve the pair values and the triple value \(B_l\), and take singleton values \(s_i=\max(0,P_{ij}+P_{ik}-B_l)\) and their permutations. One has \(s_i+s_j\le P_{ij}\). If both terms are positive use \(P_{ij}+P_{ik}+P_{jk}\le2B_l\) from (6.3), and if only one is positive use that every pair is at most \(B_l\). The remaining elementary squares hold by the definition of \(s_i\). Extend by ignoring \(l\). The other deletion values are the triangle pairs, bounded by the corresponding \(B\)'s. Add \((A-B_l)[T\subseteq S]\) to obtain the prescribed total. This finishes sufficiency after restoring the singleton part.

**Necessity for the exponential.** Return to the original trace values, with no singleton subtraction. If I is present, supermodularity and (6.2) imply
\[
 F(ij)+F(ik)-F(ijk)\le h(i)\le F(T)-F(jkl).
 \tag{6.8}
\]
In II they imply instead
\[
 F(ij)+F(ik)-F(ijk)\le h(i)\le F(ijl)-F(jl).
 \tag{6.9}
\]
The upper bounds use disjoint sets, and the common lower bound uses the two intersecting pairs.

For (6.8) use the four-coordinate matrix of Pillar 60, Theorem A, here acting on four ordinary vertices. Put \(c=11/10\), \(m=10000\), \(b=\sqrt{(m^2-1)/2}\), and take
\[
 H=(\log c)\begin{pmatrix}
 1&b&b&-12b/(m+1)\\
 b&0&-1&6\\
 b&-1&0&6\\
 -12b/(m+1)&6&6&0
 \end{pmatrix}.
 \tag{6.10}
\]
Use \(i=4,j=2,k=3,l=1\). In units of \(\log c\) the two pairs have eigenvalues \(6,-6\) and the triple \(234\) has eigenvalues \(1,8,-9\), by splitting off the antisymmetric difference of sites 2 and 3. Hence
\[
 F(24)+F(34)-F(234)-1
 =\frac{1033590273836429}{235794769100000000}>\frac1{250}.
 \tag{6.11}
\]
On \(123\) the same difference has eigenvalue one, and the remaining two eigenvalues are \(m,-m\) from the matrix with diagonal \((1,-1)\) and off-diagonal \(\sqrt2 b\). The top vector \((1,b/(m+1),b/(m+1))\) and the difference vector are both orthogonal to the coupling to site 4. The squared coupling is \(144m/(m+1)\). The remaining full eigenvalues are consequently \(\rho,-m-\rho\), where \(\rho(m+\rho)=144m/(m+1)\), \(0<\rho<144/(m+1)<1\). By convexity \(c^x\le1+x/10\) on \([0,1]\). Thus
\[
 F(T)-F(123)=c^\rho+c^{-m-\rho}-c^{-m}
 <1+\frac{144}{10(m+1)}<1+\frac1{250},
 \tag{6.12}
\]
contradicting (6.8).

For (6.9) put \(i=1,j=2,k=3,l=4\), \(m=16\), and take
\[
 H=(\log 2)\begin{pmatrix}
 0&1&m&-1\\
 1&0&-1&m\\
 m&-1&0&1\\
 -1&m&1&0
 \end{pmatrix}.
 \tag{6.13}
\]
The pairs \(13,24\) each have value \(P=2^m+2^{-m}\), and the remaining pairs have value \(5/2\). In every triple the symmetric vector of its unique pair of weight \(m\) decouples with eigenvalue \(m\) in units of \(\log 2\). The remaining matrix has diagonal \((-m,0)\) and off-diagonal of magnitude \(\sqrt 2\). All triples therefore have the same value \(B\), with
\[
 B=2^m+2^\rho+2^{-m-\rho},\qquad \rho(m+\rho)=2,\quad
 0<\rho<2/m,\qquad B-P<1+2/m.
 \tag{6.14}
\]
Here \(2^x\le1+x\) on \([0,1]\). Thus \(2(B-P)<5/2\), contradicting (6.9). This example passes every inequality (6.8). Its left side is at most \(5/2\) since at most one of the two pairs has weight \(m\) and \(B\ge P\). The full trace is at least \(2\cdot 2^m\) from the two decoupled symmetric vectors, giving \(F(T)-B>5/2\). This proves the theorem. \(\square\)

### 6.3. Realization and the difference between comparison and game

Both configurations occur on strong prime irregular nonnormal graphs with hereditary \(W\). For either one start with the directed cycle on \(N=16q+1\) residues. Identify \(T\) with \(\{7,9,11,13\}\) in the order of the labels and add exits from \(0,2,4\) respectively to the three sets in (6.4). Every increment is between 1 and 13, so a positive walk of at most \(q\) steps cannot close. The graph is strong, both degree sequences vary, and at 0 the in- and outdegrees differ, so the adjacency matrix is nonnormal by the diagonal entries of its two Gram matrices. No two distinct directed two-step paths have the same ordered endpoints. In fact the successors of any branching vertex are nonbranching and have distinct exits. A proper module of size at least two in a strong graph would have an outside predecessor and an outside successor, giving two such paths through different members. This proves primality.

Deleting \(N-1\) leaves a DAG. In general, suppose a sinkless digraph becomes acyclic on deleting \(r\). Topologically order the remaining vertices, placing a terminal copy of \(r\) last. Start at \(r\) and repeatedly choose the last successor in this order until returning to \(r\). All intermediate steps strictly advance, and the sets of successors of the visited tails lie in disjoint successive intervals, with the initial \(r\) regarded as preceding the order. The resulting cycle gives at least \(g=q+1\) pairwise disjoint outgoing sets. For any deletion \(C_h\), at least \(q\) of these sets are contained in \(C_h\). Choose \(h\) minimizing \(F(C_h)\) for the full trace. If all rows violated the desired inequality, each of these \(q\) outgoing values would exceed \(F(C_h)/q\), contradicting (6.3). This proves the game inequality for every nonnegative convex trace. It also proves hereditary \(W\) by using modular functions on induced subgraphs, since a sink settles the modular inequality immediately and the feedback-vertex property persists. In particular the two four-site obstructions above can occur even when the game inequality always holds.

### 6.4. A small-order exclusion for every block dimension

**Theorem 6.2.** In any sinkless \(QFree(q)\) graph of order \(n\le 3(q+1)/2\), there are at least \(q+1\) pairwise disjoint outgoing sets. Consequently a strict breach for a nonnegative convex trace requires
\[
                 n\ge \left\lfloor 3(q+1)/2\right\rfloor+1.
 \tag{6.15}
\]

**Proof.** Take a shortest directed cycle \(C\) of length \(s\ge q+1\). Label its vertices by residues in their cyclic order. The \(m=n-s\le s/2\) outside vertices induce a DAG. A detour is a path from \(a\in C\) to \(b\in C\) with at least one internal vertex, all internal vertices outside \(C\). Its length \(L\le m+1<s\) implies \(a\ne b\), and the positive forward gap from \(a\) to \(b\) is at most \(L\) by closing the detour along \(C\). Edges within \(C\) are just its cycle edges by shortestness.

For each outside vertex \(v\) on a detour, consider all possible entries \(a\) that reach \(v\) and destinations \(b\) reachable from \(v\), with no intermediate cycle vertex. Every entry can be paired with every destination, since the outside part is acyclic. For a fixed integer lift of an entry \(a\), lift every destination to the interval \([a+1,a+m+1]\). Suppose first that for every \(v\) the lists of lifted destinations for different entries agree up to common translation by a multiple of \(s\). This holds automatically if \(2m<s\), since pairwise differences in \([-m,m]\) are then uniquely determined by their residues.

Let \(D(v,b)\) be the shortest length from \(v\) to \(b\) with all intermediate vertices outside. Assign the residue
\[
                 h(v)=\max_b\{b-D(v,b)\}\pmod s
 \tag{6.16}
\]
using the lifted destinations. Along any detour use the common lift determined by its entry \(a\), with endpoint heights \(a,b\) themselves. Heights increase by at most one on each step. On the first step this follows from the gap bound for every destination via a shortest continuation. On an external step \(v\to w\) it follows from \(D(v,b')\le1+D(w,b')\) for every destination \(b'\) of \(w\). The last step follows from \(D(v,b)=1\) at the final external vertex. Thus every integer strictly between the lifted endpoints occurs as an external height. At most \(m\) residues are assigned, so choose \(r\in C\) unassigned. Every cycle meets \(C\), and its successive visits advance by positive forward gaps totaling a positive multiple of \(s\). It cannot skip \(r\), so every cycle contains \(r\). The construction in §6.3 gives the claimed disjoint sets.

It remains to handle incompatible lifts. Necessarily \(s=2m\), and two destinations \(b,d\) at some \(v\) have differences \(m,-m\) in two lifts. They occupy the endpoints of their two length-\(m\) intervals. The entries are therefore \(a=b-1\) and \(c=d-1\) modulo \(s\), after relabeling. The detours through \(v\) from \(a\) to \(d\) and from \(c\) to \(b\) have length \(m+1\) by the gap bound. Both use every outside vertex, necessarily in the same order \(x_1,\ldots,x_m\) by acyclicity. No forward edge can skip a vertex of this chain, since it would shorten the first detour. No cycle vertex can enter \(x_j\) with \(j>1\), as it could then reach both antipodal destinations by detours of length at most \(m\). The next \(m\) residues cannot contain an antipodal pair. The same argument with the two antipodal entries prohibits exits to \(C\) before \(x_m\). Only \(a,c\) can enter \(x_1\), since their intervals of the next \(m+1\) residues are the only ones containing both destinations. Likewise only \(b,d\) can receive from \(x_m\). Consequently the \(m\) outside rows and all cycle rows except \(a,c\) have disjoint outgoing sets. Their number is \(3m-2\ge2m=s\) since \(s\ge3\) is even. The trace conclusion follows by the minimum-deletion argument of §6.3. \(\square\)

## 7. Complex phases and supports of arbitrary size

### 7.1. A cycle condition and an explicit open neighborhood

**Theorem 7.1.** On a hereditarily \(W\) graph the exponential game passes in each of the following classes. Each matrix may also occur as a summand, respecting the vertex spaces, with the same common law (1.5).

1. Every simple cycle of length at least three in the matrix support has edge product of nonnegative real part, in some orthonormal bases within the vertices.
2. With the same convention about bases, \(H=cI+B\), \(B_{ii}\ge0\), and \(D_*=\max_i\sum_j |B_{ij}|\) satisfies \(2(e^{D_*}-1)\le1\). All complex phases are allowed.
3. On scalar sites \(H=cI+b vv^*\) with \(b\) real of either sign.

The first class includes arbitrary forests and, for example, cyclic bands with just nearest-neighbor interactions and total phase \(\pi/2\). A nonreal cycle product is invariant under diagonal changes of phase and cannot be made entrywise nonnegative. The second class has no sparsity or sign condition on its off-diagonal entries. For example a nearest-neighbor circulant with constant real diagonal and arbitrary complex nearest-neighbor coefficient \(u\) satisfies it if \(2|u|\le\log(3/2)\).

**Proof.** In the first case shift by a scalar to make the diagonal nonnegative. This multiplies all partition functions by a common factor. Expand \(\det(I-zH[S])\) as a polynomial in the activities of simple cycles, including loops and two-cycles. A cycle carries \(z^{\text{length}}\) times the diagonal entry, the squared edge modulus, or twice the real part of the oriented product, respectively. The latter combines the two orientations. Each cycle contributes a minus sign by the permutation sign rule. Thus the determinant is the sum over disjoint families of the products of negative activities, with only cycles contained in \(S\) retained.

Here is the needed formal power series fact. On an incompatibility graph of objects of activities \(a_i\), let \(P(T)\) sum the products of \(-a_i\) over independent subsets of \(T\), including the empty product. Then
\[
 \frac{P(T-i)}{P(T)}
   =\left(1-a_i\frac{P(T\setminus N[i])}{P(T-i)}\right)^{-1}.
 \tag{7.1}
\]
The inner quotient is a product of successive deletion ratios on smaller sets. Induction and the geometric series show coefficientwise nonnegativity. Taking the negative logarithm of the denominator on the right and telescoping proves coefficientwise nonnegativity of \(-\log P(T)\). Apply this to intersection of cycles. Removing vertices of the matrix just sets absent activities to zero. Since
\[
 -\log\det(I-zH[S])=\sum_{k\ge1}\frac{z^k}{k}\operatorname{tr}H[S]^k ,
 \tag{7.2}
\]
each trace power of positive degree is a nonnegative sum of indicators that the union of some cycles is contained in \(S\). The constant exponential term is modular. Summation proves supermodularity and monotonicity.

For the second assertion, label each coordinate by its vertex. In the expansion of the trace exponential, a rooted closed matrix walk with vertex support \(T\) contributes its real product times \(\ell(T)\) from (1.6) to the averaged deletion minus successor difference, with the factorial denominator. Products may be replaced by their real parts by reversal. For intersecting nonempty sets \(X,Y\),
\[
 \ell(X\cup Y)\le\ell(X)+\ell(Y)-\ell(X\cap Y).
 \tag{7.3}
\]
Indeed \(I_{X\cup Y}=I_X\cap I_Y\) and \(I_X\cup I_Y\subseteq I_{X\cap Y}\). Thus along any connected list of edges spanning \(T\), we can pay \(\ell(T)\) by the sum of their two-endpoint slacks, with repetitions allowed. This also applies to an edge inside a single vertex.

Drop the common scalar shift. The degree-two contribution is
\[
 B_2=\tfrac12\sum_{i,j}|B_{ij}|^2\ell(\{\operatorname{lab}(i),\operatorname{lab}(j)\}).
 \tag{7.4}
\]
In each length \(k\ge3\) walk omit one occurrence \(f\) of minimum modulus. The other occurrences still form a connected spanning path. Charge the support slack to them by (7.3). For any charged occurrence \(e=(i,j)\), the product in absolute value is bounded by \(|B_{ij}|^2\) times the product on the \(k-2\) remaining occurrences other than \(e,f\). For each ordered choice of the two positions and fixed oriented \(e\), summing these remaining products costs at most \(D_*^{k-2}\). Indeed they form two paths extending from the fixed endpoints of \(e\), with the edge at \(f\) removed. Drop all endpoint constraints there and use the absolute row and column sums. A zero-length path has cost one. Dropping the minimum restriction after the product bound can only increase this sum. Summing over \(k(k-1)\) choices gives total possible loss at most
\[
 2 B_2\sum_{k\ge3} \frac{k(k-1)}{k!}D_*^{k-2}
      =2 B_2(e^{D_*}-1).
 \tag{7.5}
\]
The degrees zero and one are nonnegative. This proves the second assertion, including for disconnected supports and arbitrary multiplicities. If the radius inequality is strict and the average is zero, every nonzero edge joins labels of zero pair slack and all present singleton slacks vanish. Conversely these conditions force zero slack on each walk by (7.3).

For the last assertion, after scaling out \(e^c\) the trace is
\[
 |S|+\exp\!\left(b\sum_{j\in S}|v_j|^2\right)-1.
 \tag{7.6}
\]
Each elementary mixed difference of the exponential term is a positive factor times \((e^{b|v_i|^2}-1)(e^{b|v_j|^2}-1)\ge0\). Nonnegative singleton values then imply monotonicity. \(\square\)

### 7.2. Enlarging the shared space under permutation symmetry

One might try replacing the shared vertex in Theorem 3 by a whole cell to evade interlacing. Here is an obstruction for that construction that does not bound the dimension of the cell.

**Theorem 7.2.** In the cyclic join of \(U,Y,y_2,\ldots,y_q\), assume \(|U|=N=qb+1,\ b\ge1\), internal outdegrees in \(U\) at most \(b\), and the internal graph on \(Y\) passes the undivided one-coordinate inequality for \(H[Y]\). Assume
\[
 H[U+Y]=
 \begin{pmatrix} aI+cJ&\mathbf1 v^*\\ v\mathbf1^\top&D\end{pmatrix}.
 \tag{7.7}
\]
Here \(a,c\) are real, \(D\) is any Hermitian matrix, and \(v\) is arbitrary complex. Couplings to the other positions are arbitrary. Then there is no strict breach.

**Proof.** Pinch away the singleton positions as in §2.2. Set \(d=Z(U)\), \(t=Z(U+Y)-d\). A good internal row \(i\) in \(Y\) satisfies \(qZ(O_i^Y)\le Z(Y-i)\), while \(Z(U+Y-i)\ge d+Z(Y-i)\). Thus a strict breach would give \(qz_2>d+R\), the first strict exterior constraint of (2.4). All other exterior constraints are unchanged, so \(R>(q-1)t\).

For \(x\ge0\) set
\[
 B_x=\begin{pmatrix}a+cx&\sqrt x\,v^*\\ \sqrt x\,v&D\end{pmatrix},
 \quad L(x)=\operatorname{tr}e^{B_x},\quad \delta(x)=L(x)-e^{a+cx}.
 \tag{7.8}
\]
On \(m'\) points of \(U\) together with \(Y\) the trace is \(F_{m'}=(m'-1)e^a+L(m')\), also at zero. This follows by separating the constant direction. In particular \(t=\delta(N)\). We prove \(qF_b-F_{qb}\le(q-1)t\), contradicting the strict interior rows by monotonicity.

For \(x>0\) take eigenvalues \(\lambda_j\) of \(B_x\) and squared first-coordinate overlaps \(w_j\) in an eigenbasis. Put \(M_x(s)=\sum_j w_j(\lambda_j-a)e^{s(\lambda_j-a)}\). Then
\[
 L'(x)=e^a M_x(1)/x,\qquad
 L''(x)=\frac{e^a}{x^2}\int_0^1 M_x(s)M_x(1-s)\,ds .
 \tag{7.9}
\]
Indeed the characteristic determinant \(P_x(z)\) is affine in \(x\) by its Schur formula. Its logarithmic derivative in \(x\) is
\[
 \partial_x\log P_x(z)
 =\frac{1-(z-a)((zI-B_x)^{-1})_{11}}x
 =-\frac1x\sum_j\frac{w_j(\lambda_j-a)}{z-\lambda_j}.
 \tag{7.9a}
\]
Integrate \(e^z\partial_z\log P_x(z)\) around a fixed enclosing circle with factor \(1/(2\pi i)\), giving \(L(x)\) by residues. Differentiate in \(x\) and integrate by parts in \(z\). For the second derivative use \(\partial_x^2\log P_x=-(\partial_x\log P_x)^2\). The integral for two denominators is \(\int_0^1 e^{s\lambda_i+(1-s)\lambda_j}ds\) by subtraction or the coincident limit, proving (7.9).

Now \(M_x\) is increasing weakly, with derivative a sum of weighted squares times positive factors. If \(c\ge0\), \(M_x(0)=cx\ge0\), so \(L\) is convex. If \(c<0\), then \(L''\ge0\) wherever \(L'\le0\), strictly at its zeros because \(M_x(0)<0\) and \(M_x(1)=0\) there. Thus every zero crosses upwards and there can be at most one. If \(L'(b)\le0\) in this case, the tangent at \(b\) supports \(L\) globally, by convexity up to any minimum and subsequent increase. In both supporting-tangent cases
\(qL(b)-L(qb)\le(q-1)L(0)\), so the claimed inequality follows from \(L(0)=e^a+Z(Y)\) and \(t\ge Z(Y)\). Finally, if \(c<0\) and \(L'(b)>0\), \(L\) increases from \(b\) onwards and so does \(\delta\). Use \(q\delta(b)-\delta(qb)\le(q-1)\delta(N)\) and convexity of \(e^{a+cx}\) between zero and \(qb\). This proves the claim. \(\square\)

### 7.3. A restriction on negative-energy constructions

There is a separate algebraic obstruction to a proposed choice of a single high mode with every deletion negative. Let \(B\) be invertible Hermitian of order at least two, with just one positive eigenvalue and every one-point deletion negative definite. Let \(t\) be orthogonal to the positive eigenspace and \(R(S)=-t_S^* B[S]^{-1}t_S\), with empty value zero. On any oriented graph on these coordinates,
\[
                         R(O_i)\le R(V)\quad\text{for some }i.
 \tag{7.10}
\]
Indeed \(R\) is increasing on proper subsets by maximizing \(2\operatorname{Re}t^*x+x^*Bx\) over vectors supported there. Write \(L=B^{-1}, x=Lt\). Block elimination gives \(R(V\setminus J)-R(V)=x_J^* L[J]^{-1}x_J\) for one- and two-point \(J\). Complementary determinants give \(L_{jj}>0\) and \(\det L[jk]<0\). If every outgoing value were larger, for each pair \(j,k\) at least one of those two rows omits both, forcing the two-point difference to be positive. Expanding the inverse yields
\[
 2\operatorname{Re}(\bar x_j L_{jk}x_k)>L_{jj}|x_k|^2+L_{kk}|x_j|^2 .
 \tag{7.11}
\]
Consequently \(x^*Lx>0\), impossible on the negative eigenspace containing \(x\). Also \(R(C_i)\ge R(V)\) by the one-point formula. Thus \(q e^{R(O_i)}-e^{R(C_i)}\le(q-1)e^{R(V)}\) in the row from (7.10). This statement concerns the Schur complement energies themselves. It does not replace a finite exponential compression by its asymptotic approximation.


## 8. Implications and reductions

Here \(U\) as a predicate, rather than a cell name, means a stochastic selector \(P\) with \(qPA\le J-I\). Predicate \(E\) allows \(PM+\epsilon(I-P)\le J\) for \(0<\epsilon\le1\). In both, a nonempty closed set of active rows is allowed and every target is tested. Predicate \(F_1\) asks for a probability \(p\) such that for each target \(j\), vertices on a common \(g\)-cycle with \(j\), excluding \(j\) and \(I_j\), have mass at least \((q-1)p(I_j)\). This is the finite first test of [Pillar 38, (27)](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md). It implies \(W\) since the available mass is at most \(1-p_j-p(I_j)\).

### 8.1. Arrows with a one-coordinate endpoint

Use \(X=Q_1^{\mathbb C}\) or \(Q_1^{\mathbb R}\). On sinkless free graphs at each cutoff the following table uses **universal** for an implication equivalent to the assertion that every such graph satisfies \(X\). The reverse field implication is discussed separately.

| Other test \(Y\) | \(Y\Rightarrow X\) | \(X\Rightarrow Y\) |
|---|---|---|
| \(U\) | yes | no |
| \(K\) | yes | no |
| \(Q_a\), same field, \(a\ge2\) | yes | no |
| \(E\) | universal | no |
| \(F_1\) | universal | no |
| \(W\) | universal | yes |

For \(U\) use a stationary law \(p\) of the active selector, extended by zero, and set \(\lambda_{hi}=qp_hP_{hi}\) in (1.4). A stationary law exists by taking a subsequential limit of Cesàro means. Taking \(\epsilon=1\) gives \(U\Rightarrow E\), and stationary averaging gives \(E\Rightarrow W\). We have
\[
 U\Rightarrow K\Rightarrow Q_a^{\mathbb C}\Rightarrow Q_a^{\mathbb R},\qquad
 Q_{a+1}^{\mathbb F}\Rightarrow Q_a^{\mathbb F},\qquad
 Q_{2a}^{\mathbb R}\Rightarrow Q_a^{\mathbb C} .
 \tag{8.1}
\]
Indeed a strict breach persists upon adding a sufficiently negative coordinate, and replacing each complex entry by its real two-by-two multiplication matrix preserves compressions and doubles every trace. In particular both versions of \(Q_2\) imply both versions of \(Q_1\), strictly by Theorem 4. We have no converse to \(Q_1^{\mathbb C}\Rightarrow Q_1^{\mathbb R}\) in general. Real witnesses for failure of supermodularity do not decide that question.

Here are the negative proofs. Theorem 4 gives the failures of \(X\Rightarrow Q_a,K,U\). There is even a direct reason that \(K\) fails on \(D_0\). In (1.4), the large output \(U_0\) uses mass \(q p_{y_q}\le1-p(U_0)\), because its receiving deletions must be exterior. Likewise \(q p(U_0)\le1-p_y\) and \(q p_{y_j}\le1-p_{y_{j+1}}\) for \(1\le j<q\). Summing forces equality throughout, hence equal cell masses \(1/g\) by cyclic iteration. The full interval output consumes every interval coordinate on all exterior deletions. Each interior output contains an interval point, so would have to use interior deletions only. Its common coordinate \(y\) then requires \(q p(U_0)\le p(U_0)\), impossible. On \(D_-\), strict slack gives \(E\) by taking identical optimal dual rows and \(\epsilon=1-v\). Both extensions satisfy \(F_1\) with the dual used in §3.1. Different outer positions share a \(g\)-cycle. Two distinct interval residues at offset \(s\) share one because \(\lceil s/b\rceil+\lceil(n-s)/b\rceil=g\) and shortest paths concatenate. The only extra loss at a split target is its sibling's mass, restoring the old unsplit diagonal in the count. At \(z\) the cycle through \(y_2,\ldots,y_q,u\) supplies \((q-1)/g\), which suffices.

For \(D_+\), every dual at value one is the old law extended by zero. The primal binds all old rows and is strict at \(z\), so a dual vanishes there and equalizes all old columns by positivity of the primal there. Invertibility gives uniqueness. If \(E\) held, its stationary law would be this dual. Every old row would be active with zero transitions to \(z\) by stationarity. Averaging the inequalities would force all old columns to bind at every old row. With core size \(N\), restricted selector \(P_0\) and core matrix \(M_0\), this gives
\[
 P_0(M_0-\epsilon I)=J-\epsilon I,\qquad M_0\mathbf1=N\mathbf1 .
 \tag{8.2}
\]
Indeed the right side of the first equation is invertible, hence so is \(P_0\), and \(P_0\mathbf1=\mathbf1\). The second equation contradicts the differing outdegrees. This proves \(X\not\Rightarrow E\).

Finally take a cycle of length \(m>2g+2\) with an extra arc \(0\to2\). No \(g\)-cycle exists, so \(F_1\) fails since the sum of demands is positive. Deleting 0 gives a DAG, so §6.3 proves \(X\). The graph is strong, irregular on both sides and nonnormal at 0. Any proper nonsingleton module must be contained in the exits of an outside predecessor, hence be \(\{1,2\}\), distinguished by vertex 3. Thus all the displayed negative arrows have strong prime irregular nonnormal witnesses for every cutoff.

### 8.2. Why the two remaining scalar sufficiency arrows are universal questions

**Theorem 8.1.** For a fixed field and cutoff, any one-coordinate breach on a sinkless free graph can be transferred to a strong free graph of **strict** scalar slack. If the initial graph has hereditary \(W\), so does the new one. Consequently testing \(X\) even just on strong graphs with \(v<1\) is equivalent to the unrestricted assertion. The same reduction works with hereditary \(W\) imposed throughout.

**Proof.** Let \(U\) have a finite strict witness \(H_U\). Scale by a scalar shift so \(Z(U)=1\). Place this block on \(D(U)\), with exterior exponential weights initially all one. Interior surpluses are exactly the original positive ones and exterior surpluses vanish. There is a perturbation of the exterior weights alone making every exterior surplus positive. To see this, the derivative from \(q\) exterior weights to those \(q\) rows is the exterior principal submatrix of \(I+qA_{C_g}-J\). It is invertible. The full matrix has kernel precisely the constants since \(I+qA_{C_g}\) is invertible and takes constants to constants. Its column sums vanish, so a vector vanishing at the interior position and sent to zero on every exterior row is in the full kernel and hence zero. Apply the inverse to the all-ones vector and take a small positive multiple, preserving positivity of weights and the finitely many interior margins.

Replace each exterior position by \(m\) independent copies with complete joins. Realize its old exponent on the unit constant vector and give all orthogonal contrasts exponent \(-P\). On deleting one copy, the remaining constant direction has exponent \((1-1/m)\log z_j-P/m\), and the other directions have exponent \(-P\). Thus the partial trace tends to zero while the whole-cell trace tends to \(z_j\). For fixed finite \(m\) the strict witness transfers for sufficiently large finite \(P\).

To choose \(m\), put \(h=v_q(U)<q\). Indeed for any probability the row at a maximum weight of size at least \(1/|U|\) scores at most \(q-(q-1)/|U|\). Put \(\delta=1-h/q>0\). Give the interior and the first \(q-1\) exterior cells mass \(a=(1-\delta/(2q))/q\) each, and the last cell mass \(\delta/(2q)\). Use an optimal dual inside, uniformly split the other masses. Every interior column costs at most \(ha+\delta/2\le1-\delta/2\), and every exterior column at most \(qa+1/m<1\) for \(m>2q/\delta\). The joins give strength and freeness as in §2.2. Hereditary \(W\) is preserved by the cell argument of §3.1. \(\square\)

In particular \(W\Rightarrow X\) and \(E\Rightarrow X\) each imply universal \(X\), because every strict-slack graph passes both antecedents. Conversely universal \(X\) implies both arrows. This equivalence leaves the truth value open. A positive result on all free graphs would also settle the full weighted conjecture via the diagonal test.


### 8.3. Reduction to prime, irregular, nonnormal graphs

**Theorem 8.2.** The strong graph of Theorem 8.1 can also be required to be prime, irregular on both sides and nonnormal. Hereditary \(W\) is preserved when available. If the original breach has \(v=1\), a second such transfer has \(v=1\) as well.

**Proof.** Denote the ordinary cells in the preceding construction by \(B_0,\ldots,B_q\), with \(B_0=U\). To obtain the equality version omit the splitting and keep exterior singletons. For every ordinary vertex \(x\in B_i\) add a private vertex \(z_x\), with precisely
\[
                 x\longrightarrow z_x,\qquad
                 z_x\longrightarrow B_{i+1}\cup B_{i+2}
 \tag{8.3}
\]
(indices modulo \(g\), the second arrow meaning all possible targets). A closed walk using a private vertex traverses it in a two-step passage advancing one or two positions. Each ordinary step advances zero or one. Hence a closed walk crossing positions has length at least \(g\). Strength is immediate. A private vertex has indegree one and outdegree at least two, and ordinary vertices have indegree at least two. Outdegrees also vary, since the private vertices assigned to the cell two positions before \(U\) have exit size \(|B_{q}|+|U|\), whereas those owned by originals in \(U\) have size twice the exterior size. In choosing the split size take \(m>|U|\) as well. The singleton version has \(|U|>1\) since the input is sinkless.

For primality, a module with two ordinary vertices must contain the private vertices of both. If its ordinary part meets several positions it meets them all, by the cycle argument in §3.1, and then contains every ordinary vertex by the incidence of the neighboring positions. If its ordinary part is contained in a single position \(i\), a vertex of \(B_{i+2}\) receives from the private vertices but not the ordinary members, a contradiction. A set of at least two private vertices alone is distinguished by an owner. A module with a single ordinary vertex \(x\in B_i\) and a private vertex must include \(z_x\), since otherwise \(z_x\) receives from \(x\) but from no private member. An ordinary predecessor in \(B_{i-1}\) distinguishes \(x,z_x\). This proves primality.

Choose the small exterior perturbation in Theorem 8.1 sufficiently small that the trace of any two consecutive whole cells multiplied by \(q\) exceeds the total trace. At zero perturbation this is \(2q>g\), and after splitting the limiting whole-cell values are unchanged. For large finite \(P\) the margins remain positive. Give each private vertex a sufficiently negative isolated exponent. Every old row stays strict and each private row is strict by the two-cell inequality.

For strict scalar slack the dual of Theorem 8.1, extended by zero, still works strictly since each individual ordinary row has mass less than \(1/q\). In the equality version use the optimal inner laws scaled by \(1/g\) and exterior masses \(1/g\) on both sides, with zero on private points. These are feasible at one, as the new rows score \(2q/g\) and new columns cost at most \(q/g\).

Finally consider any induced subgraph and nonnegative weights. If there are no ordinary points use a sink. Given a nonempty ordinary cell followed by two empty ones, either a retained private vertex of this cell is a sink or the cell has no exits, and its internal \(W\) suffices. Otherwise gaps are isolated. Fill each gap with the surviving private vertices of the preceding cell. If none survive, that preceding cell has no exits and again suffices. Each of the resulting \(g\) nonempty cells has internal \(W\). Its exits go only to the next cell and possibly to unused private vertices belonging to owners in that cell. Indeed a private cell inserted in a gap sees only the following ordinary cell. Write \(s_i\) for the masses of the resulting cells and \(a_i\) for the unused private masses of their owners, zero for inserted cells. Some row in each cell scores at most \(s_i+q s_{i+1}+q a_i\). Their average is \(\sum s_i+(q/g)\sum a_i\), at most the total mass. This proves the hereditary claim. \(\square\)

This reduction is conditional on a breach. It places the full one-coordinate question on the strong prime strict-slack class without exhibiting a breach there.


### 8.4. Supplying the common cycles for \(F_1\)

**Theorem 8.3.** At every cutoff and over either field, the assertion \(F_1\Rightarrow X\) on sinkless free graphs is equivalent to universal \(X\). If it fails, a strong prime irregular nonnormal witness exists.

**Proof.** By Theorem 8.1 a breach gives a sinkless free graph \(U\) with a strict matrix witness and \(W\). Use the unsplit exterior construction of Theorem 8.1, with each cell initially of trace one and the exterior weights perturbed sufficiently little. We will give every added vertex both \(y_1\) and \(y_2\) as successors. At vanishing added trace its margin from those two alone is close to \(2q-g>0\).

We first give a procedure inside the interior position. Call the vertices of \(U\) original. For each unordered pair of originals joined by an arc, supply a return path of length \(g-1\) with fresh internal vertices unless the pair already shares a \(g\)-cycle. For each nonadjacent pair \(u,v\), whenever \(g\ge4\), supply two opposite paths of lengths \(l,g-l\) with disjoint fresh interiors, again skipping any pair already on a common \(g\)-cycle. At the moment of addition choose
\[
        \max(2,g-d(v,u))\le l\le\min(g-2,d(u,v)),
 \tag{8.4}
\]
where \(d\) is the current directed distance, allowing infinity. The interval contains an integer, since both distances are at least two and their sum is at least \(g\). Each step preserves freeness. A cycle using a new path traverses it completely. Its return either uses the other path or costs at least the old return distance. For the return path added opposite an arc the same check uses the single step. No new direct arc between originals is needed. Processing pairs sequentially makes the argument independent of possible distance decreases.

Also give each original \(u\) one further vertex \(z_u\) with only \(u\) as predecessor and no internal successors. Call all the new vertices auxiliary. Give all of them the two exterior exits specified above. Keep \(y_q\) sending only to originals. A mixed cycle taking the exit to \(y_2\) must first have reached an auxiliary from an original in at least one internal step. Thus even this exit gives cycle length at least \(1+1+(q-1)=g\). All other mixed cycles respect the ordinary cyclic lower bound. Strength follows from the path construction. Give the auxiliaries isolated exponents \(-P\). For large finite \(P\) their own rows pass the strict reverse by the two exterior exits, and all old margins remain positive by continuity.

We construct a law \(p\) on the originals with
\[
 (q-1)p(I_j^U)\le p(O_j^U)+[g\ge4]\,
       p\big(U\setminus(\{j\}\cup I_j^U\cup O_j^U)\big).
 \tag{8.5}
\]
When two paths of length at least two fit, (8.5) is just the scalar dual and follows from \(W\). At the lower endpoint \(g<4\) one has \(q-1=1\). A skew-symmetric finite game has value zero by transposition and minimax. Apply this to \(A_U-A_U^\top\) to obtain \((A_U-A_U^\top)p\ge0\), precisely (8.5). This endpoint argument uses no additional freeness property.

Use masses \(p/g\) on originals, \(1/g\) on each exterior singleton, and zero on auxiliaries. At an original target, the \(q-1\) exterior points other than \(y_q\) pay for the exterior predecessor \(y_q\). The additional payment is given by (8.5), since all indicated original points share a \(g\)-cycle and are not predecessors. At each exterior target, the other nonpredecessor positions in the original cyclic join pay exactly the demand. An auxiliary can have positive incoming mass only if it is a first internal point with an original predecessor \(u\), or is \(z_u\). Then the cycle through \(y_2,\ldots,y_q,u\) and that auxiliary supplies \((q-1)/g\), sufficient. Thus \(F_1\) holds.

For primality intersect a module with the old cyclic graph on originals and exterior positions. If this intersection meets multiple old positions it is the entire old graph, by the argument of §3.1. Every auxiliary is then forced. An omitted auxiliary would send to \(y_1\) but miss at least one original, since it has at most one original exit and \(|U|\ge2\). If the intersection consists only of originals, none can coexist in the module with an auxiliary, since \(y_q\) sends to the former and misses the latter. Distinct originals alone are separated by their private vertices. If the intersection is one exterior point, an auxiliary in the module sends to both \(y_1,y_2\). For an exterior point other than \(y_1\), the exterior target \(y_1\) distinguishes it from the auxiliary. For \(y_1\), some original sends to \(y_1\) and misses the auxiliary, which has at most one original predecessor.

It remains to check a subset of auxiliaries only. Each auxiliary has one predecessor, along a path beginning at an original or at its own original owner in the case of \(z_u\). Choose a member closest to the start of its path. Its predecessor lies outside and must send to all members. This is impossible for a nonsingleton when the predecessor is auxiliary, since it has only one internal exit. For an original predecessor all members must be first points with that same predecessor. Their next internal targets are distinct and outside the set, with at most one member having no internal target. Indeed paths with one internal vertex have distinct original endpoints for a given start, and longer paths have private second points. This excludes the last possibility. Finally \(z_u\) has degrees one and two, the indegree at \(y_1\) is larger than one, and \(y_1\) has outdegree one. Both irregularities and nonnormality follow. \(\square\)

The equivalence for \(F_1\) is on the full free domain. The auxiliary path construction has not been shown to preserve hereditary \(W\). The paths establish a conditional reduction without positing any weighted CH counterexample.


## 9. Verification and conclusions

### 9.1. What is finite

The companion [exact verifier](verify_astra_datg69.py) uses Python integers and rational numbers only. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/verify_astra_datg69.py
```

Its finite checks have the following scope.

* Characteristic polynomial comparisons use degree plus one evaluations after a diagonal similarity eliminates the square root in (6.10). The program checks the exact defect, the rational spectral bounds used for both four-point obstructions, the Taylor coefficients of (5.11), and derivative determinants. The huge graph in (3.3) is handled by the estimates of §3.3, without attempting to allocate its adjacency matrix.
* The exterior recurrence is tested uniformly over \(2\le q\le64\), including its converse reconstruction, the error budget and the strict-slack mass choice. The interlacing length bound is checked on 3,289 lists. The integral inequality (2.3) is proved analytically.
* The program constructs 120 small interval examples across both choices of splitting and adding the extra point. It checks return distances, the stated scalar laws, \(F_1\) payments and an actual sequence of multiset operations. Another 30 graphs check the cycle and four-site realizations. Twelve private-vertex extensions and six common-cycle completions check the graph operations of §8, including module closure and the latter construction's payments. The examples testing conditional reductions use ordinary free inputs and do not assert a strict exponential breach.
* Of \(2^{10}\) possible patterns of required pairs and triples on four sites, 296 avoid (6.4). The program constructs comparisons for every such pattern on six rational data sets, checking all elementary squares, for 1,776 constructions. The proof of Theorem 6.1 handles arbitrary admissible trace data.

These checks are independent of the proofs for unbounded \(q\). In particular, a finite loop tests neither all Hamiltonians nor the universal entropy assertion.

### 9.2. Decision boundary

The single-coordinate question **on Pillar 60's graphs is settled affirmatively**, with exact value and attainment. Two is the minimum block dimension for a breach on its explicit negative family. The transfer in Theorem 3 applies to every interior admitting the packing law, without symmetry of the Hamiltonian. The new determinant certificate of §4 works even where that packing law fails on the full graph.

Three distinct thresholds should be kept separate. The exponential first loses supermodularity on three sites. A comparison of the form (6.2) can first be impossible on four sites, with the precise incidence obstruction (6.4). The three-site construction is the triangle calculation in §6.2 with all three pairs required, and one or two sites follow directly from (1.3). Consequently a strict breach on hereditary \(W\) needs a summand meeting at least four sites. No four-site game breach follows from this statement. On a free graph of any scalar value, (6.15) also restricts the order.

The principal unresolved question is whether a one-coordinate breach exists at all, even under hereditary \(W\). Its minimum order and minimum actual support are unknown. The reverse field implication \(Q_1^{\mathbb R}\Rightarrow Q_1^{\mathbb C}\) is unresolved here. The arrows from \(W,E,F_1\) in §8 are equivalent to the universal question, so the reductions determine their logical strength without assigning them a truth value. For scalar convex functions outside the operator-convex class, the exact supermodularity test does not give a complete game classification. In particular we do not assert a universal verdict for the powers \(p<-1\) or \(p>2\). Neither universal weighted CH nor its degree formulation is proved here.

