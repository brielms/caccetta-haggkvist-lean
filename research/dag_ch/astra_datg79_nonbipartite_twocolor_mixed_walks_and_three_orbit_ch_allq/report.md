# Mixed returns and three-orbit games

**Pure DATG · Pillar 79 · Integer cutoffs \(q\ge2\)**

## Abstract

We prove weighted Caccetta–Häggkvist for **every three-orbit action of a group of prime order at \(q\ge6\)** with arbitrary masks. Two- and three-step returns draw on the same deficit. In the last dense case two incompatible interval sums would have to coexist. For general finite groups we give simultaneous growth certificates and exact equality tests. For Abelian groups we prove a two-period inequality and reduce the outstanding question to a sign problem for explicit integers.

For two equitable cells it suffices to have separate transitive actions on certain within-cell relations, even if neither extends to the graph. A second theorem uses prescribed two-step reaches and needs no group. Mixed neighborhood and projection bounds give further certificates in any dimension. Strong prime examples separate the hypotheses from graph symmetry and the maximum-cross-density test. Finally even a single prescribed cyclic word at the cutoff can be indispensable with all other word traces and separate isomorphism types supplied.

| Available data | Where to start |
|---|---|
| A finite action with arbitrary masks | Theorems 2.1 and 3.1, then the product-size criterion (4.50) |
| Abelian periods or a cyclic internal interval | Theorems 4.2, 4.4, 4.5 and Corollary 4.6 |
| Counts alone on a specified Abelian group | The integer count (4.31) for regular orbits and the strict-failure reduction (4.30) |
| Two-step rectangles or known cross walks | Theorems 5.1 and 5.2 |
| Short word products or their Gram matrix | Theorems 6.1 and 6.2 |
| A proposed quotient or trace reduction | Theorems 7.1–7.2 and 8.1–8.2 |

## 1. Conventions and scope

Write \(\mathrm{QFree}(q)\) for finite nonempty simple digraphs with no positive closed walk of length at most \(q\). A shortest returning subwalk is a cycle. Loops and opposite pairs are excluded. Use binary adjacency \(A\) in tail rows and a probability simplex \(\Delta\). Following [Pillar 71](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md), abbreviated P71, put
\[
 h=\lfloor q/2\rfloor+1,\qquad
 v_q=\max_{w\in\Delta}\min_x ((I+qA)w)_x .                         \tag{1.1}
\]
Write *passes* for \(v_q\le1\), *strict* for \(v_q<1\), and *tight* for equality. Passage gives \(1+q\delta^+\le |V|\) by uniform play.

In an equitable partition of sizes \(m_i\), block \(A_{ij}\) has row sum \(B_{ij}\) and column sum \(m_i B_{ij}/m_j\) throughout. Write
\[
 Q_{ij}=\frac{[i=j]+qB_{ij}}{m_j},\quad H=Q-J,\quad D_i=-H_{ii},
 \qquad v_q-1=\max_{z\in\Delta}\min_i(Hz)_i .                    \tag{1.2}
\]
Here \(J\) is all ones. Averaging any play within each row cell gives the indicated scores for its cell masses. Equal weights within cells attain the averages everywhere. A row law with \(p^\top H\le0\) certifies passage by pairing. Conversely if no column law gives all scores positive, separating the convex hull of the columns from the open positive orthant gives a nonzero nonnegative normal with supremum on the hull at most zero. Normalize it. Strict passage is equivalent by compactness to absence of nonzero \(z\ge0\) with \(Hz\ge0\).

An off-diagonal entry is *heavy* when \(H_{ij}>0\). For two cells use
\[
 (m_1,m_2)=(m,l),\quad B=\begin{pmatrix}r&a\\ b&s\end{pmatrix},
 \quad (\alpha,\beta)=(a/l,b/m),\quad (d,f)=(m-1-qr,l-1-qs).
 \tag{1.3}
\]
If \(D_1=d/m,D_2=f/l\ge0\), failure occurs exactly when \(u=q\alpha-1,v=q\beta-1\) are positive and \(uv>D_1D_2\). With both positive, tightness is precisely equality of the products. Solve \(uz_2>D_1z_1,\ vz_1>D_2z_2\) and their weak versions. At \(q=2\) every law satisfies \(w^\top(I+2A)w\le(\sum w_x)^2\) by orientation.

Members of a module have identical incidences in both directions to every exterior vertex. *Prime* excludes proper modules of size at least two. Stable colors start with one class and iteratively refine by old color and the two lists of neighbor counts by color. Nonnormal means \(AA^\top\ne A^\top A\).

We state the two additive inputs where used, [Kneser's theorem](https://arxiv.org/abs/1303.3539) and P71's extraction from the [DeVos classification](https://arxiv.org/abs/1301.0096). All applications to graphs are proved below. No regular directed girth conjecture is assumed.

## 2. Charging several lengths at one orbit

### 2.1. Products with a return budget

Let a group \(\mathcal G\) of order \(n\) act by automorphisms. With orbit basepoints \(o_i\) and stabilizers \(L_i\) of order \(\ell_i\), set
\[
 S_{ij}=\{g:o_i\to go_j\},\quad A_i=S_{ii},\quad a_i=|A_i|,
 \qquad nH_{ij}=q|S_{ij}|+[i=j]\ell_i-n.                         \tag{2.1}
\]
The orbits are coset spaces, the partition is equitable by transitivity, and the masks absorb their endpoint stabilizers on the respective sides. Successive masks multiply in walk order. A closed color word at \(i\) must miss \(L_i\) in its product through length \(q\). Conversely any such hit gives a return. Stabilizer factors may be inserted as pauses.

If \(U,V\) contain a subgroup \(L\) and \(U\cap V^{-1}=L\), then
\[
                         |UV|\ge |U|+|V|-|L| .                   \tag{2.2}
\]
For trivial \(L\), put \(\Gamma Z=ZV\). Minimize \(|\Gamma Z|-|Z|\) among sets containing \(x\) but no other element of \(xV^{-1}\). The least minimizer \(K_x\) exists by submodularity, since expansions preserve unions and expanded intersections lie in both expansions. Translation gives common size and common minimum. If \(y\ne x\) lies in \(xV\cap K_x\), then \(x\notin K_y\). Unless \(x\in\Gamma K_y\), the union is feasible at \(x\) and intersection at \(y\), forcing the intersection to minimize at \(y\). This gives \(K_y\subseteq K_x\), impossible. Thus each such incidence charges a distinct point \(x\) of \(\Gamma K_y\setminus K_y\) outside \(yV\), since \(y\in K_x\). Counting these points and \(yV\setminus K_y\) over all roots gives minimum at least \(|V|-1\). Apply to \(U\) at the identity. For general \(L\) delete \(L\setminus\{1\}\) from \(U\) first.

At one color write \(L=L_i,\ell=\ell_i,a=a_i,F=L\cup A_i\). Let \(T_k\) be the union of products of **all** positive closed color words based here of length at most \(k\).

**Theorem 2.1.** With \(\delta_i=nD_i\) one has
\[
 |T_k|\ge ka,\qquad
 \delta_i\ge
 \max_{\sum_{k=2}^q k b_k\le q}\sum_{k=2}^q b_k(|T_k|-ka),
 \qquad b_k\in\mathbb Z_{\ge0}.                                  \tag{2.3}
\]
For a nonempty one-sided periodic \(P\subseteq T_k\) of period order \(s\), put \(N=n/s=qm+t,\ 0\le t<q,\ |P|=ps\). For \(k<q\),
\[
 |T_k|-ka\ge s
 \left(p-k\left\lfloor\frac{N-1-p}{q-k}\right\rfloor\right).
 \tag{2.4}
\]
Here right periodicity by a subgroup \(K\) means \(PK=P\), and left periodicity means \(KP=P\). The inner floor is at most \(m\) when \(p\ge km+1\) and \(t\le q-k+1\).

**Proof.** Multiply padded sets \(L\cup T_k\), filling unused cost with \(F\). At each multiplication (2.2) applies by exclusion of positive returns. Using only \(F\) gives \(|F^k|\ge\ell+ka\), proving (2.3) and single-orbit passage.

Reverse and invert if necessary so \(P\) is right periodic. For \(J_0\supseteq P\) with \(FJ_0\cap L=\varnothing\) put \(b=|FJ_0|-|J_0|\). No stabilizer invariance of this set is needed. We claim
\[
 |F^j\setminus(L\cup FJ_0)|\ge j(a-b)\quad(1\le j\le k),
 \qquad |T_k|-ka\ge ps-kb.                                      \tag{2.5}
\]
Apply (2.2) to \(F,F^{j-1}\cup J_0\) with \(F^0=L\). Its hypotheses follow from \(FJ_0\cap L=\varnothing\) and internal freeness. Subtract \(\ell+|FJ_0|\), using \(J_0\subseteq FJ_0\), to gain at least \(a-b\) over the preceding left side. Add the disjoint \(P\) at the end. In the nested list \(P,FP,\ldots,F^{q-k}P\) every set is right periodic and misses the identity, hence misses the period subgroup. Some increment is at most \(s\lfloor(N-1-p)/(q-k)\rfloor\) by divisibility. Take the preceding set for \(J_0\). This proves (2.4). \(\square\)


### 2.2. A rectangle of two-step returns

We give the precise input [P71, Theorem 3.1](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md#3-a-product-lemma-for-arbitrary-finite-groups). If \(XY\) is a proper product of nonempty sets, \(x=|X|,y=|Y|\), \(0\le R<\min(x,y)\), there is a nonempty one-sided periodic \(P\subseteq XY\) with
\[
            |P|=ps,\qquad (p+1)s\ge x+y,\qquad
                    p\ge2\lfloor R/s\rfloor+1,                  \tag{2.6}
\]
where \(s\) is the period subgroup order. The last bound is part of the input. Appendix A gives the deduction from the structural classification. Rounding the sum bound alone would lose it. When \(|XY|\ge x+y-1\) the trivial period suffices. In the Abelian case the full period works by Kneser.

**Lemma 2.2.** Suppose \(XY\subseteq T_2\) with \(x,y>n/q\). It suffices that these be cost-two letters at a single root, with all padded concatenations free through budget \(q\). Then
\[
                  \delta_i\ge q(x+y)/2-n.                        \tag{2.7}
\]
If equality holds with \(x=y\), then \(q=2r_0+1,\ N=qj+r_0+1,\ x=y=(j+1)s,\ \delta_i=r_0s\), and \(\ell\mid s,\ s/\ell\equiv1\bmod q\).

**Proof.** Since the product misses 1, \(x+y\le n\), so \(q>2\). Apply (2.6) at \(R=n/q\), orienting as in (2.4). Write \(q=2r_0+\epsilon,\ N=qj+t\). We have \(p\ge2j+1,\ \delta_i\ge r_0s(p-2j)\). The set \(J_0=\bigcup_{b=1}^{r_0}P^b\) has size at least \(r_0ps\) by (2.2) with trivial subgroup on \(\{1\}\cup P\). It misses the period subgroup, hence \(r_0p\le N-1\). For even \(q\) this forces \(p=2j+1,\ t\ge r_0+1\), and the right side of (2.7) is at most \((q-t)s<r_0s\). For odd \(q\), \(FJ_0\) still misses the period subgroup. With \(w=qp-2N\), (2.5) gives
\[
 \delta_i\ge r_0s\max(1,w+2)\ge s(w+q)/2\ge q(x+y)/2-n.          \tag{2.8}
\]
The middle comparison follows on the two sides of \(w=-1\) and requires \(w=-1\) for equality. This gives the claimed sizes by division and (2.6). Also \(|FJ_0|-|J_0|\le s(N-1-r_0p)\) must bind, so \(FJ_0\) is the complement of the period subgroup. Left \(L\)-invariance gives containment of \(L\) in that subgroup. Now \(\ell+qa=(qj+1)s\) and \(\ell\mid a\) give the congruence. \(\square\)

For a mutual heavy orbit pair take \(X=S_{ij},Y=S_{ji}\) and use both orders. Thus \(D_i,D_j\ge(H_{ij}+H_{ji})/2\). This proves pair passage by (1.3) and arithmetic-geometric means.

## 3. Three colors over an arbitrary finite group

### 3.1. A sufficient test with no internal degrees in its last comparison

At each color take a lower bound \(c_i\) for \(D_i\) by maximizing zero, the half-sums in Lemma 2.2, and (2.3) divided by \(n\), with the chosen available lengths and gains. For a version using only cross masks, take any products along simple cycles through the root or unions of such products, take one-sided periodic subsets, and use (2.4) for their gains. Even singleton periods are allowed. A two-step product may use (2.6). For a triangle one may also apply (2.6) to its first two masks multiplied together as one set and its last mask, since the total product is proper. For a given length use the largest gain available, never add gains for the same budget twice.

**Theorem 3.1 (noncommutative certificates).** Form \(U\) with off-diagonal entries \(H_{ij}\) and diagonal \(-c_i\). If the heavy digraph is not strong then the graph passes. Otherwise the following tests suffice, using \(U\). They are exact, including the equality tests below, if \(D_i\) is used instead of \(c_i\).

* For two mutual pairs put the common vertex first and write
\[
 U=\begin{pmatrix}-d&a&b\\c&-e&z\\t&w&-f\end{pmatrix},\quad
 P=de-ac,\quad R=df-bt,\quad X=dz+bc,\quad Y=dw+at.              \tag{3.1}
\]
Here \(a,b,c,t>0\), \(d,e,f>0,\ P,R\ge0\). Passage holds unless \(X,Y>0,\ XY>PR\). A weak witness exists exactly when
\[
 (P=0,\ Y\ge0)\ \lor\ (R=0,\ X\ge0)\ \lor\
                    (X,Y>0,\ XY\ge PR).                         \tag{3.2}
\]
* Otherwise rotate and order a directed triangle so that
\[
 U=\begin{pmatrix}-D&a&z\\-u&-E&b\\c&-v&-F\end{pmatrix},\quad
 A'=ac-Dv,\ B'=bc-uF,\ C'=DF-zc,\ P'=uv+Ec.                    \tag{3.3}
\]
Here \(a,b,c>0,\ u,v,D,E,F,C'\ge0\). Passage holds unless \(A',B'>0,\ A'B'>C'P'\). A weak witness exists exactly when
\[
 (D=u=0)\ \lor\ (P'=0,\ A'\ge0)\ \lor\
 [B'\ge0,\ (C'=0\ \lor\ (A'>0,\ A'B'\ge C'P'))].                \tag{3.4}
\]
* A shorter sufficient test in either case is
\[
             2\sum_i c_i x_i^2\ \ge\
             2\sum_{i<j}(H_{ij}+H_{ji})x_ix_j\qquad (x\ge0).
 \tag{3.5}
\]
For example it suffices that \(c_i\ge\sum_{j\ne i}(H_{ij}+H_{ji})_+/2\) by \(2x_ix_j\le x_i^2+x_j^2\). The signed form can do better.

**Proof.** Each proper principal game of \(U\) passes by the pair bound. Extend a passing row law of a terminal heavy component by zero, since all entries going outside are nonpositive. A strong heavy digraph on three vertices either contains two mutual pairs or contains a directed triangle with at most one reverse arrow. Indeed in the absence of a triangle every arrow must have its reverse by a shortest return path.

In (3.1) take leaf masses \(x,y\). The largest allowable center mass is \((ax+by)/d\), which improves both leaves. Substitution gives \(-Px+Xy,\ Yx-Ry\) after multiplying by \(d\). The positive ratio interval and the two possible zero endpoints give exactly the stated tests. Strict leaf inequalities permit a slight decrease at the center. In (3.3) with last mass one and second mass \(x\), the smallest allowable first mass \((vx+F)/c\) helps both other rows. This gives \(A'x\ge C',\ P'x\le B'\). Strict inequalities permit a slight increase in first mass. Last mass zero excludes strictness by row two. With that mass zero, the first cell alone works just when \(D=u=0\), and a positive second mass normalized to one works just when \(P'=0,A'\ge0\), taking first mass \(v/c\). This proves (3.4). Finally \(x^\top Ux\le0\) proves (3.5) by pairing, and \(H\le U\). \(\square\)

### 3.2. Tight quotients and the cost of equality

Tightness means passage and weak feasibility together. In (3.1) with \(P,R>0\), both inequalities must bind at equality, so \(X,Y>0,\ XY=PR\) and the sole normalized law is proportional to \((aX+bP,dX,dP)\). In (3.3) with \(D,E,F,C'>0\) the analogous conditions are \(A',B'>0,\ A'B'=C'P'\), with law proportional to \((vC'+FA',cC',cA')\). The formulas follow by substitution above. For the actual \(H\), at tightness a positive optimal column law forces all optimal signed dual loads zero by pairing. Since \(I+qB\equiv I\bmod q\) is invertible over the rationals, \(Q^{-\top}\mathbf1\) is the unique dual in that case. If both optimal laws are positive at tightness then \(Hz=H^\top p=0\), and conversely normalized positive null laws give tightness. Such a quotient has rank two by invertibility of \(Q=H+J\). Equivalently \(\det H=0\) and all entries of its adjugate have one strict sign, since the nonzero rank-one adjugate spans both null lines. This also handles degeneracy of the minors used in elimination.

For any remaining cases, including reducible heavy support, the following finite equalities and inequalities complete the characterization. Choose \(j\) columns \(C\) and \(j\) rows \(R\), \(1\le j\le3\), and solve
\[
 H_{R,C}z_C=\lambda\mathbf1,\qquad \mathbf1^\top z_C=1 .         \tag{3.6}
\]
Keep nonsingular systems with \(z_C\ge0,\ H_{*,C}z_C\ge\lambda\mathbf1\). Tightness is exactly maximum retained \(\lambda=0\). Indeed the compact optimal face has a vertex. At a vertex with \(j\) positive coordinates one needs \(j\) independent tight row equations along with normalization after deleting zeros, or there would be a feasible segment through that vertex. This characterizes the value for supplied data, without claiming their realization.

If \(U\) passes and has positive left and right null laws and rank two, equality for \(H\) requires **all** \(D_i=c_i\). A weak witness for \(H\) would be weak for \(U\), hence in its positive right null line by pairing. Any diagonal loss then contradicts weak feasibility. Thus at each maximizing choice in (2.3) every multiplication inequality binds and the padded final product fills the group if that bound is active and exact. In (3.5), equality with positive play requires zero quadratic slack, no diagonal loss and \(Hx=0\) for that play. These conditions are sufficient too.

**Realized positive boundaries.** Put \(3M=qd_0+1\) with \(d_0=3j+1\) or \(3j+2\) whenever integral. Split the cyclic interval \(I(3M,d_0)\), steps \(1,\ldots,d_0\), by residue modulo three. No short sum wraps, and rotations by three give three orbits. For \(3j+1\) the forward and reverse cross counts are \(j+1,j\), giving a heavy triangle. For \(3j+2\) both are \(j+1\), giving full heavy support when \(q>1\). Internal counts are \(j\), and all row and column sums of \(Q\) are three. Replace each position of type \(i\) by \(I(c_i,k_i)\), \(c_i=1+qk_i\), with complete old joins. Projection proves freeness, rotations lift, and the quotient is unchanged by \(1+qk_i=c_i\). Non-Abelian acting groups occur too, for example independent inner rotations and an outer rotation permuting the nontrivial factors when \(M>1\). The common uniform law on colors proves tightness.

## 4. The Abelian case

### 4.1. Period arithmetic and connected sums

For the full period \(K=\{g:Z+g=Z\}\) of a nonempty sum \(Z=\sum_e X_e\), write \(s=|K|\). Kneser's inequality gives
\[
 |Z|/s\ge1+\sum_e(|X_e+K|/s-1).
 \tag{4.1}
\]
Indeed modulo \(K\) the sum and every partial sum are aperiodic, so iterate the two-set theorem. For a heavy cycle of length \(k\), put \(n/s=qm+t\). Every projected mask contains at least \(m+1\) points. Thus \(p=|Z|/s\ge km+1\), and each mask size is at most \(s(p-(k-1)m)\). These sharpen (2.4) without identifying any particular period in advance. For a mutual pair, in fact
\[
            \max(H_{ij},H_{ji})\le\min(D_i,D_j).                 \tag{4.2}
\]
For even \(q\) this follows from \(p=2m+1,\ t\ge q/2+1\) in Lemma 2.2. For odd \(q=2r_0+1\), put \(v=p-2m-1\ge0\). The required bound in units \(s/n\) is \(q(v+1)-t\). For \(v=0\) use (2.8) with the full period and the bound on either mask. For \(v\ge1\) the difference between \(r_0(q(v+1)-2t+2)\) and the required bound is minimized at \(v=1,t=q-1\), where it is \(q-3\). This proves (4.2).

One can use every connected multiset of the three loops, three mutual pairs and two triangle orientations, with total cost at most \(q\). The sum of all their edge masks misses zero, hence has size at most \(n-s\) for its own period. This gives (4.1) with a simultaneous upper bound. Conversely these avoidances are sufficient. Any closed color walk decomposes by cutting at repeated colors into a connected multiset of simple cycles. Conversely splice cycles at common colors along a spanning tree of their intersection graph. Addition makes the displacement independent of the splicing, and any hit on the root stabilizer can be made zero by mask invariance. In particular all nonloop cycles on three colors intersect each other. One may freely mix pair and triangle types within the budget, attaching internal factors only at visited colors.

### 4.2. A second period and the full residue bound

Write the finite Abelian group additively, with \(n=|\mathcal G|\), \(A_i=S_{ii}\) and \(\ell_i=|L_i|\), so \(nD_i=n-\ell_i-q|A_i|\). For a set \(Z\) let \(jZ\) be its \(j\)-fold sum, \(0Z=\{0\}\).

**Theorem 4.2 (residue bound).** For a mutual heavy pair let
\[
 P=S_{ij}+S_{ji},\qquad H_0=\operatorname{Stab}(P),\quad
 s=|H_0|,\quad n/s=qm+t,\quad 0\le t<q .
\]
Then
\[
                 n\min(D_i,D_j)\ \ge\ (t-1)s .                \tag{4.20}
\]
In particular when \(|P|=(2m+1)s\) and \(3t\ge2q+1\), **each** incident excess is at most half of **each** deficit. Indeed, in \(\mathcal G/H_0\) the two projected masks each meet at least \(m+1\) points and by Kneser's inequality for an aperiodic sum they meet exactly \(m+1\). Thus either excess times \(n\) is at most \((q-t)s\).

We prove the part of the [Pillar 39 inverse theorem](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) needed below.

**Small-defect lemma.** For \(q\ge5\) let a finite Abelian group have order \(qb+c\), \(1\le c\le(q-1)/2\), with a mask \(B\) of size \(b\) having no zero sum in one through \(q\) terms. It has a tower of the following form. At a tight outer layer, a cyclic quotient of order \(qu+1\) has all fibers over \(1,\ldots,u\) filled and no other nonzero fiber occupied, and one continues in the kernel. The bottom is either an empty mask on \(c\) points or all fibers over \(1,\ldots,u\) in a cyclic quotient of order \(qu+c_0\) with kernel of order \(z\), where \(c_0z=c\), with no other elements. The outer layers can be absent and every displayed \(u\) is positive.

*Proof.* Induct on order. Degree zero is immediate. Degree one gives a generator since its order exceeds \(q\) and the group order is less than \(2(q+1)\). Write \(F=\{0\}\cup B\) with \(b\ge2\). The unique representation inequality at zero applied to \(\lfloor q/2\rfloor\) copies of \(2F\) and a leftover \(F\) for odd \(q\) gives \(|2F|=2b+1\). Indeed the same inequality gives the lower bound, and one extra element would use at least \(\lfloor q/2\rfloor\) units of excess over \(qb+1\), whereas \(c-1<\lfloor q/2\rfloor\).

If some nonempty \(Z\) with \(Z+F\) proper has boundary \(|Z+F|-|Z|<b\), let \(W=\operatorname{Stab}(Z+F)\) have order \(h\). By Kneser this boundary is at least \(|W+F|-h=vh\). Put \(a=|B\cap W|\), \(e=vh-(b-a)\). Then \(0\le e<a\), \(qa+1\le h\) by internal growth, and \(h\ge q+1\). The \(v\) nonzero occupied quotient fibers are free through \(q\), since each misses fewer than \(h/2\) points and any two such fibers add onto the entire sum fiber. Thus the quotient order is \(qv+c'\), \(c'\ge1\). Now
\[
                   c'h=c+q(a-e)\le c+h-1<2h .
\]
So \(c'=1\) and \(qe\le c-1<q\), giving \(e=0\). The quotient has at least two points and \(v>0\) since \(c'=1\). Induct on the quotient and the kernel. In lifting a tight quotient tower, its final nonempty layer is also tight and has trivial bottom kernel, so the two towers concatenate.

Otherwise every nonempty set with nonempty exterior has boundary at least \(b\), where exterior is the complement of its sum with \(F\). Choose a smallest set \(U\) of boundary \(b\) with set and exterior of size at least two. Such a set exists by \(|2F|=2b+1\), taking \(F\) itself, so \(|U|\le b+1\). If \(|U|\ge3\), deleting one point cannot diminish the sumset by minimality. Hence every point of \(U\) has a predecessor in \(U\). Choose an arc \(x\to y\) there. Now \(U\cap(x+F)\) has at least two points. The union expands to at most \(|U|+|F|+b-2\le3b\) by the intersection bound, leaving at least two points outside. Submodularity of the boundary follows by taking unions and intersections of the two expanded sets. It forces both boundaries to equal \(b\), hence \(U\subseteq x+F\) by minimality, impossible for a predecessor of \(x\).

Thus take \(U=\{0,p\}\) after translation. If nonadjacent, \(B=p+B\) since the union of the two closed rows has size \(b+2\). Pass to the quotient by \(\langle p\rangle\). The occupied fibers are complete, the zero fiber is empty, and the new remainder is \(c/|\langle p\rangle|\). Apply induction and pull back, multiplying the final kernel order by \(|\langle p\rangle|\) (an empty bottom pulls back to an empty bottom). Otherwise swap the points to have \(p\in B\). Exactly one point of \(F\) is missing from \(p+F\), namely zero. Along each coset of \(\langle p\rangle\) membership is therefore constant except for one initial run from zero in the identity coset. If this subgroup were proper its boundary would be at most \(b-1\) with nonempty exterior, since its order is at most half the group order. Hence \(p\) generates and \(B\) is the prefix in this cyclic coordinate. \(\square\)

*Proof of Theorem 4.2.* Work at \(i\), with \(F=L_i\cup A_i\). Both stabilizers \(L_i,L_j\) lie in \(H_0\). The sum \(P+(q-2)F\) misses zero by freeness. Write
\[
 K=\operatorname{Stab}(P+(q-2)F),\qquad
 k=|K|/s,\qquad n/(ks)=qm'+t',\quad 0\le t'<q .               \tag{4.21}
\]
Here \(H_0\le K\). In the quotient by \(K\) put \(C=\bar P\), \(B=\bar F\setminus\{0\}\), \(b=|B|\). Neither \(C\) nor the whole displayed mixed sum has any nontrivial period there, since a period of the former fixes the latter. In particular \(0\notin C\) by freeness and periodicity of the whole sum. The projected cross masks have sizes at least \(m'+1\). Kneser twice gives
\[
 qm'+t'-1\ \ge\ |C|+(q-2)b,\qquad |C|\ge2m'+1.                \tag{4.22}
\]
Mutual heaviness and orientation give \(q>2\). Hence \(b\le m'\), strictly if \(t'\le1\). At most \((ks-\ell_i)/q\) internal labels lie in \(K\), by internal growth. Therefore
\[
 nD_i\ge [q(m'-b)+t'-1]ks .                                    \tag{4.23}
\]
Suppose (4.20) fails at this endpoint. Then \(b=m'\), \(t'\ge2\) and \((t'-1)k<t-1\). Write \(m=km'+u\), \(0\le u<k\), so \(kt'=qu+t\). Thus \(qu<k-1\), \(2k\le qu+t<k-1+q-1\), and consequently \(u=0\), \(k\ge2\), \(kt'=t\). In particular \(q\ge5\).

The total number \(e\) of holes in the \(b\) nonzero occupied internal fibers satisfies
\[
 e=ms-|A_i\setminus K|<(k-1)s/q<s .                            \tag{4.24}
\]
Indeed the assumed shortfall requires \(q|A_i|+\ell_i>qms+s\). Since \(|A_i\cap H_0|\le(s-\ell_i)/q\), some internal label lies in \(K\setminus H_0\). Two rules now apply.

* The projected \(B\) is free through \(q\), because each occupied fiber has more than half its points. Moreover a projected return using at least one \(C\) and one \(B\) at total cost at most \(q\) is impossible, counting \(C\) twice. Indeed every occupied \(C\)-fiber has at least \(s\) representatives from \(P\), so it and any occupied \(B\)-fiber add onto the whole sum fiber by (4.24).
* No element of \(C\) lies in any subgroup of \(\mathcal G/K\) of order \(z\) with \(kz\le t\). To see this, lift that subgroup to \(\mathcal G/H_0\), giving order \(h_0=kz\). The images of \(A_i\cap K\) generate a subgroup of order \(d\ge2\) there, every element reachable in at most \(d-1\) internal steps by a shortest path (the finite generated semigroup with zero is the whole subgroup). Any image \(p\) of a label in \(P\) in the lift has a multiple \(jp\) in this subgroup with \(1\le j\le h_0/d\). But
\[
        2j+d-1\le 2h_0/d+d-1\le h_0+1\le q ,
\]
where the middle difference is \((d-2)(h_0/d-1)\). Complete \(jp\) to zero by internal steps. This return modulo \(H_0\) lifts because \(P\) is \(H_0\)-periodic.

Apply the small-defect lemma to \(B\), with remainder \(t'\le(q-1)/2\). At a tight outer quotient of order \(qv+1\), a nonzero residue of \(C\) must lie in \(1,\ldots,2v\), since every larger residue can be completed by one through \(q-2\) prefix steps, with full fibers. If the kernel order is \(h_1\), this leaves at least \(2(b-vh_1)+1\) elements of \(C\) in the kernel. Repeat there, maintaining at least twice the current internal degree plus one. An empty bottom contradicts the second rule with \(z=t'\).

At a nonempty bottom write the cyclic order as \(qv+c_0\), the kernel order as \(z\), and \(c_0z=t'\). The same completion excludes all residues beyond \(2v+c_0-1\). For a residue \(2v+a\), \(1\le a<c_0\), put \(j=\lceil c_0/a\rceil\). Then
\[
           1\le qv+c_0-j(2v+a)\le(q-2j)v .                     \tag{4.25}
\]
For \(a=1\) use \(q-2c_0\ge1\). For \(a\ge2\) use \(2j\le c_0+1\) and \(ja-c_0\le a-1\le c_0-2\). Thus \(j\) copies can again be completed by positive prefix steps within budget, contradicting the first rule. The \(2vz+1\) required elements now force one in the bottom zero fiber, contradicting the second rule since \(kz\le kt'=t\). This proves (4.20) at \(i\), and exchanging endpoints gives the result. \(\square\)

### 4.3. An exact arithmetic obstruction for all finite Abelian actions

Here is a residual test with no unknown subgroups, masks or walks. It has one term per subset of the finite equation list. It applies even when all nine blocks are nonempty.

**Proposition (regular orbits suffice for strict failure).** At a fixed cutoff, a failure on three orbits of a finite Abelian group exists if and only if one exists on three copies of a single finite Abelian group acting by simultaneous translation.

**Proof.** In the original notation let \(n=|\mathcal G|\), \(\ell_i=|L_i|\). For \(c=1+qb\), \(b\ge1\), use the regular action on each copy of \(\mathcal G\times C_c\). Lift every mask to \(S_{ij}\times C_c\), and on the diagonal adjoin the disjoint set \(L_i\times\{1,\ldots,b\}\). Under \((g,t)\mapsto go_i\) the extra arcs are pauses. A short return using any old arc projects, after deleting pauses, to a forbidden positive return. A return made only of pauses is impossible since its second coordinate advances between 1 and \(qb<c\). The new quotient is
\[
 Q'_{ij}=Q_{ij}\ (i\ne j),\qquad
 Q'_{ii}=\frac{1+qc|S_{ii}|+q\ell_i b}{nc}
         =Q_{ii}-\frac{\ell_i-1}{nc}.                               \tag{4.30}
\]
Thus a fixed strict column witness remains strict for sufficiently large \(c\). The converse is immediate. This argument need not preserve equality, and the extra steps only use a cyclic factor, with no cyclicity required of \(L_i\). \(\square\)

**Theorem 4.3 (integer criterion).** Choose positive cyclic orders \(d_1,\ldots,d_s\) with product \(N\), and nine counts \(0\le a_{ij}\le N\). Write \(p=\sum a_{ij}\), and make \(a_{ij}\) distinguishable slots of type \(i\to j\). Form the following finite family \(\mathcal R\) of integer rows of length \(p\).

* Include \(e_x-e_y\) for each unordered pair of distinct slots of the same type, in either one fixed order.
* Include each nonnegative multiplicity vector \(h\) of sum between 1 and \(q\) whose directed multigraph on the three colors, using slot \(x\) exactly \(h_x\) times, is balanced at every color and connected after ignoring directions and discarding isolated colors.

For \(J\subseteq\mathcal R\) take the positive Smith factors \(b_1(J),\ldots,b_{r(J)}(J)\) of the integer matrix with rows \(J\), with the empty list allowed. Define
\[
 \mathcal N_q(d,a)=
 \frac{1}{\prod_{ij}a_{ij}!}
 \sum_{J\subseteq\mathcal R}(-1)^{|J|}
 \prod_{\nu=1}^s\left[
 d_\nu^{\,p-r(J)}
 \prod_{j=1}^{r(J)}\gcd(d_\nu,b_j(J))\right].                     \tag{4.31}
\]
This nonnegative integer counts **exactly** the free mask tuples of the specified sizes on \(\prod_\nu C_{d_\nu}\), with colors and group coordinates fixed.

Consequently the remaining Abelian obstruction is precisely the simultaneous occurrence of
\[
 \mathcal N_q(d,a)>0,\qquad
 H=\frac{I+q(a_{ij})}{N}-\mathbf1\mathbf1^\top
 \quad\text{in a strict triangle or star failure regime of §§2–3}.        \tag{4.32}
\]
One may restrict to \(N<q\min_i\max_{j\ne i}a_{ij}\le q\lfloor p/3\rfloor\), so at fixed \(p,q\) there are only finitely many arithmetic inputs after suppressing factors of order one and sorting the others.

**Proof.** Assign a group element to each slot. The first rows forbid equality within a mask. A closed walk gives a balanced connected multiplicity vector, and its displacement is the corresponding row applied to the assignment, since the group is Abelian. Conversely any vector in the second list admits a closed traversal. Follow unused edges until stuck, necessarily at the start by balance. If edges remain, connectedness gives a used vertex incident to an unused edge, and residual balance allows another closed tour from it. Splicing and iterating uses all edges. Zero displacement therefore produces an actual return, also for a single loop or repeated use of one slot. This proves that the assignments wanted are exactly those annihilated by none of the rows.

For clarity, integer diagonal reduction uses only row and column swaps, signs and additions of integral multiples. Move a nonzero pivot to the first position. Euclidean division in its column and row either clears them away from the pivot or produces a smaller positive pivot in absolute value. If the cleared pivot fails to divide a remaining entry, add that entry's row to the first and divide again, strictly decreasing the pivot. This terminates, and induction on the remaining submatrix yields positive diagonal entries successively dividing one another, followed by zeros. These operations are invertible on the equation list or on the variables over each cyclic group. A diagonal entry \(b\) has \(\gcd(b,d)\) solutions to \(bx=0\) modulo \(d\), by cancelling the gcd, and each free variable has \(d\) choices. This gives the product in (4.31). The same reduction supplies the required cyclic description of every finite Abelian group. Map a free integer lattice onto it by any finite generating list. The kernel contains the group order times that lattice, by partitioning the group into cosets of each cyclic subgroup. Hence it is generated by those multiples of basis vectors together with finitely many residue representatives. Diagonalizing this generator matrix presents the quotient as a product of cyclic groups.

Expanding the product of one minus each forbidden-event indicator gives (4.31) before division. Every valid tuple has exactly \(\prod a_{ij}!\) labelings. The preceding lift and the proper-game and heavy-support tests give (4.32) in both directions. Each row at strict failure has an entry above one in \(Q\), necessarily off the diagonal by single-orbit passage. The three row maxima sum to at most \(p\), proving the size bound. \(\square\)

There is also a reduction by two variables whenever the support is connected. Fix a spanning tree and one slot above each of its edges, choosing one available direction. Adding \(t_j-t_i\) to every slot of type \(i\to j\) leaves every row evaluation unchanged by balance or cancellation. With one root potential fixed to zero there is a unique choice of the other two that sets both tree slots to zero, by following the tree from the root. Thus the labeled sum can equally be evaluated by deleting the two columns, using \(p-2\) variables and multiplying by \(N^2\). No uniform sign of the resulting inclusion–exclusion sum on the failing arithmetic region is asserted.

### 4.4. A cyclic center closes the entire heavy star

**Theorem 4.4.** Suppose a cyclic group of order \(n=qm+t\), \(m\ge1\), \(0\le t<q\), acts with three orbits. Suppose both pairs incident to orbit 1 are mutual heavy and its internal mask, in some cyclic coordinate, is \(1,\ldots,m\). Then the graph passes, with arbitrary masks on and between the leaves. In particular the theorem covers full heavy support. All intervals here refer to integer representatives modulo \(n\).

*Proof.* The center has trivial stabilizer since its proper nonempty prefix has no period. Internal growth gives \(t\ge1\), and orientation gives \(q>2\). For the pair \(1,2\) write \(P=S_{12}+S_{21}\). A pair letter costs two steps and can be followed by any center steps, giving
\[
 P\subseteq [1,2m+t-1],\qquad
 \lfloor q/2\rfloor\bigl(|P\cup[1,2m]|-2m\bigr)\le t-1.        \tag{4.40}
\]
Indeed all higher labels can be completed to zero by at most \(q-2\) internal steps. For the second inequality apply unique representation at zero to \(\lfloor q/2\rfloor\) copies of \(\{0\}\cup P\cup[1,2m]\) and a leftover \([0,m]\) when needed. Both cross masks have at least \(m+1\) elements.

We use a line-interval observation. If a cyclic sumset of two sets of size at least \(m+1\) lies in \([1,L]\) with \(L\le2m+1\), \(n-L\ge m+1\), then \(L=2m+1\) and both summands are consecutive intervals of size \(m+1\) with sum \([1,2m+1]\). Translate the first by a fixed member of the second. This copy has at most \(m\) holes in the interval. Moving to any other allowed translate cannot split the copy across the excluded circular gap, since that would require at least \(n-L\) consecutive holes in its linear span. Thus its linear span \(d\) is preserved. At most \(L-d\) translates fit, while \(d\ge m\), so equality is necessary throughout. Hence both intervals are complete. In particular (4.40) rules out \(t-1<\lfloor q/2\rfloor\) by using \(L=2m\).

Put \(x=q-t,\ d=t-1\). First assume \(3t\le2q\). In fact \(P\subseteq[1,2m+1]\). If \(2m+a\in P\), \(2\le a\le t-1\), take \(j=\lceil t/a\rceil\). We have
\[
 2j+a-1\le a+1+2(t-1)/a\le t+2\le q ,
\]
using \((a-2)(a-t+1)\le0\) and \(t\ge3\). Hence \(0\le n-j(2m+a)\le(q-2j)m\), a forbidden completion. The line-interval observation applies since \(n\ge3m+2\). It also applies at the other spoke. There exist shifts \(A,B\) such that
\[
 S_{12}=A+[0,m],\quad S_{21}=1-A+[0,m],\qquad
 S_{13}=B+[0,m],\quad S_{31}=1-B+[0,m].                        \tag{4.41}
\]
For a label \(v\) of \(A-B+S_{23}\) we may therefore take every triangle sum in \(1+v+[0,2m]\). All these labels must lie in \([1,3m+t-1]\) by completing with center steps. Thus \(0\le v\le m+t-2\). If \(v>m\), put \(a=1+v-m\in[2,t-1]\) and write \(t=ja+e\), \(0\le e<a\). Then
\[
             3j+2e\le\lceil3t/2\rceil\le q .                   \tag{4.42}
\]
For \(a=2\) this is immediate. For \(a\ge3\) use \((6-3a)j+e\le6-3a+a-1\le0\). Taking \(j\) triangle labels \(3m+a\), \(e\) pair labels \(2m+1\) and all remaining steps equal to \(m\) sums exactly to \(n\). This contradiction gives \(v\le m\). The opposite shifted leaf mask \(B-A+S_{32}\) also lies in \([0,m]\). They cannot both contain zero by orientation.

In units of \(n\) the four spoke excesses are therefore \(x\) and one leaf excess is at most \(-t\). Since \(d\ge x\), elimination of the center gives a nonpositive cross coefficient \(x^2-dt<0\) in one leaf row. Its diagonal coefficient is nonpositive by the corresponding pair bound. Explicitly, with that leaf numbered 2 and \(H=Q-\mathbf1\mathbf1^\top\), the combination \(xH_1+dH_2\) is entrywise nonpositive. This proves passage.

Now suppose \(3t\ge2q+1\), whence \(q\ge4\). The interval in (4.40) has linear span \(L=2m+t-2<n/2\) since \((q-4)m\ge t-3\). Fixing a label of the second summand gives a translate of the first in that interval. In any other such translate each pairwise difference between the linear representatives must stay the same, since it is unchanged modulo \(n\) and lies in \([-L,L]\). Hence the entire sum is an ordinary integer sumset in these coordinates. Two integer sets of sizes \(u,v\) have sumset of size at least \(u+v-1\), by following any increasing lattice path in their sorted addition table. At equality all paths give the same sorted list, so exchanging adjacent horizontal and vertical steps shows that all consecutive differences of the two sets are identical if \(u,v\ge2\). By (4.40) we have equality, both sizes are \(m+1\), and \([1,2m]\subseteq P\) since \(t-1<2\lfloor q/2\rfloor\). This forces step one and \(P=[1,2m+1]\). The same argument on the other spoke proves (4.41) again.

The spoke intervals make all stabilizers trivial. Every spoke excess times \(n\) is \(x\), and the three deficits times \(n\) are at least \(d\ge2x\) by internal growth. If one leaf direction has at most \(m\) labels, the same center elimination proves passage. Otherwise write \(|S_{23}|+|S_{32}|=2m+2+k\), \(k\ge0\). The initial triangle completion above, which used only (4.41), gives both shifted leaf masks in \([0,m+t-2]\). Since \(2(m+t-2)<n\), integer addition gives
\[
                  |S_{23}+S_{32}|\ge 2m+1+k.                    \tag{4.43}
\]
If \(k=0\), each row of \(nH\) has nonpositive sum. If \(k\ge1\), let \(r=\lfloor q/2\rfloor,\ \epsilon=q-2r\). At either leaf \(i\) use \(r\) copies of the leaf pair sum with zero adjoined, followed by \(\epsilon\) copies of its closed internal mask. Uniqueness at zero gives
\[
              qm+t\ge1+r(2m+1+k)+\epsilon |A_i| .
\]
Even \(q\) is impossible, and for odd \(q\) we obtain \(m-|A_i|\ge r(1+k)+1-t\ge k\) using \(t\le2r\). Hence \(nD_i\ge d+qk\ge2x+qk\). This again dominates both off-diagonal terms combined in each leaf row. The center has the same row-sum bound. Uniform play on the three **colors** is therefore a passing dual, since the column sums satisfy the same estimates. \(\square\)


**Equality in Theorem 4.4.** With the above units, if the leaf direction \(3\to2\) has excess at most \(-t\), equality holds precisely when \(d=x=nD_3\) and the opposite leaf direction has excess \(x\). Indeed center elimination gives a strictly negative coefficient at column 2 in \(xH_1+dH_3\), so any weak witness uses only 1 and 3. The incident pair then forces \(d=nD_3=x\) and equal masses. Row 2 requires its leaf excess to be at least \(-x\), hence \(x\) by integrality and the low-range label bound, since \(d=x\) puts us in that range. This law is also a dual by direct substitution. Exchange leaves when necessary.

With all six heavy, equality requires and suffices that \(d=nD_2=nD_3=2x\) and all six excesses are \(x\). In fact every mutual pair is strictly passing. For the leaf pair, if \(k>0\), its larger excess is at most \(x+qk<d+qk\), and for \(k=0\) use \(x<d\). Hence every weak witness has full support. All column sums must be zero by pairing with the uniform dual. If \(k>0\), at least one of the two leaf columns receives strictly less than \(2x+qk\) in off-diagonal entries, impossible. The remaining assertion follows by the column sums, with equal masses witnessing equality. In particular equality with a positive optimal law on both sides is exactly the six-heavy case just described.


**Attainment.** For every \(d\ge x\) use the three regular copies of the cyclic group, all internal masks \([1,m]\) and (4.41) with \(A=B=0\). Take \(S_{23}=[0,m]\), \(S_{32}=[1,m+\eta]\) with \(\eta=0\), also allowing \(\eta=1\) if \(d\ge2x\). Any closed color word splits into simple cycles by cutting at repeated colors. Each simple cycle has strictly positive label sum in the standard representatives. Its excess over \(m\) times its length is at most zero for a loop, one for a pair, and \(1+\eta\) for a triangle. Hence a word through length \(q\) has total at most \(qm+\lfloor q/2\rfloor\) for \(\eta=0\), or \(qm+\lfloor2q/3\rfloor\) for \(\eta=1\). Both are less than \(n\) in the respective ranges. The graphs are strong by the unit steps and nonempty cross masks. The two equality cases above occur exactly at \(d=(1+\eta)x\) in these families.


### 4.5. Prime order, including arbitrary six-heavy masks

**Theorem 4.5.** If \(q\ge6\), every free graph with three orbits of a group of prime order passes. In fact the following applies to any finite group acting regularly on each of three orbits. Suppose each rooted simple heavy cycle of length \(k=2,3\) satisfies
\[
           |S_1\cdots S_k|\ \ge\ \sum_e |S_e|-k+1 .              \tag{4.50}
\]
Write \(n=qm+t,\ 0\le t<q\). The graph passes unless **all** six directions are heavy, \(h\le t,\ 3t<2q+1\), and at some color \(i\) one has
\[
 |A_i|=m,\quad |T_2|=2m+1,\quad |T_3|=3m+1,\quad
               |S_{ab}|=m+1\quad(a\ne b).                       \tag{4.51}
\]
These are necessary conditions on any failure. For prime order even this last case is impossible.

**Proof.** Assume strong heavy support by Theorem 3.1. A singleton orbit is impossible since a simple heavy cycle through it can be followed to an actual return in at most three steps. For prime order this makes the action regular on each orbit. A group of prime order is cyclic by the order of any nonidentity element. All the indicated sums are proper, so (4.50) follows from (4.1) with trivial period.

Work at one color \(i\), in units of \(nH\). Put \(\ell=m-|A_i|\ge0\) (a degree shortfall, distinct from \(\ell_i=1\)), \(d=t-1+q\ell\), and write the size of each heavy mask as \(m+1+e\) with \(e\ge0\). Its excess is \(q-t+qe\), and a nonheavy entry is at most \(-t\). Write \(r_k=\lfloor q/k\rfloor,\ \epsilon_k=q-kr_k\) and put
\[
 U=\left\lfloor\frac{t-1+\epsilon_2\ell}{r_2}\right\rfloor,
 \qquad V=\left\lfloor\frac{t-1+\epsilon_3\ell}{r_3}\right\rfloor.
 \tag{4.52}
\]
On a mutual heavy pair through \(i\), \(1+\sum e\le U\), and on a heavy triangle \(1+\sum e\le V\). Indeed (4.50) gives \(|T_k|\ge km+1+\sum e\). Now apply (2.3) to \(r_k\) copies. If \(\epsilon_3=2\) and a mutual pair is also present at \(i\), one may use a further two-step factor, gaining at least \(1+2\ell\) on the deficit side of this comparison.

Our target at this vertex is
\[
                 2d\ge \sum_{j\ne i} n(H_{ij}+H_{ji})_+.         \tag{4.53}
\]
A lone contributing mutual pair costs at most \(2d\) by Lemma 2.2. If both contributing pairs have just one heavy direction, the vertex lies on a heavy triangle by strong connectivity. Their total contribution is at most \(q(1+V)-4t\). With \(L=3t-1+q\ell\),
\[
 L\ge 3r_3 V+2+(q-3\epsilon_3)\ell\ge q(1+V)/2 .
\]
For the last inequality use \(V\ge1,\ 3r_3=q-\epsilon_3\ge q-2\), first at \(V=1\) and then by slope. If only one of these two contributes, its cost is at most \(qV-2t\), and \(4t-2+2q\ell\ge4r_3 V+2\ge qV\). If instead one pair has neither direction heavy, the other must be mutual. This proves the claim at vertices with two heavy incidences, including the case of a mutual leaf.

With three heavy incidences, one mutual pair and one single heavy direction, the single direction lies in a heavy triangle. If both pairs contribute, their total is at most \(q(1+U+V)-4t\), since pair and triangle together cover all three incidences. We need \(L\ge q(1+U+V)/2\). When \(\ell\ge1\), add the two inequalities in (4.52) with weights \(1,3/2\) to get
\[
 L\ge \tfrac q2(U+V)+\tfrac12(t-1-U-2V)+2+(q-\epsilon_2-3\epsilon_3/2)\ell .
\]
We check that the remainder is at least \(q/2\). If \(\epsilon_2+3\epsilon_3/2\le3\), use \(r_2\ge3,r_3\ge2\), so
\(U+2V\le(t-1+\ell)/3+(t-1+2\ell)\).
The remainder is at least \(2-(q-2)/6+(q-3-7/6)\ell\ge(5q-11)/6\ge q/2\).
Otherwise \(q\equiv5\bmod6\), hence \(q\ge11\), and
\(U+2V\le(t-1+\ell)/4+2(t-1+2\ell)/3\le t-1+2\ell\).
This gives at least \(2+(q-5)\ell\ge q/2\). All enlarged numerators are nonnegative because the indicated cycles exist.

For \(\ell=0\), \(U=1,t\ge h\). The actual triangle count \(1+\sum e\) is at most two since \(3r_3+[\epsilon_3=2]>q-2\). If one, \(3t-1\ge3q/2\) suffices. If two, \(t-1\ge2r_3+[\epsilon_3=2]\) by the further pair, so \(3t-1\ge2q\). In these comparisons replace \(V\) by the actual count.

With two mutual pairs we need \(L\ge q(1+U)\). If \(\ell\ge1\), then
\[
 L\ge 3(q-1)U/2+2+(q-3)\ell\ge q(1+U)
\]
by \(U\ge1\). Otherwise \(U=1,\ t\ge h\) and all spokes have excess \(x=q-t\le d\). The target holds if \(3t\ge2q+1\). In the remaining range, if even one leaf direction is nonheavy, a coefficient in (3.1) is at most \(x^2-dt<0\) in scaled units, proving passage of the entire game. Otherwise (2.3) gives \(|T_2|=2m+1\) and \(|T_3|=3m+1\). Indeed a gain of two at length three requires \(t-1\ge2r_3+[\epsilon_3=2]\), already excluded. Both triangles now force every heavy mask to have size \(m+1\). This proves the general assertion since (4.53) at all vertices implies (3.5).

To finish in prime order write \(F=\{0\}\cup A_i\). Both incident pair sums equal \(P=T_2\) and both triangle sums equal \(T=T_3\) by (4.50). Let \(P'\) be the remaining pair sum. Then
\[
 P+F=T,\qquad P+P+P'=T+T,\qquad 0\notin P'.                    \tag{4.54}
\]
The first follows from inclusion and (4.1), the second by listing all six masks. If \(m=0\) these are singleton sums, an immediate contradiction.

For \(m>0\) we give the interval argument. The sets \(2F,3F\) have sizes at most \(2m+2,3m+2\) by (4.51), and adding \(F\) to a nonempty set with proper sum gains at least \(m\) by (4.1). Thus for \(W=F\) or \(2F\) we have \(|W+F|=|W|+m\). Choose \(K\) of smallest size at least two with this boundary \(m\) and at least two points exterior to \(K+F\). Then \(|K|\le |W|\le2m+2\). If \(|K|\ge3\), deleting any point must preserve \(K+F\), or minimality and the lower bound conflict. Hence every member has a predecessor in \(K\) by a nonzero \(F\)-step. Choose an arc \(x\to y\) in \(K\). The intersection of \(K,x+W\) contains both endpoints. The expanded intersection has at least \(m+2\) points by (4.1). Thus the expanded union has size at most \(2(2m+2)+2m-(m+2)=5m+2\le n-2\) since \(n=qm+t,\ q\ge6,\ t\ge h\). Submodularity of expansion minus size forces both union and intersection to have boundary \(m\), so \(K\subseteq x+W\). This contradicts the predecessor of \(x\), by freeness through three steps.

Thus \(K\) is a pair, and \(F\) gains just one point on union with its translate by the difference of that pair. This difference generates the prime group, so there is a single run of \(F\) in that coordinate. The run starts at zero, since otherwise it contains both \(1,-1\) if zero is interior, and one can reverse the coordinate if zero is last. Hence \(F=[0,m]\). Since \(|P+F|=|P|+m<n\), each of the \(m\) successive unit expansions gains just one point. Thus \(P\) too is an interval. By (4.54), \(2P+P'=2P+[0,2m]\), an interval of size \(6m+1<n\). The translates of the interval \(2P\) fitting inside it have shifts exactly \(0,\ldots,2m\) by cutting at the first point of the larger interval. But \(|P'|\ge2m+1\), forcing zero in \(P'\). This contradiction proves the theorem. \(\square\)

This argument uses the cutoff bound \(q\ge6\) only for its uniform estimates. Theorems 2.1, 3.1, 4.2 and 4.4 and the arithmetic equivalence have no such restriction. In particular a failure for an Abelian group at any cutoff must survive (4.32), and for \(q\ge6\) any failing action must have composite group order. No universal assertion for all composite orders is inferred.



### 4.6. What failure would require of the periods

**Corollary 4.6.** In an Abelian action at \(q\ge5\), assume every incident unordered pair is either mutual heavy or has \(H_{ij}+H_{ji}\le0\). This includes full heavy support and the star with two nonheavy leaf directions. Failure requires at least one mutual pair with
\[
 |S_{ij}+S_{ji}|/s=2m+1,\qquad
 h\le t,\qquad 3t<2q+1,\qquad n/s=qm+t,                         \tag{4.60}
\]
where \(s\) is the order of the full period of that sum. Both projected masks of this pair have exactly \(m+1\) points. In particular all such games pass when no divisor \(N\) of \(n\) has \(h\le N\bmod q<(2q+1)/3\).

**Proof.** Write \(p=2m+1+v\). The pair's total excess in units \(s/n\) is at most \(q(2+v)-2t\). For even \(q\), (2.7)'s proof forces \(v=0,t\ge h\). For odd \(q=2r_0+1\) and \(v\ge1\), (2.8) supplies at either endpoint at least \(r_0(q(1+v)-2t+2)\). Subtracting the total upper bound gives minimum at \(v=1,t=q-1\), equal to \(q-4\). For \(v=0,t<h\) the difference is smallest at \(t=r_0\), equal to \(r_0-2\). These comparisons also hold for either rooted extraction (2.6) in a non-Abelian action with its own \(s,p\). For \(v=0,3t\ge2q+1\), use the Abelian (4.20) to dominate the total by either deficit. Unless (4.60) intervenes, each vertex has at most two positive pair totals and each is at most its own deficit. Apply (3.5). The final size statement follows from (4.1). \(\square\)

For arbitrary finite groups the same proof, omitting the use of (4.20), gives passage under the same sign hypothesis if at **each endpoint** of each mutual pair the extraction has \(v\ge1\) or \(t<h\), or more generally the total is covered by that endpoint's bound (2.3). One can check this using only the cross masks by (2.4) and (2.8). Different endpoints may use different periods.

Here is a corresponding convenient triangle rule with no heavy reverse. For each of its three roots take a periodic subset of the rooted triangle product, with notation as in (2.4), allowing independent choices. For \(q>3\) it suffices that at each root
\[
 3\lfloor q/3\rfloor s\left(p-3\left\lfloor\frac{N-1-p}{q-3}\right\rfloor\right)
       \ \ge\ q\sum_{\rm triangle}|S_e|-3n .                     \tag{4.61}
\]
Indeed the three deficits then each dominate the mean forward excess. A strict witness would have positive masses and, discarding nonpositive reverse terms and multiplying its three inequalities, would give the product of forward excesses greater than the product of deficits. This contradicts arithmetic-geometric means. At equality with positive play, all three excesses and all three deficits must be equal, all reverse entries zero, and all cell masses equal. Conversely these data are tight by uniform cell laws. In the Abelian case, taking the whole triangle sum and its full period, (4.1) bounds the right side by \(s(q(p+2)-3N)\). When the floor is at most \(m\) it therefore suffices that \(3t\ge 2q+(q\bmod3)(p-3m)\). These are cross-mask tests even with arbitrary internal masks. The exact test (3.3) also retains the negative terms and allows one heavy reverse.


## 5. Two certificates for mixed returns on two cells

Write the adjacency in blocks \(F,P,T,G\), with \(P:U\to V,T:V\to U\) and \(F,G\) internal. Products of relations below mean supports of ordinary nonnegative products. In particular \(\operatorname{tr}(F^iPG^jT)=0\) whenever \(i+j+2\le q\). Multiple excursions have the same rule with their total length. Zero trace is equivalent to absence of the indicated return since the summands count walks.

### 5.1. Independent actions on the two return relations

**Theorem 5.1.** On each shore assume a transitive group of permutations preserves the internal graph and a relation \(C\) contained in the two-cross-step relation on that shore. Require \(C\) to contain one rectangle \(E\times Z\) of relative side sizes at least \(\alpha,\beta\) in either order. For positive cross degrees this rectangle is automatic if \(C\) is the whole relation. The two actions may be unrelated. Then the graph passes. In the doubly heavy regime
\[
     \frac d m,\ \frac f l\ \ge\ \frac{q(\alpha+\beta)}2-1.
 \tag{5.1}
\]
There is equality of the game in this regime precisely for the following quotient data, all realized:
\[
 \begin{gathered}
 q=2r_0+1,\quad j,k_1,k_2\ge0,\quad c_i=1+qk_i,\quad
 m_i=(qj+r_0+1)c_i,\\
 B_{ii}=jc_i+k_i,\qquad B_{ij'}=(j+1)c_{j'}\quad (i\ne j').
 \end{gathered}                                                   \tag{5.2}
\]
The unique optimal cell laws on both sides are uniform. If either cross degree vanishes it suffices to have the two internal actions.

**Proof.** At a fixed intermediate vertex in \(V\), its \(P\)-predecessors and \(T\)-successors in \(U\) give the required rectangle by equitability. Interchange shores for the other. At a root \(o\) in a transitive shore of group order \(n\), let \(E',Z'\) be the sets of group elements taking \(o\) into \(E,Z\). The mask of \(C\) contains \((E')^{-1}Z'\) by invariance. Its factors have the required densities. Every word in that mask at cost two and the internal mask at cost one lifts, by choosing the intermediate vertex afresh on each occurrence. The permutations on this shore never need to act on the other. Thus Lemma 2.2 gives (5.1), and internal transitivity gives nonnegative deficits by (2.2). Use (1.3).

At equality \(D_1=D_2=u=v>0\) by arithmetic-geometric means. Both rectangle bounds must bind with the specified side sizes, so Lemma 2.2 gives \(N=qj+r_0+1,\ s/\ell=1+qk_i\) on each shore. The relative excess \(r_0/N\) determines a common \(j\). Substitution gives (5.2), and the resulting signed matrix is a positive multiple of the matrix with diagonal \(-1\) and off-diagonal 1. Conversely split \(I(q(2j+1)+1,2j+1)\) by parity, replacing each position of type \(i\) by \(I(c_i,k_i)\) with complete old joins. Step sums and projection prove freeness, rotations by two and inner rotations give the actions, and counting gives (5.2). \(\square\)

One may check the stronger sufficient hypothesis that the internal matrix and the **ordinary** product \(PT\), respectively \(G,TP\), have a common transitive permutation group on the relevant shore. Commutation of two matrices alone is not used as evidence for such an action.

### 5.2. Forced internal displacements from cross walks

**Theorem 5.2.** Take \(j\ge1,\ b=2j+1,\ M=qj+h\). Partition each shore \(i\) into positions indexed by \(\mathbb Z/M\), each of size \(c_i\). Suppose on **each** shore every ordered pair of vertices at forward position difference \(1,\ldots,b\) is joined by a two-cross-step walk. Let \(\lambda_i\) be the largest, over its positions, of the minimum outdegree inside that position. For odd \(q\), or even \(q\) with \(\lfloor q/2\rfloor\ge3\), one has
\[
 B_{ii}\le jc_i+\lambda_i,\qquad
 D_i\ge\frac{h-(1+q\lambda_i)/c_i}{M}.                            \tag{5.3}
\]
For odd \(q\) every internal arc advances at most \(j\) positions. For even \(q\) in the stated range there is a position with that property for all its outgoing internal arcs, on each shore separately.

Consequently if \(1+q\lambda_i\le c_i\) and
\[
                 \alpha,\beta\le(j+1)/M,                         \tag{5.4}
\]
the game passes. No action on a shore is required. In particular the phase condition on \(\lambda_i\) holds for acyclic positions, positions of order at most \(q\), or transitive induced positions by (2.2). Acyclicity supplies a sink, and a cycle in a position of size at most \(q\) would be forbidden. More generally the two explicit lower bounds in (5.3) can be used with (1.3) without (5.4).

**Proof.** Put \(k=\lfloor q/2\rfloor\). At cost \(2a_0\) one has complete reach for every difference in \([a_0,a_0 b]\), by adding increments with arbitrary intermediate vertices. The union of these intervals for \(1\le a_0\le z\) is \([1,zb]\). For odd \(q\), \(M=kb+j+1\). Any internal step advancing at least \(j+1\) could be completed by at most \(k\) pairs, a mixed return. For even \(q\), \(M=kb+1\), so \(k-1\) pairs exclude all advances greater than \(b\). Suppose every position starts an internal step advancing at least \(j+1\). Take one of advance \(a_1\), follow by a pair advancing \(b\) to a tail of another such step, and take it with advance \(a_2\). Then
\[
            1\le M-a_1-b-a_2\le(k-2)b,                          \tag{5.5}
\]
using \(k\ge3,\ a_1+a_2\ge b+1\). Complete by at most \(k-2\) pairs to get a return within \(q\). This proves the position claim. In a position with the stated restriction a vertex of least within-position degree has at most \(jc_i\) other internal exits. Equitability gives (5.3).

Now \(D_i\ge(h-1)/M,\ H_{ij}\le(q-h)/M\le(h-1)/M\). Use (1.3). Equality requires odd \(q\), both upper densities and both lower deficits attained. Equivalently the quotient then has (5.2) with this \(j\). More precisely, each position has minimum exactly \((c_i-1)/q\), since every vertex needs at least \(B_{ii}-jc_i\) exits there. Each vertex misses exactly as many of the \(jc_i\) available forward targets as its within-position degree exceeds that minimum. For regular induced positions all those joins are complete. The converse follows from the quotient, and the examples for (5.2) with \(j\ge1\) attain the bounds. \(\square\)

The gain from two internal moves in (5.5) is essential to this proof. Testing only one move would permit advances up to \(2j+1\). When each permitted successive cross block deletes less than half of every row and column from a complete join, any two such blocks compose to a complete relation by intersection in the middle position.

## 6. Expansion, traces and symmetric games

### 6.1. Mixed Ning inequalities

For cells \(i,j\) let \(R_{ij}(t)\) be the union of endpoints of all **positive** walks of length at most \(t\), as a relation. Write \(\rho(R)=|R|/(m_i m_j)\) for its density, and \(\rho_{ij}(t)\) for the corresponding number. For nonempty blocks put \(\gamma_{ij}=B_{ij}/m_j\). The following works with any number of cells.

**Theorem 6.1.** If \(A:i\to j,\ C:k\to j\) are nonempty biregular relations of densities \(a,c\), and \(B:j\to k\) is any relation disjoint from \(C^\top\), then
\[
             \rho(A\cup ABC)\ge\rho(B)+\min(a,c).               \tag{6.1}
\]
Here the two sides use their own rectangles. In particular for adjacency blocks in these roles
\[
 \rho_{ij}(t+2)\ge\rho_{jk}(t)+\min(\gamma_{ij},\gamma_{kj})
 \quad(t+1\le q),\qquad
 \rho_{ij}(t)+\rho_{ji}(q-t)\le1\quad(1\le t<q).                 \tag{6.2}
\]
The last estimate holds also for \(i=j\), with upper bound \(1-1/m_i\) there.

**Proof.** Normalize the two rows at \(x,z\) to probability laws \(p_x,r_z\). The \(r_z\)-mass of the row of \(A\cup ABC\) at \(x\) is at least
\[
 \sum_{y:yBz}p_x(y)+m_j\min(a,c)\sum_y p_x(y)r_z(y).
\]
If the first sum is positive the left mass is one and disjointness bounds the displayed expression by one. Otherwise use \(m_j\min(a,c)p_x(y)\le1\) on the intersection. Averaging independently over \(x,z\), the average laws are uniform by biregularity. This gives (6.1). For (6.2) concatenate paths and exclude returns, counting no diagonal pair in a same-cell rectangle. \(\square\)

Here is a numerical version retaining internal moves. In (1.3) assume positive cross degrees. Put \(S_t=\rho_{12}(t)+\rho_{21}(t)\) and \(g_t=S_t-\alpha-\beta\). With \(b_t=\lfloor(q-1-t)/2\rfloor\), for \(1\le t<q\),
\[
        (b_t+2)(\alpha+\beta)+g_t\le2 .                           \tag{6.3}
\]
Indeed \(S_{t+2}\ge S_t+\alpha+\beta\) by (6.2) with equal first and last block, and \(S_{q-1}+\alpha+\beta\le2\). At \(t=1\) this proves \(h(\alpha+\beta)\le2\). Taking the intermediate block internal instead also gives, for example,
\[
 \rho_{12}(t+2)\ge \rho_{22}(t)+\min(\alpha,s/l)
\]
when \(s>0\). For \(t=2\), \(g_2\) counts exactly the new pairs from \(FP,PG,GT,TF\) outside the two cross blocks in their respective rectangles. When \(q\) is odd there is no loss of a round relative to \(t=1\). The coefficient and the bound at \(t=1\) are attained by a cycle of \(2h\) complete successive joins. At odd cutoffs take equal positions within each shore with positive free regular internal graphs inside the positions. Then \(g_2=0\), still with equality. More generally equality in (6.3) is equivalent to equality in all the averaged steps used, no growth in the last unused step if present, and the two final opposite relations partitioning the rectangles. This follows by summing nonnegative slacks, including the pointwise slacks in (6.1).

For any verified lower bound \(g_t\ge G\ge0\), put \(c=(2-G)/(2(b_t+2))\). For passing single cells in the heavy regime,
\[
               D_1D_2\ge(qc-1)^2                                \tag{6.4}
\]
suffices. Under this condition the game is tight exactly when \(\alpha=\beta=c\) and equality in (6.4). Indeed \(c\) bounds the mean cross density, and the product of the positive excesses is bounded by the square of their mean. Taking the best bound including \(t=1\) always subsumes P71 (47).

### 6.2. A projection test on short words

For distinct \(i,j\) choose a real matrix space \(\mathcal W_{ij}\) supported on \(R_{ij}(q-1)\), for example the span of selected word products including internal and multi-excursion factors. One may also restrict products to selected rows, columns or intermediate vertices. Let
\[
 \theta_{ij}=\frac{\|\operatorname{proj}_{\mathcal W_{ij}}J\|_F^2}{m_i m_j},
 \qquad
 \widehat H_{ji}=q(1-\theta_{ij})-1,\qquad \widehat H_{ii}=-D_i . \tag{6.5}
\]
The inner product is \(\operatorname{tr}(X^\top Y)\). A basis with Gram matrix \(K\) and total-entry vector \(b\) gives numerator \(b^\top K^{-1}b\) by the normal equations. The empty space gives zero.

**Theorem 6.2.** One has \(H\le\widehat H\) entrywise. Each of the following is a certificate of passage.

1. A passing upper game, for instance (3.1)–(3.4) after checking its proper games, or the signed quadratic test (3.5) applied to the upper matrix.
2. When \(D_i>0\), form \(C_{ii}=0,\ C_{ij}=(\widehat H_{ij}+\widehat H_{ji})_+/(2\sqrt{D_iD_j})\). Use the condition \(\lambda_{\max}(C)\le1\). In dimension three with entries \(a,b,c\) above the diagonal the condition is exactly
\[
                 a^2+b^2+c^2+2abc\le1.                          \tag{6.6}
\]
For symmetric \(Q\) either upper bound on a pair may be used in both directions, in particular the smaller one. If all off-diagonal entries are heavy and actual entries are used, the symmetric spectral test is necessary and sufficient. The same holds on each connected component of a symmetric matrix with nonnegative off-diagonal entries, taking the whole game to pass if **at least one** component passes when intercomponent entries are zero.

**Proof.** Every element of the space is orthogonal to \(A_{ji}^\top\) by return exclusion. Thus the projected vector is also the projection of \(J-A_{ji}^\top\), of squared norm \(m_im_j(1-\gamma_{ji})\) before projection. This proves (6.5), including the exact equality criterion \(J-A_{ji}^\top\in\mathcal W_{ij}\). It is sharp even allowing the full coordinate space on the reachable pairs. In that case equality says every missing reverse arc is covered by a forward walk within the budget.

For the second assertion, put \(y_i=\sqrt{D_i}z_i\). Then \(z^\top Hz\le y^\top(C-I)y\), which is nonpositive under the stated hypothesis by orthogonal diagonalization. For three colors the determinant of \(I-C\) gives (6.6), which also implies all its smaller principal minors are nonnegative. Sufficiency follows, for example, by adding \(\epsilon I\) and using successive positive pivots, then taking the limit. In the symmetric actual case on a connected nonnegative off-diagonal support the top eigenvector can be taken nonnegative by replacing a Rayleigh maximizer by its absolute values. It is positive by the eigen-equations and connectivity, and simple since two independent top vectors would yield a nonzero nonnegative top vector with a zero entry by moving to first contact. Thus if the eigenvalue exceeds one the vector divided coordinatewise by \(\sqrt{D_i}\) gives a strict witness. For disjoint components a strict witness requires and suffices that each has one, by restriction and rescaling. \(\square\)

**Positive equality.** For connected \(C\) in the sufficient test, a tight game forces eigenvalue one and a unique column law proportional to \(D^{-1/2}y\) for the positive top eigenvector \(y\), with \(D=\operatorname{diag}(D_i)\). Indeed every step in the quadratic comparison must bind. Every entry bound actually used must be exact, no pair sum can be negative, and \(Hz=0\) by positivity. Conversely these conditions imply tightness. Also \(H^\top z=0\), because the symmetric part annihilates \(z\). Thus the dual is the same law and is unique by invertibility of \(Q\). For an unmodified bound (6.5) on each pair the entry equalities are precisely the projection identities above. For symmetrized minima only the active bound need be exact. The two-cell specialization gives the exact product test after pairing equal symmetric entries. For signed symmetric three-color data with two heavy pairs, use (3.1) with \(c=a,t=b,w=z\). Failure is exactly \(dz+ab>\sqrt{(de-a^2)(df-b^2)}\) when the spoke games pass and deficits are positive. This retains a negative leaf interaction that (6.6) drops.

A single nonnegative word sum already gives a useful degree inequality. For \(q>2\) take \(W=P+FP+PG\), whose row sum is \(a(1+r+s)\). Then
\[
 \frac{m\,a^2(1+r+s)^2}{l\|W\|_F^2}\le\rho_{12}(2)\le 1-\beta.
 \tag{6.7}
\]
The lower bound is Cauchy–Schwarz on the support and equals the one-dimensional projection fraction. It binds precisely for constant positive multiplicity there. Use the exchanged-shore formula too in (6.3). This couples both internal degrees to the mixed second moment without any normality assumption.

### 6.3. The arithmetic example in P71 (44)

Set \(A_0=2q^2+q-2,\ m=l=(q-1)(A_0+1),\ a=b=A_0,\ r=2q^2-3q,\ s=r-4\) for \(q>2\). Direct substitution gives \(d=2q^2-2q,\ f=2q^2+2q,\ qa-l=qb-m=2q^2-1\), so the product excess in integer units is one. In the displayed wiring of P71, \(F\) has steps \(1,\ldots,r\), and \(P\) joins distinct equal residues modulo \(q-1\). **The entire support of \(FP\) is full.** For any target residue there are at least two choices of first increment since \(r\ge2(q-1)\). At most one intermediate point is lost. Hence \(\rho_{12}(2)=1\), contradicting (6.2) against the nonempty reverse block. In fact
\[
             \operatorname{tr}(FPT)\ge
     m\left\lfloor\frac{r+1}{q-1}\right\rfloor(A_0-1)>0,          \tag{6.8}
\]
because each increment congruent to \(-1\) permits the required middle residue, with at most two labels deleted. The internal intervals separately pass the freeness test by \(qr,qs<m\), and a cross return requires at least \(2(q-1)\) steps.

Neither this support estimate nor (6.7) excludes the counts independently of the wiring. Theorem 5.1 excludes **every** wiring satisfying its two action hypotheses, even if the actions are unrelated. A free realization with wholly different blocks is unresolved here.


## 7. Strong prime separations and the symmetric boundary

### 7.1. Explicit heavy examples

**Theorem 7.1.** For every \(q\ge7\) there are arbitrarily large strong prime nonnormal graphs with exactly two stable colors, irregular degrees in both directions, \(r,s>0\), symmetric \(Q\), both directions heavy, and strict passage, for which
\[
 \frac{df}{ml}<(q/h-1)^2,\qquad
 \max_y(1+q d^-(y))>m+l .                                       \tag{7.1}
\]
There is no two-orbit automorphism action. Theorems 5.2 and 6.2 certify both families below. Theorem 5.1 certifies the first. The second has no transitive internal action on its first shore.

**Proof.** Take \(M=q+h,\ C=4qL+1,\ L\ge1\). Use \(2M\) positions numbered cyclically, alternately of types \(U,V\), of sizes \(C,4C\) respectively. Make all joins at distance two complete. Each \(V\)-position carries \(I(4C,16L)\). Each \(U\)-position carries \(I(C,4L)\) in family I. In family II each carries two disjoint unit cycles of lengths \(q+1,C-q-1\).

In a \(U\)-position the outgoing and incoming labels are both its index in \(\mathbb Z/C\). In a \(V\)-position assign the coordinates \((x,t)\) initially to index \(4x+t\), \(0\le x<C,\ 0\le t<4\), then exchange the assignments at indices 0 and \(8qL\). The labels are \(x,x+t\bmod C\), respectively. At forward distances one and three join all pairs **except** equal outgoing and incoming labels. These are all arcs.

Internal returns within a position need more than \(q\) steps by construction. A walk changing position advances positively by at most \(3q<2M\) through the cutoff. Every two consecutive joins connect arbitrary endpoints since each loses at most a fraction \(1/C\) in the intermediate position. This proves strength along unit joins and gives exactly the complete two-step cross differences \(1,2,3\) on each shore. Both graphs contain odd cycles, for example within family I the unit cycle in \(U\), and in either family the consecutive steps \(1,1,\ldots,1,2\) around the positions (choose arbitrary endpoints on the last complete join).

The partition is equitable. The two cross densities are \(2(1-1/C)/M\), while
\[
       r=C+k,\quad k=4L\text{ or }1,\qquad s=4C+16L .
\]
Both counts hold in reverse too. Put \(e=q-h-2q/C\). Then
\[
 H_{12}=H_{21}=e/M,\quad
 (h-1)/M\le D_i<h/M,\qquad 4e>h .
 \tag{7.2}
\]
Indeed \(2q/C<1/2,\ h\le(q+2)/2,\ q\ge7\). Both directions are heavy, and \(e<h-1\). The maximum-density test fails since \(h/M<1/2<(q-h)/h\). Uniform vertex row play overloads column \(U\) by \((4e/M-D_1)/5>0\), whereas column \(V\) is strictly below one by (7.2). These distinct in- and outdegrees prove that the stable classes are exactly the two types. Here and in (7.1) “uniform” refers to vertices as in P71. Equal **color** masses do certify these examples.

The positions satisfy Theorem 5.2 at \(j=1\). In family I, rotations of the positions by two and independent rotations within a position preserve each internal graph and its full two-cross-step relation. In family II the strong components of an induced position in \(U\) have different sizes. Those positions are intrinsic in the first-shore digraph. Indeed two vertices in the same position have at least \(C\) common internal successors, while two in different positions have at most two. Thus no transitive internal action exists there. For Theorem 6.2 use the coordinate space of all reachable opposite pairs through \(q-1\). From any position the attainable opposite differences are exactly the odd integers up to \(3(q-1)\), with all endpoints. For differences at least three, write the difference as a sum of at least two increments between one and three with at most \(q-1\) terms, and compose the dense joins. At difference one a preceding within-position step gives additional choices. In family II a sole such step could have the same deleted target as the direct join only if the two outgoing labels agreed, impossible in \(U\). From \(V\) the \(16L\) choices cannot have a common label of multiplicity four. Hence \(\theta_{12}=\theta_{21}=(M-2)/M\), giving upper excess \((q-h)/M\le D_i\).

For primality, a module meeting distinct positions projects to a module of \(I(2M,3)\). Indeed an exterior position distinguishing two occupied positions supplies a vertex incident to a chosen member in the distinguishing direction, whereas the other incidence is impossible. This outer interval is prime. For two points at smaller circular distance at least two, the successor by one of the first receives only from that point of the pair, forcing a consecutive pair into any nonsingleton module. A pair \(x,x+1\) forces \(x-3\) and then the intermediate points, by opposite directions to the endpoints. Repetition fills the circle. A full projection forces the whole module since every exterior vertex would have to miss every member by comparison with distant positions, but sends to the whole position two ahead. Within one position, the two labels together distinguish any two vertices by a neighboring position. This proves primality.

To exclude any two-orbit action consider a \(U\)-vertex of label \(x\). Its predecessors in \(V\) occupy two consecutive positions of that shore, omitting in each the four indices of outgoing label \(x\). Count the arcs induced by these predecessors. The join between them always contributes \((4C-4)^2\). Within each position the contribution is \(4C\cdot16L-8\cdot16L\) plus the number of arcs inside the omitted set, by regularity. For \(x=1\) the latter is six, and for \(x=0\) it is three because the exchanged index is farther than \(16L\) in both directions from the three others. This invariant splits \(U\), and automorphisms preserve the types by degree. Finally two vertices in one \(V\)-position with the same outgoing and different incoming labels have two more common cross successors than common cross predecessors. The internal contributions agree since the internal matrix is normal. In detail, within each position the circulant is normal, the complete forward blocks are a cyclic shift times an all-ones block, and all these operators commute with one another and their transposes by regularity. Thus the full matrix is nonnormal. \(\square\)

The strict examples separate applicability from (5.2). For the sharp positive boundary the complete joins of (5.2) give equality, and when \(j\ge1\) their opposite reaches through \(q-1\) cover every missing reverse arc. Indeed writing \(q=2r_0+1\), odd position advances through \((q-1)(2j+1)\) cover \(r_0(2j+1)=M-j-1\) opposite positions with \(M=qj+r_0+1\). Each advance is a sum of at most \(q-1\) positive steps at most \(2j+1\). Thus (6.5) with full reachable coordinates is exact there as well.


### 7.2. Failure of both uniform laws, with two or three colors

**Theorem 7.2.** For each \(q\ge7\) and \(k=2,3\), the projection certificate gives strictly passing symmetric examples where **both** uniform vertex and uniform color duals overload a column. They are strong, prime, nonnormal, irregular in both directions and have exactly \(k\) stable classes. All off-diagonal entries are heavy. No automorphism subgroup is transitive on each stable class. At two colors (7.1) holds and the bound (5.1) itself fails.

**Proof.** Use the outer interval \(I(p^2,p-1)\), \(p=q-1\), as in the prescribed-residue construction of P71. Reserve one residue modulo \(p\) apiece for the first \(k-1\) types, and group the others as the last type. Write \(\ell_i=1\) except \(\ell_k=p-k+1\). Use multiplicities \(b=(1,4)\) or \((1,2,4)\), and \(C=4qL+1,\ L\ge1\). Each position of type \(i\) carries \(I(b_i C,4Lb_i)\). The labels at index \(b_i x+t\), \(0\le t<b_i\), are \(x,x+t\bmod C\), with the same exchange at indices 0 and \(8qL\) in the last type as in §7.1. On outer arcs between different types omit equal outgoing and incoming labels as there. Between like types keep complete joins.

Projection proves freeness since \(p^2=q(p-1)+1\), and within-position steps are free by their sizes. Strength follows from two consecutive dense joins. The proof of primality in §7.1 works with outer width \(p-1\). To detail the changes, a consecutive pair forces the point \(p-1\) before its first member and all intermediate points. In a module of full projection an exterior vertex must miss the entire module, by comparison with a distant position. At most \(1/C\) of any position can miss a fixed member of the next one. Thus the module occupies at least a fraction \(1-1/C\) in every position, which an exterior vertex cannot miss in the next position. Inside one position the two labels distinguish the vertices since at least one cross position is available on either side.

Every position sees each other residue once in each direction. Hence
\[
 \begin{split}
 m_i&=p\ell_i b_i C,\quad B_{ii}=(\ell_i-1)b_i C+4Lb_i,
 \qquad B_{ij}=\ell_j b_j(C-1)\quad (j\ne i),\\
 D_i&=\frac{p-\ell_i}{p\ell_i}+\frac{b_i-1}{p\ell_i b_i C},
 \qquad H_{ij}=\frac{1-q/C}{p}\quad(i\ne j).
 \end{split}                                                     \tag{7.3}
\]
The reverse counts coincide. Total degrees differ as \(b_i(\ell_i-C+4L)\) differ. These decrease strictly with the listed multiplicities since \(C-4L>2p\). Thus the types are precisely the stable colors. Uniform color play overloads the last column since \((k-1)(1-q/C)>(k-1+1/C)/\ell_k\). Uniform vertex play overloads the first since \((1-q/C)\sum_{i>1}\ell_i b_i>p-1\). With two types \(D_1<1,\ D_2<2/[p(p-1)]<1/4\), whereas \(q/h-1>1/2\). Also \(D_2<H_{12}\), precluding (5.1).

All positive position differences through \(p(p-1)\) are completely reachable within \(p\) steps for opposite types. For differences at least two compose at least two outer joins, using increments from 1 to \(p-1\). At difference one a preliminary internal step can avoid any missing label since the internal degree exceeds any label multiplicity. Larger differences are impossible in that budget. Among the last \(p-1\) offsets before returning to the initial position each other residue occurs once. The coordinate projection in (6.5) therefore gives \(\theta_{ij}=1-1/p\) for every distinct pair. In particular
\[
                  H\le \widehat H\le J/p-\operatorname{diag}(1/\ell_i).
 \tag{7.4}
\]
The last matrix has positive null laws proportional to \(\ell_i\) on both sides, and \(H\) is strictly smaller at every off-diagonal entry. This proves strict passage by the dual.

At a first-type vertex compare predecessor sets from the last type for labels 0 and 1. The \(\ell_k\) relevant positions each omit the four vertices of a given outgoing label. Between positions the joins on this type are complete or absent. Within each, the induced counts differ by three exactly as in §7.1. Thus the first type splits under the automorphism group. Finally at the pair of last-type indices 4 and 5 in a common position the common cross-successor count exceeds the common cross-predecessor count by \(\sum_{i<k} b_i\), since the outgoing labels agree and the incoming ones differ. Contributions from their own type agree by equal numbers of complete joins and the internal circulant. This proves nonnormality. \(\square\)



### 7.3. What a symmetric counterexample would still require

For \(Q=Q^\top\), any strict failure has a smallest failing principal game (of some dimension). On that subgame there is a positive rational equalizing law at value \(v>1\). Only quotient symmetry is needed. If \(Hz>0\), restriction forces \(z>0\) since proper subgames pass. For any \(Hy\ge0\) with a negative coordinate move from \(z\) along \(y\) to the first zero coordinate. The resulting nonzero law after normalization would still be strict on a proper support. Thus \(Hy\ge0\) implies \(y\ge0\). Applying this to the two signs of a null vector and then to the inverse columns shows \(H\) invertible with nonnegative inverse. Normalize \(H^{-1}\mathbf1\), which is positive and rational. Symmetry makes this both laws, proving the claim.

Let \(w_i\) be its mass per vertex, so \(\sum m_iw_i=1\). Take rational \(1<v'<v\) with \(v-v'<\min w_i\). Replace each vertex of type \(i\) by the interval of order \(Lw_i\) and degree \(L(w_i-v+v')/q\), clearing denominators by \(L\), and use complete joins on old arcs. The intervals are free by step sums and projection handles walks using joins. Symmetry says \(B_{ij}=m_j B_{ji}/m_i\), the incoming count from \(j\) at \(i\). Hence every in- and outdegree is \(Lv'/q\) on order \(L\), a regular failure. Conversely a regular failure is itself a one-cell symmetric failure by uniform play. This proves the equivalence for arbitrary dimension. [P71, Theorem 7.4](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md#74-an-equivalence-and-an-arithmetic-obstruction-that-survives) gives the stronger prescribed-residue reduction for \(2\le k\le q-1\).

More concretely, with passing singletons the symmetric two-cell wall is exactly the existence of biregular binary blocks with
\[
         \alpha=\beta>1/q,\qquad
         (q\alpha-1)^2>df/(ml),                                  \tag{7.5}
\]
free internal blocks and free cross graph, **and** simultaneous vanishing of the mixed traces in §8. Necessity and sufficiency follow from (1.3) and the color list of a return. A failing singleton would already be a regular failure. For general \(k\) the inverse condition just proved, together with realization and trace vanishing on a principal set, describes existence of a failing induced game. An induced failure need not imply failure of a specified larger graph. The quotient alone determines the value. The issue is existence of a free realization. In particular the new estimates force a realization of (7.5) to lack at least one of the rectangle actions and to evade the hypotheses of Theorem 5.2 and every passing upper test. They do not remove the equivalence.

## 8. Which mixed traces can be omitted?

Write \(A_{ij}\) for the adjacency block from color \(i\) to color \(j\). For a cyclic list \(w=(i_0,\ldots,i_{b-1})\), put
\[
 T(w)=\operatorname{tr}\prod_{j=0}^{b-1}A_{i_j i_{j+1}},\qquad i_b=i_0 .       \tag{8.1}
\]
This counts rooted closed walks of the specified colors. It is constant under rotation, including for rectangular blocks, by rotating the walks. Call a list mixed if it has both an equal and an unequal adjacent pair, counting the closing pair. With the internal subgraphs and the cross-only graph already free, freeness is equivalent to the vanishing of one trace per mixed rotation class through length \(q\). There are no such lists of length at most two.

### 8.1. Each individual last-length test can be indispensable

**Theorem 8.1.** Fix \(k\ge2\) and *any* mixed cyclic list \(w\) of length \(q\) on these colors. There are arbitrarily large pairs of strong prime oriented graphs with exactly \(k\) stable colors, both degree sequences irregular, nonnormal adjacency and the same symmetric, fully supported quotient. Their cross-only graphs are identical and their internal graphs are separately isomorphic color by color. One graph is free. The other has just one directed cycle of length at most \(q\), of length \(q\) and color list \(w\). Thus **all** tests (8.1) through the cutoff except that single rotation class agree. On that class the exceptional trace equals the number of rotations fixing the list.

**Proof.** Number colors from 1. Choose \(L\ge\max(16,k+6)\) and take one copy of \(\mathbb Z/(qL)\) per color. Within color \(i\) use the steps
\[
 1,2,4,5,\ldots,i+3,\ L-1 ,
 \qquad\text{and between each ordered pair use the step }L-2.          \tag{8.2}
\]
Here the consecutive range starts at 4 and ends at \(i+3\). For every transition \(i_j\to i_{j+1}\) of the list, set \(x=jL\) and use \(e=1\) on an internal step and \(e=2\) on a cross step. In its block replace two arcs by
\[
 (x,x+L-e),\ (x+e,x+L)
    \quad\longmapsto\quad (x,x+L),\ (x+e,x+L-e).                         \tag{8.3}
\]
The switches in each block have disjoint tails and disjoint heads. The new lengths \(L,L-2e\) were absent in that block. This gives the exceptional graph. To obtain the free mate translate all the internal blocks by 3 in both coordinates, leaving the cross blocks fixed.

All advances lie between 1 and \(L\). A return through the cutoff therefore needs exactly \(q\) advances of \(L\), at a single residue modulo \(L\). In the exceptional graph there is precisely one such arc per position \(jL\), following the prescribed list. Its unique cycle gives the stated rooted counts, also when the word is periodic. In the mate the internal and cross advances of \(L\) lie at disjoint residues and neither kind fills a lap. Both graphs are oriented since \(q>2\).

Internal degrees are \(i+3\) and each cross degree is one, in either direction. This proves all quotient and color assertions, since total degrees distinguish the colors and the partition is equitable. All quotient entries are strictly below one. The unit steps make each color strong and every pair communicates. Each induced color is prime. Indeed, of two points at smaller circular distance at least two, only the first sends to the point immediately after it because every advance is at most \(L<qL/2\). A nonsingleton module thus contains consecutive points \(x,x+1\). It must contain \(x-2\) by the presence of step 2 and absence of step 3, and then \(x-1\) by its opposite incidences to \(x-2,x\). Iteration fills the circle. A module meeting a color twice therefore contains it and forces every other vertex by partial incidence. A module meeting each color at most once cannot contain two vertices, since in the first color they have respectively at least four and only one predecessor, all outside the module.

Finally take the vertices of colors 1 and 2 at coordinates \(12,L+5\). Neither is incident to a change from (8.2), since all changed endpoint residues lie in \(\{-2,-1,0,1,2,3,4\}\bmod L\). They have one common successor in color 2 by step 5 there, and no common predecessor since step 5 is absent in color 1. Indeed their difference is \((L-2)-5\), the other candidate internal step is \(2L-9>L\), and all other colors use the same cross shift from distinct coordinates. This proves nonnormality. \(\square\)

For two colors a list with the largest even number of changes strictly below \(q\) shows why any fixed bound on the number of cross steps loses information as the cutoff grows. The conclusion concerns individual word tests. The single aggregate \(\operatorname{tr} A^q\) detects the exceptional cycle by nonnegativity.

### 8.2. A version with two heavy directions

**Theorem 8.2.** For arbitrary positive integers \(u,v\) with \(u+v=q-2\), the same blindness holds for two colors with both directions heavy and the exceptional list consisting of \(u\) internal steps in the first, a crossing, \(v\) internal steps in the second and a crossing back. The exceptional graph now has \(q-1\) cycles of that length, all of this one rotation class.

**Proof.** Set \(t=q-1\), choose any \(C>2q\), and take \(2t\) cyclic phases alternately of types 1 and 2, each with labels in \(\mathbb Z/C\). Send every label \(a\) to all labels except \(a+1\) in the next phase. Within type \(i\), put \(u_1=u,u_2=v\) and send \(a\) to label \(a+1\) two phases ahead if \(0\le a<u_i\), and in the same phase otherwise. Type 2 has also the same-phase step \(+2\). Each internal rule is a permutation, since the old label determines the phase shift. For the free mate conjugate the internal permutation rules of type 2 by translation of labels by \(u+1\).

Internal returns require more than \(q\) label advances of size at most two, in the original internal coordinates. A mixed return with \(b\) crossings has \(b\ge2\) even and advances at most \(2q-b\) phases. A positive lap needs \(2q-2\). Hence there are exactly two crossings and every other step advances two phases. In each type such a run has length at most \(u_i\), so both runs must be maximal, starting at label 0 and ending at \(u_i\) before conjugation. Both connecting arcs are present in the exceptional graph. There is one cycle per starting phase of type 1, giving trace \(t\) for the stated word. In the mate the first crossing would have to go from \(u\) to \(u+1\), which is excluded. Cross-only walks need a full lap. This also proves orientation.

The cells have size \(tC\), internal degrees 1 and 2 and cross degrees \(C-1\) both ways. Thus \(q(C-1)>tC\), and distinct total degrees separate the stable colors. Both proper games pass strictly and so does the full game, since equal cell masses give every dual load at most \((1+q(C+1))/(2tC)<1\). Two consecutive cross joins connect arbitrary endpoints, proving strength by taking extra laps. Any proper nonsingleton module has a common outside predecessor by strength, so it is contained in a window of three consecutive phases. If it meets several, compare members in the first and last occupied phases of the window. From the phase just before the first, entirely outside, their predecessor counts are \(C-1\) and at most one. Within a single phase their different omitted cross targets distinguish them. This proves primality.

For consecutive phases of types 1 and 2 sum the common-successor counts over their \(C^2\) pairs. The two possible target phases give \((C-1)(2C-v+u)\), using respectively the same-phase internal arcs of type 2 and the advancing internal arcs of type 1. The common-predecessor total similarly equals \((C-1)(C-u+v)\). The difference is positive by \(C>2q\), proving nonnormality. \(\square\)

In both theorems the equitable data determine the value exactly. Even complete separate isomorphism types together with all the other short word traces can fail to determine **freeness**. These examples do not provide free realizations of any failing quotient.

## 9. Verification and remaining questions

The [standalone verifier](verify_astra_datg79.py) uses only standard-library integers, rational arithmetic and finite containers. The exact run from the repository root was

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg79_nonbipartite_twocolor_mixed_walks_and_three_orbit_ch_allq/verify_astra_datg79.py
```

GNU time measured **22.57 seconds wall time and 31,032 KiB peak RSS** for the verifier. Exit status was **0**, with **zero warnings** under warnings-as-errors and **zero** `__pycache__` directories in this pillar. Timing is external to the arithmetic. The only two true divisions in the script are rational orthogonalization operations on `Fraction` vectors. No numerical eigensolver is used.

| Subject | Exact finite coverage |
|---|---|
| Extraction | 3,506,243 ordered nonempty proper products up to a computation on 29,750 independent translation representatives in \(S_3,D_8,Q_8,A_4,C_2,\ldots,C_{10}\). There are 12,887 instances of deficiency greater than one. Appendix A arithmetic checks cover seven exceptional rows, three type-2 patterns and 87,360 parity counts. |
| Three-orbit actions | 55,404 oriented assignments and 121,939 free cutoff instances, including 1,428 tight, 2,636 triangle-form, 636 star and 36 six-heavy instances. The six-heavy cases are included in the stars. Direct coset graphs were also built for 573 assignments. |
| Other actions | 232 interval actions, thinnings and lifts including noncommuting internal masks, 259 further prime-order actions, 588 cyclic-center family actions with 60 tight, 11,880 normalized minimum-size candidate spoke pairs after completion restriction, 100 free pairs and 3,430 leaf probes. |
| Bounds | 2,040 strong heavy instances through the growth test, 6,120 rooted maximizations, 11,705 period slope checks, 6,036 connected cycle multisets and 7,369 Abelian mutual-pair tests. All 2,040 upper games passed, 279 tightly. There were 147 upper equalities with positive null laws of rank two, including 15 strict actual games after tightening a diagonal. |
| Prime argument | All residues for \(6\le q\le60,\ 0\le\ell\le2q\) in (4.52). The eligible counts for triangle vertices, mutual leaves, triangle with pair, two pairs and the exceptional range were respectively 128,271, 104,237, 97,043, 103,939 and 298. Also 1,387 translated interval tests for (4.54). |
| Abelian arithmetic | 77 Smith counts compared with enumeration of 53,251 mask tuples, 21,578 free, and six stabilizer lifts. Also 816 residual and 20,327 covered pair comparisons in §4.6, 13,250 triangle comparisons and 13,348 displacement tests in (5.5). |
| Mixed traces | 6,116 applications of (6.1) with 2,528 equalities. All 216 two-shore equitable oriented models with three vertices per shore and both directions present, giving 264 free cutoff tests, 348 budgets and 96 rational projections. For P71 (44) there were 198 arithmetic checks and eight exact \(FP\) and trace computations. |
| Spectral and equality | 8,000 symmetric three-color matrices with positive off-diagonal entries compared to game optimization, 47 tight. Also 1,404 instances of (5.2). |
| Separations | Ten full graphs of Theorem 7.1 through order 3,280 and four of Theorem 7.2 through order 5,775. All 198 mixed cyclic classes on two and three colors through length six and 21 two-heavy splits through length nine have explicit pairs of mates. |

Here \(D_8\) has order eight. For extraction the left translate of the first factor and the right translate of the second may be chosen independently. They translate the product and conjugate any period on the corresponding side. The program weights representatives by their orbit sizes, tries unions of all whole cosets on each side and tests the greatest possible integer floor threshold. Each cyclic table also uses the actual period in (4.1).

The exhaustive three-orbit stabilizer orders for \(S_3,D_8,Q_8,A_4,C_2\) are respectively \((1,2,2),(1,2,4),(1,4,4),(2,3,3),(1,1,1)\), with specific subgroups fixed by the script. The \(C_3\) census uses regular orbits with empty internal masks. Off-diagonal double cosets allow absence or either orientation. Internal self-inverse double cosets are excluded. For each assignment the cutoff varies from two through the vertex count or the last free cutoff, whichever is smaller. The game solver intersects simplex boundaries and row-tie lines and evaluates the lower envelope. This works because on each region of fixed row order the envelope is affine and a maximum is attained at a vertex. These computations do not amount to a census over arbitrary stabilizers or arbitrary groups.

The larger graph checks use the proofs' symmetries or compression. In §7.1 a rotation by two positions reduces walk searches to all vertices in two positions. In §7.2 the script checks every block count, the full composition property by the half-density test, complete unit reach and position reach, plus direct searches at selected roots. It closes pairs under distinguishing exterior vertices on the outer intervals and checks the distinguishing labels and incidence hypotheses of the module proofs. In §8 it counts rooted short returns by exact path search with reachability pruning, tests separate isomorphisms, and additionally closes every vertex pair in 16 of the graphs. A terminal proper closure would be a module.

**Scope.** The prime-order theorem and the cyclic-center theorem are universal within their hypotheses. For arbitrary Abelian actions, (4.32) is an exact arithmetic obstruction. Proving its two conditions incompatible remains open here. For general groups at \(q\ge6\) the remaining gap includes small products outside (4.50) and the simultaneous return restrictions in the exceptional case (4.51). For two stable colors we exclude the displayed wiring of P71 (44) and whole structural classes of wirings, without excluding the degree data alone. The symmetric realization problem still contains regular all-\(q\) CH. No counterexample to weighted CH is exhibited.


## Appendix A. Deduction of (2.6) from the critical-product classification

For completeness the following is the proof from [P71, §3](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md#3-a-product-lemma-for-arbitrary-finite-groups), with notation and equation references adjusted. Right periodicity means that multiplication by the period subgroup on the right leaves the set invariant, and similarly on the left. The classification itself is an external theorem.

**Structural input.** We invoke the finite case of [Matt DeVos, *The Structure of Critical Product Sets*, Theorem 2.3](https://arxiv.org/pdf/1301.0096#page=24), including the definitions in §§1.5 and 2, the shared edge description in [Lemma 13.8](https://arxiv.org/pdf/1301.0096#page=129) and the type descriptions in the [proof of Theorem 14.5](https://arxiv.org/pdf/1301.0096#page=142). This supplies the structural alternatives used below. We spell out the deductions from the classification, including its dihedral alternatives. No general assertion that a small noncommutative product is itself periodic is used.

**Proof.** If \(|XY|\ge x+y-1\), use \(L=\{1\}\) and \(P=XY\). Otherwise put \(Z=\mathcal G\setminus(XY)^{-1}\) and enlarge \(X,Y\) maximally while preserving \(XY\). It suffices to prove the bounds for the enlarged sizes. Now \((X,Y,Z)\) is a maximal triple of nonempty sets avoiding \(1\) in \(XYZ\). Maximality means each consecutive product is the complement of the inverse of the remaining set, by cyclic rotation. The deficiency is
\[
 \delta=x+y+|Z|-|\mathcal G|=x+y-|XY|>0.                        \tag{A.1}
\]
We argue by induction on group order for any ordered consecutive pair. This formulation is invariant under rotations of the triple, reversal with inversion, and translations of the form \((uXv^{-1},vYw^{-1},wZu^{-1})\). Indeed the relevant product is translated or inverted, and periodicity transfers by conjugation, with sides exchanged if necessary. These are the similarities in the classification.

Two observations will organize the proof.

* If the product is one-sided periodic of order \(s\ge\delta\) and one factor has size divisible by \(s\), use the whole product. Writing \(m_0=\lfloor R/s\rfloor\), one size is at least \((m_0+1)s\) and the other exceeds \(m_0s\). Equation (A.1) gives \(|XY|>2m_0s\).
* Suppose the sizes are \(is+x_0,js+y_0\), with \(0<x_0,y_0<s,\ x_0+y_0\le s\), and the product contains a portion periodic of order \(s\) and of size \((i+j)s\). Here \(i,j\ge m_0\). Unless they are both \(m_0\), that portion suffices. If both are \(m_0\), suppose the portion is bi-invariant by a subgroup of order \(s\) in normalized coordinates, and the remaining product is the product of the two residual sets inside that subgroup. Apply induction there at \(R-m_0s\). Adjoining the full portion to the resulting subset adds \(2m_0s/s'\) to the count at the smaller period \(s'\mid s\), exactly the increment required in (2.6). The sum bound adds \(2m_0s\). This argument also works when the remaining product is translated, provided the full portion admits the transported period. In the applications one can normalize the three partial cosets simultaneously.

**Pure and exceptional cases.** In a pure beat one side is a subgroup of order \(s\) and the other sides are unions of cosets with the corresponding shared period. The deficiency is \(s\). For the product complementary to the subgroup use its complement, which is bi-invariant. In a pure cyclic chord all sides are periodic by a normal subgroup of order \(\delta\). In a pure dihedral chord the lifted reflection stabilizers at the three interfaces have order twice that of the normal subgroup, equal to \(\delta\) by the dihedral progression formula. Thus the first observation applies in each case.

For Theorem 2.3(3a–d) the three interface stabilizers have orders at least \(\delta\). At an outer interface the product has that period and the adjacent factor has size divisible by its order. For (a–c) the assertion follows from the stated size identities. For (d) the seven rows have respective normalized deficiencies
\[
 1/12,\ 1/60,\ 1/60,\ 1/60,\ 1/30,\ 1/30,\ 1/30 ,
\]
obtained by summing the three side fractions and subtracting one. Each is at most the reciprocal of the largest interface index in its row. This again gives the first observation.

**Impure beats and cyclic chords.** In an impure beat, in suitable coordinates one side is contained in a proper subgroup \(L\). Each other side consists of full cosets off \(L\) and one nonempty partial coset inside \(L\). The three portions in \(L\) form a maximal triple of the same deficiency there. If \(X\subset L\) and \(Y\) has \(j>0\) full cosets outside, these are invariant under left multiplication by \(L\) and lie in \(XY\). Since \(x+|Y\cap L|\le s=|L|\) by the nonempty third portion and \(R<x\le s\), take those \(j\) cosets. With none, recurse entirely inside \(L\). Invert and reverse for \(Y\) distinguished. When \(Z\subset L\), the product contains all of \(\mathcal G\setminus L\), with the remaining part \((X\cap L)(Y\cap L)\). In an impure cyclic chord the full portions off the proper normal subgroup are bi-invariant and there is again one partial coset per side giving a maximal triple of the same deficiency. In both situations the number of full cosets in the product is \(i+j\) by subtraction in (A.1), and \(x_0+y_0\le s\) follows by avoiding the inverse of one element of the residual third set. Apply the second observation.

**Impure dihedral chords.** Here the outer normal subgroup \(L\) has order \(s\). Each of the three sets has four end cosets and an even number of full cosets away from them, since the dihedral progressions have even size. At the ends, after translating the cosets into \(L\), the labels lie on the directed sides of a \(2\)-by-\(2\)-by-\(2\) octahedron. The three vertex pairs are denoted \(U,V,W\), and the sides \(A,B,C\) go cyclically from \(U\) to \(V\) to \(W\) to \(U\). A triangle's product avoids the identity. The sum of the twelve label sizes is \(6s+\delta\) by the prechord count. A partial label (proper and nonempty) must lie on a triangle of partial labels. Otherwise either it can be filled freely, contradicting maximality, or a triangle with three nonempty labels has a full label, which is impossible.

In type 0 all labels are empty or full and \(\delta=s\) as in DeVos, Theorem 14.5, proof of part 3 of the claim. Use the first observation. In type 1 the only partial labels lie on one triangle, giving a maximal triple of the same deficiency in \(L\). All remaining portions are bi-invariant, so the second observation applies just as for cyclic chords.

In type 2 the partial triangles share one edge. Denote its label on \(U_1V_1\) by \(A_0\), the others by \(B_i,C_i\) on \(V_1W_i,W_iU_1\), \(i=1,2\). These five partial labels exhaust the partial edges. We record the subgroup information in the classification explicitly. After translating at the shared vertices one has the following two alternatives.

1. In type 2B, \(A_0=K_1\cap K_2\), and \((K_i,B_i,C_i)\) are pure beats in \(L\) with \(K_i B_i=B_i,\ C_iK_i=C_i\).
2. In type 2A, \(A_0\subset K\le K'<L\). The triple \((A_0,B_1,C_1)\) is an impure beat with \(A_0\) the confined side relative to \(K\), and \((K',B_2,C_2)\) is a pure beat with \(K' B_2=B_2,\ C_2K'=C_2\). The choice of the confined side here is the one given by the construction in Lemma 13.8, using the minimal coset containing the shared label. In the first beat the two exceptional cosets can be aligned by translation at \(W_1\).

A period common to the two \(B_i\) on the left transports to the same conjugate on the original two cosets. Indeed the two translated labels have form \(v(B\cap E_i)w_i^{-1}\) with the same \(v\). For the \(C_i\) the common multiplier is on the right, by \(w_i(C\cap F_i)u^{-1}\) with the same \(u\). All full \(L\)-cosets admit these periods by normality. This explains why no two-sided period of the partial pieces is needed.

In type 2B put \(k=|K_1\cap K_2|\). Each of the two pure pairs has total size \(s\). The deficiency is \(k\) by the type 2B formula, and all three set sizes are multiples of \(k\). The preceding transport makes every side one-sided periodic of order \(k\), so the first observation applies to the complement of the inverse of any side.

In type 2A write \(k=|K|\). The residual triple inside \(K\) has deficiency \(\delta\). The full parts of \(B_1,C_1\) have sizes summing to \(s-k\), and \(|B_2|+|C_2|=s\). Thus the five partial labels total \(2s+\delta\). Exactly four of the other seven labels are full. Each side contributes an even number of these four. To see this, if \(U_1V_2\) is full then both \(V_2W_i\) are empty, and if \(U_2V_1\) is full then both \(W_iU_2\) are empty. Both premises together leave too few full edges. With exactly one, \(U_2V_2\) and the two remaining spokes must be full. With neither, a full \(U_2V_2\) would allow at most one spoke per \(W_i\), so all four spokes and no other edges are full.

Now count full portions in units of \(k\), leaving one proper nonempty residual piece per side. The full portion of \(A\) is an even multiple of \(s\). Those of \(B,C\) are even multiples of \(s\) plus respective extras strictly between 0 and \(2s\), since \(B_2,C_2\) are proper nonempty. These extras sum to \(2s-k\), an odd multiple of \(k\). Hence the three full counts are pairwise different. For any consecutive pair the complement of the inverse of the third side, outside its one residual coset, is periodic on one side of order \(k\) by the common endpoint argument. Its size is \((i+j)k\) by the common deficiency of the residual and original triples. The two residual sizes sum to at most \(k\). Since \(i\ne j\), the second observation needs no recursion. This finishes the classification and the proof. \(\square\)
