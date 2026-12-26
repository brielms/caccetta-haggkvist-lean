# Directed braids and the weighted Caccetta–Häggkvist game

**Directed Algebraic & Topological Graph Theory · Pillar 50 · All integers \(q\ge2\)**

## Abstract

The directed adjacency matrix defines two braidings on a finite covering of its vertices. One is a quandle, the other an involutive solution with a cancellative positive monoid. Their behavior under substitution differs from the behavior of switches on composable paths. On a tight interval every nondegenerate switch preserving the two endpoints of a path exchanges the increments, even if it may depend on the initial vertex. We compute the structure groups and homology of cyclic color models and give a full-twist series for directed returns.

Two weighted bounds use different features of these structures. The first tests short products of incoming labels separately at each target in a skew brace. The second averages the diagonal score along quandle translations chosen at the target. We construct strong prime examples with exact values \(1\), \(1-1/(q+1)+1/(q+1)^2\) and \(q/(q+1)\). In the first construction the additive test fails and every Abelian quotient destroys a required step. In the last, no common choice of transports works on the specified labels. A single deleted arc can change equality to strict slack while preserving the homological ranks and abstract groups of the incidence quandle. Unrestricted weighted and literal CH remain open.

## 1. Conventions and incidence

Throughout, \(D=(V,E)\) is finite, nonempty and simple, \(A_{xy}=[x\to y]\), \(O(x)\) and \(I(x)\) are its open out- and in-neighborhoods, and \(g=q+1\). The condition \(\mathrm{QFree}(q)\) excludes closed walks of lengths \(1,\ldots,q\). We assume \(D\in\mathrm{QFree}(q)\) throughout. Taking a shortest closed subwalk gives the equivalent girth condition. In particular there are no loops or opposite arcs. Put
\[
 M=I+qA,\qquad v_q(D)=\max_{w\in\Delta_V}\min_x(Mw)_x,\qquad
 \Delta_V=\{w\ge0:\textstyle\sum_xw_x=1\}.                         \tag{1}
\]
A row law \(p\in\Delta_V\) bounds (1) by \(\max_y(M^\top p)_y\), since a minimum is at most its average. A column law attaining this upper bound proves equality. At equality every positive row of \(p\) has minimum score and every positive column of \(w\) has maximum load, by the two averaging inequalities. Maxima exist by compactness. We will need no duality theorem. Uniform \(w\) gives \(1+q\delta^+\le |V|\) whenever \(v_q\le1\), the literal target [LiteralAllQCH](../../../LeanCH/DATG/Core.lean).

A switch \(r(x,y)=(L_x y,R_y x)\) is a bijection of \(X^2\) with
\[
 r_{12}r_{23}r_{12}=r_{23}r_{12}r_{23}.                            \tag{2}
\]
Nondegeneracy means that all \(L_x,R_y\) are permutations. We call such a switch a birack, use both diagonal maps \(L_x^{-1}x,R_x^{-1}x\), and specify the permutation group as \(\langle L_x,R_y\rangle\) acting on \(X\). The structure monoid and group have the same relations \(e_xe_y=e_{L_xy}e_{R_yx}\). Retraction identifies letters with equal pairs of actions. The level is the least number of retractions to a singleton, or infinity. We verify the quotients we use. A right rack has \(r(x,y)=(y,x\triangleright y)\), where the right translations are permutations and
\((x\triangleright y)\triangleright z=(x\triangleright z)\triangleright(y\triangleright z)\).
A quandle adds \(x\triangleright x=x\).

**Theorem 1 (incidence, two positive monoids and substitution).** Let \(m\ge2\), \(X=V\times C_m\), \(C_m=\mathbb Z/m\mathbb Z\). The following switches are natural under isomorphisms and restriction to induced subgraphs.
\[
 r_\epsilon((x,a),(y,b))=
 ((y,b-\epsilon A_{yx}),(x,a+A_{xy})),\qquad \epsilon=0,1.          \tag{3}
\]
The first is a quandle. The second is involutive with cycle operation
\((x,a)\cdot(y,b)=(y,b+A_{yx})\). Both diagonal maps are the identity. The permutation group in each case is the column span of \(A\) in \(C_m^V\), acting by translations. The first retraction is a flip on the distinct columns of \(A\). Hence the level is two if \(E\ne\varnothing\), one otherwise.

For a strong graph of order \(n>1\) the quandle group is \(\mathbb Z^n\). Its positive monoid fails cancellation. The involutive group is the following group on \(\mathbb Z^X\), with the monoid its nonnegative cone. Write \(c_y(v)=\sum_b v_{y,b}\), \(|v|=\sum_y c_y(v)\), and let \(P(v)\) permute basis vectors.
\[
 P(v)(x,a)=(x,a-\textstyle\sum_y A_{xy}c_y(v)),\qquad
                    v*u=v+P(v)u.                                 \tag{4}
\]
This is a Garside monoid. Here this means atomic and cancellative with left and right divisibility lattices and a common finite set of left and right divisors of one element generating the monoid.

For \(D=B[H_i]\) use \(A_{(i,x),(j,y)}=A^B_{ij}\) if \(i\ne j\), and \(A^{H_i}_{xy}\) otherwise. In (4) the shift at \((i,x)\) is the negative of
\[
 \sum_y A^{H_i}_{xy}c_{i,y}+\sum_{j\ne i} A^B_{ij}\sum_y c_{j,y}.    \tag{5}
\]
For the quandle group take the free product of the child groups and impose, on every join \(i\to j\), collapse of all colors over each vertex of \(i\) and commutation of the two child groups. With no join in either direction impose just commutation. These rules compose under arbitrary iterated substitution.

*Proof.* Each pair of strands changes its two colors by constants determined by the two vertex names. The two sides of (2) cross each pair once, in the same relative order for that pair, so they add the same constants to the same strands. Invertibility, the diagonals and involutivity for \(\epsilon=1\) follow by substitution. The left translations of the cycle operation are invertible and \((u\cdot v)\cdot(u\cdot w)=(v\cdot u)\cdot(v\cdot w)\) by addition of the same shifts. Right translations in (3) are exactly the columns, and left translations are identity or their inverses. Since the vertex names never change on a strand, the quotient is a flip. All columns equal would force every row constant and then zero by its diagonal.

If \(x\to y\), the reverse ordered pair in the quandle relation gives commutation. Cancelling in the forward relation gives \(e_{x,a}=e_{x,a+1}\). Nonadjacent generators commute as well. Thus in general the group is free Abelian on one generator per nonsink and \(m\) per sink, as the indicated independent generators satisfy all relations. Already one arc obstructs monoid cancellation, since commutation followed by cancellation would identify distinct length-one words. This also proves the free product description.

For \(\epsilon=1\), read a word in coordinates
\[
       (x_j,a_j-\textstyle\sum_{i<j} A_{x_jx_i}).                  \tag{6}
\]
This triangular change is bijective in each length. Every elementary switch now swaps adjacent coordinates. Hence the multiset of (6) is a complete normal form, and concatenation gives (4). Since \(c(v*u)=c(v)+c(u)\), \(P(v*u)=P(v)P(u)\), giving associativity and inverse \(-P(v)^{-1}v\). A sufficiently large multiple of \(m\mathbf1_X\) is central, with trivial permutation, and translates any integer vector into the cone. Central fractions therefore give exactly the presented group. Left divisibility is coordinate order. Right divisibility becomes coordinate order under \(v\mapsto P(v)^{-1}v\), by applying this map to \(u*v\) and using additivity of the totals. This map is bijective since it preserves the totals. Both orders have meets and joins. The divisors of \(\mathbf1_X\) on either side are the binary vectors, and length gives atomicity.

The first index at which two nested vertices differ determines their adjacency, proving (5) and associativity of all the rules. Any closed walk using a join projects, after removing pauses, to a positive closed walk in the base. This proves preservation of \(\mathrm{QFree}(q)\) and explains the operad \(\mathcal O_q\) used here. \(\square\)

For a finite arc or path alphabet \(W\), including a finite set of based returns, use the pullback matrix \(A_{\mathrm{end}(u),\mathrm{start}(v)}\) in (3). This gives (2), (4) and (6) verbatim. For general path alphabets a nonzero diagonal can occur, in which case the first switch is a rack without idempotence. The formulas on words color a *list* of paths. Section 5 treats switches inside a single path. For a different universal construction on actual returns, take any group of loop labels and the conjugation switch \((a,b)\mapsto(b,b^{-1}ab)\) on a conjugation-stable alphabet. It preserves the product and satisfies (2) by conjugation. Closing the alphabet under this operation can require inverse labels.

## 2. Cyclic colors and their homology

Let \(I(N,d)\) with \(d\ge1\) have increments \(1,\ldots,d\) on \(C_N\), \(N=qd+1\). The positive unit shift \(s\) is intrinsic. It is the unique successor \(y\) of \(x\) with \(O(x)\subseteq\{y\}\cup O(y)\), since each larger step misses \(x+1\). In particular the following color models require no chosen origin. We distinguish the coefficient groups explicitly.

On the chain group \(C_j(X)=\mathbb Z[X^j]\) (abbreviated to \(C_j\) in chain calculations) take the alternating sum, starting with sign \(+\), of the left face minus the right face at each position. The faces move that letter by successive positive switches to the indicated end and delete it. This is the unnormalized Yang–Baxter complex. Deleting two strands in the opposite orders gives the same faces with the later index shifted down by one, by commuting disjoint switches and (2) at a triple. The terms of the square thus cancel. For racks this is the rack complex up to overall sign. For quandles quotient by words with an adjacent equal pair. In the involutive permutation case below quotienting by an adjacent fixed pair gives the normalized complex. The faces of a fixed pair cancel in pairs or leave a fixed pair, as will also follow from the coordinates below. All degree-zero groups are \(\mathbb Z\).

**Theorem 2 (cyclic and mixed shifts).** For commuting permutations \(f,h\) of a finite nonempty \(X\), set
\[
 r(x,y)=(fy,hx),\qquad k=fh,\qquad Y=X/\langle k\rangle .           \tag{7}
\]
The permutation group is \(\langle f,h\rangle\), diagonals \(f^{-1},h^{-1}\), level one for \(|X|>1\), and involutivity is equivalent to \(k=1\). The group is \(\mathbb Z^Y\) with product \(v*u=v+\bar f^{|v|}u\). The monoid is cancellative exactly in the involutive case, when it is Garside. Rationally
\[
       \dim H_j^{YB}=\#(Y^j/\langle\bar f\rangle).
 \quad f=s^a,\ h=s^b:\quad
       \dim H_j^{YB}=\gcd(K,a)K^{j-1},\quad K=\gcd(N,a+b),\ j\ge1. \tag{8}
\]
For \(h=f^{-1}\), let \(m_i\) be the cycle lengths of \(f\), \(b=\gcd_i m_i\). Then for \(j\ge1\)
\[
 \begin{aligned}
 B_j&=\sum_{i_1,\ldots,i_j}\frac{\prod_{\nu=1}^j m_{i_\nu}}
                                      {\operatorname{lcm}_\nu m_{i_\nu}},\\
 H_j^{YB}(\mathbb Z)&\cong \mathbb Z^{B_j}\oplus
             \begin{cases}\mathbb Z/b&j\text{ odd},\\0&j\text{ even}.\end{cases}
 \end{aligned}                                                       \tag{9}
\]
For normalized homology replace \(B_j\) by \(\sum_{i=1}^j(-1)^{j-i}\binom{j-1}{i-1}B_i\). On the single interval cycle \(f=s\) the ranks are \(N^{j-1}\) and \((N-1)^{j-1}\), respectively. For the shift rack \(f=1,h=s\) one has \(H_j^R(\mathbb Z)=H_j^{YB}(\mathbb Z)=\mathbb Z\). More generally for \(h\) with \(l\) cycles these two groups are \(\mathbb Z^{l^j}\). A nonidentity shift rack has no ordinary quandle quotient complex obtained by simply declaring repeated adjacent letters degenerate. Its associated idempotent operation \(x\triangleright' y=h^{-1}(x\triangleright y)\) is the trivial quandle, with \(H_j^Q=\mathbb Z^{|X|(|X|-1)^{j-1}}\).

*Proof of the presentations and (8).* Direct application of the two words in (2) gives \((f^2z,fh y,h^2x)\). The relation at \((x,f^{-1}x)\) forces \(e_{f^{-1}x}=e_{hx}\) upon left cancellation. Thus the group collapses exactly to the involutive presentation on \(Y\), since the latter also satisfies all original relations. In the involutive case the coordinates \(z_i=f^{i-1}x_i\) turn switches into swaps. The multiset proof and divisibility proof of Theorem 1 apply with \(P(v)=f^{|v|}\), using a multiple of \(\operatorname{ord}(f)\mathbf1\) for localization.

In the same coordinates (7) becomes \((y,kx)\) on neighbors. The right face deletes, while the left face applies \(k\) to the preceding letters and then \(f^{-1}\) to all surviving letters. Work over \(\mathbb C\) to compute rank. Split the permutation space into an invariant vector \(u\) of augmentation one and a simultaneous eigenbasis of the augmentation kernel. Such a basis exists because finite-order operators have separable minimal polynomials and commuting operators preserve eigenspaces. Only \(u\) can be deleted. Fix the ordered list of other letters. The coefficient multiplying alternating deletion of copies of \(u\) in gap \(t\) is
\[
       (\textstyle\prod_i\lambda_{f,i})^{-1}
                       \prod_{i\le t}\lambda_{k,i}-1.              \tag{10}
\]
If nonzero in any gap, insert a copy there when its length is even, dividing by that coefficient and multiplying by the sign from all earlier positions. Give zero on odd lengths. This contracts the summand, since the alternating sum in that gap is one on odd lengths and zero on even lengths, and operations in different gaps anticommute. Otherwise all \(k\)-eigenvalues are one and the total \(f\)-eigenvalue is one. The differential vanishes on this part. Its dimension is the dimension of simultaneous \(f\)-invariants in the tensor power of the \(k\)-invariant space. Orbit sums give (8), with the cyclic specialization obtained by reducing modulo \(K\). Extension of scalars preserves rank.

*Integral proof of (9).* In the \(z\)-coordinates write \(\partial\) for alternating deletion and \(F\) for simultaneous \(f\). The differential is \((F^{-1}-1)\partial\). Prepending a fixed letter contracts \(\partial\), also modulo consecutive repeats, which are precisely the transformed degeneracies. Set \(K_j=\ker\partial_j=\operatorname{im}\partial_{j+1}\), \(K_0=\mathbb Z\). Write \(K_F=K/(F-1)K\) and \(K^F=\ker(F-1)\). Taking \(\partial\) on cycles gives a split exact sequence of Abelian groups
\[
 0\longrightarrow (K_j)_F\longrightarrow H_j
       \longrightarrow K_{j-1}^F\longrightarrow0.                  \tag{11}
\]
Indeed the boundaries are \((F-1)K_j\), every invariant lifts, and the last group is free. Over the rationals averaging gives exact invariants, and invariants and coinvariants have equal dimension. The free rank is thus the orbit count on degree \(j\) words. Counting cycles gives \(B_j\). For the normalized count, excluding any chosen consecutive equalities contracts those edges of a line, giving the stated inclusion-exclusion formula.

Here are details of the torsion calculation. Write \(G=\langle F\rangle\), \(N_G=\sum_{\sigma\in G}\sigma\). Torsion in \((K_j)_F\) is \(\ker N_G/(F-1)K_j\), since the norm is a rational isomorphism from coinvariants to invariants. It is precisely the kernel of the map to \((C_j)_F\), as this latter group is free and rational coinvariants are exact. Consequently it is
\[
                 K_{j-1}^G/\partial C_j^G
                 =H_{j-1}(C^G,\partial).                          \tag{12}
\]
Indeed lift \(z\in K_{j-1}^G\) to \(c\) and take the class of \((F-1)c\). This gives every member of the kernel and vanishes exactly for an invariant lift.

First let \(X\) be one cycle of size \(m\). For \(j>0\), \(C_j\) is free over \(\mathbb Z[G]\), including after normalization. On a free orbit invariants are norms and the norm kernel consists of differences. Put \(U_j=K_j^G/N_G K_j\) and \(V_j=\ker(N_G|K_j)/(F-1)K_j\). Equation (12) gives \(V_j=U_{j-1}\). Also \(U_j\simeq V_{j-1}\) by writing an invariant cycle as \(N_G c\) and sending it to \([\partial c]\). Changing the lift changes a difference, and any norm-zero cycle lifts to such a \(c\). If \(\partial c=(F-1)z\), subtract \((F-1)\) times a lift of \(z\) to make \(c\) a cycle. This proves injectivity. Now \(U_0=\mathbb Z/m,V_0=0\), proving the alternation.

For arbitrary lengths localize at a prime \(p\). Write \(G=P\times J\) with \(P\) its cyclic \(p\)-part. Averaging over \(J\) is exact over \(\mathbb Z_{(p)}\). Its action on \(H(C^P,\partial)\) is trivial. Indeed two \(P\)-equivariant letter maps \(a,b\) give homotopic chain maps by the prism
\(\sum_i(-1)^{i-1}(a x_1,\ldots,a x_i,b x_i,\ldots,b x_j)\).
Deleting outside the doubled place cancels with the prism on the boundary, and the two deletions there telescope to the difference. The formula preserves degeneracies. Apply it to identity and a member of \(J\). Every \(P\)-orbit maps equivariantly onto a shortest one since its length is divisible by the shortest length \(p^{\min_i v_p(m_i)}\). Choose the identity there. Inclusion and this retraction are inverse up to the same prism. Thus (12) has the primary part of the single-cycle computation at that shortest length. Combining the primary parts proves (9).

*Integral rack calculation.* Reverse the word convention and choose overall signs so \(d(xw)=(1-F)w-xd(w)\), now \(F\) simultaneous \(h\). Insertion shows \(F\) induces identity in homology and cohomology. On cochains with integral values write \(a_x(w)=a(x,w)\). Then
\[
            (\delta a)_x=(1-F^*)a-\delta a_x .                     \tag{13}
\]
For a cocycle of degree \(j\ge2\), \(b_x=a_x-a_o\) is closed for a fixed \(o\). Slicing \(\delta a_o=(1-F^*)a\) shows \(b_x-F^*b_{hx}=-\delta(a_o)_x\), so its class is constant per orbit and zero on the orbit of \(o\). Boundaries give zero differences of classes. All \(l-1\) remaining classes are independently attained. Choose representative cocycles \(b_O\), zero on the base orbit, and set \(a_y=c+b_{O(y)}\). By (13) this is closed precisely if \(\delta c_x=(F^*-1)b_{O(x)}\), soluble by the insertion homotopy.

In the kernel, add a coboundary with slices chosen to kill the exact differences \(b_x\). Then \(a_y=c\) for all \(y\), and each \(c_x\) is closed. Such a cocycle is a boundary exactly when \(\sum_{x\in O}[c_x]=0\) for every orbit. In fact \(a=\delta u\) implies \(v_x=u_x-u_o\) is closed and
\(c_x=v_x-F^*v_{hx}+\delta(u_o)_x\).
Conversely, solve \([v_x]-[v_{hx}]=[c_x]\) around each orbit starting at zero, choose \(v_o=0\), and absorb the exact errors into the slices of \(u_o\). In degree two the errors already vanish and one takes \(u_o=0\). This gives a kernel isomorphic to \(l\) copies of \(H^{j-2}\). Thus the cohomology is free of rank \((l-1)l^{j-1}+l\,l^{j-2}=l^j\) by induction from ranks \(1,l\). Integer diagonal reduction of the boundary matrices identifies the torsion of homology in degree \(j\) with that of cohomology in degree \(j+1\), and the ranks agree in degree \(j\). This proves the asserted integral result. Finally the boundary of \((x,x)\) is up to sign \(x-hx\), while the trivial quandle differential vanishes. \(\square\)

For context, see [Lebed and Szymik on permutation racks](https://arxiv.org/abs/2011.04524) and [the cyclic biquandle homology problem](https://arxiv.org/abs/2108.03019). The calculations above include the unequal-cycle case needed when different fibers carry different shifts.

## 3. Alexander colors and the effect of substitution

**Theorem 3 (Alexander groups, retraction and homology).** On the same \(N=qd+1\) take a unit \(t\bmod N\) and
\[
   x\triangleright y=tx+(1-t)y,\qquad c=\gcd(N,1-t),\quad H=cC_N.
                                                                    \tag{14}
\]
The inner group is \(H\rtimes\langle t\rangle\) acting affinely, both diagonals are identity and the switch is involutive exactly at \(t=1\). The group presentation reduces to
\[
 \left(\mathbb Z^{c-1}\oplus H\right)\rtimes\langle e_0\rangle,\quad
 e_x=d_xe_0,\quad d_x=a_r+(x-r),\quad r=x\bmod c,\quad a_0=0.       \tag{15}
\]
Here \(a_1,\ldots,a_{c-1}\) freely generate the first summand and conjugation \(d\mapsto e_0^{-1}de_0\) sends \(a_r\mapsto a_r+(t-1)r,\ h\mapsto th\). The \(j\)-fold retraction has modulus \(N/\gcd(N,(1-t)^j)\). In particular a nonsingleton is irretractable exactly when \(c=1\), and the level is the least \(j\) with \(N\mid (1-t)^j\), if such a \(j\) exists. At \(t=-1\) the residual modulus is the odd part of \(N\).

With rational coefficients, for \(j\ge1\),
\[
 H_j^{YB}=H_j^R\simeq\mathbb Q^{c^j},\qquad
 H_j^Q\simeq\mathbb Q^{c(c-1)^{j-1}}.                              \tag{16}
\]
More generally (16) holds for any finite quandle with \(c\) inner orbits. For (3) with \(\epsilon=0\) and strong \(D\) of order \(n>1\), take \(c=n\). For arbitrary substitution, each vertex with a nonempty outgoing row contributes one orbit and each sink contributes \(m\). A sink occurs exactly at a sink of a child over a sink of the base.

Here is also a finite arithmetic formula for the full integral groups in (16). It can be large. For either the full words or the words without consecutive repeats let \(W_s\) be the corresponding subset of \(\{0,\ldots,N-1\}^s\). For the incidence version use (3) and its own alphabet. Write \(D_i w\) for deletion and \(E_i w\) for deletion with each earlier \(x\) changed to \(tx+(1-t)w_i\bmod N\) in (14), or to \(x\triangleright w_i\) in general. Define
\[
 \begin{aligned}
 u(v,w)&=\sum_i(-1)^i\big([v=D_iw]-[v=E_iw]\big),\\
 \Delta_b&=\gcd_{\substack{v_1<\cdots<v_b\in W_j\\w_1<\cdots<w_b\in W_{j+1}}}
 \left|\sum_{\pi\in S_b}\operatorname{sgn}(\pi)
                     \prod_{i=1}^b u(v_i,w_{\pi(i)})\right|,\quad \Delta_0=1,\\
 H_j(\mathbb Z)&\cong\mathbb Z^{\beta_j}\oplus
       \bigoplus_{\substack{1\le b\le\min(|W_j|,|W_{j+1}|)\\\Delta_b>0}}
                         \mathbb Z/(\Delta_b/\Delta_{b-1}).         \tag{17}
 \end{aligned}
\]
Here \(\beta_j\) is (16), with \(0^0=1\). Formula (17) is a determinantal expression in the parameters. Its size grows rapidly with degree.

*Proof.* Expanding both sides gives self-distributivity. Composing a translation with the inverse at zero gives all translations by \(H\), proving the affine description and the orbit count. Equality of translations is \((1-t)(x-y)=0\). Quotienting gives the same operation on the reduced modulus and proves the iteration.

The group acts on the right on the letters by the rack translations, since \(e_y^{-1}e_xe_y=e_{x\triangleright y}\) and self-distributivity give the same conjugation rule there. Its action kernel is central by that relation. The subgroup generated by \(d_x=e_xe_0^{-1}\) acts by translations in a cyclic group. It is Abelian, since modulo a central subgroup it is cyclic. Write it additively. The relations now give \(e_0^{-1}d_xe_0=d_{tx}\) and \(d_{tx+(1-t)y}=d_{tx}+d_{(1-t)y}\). Thus \(d_{u+h}=d_u+d_h\) for every \(h\in H\), yielding (15) as an upper presentation. Conversely the indicated action is invertible and the displayed \(d_x\) satisfy these relations and generate the summands. Substitution in the defining relations supplies the inverse homomorphism.

For clarity we give the orbit argument behind (16), following the ideas of [Etingof and Graña](https://arxiv.org/abs/math/0201290) and the splitting of [Litherland and Nelson](https://arxiv.org/abs/math/0106165). In reverse order (13) becomes \((\delta a)_x=(1-R_x^*)a-\delta a_x\) with \(R_x\) acting on all slots. Thus each \(R_x^*\) acts trivially on cohomology by insertion. Average a representative over the finite inner group. For an invariant cocycle every slice is closed, and its class is constant on each orbit by simultaneous invariance. Degree one simply records a function constant on each orbit. In higher degrees represent the slice classes inductively and uniquely by functions on orbit words, starting with constants in degree zero. The resulting list of representatives is invariant. Choose primitives of the slice differences and average the assembled cochain over the group. Its coboundary has slices equal to the negatives of these differences by the invariant form of (13). This proves surjectivity. An orbit function which is a boundary has an averaged primitive, so all its slices are boundaries, hence zero by induction. Dualizing the finite complexes proves the rack assertion.

In the usual right order the quotient by degeneracies has the natural section
\[
        s(x_1\cdots x_j)=x_1\otimes(x_2-x_1)\otimes\cdots
                                      \otimes(x_j-x_{j-1}).         \tag{18}
\]
It kills repeats, and every nonleading expanded term has a repeat at its first replacement. To check the chain identity use \(d(xy)=(dx)y+(-1)^j(1-R_y)x\) for a word \(x=wz\) of length \(j-1\) and letter \(y\). Inductively \(d s(xy)=s(dx)(y-z)+(-1)^j(R_z-R_y)s(x)\). In \(s((dx)y)\) the terms ending in \(z\) contribute the factor \(y-z\). The last face of \(x\) has the correction \((-1)^{j-1}(1-R_z)s(x)\), since \(R_z z=z\). Adding the final face of \(xy\) gives the same expression. Degrees one and two follow by expansion. Naturality makes the orbit isomorphism respect this summand. The trivial orbit quandle has zero differential, giving (16).

Finally the image of the next boundary lies in a direct summand, the kernel of the current boundary, because the latter has free quotient. Its torsion factors may therefore be read in the whole word lattice. Integer row and column operations leave the gcd of minors unchanged by multilinearity and invertibility. Euclidean division reduces any nonzero matrix to diagonal form with each entry dividing the next. Indeed choose a smallest attainable positive pivot, clear its row and column by division, and if a remaining entry is not divisible by it, add that row to the pivot row and divide again to contradict minimality. Induct on the remaining rectangle. The products of the first \(b\) entries are exactly \(\Delta_b\), proving (17). \(\square\)

**Involutive incidence homology.** There is a complementary formula to (16) for the second switch in (3). Let \(U\le C_m^V\) be the column group. In all positive degrees,
\[
 \dim_{\mathbb Q} H_j^{YB}(X,r_1)
   =\frac1{|U|}\sum_{u\in U}\bigl(m\,|\{x:u_x=0\}|\bigr)^j .       \tag{18a}
\]
In particular for a tight interval with \(\gcd(m,d)=1\) use \(U=C_m^N\), so the sum becomes
\(m^{-N}\sum_{h=0}^N\binom Nh(m-1)^{N-h}(mh)^j\).
Indeed a vector killed by the interval matrix must be invariant under shift by \(d\) by subtracting consecutive rows. Since \(\gcd(N,d)=1\) it is constant, then zero under the stated unit condition.

To prove (18a), use the coordinates (6). The right face deletes the indicated letter and the left face deletes it and translates all remaining colors by the column of its vertex. For earlier letters this translation is supplied by their crossings. For later letters it results from removal of a term in (6). Work over the complex numbers and use the Fourier basis separately in each vertex fiber, normalizing its constant vector to have augmentation one. Only constant letters survive deletion. Keep the ordered list of nonconstant letters fixed. If their product character on \(U\) is nontrivial, some column has eigenvalue \(\eta\ne1\) under this character. Prepending the constant letter of that vertex divided by \(\eta-1\) contracts this summand. Its first face is the identity and every remaining face cancels with insertion after deletion. Otherwise the differential is zero throughout that summand. Thus the rank counts invariants under diagonal translation. Averaging the trace of this action counts words fixed by each translation, proving (18a). For integral groups the same minors (17) apply with the two faces just calculated. For substitution, (5) describes the whole translation group by allowing all totals independently modulo \(m\). This gives a finite formula including the effect of cross terms.

**Operadic conventions.** There is no canonical extension of every base permutation to unequal fibers. A bijective lift carrying each fiber onto the next requires equal sizes on its cycles. For an arbitrary list of decorated children, the disjoint union of their shifts is always defined. Its lengths concatenate, and (7)–(9) give the group and integral homology for the resulting involutive solution, or the rack formula for the corresponding rack. For a lift along a cycle of length \(a\), compose the fiber bijections once around it. Each cycle of length \(b\) of this composite contributes a cycle of length \(ab\), since a return must complete a whole number of laps. This gives the replacement rule in the same formulas. For disjoint rack children with flip across distinct children the group is the direct product, since the mixed relations give precisely commutation. The rack identity holds since the other children act trivially, and the orbit counts add. This construction ignores external arcs. Equations (3)–(5) and (16)–(17) give the incidence-sensitive construction, including all mixed faces. These distinctions prevent assuming a Künneth formula for unspecified decorations.

## 4. Products in two group laws

A skew left brace consists of two groups on \(B\), with the same identity \(0\), and
\[
 a\circ b=a+\lambda_a b,\qquad
 \lambda_a\in\operatorname{Aut}(B,+),\qquad
 \lambda_{a\circ b}=\lambda_a\lambda_b .                            \tag{19}
\]
The notation \(+\) permits noncommutativity. Equivalently the elements \((a,\lambda_a)\) form a regular subgroup of the holomorph \((B,+)\rtimes\operatorname{Aut}(B,+)\). In fact the product there is \((a+\lambda_a b,\lambda_a\lambda_b)\) and evaluation at zero is bijective. Conversely a regular subgroup has exactly one element over each \(a\), giving (19). Transporting along any bijective group cocycle \(\pi(ab)=\pi(a)+\lambda_a\pi(b)\) gives exactly this description. Write \(\bar a\) for the circle inverse.

**Theorem 4 (transfer, closure and the bottom subgroup).** For a finite brace and \(S\subset B\setminus\{0\}\), the identity identifies the two right Cayley digraphs exactly when \(S\) is a union of \(\lambda(B)\)-orbits. Then all pointed walk counts, the game values and the defect \(\delta=|B|-1-q|S|\) agree. The switch
\[
       r(a,b)=(u,\bar u\circ a\circ b),\qquad u=\lambda_a b          \tag{20}
\]
preserves the product. For invariant generating \(S\) it restricts to a birack on \(S\) exactly when \(S\) is also a union of additive conjugacy classes. The restriction is involutive exactly when the additive group is Abelian. Its retraction identifies precisely the pairs with identical actions, computably by
\[
  x\sim y\quad\Longleftrightarrow\quad
      \lambda_x=\lambda_y\ \text{on }B,\quad -x+y\in Z(B,+).         \tag{21}
\]
In (21) both conditions are required.

Suppose \(S\ne\varnothing\) is invariant and \(q\)-free, \(q>2\), \(0\le\delta<q-2\). There is a common nested chain of subbraces from \(B\) down to \(K\) of order \(t\mid(1+\delta)\). In both laws consecutive quotients are cyclic, and in each law solvability is equivalent to solvability of its bottom group. At \(\delta=0\) both groups are solvable. With additive conjugacy invariance as well, **both groups are nilpotent at zero defect**. In general the simultaneous cyclic chain is central on the additive side when the mask is conjugacy invariant, down to the possible bottom remainder. The assertion that every positive defect below \(q-2\) forces solvability is false.

*Proof of transfer and the switch.* Cancelling \(a\) in the two rows gives exactly \(\lambda_a S=S\). Multiplication of a word has additive increments
\[
    s_1,\quad \lambda_{s_1}s_2,\quad \ldots,\quad
                 \lambda_{s_1\circ\cdots\circ s_{j-1}}s_j.          \tag{22}
\]
This triangular map is a bijection on \(S^j\) for invariant \(S\). Hence generation agrees, since in a finite group inverses are positive powers. For a right action on cosets \(H\backslash B\), the same word test replaces identity by the stabilizer of the initial coset. More precisely, for right steps \(Ha\mapsto Ha\circ s\) a closed word has product in \(\bar a\circ H\circ a\). Whenever the two partitions of \(B\) into cosets agree, the identified Cayley relations have identical projected simple graphs, including after erasing repeated arcs. Without a common partition a cocycle alone supplies no such identification.

On (22) an adjacent application of (20) is just \((u,v)\mapsto(v,-v+u+v)\), since the prefix acts by automorphisms and the product of the pair stays fixed. This proves (2) and bijectivity. Left actions are permutations. For fixed \(b\) and desired second output \(z\), put \(a=u\circ z\circ\bar b\). The equation \(a+u=u\circ z\) becomes \(\lambda_u^{-1}u=-(z\circ\bar b)+z\). The left side is \(-\bar u\), determining \(u\) uniquely. This proves right nondegeneracy. This is the brace switch of [Guarnieri and Vendramin](https://arxiv.org/abs/1511.03171).

Under (22), closure means stability under conjugations by members of \(S\), hence by the generated group by finiteness. A finite restriction of the bijections is again bijective. The square of the conjugation switch is identity exactly on commuting pairs. For (21), equal left actions extend from \(S\) by generation. Equal right actions imply
\(\lambda_{\lambda_b x}=\lambda_b\lambda_x\lambda_{R_x b}^{-1}=\lambda_{\lambda_b y}\).
The second output formula then shows that conjugation by \(\lambda_b x\) and by \(\lambda_b y\) agree on \(b\), or equivalently conjugation by \(x,y\) agrees on \(\lambda_b^{-1}b=-\bar b\). These elements run through \(S\), since they lie in \(S\) and the map is injective. Thus \(-x+y\) is central.

Conversely let \(y=x+c\) with \(c\) central and \(\lambda_y=\lambda_x\). Then \(h=\lambda_x^{-1}c\) is central and \(\lambda_h=1\). The subgroup \(J=Z(B,+)\cap\ker\lambda\) is \(\lambda\)-stable. Indeed for \(h\in J\), \(b\circ h=b+\lambda_b h=\lambda_b h+b\), and \(b\circ h\circ\bar b=\lambda_b h\) by (19), so this element lies in the kernel and is central additively. Thus \(c\in J\), and replacing \(x\) by \(y\) changes \(\lambda_b x\) by a member of \(J\), preserving its left action and its additive conjugation. Both output actions agree. This argument also shows that the quotient is the image of \(S\) in the quotient brace by \(J\). The subgroup is normal for both laws and its additive and circle cosets agree. Iterating (21) on the successive images gives an exact retractability test, including stabilization before a singleton. For example take the trivial skew brace on \(C_g\times S_3\) with mask \(\{1\}\times S_3\). It generates and is \(q\)-free by the first coordinate. Its six right actions are distinct since the center of \(S_3\) is trivial, so the restriction is irretractable. Replacing \(S_3\) by any nontrivial finite Abelian group gives a nonsingleton flip.

**The common chain.** We include the finite inverse argument of [Pillar 39, Theorem 1](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) to specify the invariance needed here. Write \(\Gamma U=U\cup O(U)\), \(b(U)=|\Gamma U|-|U|\). This is submodular by preservation of unions and inclusion for intersections. In a transitive \(q\)-free graph of degree \(d\), each ball increment through \(q\) is at least \(d\). For a proof, at \(x\) minimize \(b(U)\) over sets containing \(x\) and missing \(I(x)\). Their least minimizer \(K_x\) exists by intersections and has constant size by transitivity. If \(y\in K_x\cap O(x)\), then \(x\notin K_y\). If \(K_y\) missed \(I(x)\), union and intersection would be admissible at \(x,y\) respectively. Submodularity would force \(K_y\subseteq K_x\), impossible by equal sizes. Hence \(x\in\partial K_y=\Gamma K_y\setminus K_y\). At each \(y\) these incoming marked arcs and the outgoing arcs leaving \(K_y\) give distinct boundary points by orientation. Incoming and outgoing marked counts agree by transitivity and double counting, proving \(b(K_y)\ge d\). Balls of radii \(0,\ldots,q-1\) are admissible.

We prove by induction that a transitive graph in the stated small-defect range is a tower of tight intervals over \(I(qr+c,r)[E_t]\), \(ct=1+\delta\), where \(E_t\) is independent. The blocks can be taken invariant under the full automorphism group, acting by rotations on each interval within its stabilizer. A terminal strong component is transitive under its stabilizer and has order at least \(1+qd\) by the preceding argument. Transitivity and \(n<2(1+qd)\) give a single component. Degree one gives the assertion directly.

Minimize \(b(U)\) on nonempty sets with nonempty exterior \(V\setminus\Gamma U\), obtaining \(\kappa\le d\). Reversal gives the same minimum, since the exterior has reverse boundary contained in the original boundary and reverse exterior containing \(U\). This also holds with both shores required to have at least two points. Either orientation may be used, since negating all cyclic coordinates reverses the final tower.

If \(\kappa<d\), choose a smallest minimizer over both orientations, forward after reversal, of size \(h>1\). Then \(2h+\kappa\le n\). Intersecting translates have expanded union of size at most \(2h+\kappa-1\), since a nonempty intersection expands by at least \(\kappa\). Submodularity and minimality force them equal. The translates form blocks. By counting incidences with their boundaries, \(\kappa/h=k\) is integral. Internal degree \(a\) satisfies \(qa+1\le h\) by transitivity on the block. Each vertex misses \(e=kh-d+a\) of its block's external targets, with \(0\le e<a\). Since \(h\mid n\),
\[
              h\mid q(a-e)+1+\delta,\qquad
              0<q(a-e)+1+\delta\le h+\delta<2h.                    \tag{23}
\]
Thus \(qe\le\delta\) and \(e=0\). Nonempty joins give a transitive quotient of order \(qk+1\), degree at least \(k\). Every quotient cycle lifts since all tails in each block have the same external heads. The ball bound forces degree \(k\) and complete joins. The quotient is tight, and the block has defect \(\delta\). Apply induction to both.

If \(\kappa=d\) and \(d\ge2\), among the increments from radii \(1,\ldots,q-2\) one is exactly \(d\) since the total excess is at most \(\delta\). The corresponding ball \(F_j(x)\) has exterior containing \(I(x)\). Both shores have size at least two. Take a smallest minimizer with both shores this large over both orientations, of size \(b\). Ball sizes agree under reversal by counting pairs at distance at most \(j\), so \(b\le n-|F_j(x)|-d\) in the chosen orientation. If \(b\ge3\), deleting any point leaves the expanded set unchanged, since otherwise it gives a smaller minimizer with both shores large. Hence every point has an internal predecessor. Choose an internal arc \(u\to v\) in the minimizer \(U\). Then \(U\cap F_j(u)\) has at least two points and the expanded union has at most \(b+|F_j(u)|+d-2\le n-2\) points. Submodularity forces the intersection to minimize, giving \(U\subseteq F_j(u)\), contrary to an internal predecessor of \(u\).

Thus there is a minimizing pair. A nonadjacent such pair has equal open rows. Partition by equal rows, with common class size \(t>1\). Classes are independent and quotient cycles lift as before. If quotient degree is \(l\), then \(tl\ge d\) and \(1+\delta\ge t+q(tl-d)\). Hence \(tl=d\), the joins are complete, and induction applies to the quotient with defect \((1+\delta)/t-1\). Combine independent bottom layers by multiplication. Otherwise mark every arc \(u\to v\) with \(O(u)\subseteq\Gamma\{v\}\), exactly the adjacent minimizing pairs in their forward direction. Two marked successors would point to each other. Transitivity gives one marked predecessor and successor at every point. On each marked cycle external rows increase by inclusion and so agree. If a cycle is proper its size is at most \(n/2\) and its boundary at most \(d-1\), contradicting \(\kappa=d\). In the resulting cyclic order every offset \(i>1\) forces \(i-1\) in the next row, and transitivity acts by rotations. This gives the interval. All block systems used were invariant, and further partitions within a block transport consistently by its stabilizer. This completes the induction.

Use this tower for the common graph in (19). For each law the block through zero is a subgroup because left translations preserve the partition. Inside its parent the next block is the kernel of the rotation action on children, which is transitive cyclic. Thus the two normal chains have identical sets. Every \(\lambda_a\) fixes zero and is a graph automorphism, hence preserves the chain and acts trivially on every cyclic factor. Solvability passes up and down the chain since commutators descend at least one level in an Abelian quotient.

If the generating mask is invariant under additive conjugation, all additive inner automorphisms also fix the chain and act trivially on its factors. At zero defect this is a central series for \(A=(B,+)\). To see nilpotence also for the circle group, let \(U=\lambda(B)\). A group of automorphisms acting trivially on each factor of such a central series is nilpotent. Induct on the number \(s\) of factors, with last nonzero term \(C\). The kernel of the action on \(A/C\) consists of maps \(x\mapsto x+\phi(x)\), with \(\phi:A/C\to C\) a homomorphism, since \(C\) is central and fixed pointwise. Composition adds the homomorphisms. Conjugation acts by precomposition with the inverse action. Taking differences under this action moves the subgroup on which \(\phi\) vanishes one term up the chain, because \(u^{-1}x-x\) lies one term lower. Thus repeated commutators with \(U\) kill the kernel. The image is nilpotent by induction. Finally \(A\rtimes U\) has nilpotent quotient \(U\) and its commutators with \(A\) descend the given series. It is nilpotent, as is its regular circle subgroup. \(\square\)


**Limits and extensions.** The following examples give exact boundaries of the transfer assertions.

* Let \(B=C_g\times A_5\) have identical laws and \(S=\{1\}\times A_5\). It generates, is invariant even under conjugation, and gives \(C_g[E_{60}]\) with \(\delta=59\), below \(q-2\) whenever \(q\ge62\). The bottom group is perfect. Indeed the product of \((12)(45)\) and \((23)(45)\) is a 3-cycle, so their commutator is its square. Conjugates in \(A_5\) give all 3-cycles, since parity can be corrected on the two unused letters. These generate all even permutations by pairing transpositions, splitting a disjoint pair as \((ab)(bc)(bc)(cd)\) after relabeling. This explains why the zero-defect conclusion in Pillar 39 cannot be extended without controlling the bottom group.
* Even tightness and \(\lambda\)-invariance alone allow a nonnilpotent group for every \(q\). Set \(r=qg,\ m=1+r+\cdots+r^{g-1}\). Then \(m\equiv1\bmod q,\ r^g\equiv1\bmod m,\ \gcd(r-1,m)=\gcd(r-1,g)=1\). Take the group \(C_m\rtimes C_g\) with action by \(r\), both laws identical. Use the full coset over \(1\) and the prefix of length \((m-1)/q\) inside \(C_m\). The graph is \(C_g[I(m,(m-1)/q)]\) in coset coordinates, so it is tight. Commutation with the outer generator maps the cyclic kernel onto itself by the unit \(r-1\), excluding nilpotence. The inner prefix cannot be conjugation invariant. Otherwise multiplication by \(r\) would fix zero and preserve its interval graph, contradicting the intrinsic successor in §2.
* For a tight brace with nontrivial action use \(C_g^3\) additively and
\((i,a,b)\circ(j,c,d)=(i+j,a+c,b+d+ic)\). The mask with first nonzero coordinate \(1\) is stable under the shear \((j,c,d)\mapsto(j,c,d+ic)\). It gives the tight tower of three \(g\)-cycles, and (20) is involutive. Its first retraction records exactly \(i\), and the next is a point. Thus level two occurs at equality.
* For arbitrary braces \(Q,P\) and an action \(\alpha:Q^\circ\to\operatorname{Aut}_{\rm brace}(P)\), take direct addition and
\[
  (x,a)\circ(y,b)=(x\circ y,a\circ\alpha_x b),\qquad
  \lambda_{(x,a)}(y,b)=(\lambda_x y,\lambda_a\alpha_x b).           \tag{24}
\]
The action conjugates \(\lambda_b\) to \(\lambda_{\alpha_x b}\), proving (19). For masks \(T,U\) take \((T\times P)\cup(\{0\}\times U)\). External joins are complete, and the fiber at \(x\) uses steps \(\alpha_x U\), identified with \(U\) by \(\alpha_x^{-1}\). This is exactly the lexicographic substitution. Its defect is \(|P|\delta_Q+\delta_P\), by counting steps. Invariance is equivalent to invariance of \(T,U\) under their own lambda groups and of \(U\) under \(\alpha\), by putting either acting coordinate equal to zero. Additive conjugacy stability is componentwise. Taking \(P=P_0^{Q^\circ}\) and permuting coordinates by the regular action gives the wreath version. Arbitrary heterogeneous substitutions need not carry any regular group action, as unequal vertex degrees already preclude a Cayley realization.

## 5. Switches on paths and positive return braids

**Theorem 5 (path rigidity and the full twist).** A bijective switch on two-step paths preserving both endpoints is given by permutations \(s_{xz}\) of \(O(x)\cap I(z)\) changing the middle vertex. It is a nondegenerate braided quiver precisely under the following tests.

1. For fixed \(x\to y\), \(z\mapsto s_{xz}(y)\) bijects \(O(y)\) onto \(O(x)\). For fixed \(y\to z\), \(x\mapsto s_{xz}(y)\) bijects \(I(y)\) onto \(I(z)\).
2. On every path \(x,y,z,w\), put \(a=s_{xz}(y),\ b=s_{aw}(z),\ c=s_{yw}(z),\ d=s_{xc}(y)\). Then
\[
                     s_{xb}(a)=d,\qquad b=s_{dw}(c).              \tag{25}
\]

On a strong graph both degrees must be constant. On every \(I(qd+1,d)\) the **only** nondegenerate endpoint switch is the exchange of increments. Its positive step monoid is \(\mathbb N^d\), with group \(\mathbb Z^d\). Its path quotient maps onto the category \(C_q(D)\) of [Pillar 20](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) by integer advance.

For the return model with one strand per visit, a nonempty closed walk uses \(k\ge g\) strands. A positive braid with transitive strand permutation requires at least \(k-1\) crossings. A pure positive braid crossing every pair requires at least \(k(k-1)\). All three bounds are sharp. With the switch on the free Laurent module
\[
 \mathcal R(e_x\otimes e_y)=u^{A_{xy}}e_y\otimes e_x,\qquad
 Z_{\rm YB}(D;u)=\sum_{k\ge1} u^k
   \sum_{\substack{x_1,\ldots,x_k\\x_i\to x_{i+1}\ {\rm cyclically}}}
                     u^{\sum_{i,j}A_{x_i x_j}},                   \tag{26}
\]
the inner polynomial is the diagonal sum of the full twist over rooted directed walks. To separate length from energy one may replace the outer \(u^k\) by \(z^k\). The following formulas evaluate it exactly.

* On \(I(N,d)\) the inner polynomial is
\[
 N\sum_{\substack{a\in[1,d]^k\\N\mid\sum_i a_i}}
 u^{\sum_{i,j}[(p_j-p_i)\bmod N\in[1,d]]},\qquad
                         p_i=\sum_{h<i}a_h.                        \tag{27}
\]
At the first possible length \(g\) its value at \(u=1\) is \(N\binom{d+q-1}{q}\).
* On \(B[H_i]\) sum over cyclic index words \(b\) of length \(k\) whose consecutive letters agree or follow a base arc. For \(P_i=\{h:b_h=i\}\) define \(Z(H_i;P_i)\) by summing \(u^{\sum_{a,b\in P_i} A^{H_i}_{x_ax_b}}\) over assignments on \(P_i\), requiring child arcs only when two positions of \(P_i\) are consecutive in the original cyclic word. Empty factors are one. The inner polynomial is
\[
                \sum_b u^{\sum_{a,h} A^B_{b_a b_h}}
                                      \prod_i Z(H_i;P_i).          \tag{28}
\]

*Proof.* Writing out the two triples of middle replacements gives (25), and the first test is precisely local left and right nondegeneracy. Degree equalities propagate along arcs. On the interval choose a uniform starting vertex and independent uniform increments \(a,b\) in \([1,d]\). Let \(c,e\) be the switched increments. The sum is preserved as an integer since \(2d<N\). The pair \(c,e\) is uniform by bijectivity. Moreover \(a,c\) are independent by the first local test, and \(b,e\) are independent by the other test, conditioning on the second arc, whose tail is uniform independently of \(a,b\). Thus
\[
 \operatorname{Cov}(b,c)=\operatorname{Cov}(b,a+b-e)=
               \operatorname{Var}(b),\qquad \mathbb E(b-c)^2=0.     \tag{29}
\]
All inputs occur with positive mass, so \(c=b,e=a\) everywhere. The exchange works and satisfies (2). Its monoid is the free commutative monoid by sorting, a Garside monoid with the binary divisors of the all-ones vector.

For any such quiver switch the quotient by adjacent switches maps to \(C_q\), since parallel two-step words agree there. A representation of the path quotient descends exactly if it identifies all parallel two-step words and all bypasses of lengths \(2,\ldots,q\) with their shortcuts, the defining relations of that category. On the interval those relations preserve advance since sums are at most \(qd<N\). Splitting \(s>1\) into \(1,s-1\) reduces every word to its unit word. Hence a multiset \(\nu\) maps to \(\sum_s s\nu_s\) with the given source. This quotient loses the multiset as soon as \(d>1\). A positive Artin-monoid valued functor must respect the same tests. In particular constant unit generator length cannot respect a shortcut, whereas powers of a fixed generator with exponent the advance do. In a group-valued ordered cover the product-preserving switch (20) acts on words of admissible labels whenever the switched steps lift. For example in the integer Heisenberg group with the shear law of §4, lexicographic order on \((i,a,b)\) is left invariant by the multiplication formula. Conjugation changes only the last coordinate. The positive cone is conjugation stable, so the Hurwitz switch respects products there. On a specified graph actual liftability and the two descent tests remain necessary.

At least \(k-1\) transpositions are needed to connect \(k\) indices. In a pure braid each pair changes relative order an even number of times. The word \(\sigma_1\cdots\sigma_{k-1}\) and its \(k\)-th power realize the two minima, and a directed \(g\)-cycle realizes the girth bound. These are bounds for the specified encoding. Without a strand or crossing condition even the identity braid is allowed. In (26) both braid words multiply by the same three pair factors. During the full twist each ordered pair crosses once, proving the exponent. Summing from each possible starting vertex proves (27). At length \(g\) the sum must be \(N\) since \(gd<2N\). The deficits \(d-a_i\) sum to \(d-1\), giving the binomial count by separators. Finally split the exponent into terms from different fibers and equal fibers. Only the latter retain free choices after specifying \(b\), giving (28). \(\square\)

Compare the directed cycle on \(6g\) vertices and the Cayley graph on \(C_g\times S_3\) in §4. Any abstract solution on the vertex colors of one transfers by a bijection to the other. Yet on the Cayley graph the Hurwitz switch on steps is noninvolutive and passes both local tests, since the two arc alphabets at every point identify with the same normal mask. The bare directed cycle gives a useful warning. Its endpoint switch is forced on every two-step path, although it admits all the cyclic color switches of §2. Neither the existence of color solutions nor their retraction level decides the existence of a noninvolutive path switch.

## 6. A product test at individual targets

**Theorem 6 (local brace products and exact slack).** Fix a finite skew brace \(B\) of order \(L\) and any labeling \(\pi:B\to V\), allowing omissions and repetitions. Put \(F_y=\pi^{-1}(y)\), \(E_y=\pi^{-1}(I(y))\). At each target choose \(a_y\in F_y\) if possible, and otherwise any \(a_y\in B\). In the circle group set
\[
 S_y=\bar a_y\circ E_y,\quad T_y=\{0\}\cup(\bar a_y\circ F_y),\quad
 P_j(y)=(\{0\}\cup S_y)^j .\tag{29a}
\]
If \(S_y^j\cap T_y=\varnothing\) for every \(1\le j\le q\) and every \(y\), then \(v_q(D)\le1\). In fact the pushforward \(p\) of the uniform law satisfies
\[
 \begin{aligned}
 L(1-(M^\top p)_y)
 &=|B\setminus(P_q(y)\cup T_y)|+[F_y=\varnothing]\\
 &\quad+\sum_{j=1}^q\bigl(|P_j(y)|-|P_{j-1}(y)|-|S_y|\bigr).
 \end{aligned}                                                       \tag{30}
\]
Every term is nonnegative. The test uses no common Cayley mask, regularity of the graph, or transitivity of its vertices. If \(S_y\) is lambda invariant, positive circle products may be replaced by additive sums of the same mask in the test.

Call the zero-defect columns of (30) \(J\). Then \(v_q=1\) exactly when some probability \(w\) supported on \(J\) has \((Mw)_x=1\) on \(\pi(B)\) and \((Mw)_x\ge1\) elsewhere. In particular equality requires tiling by the target fiber and the successive new product layers of size \(|E_y|\) at every used target. If \(\pi\) is onto there is just one candidate \(w=M^{-1}\mathbf1\).

*Proof.* We include the unique-product bound underlying (30), in the form of the [Scherk–Kemperman argument](https://arxiv.org/abs/math/0603469). Use multiplicative notation with identity \(1\). If \(1\in U\cap W\) and \(U\cap W^{-1}=\{1\}\), then \(|UW|\ge|U|+|W|-1\). Among such pairs with product contained in the original product maximize first the sum of sizes, then the first size. If \(x\ne1\) lies in both sets, consider
\[
        (U\cup Ux,W\cap x^{-1}W),\qquad
        (U\cap Ux^{-1},W\cup xW).                                 \tag{31}
\]
Both products stay inside \(UW\), both pairs contain \(1\), and an extra expression \(uxw=1\) would in the first pair force \(u=xw=1\), impossible since \(x\in U,w\in W\). In the second it would force \(ux=w=1\), likewise impossible. The two changes of size sum are opposite by inclusion-exclusion. On a tie the first size increases in the first pair since \(Ux=U\) would imply \(x^{-1}\in U\). Thus the maximizing sets intersect only at \(1\), and their union lies in their product. This proves the bound.

Apply it to \(P_{j-1},\{0\}\cup S_y\) in circle notation. Any second expression for zero gives a forbidden product after deleting identities. Hence each gain is at least \(|S_y|\). Since \(P_q\cap T_y=\{0\}\), counting the union and telescoping gives (30). The equality assertion is exactly the averaging criterion of §1. The determinant of \(M\) is \(1\bmod q\), hence nonzero. Equation (22) proves the last transfer assertion. \(\square\)

The full diagonal fiber in this criterion matters. Testing only avoidance of zero controls \(1+q|E_y|\). Repeated labels require \(|F_y|+q|E_y|\), which explains the additional forbidden elements. The proof works in either group separately. The choice of law will be decisive in §8.

## 7. A trace bound from positive rack crossings

Let \(X\) be a finite rack, \(\pi:X\to V\) a labeling and \(\mu\) a probability invariant under all right translations, for example the uniform law on one orbit. Crossing a moving color under fixed successive probes \(a_1,\ldots,a_l\) implements \(R_{a_l}\cdots R_{a_1}\) by positive generators. Each inverse is a nonnegative power on a finite set. Write \(D_y\) for the diagonal matrix with entries \(f_y(x)=[\pi(x)=y]+q[\pi(x)\to y]\).

**Theorem 7 (target-dependent trace bound).** For each \(y\) choose \(k\ge1\) probe words inducing permutations \(U_{j,y}\) on \(X\). Suppose on the support of \(\mu\)
\[
              \sum_{j=1}^k U_{j,y}^{-1}D_y U_{j,y}\ \le C I          \tag{32}
\]
in diagonal order. Then \(v_q(D)\le C/k\), giving weighted CH whenever \(C\le k\). Equality holds exactly if there is a probability \(w\) supported on the columns where (32) is equality at **every** point of the support, with score \(C/k\) on \(\pi(\operatorname{supp}\mu)\) and at least \(C/k\) outside.

A second sufficient condition for \(v_q\le1\), using only the support of \(\mu\), is that the \(q\) powers \(0,\ldots,q-1\) of one inner permutation per target send \(\pi^{-1}I(y)\) to disjoint sets missing \(\pi^{-1}(y)\). This condition has a converse if one permits an arbitrary finite auxiliary quandle and any rational dual law of load at most one. Thus the content of a prescribed quandle criterion lies in the restrictions on the representation and its probes.

*Proof.* The trace against \(\operatorname{diag}(\mu)\) is invariant under these conjugations. Applied to (32) it gives \(k(M^\top\pi_*\mu)_y\le C\). A positive average can reach its upper bound only with equality at every charged point, proving the rigidity statement. For the second condition, invariance and disjointness give \(q\mu(\pi^{-1}I(y))+\mu(\pi^{-1}(y))\le1\). If the chosen permutation fixes the target fiber setwise, inverse powers also give (32) with \(C=k=q\). Without that condition a predecessor contribution and a displaced diagonal can coincide, so the mass argument is needed.

Conversely, clear denominators of the stated row law to label a finite uniform set \(P\). For each \(y\), make \(q\) disjoint copies of its predecessor set in the complement of the target fiber, taking the original as the first. The load bound gives space. Cycle corresponding points and fix all remaining points, obtaining \(\tau_y\). On \(X=P\sqcup\operatorname{Sym}(P)\) let the group act naturally on \(P\) and by conjugation on itself. Put \(d(x)=1\) on \(P\), \(d(x)=x\) on the group, and \(x\triangleright a=d(a)x\) using this action. Equivariance of \(d\) gives the rack identity, and \(d(a)\) fixes \(a\). This quandle realizes all the \(\tau_y\) with the invariant law on \(P\). Extend the labeling arbitrarily off \(P\) and read the spacing condition there on the charged orbit only. \(\square\)

## 8. Two families of strong primes

A module is a vertex set on which every exterior vertex has constant outgoing and constant incoming incidence. Prime means that proper modules have size at most one. We compare to specific earlier criteria. The rank-one criterion is [Pillar 32, §6.1, (23)](../astra_datg32_derived_directed_sheaves_and_categorified_allq/report.md), including its optional weak labels. For the reversible comparison we use [Pillar 41, §8.3](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md), the row law proportional to the unit-cost vertex quadratic cycle-modulus optimizer after symmetrization. We also test the one- and two-orbit hypotheses of [Pillar 39](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) and positive ordered labels of [Pillar 20](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md). These comparisons concern the named certificates alone.

**Theorem 8 (strict separations).** For every cutoff the following graphs are strong, prime, \(q\)-free and nonnormal. Each has at least three indegrees, fails the reversible row law, admits no positive ordered labeling and fails the rank-one test even with weak ordered labels.

1. For \(m=g\) or \(g^2\) there is a graph on \(2gm+1\) vertices with
\[
                    v_q=\frac{qm+g}{gm}.                           \tag{33}
\]
Theorem 6 works in a non-Abelian circle group. For the same labeling every admissible choice of centers fails in the additive group, and no Abelian quotient of the circle group preserves the product test.
2. On \(5g^2+(g-1)(2g+4)\) vertices Theorem 7 gives exactly \(q/g\) using two directions in a connected Alexander quandle. On the given row labeling even \(g\) arbitrary common permutations independent of the target cannot give (32) with \(C=q\).

*Construction and proof for (33).* Indices \(i\) are cyclic modulo \(g\). In layer \(H_i\) take a directed old cycle \(B_i\) of length \(m\) and a private cycle \(P_i\) of length \(m+[i=0]\), both numbered from zero. Add the following arcs, writing \(r_i\) for the last old vertex and \(p_i\) for private vertex zero.

* All of \(P_i\) send to old vertices zero and one in \(B_i\). Add \(r_i\to P_i(1)\).
* All of \(H_i\) send to all of \(B_{i+1}\). Add \(r_i\to p_{i+1}\).

Each layer is strong. A return changing layers needs at least \(g\) crossings. Any internal mixed cycle uses the exit from \(r_i\), an entrance to the old cycle, and at least \(m-2\) old steps back to \(r_i\). Hence its length is at least \(m\). The pure cycles have length at least \(g\).

The uniform column law on the old vertices has score \((qm+g)/(gm)\) there and \(q(m+2)/(gm)\) on private rows, at least the old score. For the row proof take
\[
 \begin{aligned}
 B&= C_{2g}\times C_g\times C_g,\\
 (i,a,b)+(j,c,d)&=(i+(-1)^i j,a+c,b+d),\\
 (i,a,b)\circ(j,c,d)&=(i+j,a+c,b+d+ic),\\
 \lambda_{(i,a,b)}(j,c,d)&=((-1)^i j,c,d+ic).                      \tag{34}
 \end{aligned}
\]
The first-coordinate group for addition is dihedral. Even residues are rotations and odd residues are reflections. Parity is additive under it, giving associativity, with inverse first coordinate \((-1)^{i+1}i\). The circle law is associative by bilinearity and reduction modulo \(g\). The last maps preserve addition, compose under the circle law, and give (19). Label \((i,a,b)\) by \(B_{i\bmod g}(b)\) for \(m=g\), by \(B_{i\bmod g}(ga+b)\) for \(m=g^2\), choosing standard representatives. With \(L=2g^3\), every old fiber has size \(L/(gm)\).

For an old target, choose any point of its fiber as center. The preceding layer gives all steps of first coordinate \(-1\bmod g\). The internal predecessor gives first coordinate zero modulo \(g\). For \(m=g\) its last coordinate after left translation by the inverse center \((i,a,b)^{-1}_\circ\) is
\(-1-i(c-a)\), where \(c\) is the predecessor's second coordinate. On the subgroup with first coordinate zero modulo \(g\), the functional \((j,e,f)\mapsto f+ie\bmod g\) is additive. It takes value \(-1\) on all internal steps and zero on the translated target fiber. For \(m=g^2\) the same functional works when \(b>0\). When \(b=0\), use the second coordinate, also \(-1\) on every internal step and zero on the target. A product of at most \(q\) letters using an external letter has nonzero first coordinate modulo \(g\). A product using only internal letters is excluded by the indicated functional. A private target has at most one old predecessor. If present choose as center a lift of that predecessor with its last coordinate increased by one. The same functional argument applies, including arbitrary second-coordinate lifts in the smaller model. With no old predecessor there is nothing to check.

This proves (30). More precisely an old column has \(m+1\) old predecessors and its diagonal, so its load is (33), whereas a private column has load at most \(q/(gm)\). The column law proves sharpness. When \(m=g\) every old target tiles as in Theorem 6. When \(m=g^2\) the value is \(1-1/g+1/g^2\).

In the additive group every old center has a preceding-layer lift with the same last two coordinates and first coordinate \(i-1\bmod 2g\). Its relative step is a reflection of order two. Thus the test fails at every old column. In the circle group the commutator \(f e f^{-1}e^{-1}\) for \(e=(1,0,0),f=(0,1,0)\) is \((0,0,-1)\). This step is in the internal mask at every old target with \(b>0\), independently of the lift. Every Abelian quotient therefore sends a required step to the identity. This is an obstruction to descent of this particular labeling, without claiming that all possible Abelian proofs fail.

For primeness, a proper nonsingleton subset of a directed cycle is distinguished by an exterior predecessor. Intersect a module with the old graph \(C_g[C_m]\). It is a module there. If it meets several old cycles, their indices form a module of \(C_g\), hence all indices. Any omitted old vertex then distinguishes the preceding and following cycles. Thus the old part is empty, a singleton, a full block or the entire old graph. In the last case every private vertex must join it by nonuniform incidence. A single full old block forces \(p_{i+1}\) by its exceptional predecessor, and this marker sends to \(B_{i+2}\), unlike the block. With just one old vertex \(v\in B_i\), a private companion cannot match its incoming profile on \(B_{i-1}\). At most two old vertices in the whole graph send to that companion, whereas \(m\ge3\) old predecessors are required. A purely private module lies in a single layer by the distinct old out-profiles, and its whole cycle is distinguished by the unique exceptional entrance from the preceding layer. This proves primeness.

*Second construction.* Each \(H_i\) is now a single directed cycle, of length \(5g^2\) for \(i=0\), \(2g+4\) otherwise. The first two vertices form \(B_i\), with first vertex \(r_i\). Then come \(q\) intervening vertices, then \(g\) charged vertices \(x_{i,0},\ldots,x_{i,g-1}\), then a gap vertex. The last vertex is \(p_i\). In layer zero put distinct \(z_{a,b}\), \((a,b)\in C_g^2\), immediately after the gap in lexicographic order, filling unused positions with ordinary vertices. There is always a gap before \(p_i\). Keep all joins \(H_i\to B_{i+1}\) and \(r_i\to p_{i+1}\). Add just
\[
            x_{i,j}\to z_{a,b}\quad\text{if }i\ne0,\quad j=ai+b
                                              \pmod g.             \tag{35}
\]
The layers are strong and cycle through the joins. Without (35) freeness follows by counting crossings. Between an arrival at a \(z\) and the next charged tail of an extra arc a walk must pass the \(q\) intervening vertices of its destination layer. Indeed it must leave layer zero, and every entrance to a nonzero layer is at one of its first two or its last vertex. Thus no short return uses (35).

A module meets each layer in an empty set, a singleton or the whole cycle. A full layer forces \(p_{i+1}\) by the exceptional entrance. Its rim predecessor points to it and to no member of \(H_i\), forcing a second member in \(H_{i+1}\), and so all layers. If the intersections are singletons at two different layers, each exterior rim predecessor must point to the other singleton. Ordinary crossings would require the two layers to succeed each other, impossible. If one crossing is extra, the other singleton is \(z\) and the first is a rim successor of a charged vertex in a nonzero layer, neither old nor last. The predecessor of \(z\) cannot send to it. This proves primeness.

Use \(X=C_g^2\) with \(\pi(i,j)=x_{i,j}\) and
\[
            R_a x=T x+(I-T)a,\qquad T(i,j)=(-j,i+j).               \tag{36}
\]
Both \(T\) and \(I-T\) have determinant one. Expansion gives the rack identity, and \(R_aR_0^{-1}\) realizes any translation by \((I-T)a\). The quandle is connected. In (32) use the \(g\) successive powers starting at zero of translation by \((1,0)\) for ordinary columns and by \((0,1)\) for the \(z\)'s. Every old column has charged predecessors exactly in the preceding layer. For other ordinary columns a charged predecessor and a charged diagonal, if both present, lie in different second coordinates in the same layer. Thus each first-direction line has load at most \(q\). For a \(z\) each second-direction line contains at most one predecessor by (35), the preceding gap prevents an additional charged rim predecessor, and there is no charged diagonal. This proves (32). The uniform column law on all \(2g\) old vertices attains at least \(q/g\) by the joins, proving equality.

If \(g\) common transports existed, fix one input. Its \(g\) transported points would meet each first-coordinate layer at most once by the old columns. Thus they would include \((1,j),(2,k)\) for some \(j,k\). Both hit \(z_{k-j,\,2j-k}\), contradicting (32). The argument uses only subtraction, including at composite moduli. It concerns the specified labeling and threshold.

*Common separations.* In the first construction private indegrees one and two occur and an old vertex has indegree at least \(3m+1\) at one of the two private entrance heads. Thus \(1+q\max d^->2gm+1\). In the second, indegrees one, two and at least \(5g^2+1\) occur, and \(1+q(5g^2+1)>5g^2+(g-1)(2g+4)\). In both, a private vertex of indegree one has several exits, so the diagonals of \(AA^\top\) and \(A^\top A\) differ. Three indegrees exclude every action with at most two vertex orbits, in particular Abelian two-orbit actions. After symmetrization the rim cycles cover the vertices disjointly. A nonnegative vertex density meeting every cycle with total at least one must have average at least \(1/2\) on each rim by summing the digon constraints. The constant \(1/2\) is feasible and uniquely minimizes the sum of squares by strict convexity. Its uniform row law fails by the two strict degree inequalities.

We spell out the rank-one obstruction because irreducibility of the graph alone does not prove it. At rank one the earlier test requires a cyclic list of nonempty sets with complete joins \(U\to V'\) between consecutive sets. Labels in a left partially ordered group are at least identity and multiply along triangle shortcuts. For a chosen \(x\in U,y\in V'\), an outside head \(z\in O(x)\setminus(U\cup V')\) is forbidden if its label from \(x\) is larger than that to \(y\), or is equal and \(y\) has an identity-labeled exit. These are necessary conditions since all rank-one simplex images coincide. There are no sinks.

In either graph every internal arc lies on an internal directed cycle. Cone that cycle to any fixed old vertex of the next layer. Triangle relations identify one exit with the lap times that exit. Cancellation gives identity for the lap, so monotonicity of successive products forces each factor to be identity. This excludes strictly positive ordered labels, including real additive ones. All ordinary crossings from a fixed tail to \(B_{i+1}\) are tied by the internal path through those vertices. The exceptional crossing is tied by \(p_{i+1}\to B_{i+1}(0)\). Every head has a neutral exit.

If any selected arc is internal to \(H_i\), none of \(B_{i+1}\) can be in \(U\), since they would have to send to its head. In the second construction these old tails have no extra arcs. All of \(B_{i+1}\) are therefore forced into \(V'\). Their common out-set is exactly \(B_{i+2}\), missed by the internal head, leaving no possible next set. Thus no selected arc is internal. If a selected arc is ordinary or exceptional, \(B_{i+1}\) again cannot meet \(U\), since that would give a selected internal arc. The ties force all of \(B_{i+1}\) into \(V'\). Old vertices there have only ordinary and exceptional crossings. The following set must contain \(B_{i+2}\) and by the tie at \(r_{i+1}\) also \(p_{i+2}\), which the other old tails miss. Finally extra crossings alone cannot continue since their heads are never charged tails. This excludes every cyclic list, including repetitions. \(\square\)

## 9. Blindness and recovery

**Theorem 9 (one directed entry).** For every \(q\), let \(N=2q+1\), \(D=I(N,2)\), and \(D'=D\setminus\{0\to2\}\). Both graphs are strong and \(q\)-free. On the incidence quandle (3) with \(m=3\) they have the same structure group, permutation group, diagonals, level, and all rational rack, quandle and Yang–Baxter homology groups. In fact the permutation groups agree as labeled subgroups of \(\operatorname{Sym}(X)\). The unit shifts of the two graphs agree, hence all cyclic solution data in §§2–3, including integral homology, agree. Nevertheless
\[
                      v_q(D)=1,\qquad v_q(D')<1.                   \tag{37}
\]
Given the named vertex fibers, retaining the displacement of color zero under the right translation of color zero for each ordered pair recovers \(v_q\). No proper fixed sublist of these off-diagonal entries suffices on all labeled graphs of this order, even with the abstract incidence invariants just listed. This minimality concerns coordinate deletion. It makes no claim about general encodings.

*Proof.* The unit cycle remains, and a short return is impossible by the increment bound. The arc counts differ. The unit shift is still intrinsic by the inclusion test of §2. Each row retains step one, whose head sends to the second successor if needed, and no second successor reaches the first. The two adjacency matrices are invertible modulo three. Indeed the equations for the full kernel are \(z_{i+1}+z_{i+2}=0\), forcing alternation on an odd cycle and hence zero. The cut kernel has \(z_1=0\) and all the other consecutive equations, again forcing zero. Theorem 1 gives the same full translation group \(C_3^N\) and structure group \(\mathbb Z^N\). Both have level two. Theorem 3 gives ranks \(N^j,N(N-1)^{j-1},N^j\) in the stated order. Equation (18a) also gives identical rational homology for the involutive incidence solutions. At the level of the whole incidence quandle the right translations still remember their assignment to the vertices.

The full graph has all row and column sums of \(M\) equal to \(N\), proving equality. If any probability \(w\) had \(M'w\ge\mathbf1\), then \(Mw\ge\mathbf1\) and summing would force equality everywhere. The determinant congruence of §6 gives invertibility and forces the uniform law, which fails at the cut tail. Compactness gives strict slack. The displacement in (3) is precisely \(A_{xy}\). If a coordinate is missing, relabel the two graphs so the deleted arc occupies it. All retained entries and the stated abstract data coincide. \(\square\)

For a second comparison use \(D\) and the bare unit cycle on the same vertices. The latter has value \(g/N\) by uniform strategies. Both can use the identical trivial cyclic brace, and identical regular representations of both group laws. A common unmarked brace therefore loses the threshold. A **marked** Cayley adjacency spectrum contains its degree as the spectral radius (constant eigenvector and the maximum-coordinate bound), hence gives the whole game by regularity. The brace test of §6 avoids this trap by retaining a different incidence set at each column.

The same recovery may be expressed by a two-strand open crossing. In (26) the exponent of the coefficient between \(e_x\otimes e_y\) and \(e_y\otimes e_x\) is exactly the missing directed entry. Closing into a full twist sums the two directions. This explains why having an invertible braid operator, knowing its abstract permutation group, and retaining its named open coefficients are different kinds of data.

## 10. Open questions

1. For which prime graphs do the in-neighborhoods admit one brace labeling satisfying (30) with polynomially bounded order? Can such a labeling be constructed from short paths without first finding a row law?
2. In (32), how many target-dependent directions in a fixed finite Alexander quandle suffice? The example (35) requires two on the indicated support. It would be useful to separate arbitrarily many directions with bounded multiplicity of the labels.
3. Does additive conjugacy invariance impose a sharper description of the residual subgroup at the first defect outside (23)? A bound using the order alone cannot eliminate an independent perfect bottom group.
4. Determine elementary primary torsion formulas for the incidence quandles of the tight intervals beyond the determinantal expression (17). Determine whether integral torsion can detect a single removed arc when the rational invariants in Theorem 9 cannot.
5. Which strong regular graphs admit a nondegenerate switch satisfying (25) whose positive path quotient embeds in its groupoid of fractions? In particular, what replaces integer advance when the short-path relations force no positive scalar grading?


## 11. Exact verification record

The proofs above apply at arbitrary cutoff. The accompanying [standalone verifier](verify_astra_datg50.py) checks finite instances with Python integers, rational fractions, permutations, and arithmetic in prime fields. Polynomial coefficients are integer multiplicities indexed by exponents. No inference to untested orders or degrees is made from this computation.

| \(q\) | Order at \(m=g\), value \(1\) | Order at \(m=g^2\) | Value at \(m=g^2\) | Order in (35) | Arcs in (35) | Value in (35) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 19 | 55 | \(7/9\) | 65 | 216 | \(2/3\) |
| 3 | 33 | 129 | \(13/16\) | 116 | 400 | \(3/4\) |
| 4 | 51 | 251 | \(21/25\) | 181 | 648 | \(4/5\) |
| 5 | 73 | 433 | \(31/36\) | 260 | 966 | \(5/6\) |
| 6 | 99 | 687 | \(43/49\) | 353 | 1360 | \(6/7\) |

* **Groups and homology.** At \(N=q+1\) the verifier constructs switch tables for the shift rack, involutive shift, mixed double shift and \(t=-1\) Alexander quandle, tests triples, retractions, permutation orders and defining relations in the stated group models. It uses disjoint cycles of lengths \((2,3)\) and \((2,4)\) for unequal fibers. Actual left and right faces give integer checks of \(d^2=0\) and ranks through \(H_2\), also through \(H_3\) for alphabets of size at most four. The prime-field calculations include characteristic 101 and, for the permutation rack and involutive tests, primes dividing the order. Integer diagonal reductions of the second and third boundaries check the cyclic rack, involutive and Alexander cases, including normalized complexes where defined. The binary incidence solutions are checked against (16) and (18a) on the unit cycle. These calculations do not give a separate numerical proof of the formulas in unbounded degree.
* **Products, paths and substitution.** The verifier compares both Cayley adjacencies on the shear brace with the threefold interval tower, compares every endpoint multiplicity through the first possible return, and tests the induced coset relation. It checks a noninvolutive normal mask, semidirect coordinates, a wreath action on basis vectors, the nonnilpotent example by congruences, and the perfect bottom group by all commutators, with the defect inequality also at \(q=62,63,101\). It checks (5), reassociation and a fiber permutation with nontrivial monodromy. For \(1\le d\le q\) it tests every local first-output permutation against the squared-error identity and tests (25) on every increment triple. It compares explicit full-twist polynomials with (27) for \(d=1,2,3\) through length \(q+2\), and with (28) on a heterogeneous substitution at lengths \(q,q+1,q+2\).
* **Weighted games.** Each value in the table has matching exact upper and lower laws. Checks include all product layers and residuals in (30), the reflection and commutator obstructions, all line loads in (32), all pairs in the two-layer obstruction (35), and the cone, tie, degree and cycle-cover hypotheses in the separation proof. For primeness, fix \(i\) and on \(V\setminus\{i\}\) draw \(j\to k\) whenever \(k\) distinguishes \(i,j\) in either direction. A nonempty proper forward-closed set together with \(i\) is exactly a proper nonsingleton module through \(i\). The verifier tests strong connectivity of this auxiliary graph for every \(i\), as well as strong connectivity and short return exclusion of the original graph. For (37) it checks the two translation ranks modulo three and constructs a strict rational upper law for the deleted graph by solving \(M^\top h=N e_2-\mathbf1\) on the full interval and perturbing the uniform law.

From the repository root the reproduction command is

~~~bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg50_directed_braids_yang_baxter_quandles_skew_braces_allq/verify_astra_datg50.py
~~~

The recorded run exited with status **0** in **4.00 seconds** of wall time, with **20,676 KiB** maximum resident set size and **zero warnings**. The directory contained no Python bytecode files or cache directories. These are finite arithmetic checks of a mathematical manuscript. The unrestricted all-\(q\) Caccetta–Häggkvist conjecture remains open.

