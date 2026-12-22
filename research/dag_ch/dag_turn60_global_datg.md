# Turn 60 · Finite deletion, two-step prices and the cubic

**OPEN · Main result sought.** I do not have unrestricted CH(3) or the unrestricted sharp cubic. The constructions below apply in particular to the unresolved band \(1/3<a<3/8\). No constant-indegree or spectral-sign hypothesis is imposed. A status heading covers its argument. The [standalone lab](dag_turn60_global_datg_lab.py) verifies the algebra and the finite witnesses.

**PROVED · What changes at finite order.** On a least weighted failure there is a separate inverse direction for every root. At its first zero we can lower the root mass again and spend the freed score on deleting the two-step paths blocking new exits. This gives a bound on a whole sublevel set of gap prices, with a stronger budget on the deletion face than in the interior. The same operation works with several deficient roots and shared deletions. In the other direction, hereditary weighted CH gives an integrated lower bound on truncated two-step prices for *any common successor set*. The two bounds use different laws. Sections 1–5 give the precise difference.

**PROVED · Finite sharp descent.** Sections 6–8 treat a separate least-order problem. Pair contraction is an orthogonal compression with one diagonal correction. The complete optimized contraction of an arbitrary set reduces to a sorted linear cost. A joint mass and rate variation gives a curvature obstruction at a vertex with no full incoming arc. These tests are necessary even if only one single order below the failure is known to pass.

## 1. PROVED · Which minimum, which equalizers

Let \(A\) be loopless and oriented with \(A^2\circ A^T=0\). The entries of \(A\) are zero or one. Write \(O_i,I_i,F_i\) for successors, predecessors and distinct nonneighbors, and put
\[
 Q=I+3A,\quad K=Q-J,\quad G=J-I-A-A^T,
 \qquad U=Q^{-1},\quad p=U\mathbf1,\quad r=U^T\mathbf1 .
\]
Here \(J\) is all ones. For every induced graph \(Q\) is invertible since it reduces to the identity modulo three. Subset arguments of vectors mean sums. A strict failure means \(Kx>0\) for some nonnegative \(x\). A literal counterexample with \(3d\ge n\) gives one by unit weights. Conversely one can approximate large multiples of positive strict weights by integers \(m_i\equiv1\pmod 3\). Replace each label by \(m_i\) positions sending internally to the next \((m_i-1)/3\) positions modulo \(m_i\), with complete joins on old arcs. Three internal increments cannot wrap and a mixed triangle would project to a forbidden closed walk. Rounding errors are bounded while the strict margins grow. This is the finite equivalence used in [Turn 5 §1](dag_turn5.md).

**A weak witness with a strict row.** If \(x>0,\ Kx\ge0\) with a strict coordinate, a strict failure exists. Otherwise finite minimax gives a probability \(y\) with \(Q^Ty\le\mathbf1\). Pairing with \(x\) forces equality in every column and forces \(y\) to vanish at the strict row. But \(Q^{-T}\mathbf1\) has every entry congruent to one modulo three in the rationals with denominator prime to three. This is impossible. Apply the argument on the positive support when some weights vanish and the strict row survives. Equality \(Qx=\mathbf1\) on a probability by itself has sum one. The subunit equalizer will instead give strict inequalities after normalization.

Assume a strict failure and take the **least order over all such graphs**, then maximize the value \(\Lambda=\max_{x\in\Delta}\min_i(Qx)_i\) at that order. Write \(P=\sum p_i=\sum r_i\), \(e=1-P\). We use the following finite facts from [Turn 2](dag_turn2.md) and [Turn 5](dag_turn5.md), with the argument included.
\[
 H=K^{-1}\ge0,\qquad e=(1+\mathbf1^TH\mathbf1)^{-1}>0,\qquad
 p=eH\mathbf1>0,\quad r=eH^T\mathbf1>0,\quad \Lambda=1/P.       \tag{1}
\]
Every strict witness is positive by restriction. If \(Kz\ge0\) and \(z\) has a negative coordinate, move from a strict witness along \(z\) until its first zero. This proves invertibility by using both signs of a null vector, and then proves inverse nonnegativity. Multiplying out gives (1), and the two normalized laws certify the value against one another. Reversal is itself a least-order maximizer by the same argument. The two laws may differ. Neither law is assumed nonconstant.

Every proper induced graph and **every other legal graph of smaller order** passes weighted CH in either direction. At order \(n\), if a positive law achieves at least \(\Lambda\) at every row of a legal graph, all rows are equal by (1) on that graph. Thus the maximizer is saturated. Every ordered gap has a reverse two-step path. A proper terminal component is impossible by restriction, so every vertex has predecessors and successors. We also have \(P>1/3\) since every row score of a positive probability is strictly below three.

The following identities keep the incoming discrepancies of the right law visible. Set
\[
 o_i=p(O_i),\quad l_i=p(I_i),\quad f_i=p(F_i),\quad
 g_i=(Q^Tp)_i-1,\qquad B_{ij}=(A\operatorname{diag}(p)A)_{ij}.
\]
Then
\[
 3o_i=1-p_i,\quad 3l_i=1-p_i+g_i,\quad
 3f_i=1-p_i-g_i-3e,\quad p^Tg=0,\quad g=Q^T(p-r).
                                                               \tag{2}
\]
For every arc \(i\to j\) one has \(B_{ji}=0\). In matrix form, with \(X=\operatorname{diag}p\),
\[
 QXQ=X+3(AX+XA)+9B,\qquad
 \sum_j p_j B_{ij}=\tfrac13\left(o_i-\sum_{k\in O_i}p_k^2\right).
\]
These follow by expanding and by the equalizer. In particular \(B_{iy}\) is the **original** internal incoming mass of \(y\) in \(O_i\) when \(y\in O_i\), and is a two-step price on \(F_i\).

## 2. PROVED · A root-specific deletion and a gap-price bound

For each \(i\) define
\[
 t_i=\min_{k:U_{ki}>0}\frac{p_k}{U_{ki}},\quad
 w(t)=p-tUe_i,\quad W(t)=P-tr_i,\quad 0\le t\le t_i .
\]
Here \(e_i\) is a coordinate vector. The minimum exists by the column sum \(r_i>0\). We have \(Qw=\mathbf1-te_i\), and the endpoint is the first vanishing weight. Put
\[
 b_{yi}(t)=w(t)(O_y\cap I_i)
          =B_{yi}-t\sum_{k\in O_y\cap I_i}U_{ki},
 \qquad L_i(t,c)=\sum_{y\in F_i:\ b_{yi}(t)\le c} w_y(t).
\]

**Theorem 1.** At each root in both orientations the following two inequalities hold.
\[
\begin{array}{lll}
 3L_i(t,c)+2c<t,&c=tr_i/(3P-1),&0<t<t_i,\\[2mm]
 3L_i(t_i,c)+2c<t_i,&c=(e+t_i r_i)/2.&
\end{array}                                                     \tag{3}
\]
The endpoint inequality remains strict even if all original successors disappear. In particular
\[
  t_i<1,\qquad w_i(t_i)\ge(e+t_i r_i)/2>0,\qquad
  t_i(1-r_i)>e.
                                                               \tag{4}
\]
The endpoint price threshold is strictly larger than the limit of the interior thresholds. This is a finite gain even for a very small strict margin.

**Proof.** For every \(t\) the root has positive mass. If it vanished, the remaining nonempty support would have all scores one and total at most \(P<1\). There is always some other positive coordinate since a positive root alone gives zero at an original successor. At such a coordinate \(y\) we have \(1\le3W-2w_y<3W\). Now \(1-t\ge w_i>0\). On deleting the root as well, each remaining score is at least \(1-3w_i\), so \(1-3w_i\le W-w_i\) by proper validity.

Use threshold multiplier \(\lambda=\Lambda\) in the interior and \(\lambda=1\) at the endpoint. Put \(s=1-\lambda W\), \(c=s/(3-\lambda)\). Then \(0<c\le w_i\) since \(w_i\ge(1-W)/2\) and \(\lambda\ge1\), with strict inequality in the interior. Decrease just the root weight by \(c\). An old predecessor has score \(1-3c=\lambda(W-c)\). Every other exterior row has score one, leaving room to delete exits of total weight \(c\) from **each** such row.

For every gap vertex \(y\) counted by \(L_i\), delete all \(y\to k\) with \(k\in I_i\), and add \(i\to y\). These changes can all be made at once. Any new triangle would use one new arc and a surviving two-step return, which the deletion removes. The new root's score minus its required score is
\[
 1-t-c+3L_i-\lambda(W-c)=2c+3L_i-t.
\]
In the interior a surviving successor still has score one, strictly above the requirement. Thus even equality contradicts maximality.

At the endpoint let \(R=(O_i\cup F_i)\cap\operatorname{supp}w\), \(R_0=w(R)\), \(l=w(I_i)\). If \(R\) is empty, then \(L_i=0\) and \(1-t_i=w_i<W\), so \(2c<t_i\). Otherwise \(l>0\), since deleting the root alone from the support would otherwise leave all remaining scores one. Also \(w_i>c\), since equality on deleting the root would leave all remaining scores at least the new total and the rows of \(R\) strictly above it.

Apply proper weighted CH to \(R\) before the changes. No member hits \(i\), so some member \(y\) satisfies
\[
  3w(O_y\cap I_i)\ge 1-R_0=2c+w_i+l>3c.
\]
It cannot be a successor by triangle exclusion. This expensive gap remains unmodified at score one. Thus even equality in the root test contradicts smaller order by the weak-witness argument. Finally the threshold difference is \(e(3W(t_i)-1)/(2(3P-1))>0\). This proves (3)–(4).

**PROVED · Exact finite implementation.** For \(\kappa_i=r_i/(3P-1)\) and \(D_{yi}=\sum_{k\in O_y\cap I_i}U_{ki}\), an interior gap joins the affordable set at \(t=B_{yi}/(\kappa_i+D_{yi})\) if the denominator is positive, and never otherwise. Saturation gives \(B_{yi}>0\). Between these knots the difference of the two sides is affine. Check the inclusive knot values, the initial slope and the endpoint limit, as well as the separate endpoint test. In particular every gap satisfies
\[
 \kappa_i+D_{yi}\le B_{yi}
   \max\left\{\frac1{t_i},\frac{(1-2\kappa_i)/3+U_{yi}}{p_y}\right\}. \tag{5}
\]
If its knot is interior, use the price of that single vertex in (3) at the knot. Otherwise the first term suffices. The whole sublevel test can be stronger than (5).

### 2.1. PROVED · Continuing past the first deletion

The first zero need not stop the deformation. For any \(t\ge t_i\) let
\[
 v=(p-tUe_i)_+,\quad n^-=(tUe_i-p)_+,\quad
 b=Qn^-,\quad V_0=\sum v_j=P-tr_i+\sum n^-_j .
\]
Use every \(t\) for which \(V_0<1\), an interval containing \(t_i\) by convexity and continuity. The support is proper, since a coordinate that first vanished stays zero. Every surviving exterior row scores \(1+b_y\). In particular \(v_i>0\) by smaller validity. At least one exterior label survives since an original successor cannot send to \(i\) and still has score at least one even if its own weight vanished. There is a surviving predecessor, since otherwise deleting the root preserves the exterior scores.

Put \(s=1-V_0\) and take
\[
 d=\min\left\{v_i,\ \min_{k\in I_i:\ v_k>0}(s+b_k)/2\right\},
\qquad
 L=\sum_{\substack{y\in F_i\\3v(O_y\cap I_i)\le s+d+b_y}}v_y .
\]
Then
\[
                      3L+s+b_i<t.                            \tag{5a}
\]
Indeed decrease the root by \(d\). Each surviving predecessor still meets the new total, by the definition of \(d\). Each other exterior row can now pay \(s+d+b_y\) in score units. Add the affordable exits exactly as before. The new root excess is \(s+b_i+3L-t\), independent of the amount removed from the root.

To see strictness, let \(R\) be the positive nonpredecessors other than the root. If it is empty then \(L=0\) and the excess is \(v_i-V_0<0\). Otherwise \(d<v_i\), since deleting the root at \(d=v_i\) would keep every exterior score feasible and leave \(R\) strict. Proper induction in \(R\) gives some \(y\) with
\[
 3v(O_y\cap I_i)\ge1+b_y-v(R)=s+b_y+v_i+v(I_i)>s+b_y+d .
\]
This row is unchanged and strict, proving (5a). At the first boundary \(b=0\) and \(d=s/2\), so this recovers (3). All the terms between successive coordinate zeros, changes of the minimizing predecessor and changes in affordability are affine. The positive-part operation here removes labels exactly and credits every arc formerly incident to a negative coordinate.

## 3. PROVED · Simultaneous roots and shared deletions

Here is a version retaining all the coordinates of \(U\). Choose any signed \(d\) with \(w=p-Ud\ge0\). In particular clipping \(p-Ud_0\) at zero amounts to taking \(d=d_0-Q(Ud_0-p)_+\). Let \(R\) be a set of roots, \(b\) a nonnegative vector supported on \(R\), \(z=w-b\ge0\) of positive mass \(Z\). Put \(\lambda=1\) on a proper support and \(\lambda=\Lambda\) otherwise. The exact available score at each site is
\[
 a_j=(Qz)_j-\lambda Z=1-\lambda(P-r^Td-\mathbf1^Tb)-d_j-(Qb)_j . \tag{6}
\]
For each positive exterior vertex \(y\notin R\) choose a subset \(D_y\) of positive roots currently **missing** the arc to \(y\). Define
\[
 N_y=O_y\cap\bigcup_{i\in D_y}(I_i\cup\{i\}),\qquad
 \ell_y=z(N_y).
\]
Remove all arcs from \(y\) to \(N_y\) and insert every \(i\to y\) for \(i\in D_y\). We work on the positive support. Costs are union masses, even when a blocker serves many roots. Direct reversals are allowed by the self term. Two new arcs cannot be consecutive, so every possible new triangle or opposite pair is removed. The necessary simultaneous test is
\[
 \boxed{\quad
   a_y-3\ell_y\ge0\ (y\notin R),\qquad
   a_i+3\sum_{y:i\in D_y}z_y\ge0\ (i\in R)
   \quad\Longrightarrow\quad\text{every displayed residual is zero}.
 \quad}                                                        \tag{7}
\]
Only positive sites are tested. This is exactly the weak-witness argument or maximality. In particular any strictly positive exterior residual forces some root deficit if all exterior costs fit. The formulas apply with \(A^T,U^T,r,p\) simultaneously. No symmetry between price vectors is needed.

For example, for \(d=t\mathbf1_R\) the first zero occurs at
\(\min_{k:(U\mathbf1_R)_k>0} p_k/(U\mathbf1_R)_k\). With \(b=0\) the common exterior budget in mass units there is \((e+tr(R))/3\). All surviving roots need the same replacement mass \((t-e-tr(R))/3\) when positive. Each exterior row can pay for any subset whose **union** of blockers fits its budget. This gives a finite feasibility problem without independent charges to the same arc. A solution of a fractional relaxation that splits one receiving vertex into copies would need a separate order argument.

**BARRIER.** Formula (7) supplies necessary inequalities. Existence of an affordable assignment remains open. Keeping the original weights and arcs leaves the finite gain in (3) unused.

## 4. PROVED · The exact occupation supplied by induction

### 4.1. KILLED · The proposed truncation contradiction

First use the integral convention of [Turn 59 (22)](dag_turn59_global_datg.md), with score \(a\), \(h=3a-1>0\), \(G=J-C-C^T\), and \(P_{uy}=(C^2)_{uy}\) computed using the probability law. If the triangle trace vanishes then \(P_{uy}C_{yu}=0\) almost everywhere. Positive \(C_{yu}\) need not force \(G_{uy}=0\) for a soft pair. The product identity suffices. The two terms in (22) depending on the price add pointwise to \(hG_{uy}\). In fact for arbitrary triangle trace their sum is \(hG_{uy}+P_{uy}C_{yu}\), by separating the cases \(P_{uy}\le h\) and \(P_{uy}>h\).

At zero trace put \(E_\pm=\iint G(\pm(P-h))_+\) and \(p_0=\operatorname{tr}(C^2 C^*)\). Thus
\[
 \iint G\min(P,h)=h(a-h)-E_-=a^2-p_0-E_+ .                    \tag{8}
\]
The first equality uses \(\iint G=1-2a=a-h\), and the second uses \(\iint P=a^2\) and the zero reverse product. The proposed lower bound \(ah-h^2/2\) exceeds the capacity \(h(a-h)\) by \(h^2/2\). Even full occupation up to \(h\) on every gap cannot supply it. An independent argument forcing such a bound would already be a contradiction.

### 4.2. KILLED · Peeling does not bound original degrees by a third

On any proper vertex set \(X\) with weights \(w>0\) of mass \(x\), remove a vertex of low closed incoming score from each remainder by reverse weighted CH. If \(q\) is the mass removed before \(j\), then
\[
 w_j+3w(I_j\cap X)\le x+2q-3w(\text{earlier vertices missing }j).
                                                               \tag{9}
\]
The \(2q\) cannot be discarded. In particular the mass of vertices whose original closed incoming score is at least \(s\) is at most \((3x-s)/2\) for \(0\le s\le3x\), by starting with that set and applying induction there. For \(s\le x\) the estimate allows the whole set.

A concrete rooted obstruction has a root pointing to all six labels of \(X\), and within \(X\) the arcs
\[
 1\to2,\quad2\to3,\quad3\to4,\quad4\to1,\quad
 1\to5,\quad5\to3,\quad2\to6,\quad4\to6,\quad5\to6 .
\]
The bipartition \(\{1,3,6\},\{2,4,5\}\) makes triangle exclusion inside immediate. At equal mass \(x/6\) all incoming prices are at least \(x/6\), and one is above \(x/3\). There is no occupation at all in \((0,x/6)\). The lab certifies weighted CH in both orientations on every induced subset by exact linear algebra. For this test it suffices to check each nonempty support's unique equalizer, since a first strict support has a positive subunit equalizer by the first-zero proof of (1). The opposite law on that support has the same total. A source root does not create a strict support involving other labels, since the restriction to those labels would remain strict. The reverse has a sink. This is a counterexample to an inference from hereditary peeling alone.

### 4.3. PROVED · A truncated price identity with nonnegative remainders

Return to finite incidence. Let \(X\) be proper, \(Y\) disjoint, and all exits of \(X\) lie in \(X\cup Y\) on the positive support. Use weights \(w\) and write \(x=w(X)\), \(a_j=(Qw)_j\), \(c_y=w(I_y\cap X)\). For \(0\le t\le x\) put
\[
 H_X(t)=\sum_{y\in Y}w_y\min(c_y,t).
\]
Peel \(X\) by **outgoing** closed score. At removal of \(j\) let \(L_j\) be the earlier set, \(q_j=w(L_j)\), and define
\[
 \sigma_j=x-q_j-w_j-3w(O_j\cap(X\setminus L_j))\ge0,\qquad
 \ell_j=\min\{w_j,(t-q_j)_+\}.
\]
Define \(b_y=\sum_{j\in I_y\cap X}\ell_j\). Then
\[
\begin{split}
 3H_X(t)&=\sum_{j\in X}\ell_j a_j-t(x+t)+\mathcal R_X(t),\\
 \mathcal R_X(t)&=\sum_{j\in X}\ell_j
  [\ell_j+\sigma_j+3w(L_j\setminus O_j)]\\
 &\qquad +3\sum_{y\in Y}w_y\min(c_y-b_y,t-b_y)\ \ge\ \sum_j\ell_j^2 .
\end{split}                                                     \tag{10}
\]
Indeed \(3w(O_j\cap Y)=a_j-x-2q_j+\sigma_j+3w(L_j\setminus O_j)\). The prefix intervals of lengths \(\ell_j\) tile \([0,t]\), so \(2\sum q_j\ell_j=t^2-\sum\ell_j^2\). Finally \(b_y\le\min(c_y,t)\) and the difference is the indicated minimum. This proves (10), including partial use of the last atom. For constant closed scores one, the nontrivial lower bound is \(t(1-x-t)+\sum\ell_j^2\) on \(3H_X(t)\). In particular even the finite correction is explicit.

With \(w=p, X=O_i, Y=F_i\) this controls exactly the forward gap prices \(B_{iy}\). One may also use \(w(t_i)\) from (3), since only the omitted root has score different from one. To couple (10) to the **return** price in (3), reverse the arcs, use \(X=I_i,Y=F_i\) and the very same perturbed weights. The peel now uses
\[
 a_j=(Q^T w(t_i))_j=1+g_j-t_i(Q^TU)_{ji}.
\]
Replacing these by one would silently identify the two laws. If \(c=(e+t_i r_i)/2\), \(w=w(t_i)\), and \(0\le s\le\min(c,w(I_i))\), (3) and (10) give the joint constraint
\[
 0\le 3s w(F_i)-\sum_{j\in I_i}\ell_j a_j+s(w(I_i)+s)-\mathcal R_{I_i}(s)
     =3\sum_{y\in F_i}w_y(s-b_{yi}(t_i))_+\le s(t_i-2c).       \tag{11}
\]
For the right side use that every contributing gap is affordable at price \(c\). It is strict for \(s>0\). This is one way to apply the deletion budget without treating the two-step prices as independent of the inverse column.

### 4.4. PROVED · Complementary peeling forces a high-price tail

Use \(w=w(t_i)\), or any point on the same ray including \(p\). Use \(R,R_0,l\) as at the end of Theorem 1. Put \(b_y=w(O_y\cap I_i)\), so \(b_y=0\) on successors. For \(s\ge0\) define \(u=\min\{R_0,(1-R_0-3s)_+/2\}\). Peel \(R\) by low outgoing closed score, and use the first \(u\) units of the order, with widths \(\ell_j\) as in (10). Then
\[
 \begin{split}
 \sum_{y\in F_i:\ b_y>s}w_y&\ge u,\\
 3\sum_{y\in F_i}w_y(b_y-s)_+
       &\ge u(1-R_0-3s-u)+\sum_j\ell_j^2.                     \tag{11a}
 \end{split}
\]
Indeed a removed row after earlier mass \(q\) has \(3b_y\ge1-R_0-2q\), since its original score is one and no arc goes to the root. Every positive-width row in this prefix is therefore an expensive gap. Integrating the left-endpoint values gives the second inequality. At \(t=t_i,s=c\) the prefix length is \(\min\{R_0,(w_i+l-c)/2\}\). Thus both tails of the *same* deleted gap-price law are constrained by (11) and (11a). The second estimate uses outside rows of \(I_i\), the first uses inside rows.

## 5. PROVED · Common successors and a simultaneous excess identity

For any nonempty anchor set \(T\), define
\[
 X=\bigcap_{i\in T}O_i,\qquad N=T\cup\bigcup_{i\in T}I_i,\qquad
 Y=V\setminus(N\cup X),\qquad D_T=1-3p(Y).
\]
The sets \(N,X\) are disjoint. No exit from \(X\) goes to \(N\), by the opposite-pair and triangle prohibitions. Thus (10) applies with these \(X,Y\). If \(X\ne\varnothing\), every internal closed score is \(D_T+3p(Y\setminus O_j)\), so
\[
 D_T\le p(X),\qquad
 3p(N)+2p(X)\le 3P-1.                                         \tag{12}
\]
Choose once and for all a probability \(\mu\) on \(X\) with \(Q[X]^T\mu\le\mathbf1\), supplied by minimax. In fact the following is simultaneous on the entire cone \(w=Hd,\ d\ge0,\ W=\sum w_i\):
\[
 2W-3w(N)-2w(X)=\mu^T d_X+
 \sum_{j\in X}w_j(1-(Q[X]^T\mu)_j)
       +3\sum_{y\in Y}w_y(1-\mu(I_y\cap X)).                    \tag{13}
\]
Expand \(Qw=W\mathbf1+d\) at the common successors and average. Each term is nonnegative. This proves a coordinatewise family of inequalities by taking \(d\) to be each coordinate vector. The same argument applies to \(H^T\) in reverse.

**Strictness and contraction.** If \(|X|>1\), equality in (12) forces all its internal scores equal to \(p(X)\) by the weak-witness argument. Hence every member hits all of \(Y\). Contract \(X\) with all exterior predecessors and the common exits. A short cycle lifts through whichever member received its entry edge. All exterior scores weakly increase, and the contracted row scores one, a smaller strict failure. Thus (12) is strict in this case.

More quantitatively, for **any** proper set \(S\) of at least two vertices with nonempty common exits \(C\), write \(M=\max_{j\notin S}p(O_j\cap S)\) and \(\rho=p(S)-M\). Give the contracted vertex only mass \(M\), keeping all incoming contacts and using exits \(C\). Strong connectivity gives \(M>0\). Exterior scores are at least one against total \(P-\rho\). A smaller-order dual probability has weight \(\beta\le1/3\) at the contracted vertex by any exit column. Averaging the scores therefore gives
\[
 P-p(S)-3p(C)\ \ge\ 2(e+\rho).                                \tag{14}
\]
Indeed the contracted deficit is independent of the mass retained and pays at least \((1-\beta)(e+\rho)/\beta\). Equality would force \(\beta=1/3\) and every column tight since the weights are positive. This is impossible for \(Q^{-T}\mathbf1\) of the quotient, whose denominators are prime to three. Thus (14) is strict. This strengthens the common-exit contraction of [Turn 2 (27)](dag_turn2.md) at the equalizer by releasing unused mass.

**PROVED · Applying contraction to the deletion ray.** For \(w=w(t)\) of §2, work on the positive support and require \(i\in S\). Then (14) holds strictly with \(p,P,e\) replaced by \(w,W,1-W\) and the corresponding \(\rho\). All exterior closed scores are still one. Also \(M>0\), since otherwise the exterior retains these scores on its own. In particular, if \(k\) is a surviving successor of \(i\) and they have a surviving common exit, take \(S=\{i,k\}\). Substituting \(3w(O_k)=1-w_k\) gives
\[
  3w(O_k\cap F_i)>w_i+3(1-W)+2\rho .                           \tag{14a}
\]
Here every exit of \(k\) outside \(O_i\) is a gap of \(i\). Thus, for the forward peel (10) at the deleted law, the row contribution \(3w(O_k\cap F_i)\) is bounded below both by \(1-x-2q_k\) and by (14a). If there is no surviving common exit the contribution is exactly \(1-w_k\). One may take the larger valid lower bound separately at every prefix position before summing. In contrast, the reversal of (14a) requires the reversed ray.

### 5.1. PROVED · Which pairs must carry excess

For distinct anchors put \(x_{ij}=p(O_i\cap O_j),\ y_{ij}=p(I_i\cap I_j)\). On a gap with \(x_{ij}>0\), (12) gives
\[
 3y_{ij}\ge 2x_{ij}+2(p_i+p_j)+g_i+g_j+3e .                   \tag{15}
\]
For an arc \(i\to j\), inclusion-exclusion gives, even if \(X\) is empty,
\[
 D_{ij}-p_i=3e+2(p_j-p_i)+g_i+g_j+3(x_{ij}-y_{ij}).
\]
Here \(D_{ij}=D_{\{i,j\}}\). The term \(p_i\) in the union is already counted in \(I_j\). The following identity extends the zero-margin calculation of [Turn 35 (31)](dag_turn35_uhp_datg.md) without a clique restriction:
\[
 \boxed{\quad \sum_{i\to j}p_i p_j(D_{ij}-p_i)
   =3e\sum_{i\to j}p_i p_j+\tfrac13\sum_i p_i g_i^2>0 .\quad}   \tag{16}
\]
The two common-neighbor sums count the same ordered transitive triples. For the other terms sum at each endpoint and use (2). Their sum is \(\sum_i p_i(2g_i+g_i^2)/3\). This proves (16). On reversal all formulas use \(r\) and \(Q r-\mathbf1\).

In particular some arc has \(D_{ij}>p_i\). If its common successors are empty then \(O_j\subseteq Y\), so \(p_j\ge D_{ij}>p_i\). Otherwise its common successors have mass at least \(D_{ij}\) and **each** scores at least \(D_{ij}\) internally. This forces a nontrivial internal arc whenever no atom there reaches \(D_{ij}\). In (15) and (16), subtracting the two laws entrywise as if the common-neighbor weights agreed would be invalid.

**PROVED · The exact outstanding sign for the peeling route.** Set \(L_i^-(t)=\sum_{y\in F_i}p_y(t-B_{iy})_+\). Use any common \(0<t\le\min_i o_i\). Equations (2) and (10) give
\[
 \sum_i p_i\{\mathcal R_{O_i}(t)+3L_i^-(t)-t(o_i-p_i+t)\}
                         =-3teP .                              \tag{17}
\]
A proof of nonnegativity of this sum on a first failure would finish the argument. The identity follows by replacing the first two terms by \(3tf_i-t(1-o_i-t)\). It identifies exactly the terms lost by keeping only the atomic square in (10).

**OPEN.** Equations (3), (7), (11) and (13)–(16) have not yielded that nonnegativity. In particular (11) concerns a different deleted law at each root. It gives an upper bound on a shortfall, whereas (17) needs a lower bound on the combined sum.

### 5.2. PROVED · A two-law obstruction on individual pairs

For a gap write \(a_{ij}=2(p_i+p_j)+g_i+g_j+3e\). For an arc \(i\to j\) use \(a_{ij}=2p_j-p_i+g_i+g_j+3e\). Let \(b_{ij}\) be the corresponding quantity on reversal, with the arc endpoints exchanged, \(p\) replaced by \(r\) and \(g\) by \(Qr-\mathbf1\). Suppose both charges are positive. If either common set \(X=O_i\cap O_j\) or \(Y=I_i\cap I_j\) is nonempty, so is the other, by (12) in the two orientations. Put
\[
 \alpha=\max_{k\in X}r_k/p_k,\qquad \beta=\min_{k\in Y}r_k/p_k .
\]
Then
\[
 (9\alpha-4\beta)p(X)\ge 2\beta a_{ij}+3b_{ij},
 \qquad 4\beta<9\alpha .                                      \tag{18}
\]
Indeed \(3p(Y)\ge2p(X)+a_{ij}\), and \(3\alpha p(X)\ge3r(X)\ge2r(Y)+b_{ij}\ge2\beta p(Y)+b_{ij}\). Either nonsingleton makes the combined estimate strict. Thus the ratio of the actual equalizers is constrained on the two opposite common sets, without comparing a single column to its own transpose.

## 6. PROVED · A separate minimum for the sharp cubic

In §§6–8 restart with a half-diagonal kernel \(C\), \(C_{ii}=1/2\), \(C\ge0\), \(C+C^T\le J\), and probability \(x\). Write
\[
 X=\operatorname{diag}x,\quad a=\min Cx,\quad h=3a-1,\quad
 T=\operatorname{tr}((CX)^3),\quad D=2T-h_+^2,\quad G=J-C-C^T.
\]
Assume a negative example exists. Choose the **globally** least failing order for this model, minimize \(D\) at that order, equalize rows and minimize the face dimension as in [Turn 53 §§4.1–4.3](dag_turn53_global_datg.md). Denote this value by \(D_*<0\). Thus \(x>0, Cx=a\mathbf1, x_i<2a\). The bidirectional pairs form a forest and each row has at most one positive entry with slack pair capacity. We use no proper-order inequality for this model at the weighted graph minimum of §1, or conversely. The global order choice lets the minimum score move under deletion. A minimum taken just inside an open score band would not justify that inference. Only the curvature constant below requires the minimizing score to be in the requested band.

Write \(P=CXC,\ R=CXCXC,\ t_i=R_{ii}\). Use \(\pi_i\) for the row prices in Turn 53 (14) to distinguish them from the graph equalizer. The stationarity identities needed are
\[
 \sum x_i\pi_i=h,\qquad (C^TX\pi)_i-t_i=ah-T,\qquad
 P_{ji}+b_{ij}=\pi_i\quad(C_{ij}>0,\ i\ne j),
\]
with \(b\ge0\) symmetric, zero off saturated pairs, and \(P_{ji}+b_{ij}\ge\pi_i\) on every distinct pair. Multiplying the equality at incoming arcs by their weighted rates determines the total incoming pair price at each vertex.
\[
 \sum_{j\ne i} x_j C_{ji} b_{ij}
      =ah-T+\frac{x_i}{2}(P_{ii}-\pi_i).                       \tag{19}
\]
In fact \(\sum_j x_j C_{ji}P_{ij}=t_i\). Removing the diagonal in this and in the stationarity equation proves the formula.

### 6.1. PROVED · Whole-set deletion

Delete a nonempty proper set \(S\) of mass \(m\). Let \(E=\operatorname{diag}(x\mathbf1_S)\) and \(L=\max_{i\notin S}(CE\mathbf1)_i\). The exact lost triangle trace in original units is
\[
 J_S=3\sum_{i\in S}x_it_i
   -3\sum_{i,j\in S}x_i x_j C_{ij}P_{ji}+\operatorname{tr}((CE)^3).
\]
This is inclusion-exclusion in the three positions. Renormalizing on the remaining vertices and applying smaller-order validity gives
\[
 \boxed{\quad -D_*\le h^2-(1-m)(h+m-3L)_+^2-2J_S.\quad}         \tag{20}
\]
Thus every such loss satisfies \(3L>h+m-h/\sqrt{1-m}\), since \(J_S\ge0\). For any single vertex, including a lightest or heaviest one or a forest leaf, use \(m=x_v\), \(L=m\max_{i\ne v} C_{iv}\) and \(J_S=3mt_v-3m^2P_{vv}/2+m^3/8\). There is also the floor \(4h^2>\sum_i x_i^3\ge1/n^2\), by the positive diagonal. The condition that the new minimum stay above a third is unnecessary.

### 6.2. PROVED · Transfer all the way to zero

For distinct \(i,j\) move mass from \(j\) to \(i\), and define
\[
 m=x_j,\qquad \gamma=\min_{k\ne j}(C_{ki}-C_{kj}),\qquad
 \Omega=(P_{ii}+P_{jj})/2-C_{ij}P_{ji}-C_{ji}P_{ij}.
\]
At the boundary one has exactly
\[
 -D_*\le 6m(t_i-t_j)+6m^2\Omega+h^2-(h+3m\gamma)_+^2.          \tag{21}
\]
Indeed the trace along the line is quadratic. The two equal diagonals cancel the signed cubes, and the two reciprocal terms have opposite signs. Expanding gives the coefficients displayed. The endpoint minimum omits the dead row. When \(h+3m\gamma\ge0\), (21) becomes
\[
 -D_*\le6m\sum_k x_k\pi_k(C_{ki}-C_{kj}-\gamma)
                         +m^2(6\Omega-9\gamma^2).               \tag{22}
\]
This is an actual boundary test of weight stationarity. In particular if the surviving column differences are constant, the deleted row's difference is no larger, and the last coefficient is nonpositive, the pair is impossible. Neither sign follows merely from being a gap or a leaf. The positive part in (21) must be retained when the new excess is negative.

## 7. PROVED · Exact contraction and reoptimization

### 7.1. PROVED · The contrast lost on merging a pair

For \(i\ne j\) put \(m=x_i+x_j\). Use the mass-weighted averages in both exterior directions and put \(1/2\) on the new diagonal. All exterior scores remain \(a\). Define
\[
 B=X^{1/2} C X^{1/2},\quad z=(\sqrt{x_i}e_i+\sqrt{x_j}e_j)/\sqrt m,
 \quad w=(\sqrt{x_j}e_i-\sqrt{x_i}e_j)/\sqrt m,\quad
 \eta=x_ix_jG_{ij}/m .
\]
The new row has score \(a+\eta\). Write \(T'\) for the new trace. Then
\[
 \frac{T'-T}{3}= -w^T B^3 w+\eta L_{ij},\quad
 L_{ij}=x_iP_{ii}+x_jP_{jj}+x_ix_j(1/4-C_{ij}C_{ji}).            \tag{23}
\]
Indeed with \(E=I-ww^T\) the new operator is \(EBE+\eta zz^T\) on \(w^\perp\). We have \(w^TBw=\eta\), \(z^TBz=m/2-\eta\). Expanding the compression changes the trace by
\(-3w^TB^3w+3\eta w^TB^2w-\eta^3\). Adding the diagonal correction changes it further by
\(3\eta z^TBEBz+3\eta^2 z^TBz+\eta^3\). In the two-dimensional coordinate plane,
\[
 (z^TBw)(w^TBz)=\eta(m/2-\eta)-x_ix_j(1/4-C_{ij}C_{ji})
\]
by the determinant. This proves (23), valid without symmetry of \(B\).

For all pairs smaller-order validity implies
\[
 R_{ij}+R_{ji}-t_i-t_j+G_{ij}L_{ij}
                   \ge\frac{m(-D_*)}{6x_ix_j}>0.                \tag{24}
\]
Use \(w^TB^3w=x_ix_j(t_i+t_j-R_{ij}-R_{ji})/m\). In particular every saturated reciprocal forest edge must have strictly negative cubic form on its contrast. An empty pair pays the full diagonal correction. A merge into a single remaining site can only raise the minimum, which preserves the bound.

### 7.2. PROVED · Exact best single-site replacement of a block

This optimization works for **every** set \(S\) with at least two members and nonempty exterior. Let the exterior have weights \(y\), mass \(s\), diagonal matrix \(Y\), and old kernel \(B\) restricted to it. Keep these data fixed. Allow a replacement vertex of arbitrary positive mass \(m\) and require an absolute score \(a_0\) before normalization. Put
\[
 d_i=(a_0-(By)_i)_+,\quad u=BYd,\quad
 q_i=u_i+md_i/2,\quad L=(a_0-m/2)_+,\quad c_i=1-d_i/m .
\]
The problem is feasible precisely when \(d_i\le m\) for all \(i\) and \(L\le\sum_i y_i c_i\). The minimum trace is
\[
 T_{\min}=\operatorname{tr}((BY)^3)+m^3/8+3\Phi,\qquad
 \Phi=\max_{\theta\ge0}\left[L\theta-\sum_i y_i c_i(\theta-q_i)_+\right]. \tag{25}
\]
Indeed lower each entrance rate from \(i\) to \(d_i/m\). This preserves feasibility and cannot increase the trace. For exits \(v_i\) of the replacement vertex the mixed cost divided by three is \(\sum_i y_i v_i q_i\), by counting triangles with one and two new positions. Fill \(0\le v_i\le c_i\) to total \(L\), cheapest prices first. The last filled price gives the stated dual expression, with zero allowed for empty demand. Thus every feasible pair of parameters satisfies
\[
 2T_{\min}\ge(s+m)\,[3a_0-(s+m)]_+^2 .                         \tag{26}
\]
This includes the freedom to release mass and to change the score. It optimizes all incident rates with fixed exterior, without asserting optimality over changes to that exterior.

For the pair in (23) take \(a_0=a\), retain its old mass, and define \(J_{ij}=(T'-T_{\min})/3\ge0\). Then (23) has the stronger consequence
\[
 \boxed{\quad
 \frac{(n-1)(-D_*)}{6}+\sum_{i<j}(x_i+x_j)J_{ij}
 \le a^3-T+\sum_{i<j}x_i x_j G_{ij}L_{ij}.\quad}              \tag{27}
\]
When contracting the entire graph, take \(T_{\min}=1/8\) at retained mass one. To sum the individual bounds use
\(\sum_{i<j}(x_i+x_j)w_{ij}w_{ij}^T=I-\sqrt x\sqrt x^T\)
and \(B\sqrt x=a\sqrt x\) in the notation of §7.1. Thus recoverable cost from reoptimizing **all** pairs has a single global upper bound. The positive term \(a^3-T\) prevents a contradiction just from nonnegativity of the recoveries.

## 8. PROVED · A joint weight and rate curvature test at the original order

Use (25) with the single removed vertex \(v\) itself as replacement, so the original order is retained. Suppose \(1/3<a<3/8\) at the sharp minimum. Put \(m_0=x_v,\ s=1-m_0,\ a_0=a\). Suppose no incoming arc to \(v\) has rate one, and \(v\) has a positive exit to \(k\) with unused pair capacity. By Turn 53 there is at most one such exit. Write
\[
 S=\{j\ne v:C_{vj}>0,\ C_{vj}+C_{jv}=1\},
 \quad d_j=m_0 C_{jv},\quad u=BYd
\]
with \(B,Y\) the exterior data. Then
\[
 \boxed{\quad
 \frac{12}{m_0^3}\sum_{j\in S} y_j d_j(u_k-u_j)
 \ge 2-4h-\tfrac32m_0+6D_*+3d_k
 >9/32+3d_k.\quad}                                             \tag{28}
\]
In particular **there must be a saturated bidirectional neighbor**. If \(v\) is a leaf of the bidirectional forest, that neighbor alone must supply (28), with \(u_j<u_k\). If \(v\) is isolated in the forest and has a positive unsaturated exit, it must receive a full arc.

**Proof.** Vary \(m\) on both sides of \(m_0\), holding \(a\) and the exterior data fixed. Use entrances \(d_j/m\), full available capacity on \(S\), zero on the other nonpivot exits, and adjust the pivot \(k\) to make the row exact. This is feasible in a neighborhood because all entrances are below one and the pivot is strictly between its bounds. At \(m_0\) the original kernel is recovered. No assumption about the stability of a price ordering is needed. The mixed cost divided by three is
\[
 \phi(m)=(a-m/2)q_k+
       \sum_{j\in S}y_j(1-d_j/m)(q_j-q_k),\qquad q_j=u_j+md_j/2 .
\]
Global minimality at the given order makes
\[
 2\operatorname{tr}((BY)^3)+m^3/4+6\phi(m)
       -(s+m)(3a-s-m)^2-D_*(s+m)^3
\]
nonnegative near \(m_0\), with equality there. Its second derivative proves the first inequality of (28). The last term is essential because the mass changes. For the second use \(D_*\ge-h^2,\ m_0<2a<3/4,\ h<1/8\). Only reciprocal neighbors contribute. By the original prices one can rewrite
\[
 u_k-u_j=m_0\{b_{vj}+(d_j-d_k)/2\}\qquad(j\in S),
\]
since \(q_j=m_0P_{jv}\). Thus the curvature requirement and (19) involve the same saturated prices. This motion has variable weights and nonlinear rates, outside the fixed-weight face calculation.

**BARRIER.** A full incoming arc can prevent the motion toward smaller \(m\). With no pivot, a bound on the total available exit capacity may also prevent a two-sided variation. Inequality (28) does not exclude such vertices. In particular a binary off-diagonal matrix need not offer this pivot anywhere.

## 9. OPEN · Remaining finite step

For a weighted failure one needs, for example, one inverse direction and an affordable collection of returns in (7) leaving a strict row. The exact deletion inequalities go the other way at a hypothetical failure. Peeling supplies a floor with explicit remainders, but it does not force enough low-priced blockers to violate (3). For the separate cubic problem, a proof that the recoveries in (27) exhaust the right side at a negative minimum would suffice. Neither comparison is established here. There is no unrestricted capstone proof in this turn.

**PROVED · Reproduction.** Run the following in the research directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn60_global_datg_lab.py
~~~

The lab uses exact arithmetic for the identities, finite counterexample to the peeling inference, and replacement costs. The first-failure arguments are mathematical implications proved above. No failing graph is assumed as computational input.
