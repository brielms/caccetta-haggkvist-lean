# Shifted quadratic objectives and uniform backward packing

## Scope

* **The complementary pencil fails at every integer \(q\ge7\)**, already at shift zero on weighted directed paths. The first two examples have 34 and 32 vertices. Transitive refinements also refute unrestricted \((q-1)^2\) clipping. These examples have scores of both signs. They do not refute the positive-score-only gate or a Caccetta–Häggkvist order bound.
* **The full shifted inequality holds on the tight powers \(C_{qk+1}^{1,\ldots,k}\)** for the complementary pencil, every \(q\ge3\), arbitrary weights and arbitrary complete nesting. At \(q=3\) this gives ordinary \(s=2\) QUAD with all shifts, including \(C_7^{1,2}\) and \(C_{10}^{1,2,3}\). The proof gives the full two-cap inequality on a larger circular interval class.
* **TT-free graphs.** The proposed nonnegative balanced gradient direction need not exist, even on a prime tree with a mixed branch. I prove the prescribed-sum inequality at \(s=1\) on every TT-free graph whose strong components are cycles or singletons (including every TT-free DAG), and for each fixed weighting of every TT-free graph at all sufficiently large \(s\), with an explicit threshold. The latter quantifiers matter. I do not have an all-weights threshold independent of the weights, or a proof or counterexample at all intermediate parameters.
* **Packing.** For \(q=3,4\), I prove \(U_q\ge0\) for arbitrary in-degrees if \(d\le q+3\), or at arbitrary \(d\) if each common successor set of an arc induces an acyclic graph or a chordless cycle. A simpler condition, that each nonempty such set has a sink, gives \(dU_q\ge\sum_v(d^-(v)-d)^2\). No quotient or expansion assumptions are used. An exact search found no packing counterexample.

The unrestricted TT-free question, general dense-TT \(Q_3\) at \(s=2\), the universal complementary tests at \(q=3,4,5,6\), and unrestricted \(U_3,U_4\) remain unresolved here. The results below do not establish unrestricted CH at any of these cutoffs.

## 1. Conventions and exact tests

Graphs are finite, simple and oriented. \(Q_q\) excludes directed cycles of length at most \(q\). A transitive triangle (TT) consists of \(i\to u\to j\) and \(i\to j\). TT-freeness by itself allows directed triangles. Write \(A\) for the adjacency matrix, \(H_j\) for positive reach in at most \(j\) steps without the diagonal, \(N=H_2-A\), \(w\ge0\), \(W=\sum_i w_i\). Use
\[
 d_i=(Aw)_i,\quad \ell_i=(A^\top w)_i,\quad n_i=((N+N^\top)w)_i,\quad
 h=w^\top(A-N)w.
\]
Ordinary QUAD at \(s\ge1\) uses
\[
 D_i=sd_i-\ell_i-(s-1)n_i/2,\qquad C=sh.
\]
For the complementary pencil take \(s=q-1\), \(a=\lfloor q/2\rfloor,\ c=q-a\), and use
\[
 M=sA-A^\top-\tfrac12\sum_{j\in(a,c)}[(H_j-A)+(H_j-A)^\top],
 \qquad D=Mw,\quad C=\frac{s}{s-1}w^\top D.                 \tag{1}
\]
The sum counts both radii also when equal. This is \(\overline G_q\). At \(q=3,4\) it is ordinary QUAD at \(s=q-1\). For the two-cap endpoint use \(M=K=I+qA-J\) instead, where \(J\) is all ones. In all cases put
\[
 F(y)=C-y^\top D+\|y\|^2/2,\quad -sw\le y\le w,\quad
 g_x(z)=\max_{-sx\le u\le x}(uz-u^2/2),\quad
 E(r)=C+g_W(r)-\sum_i g_{w_i}(D_i+r).
\]
The maximum in \(g_x\) uses \(u=\operatorname{clip}(z,-sx,x)\). The ordinary minimum for the chosen matrix is \(E(0)\).

Property (P) asks for a feasible \(y\) of each prescribed total \(T\in[-sW,W]\) with \(F(y)\le T^2/2\). It is equivalent to \(E(r)\le0\) at every shift. Indeed, for a given \(r\) use (P) at the maximizer of \(g_W(r)\). Conversely choose \(r\) so the sum of the individual clips is \(T\), possible by continuity, and use \(g_W(r)\ge rT-T^2/2\).

For a complete substitution with outer weights the sums of the inner weights, the external scores are constant in each block and add to the internal scores. In (1) no path of either radius can leave a block and return, since its projection would contain a short closed walk. A path between different blocks projects to a walk after omitting internal steps, and every base path lifts. The same facts apply to ordinary QUAD in oriented graphs at radius two. Thus \(C\) splits additively, and cancellation of the block \(g\)-terms gives
\[
 E_{\rm total}(r)=E_{\rm outer}(r)+\sum_i E_{{\rm inner},i}(r+D_{{\rm outer},i}).
 \tag{2}
\]
This also works for \(K\) directly. Empty weights contribute zero. In ordinary QUAD, removing vertices of zero mass and using induced reach is conservative, since each extra ordered \(N\)-pair decreases the cost by at least \(w_iw_j\) throughout the box.

For clarity, the exact two-cap comparison used in the checks is as follows. Let \(F_0=J-I-A-A^\top,\ Z=M-K,\ \alpha_i=d_i+(Zw)_i/q\). At the complementary endpoint
\[
 Z=J-I-\tfrac12(H_a+H_a^\top+H_c+H_c^\top)
\]
lies between zero and \(F_0\) entrywise by \(Q_q\). For \(0\le b\le W,\ r=W-qb\),
\[
 -2E(r)/q^2=
 \sum_i[(b-\alpha_i)_+^2-(b-\alpha_i-w_i)_+^2]
 +\frac{w^\top(F_0-2Z/q)w}{q(q-2)}-b^2 .
\]
Indeed \(D_i=w_i+q\alpha_i-W\). In \(F(y)-r\sum y_i+g_W(r)\) substitute \(y=w-qz\). The variable part becomes \(q^2\sum_i[z_i^2/2+(\alpha_i-b)z_i]\) on \(0\le z\le w\), and the constant part is \(q^2b^2/2-(q w^\top F_0w-2w^\top Zw)/(2(q-2))\) by the definition of \(C\). Clipping gives the formula. Increasing \(Z\) increases the objective at fixed \(y\) since the change is \((s w/(s-1)-y)^\top(\Delta Z)w\).

## 2. A failure on paths for every \(q\ge7\)

For the directed path in increasing order extend \(w_i\) by zero outside the path. Formula (1) gives the integer test
\[
 B_i=2D_i=2s w_{i+1}-2w_{i-1}
       -\sum_{j\in(a,c)}\sum_{t=2}^{j}(w_{i+t}+w_{i-t}),\qquad
 C=\frac{s}{2(s-1)}\sum_i w_i B_i .
\]
With \(u_i=\operatorname{clip}(B_i,-2sw_i,2w_i)\), subtract \(\sum_i(2u_iB_i-u_i^2)/8\) from \(C\). Here are three exact evaluations.

| \(q\) | order | \(C\) | \(E(0)\) |
|---|---:|---:|---:|
| 7 | 34 | \(263478/5\) | \(5759/40\) |
| 8 | 32 | \(179879/3\) | \(4867/6\) |
| 9 | 98 | \(536498591558528/7\) | \(3761385974896/7\) |

The lists in path order at 7 and 8 are respectively

~~~text
79 100 60 69 81 87 86 87 90 93 94 94 95 96 96 96 95
94 93 92 90 88 86 83 79 75 71 66 60 53 46 38 30 13

75 100 54 63 72 81 82 79 83 85 87 87 87 88 88 87
86 85 83 81 79 76 73 69 65 60 54 47 41 34 27 13
~~~

At 9 take \(w_i=i^2(99-i)^2\), \(1\le i\le98\). These are DAGs with no transitive triangle. For the **ordinary** distance-two objective at the same \(s\), the verifier checks the entire profile is nonpositive on each of the three weight lists.

### An infinite family

Fix \(q\ge9\), let \(n\) grow, and take \(w_i=i^2(n-i)^2\) on \(1,\ldots,n-1\). Write \(f(x)=x^2(1-x)^2\) on \([0,1]\), extended by zero. Its derivative is globally Lipschitz. Put \(I_f=\int_0^1(f')^2=2/105\) and \(L_t=\sum_{i\in\mathbb Z}(w_{i+t}-w_i)^2\). Uniform Taylor estimates at each fixed offset and the Riemann sum for \((f')^2\) give
\[
 L_t=t^2 n^7 I_f+O_q(n^6),\qquad D_i=q n^3 f'(i/n)+O_q(n^2).
\]
In the second formula the constant terms cancel and symmetric shifts have zero linear term. The first uses \(w_{i+t}-w_i=t n^3 f'(i/n)+O_q(n^2)\) at only \(n+O_q(1)\) relevant indices. Since \(\sum w_iw_{i+t}=\sum w_i^2-L_t/2\),
\[
 E(0)\ \ge\ C-\tfrac12\|D\|^2
 =\tfrac12 n^7 I_f
 \left[\frac{q-1}{q-2}\sum_{j\in(a,c)}\sum_{t=2}^j(t^2-1)-q^2\right]+O_q(n^6).
\]
The inequality relaxes the box. For \(q=2k\) the bracket is \(k(4k^2-16k-5)/6>0\) when \(k\ge5\). For \(q=2k+1,\ u=k-4\ge0\) it is
\((4u^4+52u^3+230u^2+374u+123)/(3(2k-1))>0\).
This proves strict failure for all sufficiently large \(n\) at each fixed \(q\ge9\).

### Direct unrestricted clipping certificates

Replace each vertex by a transitive chain of \(v_i=Lw_i\) unit vertices, with complete links along path arcs. This remains acyclic. At internal position \(0\le j<v_i\) the doubled score is
\[
 R_i-2qj,\qquad R_i=L B_i+2s(v_i-1).
\]
The first \(m_i=\operatorname{clip}(\lceil R_i/(2q)\rceil,0,v_i)\) terms contribute \(m_i(R_i-q(m_i-1))\) to the sum \(P_+\) of positive parts. Subtract the full progression sum from this to get the contribution to \(P_-\), the sum of negative magnitudes.

| \(q\) | \(L\) | order | \(P_+\) | \(P_-\) | \(P_+-s^2P_-\) |
|---|---:|---:|---:|---:|---:|
| 7 | 56 | 148680 | 3866085924 | 107389388 | 67956 |
| 8 | 10 | 22710 | 116904302 | 2385162 | 31364 |
| 9 | 1 | 316996680 | 10447438019111192 | 163123951275600 | 7505137472792 |

More generally the positive quadratic failure implies failure of unrestricted clipping after sufficiently fine transitive refinements. A transitive chain has constrained minimum \(T^2/2\) because its excess is \(\sum_{i<j}(w_i-y_i)(sw_j+y_j)\), made zero by filling the box in order from the lower bounds. Thus (2) preserves \(E(0)\). Splitting each original mass into \(k\) equal chain masses bounds the quadratic penalty by \(s^2\sum w_i^2/(2k)\). A positive linear minimum then follows, which is exactly \((\sum w_iD_i^+-s^2\sum w_iD_i^-)/(s-1)>0\) on the refinement, using negative magnitudes. This argument does not produce \(Mw>0\) coordinatewise.

## 3. Tight powers, all shifts and all cutoffs

**Theorem.** Suppose a \(Q_q\) graph is circularly ordered and its outgoing intervals have a nondecreasing lifted right endpoint. Thus on labels lifted to \(\mathbb Z\), the arcs from \(i\) go to \(i<j\le R(i)\), with \(i\le R(i)<i+n\), \(R(i+n)=R(i)+n\), and \(R\) nondecreasing. Then \(E_K(r)\le0\) for every weighting and every shift. On \(C_{qk+1}^{1,\ldots,k}\) this proves the same for (1).

**Proof.** By homogeneity normalize \(W=1\) and first take all weights positive. Partition the mass circle of length one into consecutive intervals of lengths \(w_i\). On the interval of \(i\) let \(L(x)\) be the distance forward to the end of the interval of \(R(i)\), including the remaining part of \(i\). Thus \(L\) descends with slope \(-1\) between boundaries and has only upward jumps or zero jumps there. On that interval it ranges from \(d_i+w_i\) down to \(d_i\). Let \(F_L(t)=\Pr(L\le t)\) with \(x\) uniform. This distribution is continuous.

Write \(b=(1-r)/q\). It suffices to test \(0\le b\le1\), since outside the scalar box the corresponding corner gives a bound by its value at the endpoint (the corner excess is nonpositive by orientation for \(K\)). More explicitly at \(y=w\) the excess is \(-q w^\top(J-I-A-A^\top)w/(2(q-2))\), and at \(-sw\) it is \(s^2\) times this. Substituting \(y=w-qz\), \(0\le z_i\le w_i\), and minimizing each \(z_i^2/2+(d_i-b)z_i\) gives
\[
 -2E_K(1-qb)/q^2=V(b)
 =2\int_0^b F_L(t)\,dt+\frac{1-2\mathbb E L}{q(q-2)}-b^2.       \tag{3}
\]
Indeed the integrated term is \(\sum_i[(b-d_i)_+^2-(b-d_i-w_i)_+^2]\), and \(2\mathbb E L=2w^\top Aw+\sum_i w_i^2\).

For positive lengths \(t_1,\ldots,t_q\) summing to one, at least one of the consecutive jumps around the mass circle must exceed the available \(L\) at its start, apart from null boundary events. Otherwise the jumps give a closed walk on labels with possible steps within a label. Erase such steps. At least one label change occurs since no within-label step can cross the end of that interval. The resulting closed walk contradicts \(Q_q\). Translation of the starting point now gives
\[
 \sum_{j=1}^q F_L(t_j)\ge1.                                    \tag{4}
\]
Endpoint cases follow by continuity. In particular \(F_L(1/q)\ge1/q\). Between the essential minimum and maximum of \(L\), every open interval of levels is crossed downwards at least once since there are no downward jumps. Its preimage has at least its length. Hence \(F_L(t)-t\) is nondecreasing on that range. Above the maximum, \(F_L=1\). It follows that \(V'(b)=2(F_L(b)-b)\ge0\) on \([1/q,1]\). For a global minimum we can therefore take \(0\le b\le1/q\) with \(F_L(b)=b\), including \(b=0\) if needed. At \(1/q\) this follows from differentiability at an interior minimum of \([0,1]\).

Put \(s=q-1,\ h_0=1-qb,\ I=\int_0^b F_L(t)\,dt\). Take one jump \(u\) and \(s\) equal remaining jumps in (4). Integration yields
\[
 \int_{1-sb}^1(1-F_L(u))\,du\le s^2 I .
\]
For \(u\in[b,1-sb]\) take \(q-2\) jumps \(b\) and the two jumps \(u,1-(q-2)b-u\). Integrating the resulting symmetric pair of tails gives
\[
 \int_b^{1-sb}(1-F_L(u))\,du
 \le \tfrac12 h_0(1+(q-2)b).
\]
Adding the integral \(b-I\) below \(b\) proves
\[
 \mathbb E L\le b+(s^2-1)I+\tfrac12(1-qb)(1+(q-2)b)
 =\tfrac12+q(q-2)(I-b^2/2).
\]
This is \(V(b)\ge0\). Continuity gives zero masses. On a tight power the two forward and backward complementary windows of sizes \(ak,ck\) partition all other labels, so \(H_a+H_c^\top=J-I\). Formula (1) reduces to \(K\). Equation (2) gives arbitrary complete nesting. \(\square\)

This proof uses the no-downward-jump condition only to locate a minimizing threshold. The two bounds from (4) also certify any stationary threshold \(b\le1/q\) for general consecutive outgoing intervals. For nontight graphs the \(K\) conclusion alone does not bound the larger complementary objective from above.

## 4. TT-free graphs

### 4.1 A strict alternative to the proposed gradient LP

Use \(w=a+b/s,\ y=a-b,\ \kappa=(s^2+1)/(2s)\), \(a,b\ge0\), and let \(G_\kappa=F_s(y;w)\) for ordinary QUAD. Its Hessian \(L_\kappa\) is symmetric. With \(H=N+N^\top\), the first gradient block is
\[
 (I+A+A^\top)(a-b)+2(1+\kappa)A^\top b-H(a+\kappa b).
\]
The other is obtained by exchanging \(a,b\) and reversing all arcs. This follows by substitution. Let \(e=(\mathbf1,-\mathbf1)\). If \(v\ge0\) and \(L_\kappa v+\lambda e>0\), no nonzero \(z\ge0\) with \(e^\top z=0,\ L_\kappa z\le0\) exists, by taking its scalar product. Conversely, if no such \(z\) exists, separate the compact image under \(L_\kappa\) of the balanced nonnegative unit simplex from the closed negative orthant. The separating normal \(v\) must be nonnegative, and testing the simplex points \((e_i+e_{n+j})/2\) in standard basis notation gives \(\min_i(L_\kappa v)_i+\min_j(L_\kappa v)_{n+j}>0\), with the first minimum over the first block. This is precisely the condition that such a \(\lambda\) exists.

For a two-leaf out-star, \(N=0\). Summing the two gradient blocks forces \(Aa+A^\top b=0\), so only \(a\) at the center and \(b\) at the leaves can remain. The opposite blocks must then both vanish. Each leaf requires its \(b\) to equal the center mass, and the center requires the sum of the two leaf masses to equal that mass. This already forces zero at every \(\kappa\).

Here is a mixed obstruction with no nontrivial modules. Take
\[
 0\to1\to2\to3\to4,\qquad 5\to3,\quad 5\to6 .
\]
At \(s=2,\ \kappa=5/4\), take \(\lambda=-24669\) and \(v=(a,b)\) with
\[
 a=(37285,10756,10116,11240,0,0,35973),\qquad
 b=(1024,12052,0,10880,0,11484,0).
\]
The two blocks of \(4(L_\kappa v+\lambda e)\) are
\[
 (720,720,720,720,720,720,205992),\qquad
 (101844,720,73755,720,720,849114,720).
\]
Primeness is checked by closing each pair under external vertices distinguishing current members in either direction. Every module containing the pair contains its closure, and all closures are full. These certificates disprove the universal direction hypothesis only.

In the opposite direction \(a=b=\mathbf1\) works whenever each vertex has at least twice its unweighted in-degree and twice its unweighted out-degree in incident ordered strict second pairs. This follows directly from the blocks. The verifier tests this on nonbipartite Cayley examples and a toroidal grid, without assuming heredity of the certificate.

### 4.2 A balanced flow at \(s=1\)

**Theorem.** On every TT-free oriented graph at \(s=1\) there is a zero-total witness with \(F_1\le0\). At \(s=1\) property (P) holds if every strongly connected induced subgraph is regular in both directions with a common degree. This includes all TT-free DAGs and arbitrary TT-free links between singleton or directed-cycle strong components.

Use positive weights \(x\) on the support, with degrees computed there. Send \(f_{ij}=x_i x_j/\max(d_i,\ell_j)\) along each arc and take \(y_i=\sum_j(f_{ij}-f_{ji})\). The outgoing and incoming totals are separately at most \(x_i\). At a center of weight \(x_u=X\) and degrees \(d,\ell\), sample predecessor \(i\) and successor \(j\) independently in proportion to weight. Write
\[
 D'=d_i,\quad L'=\ell_j,\quad t=\min(D',L'),\quad
 p=d/\max(d,L'),\quad m=\ell/\max(\ell,D').
\]
An absent side contributes zero, with its neighboring degree infinite. Ignore isolates. Then \(y_u=X\mathbb E(p-m)\). The total arc weight equals the sum over centers of
\[
 X\mathbb E[dp-L'p^2/2+\ell m-D'm^2/2].
\]
Indeed an arc of endpoint degrees \(d_i,\ell_j\) gets coefficient \((d_i+\ell_j)/M-d_i\ell_j/M^2=1\) with \(M=\max(d_i,\ell_j)\). Subtract the divergence term and add the square using Jensen. Since \(X\le t\le D',L'\), the resulting integrand per unit \(X\) is at most
\[
 \ell p+dm-tpm\le \ell d/t
\]
by \((d-tp)(\ell-tm)\ge0\). The bound is zero on a pure endpoint. Summed over centers it charges \(x_i x_u x_j/\min(d_i,\ell_j)\) to each walk \(i\to u\to j\). The common middles have total mass at most the denominator. TT-freeness places the pair in \(N\), so its charge is paid once. This proves the balanced claim.

For a DAG and \(T\ge0\), remove mass \(t_i\) totaling \(T\) in topological order, exhausting a vertex before proceeding. Use the flow on \(x=w-t\), keeping the original \(N\) in the objective. The cross term of \(F_1(y+t;w)\) beyond \(F_1(y;x)+F_1(t;t)\) is
\[
 \sum_i t_i[y_i+(Ay)_i+2\ell_i-(A^\top y)_i-n_i],
\]
with degrees on \(x\). For \(t_i>0\) all predecessors have zero residual mass. The divergence summed on \(\{i\}\cup O(i)\) is at most total flow leaving it, at most the residual mass on \(N(i)\) by the incoming capacities and TT-freeness. Thus the bracket is nonpositive. Orientation gives \(F_1(t;t)\le T^2/2\). Reverse the graph and negate the witness for \(T<0\).

**Extension to cyclic components.** Fix \(0\le T<W\). Let \(t\) vary over \(0\le t\le w,\ \sum t_i=T\). Use \(x=w-t\) and the same flow \(y(x)\), setting zero-mass flows to zero. This is continuous since \(f_{ij}\le\min(x_i,x_j)\). Write \(g_i(t)\) for the bracket in the preceding cross term, using the original \(N\). There exists \(t\) minimizing \(u\mapsto u\cdot g(t)\) over this polytope at \(u=t\). Indeed project \(t-g(t)\) orthogonally onto the polytope and use Brouwer's fixed point theorem. The projection inequality at a fixed point gives exactly this minimization.

We show some \(i\) with \(t_i<w_i\) has \(g_i(t)\le0\). Choose a source strong component \(B\) of the positive residual support, regular of degree \(k\) internally by hypothesis. The sum of the internal contributions from \((A-A^\top)y\) over \(B\) vanishes. The internal contribution from \(2\ell\) is \(2k\sum_{i\in B}x_i\). It is covered by the internal \(n\)-terms, since at each vertex the forward and backward strict second sets inside \(B\) each have size at least \(k\) when \(k>0\), by TT-freeness applied at a successor and a predecessor. The assertion is immediate when \(k=0\).

For \(i\in B\) let \(S_i\) be its positive successors outside \(B\). The sum of \(y_i\) over \(B\) is the total flow sent from \(B\) to the \(S_i\)'s. For each \(i\), \(y(S_i)+\sum_{j\in S_i}f_{ij}\) is at most the flow leaving \(S_i\), by cancellation. This is bounded by the mass on external strict seconds of \(i\) since no positive successor of \(S_i\) returns to \(B\), and the incoming capacities hold. These terms are disjoint from the internal charge at that row. Thus \(\sum_{i\in B}g_i(t)\le0\). Every used coordinate \(t_j>0\) has \(g_j(t)\le g_i(t)\) for an unsaturated minimum on \(B\), or one could transfer mass from \(j\) to \(i\). Hence the cross term is nonpositive. The corner \(T=W\) is immediate, and reversal handles negative totals since the regularity hypothesis is symmetric.

### 4.3 All shifts at large \(s\), for each fixed weighting

**Theorem.** For every fixed weighted TT-free graph there is a finite \(s_0\) such that (P) holds for every real \(s\ge s_0\).

Delete zero masses, recalculating reach on positive support. If \(h\le0\), the witness \(y=(T/W)w\) works at every parameter because
\[
 F(y)=[s-(s-1)T/W]h+(T/W)^2\|w\|^2/2 .
\]
The empty case is immediate. Write \(p_i=d_i-n_i/2,\ \beta_i=n_i/2-\ell_i\), so \(D_i=sp_i+\beta_i\).

First, every nonempty induced graph on positive masses has a vertex with \(D_i\le0\), and one with \(p_i\le0\). A sink suffices. Otherwise use a terminal strong component and its stationary walk choosing each successor proportionally to weight. A positive stationary probability \(\pi\) exists, for example by taking a limit point of Cesàro averages and using irreducibility. For a stationary triple \(X\to Y\to Z\) compare the conditional law of \(X\) given \(Y\) with the law proportional to weight on all predecessors of \(Y\). Nonnegativity of relative entropy gives
\[
 0\le \mathbb E\log\frac{\pi_X w_Y\ell_Y}{\pi_Y d_X w_X}
    =\mathbb E\log\ell_Y-\mathbb E\log d_X.
\]
This is just the log inequality for two probability vectors, with equality only for identical laws. TT-freeness implies \(n_Y\ge d_Z+\ell_X\), counting the two directions separately. If \(D_Y>0\) everywhere then
\[
 d_Y>\frac1s\ell_Y+\frac{s-1}{2s}(d_Z+\ell_X).
\]
Taking logs and applying weighted AM–GM contradicts the expectation inequality and stationarity. The same argument with the half-sum alone excludes \(p_Y>0\) everywhere.

If \(p\ge0\) throughout, all inequalities in the half-sum argument are equalities on every nonsingleton terminal component. Equality in relative entropy excludes incoming edges from outside. Equality in AM–GM gives \(d_Y=d_Z=\ell_X\) on each internal triple. Thus \(d=\ell\) is constant there, \(n=2d\), and \(D=h=0\) on this isolated component. At each sink \(p\ge0\) forces \(n=0\), so every predecessor is a pure source. A mixed vertex outside the isolated components could follow a path to a sink, whose last predecessor would then have a predecessor, impossible. The rest consists of pure sources sending to pure sinks and isolates.

Here is a direct (P) proof for the pure part. Assign isolates to either side. Give sources capacities \(a_i=w_i\) and sinks capacities \(b_j=sw_j\), with totals \(A_0,B_0\). Greedily send flow \(f\) saturating at least one endpoint on every arc. Denote its row and column sums by \(u_i,v_j\) and its total by \(M_0\). For \(0\le T\le A_0\), if \(T>A_0-M_0\) scale the flow down to total \(A_0-T\). Use its updated sums and fill \(y_i=u_i+r_i\le a_i\) with \(\sum r_i=T,\ r_i\ge0\), and \(y_j=-v_j\). After scaling all sources are full, otherwise every edge still has a full endpoint. Each arc cost is therefore \(-(u_i+r_i)v_j\), by expanding \((a_i-y_i)(b_j-v_j)=0\). Furthermore
\[
 \sum_{i\to j}u_i v_j\ge\tfrac12\sum_{i\to j}f_{ij}(u_i+v_j)
 =\tfrac12(\sum u_i^2+\sum v_j^2),\qquad
 \sum_{i\to j}r_i v_j\ge\sum_i r_i u_i .
\]
Only \(\sum r_i^2/2\le T^2/2\) remains. For \(-B_0\le T\le0\) interchange the two capacity sides and signs in the same calculation. Above \(A_0\) fill sources and use nonnegative sink values, and below \(-B_0\) fill sinks to their lower bounds and use nonpositive source values. Arc costs are then \(y_i y_j\), so the scalar bound follows. Components combine by splitting \(T\) into feasible totals of the same sign. This proves the \(p\ge0\) case at all \(s\).

Otherwise choose \(p_v=-\delta<0\) and set
\[
 L=\big[(\delta/2)^2-(\delta/2-w_v)_+^2\big]/2>0 .
\]
It suffices to take \(s\ge1\) satisfying
\[
 s\delta/2\ge\beta_v+W,\qquad s^2 L\ge s h_++W^2/2 .          \tag{5}
\]
For \(0\le r\le W\), \(D_v+r\le-s\delta/2\) gives \(g_{w_v}(D_v+r)\ge s^2L\), covering \(C+g_W(r)\). For \(r\ge W\) the upper corner works by orientation.

For \(r=-sb\le0\), remove \(v\) first and then repeatedly remove a vertex with nonpositive induced score. Let \(B_i\) be the total weight removed before \(i\). Restoring earlier vertices increases its score by at most \(s B_i\), since strict two-step incidence on surviving labels can only grow. Therefore
\[
 g_{w_i}(D_i-sb)\ge s^2\int_{B_i}^{B_i+w_i}(b-t)_+\,dt.
\]
On the first interval \(b\) can be replaced by \(b+\delta/2\), improving the sum by at least \(s^2L\), since the improvement is nondecreasing in \(b\ge0\). The unmodified integrals sum to \(g_W(-sb)\) after multiplication by \(s^2\). This proves the claim by (5). For positive integer weights \(s\ge16W^2+1\) always suffices, since in the strict case \(\delta\ge1/2,\ L\ge1/32,\ \beta_v\le W,\ h\le W^2/2\). For arbitrary real weights the threshold can deteriorate as \(\delta\) or \(w_v\) tends to zero.

## 5. An allocation of the uniform backward score

Use unweighted \(d\)-out-regular \(Q_q\) graphs from now on, \(q\in\{3,4\}\), \(d\ge1\). Write \(O,I\) for out- and in-neighborhoods, \(H=H_2\), \(N(x)=H(x)\setminus O(x)\), \(Q(x)=\{z\in N(x):x\in N(z)\}\), \(k_w=|I(w)|\). Let \(T\) be the ordered pairs of distinct vertices incomparable by \(H\) that share a successor or a predecessor. Put
\[
 S_q(x)=(q-2)(|N(x)|-d)+{\bf1}_{q=3}|N(x)\setminus Q(x)|,\qquad
 d U_q=\sum_w\left(\sum_{x\in I(w)}S_q(x)+|T\cap I(w)^2|\right).
\]
The diagonal, \(H\cup H^\top\) and \(T\) are disjoint. Only reciprocal strict seconds overlap between the two reaches, and at \(q=4\) none do. Counting gives
\[
 n^2\ge n(qd+1)+\sum_x S_q(x)+|T|\ge n(qd+1)+U_q,
\]
since an ordered pair has at most \(d\) common successors.

At each root \(x\) write \(D=G[O(x)]\), \(M_x=\binom d2-|E(D)|\). For \(w\in D\) use
\[
 t_w=d_D^+(w),\quad e_w=|N(x)\setminus(\{w\}\cup O(w)\cup I(w))|,
 \quad a_w=t_w-e_w,\quad
 B_x=\frac{2M_x}{q-2}-\sum_{w\in D}a_w .
\]
The local symbols depend on \(x\). With \(V=\sum_w(k_w-d)^2\), the exact identity is
\[
 dU_q= V+(q-2)\sum_x B_x+
 {\bf1}_{q=3}\sum_{x\to w}|N(x)\setminus(Q(x)\cup I(w))| .       \tag{6}
\]
To see this, begin each center with \(k_w(k_w-1)\) ordered pairs. If \(h_{xw}=|N(x)\cap I(w)|\), subtract \(2(t_w+h_{xw})\) per arc \(x\to w\), restoring \(|Q(x)\cap I(w)|\) for double subtraction. Now \(|N(x)|=d-t_w+e_w+h_{xw}\), since \(O(w)\setminus O(x)\subseteq N(x)\). Substitute into the row terms and use \(\sum k_w=nd\) and \(\sum_{w\in D}t_w=|E(D)|\). This gives (6).

Let \(n_w=|N_2^D(w)|\) count strict second neighbors inside \(D\) and put
\[
 p_w=\min\{t_u:\operatorname{dist}_D(w,u)\le q-2\},
\]
including \(w\). Then \(a_w\le p_w\). For each such \(u\), its \(d-t_u\) external successors are in \(N(x)\) and cannot point to \(w\), by the short-cycle prohibition. At most \(d-t_w\) of them are successors of \(w\), so \(e_w\ge t_w-t_u\).

Call \(J_D\) the number of unordered nonadjacent pairs in \(D\) with neither two-step direction at \(q=4\), or the number of ordered nonadjacent pairs without the specified two-step direction at \(q=3\). Then
\[
 B_x=J_D+\sum_{w\in D}(n_w-a_w).                             \tag{7}
\]
Indeed there are no reciprocal strict seconds at four. At three both orientations of a missing edge are budgeted separately. If \(C_w=O_D(w)=O(x)\cap O(w)\) is empty or has a sink, \(p_w\le n_w\). In the nonempty case take that sink as \(u\), since all its successors in \(D\) lie in \(N_2^D(w)\). Thus **if every nonempty common successor set of an arc has a sink, \(dU_q\ge V\)**. This includes \(|C_w|\le q\), even with arbitrarily many TTs in the entire graph. Equations (6)–(7) also give quantitative tests when different roots have different signs.

## 6. Unrestricted in-degrees through \(d=q+3\)

**Theorem.** Every \(d\)-out-regular \(Q_q\) graph with \(q=3,4\) and \(1\le d\le q+3\) satisfies \(U_q\ge0\).

Write \(m=q+1\). For \(d\le m\) use the sink test. Otherwise \(d=m+h,\ h=1,2\). Call \(x\) bad if \(B_x<0\). Some \(C_w\) then contains a shortest cycle, chordless by minimality. Its length is \(m\) or \(m+1\). In the latter case \(D\) is this cycle plus a vertex pointing to all of it. All \(p\)'s are one and the cycle's missing pairs alone give \(2M_x/(q-2)\ge d\), impossible.

For a cycle \(C\) of length \(m\) call the other \(h\) vertices heads. At least one head points to all of \(C\). The complete list of possibilities with \(\sum p_w>2M_x/(q-2)\) is as follows.

* All heads send to all of \(C\), and two heads, if present, are adjacent.
* Only at \(q=4,h=2\), one arrow in the preceding pattern is missing.

In both patterns no cycle vertex sends to a head and every \(p_w=1\). For \(h=1\) this is immediate. For transparency the finite proof for \(h=2\) is specified below. It checks \(3^{m+1}\) words, with at most 729 words per cutoff. Use labels \(0,\ldots,m-1\) for the cycle, \(m\) for the full head and \(m+1\) for the extra vertex.

~~~text
for word in {-1,0,1}^(m+1)
    start with the cycle and all arcs from m to the cycle
    for i = 0,...,m
        insert (m+1,i) if word[i]=1 and (i,m+1) if word[i]=-1
    discard if any arc has a return walk of length at most q-1
    compute t, M and p by forward unions in this graph
    if (q-2) sum(p) > 2M
        check no negative letter in the first m positions
        check every p is 1
        record 2M/(q-2) - sum(p) = number of zero letters - 2
~~~

At three the only recorded value is \(-2\) twice. At four there are two \(-2\) and eleven \(-1\). This exhaustive step is implemented in `classify`. The inequality on \(p\) is necessary for badness and uses only \(D\).

Write \(b=-B_x\in\{1,\ldots,h\}\). The cycle has \(m(q-2)/2\) missing pairs. Thus \(\sum_{w\in D}(1-a_w)\le h-b\le1\), with zero slack for the missing-arrow pattern. Each \(c\in C\) has \(t_c=1\), so \(\sum_{c\in C}e_c\le1\). Let \(A_0\) be the union of their external successors. Except possibly one, each element of \(A_0\) is adjacent by arcs to all of \(C\). Such an element receives from the whole cycle, since mixing directions would give a directed triangle along a consecutive pair. As every \(c\) has \(d-1\) external successors, even a possible exceptional element must be common to all. Hence \(|A_0|=d-1\), and none of \(A_0\) can send to a head, again by triangles.

For a head \(w\),
\[
 e_w\ge |A_0\setminus O(w)|
 =t_w-1+|O(w)\setminus(D\cup A_0)|.
\]
Consequently there are at least \(b\) distinct heads pointing to the whole cycle with all successors in \(D\cup A_0\). Indeed in the full pattern at most \(h-b\) heads fail the external condition, and in the missing-arrow pattern there is at least one full head and zero slack. Give one unit of charge from \(x\) to each of \(b\) such heads.

For a charged \(w\), the graph \(D_w=G[O(w)]\) is \(C\) plus either one or two vertices of \(A_0\), or the other head \(u\) and one vertex \(z\in A_0\). In each case its only directed cycle is \(C\). In the first case a sink in the extra set is reached in at most one step by every vertex (allowing distance zero), so \(B_w\ge m\). In the second case \(z\) is a sink reached in at most two steps by all. At four this suffices. At three, if \(u\) misses \(z\), its \(p\) is at most one via a cycle vertex, and the missing pair \(uz\) more than pays this unit. Hence \(B_w\ge m\) always. In particular charged heads are disjoint from bad roots.

Let \(R_w\) count charges received and \(L_w=(R_w-m)_+\). It remains to pay \((q-2)\sum L_w\) in (6). Distribute each \(L_w>0\) equally to the \(m\) vertices of the unique cycle of \(D_w\). At a vertex \(c\) receiving from \(t\) heads let \(L\) be the sum of their \(L_w\)'s before division. If \(t=1\), the \(m+L\) charging roots, the head itself and the cycle predecessor all point to \(c\) and are distinct. A charging root is outside that cycle since it points to the entire cycle. Thus \(k_c\ge d+L\). If \(t\ge2\), each root charged at most twice, so \(k_c\ge t+(tm+L)/2\ge d+L/2\). For positive integer \(L\),
\[
 (k_c-d)^2\ge\lceil L/2\rceil^2\ge L/2\ge (q-2)L/m .
\]
This pays precisely the required distributed charges on summing, proving the theorem.

## 7. Common successors inducing cycles, at arbitrary degree

**Theorem.** Suppose every arc's common successors induce either an acyclic graph or a chordless directed cycle, with no additional vertices in the cyclic case. Then \(U_q\ge0\) for \(q=3,4\). In particular a common successor bound of \(q+1\) suffices. There is no bound on \(d\).

By §6 we may assume \(d>q+3\). Work in \(D=G[O(x)]\) and (7). If \(a_w>n_w\), the set \(C=O_D(w)\) must be a chordless cycle. Put \(R=N_2^D(w)\). Each \(c\in C\) has \(t_c\le1+|R|\), and \(a_w\le p_w\le t_c\). Therefore
\[
 a_w=n_w+1,\qquad O_D(c)=\{\operatorname{next}_C(c)\}\cup R
 \quad(c\in C).                                               \tag{8}
\]
Thus a negative summand in (7) costs just one. Group these vertices \(w\) by their cycle \(C\), calling them heads for this section. Distinct cycles arising this way are disjoint. Indeed if they share \(c\) with different next vertices, each next vertex belongs to the other's \(R\) in (8), forcing opposite arcs. Equal next vertices propagate around the cycles. Within a group any two heads are incomparable in two steps in \(D\), because a head points only to \(C\) and no vertex of \(C\) can point to another head of that group. A group of size \(r\) thus costs at most \(r-\binom r2\le1\) at four, or \(r-2\binom r2\le1\) at three, after using just its own head gaps.

If \(R\ne\varnothing\), it induces an acyclic graph. Otherwise the common set \(O_D(c)\) would contain a cycle and a further vertex dominating it. For a sink \(z\) of \(R\), each \(c\in C\) has \(p_c\le t_z\) and \(n_c\ge1+t_z\). Its second neighbors include the next-next cycle vertex and every successor of \(z\) in \(D\), which is outside \(C\cup R\). Such a group therefore pays its own deficit with at least \(|C|-1\) spare units. These surpluses use disjoint vertices.

The cycles with \(R=\varnothing\) are terminal in \(D\). Two distinct terminal cycles supply all cross pairs as gaps, easily paying one unit per cycle whenever there are at least two (already \(\binom t2 m^2\ge t\) for \(t\ge2,\ m=q+1\)). The internal gaps of a terminal cycle of length \(l\) are \(l(l-5)/2\) at four and \(l(l-4)\) at three. None of these gap counts overlap the within-group head gaps because terminal cycle vertices have \(t_c=1\) and cannot be heads. Consequently \(B_x<0\) requires exactly one group, terminal of length \(m\), with \(B_x=-1\). There is no slack in any other term of (7). There is one head at three, and one or two at four.

At three any further vertex \(y\) outside the cycle and its head would have to send to all the cycle to avoid an ordered gap from a cycle vertex. It would also have to be adjacent to the head or reachable from it to avoid a gap in that direction. The latter is impossible by terminality, so \(y\) would have to send to the head. Then \(O_D(y)\) contains the full cycle plus another vertex, prohibited. This would force \(d=5\), already covered.

At four denote the one or two heads by a set \(H_0\), with \(r=|H_0|\), and all remaining vertices of \(D\) by \(P\). Each \(y\in P\) must reach every head and every cycle vertex in at most two steps, since no gap remains and the reverse directions are impossible. It misses at least one direct cycle target, since it has to send outside the cycle to reach a head and \(O_D(y)\) cannot contain the cycle with extras. As \(p_y\le1\) via the cycle, zero slack implies \(n_y=a_y=1\). Hence \(y\) misses exactly one cycle vertex and points directly to all heads. Any two vertices in \(P\) are adjacent since their strict seconds are already used. This makes \(P\) a transitive tournament, as directed triangles are forbidden.

Each cycle vertex has \(a_c=t_c=1\) by zero slack. The argument of §6 gives a common set \(A_0\) of \(d-1\) external successors. No element of \(A_0\) can point to any member of \(D\), since every such member has a cycle successor. The same estimate \(e_y\ge t_y-1+|O(y)\setminus(D\cup A_0)|\) holds on \(P\cup H_0\), and \(a_y=1\) forces all external successors into \(A_0\).

Charge one unit per bad root \(x\), split equally among its heads \(w\). In \(D_w\) there is now \(C\) pointing completely to an acyclic subset \(A'\) of \(A_0\) of size \(d-5\). A cycle in \(A'\) would violate the hypothesis for \(O_{D_w}(c)\), which also contains the next cycle vertex. Thus \(C\) is uniquely determined by \(w\). A sink of \(A'\) gives \(p_c=0\) on the cycle while \(n_c\ge1\). The other vertices have acyclic successor sets inside \(D_w\), so \(B_w\ge5\).

Let \(R_1,R_2\) be the counts of charging roots at a fixed \(w\) with one or two heads respectively. If \(R_1>0\), select one such root with one head. Its last vertex \(v\) of \(P\) exists since \(d>7\). The out-neighborhood of \(v\) consists of \(w\), four cycle vertices forming a directed path, and \(d-5\) vertices of \(A_0\). The path points completely to the latter set, which is acyclic by applying the hypothesis at an arc \(v\to c\) with \(c\) having a path successor. No vertex of the latter set sends to \(w\) or the path. Thus \(D_v\) is acyclic with unique source \(w\), making \(v\) private to \(w\), distinct from any bad root or charged head. Its four path vertices all have \(p=0\) via a sink of the latter set. The three missing pairs among them each give one unit via a strict second or a gap in (7), and the other terms are nonnegative by acyclicity. Hence \(B_v\ge3\).

Finally \(k_w\ge R_1+R_2+d-6\) when \(R_1>0\), using the selected \(P\), whose vertices all miss a cycle target and so cannot be charging roots for \(w\). The available eight units from \(w,v\) leave at most \((R_1+R_2/2-8)_+\) units. Twice this is bounded by \((k_w-d)^2\), since for integers \(j>8\), \((j-6)^2\ge2(j-8)\). If \(R_1=0,\ R_2>0\), similarly \(k_w\ge R_2+d-7\), using the \(P\) of a two-head root. The five units from \(w\) leave twice the residual at most \((R_2-10)_+\le(k_w-d)^2\). These use the variance at distinct heads only. Equation (6) proves the assertion.


## 8. Reproducibility and search scope

Run from the repository root with

~~~text
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/verify_astra_w2_4.py
~~~

The direct verifier run completed in 7.3 seconds with exit code 0 and no warnings. A separate timed replay measured 16,016 KiB peak resident memory. Timings are machine-dependent. The script uses integer bitsets, integer arithmetic and Python fractions. There are no solver calls, data downloads, input files or cache writes. The classifications in §6 are exhaustive finite checks. The other graph searches are regression and stress tests, not proofs by enumeration of unrestricted classes.

### Shifted profiles

The verifier sweeps \(8E\) as a polynomial of degree at most two in \(t=2r\). For a doubled score \(z\), the doubled optimizer clips \(z+t\) at \(-2sw_i,2w_i\). The scaled gain is affine on the two outer pieces and \((z+t)^2\) inside. Crossing a knot \(k\) adds or subtracts \((t-k)^2\). The sweep checks knots and stationary points of concave pieces, including the scalar gain, and reevaluates the winning argument directly. It also verifies the two-cap formula with the actual complementary \(Z\) independently at two thresholds on the explicit failures and sampled prime graphs.

* 1,000 full TT-free profiles used the mixed tree, directed grids with and without wrap, two nonbipartite circulants and 45 generated oriented trees. Four weightings per graph were checked at \(s=1,2,5,32,1024\). The zero-total flow inequality was also evaluated directly.
* 168 full \(s=2\) profiles used seven prime, irregular, strong \(Q_3\) graphs, each with 24 weightings. Start with the steps \(1,\ldots,k\) on \(3k+4\) labels, \(2\le k\le8\). Vertex 0 points to a separate directed square in full and the first square vertex points to 3. Thus \(O(0)\) contains a cycle and \(I(0)\) induces a transitive tournament. The verifier checks primeness, strong connectivity, girth and the incoming arc count.
* 400 tight powers and weighting combinations were checked under (1) at \(3\le q\le10,\ 1\le k\le5\), plus 400 induced restrictions at the \(K\) endpoint. All the profiles in these three bullets were nonpositive.

### Packing search

Seeds are near-tight consecutive-step powers, a nonconsecutive circulant on 31 vertices with steps \(1,2,4,5,7\), rings of power blocks with cyclically shifted omitted links, and two families with a short cycle under one or two heads, common exits and a return link diverted to roots. For Eulerian moves exchange two targets while preserving column sums. For unrestricted moves replace a single target. Each seed is checked for short cycles, and after a move any new forbidden cycle must contain an inserted arc, so it suffices to test each such arc for a return in at most \(q-1\) steps. Both forward and reverse reach from vertex zero must be full. Strong connectivity and out-regularity are maintained.

The score minimized is the integer \(dU_q\) computed directly from predecessor sets. The search accepts nonincreasing moves and uses the integer test \(R\bmod (T+\Delta)^3<T^3\) on uphill moves of cost \(\Delta\), with a decreasing integer temperature \(T\) and a deterministic Park–Miller sequence \(R\). The counts below include valid proposals whether accepted or rejected, with repetitions possible. Minimum values exclude the initial seeds. Separate tight controls with \(1\le d\le9\) attained zero at each cutoff.

| cutoff | Eulerian proposals | irregular proposals | accepted | proposals with a negative row | minimum Eulerian \(dU_q\) | minimum irregular \(dU_q\) |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 770 | 3704 | 2019 | 35 | 192 | 71 |
| 4 | 807 | 3141 | 1364 | 31 | 500 | 10 |

At periodic audits the script recomputes (6), the local \(p\)-bound, the order upper bound on the score and the full girth test. Calling a proposal dense when its TT count is at least \(nd(d-1)/4\), the audited samples contained 70 Eulerian and 41 irregular prime dense proposals at three, and 73 and 40 at four. At least one quarter of vertices had in-degree below \(d\) on 46 audited proposals at three and 37 at four. No negative global score was found. Nothing here rules out a negative score outside the proven classes.

### Local antecedents

The starting definitions and comparisons are in [Astra U5 §§1–5](../astra_u5_all_s_quadpe_and_beyond_ttfree_ch3/report.md), [Astra U6 §6](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md), [Astra U4 §§1–3](../astra_u4_non_eulerian_ch4_and_doubly_reg_allq/report.md) and [Cycle 6 Carbon §3](../cycle6_carbon_purelinear_ccq_and_bidir_closure/report.md). The central-threshold interval calculation is also discussed in [Turn 52 §4.2](../dag_turn52_global_datg.md). The arguments here use no external order theorem.
