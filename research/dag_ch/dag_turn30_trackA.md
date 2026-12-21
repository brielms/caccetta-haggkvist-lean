# Turn 30 · Track A · Reusing gap charges, asymmetric deletions and signed prices

**PROVED.** The price-independent shipment test is equivalent to the all-price assertion at each fixed input. The direct separating price below works at every radius. Two different lists of exits allow repeated gap charges on Z31edit at three. A five-cycle of **sets** gives Z63extra at four. Both conclusions hold at radius one for all weights, all prices and arbitrary nesting. They also hold for all admissible abelian Cayley graphs with unique nonzero ordered differences of generators, at their respective cutoffs. The binary family has a two-step proof at **every** cutoff from five up.

**KILLED.** Strict separation of the two packing polytopes is possible even on a saturated prime. Pure packing pivots can leave strict stationary deficits, even on strong primes. Nonnegative sink prices fail in both orientations on a strong prime with sinks in all adjacent intersections at four, and on $K_4$-free graphs at every cutoff from five up.

**PROVED.** A stronger packing separation places the normalized cover between the polytopes. An asymmetric expansion argument excludes the singleton packing branch on a class of balanced deletions of arbitrary depth. Conditioning admits exact combinatorial packing pivots and a linear strengthening for every positive definite two-pair block. Signed prices recover the paired-law exclusions on the counterexamples. At three even unsigned prices suffice on all regular graphs with the adjacent-intersection sink property.

**OPEN.** These are partial closure results. Unrestricted CH, the unrestricted functionals, the general one-slack reduction and one-round termination remain open. Finite searches here refer to the [offline lab](dag_turn30_trackA_lab.py). No order sweep is used to infer an infinite assertion.

## 1. Shipment duality and the implications

Use a nonempty finite oriented graph with no directed cycle of length at most $q\ge3$. Rows of $A$ are tails. Put $O_i=\{j:A_{ij}=1\}$, $I_i=\{j:A_{ji}=1\}$ and write $F_i$ for the gap set. Use
\[
 h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad L=I+(q/h)F,\quad
 \kappa=2/(qh),\qquad hL=qJ-B-B^T .
\]
For $x\ge0$ of mass one write $\rho=x^Tx$, $K=(1-\rho)/2$, $T=x^TFx/2$, $E=x^TAx=K-T$, $c=Ax$ and $C=\kappa T$. Let $P_r(x)$ be the set of column marginals of nonnegative arrays with row sums $x_i$, row $i$ supported on the directed ball $B_r(i)$ including its center. Thus
\[
 W_r(v)=\sum_i x_i\min_{j\in B_r(i)}(c_j+v_j)
       =\min_{u\in P_r(x)}u^T(c+v).
\]

### Theorem 1 · PROVED · A failed quadratic program gives the price itself

For every $r\ge1$,
\[
 \forall v\ge0,\quad W_r(v)^2\le \|v\|^2+C
 \quad\Longleftrightarrow\quad
 \min_{u\in P_r(x)} H(u)\le C,\qquad H(u)=(u^Tc)^2+C\|u\|^2 . \tag{1}
\]
The forward implication at radius one also follows from the optimal-price argument in [Turn 23, §3](dag_turn23_trackA.md). Here is a direct QP proof. For sufficiency use $W_r\le\sqrt{C(1-\|u\|^2)}+\|u\|\|v\|$ and Cauchy. Conversely the feasible set is compact. At a minimizer $u$ put $a=u^Tc$. If $H(u)>C$ then $a>0$ since $u$ is a probability. The first variation says $u$ minimizes the linear cost $ac+Cu$. Set $v=Cu/a$. Then
\[
 W_r(v)=H(u)/a,\qquad W_r(v)^2-\|v\|^2-C=H(u)(H(u)-C)/a^2>0.
\]
This proves necessity, including $C=0$. Strict convexity in the marginal holds for $C>0$. At $T=0$ the occupied labels form a transitive tournament. Its sink is available from every occupied root and costs zero against $x$. Thus degeneracy is harmless.

**KILLED.** Failure of the QP while the same input passes every price is impossible, even if shipments depending on the price are allowed. A fixed matrix working for *every input* is a different demand, disproved in §3.

Holding at the roots works when $T\ge hK/q$, since $(K-T)^2\le 2\kappa TK$ there. At mass $N$ the all-price bound has right side $N^2(\|v\|^2+\kappa T)$ by scaling. Use $v=(b\mathbf1-qAx)_+/q$, $b\ge0$, to obtain
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\ge b^2.
\]
The zero input is immediate. On $z\ge0$, $Bz\ge\mathbf1$ the residual at one is at most $z$, so $Q(z)=z^TLz\ge1$. At $Z=\mathbf1^Tz$ we have $hQ(z)\le qZ^2-2Z$. A cover of mass below one is impossible. Minimum outdegree $d\ge n/q$ would give such a cover by taking every coordinate $1/(1+qd)$.

## 2. Two incidence theorems for overlapping exits

In this section an exit is a successor. For a list $j_1,\ldots,j_k$ at $i$ put $D_{il}=O_i\cap O_{j_l}$. Each exit costs $x(D_{il})$ internally. The rest of its cost lies in $F_i$ by exclusion of returns of length at most three. For a matrix $U$ indicating a list of distinct exits in each row, write $m=UA+(UA)^T$. This counts two-step walks through the selected first exits, in both directions together.

### Theorem 2 · PROVED · Repeated products at three

Use two lists of four exits per row, a uniform list $U$ and a local list $V$. The following are sufficient for (1) at $q=3,r=1$.

* Different uniform lists meet in at most two labels. The uniform counts $m_{ij}$ are at most one on adjacent pairs and five on gaps. Call a pair **tight** if $m_{ij}>4F_{ij}$.
* In a local row the four $D$ sets are disjoint. The two products $D_1\times D_3$ and $D_2\times D_4$, viewed as unordered pairs, consist of gaps. Write $\mathcal G_{ip}$ for these two sets of gaps, $p=1,2$.
* Two local lists meet in at most two labels. For distinct rows $i,j$, at most one of the four intersections $\mathcal G_{ip}\cap\mathcal G_{jl}$ is nonempty. On a tight pair the lists meet in at most one label and all four intersections are empty.

There is no bound on how many rows can use one gap beyond these pairwise tests.

**Proof.** Let $K'$ be the sum of $x_ix_j$ over tight unordered pairs and put $\tau=\sqrt T$. We may assume $T<K/3$ by holding. The uniform shipment costs at most $K'/4+T$ and its norm squared is at most $\rho/4+2K/8=1/4-K/4$. It works if
\[
 K'/4+\tau^2\le\tau\sqrt{1/2+K/6}.
\]
This holds on $(1-\sqrt{1-2K'})/(2\sqrt2)\le\tau\le\sqrt{K/3}$. At the lower endpoint the left side equals $\tau/\sqrt2$. At the upper endpoint use $K'\le K$ and $41K\le24$. The difference is convex. The interval is ordered since its lower endpoint squared is at most $K'/4$.

For the remaining range send half of each row to each local pair. If its internal costs are $a,b$, use conditional probabilities $b/(a+b),a/(a+b)$, with equal halves at zero denominator. Write $P$ for their squared norm, $d_{ip}^2=1/2-P/4$. The contribution of this half-row to the internal mean is at most
\[
 \sqrt{2/3}\ d_{ip}\sqrt{ab}.
\]
Off zero, the difference of the squared bound and $(ab/(a+b))^2$ is $ab(a-b)^2/[6(a+b)^2]$. Also $d_{ip}^2\le3/8$ and $\sum_p d_{ip}^2=1-\|u_i\|^2$ for the full local law $u_i$.

Index a vector $g$ by unordered gaps and give $\{k,l\}$ entry $\sqrt{x_kx_l}$. On each product take $e_{ip}$ equal to the restricted $g$ divided by its norm, or zero if that norm vanishes. Then $\sqrt{ab}=\langle e_{ip},g\rangle$. Consequently the total internal cost is at most $\sqrt{(2/3)DT}$ with
\[
 D=\left\|\sum_i x_i\sum_p d_{ip}e_{ip}\right\|^2 .
\]
Within one row the two vectors are orthogonal. Across rows the inner product of the two sums is at most $3/8$ and is zero on tight pairs. Hence
\[
 D\le 3\rho/4+3(K-K')/4\le 3(1-2K')/4,\qquad
 1-\|u\|^2\ge D+3K'/2,\quad u=\sum_i x_i u_i .
\]
Indeed each local probability is at most $1/2$, so the row inner product in destination space is at most $1/2$, or $1/4$ on tight pairs. In the first case the remaining $1/2$ pays the product inner product $3/8$. In the second the full $3/4$ remains. This is where reuse is paid for.

The external contribution is at most $2T$. The decreasing difference of square roots gives
\[
 \sqrt{2/3}\big(\sqrt{D+3K'/2}-\sqrt D\big)
 \ge (1-\sqrt{1-2K'})/\sqrt2\ge2\tau .
\]
Multiplying by $\tau$ proves (1). $\square$

**Z31edit.** Work modulo 31 with steps $1,2,3,4,8,9,16,17$. Add $0\to5$ and remove $5\to14,22\to0$. Use the translates of $(3,4,9,17)$ except at the following roots, where the entries are absolute labels.

| Root | Local | Uniform |
|---:|---|---|
| 0 | 3,5,9,17 | 3,5,9,17 |
| 5 | 8,9,13,22 | 8,9,13,22 |
| 22 | 25,26,30,8 | 25,26,30,8 |
| 28 | 1,5,6,30 | 1,5,6,14 |

The only row pairs reusing products are $(0,1),(27,28),(28,29)$. The lab checks the hypotheses by forming every product and checking every pair of rows. This proves the full radius-one result, including weights supported on the edited incidences.

### Theorem 3 · PROVED · Five sets at four

At $q=4$ select five distinct exits per row. Require their five internal sets $D_l$ to be disjoint within the row. In cyclic order, each $D_l\times D_{l+1}$ must consist entirely of gaps, and all such products over all rows must be disjoint as sets of unordered gaps. Different exit lists must meet in at most one label. Require at most three selected two-step walks on any gap. Then (1) holds at radius one. Extra exits and multiple labels in a set are allowed.

**Local calculation.** Put $a_l=x(D_l)$ and $T_i=\sum_l a_l a_{l+1}$. There is a law $u_i$ on the five exits of cap $1/3$ and internal mean $c_i$ with $4c_i^2\le T_i(1-\|u_i\|^2)$. We include the calculation underlying [Turn 27, Theorem 2](dag_turn27_trackA.md) since only the cycle of costs is needed.

Sort the five values as $a\le b\le c\le d\le e$. If $c=0$ use the cheapest three uniformly. Otherwise scale to $c=1$, put $r=(a+b)/2$, $s=d+e-2$. Then $T_i\ge H=1+4r+2rs$. Flattening $d,e$ to one gives $1+4r$ if the cheapest two are separated, with an extra $(1-a)(1-b)$ if adjacent. Restoring increments costs at least $a+b$ per unit. Uniform on the cheapest three works for $3H\ge2(2r+1)^2$. Otherwise $r>2/3$ and $0\le s<(8r^2-4r-1)/(6r)\le1/2$. Give the cheapest two each
\[
 z=\min(1/3,1-4r/(2r+3+s))
\]
and the other three each $(1-2z)/3$. Here $z\ge1/5$. Without clipping, $H-4c_i^2/(1-\|u_i\|^2)=4(1-r)^2+2(1-r)s+s^2/3$. With clipping the required difference after clearing factors is
\[
 5H-3(2r+1+s/3)^2=-12r^2+8r+2+(6r-2)s-s^2/3 .
\]
It increases in $s$ here. At the lower endpoint $\max(0,4r-3)$ use the unclipped result if $r\ge3/4$. Otherwise the quadratic at zero is positive at both ends of $[2/3,3/4]$ and concave.

**Global calculation.** Holding leaves $T<K/2$. Uniform shipment costs at most $(E+3T)/5=(K+2T)/5$ and has squared norm at most $1/5$. If it fails then with $\tau=\sqrt T<1/2$,
\[
 \tau<2K/(\sqrt5+\sqrt{5-8K})
\]
by solving $K+2\tau^2>\sqrt5\,\tau$. Now $\sum T_i\le T$ and $D=\sum x_i^2(1-\|u_i\|^2)\le4\rho/5$. Local shipment has internal cost at most $\sqrt{DT}/2$. Its external cost is at most $T$ because two opposite two-step walks would close a four-cycle. Cross inner products are at most $1/9$, so $1-\|u\|^2\ge D+16K/9$. Finally
\[
 \sqrt{D+16K/9}+\sqrt D\le(4/9)(\sqrt5+\sqrt{5-8K}).
\]
Indeed $D+16K/9\le8/9<80/81$ and $D\le16(5-8K)/81$. Rationalizing the difference gives $\sqrt{D+16K/9}-\sqrt D\ge2\tau$, as required. $\square$

**Z63extra.** Take steps $1,2,4,8,16,32,3,17,33$ modulo 63. Translate the list $(3,8,33,4,17)$. Its internal sets at zero are $\{4\},\{16\},\{2,3\},\{8\},\{33\}$. The products have distinct absolute cyclic differences $12,14,13,6,5,25,29$. The lab checks girth, all intersections, products and walk bounds. This proves radius one at four.

## 3. Unbounded classes and a limitation of fixed shipments

### Theorem 4 · PROVED · Bounded common neighborhoods and abelian Cayley graphs

At $q=3,4$ suppose any two distinct rows have at most one common head, every $O_i$ contains a directed cycle, and the total two-step count on each gap is at most five at three or three at four. Then (1) holds at radius one. This is a $K_4$-free class since a clique must be transitive and the first two vertices of a four-clique would share two exits.

**Proof.** A row within $O_i$ has at most one internal successor. Thus on the chosen cycle its successor is its only internal exit. At three choose four consecutive members in order. Each opposite pair of their successors is a gap, since the cycle has length at least four and no chord can leave a cycle member. At four choose five consecutive members in order $0,2,4,1,3$ relative to the segment. Consecutive costs in that order are gaps even when the cycle has length five. No gap can be charged from two roots, because that would give two common heads. Apply Theorem 2 with coincident lists or Theorem 3.

In particular let $S$ be a connection set in any finite abelian group and assume every nonzero difference of members of $S$ has at most one ordered representation. Then every admissible such Cayley graph satisfies (1) at radius one at three and four. Indeed two translates meet in at most one point. A sum has at most two ordered representations, since $a+b=c+d$ with $a\ne c$ implies $(a,c)=(d,b)$ by difference uniqueness. Both directions together have at most four walks, and at four only one direction is possible. If $S$ contains no sink in its induced graph, following successors gives a cycle and the preceding result applies. If it has a sink $s$, translate by $s$. This permutation sends every root to a row whose exits are gaps of the root. Its cost is at most $2T$ at three and $T$ at four, using the same return exclusion. Its squared norm is $\rho$. When holding fails, $T<hK/q$ and $(2T/h)^2\le\kappa T(1-\rho)$. The empty connection set is immediate. $\square$

**Vertex-transitive extension.** The same conclusion holds on every vertex-transitive graph satisfying the two numerical incidence bounds in the first paragraph, without the cycle hypothesis. If there is a local sink, take uniform probabilities over all local sinks in each row. This equivariant stochastic matrix has constant column sum, hence is doubly stochastic. Its target rows have only gap exits. Each direction of a gap carries at most one unit of row probability, and at four only one direction can occur. Thus the preceding norm and cost proof applies. If there is no local sink, every nonempty outgoing neighborhood contains a directed cycle. This argument needs no group representation.

### Theorem 5 · PROVED · A two-step law through shortcuts at arbitrarily high cutoff

In any graph a doubly stochastic matrix $M$ supported on the allowed balls suffices, together with holding, if
\[
 h(MA+A^TM^T)\le 2F\quad\text{entrywise}. \tag{2}
\]
Indeed $u=M^Tx$ has norm at most $\|x\|$ by Jensen and its cost is at most $2T/h$. For a version with no column constraints take at least $m$ available targets per root, each with its entire outgoing set in the root's gaps. Choose $m$ uniformly. If every label has indegree at most $d$ and $m(m-1)\ge h^2d^2$, this also suffices. The marginal has squared norm at most $1/m$ and cost at most $2dT/m$. Substitute $T<hK/q\le h/(2q)$ into the square of this bound. This version allows arbitrary collisions.

For $m\ge6$ take the cyclic graph modulo $2^m-1$ with steps the $m$ powers of two from $1$ to $2^{m-1}$. At **every** $5\le q\le m-1$ it satisfies (1) already at radius two. There is a shortcut $a+a=2a$ at every generator and every outgoing neighborhood is sinkless. The girth is $m$. Indeed carrying repeated bits cyclically decreases the number of summands and preserves the residue until the bits are distinct. A nonempty representation of zero with distinct bits needs all $m$, and all $m$ suffice.

Translate uniformly by the set $R$ of sums of two cyclically nonconsecutive distinct bits, of size $m(m-3)/2$. These are two-step targets. Adding one generator produces weight three or, following one carry, weight two. A carry cannot propagate because the initial bits were separated. Thus all endpoints are gaps. Each weight-three result has at most three preimages as a translate and last step. For weight two there are at most two, by specifying the carried bit. Opposite residues are binary complements, so both signs together have at most six representations. Hence $6h\le6(m-3)\le2|R|$, proving (2). The two-step conclusion implies the requested radius $h$ by inclusion. $\square$

**KILLED · Even unlimited radius cannot give one fixed shipment matrix on every $K_4$-free graph.** A stochastic $M$ working in (1) for every input must have $(MA)_{ik}=0$ whenever $k=i$ or $k$ is adjacent to $i$. Test a point mass and then the half-half measure on an adjacent pair, for which $T=0$. Thus every used target must have all exits in $F_i$. On the prime cyclic graph modulo 15 with steps $1,2,4,8$ there is no such target at any root. At zero the difference set $S-S$ contains $0$ and all nonzero residues except $5,10$. At $5,10$ adding respectively $2,1$ reaches $7,11$, both predecessors of zero. The lab checks every pair directly. The graph has girth four, has unique nonzero differences and passes Theorem 4. This separates fixed shipments, including any fixed clean-walk scheme, from the input-dependent law. It leaves general adaptive vertex-cover methods open.

**Substitution.** All radius conclusions pass to arbitrary finite nested complete substitutions at the same cutoff and radius. In a block of mass $X_i$ use outer price $v_i^*=\sqrt{\|v|_i\|^2+\kappa T(i)}$ with internal gap cost $T(i)$. The internal mean of the minima divided by $X_i$ is at most $v_i^*$ when $X_i>0$. Its least row score is also at most $v_i^*$, including when $X_i=0$. Add the common external outgoing mass. Every row of another block reachable within the outer radius is available from each root in the source block. Thus its total contribution is at most $X_i$ times the outer minimum. Summing and splitting gaps proves the assertion. A short cycle crossing blocks would project to a short closed walk.

## 4. Covering failures and packing separation

Choose a least order of failure of $Q$ among legal graphs at fixed $q$, then minimize $Q$ over those graphs and covers. Sublevels are bounded on the nonnegative orthant. Deletion gives $z>0$ and restriction to a terminal component gives strong connectivity. Define
\[
 s=Bz-\mathbf1,\quad S=\{i:s_i>0\},\quad H=\bar S,\quad Z=\mathbf1^Tz,
 \qquad Lz=B^T\mu,\quad \mu\ge0,\quad \mu_S=0,\quad
 m=Q(z)=\mathbf1^T\mu=1-\delta<1 .
\]
Indeed $B$ is invertible since it reduces to the identity modulo $q$. Differentiate in the coordinates $s$, using $z>0$, then pair with $z$. Write
\[
 U=B^{-1},\quad p=U\mathbf1,\quad\lambda=U^T\mathbf1,\quad P=\mathbf1^Tp,\quad
 T_B=U^TLU,\quad v_0=T_B\mathbf1,\quad m_0=(qP^2-2P)/h .
\]
Then $\mu=v_0+T_Bs$, $m=m_0-s_S^TCs_S$, $C=T_B[S,S]\succ0$. The curvature is nonnegative by free variations, and every principal block of $T_B$ is nonsingular. To see the latter put $d_q=q/\gcd(q,h)>1$. The reduced denominator of $q/h$ is coprime to $d_q$ and $B,U,L,T_B$ reduce to $I$ modulo $d_q$.

If $m_0<1$, the segment to $p$ has cost $m+\theta^2(m_0-m)<1$. A first zero input contradicts proper validity. Hence $p>0$ and $P<1$, a pure weighted CH failure on the same graph. Suppose now $m_0\ge1$. Both probability polytopes
\[
 \mathcal P=\{w\ge0:\mathbf1^Tw=1,\ Bw\le\mathbf1\},\qquad
 \mathcal P^*=\{\eta\ge0:\mathbf1^T\eta=1,\ B^T\eta\le\mathbf1\}
\]
are nonempty. Here are details of this use of the minimal order. By the linear alternative an empty polytope gives a strict witness $(B-J)x>0$ or its transpose with $x\ge0$. For example separate the convex hull of the columns of $B-J$ from the nonpositive orthant. Every witness has full support since a zero would yield a proper cover of mass below one by rescaling. In its orientation $B-J$ is invertible, since moving in a nonzero kernel direction to a first zero is impossible. Its inverse is nonnegative by the same argument along any inverse column with a negative entry, moving in the positive direction. Applying this inverse to $\mathbf1$ and dividing by one plus the total yields a positive equalizer of total less than one. This forces $m_0<1$ since the transposed equalizer has the same total.

### Theorem 6 · PROVED · Exact duals and a third separating point

For any real price vector $l$ the exact probability duals are
\[
 \min_{\mathcal P} l^Tw=\max_{p'\ge0,\alpha\in\mathbb R}
 \{\alpha-\mathbf1^Tp':B^Tp'+l\ge\alpha\mathbf1\},
\quad
 \max_{\mathcal P^*} l^T\eta=\min_{r'\ge0,\beta\in\mathbb R}
 \{\mathbf1^Tr'-\beta:Br'-l\ge\beta\mathbf1\}.                 \tag{3}
\]
These follow by attaching nonnegative multipliers to the packing caps, minimizing or maximizing over the simplex, then using LP duality. The free scalars are essential. At $l=e_i$, a positive first optimum is equivalent to every probability packing of $B_{-i}$ having $q w(O_i)>1$, by extension with zero. In particular a dual certificate with $\alpha>\sum p'$ already gives a reverse strict covering score off $i$, with only the $i$th score allowed to fall short.

Set $a=z+h\mu$, $\gamma=qZ-1$, $D=Z-1$. The identity for $hL$ gives
\[
 B^Ta=\gamma\mathbf1-s,\qquad
 2z^Ts=(qZ+h)D+h\delta.
\]
Consequently for every pair of packings,
\[
 s^Tw=(q-1)D+h\delta+a^T(\mathbf1-Bw),\qquad
 s^T\eta=D-z^T(\mathbf1-B^T\eta).                             \tag{4}
\]
In particular $D\ge0$, with equality impossible for $S\ne\varnothing$. Equality forces $B^T\eta=\mathbf1$ and $\eta_S=0$, inconsistent with $\lambda\equiv\mathbf1\bmod q$. Put $r=z/Z$. Subtracting the exact scalar products gives
\[
\begin{aligned}
 2Zs^T(w-r)&=h[D^2+(2Z-1)\delta]+2Za^T(\mathbf1-Bw),\\
 2Zs^T\left(r-\frac{qZ+h}{2Z}\eta\right)&=h\delta+(qZ+h)z^T(\mathbf1-B^T\eta).
\end{aligned}                                                    \tag{5}
\]
Both are strictly positive. Thus at one slack $s=t e_i$ we require **all three** inequalities
\[
 \min w_i>(q-1)\max\eta_i,\qquad \min w_i>z_i/Z,\qquad
 z_i/Z>\frac{qZ+h}{2Z}\max\eta_i .
\]
The first gap is at least $h\delta/t$. For any support $S$, even a single pair with $w_S\le(q-1)\eta_S$ eliminates the entire support, as does $w_S\le r_S$ or $r_S\le(qZ+h)\eta_S/(2Z)$. Absence of the first kind of pair is equivalent to existence of a common strictly separating nonnegative price on $S$. Separate the compact convex difference of the projected polytopes from the closed negative orthant. The price can be made strictly positive there by a small perturbation. This quantifier cannot be replaced by independent separating prices for different pairs.

### Theorem 7 · PROVED · Asymmetric deletion at arbitrary order

Let $R_H=B_{HH}^{-1}$, $p_H^*=R_H\mathbf1$, $\lambda_H^*=R_H^T\mathbf1$, $P_H=\sum p_H^*$. Define
\[
 \alpha_i=1-q\lambda_H^*(I_i\cap H),\quad b_i=q p_H^*(O_i\cap H)-1
 \quad(i\in S),\qquad R=B_{SS}-B_{SH}R_H B_{HS}.
\]
On the affine plane of tight rows, $X=z_S$ determines $z_H=p_H^*-R_H B_{HS}X$, $Z=P_H+\alpha^TX$, $s_S=b+RX$. Therefore
\[
 hQ=qP_H^2-2P_H+2[(qP_H-1)\alpha-b]^TX
       +X^T(q\alpha\alpha^T-R-R^T)X .                         \tag{6}
\]
The last matrix is $hR^TCR\succ0$ since $R$ is invertible. Stationarity gives
\[
 X^T[b-(qP_H-1)\alpha]=X^T(q\alpha\alpha^T-R-R^T)X>0          \tag{7}
\]
for nonempty $S$. In particular at least one label must violate the corresponding linear bound.

Suppose $H$ supports a **balanced** probability $\nu>0$ with $B_{HH}\nu=B_{HH}^T\nu=\mathbf1$. Then $p_H^*=\lambda_H^*=\nu$. At one slack $Z>1$ forces $\nu(I_i)<1/q$, whereas (7) forces
\[
 \nu(O_i)+(q-1)\nu(I_i)>1.                                     \tag{8}
\]
Here and below these sets are restricted to $H$. There is no path in $H$ of lengths $1,\ldots,h$ from $O_i$ to $I_i$, since it would close through $i$. This is a heavy outgoing side with a **light** incoming side. The two-heavy-side exclusion of [Turn 28, §5](dag_turn28_uhp_datg.md) alone does not exclude it.

Consider arbitrary complete substitution trees with singleton leaves. At an internal node use any legal in/out $d$-regular quotient on $b_0=qd+1$ labels, $d>0$, for which closed forward expansion of every nonempty set adds at least $d$ labels whenever the result is proper. This includes every tight cyclic interval with steps $1,\ldots,d$, by looking at the gaps after occupied runs in cyclic order. Children may differ. The balanced probability gives each child $1/b_0$ and recurses, by direct substitution and uniqueness.

For nonempty disjoint leaf sets $A_0,B_0$ with the same forbidden path lengths, we claim
\[
 \boxed{\ \nu(A_0)+(q-1)\min(\nu(B_0),1/q)\le1.\ }             \tag{9}
\]
Work at any node with conditional mass. Write $S_1,S_2$ for touched child sets. If their union has at least two labels, partition that union into nonempty sets $U_1\subseteq S_1,U_2\subseteq S_2$, assigning any shared labels appropriately. A path from $U_1$ to $U_2$ lifts by complete joins. Thus $h$ expansions of $U_1$ miss $U_2$, so the union has size at most $2d+1$. This bound also holds for one touched child. Combined conditional mass is therefore at most $(2d+1)/(qd+1)\le3/(q+1)$. In particular each shared child is nonsingleton and loses at least $h/(q+1)$ of a child unit, applying that same bound inside it.

In child units write $a_0=b_0\nu(A_0)$, $c_0=\min(b_0\nu(B_0),d+1/q)$. A violation needs $a_0+(q-1)c_0>qd+1$. Since $a_0+c_0\le2d+1$, this forces $c_0>d$, and the cap then forces $a_0>d$. Also $a_0+c_0>2d+1-h/q$. There must be a shared child as both sides touch at least $d+1$ children, and two shared children lose too much since $2h/(q+1)>h/q$. Exactly $d$ exclusive children lie on each side. In the shared child the conditional masses $a',c'$ satisfy $a'\ge a_0-d$, $\min(c',1/q)\ge c_0-d$. Hence $a'+(q-1)\min(c',1/q)>1$. Descent cannot end at a singleton. This proves (9).

**Consequence.** A one-slack failure with such a deletion reduces to the pure branch. For general nonempty $S$ in the packing branch there must be *distinct* labels with $\nu(I_i)>1/q$ and $\nu(I_j)<1/q$. Indeed (7) requires the former by (9), while $Z>1$ requires the latter. If either side is empty, (7) cannot select that label with $\alpha_i\ge0$, directly from its formula. This proof permits arbitrarily many slacks and arbitrary order. It does not assert that every balanced deletion has the required expansion structure.

### KILLED · Separation alone, even with the signed curvature tests

We give the precise tests to distinguish numerical separation from a positive failing cover. For $S=\{i\}$ let $C=(T_B)_{ii}$, $t=-v_{0i}/C$. The unique stationary point on the line is
\[
 z=p+tUe_i,\quad \mu=v_0+tT_Be_i,\quad m=m_0-Ct^2 .
\]
With $P_i=\mathbf1^TB_{-i}^{-1}\mathbf1$ the minor test is $P U_{ii}P_i<0$, $P_i\notin[0,2/q]$. Indeed $L$ is positive definite on the plane spanned by $z,Ue_i$ by orthogonality, $m>0$, $C>0$. The deletion equalizer is on this plane and has cost $P_i(qP_i-2)/h$. For the centered vector $v=Ue_i-p\lambda_i/P$, $v^TBv=v_i<0$ by the identity for $hL$. Here $P\ne0$ since $m_0>0$, and $v_i=U_{ii}P_i/P$ by subtracting $p_i Ue_i/U_{ii}$ from $p$. In the packing branch a positive failing point also requires $Cz_j^2\ge\delta U_{ji}^2$ for every $j$. Moving along $Ue_i$ by less than $\sqrt{\delta/C}$ in either direction cannot hit an input zero by proper validity or slack zero by $m_0\ge1$.

In the following examples a tuple encodes outgoing masks, with bit $j$ indicating head $j$, starting at zero. A prime graph has no proper nonsingleton module, a set whose members have identical incidences to all outside labels in both directions. Saturated means every missing nonloop arc would create a forbidden cycle.

**An all-cutoff example.** Replace a vertex of the directed $(q+1)$-cycle by the transitive pair $a\to b$, with complete joins. In a forward packing, aggregate the pair. The row at $a$ bounds the aggregate cycle row plus $(q-1)w_b$. The other singleton rows give all remaining cycle bounds. Their sum forces equality everywhere and $w_b=0$. The aggregate is uniform by invertibility of the cycle matrix. Reversing gives $\eta_a=0$. Thus $\min w_a=1/(q+1)>(q-1)\max\eta_a=0$. On the singleton slack line at $a$, $z=\mu$ uniform on the remaining cycle with zero at $a$ satisfies the stationary equations and $t=(q-1)/(q+1)$. For example at three, $P=46/41$, $P_a=1$, $U_{aa}=-40/41$, $m_0=2576/1681$, $C=3580/1681$. The point has $m=1$ and a zero input.

These packings exist by placing the whole first block mass at $a$ forward and at $b$ in reverse. In fact $m_0>1$ for this example at every cutoff. Put $R=(-q)^{q+1}$. Then $\det B_{-a}=1-R$ and $\det B=1-(2-q)R$. In the permutation expansion there are two cycles of length $q+1$ using one member of the pair and one cycle of length $q+2$ using both, with no disjoint cycle combination. Hence $U_{aa}=(1-R)/(1-(2-q)R)<0$, $hC=q\lambda_a^2-2U_{aa}>0$ and $m_0=1+Ct^2$.

**Strictly positive local minima.** Replace also the last block, immediately preceding the pair, by two independent labels. At three the masks are $(6,4,8,48,3,3)$, $i=0$. The extrema in (3), their packings and equal dual objectives are certified by
\[
\begin{array}{ll}
 w=(19,5,16,22,10,10)/82,&p'=(41,0,36,51,6,6)/82,\quad\alpha=159/82,\\
 \eta=(5,19,22,28,10,10)/94,&r'=(0,47,38,41,20,20)/94,\quad\beta=161/94.
\end{array}
\]
Here $P=192/163$, $P_i=166/161$, $U_{ii}=-161/163$, $m_0=48000/26569$, $C=57529/26569$, $t=32255/57529$. The inputs and prices have numerators $(1317,15469,14020,14503,7171,7171)$ and $(0,14152,14590,21091,7471,7471)$ over $57529$. The analogous three exact checks are

| $q$ | $\min w_a$ | $\max\eta_a$ | $m$ |
|---:|---:|---:|---:|
| 3 | $19/82$ | $5/94$ | $64775/57529$ |
| 4 | $235/1227$ | $41/1383$ | $9252174/8725217$ |
| 5 | $1693/10418$ | $217/11458$ | $6217888411/5994918403$ |

Each passes separation, the minor sign, $m_0>1$, $t,C>0$, $z>0$ and $\mu_H>0$. These last signs give a strict local minimum, by positive first variation into the tight slacks and positive curvature on the free line. **All have $m>1$**. A Schur test dividing by a positive deficit cannot be imposed here.

**A signed deficit on a saturated strong prime.** At three take $(6,12,24,48,224,129,163,3)$ with $i=6$. Put $e=\mathbf1-e_6$. Use
\[
 w=(30,0,36,10,24,5,33,0)/138,\quad p'=(18,2,27,0,6,0,23,0)/46,
 \quad \alpha=87/46,\quad \eta=e/7,\quad r'=e/5,\quad\beta=7/5 .
\]
The two extrema are $11/46$ and zero. Here
\[
\begin{gathered}
 P=721/506,\quad P_i=1,\quad U_{ii}=-2107/2024,\quad
 m_0=829871/256036,\quad C=402437/128018,\quad t=4579/5348,\\
 42784z=(-368,10405,3979,6814,6121,5869,-6321,12673),\\
 42784\mu=(9379,3142,3079,6103,8686,4654,0,5032),\qquad
 m=5725/6112,\quad Z=1399/1528 .
\end{gathered}
\]
It even passes the full signed Schur inequality of [Turn 27, (16)](dag_turn27_trackA.md). To check this without sampling any direction, the matrix
\[
 18963\left(T_B-T_B[:,i]T_B[i,:]/C+\mu\mu^T/\delta\right)
\]
dominates entrywise a zero extension on labels $(1,3,7)$ of
\[
 \begin{pmatrix}1315&-134&-1205\\-134&7237&0\\-1205&0&5095\end{pmatrix}.
\]
This block is positive definite by its leading minors. Row and column $i$ of the displayed Schur matrix vanish identically. Thus for every $w_H\ge0$, $w_i=-u$ unrestricted, completing the free square gives $w^TT_Bw+(\mu^Tw)^2/\delta\ge0$. The piecewise test minimizes over $u$ after replacing the added term by the larger $\max((\mu^Tw)^2/\delta,2u_+\mu^Tw/t)$, so it follows as well.

For clarity, the genuine corrected deletion test at $j$ is
\[
 Q(z-z_je_j+r)-1=
 -\delta+z_j^2-2z_j(Lz)_j+2\mu^TBr-(2q/h)z_j r(F_j)+Q(r)\ge0,    \tag{10}
\]
where $r_j=0$ and the displayed corrected vector must be a nonnegative cover on the remaining labels. Every such test passes on this graph because every outgoing neighborhood induces a DAG, a hereditary property. Here is a short proof of sufficiency at three. Select an internal sink $\sigma(i)$ in each nonempty $O_i$, holding at an actual sink. Group by head into fibers $S_j$ of masses $p_j$. If there is one fiber its common head is a sink, proving the claim. Otherwise induct on order inside the fibers. Write $T_S$ for total internal gap mass, $\Delta=T-T_S$, $K_f=(1-\sum p_j^2)/2$, and $D^2=\|v\|^2+\kappa T_S$. Testing internal minima gives $W_1\le\|p\|D+M$, where $M$ sums $x_i$ times the mass of the union of exits outside its fiber from $\{i\}\cup(O_i\cap S_{\sigma(i)})$. Testing the selected heads gives $W_1\le\|p\|D+R$, $R=\sum_i x_i x(O_{\sigma(i)})$. The latter exits are gaps of $i$, outside its fiber and disjoint from the former union by the sink condition at each internal candidate. All charges follow walks of length at most two, so an adjacent pair is charged at most once. Hence $R\le2\Delta$, $M+R\le K_f+\Delta$. Splitting at $\Delta=K_f/3$ gives $\min(M,R)^2\le4K_f\Delta/3$. Cauchy proves (1), and hence the covering bound on every deletion.

**BARRIER.** The signed example fails positivity, $Z>1$, and independently the ellipsoid test $Cz_0^2-\delta U_{0i}^2=-4601/64009$. It is invalid to invoke an unrepaired deletion bound that presumes the other coordinates are nonnegative. Even separation with the minor, signed Schur and genuinely feasible deletion tests does not enforce positivity.

**Exact adversarial sweep.** Each label of every retained strong input with $m_0\ge1$ was priced in both orientations, with primal and dual equality checked. The families include asymmetric cycle edits, saturated Hamiltonian graphs, tight intervals with substitutions, Relax14, its reverse and grafts. The next column after separation imposes both minor conditions, $C>0$ and $t>0$. The final one also imposes $z>0,\mu_H>0$.

| $q$ | Graph trials | Labels | Separated | Minor and signs | Interior |
|---:|---:|---:|---:|---:|---:|
| 3 | 22 | 245 | 29 | 19 | 1 |
| 4 | 18 | 217 | 32 | 23 | 1 |
| 5 | 20 | 294 | 40 | 20 | 1 |

All three interior survivors have $m>1$. The full directional test was verified on the explicit signed prime above. The table makes no inference from checking a finite set of Schur directions.

## 5. Parallel conditioning

Normalize $b=1$. Keep $0\le t\le\mathbf1$, $y,s\ge0$, $Y=\sum y_i\le1$, $d=1-Y$, and the following equations.
\[
\begin{array}{c|cc}
 &s& f=0\\\hline
 V&At+y-\mathbf1&Ft-qhA^Ty\\
 Q&Bt-\mathbf1&hLt-hB^Ty
\end{array}                                                       \tag{11}
\]
For a least-order threshold failure minimize at threshold one. Truncating $t=qx$ at one preserves all already covered rows it affects and cannot raise the gap cost. Deleting a zero coordinate would preserve a violation, so stationarity gives (11) with $y=(\mathbf1-At)_+$. The covering equations were derived in §4 and $Q<1$ implies the cap. In either case $y_i s_i=0$ and pairing with $t$ gives value $Y<1$. A bare column drops those products. For two signed columns satisfying the equations, symmetry gives
\[
 Y+y^Ts'=Y'+(y')^Ts.                                             \tag{12}
\]
Use $y^T(At'+y')=t^TFt'/(qh)+y^Ty'$ or $y^TBt'=t^TLt'$.

In a parallel round test both zero faces of each unassigned pair on the **same** pre-round cone. An impossible $s_i=0$ forces $y_i=0$ and conversely. Then impose the entire batch. This is valid for complementary points and for linear conditioning on nonnegative products since a column conditioned by one partner lies on the other's zero face. We count termination when the cone has no strict deficit, allowing also the empty cone. A stall needs a strict column and, separately, both zero-face witnesses on the surviving face at each flexible pair. All witnesses use $Y\le1$, only the strict one needs $Y<1$.

### Theorem 8 · PROVED · Exact combinatorial form of the packing pivots

Suppose the graph is sinkless, all prices outside $P$ are zero, and for this test drop $f$ and any other assigned slack equalities. For $i\in P$:

* For $V$ let $J_i=\{j\ne i:O_j\subseteq O_i\}$. The face $s_i=0$ exists exactly when some $k\in O_i$ belongs to every $O_j$ in this family with at most one exception, and any exception is in $P$.
* For $Q$ let $J_i=\{j\in O_i:O_j\subseteq O_i\}$. The face exists exactly when $J_i$ is empty or $\bigcap_{j\in J_i}O_j\ne\varnothing$.

For $V$ write $T_0=t(O_i)\le1$. The available residual off $i$ is at most $T_0$, so $\sum_{j\in J_i}(1-t(O_j))\le T_0$. For $J_i\ne\varnothing$ this forces $T_0>0$. A prohibited price requires $t(O_j)=1$, hence contains the entire support inside $O_i$. Under the normalized weights there, the expected number of missed rows is at most one, since $T_0-t(O_j)\le1-t(O_j)$. Conversely put one at $k$ and outside $O_i$, zero elsewhere and pay the exceptional row if present. For $Q$, $t_i+qt(O_i)=1$. Every $j\in J_i$ has
\[
 1\le t_j+qt(O_j)\le qt(O_i)-(q-1)t_j\le1.
\]
Thus $t_i=t_j=0$ and $t(O_j)=1/q$ for every such $j$. Conversely use $t_k=1/q$ at a common label with the other entries in $\{i\}\cup O_i$ zero, or $t_i=1$ alone there if $J_i$ is empty. Put one outside. No successor can send back to $i$.

These are exactly the full packing tests of [Turn 27, (6)](dag_turn27_trackA.md). Minimize $t(O_i)+y_i$ subject to all threshold signs or $(Bt)_i$ subject to covering. Truncation at one permits dropping the upper caps on $t$. The dual objectives and constraints are respectively
\[
 \max\{\mathbf1^T\xi-a:A^T\xi\le A_{i,:}^T,\ 
       \xi_j-\mathbf1_{j=i}\le a\ (j\in P),\ \xi,a\ge0\},\qquad
 \max\{\mathbf1^T\xi:B^T\xi\le B_{i,:}^T,\ \xi\ge0\}.
\]
Since the primal score is at least one, the pivot occurs exactly when the optimum exceeds one.

**PROVED · Dissection of all 67.** Every historical strict case is excluded using these pivots followed by the following reduced price bound. For some $X,D\ge0$, $\sum D\ge1$, verify
\[
\begin{array}{c|cc}
 V&FX\ge h A^TD &(qAX+D)_P\le\mathbf1\\
 Q&LX\ge B^TD &(BX)_P\le\mathbf1 .
\end{array}                                                       \tag{13}
\]
Here $P$ is what remains after packing. Testing $D$ on the covering signs and substituting stationarity bounds $\sum D$ by $Y$. For instance in $V$, $D^TAt\le X^TFt/h=q(AX)^Ty$. Thus **stationarity was unnecessary for the pivots and used for final exclusion**. Dropping it throughout cannot work since $t=\mathbf1,y=0$ survives price deletions on any sinkless graph. Each of the 67 also admits at least one extra price deletion using $f$.

| Turn 27 generator | Graphs | Strict $V$ | Strict $Q$ | Prime strict trials | Packing pivots $V,Q$ |
|---|---:|---:|---:|---:|---:|
| cases | 1492 | 21 | 19 | 13 | 174, 214 |
| adapt | 403 | 17 | 10 | 7 | 90, 69 |

The lab regenerates the two streams separately, using the original strong and no-adjacent-transitive-twins filters and per-stream labeled deduplication. It checks every strict rational ray, every reduced price and an extra stationary exclusion per strict case.

### KILLED · Packing pivots do not suffice in general

At three use $Q$ on masks $(8,9,3,16,4)$. There is **no packing pivot**. A strict bare column has
\[
 2253t=(840,0,553,471,594),\qquad2253y=(0,420,454,870,504).
\]
For $f=Lt-B^Ty$ the two identities are
\[
 f_0-f_1=t_0-t_1-y_0-2y_1,\qquad
 4(Y-1)=\sum_{j\ne1}(s_j-f_j)-2y_1.
\]
If $s_1=0$, then $s_1-s_0=t_1+2t_0$ forces $t_0=t_1=0$. The identities give $y_0=y_1=0$ and every other slack zero. Now $s_2=0$ gives $t_2=1$, contradicting $s_4=0$. So $y_1=0$ in one stationary pivot, and the second identity excludes a deficit.

A strong prime example has masks
~~~
491570 491572 491576 491569 1015904 1016000 1032576 1032960 1048079 1047583
1034303 1036351 1040447 1033278 163855 327680 917504 262144 524288 16384
~~~
Packing deletes $4,\ldots,13,16$. With $0^k$ denoting a run of zeros, a surviving ray is
\[
\begin{aligned}
 37936t&=(0^{14},9660,5124,0,4732,11068,8956),\\
 37936y&=(2415,2415,2415,2415,0^{10},5736,0,0,784,8716,12376).
\end{aligned}
\]
The full simultaneous batch adds $y_0,\ldots,y_3,y_{15}$ and $s_{14},s_{18},s_{19}$ as zeros and terminates.

**Arbitrary orders.** In either example replace each label independently by a legal in/out regular block of order $n_j=qd_j+1$. Divide its two coordinates $t_j,y_j$ uniformly by $n_j$. Internal $B,B^T,L$ have row sums $n_j$, so each equation and covering score is copied and the total price is unchanged. The $Q$ packing test lifts exactly. An internal neighbor cannot have its open row contained in the root's, by equal internal degree and the absence of loops. External qualifying rows lift as whole blocks. Their common labels are precisely blocks of common outer exits, since the intersection of all internal open rows of any one block is empty. This preserves the strict obstruction at unbounded minimum degree. With positive degrees every outgoing neighborhood is sinkless, since its internal successors can send to an external successor block and that block has internal exits.

### Theorem 9 · PROVED · All choices of slack or price, and a linear termination test

Fix assigned zeros and let $R_0$ be the remaining flexible pairs. In $Q$ write $t=U(\mathbf1+s)$ and $y=T_B(\mathbf1+s)$. Choose **either** member of each flexible pair as a coordinate $w_i$, and let $\ell_i$ denote the other. The resulting signed affine solution exists uniquely for every $w$. Indeed the labels where price is fixed or used as coordinate require solving a principal block of $T_B$, invertible as in §4. The same argument below works for any nonsingular choice in $V$.

Write all signs as $c+Mw\ge0$, including the input caps and deficit. For every nonnegative combination with $\alpha^Tc<0$, a stall requires
\[
 -\alpha^Tc\le\sum_j b_j(\alpha^TM)_j^+
                  -\max_j b_j(\alpha^TM)_j^+                    \tag{14}
\]
in **every** choice of coordinates. Use the face witness with the largest term zero. One may take $b_j=1$ for prices, $|O_j|$ for threshold slacks and $q|O_j|$ for covering slacks. Thus every negative combination needs two positive repairs also after each partial interchange of prices and slacks. If the original partner matrix in slack coordinates is $S_0$ and prices on $J$ are used instead, the partner matrix in order $K=R_0\setminus J,J$ is
\[
 \begin{pmatrix}
 S_{KK}-S_{KJ}S_{JJ}^{-1}S_{JK}& S_{KJ}S_{JJ}^{-1}\\
 -S_{JJ}^{-1}S_{JK}& S_{JJ}^{-1}
 \end{pmatrix},
\]
where the blocks are of $S_0$. This follows by solving the $J$ rows. It allows the same test on price-zero faces without dropping any simultaneous signs.

**Two flexible pairs under the original rule.** Suppose the all-slack-zero signed baseline has $Y^0\ge1$ and there is a strict stall in $Q$. By (12), $Y=Y^0+(y^0_{R_0})^Ts_{R_0}$. Each axis witness must be nonzero, since a feasible origin would force $Y\ge1$ throughout. Neither baseline price is zero, by reduction modulo $d_q$ of the principal solve, which sets the unassigned prices at the origin to one modulo $d_q$. Thus both are negative. Write
\[
 y_{R_0}=-n+\begin{pmatrix}a&b\\b&c\end{pmatrix}u=-n+S_0u,\qquad
 u=s_{R_0},\quad n>0 .
\]
The axis witnesses force $a,b,c>0$. The ratio $n_1/n_2$ must lie **strictly between** $a/b$ and $b/c$. Indeed the two price-zero witnesses put the ratio $(S_0u)_1/(S_0u)_2$ on opposite weak sides of $n_1/n_2$. Its extremes on nonzero $u\ge0$ occur only on the axes by nonsingularity. Endpoint equality would force both prices zero on an axis, whereas the all-price-zero signed solution has both flexible slacks $-1\bmod d_q$. Thus $u_*=S_0^{-1}n>0$. For any sign combination with slope $r$ in $u$ that is negative at $u_*$, (14) in price coordinates forces $rS_0^{-1}>0$ coordinatewise, so $r_1/r_2$ must lie in that same open interval. This is a simultaneous restriction on the input, cap and multiplier violations at the opposite baseline.

**A single batch of stronger linear inequalities.** In any choice write $\ell=c_*+M_*w$. Suppose $M_*$ has nonpositive off-diagonal entries and $M_*^{-1}\ge0$ entrywise. On a putative stall the witness $w_i=0$ forces $c_{*i}\ge0$. On that face $\ell_i\le c_{*i}$, and the same bound holds on $\ell_i=0$. It is therefore valid on the convex hull of these two faces for each $i$. Append all such bounds at once. They give $M_*w\le0$, hence $w=0$. Every surviving strict column is genuinely complementary. More generally if $c_*\ge0$, keep the diagonal of $M_*$ and replace each positive off-diagonal by zero to obtain $N$. Then $(Nw)_i\le0$ on $w_i=0$ by signs and on $\ell_i=0$ by $Nw\le M_*w$ in that row. Again $N^{-1}\ge0$ suffices.

This excludes every false stall with a symmetric positive definite two-pair partner matrix **under the strengthened linear rule**. If $b\le0$, use slacks, since the inverse is nonnegative. If $b>0$, use prices, since $S_0^{-1}$ has negative off-diagonals and inverse $S_0\ge0$. No moment PSD constraint is needed. This implication uses bounds from both faces, beyond the original rule that only responds to an empty face.

**Exact search.** Six seeds including the displayed examples were perturbed by single legal arc additions and deletions. The catalog also uses two positions of cyclic gluing with Relax14 or the small example, and individual four-cycle substitutions. After strong filtering and deduplication, 277 graphs gave 142 strict covering and 31 strict threshold columns. All threshold cases and all but 112 covering cases die after the packing pivots and retesting the cone. Of the 112, 71 are prime and 27 have no packing pivot. In 26 trials at least two pairs had both zero-face witnesses in the original cone, with maximum five. The lab reconstructs those witnesses separately and checks infeasible faces by exact linear combinations. Every survivor dies in **one** original stationary batch with no PSD squares. Initial flexibility does not mean the pairs remain flexible after imposing that batch.

**OPEN.** No exact stall or genuine two-round input emerged. The split bounds above give a termination theorem for a stronger linear procedure. Universal termination of the original one-round test remains undecided.

## 6. Paired Rayleigh laws and signed sink prices

Let $0\le D\le A$ entrywise. A paired law consists of probabilities $p,p'$, $0<c<1$ and $b_1,b_2>0$ satisfying
\[
 b_1b_2=1+qhc,\quad u=p+b_1p',\quad v=p'+b_2p,\quad
 Du+cp=\mathbf1,\quad D^Tv+cp'=\mathbf1.                         \tag{15}
\]
Here $v$ is the reverse input. Put $y=cp$, $\epsilon=1-c$, $s=Au+y-\mathbf1$, $s'=A^Tv+cp'-\mathbf1$. Then $u\ge y$, $s,s'\ge0$ and $b_1v=u+qh y$. Substitution gives
\[
 Fu-qh A^Ty+s=-\epsilon u-b_1s'.                                \tag{16}
\]
At the fractional matrix itself both slacks vanish. Pairing with $u$ gives $V_D(u/q;1)=c-\epsilon\|u\|^2/(qh)<1$ with $F_D=J-I-D-D^T$. Enlarging $D$ to $A$ only decreases the value. Thus each all-weight theorem in §§2–3 excludes (15) throughout the corresponding fractional box.

### Theorem 10 · PROVED · A signed price and its exact alternative

In either orientation it suffices to have
\[
 \mathbf1^Ta=1,\quad \pi\ge0,\quad \boxed{a+\pi\ge0},\qquad
 D_0=F\pi-A^Ta\ge0,\qquad a+qh A\pi-D_0\le\mathbf1.             \tag{17}
\]
The old certificate asks for $a\ge0$. Indeed (16) gives
\[
 1=(a+qh A\pi-D_0)^Ty-D_0^T(u-y)-(a+\pi)^Ts
               -b_1\pi^Ts'-\epsilon\pi^Tu\le\mathbf1^Ty=c<1.
\]
The coefficient of the omitted-arc slack permits negative sink weights.

For the old test an exact obstruction is
\[
 u\ge y\ge0,\quad Au+y\ge\mathbf1,\quad Fu\le qhA^Ty,\quad
 \mathbf1^Ty<1.                                                   \tag{18}
\]
For the signed test replace the third condition by $Fu+s\le qhA^Ty$ with $s=Au+y-\mathbf1$. For the dual derivation set $u=y+d$, $d\ge0$ and minimize $\sum y$ under the weak inequalities. With $\theta=0$ or $1$ use multipliers $l,\pi\ge0$ for $\mathbf1-Au-y\le0$ and $Fu+\theta(Au+y-\mathbf1)-qhA^Ty\le0$. The constant term of the Lagrangian is $\sum a$ for $a=l-\theta\pi$. Nonnegative coefficients of $d,y$ are exactly the two matrix conditions in (17). A dual objective at least one can be scaled down to one. If the weak primal is infeasible, a Farkas ray with positive constant supplies the same certificate by scaling. This establishes the exact alternatives. Neither obstruction is itself a paired law.

### Theorem 11 · PROVED · Regular graphs at three and arbitrary directed joins

For a graph of common indegree and outdegree $d$ both price tests are equivalent to $n\ge1+qd$. Indeed in that case take $a=\mathbf1/n$, $\pi=a/h$. Conversely put $f=n-1-2d$, $P=\sum\pi$. Summing the two inequalities gives $fP\ge d$ and $1+d+(qhd-f)P\le n$. If $f<hd$ and $d>0$, then $f>0$ is necessary and substitution of $P\ge d/f$ yields $(f-hd)(f+qd)\ge0$, impossible.

At three suppose every nonempty $O_i\cap O_j$ on an arc $i\to j$ has a sink in that intersection. Write $U=O_i\cap O_j$. Take a sink $k$ there, or $k=j$ when $U$ is empty. Then
\[
 O_k\subseteq (O_j\setminus U)\cup(F_j\setminus I_i).
\]
For a common sink this uses terminality, orientation and the forbidden returns through $j$ or $i$. For $k=j$ it is immediate. Of $I_i$, exactly $d-|I_i\cap I_j|$ lie in $F_j$ by triangle exclusion. Thus
\[
 d\le d-|U|+f-d+|I_i\cap I_j|.
\]
Sum over all arcs. The two intersection totals both count transitive triples, so $f\ge d$ when there are arcs. This proves the unsigned certificate at three, including **every regular $K_4$-free graph and every vertex-transitive $K_4$-free graph** at that cutoff. The implication from $K_4$-freeness uses independence of each adjacent intersection.

For an irregular result at every cutoff, partition into nonempty $X,Y$ with no arcs $Y\to X$. Allow arbitrary $X\to Y$ incidences. Choose probabilities $w,\eta$ on $X,Y$ respectively and put $d=\max A_Xw$, $g=\max A_Y^T\eta<1$. If
\[
 (q-1)^2dg\le1 ,
\]
extend by zero and use $\pi=gw/(1-g)$, $a=(\eta-gw)/(1-g)$. Then $(1-g)D_0$ is $g(\mathbf1-w-A_Xw)$ on $X$ and $g\mathbf1-A_Y^T\eta$ on $Y$. All cross terms cancel. The scaled cap on $X$ is $g[(q-1)^2 A_Xw-\mathbf1]\le(1-g)\mathbf1$. On $Y$ it is $\eta+A_Y^T\eta-g\mathbf1\le(1-g)\mathbf1$. This proves (17). In particular it applies to the two-cycle layers below with uniform laws.

### KILLED · A strong prime at four, and $K_4$-free graphs at all higher cutoffs

At $q=4$ take the masks
\[
 (962,2020,872,1776,4065,64,128,256,512,1056,2144,4320,485).
\]
This is a strong prime. In **both orientations** every nonempty adjacent intersection has a sink. The following integer triples give (18) after dividing the last two rows of each triple by the indicated denominator.
~~~
forward 60
u   4  6 11  3  9 51 60 60 60 60  9 11  6
y   4  6 11  3  9  0  0  0  0  0  9 11  6
reverse 46
u  46 15 46 46 46 11  8  3  9 14  0 46 31
y   0  0  0  0  0 11  8  3  9 14  0  0  0
~~~
So the old test fails in both orientations. In the forward orientation use $36\pi=4e_2+5e_4$, $36a=9\mathbf1_{\{5,\ldots,9\}}-36\pi$. The signed test passes.

For $q\ge5$ use directed cycles $X,Y$ of length $n=q+1$, labels modulo $n$ in each. All cross arcs point from $X$ to $Y$. The girth is $n$.

* At five, from even $i$ omit only $0$, from odd $i$ omit $2,4$. Adjacent top labels have independent common bottom exits. In units of $1/32$ take $u=y=(5,3,5,3,5,3)$ on the source layer forward, $(1,7,1,7,1,7)$ on the source layer in reverse, using the original indices. On the terminal layer take $u=1,y=0$ in actual units. Direct substitution gives (18) on both sides and $\sum y=24/32$.
* At six omit $j-ti\in D$ with $t=2$, $D=\{0,4\}$. From seven on use $t=1$ and $D=\{0,3,\dots,3\lfloor(n-1)/3\rfloor\}$. Thus each row and column misses $k=|D|$ cross labels. For adjacent top labels the union of omissions is a translate of $D\cup(D+t)$, a vertex cover of the bottom cycle. At six this is $\{0,2,4,6\}$. Otherwise the only possible uncovered residues are $2\bmod3$, with no adjacent pair around the wrap. A four-clique would need two adjacent labels in each layer, impossible.

For the second construction put $\alpha=k/((q-1)h)$. In either orientation take $u=y=\alpha$ on the source layer and $u=1,y=0$ on the terminal layer. The first covering signs hold from internal cycle arcs and cross exits. The source gap score is $h\alpha+k=qh\alpha$. The terminal gap score is $h+k\alpha\le qh(n-k)\alpha$, since $n-k\ge k$ and $k^2\ge h$ (use $n^2/9\ge n-3$ from seven on). Finally $n\alpha<1$. This is direct at six, and for $n\ge8$ use $k\le(n+2)/3$ and $n(n+2)<3(n-2)(n-3)$. Hence (18) holds. These $K_4$-free counterexamples are sinkless and have two strong components. Theorem 11 supplies signed certificates in both orientations.

**Controls and prime search.** Mirror14, Best14, Z31, Z31edit, H76, H102 and nested92 at three, Z31binary and Z63extra at four, and the Paley-43 selections at three, four and five pass unsigned prices in both orientations. Relax14 at three fails the unsigned test in both orientations and passes signed prices in both. For example $7\pi=2e_4$, $7a=(0,0,0,0,-2,0,0,0,1,2,1,2,1,2)$ works forward. The lab includes the two integer obstructions.

Starting with Hamiltonian cycles, insert legal arcs in seeded random order retaining either independence or the sink condition on adjacent intersections. Filter for primeness and remove repeated labeled inputs at each cutoff. Among 512 strong graph/cutoff trials the following counts use success in at least one orientation.

| $q$ | Unsigned, $K_4$-free | Unsigned, other sink cases | Both unsigned tests fail, signed succeeds |
|---:|---:|---:|---:|
| 3 | 165 | 112 | 0 |
| 4 | 162 | 70 | 3 |

Each failure has a rational obstruction in each orientation. All three are outside the $K_4$-free class. **OPEN.** The general irregular $K_4$-free case at three and four and the general adjacent-intersection sink case at three have no resolution from this survey.

## 7. Exact replay, continuous searches and scope

Run from the research directory in the existing offline environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn30_trackA_lab.py
~~~

The lab imports earlier local fixture constructors, exact ray and certificate routines, graph operations and the two small row laws read-only. It uses deterministic seeds. No network, Lean build, saved solver basis or external data download is involved. A floating search may propose a basis or a weight. The checks that accept a sign use integers or rationals.

**Graph specifications.** In addition to the definitions in the text, write $C_n^d$ for the cyclic interval of steps $1,\ldots,d$, $C_n=C_n^1$. Paley-43 denotes the greedy subgraph obtained by considering nonzero square residues modulo 43 in increasing order, retaining a step when it preserves the cutoff. Z31binary uses the first five powers of two modulo 31. H76 is $C_4$ with four copies of $C_{19}^6$. For H102 start with $C_4$ with four copies of $C_{25}^8$, consecutively numbered. For $i=0,50$ put $j=i+25$, $z=100+i/50$. Replace $i\to j$ by $j\to z\to i$, send $z$ to $j+1,\ldots,j+16$ and the entire block after the block of $j$ cyclically, and send $i+9,\ldots,i+24$ to $z$. For nested92 substitute four copies of a 23-label graph into $C_4$. That graph is $C_5$ with three independent blocks of sizes $4,5,5$ followed by $C_5,C_4$. The other mask inputs are
~~~
Mirror14  1638 7612 4440 12320 8320 6480 4752 10504 13312 6554 6232 12292 8208 1
Best14    14848 13317 10241 4119 8198 29 186 52 744 208 928 1856 3712 7424
Relax14   7686 15884 15896 16176 16224 16321 16259 16135 2561 1024 10240 4096 8704 256
~~~
The girth check tests every arc for a return of length at most $q-1$. The prime test closes each pair under outside labels distinguishing its two members in either direction, adding further distinguishers until stable. A proper closure is a module and every nontrivial module contains such a pair.

**Exact QP algorithm.** Use integer input $z$, $N=\sum z$, $c=Az$, $C=z^TFz/(qh)$ and target masses $d$. The signed margin is
\[
 C(N^2-d^Td)-(d^Tc)^2.                                           \tag{19}
\]
The KKT price on columns is $Cd+(d^Tc)c$. Check nonnegative flows, exact row and column sums and that every positive edge attains the minimum of this price over the entire allowed row. These conditions suffice by convexity.

For $C>0$ the lab maintains a bipartite forest. In each connected component of total source mass $X$ and target set $J_0$ the signed optimum on that forest satisfies
\[
 d_j=(X+\lambda c(J_0))/|J_0|-\lambda c_j,\qquad
 \lambda=\frac{\sum Xc(J_0)/|J_0|}
 {C+\sum(\sum_{j\in J_0}c_j^2-c(J_0)^2/|J_0|)} .
\]
Here the outer sums run over components, from $\lambda=d^Tc/C$. Leaf removal determines all flows. If a signed flow is negative, move to the first vanishing edge and remove it. Otherwise add a strictly cheaper allowed edge if one exists. Equal component prices ensure this edge joins different components. A pivot limit raises an error. The result uses only the final exact KKT validation. At $C=0$ use a cheapest destination directly.

**Adversarial weights.** Use uniform, bounded integer, sparse, skewed and concentrated starts. With mass fixed at one, half the envelope derivative of (19) along a fixed optimal routing, up to an additive constant, is
\[
 (1-\|d\|^2)Fz/(qh)-(d^Tc)A^Td-
 \left(\min_{j\in B_r(i)}[Cd+(d^Tc)c]_j\right)_i .
\]
At a zero source choose a cheapest column for a proposed extension of the routing. The projected simplex step only supplies the next trial. The lab rounds it to integer masses and checks the exact QP again, retaining improvements by comparing (19) divided by $N^4$. It also checks entire continuous segments. For two accepted inputs and flows take their nonnegative linear combination with coefficients $\alpha,\beta$, including the corresponding marginals. Formula (19) becomes a binary quartic. If all five coefficients are nonnegative the entire segment after normalization passes, including all irrational mixtures. Inconclusive coefficient tests contribute no segment claim.

Besides the named controls, the search uses 32 distinct labeled strong sinkless primes per cutoff from saturated directed Hamiltonian cycles with and without random deletions preserving the cycle. At five and six it also tests directed paths, cycles and wide intervals. The three-vertex path at weights $(2,1,1)$ and the $(q+1)$-cycle at $(1,1,1,0,\dots)$ have negative radius-one margins at both cutoffs. For each the lab constructs the violating price by Theorem 1 and independently checks the repaired radius. Those negative controls are outside the table.

| $(q,r)$ | Exact QP checks | Positive | Zero | Certified segments |
|---|---:|---:|---:|---:|
| $(3,1)$ | 999 | 846 | 153 | 588 |
| $(4,1)$ | 1050 | 916 | 134 | 793 |
| $(4,2)$ | 1033 | 900 | 133 | 745 |
| $(5,3)$ | 1251 | 1144 | 107 | 961 |
| $(6,4)$ | 1348 | 1275 | 73 | 1000 |

**PROVED · Finite scope.** All 5,681 target QP checks and 4,087 certified segment tests passed. These are checks, allowing repeated endpoints. Separately the 165 $K_4$-free primes at three from §6 each pass an exact rational QP at radii one and two. Only 61 at radius one and 68 at radius two even have a target with all exits in $F_i$ at **every** root, a necessary condition for any single matrix valid for all inputs.

For the linear checks a strict column is reconstructed by solving tight equations over the rationals and multiplying out every sign. A trivial cone is certified by a nonnegative combination of sign rows plus signed equalities with all coefficients strictly negative on the nonnegative original coordinates. A weak exclusion gives a row bounded above coefficientwise by a negative multiple of the deficit. For packing extrema the two feasible objectives coincide. For prices the lab checks (17) or the strict obstruction (18) in the claimed orientations. No failed numerical LP alone certifies a negative result.

**OPEN.** Mirror14 has exact sampled shipment optima here, with no all-weight radius-one conclusion. The fixed-matrix barrier on the 15-label graph leaves adaptive shipment on all $K_4$-free graphs open. The high-cutoff tests do not prove universal radius $h$. The outstanding covering alternative must satisfy the strict quantitative separations with a positive input and, at a balanced deletion, the asymmetric mass condition. The unresolved conditioning question concerns common feasibility after simultaneous implications, even when separate face witnesses exist. No CH counterexample or unrestricted proof is claimed.
