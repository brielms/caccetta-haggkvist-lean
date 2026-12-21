# Digraph Arithmetic Geometry at the exact CH threshold

**Turn 1. The conjecture remains open at $q=3$ and in general.** The main results are an all-$q$ reduction to an exactly balanced vertex, an identity for substitution into an interval, and a first-return test for the reciprocal heights. These are paper proofs with a rational Python lab. There is no Lean verification.

## 1. The local question

Write $O_i,I_i,F_i$ for successors, predecessors and distinct nonneighbors. A graph is $q$-free if its directed girth exceeds $q$. Throughout $q\ge3$ is an integer and graphs are finite nonempty loopless oriented graphs.

**Theorem A (proved).** If CH fails at cutoff $q$, then for each $\epsilon>0$ there exists a strongly connected $q$-free digraph with all the following properties.

* Its order is **exactly** $n=qd+1$, its outdegrees are all $d>0$, and $(I+qA^T)^{-1}\mathbf1>0$.
* Every indegree differs from $d$ by less than $\epsilon d$.
* More than $n/(q+1)$ vertices $i$ satisfy simultaneously
  $$
     d_i^-=d,\qquad \sum_{j\in O_i}d_j^->d^2.                     \tag{1}
  $$
* There is a missing arc which can be inserted preserving $q$-freeness.

Conversely, a graph as above with a safe insertion gives a CH failure. Thus universal saturation in the class specified by the first two bullets and strong connectivity is **equivalent** to CH, even for any one fixed $\epsilon>0$. The forward direction gives an independent sufficient target.

> **Balanced vertex test (open).** In a $q$-free $d$-outregular graph of order $qd+1$ with positive left equalizer, a vertex of indegree $d$ has $\sum_{j\in O_i}d_j^-\le d^2$.

It would suffice to exclude more than $n/(q+1)$ violations in the near-regular class. No converse from CH to the balanced vertex test is claimed. The degree deviation can be made small while the sign in (1) remains strict at every finite stage.

At three, (1) asks for a vertex with exactly $d$ predecessors, $d$ successors and $d$ gaps. The sum counts incoming arcs to the successors, with multiplicity. The construction below converts a total mass defect into that local excess, even when the original graph has no vertex at tied height.

## 2. Equalizers, integral lifts and the height pairing

The starting facts about equalizers and the minimal inverse come from [atg3.md](../../docs/atg3.md) and [the review of the directed extensions](../../docs/datg_review.md). We include proofs to fix the quantifiers. The additional constructions are the balancing operation in §3, the exact square expansion in §4 and the elimination in §5.

Let $A$ have tails on rows, $J=\mathbf1\mathbf1^T$, and put
$$
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad h=q-2.
$$
The integral matrix $B$ has determinant $1\bmod q$, so it is invertible over the rationals. Its inverse has denominators prime to $q$, and reduces to $I\bmod q$. Write
$$
 p=B^{-1}\mathbf1,\qquad r=B^{-T}\mathbf1,\qquad
 P=\mathbf1^Tp=\mathbf1^Tr.
$$
We specify when we need positivity of $r$. Given $p>0$, set
$$
 X=\operatorname{diag}p,\quad R=BX,\quad
 z=(hI+qF)p=(qP-1)\mathbf1-B^Tp,\quad
 D=z-h\mathbf1,\quad \delta=q(P-1).
$$
The stochastic matrix $R$ puts mass $p_i$ on $i$ and $qp_j$ on each successor $j$. Use the two local quantities
$$
 E=RD,\qquad b=hR(1/z)-\mathbf1.
$$
All divisions of vectors are coordinatewise. Since $z>0$, expansion at $h$ gives the exact comparison
$$
 E_i=-h b_i+\sum_jR_{ij}D_j^2/z_j.                              \tag{2}
$$
We have $B^Tp=(1+\delta)\mathbf1-D$. Pairing with $p$, or using the two ways of summing arcs, yields
$$
 p^TD=P\delta,\qquad
 r^TE=P\delta,\qquad
 p^TE=P\delta-\sum_i p_i(D_i-\delta)^2.                         \tag{3}
$$
Indeed $r^TR=p^T$ and $(p^TR)_j=p_j(1+\delta-D_j)$. Therefore $E\ge0$ on all rows implies $P\ge1$ even for signed $r$. Section 6 gives a counterexample to that stronger proposal. Theorem A needs only the sign on tied rows at $P=1$, where (2) also makes the reciprocal test sufficient.

### From ordinary failure to positive equalizers

**Proved.** Ordinary failure gives $K\mathbf1>0$. Minimize order among $q$-free graphs with $Ku>0,\ u\ge0$. Every strict witness is positive, since zero labels can be deleted. If $Kv\ge0$ and $v$ has a negative coordinate, add positive multiples of $v$ to $u$ until its first zero. This contradicts the preceding sentence. Applied to both signs of a kernel vector and then to inverse columns, this proves $H=K^{-1}\ge0$. Every row and column has positive sum. Thus
$$
 p=H\mathbf1/(1+\mathbf1^TH\mathbf1)>0,\qquad
 r=H^T\mathbf1/(1+\mathbf1^TH\mathbf1)>0,\qquad P<1.
$$
The formulas follow by multiplying by $B$ and $B^T$. No symmetry is imposed.

### Integral realization

**Proved.** Take the least common denominator $t_0$ of $p$. It is coprime to $q$. Multiply by a positive integer so that $t\equiv1\bmod q$. Then $w_i=tp_i$ are positive integers congruent to 1 modulo $q$, by $Bw=t\mathbf1$. Write $C_N^{1..k}$ for the graph on residues modulo $N$ with forward steps $1,\dots,k$, allowing $k=0$. Substitute $C_{w_i}^{1..(w_i-1)/q}$ at each vertex. A cycle contained in a block needs total positive advance at least its order. A cycle crossing blocks projects after dropping internal steps to a nonempty closed directed walk of no greater length. These observations prove preservation of $q$-freeness in this lift and in all $q$-free substitutions below.

The new order is $tP$ and every outdegree is $(t-1)/q$. Hence $P<1$ gives ordinary failure by integrality. In particular the universal weighted and ordinary statements are equivalent. At $P=1$ we obtain $n=t=qd+1$. Each copy in block $i$ has right weight $1/t$ and left weight $r_i/w_i$, since the internal closed row and column sums are both $w_i$. Its height equals $z_i$, since the internal row sum of $hI+qF$ in that block is $hw_i$. On functions constant on the blocks the new $R$ acts exactly as the original $R$, so $D,E,b$ pull back. If an original missing arc is safe, adding just one arc between the associated blocks is safe by projection.

For uniform $p=\mathbf1/n$ at $n=qd+1$, putting $c_i=d_i^--d$ gives
$$
 D_i=-q c_i/n,\qquad E_i=-q(c_i+q\sum_{j\in O_i}c_j)/n^2.        \tag{4}
$$
This is the numerical link to (1).

## 3. Balancing at one vertex

### The substitution formula

Let $G[H_i]$ denote substitution with all arcs from block $i$ to block $j$ when $i\to j$ in $G$. Suppose each inner graph has positive right equalizer $p^i$ with total $L_i$. The block masses $x_i$ must satisfy
$$
 Cx=\mathbf1,\qquad C=\operatorname{diag}(1/L_i)+qA_G,
 \qquad y_i=x_i/L_i.                                            \tag{5}
$$
The global vector on block $i$ is $y_i p^i$. This follows by separating the constant contribution of exterior successors in each block. Conversely any solution of (5) gives that equalizer. Uniqueness follows from invertibility of the full $B$, since a null vector of $C$ lifts to a null vector of $B$ by the same formula. The transpose gives the left solution using $C^T$ and the inner left vectors.

Define the rational number $\alpha(H)=1/L_H-1$. For $M=qk+1$, replacing every label of $C_M^{1..k}$ by $H$ divides $\alpha(H)$ by $M$. In fact each block mass is $L_H/(1+(M-1)L_H)$. The left masses are the same if the inner left equalizer is positive. At an inner label of height $z_v$, the new height is
$$
 \frac{z_v+h(M-1)L_H}{1+(M-1)L_H}.                               \tag{6}
$$
The outer gap count is $hk$, proving the formula. This scales deviations about $h$ exactly.

### A compensating interval

Start from the two-sided strict graph of §2 and write $P=s/t'$ in lowest terms with $\gcd(t',q)=1$. Use (6) with a sufficiently large $M\equiv1\bmod q$. The new graph $H_-$ has
$$
 a=\alpha(H_-)=\frac{t'-s}{Ms},\qquad 0<a<1/(q-1).
$$
We need a second graph $H_+$ with reciprocal total
$$
 u=1-(q-1)a=\frac{(M+q-1)s-(q-1)t'}{Ms}.
$$
The raw numerator is $t'\bmod q$, a unit. Thus the reduced numerator of $u$ is also a unit, including for composite $q$. Multiply numerator and denominator by a common positive integer in the appropriate invertible residue class to obtain
$$
 u=(qk+1)/m,\qquad k\ge1,\qquad m\ge q(k+1)+1.
$$
The last inequality is possible since $u<1$ and the scaling can be arbitrarily large. Take $H_+=C_m^{1..k}$, which realizes the required total in both orientations. Even adding **all** steps $k+1$ remains $q$-free. This use of an integral congruence supplies a genuine graph with a prescribed real normalization.

### The exact tie

On the directed cycle $0\to1\to\cdots\to q\to0$, put $H_-$ at $0,\ldots,q-2$, $H_+$ at $q-1$, and a singleton at $q$. Write
$$
 x=(q+1+a)^{-1}.
$$
Equation (5) has solution $x_0=\cdots=x_{q-1}=x$, $x_q=(1+a)x$. The three kinds of row give respectively
$$
 (1+a)x+qx,\qquad [1-(q-1)a]x+q(1+a)x,\qquad (1+a)x+qx,
$$
all equal to 1. The total is 1. For the left masses, the recursion $v_{i-1}=(1-v_i/L_i)/q$ around the cycle maps $[0,1/q]$ into itself with strictly positive lower endpoint of its image, since $0<1/L_i<q$. Each map contracts, so the composition has a fixed point there, giving positive left masses. The graph is strongly connected by going around the outer cycle. The safe insertion in $H_+$ stays safe.

In any substitution at total 1, $D_v=q[p(O_v)-p(I_v)]$. On summing against $p_v$ within a block, internal arc contributions cancel in pairs. Hence the $p$-weighted mean of $D$ on cycle block $j$ is $q(x_{j+1}-x_{j-1})$. In particular
$$
 \boxed{D_q=0,\qquad \overline D_0=-qax,\qquad E_q=-q^2ax^2<0.} \tag{7}
$$
The last equality uses the mass $qx$ assigned by $R_q$ to block zero. By (2), $b_q>0$. This is a point-mass failure of the harmonic test at the exact threshold. It also defeats every affine shift since $D_q=0$.

For the simultaneous game in the [directed report review](../../docs/datg_review.md), a probability $v$ with $Kv\le0$ must satisfy $Kv=0$ by pairing with $r>0$, hence $v=p$. The second matrix is $((q-1)K+K^T)/q$. Its value at $p$ is $-D/q$, which has a positive coordinate by (7). Thus this construction also forces a simultaneous-game failure at the singular boundary.

As $M$ grows, (6) makes every height in $H_-$ uniformly close to $h$. Heights in the regular $H_+$ are constant $q/u-2$, tending to $h$. The exterior formula for a label $v$ in block $i$ is $z_{iv}=y_i z^i_v+q(F_Gx)_i$. All $y_i,x_i$ tend to $1/(q+1)$ and each outer gap count is $h$. Thus $\max|D|\to0$. Choose a finite $M$ with $\max|D|<\epsilon/2$ and perform the integral lift. By (4) the relative indegree deviation is at most $n\max|D|/(n-1)<\epsilon$. All copies of the singleton satisfy (1), and their fraction is $(1+a)x>1/(q+1)$. Strong connectivity persists because the outer cycle can be traversed to return to any desired copy. This proves the forward assertion of Theorem A.

### Why saturation is equivalent

Suppose $Bp=\mathbf1,\ p>0,\ P=1$ and a safe arc $i\to j$ can be added. Write $K'=K+qe_i e_j^T$. If $K'v>0,\ v\ge0$ is impossible, finite separation gives a probability $y$ with $y^TK'\le0$. Indeed the convex hull of the columns is then disjoint from the open positive orthant, and separation from that cone gives such a nonnegative normal. Pairing with $p$ gives $q y_i p_j\le0$, so $y_i=0$ and $y^TK'=0$ by strict positivity of $p$. Consequently $y=(K'+J)^{-T}\mathbf1$. Every coordinate is $1\bmod q$ with denominator prime to $q$, impossible at $i$. Hence the augmented graph admits a strict witness, and §2 converts existence of a strict witness to ordinary failure. This implication does not require positive $r$.

**Logical scope.** The graph in (7) has large modules. It deliberately contains an original strict obstruction inside a block. Applying smaller-order CH to that block in a purported proof of the tie test would be circular if minimality was taken before the enlargement. The reduction removes the need to control a continuum of height levels. It does not confer minimality on the new graph.

## 4. An exact sum of squares for intervals

**Theorem B (proved).** Let $G=C_N^{1..k}$ with $k\ge1$ and $N\ge qk+1$. If each inner graph has a positive right equalizer with total $L_i\ge1$, then the substitution has a positive right equalizer and
$$
 E_{iv}=y_i^2 E^i_v+\mathcal S_i,\qquad \mathcal S_i\ge0.          \tag{8}
$$
Here $v$ is any member of block $i$ and the same correction applies to every member. Formula (10) below gives $\mathcal S_i$ explicitly. In particular the all-row arithmetic inequality is preserved at every depth when it holds at the leaves, since (3) then supplies $L_i\ge1$. A negative row at the top requires a negative row in its own inner block.

This uses the window operator of [the interval argument](../../docs/atg3.md#pure-lp-at-the-exact-threshold). The calculation here is for the arithmetic quantity $E$ and retains the exact residual, including for inner graphs that fail the one-step reciprocal test.

**Proof of existence.** On the cyclic indices, jump from $j$ by $k$ or $k+1$ with probabilities $1-1/(qL_j)$ and $1/(qL_j)$. Both are positive and the two steps generate the cyclic group, so the finite chain has a positive stationary measure $x$. Write $y_j=x_j/L_j$. Stationarity says
$$
 qx_{j+k}=qx_j+y_{j-1}-y_j .
$$
It follows by subtraction that $y_j+q\sum_{a=1}^k x_{j+a}$ is constant. Scale it to 1 to obtain (5).

**Local decomposition.** Use indices modulo $N$. Set $w_j=x_j-y_j\ge0$ and $e_j=\sum_{s=(q-1)k+1}^{N-k-1}x_{j+s}$, with an empty sum understood as zero. The gaps in the outer graph consist of $h$ disjoint length-$k$ windows after the immediate successor window, and the remaining mass $e_j$. Thus
$$
 D_{jv}=y_j D^j_v+\alpha_j,\qquad
 \alpha_j=h y_j-\sum_{\ell=1}^h y_{j+\ell k}+q e_j .
$$
The mean of $D_{jv}$ in block $j$ under $p^j/L_j$ is $\alpha_j+qw_j$ by (3). Applying the global stochastic row gives exactly
$$
 E_{iv}=y_i^2 E^i_v+y_i\alpha_i+
       q\sum_{s=1}^k x_{i+s}(\alpha_{i+s}+qw_{i+s}).             \tag{9}
$$

For the window starting at $i+\ell k$, let $Y_\ell$ be the $k+1$ entries of $y$ there. Write $V_\ell$ for the same list with the last $k$ entries replaced by $x$, and $W_\ell=V_\ell-Y_\ell$. Put $V=V_0$ and $\mathbf e=(e_i,\ldots,e_{i+k})^T$. Use the row-stochastic operator
$$
 (Kv)_0=v_k,\qquad (Kv)_s=((q-1)v_s+v_{s-1})/q\quad(1\le s\le k)
$$
in this section only. Its invariant weights are $\pi=(1,q,\ldots,q)$ by direct column summation. Denote the corresponding inner product by $\langle\ ,\ \rangle_\pi$.

Stationarity above, including the shared endpoint, gives
$Y_{\ell+1}=K Y_\ell+W_\ell-W_{\ell+1}$.
Iterating, then summing the telescoping coefficients of each $W_\ell$, gives
$$
 \sum_{\ell=1}^hY_\ell=\sum_{\ell=1}^h K^\ell V+
 (I-K^h)W_0-\sum_{\ell=1}^h K^{h-\ell} W_\ell .
$$
Indeed $W_0$ contributes $\sum_{\ell=1}^h(K^{\ell-1}-K^\ell)W_0$, and for $a\ge1$ the first contribution $-W_a$ is followed by $\sum_{\ell=a+1}^h(K^{\ell-a-1}-K^{\ell-a})W_a$. The last two terms of (9) together are the inner product of $V$ with $hV-\sum Y_\ell+2W_0+q\mathbf e$. Substitution now gives
$$
\begin{aligned}
 \mathcal S_i={}&\frac12\sum_{\ell=1}^h\sum_{s,t=0}^k
    \pi_s(K^\ell)_{st}(V_s-V_t)^2\\
 &+\left\langle V,(I+K^h)W_0+
       \sum_{\ell=1}^h K^{h-\ell}W_\ell+q\mathbf e\right\rangle_\pi .
                                                                    \tag{10}
\end{aligned}
$$
The square expansion uses invariance of $\pi$ for both squared terms. All summands are nonnegative. In particular $\mathcal S_i=0$ requires $V$ constant by the $\ell=1$ edges, all $W_0,\ldots,W_h=0$ by positivity of $V$ and invariance of $\pi$, and $\mathbf e=0$. These conditions also suffice. This proves (8).

**Why the sign restriction matters.** In §3 the inner totals in $q-1$ blocks are below one, so the terms involving $W_\ell$ have no general positive sign there. Formula (10) cannot be applied as a nonnegative payment to those blocks.

## 5. Eliminating high labels by first returns

The second approach keeps the original graph and both directions of its asymmetry. It does not require placing it on the boundary.

Put
$$
 N=\operatorname{diag}z-hR=q(\operatorname{diag}(Fp)-hAX),\qquad
 L=\{i:D_i\le0\},\qquad U=\{i:D_i>0\}.
$$
When $L$ is empty, $p^TD>0$ already gives $P>1$. Otherwise write
$$
 G=N_{UU}^{-1},\quad M=R_{LL}+hR_{LU}G R_{UL},\quad
 S=\operatorname{diag}(z_L)-hM.                                 \tag{11}
$$
With empty $U$ take the correction to be zero. In the nonempty case put $Z_U=\operatorname{diag}(z_U)$. The row sums of $h Z_U^{-1}R_{UU}$ are strictly less than 1. Consequently
$$
 G=\sum_{k\ge0}(h Z_U^{-1}R_{UU})^k Z_U^{-1}\ge0.
$$
This is an ordinary rational Green matrix. Starting at a low label, make one $R$ step. At each subsequent high label $j$, continue with probability $h/z_j$ and otherwise stop without returning. Then $M_{ij}$ is the probability of first returning to $L$ at $j$, including immediate returns. In particular $M\mathbf1\le\mathbf1$. On a $q$-free graph, after omitting holding steps, a nonconstant return to **the same** label uses at least $q+1$ arcs. Returns to other labels need no such lower bound.

Given a boundary value $f$ on $L$, define
$$
 v_L=f,\qquad v_U=hG R_{UL}f.
$$
Then $(Nv)_U=0$ and $(Nv)_L=Sf$. This is exact elimination of all the high-label variables.

### Two sufficient inequalities

**Theorem C (proved).** Either of the following conditions on a graph with positive $p$ implies $P\ge1$.

1. The first-return matrix satisfies $M(h/z_L)\le\mathbf1$.
2. The single scalar $p_L^TS\mathbf1$ is nonnegative.

Both are **conjectured** on $q$-free graphs with both equalizers positive. For closure by this route one only needs them as alternatives on minimal strict obstructions. They have different proofs.

**Reciprocal proof.** The first condition says $Sf\ge0$ for $f=h/z_L$. On a strongly connected graph the extension is positive. In general replace $f$ by $f+\eta\mathbf1$ and prescribe $(Nv)_U=\eta\mathbf1$ for $\eta>0$, giving $v_U=G(hR_{UL}v_L+\eta\mathbf1)>0$. The residual on $L$ changes by $\eta(S\mathbf1-hR_{LU}G\mathbf1)$. Since $f\ge1$, there is a fixed finite $C\ge0$ such that $(N+C\eta I)v\ge0$ on every label. For positive $v$ the identity underlying A1 in [atg3.md](../../docs/atg3.md#pure-lp-at-the-exact-threshold) is
$$
 \frac1q\sum_i p_i v_i^{-h-1}(Nv)_i
 =(P-1)\sum_i p_i v_i^{-h}-
 \sum_{i\to j}p_ip_jv_i^{-h}
 \left[(v_i/v_j)^h+h(v_j/v_i)-(h+1)\right].
$$
To check it, use $(Fp)_i=P-1+(h+1)p(O_i)-p(I_i)$ and reindex the incoming term. Each bracket is nonnegative by AM–GM on $h+1$ factors with product one. Thus $P-1+C\eta/q\ge0$ for every $\eta>0$, proving the result.

In terms of the original $b$, this condition is precisely
$$
 b_L+hR_{LU}G b_U\le0.                                         \tag{12}
$$
Indeed $N(h/z)=-h b$, and adding $hG b_U$ to the high coordinates makes their residual zero. Equation (12) allows positive terms of $b$ on high labels. It prices their paths back to the low set without selecting a common affine shift.

**Scalar proof.** Take $f=\mathbf1$, and put $u=G D_U$. Then $v_U=\mathbf1-u$ since $N\mathbf1=D$, and $0\le u\le1$ by the nonnegative extension and Green series. From $(p^TN)_j=p_j[(h+1)D_j-h\delta]$ one gets
$$
 \boxed{p_L^TS\mathbf1
 =\delta(P+h p_U^Tu)-(h+1)\sum_{j\in U}p_jD_j u_j.}             \tag{13}
$$
For the calculation, start with $p^TN\mathbf1=P\delta$ and subtract the high-coordinate contribution of $u$. The last sum is positive whenever $U$ is nonempty, because the zeroth Green term is positive on $D_U$. This proves the scalar test and shows that at $P=1$ it forces $D=0$, hence $p=r$. The symmetric A2 condition implies this test by evaluating $v^TXNv=p_L^TS\mathbf1$ on the extension. No converse is used.

**A local form of the scalar problem.** Let $a=\mathbf1-M\mathbf1=R_{LU}G D_U$ and $\ell_i=1-z_i/h$ for $i\in L$. Then $S\mathbf1=h(a-\ell)$. The open scalar inequality is exactly
$$
 \sum_{i\in L}p_i a_i\ \ge\ \sum_{i\in L}p_i\ell_i.             \tag{14}
$$
The left is the weighted probability of termination before return. The right is the prescribed deficit of the low labels. The stronger componentwise inequality is false. Its failure on substitutions is recorded below.

### A separate arithmetic restriction at minimal order

**Proved.** Use the minimal strict graph of §2 with $H=(B-J)^{-1}\ge0$. For any $2\le |T|<n$ and any set $C$ of common successors of $T$, write $\lambda=\mathbf1-\mathbf1_T-q\mathbf1_C$. Then
$$
 \lambda^T H e_k\ge0,\qquad
 |\det K|\,\lambda^T H e_k\equiv
 \operatorname{sgn}(\det K)
 \begin{cases} n-|T|& k\in T,\\1-|T|& k\notin T\end{cases}
 \pmod q .                                                       \tag{15}
$$
Thus there is a simultaneous lower bound by the least nonnegative residue at every impulse $k$. In particular every two-element $T$ has strictly positive slack for every exterior impulse. This refines the contraction test on the one mean vector $p$.

Indeed for $x=Hu$ with $u>0$, contract $T$ to one vertex of mass $x(T)$, keep all incoming arcs that hit $T$ and use precisely $C$ as exits. Any short cycle through the contracted vertex lifts by selecting the original member hit by the incoming arc. All unchanged rows retain strictness, so the merged row must have $x(T)+qx(C)\le\sum x_i$ by minimality. Pass to $u=e_k$ by continuity. For the congruence, $\operatorname{adj}(K)\equiv(1-n)I+J\bmod q$ by the adjugate of $I-J$ (valid as an integral identity). Multiply by $\lambda^T$ and take column $k$.

There is a sharp description of equality. Every off-diagonal entry of $H$ is positive since the corresponding adjugate entry is $1\bmod q$. Equality in (15)'s inequality requires $H_{kk}=0$. In that case let $T'=T\setminus\{k\}$ in the graph with $k$ deleted. Equality holds exactly when $T'$ is a module there, $C\setminus\{k\}$ is its full exterior successor set, and the internal closed scores on $T'$ for $H_{:k}$ are all $H_{:k}(T')$.

Here are details. On every smaller $q$-free graph there is a dual probability pricing its $K$ columns nonpositively, by the same separation as in §3. If $y>0$ and $Ky\ge0$ on that graph, pairing forces the dual prices to vanish and the dual probability to equal $B^{-T}\mathbf1$. It has no zero coordinate by reduction modulo $q$, so $Ky=0$. In a contraction with positive masses and equality on the merged row this observation forces every exterior predecessor to hit all merged members, since any gain would give strict slack. If a member has another exterior successor, keep that member as the representative, retaining all incoming arcs, the common exits and that extra arc. This is a subgraph of an induced graph and gives strict slack on its merged row, again impossible.

For $H_{kk}>0$, contracting on the positive column $H_{:k}$ would either leave unit slack at the exterior label $k$, or force $T$ to be a module by the preceding argument. A proper nontrivial module is impossible in a minimal strict graph. On the module some internal score is at most its mass by minimality, so contracting with all common exits would keep a strict witness strict. For $H_{kk}=0$ first delete $k$. The remaining column is positive and tight since $KH_{:k}=e_k$. Now contract $T'$ there (or simply retain its sole member). The same argument gives the stated module and exit properties, and subtracting the common exterior score gives internal tightness. Conversely these conditions give equality by adding the two scores. The diagonal cofactor also gives $n\equiv2\bmod q$ in this case, and (15) gives $|T'|\equiv1\bmod q$.

The inverse $H$ and the killed Green matrix $G$ have different domains. Equation (15) has only been proved on the minimal strict graph. Combining its column restrictions with (14) for the same graph remains open.

## 6. Exact lab results

Run from this directory with the supplied Python 3.12 environment.

~~~bash
python3 -B dag_lab.py --replay
python3 -B dag_lab.py --steps 5000 --seed 814889
~~~

The first command checks the saved graph masks without annealing. The second regenerates them. [dag_lab.py](dag_lab.py) uses [dag_controls.py](dag_controls.py), [dag_search.py](dag_search.py) and [dag_identities.py](dag_identities.py). [dag_search.json](dag_search.json) contains the run parameters and sorted labelled masks. [dag_results.json](dag_results.json) gives exact margins for the fixtures, group minima and witness indices into the mask array, starting at zero. A mask encodes the successors of a vertex by bit position.

The lab checks the following quantities with a nonnegative sign convention.

| JSON key | Quantity | Status |
|---|---|---|
| arithmetic | minimum $E_i$ on $D_i\le0$ | Open |
| tie_arithmetic | minimum $E_i$ on $D_i=0$ | Open, sufficient even if restricted to Theorem A |
| reciprocal | minimum $-b_i$ on $D_i\le0$ | Open, implies the preceding two by (2) |
| green | minimum component of $S(h/z_L)$ | Open, sufficient by Theorem C |
| mean | $p_L^TS\mathbf1$ | Open, sufficient by Theorem C |
| all_rows | minimum $E_i$ on all labels | Killed |
| flat | minimum component of $S\mathbf1$ | Killed |
| opposite | fix $v=1$ on $D\ge0$, solve $(Nv)_i=0$ on $D_i<0$, test the remaining rows | Killed |

An empty antecedent is recorded as null. The opposite test is recorded only if both sets are nonempty. Its interior matrix has no general invertibility guarantee. All its recorded solves here were nonsingular with positive extensions.

### Negative controls, including the exact boundary

For the five short-cycle controls the arithmetic, reciprocal, Green, mean and flat signs all fail. They have constant $z<h$, so the test on ties alone has **no** input on them. We therefore also performed the construction of §3 on each of them. These enlarged controls retain a short cycle and are not CH counterexamples. In every case the full substituted graph has $P=1$, positive equalizers, a tied singleton with the indicated $E_q<0$ and $b_q>0$. The subsequent integral lift was checked by exact row and column sums within each block.

| Seed | $q$ | Original $P$ | Original $E$ | $E_q$ after balancing | Lift $(n,d)$ | Excess in (1) |
|---|---:|---:|---:|---:|---:|---:|
| $C_3$ | 3 | $3/4$ | $-3/4$ | $-27/169$ | $(52,17)$ | 48 |
| $C_8^{1..3}$ | 3 | $4/5$ | $-3/5$ | $-36/289$ | $(34,11)$ | 16 |
| $C_{29}^{1..10}$ | 3 | $29/31$ | $-6/31$ | $-261/6962$ | $(118,39)$ | 58 |
| $C_{59}^{1..20}$ | 3 | $59/61$ | $-6/61$ | $-531/28322$ | $(238,79)$ | 118 |
| $C_8^{1..2}$ | 4 | $8/9$ | $-4/9$ | $-128/1681$ | $(205,51)$ | 200 |

In those five runs $M=1$ sufficed. As a separate check of **nontrivial dilution**, using $C_3$ at cutoffs $4,5,6$ required $M=5,6,7$ respectively. The lifted triples $(n,d,\text{excess})$ were $(77,19,30)$, $(111,22,54)$ and $(1057,176,4116)$. The last run exercises the modular construction at a composite cutoff.

### Positive controls and adversarial search

All 20 named $q$-free controls passed the open tests. Eight had a strictly low label, seven were exactly flat at $z=h$, and five had only high labels. They include both $\mathbb Z_{31}$ sinkless examples, Mirror14, the ten-vertex constant-vector counterexample, Arc12, $C_7^{1,2}[C_4^7]$, the specified nested example, the 13-vertex deleted-arc example, Inverse10, Shift10 and SplitCrown18. We used the actual positive equalizer on the 13-vertex example. Its old unit-weight Koszul counterexample concerns a different input. In particular the moving-mean test already killed in [the earlier notes](../../docs/atg3.md#pure-lp-at-the-exact-threshold) was not assumed.

There were 76 anneals, each with 5,000 proposed mutations in addition to its initial state. Mutations can force any ordered missing arc, remove edges of short returns and resaturate. The objectives target the arithmetic, reciprocal, Green or flat margins, with a separate pass targeting the worst arithmetic row anywhere. No reversal symmetry is required. Search scoring uses floating point. Every retained distinct labelled graph was then checked again over the rationals for both positive equalizers, $p\ne r$, and the stated signs. The lab verifies saturation by testing return paths of lengths $2,\ldots,q-1$ in both directions of each gap. It tests primeness by closing each pair under all vertices distinguishing its members by incoming or outgoing incidence. Any module containing the pair must contain its closure.

| $q$ | Mutations | Distinct eligible labelled primes | Different in/out degree multisets | Different $p,r$ multisets | Strict low present | Strict low and different degree multisets |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 250,000 | 1,374 | 615 | 872 | 186 | 4 |
| 4 | 80,000 | 405 | 175 | 278 | 0 | 0 |
| 5 | 50,000 | 203 | 22 | 136 | 0 | 0 |

No prime in this sample had a tie. All 1,982 passed the all-row arithmetic inequality. The low-label tests were active on just 186 primes. The different-multiset counts certify that the search reached graphs without a reversal isomorphism. Counts are deduplicated by labelled adjacency within the union of runs, without taking graph isomorphism classes. Neither a hit rate nor absence of a hit is a probability estimate for the conjecture.

To make the tests active, each prime $A$ was separately substituted as block zero of $C_{q+1}[A,1,\ldots,1]$. **All 1,982 such composites had a strictly low label.** These graphs are not counted as primes. The four open tests on low labels had zero failures there. The all-row result on this particular family is also predicted by (8). The flat test failed on 228 composites, all at three. The opposite test failed on 18 composites at three and one original prime at three.

There were 72 further interval substitutions at $q=3,4,5$, with 66 strict-low cases and 11 opposite-test failures. The four open low-label tests again had no failures. Four additional nonconstant controls had exact ties. For $C_{q+1}[\overline K_{q+1}, C_{q+2},1,\dots,1]$ the tied arithmetic margins were $9/64,16/125,25/216$, respectively, with $\overline K$ denoting an independent set. The graph $C_7^{1,2}[C_{27},C_{26}^{1,2},1,1,1,1,1]$ has $P=95/92$, one strict low, one tie, and tied margin $1683/16928$. None of these four controls has $P=1$. The lab independently checked (8)–(10) on 773 individual rows, including longer-than-tight intervals and the named controls as inner blocks.

### Exact counterexamples to stronger claims

All coordinates below are numbered from zero. The following $q=3$ graphs have both equalizers positive. The published tests in earlier notes that were already refuted are not being proposed again.

* **All rows, killed.** Start with masks $(48,5,128,70,544,524,19,337,75,270)$ and substitute an independent pair for label 1. The resulting 11-vertex graph has $P=526001/461416$. At each copy, $z=1791029/922832>1$ and $E=-32637895419/851618900224$. On the low labels $\min E=353325333837/851618900224>0$. This is why even a small change from the tied or low-row condition matters.
* **Flat boundary, killed.** Take $C_4[\mathrm{Inverse10},1,1,1]$, where Inverse10 has masks $(32,64,640,384,768,30,29,19,7,11)$. This saturated graph has $P=48662/47777$. The residual at 0 is $-41670031761/649705185454$. The reciprocal boundary has minimum residual $47070166012322265/930568280484351899>0$.
* **Opposite elimination, killed even on a saturated prime.** The annealer found masks $(46,88,186,368,736,1472,2944,5888,11264,7425,14338,12293,8203,23)$. Here $P=12271/11093$ and the residual at 1 is $-546879/142811282$. A second transparent example is $C_7^{1,2}[C_5,\overline K_2,1,1,1,1,1]$. Its only strict low is 9, the solve gives $v_9=6143/6067$, and the residual at 8 is $-364167/127795288$.

## 7. The remaining exact step

**Proved this turn.** The rational substitution construction gives the singular, strongly connected, positive-left reduction in Theorem A. In particular the single-label implication $z_i\le h\Rightarrow b_i\le0$ would close CH, even restricted to ties at total mass one. Theorem B gives an exact sum of squares under interval substitution. Theorem C gives a first-return criterion and a scalar energy identity. The inverse columns also satisfy (15) with the equality restrictions above.

**What the lab established.** The five short-cycle controls failed in the required direction, including after balancing. No failure of (12), (14), or the low-row arithmetic and reciprocal inequalities occurred in the reported $q$-free tests. Three stronger replacements were refuted. No nonconstant $q$-free example at $P=1$ was found. The search does not establish boundary rigidity.

**One Turn 2 target at three.** Prove the following cut inequality at an exactly balanced vertex of the tight outregular graph in Theorem A. Write $U=O_i$, $W=I_i$, $Z=F_i$, and let $e(X,Y)$ count arcs from $X$ to $Y$. All three sets have size $d$. The desired inequality is
$$
 \boxed{e(U,Z)\ \ge\ d+e(W,U)+e(Z,U).}                           \tag{16}
$$
Indeed $U$ sends no arc to $W$ by triangle-freeness, and none to $i$ by orientation. Subtracting the total outgoing count of $U$ from its incoming count cancels $e(U,U)$ and gives exactly the right side minus the left side of (16). A possible starting constraint is that each $z\in Z$ forbids the entire rectangle
$(O_z\cap W)\times(I_z\cap U)$ from $W\to U$, by the triangle $w\to u\to z\to w$. In fact let $\mathcal R$ be the union of those rectangles and let $s$ count the missing pairs $(w,u)\in W\times U$ on which $w\to u$ can be safely added. Then
$$
 e(W,U)=d^2-|\mathcal R|-s.
$$
A missing $w\to u$ is blocked exactly by a path $u\to z\to w$. The middle label cannot be $i$, in $W$, or in $U$, since $U$ sends to neither $i$ nor $W$. This proves the identity without saturation. Equivalently, the exact target is
$$
 |\mathcal R|+s\ \ge\ d^2+d-e(U,Z)+e(Z,U).
$$
It counts each blocked pair only once. Controlling the rectangle overlaps at this threshold is the missing step. An argument that simply assumes saturation at $P=1$ would already be assuming the equivalent statement of Theorem A.
