# Turn 4 · The optimal laws at a first failure of the separated-cut inequality

**OPEN.** I do not prove CH(3). The main reductions below hold for every integer $q\ge3$. The most useful change in the problem is that the entire three-price optimization can be solved **for a violating cut at the first failing order**. For closure one can then use two levels, with both laws strictly positive, on **every** root deletion. Section 4 uses smaller-order induction on several replacement vertices at once. Section 5 gives exact counterexamples to two proposed shortcuts.

## 1. PROVED · The first failing order and both games

Write $B_G=\mathrm{Id}+qA_G$, with arcs going from rows to columns, $K_G=B_G-\mathbf1\mathbf1^T$, and $J=\mathbf1\mathbf1^T$ in any indicated dimension. A graph is $q$-free if it is oriented and has directed girth greater than $q$. A strict witness is $v\ge0$ with $K_Gv>0$. Write
$$
 \mathcal D(G)=\{r\ge0:\mathbf1^Tr=1,\ B_G^Tr\le\mathbf1\}.
$$
Finite minimax says that a graph has no strict witness exactly when $\mathcal D(G)$ is nonempty. This is weighted CH in the form used here. A strict witness gives an ordinary counterexample as an existence statement. Restrict to its positive support and approximate large multiples by integers $a_i\equiv1\bmod q$ with bounded rounding errors. The strict inequalities persist. Substitute the cyclic graph with steps $1,\ldots,(a_i-1)/q$ on each block of size $a_i$, with complete arcs between blocks on the original arcs. A closed internal walk of length at most $q$ cannot wind around the circle, and a short cycle visiting several blocks would project to a short closed walk. Every copy has $1+qd^+=a_i+qa(O_i)>\sum_j a_j$. Conversely unit weights suffice on an ordinary counterexample.

Let $G$ have $m$ vertices in three parts $O,Z,I$, with $O,I$ nonempty and no path from $O$ to $I$ of length at most $q-2$. Write $N=V(G)\setminus O$, $t=\min B_Gw$, $u=\min_{V(G)\setminus I}B_Gw$. For probability vectors let
$$
 \begin{aligned}
 \mathcal W&=\{w:qw(O)=1,\ qw(I)\ge1\},&
 \mathcal W_0&=\{w:qw(O)=1\},\\
 \mathcal S&=\{\sigma:q\sigma(I)\le1\},&
 M_X&=\max_{j\in X}(B_G^T\sigma)_j.
 \end{aligned}
$$
Use closed simplices for optimization. A strict inequality on a face persists after mixing with a sufficiently small amount of a positive admissible law. Define the two values in units where the threshold is one,
$$
 \begin{aligned}
 V&=\max_{\mathcal W}\frac{t+(q-1)u}{q}
   =\min_{\mathcal S}\frac{M_O+M_I+(q-2)M_N}{q},\\
 V_0&=\max_{\mathcal W_0}\frac{t+(q-1)u}{q}
   =\min_{\mathcal S}\frac{M_O+(q-1)M_N}{q}.                 \tag{56}
 \end{aligned}
$$
Indeed, minimize $\sigma^TB_Gw$ first. One may reserve $(q-1)/q$ on the complement of $I$ and leave $1/q$ free. Maximizing first, reserve $1/q$ on $O$, then $1/q$ on $I$ in the first game only, and spend the remainder on $N$. This proves (56) by finite minimax. The lab reports $qV$.

**Reduction at the first failing order.** If the least order with a strict witness is $n$, the least order with $V>1$ and the least order with $V_0>1$ are both $n-1$. Moreover **every** root deletion of **every** strict graph of order $n$ has $V_0>1$, in both orientations.

Here and below adjoining the root $k$ means adding exactly $I\to k\to O$. The enlarged graph $D$ is $q$-free by separation. Below, $O_v$ and $I_v$ denote the sets of successors and predecessors of a vertex, in the graph under discussion. If $G$ has no strict witness and $V_0>1$, then $t\le1<u$ at a violation. Put
$$
 b=(u-t)/q,\qquad \delta=(t+(q-1)u)/q-1.
$$
For $x|_G=w,\ x_k=b$, the $k$th row of $K_Dx$ is zero and all other rows are at least $\delta>0$. Increase one coordinate of $O$ slightly to obtain a strict witness. Thus no cut of order below $n-1$ can fail.

For the converse and later use, set $K=K_D$ for a strict graph of least order $n$. Every strict witness is positive by restriction to its support. If $Kv\ge0$ and $v$ has a negative coordinate, add a positive multiple of $v$ to a strict witness until the first coordinate vanishes. This is impossible. Apply the argument to both signs of a kernel vector and then to inverse columns. It proves
$$
 H=K^{-1}\ge0,\qquad
 \operatorname{adj}K\equiv J-(n-1)\mathrm{Id}\pmod q.          \tag{57}
$$
The congruence follows by substituting $\mathrm{Id}-J$ into the adjugate polynomial, using its eigenvalues $1,1-n$. In particular every off-diagonal entry of $H$ is positive. Thus $H^T\mathbf1$ witnesses strictness in the reverse graph. Every vertex has predecessors and successors since either kind of sink precludes strictness in the corresponding orientation.

No two different vertices have nested out-neighborhoods. If $O_a\subseteq O_b$, merge them, using their common exits and the union of their exterior predecessors. These sets are disjoint and a short cycle through the merged vertex lifts using the member hit by the entering arc. Give the merger the sum of their masses. The new row has at least the former score of $a$ and all other scores weakly increase. This contradicts minimality. Reversal gives the same assertion for in-neighborhoods.

Use $p=H\mathbf1/(1+\mathbf1^TH\mathbf1)$, so $B_Dp=\mathbf1$, $P=\sum p<1$, and put $\eta=1-P$. At any root $k$, transfer $\eta/q$ from its successors $O$ proportionally to their masses to its predecessors $I$. The transfer is possible because $qp(O)=1-p_k>\eta$. Row $k$ now has score $P$ and every other row has score strictly above $P$, by noncontainment and the diagonal coefficient one. Deleting $k$ and dividing the remaining weights by $P-p_k$ yields $V_0>1$. For some $k$, $p(I_k)\ge p(O_k)$ by summing their differences against $p_k$. This root gives $V>1$ as well. In particular the proof of the order statement uses no degree lower bound beyond one.

**Degree detail at three.** If $I_k=\{x\}$, no other vertex may have $x$ as predecessor. Hence $O_x=\{k\}$. To exclude this configuration at the **root of a capped violation**, use $w(I)=i\ge1/3$. We have $t\le i$ and $u\le1/3+3(2/3-i)$ by CH on $O$. Thus $t+2u\le14/3-5i\le3$. Below we only need $|I|\ge2$ at such a root. Noncontainment on its own allows a paired singleton.

If one minimizes arcs among strict graphs at this first order, one also has $qH_{ji}\ge1$ on every arc $i\to j$. Otherwise deleting that arc leaves the nonnegative inverse $H+qHe_i e_j^TH/(1-qH_{ji})$, as multiplication verifies. Applying it to $\mathbf1$ contradicts arc minimality. Minimizing only the arcs of a fixed partition in (56) does not give this conclusion for free. The arc-minimal choice is made on the enlarged graph before choosing the violating root.

## 2. PROVED · Theorem J. Exact KKT solutions, including the active incoming constraint

Fix any root of a first strict graph and write $E=\mathbf1-e_k$ on $D$. For $j\ne k$ define
$$
 s_j=E^TH e_j=q\sum_{v\in O}H_{vj}>0,\qquad
 m_j=(K^TH)_{kj}=q\sum_{v\in I}H_{vj}-s_j.
$$
The first identity uses row $k$ of $KH$. Write $S=\sum_{j\ne k}s_j$, $T=\sum_{j\ne k}m_j$, $\mu=\max_{j\ne k}m_j/s_j$ and $J_*=\arg\max_{j\ne k}m_j/s_j$. Neither $T$ nor the individual $m_j$ is assumed positive.

### The primal

For $V_0$ the optimal excess is $\delta_0=1/S$, and the unique optimal extension is $x=\delta_0 HE$. For $V>1$ the following table gives **all** optima. Write $x=Hd$ with $d_k=0$, $w=x|_G$, $b=x_k$. Then
$$
\begin{array}{c|c|c}
 &\delta=V-1 & d\\ \hline
 T\ge0&1/S&\delta E\\
 T<0&(S-T/\mu)^{-1}&\delta E+f,\quad
 f\ge0,\ \operatorname{supp}f\subseteq J_*,\quad
 s^Tf=-\delta T/\mu
\end{array}                                                        \tag{58}
$$
In the second line $\mu>0$. In either game $w>0$, $b>0$. The capped optimum has $qw(I)>1$ exactly for $T>0$. At a primal extreme point at most one old row has surplus above its prescribed level.

**Proof.** At any positive excess let $b,\delta$ be as in §1. Then $d=Kx$ satisfies
$$
 d_k=0,\qquad d|_G\ge\delta\mathbf1,\qquad
 s^Td=1,\qquad m^Td=qw(I)-1.                                  \tag{59}
$$
Here the vectors $s,m$ act only on the old indices. Conversely the first three constraints give $x=Hd>0$ by (57), $w(G)=1$ and $qw(O)=1$. The last scalar must be nonnegative only in the capped game. The old scores are
$$
 B_G w=(1+b)\mathbf1-qb\mathbf1_I+d|_G.                        \tag{60}
$$
Hence the objective is at least $1+\delta$. With no incoming constraint the largest possible floor is $1/S$, uniquely. It remains feasible if $T\ge0$. For $T<0$ a strictly feasible floor requires $\mu>0$. Writing $d=\delta E+f$, one has
$$
 0\le\delta T+m^Tf\le\delta T+\mu(1-\delta S).
$$
Equality in the last inequality requires exactly the support condition in (58), and allocating that mass attains the bound. These $d$ give all optimizers by (59). The map to optimal $w$ is injective since equality in the objective forces both minima in (60) to be sharp at their two bounds, so $b=(u-t)/q$. It is affine on the displayed simplex. This proves the extreme-point assertion.

### The dual

The following formula gives all optimal laws when $V>1$,
$$
 \widehat\sigma=\delta H^T(E-\lambda K e_k),\qquad
 \sigma=\widehat\sigma|_G,\quad c=\widehat\sigma_k,\qquad
 \sigma_j=\delta(s_j-\lambda m_j).                              \tag{61}
$$
For $T>0$ take $\lambda=0$, for $T<0$ take $\lambda=1/\mu$, and for $T=0$ take **any** $\lambda\ge0$ making $s-\lambda m\ge0$. For $V_0$ take only $\lambda=0,\delta=\delta_0$. The levels and normalization are
$$
 \begin{aligned}
 q\sigma(I)&=1,\qquad
 B_G^T\sigma=(1+\delta+c+\delta\lambda)\mathbf1
                 -qc\mathbf1_O-q\delta\lambda\mathbf1_I,\\
 M_Z-M_I&=q\delta\lambda,\qquad M_Z-M_O=qc.                    \tag{62}
 \end{aligned}
$$
The coordinate $c$ is an auxiliary multiplier. For $\lambda=0$ it is strictly positive. In the $T<0$ case the zero set of the optimal law is **exactly** $J_*$. At $T=0$ it would be unjustified to infer uniqueness merely from invertibility of $B_G$.

**Proof.** $Z$ is nonempty, since if it were empty CH on $O$ and the lack of $O\to I$ would give $u\le1/q$. In (61), $\sigma(G)=\delta(S-\lambda T)=1$. Row $k$ of $K^T\widehat\sigma=\delta(E-\lambda Ke_k)$ gives the first equality in (62), and the old rows give the other identities. Substitution gives exactly the primal objective in (56). Conversely in any optimal pair, $t<u$ forces the law to use its entire allowance on $I$. It charges only rows at $t$ there and at $u$ elsewhere. Maximization against that law uses positive weights on every vertex. Moving mass within each part therefore forces constant prices on each. Since $w(Z)>0$, moving mass to $I$ gives $M_Z\ge M_I$, with equality if $qw(I)>1$. For the relaxed game $M_Z=M_I$ without qualification. The objective now determines $M_Z=1+\delta+c+\delta\lambda$ with $c=(M_Z-M_O)/q$ and $\lambda=(M_Z-M_I)/(q\delta)$. Completing the law at $k$ recovers the linear equation above and thus (61). Normalization and nonnegativity give the stated alternatives.

In fact $T=0$ gives a genuine segment. If every $m_j=0$ off $k$, then row $k$ of $K^TH$ is a multiple of $e_k^T$, so row $k$ of $K^T$ is proportional to row $k$ of $K$. They agree at a gap and differ at a successor, impossible. Hence $\mu>0$ in this case. Two further consistency checks are
$$
 q\sum_{j\in I}s_j=S,\qquad q\sum_{j\in I}m_j=T .
$$
Multiply $E^TH$ and row $k$ of $K^TH$ by $Ke_k=q\mathbf1_I-E$ and use $K_{kk}=0$.

### A smaller, two-level target for pure CH

For **every** deletion in the first failure the relaxed game gives
$$
\boxed{
 \begin{aligned}
 B_G w&=(1+\delta_0+b)\mathbf1-qb\mathbf1_I,&qw(O)&=1,\\
 B_G^T\sigma&=(1+\delta_0+c)\mathbf1-qc\mathbf1_O,&q\sigma(I)&=1 .
 \end{aligned}}                                                \tag{63}
$$
Both probability vectors and $b,c,\delta_0$ are strictly positive. The two laws exchange roles under reversal. Every $r\in\mathcal D(G)$ satisfies $qr(I)\ge1+\delta_0/b$, by pairing with $w$ in (63). Every $r'\in\mathcal D(G^{\rm op})$ satisfies $qr'(O)\ge1+\delta_0/c$. Thus all these deletions are hard in **both** directions.

Conversely just the first line of (63) with $b,\delta_0>0$ and a positive probability $w$ gives a strict witness by §1. The second line alone does the same on reversal. Consequently excluding the positive two-level law on separated cuts is equivalent to CH, even without a heavy-mass condition. The point of the relaxation is that a first counterexample supplies it simultaneously at every root. The active-constraint zero coordinates of (61) can be avoided entirely in this version.

## 3. PROVED · Four rational scalars on $G$ and arithmetic of the optimal face

Here is a direct test for (63) using only matrices of order $m$. Put $R=B_G^{-1}$, which exists since $B_G\equiv\mathrm{Id}\bmod q$. Define signed quantities
$$
 P=\mathbf1^TR\mathbf1,\quad A=q\mathbf1_O^TR\mathbf1,\quad
 D=q\mathbf1^TR\mathbf1_I,\quad C=q^2\mathbf1_O^TR\mathbf1_I,\quad
 L=AD-PC,\quad F=(P-1)(C-1)-(A-1)(D-1).
$$
These letters are local to this section. At a first failure $L\ne0$ and
$$
 \boxed{\delta_0=F/L,\quad b=(P-A)/L,\quad c=(P-D)/L.}          \tag{64}
$$
The two probability tests are entrywise positivity of
$$
 w=R\big((D-C)\mathbf1-q(P-A)\mathbf1_I\big)/L,\qquad
 \sigma=R^T\big((A-C)\mathbf1-q(P-D)\mathbf1_O\big)/L.          \tag{65}
$$
Thus for closure one may check only cuts with the three ratios positive. On those cuts, **either** positive vector in (65) suffices to produce a strict graph. In a first failure both are positive on every deletion.

**Proof.** For $a=1+\delta_0+b$, the first line of (63) gives $Pa-Db=1$, $Aa-Cb=1$. If this system had a nonzero homogeneous solution $(a',b')$, the extension $x'$ with old part $R(a'\mathbf1-qb'\mathbf1_I)$ and root coordinate $b'$ would have old sum zero, old $O$-mass zero and $Kx'=(a'-b')E$. Thus $0=E^Tx'=(a'-b')S$. This forces $x'=0$ and $a'=b'=0$. Cramer's rule gives $a=(D-C)/L$, $b=(P-A)/L$. Subtracting $1+b$ gives (64), and transposition gives the other law. Conversely the displayed formulas solve the equations by direct substitution when $L\ne0$. As a check, eliminating $B_G$ in the bordered matrix with leading block $B_{G+k}$, last column and row ones, and bottom-right entry one gives
$$
 \det K_{G+k}=\det B_G\det\begin{pmatrix}1-C&1-A\\1-D&1-P\end{pmatrix}
             =\det B_G\,F .
$$

**BARRIER · Scalar signs and hardness in both orientations do not suffice.** At three use $G$ with rows $0\to1$, $1\to2,3$, $2\to3$, and $O=\{0\}$, $I=\{3\}$. Here $(P,A,D,C)=(-8,-33,-42,-162)$,
$$
 (\delta_0,b,c)=(1/18,5/18,17/45),\quad
 w=(1/3,1/3,-1/6,1/2),\quad
 \sigma=(3/10,8/15,-1/6,1/3).
$$
The two ordinary minimum prices on the prescribed incoming sets are $1/2,4/7$ respectively, as certified by the lab. The original capped game has $3V=49/18$. Both signed laws fail on vertex 2.

### What the congruences actually force

Use the ring of rationals with denominators coprime to $q$. The finite expansion
$R\equiv\sum_{\ell=0}^{q-2}(-q A_G)^\ell\bmod q^{q-1}$, obtained by multiplying by $B_G$, gives
$$
                   C\equiv0\pmod {q^{q+1}}.                  \tag{66}
$$
Indeed every indicated walk from $O$ to $I$ is excluded, including length zero. In particular $L\equiv AD\bmod q^{q+1}$. If $o=|O|,\ i=|I|,\ z=|Z|$, then $L/q^2\equiv oi\bmod q$. This statement does not require $o,i$ to be units.

Return to (57)–(62), with signed $d_0=\det K$, $m=n-1$. For $j\ne k$,
$$
 \begin{aligned}
 d_0s_j/q&\equiv o-m[j\in O],\\
 d_0m_j/q&\equiv i-o-m([j\in I]-[j\in O]) \pmod q .           \tag{67}
 \end{aligned}
$$
These are integer identities modulo $q$ from the two sums in §2 and (57). If two maximizing ratios $m_j/s_j$ tie in distinct parts, the two rows of residues have vanishing cross determinant. Equivalently use the pairs $(o-m[j\in O],i-m[j\in I])$. Their cross determinant is up to sign $m$ times the size of the **third** part. Thus if all three sizes and $m$ are units, the entire possible surplus set $J_*$ lies in one part.

There are also integer congruences
$$
 \frac{d_0(HE)_v}{q}\equiv i-m[v\in I]\quad(v\ne k),\qquad
 \frac{d_0S}{q^2}\equiv oi,\qquad
 \frac{d_0T}{q^2}\equiv-i(2o+z)\pmod q .                       \tag{68}
$$
For a short proof write $K^T e_k=q\mathbf1_O-E$ and $Ke_k=q\mathbf1_I-E$. Hence $HE=qH\mathbf1_I-e_k$. Summing (57) over $I$ gives the first formula. Then $S=q\mathbf1_O^THE$ and $T=q(\mathbf1_I-\mathbf1_O)^THE$ give the other two. In particular $T=0$ requires $q\mid i(2o+z)$. None of these reductions compares the real signs in (65).

## 4. PROVED · Theorem K. Coupled exclusions and replacement by several vertices

Work at three except in the explicitly general statements. Fix a capped violation at the first order, with weights normalized as in §1, and put
$$
 o=w(O)=1/3,\quad i=w(I),\quad z=w(Z),\quad
 b=(u-t)/3,\quad \delta=(t+2u)/3-1>0 .
$$
Thus $u=1+b+\delta,\ t=1-2b+\delta$. CH on $O$ gives $u\le o+3z$ and CH on $G$ gives $t\le1$. In particular
$$
 2/9<z\le1/3,\qquad 1/3\le i<4/9,\qquad t>7/3-6z.
$$
The root extension at mass $b$ has excess zero at $k$ and excess at least $\delta$ elsewhere. By §1, $|I|\ge2$. The arguments below allow surplus in any old row.

### Paths, prices and the third side of the triangle

For sets $S\subseteq O$, $T\subseteq Z$, write $N_Z(S)$ and $N_I(T)$ for their successor unions in the indicated parts. Let $\Delta=3z+o-u\ge0$. CH on $S\ne\varnothing$ and on $O\cup T$ gives
$$
 3w(N_Z(S))\ge u-1+2w(S),\qquad
 3w(N_I(T))\ge2w(T)-\Delta.                                  \tag{69}
$$
For the first inequality take a row of internal score at most $w(S)$, with all exterior targets in $(O\setminus S)\cup N_Z(S)$. For the second use internal score at most $o+w(T)$ and exterior targets in $(Z\setminus T)\cup N_I(T)$.

The three-layer network $O\to Z\to I$ has a fractional packing of paths with vertex capacities $w_v$ and total mass at least
$$
                    \frac59(u-o)-z>\frac1{27}.                \tag{70}
$$
Indeed if the surviving sources of a vertex cut form $S\ne\varnothing$, let $T$ be the surviving reachable middle vertices. Write $s=w(S),r=w(N_Z(S)),a=w(T)$. The cut costs at least
$$
 o-s+r-a+w(N_I(T))
 \ \ge\ o-s+(2r-\Delta)/3
 \ \ge\ o-s+2(u-1+2s)/9-\Delta/3.
$$
This is minimized at $s=o$, giving (70). Deleting all sources costs $o$, sufficient since $u\le o+3z$ gives the claimed bound at most $2z/3$. Split each vertex into an entrance and exit with capacity $w_v$ between them and use capacity two for every other edge. Max-flow/min-cut proves the claim. Every routed endpoint pair is a gap, since the forward arc is excluded and the reverse would close a triangle.

For each $v\in O$ put $p_v=w(I_v\cap I)$ where $I_v$ denotes predecessors. Use (69) with $T=O_v\cap Z$, where $O_v$ denotes successors. No point of $N_I(T)$ can point to $v$, and $3w(T)\ge u-(B_O w_O)_v$. Thus
$$
 3(i-p_v)\ge \tfrac23(u-(B_O w_O)_v)-\Delta,\qquad
                 9p_v\le7-5u+2(B_Ow_O)_v.                   \tag{71}
$$
In particular every $\rho\in\mathcal D(O)$ simultaneously satisfies
$$
 \sum_{x\in I}w_x\rho(O_x\cap O)\le 8/27-5(u-1)/9,\qquad
 \sum_{z'\in Z}w_{z'}\rho(I_{z'}\cap O)\ge (u-o)/3 .
$$
The second inequality pairs the scores on $O$ with $\rho$. The first follows from (71) since $\rho^TB_Ow_O\le o$.

**All $q$.** With $o=1/q$ and $\alpha=(q-1)/q$ the first price bound generalizes to
$$
 \sum_{x\in I}w_x\rho(O_x\cap O)
 \le\alpha^q-(1-\alpha^{q-1})(u-1).                           \tag{72}
$$
Choose nested $R_0=O,\ldots,R_{q-2}=V(G)\setminus I,R_{q-1}=V(G)$ with every exit of $R_j$ in $R_{j+1}$, using reachability in at most $j$ steps for intermediate sets. Fix $v\in O$. Set $S_1=O\cup O_v$ and $S_{j+1}=R_j\cup O^+(S_j)$ for $1\le j\le q-2$, using the union of successors. Then $R_{j-1}\subseteq S_j\subseteq R_j$. Every point of $S_j\setminus R_{j-1}$ can be reached in $j$ steps from $v$, since its predecessor in $S_{j-1}$ must lie outside $R_{j-2}$ for $j\ge2$. Hence $S_{q-1}\cap I$ avoids all predecessors of $v$. We have
$$
 w(S_1)\ge o+(u-(B_O w_O)_v)/q,\qquad
 w(S_{j+1})\ge u/q+\alpha w(S_j).
$$
The recurrence uses CH on $S_j$, whose outside targets lie in $S_{j+1}\setminus S_j$. Iteration gives
$w(I_v\cap I)\le1-(1-\alpha^{q-1})u-\alpha^{q-2}(o-(B_Ow_O)_v/q)$.
Average against $\rho$ to obtain (72).

### A sequence of forbidden-rectangle tests at three

Here is a stronger use of induction than applying CH to the two end sets separately. One can replace an arbitrary part of $I$ by **several** vertices and allow the exits of each replacement to depend on how much of the demand from $Z$ has already been met.

Take $T\subseteq I$ with $|T|\ge2$, $p=w(T)$, $r_v=w(O_v\cap T)$, $R=\max_{v\in Z}r_v$. Take a real $\lambda$ such that
$$
 0\le\lambda<R,\qquad 2\lambda\le b+p-R,\qquad
 2\lambda\le p-r_v\quad(v\in I\setminus T).
$$
For $\lambda\le a<R$ define
$$
 \begin{aligned}
 H_a&=\{v\in Z:r_v>a\},\\
 D_a&=\{v\in O:w(O_v\cap H_a)>\lambda\},\\
 J_a&=\{v\in Z:w(O_v\cap(I\cup H_a))\le\lambda\},\qquad
 f(a)=w(D_a)-w(J_a).
 \end{aligned}
$$
The dependence on $T,\lambda$ is suppressed. In particular $J_a$ is disjoint from $H_\lambda$. For **each** partition
$$
 \lambda=a_0<a_1<\cdots<a_d=R,\qquad 1\le d<|T|,\qquad
 \ell_j=a_j-a_{j-1},
$$
one has
$$
 \boxed{\quad
 \max_{1\le j\le d}
 \left(f(a_{j-1})+a_{j-1}+\tfrac23\ell_j\right)
 \ \ge\ p+\tfrac23(b+\delta)-\lambda .
 \quad}                                                        \tag{73}
$$
No regularity or symmetry of the original optimal law is needed.

**Construction.** Delete $T$, change the root mass to $b+p-R-2\lambda$, and add vertices $s_1,\ldots,s_d$ of masses $\ell_1,\ldots,\ell_d$, ordered with all arcs $s_j\to s_l$ for $j<l$. For $a=a_{j-1}$ the old vertices sending to $s_j$ and receiving from it, respectively, are
$$
 (I\setminus T)\cup H_a,\qquad
 \{k\}\cup(O\setminus D_a)\cup J_a .
$$
Delete every old arc from the second set into the first, for all $j$. These deletions create no short cycle. The two sets are disjoint, and the deletions prevent triangles using a single new vertex. A triangle using two new vertices would require an old vertex which receives from a new vertex and sends to some new vertex. None exists since all $J_a$ avoid $H_\lambda$. The new vertices themselves induce a transitive tournament.

The new total is $1+b-3\lambda$. At $v\in I\setminus T$ the change of excess equals $3(p-r_v-2\lambda)\ge0$. Each $v\in H_\lambda$ points to a prefix of the new vertices of mass at least $r_v-\lambda$. It loses $r_v$ in $T$ and has no further deletions. For $v\in O$ the sets $H_a$ are nested, and the largest deleted set of its successors has mass at most $\lambda$. For $v\in Z\setminus H_\lambda$, if $v$ belongs to any $J_a$, the largest relevant $I\cup H_a$ charges at most $\lambda$, including the lost successors in $T$. If it belongs to none, it loses only $r_v\le\lambda$. This checks that all surviving old vertices other than $k$ have excess at least $\delta$.

The root has excess $p-R+\lambda\ge0$. At $s_j$ the excess is
$$
 \ell_j+3\big(b+p-R-2\lambda+R-a_j+1/3-f(a_{j-1})\big)
       -(1+b-3\lambda)
 =2b+3p-3\lambda-3a_{j-1}-2\ell_j-3f(a_{j-1}).
$$
The graph has strictly fewer vertices than the first failure. Take a CH law on it, with mass $\alpha$ at $k$ and total mass $\beta$ on the new vertices. Then $\alpha+3\beta\le1$ from column $k$ and $\alpha\le1/3$ from any column of $O$. Thus $\beta>0$ since the average excess is nonpositive. Also $1-\alpha-\beta\ge2\beta$, so some new excess is at most $-2\delta$. This is (73).

For $T=I$, CH on $O\cup Z$ gives $3R\ge b+i+\delta$, since all its restricted scores are at least $u-3R$. Therefore $L_0=(b+i-R)/2$ satisfies $b/2\le L_0\le R-\delta/2$. Taking one replacement in (73) gives, for **every** $0\le\lambda\le L_0$,
$$
 3w(D_\lambda)\ge i+2\delta+4(L_0-\lambda)+3w(J_\lambda).       \tag{74}
$$
If $v\in D_\lambda$, it sends more than $\lambda$ to $Z$ and has a successor $z'\in Z$ sending more than $\lambda$ to $I$. None of the latter targets can point back to $v$. Integrating (74) gives
$$
 \sum_{v\in O} w_v\min\{L_0,w(O_v\cap Z),i-w(I_v\cap I)\}
 \ge \frac{L_0(i+2\delta+2L_0)}3+
                     \int_0^{L_0} w(J_\lambda)\,d\lambda .     \tag{75}
$$
This uses the same starting vertex for both required large degrees and the forbidden third side. Changes at finitely many endpoints do not affect the integral.

### Theorem L · PROVED · Same-order replacements and exact equality

There is a way to gain **one additional replacement**. The choice of graph and normalization in this paragraph are different from (73). Among $3$-free graphs of the first failing order choose one with largest game value
$$
 \Lambda=\max_{x\in\Delta}\min_v(B_Dx)_v>1.
$$
By (57) the normalized vectors $H\mathbf1$ and $H^T\mathbf1$ are positive and have the same normalizing sum. They equalize all rows and columns, so they are optimal by minimax. More generally, on any 3-free graph at this order admitting a probability with all scores at least $\Lambda$, every such probability has **all scores exactly $\Lambda$**. Indeed this graph is strict, so it too has a strictly positive optimal dual. Pairing excludes a single strict improvement. This observation also implies saturation of the maximizing graph by testing one safe insertion. Here we make no simultaneous assumption of arc minimality.

Use its optimal right probability $x$, $b=x_k$, $i=x(I)$, so $3x(O)=\Lambda-b$. The following test holds at **every** root and in reverse using its own optimal right probability. Fix $\varnothing\ne T\subseteq I$, put $p=x(T)$, $r_v=x(O_v\cap T)$ and $R=\max_{v\in Z}r_v$. Here $Z$ is nonempty by §2, and $R>0$ follows from strictness as proved below. Use
$$
 F_T(a)=x\{v\in O:\exists z\in O_v\cap Z,\ r_z>a\},\qquad 0\le a<R.
$$
For $0=a_0<\cdots<a_d=R$, $d\le |T|$, write $\ell_j=a_j-a_{j-1}$. Then
$$
 \boxed{\quad
 \max_{1\le j\le d}
 \left(F_T(a_{j-1})+a_{j-1}+\tfrac23\ell_j\right)
 \ \ge\ p+\tfrac23 b .
 \quad}                                                        \tag{76}
$$
Equality requires **all** of the following.

1. $d=|T|$, $R=p$, and every vertex of $I\setminus T$ points to every vertex of $T$.
2. Every one of the $d$ terms equals the right side. The **distinct positive** values of $r_z$ for $z\in Z$ are exactly $a_1,\ldots,a_d$.
3. If $r_z=a_j$, then $|O_z\cap T|\equiv j\bmod3$. Each $\ell_j/\Lambda$ is $1\bmod3$ in the rational ring with denominator prime to three.

**Proof.** If $R=0$, transfer all mass of $T$ to $k$ and delete $T$. Every vertex of $I\setminus T$ recovers at least what it lost, and $O,Z$ lose nothing. The root score increases, contradicting smaller-order CH. Otherwise run the construction of (73) with $\lambda=0$ and no $J_a$ exits, using $x$ in place of $w$. The total stays one. The root increases by $p-R$, the vertices of $I\setminus T$ gain $3(p-r_v)$ and each $z\in Z$ changes its outgoing mass in $T$ from $r_z$ to the least $a_j\ge r_z$ (using $a_0$ at zero). The $O$ scores are unchanged. The score at $s_j$ minus $\Lambda$ equals
$$
             2b+3p-3F_T(a_{j-1})-3a_{j-1}-2\ell_j .
$$
If all new scores reached $\Lambda$, a smaller order is impossible. At equal order every gain must be zero, proving the first claim and all equalities of scores. Each $r_z$ is then a partition point. If $a_j$ for $j<d$ were missing, $s_j$ and $s_{j+1}$ would have identical predecessor sets in the old vertices. The predecessor set of the former would be contained in that of the latter, contrary to §1 on the new strict graph. The value $a_d=R$ occurs by definition. Finally both old and new probabilities divided by $\Lambda$ solve integral systems $Bv=\mathbf1$ with $B\equiv\mathrm{Id}\bmod3$, so every entry after this division is $1\bmod3$. Apply this to $r_z=\ell_1+\cdots+\ell_j$ to obtain the residue. This proves all assertions.

In particular, when $T=I$ and $x(I)\ge x(O)$, a first layer of mass at most $b$ passes its individual upper test because $F_T(0)\le x(O)$. The later tests depend on how rapidly the union of the forbidden rectangles shrinks. If $R\le b$ the one-layer choice rules out the root when $|I|>1$. For arbitrary $T$, (76) is strict whenever there are fewer than $|T|$ distinct positive demands or the complement in $I$ fails to dominate $T$.

**Sharpness check.** In the interval graph on $3d+1$ vertices with steps $1,\ldots,d$ and unit probability law $x_v=1/(3d+1)=b$, take $T=I$ at zero. Then $r_{d+j}=jb$ for $1\le j\le d$ and $F_T((j-1)b)=(d-j+1)b$. Indeed the vertex $d+j$ has exactly $j$ successors in $I$, and a source $v\in\{1,\ldots,d\}$ reaches such a middle vertex with index at least $j$ exactly when $v\ge j$. All $d$ terms in (76) are $db+2b/3$. This is the ordinary equality case $\Lambda=1$ and verifies the threshold and the indexing. It does not imply that a maximizing strict graph has such a partition.

### A stronger version using the actual demands of the remaining predecessors

The previous construction required all of $I\setminus T$ to point to every replacement. One can dispense with this requirement. Keep the notation and extremal choice of (76), and put
$$
 W=Z\cup(I\setminus T),\qquad
 h_v=\max\{0,r_v-(p-R)[v\in I\setminus T]\}\quad(v\in W).
$$
Thus all $h_v\le R$, and the maximum is attained on $Z$. Define
$$
 \begin{aligned}
 H_a^*&=\{v\in W:h_v>a\},\\
 C_a&=\{v\in O\cup W:v\notin H_0^*,\ O_v\cap H_a^*=\varnothing\},\\
 F_T^*(a)&=x(O)-x(C_a).
 \end{aligned}
$$
Since $O$ sends no arc to $I$, $F_T^*(a)\le F_T(a)$. **Inequality (76) still holds with $F_T^*$ in place of $F_T$.** Equality still requires $d=|T|$, $R=p$, all terms equal, and the prefix and congruence conditions, now on $W$ instead of $Z$. The complement in $I$ need no longer dominate $T$.

Indeed change $k$ to mass $b+p-R$, and use $H_a^*$ and $\{k\}\cup C_a$ as the old predecessors and successors of $s_j$ at $a=a_{j-1}$. No old edge needs deletion. The new exits avoid all new incoming sets, $k$ has exits only in $O$, and $C_a$ has no arc to $H_a^*$. These facts exclude both kinds of mixed triangle. Every old vertex in $W$ recovers at least $h_v$ through the new layers, and those in $I\setminus T$ also gain $p-R$ through $k$. The previous calculation of the new scores gives precisely the claimed substitution of $F_T^*$. At equality $R=p$ by the root score, so $h_v=r_v$ on $W$, and the argument about missing prefixes and residues applies verbatim using $W$.

**Finite exact test.** For any fixed $T$, let $0=t_0<\dots<t_e=R$ list zero and the distinct positive demands, using $h_v$ for the stronger test. One can minimize the left side over partitions with at most $d$ steps using just these knots. Round each interior point **down** to its preceding knot. The forbidden set on the interval beginning there is unchanged. The step cost is
$$
             F_T^*(a)+(a+2a')/3\qquad(a<a'),
$$
so moving both endpoints down cannot increase it. Remove repetitions. This yields an exact finite recursion, starting with the empty path at zero, extending a path ending at $t_l$ to $t_j$ by taking the maximum of its old cost and this step cost, and keeping the least such value at each endpoint and step count. The argument works also for (76) with the original demands on $Z$. Thus the minimum over at most $d$ steps is attained at knots, without a mesh or tolerance. This proves only a statement about the minimum, since an arbitrary nonoptimal partition need not consist of knots.

**BARRIER and repair on tight substitutions.** On $C_4[C_4^4]$ and $C_7^{1,2}[C_4^7]$ with the uniform probability, the minimum left side of (76) minus its right side, even over **all** $T\subseteq I$ of size at least two and at most $|T|$ steps, is respectively $1/12$ and $1/21$. For the stronger version both minima are **zero**. The lab checks all 26 and 502 subsets at root zero by the finite recursion. Vertex transitivity follows by rotating the outer cycle and each inner cycle. For a direct explanation of the zeros, take as $T$ one whole inner block in the immediately preceding outer block. Every external predecessor hits all of $T$, its successors are common exits, and a single vertex of mass $x(T)$ exactly replaces its internal closed score. There is no further possible exit because the quotient with this contraction is saturated. For that last fact, in the outer interval of size $3d+1$ the reverse of every missing directed gap is a sum of two allowed steps, and the same holds within each surviving four-cycle. The calculation uses $\Lambda=1$, where the strict minimum-order argument ruling out a smaller equality does not apply.

### Further structure if (76) is sharp on the full $I$

Suppose $T=I$ in (76), all tests attain equality on a partition, and use the resulting extremal graph. Set $s_{d+1}=k$, $\ell_{d+1}=b$. Let $V_j\subseteq Z$ be the group with demand $a_j$, and $U_j\subseteq O$ the vertices for which the largest index of a group they hit is $j$. Saturation at $k$ forces every $z\in Z$ to hit $I$ and every $o\in O$ to hit $Z$, by the two missing directions of the gap with $k$. Hence these groups partition their respective sides. In the new graph, $V_j$ points to precisely $s_1,\ldots,s_j$ among the ordered vertices. The successors of $s_j$ in $O$ are exactly $\bigcup_{l<j}U_l$. Thus $U_j\to V_l$ is impossible when $l>j$. Every member of $V_j$ receives from $U_j$, since otherwise the missing $v\to s_{j+1}$ would have no two-step return. Indeed $s_{j+1}$ can first go only to a later ordered vertex or a member of $U_l$ with $l\le j$, and only $U_j$ can then reach $v$. Every member of $U_j$ sends to $V_j$ by definition.

Let $y$ be the new optimal left probability, $y_j=y_{s_j}$. The old exterior masses $x$ are unchanged. Comparing consecutive right and left equations gives
$$
 \boxed{3x(U_j)=\ell_j+2\ell_{j+1},\qquad
        3y(V_j)=2y_j+y_{j+1}.}                                 \tag{77}
$$
For the first formula, moving from $s_j$ to $s_{j+1}$ drops the later-vertex exit $\ell_{j+1}$ and gains $x(U_j)$. For the second it gains the earlier-vertex predecessor $y_j$ and loses $y(V_j)$. The changes of diagonal weights give (77). All groups are nonempty. This describes both sides at equality but does not establish the existence of a sharp partition.

## 5. BARRIER · Exact price diagnostics

The following values use the **sum** of maxima, with threshold three. Labels are zero based. Write $h_*=\min_{r\in\mathcal D(G)}r(I)$. A hard cut has $h_*>1/3$.

### Three constant prices can give a false positive

Take $G=C_4$ with steps one, $O=\{1\}, Z=\{2\}, I=\{0,3\}$. The ordinary dual is uniform, since its four column constraints sum to equality and $B_G$ is invertible. Thus $h_*=1/2$. The law
$$
                   \sigma=(3,9,3,3)/18
$$
is positive, has $\sigma(I)=1/3$, and has constant prices on each part with $(M_O,M_I,M_Z)=(1,2/3,5/3)$. Their sum is $10/3$. The maximum under the constant-price equations with $M_Z\ge M_O,M_I$ and nonnegative law is even $11/3$, attained by $(3,5,1,0)/9$. To see the upper bound, write $\sigma_0=a,\sigma_3=1/3-a$. Equal prices at 0 and 3 force $\sigma_2=2/9-a/3$ and then $\sigma_1=4/9+a/3$. The sum of prices is $3+2a$ with $a\le1/3$.

But the law $(0,4,2,3)/9$ has sum of maxima exactly three. The closed primal law $(0,1,1,1)/3$ has $t=1/3,u=4/3$, giving the matching lower bound. Thus the isolated price equations, positivity, hardness, and even the indicated ordering of the levels fail to enforce optimality. The complementary primal equations matter.

### The convex hull of seven induced CH families fails

Substitute a four-cycle at vertex zero of an outer four-cycle and delete the first inner vertex. Relabel the six survivors in their original order. Then
$$
 O=\{0,3\},\quad Z=\{1,4\},\quad I=\{2,5\},\qquad
 (O_0,\ldots,O_5)=(\{1,3\},\{2,3\},\{3\},\{4\},\{5\},\{0,1,2\}).
$$
The graph is 3-free by projection. Here $h_*=11/28$. The law $(2,1,4,7,7,7)/28$ is feasible and attains it. For the lower bound set $a=(0,12,8,27,30,29)$. Direct multiplication gives $28\mathbf1_I+(B_G-J)a\ge11\mathbf1$, so every ordinary law pays at least $11/28$ on $I$.

The common primal and dual law $(1,1,1,4,4,4)/15$ gives masses $1/3$ on all three parts, levels $(M_O,M_I,M_N)=(13/15,16/15,16/15)$ and $(t,u)=(13/15,16/15)$. Hence $3V=3$.

For every nonempty union $S$ of the parts, extend every member of $\mathcal D(G[S])$ by zero. Allow arbitrary convex combinations of all seven families, subject to the cap on the **final** law only. The restricted optimum is
$$
                         \boxed{1618/531>3.}                   \tag{78}
$$
Here is an exact separating certificate. Put $v=(0,0,28,177,177,149)$, $d=B_Gv+161\mathbf1_I=(531,615,720,708,624,394)$. In increasing vertex order on each set, use the following nonnegative vectors $a_S$.
$$
\begin{array}{c|l}
 S&a_S\\ \hline
 G&(0,74,33,0,15,38)\\
 O&(0,31)\\
 OZ&(0,31,0,0)\\
 OI&(115,0,31,0)\\
 I&(199/2,0)\\
 IZ&(0,199/2,0,137/4)\\
 Z&0
\end{array}
$$
For each row direct multiplication gives $d|_S+(B_S-J)a_S\ge593\mathbf1$. Pairing with a CH law on $S$ gives expectation of $d$ at least 593. This persists under mixtures. The final cap implies $\sigma^TB_Gv\ge593-161/3=1618/3$. Since $v(O)=v(Z)=v(I)=177$, one has $\sigma^TB_Gv\le177(M_O+M_I+M_N)$, proving the lower bound.

For attainment take the unnormalized vectors
$$
 \begin{array}{c|l}
 G&(15,0,45,66,63,72)\\
 OZ&(20,0,0,40)\\
 OI&(30,0,120,60).
 \end{array}
$$
Each satisfies $B_S^Ta\le(\sum a)\mathbf1$. Their zero extensions sum to $(65,0,45,186,103,132)$ of total 531 with 177 on $I$. The three maxima before normalization are $516,441,661$, summing to 1618. This proves (78).

### Further LP results and reproducibility

Run from this directory with
`OPENBLAS_NUM_THREADS=1 python3 -B dag_turn4_lab.py`.
The solver searches in floating point. For each reported LP optimum the script recovers primal and dual vectors over rational numbers, checks feasibility in both directions and checks equality of the two objectives. If simple reconstruction fails, it selects active equations and solves the resulting square system exactly. In the family LP each component is an unnormalized nonnegative vector $a_S$ satisfying $(B_S^T-J)a_S\le0$. The sum of all component masses is one. This represents the entire convex hull since each nonzero component can be divided by its own mass. For the three column groups one adds three epigraph variables.

Here are exact optimal profiles. The entries in each tuple use a common denominator when a denominator follows the tuple. A profile need not be unique.

| Parent and deleted label | $h_*$ | $3V$ | $(\sigma(O),\sigma(Z),\sigma(I))$ | $(M_O,M_I,M_N)$ |
|---|---:|---:|---|---|
| $C_4[C_4,1,1,1]$, 0 | $11/28$ | $3$ | $(1,1,1)/3$ | $(13,16,16)/15$ |
| $C_7^{1,2}[C_4^7]$, 0 | $18/49$ | $3$ | $(72,46,59)/177$ | $(1019,976,1191)/1062$ |
| Mirror14, 13 | $50589/92140$ | $2550454/901233$ | $(30108,36650,33379)/100137$ | $(270972,1139741,1139741)/901233$ |
| Prime10, 2 | $905/2504$ | $35741/12562$ | $(3997,4428,4137)/12562$ | $(6857,14442,14442)/12562$ |
| Best14, 13 | $131/369$ | $3309710/1147059$ | $(124562,130340,127451)/382353$ | $(772958,1268376,1268376)/1147059$ |

For a cyclic interval of order $3d+1$, delete zero. The uniform law on the remaining $3d$ vertices is optimal in both games of (56), by its row and column scores. Each part has mass $1/3$ and the three maxima are $1-2/(3d),1+1/(3d),1+1/(3d)$. The ordinary minimum prices $h_*$ for $d=1,\ldots,7$ were respectively
$$
 4/7,\ 49/104,\ 570/1369,\ 5915/15014,\ 58256/152923,\
 553413/1485476,\ 5126374/13981021 .
$$
Nonuniqueness can already be seen on the six-vertex barrier, where another optimum is $(2,0,1,5,3,4)/15$ with maxima $(14,13,18)/15$.

For the next table the first three restricted columns allow mixtures of the ordinary law on $G$ with the indicated family. The fourth allows all seven families. For each of $O,I$, also try collapsing the part to one vertex with union of incoming arcs and intersection of exits, and try the transpose construction. The quotient is 3-free by the lifting argument in §1. A lifted law projects by summing over the fiber. Column five adds these four families to the seven and requires the normalized internal law in a nonzero fiber to be a CH law there. Column six allows arbitrary splits of the fiber mass. Neither lifting convention is asserted to give a CH law on $G$.

| Cut | $G,O$ | $G,Z$ | $G,OZ$ | Seven | With internal CH | With free splits |
|---|---:|---:|---:|---:|---:|---:|
| Six vertices | $104/33$ | $71/22$ | $743/231$ | $1618/531$ | $1618/531$ | $3$ |
| Prime10, 2 | $8356/2715$ | $2926/905$ | $8356/2715$ | $4121/1355$ | $1453/486$ | $157/54$ |
| Best14, 13 | $4961882/1702215$ | $35/11$ | $54896356/18141489$ | $3309710/1147059$ | $3309710/1147059$ | $3309710/1147059$ |

The Prime10 optimum has $\sigma(I)<1/3$. Pinning that mass to $1/3$ raises the minimum to $51949/18258$. Hardness permits pinning for **feasibility at three** by interpolating a passing law with an ordinary law and using convexity. It does not guarantee preservation of the optimum below three. In particular even free contraction splits fail to recover the actual optimum on Prime10, though they pass the threshold there.

The parent masks in order, with bit $j$ encoding an arc to $j$, are
```text
Prime10  (800,837,33,327,650,16,36,332,96,448)
Best14   (14848,13317,10241,4119,8198,29,186,52,744,208,928,1856,3712,7424)
```
The anneal used the existing unrestricted mutation routine at orders $10,11,12,14,15,16,17,19,22,25,31$ with seeds $39071+n$ and 1,800 proposals per order. It imposes no reversal symmetry. Eligible parents are saturated primes with distinct positive equalizers. It scores up to the three largest left equalizer coordinates per graph, preferring hard cuts and then larger $3V$. For a left equalizer $r$ on the parent of sum $P$, roots with $r_k<P-1$ can be skipped in searching for hard cuts, since $r|_G/(P-r_k)$ then prices $G$ at most one and gives incoming mass $(1-r_k)/(3(P-r_k))\le1/3$. The code leaves a numerical tolerance at this screen. The search is not exhaustive.

* Of 19,800 proposals plus initial states, 268 distinct labelled eligible parents were scored. There were 43 rationally verified hard rooted hits, all with $3V\le3$. Three failed the $G,O$ mixture and all three failed the full seven-family test. The other 40 pass the latter by inclusion. Best14 maximized $3V$ among the hits. Prime10 had the largest seven-family obstruction. The parent conditions were rechecked exactly on every hard hit.
* The independent arithmetic check uses the named $q$-free parents through size 32 with invertible $K$. It verified (67)–(68) and both summation identities at 216 roots, and the two signed formulas (65) in 12 nonsingular systems at root zero. These are algebra checks without a positivity assumption.
* Separately 212 named root deletions passed (52). Both 31-vertex controls had $h_*=0$ at **every** root. Mirror14 was hard at $0,7,13$. The hard-root counts for Mirror10, Arc12, $C_7^{1,2}[C_4^7]$, the nested substitution and the edited 13-vertex product were $4,3,28,8,0$.
* The five forbidden-cycle controls use the directed path of $q$ blocks with the forbidden regular graph first and singleton blocks afterward. The first and last blocks are $O,I$. Give the first block uniform total mass one. With $e=(1+qd^+)/n-1$ there, use subsequent masses $1-e/5,1+e/5$ at three, and $1-7e/41,1+5e/41,1+2e/41$ at four. Direct evaluation gives $qW-t-(q-1)u=-1/3,-1/4,-2/29,-2/59,-1/8$ on the five requested controls in order. The separation still holds. These graphs violate the girth assumption.

## 6. OPEN · Next exact step

One sufficient target for the remaining induction step avoids solving another LP for (52). At a first failure maximizing $\Lambda$, find a root in either orientation, a set $T\subseteq I$ with $|T|\ge2$, and a path through the demand knots from $0$ to $R$ whose edges satisfy
$$
                  F_T^*(a)+(a+2a')/3\le p+2b/3 .
$$
A path with fewer than $|T|$ edges suffices. With exactly $|T|$, it suffices to have one strict edge, $R<p$, a missing prefix, or a failed residue condition. Each alternative contradicts the proved replacement theorem. A first failure is also prime. Indeed for a proper nontrivial module, smaller CH gives a member of internal score at most the module mass. Collapsing the module to that mass leaves a strict witness on the quotient since the exterior contributions are identical, and the quotient is isomorphic to an induced subgraph.

The proposed next strike is to use the simultaneous positive laws in (63) on **all** root deletions to force such a path, or to force a module when every path is blocked. Equations (71)–(75) constrain the weights and incidence of the blocked rectangles. They do not yet supply the required sequence of knots. No part of the numerical search establishes that existence claim.
