# Turn 16 · Half-depth reachability in DATG and the first subdiagonal

**PROVED · Paper theorem.** For every integer \(q\ge4096\) and \(1\le r\le q+1\), a nonempty digraph of minimum out-degree at least \(r\) and girth greater than \(q\) has more than \(qr\) vertices. In particular this gives the entire infinite family \(r=q+1,\ q\ge4096\) beyond the region in the [upper-half-plane manuscript](../../arxiv_upper_half_plane/upper_half_plane.tex), abbreviated UHP. The proof in §§1–2 is self-contained. It needs neither the finite UHP tables nor an assumption of weighted CH. The constant is a convenient sufficient cutoff. No priority or optimality claim is intended.

**PROVED · Mechanism.** The uniform punctured-ball floor really fails at \(r=q+1\). Its failures can be charged to disjoint directed cycles with identical external exits. Count each such cycle a second way, as a set of **centers**. The internal reach of those centers pays for every charge to the cycle. The accounting uses only one additional radius beyond the larger half and one auxiliary degree. The corrected estimate is a sum of entries of a reachability matrix.

**PROVED · Weighted translation.** Independent twins give arbitrary nonnegative vertex-weight SNC from the unweighted theorem supplied in UHP. The exact ball operators, dual prices, deficiency covering problem, retained segments, jumps, reach counts and Abel formula are in §§3–5. A strict weighted counterexample at any degree would give positive equalizers of total below one on strong graphs of **every prescribed minimum out-degree** at the same cutoff (§6). This limits what a sparse-regime equalizer theorem can obtain for free from UHP.

**OPEN.** Full CH, including unrestricted \(q=3\), remains open here. Section 7 gives a sufficient local transport inequality, its precise cut obstruction and the part of it obtained from SNC. No new Lean verification is claimed. The [exact lab](dag_turn16_uhp_datg_lab.py) checks algebra and finite examples. It does not replace the arguments quantified over graphs.

## 1. PROVED · Reach operators, completion and a short sparse proof

Write \(\mathrm{CH}(q,r)\) for the assertion in the first sentence, before imposing any range on \(q,r\). It quantifies over every order up to \(qr\) in its contrapositive. For a graph at its natural cutoff \(q=\lceil n/r\rceil\), the new part has \(r=q+1\). A fixed-cutoff theorem also applies to smaller orders, with that same cutoff. We work with simple loopless digraphs. We use \(q\ge3\) unless stated otherwise. Write \(A\) with tails on rows, \(J=\mathbf1\mathbf1^T\), \(I\) for identity, and
\[
 C_i=\operatorname{supp}((I+A)^i),\qquad R_i=C_i-I,\qquad
 P_i(v)=\{x:(R_i)_{vx}=1\},\qquad L_i=P_i\setminus P_{i-1}.
\]
Support is Boolean. Here \(R_0=0,\ R_1=A\). The closed ball is \(B_i(v)=\{v\}\cup P_i(v)\). Superscript minus uses \(A^T\). Return exclusion gives
\[
 R_i+R_j^T\le J-I\qquad(i+j\le q).                                      \tag{1}
\]
It also puts all exits of \(P_i(v)\) in \(P_{i+1}(v)\) for \(i+1\le q\). Put \(m=\lfloor q/2\rfloor,\ l=q-m\). Summing (1) gives
\[
 \mathbf1^T(R_m+R_l)\mathbf1\le n(n-1).
\]
Thus it suffices that the sum of the two puncture sizes, **averaged over the centers**, be at least \(qr\). This form will allow negative individual errors.

### 1.1 PROVED · Two elementary tools

In a putative counterexample, delete extra arcs to make the graph \(r\)-outregular and take a terminal strongly connected component. It remains \(r\)-outregular, with no more vertices. Every nonempty proper set now has an exit.

If every vertex of a nonempty induced set \(X\) has a successor in \(X\), put \(b_i=[d-d_X^+(i)]_+\). For each \(i\) choose one such successor and add \(b_i\) independent copies of it. Take all arcs prescribed by projection onto \(X\). Every image row acquires its prescribed copies, every copy has the row of its image and all walks project with their lengths. Consequently
\[
                  qd< |X|+\sum_{i\in X}b_i                             \tag{2}
\]
whenever \(\mathrm{CH}(q,d)\) is available. We will also use the graph of this completion, retaining the original vertices as distinguished copies.

For \(r=1\) following successors gives the claim. For \(r=2,\ q\ge3\), in a terminal host suppose a first puncture \(P_j\), \(2\le j\le l\), fails \(|P_j|\ge2j\). Since \(L_j\ne\varnothing\) by strength and return exclusion, \(|P_{j-1}|=2(j-1)\) and \(|L_j|=1\). Every row of \(P_{j-1}\) has an internal successor, forcing a cycle on at most \(2(j-1)\le q\) labels. Thus all the half floors hold. The same \(\mathrm{CH}(q,2)\) conclusion for \(q=2\) follows by counting arcs in an oriented graph.

A shell \(N\) of size at most \(2q\) therefore admits, for every \(0\le h_0\le |N|\), a retained set \(S\) of size \(h_0\) with
\[
 d^+_{N\setminus S}(z)\le1,\qquad
 \sum_{z\in S} d^+_{N\setminus S}(z)\le (|N|-q)_+.                     \tag{3}
\]
Remove into \(S\) a vertex of out-degree at most one in the remainder while its size exceeds \(q\), then remove sinks. Later removals can only help earlier rows.

### 1.2 PROVED · Table-free proof for \(q\ge2r-2\)

Induct on \(r\) at fixed \(q\), using §1.1 for the base. Take \(r\ge3,\ d=r-1\). At a first failing depth \(j=k+2\le l\), write
\[
 U=P_k,\quad N=L_{k+1},\quad T=L_{k+2},\quad
 |U|=rk+x,\quad |N|=r+e-x,\quad |T|+e<r.
\]
Here \(x,e\ge0\), \(N,T\) are nonempty by strength, and \(e\le r-2\). In particular \(|N|\le2r-2\le q\). Take \(h_0=\max(1,|N|-1)\) sinks successively in \(N\) as in (3). The rows of \(U\) retain at least \(d\) exits and each retained row has at least \(e+1\) exits in \(U\cup S\). The order after (2) is at most
\[
                         rk+x+h_0(d-e).
\]
For \(|N|\ge2\), \(h_0=d+e-x\), so the last two terms total \(d^2-e^2-x(d-e-1)\le d^2\). For \(|N|=1\) they total \(2r-2\le d^2\). But \(kr+d^2\le qd\), since \(2k\le q-3\) and
\[
 2q(r-1)-(q-3)r-2(r-1)^2=(r-2)(q-2r+2)+r+2>0.
\]
This contradicts (2), including when \(k=0\). Now sum (1). This proves the sparse wedge with the counting specialization of the operators below.

## 2. PROVED · Crossing \(q=r\) by counting the cycle vertices as centers

### 2.1 BARRIER / KILLED · The pointwise assertion changes truth value

The step \(|L_1|\le q\Rightarrow D[L_1]\) acyclic loses its premise exactly at \(r=q+1\). If \(|L_2|<r\) then every vertex of \(L_1\) must have a successor there. On \(q+1\) vertices this forces one directed Hamilton cycle and no chord, since any chord shortens it. The remaining \(q\) exits of each vertex must be **all of the same** \(q\)-set \(L_2\).

This happens at every other block of an explicit family. In a directed cycle of \(2(\lfloor q/2\rfloor+1)>q\) blocks alternate directed \((q+1)\)-cycles and independent \(q\)-sets, joining every block completely to the next. Projection or internal girth proves \(q\)-freeness. Every row has degree \(r=q+1\). For \(1\le j\le q\),
\[
 |P_j(v)|-rj=
 \begin{cases}
 -\lfloor j/2\rfloor&v\text{ in an independent block},\\
 +\lfloor j/2\rfloor&v\text{ in a cycle block}.
 \end{cases}                                                         \tag{4}
\]
The first expression counts just the next \(j\) blocks. The second also counts \(j\) cyclic successors inside the starting block. This defeats even a uniform one-vertex correction at large radii. These graphs have order greater than \(qr\).

### 2.2 PROVED · The corrected simultaneous floor

Assume \(q\ge4096\) and \(q/2+1<r\le q+1\), the remaining range after §1.2. Suppose for contradiction that a terminal host as above has \(n\le qr\). Put
\[
 s=r-1,\quad J_*=\lceil q/2\rceil+1,\quad a=\lfloor q/2\rfloor,\quad
 d=\lfloor q/4\rfloor .
\]
A **cycle with common exits** \(W\) will mean, only for \(r=q+1\), an induced directed cycle of size \(r\) whose vertices all have the same \(q\) external successors. Denote the family by \(\mathcal W\), empty for \(r\le q\).

Two members sharing \(v\) have the same cyclic successor there. Otherwise each successor is an external exit of the other cycle and the two successors form a digon. Iterate around the cycle. Thus distinct members are disjoint.

Use two kinds of layer sequences, with \(S_j=\bigcup_{i=1}^j L_i,\ S_0=\varnothing\).

* For any single root use the ordinary punctured BFS and \(c=0\).
* For \(W\in\mathcal W\) take \(S_j^W\) to be the vertices outside \(W\) reachable from \(W\) in at most \(j\) steps, use successive differences for layers and put \(c=1\). The first layer is the common exit set. Every exterior path can start at any chosen member by taking its first exit immediately. A return to any member after leaving, within \(q\) steps, would therefore give a forbidden closed walk. In particular the same closure \(O_z\subseteq S_{i+1}\) holds on \(L_i\) for \(i+1\le J_*\).

In both cases \(S_i\) is proper, and each required layer is nonempty by strength. Define \(b_i=[L_i\in\mathcal W]\), \(D_j=\sum_{1\le i<j} b_i\), \(D_0=0\). We claim simultaneously for all these sequences that
\[
             |S_j|\ \ge\ rj-c-D_j\ \ge\ sj\qquad(1\le j\le J_*).        \tag{5}
\]
The weaker floor uses \(c+D_j\le j\). The first layer is exact. At a first failure \(j=k+2\), set \(U=S_k,\ N=L_{k+1},\ T=L_{k+2}\) and
\[
 e=|S_{k+1}|-r(k+1)+c+D_{k+1}\ge0.
\]
Then
\[
 |T|+e+b_{k+1}<r,\qquad e\le r-2,\qquad
 1\le|N|\le r+e\le2s\le2q,\qquad |U|\le r(k+2).                      \tag{6}
\]
For \(k=0\) the bound on \(N\) follows directly. Otherwise subtract (5) at \(k\), using monotonicity of \(D_j\). Notice the location of the extra debit in (6). It is earned by the **preceding** layer.

### 2.3 PROVED · One completion works at every failed depth

Take \(h_0=\max(1,|N|+d-r)\le\min(|N|,d+e)\). We retain \(h_0\) vertices of \(N\). All rows of \(U\) keep at least \(d\) exits as at most \(r-d\) are lost. For \(e\ge1\) use (3). For \(e=0\) and \(N\) acyclic use sinks, regardless of size. At a retained \(z\), the internal degree in \(U\cup S\) is at least \(e+1-d^+_{N\setminus S}(z)\). This is positive in both cases.

The only remaining case is \(e=0,\ |N|=r=q+1\) with \(N\) a chordless directed cycle. If it has an arc back into \(U\), start with the tail of such an arc and then take consecutive cyclic predecessors. The first row retains its back exit and loses at most one in-layer exit. Each other row retains its cyclic successor. Hence (3) and positivity both hold. If there is no such arc, every vertex needs \(q\) exits in \(T\), so \(|T|=q\) and \(N\in\mathcal W\). Now (6) says \(q+1<r\), impossible. This is the only case that needs the debit.

Complete \(U\cup S\) using (2), obtaining a graph \(G'\) of minimum degree at least \(d\) with walks projecting to the host. The added order over \(|U|\), denoted by \(C\), satisfies
\[
 C\le h_0\max(1,d-e)+(|N|-q)_+
   \le (d+e)\max(1,d-e)+q\le d^2+q.                                \tag{7}
\]
Use \((d+e)(d-e)=d^2-e^2\) for \(e<d\), and \(d+e\le d+q+1\le d^2\) otherwise. Section 1.2 gives \(\mathrm{CH}(q,d)\). Hence
\[
 r(k+2)\ge|U|>qd-d^2-q\ge (q/4-1)3q/4-q>(q+1)(q/8+2).
\]
So \(q/8<k\le\lfloor q/2\rfloor\). This already handles all short prefixes.


### 2.4 PROVED · Rectangular reach count and Abel summation

First, every center in \(G'\) has \(|P_a^{G'}|\ge ad\). Here is the part of the UHP dynamic program needed for this. At a first failed step \(i+1\le a\) write \(|P_i^{G'}|=id+x\). The first step holds by degree. We have \(0\le x\le d-1,\ |L_i^{G'}|\le d+x,\ |L_{i+1}^{G'}|\le d-1-x\). Inside \(P_i^{G'}\) only the last layer can lose exits, with at least one retained in each such row. Complete it again. Its completed order is at most
\[
 id+x+(d+x)(d-1-x)=id+d(d-1)-x^2
 \le d(a+d-2)\le qd,
\]
contradicting (2). This uses \(a+d-2\le q\) and no estimate at degree \(r\).

On \(U\) use host reach \(R_k[U,U]\), allowing paths to leave \(U\). For \(z\in L_i,\ 1\le i\le k\), put \(t=k-i\) and let \(o_z,\nu_z\) count outgoing and incoming neighbors in this relation. Layer closure puts all endpoints through \(t+1\) steps in \(U\cup N\). Since \(t+1\le k\), the earlier case of (5) at the ordinary center \(z\) gives at least \(s(t+1)\) distinct puncture endpoints. Subtract \(|N|\le 2s\) to obtain
\[
                    o_z\ge u_t=[s(t-1)]_+ .
\]
The host relation is asymmetric, so \(\nu_z+1+o_z\le|U|\). In addition the distinguished copies of the incoming neighbors cannot occur in the \(a\)-puncture of \(z\) in \(G'\). A projected return would have length at most \(a+k\le q\). Thus \(\nu_z+1+ad\le|U|+C\). Put
\[
                  H_0=d(a-d)-q\ge(q/4-1)^2-q\ge q^2/20 .
\]
By (7) we have \(\nu_z+1+\max(o_z,H_0)\le |U|\). Summing and transposing the reach matrix gives
\[
 |U|(|U|-1)\ge\sum_{i=1}^k |L_i|\,G_{k-i},\qquad
                 G_t=u_t+\max(u_t,H_0).                              \tag{8}
\]
The sequence \(G_{k-i}\) is nonnegative and nonincreasing in \(i\). Abel summation with \(|S_i|\ge si\) bounds the right side below by \(s\sum_{t=0}^{k-1}G_t\). Since \(G_t\ge2s(t-1)+(H_0-st)_+\), (8) gives
\[
 \begin{split}
 |U|^2&\ge s^2(k^2-3k)+s\sum_{t=0}^{k-1}(H_0-st)_+,\\
 \sum_{t=0}^{k-1}(H_0-st)_+
 &\le s(7k+4)+(2+1/s)(k+2)^2\\
 &\le q(7q/2+4)+3(q/2+2)^2<5q^2.                                   \tag{9}
 \end{split}
\]
The second line uses \(|U|\le(s+1)(k+2)\). Yet \(s\le q,\ k>q/8\). Set \(u=q/20,\ L=\lceil u\rceil\le k\). The first \(L\) terms alone give the rational lower bound
\[
 \sum_{t=0}^{L-1}(H_0-st)_+\ge q\sum_{t=0}^{L-1}(u-t)
 =\frac q2\{u^2+L-(L-u)^2\}\ge q^3/800>5q^2,
\]
since \(0\le L-u<1\). Contradiction. This proves (5) for both kinds of center, including the extra radius.

### 2.5 PROVED · Repayment at the two half depths

Fix \(j=m\) or \(l\). For a vertex outside all members of \(\mathcal W\), use its ordinary sequence in (5). For \(v\in W\) use the exterior sequence of \(W\). Exactly \(j\) other members of \(W\) are reachable from \(v\) by time \(j\), because returning after leaving is forbidden and the cycle has no chord. Thus
\[
 |P_j(v)|\ge rj+(j-1)[v\in\bigcup\mathcal W]-D_j(v),                 \tag{10}
\]
where \(D_j(v)\) uses the indicated sequence. A charge to \(W\) occurs at most once per center, only outside \(W\), and implies the center can reach **every** member of \(W\) in at most \(j-1\) steps. This remains true when its own sequence starts at another cycle, by the common first exits.

The charged centers are disjoint from \(S^W_{q-j+1}\), since any member of \(W\) can start the exterior path and a return would have length at most \(q\). The radius here is at most \(J_*\). When \(\mathcal W\ne\varnothing\) we have \(s=q,\ r=q+1\), so their number is at most
\[
 n-r-|S^W_{q-j+1}|
 \le qr-r-q(q-j+1)=r(j-1)-j\le r(j-1).                             \tag{11}
\]
The \(r\) centers in \(W\) supply \(r(j-1)\) units in (10). Summing (10) therefore gives \(\mathbf1^TR_j\mathbf1\ge nrj\). Apply (1) at \(m,l\) to get \(n(n-1)\ge nqr\), impossible. This completes the crossing theorem.

**PROVED · Tensor version of repayment.** For each radius send \(1/r\) from every charged center to each member of the charged cycle. This nonnegative matrix is supported on \(R_{j-1}\), has row sums \(D_j(v)\) and column sums at most \((j-1)[v\in\bigcup\mathcal W]\) by (11). Its column sum minus row sum is bounded above by the ball error. Summing the two matrices gives entry bound \(2/r\) by disjointness. With the uniform equalizer \(p=\mathbf1/(1+qr)\), multiply the matrix by \((1+qr)^{-2}\) to express this divergence in mass units. This is an explicit solution of the transport problem with intermediate vertices allowed in §7 under the putative counterexample hypotheses.

**BARRIER.** At \(r>q+1\), a cyclic zero-loss shell may have extra vertices, more than one internal exit per row and different external exit sets. The step giving a common source for (11) then needs a new argument. The structural issues are the size of the cyclic part, how to reach all assigned recipients, and how many compensating centers they supply. Neither the sign of the Abel coefficients nor the orientation of half-depth reach changes at \(q=r\).

## 3. PROVED · Exact DATG coordinates and weighted SNC

Use the notation of [Turn 1](dag_foundation.md) and [Turn 9](dag_turn9_datg.md), distinguishing \(r\) from the **left equalizer** \(\lambda=r_{\rm eq}\). Set
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad h=q-2,\quad
 Bp=B^T\lambda=\mathbf1,\quad P=\sum p_i=\sum\lambda_i.
\]
Here \(\det B\equiv1\bmod q\). Use positive equalizers when treating them as masses. Denote \(o=Ap,\ \iota=A^Tp,\ g=Fp,\ z=hp+qg\), and write \(\mathcal R=B\operatorname{diag}p\), with \(\mathcal R^T\pi=\pi,\ \sum\pi_i=1\). In particular \(o_i=(1-p_i)/q\) and
\[
                 g-ho=(P-1)\mathbf1+o-\iota=(z-h\mathbf1)/q.           \tag{12}
\]

A strict witness is \(u\ge0,\ Ku>0\). At minimum order among all \(q\)-free strict witnesses, every such vector is positive by deletion. If \(Kv\ge0\) with a negative coordinate of \(v\), move from \(u\) in direction \(v\) to the first zero, a contradiction. Applying this to both kernel directions and then the inverse columns gives \(H=K^{-1}\ge0\). Thus
\[
 \epsilon=1-P>0,\qquad H\mathbf1=p/\epsilon,\quad H^T\mathbf1=\lambda/\epsilon.
\]
Indeed \(p=H\mathbf1/(1+\mathbf1^TH\mathbf1)\), and similarly on the left. The graph is strong by restriction to a terminal component. Reversal also gives a strict witness. Every proper induced graph satisfies weighted CH at **all** nonnegative weights, since strictness on it would contradict minimality. We can saturate by adding safe arcs at the same order, retaining strictness, and then recompute its equalizers. These facts do not carry a smaller-order hypothesis into subsequent enlargements.

### 3.1 PROVED · Transposition, exact lift and the right reference slope

For nonnegative \(x,y\), (1) and transposition read
\[
 x(B_i(v))+x(B_j^-(v))\le\mathbf1^Tx+x_v,\qquad
                y^TC_j^Tx=x^TC_j y.                                 \tag{13}
\]
This includes every ordered pairing of \(p,\lambda,\pi\). For example
\(\sum_v\lambda_v p(B_j^-(v))=\sum_u p_u\lambda(B_j(u))\). Mixed pairing exchanges the two laws. One cannot silently replace both by the right law.

Define \(E_j=R_j-jA\). Its value at \(p\) is exactly the normalized ordinary ball error of the integral cyclic lift. Indeed choose \(T_0\) clearing denominators with \(T_0\equiv1\bmod q\). Then \(w_i=T_0p_i\equiv1\bmod q\) and each block is a cyclic interval of width \((w_i-1)/q\). The common degree is \(d'=(T_0-1)/q\). For any copy of \(v\), through depth \(j\le q\), the lifted puncture consists of all external blocks in \(P_j(v)\) and \(j(w_v-1)/q\) internal successors. Consequently
\[
        |P_j^{\rm lift}(v')|-jd'=T_0(E_jp)_v .                       \tag{14}
\]
The projection excludes returns across blocks and the forward steps \(1,\ldots,(w_v-1)/q\) fill the indicated internal interval. The lift has order \(T_0 P\), so \(P<1\) implies order \(\le qd'\). This proves the ordinary/weighted equivalence together with the unit witness of any ordinary failure. The relevant diagonal for this lift compares \(q\) to \(d'\), which can far exceed the original minimum out-degree.

### 3.2 PROVED · Weighted SNC, including zero weights

Use unweighted SNC as supplied in UHP §2.1 (SNC26). In any oriented graph and for any nonzero \(x\ge0\) there is a vertex \(v\) of positive weight for which
\[
                          x(N^{++}(v))\ge x(O_v).                    \tag{15}
\]
For rational weights, restrict to the positive support, clear denominators and replace each vertex by an independent class of the corresponding size. Use complete incidence on each original arc. All clones have exactly the scaled first and second neighborhoods. Another clone of the starting vertex cannot be at distance two because that would project to a digon. An original first neighbor is still excluded even when also reached in two steps. Restoring zero-weight vertices can only add positive endpoints at distance two. For real weights approximate on the same support and pass to a recurring vertex along a subsequence. This proves the assertion also for each induced graph with distances recomputed internally.

For \(1\le 2b\le q\), \(R_b\) is oriented, and its distance-two matrix is \(R_{2b}-R_b\) by splitting shortest paths. Thus some vertex satisfies
\[
                    (R_{2b}x)_v\ge2(R_bx)_v .                      \tag{16}
\]
The reverse statement holds independently. More strongly there is a probability \(\eta_b\), depending on the graph and \(b\) alone, with
\[
                    (R_{2b}-2R_b)^T\eta_b\ge0.                      \tag{17}
\]
Indeed (16) gives nonnegative max-row payoff for every column distribution. Finite minimax gives (17), and rational data allow a rational probability. The witnessing vertex in (15) can vary with \(x\). No claim about consecutive layers at all depths follows from (16).

### 3.3 PROVED · A weighted tight pair and the inverse

At a strict minimum the following two inequalities cannot hold simultaneously:
\[
                  E_m p\ge0,\qquad E_l p\ge-\epsilon\mathbf1.        \tag{18}
\]
In fact (13) yields \(R_m^Tp\le mo\), since \(P-p_v=qo_v-\epsilon\). Transpose against \(p\) and use \(R_mp\ge mo\) to force equality everywhere. Reverse weighted SNC at \(m\) gives a center with \((R_{2m}^Tp)_v\ge2mo_v\). But (1) with complementary length \(q-2m\in\{0,1\}\) gives at most \(2mo_v-\epsilon\). This also works with a positive score-one law of total below one before minimality. In the uniform host at order \(\le qr\), \(\epsilon\ge1/(1+qr)\), recovering the odd one-vertex allowance exactly at the tight order. The proof with \(p,\lambda\) exchanged applies to the reverse graph.

Write \(\delta=q-2m,\ U_*=J-I-\delta A^T-R_{2m}\ge0\). The following identity and joint price constraint hold:
\[
\begin{split}
 R_{2m}-2R_m&=-((q-\delta)K+\delta K^T)/q-U_*-2E_m,\\
 (q-\delta)\eta_m+\delta H^T K\eta_m
       &\le -qH^T(U_*+2E_m)^T\eta_m .                              \tag{19}
\end{split}
\]
Expand the first line, then multiply (17) by \(qH^T\ge0\). Equivalently one price simultaneously tests every column of \(H\). At even \(q\), \(\eta_m^TE_mp\le-(\epsilon+\eta_m^TU_*p)/2\). At \(q=3\), \(E_1=0\), \(U_*=F-(R_2-A)\) counts unused gaps, and \((2I+H^TK)\eta_1\le-3H^TU_*^T\eta_1\). Reversal gives the transposed construction with its own price. In a saturated graph at three each missing gap direction is reached in two steps, so \(U_*=0\).

At three (15) gives some \(g_i\ge o_i\), hence \(z_i\ge1\), even if \(P<1\). Meanwhile \(p^T(g-o)=P(P-1)<0\) in that case. This forces distinct high-or-tied and low rows. The corresponding left statement uses reverse neighborhoods and \(\lambda\). Applying forward SNC with \(\lambda\) is legitimate too, but \(\lambda(O_i)\) need not equal \((1-\lambda_i)/q\).


## 4. PROVED · Weighted deficiency, retention and puncture dynamics

### 4.1 The covering problem on a proper support

Work at the pure minimum of §3, or on any set where weighted CH is available on all required supports. In this section a degree is a **score divided by \(q\)**. For weights \(w\) on a nonempty proper set \(X\) and target \(d\ge0\), put \(B_X=I+qA[X,X]\),
\[
 a_i=(d-(B_Xw)_i/q)_+,\quad
 C_X(d,w)=\min_{\substack{x\ge0\\B_Xx\ge qa}}\mathbf1^Tx
          =\max_{\substack{y\ge0\\ B_X^Ty\le q\mathbf1}} a^Ty .
\]
The diagonal gives feasibility and bounded dual coordinates. Finite LP duality gives the equality. At a minimizing completion \(w+x\) every score is at least \(qd\), so
\[
 qd\le w(X)+C_X(d,w),\qquad
 C_X(d,w)\le\sum_{i\in X} c_i a_i,\quad
 c_i=\begin{cases}1&O_i\cap X\ne\varnothing,\\ q&\text{otherwise}.\end{cases}       \tag{20}
\]
Place \(a_i\) at one internal successor or \(qa_i\) on the row itself at a sink. A common successor may service several requirements at once. Unlike (2), equality is allowed. Dropping the sink factor or importing an integer strict inequality into (20) would change the problem.

For disjoint layers \(U,N,T\) with exits of \(U\) in \(U\cup N\) and exits of \(N\) in \(U\cup N\cup T\), suppose ambient scores divided by \(q\) are at least \(\rho\) there. Choose \(0\le d\le\rho\). Peel \(N\) into \(S\), until \(w(N\setminus S)\le\rho-d\). On each nonempty remainder \(Z\) take a vertex \(z\) with
\[
                  w(O_z\cap Z)\le(w(Z)-w_z)/q                       \tag{21}
\]
by proper-support CH. Then each retained row's final missed mass is at most the right side at its removal. Take the shell to be a proper subset for (21). On a nonempty proper \(X=U\cup S\), the rows of \(U\) have zero deficit, and
\[
 a_z\le[d-\rho+w(T)+w(O_z\cap(N\setminus S))]_+\quad(z\in S).
\]
Use (20) with the actual sink indicators. The bill over \(w(U)\) is \(w(S)+C_X\). This retains whole atoms, including the last one. Taking a different target \(\rho_N\) for \(N\) replaces only the displayed \(\rho\) in the retained rows. Equations (20)–(21) are the mass version of the mixed-degree step.

### 4.2 A weighted two-state operator

Let \(y=w|_X+x\) be any completion to score \(qd\). All balls in this paragraph are computed in \(D[X]\). At root \(z\) let \(M=y(P_i)\), \(M_-=y(P_{i-1})\), \(L=L_i\) and \(T'=y(L_{i+1})\), where \(i+1\le q\). Initially \(y(P_1)\ge(d-y_z/q)_+\). For nonempty \(P_i\), the local puncture test and completion give
\[
 T'\ge (d-M/q)_+,\qquad
 qd\le M+T'\kappa,\qquad
 \kappa=\max\{\nu(L):\nu\ge0,\ B_{P_i}^T\nu\le q\mathbf1\}.            \tag{22}
\]
Indeed internal rows have scores at least \(q(d-T')\), and only \(L\) can be deficient, by at most \(T'\). Apply proper-support CH and (20). For an upper estimate on \(\kappa\) sum \(c_z\) over \(L\), since a successor's column bounds \(\nu_z\le1\) and the diagonal bounds it by \(q\). When \(\kappa=0\), \(M\ge qd\). If \(y_i\ge\tau>0\) and there are no internal sinks on the last shell, \(\kappa\le (M-M_-)/\tau\). The general bound is \(q(M-M_-)/\tau\).

For a known upper bound \(C\ge\max(1,\kappa)\) and a lower input \(v\le M\), the monotone update is
\[
       v\longmapsto v+\max\{0,d-v/q,(qd-v)/C\}.                       \tag{23}
\]
Each affine branch of the resulting maximum has nonnegative slope. If only floors \(v_-,v\) and an atom bound are available, take the infimum of the same expression at \(M'\ge v\), with \(C=\max(1,q(M'-v_-)/\tau)\), \(v_-\le v\). This is a sound two-state recurrence by evaluating at the actual \(M\). Empty punctures use monotonicity and the initial bound instead. For a nonempty retained support, a stronger transition is obtained by applying (20)–(21) on \(P_{i-1},L_i,L_{i+1}\) with the higher inner score and lower outer score and rejecting a candidate \(T'\) whenever \(w(P_{i-1})\) plus the bill (including retained mass) is less than \(qd\). This is the weighted counterpart of branch three. There is no need to assume every atom has size one.

Let \(z\in L_j\) of a host prefix \(U=\bigcup_{i=1}^k L_i\) and \(t=k-j\). Suppose \(H_c(z)\) bounds the original \(w(P_c(z))\) below. Paths through time \(t\) stay in \(U\). At time \(t+1\) only the endpoint can be lost. Hence in \(X\)
\[
 y(P_c^X(z))\ge H_c(z)\quad(c\le t),\qquad
 y(P_{t+1}^X(z))\ge H_{t+1}(z)-w(N\setminus S).                      \tag{24}
\]
This is the free jump. Start the operator with these bounds and take the maximum over all valid earlier starting times. In unit open-degree counting the last expression at \(H_c=rc\) is at least \(tr+d\). The same reasoning for a score floor needs the root correction in (14) or (22).

### 4.3 Weighted master and Abel identity

Let \(1\le b\le k,\ 2b\le q\), and \(Z=R_b[U,U]\) be **host** reach. Suppose \(u_z\) bounds \((Zw)_z\) below. With \(t\) as above, one can take the maximum of zero and
\[
 H_c(z)-w\left(\bigcup_{a=k+1}^{j+c}L_a\right),
 \qquad 1\le c\le\min(b,t+2)
\]
using empty unions when needed. For each completed support let \(V_z\) be any floor on \(y(P_{q-b}^X(z))\) and \(\beta=y(X)-w(U)\). Projection and return exclusion imply
\[
 (Z^Tw)_z+w_z\le w(U)-\max\bigl(u_z,\ \max_X(V_z-\beta)\bigr).
\]
Indeed the incoming set, the center and the completed puncture are disjoint and \(y\ge w\) on \(U\). Summing against \(w_z\) gives
\[
 \sum_{z\in U}w_z\{u_z+\max(u_z,\max_X(V_z-\beta))\}
                     \le w(U)^2-\sum_{z\in U}w_z^2.                   \tag{25}
\]
For a mixed pair of laws \(y',w\) on \(U\), replace the first term by \(\sum_z w_z u_z(y')\), and weight the maximum for \(w\) by \(y'_z\). The right side is \(y'(U)w(U)-\sum y'_z w_z\). This is exactly \((y')^TZ^Tw=w^TZy'\). A completion for \(w\) does not automatically complete \(y'\).

Let \(G_i\) be a nonnegative nonincreasing lower profile for the braces in (25), taking the running minimum of layer bounds if necessary. Write \(M_i=w(L_i)\), \(X_i=\sum_{j\le i}M_j-\rho i\), and \(f_i=G_i-2(\rho(k-i+1)-w(N))\). Then
\[
 \begin{split}
 2\rho+f_i-f_{i+1}&=G_i-G_{i+1}\ge0,\\
 \sum_i M_iG_i&=\rho\sum_iG_i+X_kG_k+
             \sum_{i<k} X_i(2\rho+f_i-f_{i+1}).                      \tag{26}
 \end{split}
\]
Expand \(M_i=\rho+X_i-X_{i-1}\). For a shaved prefix \(\sum_{j\le i}M_j=\rho i-c+Y_i\), substitute \(X_i=Y_i-c\). The entire adjustment is \(-cG_1\). Thus UHP's \(2r\) is the derivative of the subtracted linear function. With unequal atoms the diagonal term on the right of (25) is a sum of squares.

## 5. PROVED · Recovering UHP, with the dependence on the source explicit

Here is the specialization to the ordinary open-degree lattice. This part uses the theorems and the finite arithmetic coverage of UHP for the bounded portion of its result. The real-weight relaxation (20) alone does not produce its strict rounding. Formula (14) explains exactly which slope is recovered by integral realization.

### 5.1 Floors and the successor test

Use strong induction on \(r\) at fixed \(q\ge r\). With \(m,l\) as above require \(|P_j|\ge rj\) for \(j\le l\), allowing a deficit one only at \(j=l>m\). Section 3.3 gives the contradiction on the uniform host. At the first failure \(j=k+2\), write \(x=|P_k|-kr,\ e=|P_{k+1}|-(k+1)r,\ N=L_{k+1},\ T=L_{k+2}\). Then \(|N|+x=r+e,\ |T|+e+\alpha<r\), where \(\alpha=[l>m,\ j=l]\).

For a choice \(2\le d<r\) set \(h_0=\max(1,|N|+d-r)\). When \(|N|\le2q\) and either loss \(\ell\ge1\) or \(|N|\le q\), (3) and (2) bound the cost above \(|U|\) by
\[
           \beta_d=h_0\max(1,d-\ell)+(|N|-q)_+                       \tag{27}
\]
if \(|T|+\ell<r\). This uses the same row-by-row argument as (7).

For the shallow range set \(d_0=\min(r-1,\lfloor(q+1)/2\rfloor)\). If \(d=d_0\ge2,\ d^2\ge2r-1\), take \(K_0=\min(l,2+\lfloor d(q-d)/r\rfloor)\), otherwise \(K_0=0\). At \(j=2\) use a sink of \(L_1\) when \(r\le q\). For \(3\le j\le K_0\) even the stronger floor without allowance follows. Indeed \(kr+d^2\le qd\). If \(e+1\ge d\) the puncture \(P_{k+1}\) already has internal degree at least \(d\) and order at most \(kr+2r-1\). Otherwise use \(\ell=e\) in (27). For \(x<d+e\),
\[
 x+(d+e-x)(d-e)=d^2-e^2-x(d-e-1),\qquad (|N|-q)_+\le e\le e^2.
\]
For \(x\ge d+e\), \(|N|\le r-d,\ h_0=1,\ x+d-e\le r+d-1\). Each contradicts (2). This identifies both uses of \(r\le q\) in the shallow estimate, the sink at depth one and payment of the shell excess when \(e=0\). The depth formula itself has no sign change at the diagonal.

### 5.2 The integer operator and certificate interface

For clarity the three UHP increments at lower puncture states \(v_-\le v\) are, when \(v>0,\ g_0=v-v_-\),
\[
 \begin{split}
 s_1&=\min(d,[d+1-\lceil v/q\rceil]_+),\\
 s_2&=\min(d,g_0,1+\lfloor(qd-v)/g_0\rfloor),\\
 s_3&=\min(d,qd-v,\lfloor(qd-v_-)/d\rfloor).
 \end{split}
\]
Use \(s_2\) only for \(g_0>0,\ v\le qd\), and \(s_3\) only at the mixed transition \(g_0=r,\ v\le qd\) with degree at least \(r\) on the preceding puncture. Inactive branches give zero. For \(v=0\) take \(d\). Otherwise add their maximum. For \(s_1\), if the true size is \(v+x\) and the next shell has size at most \(s_1-1-x\), the internal degree is at least \(\lceil v/q\rceil+x\), violating smaller-degree CH. For a failed \(s=s_2\) use (2) and
\[
 v+x+(g_0+x)(s-1-x)=v+g_0(s-1)-x(g_0-s+x)\le qd .
\]
For \(s=s_3\), the mixed-degree version of (27) uses loss \(d-s+x\) on the last shell of degree \(d\). If its size plus \(d\) is at most \(r\), the order is at most \(v+s\). Otherwise it is at most \(v_-+ds-x(d-s+x-1)\le qd\). The zero shell case contradicts CH directly. These are UHP §3's three tests. The third uses \(r\le q\) for peeling at loss zero.

At a completed prefix start with \(v=tr,\ v_-=(t-1)_+r\). Take the better of the transition and the jump \(tr+\gamma\), iterate the first two branches to horizon \(a=q-b\), and maximize over allowable earlier starts, using \(ar\) when \(a\le t\). Call this floor \(V_d(t)\). For \(\gamma=d\) the jump dominates the transition. This is why §2 can dispense with \(s_3\). In the full UHP calculation a useful minorant is
\[
 V_d(t)\ge ad+\min(t,t_0)(r-d)
 \quad\text{if}\quad t_0+1\le a,\quad t_0(r-d)+(a-2)d+d^2\le qd .
\]
Start at \(\min(t,t_0)\). The jump gives a difference \(d\) and the displayed condition keeps \(s_2=d\) through the last required increment.

In (25) use counting measure and \(u_t=rb\) for \(t\ge b\), \([r(t+1)-|N|]_+\) for \(t=b-1\), and \([r(t+1)+\ell+1-|N|]_+\) for \(t\le b-2\). These are (24)'s host bounds before completion. The braces are \(G_i=u_t+\max(u_t,\max_d(V_d(t)-\beta_d))\), nonincreasing in \(i\) because \(\ell+1\le r\) and the earlier-start envelope is monotone. For \(f_i\) as in (26) the exact ramp bound is
\[
 r\sum f_i+xf_k+\sum_{i<k} X_i(2r+f_i-f_{i+1})
             \le rk(r-1+2e)+x(x-1)+2(|N|-r)x.                       \tag{28}
\]
For a shaved suffix with \(c=1,\ Y_k=0,\ |N|=r+e\) it becomes \(r\sum f_i-f_1\le rk(r-1+2e)-2r+2-2e\) after discarding nonnegative terms. These are exactly the integer expressions whose strict reversal discharges a level.


### 5.3 The analytic and finite assembly

At \(b=k\), the shifted cost of (27) for \(\ell\ge e\) is at most \(\max((d^2-e^2)_+,d+r)\) after adding \(x-e\). For \(h_0>1,\ d>e+1\), expand \((d+e-x)(d-e)+x-e\) and use \((|N|-q)_+\le(e-x)_+\). For \(h_0=1\) use \(x-e\le r-1\), and for \(d\le e+1\) the non-peeling part of (27) is \(h_0\). Hence with \(a=q-k\) the lower bound for \(f_i\) is
\[
 [H'+\min(k-i,t_0)(r-d)-r(k-i)]_+,\qquad H'=da-\beta_d+|N|-r .
\]
For a degree cap \(R\ge r\) one has either \(H'\ge d(a-d)+e^2\) or \(H'\ge da-d-R\). Summing the last \(t\) terms costs at most
\[
 \tfrac12\{d(u-1)(2t-u)+R(t-u)(t-u+1)\},\qquad u=\min(t,t_0+1)
\]
relative to \(tH'\). Comparing with \(k(r-1+2e)\), complete the square in \(te-k\) in the first case and use \(e\le R-1\) in the second. When both constant lower bounds exceed \(2R\), \(xf_k\) also covers the quadratic endpoint in (28). This recovers UHP §5's two moment tests. UHP supplies their symbolic verification for \(q\ge232\) in the required strip and the finite uniform checks down to its analytic-tail boundary.

At zero excess \(x=0\) the omitted Abel terms in (28) bound the cost of every earlier positive excursion. For a flat prefix, UHP §6 proves properness of the in-layer closure of vertices with back arcs under its short-access hypotheses. In the complement \(G\), all exits lie in \(G\cup T\). The DATG version of this last test is \(w(G)\ge q(\rho-w(T))\) by (20) at zero deficiency. The integer version says \(|G|>q\min(r-1,\ell+1)\) for a purported dip, with the hypotheses of UHP's flat-prefix proposition. At \(q=r\), an exceptional \(+1,-1\) excursion has nonempty \(G\) of size at most \(q+1\) and internal minimum degree at least one. Hence \(G\) fills that layer, is a chordless cycle, and has a complete fan to the next \(r-1\) vertices. The safe-march result in UHP §6 excludes returns to the earlier prefix and gives the shaved instance of (26). The first return of a nonflat prefix to zero instead bounds its two preceding excesses by their fees in (28). UHP's first-excursion certificates exhaust these alternatives. At \(r=q+1\) the same cycle can already occupy an ordinary width-\(r\) layer. Section 2 compensates it globally without requiring a flat prefix or safe march.

To conclude the inherited result, use UHP's small-degree inputs through nine, its strip \(q>2r-6\), then its analytic tail \(r\ge90\) or \(q\ge r+13\) or \(q^3>89r^2\) in the remaining upper half-plane. The remaining index set
\[
 10\le r\le89,\qquad r\le q\le\min(r+12,2r-6),\qquad q^3\le89r^2
\]
has 722 pairs and 6,405 deep levels. UHP §§6–8 supply the bounded arithmetic verification with the inequalities just identified. This closes the strong induction using those results as inputs. The lab enumerates the index set and level count only. It does not independently replay the Lean certificates or supply a new table-free solution of those bounded cases.

## 6. PROVED · Which sparse DATG laws would already give the whole plane?

### 6.1 A strict example can have any prescribed minimum degree

Fix \(q\) and suppose CH fails there. Start with a pure minimum \(G\). Its equalizers are positive with \(1/q<P<1\). For the lower bound, \(G\) has at least two vertices, and \(qP\ge qp_i+q o_i=1+(q-1)p_i>1\).

For any chosen integer \(d\ge1\) take the outer interval \(C_{N}^{1,\ldots,d}\), \(N=qd+1\), replacing only label zero by \(G\). Write \(L_0=P,\ L_i=1\) elsewhere. The new graph is strong and \(q\)-free by projection. All rows have degree at least \(d\), and a singleton whose forward window misses zero has degree exactly \(d\). A right equalizer of block totals \(x_i\) requires
\[
                  x_i/L_i+q\sum_{j=1}^d x_{i+j}=1.                   \tag{29}
\]
Inside block zero assign \((x_0/P)p\). To prove positivity, use the interval construction of [Turn 1, §4](dag_foundation.md) with its weaker sufficient hypothesis \(qL_i>1\). Jump from \(i\) by \(d\) or \(d+1\) with probabilities \(1-1/(qL_i)\) and \(1/(qL_i)\). Both are positive and these steps generate the cyclic group. For a positive stationary mass vector \(x\), \(qx_{i+d}=qx_i+x_{i-1}/L_{i-1}-x_i/L_i\). Thus the left sides of (29) are equal. Scale to one. Reverse the interval and use \(\lambda\) inside the block for a positive left equalizer. On summing (29),
\[
               N(1-P')=(1/P-1)x_0>0,\qquad P'=\sum_i x_i.            \tag{30}
\]
Conversely any such strict example implies ordinary failure at this cutoff by (14).

**PROVED · Consequence.** The assertion \(P\ge1\) on strong \(q\)-free graphs with both equalizers positive and **minimum** degree exactly \(d\) is equivalent to unrestricted CH at this cutoff, for each \(d\). The graph constructed above is irregular and has a module. Its induced block already fails weighted CH. This argument makes no corresponding assertion for minimum-order, prime or outregular graphs. In particular UHP applied at the original degree has no reason to constrain the degree of the integral lift.

### 6.2 Tests and positive special cases

For a positive right equalizer put \(Q_p=\operatorname{diag}(g_i/p_i)-h(A+A^T)/2\). Write \(V_D(x;b)=\|(b\mathbf1-qAx)_+\|_2^2+(q/h)x^TFx\) as in [Turn 12, §5](dag_turn12_trackA.md). The following identities or bounds show that each proposed sparse universal law would by itself settle CH at the chosen cutoff:
\[
 \begin{array}{ll}
 p^TQ_pp=P(P-1),&
 M=\pi^T(g-ho)=P-1-\mathcal D\le P-1,\\
 h\sum_i p_i/z_i\ \ge hP/(h+q(P-1)),&
 V_D(p;1)-1=(P-1)(P+1+2P/h).
 \end{array}                                                        \tag{31}
\]
Here \(\mathcal D\) is the nonnegative stationary relative entropy of [Turn 9, Theorem 3](dag_turn9_datg.md). On the strong graphs used in (30), \(\pi>0\). More generally take \(0\log(0/a)=0\), including at \(a=0\), and telescope on the support of the stationary flow. On arcs take \(f_{ij}=\pi_i p_j,\ f'_{ij}=p_i\pi_j\). Stationarity gives equal incoming and outgoing marginal of \(f\), so \(\sum f\log(f/f')=0\) by telescoping. Thus \(\mathcal D=\sum(f\log(f/f')-f+f')=\pi^T(\iota-o)\ge0\). Equation (12) gives the first two identities. Cauchy gives the third using \(p^Tz=P(h+q(P-1))\), whose denominator is positive. For the last one the threshold residual \((\mathbf1-qAp)_+\) equals \(p\), and \(p^TFp=h p^TAp+P(P-1)\). All four tests fail at \(P<1\), including Sharp A3 since \(hP>h+q(P-1)\) there. The strict examples in this argument are conditional on CH failure.

**PROVED · Balanced inputs.** If \(p=\lambda\), then \(o=\iota\), so \(g-ho=(P-1)\mathbf1\). When \(P\ge1\), A2 follows for every vector \(x\) from
\[
 x^TQ_px=\frac h2\sum_{i\to j} p_i p_j(x_i/p_i-x_j/p_j)^2
                     +(P-1)\sum_i x_i^2/p_i .
\]
Also \(M=P-1,\ z_i=h+q(P-1)\), proving Sharp A3 and the threshold sign at \(x=p\). At three, (15) supplies \(P\ge1\) for every balanced input without a degree restriction. For a graph regular in both directions with degree \(r\), \(P=n/(1+qr)\), so these conclusions hold throughout the proved ordinary range. This does not establish the all-weight threshold law on that class.

**BARRIER / KILLED · Direct pointwise transfer.** The reference margin (14) is negative at some roots even on admissible inputs above and on the diagonal. At cutoff five, `C6[C7,1,1,1,1,1]` has minimum degree one and minima \(-625/109369,-1125/109369\) at radii two and three. At cutoff three, `Best14` has minimum degree three and minimum \(E_2p=-219097/285679790\). Both equalizers are positive. These graphs have \(P>1\). The counterexamples concern a proposed unconditional pointwise lemma, with no minimum-order hypothesis.

**OPEN.** The general four laws at sparse **minimum** degree, the stronger outregular variants beyond (31), and a proof that depends only on minimum-order weighted structure all remain unsettled here. The obstruction in (30) explains the quantifier difference.


## 7. PROVED reductions and an OPEN whole-plane transport question

### 7.1 PROVED · SNC in the tight cores

Let \(n=qd+1\), all out-degrees \(d\), \(c_i=d_i^- -d\). For a nonempty induced set \(X\), let \(u_X(i)\) count distinct internal nonneighbors missed by internal forward two-step paths. At an SNC vertex of \(D[X]\),
\[
  2d_X^+(i)+d_X^-(i)+u_X(i)\le |X|-1.                               \tag{32}
\]
Reverse SNC gives the same expression with the degrees interchanged and its own missed count, possibly at a different vertex. The mass version replaces counts by masses and the right side by \(w(X)-w_i\). It applies, in particular, to \(O_v,I_v,F_v\), to heavy or light sets and to \(C^+=\{i:c_i>0\}\) when nonempty. For \(X=O_v\) it bounds twice the overlap with \(O_v\), plus the incoming mass from \(O_v\) and all internally missed gaps. Distances are always recomputed within \(X\).

At three write \(a_i,b_i,f_i\) for the counts of successors, predecessors and gaps **outside** \(X\). Then for some forward and some reverse witness respectively,
\[
 c_i+u_X(i)\le a_i-f_i,\qquad 2c_i+u_X^-(i)\le b_i-f_i.               \tag{33}
\]
On \(V\) this forces \(c_i\le0\) for every SNC vertex. On \(C^+\) the forward witness has strictly more exterior exits than exterior gaps, by at least \(c_i+u_X(i)\), and the analogous reverse advantage is at least \(2c_i+u_X^-(i)\). For general \(q\), add \((q-3)d\) on the right of each inequality. For each \(b\le m\), (16) also forces some \(v\) with \(2|P_b(v)|+|P^-_{q-2b}(v)|\le n-1\). These are simultaneous support constraints with separate existential centers.

**PROVED · A sign correction for the two-price graph.** Use [Turn 10, Theorem A and (6)](dag_turn10_trackA.md) at \(q=3\). Let \(s_0=|S|,\ l_0=|L|,\ W_0=J_0(3K_0+1)>0\). The heavy graph has indegree \(u\), the light graph out-degree \(v\), with \(E=1+3v-l_0>0\). The light indegree \(j_i\) and global imbalance satisfy
\[
 j_i=(l_0-1)/3+(1+1/(3W_0))c_i,\qquad c_i\in W_0(1+3\mathbb Z)
                       \quad(i\in L).
\]
Indeed \(c_i=W_0(s_0-3|I_i\cap S|)\) there. Averaging gives mean light imbalance \(EW_0/(3W_0+1)>0\). But (32) in \(L\) forces a vertex with
\[
 j_i\le l_0-1-2v,\qquad c_i\le-2EW_0/(3W_0+1),\qquad c_i\le-2W_0.
\]
Thus **both signs occur on the light side**. The premise that light implies positive imbalance is false under these conditional hypotheses. If a safe internal extension adds \(a\) incoming and outgoing arcs per light vertex, replace \(2E\) by \(2E+9a\) in the middle bound. Reverse SNC in \(S\) gives some internal out-degree at most \(s_0-1-2u\). The conclusions are conditional on the two-price construction. Applying smaller-order CH to those enlarged strict cores would be circular.

### 7.2 PROVED · Keep the unused part of the tight pair

Define the nonnegative residual matrix \(W=J-I-R_l-R_m^T\) and the signed row vector of margins, written as a column,
\[
 b=(E_m+E_l+W)p
   =(P-1)\mathbf1+(R_m-R_m^T)p,\qquad
                      \sum_i p_i b_i=P(P-1).                         \tag{34}
\]
The second equality follows from \(Bp=\mathbf1\), and the skew term cancels under pairing. At \(q=3\), \(b=g-o\), including on unsaturated inputs. The residual credits the mass neither reached in \(l\) steps nor able to return within \(m\). Let \(T=R_{l-1}\), \(D=\{i:b_i<0\}\), \(G=\{j:b_j>0\}\). A sufficient lemma for every cutoff is the following.

**OPEN · Local repayment.** On a pure minimum, for every nonempty \(X\subseteq D\),
\[
 \boxed{\quad \sum_{i\in X}p_i(-b_i)
 \ \le\ \sum_{j\in G} p_j\min\{b_j,\ \sum_{i\in X}p_i T_{ij}\}.\quad}  \tag{35}
\]
The same target may be pursued on the reversed graph with \(\lambda\). Either direction suffices. On unrestricted positive equalizer graphs this is a stronger proposal than the scalar sign. No implication from the scalar sign to local routing is assumed.

**PROVED · Exact meaning.** Give each debtor \(i\) demand \(p_i(-b_i)\), each recipient \(j\) capacity \(p_j b_j\), and the link \(i\to j\) capacity \(p_i p_j T_{ij}\). A source supplies debtors and recipients discharge to a sink. For a fixed source-side debtor set \(X\), placing each recipient on its cheaper side gives precisely the right side of (35) plus the omitted demands. Finite max-flow/min-cut proves equivalence to full payment. Summing gives \(P(P-1)\ge0\). Thus (35) would contradict a pure minimum without requiring a pointwise ball floor.

A weaker sufficient version permits intermediate vertices. Find \(0\le f_{ij}\le p_ip_jT_{ij}\) with
\[
                   \sum_j(f_{ji}-f_{ij})\le p_i b_i.                  \tag{36}
\]
The same network with all vertex links available gives the equivalent cut family
\[
 \sum_{i\in X}p_i b_i+\sum_{i\in X,j\notin X}p_i p_j T_{ij}\ge0
                   \qquad(X\subseteq V).
\]
This includes the total sign. Its content as a proof method is to **construct** a matrix from local features. Section 2.5 does precisely that for the first subdiagonal in the large-cutoff contradiction, even before adding \(Wp\). There the new rows can spend the individual internal-cycle bonus and also receive charges from another cycle. The proof makes no assertion of the stronger direct routing (35) on those hosts.

**PROVED · What SNC contributes at three.** For each \(X\subseteq D\), \(X\ne\varnothing\), internal weighted SNC gives some \(i\in X\) with
\[
 -b_i\le p(O_i\setminus X)-p(F_i\setminus X)-u_X^p(i),                \tag{37}
\]
where \(u_X^p\) is the internal missed-gap mass. This follows by splitting \(o_i-g_i\) and using (32). It controls one debtor against exterior exit mass before capacity sharing. More precisely, suppose \(X\) is inclusion-minimal violating (35), and call a positive head unsaturated if \(p(I_j\cap X)\le b_j\). Removing any \(i\in X\) decreases the right side by at least \(p_i\) times the mass of its unsaturated positive successors. Minimality forces \(-b_i\) to exceed that mass strictly. For the witness in (37), the exterior successors that are tied, negative or saturated positive must therefore outweigh the exterior gaps plus \(u_X^p(i)\). This specifies the missing comparison even after using SNC on every nonempty subset.

**PROVED · Relation to cubic coalescence.** At three fix any selector \(\sigma(i)\in O_i\). In the notation of [Turn 13, §8](dag_turn13_trackB.md), \(e_i=p(F_i\setminus O_{\sigma(i)})\) and \(\mu_i=p(O_i\cap O_{\sigma(i)})\). Orientation and triangle exclusion give
\[
 -b_i=\mu_i-e_i+(p_{\sigma(i)}-p_i)/3.
\]
Thus the left side of (35) has an exact selector expression on every subset. Over all rows its value before restricting to negative \(b\) is \(U-E_0+(D_1-V_1)/3\), by expanding the pushed-forward squared norm. Turn 13's \(3(E_0+U)\ge D_1\) bounds this total by \(2U-V_1/3\). It controls overall coalescence, but supplies no headwise allocation in (35). The equality with the signed ball margin explains where the cubic information enters.

**BARRIER / KILLED · Omitting unused mass in direct routing.** With \(b'=(E_m+E_l)p\) on `C5[C5,C5,1,1,1]-e` at three, label 2 alone owes \(39526259/63627432992\). Every successor has \(b'_j\le0\). Direct repayment fails even without edge caps. The lab also finds a violated cut at five on `C6[C7,1,1,1,1,1]`. This rules out that proposal on all admissible inputs. It does not rule out (35), nor is either fixture a pure minimum.


## 8. PROVED · Exact finite checks

Run in this directory.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn16_uhp_datg_lab.py
```

The 26 admissible controls follow [Turn 9, §9](dag_turn9_datg.md). Both the 19-vertex crown substitution and its 28-vertex double wrap are already included. The six forbidden controls include Marked13. Four additional labelled simulated-annealing outputs, two each at three and four, are stored as masks in `annealed()`. The proposal search forced a missing arc, broke the resulting short return paths and resaturated, using a temperature-dependent acceptance rule rewarding positive, distinct equalizers and primeness. Exact replay checks orientation, girth, saturation, strength, unequal positive equalizers and the closure of every pair under distinguishers. The examples are a finite sample, with no claim of nonisomorphism.

* Both forward equalizer maxima vanish on nine of the 26 and are strictly positive on the other 17. Both are positive on all four extra primes. The first five forbidden controls give zero, and Marked13 gives \(3/13,9/26\). SNC alone cannot certify the girth cutoff.
* For each orientation of every input, the lab verifies an integer dual vector \(y\ne0,\ y\ge0,\ (R_2-2A)^Ty\ge0\) in that orientation. This covers every nonnegative weight simultaneously. A numerical LP only proposes vectors. Denominators are cleared and every inequality is checked exactly. The lab also tests unit, polynomially varying and exponentially separated masses directly. It checks (16)–(17) on the admissible powers and both restricted equalizers on 1,771 nonempty induced sets, counted per input with duplicate sets removed.
* On the 30 admissible inputs, (35) passes in both orientations by integer flows with matching cuts. Thirteen forward instances and fourteen reverse instances have a debtor. Removing unused mass defeats even the uncapped direct version on two of the 30 forward runs. The 30 inputs split as 20 above, three on and seven below the diagonal, by their actual minimum out-degree.
* The lab checks 312 completed-support rows, the jump and weighted master, integral-lift errors at every radius on three small lifts, (19) algebra on strict forbidden seeds, (31), the cubic computation for two selectors at three, and the two-price arithmetic separately from graph existence. For (30) it uses forbidden strict seeds to exercise both equations and strict signs. No forbidden example is used as a counterexample to CH.


### Selected ball profiles

The table gives exact extrema or constant values. The two ball columns refer to forward **closed** balls at \(l\), with the left law also evaluated on the forward graph. The last column is \(\min_v (Wp)_v\) from (34), which can be negative on forbidden inputs. The lab prints all depths and the quadratic slacks \(p^TWp,\lambda^TW\lambda\).

| Graph | \((q,r)\) | \(p(B_l)\) | \(\lambda(B_l)\) | Minimum slack |
|---|---|---|---|---|
| \(C_{16}^{1..3}\) | \((5,3)\) | \(5/8\) | \(5/8\) | \(0\) |
| Mirror10 | \((3,1)\) | \([280969,421943]/462914\) | \([329119,368010]/462914\) | \(0\) |
| Best14 | \((3,3)\) | \([198110843,237449075]/285679790\) | \([199376126,212630125]/285679790\) | \(0\) |
| \(C_7[C_4^7]\) | \((3,9)\) | \(19/28\) | \(19/28\) | \(0\) |
| \(C_{31}^{1..10}\) | \((3,10)\) | \(21/31\) | \(21/31\) | \(0\) |
| \(Z_{31}\) | \((3,8)\) | \(23/25\) | \(23/25\) | \(0\) |
| Forbidden \(C_8^{1..2}\) | \((4,2)\) | \(5/9\) | \(5/9\) | \(-1/9\) |

For the crown the forward SNC maxima are \(9667954/29961865\) and \(2507704/5992373\). For the double wrap they are \(2262830647/288572532763\) and \(3696729611/288572532763\). A tight pair of weighted balls can occur on either side of the diagonal. The new integer phenomenon is visible in (4), where the two types of roots have opposite errors.

### Scope of the crossing check

The proof uses exact inequalities on an unbounded parameter set. In `proof_arithmetic()` substitute \(q=4096+v\), expand the lower and upper comparison polynomials and check nonnegative coefficients with positive constants. For (9), \(q^3/800>5q^2\) holds throughout that range. At \(q=4096\) the actual parameters are \(d=1024,\ a=2048,\ H_0=1044480\) and \(\sum_{0\le t\le512}(H_0-4096t)_+=133693440\). Separate graph tests at \(q=3,4,5,6,7,10,11\) verify (4), the exact external counts and which centers are charged. They exercise the structure at small orders, without assuming a small-cutoff extension of the theorem.

**OPEN · Boundary of the result.** The new family is \(r=q+1,\ q\ge4096\). The proof gives no blanket claim for smaller points on that line or for \(r\ge q+2\). The next structural issue is how to replace the common exits used in (11) when a cyclic shell has extra labels. At cutoff three the corresponding local issue is simultaneous capacity at the heads in (35) after the induced SNC constraint (37).

