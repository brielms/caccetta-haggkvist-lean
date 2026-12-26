# DATG 111 · Crossing two distance orders, recursive folding and circular substitutions

**Pure DATG, strike 23.** All cutoffs are integers \(q\ge2\). The results are paper proofs with a standalone rational replay. We use [110, §§2–8](../astra_datg110_last_integer_step_stability_bridge_and_line_strips_strike22_allq/report.md), [105, §§1 and 4](../astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/report.md) and [98, Theorems 1–4, 6 and 12](../astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/report.md) as points of comparison. We give the arguments needed here.

## 1. Results

All finite graphs are nonempty, with tail-row zero-one adjacency \(A\). We write \(I(n,d)\) for cyclic steps \(1,\ldots,d\) on \(n\) points, and \(C_n=I(n,1)\). Free through \(q\) means no positive closed walk of length at most \(q\), equivalently no such cycle by taking a shortest closed subwalk. Write \(M=I+qA\), \(U=x(V)\), and \(\delta^+\) for minimum outdegree. A shifted floor is \(x\ge0,\ Mx\ge q\mathbf1\). An open floor of one requires \(x(O_v)\ge1\) at every row, where \(O_v\) is its successor set. A probability \(p\) with \(M^\top p\le\mathbf1\) proves weighted passage \(\min Mw\le1\) at every probability \(w\), by pairing. Positive equality means \(w>0,\ \min Mw=1\). We use mass units before normalizing to probability.

**Theorem A (two roots).** In each range of the table,
\[
 \boxed{\quad U>q-C_*,\qquad n>(q-C_*)\delta^+.\quad}                 \tag{1}
\]
The first assertion assumes the shifted floor. The second assumes only freeness.

| All \(q\) from | \(C_*\) |
|---:|---:|
| \(10^7\) | \(49/50\) |
| \(10^9\) | \(47/100\) |
| \(10^{28}\) | \(2499/10000\) |

The last line breaks the one-cut quadratic bound. The first two lines lower the respective sufficient cutoffs in 110. No vanishing loss follows. For instance (1) still permits \(n=q\delta^+\).

**Theorem B (stability and descent).** We prove \(o(1/q)\) area distance to the substitution class for two types of perforated quotients, including arbitrary strong free quotients with a feedback vertex and arbitrary cyclic interval quotients of tight size. At a strict violation a smaller violating child is forced. We give obstructions to the proposed unconditional alternatives, including an example with \(U-q\to0\) where no cell-sized induced restriction with inherited weights is additively near. Unrestricted vanishing distance at vanishing slack remains open.

**Theorem C (ordered line).** Put \(k=q-1\) and let \(\alpha_s\) be the supremum of minimum outdegree divided by order over graphs free through \(s\). For \(q\ge3\) set
\[
 A_0=1/\alpha_{k-1},\quad B_0=1/\alpha_k,\quad F=B_0-(4-1/A_0)^{-1},
 \quad c=4-1/k .
\]
Then, with the notation of 105 (4.1),
\[
 \boxed{R_k+1\ge Z\delta^+,\quad L_q\le 1/Z,\quad
 Z=\max\left\{A_0,\frac{B_0+\sqrt{B_0^2-B_0}}2,
                  \frac{cB_0+A_0-1}{c+1}\right\}>F.}             \tag{2}
\]
The radical comes from folding inside the loss set. The third term uses all the shells of that subproblem and removes a possible tie. We give sharp sufficient classes and the resulting strip bound. At two \(L_2=1\).

**Theorem D (two laws).** One law uses the last available slot at each distance before a return. Another averages over minimum possible return cycles with compensation across cycles. We give equality criteria and two-way comparisons on infinite strong prime families. The pointwise and averaged signs of 110 have different logical status. Some requested comparisons are impossible.

## 2. Local growth and the price of changing the first step

We first prove A for open rows. All decimals below are exact rationals. Use the following three parameter columns, denoted I, II and III. Write \(l=\lfloor q/2\rfloor,\ r=q-l,\ a=1-2/q,\ h=\lceil Hq\rceil,\ k_0=l-2h,\ \lambda=14/\sqrt q\).

| parameter | I | II | III |
|---|---:|---:|---:|
| \(Q\) | \(10^7\) | \(10^9\) | \(10^{28}\) |
| \(S\le\sqrt Q\) | 3162 | 31622 | \(10^{14}\) |
| \(H\) | .045 | .017 | .00000015 |
| \(\rho\) | .043 | .0113 | .00000041 |
| \(\beta\) | .005 | .0005 | .00000001 |
| \(L\) | .819 | .931 | .99999939 |
| \(D\) | 1.29 | 1.09 | 1.000002 |
| \(d_0\) | .85 | .45 | .13 |
| \(f\) | .05 | .006 | \(10^{-10}\) |
| \(N\) | 4000 | 4000 | \(4\cdot10^8\) |
| \(\tau\) | .005 | .005 | \(10^{-7}\) |
| \(\mu\) | .0001 | .0001 | \(10^{-10}\) |
| \(Y_0\) | .145 | .058 | .0000064 |
| \(b_1\) | .551 | .098 | .000003 |
| \(b_2\) | .396 | .150 | .000014 |
| \(C\) | .97 | .46 | .250015 |

Use a column for all \(q\ge Q\). In particular
\[
 3h<l,\quad 2ak_0/q\ge L,\quad
 \frac{6\sqrt q+10}{ah}\le\rho,\quad
 \frac{6\sqrt q+10}{al}\le\lambda\le\beta,\quad
 1+2\beta+\rho\le LD<2(1-\rho),\quad D<2 .                     \tag{3}
\]
Section 5 describes the uniform rational verification.

### 2.1. Local lemma

At root \(o\) use positive balls \(B_j\) through radius \(j\), exact distance shells \(S_j\), and masses \(z_j,s_j\), starting with \(B_0=\varnothing\). A prescribed first set deletes the other exits of the root. The root cannot be revisited in the horizons used. A local open floor \(m_0\ge0\) at depths strictly below \(t\le r\) gives \(z_t\ge at m_0\). With the unit floor only at positive depths strictly below \(t\), and a prescribed first set of mass at least \(1-e\), \(0\le e\le.3\), one has \(z_t\ge at-e\).

Induct on graph order and then use the first failing horizon on that order. The ordinary assertion reduces by scaling to \(e=0\) for positive floor. At positive demand the one-vertex base and horizon one are immediate. We detail a cut estimate that will also be used after the induction. For \(i+1\le r\) put
\[
 m=i-1,\quad P=B_m,\quad X=z_m,\quad V=s_i,\quad
 G=G_{\rm ambient}[B_i],\quad d=q(1-s_{i+1}).
\]
Suppose \(z_j\ge aj-.3\) through \(m\), \(X\le am+8,\ V\le10\), and the floor holds at depths 1 through \(i\). In \(G\) the floor is one on \(P\) and at least \(d/q\) on \(S_i\). Exits advance at most one shell and cannot return to \(o\). The inductions inside \(B_i\) use strictly smaller graphs.

If \(m\ge1\), some \(z\in P\) satisfies
\[
 x((\{z\}\cup B_l^G(z))\cap P)\le 6\sqrt q .                     \tag{4}
\]
Indeed a vertex of shell \(b\) has positive \(l\)-reach in \(P\) of mass at least \(a(m-b)\) by the local induction there. Split \(P\) in shell order into early mass \(y\) and late mass \(J=X-y\), splitting a weight if necessary. If the early part ends in shell \(w\), integration of this lower bound over it gives at least
\[
 a(m-w)y+a\sum_{b<w} z_b
 \ge (m-1/2)ay-y^2/2-a^2/8-.3aw
\]
by completing the square. Opposite \(l\)-reaches are impossible, so early-to-early product mass is at most \(y^2/2\), also with split weights. Missing early-to-late product mass is at most
\(y(X-am+a/2)+a^2/8+.3am<5q\).
When \(X>3\sqrt q\), take \(J=3\sqrt q\). Some late vertex misses less than \(3\sqrt q\) of the early predecessors. It cannot reach any of the others back within \(l\) even in \(G\). Otherwise any vertex works. The lower bound on \(z_m\) ensures nonemptiness.

For \(d>0\), applying local growth from \(z\) in \(G\) gives \(d/q\le\lambda\). Put \(T=B_h^G(z)\cap S_i,\ W=x(T)\). Inside \(P\) the local floor from \(z\) through horizon \(h\) is at least \(1-W\), whence \(W\ge1-\rho\). For any \(b\in T\) reaching \(P\) within \(k_0\) steps in \(G\), the same argument from the first such point forces at least \(1-\rho\) mass in \(S_i\) within another \(h\) steps, since \(h+k_0+h=l\). Otherwise its floor \(d/q\) is intact inside \(S_i\) to horizon \(k_0\). Hence for \(d>0\),
\[
 2x(B_{l-h}^G(b)\cap S_i)\ge\min\{2(1-\rho),Ld\},\qquad
 \min\{2(1-\rho),Ld\}\le2V-W .                                  \tag{5}
\]
The second inequality averages over \(T\), allowing at most \(W^2/2\) internally. The return branch holds independently of \(d\). When \(m=0\), average the induced \(l\)-ball bound over the first shell of positive mass to get \(2al d/q\le V\), also giving the rough estimate. Thus whenever \(V\le1+\beta\), \(d\le D\).

At first failure \(t=i+1\ge2\), \(X<am+2,\ V<2,\ d>2\), by the earlier bounds with the same \(e\) (use \(z_0\ge-e\)). The rough estimate then gives \(V<2a-1+d/q\le1+\beta\), impossible. This proves the lemma.

### 2.2. Paying large shells only once

In a graph with global unit floor use any first set of mass at least .7 and take \(e=(1-s_1)_+\). For any \(t\le r\) with \(z_t\le t+2\), all \(z_j\le j+4\) through \(t\). Indeed if \(z_{i+1}\le i+1+4\) the local lemma puts \(X,V\) in the preceding domain. Write \(A_i=[s_i>1+\beta]\). Then
\[
 1-s_{i+1}\le D/q+\lambda(A_i-A_{i+1}).
\]
For \(A_{i+1}=1\) use \(1-s_{i+1}<-\beta\). Summing from a last violation contradicts \(Dr/q+\lambda<2\). Consequently for **every** first set as above, even without an upper assumption,
\[
                    z_t\ge t-e-Dt/q-\lambda .                   \tag{6}
\]
For a large terminal ball this is immediate. The telescoping term avoids multiplying the rough error by the number of large shells.

At every vertex \(b\), maximize over all such first sets \(F\) the quantity
\[
 2\min\{1,x(B_l(b)\setminus B_r(b;F))\}-2(1-x(F))_+ .
\]
If the maximum is below .05, put \(g_b=0\) and take all successors. Otherwise let \(g_b\) be the maximum and take a maximizing set \(F_b\). All these choices refer to the full graph. Write \(D_j(b)=B_j(b;F_b)\), \(e_b=(1-x(F_b))_+\). Thus \(0\le g_b\le2\), and
\[
 x(D_l(b))+x(D_r(b))+g_b+2e_b
       \le x(B_l(b))+x(B_r(b)).                                 \tag{7}
\]
Each missed point counts at both radii. The explicit price \(2e_b\) allows a substantial first-step deletion when it is profitable. In particular zero gain now has a useful converse.


## 3. Two target pools and the single-cut estimate

Work in a chosen root order with \(z_t\le t+2,\ t=l\) or \(r\). Call a cut regular if \(2\le i<t,\ A_i=0\). We prove
\[
                    d\le C+\int_{S_i}g\,dx .                     \tag{8}
\]
Here and below integrals against finite \(x\) are weighted sums. We need only \(d\ge d_0\). In this range \(d\le D\), and \(V-W\le\beta+\rho\).

### 3.1. Compressing the prefix separately

Write \(C_j=\{z\}\cup B_j^G(z)\). The mass of \(C_l\) is at most \(7\sqrt q\) by (4). Define the following set in the current shell,
\[
 B=\{b\in T: O_b\cap P=\varnothing,\ x(O_b\cap S_i)<\tau\}.
\]
The mass of rows of \(T\) sending into \(P\) is at most \(2(V-1+\rho)\). Indeed each such row reaches \(1-\rho\) of \(S_i\) by (5)'s return argument. If their mass is \(u\), then \(u(1-\rho)\le uV-u^2/2\).

Sample \(\lfloor fq\rfloor\) independent targets proportional to mass in \(C_l\) for the rows of \(P\cap C_{l-1}\). Each draw hits any given such row with probability at least \(1/(7\sqrt q)\). Separately sample \(N\) targets in \(C_l\cap S_i\) for rows of \(T\) with no exit to \(P\) and at least \(\tau\) in \(S_i\). Their hit probability is at least \(\tau/(1+\beta)\). Every required target lies in the stated pool by depth. Each expected missed mass is at most \(\mu\), as checked in §5. Fix samples with combined missed mass at most \(2\mu\).

In each pool assign every hit row to one sampled successor. Replace each nonempty group by a single vertex of mass \(d/q\) whose sole exit goes to the image of that successor. Keep other vertices of \(C_l\) individually. Give every ungrouped designated successor mass at least \(d/q\) by raising its weight if needed. Ungrouped rows at depths below \(l\) keep all their \(G\)-exits mapped to the images, suppressing repetitions. Leave ungrouped boundary rows empty.

Every closed walk lifts at the same length. At each group occurrence choose the original member specified by its arriving arc, selecting any witness for an arrival from a singleton. An arrival from a group specifies its fixed old successor. These choices are compatible because every group member has the same designated successor. This also rules out loops. Give a group the least old depth of a member. Each step raises depth by at most one, using a least-depth member on departures. Every row of depth below \(l\) has floor \(d/q\). A singleton hitting a group sees that amount at once, one missing all groups retains its floor, and group exits are funded explicitly.

The images of \(T\) have depth at most \(h\), so their positive \(k_0\)-balls stay strictly below depth \(l\). Outside original mass on the ungrouped \(B\), all mass available there is bounded by
\[
 E=3(\beta+\rho)+2\mu+2D(f+N/Q).
\]
This pays for \(S_i\setminus T\), rows sending back to \(P\), unhit rows, group masses and all increases. Local growth gives at least \(Ld/2>E\) at any image of \(T\), so \(x(B)>0\). Average over \(B\) with old masses and use opposite-reach exclusion. Then
\[
 x(B)Ld/2\le x(B)^2/2+x(B)E,\qquad x(B)\ge Ld-b_1 .             \tag{9}
\]

### 3.2. Protecting the next shell

For each \(c\in T\), at least \(1-\rho\) of \(S_{i+1}\) is reached within \(h\) steps. Indeed if the reached mass is \(w\), the floor within \(G\) until that horizon is at least \(1-w\), and its available ball has mass at most \(6\sqrt q+10\) by (4). Use the old root restriction for this argument. Let \(Y\subseteq S_{i+1}\) consist of vertices unable to reach any point of \(T\) through \(r-1\) in the full graph. If \(y\) is discarded, follow it to \(b\in T\). By (5) at least \(Ld/2-(V-W)\) of \(T\) is reached from \(b\) through \(l-h\). None of these points can reach \(y\) within \(h\), since \((r-1)+(l-h)+h<q+1\). Missing product mass from \(T\) to the next shell is at most \(W\rho\) because \(s_{i+1}<1\). Thus
\[
 x(S_{i+1}\setminus Y)\le(1+\beta)\rho/(Ld_0/2-\beta-\rho)\le Y_0.
\]
For **any** \(b\in T\) with internal mass \(p=x(O_b\cap G)\) and \(p+Y_0\le.3\), the choice \(O_b\cap Y\) is eligible and avoids \(T\) through radius \(r\). Its raw gain is at least
\[
                 Ld-2(\beta+\rho)-2(p+Y_0).                    \tag{10}
\]
For \(b\in B\) this gives \(g_b\ge Ld-b_2\ge.05\). It follows that (8) holds, since
\[
 d-(Ld-b_1)(Ld-b_2)\le
 \frac{b_1+b_2}{2L}+\frac1{4L^2}+\frac{(b_1-b_2)^2}4\le C .
\]
In III put \(w=.000015\). On every regular cut with \(d\ge.13\),
\[
 x(B)\ge d-.000004,\qquad g|_B\ge d-w,\qquad
 C-d+\int_{S_i}g\,dx\ \ge\ (d-w-.5)^2+\int_{S_i\setminus B}g\,dx . \tag{11}
\]
The square uses \(C=.25+w\). The last integral keeps the gain on the complementary rows.

### 3.3. A nonnegative budget at each root

For \(t=l,r\) put
\[
 J_t(o)=z_t-t+e_o+\lambda+Ct/q+q^{-1}\int_{D_t(o)}g\,dx,
 \qquad z_t=x(D_t(o)).
\]
This is nonnegative, trivially if \(z_t>t+2\). Otherwise set \(A'_1=1,\ A'_j=A_j\) for \(j>1\) and use the cut remainders
\[
 K_i=C+\int_{S_i}g\,dx-d+q\lambda(A'_i-A'_{i+1}),\quad 1\le i<t .
\]
On regular cuts with \(A_{i+1}=0\) use (8). With \(A_{i+1}=1\), \(-d>q\beta\ge q\lambda\). On other cuts use the rough estimate. Hence all \(K_i\ge0\) and \(\sum_{i<t}K_i/q\le J_t\) by telescoping, since \(s_1-1+e_o\ge0\). In III, on regular cuts (11) applies to \(K_i\) for \(d\ge.13\), and for smaller \(d\) we have \(K_i\ge C-.13\). The remainder also pays for excess above the guaranteed product on \(B\), including every gain outside \(B\). On any consecutive run of shells through \(t\) their total mass is at most their number plus \(J_t+\lambda\). Indeed summing \(s_{i+1}-1\le K_i/q+\lambda(A'_{i+1}-A'_i)\) costs at most one \(\lambda\) at the end. If it starts at one the initial potential is \(A'_1=1\), so the upper bound improves to the number plus \(J_t\), using \(s_1-1+e_o\) in the budget as well. In III the number of large shells is at most \(6/\beta\). Indeed summing
\[
 1-s_{i+1}\le D/q+\lambda A_i-\beta A_{i+1}
\]
gives \((\beta-\lambda)\sum A_i\le2+.3+Dr/q+\beta\) (the first shell may itself be large). If \(A_1=1\) use \(1-s_1\le-\beta\) instead of .3, so the extra \(\beta\) can be dropped. Now use \(\lambda\le\beta/2\).

Suppose \(U\le q\) and average over roots with law \(x/U\). Opposite reaches give \(\overline{x(B_l)+x(B_r)}\le U\). For any target \(b\) the combined mass of roots reaching it at the two restricted radii is at most \(2U-x(B_r(b))-x(B_l(b))\le q+2\). Using (7) and \(g\le2\) yields
\[
 0\le\overline{J_l+J_r}\le U-q+C+2\lambda+4/q.                  \tag{12}
\]
This proves I and II with room to spare. The point of using the same function \(g\) for every cut is that a classification made from one root has consequences in another order. More explicitly, the positive gain term after averaging the two balls is at most \((1+2/q)\bar g\), while (7) subtracts \(\bar g\) and cancels both first-step costs.


## 4. Crossing two roots

Work in III. We prove
\[
                         \overline{J_l}\ge .00012 .              \tag{13}
\]
If every root satisfies this, we are done. Otherwise choose \(o\) with \(J_l(o)\le.00012\). Its \(l\)-ball is small enough for §3.3. More than \(.374q\) indices \(2\le i\le\lfloor.45q\rfloor\) are regular with \(K_i\le.0016\), by removing at most \(6/\beta\) large shells and \(.00012q/.0016\) expensive cuts.

Fix such an \(i\). By (11) we have \(.46<d<.541\) and at most \(.0016/.05=.032\) mass of positive-gain vertices outside \(B\) in this shell. Let \(H_i\) consist of the zero-gain vertices of \(T\) with no exit to \(P\). Outside \(H_i\cup B\) the shell has mass at most \(.032+3(\beta+\rho)\le.032002\). Every \(u\in H_i\) sends more than .2049 into \(S_i\), since otherwise (10) would activate the gain.

More than .172 mass of \(H_i\) has a direct edge to \(B\). Otherwise the remaining \(H_i\) has positive mass (use \(V\ge1-\rho\) and, if needed, the upper bound on \(x(B)\) below), and every remaining row has internal mass greater than \(.2049-.032002-.172\). This is impossible since on any induced subgraph of mass \(V'\) the open floor is at most \(V'/(q-2)\), by averaging the local lemma at \(l,r\). For the promised nonemptiness use
\[
 x(B)\le(d-C+.0016)/(d-w)<.55
\]
from the budget on this cut, with the ratio increasing up to \(d=.541\).

Exclude also the vertices \(u\in S_i\) with \(x(B_l(u)\cap S_i)>.96\) in the full graph. Their mass is at most \(2(V-.96)\), by averaging opposite reaches over them. Thus **more than .0919 mass** of choices \(u\) remain for each selected \(i\). We show that every one has \(J_l(u)>.0038\).

### 4.1. Controlling the earlier shells

Suppose instead \(J_l(u)\le.0038\). Its first set is unrestricted by zero gain. For every integer
\[
                        .001q\le t\le.038q
\]
write \(F_t=B_t(u)\cap S_{i+t}(o)\), with all old shells taken at the chosen \(o\). Paths from \(u\) through this time stay within \(S_i,\ldots,S_{i+t}\). They cannot hit the old root by freeness, and a first return to \(P\) would occur inside \(G\) if the path had stayed in \(B_i(o)\). Even if it leaves \(G\), a return to a point of \(P\) forces almost all of \(S_i\) reachable from \(u\), as follows. For a reached point \(v\in P\), use the path from \(z\) to \(u\) of length at most \(h\), the actual path to \(v\), and then an \(h\)-ball in \(P\). All endpoints in \(P\) miss the early predecessors of \(z\) from (4), by the length bound \(h+t+h\le l\). In the small-\(X\) case their total mass is already small. Thus the proof of (5) still forces \(1-\rho>.96\) mass in \(S_i\) by time \(t+h\le l\), a contradiction.

It follows from (6), the .96 bound, and the old budget on the \(t-1\) intervening shells that
\[
 x(F_t)\ge 1-.96-Dt/q-J_l(o)-2\lambda>.0018 .                  \tag{14}
\]
For the other direction use a **direct** edge \(u\to b\) with \(b\in B\) from the chosen cut. At \(b\) start with \(O_b\cap Y\) from §3.2. Its mass is at least \(1-\tau-Y_0\). The resulting \((t-1)\)-ball lies in the intervening \(t-1\) shells up to a small exception. Indeed it is inside \(B_t(u)\), misses \(T\) by protection, and may a priori meet \(S_i\setminus T\). Discard this last part at cost at most \(\beta+\rho\). Consequently the intervening shells contain at least
\[
                 t-1-\tau-Y_0-Dt/q-\lambda-(\beta+\rho)
\]
mass of \(B_t(u)\). The second first set controls all earlier shells at once. Their total missing mass is at most \(Dt/q+\tau+Y_0+J_l(o)+2\lambda+\beta+\rho<.039\). Also \(B_t(u)\) has more than .2049 in \(S_i\). Since \(x(B_t(u))\le t+J_l(u)\) by the prefix budget, we have
\[
                         x(F_t)<.84 .                            \tag{15}
\]

### 4.2. Charging the same low rows in a shifted order

Use times \(t\) for which both cut \(i+t-1\) at \(o\) and cut \(t\) at \(u\) are regular. More than \(.0369q\) remain. Denote the old deficit by \(d'\). If \(d'<.13\) the old cut alone costs more than .11. Otherwise use its set \(B'\) from (9). Every point in \(B'\) sends at least \(1-\tau\) into \(S_{i+t}(o)\). None belongs to \(B_{t-1}(u)\), since this would contradict (15). By the intervening-shell estimate, at least \(d'-.000004-.039\) of \(B'\) lies in \(S_t(u)\).

Moreover \(F_t\subseteq S_t(u)\) by distance from \(o\). Every one of those old low rows now sends at least \(x(F_t)-\beta-\tau>\tau\) inside its **new** shell, because \(s_{i+t}=1-d'/q\le1\). Hence it is outside the new low set. Its gain is still at least \(d'-w\). In the new budget the square pays for the new low set if the new deficit is at least .13. At smaller deficit the entire gain is available in addition to the nonnegative constant. Thus, writing \(b=.039004\),
\[
 K_{i+t-1}(o)+K_t(u)\ge
 C-d'+(d'-w)^2+(d'-b)(d'-w)>.11 .                              \tag{16}
\]
Here (16) treats \(d'\ge.13\). The minimum on the real line of the quadratic on the right is
\(C+w^2+bw-(1+3w+b)^2/8\). Summing gives more than \(.0369\cdot.11>.00012+.0038\) after division by \(q\), a contradiction.

Distinct \(i\)'s gave disjoint sets of \(u\)'s, so \(\overline{J_l}\ge.374\cdot.0919\cdot.0038>.00012\) using \(U\le q\). This proves (13). Together with (12) it gives the third line of (1) for open floors. A scalar distribution with half the rows at gain one half and all cuts at deficit one half saturates the old moment test. Equations (14)–(16) explain exactly why it cannot saturate this two-root test. The argument uses concentration around a single maximizing deficit. It gives no sharp obstruction to further iteration at smaller losses.

### 4.3. What an iteration would have to supply

One can quantify the value of distinct sets of low rows without assuming independence. For a fixed integer \(m\ge1\), impose the following additional hypothesis on the chosen orders. At every regular cut with \(d\ge d_0\) there are \(m\) disjoint subsets of that shell, each of mass at least \(Ld-b_1\) on which \(g\ge Ld-b_2\). A set from a shifted order counts only to the extent that it actually lies in this shell, and with its original gain. Then the proof of (8)–(12) gives the open bound
\[
 q-U\le 2\lambda+4/q+
 \max\left\{d_0,\frac{b_1+b_2}{2L}+
        \frac{1}{4mL^2}+\frac{m(b_1-b_2)^2}{4}\right\}.
\]
Indeed replace the product by \(m\) times the product before completing the square. In the zero-error scalar version with \(d_0=0,L=1\), the best possible constant from these data alone is exactly \(1/(4m)\). Give \(m\) disjoint sets mass \(1/(2m)\) each and gain \(1/(2m)\), with gain zero elsewhere and \(d=1/(2m)\). This is a rational extremal profile for that relaxation, with \(d-md^2=1/(4m)\). These are conditional estimates. The unconditional crossing in §4.2 creates additional disjoint gain only when a first root has a sufficiently small budget. Reusing the same rows in many orders without proving disjointness does not buy the factor \(m\).

## 5. Transfer and rational envelopes

For the shifted floor replace each vertex by \(n'=qm+1\) equal copies with cyclic internal steps \(1,\ldots,m\), completing all joins on the original arcs. Crossing closed walks compress, and internal walks of at most \(q\) steps advance strictly less than \(n'\). The open floor is at least \(1-U/(qn')\). Scale to floor one for large \(m\) and let \(m\) tend to infinity. The non-strict bound from (12)–(13) leaves a strict margin before each \(C_*\). At positive minimum degree take \(x_v=1/\delta^+\). Zero degree is immediate.

For clarity the verifier checks inequalities on **whole half-lines**. It uses \(u=1/Q,\ a\ge1-2u,\ l/q\ge(1-u)/2,\ r/q\le(1+u)/2,\ H\le h/q\le H+u,\ 1/\sqrt q\le1/S\). For the prefix sample use
\[
 (1-p)^n\le(1+np/128)^{-128}
\]
by the tangent inequality for \((1-p)^{-n/128}\). The upper bound \(7v(1+(f-u)v/(7\cdot128))^{-128}\) decreases for \(v=\sqrt q\ge S\), since \((f-u)S/(7\cdot128)>1/127\). The second sample costs at most \((1+\beta)(1+N\tau/(128(1+\beta)))^{-128}\). These are each at most \(\mu\). The other checks include \(2E\le b_1,\ 2(\beta+\rho+\tau+Y_0)\le b_2\), activation, the two quadratic minima or maxima, all radius reserves and the strict margins. The graph lifting, probability selection and the proofs of the inequalities are mathematical arguments. Finite experiments play no role in the quantifiers.


## 6. Stability under substitution

### 6.1. The distance and what it can detect

Delete zero weights for this section. The canonical lift gives each vertex a cell of probability \(x_v/U\), fills its diagonal square by the relative forward circle \(W_q=1_{0<(y-x)\bmod1<1/q}\), and uses the prescribed complete joins. Its degree is \((Mx)_v/(qU)\). Freeness for kernels means vanishing product integrals on cycles of lengths 2 through \(q\). The lift is free by projection and positive internal advance. We use the same construction recursively for the tower class \(\mathcal T_q\), starting with \(W_q\) and allowing a cyclic interval \(I(qd+1,d)\) of equal slots, with complete forward steps \(1,\ldots,d\), and independently chosen tower children. Include limits in area. All members have constant row and column \(1/q\), by \( (d+1/q)/(qd+1)=1/q\).

Write \(\Delta(K,L)\) for the infimum of the \(L^1\) differences over common probability couplings of the vertex laws, using independent copies of a coupled pair for tail and head. Put
\[
 D_q(K)=\inf_{T\in\mathcal T_q}\Delta(K,T),\qquad
 d_q(K,L)=q\min\{\Delta(K,L),D_q(K)+D_q(L)\}.
\]
This identifies the entire closed tower class, and distance to its identified point is \(qD_q\). For the triangle inequality one may glue over a common middle variable. Equivalently approximate the middle kernel in \(L^1\) by a finite step function, couple independently conditional on its cell in the two couplings, and pay at most twice the approximation error for the middle difference. Such step approximations follow by rectangle approximation of measurable sets. Then use the 1-Lipschitz property of distance to a set to check paths through the identified point. Thus this is a metric after identifying zero distances. A common outer substitution contracts the unscaled area discrepancy to at most the sum of the squared slot probabilities times the respective child discrepancies.

Two cautions are essential. Even \(o(1/q)\) area distance to \(W_q\) does not supply a protected terminal strip or the open-walk hypothesis of 98. In fact insert an arbitrary free child \(F\) in each of \(m=qd+1\) equal slots. The degree becomes \((d+d_F)/m\), so a strict child violation survives at every scale. All differences from \(W_q\) lie within \(1/m\) of zero or \(1/q\) in displacement. We may take \(m/q\) arbitrarily large. More explicitly, in the consecutive-slot order the last fraction \(1/q\) of starts in each slot have exterior endpoint strictly before displacement \(1/q\), leaving a gap immediately below it. If \(F=W_q\), any typical origin in a preceding slot sends to the entire next slot. A two-step advance of less than a turn would force its internal edges to increase in the linear order lifted at that origin. This is impossible, since increments close to \(1/(q+1)\) summing to one give positive \((q+1)\)-cycle integral inside the slot. This argument applies for \(q>2\), when the walk test includes two steps. Also, for fixed \(\eta>0\), a shifted tight cycle with an extra source of mass \(\eta\) sending to the entire cycle has \(U=q+\eta\). The rectangle consisting of the source tails and all heads gives a cut discrepancy at least
\[
 \frac{\eta}{q+\eta}\left(\frac q{q+\eta}-\frac1q\right)
\]
from **every** tower, in every coupling. The fixed-slack untrimmed metric assertion alone is therefore false.

### 6.2. A global theorem for two classes of quotients

Partition the vertices into positive-mass slots. Arcs within slots are arbitrary subject to freeness. The exterior quotient has an arc if there is any corresponding original arc. We allow arbitrary holes in the indicated joins. A free graph need not have a free quotient under a proposed partition.

**Theorem B.** As \(q\to\infty\), let \(Mx\ge q\mathbf1,\ U\le q+\eta,\ 0\le\eta=o(1)\). In either of the following cases \(qD_q\to0\).

1. The exterior quotient is strong, free through \(q\), has at least two vertices and has a vertex whose removal leaves a directed acyclic graph.
2. The exterior quotient is contained in \(I(qd+1,d)\) in the given slot order, for any \(d\ge1\), possibly depending on \(q\).

In case 1 the target can be \(C_{q+1}[W_q]\). In case 2 it can be \(I(qd+1,d)[W_q]\) for bounded \(d\), and \(W_q\) if \(d\to\infty\). If \(U<q\) a proper child violates weighted passage in either case, without any limit on \(\eta\). In the asymptotic regimes the child occupies \(O(1/q)\) probability, and its relative size is described below.

Here are two useful estimates. Write \(\gamma=1/(q-1)\) at large \(q\). Within a slot of mass \(y\) the minimum of \(x(O_v\text{ inside})+x_v/q\) is at most \(\gamma y\) by (1) and scaling. Also a sequence of normalized children with shifted open scores \(w(O_v)+w_v/q\ge(1-o(1))/q\) has lift area \(o(1)\). For the second claim scale to open floor one using the finite copy construction of §5. The total \(U'\) is at most \(q+o(q)\) in the limit over copies. At a root with first mass \(J\), average the \((t-1)\)-ball bounds of its first neighbors. The overlap with the first shell costs at most \(J^2/2\) in the product count by opposite reaches, giving \(z_t\ge a(t-1)+J/2\) for \(t=l,r\). Hence \(\bar J\le U'-a(q-2)\). Dividing by \(U'\ge q-1\) and passing to the lift proves the claim, uniformly for a common error tending to zero.

**Feedback vertex.** Start at the feedback slot \(o\). Let \(h_*\) be the shortest positive return time, at least \(q+1\). Take the positive distance layers \(S_1,\ldots,S_{h_*}\) in the quotient, so \(o\in S_{h_*}\). Write \(m_j=x(S_j)\). Choose a topological ordering off \(o\), obtained by successively removing a source. Set \(v_0=o\), and for \(1\le j<h_*\) take the last vertex of \(B_j\) in this order. It belongs to \(S_j\), since earlier vertices have a successor in \(B_j\) and cannot yet return to \(o\). Its exterior exits all enter \(S_{j+1}\). Write \(u_j=x(v_j)\) in slot units. Thus
\[
 \epsilon_j=m_{j+1}-1+\gamma u_j\ge0,\qquad
 x(\text{uncovered})+\sum_j\epsilon_j+\gamma(U-\sum_j u_j)
      =(1+\gamma)U-h_* .                                        \tag{17}
\]
All terms on the left are nonnegative. It follows that \(h_*=q+1\) eventually, uncovered mass and total error are \(o(1)\), and the unselected mass is \(o(q)\). All layer masses are at most \(1+o(1)\), hence also at least \(1-o(1)\) by the row inequalities. In all but \(o(q)\) layers the selected slot has mass \(1-o(1)\) and its outgoing \(\epsilon_j=o(1/q)\), by averaging (take square roots of the mean errors). Its child scores divided by \(u_j\) are at least \(\gamma-\epsilon_j/u_j\), so its relative area is \(o(1)\).

We must also control sparse exceptional slots with long rows. In layer \(j\), \(2\le j\le h_*\), any slot other than \(o\) sending back into \(B_{j-1}\) precedes \(v_{j-1}\) in the topological order. It is missed by \(v_{j-1}\), and all such slots have combined mass at most \(\epsilon_{j-1}\), using the internal minimum bound for that one slot. Thus backward and uncovered tails together cost \(o(1)\) mass, hence \(o(1/q)\) untrimmed area. All other tails send within the same or next layer, with \(o\) sending to the first and its own slot. For the last layer off \(o\), new targets beyond that layer are uncovered and have mass \(o(1)\). The remaining row masses are bounded by \(2+o(1)\). Same-layer area is \(o(1/q)\) by the child estimate, the \(o(q)\) exceptional layer count and the \(o(q)\) total unselected mass. The possible full next-layer joins have area \(1/q+o(1/q)\). The actual floor \(1/U\) therefore leaves at most \(o(1/q)\) holes there. Coupling the layers to equal slots moves \(o(1)\) probability, and both full-join systems have row and column masses \(O(1/q)\), so the additional cost is \(o(1/q)\). The ideal interiors cost \(1/(q(q+1))\). This proves the metric assertion.

If every selected slot had some internal score at most \(u_j/q\), summing \(1\le m_{j+1}+u_j/q\) would give \(q+1\le(1+1/q)U\). At \(U<q\) some selected child therefore violates passage. Its mass is at most \(1+o(1)\) in the original units. The size bound for descent is an upper bound.

**Interval quotient.** Use indices modulo \(m=qd+1\), masses \(y_i\), and \(E_i=\sum_{s=1}^d y_{i+s}\). We have \(E_i+\gamma y_i\ge1\). The \(q\) consecutive \(d\)-windows starting just after \(i\) cover all other slots, so
\[
 y_i\le\eta+\gamma\sum_{j=0}^{q-1}y_{i+jd}.
\]
In particular \(M_*=\max y_i\le\eta+\gamma U=O(1)\). Reindex from a maximum by steps \(d\), a permutation since \(\gcd(d,m)=1\). The deficits \(D_j=M_*-y_{i+jd}\) satisfy
\[
 D_0=0,\qquad q^{-1}\sum_{s<q,\ s\ge0}D_{j+s}
       \le D_j+\eta+M_*/q .
\]
The first \(q\) terms have sum \(o(q)\). Split the sequence into blocks of length \(\lfloor q/2\rfloor\). Each point of one block sees the entire following block in its window. Thus if \(A_b\) is a block sum divided by \(q\), then \(A_{b+1}\le3A_b+\eta+M_*/q\). For every fixed \(L\le d\) the first \(Lq\) terms have sum \(o(q)\). This gives \(M_*\le U/(Lq)+o(1)\).

When \(d\to\infty\), \(M_*=o(1)\) by taking arbitrary fixed \(L\). The other \(q-1\) windows give \(E_i\le U-(q-1)(1-\gamma M_*)\le1+o(1)\). In slot order the exterior arcs are in a forward band of width \((1+o(1))/q\). Same-slot area costs at most \(M_*/U\), and the floor bounds the missing area, proving the assertion.

For fixed \(d\) we have \(M_*\le1/d+o(1)\) and \(\sum_i|y_i-U/m|=o(q)\), since \(U=q+O(1)\). Also
\[
 \sum_i(E_i+\gamma y_i-1)=(d+\gamma)U-m=o(1)
\]
by nonnegativity and the upper bound on \(U\). Outside \(o(q)\) slots the masses tend uniformly to \(1/d\) and the errors are \(o(1/q)\). Apply the child estimate as above. Moving \(o(1)\) probability to equalize the slots changes the full joins by \(o(1/q)\), since their row and column masses are \(O_d(1/q)\). Same-slot area is \(o(1/q)\), and the global floor again bounds the holes. Subsequence selection covers arbitrary varying \(d\). Finally, if every child passed at its inherited price, \(m\le(d+1/q)U\), impossible for \(U<q\). This proves B.

### 6.3. When a feedback vertex is automatic

In a strong free quotient let \(C\) be a shortest cycle of length \(h_*\), and let \(s\) count the other vertices. If \(2(s+1)<h_*\), a feedback vertex exists. Thus the first alternative of B covers, for example, every such strong quotient on fewer than \(3(q+1)/2-1\) vertices, even when its cyclic order is unknown.

To prove this, label \(C\) cyclically by consecutive integers. It has no chords. The outsiders form a directed acyclic graph since \(s<h_*\). An excursion from label \(i\) to label \(j\) through outsiders has length at most \(s+1\) and advances at least one and at most its length, by closing along \(C\) and using shortest length. For each outsider \(v\), fix an exit path from it to \(C\), ending at \(j\). For every entrance path from \(i\) to \(v\) with no other cycle vertex, lift \(i\) into \([j-s-1,j-1]\) and minimize the lifted \(i\) plus entrance length. Denote the result modulo \(h_*\) by \(f(v)\). Both types of path exist by strength. Concatenation has no repeated outsider by acyclicity. The answer is independent of exit choice since the possible entrance labels lie in an interval of length less than \(h_*/2\), so their pairwise lifted differences are unique.

Along any excursion use its endpoint as a common exit for all these lifts. Starting at its initial label, the potential increases by at most one per step by extending an entrance path. This holds also at the last step by the advance bound on the minimizing entrance followed by that step. Every skipped label therefore occurs as some \(f(v)\). Any cycle meets \(C\), and successive visits advance by positive amounts totaling a multiple of \(h_*\). A label outside the at most \(s\) potential values can never be skipped, so it lies on every cycle.

### 6.4. A limit on additive recursion even with vanishing slack

Take \(q+1\) equal slots, full joins to the next slot, and inside each \(I(2r+1,2)\) with \(r=q+\lceil\sqrt q\rceil\). Every vertex has the same weight, scaled to shifted floor one. With \(m=2r+1\),
\[
 U=\frac{q(q+1)m}{1+q(m+2)},\qquad U-q=\frac{q(m-2q-1)}{1+q(m+2)}=o(1).
\]
The graph is free by projection. Its lift is \(o(1/q)\) from the tower, by B.

Nevertheless any induced restriction of probability \((1+o(1))/q\) at the inherited price has \(N=(2+o(1))q\) points. Write \(e\) for its minimum outdegree. If it misses a slot, a last occupied slot before a gap gives \(e\le2\). Equality forces that whole slot by the unit step, hence \(N>2q+1\). If every slot is hit, at most one has at least \(r+1\) points for large \(q\), since two such slots would leave fewer than \(q-1\) points for the others. Every smaller slot has an internal sink by girth, so at least \(q\) following slots have size at least \(e\), giving \(e\le2\) eventually. With a large slot \(N\ge r+1+q>2q+1\), and with none \(N\ge(q+1)e\). In all cases the rescaled required total \(qN/(1+qe)\) exceeds \(q\) by at least \(q/(2q+1)\) eventually. Thus a recursive assertion preserving additive nearness on an inherited cell of this size is false.

For genuine modules the failure persists at **every reweighting**. The only proper nonsingleton modules here are whole slots. Indeed the slot cycle is prime, and the slots met by any module form a module of the quotient by testing outsiders in the other slots. If every slot is met, no point can be excluded, since its incidences to the next and previous slots differ. Inside a slot \(I(m,2)\) is prime. An entering outsider restricts a proper module to two consecutive labels, and the point two steps before the first sees just the first. Finally the uniform row average of \(Mw\) within a whole slot at any probability \(w\) is \((1+2q)/m\). Its required total is therefore at least \(qm/(1+2q)\), at additive distance \(2q\lceil\sqrt q\rceil/(1+2q)\) above \(q\). This last argument concerns exact modules. It makes no assertion about arbitrary reweighting of an arbitrary induced set.

For completeness the distance to the single circle is large even under arbitrary couplings. Write \(p=1/(q+1)\). Take two independent starts in the same uniformly random slot. With probability at least \(1/2\) their circle coordinates have separation at least \(p/4\), since each conditional coordinate law is dominated by \(1/p\) times length. Their actual rows differ in area by at most \(2p(2+1/q)/m\). The two ideal rows have a one-sided difference containing an interval of length \(p/4\) on the separation event. Divide the coordinate into \(16(q+1)\) bins and give each an independent fair sign, forming \(f\). A full bin lies in that difference. Conditioning on all other signs gives expected absolute ideal row-difference integral at least \(p/16\) on this event. Subtracting the actual difference leaves at least \(p/64\) unconditionally for large \(q\). Both starts have uniform marginal, so some \(f\) gives \(\int|(K-W_q)f|\ge p/128\). Splitting the two sign functions into indicators gives cut norm at least \(p/512\).

The unresolved global step is to obtain suitable quotient structure from freeness and small slack alone, or an estimate insensitive to its absence. Approximate joins with a small total error would still need to pay the **signed** errors in (17) for exact descent. Even exact metric convergence by itself cannot invoke 98, as the arbitrary-child construction shows. This separates three issues, metric approximation, additive inheritance and strict descent.


## 7. Folding inside a deficient row

Use labels \(1,\ldots,n\) increasing **from the right**, so \(R=R_k\) is the largest label increase along a walk of length at most \(k=q-1\), including zero. Write \(d=\delta^+\). We may trim to \(d\) exits per row while retaining the old \(R\). Assume \(d>0\). The cyclic steps \(1,\ldots,D\) on \(sD+1\) points give \(1/\alpha_s\le s\), and orientation gives \(1/\alpha_s\ge2\) for \(s\ge2\). Also \(\alpha_1=1\).

### 7.1. A recursive finite problem

Take an ordered body of \(M_*\) vertices. Allow ordinary arcs free through \(q\), and also virtual exits labeled in \(1,\ldots,M_*\), at most one of each label per tail. They are counted separately from ordinary targets. Require that every walk of at most \(k\) steps ending in a virtual exit of label \(j\) starts at a label strictly greater than \(j\). Only the final step is virtual. The initial example is the first \(M_*=R+1\) labels of the original graph with every farther exit to \(M_*+j\) recorded as virtual \(j\). The walk condition follows from the definition of \(R\).

Every such body with floor \(d\) satisfies \(M_*\ge A_0d\). Indeed no virtual exit is possible through \(k\) steps from 1. On its positive \(k\)-ball reset the last-shell rows to the whole first shell. Every earlier row retains its floor and no exit goes to the root. A cycle using resets takes at least \(k\) steps by distance labels, and the rest were already free. Apply \(\alpha_{k-1}\).

Trim the body to \(d\) exits. Keep the ordinary ones. At a tail \(x\) with largest virtual index \(t\) allow also every target in \([1,t]\), and every ordinary successor of
\[
                         S=O_x^{\rm ord}\cap[1,t].
\]
Use \(r_0=|S|\), and let \(D_x\) be the positive part of \(d\) minus the size of the union. Put \(D_x=0\) without virtual exits. Add \(D=\max D_x\) copies of label 1 with its ordinary row. At each deficient row use the requisite number of copies as folds to label 1.

This is free through \(k\). Treat retained arcs as ordinary. A special arc either lands at a low label \(j\le t\) (including copies), or uses \(j\in S\) and then one ordinary step. Between two consecutive special arcs on a short cycle, begin at this \(j\), include the possible one ordinary step, follow all intervening ordinary steps and take the next tail's virtual exit \(t'\). This takes at most \(k\) steps when there are at least two special arcs. Hence \(t\ge j>t'\), impossible cyclically. A lone fold has the same contradiction, and a lone shortcut expands to a forbidden ordinary closed walk of length at most \(k+1\). Copies project throughout. Consequently
\[
                           M_*+D\ge B_0d .                      \tag{18}
\]

If \(D>0\), take a maximizing row. Counting far exits and the new low labels gives \(D\le r_0\), and \(t+D\le d\). Each \(u\in S\) has at most \(d-D-t\) ordinary exits above \(t\) by the shortcut rule. Within \([1,t]\) at most \(t-r_0\) ordinary targets and at most \(t-r_0\) virtual targets are outside \(S\), since virtual targets are strictly lower. Keep \(S\) and just the virtual labels in \(S\), renumbering both in order. The walk condition persists and the new floor is at least
\[
                e=2r_0+D-t\ \ge\ 2r_0+2D-d .                     \tag{19}
\]
This is where folding can be iterated without spending a unit of girth.

If the body bound is \(M_*\ge z d\), \(z\ge1\), apply it to the new body to get \(e\le r_0/z\), also true at nonpositive \(e\). Hence \(d\ge(4-1/z)D\). By (18) the next valid bound is \(B_0-(4-1/z)^{-1}\). Starting at \(A_0\) gives \(F\). If this increases the starting value, iteration is increasing and bounded by \(B_0\). Its limit is the larger root of \(4z^2-4B_0z+B_0=0\), since the smaller root is below one. If the first step does not increase the starting value then \(A_0\) is already at least the larger root. This proves the first two terms of (2).

### 7.2. The return count that breaks the tie

Now use the original ordered graph and \(M_*=R+1\), with \(\Delta=M_*-A_0d\ge0\). Every vertex \(j\) has at least \(A_0d\) positive endpoints through \(k\) by the same reset. These are all at most \(M_*+j-1\) and exclude every predecessor of \(j\). Thus at most \(\Delta+j-1\) members of \(S\) send to \(j\). Moreover every \(u\in S\) has at least \(D\) virtual exits because its ordinary row is contained in the folded union. Therefore \(u>D\).

Take the smallest label in the subbody \(S\) as root. Use ordinary paths inside \(S\), and let \(P_j\) be the ball including the root through \(j\), \(p_j=|P_j|\), \(l_j\) its exact shell size with \(l_0=1\). Through \(j\le k-1\) its rows have no virtual exits **in the subbody**. They have at least \(e\) ordinary exits into \(S\), plus one for each missing ordinary target among the \(t-r_0\) low holes in (19). In particular for \(b=\min(p_j,D)\) the first \(b\) labels are all holes. Their total reception from \(P_j\) is at most \(b\Delta+b(b-1)/2\). Use orientation inside \(P_j\), and observe that only shell \(j\) can send to the next shell. Then
\[
 \begin{split}
 l_jl_{j+1}
 &\ge p_j e+p_j b-b\Delta-b(b-1)/2-p_j(p_j-1)/2\\
 &\ge p_j\big(e-\Delta-(r_0-D)/2\big).
 \end{split}                                                     \tag{20}
\]
Here \((p_j-b)^2\le p_j(r_0-D)\). Put \(e'=e-\Delta-(r_0-D)/2\). If positive, \(l_1\ge e\) and for \(1\le j<k\), \(p_j\ge e'\), hence \(l_j+l_{j+1}\ge2e'\). Pair shells \(1,\ldots,k\) consecutively, leaving the first alone when \(k\) is odd. Thus \(r_0\ge ke'\), valid also if \(e'\le0\). By (19)
\[
 d+\Delta\ge(3/2-1/k)r_0+(5/2)D\ge(4-1/k)D .
\]
This last bound is immediate at \(D=0\). Combine with (18) to obtain the third term of (2).

For explicit strictness let \(b_0=4-1/A_0\). If \(F-A_0\ge1/(100k^2)\), the second iteration improves \(F\) by
\[
 \frac{F-A_0}{(4A_0-1)(4F-1)}\ge1/(1600k^4).
\]
Otherwise the third term exceeds \(F\) by
\[
 \frac{c/b_0-1-(F-A_0)}{c+1}
 \ \ge\ \frac{1/(4k^2)-1/(100k^2)}5
\]
since \(A_0\le k-1\). This proves \(Z\ge F+1/(1600k^4)\). In particular the old bound on \(L_q-1/k\) falls by at least \(1/(1600k^6)\), since \(0<F\le Z\le k\). The last inequality follows directly from (2) and the cyclic examples approaching ratio \(1/k\). At \(k\ge10^{28}\), (1) also gives
\[
 Z\ge k-.2499-\frac1{4-1/(k-1)}
\]
using the second iteration or the fixed point, which is at least \(k-1\) since \(B_0\ge k-.2499\). These estimates leave the sharp value open.

### 7.3. Sharp packing with branching

Here is a class independent of the order. For each possible first root consider its positive balls \(X_j\), \(1\le j<k\). In \(X_j\) choose \(m_j\ge1\) tails. Let \(I_j\) count their total incidences into \(X_j\), and \(C_j\) the sum over exterior targets of the number of chosen incidences beyond the first, truncated below at zero. If
\[
                  \sum_j(I_j+C_j)\le d\sum_j(m_j-1),             \tag{21}
\]
then \(R\ge kd\) in every order. Indeed the new shell contains at least \(m_jd-I_j-C_j\) targets. Start with at least \(d\) and use the first label, whose positive endpoints lie in the next \(R\) positions. It suffices to have (21) at the actual first label. For example one may use two rows per ball with total internal outdegree plus exterior codegree at most \(d\), without requiring any single internally empty row. More generally one may assign different numbers of rows at different times and spend surplus from other times. A weighted form replaces counts by masses and \(d\) by the minimum outgoing mass. For an interval packing price with every increasing reach span of mass at most one, the first label and all its positive endpoints lie in one such span, giving \(kd\le1\) under the weighted condition.

For a sharp family take \(qD+1\) cyclic layers of \(m\ge q+1\) vertices, \(D\ge1\). Put a directed \(m\)-cycle inside each, all forward layer joins of steps \(1,\ldots,D-1\), and step \(D\) joins missing an arbitrary perfect matching at each layer. Projection proves freeness and \(d=Dm\). From every root the \(j\)-ball contains at least \(m-1\) vertices in layer \(jD\) ahead and none farther for \(j<k\). Two of those tails have at most two internal incidences together, and exterior codegree at most \((D-1)m+m-2\) by the different omissions. Thus (21) applies, even with arbitrary interleaving of the layers in the given order. In layer order \(R+1\le(kD+1)m\), so the limiting constant is sharp as \(D\to\infty\). This argument uses branching into different targets and needs no block order, farthest trajectory or extreme-to-extreme reach assumption. It does not assert failure of every possible existential grid witness after repartition.

### 7.4. Transfer to the line and the strips

On a bounded measurable subset of the line with ambient Lebesgue measure require full forward arcs at distance greater than \(b>0\). The supremal ratio of internal essential outdegree floor to \(b\) is \(L_q=\sup d/(R+1)\). Indeed in the original left-to-right order add every forward arc longer than \(R\). Any short cycle using additions would split at them into old segments of length at most \(k\), each retreating less than the preceding addition advances. Use independent unit cells and width \(R+1\). Conversely replace a free kernel by its binary support, sample \(n\) independent uniform points on a set of mass \(m\), and use the induced graph. It is free almost surely by the finitely many cycle tests on distinct indices. Every retreat through \(k\) steps has physical length at most \(b\) by the compulsory closing edge. Conditional on one sample point, its outdegree and the number of other points within \(b\) on its left are sums of independent indicators with means at least \((n-1)h_*/m\) and at most \((n-1)b/m\) respectively, where \(h_*\) is the floor. The fourth centered moment of each sum is at most \(n+6\binom n2\) by expansion. A union bound gives simultaneous errors below \(\epsilon n\) with positive probability for large \(n\). Take limits. This sampling argument also bounds the probability-kernel floor by \(\alpha_q\). The line interval \([0,b+b/k]\) with backward steps shorter than \(b/k\) and forward steps longer than \(b\) has floor \(b/k\) and no short return. At \(k=1\) the rightmost row gives the reverse inequality.

On the unit circle edit \(W_q\) only in \([-b,b]\) and \([1/q-b,1/q+b]\) in signed displacement, \(0<b<1/q^2\). Write \(\mathcal E_q(b)\) for the supremum of excess of the floor over \(1/q\) among free edits. Then for \(q\ge3\)
\[
 0\le\mathcal E_q(b)\le\frac{(q-2)b}{qZ},\qquad
 \mathcal E_q(b)\le\frac{C_*}{q(q-C_*)}\quad\text{in (1)'s ranges}. \tag{22}
\]
At two the excess is zero by orientation. The global estimate follows by sampling. For the first one take the support and its positive balls, using endpoints of positive path integrals. Almost all rows of each ball send almost all exits into the next by integration of one extra step. Lift the \(i\)-ball, \(1\le i\le q-2\), about the root. No endpoint lies essentially below \(-b\), since a larger retreat at most \(ib<1/q-b\) has a compulsory closing arc. Its span plus maximum absolute step is at most \((i+1)(1/q+b)+b<1\), so internal steps have literal lifted differences. Complete forward pairs farther than \(b\). On a short return each positive step would be at most \((q-1)b\), already compulsory if above \(b\). This proves freeness of the completion by restriction of the cycle integrals. The internal floor is therefore at most \(b/Z\). Each intervening shell adds at least the global floor minus \(b/Z\). The first row and the incoming support of the root have combined average at least twice the floor, and the incoming support misses the \((q-1)\)-ball by the cycle tests. Summation gives (22).


## 8. Two constructive laws at every cutoff

These are finite tests. They depend on incidence alone. Given a passing law \(p\), the homogeneous conclusion is \(\min Mx\le x(V)\) for all \(x\ge0\). Every test is finite, allowing enumeration of partitions or cycles. No tolerance or external price parameter enters either rule.

### 8.1. Last slots before a return (law P)

Use a singleton as a leaf with its point law. Otherwise partition into at least two modules, permitting singletons. A module has identical incidence to and from each fixed outsider. Thus between two parts the joins are complete or empty. Require a strong quotient with a feedback vertex \(o\). It is free through \(q\) by complete joins. Use the topological selection in §6.2, \(v_0,\ldots,v_{h_*-1}\). Only the selected children need to pass recursively. Give each its own law scaled by \(1/h_*\), zero elsewhere. The test succeeds if such a finite selection exists.

For any target, at most one selected exterior slot sends to it because the next layers are disjoint, including the layer of the first return. The internal column costs at most \(1/h_*\) by induction. Thus the total is at most \((q+1)/h_*\le1\). The same construction works with perforated joins under an explicitly supplied free feedback quotient and passing selected child laws. For comparisons P uses the module rule.

At positive equality all columns must bind since every target has positive price and the tested average is at most one. Thus \(h_*=q+1\), no slot is unselected and all successive joins must be present. The quotient is the directed \((q+1)\)-cycle, and this argument recurses on the binding child columns. For the price itself write \(y_i\) for the slot probabilities. A passing child gives a row of score at most \(y_i+qy_{i+1}\) in the whole graph, so each expression is at least one and their sum forces equality. Subtracting the constant solution gives a cyclic recurrence with ratio \(-1/q\), forcing \(y_i=1/(q+1)\). Each conditional price must then give child equality. Conversely these conditions suffice by substitution, with the point price at every leaf. This is an exact recursive equality description, including at two.

### 8.2. Averaging tight returns with the fewest exits (law R)

Enumerate the simple directed cycles of length \(q+1\), counted up to rotation, and require at least one. Keep all those minimizing \(\sum_{v\in C}|O_v|\). Each such cycle has no chord, since the chord and a reverse segment would close too early. Thus this choice minimizes the total number of exits from the cycle. Let \(N\) be the number kept, \(n_y\) the number containing \(y\), and \(a_C(y)\) the number of arcs from \(C\) to \(y\). Use the compensation test
\[
        \sum_{C\not\ni y}q(a_C(y)-1)\le N-n_y\qquad(\text{each }y).
                                                                    \tag{23}
\]
Return \(p_y=n_y/((q+1)N)\). Indeed a cycle containing the target spends \(q+1\) in units of the common denominator and an omitting cycle spends \(q a_C(y)\). This proves the column bound precisely. Excess reception from one cycle may be paid by missing reception from others.

At a positive price \(w\), equality is equivalent to equality in every (23), unit row scores on the cycle union, and scores at least one on its complement. Necessity follows by equality in both pairings, and sufficiency follows directly. For a finite decision description put \(T=\{y:n_y>0\}\), \(J=V\setminus T\). The column equalities require \(q\mid(N-n_y)\) for every \(y\). After checking (23) with equality, take arbitrary \(w_J>0\) and form
\[
            w_T=M_{TT}^{-1}(\mathbf1-M_{TJ}w_J).
\]
The inverse exists since the integer determinant is 1 modulo \(q\). Keep precisely positive solutions satisfying \(M_{JT}w_T+M_{JJ}w_J\ge\mathbf1\). Their total is automatically one by pairing with \(p\). This also handles the empty complement. In particular if \(q\nmid N\), every column must be on the union and the positive candidate is unique.

For a strict example of compensation take two disjoint \((q+1)\)-cycles. From two consecutive points on each send to a common extra vertex of that cycle. From that vertex run a directed path of length \(q+2\) to a fixed point of the other cycle, using separate new interiors. No crossing return can have length \(q+1\) or less. The two cycles tie and each fails as a sole law at its own extra vertex. The other cycle contributes zero there, so (23) passes everywhere. This also gives a strong example with no feedback vertex. The two laws use different features of the return argument, the topological last row and the distribution of exits across minimum returns.

### 8.3. What comparisons with strip signs mean

Use the finite-to-strip convention of 110 §8. Embed a positive price \(w\) by the canonical lift as a child in equal slots of number \(m=qd+1\), at any scale \(1/m<b\). In a slot let \(u\) be relative position, \(f(u)=(Mw)_i/q\) in child cell \(i\), \(c=\min f,\ a=1/q\). The changes \(z,j\) are the integrals in the zero and jump strips minus the old mass \(b\) in each. Restore the old zero strip to define the auxiliary positive kernel. Its incoming excess is \(j^-\), and the gap between its first right endpoint and actual row length is \(g\), taken zero at two. In these units
\[
 mz=f-1+u,\quad mj=1-u-a,\quad mj^-=u-a,\quad g=0 .
\]
The auxiliary \(i\)-ball ends at the end \(H_i\) of the slot \(id\) ahead and contains that full slot. The infimum of \(z(v)+H_i-v\) on the ball is \(c/m\), since earlier slots cost at least one extra slot unit. The left upper limit of \(z\) at \(H_i\) is minimized by placing a minimum cell last, giving the same value. These assertions follow by comparing the old within-slot row \(1-u\) with \(f\) and the \(d\) full exterior slots.

Consequently the optimized 105 (4.7) sign and the **averaged** 110 (19) sign on this convention are both
\[
                     2w^\top Mw+(q-2)\min Mw\le q                \tag{24}
\]
at every price (continuity allows zero prices). Indeed in slot units the right side before testing the sign is \(2\int f-1+(q-2)c\). The **pointwise** 110 (18) sufficient sign takes the essential infimum of \(z-j^-+\sum_i C_i-g\). In slot units this is \((q-1)(c-a)\), so on these inputs the sign is exactly passage itself. No sound law can succeed while this pointwise test fails. At two even (24) holds on every free graph because \(w^\top(I+2A)w\le1\) by counting unordered pairs. On arbitrary strip inputs at two the mean diagonal gain is nonpositive by orientation, and the endpoint sum is empty. Thus the requested strict two-way comparison with all versions at every cutoff is logically impossible.

For either law there is also a scale-independent strip identity. Use its probabilities within each slot, spreading the chosen child cell uniformly and sampling slots uniformly. At this law \(\pi\),
\(qm\int(z+j)\,d\pi=p^\top Mw-1\le0\).
It tests both profiles at the same point. The comparison concerns the indicated signs, independently of the additional selected-row construction in 110 §7.2.

### 8.4. Infinite strong prime separations

The uniform test is \(M^\top\mathbf1\le n\mathbf1\). Test A of 98 requires a circular order with all positive walks through \(q-1\) steps advancing less than a turn and with the farthest-successor map a permutation. Test B requires a strictly positive law \(\nu\) with
\(\sum_x\nu_x V(x,y)\ge(q-1)\nu(I_y)\) for every column \(y\), where \(I_y\) is its predecessor set. The positions \(V(x,y)\) count \(y\to x\) or distances \(2\le i=\operatorname{dist}(x,y)\le q,\ 2\le j=\operatorname{dist}(y,x),\ i+j\le q+2\). They avoid the diagonal and outgoing row, so this gives \(M^\top\nu\le\mathbf1\).

| Family | P | R | Uniform | A | B | (24) | Pointwise slot sign |
|---|---|---|---|---|---|---|---|
| Long paths returning to a cycle | yes | yes | no | no | no | no for \(q>2\) | yes |
| Deleted unit step | no | no | yes | yes | yes | yes | yes |

**Long paths.** Start with the directed cycle \(0,1,\ldots,q,0\). Add two paths from 0 with respectively \(L,L+1\) new vertices, \(L\ge q+2\). Every nonfinal path vertex also sends to core labels 1 and 2. Each final one sends to the entire core. These are all arcs. The graph is strong, and off 0 it is acyclic. Every excursion through a nonfinal vertex at depth \(t\) returns to label at most \(2\le t+1\), and paths reaching the ends are already long. This proves freeness. The only \((q+1)\)-cycles are the original one and the two replacing label 1 by a first path vertex. The latter increase the exit count by two. R selects just the original cycle, whose law works since each outsider receives at most one core arc. P works by the feedback vertex 0.

The first path vertices have sole predecessor 0, excluding A. At the uniform core price the scores equal one on the core and exceed one everywhere else, since \(2q>q+1\). Thus any passing dual vanishes off the core, excluding both B and the uniform law. For \(q>2\) place probability \(e=1/8\) on one final vertex and the rest uniformly on the core. Then \(\min Mw=1-e\) and \(w^\top Mw=(1-e)^2+e^2+qe(1-e)\). The excess in (24) is \((q-2)e(1-2e)>0\). Mixing in \(1/(200q)\) of the full uniform law preserves strictness, since the left side retains at least the square of the retained fraction times its old value.

A directed cycle is prime, since an entering outsider has only one successor. Thus a module meeting the core twice includes it all. This forces every nonfinal path vertex by its proper nonempty set of core successors, then each final vertex by its mixed incoming incidences. A module meeting just one core point and some path vertices would have to use core point 1 and only first path vertices by comparing core predecessors outside the module. The second vertex on either represented path distinguishes its first vertex from 1. For a pure path module any member of depth at least two forces its predecessor into the module, since this predecessor sees just one path target. Descending gives a first vertex, and 0 then excludes all later members. Two first vertices are distinguished by the next path vertex. This proves primality. Indegrees and outdegrees both vary, and a first path vertex has different in- and outdegrees. This excludes normality by the diagonals of \(AA^\top,A^\top A\).

**Deleted unit step.** For \(D\ge3\) use \(n=(q+1)D+1\) vertices, cyclic steps \(1,\ldots,D\), deleting \(0\to1\). Advance gives freeness through \(q+1\), so R fails. Step \(D\) alone is strong by coprimality. Every vertex can be avoided by a cycle, since starting one point past it one may advance \(n-2\) by steps 2 and 3 then close by step 2. The graph is prime. In a strong graph every proper module has an entering outsider, so it lies in a window of \(D\) labels. For two members \(r,r+j\) in that window, \(0<j<D\), the outsider \(r-D\) sees just the former. Hence P fails as well. Degrees vary on both sides, with unequal degrees at 0.

The uniform law passes by the indegree bound \(D\). The farthest map adds \(D\) and the advance condition gives A. Offsets \(D+1,\ldots,qD\) have forward and reverse distances \(\lceil t/D\rceil,\lceil(n-t)/D\rceil\) with sum \(q+2\). The advance bound is attained by maximal steps and possibly one smaller step. If it is one, it can be placed at two different tails to avoid the deletion. The \((q-1)D\) middle positions per column prove B at the uniform law.

Finally for the intact graph put \(f(i)=i+D,\ s_i=(Mw)_i\). The incoming set, the point \(i\), and outgoing sets of \(i,fi,\ldots,f^{q-2}i\) are disjoint. Multiply their mass bound by \(qw_i\) and sum. Equality of the weighted incoming and outgoing totals and the permutation identity \(\sum_i(w_i^2-w_iw_{f^ji})=\frac12\sum_i(w_i-w_{f^ji})^2\) give
\[
 q\ge2w^\top Mw+\sum_{j=1}^{q-2}\sum_i w_i s_{f^ji}
                 +\tfrac12\sum_{j=1}^{q-2}\sum_i(w_i-w_{f^ji})^2 .
\]
This proves (24), preserved by deletion. Both families are infinite at each fixed cutoff.


## 9. Replay and closure scorecard

Run from the project root.

~~~sh
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg111_breaking_quarter_barrier_and_global_stability_strike23_allq/verify_astra_datg111.py
~~~

The final timed run exited 0 with no warnings, **8.44 seconds** wall time and **45,660 KiB** maximum resident memory. No bytecode cache was present in the output directory. The verifier uses integers and rational arithmetic with only Fraction and gcd imported. It reads no data and uses no network or solver. It recorded **97,726 successful checks**. The analytic envelope checks extend to every \(q\) in their respective ranges by §5. The following are additional finite controls.

| Control | Scope |
|---|---|
| Shifted shells | 224 comparisons in \(I(2q+1,2)[C_{q+1}]\) for \(10\le q\le42\). Drop the internal first step at the first root, shift the second root by one slot and check that the old terminal slot sends into the new shell. The script also checks the earlier coverage and the exact first-step price. These examples test the geometry without assuming the small-budget hypothesis. |
| Contraction | 171 simultaneous groupings in two pools, checking positive floors and absence of short cycles on the resulting graphs. |
| Ordered line | All 17,096 sinkless oriented graph and cutoff pairs on at most five labeled points in the applicable free range. The script checks the sharp inequality on these inputs and the actual fold for \(q\ge3\). Eight additional ordered bodies force one or two successive nonempty loss sets, so the recursive check exercises genuine folds. |
| Branching | 57 cyclic layer models with different missing permutations, checking three roots and the intermediate codegree sums. |
| Stability and scalar bounds | 399 cutoffs for tower identities, child gaps and strip endpoints, 128 multiplicities for the rational extremal profile and 128 line indices for denominator comparisons. The line samples check the algebra on admissible parameter choices, without computing the unknown extrema \(\alpha_s\). |
| Separations | 126 strong prime graphs for \(2\le q\le22\), plus 21 compensated pairs. The checks include distances, degree irregularity, nonnormality, feedback orders, tight cycles, signed price witnesses and column inequalities. Primality is checked by closing each pair under outsiders distinguishing two current members. A pair already known to force the entire graph terminates a closure early. |

| Objective | Status |
|---|---|
| Additive loss below a quarter | Proved with \(C_*=.2499\) for \(q\ge10^{28}\), with earlier subunit and half-unit cutoffs in (1). The loss tending to zero and unrestricted CH remain open. |
| Stability and induction | Proved for the two quotient classes of §6.2. Section 6.4 rules out the universal additive inheritance alternative even for vanishing slack. General \(o(1/q)\) distance to the closed tower class for \(\eta=o(1)\) remains open. |
| Ordered line and strips | Strict all-\(q\) improvement of 110 (14) wherever that bound applies, with (22) and the sharp branching criterion. The general conjecture (4.2) is neither proved nor refuted here. |
| Weighted tests | Two constructive laws with exact positive equality rules. Two-way separations against uniform, A and B hold at every cutoff. Against the two averaged slot signs they hold for \(q>2\). The exceptions for the pointwise sign and at two are necessary. |
| Verification | Paper arguments with a standalone exact replay. No formal proof claim. |

