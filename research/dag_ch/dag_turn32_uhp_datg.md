# Turn 32 · Direct repayment fails, relay survives, and rigidity of tight laws

**KILLED · Direct repayment at three.** A single debtor fails against two charged successors joined by an arc. Its whole out-neighborhood is a transitive tournament. This happens both with fractional rates and with the finite law \(L=I/3+A\). The two examples pass weighted CH in both orientations on **every** induced set, including the full graph. A relay pays in each case.

**PROVED · Local cuts.** Weak selector cycles can carry debt at unbounded lengths. A sufficiently small sum of margins on just one cycle certifies the entire cut, including all incoming trees, other components and partial links. In particular a zero sum suffices.

**PROVED · Tight laws.** At three, even one cycle of local-sink choices in a balanced tight graph forces the entire graph to be a cyclic interval. At three and four, a positive right probability law and a sink in every out-neighborhood suffice without a left law. A further criterion at three uses common neighborhoods in both orientations. There are new deletion and curvature tests in both first-order branches.

**OPEN · Whole-plane CH.** Neither first-order branch is eliminated. No counterexample to CH, the threshold inequality or unrestricted local-sink relay is claimed. All computations are in the [offline lab](dag_turn32_uhp_datg_lab.py). Equation numbers here are local. T29 refers to [Turn 29](dag_turn29_uhp_datg.md).

## 1. KILLED · The two-head cut, even on a finite right equalizer

At three, let \(A\) be tail-row adjacency of a loopless oriented graph without directed triangles. Links satisfy \(0\le L\le I/3+A\), masses \(w>0\) satisfy \(Lw=\mathbf1\), and \(W=\sum w\). Write
\[
 \beta=(W-2)\mathbf1-L^Tw,\qquad f_{ij}=w_iL_{ij}w_j .
\]
Off-diagonal neighborhoods refer to positive links unless a template is specified. A debtor \(i\) needs \(-w_i\beta_i\). Direct payment from its successors is possible precisely when for every \(Y\subseteq O_i\)
\[
 D(i,Y)=w_i\left(\beta_i+\sum_{k\in O_i\setminus Y}L_{ik}w_k\right)
              +\sum_{j\in Y}w_j(\beta_j)_+\ \ge0.                  \tag{1}
\]
Indeed minimization takes the lesser of link and recipient budget at each successor. A relay can use directed paths with arc capacities \(f_{ij}\), consuming positive budget only at the final recipient. Its cut inequality in these units is
\[
 R(X)=\sum_{i\in X}w_i\big[\beta_i+1-(Lw_X)_i\big]\ge0,           \tag{2}
\]
with \(w_X\) extended by zeros. This is the sum of signed budgets and outward capacity.

For clarity, with fixed masses and template caps \(\widehat L\) admitting the row totals, put \(m_k(S)=w_k\min(1,\sum_{j\in S}\widehat L_{kj}w_j)\). T29 (21) gives the exact minimum of (1) over the whole rate box as
\[
 w_i(W-1)-m_i(\{i\}\cup Y)+
 \max_{J\subseteq Y}\left[(W-2)w(J)-\sum_k m_k(\{i\}\cup J)\right].       \tag{3}
\]
To see this, replace each positive part by the maximum over prices in \([0,1]\) and interchange the bilinear extrema on compact polytopes. Give column \(i\) price one. Row \(i\) gets an additional unit on \(\{i\}\cup Y\) from rewriting the outgoing penalty. Fill each row in decreasing price order. Each upper level set of the original prices and the extra set in row \(i\) attain their caps simultaneously. Integration over levels gives an average of the displayed brackets, with the best bracket attained at binary prices. The lab checks that **both** witnesses below attain (3) for \(Y=\{1,2\}\) with the full template caps.

### A ten-label mechanism

Use the following template on labels \(0,\ldots,9\). The names in order are \(i,a,b,c,z,H,D,T,U,M\). We also use the names for their masses, with \(x=w_i\).

| Tail | Successors |
|---|---|
| \(i\) | \(a,b,c,z\) |
| \(a\) | \(b,c,H\) |
| \(b\) | \(H,D\) |
| \(c\) | \(b,H,D\) |
| \(z\) | \(a,b,c,H\) |
| \(H\) | \(D,T\) |
| \(D\) | \(T,U\) |
| \(T\) | \(i,U,M\) |
| \(U\) | \(i,a,M\) |
| \(M\) | \(i,a,b\) |

The two heads share just \(H\) outside the neighborhood. Both omitted successors hit the charged set. In fact the four successors have transitive order \(z,a,c,b\). Use
\[
 w=(135,351,414,21,69,348,414,370,392,360)/900 .
\]
Start at \(I/3+A\) and set
\[
 L_{cD}=131/414,\quad L_{zH}=91/348,\quad
 L_{TM}=749/1080,\quad L_{UM}=85/108,\quad L_{MM}=0.
\]
Then \(Lw=\mathbf1,\ W=479/150\). Only \(i\) owes. The first three margins are \((-31/300,1/900,0)\) and the uncovered outgoing rate is \(1/10\). Thus
\[
 D(i,\{a,b\})=\frac3{20}\left(-\frac{31}{300}+\frac1{10}\right)
                      +\frac{39}{100}\frac1{900}=-\frac1{15000}.
\]
All other singleton cuts of this debtor pass. The minimum of (2) over all 1,023 nonempty subsets is \(1967/54000\), attained at \(\{c\}\).

**Why the violation persists.** Take \(a=1-x-b-r,\ c=(b-a)/3,\ z=2x/3+r-c\), then set
\[
 H=1-4b/3,\quad D=b,\quad T=1-H/3-D,\quad U=1-D/3-T.
\]
Use \(L_{MM}=r/M\) and solve for the other four modified links by their row equations. All rows now sum to one against these masses. Direct substitution gives
\[
 \beta_b=0,\quad 9\beta_a=b-3x-3r,\quad
 3(\beta_i+c+z)=3x+3r-b .
\]
When \(b>3(x+r)\) the cut is \((a-3x)(b-3x-3r)/9\). The example takes \(r=0,\ x=3/20,\ b=23/50,\ M=2/5\). All four off-diagonal modifications are strictly interior, so there is a relative open family of failures, including small positive \(r\). The mechanism makes the downstream head neutral while the upstream head has too little mass to cover the residual debt.

### A finite binary counterexample with one two-edge relay

Replace \(H,D\) by directed four-cycles and \(M\) by ten independent labels, in that order within their respective cells. All old joins are complete except for three. Send \(c\) to only the first member of \(D\), \(z\) to only the first member of \(H\), and \(T\) to only the first six members of \(M\). Use the exact finite law \(L=I/3+A\), now on 25 labels. Write \(l=1982945\). The mass numerators over \(l\), with exponents denoting repetitions, are
\[
 (282732,464163,1205007,203505,16026,
   104928^{[4]},290391^{[4]},681477,914280,93129^{[10]}).
\]
Thus \(p=w/3\) solves \((I+3A)p=\mathbf1\). Here \(W=6279756/l>3\). In the same order \(l\beta\) equals
\[
 (-307425,14817,14481,1483110,2025792,
 285261,301287^{[3]},98454,301959^{[3]},505431,166065,
 687066^{[6]},1368543^{[4]}).
\]
There is only one debtor. Both charged heads have **strictly positive** budgets. The unique negative cut of this debtor is
\[
 \boxed{\ D(i,\{a,b\})=
 \frac{282732(-307425+203505+16026)+464163\cdot14817+1205007\cdot14481}{l^2}
 =-\frac{104647374}{786414174605}.\ }                            \tag{4}
\]
Send the whole debt along \(i\to b\to D_2\), where \(D_2\) is the second member of its cell, index 10 starting at zero. In numerator units \(282732\cdot307425\) is smaller than each of \(282732\cdot1205007,\ 1205007\cdot290391,\ 290391\cdot301959\). Thus the relay has enough capacity and budget. Every cut (2) follows, since a cut containing the debtor either contains the recipient or crosses a used arc.

**PROVED · Admissibility for all weights.** The lab checks girth directly and verifies the following integral certificates on the ten-label template. For every nonempty induced set \(S\), for each of \(B_S=I+3A_S\) and \(B_S^T\), it constructs nonzero \(v\ge0\) with \(B_Sv\le(\sum v)\mathbf1\) or the corresponding transposed inequality. Pairing with arbitrary masses gives a row of internal rate at most one third of their total in each direction. Smaller links inherit the result.

For a complete substitution, first apply this property to the occupied cells with their aggregate masses. In the selected cell use it internally and add the uniform contributions of all other cells. This works separately in reverse. An independent cell has the property, as does a four-cycle by summing its four rates on full support, or using a sink on proper support. A short cycle crossing cells projects to a short closed walk. Deleting individual joining arcs preserves all these conclusions. This proves proper CH on **every** induced set of the binary graph without a \(2^{25}\) search. Replacing any of its labels outside \(i,a,b,c,z\) by arbitrary tight cyclic intervals with the cell mass shared uniformly preserves the row equations, these five margins and (4). Consequently the failure persists at unbounded order.

**BARRIER.** This kills the general direct-shipment assertion and even its acyclic-neighborhood singleton version. The one-successor equivalence of [Turn 28, §6](dag_turn28_uhp_datg.md) is unaffected. These tests impose no positivity assumption on a left equalizer.


## 2. PROVED / KILLED · Weak cycles and the whole local cut

Use \(p=w/3,\ P=\sum p,\ Lp=\mathbf1/3\). In this section \(w_i\) is reused for the **margin** as in T29 §7. The goal is \(C(X)=R(X)/9=\sum_{i\in X}p_i w_i\ge0\). Define
\[
 \begin{gathered}
 T_i=O_i\cap X,\quad E_i=O_i\setminus X,\quad
 F_i=V\setminus(\{i\}\cup O_i\cup I_i),\quad D=I/3+A-L,\\
 \delta_i=(Dp)_i,\quad \delta_i^X=(Dp_X)_i,\quad \epsilon_i=(D^Tp)_i,\\
 w_i=P-1/3-(L^Tp)_i-(Lp_X)_i
     =p(F_i)-p(T_i)+\delta_i+\delta_i^X+\epsilon_i .
 \end{gathered}
\]
All incidence uses actual positive off-diagonal support. A local-sink cut allows a choice \(j=\sigma(i)\) in every nonempty \(T_i\) with \(O_j\cap T_i=\varnothing\). Then \(T_j\subseteq F_i\) by triangle exclusion, and
\[
 \begin{split}
 3w_i&=p_i-p_j+3Q_i,\\
 Q_i&=p((F_i\cap X)\setminus O_j)+c_i+\delta_j+\delta_i^X+\epsilon_i,\\
 c_i&=p(E_i)+p(F_i\setminus X)-p(E_j)\ge0 .                        \tag{5}
 \end{split}
\]
Indeed \(E_j\) misses \(I_i\), and subtracting \(p(O_k)=(1-p_k)/3+\delta_k\) at the two labels gives the identity. Rows without a choice have \(T_i=\varnothing\) and are nonnegative.

For any cycle \(C\) of this selector, of length \(l\ge4\), put \(\xi=\sum_C w_i\), \(a=\min_C p_i,\ A_*=\max_C p_i,\ R_*=A_*-a\). The two exact telescopings are
\[
 \xi=\sum_C Q_i\ge0,\qquad
 \sum_C p_iw_i=\tfrac16\sum_C(p_i-p_{\sigma i})^2+\sum_C p_i Q_i
 \ \ge\ 2R_*^2/(3l)+a\xi .                                         \tag{6}
\]
The last inequality uses total variation at least \(2R_*\). Each cycle pays for itself regardless of how weak its rows are.

### KILLED · A positive universal floor, or no debt on weak cycles

On the full cyclic interval \(C_{3d+1}^{1,\ldots,d}\) with \(p_i=1/(3d+1)\), all margins vanish and \(\sigma(i)=i+d\) is a single cycle. A finite example with debt replaces one vertex of a directed four-cycle by two independent labels. With complete joins, \(p=(20,20,47,38,41)/161\) and \(w=(11,11,3,-1,7)/161\). Every row is below \(1/9\). Either choice at the last vertex yields a cycle containing the debtor.

Even **both** weakness conditions \(w_i<1/9,\ 6w_i<p_i\) can hold everywhere with a negative row. This occurs at unbounded period. On the full interval above put \(n=3d+1,\ g=(I+3A)^{-1}e_0,\ p=\mathbf1/n+\theta g\). Trim just \(L_{00}\) by \(\theta/(3p_0)\) from the full matrix, for sufficiently small \(\theta>0\). All masses and diagonal links stay positive and all row equations hold. Let \(S\) shift arguments by \(d\), so \(S^3\) shifts by \(-1\). Subtracting consecutive rows gives
\[
 (3S-2I-S^3)g=(I-S^3)e_0,\qquad
 (I-S)g=\mathbf1/n+e_0-Se_0-3(2I+S)^{-1}e_0 .
\]
For the latter, cancel \(I-S\) on centered vectors and fix the mean. The inverse at position \(-kd\), \(0\le k<n\), applied to \(e_0\) is \((-1/2)^k/[2(1-(-1/2)^n)]\) by a finite geometric sum. Equation (5) gives
\[
 3w/\theta=(I-S)g+2e_0+Se_0 .
\]
At \(-2d\) it is strictly negative, and at its successor \(-d\) strictly positive. All margins tend to zero while the masses tend to \(1/n\). This supplies the two strict weakness tests and an arbitrarily small positive nonterminal head. Still \(C(V)=P(P-1)>0\) since \(\sum g=1/n\).

### A whole-cut theorem from a single cycle

**PROVED.** No hypothesis on \(P\), proper CH or the other components is needed. If any chosen cycle satisfies
\[
 \boxed{\quad \xi\le\min\{a/21,\ 4a/(9l)\},\quad}                    \tag{7}
\]
then \(C(X)\ge0\). If \(A_*\le 4a/3\), the sole bound \(\xi\le a/21\) also suffices. In particular one lossless cycle settles the entire cut.

**Proof.** Suppose the cut is negative. Write \(s=p(X)\). The row equations give
\[
 C(X)=s(P-1)+2\!\sum_{i\in X,j\notin X}p_i L_{ij}p_j
               -\!\sum_{i\notin X,j\in X}p_i L_{ij}p_j
 \ \ge s(s-1)+(s-1/3)(P-s).
\]
Thus \(s<1\). Assume \(\xi\le a/21\). On the cycle itself all gaps at a row are exactly the successors within the cycle of the next row. The forward inclusion failing at even one label would cost at least \(a\) in (5), and the reverse inclusion is automatic.

Here is the elementary cycle fact used below. With the selector permutation matrix \(S\) and the induced adjacency \(A_C\), gap symmetry gives \(A_C^T=SA_CS\), so
\[
 A_C+SA_C+SA_CS=J-I .
\]
In a unitary eigenbasis of \(S\) containing the constant vector, an off-diagonal matrix entry requires \(1+u+uv=0\) for two unit eigenvalues. The three summands then form the three cube roots of unity, giving \(u=v\). Hence \(S\) commutes with \(A_C\). Now \(A_C+SA_C+S^2A_C=J-I\) gives \(l=3d+1\) by summation down any column. In selector order, the binary sequence down the column of the initial vertex has ones at \(3,6,\ldots,3d\) by the three-term recurrence with its sole zero sum at the initial row. Relabeling the selector as step \(d\) gives precisely the ordinary interval order \(0,\ldots,3d\) with steps \(1,\ldots,d\).

For each off-cycle label record its statuses at the cycle rows. Write \(+\) when the row points to it, \(-\) when it points to the row, and a gap otherwise. Put into a set \(D_0\) every internal off-cycle label having a gap not followed in selector order by \(+\), and every exterior label having any gap. Then
\[
 p(D_0)\le\xi .
\]
The internal losses are in the first term of \(Q_i\), and \(\sum_C c_i\) is exactly the total exterior gap mass counted with multiplicity. Call the remaining labels good. A good exterior label has constant sign, since \(-\) followed by \(+\) would close a triangle. A good internal word consists of adjacent tokens “gap, \(+\)” and single \(-\) signs in selector order. Even for a bad internal label its plus positions cannot be consecutive in that order.

We detail the count of plus positions. In ordinary interval order a minus forbids pluses at the next \(d\) sites, as well as its own. The remaining \(2d\) sites split into \(d\) pairs at distance \(d\), so an internal label with a minus has at most \(d\) pluses. If it is good and mixed, write \(U\) for its nonempty plus set. Then \(U-[0,d]\) lies among its pluses and gaps. This set has size at least \(|U|+d\), by growth by at least one per offset until the circle fills, and cannot fill because there is a minus. The good word has just \(|U|\) gaps. Hence \(|U|=d\), and \(U\) is consecutive. Indeed more than one run would already give growth at least two at the first step. Thus the minus sites are \(d+1\) consecutive positions. A good internal label with no minus has alternating gaps and pluses.

Let \(E\) consist of the all-plus good exterior labels and \(B_0\) of the alternating good internal ones. Every exit from \(E\cup B_0\) belongs to \(E\cup B_0\cup D_0\). There is no exit to the cycle. For an off-cycle exit, the target cannot have a minus at any plus position of the source, by triangle exclusion. A good mixed target has only \(d\) two-site tokens, each covering at most one of the \(l/2\) nonconsecutive pluses of an alternating source. The other exclusions follow directly from the signs. If the union has positive mass \(b\), some row spends at most \(b/2\) internally by weighted averaging, orientation and the diagonal cap. Thus \(1/3\le b/2+\xi\). Yet the average cycle row at full template rates is at most \(1/3+\xi/l\) by (5), and at least \(b/2+a/3\) by its diagonal and its exits to the union. This contradicts \(\xi\le a/21\).

In fact **every** internal off-cycle label has at most \(d\) pluses. An exception has no minus and more than \(d\) nonconsecutive pluses, so by the same token argument can send only to \(D_0\), whose mass is too small to support its row. For an exterior label with \(k>0\) pluses there are at least \(d\) gaps and \(k\le2d\). With a minus this follows from the same interval growth and disjointness. Without a minus, \(k>2d\) again leaves only \(D_0\) as possible targets, since good mixed targets have only \(2d\) nonminus sites. For \(k\le2d\) the gap count without a minus is immediate.

The sum of cycle exits to the exterior at full rates is therefore at most twice the exterior gap charge, at most \(2\xi\). With \(m=p(X\setminus C)\), summing cycle rows gives
\[
 l/3\le (l/3)p(C)+dm+2\xi,\qquad m<6\xi ,
\]
where the strict bound uses \(p(C)+m<1\). This already excludes \(\xi=0\).

Each good internal off-cycle label \(z\) hits some \(b\in C\) and all its \(d\) cycle successors. Its unused capacity into \(X\) thus satisfies
\[
 \delta_z^X\ge p_b+p(O_b\cap C)-1/3
              \ge 2a/3-m-\xi\ge a/3 .
\]
For the second step, exits of \(b\) off the cycle lie inside the mass \(m\) or in exterior \(D_0\), since \(E\) is empty. All off-cycle masses inside \(X\) are now below \(a\). Thus (5) bounds a good off-cycle margin below by \(-R_*/3\), a bad one by \(-(a+R_*)/3\), including terminal rows by their nonnegativity. Adding (6) gives
\[
 C(X)\ge 2a\xi/3+2R_*^2/(3l)-2R_*\xi
       \ge 2a\xi/3-(3l/2)\xi^2 .
\]
This proves (7). If \(R_*\le a/3\), the first bound already suffices independently of the period. \(\square\)

**OPEN.** Every selector on a negative cut must avoid (7) on every orbit that cycles. The result does not control large-loss cycles with arbitrary attached trees, or every tree passing through a weak nonterminal head before it reaches a terminal. The binary failure (4) has a relay and cannot decide these questions.

## 3. PROVED · Rigidity of tight laws and a common-neighborhood test

Now \(q\ge3\) is the forbidden cycle cutoff. Put
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad
 U=B^{-1},\quad p=U\mathbf1,\quad\lambda=U^T\mathbf1,\quad
 P=\sum p=\sum\lambda,\quad e=1-P .
\]
The inverse exists since \(B\equiv I\bmod q\). Tight means \(P=1\), specifying positivity separately. Balanced means \(p=\lambda>0\) here. Saturation means every missing arc creates a cycle of length at most \(q\). A directed module is a set with uniform incidence in each direction to every outside vertex. Prime excludes proper nonsingleton modules.

### One cycle already suffices at three

**Theorem.** In a balanced tight graph at three, consider the arcs \(i\to j\) with \(O_i\cap O_j=\varnothing\). If just these arcs contain a directed cycle, the graph is a tight cyclic interval. Thus in every noninterval example this subgraph is acyclic, separately in each orientation. In particular both orientations have a sinkless out-neighborhood for any nontrivial noninterval example.

For each such arc \(O_j\subseteq F_i\), and the three masses of \(O_i,I_i,F_i\) are all \((1-p_i)/3\). Thus \(p_j\ge p_i\). Around a cycle there is equality, \(F_i=O_j\), and all cycle masses are equal. The cycle argument in §2 gives length \(3d+1\) and interval order. For each outside vertex the same exact status word applies with \(X=V\). It either receives from \(d\) consecutive cycle labels and sends to \(d+1\), sends to the whole cycle, or has the alternating profile. The alternating class has no exit from itself by the token argument, yet receives positive traffic. This is impossible since edge weights \(p_i p_j\) have equal incoming and outgoing sums at every label. All remaining outside vertices send strictly more weighted traffic to the cycle than they receive, also impossible. Hence the cycle exhausts the graph. For order greater than one the tight positive law excludes sinks. Choosing one such arc at each vertex would produce a cycle. \(\square\)

### Positive right probability alone at three and four

**Theorem.** Suppose \(Bp=\mathbf1,\ p>0,\ \sum p=1,\ n>1\), and every \(O_i\) has a sink \(j=\sigma i\). For \(q=3,4\) the graph is \(C_{qd+1}^{1,\ldots,d}\). In particular \(\lambda=p\). Here is a common proof, extending the regular argument in [Track A Turn 17, §5](dag_turn17_trackA.md).

Write \(S_j=\sigma^{-1}(j),\ v_j=p(S_j)\). Within the fiber of \(i\) write \(m_i=p(O_i\cap S_j),\ f_i=p(F_i\cap S_j)\). Then
\[
 \sum_i p_i(p_i-p_{\sigma i})=
 \tfrac12\|p-v\|^2-\sum_i p_i(m_i+f_i/2).                         \tag{8}
\]
Indeed the last sum counts unordered distinct pairs in fibers. Let \(R_i\) be the set reachable in one or two steps and \(e_i=p(R_i\setminus(O_i\cup O_j))\). The two indicated outgoing sets are disjoint. Put \(r_i=p(F_i\cap S_j\cap R_i)\). At three use instead \(e_i=p(F_i\setminus O_j)\) and \(r_i=f_i\).

In both cases \(e_i\ge r_i\). When \(m_i>0\), choose \(k\in O_i\cap S_j\) with \(t=p(O_k\cap O_i\cap S_j)\le(m_i-p_k)/2\), by weighted averaging over that set. Then
\[
 q e_i\ge p_i+q m_i-p_k-q t\ge p_i+q m_i/2+(q/2-1)p_k.
\]
In fact exits of \(k\) within the fiber have mass at most \(t+r_i\). Outside the fiber its exits missed by \(i\) cost at most \(e_i-r_i\), since none lie in \(O_j\) by its sink choice. Subtract the row equations. It follows that at three \(3e_i\ge m_i+f_i/2\), strictly for \(m_i+f_i>0\), by also using \(e_i\ge f_i\). At four \(4e_i\ge m_i+r_i\), strictly for \(m_i+r_i>0\).

At three the weighted sum of \(p_i-p_j+3e_i\) vanishes by (5) on the full set and \(P=1\). At four let \(N_i\) be the other labels with neither direction reachable in one or two steps. The two directions cannot both occur. Counting unordered pairs using \(p(R_i)=(2-p_i-p_j)/4+e_i\) gives
\[
 0=\sum_i p_i\big[p_i-p_j+4e_i+2p(N_i)\big].
\]
A fiber gap reached in one direction is paid once by the \(r_i\) terms, and a gap reached in neither direction is paid by the last term. Thus (8) forces singleton fibers and \(v=p\), with all \(e_i=0\) and at four all \(N_i=\varnothing\). The selector is a permutation. At three \(F=SA\) for its row permutation matrix \(S\), so the cycle argument gives a single orbit. Indeed a column outside a cycle would sum to one on each consecutive triple of rows on that cycle, impossible for length \(1\bmod3\).

At four \(T=A+SA\) satisfies \(T+T^T=J-I\). An even orbit gives a nonzero alternating row annihilating \(T\) and of sum zero, impossible by this identity. Two odd orbits are impossible because their cross count is odd but each direction in \(T\) contributes twice an integer. Thus there is one orbit, \(p\) is uniform, and \(n=4d+1\) with degree \(d\).

For completeness index that orbit by step one. Let \(a_i(k)=A_{i,i+k}\), \(b_k\) its average over \(i\), and \(c_k=b_k+b_{-1-k}\). The tournament identity gives \(c_k+c_{k-1}=1-[k=0]\). Its unique cyclic solution has ones at the odd representatives \(1,3,\ldots,4d-1\). Consequently these are the only possible arc offsets. At odd offset \(k\) the identity reads \(a_i(k)+a_{i+k+1}(-1-k)=1\). At even offset \(k+1\) it reads \(a_{i+1}(k)+a_{i+k+1}(-1-k)=1\). Thus the steps are fixed across rows. Write them \(1+2s\) with \(0\le s<2d\). Any two-step sum is in \(T\). Reducing \(2+2(s+t)\) modulo \(4d+1\), it comes from \(SA\) before wrapping and from \(A\) after wrapping. Thus the \(s\)'s are closed under addition modulo \(2d\), so form the subgroup of even residues. Multiplication of the orbit labels by \(d\) sends steps \(1+4k\) to \(d-k\). This finishes the classification. \(\square\)

### A stronger test using common neighborhoods, at three

**PROVED.** Let \(Y\) be saturated and prime with \(p,\lambda>0,\ P=1\). In each orientation use its right law, denoted \(p\) in the following test. For every arc \(i\to j\) require
* if \(U_{ij}=O_i\cap O_j\) is empty, \(p_j\le p_i\),
* otherwise \(U_{ij}\) has a sink \(k\) with \(p_k\le p_i\).

Then \(Y\) is an interval. For regular balanced tight graphs the mass comparisons disappear. Thus a noninterval regular prime needs a sinkless common out-neighborhood on some arc in at least one orientation, in addition to the two individual sinkless neighborhoods already required.

Put \(u=p(U_{ij}),\ E=F_j\setminus I_i,\ D_{ij}=p_j-p_i+3(u-p(E))\). The arc identity is
\[
 \sum_{i\to j}p_i p_jD_{ij}=3\sum_i p_i\big(p(I_i)-p(O_i)\big)^2 . \tag{9}
\]
To check it, \(p(E)=p(F_j)-p(I_i)+p(I_i\cap I_j)\). Common heads and common tails cancel by counting transitive triples. Write \(o_i=p(O_i),\ b_i=p(I_i)\). Since \(p(F_i)=2o_i-b_i\) and \(p_i=1-3o_i\), the remaining sums reduce to the right side. When \(U_{ij}\ne\varnothing\), the exits of the chosen \(k\) are in \((O_j\setminus U_{ij})\cup E\) by triangle exclusion. Thus \(D_{ij}\le p_k-p_i\). The empty case is immediate. Equation (9) forces balance and equality on every arc. In particular, for \(T=O_i\) and \(j\in T\),
\[
 O_k=(O_j\setminus T)\sqcup E,\quad O_k\cap T=F_j\cap T
\]
when \(U_{ij}\ne\varnothing\). In the empty case \(E=\varnothing\) and \(F_j\cap T=\varnothing\). Therefore inside \(T\), selecting \(k\) or holding at \(j\) in the empty case gives the exact equation \(F_T=S A_T\).

We recall why that equation forces \(T\) to be a transitive tournament or a tight interval of transitive tournament cells, as in [Turn 22, Theorem 5](dag_turn22_uhp_datg.md). Vertices in one fiber have identical gap rows and so form a transitive tournament. For an arc \(u\to v\) in a fiber, \(u\) cannot be a selector image. A preimage pointing to \(u\) would be a gap of \(v\) by the sink choice and triangle exclusion, contradicting the equal gap rows. A held preimage is impossible because \(u\) has an exit. Hence by counting, the image consists of the last member of each fiber, and the selector permutes these representatives. Their outgoing rows are gap rows, thus constant on fibers by symmetry. Every join between representatives extends completely, by equal gaps and triangle exclusion along the arcs into the representatives. A held representative gives a singleton quotient by the empty gap row and permutation identity. Otherwise the cycle argument above gives one interval orbit. In either cyclic case each vertex outside a directed cycle of this blowup has nonuniform incidence to that cycle. Indeed the visited cells wind around the circle with forward advances at most the interval width. A vertex sees both a predecessor and a successor among the visited cells, including when its own cell is visited, by taking the nearest distinct visited cells on the two sides.

Suppose some \(T\) is sinkless. Choose the root \(i\) of greatest \(p_i\) among such roots in **both** orientations. The representatives form a cycle \(C\). On each selection step \(j\to k\) in \(T\), \(O_j\setminus T\subseteq O_k\setminus T\). Consequently every representative has the same exterior successor set \(E_0\), and all other vertices of \(T\) send outside only to \(E_0\). This set is nonempty since the graph is strong. Indeed balance makes every positive traffic component closed, and a proper closed component is impossible here by saturation between disconnected components.

Every outside vertex has uniform incidence to \(C\). Only incoming arcs need proof. If \(y\to c\) for some \(c\in C\), then \(y\notin E_0\). A two-step return from any representative to \(y\) cannot pass through \(T\) by the exterior containment. A return through \(E_0\) would work from \(c\) too. Hence saturation forces \(y\) to hit all representatives.

For \(z\in E_0\), the reverse neighborhood \(I_z\) contains \(C\). It too has the proved cell structure, so it is cyclic and sinkless in reverse. No member outside \(T\) can belong to \(I_z\), by uniform incidence to \(C\). Thus \(I_z\subseteq T\). By maximality \(p_z\le p_i\), and \(p(I_z)=(1-p_z)/3\ge p(T)\). Equality forces \(I_z=T\). All vertices in \(T\) now have exactly the same exterior exits. Any outside vertex hitting one hits all by the same saturation argument. This makes \(T\) a proper nonsingleton module, a contradiction. Therefore every out-neighborhood has a sink and the preceding theorem applies. \(\square\)


## 4. PROVED / OPEN · The two tight boundaries at every cutoff

Set \(h=q-2,\ \alpha=(q-1)/h\), and
\[
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx .
\]
Validity means \(V(x;b)\ge b^2\) for \(x,b\ge0\). Write \(n_V,n_{\rm CH}\) for the least orders of a threshold failure and of a weighted witness \(Kx>0,\ x\ge0\), respectively. At a pure weighted minimum, translating a strict vector along a kernel direction or an inverse column with a negative entry until a weight first vanishes contradicts minimality. Thus \(H=K^{-1}\ge0\). Its off-diagonal entries are positive by \(\operatorname{adj}K\equiv(1-n)I+J\bmod q\). Rank-one inversion gives \(p=eH\mathbf1>0,\ e=(1+\mathbf1^TH\mathbf1)^{-1}>0\), and \(V(p;1)-1=-e(1+qP/h)<0\). Hence \(n_V\le n_{\rm CH}\).

At a positive tight right law, \(V(p;1)=1\) and the gradient equals \(-2\alpha K^Tp\), using \(qF=h(J-I)-K-K^T\). All residuals equal \(p_i>0\). If \(p\ne\lambda\) a small step along the negative gradient gives a strict violation with no inactive residuals. In particular, validity implies balance. More generally if \(z>0,\ \sum z=1,\ Bz\ge\mathbf1\) with any strict entry, then \(V(z;1)\le(q-2z^TBz)/h<1\).

### Zero diagonal at equal finite orders

If \(H_{jj}=0\) with \(n_V=n_{\rm CH}<\infty\), normalize \(He_j\) to have sum one. On \(Y=D-j\) this gives a positive right law \(\nu\), hence a balanced law by validity. Its extension by zero has \(K^T\nu\) supported on \(j\), with positive coefficient by multiplying by \(H^T\). Thus the old successor and predecessor sets \(O,I\) of \(j\) are disjoint with
\[
 a=q\nu(I)-1>0,\quad b=q\nu(O)-1>0 ,
\]
and no path of length \(1,\ldots,h\) goes from \(O\) to \(I\). Such a pair is called heavy and separated. A safe extra arc in \(Y\) would give the strict weak-witness contradiction just proved. In particular \(Y\) is saturated.

Here are details of the smaller-order argument for primeness, to specify precisely where extension by another vertex is legitimate. On a balanced graph of order at most \(n_V-2\) with law \(v\), take any disjoint separated pair \(S,T\), with \(qv(S)\ge1\). Add \(T\to z\to S\) with mass \(\epsilon\). The new residual at threshold one vanishes. The right derivative of the excess at zero is \(-2[(qv(S)-1)+(q-1)(qv(T)-1)]/h\). Hence
\[
 v(S)+(q-1)v(T)\le1 .                                             \tag{10}
\]
This need not be used on \(Y\) itself. For a proper nonsingleton directed module \(M\) of \(Y\), the constant internal right score must equal its mass \(m\). A larger score violates smaller CH, a smaller one gives a strict weak witness on contraction. The analogous left law follows by balance. The normalized module and quotient are balanced of orders at most \(n_V-2\). If at most one side touches \(M\), assign the contracted label to that side when touched and use (10). Otherwise write
\[
 u=\nu(O\cap M)/m,\quad v=\nu(I\cap M)/m,\quad
 x=(1/q-\nu(O\setminus M))/m,\quad y=(1/q-\nu(I\setminus M))/m .
\]
Assign the contracted label successively to the two sides. Separation persists by lifting paths through the module, starting or ending at a touched vertex as appropriate. Applying (10) in the respective orientations yields \(x+(q-1)y\ge1,\ (q-1)x+y\ge1\). But \(x<u,\ y<v\). If \(u\) or \(v\) reaches \(1/q\), apply the corresponding (10) inside the module. Otherwise both expressions are already too small. This proves primeness.

Intervals cannot contain the heavy pair. In ordinary cyclic order the target must miss \(O+[0,hd]\), of size at least \(\min(n,|O|+hd)\). Both sets would need at least \(d+1\) members in an interval of order \(qd+1\). Thus all of §3's applicable interval criteria exclude the zero diagonal.

### A simultaneous deletion test moving all old coordinates

T29 (19) only erased one old weight before moving \(j\). Instead let
\[
 U_Y=B_Y^{-1},\quad u=qU_Y\mathbf1_I,\quad
 c=q\,u(O),\quad L=\max_i u_i/\nu_i,\quad
 \zeta=c-1-a-bL .
\]
Then \(L>1+a\) since \(\sum u=1+a\) and \(u\) cannot be proportional to \(\nu\). Give \(j\) weight one and the old labels \(z=L\nu-u\). Let \(m\) be the number of positive weights including \(j\). The old closed scores are all \(L\), total weight is \(L-a\), the old \(K\)-scores are \(a\) and the new \(K\)-score is \(-\zeta\). Necessarily \(\zeta>0\), since otherwise multiplying by \(H\) forces a positive weight even at an erased old coordinate. At threshold \(L\) the old residuals are \(z\) and the new residual is \(1+a+\zeta\). In particular \(\zeta\le L-1-a\).

Set \(r=(z,1+a+\zeta)\) restricted to the \(m\) surviving labels and \(t=\zeta/(m-1)\). Then
\[
 \boxed{\begin{aligned}
 2(q-1)a(L-1-a)+h\sum_{i=1}^m(t-r_i)_+^2
 \le 2(q-1+ha)\zeta+h(1-1/(m-1))\zeta^2 .
 \end{aligned}}                                                    \tag{11}
\]
In fact the ordinary excess at \(L\), multiplied by \(h\), is
\(-2(q-1)a(L-1-a)+2(q-1+ha)\zeta+h\zeta^2\). This follows by expanding the squares using \(qF=h(J-I)-K-K^T\). The sum of surviving residuals is \(L+\zeta\). Lowering the threshold by \(t\) minimizes the ordinary excess, gaining \(\zeta^2/(m-1)\) before the factor \(h\). This threshold is nonnegative because every residual is at most \(L\). Clipping gains exactly the additional displayed sum. Validity on smaller order proves (11).

In the reverse calculation interchange \(a,b\), use \(u'=qU_Y^T\mathbf1_O\) and \(L'=\max u'_i/\nu_i\). The same number \(c=q\,u'(I)\) must satisfy **both** tests, even if the maximizing labels differ. In particular
\[
 \max(1+a+bL,\ 1+b+aL')<c\le\min((1+b)L,(1+a)L').
\]
This is a graph-only obstruction in addition to T29 (19). **OPEN.** I have no contradiction in this remaining region.

### An unbalanced law at the earlier threshold order

Suppose \(n_V<n_{\rm CH}\) and \(P=1,\ p,\lambda>0,\ p\ne\lambda\). The failure from the gradient occurs in both directions. A positive probability \(z\) with \(Kz\ge0\) must satisfy equality at this order. Indeed weighted CH supplies a nonnegative probability \(\eta\) with \(K^T\eta\le0\) by linear separation. Pairing gives \(B^T\eta=\mathbf1\), hence \(\eta>0\) since each coordinate reduces to one modulo \(q\). Pair again. This excludes any safe additional arc, proving saturation.

**PROVED · The prime and expansion requirements transfer.** If a proper directed module of mass \(m\) has constant internal right score different from \(m\), the same internal or contracted smaller-order contradiction applies. Apply this separately to the reverse law. Both quotient and normalized internal laws must therefore be balanced by smaller-order validity, and uniqueness on those two graphs forces \(p=\lambda\). Thus the unbalanced graph itself is prime. The proof uses validity at smaller orders, which is stronger than testing just the two collections of vertex deletions at prescribed weights.

For either this graph with right law \(p\), or the preceding \(Y\) with law \(p=\nu\), every \(1<|S|<n\) in the respective graph satisfies
\[
 p(S)+q p(O(S)\setminus S)>1 .                                    \tag{12}
\]
Internal scores are at least \(1-qp(O(S)\setminus S)\). Equality in the weak bound forces exact internal equality by smaller validity, hence identical exterior exits. Every outside vertex hitting one member must hit all. Otherwise a blocking return of length at most \(q-1\) from a missed member can be shortened or matched from a hit member by starting with its first exterior step. This creates a forbidden closed walk. Thus equality would give a module. The reverse uses its own right law \(\lambda\).

Every proper undirected module is independent in both settings. Indeed for its members write \(U_i\) for their exterior successors. An internal arc \(i\to j\) requires \(U_j\subseteq U_i\) by triangle exclusion. Strict containment in that direction forces the arc. An internal blocking path back would contradict monotonicity, and the first exterior step on a blocking path could be taken from \(i\) itself. Equal-profile classes are therefore directed modules, since incomparable classes have no arcs. Primeness makes the profiles distinct. An internal arc would now lead along strict inclusions to a last arc \(i\to k\) at an internal sink. But
\(p_i+qp(O_i\cap M)=1-qp(U_i)\le1-qp(U_k)=p_k\)
is impossible. At \(q\ge4\) distinct incomparable profiles yield opposite length-two paths and a four-cycle, excluding even independent nonsingleton modules.


## 5. PROVED · Singular curvature and a clipped test for the packing branch

Here \(n\) is the full graph order. Write \(v=A^T\mathbf1,\ \Pi=I-J/n\), and
\[
 L=(q/h)F+q^2 A^TA,\quad L_0=L-q^2vv^T/(n-1),\quad
 G_*=\begin{pmatrix}L&-qv\\-qv^T&n-1\end{pmatrix}.
\]
These matrices concern the ordinary square before clipping. At a first failure minimize at threshold one. Capping coordinates at \(1/q\) preserves every affected zero residual and cannot increase gap cost, ensuring attainment. Every minimizer is positive by deletion. With
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad
 X=\sum x,\quad \delta=1-\sum y_i>0
\]
stationarity gives \(Fx=hA^Ty\) and \(V(x;1)=\sum y_i\) by pairing with \(x\).

For signed \(z,t\) flip signs so \(t\ge0\). Let \(\rho=\max_k(-z_k/x_k)_+\). If \(z+\rho x\) has a zero, use deletion validity there at threshold \(t+\rho\). Upper bound the residual squares by ordinary squares with added slack \(\rho s\). Cancellation by stationarity yields
\[
 (z,t)^TG_*(z,t)\ge\delta(\rho^2+2\rho t).
\]
At \(t=0\) choose the sign giving \(\rho>0\) when \(z\ne0\). Thus \(L\succ0\). Minimizing over \(t\) gives \(L_0\) PSD on each coordinate hyperplane and strictly positive on mixed-sign vectors. Put \(a_0=qL^{-1}v,\ S=n-1-qv^Ta_0\). For \(S<0\) the test forces \(a_0>0\). Minimizing with \(z_i=0,t=1\) gives \(S+(a_0)_i^2/(L^{-1})_{ii}\ge0\). The block inverse formula and Cauchy then give \(G_*^{-1}\le0\) entrywise. The all-positive-residual perturbations of §4 imply \(S<0\) in **both** orientations at the unbalanced endpoint, independently of any slacks at the actual minima.

### A finite replacement for the singular inverse at \(P=1\)

Let \(r=p-\lambda,\ Z=U-p\lambda^T,\ \bar\lambda=\lambda-\mathbf1/n\) and work on \(\mathbf1^\perp\). Define
\[
 W=\Pi-\frac{n}{n-1}\bar\lambda\bar\lambda^T-\alpha(Z+Z^T),\qquad
 z_k=Z[k,:]^T/p_k,\qquad T=Z^T\operatorname{diag}(1/p_i)Z .
\]
Then \(W,T\succ0\) on this space. For each \(k\) the following two tests are equivalent and necessary.
\[
 \begin{split}
 W+\alpha(r z_k^T+z_k r^T)&\succeq0,\\
 \alpha\big(\sqrt{r^TW^{-1}r}\sqrt{z_k^TW^{-1}z_k}
                     -r^TW^{-1}z_k\big)&\le1.                         \tag{13}
 \end{split}
\]
Indeed \(Z\) maps the centered space bijectively to itself since \(ZB\Pi=\Pi\). For centered \(d\) put \(w=Zd-tp\), so \(Kw=d-\mathbf1\lambda^Td\). Expanding
\[
 w^TL_0w=\|Kw\|^2-(\mathbf1^TKw)^2/(n-1)-2\alpha w^TKw
         =d^TWd+2\alpha t\,r^Td
\]
proves strict positivity at \(t=0,\ d\ne0\), and the first test at \(t=z_k^Td\) by erasing coordinate \(k\). The second follows by conjugating by \(W^{-1/2}\) and taking the least eigenvalue of the symmetric rank-two update. Independently impose (13) with \(p,\lambda\) interchanged, \(Z\) transposed and \(r\) negated.

A compact consequence with a degree-only right side is
\[
 \boxed{\quad \alpha^2 r^TW^{-1}r\le
 \frac{q^2}{(n-2)^2}\sum_i p_i d_i^-\left(1-\frac{d_i^-}{n-1}\right).\quad} \tag{14}
\]
The transpose has \(\lambda_i,d_i^+\) on the right and its own \(W\). To prove this, move the inner product in (13) to the right, square and average with weights \(p_k\). The mean of \(z_k\) vanishes, its second moment is \(T\). With \(u=W^{-1/2}r,\ D=W^{-1/2}TW^{-1/2}\) this gives
\[
 \alpha^2(\|u\|^2\operatorname{tr}D-u^TDu)\le1.
\]
For nonzero \(u\) the trace on its orthogonal complement is at least \((n-2)^2/\operatorname{tr}(D^{-1})\), by Cauchy on an orthonormal basis of the complement. Finally
\[
 T^{-1}=\Pi B(\operatorname{diag}p-pp^T)B^T\Pi,\quad
 \operatorname{tr}(D^{-1})=\operatorname{tr}\big((\operatorname{diag}p-pp^T)L_0\big).
\]
The inverse follows from \(ZB\Pi=\Pi,\ Bp=\mathbf1\). The trace follows from the centered identity at \(t=0\). Use \(p^TL_0p=0\) and the diagonal of \(L_0\) to obtain (14). Unlike taking a limit of a bound containing \(1/e\), this retains the transverse cost of an actual imbalance.

### An obstruction for all inactive faces when \(P\ne1\)

Assume \(n_V<n_{\rm CH}\). The polytopes
\[
 {\cal P}=\{w\ge0:\sum w=1,\ Bw\le\mathbf1\},\quad
 {\cal Q}=\{\eta\ge0:\sum\eta=1,\ B^T\eta\le\mathbf1\}
\]
are nonempty by separation. As in T29, \(P<1\) forces \(p\) mixed-sign, since \(Kp=e\mathbf1\) and \(Bp=\mathbf1\). Testing \(p\) in \(L_0\) gives
\[
 0<(P-1)\big[(qP+h)/h-(P-1)/(n-1)\big],
\]
hence \(P<-hn/[q(n-1)-h]\) in that case. At \(P=1\) the same test and reduction modulo \(q\) give \(p>0\), and the packing argument gives \(\lambda>0\). The polytopes then reduce to \(p,\lambda\) by pairing. A common packing is impossible by the separator below.

For \(P\ne1\) write \(H=K^{-1},\ M=I-J/(n-1)-\alpha(H+H^T)\), so \(L_0=K^TMK\). The following sign fact will also be used for the clipped objective. If \(z\ge0,\ Kz=-d\le0,\ Z_0=\sum z\), then for **every** \(b\ge0\),
\[
 V(z;b)-b^2=\|(z+d+(b-Z_0)\mathbf1)_+\|^2-\|z\|^2
           +2z^Td/h+Z_0^2-b^2\ \ge0 .                              \tag{15}
\]
Drop \(d\). For \(b\ge Z_0\) expand the ordinary square. For \(b<Z_0\), \(u\mapsto u^2-(u-Z_0+b)_+^2\) is convex on the nonnegative half-line, vanishes at zero and therefore is superadditive. Sum it at the coordinates of \(z\). For \(Kz\ge0\) and \(z>0\) use the weak-witness argument of §4. Thus every **positive violating input**, stationary or otherwise, has mixed \(Kz\).

For reference \(M\) is strictly copositive here. To see it, \(d\ge0,\ d\ne0\) and \(z=Hd\) of mixed signs give positivity by the hyperplane argument. Positive \(z\) is impossible, and nonnegative \(z\) of proper support forces \(d=0\) there by the weak-witness argument on that support. Singleton support would be a sink. Thus the support of \(d\) has size at most \(n-2\), giving strictness. If \(z\le0\), let \(m_0,M_0\) be the minimum and maximum of \(d\). Then \(-d^Tz\ge m_0M_0\) since \(M_0\le-\sum z_i\), and \(\|d\|^2-(\sum d)^2/(n-1)\ge-2m_0M_0\) by Cauchy off a minimum. For \(m_0=0\) equality requires \(d\) positive constant except at a single zero supporting \(z\), making that label a source. A sink supplies the threshold square by itself, and deleting a source can only lower the objective. Both are impossible.

Set \(f=Kx,\ u=x+hy\). Stationarity gives
\[
 \begin{gathered}
 K^Tu+(q-1)f=h(\delta\mathbf1+s),\\
 -\eta^Tf=x^T(\mathbf1-B^T\eta),\qquad
 (q-1)w^Tf=h(\delta+w^Ts)+u^T(\mathbf1-Bw) .                        \tag{16}
 \end{gathered}
\]
These follow by inserting \(qAx=\mathbf1-y+s\) and \(Fx=hA^Ty\). They hold for **all** pairs of packings, including at \(P=1\). Off that endpoint put \(D_s=\delta+\sum s_i\). Then
\[
 Mf=s-H^T(\delta\mathbf1+s)-D_s\mathbf1/(n-1),\qquad
 f^TMf=\|s\|^2-\delta-D_s^2/(n-1).                                \tag{17}
\]
For the second identity the ordinary cost at \(x\) exceeds the clipped cost by \(\|s\|^2\), and optimization of the scalar threshold saves \(D_s^2/(n-1)\). Thus the sign of the stationary ordinary form by itself can lose the obstruction.

**PROVED · An entire family of price corrections.** Choose any nonzero \(d\) of one sign such that \(f+d\) is of one sign, allowing either direction and zero coordinates. Examples include \(d=f_-\), \(d=-f_+\), and the two shifts by the extrema of \(f\). Write \(z=Hd,\ c=qv^Tz/(n-1)\). Then
\[
 \boxed{\quad d^TMd-2\delta c\ \ge\ \delta+\delta^2/(n-1).\quad}       \tag{18}
\]
In particular this bound has **no** loss of \(\|s\|^2\). For \(t=c+\delta/(n-1)\) with \(1+t\ge0\), the following quantity can be added to the right-hand side.
\[
 \sum_{i:y_i=0}\left[\rho_i^2-(\rho_i-s_i)_+^2\right],
 \qquad \rho_i=t-q(Az)_i .                                         \tag{19}
\]

**Proof.** Along the segment from \((x,1)\) to \((x+z,1+t)\) use the ordinary residual with the fixed added slack \(s\). Its excess is a convex quadratic in the segment parameter, since the leading coefficient is \(d^TMd+(n-1)(t-c)^2>0\). Its initial value is \(-\delta\), its initial derivative \(-2\delta t\). If its endpoint value were negative, so would be every value along the segment. An input or threshold reaching zero first is impossible by deletion or nonnegative cost at zero threshold. If no boundary is met, clipping at the endpoint gives a positive violating input with \(K(x+z)=f+d\) of one sign, contrary to (15) or the packing alternative. Thus
\[
 -\delta-2\delta t+d^TMd+(n-1)(t-c)^2\ge0
\]
for all real \(t\). Minimization proves (18).

For the extra gain, change the endpoint slack only on \(y_i=0\), to its true optimum \((s_i-\rho_i)_+\), and interpolate the slack linearly. It remains nonnegative and the initial derivative stays \(-2\delta t\). Convexity is no longer needed. If the endpoint value is \(E<0\), the quadratic at parameter \(r\in[0,1]\) is exactly
\[
 -\delta(1-r)^2-2\delta(1+t)r(1-r)+r^2E<0 .
\]
This is the same contradiction and the gain is precisely (19). \(\square\)

**How to combine the tests.** On a proposed free slack set \(J_0=\{i:s_i>0\}\), one may choose a minimizing face of least size. Put \(D=F+qh A^TA,\ R=I-qh AD^{-1}A^T,\ r_0=R\mathbf1\). Completing the square gives
\[
 R_{J_0J_0}\succ0,\quad s_{J_0}=-R_{J_0J_0}^{-1}(r_0)_{J_0},\quad
 x=hD^{-1}A^T(\mathbf1+s),\quad \delta=-S-r_0^Ts.
\]
Two-sided variation gives a PSD joint Hessian in weights and free slacks. A null line to a first weight or slack zero would contradict deletion or least support, proving definiteness. These are T29 (3) in the present notation. For a packing \(w\), take \(d=t(\mathbf1-Bw)\) with \(t>0\) just large enough to cover \(f_-\), if possible. Then \(Hd=-tw\), so (18) and (19) use only the packing, the graph and the candidate face. The opposite sign can cover \(f_+\). Equation (16) must hold simultaneously on both packing polytopes.

For an explicit scalar version let \(D_1=-n/(n-1)-2\alpha P/e>0\). Since \(qv^TH\mathbf1=n+(n-1)P/e\), the coefficient for a unit shift is
\[
 c_{\rm shift}=n/(n-1)+P/e .
\]
At \(t=-\min f>0\) and \(t=-\max f<0\) the quadratic \(D_1t^2-2\delta c_{\rm shift}t-\delta-\delta^2/(n-1)\) is nonnegative. In particular
\[
 \max f-\min f\ \ge\
 2\sqrt{\delta^2 c_{\rm shift}^2+D_1(\delta+\delta^2/(n-1))}/D_1.       \tag{20}
\]
Simultaneously \(-\min f\ge x^T(\mathbf1-B^T\eta)\) and
\((q-1)\max f\ge h(\delta+w^Ts)+u^T(\mathbf1-Bw)\) by (16). This applies to outregular supports with \(w=\mathbf1/n\) and to inactive faces without estimating their size. If \(S<0\), one can independently use (18) and (20) at the **signed** solution \(x=a_0,\ s=0,\ \delta=-S\). Here the ordinary objective is already negative at a positive point, so the fixed-slack proof and signed stationarity apply even if some ordinary residuals are negative.

**OPEN.** These tests do not prove that \(S<0\) is impossible in the packing branch, exclude all outregular hosts, or force \(r=0\) in (13). A perturbation with all residuals positive does not imply that the clipped minimizer has all residuals positive.


## 6. PROVED · Two free abelian orbits at three

This excludes an unbounded symmetry class from both tight boundaries. The action need not be transitive on the graph.

**Theorem.** Suppose a finite abelian group \(G\) acts freely by automorphisms with exactly two vertex orbits. At three, a positive right law of total one already forces ordinary regularity in both directions and balance. If this graph is a prime saturated candidate for the zero-diagonal deletion of §4, its minimum proper closed-neighborhood boundary is its degree. In particular such a deletion cannot occur.

### The additive estimates used in the proof

For nonempty \(U,V\subseteq G\) with \(0\in U\cap V\) and \(U\cap(-V)=\{0\}\), one has \(|U+V|\ge |U|+|V|-1\). Among counterexamples with sumset contained in the original one maximize \(|U|+|V|\), then \(|U|\). If \(U\cap V=\{0\}\) use their union. Otherwise take \(0\ne x\in U\cap V\). The two replacements
\[
 (U\cup(U+x),V\cap(V-x)),\qquad (U\cap(U-x),V\cup(V+x))
\]
keep the sumset contained and preserve uniqueness at zero since \(-x\) is in neither set. Their changes in total size cancel, so both must be zero by maximality. The first increases \(|U|\) since \(U+x=U\) would imply \(-x\in U\). In particular any internal step set \(X\) with no return through three steps satisfies \(3|X|+1\le |G|\), by applying the estimate to successive sums with \(\{0\}\cup X\). This works within any subgroup too.

We also give the sumset bound needed when there is no unique representation. If \(H\) is the translation stabilizer of \(Z+W\), then
\[
 |Z+W|\ge |Z+H|+|W+H|-|H| .                                      \tag{21}
\]
Here is a short rank proof of this form of Kneser's inequality. Pass to \(G/H\), so it suffices to prove the bound with trivial stabilizer. In the following argument work over \(\mathbb C\). Index columns by characters \(\chi\), with \(u_\chi=(\chi(z))_{z\in Z},\ v_\chi=(\chi(w))_{w\in W}\). The column ranks for these two families and for \(u_\chi\otimes v_\chi\) are \(|Z|,|W|,|Z+W|\), respectively, by character orthogonality. Equivalently the character table is the tensor product of the Fourier matrices on the cyclic factors. Repetitions in the sum table just repeat rows.

Choose a basis from the product columns and start with singleton blocks of that basis. For every other product column, merge the blocks met by its basis expansion. Throughout, in any block of size \(b\) the dimensions of the spans of its first and second factors sum to at most \(b+1\). Indeed, if a new product column meets \(k\) blocks, its expansion in each gives a nonzero matrix. Their block diagonal sum in the direct sums of the factor spaces has rank at least \(k\). Applying the two addition maps on the factors produces a rank-one matrix. The total dimensions lost by these maps must be at least \(k-1\), by the rank inequality for matrix products. This proves the induction. At the end the factors of every nonbasis column lie in the corresponding block spans, by contraction of the product with linear functionals.

There can be only one final block. Otherwise, the indicator of the characters belonging to one block multiplies the product **row space** into itself. Indeed the basis blocks span independent subspaces of the product column space, and the corresponding projection fixes or kills each column. This row space has basis \(\chi\mapsto\chi(s)\) for \(s\in Z+W\). Expanding the indicator in the full Fourier basis, each frequency \(t\) with nonzero coefficient must satisfy \(s+t\in Z+W\) for every such \(s\). Trivial stabilizer forces the indicator to be constant, a contradiction. The final dimension bound proves (21).

### Tightness forces regularity

Identify the two orbits with \(G\), of order \(m\). Use additive step sets \(X,Y\) internally and \(Z,W\) for the two cross directions, respectively. Write their sizes \(x,y,z,w\). The right law is constant on each orbit by uniqueness. Also \(2m\equiv1\bmod3\) by reducing the law modulo three, so \(m\equiv2\bmod3\). The two internal bounds above imply \(A_1=m-1-3x>0,\ A_2=m-1-3y>0\). Subtract the total mass equation from each row equation. Positivity gives
\[
 R=3z-m>0,\quad S=3w-m>0,\qquad A_1A_2=RS.                        \tag{22}
\]
The set \(-(Z+W)\) misses \(\{0\}\cup X\cup Y\) by girth. Put \(a=|H|\) for the period in (21), \(z'=|Z+H|,\ w'=|W+H|\). The entire zero coset lies outside \(-(Z+W)\). At most \((a-1)/3\) of its elements can be internal steps in each layer. Hence
\[
 x,y\le m-|Z+W|-a+(a-1)/3\le m-z'-w'+(a-1)/3 .
\]
With \(R'=3z'-m,\ S'=3w'-m\) this says
\[
 A_1,A_2\ge R'+S'-a\ge\max(R',S')\ge\sqrt{RS}.
\]
The middle inequality uses that \(R',S'\) are positive multiples of \(a\). Equation (22) forces equality throughout, so \(R=S=R'=S'=a,\ A_1=A_2=a\). The law is uniform, and both degrees equal \((2m-1)/3\). Moreover \(Z,W\) are periodic, and the internal step sets fill every permissible nonzero coset. For \(a>1\) the individual cosets in each layer are directed modules. For a prime graph \(a=1\), giving
\[
 Z,W\text{ of size }(m+1)/3,\qquad
 X=Y=G\setminus(\{0\}\cup-(Z+W)),\quad |X|=(m-2)/3 .                \tag{23}
\]

### The boundary of a prime deletion

Write \(n=2m=3d+1\). Minimize \(|N(U)|-|U|\) over nonempty \(U\) with \(N(U)=U\cup O(U)\ne V\), obtaining \(\kappa\le d\). The minimum agrees in the reverse orientation by taking the exterior of a minimizing set. Suppose \(\kappa<d\), and take a smallest minimizer in either orientation. Its exterior has at least \(|U|\) vertices. Two translates meeting each other coincide. Indeed the boundary is submodular by the union formula. If the union of distinct overlapping translates expands to the whole graph, its boundary is at least \(n-2|U|+1>\kappa\), impossible since the intersection costs at least \(\kappa\). Otherwise the intersection would be a smaller minimizer.

Let \(a\) now denote the order of the stabilizer of \(U\). Each occupied layer of \(U\) is a single stabilizer coset, since translation between any two of its elements in the same layer gives intersection. Also \(a\mid\kappa\). Some vertex of \(U\) has at most \((|U|-1)/3\) exits inside by smaller-order CH. Thus
\[
 0<n-3\kappa\le |U|\in\{a,2a\}.
\]
Equality on the right forces every internal outdegree to be at least \((|U|-1)/3\). At uniform masses this is a weak witness, so smaller threshold validity forces every degree to equal the bound. All vertices therefore hit the whole exterior front, producing a module by saturation as in (12). The set has at least two vertices since \(\kappa<d\).

The only remaining possibility is \(|U|=2a,\ n-3\kappa=a\). Here \(a>1\), since otherwise \(\kappa=d\). Write \(m/a=3k+2\), giving \(\kappa=(2k+1)a\). In **each** occupied layer there are \((m-2)/3=ka+2(a-1)/3\) internal layer steps by (23), of which at most \((a-1)/3\) lie in the stabilizer. Consequently more than \(ka\) steps leave its coset in that layer, hitting at least \(k+1\) entire other cosets from the occupied coset. This gives \(\kappa\ge2(k+1)a\), impossible. Hence \(\kappa=d\). A heavy separated pair would have both sizes at least \(d+1\), while its first closed expansion adds at least \(d\) and misses the other side. This exceeds \(3d+1\). \(\square\)

**Scope.** The balance assertion needs neither primeness nor smaller-order CH. The last boundary argument uses smaller-order validity for a prospective zero-diagonal deletion. It extends the obstruction beyond the transitive hypothesis of [Turn 28, §5](dag_turn28_uhp_datg.md). It does not classify prime graphs without the action.


## 7. Exact search scope and replay

**PROVED for the specified searches.** The lab uses integer masks, exact integer matrix products and inverse certificates, rational arithmetic, and symbolic cancellation. It imports earlier graph and arithmetic routines read-only. All random choices have fixed seeds and use integer draws.

**Tight attachments.** For a fixed old graph \(C\) a saturated attachment must use a two-sided maximal separated pair \(O,I\). Intersect the allowable target sets of source labels in every possible way, then take all sources compatible with each nonempty intersection. This enumerates those pairs without searching arbitrary orientations of the attachment. Write \(U=(I+qC)^{-1},\ p_0=U\mathbf1,\ \lambda_0=U^T\mathbf1\). The scalar Schur test for total one is
\[
 (1-\sum p_0)(1-q^2\mathbf1_O^TU\mathbf1_I)
       =(1-qp_0(O))(1-q\lambda_0(I)).
\]
The second factor on the left is nonzero by invertibility of both closed matrices. The new right coordinate is \((1-qp_0(O))/(1-q^2\mathbf1_O^TU\mathbf1_I)\), and the old vector is \(p_0\) minus that coordinate times \(qU\mathbf1_I\). The left solve is transposed. The lab checks the reconstructed full products, positivity, saturation, connectivity, module closure and the interval order.

The bases use cyclic intervals, heterogeneous substitutions, removal of a vertex, deletion of extra arcs, and resaturation with a temporary label, as well as cycle seeds. Final orders were \(10,13,16,19,22\) at three and \(9,13,17,21\) at four. On 427 distinct labeled bases the search tested 278,551 maximal attachments. Of 27 signed mass-one hits, 24 had positive laws. All 24 were balanced, strong and saturated, with nine regular and fifteen irregular. The nine prime hits were intervals. These are attachment counts, not isomorphism counts. This is an exhaustive extension search **on the selected bases only**.

**Independent symmetry search.** For \(G=\mathbb Z_m\), \(m=5,8,11,14,17\), equation (23) allows a complete search of prime saturated positive right probability laws with this free action. Translate the second orbit to put zero in \(Z\). Generate all internal sets \(X\) of the required size avoiding short returns and all such \(Z\). Saturation forces \(W=G\setminus-(Z+X_0)\) with \(X_0=X\cup\{0\}\), since a reverse cross arc can be blocked only by an opposite cross arc or a two-step return using one common internal step. The lab checks the full graphs. Among 155,230 normalized step pairs, 186 passed the prime saturated tight checks, all intervals. No new noninterval prime was available for a heavy-pair test. The lab includes the maximal heavy-pair and T29 (19) check, and replays (11)'s algebra on test pairs without imposing separation.

**Adversarial repayment and cycles.** The direct search varies the two joins into the independent cell after fixing quarter joins into the two four-cycles. For \(2\le k\le10\) independent labels, \(T\) hitting the first \(j\) and \(U\) hitting all \(k\), \(1\le j\le k\), it solves each binary right law. The negative two-head hit is \((j,k)=(6,10)\). The all-subset prices for the ten-label template are found with integer tableau pivots and verified by multiplication. The explicit two-edge shipment certifies all binary relay cuts without subset enumeration there.

For the local search take the T29 eleven-label host, the ten-label template and \(C_{10}^{1,2,3}\). Add small nonnegative integer perturbations to the constant closed score 4,000, solve for positive masses, and check every local cut of the template on the retained draws. At \(p=v/d\) and \(B=I+3A\), the exact minimum of \(3d^2C(X)\) over the whole link box is
\[
 (3\sum v-d)v(X)-\sum_j(1+[j\in X])v_j\min\{d,(Bv_X)_j\}.
\]
Indeed each row can first fill into \(X\) up to its cap. This minimum is valid even when the fill erases some arcs. For cycle counts use a separate realized law obtained by trimming only the diagonal, keeping all off-diagonal incidences, and choose the first eligible sink at every row. All 72,144 cut boxes passed. There were 6,552 realized cuts with a negative row and 24,264 selected cycle occurrences, including 21 containing debt with \(6w_i<p_i\) throughout. Counts include repetitions. The matrix tests also exercise nonzero skew at \(P=1\) on purposely forbidden short-cycle inputs solely to check identities.

**BARRIER / OPEN.** No sampled absence is used to conclude unrestricted nonexistence. The remaining zero-diagonal problem includes prime balanced laws outside the orbit and neighborhood criteria. At \(P=1\) the skew inequalities have not forced balance in general. Off that endpoint the face tests and price corrections remain necessary conditions. Direct repayment is false, while the general local-sink relay question remains open.

Run from this directory with the prescribed offline interpreter.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn32_uhp_datg_lab.py
```
