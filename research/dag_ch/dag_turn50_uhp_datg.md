
<!-- S2 -->
## 2. PROVED / KILLED · Complementary prices, decision depth and squares

### 2.1. PROVED · How much lower clipping a false split must hide

Write \(m=q(q-2)\), \(\psi(v,r)=r_+^2-(r-v)_+^2\). For \(y,z,\tau\ge0\) put \(Y=\sum y_i>0,\ w=y+z,\ r=Y\mathbf1-Aw\). The strict complementary test at cutoff \(q\) asks for
\[
 r_i<y_i+\tau_i,\qquad G=A^Ty-\tau-Fw/m\ge0,\qquad
                         z_i\tau_i=0.                         \tag{50P1}
\]
At three this is precisely a value above one in [T48 (P6)](dag_turn48_uhp_datg.md) on some complementary split, after normalization. All permission choices below concern the full set of labels of the graph being tested.

**Theorem 2A.** A binary graph has a negative \(\Phi_1\) input if and only if some induced restriction admits (50P1) with \(G>0\) and \(y_i(-r_i)_+=0\) everywhere. On a valid graph a point of (50P1) must satisfy
\[
 \sum_i y_i(-r_i)_+\ \ge\ G^Tw+\sum_i H_i,\qquad
 H_i=\begin{cases}
 \tau_i w_i & r_i<0,\\
 \tau_i w_i+r_i(y_i-r_i) &0\le r_i\le y_i,\\
 y_i(y_i+\tau_i-r_i)&r_i>y_i .
 \end{cases}                                                   \tag{50P2}
\]
In particular (50P2) quantifies the missing lower complementarity.

**Proof.** Substitution of \(Fw/m=A^Ty-\tau-G\) gives
\[
 \Phi_1(w,Y)=\sum_i\big[\psi(w_i,r_i)-y_i r_i-\tau_iw_i\big]-G^Tw
            =\sum_i y_i(-r_i)_+-\sum_iH_i-G^Tw .
\]
In the third case \(\tau_i>0\) forces \(w_i=y_i\). Thus all \(H_i\ge0\), and the strengthened test forces negativity. Zero extension preserves the value. Conversely take an induced-minimal failure and its first parameter \(0<c<1\) as in [T44 §1](dag_turn44_uhp_datg.md). Use [T48 (P1)](dag_turn48_uhp_datg.md) with \(y=l,z=d,\tau=t,Y=b\), before any perturbation. Then
\(Aw+cy+\tau=Y\mathbf1+s,\ G>0,\ Ad>0,\ z_i\tau_i=s_i y_i=0\).
Here \(G>0\) follows from \(Fw+(1-c)w=mc(A^Ty-\tau)\) and \(w>0\). Each \(y_i>0\) gives \(r_i=cy_i+\tau_i>0\). Multiplying only \(z\) by \(1+\epsilon\) for small positive \(\epsilon\) preserves these positive residuals and strict \(G\), and makes the first inequality strict everywhere. This proves both directions.

**PROVED · Elimination on local sinks.** For any strict split let \(D=\operatorname{supp}z\), \(P_i=y(I_i),\ f_i=y(F_i)\). Since \(\tau_i\le P_i-(f_i+(Fz)_i)/m\), the first test gives
\[
             m(Az)_i>(m+1) f_i+(Fz)_i .
\]
Thus \(O_i\cap D\ne\varnothing\). If \(j\) is a sink of \(O_i\cap D\), all its positive \(z\)-exits lie in \(F_i\) by legality. As \(\tau_j=0\),
\[
             m(P_i-\tau_i)\ \ge\ f_i+z(F_i)
                   \ \ge\ f_i+(Az)_j> f_i+P_j+f_j.             \tag{50P3}
\]
These are necessary tests involving just \(y\) after discarding the \(\tau_i\) on the left. At three with acyclic exits they apply at every row. Since \(I_i\cup\{i\}\subseteq I_j\cup F_j\), they force \(3P_i+y(O_i)>Y\) everywhere. On a source strongly connected component of the positive \(y\)-support these last inequalities persist on restriction, as no incoming price is lost and the outgoing loss is at most the loss of total mass. Multiplication by \(y_i\) and summation there give \(4y^TAy>Y^2\) in the restricted notation. Thus every such component contains an underlying triangle by weighted Mantel. On each directed cycle of the selected sink arcs, summing (50P3) also gives \(\sum P_i>\sum f_i\) at three.

### 2.2. KILLED · No bounded number of complementary decisions suffices, even on strong primes

Take \(q=3\). In the normalized LP maximize the least entry of \(A(y+z)+y+\tau\) with \(\sum y=1,\ G\ge0\), imposing zeros on specified coordinates of \(z,\tau\). A split at \(j\) imposes either \(z_j=0\) or \(\tau_j=0\). A successful decision tree has optimum at most one on every leaf. Its decisions may depend on previous answers.

**PROVED · Compression of the entire complementary test.** Replace any vertices by transitive cliques with complete prescribed joins. A strict complementary solution descends to the original graph. Sum \(y,z\) in each cell. If the cell has positive \(z\)-mass, put its new upper error equal to zero. Apply the first inequality at the **last** positive \(z\)-site. It has zero upper error, sees no later \(z\)-mass, and all internal \(y\)-terms are covered by the merged \(y\). For the second inequality use the **first** site, which has no internal predecessors. In a cell with zero \(z\)-mass use the first site's upper error and both its inequalities. In all cases the gap sum consists exactly of the external gaps. This proves descent, also for any thinning of the expansion because restoring missing arcs only relaxes both inequalities. Every induced restriction of the expansion has the same form over an induced restriction of the base.

Use the prime acyclic-exit ramp of [A39 §4](dag_turn39_trackA.md) in the three-cutoff form of T48,
\[
                 R=(14,\ 2,\ 3,\ 0,\ 125,\ 1236,\ 0137,\ 0134),
\]
where each digit is a separate exit. Its unrestricted optimum is \(82/81\), but forbidding \(z_1\) or \(\tau_1\) gives respectively \(187/208,43/59\). The lab rechecks all 15 nonsingleton strong restrictions by unrestricted pricing or this split. Hence the entire class of transitive expansions and their thinnings has \(\Phi_1\ge0\) by compression and Theorem 2A. In applying the restriction check we use that an induced-minimal failure is strong by the complete-join comparison of T44 §1.

**KILLED · The single-site rule (P8).** Expand labels \(1,2,3\) of \(R\) in the orders \((1,8),(2,9),(3,11,10)\) and delete
\(1\to2,\ 2\to11,\ 7\to11\).
The resulting graph is a strong prime with acyclic exit sets. It contains a four-clique. With only \(z_j\) forbidden, the optimum is \(82/81\) except for \(189/232\) at \(0\) and \(501/496\) at \(9\). With only \(\tau_j\) forbidden it is \(82/81\) except for \(702/719\) at \(1\), \(43/59\) at \(8\), \(33/34\) at \(9\) and \(234/239\) at \(10\). No label handles both alternatives. For the pair \((1,8)\), forbidding both \(z\)'s gives \(187/208\) and the other three choices give \(43/59\). Thus the minimum worst-case decision depth here is exactly two.

**Theorem 2B.** For every \(r\ge800\) there is a strong prime legal graph with acyclic exits for which every successful decision tree has depth greater than \(r-800\), although every complementary leaf passes and \(\Phi_1\ge0\).

**Proof.** Replace \(1,2,3\) by transitive cliques of size \(r\) each, indexed in order. Delete matching arcs of equal index on both joins \(1\to2,\ 2\to3\). Transitive expansion preserves legality and outgoing acyclicity, as one sees by contracting runs inside a cell. Deleting arcs preserves these properties. Every transversal with unequal consecutive indices induces the strong prime \(R\). Such transversals cover all vertices and have five common labels, giving strength. A module meeting a transversal twice contains all of it, then every transversal. A module meeting two distinct expanded cells must contain label 0, since its three incidences are outgoing, absent and incoming. A pair within one cell has distinct missing partners in a neighboring cell. These facts exclude all proper nonsingleton modules.

For the lower bound use numerator units with \(Y=162\). The base column is
\[
 y=(56,0,0,0,47,32,27,0),\quad z=(85,61,49,141,0,0,0,0),\quad
 \tau=(0,115,23,23,0,0,0,0).
\]
Its first scores are \((164,164,164,164,189,310,370,390)\) and \(3G=0\). Multiply \(z,\tau\) by \(163/164\). The first scores are now at least 163 and \(3G\) equals
\((49,486,154,130,141,85,49,49)/164\).
At a queried clone answer \(z_j=0\). At a singleton answer \(\tau_j=0\). After at most \(r-800\) decisions spread each scaled cell's \(z\) uniformly over all its unqueried sites and repeat its scaled \(\tau\) on every site. Each clone has \(y=0\). Before deletion the internal terms can only help. A missing outgoing arc costs at most \(141/800<1\) in the first test. The total loss in \(3G\) per row is at most \((61+141)/800<49/164\), since no deleted edge carries any \(y\). Thus a strict feasible point remains with all answers respected. This proves the lower bound even for adaptive decisions. Compression proves full complementary exclusion.

**PROVED · Sample only.** The lab also attacks the unrestricted LP on 16 strong prime four-clique-free thinnings obtained by deleting arcs of four-cliques in the twelve-site graph, and independently on 16 strong prime legal four-clique-free graphs grown by inserting arcs in Hamilton cycles while keeping outgoing acyclicity. All 32 pass even with all permissions. The LP computation uses rational simplex with explicit primal and dual checks. For a primal value \(L\) the dual uses \(u,v\ge0,\ \sum u=1,\ Q=A^Tu-Fv\), checking
\(Q+u+3Av\le L\mathbf1,\ Q_i\le0\) wherever \(z_i\) is allowed and \(u_i\le3v_i\) wherever \(\tau_i\) is allowed. These inequalities follow by pricing the two primal rows with \(u,v\). Primeness in finite tests is checked by closing each pair under all vertices distinguishing its members. **OPEN.** Neither full split exclusion on arbitrary acyclic exits nor on arbitrary four-clique-free graphs follows. The unbounded family obstructs the depth of this particular LP proof system.

### 2.3. PROVED · A hereditary class allowing wheels at three

On each nonsingleton strong induced restriction it suffices to find a set \(S\) of \(s\ge4\) labels inducing indegree and outdegree at most one, with every exterior vertex adjacent to at most \(\lfloor s/2\rfloor\) of them. Indeed for the probability uniform on \(S\), the two conditions \(Ap,A^Tp\le Fp\) of T48 (P2) hold. At a priced label there are at least \(s-3\) gaps. At an unpriced label the gaps cover even the total contacts. This proves \(\Phi_1\ge0\) on the entire class.

Taking a shortest cycle gives all wheel-free underlying graphs and all triangle-free underlying graphs. In the latter case the contacts form an independent subset of the rim. The class also allows concentrated exceptions. On an induced odd directed rim of length \(2t+1\ge5\), if every exterior label sees at most \(t+1\) sites and the sets of size \(t+1\) share a site, delete that site from the price support. More generally an induced path of four vertices with no outside triple contact already suffices, whatever the rest of a strong restriction contains.

The containment is strict. Take such a rim \(c_0,\ldots,c_{2t}\), add \(x\to c_0,\ldots,c_t\) and a private directed path from \(c_{2t}\) to \(x\) with at least four internal labels. This strong legal graph contains a wheel with unboundedly many spokes and contains triangles. Every strong restriction containing an internal path label contains the entire path, supplying four consecutive internal labels. The only other nonsingleton strong restriction is the rim. Its full rim prices would fail on the original graph because \(2(t+1)>2t+1\).

### 2.4. KILLED / PROVED · The square obstruction at four and separate cycle prices

At an onset \(mA^Tl>F(l+d)\) and \(mAd>F((m+1)l+d)\) by T48 (P1). For the second bound use \(1+mc\ge c(1+m)\). Thus nonzero nonnegative prices \(a,b\) satisfying
\[
                 F(a+9b)\ge8Aa,\qquad F(a+b)\ge8A^Tb            \tag{50P4}
\]
exclude an onset at four by pairing the first strict inequality with \(a\) and the second with \(b\). This is the two-block test of [T42 (28)](dag_turn42_uhp_datg.md). It suffices to pass it on each nonsingleton strong restriction. For induced directed cycles \(C,H\), possibly overlapping, put \(a=3\mathbf1_C,\ b=\mathbf1_H,\ f_C(i)=|F_i\cap C|\) and similarly for \(H\). The exact incidence test becomes
\[
 3f_C(i)+9f_H(i)\ge24|O_i\cap C|,\qquad
 3f_C(i)+f_H(i)\ge8|I_i\cap H|.                              \tag{50P5}
\]
For \(C=H\) this is the common cycle test T48 (P3).

**PROVED · A class with arbitrary undirected squares.** In a triangle-free underlying graph it suffices on each such restriction to find two induced directed cycles of equal length \(g\ge5\), allowing coincidence, for which every label off \(C\) sends to at most \(g/4\) of \(C\), and every label off \(H\) receives from at most \(g/4\) of \(H\). No upper bound beyond triangle-freeness is needed on the opposite contacts. For \(g\ge6\), every row has at least \(g/2\) gaps to each cycle, by independence of exterior contacts and \(g-3\ge g/2\) on the cycle. Thus the two left sides of (50P5) are at least \(6g,2g\). At \(g=5\) each row has at least two gaps to each cycle, and the two relevant contact counts are at most one. This proves both inequalities at equality or better.

**KILLED · Universal common pricing (P2).** Take the following exit sets in order \(0,\ldots,11\),
\[
\begin{split}
 &\{1,5,7,11\},\ \{2,6,8,10\},\ \{3,7,9\},\ \{4,5,8\},\ \{0,6,9,10\},\\
 &\{6,10\},\ \{7\},\ \{8\},\ \{9\},\ \{5\},\ \{7,11\},\ \{2,6,8\}.
\end{split}
\]
The graph is strong, prime, legal at four and underlying triangle-free. It has undirected squares, for instance \(0,1,2,11,0\). On \(C=(0,\ldots,4)\) put \(y=(2,3,2,2,3)\) and on \(H=(5,\ldots,9)\) put \(z=(2,3,2,3,2)\), extending by zero. Then
\[
       2A^Ty+2Az-F(y+z)=(2,5,1,2,2,1,5,2,2,2,2,2)^T>0.
\]
Pairing with any probability contradicts simultaneous \(2Ap,2A^Tp\le Fp\). In particular optimizing the common prices over the *whole graph* cannot remove the obstruction. The two indicated pentagons satisfy (50P5). The lab checks the entire hereditary statement. Among 36 nonsingleton strong restrictions there are eight induced directed cycles, all pentagons. Of the restrictions, 21 pass with a single cycle, and all 15 others pass with an ordered pair. This proves \(\Phi_1\ge0\) on the obstruction itself. **OPEN.** The common-price counterexample leaves the full two-price test and universal two-cap validity on triangle-free underlying graphs at four undecided.
<!-- /S2 -->

<!-- S4 -->
## 4. PROVED / OPEN · Outregular clipped failures and balanced rigidity

### 4.1. PROVED · An ordered predecessor estimate

Work at \(n=n_V<n_{\rm CH}\). In particular every smaller legal graph has clipped validity and every induced subgraph has weighted CH in both orientations. In the first two subsections assume constant outdegree \(d\to\infty\) at fixed \(q\). Use the actual positive clipped minimizer with input \(x/q\), threshold one, \(y=(\mathbf1-Ax)_+\), \(s=(Ax-\mathbf1)_+\), \(p=y/\sum y_i\), \(b=\sum x_i-1\). For this subsection only, one can instead use the ordinary minimum when \(S_0<0\), with its replacement probability from [T46 §4](dag_turn46_uhp_datg.md) and \(s=0\). Write \(P_i=p(I_i)\), \(Z=x+mp\), and \(D_j=(x_j-p_j)^2+2x_js_j\). The required identities from [T48 (D9)](dag_turn48_uhp_datg.md) are
\[
\begin{gathered}
 x(F_i)=mP_i+o(1),\quad x(O_i)=1-p_i+s_i+o(1),\quad
 Z(I_i)=b+p_i-x_i-s_i+o(1),\\
 k^2-b^2=k^2\|p\|^2-\sum D_j+o(1),\qquad
 (N/d-1)b=k^2+\sum s_i/d+o(1).
\end{gathered}
\]
Also \(p_js_j=0,\ Z_j\le b+o(1),\ x_j\le1+o(1)\). The errors are uniform. Scalar inequalities below refer to convergent subsequences.

**Theorem 4A.** Every limiting \(b\) satisfies
\[
 b>42/25\quad(q=3),\qquad b>131/50\quad(q=4).
 \tag{50.4a}
\]
Thus \(\limsup N/d<71/21,\ 581/131\), respectively, if the actual slack sum is \(o(d)\) or \(S_0<0\). The mass bounds themselves allow arbitrary slack.

**Proof.** For a priced \(i\), let \(G\) upper-bound the \(Z\)-mass of the union of all \(I_r\setminus I_i\) for \(r\in I_i\). One can always take \(Z(F_i)=m(1-p_i-p(O_i))+o(1)\), by directed triangle exclusion. At four one can omit from this gap set all vertices reachable in two steps from \(i\), by four-cycle exclusion. Set
\[
 U=Z(I_i),\quad R=b+(x_i-p_i)/(q-1)-qG/(q-1),\quad
 u_r=x_r-qp_r+\frac q{q-1}s_r.
\]
Then at every cutoff
\[
 \sum_{r\in I_i} D_r
 \ \ge\ \frac{q-1}{q}\min\{U,R_+\}^{\,2}-o(1).
 \tag{50.4b}
\]
Order \(I_i\) by decreasing \(u_r\). At any nonempty suffix, let \(z\) be the \(Z\)-mass before it. Reverse weighted CH on the suffix gives a row \(r\) with
\[
 b+p_r-s_r-x_r\le G+z+(U-z-Z_r)/q+o(1).
\]
Substitution gives \(z+u_r\ge R-o(1)\), so this holds also for the first row of the suffix. Greedily use amounts \(0\le w_r\le Z_r\) in this order up to total \(t=\min(U,R_+)\). Summing \(2w_ru_r-w_r^2\) gives at least \(t^2-o(1)\) by telescoping the squares of remaining amounts. Uniform errors cost only \(o(1)\sum w_r\). With zero slack, each summand is at most \((u_r)_+^2\le D_r\). Otherwise \(p_r=0\) and \(w_r\le x_r\le u_r\), so it is at most \(x_r^2+2qx_rs_r/(q-1)\le qD_r/(q-1)\). This proves (50.4b).

**Three.** Suppose \(b\le B=42/25\). Here are the precise inputs reused from T48 (D11)–(D13). Let \(a\ge v\ge c\) be the three leading limiting prices, \(T=1-a-v\), \(S\) the squared price sum after two, \(f=3/22,\ l=(1-a)/3,\ l_v=(1-v)/3\). The same predecessor bounds apply because \((1-B/3)/3>f\) and \(2-3T\ge B/3\) when \(T<5/11\). A priced row of price \(p_i\) has \(P_i\ge\min(l,f+6p_i/25)\), with \(l_v\) replacing \(l\) at the top. Use these lower bounds \(P_i^*\) in two iterations from zero of \(z\gets(p_i^2+z^2)/(2(1-P_i^*))\), obtaining input floors \(u_a,u_v\) for the leaders. As in T48, put
\[
 R_0=\min\{f,(\min(l_v,f+6a/25)-v)_+\},\quad
 c\le\min(v,\max(T-l,25(T-f)/31),T-R_0),\quad
 S\le c^2+\min(c,T-c-R_0)(T-c).
\]
If \(3(a+v)+u_a+u_v>B+c\), the leader exit sets are disjoint. For the arc from the first to the second, the opposite arc, or a gap, respectively, take
\[
 C=l_v,\qquad C=l,\qquad C=\max(0,(5-11T)/8,(1-2T)/3).
\]
These bound below the price of tail predecessors of the sending leader or, for a gap, common priced predecessors. T48 gives
\[
 T\ge f+2C/3,\quad
 S\le C(2(T-f)-C)/(1+2\eta)+(T-C)^2,\quad
 \eta=\min(6/25,(l-f)/c)
\]
with \(\eta=6/25\) at \(c=0\).

For an arc use its tail \(i\) in (50.4b). For a gap with \(C>0\) use a common priced predecessor \(i\). In both cases \(I_i\) avoids both leaders, \(G\le3T+o(1)\) and \(T>2/9\) by the preceding lower bounds. For a gap \(G\le3(T-p_i)+o(1)\). Since \(U\ge b-1-o(1)\), the truncation at \(U\) allows the targets
\[
 (b-9T/2+\min(0,x_i-p_i)/2)_+\quad\text{and}\quad (b-9T/2)_+
\]
respectively. In the arc case combining the first charge with \((x_i-p_i)^2\) gives at least \(4(b-9T/2)_+^2/7\), by completing the square.

More explicitly put \(g(z)=4z^2-(4z-B)_+^2\). The required inequality is
\[
 4-B^2\le g(a)+g(v)+4S-\mathcal P.
\]
For an arc of tail price \(z\), use the larger of
\[
 \frac23\big(B-9T/2-(z-u_z)/2\big)_+^2,\qquad
 \frac47(B-9T/2)_+^2-(4z-B)_+^2
\]
for \(\mathcal P\). The subtraction in the second term avoids charging the leader twice. For a gap with \(C>0\) use the larger of \(2(B-9T/2)_+^2/3\) and the separate T48 common-predecessor charge \((3(u_a+u_v-2T+2C)/2)_+^2\). Otherwise use zero. Replacing \(b\) by \(B\) is valid branch by branch since \(b^2-\alpha(b-\theta)_+^2\) increases for \(0\le\alpha\le1,\ \theta\ge0\), and the canceled leader charge cancels identically.

**Four.** Suppose \(b\le B=131/50\). Take the same three price leaders and now \(T=1-a-v-c\). T48 §4.1a gives \(P_i\ge2/31\) for priced \(i\), since \((1-B/8)/8>2/31\). A source on the top four bounds the fourth price by \(z=\min(c,T-2/31)\). If \(8(v+c)>B+a\), the top three have disjoint exits. Every source among these three has both other exit sets in its gaps, so its predecessor price is at least \((1+T+c)/8\), all in the tail. This gives \(7T\ge1+c\).

If additionally \(3(1+T+c)>16T\), choose a priced \(i\) as follows. With one source, use it. With two or three sources, their predecessor sets have common positive price by the union bound in the tail, so use a common priced predecessor. All three leaders are now \(i\) itself or reachable from it within two steps. For two sources any nonsource receives directly from one. For one source the induced acyclic graph on three labels has paths from that source to both others. Hence \(I_i\) is entirely in the tail, and
\[
 G\le 8T-(1-a-v)+o(1).
\]
Indeed the price part of \(Z(F_i)\) loses every leader in \(F_i\) by the two-step exclusion. Together with \(x(F_i)=8P_i+o(1)\), the remaining bound is \(8T+o(1)\) before removing the corresponding **input** mass. For one source \(i\) at least one other leader is an exit, whose exits lie in \(F_i\) with input at least \(1-a-o(1)\). For multiple sources, two sources reached directly from \(i\) have disjoint exit sets of combined input at least \(2-a-v-o(1)\). Neither can hit \(i\) or any predecessor of \(i\), and \(O_i\) absorbs at most \(1+o(1)\) input. This proves the estimate.

Use \(g(z)=9z^2-(9z-B)_+^2\). By (50.4b) the necessary inequality becomes
\[
 9-B^2\le g(a)+g(v)+g(c)+9Tz
 -\frac34\big(\min(B-1,B-a/3-4(8T-1+a+v)_+/3)\big)_+^2.
\]
Drop the last penalty unless both strict tests hold. Monotonicity in the threshold follows as at three.

**PROVED · Continuum verification.** The standalone lab bisects longest sides starting from \([0,B/3]\times[0,1/2]\) at three and \([0,B/8]^3\) at four. Trim by order and total price. The upper prices bound the increasing \(g\)'s, lower prices give upper \(T\), and the displayed formulas give lower \(R_0,l,l_v,C,\eta,u_a,u_v\) and upper tail-price caps. At three maximize the first bound on \(S\) by testing the upper \(c\) and its minimum with \((T-R_0)/2\), using linearity followed by convexity. The second bound decreases in \(C,\eta\) on the feasible range. Apply each strict structural test only when guaranteed throughout the box, and retain every possible arc direction or gap. Bound penalties below, including use of the upper sending price in the canceled charge. At four the extra source test is \(3(1+c)>13T\). The respective trees have 1,305 and 9,319 nodes, depths 17 and 28, and maximal recorded terminal excess at most \(-232241/78848000000\) and \(-1349/2621440000\). This completes (50.4a).

### 4.2. PROVED · Adaptive sorting with a fractional vertex cover

Use the actual clipped minimum, \(D=\max d_i^+\), \(W=\sum x_i\), \(a_i=W-x(O_i)=b+y_i-s_i\) and \(L=\sum a_i\). No regularity is needed for the transport argument. The general bound [T48 (D15)](dag_turn48_uhp_datg.md) allows us to take bounded subsequences whenever \(T=L/(bD)\) stays bounded and \(D\to\infty\).

**Theorem 4B.** Let \(12/7\le\alpha<2\). If \(\limsup T<\alpha(\alpha-1)/(2-\alpha)\), then
\[
 \limsup\frac{n-2L/b}{D}\le\alpha.
 \tag{50.4c}
\]
For outregular sequences, \(L/d=b+k^2+o(1)\) by T48. Using (50.4a) with \(\alpha=12/7,7/4\) respectively yields, without any slack or signed-face restriction,
\[
 \boxed{\limsup N/d<178/21\quad(q=3),\qquad
        \limsup N/d<5565/524\quad(q=4).}
 \tag{50.4d}
\]
The same criterion works at all fixed cutoffs by taking \(\alpha\) sufficiently close to two, since \(b\ge q-2-o(1)\). The identity in §4.1 also gives \(\limsup\sum s_i/(bd)\le\alpha+\limsup T\) in the outregular case.

**Proof.** Suppose \(E=(n-2L/b)/D\) converges to a number strictly greater than \(\alpha\). Write \(H=\{a_i\le b/2\},\ H_0=|H|/D\ge E\). For any integer \(\lceil\alpha D\rceil\le j\le|H|\), let \(\lambda\) be the \(j\)-th largest input in \(H\). Select a piece of mass \(\min(x_i,\lambda)\) at each of its rows. Set
\[
 M=\text{total selected mass},\quad c=M/(D\lambda)\ge j/D,\quad
 u=D\lambda/b,\quad P=\{i:s_i<D\lambda\},\quad p_0=|P|/D,\quad r=H_0-p_0 .
\]
Weighted CH in \(H\) with the selected weights gives a row hitting at most \(M/q\) there. Thus \(cu=M/b\le q/(2(q-1))\le3/4\), so \(u<1/2\) and \(H,P\) are disjoint. Each row in \(H\) misses at least \(M-D\lambda\) in selected mass. Rows outside \(H\) miss at least \(b/2\), and those in \(P\) at least \(b-D\lambda\). Consequently
\[
 E\le r-2u[(c-1)r+(c-2)p_0],\qquad 2p_0\le2T+E-r .
\]
In fact
\[
 2[(c-1)r+(c-2)p_0]\ge c(r-E).
 \tag{50.4e}
\]
For \(c\ge2\) the difference equals \((c-2)(H_0+p_0)+cE\). Otherwise substituting the upper bound on \(p_0\) gives at least \(2((c-1)E-(2-c)T)>0\) eventually, by hypothesis. As \(cu<1\), necessarily \(r\ge E\).

Take the **largest** such index with \(j+|P|+4\le |H|\). The first index works by \(r\ge E\), and the largest has equality by monotonicity of \(|P|\) as \(j\) increases. Hence \(r=j/D+4/D\). Split partial vertices into piece and residue with the piece pointing to the residue, duplicating all external incidences. This introduces no gap or short directed cycle and preserves zero clipped cost at split rows. At most \(j-1\) residues remain. Call all nonpiece labels exterior.

**Old internal gap.** In units of \(\lambda\), write \(C=cD\) for total selected mass. Each piece has mass at most one and hits at most \(D\) pieces. Thus the old ordered gap cost among pieces, in units of \(\lambda^2\) before division by \(m\), is at least
\[
 \max\{C(C-2D-1),\ (q-1)(C-D-1)_+^2/(2q-1)\}.
 \tag{50.4f}
\]
For the second bound repeatedly remove a row of least incoming mass \(t\) in the current pieces. Its gap mass \(f\) is at least \((q-1)t/q\). Indeed if \(t>0\), reverse weighted CH on its predecessors gives one receiving at most \(t/q\) there, and all other predecessors of that predecessor are gaps of the chosen row. Thus with current total \(V\le1+D+t+f\), we have \(f\ge(q-1)(V-D-1)_+/(2q-1)\). Sum twice the removed mass times this bound, dominating the corresponding integral. All induced tests here concern the original labels of the pieces.

**New internal gap.** Delete the piece-to-piece arcs. A piece from \(i\) has exterior missed mass \(m_i\le a_i-(M-D\lambda)\). Its exterior exits have mass at least one since \(s_i\ge b/2>D\lambda\). Apply T44 (4.3a) to **any** two records with incomparable exterior predecessor sets whose misses sum to at most \(b-M\). On equal positive amounts replace their predecessor sets by intersection and union, and successor sets by union and intersection respectively. Every resulting record has exterior exit mass at least one. Each exterior two-step traversal through a piece remains witnessed by an old piece, preserving legality. All exterior incidences in each direction and total weighted miss are preserved.

As in T48 maximize mass-weighted squared predecessor cardinality on the closure of reachable distributions over the finite record set. The support of a limit remains legal, since a forbidden cycle would persist on approximants. An eligible positive pair would strictly increase the objective by twice the exchanged mass times the product of the two set-difference sizes, also on sufficiently close approximants. Hence at a maximum every incomparable pair has miss sum greater than \(b-M\). Discard all records with empty predecessor set, losing no exterior exits.

On the graph of incomparable records the values \(m_i/(b-M)\) now form a fractional vertex cover. Take a minimum mass-weighted cover with values \(0,1/2,1\). For completeness, truncate at one and move values strictly between zero and one half together in one direction, moving those strictly between one half and one oppositely. Both directions work until a boundary, since a value below one half can neighbor only one above one half and their sum is unchanged when neither is fixed. Choose a nonincreasing direction and iterate. The zero class is nested, with nonempty predecessors, so one exterior row hits all of it. Its mass is at most \(D\lambda\) by the original outdegree bound.

Let \(A,B_1\) be masses in units of \(\lambda\) of the half and full classes, \(K=A+2B_1\). Summing the original exterior miss bounds with piece weights at most \(\lambda\), and using the lower bounds on misses outside \(H\), gives
\[
 \frac K D\le
 \frac{2\sum_{i\in H}(a_i-M+D\lambda)}{D(b-M)}
 \le\frac{r-E-2u[(c-1)r+(c-2)p_0]}{1-cu}\le r-E .
\]
The last step is (50.4e). Retain the three class masses, total gap cost against the exterior, and all incidence totals from \(P\) into the pieces. These are \(|P|+4\) linear constraints. Move along dependencies to zero coordinates until at most that many records remain. This keeps all exterior residual costs unchanged since rows outside \(P\) can lose at most their original \(D\lambda\) of piece exits, also true of residues.

Add arcs for every comparable pair in increasing order of predecessor inclusion, with ties ordered transitively. An exterior traversal through a chain of pieces can use its last piece alone because the entering predecessor persists. Thus no short cycle is created. The new gap cost in the same units as (50.4f) is at most
\[
 (A+B_1)^2+2B_1D\le\max\{K^2,K^2/4+KD\},
\]
by convexity in \(0\le B_1\le K/2\). The zero class has gaps only to the full class.

Pass to a convergent subsequence of \(c\), bounded by \(n/D\). In the limit \(K/D\le c-\alpha\) in the limsup sense. With \(a=12/7\), the lab checks
\[
 \max\{(c-a)^2,(c-a)^2/4+c-a\}
 <\max\{c(c-2),2(c-1)^2/5\}\qquad(c\ge a).
\]
Split at \(1+\sqrt{5/3}\). Below the crossing the first difference of the right bound minus a left term is concave and the second decreasing. Above it both differences increase. Endpoint checks lie in \(\mathbb Q(\sqrt{15})\). Thus the internal gap decreases for sufficiently large \(D\). The number of replacement labels including residues is at most \(j-1+|P|+4<|H|\), contradicting smaller-order clipped validity. This proves the theorem.

**OPEN.** This bounds linear slack. Neither sublinear slack nor exclusion in the remaining bounded ratio range follows.

### 4.3. PROVED · A restriction on the return paths of a terminal component at four

Adopt the separate rigidity hypotheses of [T48 §4.3](dag_turn48_uhp_datg.md). The graph is nonsingleton, saturated, prime, balanced with positive probability \(Bp=B^Tp=\mathbf1\), and underlying \(K_4\)-free. Take a maximum \(c\) with \(M=p_c\ge1/9\), put \(D=(1-M)/4,\ \delta=D-M\), and suppose \(R=O_c\) is sinkless with \(Z=O(R)\setminus R\) of mass \(D-e\le D\). The maximum case \(M=1/5\) is already classified, so \(0<\delta\le M\). The underlying graph on \(R\) is triangle-free.

**Theorem 4C.** Let \(K\) be a terminal strongly connected component of \(R\). For every induced directed cycle \(H\subseteq K\), if every site of \(K\) can get back to \(H\) by at most two directed steps in \(K\), then
\[
 B_H=\sum_{i\in H} p(O_i\cap(R\setminus H))>p(K\setminus H).
 \tag{50.4g}
\]
Thus for **every shortest** \(H\) in \(K\) there is either a site at distance at least three back to \(H\), or a second shortest cycle replacing two consecutive sites. In the second alternative forced by (50.4g), some \(x\in K\setminus H\) receives from both \(h_i,h_{i+2}\) and has a path \(x\to y\to h_{i+3}\) with \(y\) off \(H\), in cyclic order. In particular \(K\) cannot have a shortest cycle hit directly by every off-cycle site.

**Proof.** Every internal score \(p_i+4p(O_i\cap K)\) in \(K\) is at least \(M+4e\) since \(K\) is terminal. Weighted CH on this underlying triangle-free graph (T42 §2) gives \(p(K)\ge M+4e\), so \(r=p(R\setminus K)\le\delta\). Write \(l=|H|\ge5,\ P=p(H)=M+h,\ A=\delta-h=p(R\setminus H)\). Assume \(B=B_H\le A-r\).

As in T48, let \(m_z\) count sites of \(H\) missing \(z\in Z\), and put \(C=\{m_z=0\},\, U=\{m_z\ge3\}\) inside \(Z\), with masses \(j,u\). Then
\[
 s=\sum_{z\in Z}p_zm_z=(5P-lM)/4-le+B
 \le\delta+h/4-r-(l-5)M/4-le,\quad
 j\ge D-e-s\ge M-h/4+r>0,\qquad u\le s/3.
\]
Any \(z\) hitting \(H\) must miss the hit and its next two successors. For \(z\in C\), its exits within \(Z\) lie in \(U\) since any site missing at most two cycle rows shares two consecutive predecessors with \(z\), forbidding adjacency by the four-clique condition.

An \(x\in R\) receiving from \(C\) cannot return to \(H\) in at most two steps, by directed girth. Consequently \(x\) lies outside \(K\), and none of its exits is on \(H\). Also
\(p(I_x\cap C)\le p(O_x\cap R)\) since its \(Z\)-exits miss these predecessors and \(p(O_x)\ge D\). Weight by \(p_x\) and sum over such \(x\). The arc mass within \(R\setminus K\) is at most \(r^2/4\) by weighted Mantel. For example, in a triangle-free graph endpoint degrees in mass add to at most the total mass, and the bound follows by summing over edges with product weights and applying Cauchy. The arc mass from these \(x\) into \(K\setminus H\) is at most \(r(A-r)\). Therefore some \(z\in C\) has
\[
 t=p(O_z\cap R)\le\frac{r(A-3r/4)}{M-h/4+r}.
 \tag{50.4h}
\]
The following three strict inequalities for this upper bound are certified below:
\[
 t< D/2-(\delta+h/4-r)/3,\qquad
 t<\delta/3-h/6+4r/15,\qquad
 t<(\delta+M)/6+r/3.
 \tag{50.4i}
\]

Put \(R'=I_c\), and let \(W\) be the rest outside \(\{c\},R,R',Z\). By girth these parts are disjoint, \(p(W)=D+e\), and \(Z\) cannot hit \(R'\) or \(c\). Write \(v=p(O_z\cap Z)\), \(w=p(W\setminus O_z)\). We have \(w\le e+t+v\le t+(\delta+h/4-r)/3<D/2\). Any \(y\in R'\) hitting \(H\) can receive only from \(R'\cup(W\setminus O_z)\), since a predecessor in \(O_z\) closes a walk of length four. Such \(y\)'s need more than half of \(R'\) as predecessors there, so form an independent set by triangle-freeness of \(R'\). Their total mass is therefore at most \(w\).

Set \(\rho=\lfloor l/2\rfloor/l\). An off-cycle site of \(R\) is adjacent to at most \(\rho l\) sites on the cycle, **counting both directions**. No exit of \(z\) can hit \(H\), and those in \(R\) lie outside \(K\), so none of the \(B\) incidences from the cycle is lost when dropping those exits from the incoming estimate. Sites of \(R'\) can each hit at most \(\rho l\) cycle sites by the four-clique condition with \(c\). Averaging the incoming mass to \(H\) from outside \(H\) now gives
\[
\begin{aligned}
 D-h/4+(l-5)P/(4l)
 &\le M+\rho(A-t)-B/l+\rho w+w+u-v\\
 &\le M+\rho A-B/l+t+(1+\rho)(e+s/3).
\end{aligned}
\]
The net coefficient of \(B\) on inserting \(s\) is positive. Increase \(B\) to \(A-r\). At \(l=5\) this gives \(t\ge\delta/3-h/6+4r/15\). For \(l\ge6\) increase \(\rho\) to \(1/2\), giving
\[
 t\ge h/8+(A-r)/l+r/2+(l-5)(M/8+P/(4l))
 \ge(\delta+M)/6+r/3.
\]
The expression equals the last bound at six and increases since \(A\le2M\). Both contradict (50.4i).

To verify (50.4i) divide masses by \(\delta\), set \(\delta=1,\ M=1+y,\ y\ge0\), and use \(0\le r\le1,\ -M\le h\le1\). For each proposed upper bound \(Q\), expand
\(120[Q(M-h/4+r)-r(1-h-3r/4)]\).
At \(y=0\) these are quadratics in \(r\) with positive leading coefficients. The discriminants are convex in \(h\) and strictly negative at both endpoints \(\pm1\). Substitute \(h=\theta\) or \(h=-\theta(1+y)\) with \(0\le\theta\le1\). The coefficients of \(y^2\) are nonnegative coefficientwise in \(\theta\), and those of \(y\) are nonnegative on the unit square in \(r,\theta\) by dropping any nonnegative pure \(\theta^2\) term and checking the four corners of the remaining bilinear polynomial. The lab verifies these polynomial tests exactly.

Finally (50.4g) gives a site \(x\) receiving at least twice from \(H\). A return of length \(d\le2\) to \(h_j\) forces each predecessor on \(H\) into the preceding \(d+1\) positions, since a shorter return around \(H\) would contradict shortest length. These positions cannot include consecutive predecessors by triangle-freeness. Thus \(d=2\) and the two extreme positions are used. Replacing the intervening segment gives the asserted second cycle.

**OPEN.** The interval classification \(C_5,C_9^{1,2}\) at this threshold follows from T44 (I8) if every candidate nonexpanding sinkless side has some terminal component failing the necessary alternative above. The proof leaves longer returns and overlapping shortest cycles. It does not exclude all such sides. The distinct two-law problem at three remains subject to T48 (D17).

**PROVED on the samples.** Beyond the symbolic identities and continuum certificates, the lab checks 100 ordered allocations and 24 small abstract incidence systems with 138 exchanges and exact half-integral cover minimization. These controls test the operations only. The order and rigidity results are proved by the preceding arguments.
<!-- /S4 -->


<!-- S3 -->
## 3. PROVED / KILLED · Relay at three

**PROVED · Theorem 3A.** Every local-sink cut passes at exterior rate ceiling \(1000/1111>9/10\). With underlying triangle-free selector fibers the ceiling is \(600/649\). Neither conclusion requires proper weighted CH. The second applies to all local-sink cuts on \(K_4\)-free supports.

### 3.1. PROVED · A common crossing and a sharper minimum-score estimate

Use the actual off-diagonal support of \(0\le L\le I/3+A\), with \(p>0,\ Lp=\mathbf1/3\), \(x=p\mathbf1_X\) extended by zero. Write \(b_i=3p(V)-1-3(L^Tp)_i-3(Lx)_i\), so \(3C(X)=x^Tb\). Choose a sink \(\sigma i\) of \(T_i=O_i\cap X\) when nonempty for \(i\in X\). The other rows of \(X\) are terminal. Assume \(C(X)<0\), whence \(p(X)<1\) by T40 §1. For \(j=\sigma i\) use T46 (R10)
\[
 z_i=\sum_{u\notin X}L_{iu}p_u,\quad M_i=p((O_i\cup F_i)\setminus X),\quad
 U_i=p((F_i\cap X)\setminus O_j)+((I/3+A-L)x)_i,
 \qquad b_i\ge p_i-p_j+3(U_i+M_i-z_j).
\]
If all rates from \(X\) to its exterior are at most \(\lambda\), then \(z_i,z_j,z_k\le\lambda M_i\) for \(k\in T_i\) by triangle exclusion. Put \(a=3(1-\lambda)/\lambda\). In the general case take
\[
 a=333/1000,\qquad \tau_i=p_i/2+a z_i+\min(p_i,3.9z_i)/5.
\]
In the triangle-free fiber case take \(a=49/200,\ \tau_i=p_i/2+a z_i\). At a terminal \(b_i\ge(3+2p_i)/5\ge\tau_i\) by T38 (4), \(p_i<1,\ z_i\le1/3\).

Start \(H_i^0=0\) and iterate \(d_i^r=(H_i^r-b_i)_+\), \(p_j H_j^{r+1}=\sum_{\sigma i=j}p_i d_i^r\). As long as \(H^r\le\tau\), terminal deficits vanish and the weighted sum increases by at least \(-3C(X)>0\). Moreover \(d_i^r\le p_j\) on selected rows since \(3(M_i-z_j)\ge a z_i\). Thus at the first crossing \(H_j^{r+1}>\tau_j\), we have \(H_i=H_i^r\le\min(\tau_i,v_i)\) for the mass \(v_i\) of all children of \(i\).

Normalize linear quantities by the mass of \(S=\{i:\sigma i=j,\ d_i^r>0\}\), so \(p(S)=1\). Put \(z=z_j,\ A_0=az,\ c_i=M_i-z/\lambda,\ m_i=p(O_i\cap S),\ f_i=p(F_i\cap S)\). Superscripts on \(m,f\) restrict the counted vertices. By T48 (R21)
\[
 U_i\ge f_i+\sum_{u\in S:u\to i}v_u.                              \tag{R27}
\]
Indeed the children of \(u\) miss \(i\) by selection, cannot receive from it by legality, and cannot receive from \(j\) since they reach it in two steps. These disjoint charges are outside \(S\). Counting sibling pairs gives
\[
 \begin{split}
 D&=\sum_S p_i D_i=\tfrac12-A_0-\sum_S p_i[p_i+3(U_i+c_i)-H_i],\\
 D_i&=m_i+f_i/2-p_i/2+H_i-3(U_i+c_i)-A_0,\\
 D&>(1-p_j)^2/2+p_j(\tau_j-p_j/2).                             \tag{R28}
 \end{split}
\]
The last line follows by summing the positive deficits and using the bound on \(b_i\).

For later use let \(s\) be the supremum of the minimum score \(p_i/3+p(O_i)\) on legal graphs with probability weights of full support. Averaging gives \(s\le1/2\). For a particular graph with no sink, apply the supremum bound on each outgoing set. A member has score there at most \(s p(O_i)\), and all its other exits are gaps of \(i\). Thus the minimum in the graph is at most
\(\min((1-\bar f)/2,s(1-\bar f)/2+\bar f)\), with \(\bar f\) the average gap mass. A sink gives at most \(1/3\) directly. Maximizing in \(\bar f\) gives \(s\le1/(3-s)\), hence \(s\le(3-\sqrt5)/2<31/81\). Write \(\alpha=81/50\). In any induced subset, a vertex of minimum incoming mass has incoming mass at most \(\alpha\) times its gap mass there. Apply the score estimate in reverse on its predecessors, using that other predecessors of such a predecessor must be gaps of the original vertex. The outgoing version follows by reversal.

For \(i\to k\) inside \(Y\subseteq S\), T44 (R5) states
\[
 p_i/3+m_i^Y\le p_k/3+p(O_k\cap O_i\cap Y)+U_i+z_k-z_i.       \tag{R29}
\]
This uses \(T_k\setminus T_i\subseteq (F_i\cap X)\setminus O_j\). Applying the score estimate to \(O_i\cap S\) when nonempty gives \(m_i\le\alpha(U_i+z+\lambda c_i-z_i-p_i/3)\).

### 3.2. PROVED · General fibers via two deletion estimates

Use the clipped allowance above. Define \(J=\{i\in S:m_i<2p_i/3\}\), \(t=p(J)\), \(h=\max_{i\in J}p_i\) with empty maximum zero, and \(G=S\setminus J\). Put
\[
 W=\sum_S p_i[p_i+3(U_i+c_i)-H_i]-3t^2/10+A_0t.
\]
The right side of (R28) is at least the smaller of
\[
 B_1=\tfrac12-\tfrac5{14}(1-A_0)_+^2,\qquad
 B_2=\tfrac12-\tfrac12(1-(a+.78)z)_+^2
\]
by minimizing the two quadratics in the head mass. Hence
\[
 W<E(z,t)=\tfrac12-\min(B_1,B_2)-A_0(1-t)-.3t^2.              \tag{R30}
\]

**Small \(z\).** Write \(g_i=U_i-f_i+c_i\ge0\). For \(m_i>0\), (R29) and the allowance give
\[
 w_i=(\alpha-a)z-D_i\ge .34p_i+.88 f_i+(3-\alpha)g_i.
\]
For \(m_i=0\), \(D_i\le\min(.2p_i,.78z)-2.5 f_i\), using \(z_i\le z+\lambda c_i\). All terminating decimals here are exact. In the low set \(w_i\le u\) take a vertex \(i\) of minimum incoming mass. The mass of that set is at most \(p_i+(1+\alpha)f_i+m_i\). If \(m_i>0\), the last sentence after (R29) bounds it by
\(\alpha z+.46p_i+(1+2\alpha)f_i+\alpha g_i\le\alpha z+5u\).

For \(0\le z\le .14\), put \(l=\alpha-a-.78=.507\). On \(0\le u<lz\) every low vertex has \(m_i>0\), so integrating the complementary mass gives
\[
 D\le(\alpha-a)z-lz(1-\alpha z)+2.5(lz)^2\le\min(B_1,B_2)
\]
by convex endpoint tests. On \([.14,.175]\) with \(h\le1/2\), a vertex with \(m_i=0\) has \(p_i\le h\) and \(w_i\ge(\alpha-a)z-.1+2.5f_i\), so the same low-set bound holds for all \(u\ge0\). Integrating up to \((1-\alpha z)/5\) gives \(D\le(\alpha-a)z-(1-\alpha z)^2/10\le\min(B_1,B_2)\). The differences from the two head bounds are increasing here and negative at \(.175\).

If instead \(h>1/2\), take \(k\in J\) of mass \(h\). If \(m_k>0\), then \(D\le(\alpha-a)z-.085\). Otherwise every other row with an exit in \(S\) either has \(f_i\ge h\) or \(m_i\ge h\). In the latter case \(g_i\ge h/\alpha-z-f_i\). To avoid a loss on the gap term, use the direct comparison \(m_i\le\alpha(f_i+g_i+z-z_i)\), which gives
\[
 w_i\ge .88(f_i+g_i)\ge .88(h/\alpha-z).
\]
This is at least \(lz\) for \(z\le.175\). The same holds when \(f_i\ge h\). Thus in this case \(D\le.78z\). Both upper bounds are at most \(\min(B_1,B_2)\) by concave endpoint tests.

**First deletion estimate.** We claim
\[
 W\ge \tfrac49\big(1-\max(z+h/3,5h/3)\big)_+^2
                 +\tfrac9{40}t(t-h).                            \tag{R31}
\]
Spend \(3/2\) times the child sum in (R27). Before subtracting \(.3t^2-A_0t\) the cost is at least
\[
 \sum_S\left[p_i^2+3p_i f_i+1.5 p_i g_i
          -(p_i-1.5m_i)_+(.7p_i+A_0)\right].
\]
Here \(H_i\le .7p_i+A_0+a\lambda c_i\), and the remaining exterior charge absorbs its last term. In \(J\) reserve \(.3p_i^2-A_0p_i\) and \(.6\) times every internal unordered pair product for the subtraction. Each internal arc still pays at least \((1.5\cdot .7-.6)p_i p_k=.45 p_i p_k\) and each internal gap has \(5.4\) units left. Reserving \(.45\) for every such pair gives at least \(.225t(t-h)\).

For any deletion order give \(4.7\) times each remaining unordered gap product to its earlier endpoint. When the later endpoint is in \(G\), reserve \(1.3\) times that product for it. This fits because only gaps within \(J\) have less than six units. At a stage with remaining set \(Y\) and \(d=(p(Y)-\max(z+h/3,5h/3))_+\), the available amount divided by the vertex mass is
\[
 V_i=4.7 f_i^Y+\mathbf1_G(i)\big[p_i+1.5g_i+1.3(f_i-f_i^Y)\big].
\]
In particular a gap to a previously deleted row remains available at its later endpoint in \(G\). Some vertex has \(V_i\ge8d/9\). To see this, take a minimum incoming vertex \(i\) in \(Y\). For \(i\in J\), \(d\le(1+\alpha)f_i^Y\). For \(i\in G\) with no exit there \(d\le p_i+(1+\alpha)f_i^Y\). Otherwise take \(k\) of minimum outgoing mass in \(O_i\cap Y\). By (R29) and the two minimum-degree bounds,
\[
 d\le 2p_i/3+(2+\alpha)f_i^Y+g_i+f_i-f_i^Y+
       \mathbf1_G(k)p_k/3+\alpha f_k^Y
 \le ((2+\alpha)V_i+\alpha V_k)/4.7 .
\]
This suffices since \(8(2+2\alpha)\le9\cdot4.7\). Removing a vertex costing at least \(8d/9\) per unit mass pays the decrease of \(4d^2/9\), proving (R31).

**Second deletion estimate.** Assume \(h>0\). Choose \(k\in J\) of mass \(h\). Put \(P=I_k\cap S,\ m=m_k,\ f=f_k,\ v=1-z-h/3,\ R=229/200\). Then \(P\subseteq G\), since a row in \(J\) cannot afford an exit of mass \(h\). For \(i\in P\) a sharper row comparison holds
\[
 q'_i=U_i+c_i-f_i^P-\sum_{u\in P:u\to i}v_u,\qquad
 m_i^P+p_i/3+2h/3\le z+q'_i.                                  \tag{R32}
\]
Indeed \(T_i\setminus T_k\) contains \(k\) and \(O_i\cap P\). In the reverse difference, \(k\) cannot hit a member of \(P\) or a child of one, by orientation and triangle exclusion. Thus the two subtracted terms are disjoint from the reverse difference. This proves (R32) by the row comparison giving (R29).

Here is the full accounting at \(P\). Spend three times the child term of (R27) on **all** targets for senders \(u\in P\) or \(u\in O_k\cap S\) or \(u=k\). On the remaining senders in \(J\) spend it only for targets in \(J\). The only senders omitted entirely are those in \(G\cap F_k\). No sender in \(O_k\cap S\) can hit \(P\), by legality. Hence this spending leaves \(3p_i q'_i\) and \(3p_i f_i^P\) at \(i\in P\), including any gaps to sites outside \(P\) in \(q'_i\). Do not spend those latter gap charges a second time. Every sender in \(G\) with full spending retains its diagonal since \(3m_i\ge p_i\). A sender in \(G\cap F_k\) loses at most \(A_0p_i\) after its diagonal and exterior charge. At sites in \(J\), as before, reserve the contribution to \(.3t^2-A_0t\). Internal pairs in \(J\) are disjoint from the gaps counted in \(q'_i\), and the same is true of all gaps incident with \(k\). For \(k\) the extra credit after the reservation is at least
\[
 (1.5h+3A_0)m \ \text{if }m\le h/3,\qquad
 .3 h^2+A_0 h\ \text{if }m\ge h/3.
\]
Indeed subtract at most \((h-3m)_+(.7h+A_0)\) from \(h^2\), reserve \(.3h^2-A_0h+.6hm\), and use \(m<2h/3\). Gaps incident with \(k\) still pay at least \(F f\) with \(F=\min(5.4h,6h-A_0)\), including the possible loss at the omitted senders.

The \(P\)-diagonals, six times the internal unordered gaps and \(3\sum_Pp_i q'_i\) pay \(R(v-m-f)_+^2-D_0\), where \(D_0=R(2h/3-z)_+^2\) is the terminal value on the empty set. Indeed in a remaining \(Y\subseteq P\), let \(d=(p(Y)+2h/3-z)_+\) and choose a minimum incoming vertex \(i\). By (R32),
\[
 d\le 2p_i/3+(1+\alpha) f_i^Y+q'_i.
\]
The cost per unit of deleting \(i\) from the potential \(Rd^2\) is \(R(2d-p_i)\) when \(d\ge p_i\), at most \(Rd\) otherwise. Either is bounded by \(p_i+6 f_i^Y+3q'_i\) since \(2R(1+\alpha)\le6\) and \(2R/3\le1\).

For \(F\ge0\) define \(\Gamma(v,l)=R[(v_+)^2-(v-l/(2R))_+^2]\) for \(l\ge0\), the minimum of \(R(v-y)_+^2+ly\) over \(y\ge0\). Minimizing in \(m+f\) in the first case and in \(f\) in the second gives
\[
 W+D_0\ge\min\{\Gamma(v,\min(F,1.5h+3A_0)),\ 
           .3h^2+A_0 h+\Gamma(v-2h/3,F)\}.                      \tag{R33}
\]

We also use a second choice of the mass receiving the subtraction in \(W\). Take \(t'=t-h\), define \(W'\) by replacing \(t\) by \(t'\), and let
\[
 K=.5h+.2\min(h,3.9z)+A_0,\qquad F'=6h-A_0 .
\]
Now reserve only for \(J\setminus\{k\}\). The same accounting gives \(W'<E(z,t')\). No internal pair reservation involves \(k\), so its gaps pay \(F'f\) and its row pays at least \(h^2-(h-3m)_+K\). Indeed the actual allowance exceeds \(K\) by at most \(1.113\lambda c_k\), absorbed by the exterior cost. For \(F'\ge0\) we obtain
\[
 W'+D_0\ge h^2+\min\{\Gamma(v,\min(F',3K))-hK,\ 
                         \Gamma(v-2h/3,F')\}.                  \tag{R34}
\]

**Exact continuum conclusion.** For \(z\ge4/5\), (R30) is impossible since \(W\ge0\). Up to \(A_0=.6\) maximize in \(t\) at \(A_0/.6\) and check the convex expression at the endpoints. Above that value use \(t=1\). On a closed box \([z,Z]\times[h,H]\) in \([.175,.8]\times[0,1]\), (R30) has upper bound \(E(z,\max(h,az/.6))\) by monotonicity at fixed \(t\). For (R31) subtract \(.225t(t-H)\) from \(E(z,t)\), maximizing at \(t=\max(h,(az+.225H)/1.05)\). Evaluate the remaining lower bound at \(Z,H\). For (R34) use \(0\le t'\le1-h\), maximizing at \(\min(1-h,az/.6)\). For (R33)–(R34) take \(1-Z-H/3\) for \(v\), \(R(2H/3-z)_+^2\) for the upper bound on \(D_0\), and the respective smaller endpoints for positive terms and larger ones for subtracted terms. Require \(h>0\) and nonnegative lower prices. The function \(\Gamma\) is increasing in each argument. Bisect a longest side whenever none of these tests closes the box, breaking ties on the \(h\)-axis. The lab certifies exactly 31 leaves by nonnegativity, 321 by (R31), 6,946 by (R33) and 216 by (R34), maximum depth 22. All comparisons are rational closed-box bounds. This proves the general rate.

### 3.3. PROVED · Triangle-free fibers

Use the linear allowance in §3.1 and \(a=49/200\). The lower bound in (R28) is \(B=\tfrac12-\tfrac12(1-az)_+^2\). As in T48 (R22), for \(m_i>0\), triangle-freeness of the fiber forces the common term in (R29) to vanish. Thus \(D_i\le(1.5-a)z-p_i/2-f_i\), and \(D_i\le0\) for \(m_i=0\). In the positive subset of mass \(u\) let \(Q\) be internal arc mass, \(F'\) internal ordered gap mass, and \(R'\) unordered crossing gap mass. Put \(c=(1.5-a)z\). Keeping crossing gaps gives
\[
 D\le cu-u^2/2+Q-F'/2-R'.
\]
Here \(uR'\ge(1-u)Q\) since the sites missed by each outside sibling cover every internal edge. For \(u\le1/2\), \(Q-R'\le0\). Otherwise use weighted Mantel \(Q\le u^2/4\) to obtain \(D\le(c-1/4)u\). Consequently \(D\le\max(c^2/2,c-1/4,0)\), which suffices up to \(z=6/25\) by convex endpoint comparisons with \(B\).

For larger \(z\) use T48 (R24)–(R25), whose derivation keeps \(a\) symbolic and applies here since \(a\lambda<3\). Specifically the two bounds are
\[
 D\le\min\{(1-az)_+^2/6,\ (3/14)(1/3+(1-a)z)^2\}.
\]
The second is at most \(B\) on \([6/25,4/7]\) by convex endpoint comparison. The first suffices thereafter since \((1-7/50)^2\le3/4\). This proves Theorem 3A.

### 3.4. KILLED · Local continuation at rate one

Consider the relaxation using the lower row price above, (R27), (R29), exterior rate bounds, and a continuation \(0\le H_i\le\min(v_i,\tau(p_i,z_i))\) for an arbitrary nonnegative allowance. Take two children \(i\to k\) of \(j\) with \(p_i=x,\ p_j=p_k=t=1-x\), \(0<x<1/2\). Set
\[
 z_i=0,\quad z_j=z_k=z=(2-x)/3,\quad
 M_i=M_k=z/\lambda,\quad U_i=U_k=0,\qquad
 b_i=x-t+az,\quad b_k=az .
\]
The sibling inequality binds because \(x+2t=3z\). Let \(H_i=v_i=0\) and \(H_k=\tau(t,z)\le v_k\). The child contributions minus the permitted head payment are at least \(x(1-2x)-az\), even without clipping the deficits. Thus the listed data cannot alone prove a rate with
\[
 a<\max_{0<x<1/2}\frac{3x(1-2x)}{2-x}=21-12\sqrt3,
\]
the maximum occurring at \(2-\sqrt3\). The two explicit allowances used above also respect the individual deficit bound by the head mass.

For the linear allowance at rate one, the iteration itself can supply almost the whole postulated payment in this numerical relaxation. Use \(x=1/4\) and a singleton chain of masses \(t/r,2t/r,\ldots,t\) ending at \(k\), with constant exterior demand \(z\), \(M=z,\ U=0\), and price \(-t/r\) at every site before \(k\). Starting at zero gives \(p_k H_k=t^2(1-1/r)/2\), and each earlier site stays below its allowance. Already \(r=4\) gives \(x(t-x)+p_k H_k>t^2/2\). This is a failure of an implication on numerical fibers. **OPEN.** No negative graph cut follows. The construction imposes neither a common realization of the exterior rows nor the head's own crossing inequality. Those constraints, or other relations across fibers, remain available at rate one.

### 3.5. KILLED · Expanded packing at an actual negative row

There is a strong prime \(K_4\)-free graph in which every out-neighborhood is sinkless, yet T48 (R26) fails for every \(\theta\) at one row, even with an actual law making that row negative.

Use four old blocks \(b\in\mathbb Z/4\) of size 15, with \(P_b(u)=\{(b,u+s):s=1,2,4,8\}\) modulo 15. Add one private vertex \(y_{bu}\) per old label, a cycle \(C=\{c_b\}\), and an apex \(i\). Put \(a_b=-2^b\) for representatives \(0,\ldots,3\). The complete exits are
\[
\begin{aligned}
 O_{bu}&=P_b(u)\cup\{y_{bu}\},\\
 O_{y_{bu}}&=\{i,c_b\}\cup P_b(u+1)\cup P_{b+1}(a_{b+1}),\\
 O_i&=C,\qquad O_{c_b}=\{c_{b+1}\}\cup\bigcup_{d\ne b}P_d(a_b).
\end{aligned}
\]
The old squares arise by doubling, and distinct squares in one block meet in at most one site by uniqueness of nonzero ordered step differences. A cycle vertex avoids its own block. In an old neighborhood the private vertex hits one square site. In a private neighborhood \(i\to c_b\) feeds into one site of the second square. In a cycle neighborhood the successor hits one site of each shared square. All these neighborhoods are sinkless and triangle-free in the underlying graph, as is the apex neighborhood. The lab certifies every incidence, excludes loops, opposite pairs and directed triangles, and checks strong connectivity in both directions at the apex. To certify primeness it starts from each pair and repeatedly includes all exterior distinguishers in either direction. Every closure is the full 125 vertices, so no pair can belong to a proper module.

At \(i\), a probability satisfying (R26) must be supported on \(C\). The apex and private columns have zero allowed load, and every old vertex hits such a private column. Over the four cycle columns the average \(B^T\mu\) is one, forcing \(1+\theta\le3\theta\). Over the four old zero labels it is \(9/4\), since every cycle row hits three of them. Thus \(9(1+\theta)/4\le3\), incompatible with \(\theta\ge1/2\).

For an actual price take \(p_i=1/100,\ p_{c_b}=1/12,\ p_{y_{bu}}=1/2\), old zero masses \(19/250\) and all other old masses \(1/10000\). Start with \(L=B/3\), fix column \(i\), and scale all other entries in each row by the common factor bringing that row to \(1/3\) on \(p\). The lab checks that each factor is in \((0,1]\). For either \(X=C\cup\{i\}\) or \(X=V\),
\[
 b_i=2p_i-1+3p(F_i)=-32/625.
\]

**PROVED · Paying the target from its own rows.** All cuts still pass for every law on this support. Each other row contains a whole old square whose uniform probability has maximum \(B^T\)-load at most \(6/4\), by the two-step multiplicity bound on old sites and the private incidence on new ones. Thus \(b_v\ge2p_v\) there by T44 §2.1. At the apex, averaging \(Bp\ge\mathbf1\) on \(C\) gives \(1\le p(C)+3p(F_i)\), so T44 (R1) gives \(b_i\ge p_i-x(C)\). The resulting deficit is at most \(x(C)^2/4\le\sum_C x_v^2\).

More generally, suppose every row outside an exceptional set has this local packing. Give each exceptional \(i\) a terminal component \(H_i\subseteq O_i\) disjoint from the exceptional set and a probability \(\pi_i\) there. Extend \(h_i=B[H_i]^T\pi_i\) by zero. Then \(h_i\le3\) entrywise, and all exits from the component to its exterior lie in \(F_i\). Consequently \(1\le h_i^Tp+3p(F_i)\) and \(b_i\ge p_i-h_i^Tx\) for \(i\in X\). Its possible cost is at most \(\|h_i\|^2\sum_{v\in H_i}x_v^2/4\) by completing a square and Cauchy. Thus \(\sum_{i:v\in H_i}\|h_i\|^2\le8\) at each ordinary row suffices for every cut. **OPEN.** General sinkless supports need not come with this assignment.
<!-- /S3 -->

