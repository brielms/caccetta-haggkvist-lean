# Turn 38 · Contact sets, relay cuts and maximum-mass rigidity

**OPEN — unrestricted CH.** A legal graph is a finite loopless oriented graph of directed girth greater than the integer \(q\ge3\). Adjacency has tail rows. No assertion of existence of a first failure is made. Use
\[
 k=q-1,\quad h=q-2,\quad m=qh=k^2-1,\quad N=n-1,\quad
 C=J-I,\quad F=C-A-A^T,\quad B=I+qA,\quad K=B-J .
\]
Write \(O_i,I_i,F_i\) for successors, predecessors and nonadjacent distinct vertices, and \(a(S)=\sum_{i\in S}a_i\). The two failure tests are \(Kx>0\) for a nonnegative weight and
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx<b^2,\qquad x,b\ge0.
\]
[Turn 35](dag_turn35_uhp_datg.md), abbreviated T35, §1 proves \(n_V\le n_{\rm CH}\) for the least failing orders and explains passage to ordinary CH. The [lab](dag_turn38_uhp_datg_lab.py) checks the algebra and finite experiments. Proofs with unbounded quantifiers are given here.

## 1. PROVED · Maximum-mass rigidity at three

**Classification.** Suppose \(q=3\), the underlying graph is \(K_4\)-free, and
\[
 p>0,\qquad \mathbf1^Tp=1,\qquad Bp=B^Tp=\mathbf1.
\]
Then the graph is a singleton, the interval \(C_7^{1,2}\), or a directed square in which any independent set of cells, possibly empty, is replaced by directed squares with complete external joins. In particular the only prime graphs are the singleton, \(C_4\) and \(C_7^{1,2}\). Neither saturation nor a mass-ratio bound is needed. A module is a set with uniform external incidence in both directions. Prime excludes proper nonsingleton modules.

### 1.1. PROVED · A source component at a maximum

In a nonsingleton graph every vertex has successors and predecessors. All three masses on \(O_i,I_i,F_i\) equal \((1-p_i)/3\). For \(i\to j\) put
\[
 U_{ij}=O_i\cap O_j,\quad V_{ij}=I_i\cap I_j,\quad E_{ij}=F_j\setminus I_i,
 \qquad D_{ij}=p_j-p_i+3[p(U_{ij})-p(E_{ij})].
\]
Since \(I_i\setminus V_{ij}\subseteq F_j\) by legality, equivalently
\(D_{ij}=2(p_j-p_i)+3[p(U_{ij})-p(V_{ij})]\).
For a transitive triple \(a\to b\to c,\ a\to c\),
\[
 D_{ab}\le p_c-p_a\le D_{bc}.                                      \tag{1}
\]
Indeed \(U_{ab},V_{bc}\) are independent by four-clique exclusion. Legality and that independence give
\[
 O_c\subseteq(O_b\setminus U_{ab})\sqcup E_{ab},\qquad
 I_a\subseteq(I_b\setminus V_{bc})\sqcup(F_b\setminus O_c).
\]
Take masses, using \(p(F_b\setminus O_c)=p(F_b)-p(O_c)+p(U_{bc})\).
Equality on either side is equality of the corresponding sets, by positivity. This is T35 (31)–(32) in the balanced case.

Choose \(c\) with \(p_c=M=\max p_i\), and let \(T=I_c\). For **every** \(b\in T\),
\[
 D_{bc}\le M-p_b.                                                   \tag{2}
\]
If \(U_{bc}\) is empty use the first formula. Otherwise choose any \(z\in U_{bc}\) and apply (1) to \(b,c,z\). Thus every arc \(a\to b\) of \(T\) has \(p_a\ge p_b\). Equality forces equality in the second containment above.

Take a source strongly connected component \(H\) of \(T\), meaning it receives no arcs from the other components. If \(H=\{b\}\), then \(V_{bc}=\varnothing\) and
\[
 2(M-p_b)+3p(U_{bc})\le M-p_b.
\]
Hence \(p_b=M\) and both common sets are empty. Call this a clean maximum predecessor.

Otherwise masses are constant along \(H\). For every \(b\in H\) take an internal predecessor \(a\in H\). Every gap of \(b\) in \(T\) lies in \(F_b\setminus O_c\subseteq I_a\), hence in \(H\). So all of \(H\) sends to all of \(T\setminus H\). An arc within \(H\), a vertex of this difference and \(c\) would give a four-clique. Consequently \(T=H\). On each internal arc the equality containment gives \(I_b\setminus T\subseteq I_a\setminus T\). Strong connectivity gives a common external predecessor set \(Z\subseteq F_c\).

### 1.2. PROVED · The nonsingleton component gives a square quotient

Set \(R=O_c,\ E=F_c\setminus Z,\ e_0=p(E),\ t=p(T)=p(F_c)=p(R)\). Every \(b\in T\) has an internal predecessor. Thus (2) is an equality and \(p(U_{bc})=e_0\) since \(E_{bc}=E\). Every \(b\) hits all of \(E\). Indeed nothing in \(E\) hits \(b\), and a gap there would belong to \(I_a\) for an internal predecessor \(a\) by equality in (1), contradicting the definition of \(Z\). If \(Z\) were empty then every \(b\) would hit all \(R\), impossible by a four-clique on an internal edge, \(c\) and a vertex of \(R\).

Fix \(b\in T\). Every \(z\in Z\) sends to all \(T\), and receives nothing from \(E\cup U_{bc}\) by the walk \(z\to b\to E\cup U_{bc}\). It is a gap of \(c\). Hence
\[
 p(I_z\cap Z)\ge p(I_z)-(t-e_0),\qquad
 p(O_z\cap Z)\le p(O_z)-t .
\]
Multiply by \(p_z\) and sum. Internal incoming and outgoing traffic agree, so \(e_0=0\). The exterior exits of \(T\) are now precisely \(\{c\}\), and the exterior predecessors are \(F_c\). Balancing the total traffic of \(T\) gives \(M=t=1/4\). The set \(R\) receives completely from \(c\), has no incidence with \(T\), and can send externally only to \(F_c\). Balance forces \(R\to F_c\) complete since the available product mass is exactly \(t^2\).

After division by its mass, each cell has a balanced tight law by subtracting the complete neighboring cell's contribution. Each is triangle-free in the **underlying** sense because of the exterior universal neighbor. Thus every inner edge has both common sets empty. On such an edge \(i\to j\), the inclusion \(O_j\subseteq F_i\) gives \(p_j\ge p_i\), and \(I_i\subseteq F_j\) gives the opposite comparison. Every nonsingleton cell therefore has a cycle of equal-mass edges with both common sets empty.

### 1.3. PROVED · The cycle finishes both cases

If no nonsingleton component occurs while taking successive clean maximum predecessors, finiteness gives just such a cycle in the whole graph. On a cycle of length \(l\), number the vertices in arc order. By the equal masses,
\(O_{i+1}=F_i,\ I_i=F_{i+1}\). For any column \(x\), on or off the cycle,
\[
 F_{i-1,x}+F_{i,x}+F_{i+1,x}=1-[i=x].
\]
Summing gives \(3\mid l-1\) on the cycle and \(3\mid l\) if any outsider exists. Thus the cycle is spanning. With \(l=3d+1\), column zero starts with gaps zero at \(-1,0,1\). The recurrence gives \(A_{i0}=F_{i-1,0}=1\) exactly at \(3,6,\ldots,3d\), and similarly for each column. Relabeling \(i\mapsto di\bmod l\) gives forward steps \(1,\ldots,d\). In the cell case triangle exclusion forces \(d=1\). On the whole graph four-clique exclusion forces \(d\le2\). Adjacent expanded cells would give a four-clique from two internal edges, and all other listed choices work by the complete joins, with each cell of mass \(1/4\). The lab checks primeness of both intervals by starting at each pair and adjoining every vertex that distinguishes two members in either direction. Any containing module must include every such addition, and each closure fills the graph. This proves the classification and in particular \(D\equiv0\) in the prime case, by direct inspection of the intervals. The signed defect on reversal changes sign by the second formula. The maximum argument avoids having to propagate positive and negative defects separately.

**PROVED — Branch 1 consequence.** T35 §§1.3 and 5.4 show that a zero diagonal of \(K^{-1}\) gives a prime balanced deletion and disjoint sets \(O,I_*\) of mass strictly above \(1/3\) with no arc from \(O\) to \(I_*\). The primeness step there uses smaller-order validity for a module and its contraction. Neither interval here admits these sets. Its unique law is uniform since \(B\equiv I\pmod 3\) is invertible. Each set needs at least \(d+1\) vertices, and adding the first \(d\) forward shifts to the first set gives at least \(2d+1\) vertices, since each successive shift grows the union until full. At most \(d\) remain. The singleton is immediate. Thus a four-clique-free deletion of this kind is excluded unconditionally in Branch 1.

## 2. PROVED · Two different returns at the same relay collision

Use \(q=3\), \(p>0,\ P=\sum p_i,\ 0\le L\le I/3+A,\ Lp=\mathbf1/3\). Here \(A\) is the actual positive off-diagonal support. A cut \(X\) is local-sink when each nonempty \(T_i=O_i\cap X\), \(i\in X\), has a sink in the induced graph. Fix any such selector \(\sigma\). Empty rows in this induced graph are called terminals. Write \(t_i=p(T_i),\ E_i=O_i\setminus X\) and
\[
 w_i=P-1/3-(L^Tp)_i-(Lp_X)_i,\qquad C(X)=\sum_{i\in X}p_i w_i ,
\]
with zero extension in \(p_X\). Neither proper CH nor \(P\ge1\) is assumed.

**Theorem.** If \(C(X)<0\), then for **every** selector some nonterminal head \(j\) and a set \(S\) of at least two of its children satisfy both conclusions below.

* There are internal returns \(i\to j\to y\to\sigma y\to i\), with \(i\in S\), of weighted average mass **greater than half** of \(t_j\), in the precise sense (6).
* For some \(v\in\{j\}\cup S\) there is a cycle
  \(x\to\sigma x\to v\to r\to x\) with \(r\in E_j\) and the other three vertices in \(X\). Also some child shares an exterior exit with \(j\).

In particular every cut of this kind with no such crossing cycle for one selector passes, with arbitrarily many internal four-cycles allowed. This includes the full cut. The two cycles can use different children.

### 2.1. PROVED · Prices and a larger transfer

Use \(D=I/3+A-L,\ \delta_i=(Dp)_i,\ \delta_i^X=(Dp_X)_i,\ \epsilon_i=(D^Tp)_i\). For \(j=\sigma i\) put
\[
 u_i=p((F_i\cap X)\setminus O_j),\quad
 c_i=p(E_i)+p(F_i\setminus X)-p(E_j),\quad
 Q_i=u_i+c_i+\delta_j+\delta_i^X+\epsilon_i .
\]
All are nonnegative. In particular \(O_j\) misses \(I_i\) and \(i\), and \(T_j\subseteq F_i\) by the sink choice. Expanding and subtracting the row equations gives
\[
 w_i=p(F_i)-t_i+\delta_i+\delta_i^X+\epsilon_i,\qquad
 3w_i=p_i-p_j+3Q_i                                             \tag{3}
\]
(the first holds at terminals too). If \(s=p(X)\), summing the cut gives \(s(P-1)+2\,{\rm out}-{\rm in}\) in capacities \(p_i L_{ij}p_j\). Since \({\rm in}\le(P-s)/3\), negativity forces \(s<1\). Then every vertex in \(X\) has an off-diagonal exit since otherwise \(p_i\ge1\).

**Averaging lemma.** In any nonempty induced set of mass \(M\), the minimum \(c\) of \(p_i+3p(O_i\cap{\rm set})\) is at most \(6M/5\). If \(c>M\) every vertex has a successor there. Write \(d_i,f_i\) for internal outgoing and gap masses, bars for averages with probabilities \(p_i/M\). At \(i\), averaging over its successors gives \(c\le3d_i/2+3f_i\), since orientation bounds the mean closed score within the successors by \(3d_i/2\), and their other exits are gaps of \(i\). As \(2\bar d=M-\overline{p_i}-\bar f\),
\[
 c\le3M/2-3\bar f/2,\qquad c\le3M/4+9\bar f/4 .
\]
Mix with weights \(3/5,2/5\). Applying the lemma in \(O_i\), some row spends at most \(2p(O_i)/5\) there. The remainder goes into \(F_i\). By (3),
\[
 3w_i\ge (3+2p_i)/5-3t_i .                                      \tag{4}
\]

For nonterminal \(i\), call \(y\in T_{\sigma i}\) usable if it is terminal or \(\sigma y\) does not hit \(i\). Let \(e_i\) be the usable mass, zero at terminals. Let \(Z_y\) be the rows for which \(y\) is usable, \(X_y=p(Z_y)\). Thus \(Z_i\subseteq F_i\), and \(X_i\le u_i\) on nonterminals. Transfer with
\[
 \eta=4/3,\quad \alpha=3-\eta=5/3,\quad b_i=3w_i-\eta X_i+\eta e_i .
\]
Double counting gives \(\sum_X p_i b_i=3C(X)\). Terminals have \(3w_i\ge3X_i\), hence \(b_i\ge(3+2p_i)/9>p_i/2\) by (4) and \(p_i<1\). On other rows mix \(3w_i\ge p_i-t_i+3X_i\) and (4) in proportions \(4/9,5/9\). This gives
\[
 b_i\ge p_i-p_{\sigma i}+\alpha X_i+\eta e_i,\qquad
 b_i\ge(1+2p_i)/3-19t_i/9\ge(1+2p_i-7t_i)/3 .
\]

Mark rows with \(b_i<p_i/2\). Group their deficits by selected head. Since the total is negative, some \(j\) with marked children \(S\) has, with \(p=p_j\) locally and \(v=p(S)\),
\[
 D_j=\sum_{i\in S}p_i(p_i/2-b_i)>p\max(p/2,b_j).                 \tag{5}
\]
For siblings use \(m_i=p(O_i\cap S),\ f_i=p(F_i\cap S)\). Sibling gaps are disjoint from \(Z_i\) since a sibling selects \(j\) which cannot hit \(i\). Thus \(u_i\ge f_i+X_i\). Also \(\delta_i^X\ge(m_i+p_i/3-u)_+\) with \(u=1/3-p\). Put \(W_i=p_i/6+f_i+(m_i+p_i/3-u)_+\) and \(E=v^{-1}\sum_S p_i(\eta e_i+\alpha X_i)\). Then
\(D_j\le v(p-E)-3\sum_S p_iW_i\).
Dropping the positive part and counting each pair gives \(D_j\le v(1-2p-E)-3v^2/2\le(1-2p)_+^2/6\), hence \(p<1/3\). Each single contribution is at most \(p^2/2\) by completing the square, so \(|S|\ge2\).

Here is the layer estimate used in T35 (29). For \(d_i=p_i/2+p(I_i\cap S)\) one has \(W_i\ge v-u-d_i\). Inside \(\{W_i\le r\}\) take a vertex minimizing the analogous \(d'_i\) there. With no predecessor there \(d'_i=p_i/2\le3r\). Otherwise average over its predecessors to find one with half its own mass plus its incoming mass from those predecessors at most half their mass. Its remaining incoming neighbors in the low set are gaps of \(i\), whence \(d'_i\le(d'_i-p_i/2)/2+f_i\le d'_i/2+r\). So the mass above \(r\) is at least \(v-u-4r\), also true for an empty low set. Integrate and maximize in \(v\) to get
\[
 \sum_S p_iW_i\ge(v-u)_+^2/8,\qquad 3D_j\le(1-3p)R+2R^2,\quad R=(p-E)_+.
\]
A terminal head has \(3b_j\ge1+2p/3\), whereas \(3D_j\le p(1-p)\). Otherwise \(E\ge2t_j/3\) would allow \(R=(p-2t_j/3)_+\) as upper bound. Compare the resulting convex decreasing function with \(p\max(3p/2,1+2p-7t_j)\). At zero the difference is \(-3p^2\), and at the breakpoint \(t_*=(1+p/2)/7\) it is negative, since for positive \(R\) the difference times 882 is \(-2243p^2+772p-68<0\). Beyond the breakpoint use monotonicity. This contradicts (5). Hence
\[
 \boxed{\quad \frac1v\sum_{i\in S}p_i
   \sum_{\substack{y\in T_j,\ T_y\ne\varnothing\\\sigma y\to i}}p_y
   >\frac{t_j}2+\frac5{4v}\sum_{i\in S}p_iX_i .\quad}             \tag{6}
\]

### 2.2. PROVED · Exterior targets of the same collision

Fix this \(j,S\). For the rest of §2 divide all linear mass quantities by the old \(p_j\), quadratic quantities by its square. The row target becomes \(L_*=1/(3p_j^{\rm old})\), and \(p_j=1\). Write \(D=D_j\) in the new units, and
\[
 B_i=p_i/2+3Q_i-\eta X_i+\eta e_i,\qquad
 0\le B_i<1,\quad D=\sum_S p_i(1-B_i)>\max(1/2,b_j).
\]
Set \(R_k=E_j\cap E_k,\ \rho_k=p(R_k),\ \rho=\max_{k\in S}\rho_k\).

For \(i\to k\) in \(S\), restrict to any \(S'\subseteq S\) containing \(i,k\), and write \(m'=p(O_i\cap S')\), \(t'=p(O_k\cap O_i\cap S')\). Then
\[
 p_i+3m'-p_k-3t'\le3Q_i+3\rho_k.                                \tag{7}
\]
Indeed \(T_k\setminus T_i\subseteq(F_i\cap X)\setminus O_j\) by triangle exclusion and the choice at \(k\), so \(t_i-t_k\ge m'-t'-u_i\). If \(z_l=\sum_{r\notin X}L_{lr}p_r\), then \(t_l=L_*-p_l/3+\delta_l^X-z_l\). Every exterior exit of \(k\) outside \(E_j\) is an exit or gap of \(i\), of total mass at most \(c_i\) since \(E_j\) is also among those exits or gaps. Thus \(z_k-z_i\le c_i+\rho_k\), proving (7).

Put \(d_i=m_i+f_i/2-3Q_i+\eta X_i-\eta e_i\). If \(m_i>0\), use the averaging lemma on \(O_i\cap S\) in (7) to get \(3Q_i\ge p_i+9m_i/5-3\rho\). Use this for \(5/9\) of the price and \(Q_i\ge f_i+X_i\) for the rest. Thus \(d_i\le5\rho/3-5p_i/9-5f_i/6-\eta e_i\). If \(m_i=0\), \(d_i\le0\). Counting sibling pairs once and maximizing the quadratic in \(v\) gives
\[
 D=1/2-(v-1)^2/2+\sum_S p_i d_i\le1/2+5\rho/3+25\rho^2/18.      \tag{8}
\]
In particular \(\rho>0\).

Suppose the stated crossing cycle does not exist for \(v\in\{j\}\cup S\). Let \(t=t_j,\ h_0=\sigma j,\ H=p_{h_0}\le t\), and
\[
 U=\bigcup_{k\in S}(T_k\cap F_j\cap O(R_k)),\qquad
 a=p(U),\qquad \Delta=a-t,
\]
where \(O(R)\) is the union of exits. No \(d\in U\) hits a sibling \(i\), by \(i\to j\to r\to d\to i\). No \(r\in E_j\) hits \(Z_j\), or any \(d\in X\) with \(\sigma d\to j\), by \(d\to\sigma d\to j\to r\to d\). In particular \(U\cap Z_j=\varnothing\).

For \(\rho_k>0\), every \(r\in R_k\) misses \(Z_k\) and all \(y\in T_j\) returning for \(k\), by \(y\to\sigma y\to k\to r\to y\). These disjoint subsets of \(F_k\) have masses \(X_k,t-e_k\). Choose a row in \(R_k\) with rate into \(R_k\) at most \(\rho_k/2\) by averaging with the diagonal cap. Its remaining exits are in \(E_k\setminus R_k\), in \(F_k\) with the indicated losses, or in \(U\). Indeed it cannot hit \(k,j\), or a predecessor of either, and \(T_k\cap O_j=\varnothing\). Therefore
\[
 L_*\le \rho_k/2+p(E_k)-\rho_k+p(F_k)-X_k-t+e_k+a .
\]
Insert \(p(E_k)=L_*-p_k/3+\delta_k-t_k\), (3) and \(b_k<p_k/2\), discarding \(\delta_k^X+\epsilon_k\). This gives
\[
 a>p_k/6+\rho_k/2+5X_k/9+t-5e_k/9 .                             \tag{9}
\]
It holds with \(\rho_k\) replaced by the mass of any nonempty subset of \(R_k\) by averaging on that subset. If \(h_0\) is not returning for \(k\) and hits the whole subset, add \(H\) on the right. It is an additional lost target in \(T_j\subseteq F_k\), outside \(Z_k\) and \(U\).

### 2.3. PROVED · Charging the head and excluding the crossing-free case

Let \(v_\tau=p(\{i\in S:B_i\le\tau\})\) for \(0\le\tau\le1\), so \(D=\int_0^1 v_\tau\,d\tau\). In any nonempty subset of \(S\) a vertex of minimum incoming mass there has that mass at most \(2f_i\). For positive incoming mass, average over its predecessors as in the earlier layer estimate, this time without the half diagonal. All additional incoming neighbors of the selected predecessor are gaps of \(i\). Reverse for minimum outgoing mass.

In the low set choose such a minimum incoming vertex \(i\). Put \(g_i=p(F_i\cap U)\). Since no member of \(U\) hits \(i\),
\[
 t_i\ge m_i+1+a-g_i,\qquad g_i+\delta_i^X\ge m_i+p_i/3-u,\qquad u=L_*-1-a.
\]
Here \(U,S,\{j\}\) are disjoint. \(Z_i\) can overlap \(U\) but misses sibling gaps. Hence \(B_i\ge p_i/2+3f_i+(5/3)(g_i+\delta_i^X)\). Consequently
\[
 v_\tau\le p_i+m_i+3f_i\le u+3\tau/5+11p_i/30+6f_i/5\le u+8\tau/5 .
\]
For an empty low set use the positive part. Integration gives
\[
 D\le4/5\quad(u\le0),\qquad D\le L_*-1/5-a\quad(u\ge0).         \tag{10}
\]

Now let \(m'\) be the outgoing mass of \(i\) in the low set alone. If zero, \(v_\tau\le p_i+3f_i\le2\tau\). Otherwise choose \(k\) with minimum outgoing mass within that neighborhood. Thus \(t'\le2f_k\) in (7) for the low set, and
\[
 v_\tau\le 2p_i/3+3f_i+Q_i+t'+p_k/3+\rho_k.
\]
The first three terms are at most \(4\tau/3\) by \(Q_i\ge f_i+X_i\). If \(\rho_k=0\) the remaining terms are at most \(2\tau/3\). Otherwise (9) and \(3f_k+(4/3)e_k\le\tau\) bound them by \(2\Delta+5\tau/6\). Integrating \(2\tau+(2\Delta+\tau/6)_+\) gives
\[
 D\le\begin{cases}13/12+2\Delta&\Delta\ge0,\\
 1+(1+12\Delta)_+^2/12&\Delta<0.\end{cases}                     \tag{11}
\]

Finally choose a row in \(E_j\) spending at most \(p(E_j)/2\) there. It misses \(Z_j\). Its other exits lie in \(T_j\) or \(F_j\setminus Z_j\). Thus \(L_*\le p(E_j)/2+t+p(F_j)-X_j\). Also \(U\setminus T_{h_0}\) is charged in \(Q_j\) outside \(Z_j\), while \(U\cap T_{h_0}\) is usable for \(j\). Using (3) and \(U,Z_j\subseteq F_j\) disjoint gives four simultaneous lower bounds
\[
\begin{aligned}
 b_j&\ge 3L_*/2+1/2-9t/2+5X_j/3+4e_j/3,\\
 b_j&\ge1-H+3a-5e_j/3+5X_j/3+3c_j,\\
 b_j&\ge1-H+4a/3+3c_j,\\
 b_j&\ge3\Delta+4e_j/3+5X_j/3 .                                \tag{12}
\end{aligned}
\]

If \(H>a\), then \(\Delta<0\). For any \(k\) with \(\rho_k>0\), \(h_0\) cannot return for \(k\) since \(a>t-e_k\) by (9). Thus \(e_k\ge H\) and \(H<3/4\) by \(B_k<1\). Nor can \(h_0\) hit any member of \(R_k\), by the strengthened subset version of (9). Consequently \(c_j\ge\rho\). Using (9) at a maximizer of \(\rho_k\) gives \(a>4H/9+\rho/2,\ \rho<5/6\). By (12),
\(b_j>1-11H/27+11\rho/3\ge25/36+11\rho/3\), strictly above (8) for \(0\le\rho\le5/6\).

In the remaining case \(H\le a\), (12) gives \(b_j\ge1+a/3\), so (10) forces \(L_*>b_j+1/5+a\). Mix the second line of (12) with the first, then with the fourth, each time in proportions \(4/9,5/9\). Use \(H\le t\). The first mix gives \(b_j\ge5L_*/6+13/18-29t/18+4\Delta/3\). After substitution the two bounds are
\[
 b_j>16/3-14t/3+13\Delta,\qquad b_j\ge4/9+8t/9+3\Delta .
\]
For \(\Delta\ge0\), (11) forces \(t>51/56+33\Delta/14\) and \(t<23/32-9\Delta/8\), impossible. For \(\Delta<0\), (11) and \(b_j\ge1+a/3\) force \(\Delta>-1/12,\ a<1/4\), hence \(t<1/3\). Yet the first bound with \(b_j<13/12\) forces \(t>19/28\). This proves the theorem.

**OPEN — coupled returns.** A crossing cycle can invalidate the lost-target subtraction in (9), the common charge of \(U\) or a head bound in (12). The proof supplies no sign in that case. It uses no minimum-total-mass assumption, including during the normalization.

### 2.4. PROVED · Where proper CH strengthens the conclusion

Suppose weighted CH holds on every proper induced set. Then a possibly different marked fiber at the same selector satisfies both the crossing conclusion and
\[
 \frac1v\sum_{i\in S}p_i(t_j-e_i)>
 \frac59t_j+\frac1v\sum_{i\in S}p_i X_i .                       \tag{12a}
\]
Here are the details of the change in constants. Use \(\eta=\alpha=3/2\). In each \(O_i\) the internal rate can be chosen at most \(p(O_i)/3\), giving \(3w_i\ge(2+p_i)/3-3t_i\). Thus terminals have \(b_i\ge(2+p_i)/6\), and the half-and-half mixture gives \(b_i\ge(1+2p_i)/3-2t_i\). This suffices for the same layer argument through (5), including exclusion of a terminal head. The conclusion \(E<2t_j/3\) now gives (12a).

Use the normalized notation again. Under absence of a crossing, (7) with CH on \(O_i\cap S\) gives \(3Q_i\ge p_i+2m_i-3\rho\) when \(m_i>0\). Thus \(d_i\le3\rho/2-p_i/2-f_i-\eta e_i\) there and
\(D\le1/2+3\rho/2+9\rho^2/8\). In (9) replace both \(5/9\) coefficients by \(1/2\). In the first layer bound use
\(B_i\ge p_i/2+3f_i+3(g_i+\delta_i^X)/2\),
so \(v_\tau\le u+2\tau/3+p_i/3+f_i\le u+4\tau/3\) for a nonempty low set. This gives \(D\le2/3\) for \(u\le0\) and \(D\le L_*-1/3-a\) otherwise. In the second layer the last terms with \(\rho_k>0\) are at most \(2\Delta+2\tau/3\), since \(3f_k+3e_k/2\le\tau\). Thus \(D\le1+2\Delta_+\).

In (12) replace \(5/3,4/3\) by \(3/2\) in the transfer terms, including the third line's coefficient of \(a\). If \(H>a\), the same lost-target argument yields \(H<2/3,\ \rho<2/3,\ c_j\ge\rho,\ a>H/2+\rho/2\). Hence \(b_j>5/6+15\rho/4\), above the new bound on \(D\). Otherwise \(b_j\ge1+a/2\), forcing \(\Delta>0\) and \(L_*>b_j+1/3+a\). Mix the second and fourth head bounds equally to get \(b_j\ge1/2+t+3\Delta\), whence \(t<1/2-\Delta\). Mix the second and first equally to get \(b_j\ge3L_*/4+3/4-5t/4+3\Delta/2\), hence \(b_j>4-2t+9\Delta\), impossible. All uses of proper CH are on the two specified kinds of internal neighborhoods. The original theorem requires neither.

## 3. PROVED / BARRIER · Branch 2, in both density regimes

Assume \(n=n_V<n_{\rm CH}\), so weighted CH holds on every induced set and in reverse. At threshold one minimize \(V\), maximizing the number of contacts \(E=\{i:s_i=0\}\) among minimizers. Set
\[
 t=qx,\quad y=(\mathbf1-At)_+,\quad s=(At-\mathbf1)_+,\quad
 Y=\sum y_i=1-\delta,\quad W=\sum t_i,\quad b=W-1,\quad U_s=\sum s_i.
\]
Here \(b\) denotes a derived scalar. Write \(D=\max d_i^+\) and \(d_0=\min d_i^+\). We recall from T35 §§1,3 that all weights are positive by deletion, every row has a gap and a positive-residual predecessor by strong connectivity, triangle exclusion and stationarity. In particular \(t_i<1\). The equations and mass bounds are
\[
 Ft=mA^Ty,\quad t_i+(A^T(t+my))_i=b+y_i-s_i=:D_i,\qquad
 k-Y/(kd_0)<W<q[1+(q+1)h]/k.                                  \tag{13}
\]
The equations follow by differentiation and pairing with the minimizer. For the mass bounds see T35 (17). In particular \(b>1/2\). Counting columns gives \(\sum D_i\le b B_c\), where \(B_c=((D+1)W+mDY)/b=O_q(D)\).

### 3.1. PROVED · Rank restricted to the suppliers of a set

For \(S\ne\varnothing\) write \(J_S=E\cap\bigcup_{i\in S}I_i\), and let \(R_{E,S}\) be the row differences of \(A_{E,S}\) from a fixed row in \(E\). Then
\[
 n_{\ge-1}((A+A^T)_{SS})-1\le n_{\le0}(F_{SS})
 \le {\rm rank}\,R_{E,S}\le\min(|J_S|,|E|-1).                  \tag{14}
\]
Indeed \(F_{SS}=J-I-(A+A^T)_{SS}\), so restrict the indicated eigenspace to the centered hyperplane. For the other side T35 (23a) says that for nonzero \(z\) supported on \(S\), \(A_{E,:}z=c\mathbf1\) implies \(z^TFz>mYc^2\). Vary \(t\) by \(z\) and threshold by \(c\). The residuals on \(E\) are fixed. If the second variation vanishes one can move to a weight zero, threshold zero or new contact, all impossible by deletion, positive residuals or maximality of \(E\). This gives the dimension assertion. Also \(|E|\le B_c\).

Two columns on \(E\) cannot coincide, by testing their difference. In fact any induced union of disjoint cliques in \(S\) has at most \(1+\operatorname{rank}R_{E,S}\) labels, since on its centered space the gap form is minus the sum of squared clique totals. For an independent \(S\) the dimension argument alone gives \(|S|\le\min(|E|,1+|J_S|)\). A useful unconditional refinement is
\[
 |S|\le\min\bigl(2^{|J_S|}-1,\; |E|\bigr)\qquad(S\text{ independent}).
\]
The empty column is impossible by \(Ft>0\).

For \(0<\varepsilon<b\) take \(S=\{i:s_i\ge b-\varepsilon\}\). Then
\[
 |S^c|\le bB_c/\varepsilon,\qquad t(S)\le q\varepsilon/k,\qquad
 t(V\setminus O_i)\le\varepsilon\quad(i\in S).                    \tag{15}
\]
Use (13) then weighted CH on \(S\), as in T35 §3.2. Every supplier \(j\in J_S\) has
\[
 t_j+m y_j\le\varepsilon,\quad t(I_j)\le\varepsilon,\quad
 m y(I_j)\ge b-\varepsilon+t_i+y_j\quad(j\to i,\ i\in S).        \tag{16}
\]
The first follows from \(D_i\), the second from \(I_j\cap O_i=\varnothing\), and the third from \(O_i\subseteq(O_j\setminus\{i\})\cup F_j\), using \(s_j=0\). Thus the rank for the high rows must be supplied entirely by vertices with large incoming price and small incoming weight.

### 3.2. PROVED · Common exits and linear order bounds

**All \(q\), no \(K_4\).** Take \(\varepsilon=1/5\). Two distinct high rows have common exit set \(R\) of mass at least \(W-2\varepsilon>1\). If independent, every vertex of \(R\) would have \(y_i\ge1-2\varepsilon>1/2\). There are at least two since \(t_i<1\), contradicting \(Y<1\). Thus an edge within \(S\) would extend to a four-clique. By (14)–(15),
\[
 n\le bB_c/\varepsilon+\min(|E|,1+|J_S|)\le (1+5b)B_c.
\]

**At three, no \(K_5\).** Now take \(\varepsilon=1/100\). In fact the common exits \(R\) of any two high rows contain an underlying triangle. Write \(r=t(R)\), so \(r>37/25\). If triangle-free, the unordered edge mass inside \(R\) is at most \(r^2/4\). Indeed adjacent endpoints have disjoint neighborhoods there, so their weighted degrees sum to at most \(r\). Sum against edge products and use Cauchy. Since \(t^TFt=3(Y-\|y\|^2)<3\) and \(t_i<1\), we get \(r^2/2-r<3\), hence \(r<1+\sqrt7<73/20\). For one high row take any positive-residual predecessor \(j\). By (16), \(I_j\cap R=\varnothing\) and \(y(R)<(4-W+\varepsilon)/3\le(4-r+\varepsilon)/3\). Counting outgoing weight within \(R\) gives
\[
 r(1-2\varepsilon)\le r^2/4+\sum_{i\in R}t_i y_i\le r^2/4+y(R).
\]
Thus \((4-r)(r/4-1/3)<(2r+1/3)\varepsilon\), false at both endpoints of the indicated interval and hence everywhere by concavity of the difference. This proves the triangle assertion. Hence \(S\) is independent under \(K_5\)-exclusion, giving \(n\le(1+100b)B_c\). For \(K_4\)-free graphs at three even a **single** high row is impossible by the same proof with its own exit set.

**All \(q\), bounded independence in predecessor sets.** If every \(I_z\) has independence number less than \(l\ge2\), take \(\varepsilon=1/l\). Any \(l\) high rows have common exits of mass at least \(W-1>0\), so \(\alpha(S)<l\). A graph with at most \(D|S|\) undirected edges has an independent set of size at least \(|S|/(2D+1)\), by choosing the vertices first in their closed neighborhoods in a random ordering and using Cauchy. Thus
\[
 n\le lbB_c+(l-1)(2D+1).                                        \tag{17}
\]
This includes all line graphs of simple graphs with \(l=3\), as each neighborhood is covered by two cliques. The argument needs only the incoming neighborhoods and is independent of the ambient chromatic number.

**BARRIER — what interlacing loses.** For the line graph of the complete graph on \(r\ge5\) vertices let \(U\) be its unsigned vertex-edge incidence matrix, \(n=\binom r2\). Then \(UU^T=(r-2)I+J\), and the adjacency is \(U^TU-2I\), with eigenvalues \(2r-4,r-4,-2\) of multiplicities \(1,r-1,n-r\). Thus \(n_{\ge-1}=r,\ n_{\le0}(F)=r-1\). Even the kernel inequality holds abstractly with \(A_{E,:}\) replaced by \(U\) for fixed \(m\) and \(0<Y\le1\), once \(r\) is large. For \(Uz=c\mathbf1\), \(F=J+I-U^TU\) gives \(F[z]=\|z\|^2+(r^2/4-r)c^2\). One may orient by a total order to satisfy every girth restriction. These examples check the isolated rank and girth conditions. They have no claim to stationarity. Equation (17) defeats this obstruction on actual line-graph hosts.

**OPEN.** The argument supplies no uniform bound on independence in incoming neighborhoods or on clique size for a general candidate. These arguments do not prove \(n=O_q(D)\) unconditionally or improve the unrestricted exponent \(3/2\) of T35.

### 3.3. PROVED · A quadratic bound retaining individual arc information

The following test works for every first failure, including one that is not deepest. Put
\[
 r=\sqrt{m^2+m}-m,\qquad \ell=2(1-r),\qquad
 a_i=b+\frac{Y-y_i}{d_i^+}-t_i-my_i .
\]
By (13) on \(i\to j\), \(t_i+my_i\le b+y_j\), so \(a_i\ge0\). Then
\[
 \boxed{\quad b^2+\ell bY+\ell\sum_i\frac{y_i(Y-y_i)}{d_i^+}
 =1+mY+2t^Ts+\|t-r y\|^2+\ell\sum_i y_i a_i .\quad}              \tag{18}
\]
Indeed expand \(t^TFt=m(Y-\|y\|^2)\) using \(At=\mathbf1-y+s\) to get
\[
 1+mY-b^2+2t^Ts=\sum_i(my_i^2+2t_i y_i-t_i^2).
\]
The summand equals \(\ell y_i(t_i+my_i)-(t_i-r y_i)^2\) since \(r^2+2mr=m\). The coefficient \(\ell\) is best in this pointwise majorization, by \(t_i=r y_i\). Cauchy retains at least \((W-rY)^2/n\) in the square. There is a convenient rational version from \(t_i y_i-t_i^2=y_i^2/4-(t_i-y_i/2)^2\),
\[
 b^2+bY+\max(1/4,1/d_0)Y^2
 \ \ge\ 1+mY+2t^Ts+(W-Y/2)^2/n .                               \tag{19}
\]

**KILLED — graph realization of the T35 scalar ray.** At \(q=3,\ N=4d,\ d\ge4,\ \delta=d^{-4},\ U_s=1/d\) on an outregular graph, the summed stationary equation
\[
 (N-d)W=n+(md-1)Y+U_s                                          \tag{20}
\]
gives \(b\le4/3+1/(3d^2)\le65/48\), \(Y\ge255/256\). But \((65/48)^2+65/48+1/4<1+3(255/256)\), contradicting (19). This excludes even arbitrary locations and splitting of that slack total. It leaves the earlier scalar compatibility intact.

**PROVED — an open density range excluded with sublinear slack.** For any sequence of outregular data satisfying the first-failure equations and bounds (13), (18), (20) and T35 (16), with \(d\to\infty\) and \(U_s=o(d)\),
\[
 \limsup N/d\le 1+\frac{m+1}{b_*},\qquad
 b_*=\frac{\sqrt{\ell^2+4(1+m)}-\ell}{2}.                         \tag{21}
\]
Indeed \(Y\to1\) by T35 (16) and the upper mass bound. Hence (18) gives \(\liminf b\ge b_*\) and (20) gives the assertion. At three the upper endpoint is strictly below four. Equivalently, beyond this density range a positive linear total slack is necessary, with the exact finite bound from (18) and \(U_s=(N-d)b-(mY+1)d-\delta\). This does not assume one-sided ordinary negativity or bounded chromatic number.

**PROVED — ordinary face.** In the notation of T35 §3.3 take \(S_0<0\), \(t_0>0,\ y_0=\mathbf1-At_0\) signed, \(Y_0=1+S_0,\ b_0=\sum t_0-1,\ R=\|(y_0)_-\|_1\). The ordinary equations give \(Ft_0=mA^Ty_0\), \(Y_0>0\), \(\|(y_0)_-\|^2\le\delta+S_0\). On every arc with positive-price tail,
\(t_{0i}+m y_{0i}\le b_0+y_{0j}+mR\) by allowing all negative predecessors. Apply the same square identity on positive rows, bounding the summand on the others by \(m(y_{0i})_-^2\). This gives
\[
 1+mY_0-b_0^2
 \le\ell(Y_0+R)\bigl(b_0+mR+(Y_0+R)/d_0\bigr)+m(\delta+S_0).
\]
In particular (21) holds for a sequence of outregular data satisfying the ordinary-negative tests with \(n(\delta+S_0)\to0\), even without a bound assumed on \(U_s\). Indeed \(R\to0\), \(Y_0\to1\) and (20) holds with \(W_0,Y_0,0\) in place of \(W,Y,U_s\), so \(b_0>0\).

### 3.4. PROVED · A simultaneous test on the two price distributions

Here is a way to combine erasure, packing separation and reverse depth. Put \(\rho=\|(y-t)_+\|\), \(J_0=\{y=0\},\ T=J_0^c\). If \(J_0\ne\varnothing\), set \(z=t\,1_{J_0},\ z_0=\sum z_i,\ g=A^Tz\) and
\[
 E_T=-\delta(1+mY-2z_0)+z^TFz/m+\|g\|^2-\|(z+g)_{J_0}\|^2.
\]
T35 (22) at zero shift gives \(\rho\le\sqrt{E_T}+\|g_T\|\). At a deepest outregular failure one can also use the optimized (23) bound
\[
 \rho^2\le D_* /(N+\delta)\le\|s\|^2,
\]
where \(D_*\) is exactly T35 §3.4. Indeed \(s_i=0\) on the support of \((y-t)_+\), the shift in (23) is positive, and the subtracted terms in \(D_*\) are nonnegative by (20) and T35's degree identity. No depth estimate is imposed on an arbitrary first failure.

Take any probability \(\eta\) with \(B^T\eta\le\mathbf1\), supplied by CH. Every coordinate is at most \(1/q\) by an exit. The heavy set \(H=\{i:\eta_i>1/(q+1)\}\) has at most \(q\) members, is independent, and its exit sets are disjoint, by the very same constraints. Define \(L=V\setminus H,\ l=|H|\). Then
\[
\begin{aligned}
 q-W&\le kY/q-\frac{k\,y(L)}{q(q+1)}+\rho/\sqrt q-q\eta^Ts,\\
 W&\ge l-\sqrt l\,\rho,\qquad
 y(H)\le l(b+Y/d_0+\rho)/k^2,\\
 (l-1)(y(H)-\sqrt l\,\rho)&\le lm\,y(L)\quad(l\ge2).             \tag{22}
\end{aligned}
\]
For the first line use \(\eta^TKx\le0\) and \(q y-t=k y+(y-t)\), then Cauchy. For the second count \(H\) and its disjoint exits and use \(t_i+my_i\le b+Y/d_0\). For the last, \(t(H\setminus\{i\})\le(Ft)_i=m y(I_i)\le m y(L)\) for \(i\in H\). These tests act on the same prices as (18), and survive the singular case \(P=1\). When \(K\) is invertible they can be imposed together with strict copositivity of \(I-J/N-(k/h)(K^{-1}+K^{-T})\) from [Turn 32](dag_turn32_uhp_datg.md) §4. The ray exclusion already follows before imposing that additional condition.

### 3.5. PROVED · A strict cross-term test without a squared slack loss

When \(K\) is invertible let \(H=K^{-1},\ M=I-J/N-(k/h)(H+H^T)\), and \(f=Kx\). Write \(J_s=\{s>0\}\), \(R=qA_{J_s,:}H\), \(u=qH^TA^T\mathbf1/N,\ l=Nu-R^T\mathbf1\). Form the matrix
\[
 P_E=M+Nuu^T-R^TR-\frac{ll^T}{|E|-Y}.
\]
Then \(P_E\succeq0,\ \ker P_E=\mathbb R f\), and
\[
 f_+^TP_E f_-=f_\pm^TP_E f_\pm>0.                               \tag{22a}
\]
In particular some **oppositely priced pair** has
\[
 -1/N-(k/h)(H_{ij}+H_{ji})+Nu_i u_j
   >(R^TR)_{ij}+l_i l_j/(|E|-Y).
\]
This test keeps the actual inactive rows even for a large slack norm.

To see this, the active quadratic
\[
 \|(\rho\mathbf1-qAz)_E\|^2+(q/h)F[z]-Y\rho^2
\]
is positive semidefinite of nullity one. Near \((x,1)\) it dominates the clipped excess relative to \(Y\) and vanishes there. Any second null direction can be taken at fixed threshold by subtracting a multiple of \((x,1)\). Follow it toward a first weight zero or an inactive row reaching contact. An old contact cannot start clipping strictly since that would give value below \(Y\). The two endpoints contradict deletion and maximality of \(|E|\), respectively. Now substitute \(z=Hg\). The quadratic is
\[
 g^TMg+N(\rho-u^Tg)^2+\delta\rho^2-\|Rg-\rho\mathbf1\|^2,
\]
by expansion of the ordinary excess. Eliminate \(\rho\), whose coefficient is \(|E|-Y>0\), to obtain the asserted kernel. By T35 §3.4 any packing probabilities \(B^T\eta\le\mathbf1,\ Bw\le\mathbf1\) satisfy \(\eta^Tf<0<w^Tf\). The first sign is strict since \(x>0\) and \(K\) invertible, and the second follows from \(K^T(x+hy)+kf=h(\delta\mathbf1+s)\). Thus both parts of \(f\) are nonzero, proving (22a). Quantitatively, let \(\omega\) be the convex combination of the two probabilities annihilating \(f\). Then
\[
 f_+^TP_E f_-\ \ge\ \frac{(\omega^Tf_+)^2}{\omega^TP_E^\dagger\omega}>0 .
\]
Here the dagger inverts on \(f^\perp\) and is zero on the kernel. Apply Cauchy there. This combines the rank and price tests on one symmetric form, in addition to the one-sign tests for \(M\).

**OPEN.** Dense Branch 2 with substantial slack and unrestricted ordinary-negative failures have not been excluded.

## 4. PROVED · Simultaneous contact geometry of the two-cap problem

Use the auxiliary first zero of T35 §1.5. Here is the normalization and why it is available conditional on CH failure. Write \(w=qx,\ W=\sum w_i,\ D=F+(1-c)I,\ M=mc,\ \gamma=1+M,\ r=b\mathbf1-Aw\). Consider
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+D[w]/m-cb^2,\qquad
 w\ge0,\quad 0\le b\le W ,
\]
where \(D[v]=v^TDv\). At \(c=0\) it is positive on nonzero inputs. At \(c=1\) a pure weighted minimum gives a negative value at \(w=qp,b=1\) by T35 §1. Choose least order with a zero for \(0<c<1\) and then least such \(c\) across all legal graphs there, normalizing \(W=1\) for compactness. At this parameter the form is nonnegative, strictly positive on smaller nonzero supports since a zero weight cancels its whole row. At \(b=0,W\) its values are \(D[w]/m,\gamma D[w]/m\), respectively. Thus a zero is interior in weights and threshold. Rescale to \(b=1\) when convenient.

Set \(s=(-r)_+,\ t=(r-cw)_+,\ l=(r+s-t)/c,\ d=w-l,\ z=\gamma l+d,\ b'=W-b\). Differentiation gives the first line below, and \(D=J-cI-A-A^T\) gives the second:
\[
\begin{array}{ll}
 \sum l=b,\quad b\mathbf1-Aw=cl-s+t,& Dw=M(A^Tl-t),\\
 \sum d=b',\quad b'\mathbf1-A^Tz=cd+s-\gamma t,& Dz=M(Ad-s).    \tag{23}
\end{array}
\]
Thus the reverse problem has weights \(z\), split \(d,\gamma l\), errors \(\gamma t,s\) and threshold \(b'\). Since \(s\) is supported where \(l=0\) and \(t\) where \(d=0\), these are the actual clips. Reverse equality follows by homogeneity and stationarity. The auxiliary order need not coincide with either first-order branch.

### 4.1. PROVED · The same dual pays both errors

Let \(\mathcal G=\left(\begin{smallmatrix} A-C&kA\\kA^T&A^T-C\end{smallmatrix}\right)\).
A dual is \(X,Z,U,V\ge0\) with \(\sum(X+Z)=1,\ \mathcal G^T(X,Z)^T=-(U,V)^T\) in stacked notation. For every real \(\theta\) one has
\[
\begin{aligned}
 (X-kZ)^Tt+\theta(Z-kX)^Ts
  ={}&(1-c)(X^Tl+\theta Z^Td)+l^TU+\theta d^TV\\
 &+(k\theta-1)X^TDz/M+(k-\gamma\theta)Z^TDw/M.                  \tag{24}
\end{aligned}
\]
Indeed the forward score at \((l,\theta d)\) is \((1-c)l+k\theta s-t+(k\theta-1)Dz/M\), and the reverse is \(\theta(1-c)d+kt-\theta s+(k-\gamma\theta)Dw/M\) by (23). Pair with the dual. Both last coefficients are positive throughout \(1/k<\theta<k/\gamma\). In particular at \(\theta=q/(k+\gamma)\), with \(T_*=(X-kZ)^Tt,\ S_*=(Z-kX)^Ts\),
\[
 (k+\gamma)T_*+qS_*
 \ge(1-c)\left((k+\gamma)X^Tl+qZ^Td+(X^TDz+Z^TDw)/c\right)>0.     \tag{25}
\]
Thus the error must meet an actual dominance set, \(t_i>0,\ X_i>kZ_i\) or \(s_i>0,\ Z_i>kX_i\). For example
\[
 \max\{\|t\|_\infty,\theta\|s\|_\infty\}
 \ge\frac{(1-c)^2}{c(k+\gamma)}\min_i w_i
\]
by (25), \(z\ge w\) and the normalization. Both endpoints of (24) apply to the same dual as well. If both errors vanish the displayed input gives a strict game directly. This calculation uses no assumption that a first zero already has a game dual.

### 4.2. PROVED · Exact inertia and a simple determinantal root

Put \(S=\{s>0\},\ T=\{t>0\},\ E=(S\cup T)^c\). Choose a zero maximizing \(|E|\), breaking ties by maximizing the number of weak contacts \(i\in E\) with \(l_i d_i=0\). Reversal preserves both counts. Use the symmetric block matrix
\[
 R=\begin{pmatrix}\gamma D&D-MA\\D-MA^T&D\end{pmatrix},\qquad
 R_* = R[(T\cup E)_{\rm first},(S\cup E)_{\rm second}],
\]
where the last notation means the principal submatrix on the union of these two lists. In particular \(R(l,d)^T=-M(s,t)^T\).

**Theorem.** In positive, negative, zero order the inertia of \(R_*\) is
\[
                    (n,\ |E|-1,\ 1).                             \tag{26}
\]
In particular \(E\ne\varnothing\). Its kernel is exactly the restricted split ray's linear span. Holding the index sets fixed, \(c\) is a simple root of \(\det R_*(c)\). Both orientations obey these conclusions.

**Proof.** For \(0<c<1\), scalar completion of the square gives
\[
 \frac{\Phi_c}{c}
 =\max_{0\le a\le w}\{D[w]/M-b^2+2a^T(b\mathbf1-Aw)-c\|a\|^2\}.
\]
The optimizer is \(l\). Multiplication of the expression in braces by \(M\) gives
\(R[(a,w-a)]-M(b-\sum a)^2\), using brackets for quadratic evaluation. Fix \(a_S=0,\ a_T=w_T\), and maximize freely on \(E\). Near the zero, the strict rows retain their optimizing endpoints. Thus the relaxed maximum dominates the true objective and equals zero at the given input. It is the homogeneous quadratic
\[
 Q_E(v,\rho)=D[v]+m\|(\rho\mathbf1-Av)_E\|^2
 +2M v_T^T(\rho\mathbf1-Av)_T-Mc\|v_T\|^2-M\rho^2.              \tag{27}
\]
It follows that \(Q_E\succeq0\), with \((w,b)\) in its kernel.

Suppose the kernel had another direction. Subtract a multiple of \((w,b)\) to preserve total weight. Follow the resulting nonzero line to the first boundary of the weight/threshold domain or to the first new contact. Before such an event, a relaxed optimizer on \(E\) outside its box would give strictly negative true value by strict concavity, impossible. By linearity of the optimizer and feasibility for both small signs, all old weak contacts persist. A strict row reaching equality increases \(|E|\), and an interior split reaching a box endpoint increases the tie count. A domain boundary contradicts strict positivity there. Some event occurs in finite distance by compactness at fixed total. This proves nullity one.

Eliminating the free \(|E|\) variables with negative block \(-McI\) gives the inertia \((n,|E|,1)\) for the unmaximized form in \((w,b,a_E)\). Equivalently use coordinates \((a,w-a,b)\) on the indicated lists and eliminate \(b\), removing one negative square. This proves (26). For simplicity of the root, hold the split and \(b=\sum l\) fixed. The expression in braces has derivative
\(-\|w\|^2/M-mD[w]/M^2-\|l\|^2<0\).
The expression itself vanishes, so \(R_*'(c)\) is strictly negative on the kernel generator. A corank-one symmetric matrix has nonzero adjugate proportional to the projector on its kernel, proving the assertion by the determinant derivative. \(\square\)

### 4.3. PROVED · A simultaneous inverse and two rank restrictions

Let \(Q_{\rm all}\) have quadratic form
\(D[v]+m\|\rho\mathbf1-Av\|^2-M\rho^2\), and set
\[
 W_0(v,\rho)=((\rho\mathbf1-Av)_S,\;(\rho\mathbf1-Av-cv)_T).
\]
Then \(Q_E=Q_{\rm all}-mW_0^TW_0\). If there is any error, \(W_0(w,b)=(-s_S,t_T)\ne0\). Thus \(Q_{\rm all}\succ0\) and
\[
 D+m A^TA-\frac m{n-c}A^TJA\succ0,\qquad
 I-m W_0 Q_{\rm all}^{-1}W_0^T\succeq0                            \tag{28}
\]
with the latter of corank one and kernel spanned by the signed error vector. Use the two Schur complements of the block matrix with diagonal \(Q_{\rm all},I\) and off-diagonal \(\sqrt m W_0^T\). Both tests hold simultaneously after reversal, swapping \(S,T\) and replacing the errors as in (23). If error-free, \(Q_{\rm all}=Q_E\) already has nullity one. There is no entrywise inverse sign assumption in (28).

Write \(P_T=\operatorname{diag}(1_T),\ J_T=1_T1_T^T\). If \(A_{E,:}v=\rho\mathbf1,\ v\ne0\), (27) gives
\[
 v^T[D+M(J_T-cP_T-P_TA-A^TP_T)]v>M(\rho-v(T))^2 .              \tag{29}
\]
Indeed equality would require a multiple of the original ray. On that ray the premise would imply \(l_E=0\). This is impossible. If all of \(E\) were lower contacts, decreasing \(b\) slightly at fixed \(w\) would leave only strict rows. On that side the objective is a linear function of \(b\) plus a constant minus \(cb^2\), with zero derivative at the original point. This contradicts nonnegativity. Increasing \(b\) similarly excludes \(d_E=0\). Thus the number of nonpositive eigenvalues of the bracket is at most \(|E|-1\), by taking the kernel of the row differences as in (14). This holds simultaneously in reverse.

For each gap \(i,j\), put \(g=A_{E,i}-A_{E,j}\), \(a=1_T(i)-1_T(j)\), \(u=1_T(i)+1_T(j)\). The centered vector \(e_i-e_j\) cannot be radial. Minimizing (27) over \(\rho\) gives the strict separation
\[
 m\|g\|^2>c(2+Mu)+m(\mathbf1^Tg-ca)^2/(|E|-c).                  \tag{30}
\]
Thus equal columns must form a clique. For an independent set \(I_0\), a centered nonzero vector supported there with \(A_Ev=0\) would give negative (27) at \(\rho=0\). Hence \(|I_0|\le |E|+1\), improving to \(|E|\) if \(I_0\) meets \(E\) since a row vanishes on the set. The reverse imposes this on the same contacts using incoming rows.

**OPEN.** These restrictions leave nonzero errors possible at the level of the argument. No contradiction for all first zeros is inferred.

### 4.4. KILLED · Dropping incidence and girth in a vanishing-error claim

Both errors can survive **global** first-zero minimality on a matrix and every proper principal support, even with nonnegative gap entries. At \(q=3\) take the following rational matrix, which has opposite arcs and is **not legal**:
\[
 A=\begin{pmatrix}
 0&47327/216000&13243/40500\\
 1233/1600&0&47327/216000\\
 13/20&1233/1600&0
 \end{pmatrix},\qquad c=16/27 .
\]
At \(b=4/3,\ l=(1,1/3,0)^T,\ d=(0,5/9,5/3)^T\), (23) holds with \(s=(0,0,1/600)^T,\ t=(1/1000,0,0)^T\). Thus both errors are strict and the middle row is interior. Reversing label order transposes the matrix. The lab verifies (26)–(28), the simple root and the full identity (24) on each dual basis vector in both directions.

**PROVED — exact finite certificate for this control.** Normalize \(W=1\). For every nonempty principal support \(J\), recompute \(D\) there and consider all patterns in \(\{S,E,T\}^{J}\). Let \(Q\) be the matrix of (27) on that pattern, \(o=(\mathbf1,0)\). At any minimum with precisely that support and \(0<b<1\), the objective \(m\Phi_c\) is differentiable, including at clip contacts. Its value and first derivatives agree with the corresponding quadratic piece. Thus it suffices to solve
\[
 \begin{pmatrix}Q&-o\\o^T&0\end{pmatrix}
 \binom{(w,b)}{\mu}=\binom{\mathbf0}{1} .
\]
All \(4^3-1=63\) systems are invertible by the exact determinant checks. Keep positive weights, interior thresholds and the closed inequalities of the selected pattern. There are three feasible two-label solutions, all of positive value, and one full solution, the displayed zero scaled to \(b=3/8\). There are no singleton solutions. The objective equals \(\mu\) by pairing. Boundary thresholds are positive by §4, since \(F\ge0\). Finally \(\Phi_c/c\) decreases strictly with \(c>0\) at fixed nonzero input, by the maximization formula in §4.2 and the strictly decreasing common term \(D[w]/M\). Thus smaller parameters pass strictly on all supports. This kills an inference from two-sided minimality and curvature alone. It says nothing against a vanishing theorem that uses legal incidence or the existence of a game dual.

## 5. PROVED · Moving both inverse images in Branch 1

Assume the pure minimum of T35 §1, \(H=K^{-1}>0,\ p=B^{-1}\mathbf1,\ \lambda=B^{-T}\mathbf1,\ e=1-\sum p_i>0\). Then \(p=eH\mathbf1,\ \lambda=eH^T\mathbf1\). 
**BARRIER — scope of game exclusion.** [Track A Turn 33](dag_turn33_trackA.md) §2 Theorem 1 excludes a strict game on a graph satisfying both threshold assertions **on that graph**. Branch 1 supplies those assertions on proper deletions. On the full graph the forward excess at \(p,1\) and the reverse excess at \(\lambda,1\) both equal \(-e(1+q(1-e)/h)<0\), by the equalizer equations. The game implication on that graph therefore supplies no contradiction by itself. The following results force games under explicit hypotheses. Using them to exclude full Branch 1 candidates would require an additional argument, such as universal game exclusion.

### 5.1. PROVED · A corrected witness and a strict extension

For arbitrary \(a,b\ge0\) put \(r=Ha,\ l=H^Tb,\ \Delta=r-l\). For any signed correction \(d\) with \(t=l-d\ge0,\ z=r+d\ge0\), put \(R=\Delta-hd,\ \sigma=\sum_i(\Delta_i+d_i)\). Directly,
\[
 \mathcal G(t,z)^T=
 \binom{a+\sigma\mathbf1-kd-(I+A)R}
       {b-\sigma\mathbf1+kd+(I+A^T)R}.                           \tag{31}
\]
In particular it suffices that \(a+\sigma\mathbf1-kd>\|R_+\|_1\mathbf1\) and \(b-\sigma\mathbf1+kd>\|R_-\|_1\mathbf1\). These are a single linear feasibility test using positive-part epigraphs and scaling strict margins to one. The uncorrected choice loses exactly the two subset sums, which can be near the entire positive or negative mass.

Specialize to \(a=b=e\mathbf1\) and \(D=\|p-\lambda\|_1/2\). For \(u\ge0\) define
\[
 L(u)=\min\left\{\sum_{\Delta_i>0}\min(u,\lambda_i,\Delta_i/h),
                   \ \sum_{\Delta_i<0}\min(u,p_i,-\Delta_i/h)\right\}.
\]
Take \(d\) of the sign of \(\Delta\), with magnitudes at most the corresponding caps and positive and negative totals both \(L(u)\), reducing the larger side as needed. Then \(\sigma=0\) and \(\|R_\pm\|_1=D-hL(u)\). Hence
\[
 \boxed{\quad D<e+\max_{u\ge0}\{hL(u)-ku\}\quad}                  \tag{32}
\]
suffices. The maximum is a piecewise linear optimization over cap breakpoints and crossings of the two sums. The gain is strictly positive whenever each sign occurs more than \(k/h\) times, by taking \(u\) small. Retain the old closed endpoint \(D=e\) from T35 (5). Equality in (32) also suffices when the constructed inputs are strictly positive, by perturbing by a small multiple of \(\mathcal G^{-1}\mathbf1\), available by T35 (3). No claim about a weak witness on a zero-input face is needed.

**KILLED — optimality of the swapped test in positive-inverse algebra.** At four use \(C_9^{1,2}\) and add fractional entries \(A_{6,3}=A_{7,4}=A_{8,5}=1/20\) with labels starting at zero. Here \(H>0\), both ordinary Hessians are positive definite and both negative inverses \(T,T'\) of T35 §1.1 are strictly positive. In units of \(e\),
\[
 D/e=375421/253351,\quad \|\Delta\|_\infty/e=148080/253351 .
\]
Both swapped block minima divided by \(e\) are \(-7665/36193\). With \(d=\Delta/2\), both are \(31231/253351>0\). At three use \(C_{10}^{1,2,3}\) with added entries at \((4,0),(6,1),(6,2),(7,3),(8,4)\) of respective numerators \(2,1,7,1,5\) over 500. Here \(D/e=2211597051/1401617486\), the first swapped minimum divided by \(e\) is \(-96978862/700808743\), and \(d=\Delta\) gives minimum at least \(80225783/700808743\) in the same units. Both controls are fractional and have short directed cycles. They demonstrate strict improvement of the matrix test only. They do not certify proper validity or give legal CH examples.

### 5.2. PROVED / BARRIER · One dual, the boundary test and all deletions

Use the normalized dual of §4.1. Pairing (31) gives for every admissible correction
\[
 X^T(a+\sigma\mathbf1-kd)+Z^T(b-\sigma\mathbf1+kd)+U^Tt+V^Tz
 \le (\sum X_i)\|R_+\|_1+(\sum Z_i)\|R_-\|_1.                   \tag{33}
\]
The remainder is exactly the weighted sum of missing subset masses in (31). Thus (33) refines the simultaneous price comparison with nonuniform outputs, and all the constraints use the same four vectors.

For an explicit boundary normalization put \(g=(X,Z),\ j=(U,V)\) in stacked notation, \(W=(\mathcal G^T)^{-1}\mathbf1>0\) by T35 (3), \(B_0=\left(\begin{smallmatrix}kI&-I\\-I&kI\end{smallmatrix}\right)\),
\(\beta=\max g_i/W_i,\ (\widehat X,\widehat Z)=\beta W-g,\ \alpha=k/h,\ \Lambda=kg^TB_0j/h^2\).
Let \(a_0=(kU-V)/h,\ y_0=(k\widehat X-\widehat Z)/h\). If \(J_0=\{i:\widehat Z_i=0\}\ne\varnothing\), for every \(\rho\le\sum y_{0i}+\beta\),
\[
\begin{aligned}
 (1+\alpha\mathbf1^TW)\beta^2-2(\alpha+\rho)\beta
 \le{}&\|a_0\|^2+\Lambda+2\rho\mathbf1^Ta_0+N\rho^2\\
 &-\|(\rho\mathbf1+a_0-y_0)_+\|^2
 -\sum_{i\in J_0}(y_{0i}-a_{0i}-\rho)_+^2 .                    \tag{34}
\end{aligned}
\]
Indeed \(\mathcal G B_0=B_0\mathcal G^T\), whence \(W^TB_0j=-h\). The common cost in T35 (7) is \(k(\beta W-g)^TB_0(\beta\mathbf1+j)/h^2=\alpha(\beta^2\mathbf1^TW-2\beta)-\Lambda\). Substitute \(a=\beta\mathbf1+a_0\) and shift \(-\beta+\rho\) there. If only \(\widehat X\) has a zero use the reversed inequality. This avoids assuming a common zero or a sign on \(\Lambda\).

For clarity, one can further charge the slack in (33) using T35 (9). For any \(c_0\ge0\) nonzero let \(v=Hc_0\), and write \(L_i(c_0,\tau)\) for the explicit expression T35 (8). The same dual obeys
\[
 X^Tc_0+(U+V)^Tv\le
 -\frac1{2\alpha}\sum_i\frac{Z_i}{v_i}\sup_{\tau\le\sum v_i}L_i(c_0,\tau).
\]
Consequently the right side bounds \(X^Tc_0+\min_i(v_i/\max(t_i,z_i))(U^Tt+V^Tz)\) from above, ignoring zero denominators for nontrivial input. Here \(U^Tt+V^Tz\) equals the negative pairing of the exact scores in (31), and the transpose supplies a second family. These are simultaneous restrictions in addition to (34). **OPEN.** They do not show that every positive-\(H\) dual violates a deletion or admits a successful correction.

## 6. Exact replay, adversarial tests and limits

Run from this directory with the specified environment.

    OPENBLAS_NUM_THREADS=1 python3 -B dag_turn38_uhp_datg_lab.py

The script uses read-only graph routines and checked integer inverse helpers from earlier labs. It uses integer incidences, Python integer numerator products, rational arithmetic and exact symbolic polynomials. No floating-point optimization or Monte Carlo inference is used in any proof.

### 6.1. PROVED for each box · Sampled over graphs and masses

For an integer vector \(v>0\), take \(d\le\min_i(Bv)_i,\ p=v/d\). Set \(h_i=\min(d,(Bv_X)_i)\). Among all permitted rate matrices on this template satisfying \(Lp=\mathbf1/3\), the minimum cut is exactly
\[
 3d^2 C_{\min}=(3\sum v_i-d)v(X)-v^Th-v_X^Th.
\]
Indeed fill into \(X\) first in each row, with capacities \(B_{ij}v_j\) in units \(3L_{ij}v_j\) and total \(d\). Both negative terms reward the same fill. This computes a lower bound even if the optimizer changes the support or loses the local-sink condition. The numerator is nonincreasing in \(d\), so the largest feasible denominator is the adversarial choice for a sign test.

**BARRIER — sampled scope.** The seeded search used 1,200 mass vectors, with random cuts and two passes of single-label cut descent from each of three starts. Counts include repeated tests. It found no negative value.

| Template hypothesis | Exact box tests | Smallest sampled nonempty proper cut |
|---|---:|---:|
| Hereditary CH certified | 76,279 | \(81716/8916615\) |
| No CH filter | 81,173 | \(89517/9897316\) |

The first family substitutes independent sets and directed squares in a directed square. To check weighted CH on every induced set, a proper subset of a square has a sink and the full square passes by summing the four closed scores. In a substitution apply the inequality to occupied cell masses, then inside the selected cell. Deleting arcs preserves validity, and reversal works identically. The second family starts with two squares sharing a vertex, then adds randomly ordered arcs subject to legality. Neither family imposed \(P\ge1\) in the denominator search. **No feasible sample with \(P<1\) occurred.** Any such sample would itself give \(Bp\ge\mathbf1>P\mathbf1\), a strict weighted CH counterexample. Thus there is no empirical claim of testing realized subunit laws. The proof of §2 is independent of \(P\).

For 1,400 realized optimal fills the lab recomputes the positive support. Among 1,278 local-sink instances it encountered 19 cuts with a negative row. The two deterministic selector choices counted 1,560 internal returns and 36 marked collisions, with multiplicities. A separate split-square rate control exercises the crossing-free head inequalities on an actual marked child. No sample supplies a negative global cut. The lab also checks the layer integrals, nonnegative slack coefficients for both transfers and the endpoint comparisons symbolically.

### 6.2. PROVED for the enumerated attachments · Sampled bases

At orders 25 and 28 the search takes 50 seeded four-clique-free bases per order and one positive control per order. Force \(1,2\to0\) and \(0,1,2\to c\) with \(c\) the last label and \(0\to c\) clean. This directs the search to the high-ratio side of the old propagation barrier. On a fixed old base write \(C_i=\{i\}\cup O_i\). Choose \(O=O_c\) and \(I=I_c\). Maximal separation across the attachment is equivalent to
\[
 I=V_{\rm old}\setminus\bigcup_{i\in O} C_i,\qquad
 O=\{i:C_i\cap I=\varnothing\}.
\]
Intersecting the allowed complements of \(C_i\) and enforcing both equations enumerates these attachments. Cleanliness and the three forced predecessors restrict which complements can be used. Saturation of every old arc is not imposed at this stage. The four-clique check inspects triangles among the old neighbors of \(c\) as well as the old graph.

For \(Z/d=B_{\rm old}^{-1},\ p=Z\mathbf1,\ l=Z^T\mathbf1\) in integer numerators, set
\[
 h_0=d-9\mathbf1_O^TZ\mathbf1_I,\quad x=d-3p(O),\quad y=d-3l(I).
\]
Block elimination gives new last mass \(x/h_0\), old masses \((p-3xZ\mathbf1_I/h_0)/d\), and the mass-one test \((d-\sum p_i)h_0=xy\). The Schur denominator cannot vanish by reduction modulo three. Each retained positive law is multiplied back through both incidence matrices.

Of 24,610 forced attachments, 1,368 were four-clique-free, all with \(E_{0c}\ne\varnothing\). The only positive balanced hits with \(p_c>4p_0\) were the deliberately included imprimitive controls of ratios 22 and 25, both containing four-cliques. These controls expand one square cell by the corresponding larger cyclic interval. The counts are labeled attachments on selected bases. The classification in §1 is independent of this sampling.

### 6.3. PROVED checks and OPEN implications

The lab checks the cycle recurrence, the complete list of four-cell choices, the interval prime closures, (18)–(20), the line-graph products and the contact and reverse identities on 21 invertible signed stationary systems. Signed systems test expansions without claiming that they are legal minimizers. Section 4.4 gives an exhaustive rational verification **for the displayed matrix alone**. The Branch 1 controls use exact inverses and leading principal minors. The subtraction identity is also evaluated on signed data without presuming dual feasibility. None of these finite checks replaces the arguments for variable \(q\) or an unrestricted graph.

**OPEN.** The remaining problems include excluding superlinear order in general Branch 2, the dense cases outside the new exclusions, coupled interior and exterior relay cycles, vanishing or compensation of two-cap errors with legal incidence, and a universal strict-game reduction or contradiction. The balanced four-clique-free classification is complete. It does not imply balance on the unbalanced tight boundary.
