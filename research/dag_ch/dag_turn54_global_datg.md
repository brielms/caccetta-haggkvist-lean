# Turn 54 · The exact limit of incident charging and the geometry of vertex insertion

**OPEN.** I do not prove unrestricted Caccetta–Häggkvist, at cutoff three or in general. Neither the sharp cubic nor the sixth-power inequality is settled here. This paper determines a sharp obstruction to one of the two proposed proofs and gives structural theorems and a different finite separation problem for the other.

**KILLED · Redistribution among a triple’s own pairs.** Even the optimal nonnegative redistribution has a shortage on doubly regular graphs, at densities arbitrarily close to **every** point of \((1/3,3/8)\). The obstruction applies to the true common-sign capacities, with zero variance penalty. It persists if all resources in the same connected component of the gap graph can be pooled. Together with the positive theorem of [Turn 53](dag_turn53_global_datg.md), the density \(3/8\) is the exact universal endpoint for this mechanism on doubly regular inputs.

**PROVED · The sharp towers.** Every iterated substitution of tight cyclic intervals admits an exact charge determined by the first coordinate where a triple separates. On \(C_4^{\circ3}\) the proposed inverse-sum rule misses 2,048 triples. The hierarchical charge pays all 2,688 exactly.

**PROVED · Full insertion game.** A finite family of affine and one-variable quadratic tests gives the continuous dual on every binary half-diagonal input. On vertex-transitive graphs at the sharp slope the quadratic tests reduce to half-integral rows. The game can be solved by a directed cut problem without a grid error. It has zero gain on all critical and supercritical intervals and their tight towers. The exact substitution law for constant prices covers the entire sharp range \(1/3<a\le1/2\).

**BARRIER · Which insertions are insufficient.** On those traps, at orders \(n=16(3d+1)\), the sharp defect is \(12/n^2\) and the full game gain is \(3/(2n^2)\). Restricting exits to the convex hull of the copied rows gives **zero** gain, even with arbitrary reoptimization of entrances. Moreover sufficiently small simultaneous insertions with exits near this hull cannot improve the defect, even with arbitrary new-to-new rates and rebalancing of old weights. The defects in this example are positive. Section 7 gives a separate obstruction to using only zero-cost insertions on a hypothetical negative input.

**PROVED · Conventions.** A status label governs the result and argument following it. The [standalone lab](dag_turn54_global_datg_lab.py) replays the arithmetic. The structural proofs apply at arbitrary finite order. The numerical tests are checks of these proofs and of particular certificates.

## 1. PROVED · Accounting before and after redistribution

Let \(x_i>0,\ \sum x_i=1,\ X=\operatorname{diag}x\). Integrals are independent sums with weights \(x\). A kernel \(C\ge0\) satisfies \(C+C^T\le J\). Unless specified otherwise \(Cx=a\mathbf1,\ a>1/3\). We use both the zero diagonal and the half diagonal, as in Turn 53 §4.1. Write
\[
 G=J-C-C^T,\quad d_i=(Gx)_i,\quad g=1-2a,\quad
 T=\operatorname{tr}((CX)^3),\qquad D=2T-(3a-1)^2.
\]
For the charging problem put
\[
 M=CXC^T+C^TXC,\quad t=GXG,\quad b_i=(d_i-g)^2/d_i
 \text{ if }d_i>0,\quad b_i=0\text{ otherwise},\quad
 B_{ij}=M_{ij}+(b_i+b_j)/2 .
\]
Write \(\int_\Delta f=\int G_{ij}G_{jk}G_{ki}f(i,j,k)\), and \(Z=\int_\Delta1\). The exact balance from Turn 53 (2) is
\[
 2D=3\int G_{ij}B_{ij}-2Z+3g^2\sum_{d_i=0}x_i.                  \tag{1}
\]
Indeed the two common-sign terms integrated against \(G\) differ by \(\operatorname{Var}_x d\), and \(3\int G_{ij}(CXC^T)_{ij}-Z=D\). The added price spends \(\int d_i b_i\) of that variance.

### 1.1. PROVED · A support correction and the exact dual

Take \(\psi(i,j;k)\ge0\) symmetric in its first pair, \(W_{ij}=\int_kG_{ik}G_{jk}\psi(i,j;k)\). Interpret a zero denominator as zero contribution. Summing over the third site gives
\[
 \int_\Delta\sum_{\rm pairs}B_{ij}\frac{\psi(i,j;k)}{W_{ij}}
          =3\int_{W_{ij}>0}G_{ij}B_{ij}.                         \tag{2}
\]
The restriction on the right is necessary, for example when the pair lies in no gap triple. An arbitrary unnormalized choice of \(\psi\) need not spend all the resources.

There is an exact finite test for the existence of a choice paying at least two at every positive triple. Use one resource node per unordered pair, allowing repetitions. Give it capacity \(3\sum x_i x_jG_{ij}B_{ij}\) over its distinct orderings. Give each unordered triple demand \(2\sum x_i x_j x_kG_{ij}G_{jk}G_{ki}\) over its distinct orderings. Connect it to its constituent pairs. Feasibility is equivalent to
\[
        \sum_{\tau\in U}\operatorname{demand}(\tau)
         \le\sum_{e\in N(U)}\operatorname{capacity}(e)
                 \qquad\text{for every family }U.                \tag{3}
\]
To see this, send capacity from the source to pairs, allow unrestricted flow along incidences, and cap flow to the sink at each demand. A cut of minimum capacity can keep every neighbor of a sink-side triple on the sink side. Subtracting the cut value from total demand gives the maximum shortage in (3), including the empty family.

Conversely, any covering flow gives a normalized kernel. For a pair with a positive flow, distribute any unused capacity among its incident triples. Let \(q_{ij,k}\) be the resulting fractions, with sum one over distinct third labels. Set \(\psi(i,j;k)=q_{ij,k}/(x_kG_{ik}G_{jk})\) on positive incidences and zero elsewhere. Then \(W_{ij}=1\). Counting the three pair positions in the ordered sum gives exactly the allocated amounts, including when labels repeat. A resource with no incidences can be left idle. Thus (3) tests every pointwise nonnegative redistribution of this kind, including ones found by nonlinear scaling.

For a doubly regular oriented graph with adjacency matrix \(A\), take \(C=A+I/2,\ x_i=1/n\). Gaps are ordinary nonedges. Write \(m_{ij}=|O_i\cap O_j|+|I_i\cap I_j|\) on a gap and \(\mathcal T\) for the independent triples. Dividing all node amounts by \(6/n^3\) gives capacity \(m_{ij}\) and demand two. In particular
\[
             n^3D=3\left(\sum_{\rm gaps}m_{ij}-2|\mathcal T|\right).
                                                                    \tag{4}
\]
For \(C=A\) the same capacities and demands apply to distinct pairs and triples. Extra repeated-label resources cannot pay a triple with three distinct labels.

### 1.2. PROVED · The positive side of the endpoint

For any gap triple, order \(t_{ij},t_{jk},t_{ki}\) as \(P\ge Q\ge R>0\). At an independent fourth site give each of the first three positions a sign or a blank using the two directed rates and gap rate. Use independent choices even at repeated labels. If all three are nonblank, two agree. Inclusion-exclusion and the bound \(R\) on the common blank mass give
\[
             \sum_{\rm pairs}M_{ij}\ge1-d_i-d_j-d_k+P+Q .
\]
Thus \(P(\sum M_{ij}/t_{ij}-2)\ge1-4\max_i d_i\). The flat rule works whenever \(\max d_i\le1/4\). In the doubly regular case this is \(a\ge3/8\).

## 2. KILLED · An exact family defeating even optimal weights

Let \(L>S\) be positive integers, \(n=2(L+S)\). Use four cells in cyclic order of sizes \(L,S,L,S\), with all arcs to the next cell. Inside a cell of size \(L\) put a cyclic interval of degree \(d-S\). Inside a cell of size \(S\) use degree \(d-L\). Assume nonnegative internal degrees, both strictly less than half the cell size, and put
\[
            f=L-1-2(d-S)>0,\qquad j=S-1-2(d-L).
\]
The result is \(d\)-regular in both directions. A gap between opposite cells has **zero** common-sign capacity. Within an interval, two gap endpoints have disjoint exit intervals and disjoint entrance intervals. Hence internal gaps in the large cells have capacity \(2S\), and those in the small cells have capacity \(2L\).

**PROVED · Exact cut.** Take every triple consisting of an internal gap of a large cell and any point of the opposite large cell. There are \(Lf\) internal pairs, each required by \(L\) such triples. The entire cut has shortage
\[
                     2(L-S)Lf>0.                                  \tag{5}
\]
It exhausts even the resources of that component of the gap graph. No increase in information about the fourth or fifth site can repair (5) while retaining the specified incidences and capacities. This is a real kernel with zero variance term.

If, in addition, each internal interval has size at most three times its degree plus one, neither contains an independent triple. Indeed three cyclic spacings would each have to exceed the degree. These are then all the triples in the large component. In the other component every internal pair of capacity \(2L\) pays \(2S\) by giving two to each opposite vertex. In the large component allocate \(2S/L\) per opposite vertex. This attains (5) as the **exact** minimum shortage. Nevertheless
\[
 n^3D=6(L-S)(Sj-Lf)=6(L-S)^2(2d+1-L-S)>0                         \tag{6}
\]
for \(d/n\ge1/3\). The surplus in the other component suffices globally. The missing operation is transfer between disconnected gap components.

**PROVED · Sharp scope.** Given any density \(a_0\in(1/3,3/8)\), take \(L=S+1\) and \(d=\lfloor n a_0\rfloor\) with \(S\) large. All strict inequalities above then hold, including the internal interval size conditions, since each internal degree divided by its size tends to \(4a_0-1\in(1/3,1/2)\). Either diagonal convention approaches \(a_0\). For a rational prescribed density in the zero-diagonal model one can instead take \(n\) a large multiple of four and of its denominator, \(L=n/4+1,\ S=n/4-1,\ d=na_0\). This rules out every smaller universal density cutoff for incident charging on doubly regular kernels.

For an explicit sequence at the CH end use \(L=3t+2,\ S=3t+1,\ d=4t+3,\ t\ge4\). Then \(n=12t+6,\ 3d-n=3,\ f=t-3\). In the half-diagonal convention \(n^3D=6(2t+4)\) and the shortage is \(2(3t+2)(t-3)\). The failed demand grows quadratically while the net surplus grows linearly. In the zero-diagonal convention subtract \(1/(4n^2)\) from \(2T\) and replace \(3(d+1/2)-n\) by \(3d-n\) in the square’s numerator. The defect stays positive. The graph has directed triangles, as permitted by the sharp question.

**BARRIER · Robustness.** Fix any one strict shortage with positive defect. In the half-diagonal model keep the failing triple family and all its incident **old** pairs. Blow up the graph independently before adding the half diagonal. For triples using three distinct old cells and their pairs, both sides of the cut scale by the cube of the replication factor. Changing a small fraction of all ordered entries changes the normalized triple demand and common-sign capacity by a small amount, by expanding one changed factor at a time. At equalized rows the total extra variance price is at most the indegree variance, also small by boundedness. Discard any destroyed triples. Thus the obstruction also survives the outregular incidence perturbation of Turn 52 §1.2, at sufficiently small tolerance. On such perturbations the connected-component assertion need no longer hold. The incident cut still fails.

## 3. PROVED · The correct charge on every tight interval tower

Take a lexicographic product of any number of intervals with steps \(1,\ldots,d_r\) on \(3d_r+1\) points, with diagonal \(1/2\) only in the final kernel. Label vertices by words. A gap triple splits at the first varying coordinate into a pair in one cell and a singleton in another. Three distinct cells would be an independent triple in the coordinate interval, which is impossible.

Give **both units to the closer pair**, meaning the pair sharing the longer prefix. For a gap pair separating at coordinate \(j\), let \(N_r\) be the number of suffixes after coordinate \(r\). The vertices making this the closer pair are exactly the \(d_r N_r\) choices in gap cells at each earlier coordinate \(r<j\). The common exits and common predecessors of the pair also come entirely from earlier coordinates, with \(d_r N_r\) of each kind. At coordinate \(j\) the two interval neighborhoods of each sign are disjoint. Consequently
\[
             m_{uv}=2\sum_{r<j}d_rN_r .
\]
This is exactly the amount spent. Equivalently use \(\psi=1\) on the closer pair and zero on the other two. Resources having no such third label have zero capacity. No iteration or optimization is necessary.

**KILLED · Inverse-sum normalization.** For \(\psi=1/\sum_{\rm pairs} M\), write \(W_e=\sum_{\tau\supset e}1/\sum_{f\subset\tau}m_f\) in integer units. On \(C_4^{\circ3}\), the pair \(0,8\) in base-four order has \(m=32\). Its 16 outer triples have total capacity 32 each. Its two other triples have total capacity \(32+32+40=104\) each. Thus \(W=16/32+2/104>1/2\). The exact audit gives

| Total paid to one triple | Number of triples |
|---:|---:|
| \(52/27\) | 2,048 |
| \(130/57\) | 512 |
| \(1058/513\) | 128 |

The sum is \(2\cdot2688\). On \(C_4^{\circ2}\) and \(C_7^{1,2}[C_4]\) the inverse-sum rule does pay exactly two on each triple. A pair multiplier independent of the third label cancels in (2) and cannot change the flat allocation.

## 4. PROVED · Exact insertion geometry

### 4.1. PROVED · One price vector, two complementary errors

Use either \(f(a)=(3a-1)_+^2\) or \(f(a)=2((a-1/3)_+/4)^6/25\). Put \(\mathcal D=2T-f(a)\) and \(H=f'(a)/6\). An inserted type has exits \(r\), entrances \(s\), with \(r,s\ge0,\ r+s\le\mathbf1,\ x^Tr=a\). Its cost is \(r^TXCXs\). Write \(P=CXC,\ t_j=(CXCXC)_{jj}\). For the continuous game the gain is
\[
 \Delta=\min_{w\ge0,\ \sum w_i=H}
       \max_{x^Tr=a,\ 0\le r\le1}
       \sum_i(1-r_i)[w_i-x_i(C^TXr)_i]_+ -(aH-T).              \tag{7}
\]
For a finite menu the primal maximizes \(H\min_i\mathbb E s_i-\mathbb E(r^TXCXs)-(aH-T)\) over probability mixtures. The dual has the same value, with the maximum restricted to menu types before eliminating \(s\). This follows by introducing one common lower bound for the entrance expectations in the primal. Its multipliers sum to \(H\). For the full game, take the convex hull of the compact set of vectors \((s,c)\) of entrances and cost. It is compact in finite dimension, so a maximizing mixture exists with finite support, and separating this convex body from the strict improvement region gives the same dual. Equivalently approximate by finite nets, using uniform continuity on both compact strategy spaces.

Suppose the menu contains all copied rows and their entrance reoptimizations, as in Turn 53 (23). Write \(\delta\) for its gain and take minimizing prices. At the copy of \(j\), before reoptimization the earning is \((C^Tw)_j-t_j\). These earnings average to \(aH-T\). Thus
\[
 \begin{aligned}
 q_j&=(C^Tw)_j-t_j-(aH-T)\le\delta,\qquad
       \int q_j=0,\qquad \int |q_j|\le2\delta,\\
 &\sum_{i,j}x_j\{C_{ij}(x_iP_{ji}-w_i)_+
                   +G_{ij}(w_i-x_iP_{ji})_+\}\le\delta .        \tag{8}
 \end{aligned}
\]
The brace is the exact improvement at \(i\), obtained by dropping the old entrance when its net value is negative or filling its unused capacity when positive. Each reoptimized earning is at most \(aH-T+\delta\), proving the second inequality. This is one weighted \(L^1\) estimate with separate arc and gap terms. The lower error on an individual row is not bounded by \(\delta\) from this argument.

**PROVED · A forced-price test.** At zero gain the vector is forced when \(C=A+I/2\), even with unequal positive weights. In fact
\[
                w=C^{-T}\big(t+(aH-T)\mathbf1\big).             \tag{9}
\]
The determinant of \(2C\) is odd. Equation (9) has the correct sum by multiplying by \(x^T C^T\) in the defining linear system. Check its signs, then test all competing exits against it. At positive gain the exact residual is \(C^{-T}q\), which need not be small uniformly in the order. No well-conditioning assumption is used.

### 4.2. PROVED · The exceptional quadratic and the half-integral theorem

On a uniform \(d\)-outregular graph write \(k=d+1/2,\ a=k/n,\ p_i=n^2 w_i\). In units of \(1/n^2\) the earning is
\[
               F_p(r)=\sum_i(1-r_i)[p_i-(C^Tr)_i]_+,\qquad
                       \sum r_i=k.                             \tag{10}
\]
The mean of the \(p_i\) is \(nH\). If the graph is vertex-transitive, uniform prices minimize the maximum by averaging over automorphisms and convexity. Conversely, averaging a maximizing type over the group gives a primal certificate because every entrance expectation is identical. The same conclusion holds for any invariant finite menu containing that orbit.

For fixed prices, maximize first over a fixed entrance subset \(S\), using \(s_i=1-r_i\) there and zero elsewhere. Then maximize over subsets. A transfer between two fractional coordinates within \(S\) has quadratic coefficient \(1-C_{ij}-C_{ji}\ge0\), and outside \(S\) it has coefficient zero. Move to an endpoint without decreasing the value. After finitely many moves there is at most one fractional coordinate in each group. One free coordinate must be a half. With two, write \(r_i=t\) inside \(S\), \(r_j=b-t\) outside, \(b=1/2\) or \(3/2\). The interval for \(t\) is respectively \([0,1/2]\) or \([1/2,1]\).

The only concave case is \(j\to i\). Delete entries in \(S\) with \(r=1\), which never contribute. With \(U\) the fixed full exits and \(V=S\setminus\{i\}\) the other entrance sites, the polynomial is
\[
       c+(N-p_i)t-t^2/2,\quad
       N=\sum_{u\in U}C_{ui}+b+1/2+
                    \sum_{v\in V}(C_{jv}-C_{iv})\in\mathbb Z . \tag{11}
\]
Indeed the \(i\)-term is \((1-t)(p_i-\sum_{u\in U}C_{ui}-b+t/2)\). This proves the formula and supplies a finite test of (9) with rational witnesses. For other prices one tests endpoints and the stationary point \(N-p_i\) when interior. In particular the continuous dual can be expressed by finitely many convex constraints on prices, using the maximum of (11) on its interval.

**Half-integral theorem.** If each \(p_i\) is a multiple of \(1/2\), or lies in \([0,1/2]\), an optimum exists with exactly \(d\) full exits and one half exit. For a half-integral \(p_i\) the stationary point cannot lie in the interior. For \(0\le p_i\le1/2\) it cannot lie in the first open interval. In the second, the \(i\)-term has negative bracket since \(b-t/2\ge1\). Dropping this entrance only improves the objective, leaving an affine function along the segment. These arguments allow different alternatives for different indices.

For the sharp objective on a vertex-transitive graph \(p=nH=3k-n\) is half-integral. Thus every grid of Turn 53 §5.3 has **exactly the continuous value**, even its coarsest grid. This removes the grid error on that class. For \(p\le1/2\), take full exits \(U\), half exit \(j\), \(R=U\cup\{j\}\). Let \(z(R)\) count vertices outside \(R\cup O(R)\). Then the optimal earning is the maximum of
\[
        p\,z(R)+\tfrac12(p-1/4)_+
                   \mathbf1_{\{j\notin O(U)\}} .                 \tag{12}
\]
Every positive cost at another available entrance is at least \(1/2\). The half exit itself costs \(1/4\) plus its number of predecessors in \(U\). At \(n=3d+1\) and sharp price \(1/2\), the threshold earning on a legal regular graph is \(d/2+1/8\). For a transitive such graph zero gain is equivalent to \(|R\cup O(R)|\ge2d+1\) for every \(|R|=d+1\). The unavoidable copy gives the matching lower bound. This is a vertex expansion test on arbitrary exit sets.

### 4.3. PROVED · An exact cut certificate on cyclic intervals

For \(A=C_n^{1,\ldots,d}\), with \(2d<n\), let \(U,V\) be disjoint with \(u,v\) elements. Put \(z=u+v+d-n\). If \(0<z\le\min(u,v)\), then
\[
                       e(U,V)\ge z(z+1)/2.                       \tag{13}
\]
Delete all other sites. Each forward step of at most \(z\) on the shortened circle was of length at most \(d\) originally. In this binary circle the number of forward crossings from \(U\) to \(V\) at each fixed step equals the reverse-color count, by the bijective shift. It suffices to minimize their sum through step \(z\).

Here is a proof of the circle rearrangement used for that minimum. Since \(2d<n\) and \(u+v\le n\), we have \(2z<u+v\). Maximizing the number of unordered pairs internal to \(U\) at cyclic distance at most \(z\) minimizes crossings, since each such pair contributes precisely one forward internal step. Reflect the circle in any diameter preserving the sites and move singly occupied reflection pairs to the semicircle containing a fixed generic pole. Internal pair count cannot decrease. For two reflected pairs the distances on the same side are no larger than across the diameter, by the cosine formula, so aligning the two singletons helps or ties. If either pair is full or empty the interaction is unchanged, and fixed points cause no change. Choose the pole so its distances to the sites are all distinct. Whenever a farther site is occupied and a nearer one vacant, the reflection interchanging them puts the nearer one on the pole side. The sum of occupied distances decreases. Iteration ends with a consecutive interval. For that interval there are exactly \(l\) forward crossings at each step \(1\le l\le z\). This proves (13) in the strict range.

Apply this argument to a half-integral exit row. Write \(U\) for the \(d\) full exits, \(j\) for its half, \(V\) for the full entrances, and \(l=\sum s_i\). If \(s_j=0\), the cost is the mean of the two directed cuts from \(U\) and \(U\cup\{j\}\) to \(V\). If \(s_j=1/2\), it is the mean of the cuts from \(U\cup\{j\}\) to \(V\) and from \(U\) to \(V\cup\{j\}\), plus \(1/8\). These counts yield
\[
 r^TCs\ge\tfrac12(l+2k-n)_+^2,\qquad
             p l-r^TCs\le pk-p^2/2\quad(p=3k-n>0).              \tag{14}
\]
Indeed, with \(z=d+|V|+d-n\) the two integer parameters are \(z,z+1\) in the first case and both \(z+1\) in the second. Average the triangular numbers, with zero for nonpositive parameters. The disjointness and \(2d<n\) ensure that each positive parameter is at most both set sizes. The second bound follows by maximizing the scalar quadratic. A copied row gets equality, since the normalized rooted triangle trace on the interval is \(p^2/(2n^2)\) including the half diagonal, by counting three steps summing to \(n\). Thus the full insertion gain is zero.

## 5. PROVED · Transporting the full game through substitution

Normalize an inner kernel \(C\) to mass one with row score \(a\in[1/3,1/2]\). Denote by \(B_a(b)\) the maximum of \(b\int s-r^TXCXs\) at exit mass \(a\), with \(r+s\le1\). This notation suppresses the inner kernel. Set
\[
        0<b\le a .
\]
Put the same kernel with the same weights in each cell of the outer tight interval \(C_{3d+1}^{1,\ldots,d}\), \(d\ge1\). In this section each cell has mass **one** before global normalization.

**Substitution theorem.** At exit mass \(d+a\) the maximum earning at constant price \(b\) is exactly
\[
                              db+B_a(b).                          \tag{15}
\]
Indeed take the optimal inner type in one anchor cell and use that cell’s ordinary outer incidences to all other cells. The outer interval has no directed triangle, so no mixed cost arises. The following proof shows why arbitrary new profiles cannot do better.

### 5.1. PROVED · Compressing the active cells

For cell \(i\) let \(R_i,S_i\) be exit and entrance masses, and \(P_i=\sum_{l=1}^d R_{i-l}\). Subscripts are cyclic. The earning in this cell is
\[
           (b-P_i)S_i-\text{internal cost}_i .
\]
Discard entrances in cells with \(P_i\ge b\). Write \(I=\{i:S_i>0\},\ k=|I|\). If \(k\le d\) the total is at most \(db\). Otherwise on an active cell the loss before its internal cost, measured from \(b\), is
\[
      L_i=b(1-S_i)+P_i S_i
          \ge bR_i+(1-R_i)P_i\ge\max(bR_i,P_i).                 \tag{16}
\]
Call a run of at least \(d\) inactive cells a break, counting only maximal runs. With no break every exit is counted in some active \(P_i\). The earning is then at most \(kb-d-a\le db\), since \((2d+1)b\le d+a\). The number \(e\) of breaks is at most two since \(k\ge d+1\).

For the run of length \(g_i\) just before an active cell \(i\), let \(Q_i\) be the mass in its last \(\min(g_i,d)\) positions. When \(R_i\le1-b\), (16) gives \(L_i/b\ge R_i+Q_i\). Otherwise the shortfall is at most \(Q_i\le P_i<b\), and such a cell must be followed by a break because \(R_i>b\). If \(e'\) cells have this latter property, \(e'\le e\). The maximum uncounted mass is \(F=\sum_I(g_i-d)_+\). Thus the total earning divided by \(b\) is at most
\[
                      k-d-a+F+e'b.                              \tag{17}
\]
For two breaks \(k=d+1,\ F=0\). This is at most \(d\) if \(d\ge2\) or \(e'\le1\). In the remaining case \(d=1,e'=2\), both active entrance masses are below \(b\), so the same conclusion holds. With one break and any other nonempty run one has \(k+F\le2d\), also sufficient.

It remains to treat a consecutive active run of \(k>d\) cells, numbered \(1,\ldots,k\). If \(k\ge d+3\), the preceding \(d\) inactive positions and the first \(k-1\) active positions contain at least \(k-d-2+a\) exit mass, after allowing one unit at the last position and \(2d+1-k\) at the far inactive positions. All this mass is counted by \(\sum_I P_i\). Since \(k-d-2+a\ge(k-d)b\), the loss suffices. In fact \(k\le2d+1\) and these positions are covered already by the windows ending at \(1,d+1,k\).

### 5.2. PROVED · Restoring one anchor

Now \(k=d+1\) or \(d+2\). Anchor at \(j=d+1\). Write \(v=R_j,\ \sigma=S_j\), and \(u=0\) for the shorter run, \(u=1-R_{d+2}\) for the longer one. With \(E=P_1+\sum_{i=1}^dR_i\), mass conservation gives
\[
                              E\ge a-v+u .
\]
In the longer run \(v<b\le a\) since another active cell follows. Each of the first \(d\) cells has \(R_i<b\). Put \(c=b+\min(a,\sigma)\le1-a+b\). The first cell’s internal cost recovers the overlap that would be lost by using (16) alone.

Write \(r=R_1,\ q=P_1,\ s=S_1\), and \(K_1\) for the first internal cost. By the row score \(a\), the mass of each row outside the chosen entrance profile is at most \(1-s\), so \(K_1\ge r(a+s-1)_+\). Hence
\[
 L_1+K_1\ge br+q(1-r)+\min(r,b-q)(a-r)
             \ge br+(1-a+b)q-b(q+r-a)_+ .
\]
The first bound minimizes \(b(1-s)+qs+r(a+s-1)_+\) over \(0\le s\le1-r\), testing \(1-a\) and \(1-r\). If \(q+r\le b\) its value is \(br+q+r(a-r-q)\). Otherwise it is \(ab+(1-a)q\), giving the second bound in both cases.

Now \(P_j=\sum_{i=1}^d R_i\). Put \(e_0=(q+r-a)_+\le\min(q,(E-a)_+)\). Using \(L_i\ge bR_i\) for \(i>1\) gives
\[
 \begin{aligned}
 \sum_{i=1}^d L_i+K_1+P_j\sigma
   &\ge cE+(1-a+b-c)q-be_0\\
   &\ge c(E-e_0)+(1-a)e_0
    \ge c(a-v)_++bu .
 \end{aligned}                                                    \tag{18}
\]
Indeed \(E-e_0\ge\min(E,a)\ge(a-v)_+\), both coefficients are at least \(b\), and \(E\ge(a-v)_++u\) since \(u=0\) if \(v>a\).

At the anchor, if \(v\ge a\), simply reduce exits to mass \(a\). If \(v<a\), increase them by mass \(a-v\), cutting back entrances only as necessary. Lost entrance income is at most \(b(a-v)\). Added cost is at most \(\min(a,\sigma)(a-v)\) by the row bound and \(C\le1\). Consequently the original internal earning was at most \(B_a(b)+c(a-v)_+\). The last extra cell earns at most \(bu\). Inequality (18) pays both errors and proves (15).

**PROVED · An equality consequence.** Suppose the exit row in the larger kernel is a convex combination of copied exits. Its restriction at the anchor is a combination of inner copies, the zero vector and the all-ones vector. Write this as \(v_0 r_*+v_1\mathbf1\), where \(r_*\) is an inner convex combination and \(v_0+v_1\le1\). Restore it to mass \(a\) by replacing the constant part by \((1-v_0)a\mathbf1\). This is a monotone change in the required direction. If the inner column scores are also \(a\), then \(a\mathbf1\) is itself an average of copied rows. Thus (15) holds also for maxima restricted to the convex hull of copies, with the corresponding restricted inner maximum. When that inner maximum is positive and achieved only at individual copies containing both a zero and a one, equality forces \(v_0=1\) and the restored exit to be that copy. If each maximizing copy is an extreme point of the inner row hull, the outer mixture consequently consists of a single copy. The entrance uniqueness can be checked directly from the signs of its brackets.

### 5.3. PROVED · Scaling, including the named towers

Let \(m=3d+1\). On normalizing the outer product to a probability space, the score is \((d+a)/m\) and the trace is \(T/m^2\). A uniform price \(H'=b/m\) gives the right side of (15) divided by \(m^2\). The baseline earning is \(((d+a)b-T)/m^2\). Hence on transitive inputs the **gain** at \(H'\) equals the inner gain at \(b\) divided by \(m^2\). In particular the sharp slope rescales exactly, \(3(d+a)/m-1=(3a-1)/m\). For the sixth-power slope the inner price to test is \(m H'\), not generally the inner sixth-power slope.

The innermost tight interval on \(3r+1\) points, \(r\ge1\), has \(a=(r+1/2)/(3r+1)\le3/8\), \(b=3a-1\le1/8\). The assumptions continue to hold at every outer step. By (14) and (15), \(C_4^{\circ2}, C_4^{\circ3}, C_7^{1,2}[C_4]\) and all such towers have exactly zero sharp gain. The lower certificates are the copy mixtures. The upper certificates use the uniform price \(w_i=H/n\). For the weak slope on these towers, write \(p=nH<1/4\). Equations (12) and (15), or the sharp expansion condition and an interval copy at the innermost level, give \(n^2\Delta=1/8-p/2\). Indeed the maximal exterior size is the outdegree. At the innermost interval a consecutive \(r+1\) set attains it, and (15) adds exactly \(d\) whole entrance cells at each step. In these calculations all values are already attained with half-integral rows.

## 6. BARRIER · All copied mixtures can fail together

Use the circulant \(A_0\) on 16 labels with steps \(1,2,3,5,7,10\). Put \(C_0=A_0+I/2\). Write \(B_d\) for its substitution into the tight interval on \(3d+1\) points, including \(d=0\) for the base. All statements here concern the sharp slope. With \(n=16(3d+1)\) one has
\[
       nH=7/2,\qquad n^2T=97/8,\qquad
       n^2D=12,\qquad n^2\Delta=3/2 .                           \tag{19}
\]
The trace follows by the internal return count, as in Turn 53 §4.4. To verify the last equality at the base fix the half exit at zero by rotation. Test the \(\binom{15}{6}=5005\) choices of full exits using (10)–(11). In units \(8n^2\) the maximum is 97 and the baseline is 85. One maximizer uses full exits \(\{1,3,8,10,13,15\}\), full entrances \(\{5,6,7,9,11,12,14\}\), and a half in each direction at zero. All rotations give an attaining mixture. In (15) the inner parameters are \(a=13/32,\ b=7/32\), so this proves (19) for every \(d\), for the continuous game and every Turn 53 grid.

**KILLED · Even the entire convex hull of copies.** Let \(R=2C_0\), \(J\) the all-ones matrix, and
\[
             L=(2J-R)[14J-R^2]_+^T .
\]
For \(2r=\sum_j\lambda_j R_{j:}\) the optimized earning times \(8n^2\) in probability units is at most \(\lambda^TL\lambda\), by convexity of the positive part followed by multiplication by the nonnegative remaining capacity. The first row of \(L+L^T\) is
\[
 (170,154,162,150,140,150,144,146,132,146,144,150,140,150,162,154).
\]
Consequently the earning is at most \(85-4(1-\sum_j\lambda_j^2)\) in these units. The 85 is attained by copies alone. This bound allows all switches of the optimal entrance set. A negative second derivative on a single piece is insufficient to establish a gain over both endpoints. The equality consequence of (18) propagates the result to every \(B_d\). The inner rows are linearly independent by parity. The reversal of the entire graph is isomorphic by negating both cyclic coordinates, so the reverse test has the same obstruction.

**PROVED · Strict prices.** In unnormalized coordinates on \(B_d\), \(P'=C^2\) has \(P'_{ii}=1/4\), and
\[
 i\to j\ \Longrightarrow\ P'_{ji}<\min(7/2,P'_{ij}),\qquad
 i,j\text{ a gap}\ \Longrightarrow\ P'_{ij}>7/2 .                \tag{20}
\]
The first row of \(4C_0^2\) is \((1,12,8,12,16,12,12,12,16,8,16,8,16,8,4,8)\). Outer arcs have no reverse two-step path and have 13 forward units from their two endpoint cells. Outer gaps have a whole intervening cell in each direction. Thus at a copied exit the maximizing entrance is uniquely its copied column. The full set of maximizing **pairs** under the hull restriction consists precisely of the copies.

### 6.1. PROVED · A finite local minimum against simultaneous restricted insertions

Here is a stronger statement than vanishing first variation. Fix any \(B_d\), its half-diagonal matrix \(C\), uniform weights \(x\), score \(a\), and \(h=3a-1\). There exists \(\epsilon_0>0\), depending on this fixed graph, with the following property.

* Keep the old rates, allow the old masses to change by total absolute error less than \(\epsilon_0\), and add any finite number of sites of total mass less than \(\epsilon_0\). Normalize the combined mass to one.
* Each new exit profile on the original sites is at sup distance less than \(\epsilon_0\) from the convex hull of the old exit rows. Allow arbitrary feasible entrances and arbitrary feasible rates among new sites, including directed cycles.

Then the new sharp defect \(2T_{\rm new}-(3a_{\rm new}-1)_+^2\) cannot be smaller. In particular the result covers any number of simultaneous copied-row mixtures and entrance changes. It allows more than the first-order LP. Its neighborhood size is not asserted uniform over \(d\).

**Proof.** Suppose instead there is a sequence of strict improvements with these three tolerances tending to zero. The old scores converge to \(a\) and the trace to \(T\). Writing the new minimum as \(a+\alpha\), strict improvement and \(h>0\) imply \(\alpha\to0\). All constants below depend only on the fixed old graph. The error estimates are uniform in the number of new sites.

Fix a small positive threshold \(\theta\). Call an added site good if its pair of profiles on the old sites is within \(\theta\) in sup norm of a copy, meaning a row and its corresponding column. Assign it that label. The old sites are good with their own labels. The remaining sites are exceptional, of total mass \(\beta\). On the old sites every exceptional type has, for sufficiently late terms, unnormalized earning in probability units at most
\[
                  h\,x^Ts-r^TXCXs\le ah-T-\kappa_\theta           \tag{21}
\]
for some \(\kappa_\theta>0\). Otherwise pass to a limit of profiles in the finite box. The exit is in the hull and has mass \(a\), the pair remains at least \(\theta\) from every copy and violates the strict exposure just proved. The compactness used here is only in \(2n\) coordinates. If there are no exceptional sites the terms involving them vanish.

Normalize the good sites to mass one, with masses \(y\), diagonal \(Y\), and label masses \(x+z\). Thus \(\mathbf1^Tz=0,\ z\to0\). On these sites write \(W_{uv}=C_{i(u)i(v)}\), \(R=W+V\) for the actual kernel. For each row and each column of \(V\), its weighted absolute sum is at most \(\eta=\theta+o(1)\). Indeed entries against the original sites satisfy the profile tolerance and all other sites together have small mass. In each same-label square extract the skew part of \(V\) to form \(K\), zero off these squares. Define
\[
 M_0=\int_{y,y}|V-K|,\qquad
 L_0=\int_y\ell_u,\qquad
 \ell=(1-\beta)Ry+\beta\bar s-(a+\alpha)\mathbf1\ge0 ,
\]
where \(\bar s\) is the mean entrance vector from the good sites to the exceptional ones. Here and below use any zero mean vector when \(\beta=0\). Inside a same-label square the symmetric error is nonpositive because its reference value is \(1/2\). All integrals in this proof use the indicated normalized masses.

Put \(\rho=M_0+L_0+\beta\). The following estimates explain the role of the half diagonal.
\[
       \|z\|_1+|\alpha|=O(\rho),\qquad
                       \int_y |Vy|=O(\rho).                     \tag{22}
\]
For the first, average the row equation separately on each label. The average of \(Ky\) there is zero by skew symmetry, and label masses stay bounded below. Hence \(Cz-\alpha\mathbf1=O(\rho)\) coordinatewise. This system with \(\sum z=0\) has bounded inverse because \(C\) is invertible and \(C^{-1}\mathbf1=\mathbf1/a\). Now use the unaveraged row equation and \(\ell\ge0\) for the second estimate. Also \(\rho\to0\) since only a vanishing mass of sites is new. With \(s_*=\int_y\bar s\), double regularity gives the exact mean identity
\[
 \int_{y,y}V
     =\frac{L_0+\alpha+\beta(a-s_*)}{1-\beta}-z^TCz .           \tag{23}
\]

Let \(P_0\) denote the lift by labels of \(CXC\), \(X=\operatorname{diag}x\). For some fixed \(\gamma>0\), (20) gives
\[
          \int_{y,y}V_{uv}((P_0)_{vu}-h)\ge\gamma M_0 .         \tag{24}
\]
On a gap both changes are nonnegative with positive coefficients. On an arc, split the change into deleting an amount and reversing an amount. The two strictly positive prices are \(h-P_{ji}\) and \(P_{ij}-P_{ji}\) in probability units. A reversed unit counts twice in the absolute norm. Within a label only the symmetric error contributes and \(P_{ii}<h\). Taking the minimum with the reversal price halved proves (24).

We record the uniform trace estimate for the good part. With \(T(R,y)=\operatorname{tr}((RY)^3)\),
\[
 T(R,y)=T+3\int_{y,y} V_{uv}(P_0)_{vu}
                      +O(\rho^2+\eta\rho).                     \tag{25}
\]
Indeed \(T(W,y)=T(C,x+z)=T+O(\|z\|_1^2)\) by constant rooted returns. In the linear term \(WYW-P_0\) is constant on label rectangles, of size \(O(\|z\|_1)\). The skew part integrates to zero there. For the quadratic word, let \(c_v=\sum_u y_u|V_{uv}|\) and \(e_v=\sum_{i(w)\ne i(v)}y_w|V_{vw}|\). Replace \(W_{wu}\) by \(W_{vu}\) in the product \(V_{uv}V_{vw}W_{wu}\). The error is supported off the label of \(v\). Hence
\[
 |\operatorname{tr}(WYVYVY)|\le\int_y c_v\big(|(Vy)_v|+e_v\big)
                  \le\eta\left(\int_y|Vy|+M_0\right).
\]
Finally the pure skew cubic vanishes. Telescoping the cubic from \(K\) to \(V\) gives absolute error at most \(3\eta M_0\), since the row and column bounds also hold for \(K\). These estimates prove (25).

Let \(\bar c\) be the mean cost of one exceptional site against the good part. A triple has zero, one, two or three exceptional positions. Consequently
\[
 T_{\rm new}=(1-\beta)^3T(R,y)+3\beta(1-\beta)^2\bar c+O(\beta^2).
\]
Both \(\bar c\) and \(s_*\) differ by \(o(1)\) from their old-site versions, uniformly over profiles, since the original masses converge and all rates are bounded. Keeping the exceptional error separate is important because \(\kappa_\theta\) may be small. Combining (21)–(25) and expanding the square gives
\[
 \frac{D_{\rm new}-D}{6}
 \ \ge\ \gamma M_0+hL_0+\beta\kappa_\theta
          -O(\eta (M_0+L_0+\beta)+\rho^2)-o(\beta).
\]
For the required absorption, sharpen the \(\eta\) term as follows. In the quadratic word the contribution of a row discrepancy caused by the exceptional sites can be bounded by \(o(\beta)\) instead of \(O(\eta\beta)\). The absolute column sums of \(V\) have mean \(\int |V|=o(1)\). In the unaveraged row equation the part other than \(\ell/(1-\beta)\) has sup norm \(O(\rho)\) by (22). Multiplying it by the absolute column sums and integrating gives \(o(\rho)\). The remaining contribution is at most \(\eta L_0/(1-\beta)\), besides \(2\eta M_0\). All other occurrences of \(\eta\) multiply \(M_0\). We obtain
\[
 \frac{D_{\rm new}-D}{6}
    \ge \gamma M_0+hL_0+\beta\kappa_\theta
                -O(\eta)(M_0+L_0)-o(\rho).                      \tag{26}
\]
Choose \(\theta\) small relative to \(\gamma,h\) first. Then take the sequence sufficiently late for its fixed positive \(\kappa_\theta\). This excludes strict improvement if \(\rho>0\). If \(\rho=0\), (22) gives \(z=\alpha=0\), all off-label rates are the prescribed ones, and the internal skew parts have zero weighted row sums. The trace is unchanged by the same expansion. This proves the assertion. \(\square\)

**BARRIER · Scope.** A new exit row a fixed distance outside the hull can escape, and (19) supplies such a strategy. The argument does not turn positive-defect traps into counterexamples to the negative-input implication. It does explain why adding arcs among multiple near-copy entrants, including transposed copies after reversing the whole problem, need not supply a descent.

## 7. PROVED · A cut-only separation criterion for unrestricted CH(3)

The half-integral theorem required a price hypothesis. The following **equivalence of universal statements** does not require any price hypothesis. It uses a different test domain. It does not assert that restricting a given graph’s menu preserves its game value.

Take an ordinary \(d\)-outregular oriented graph \(A\) with **zero** diagonal, \(a=d/n>1/3\), \(T=\operatorname{tr}(A^3)/n^3\). Allow just disjoint subsets \(R,S\), \(|R|=d\). Define the finite linear program
\[
 \Gamma(A)=\max_{\nu}
       \left[ H \min_i\Pr_\nu(i\in S)
                      -\frac{\mathbb E_\nu e_A(R,S)}{n^2}\right]-(aH-T).
                                                                    \tag{27}
\]
Here \(\nu\) is any probability on these ordered disjoint pairs, with no cardinality bound on \(S\). In particular \(R=O_j,\ S=I_j\) sampled by uniform \(j\) gives zero gain. The dual minimizes \(\max_{R,S}(w(S)-e_A(R,S)/n^2)-(aH-T)\) over \(w\ge0,\sum w_i=H\). Thus this test uses only ordinary disjoint cuts. There are no fractional profiles or diagonal conventions to select in it.

**PROVED · Separation theorem.** For either objective of §4.1 the following are equivalent.
\[
 \boxed{\begin{array}{l}
 \mathcal D\ge0\text{ for all soft kernels with zero diagonal}\\
 \quad\Longleftrightarrow\quad
 \Gamma(A)>\mathcal D(A)^2\text{ for every such graph with }\mathcal D(A)<0 .
 \end{array}}                                                       \tag{28}
\]
For the sixth-power objective the first statement is equivalent to CH(3) by [Turn 52 §1.1](dag_turn52_global_datg.md). The sharp objective implies CH(3). Its converse is not assumed.

Let \(D_*\) be the infimum over all finite zero-diagonal kernels. This equals the infimum over ordinary outregular orientations by the rational residue construction of Turn 52 §2.1. In brief, rational approximation and downward row equalization suffice. Take cell sizes proportional to the weights and divisible by a common rate denominator. On each pair of cells, use a uniformly shifted residue difference to realize disjoint forward and reverse residue sets of the prescribed sizes. Every row has its exact score. Three distinct cells use independent shifts, and a triangle cannot repeat a cell. The expected trace density is the given one, so some realization is at least as good for minimization.

The proof of Turn 53 (22) applies directly in this zero-diagonal domain. For completeness let \(\sigma=\min_i\Pr(i\in S),\ c=\mathbb E e(R,S)/n^2\). Keep old mass \(1-\epsilon\), add mass \(\epsilon\nu\) of types, put no arcs within the new part, and set their exits and entrances to
\[
        (1-2\epsilon)\mathbf1_R+2\epsilon\mathbf1,\qquad
        (1-2\epsilon)\mathbf1_S .
\]
The minimum score is at least \(a+\epsilon(\sigma-a)-2\epsilon^2\sigma\). Even at \(\sigma=1\) the new rows clear this bound by \(\epsilon(1-2a)+2\epsilon^2 a\). Conditioning on the number of new labels gives
\[
   T'\le(1-\epsilon)^3T+3\epsilon(1-\epsilon)^2(c+2\epsilon)+3\epsilon^2
         \le T+3\epsilon(c-T)+12\epsilon^2.
\]
Use the supporting line of \(f\), \(0\le H\le1/2\), an optimal mixture and \(\epsilon=\Gamma/10\) when \(\Gamma>0\). Since \(\Gamma\le H+T\le3/2\), this is feasible. It gives
\[
                      \frac3{10}\Gamma(A)^2\le\mathcal D(A)-D_* . \tag{29}
\]
If \(D_*<0\), take an ordinary graph with \(\mathcal D<D_*/2\) and \(\mathcal D-D_*<(3/10)(|D_*|/2)^4\). This contradicts the right side of (28). The other implication is vacuous on a universally nonnegative domain. This descent proof explains why an arbitrarily small positive tolerance depending on the defect and bounded below away from zero on closed negative intervals would work as well.

### 7.1. BARRIER · Zero-cost types can be removed from the proposed proof strategy

In (28) one can additionally impose **both** the following restrictions on the test graphs.

1. Every prescribed set of \(b\ge3\) distinct vertices, with any prescribed directions to a fresh vertex, has at least \(L\ge1\) witnesses, for fixed \(b,L\).
2. For every \(|R|=d\), \(|V\setminus(R\cup O(R))|<n/5\).

To prove this, it suffices to approximate any supercritical outregular orientation in density and trace by such orientations, because the negative infimum in (29) can still be approached. Independently replicate vertices to order \(N\). On each unordered pair reserve each direction with probability \(\rho\), exclusively, leaving the original pair otherwise. Override the old pair when reserved. For fixed sufficiently small \(\rho>0\), the following events hold simultaneously with positive probability at a sufficiently large finite replication.

* Every vertex has fewer than \(2\rho N\) reservations in each direction. The fourth central moment of a sum of \(N-1\) independent Bernoulli trials is at most \(3N^2\), by expansion, so the union failure probability is at most \(6/(\rho^4N)\).
* Every prescribed tuple has its witnesses using reserved incidences alone. The union failure probability is at most \((2N)^b L N^{L-1}(1-\rho^b)^{N-b-L}\).
* Every disjoint pair of sets of sizes at least \(N/3,N/5\), respectively, has a reserved forward arc. The failure probability is at most \(3^N(1-\rho)^{N^2/15}\).

Choose \(\rho\) small enough that \(a-2\rho>1/3\) and \(a-2\rho>2\rho\). Trim only nonreserved exits to degree \(\lfloor(a-2\rho)N\rfloor\). The score error is at most \(2\rho+1/N\). There are at most \(8\rho N^2+N\) changed ordered entries, and the trace density changes by at most \(3(8\rho+1/N)\) by counting the three positions. This proves the two restrictions with arbitrary accuracy. The argument only needs approximation of supercritical scores. A negative infimum is separated from the zero-defect threshold.

**KILLED · Zero-cost-only strategy on this domain, conditional on a negative input.** Every zero-cost disjoint pair in (27) has \(|S|<n/5\). A mixture solely of such pairs gives \(\min_i\Pr(i\in S)<1/5\) by averaging. On a negative input, for either objective,
\[
                   aH-T>aH-f(a)/2\ge H(1-a)/2\ge H/4 .           \tag{30}
\]
For the sharp function \(f/(2H)=(3a-1)/2\), and for the sixth power it is \((a-1/3)/2\). Thus every such mixture lies strictly **below** the baseline. The same support bound holds for a continuous zero-cost type on the half-diagonal version of an orientation with the stated no-empty-rectangle property. Its exit support has at least \(d+1\) labels and its entrance support is disjoint because the diagonal is positive. This obstruction does not exclude mixing free and costly types. It makes no assertion that a negative graph exists.

**PROVED · A price-free equivalent form.** One may even restrict the strategies in (28) to pairs with \(e(R,S)>0\) on the first test class in §7.1. Indeed every arc has a reverse two-step path by the witness test, so all the copied pairs remain available. The proof of (29) is unchanged for this smaller menu. In particular the following single statement would prove unrestricted CH(3), and is equivalent to it. Use the sixth-power slope \(H\), and on every negative graph in this doubly restricted domain find a probability distribution on disjoint pairs with \(|R|=d,\ e(R,S)>0\) such that
\[
       \boxed{\quad
        \min_i\Pr(i\in S)>
           a-\frac{T}{H}+\frac{\mathcal D^2}{H}
                       +\frac{\mathbb E e(R,S)}{n^2H}.
             \quad}                                               \tag{31}
\]
Unlike a zero-cost expansion test, this is a requirement on a common distribution for every column. All quantities in (31) are rational on the input graph. Finite LP duality supplies the opposite certificate if the strict test fails. The unproved part is obtaining this distribution on **all** hypothetical negative inputs.

## 8. PROVED · Exact replay and adversarial checks

Run the standalone lab with

```sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn54_global_datg_lab.py
```

The harness uses integers and exact rational or symbolic arithmetic. Integer array products have explicit order and scaling guards. The maximum-flow code verifies capacities, conservation and an equal-value cut. The transitive game code verifies the dual by exhaustive endpoint maximization with the half coordinate fixed by symmetry and verifies the primal by translating a maximizing type. It separately optimizes all two-copy lines by splitting at every sign change and checking the exact polynomial extrema. The structural arguments justify extending the checks to arbitrary mixtures where stated.

**PROVED · Selected results.** In the table \(S\) denotes the step set of a cyclic Cayley graph. The last three columns are multiplied by \(8n^2\). The pair column allows both the interpolation parameter and the entrance set to vary. These are exact optimization certificates on the named inputs, not a classification by order.

| \(n\) | \(S\) | Sharp defect | Full gain | Pair gain |
|---:|---|---:|---:|---:|
| 16 | \(1,2,3,5,7,10\) | 96 | 12 | 0 |
| 17 | \(1,2,3,4,8,10\) | 96 | 16 | 0 |
| 19 | \(1,2,5,6,7,9,15\) | 144 | 24 | 0 |
| 20 | \(1,2,3,5,8,11,13\) | 144 | 19 | 0 |
| 22 | \(1,3,4,7,8,9,16,17\) | 144 | 8 | 0 |
| 24 | \(1,2,3,6,8,9,11,17,19\) | 144 | 4 | 0 |
| 15 | \(1,2,4,5,7,9\) | 144 | 52 | 3 |

The last example is from a separate deterministic random sample with seed 540017. It shows the line optimizer can detect genuine gain. The lab also checks the trace and charge identities at nonuniform weights, the interval cut theorem against disjoint colorings, the compression estimates on rational profiles, both directions of the trap, and the full block expansion for simultaneous insertions. It checks the closed-form tower charges, including \(C_7^{1,2}[C_4]\) and \(C_4^{\circ3}\), and solves the incidence flows independently. It tests the weak-price formula on an interval, the base trap and the square of the four-cycle. On the base trap the maximum exterior size in (12) is one, so \(n^2\Delta_{\rm CH}=97/8-(11/2)p\) there, \(p=nH\).

For the **zero-diagonal** test (27), the lab separately solves four transitive examples, with and without the positive-cost constraint, under both slopes. In the 16-site example at the sharp slope, \(n^2\Gamma=5\) for both menus. The lab checks the actual finite enlargement of (29) for the positive-cost optimizer. The change of diagonal changes the score and the baseline, so this value differs from (19). All prices quoted for transitive graphs are minimizing uniform prices. No negative graph was used or found.

## 9. OPEN · Verdict

The charge restricted to a triple’s own pairs has a sharp universal limit. A proof retaining its capacities must move resources beyond the incidence network, in some cases between different components. The insertion game survives. Its non-copied exits matter even when all copied mixtures and simultaneous small perturbations are allowed. The full game escapes the demonstrated traps. The key missing conclusion is (31), or another argument excluding a negative input. The obstructions proved here do not rule out such a conclusion. Neither CH(3) nor the general-cutoff conjecture is proved here.
