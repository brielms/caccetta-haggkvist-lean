# Stationary return identities at several lengths

## Results and scope

Write $O(x)$ and $I(x)$ for the out- and in-neighborhoods of a vertex of a finite nonempty oriented graph $D$. Let $A$ have tail rows, $B_q=I+qA$, $n=|V|$, $q\ge 2$ an integer and $d_0=\delta^+(D)$. A graph is $q$-free if it has no directed cycle of length at most $q$. This excludes all positive closed walks through $q$, by taking a shortest closed subwalk. The literal conclusion is $n\ge qd_0+1$. The weighted conclusion is
$$
 t_q(w):=\min_x (w_x+q w(O(x)))\ \le\ W:=\sum_x w_x
 \quad\text{for every }w\ge0.
$$
Here and below a vector evaluated on a set means its sum there.

* **A and B.** There is an exact identity for every modulus $\ell\ge2$, with arbitrary stochastic kernels, and a version for nonuniformly spaced lengths. The formula retains the initial surplus, the branching terms and the unreached mass. Applied in two directions it gives **$n\ge qd_0+1$ if the graph is $q$-free and has no odd cycle through $2q-1$**. In particular every $3$-free counterexample at $q=3$ would need a directed pentagon as well as an even cycle of length 4 or 6. The full weighted conclusion follows under the odd-cycle exclusion through $2q+1$. Neither exclusion restricts the number of even cycles. Sections 3–4 give quantitative versions allowing odd cycles as well.
* **C.** For $q\ge3$ on the tight boundary $n=qd_0+1$, a $q$-free graph of exact outdegree $d_0$ with directed vertex connectivity $d_0$ is a power of a directed cycle. Local acyclicity follows in the proof. This supplies a matching explicitly. In the out-regular problem even universal existence of an ordinary fractional perfect matching in the disjointness graph would imply unrestricted literal CH at that cutoff. Section 5 separates this issue from the sign of the prescribed vector.
* **D.** Different layers may account for a vertex as a fan center and as a fan target. The resulting bound keeps the masses of the two unions separate. It permits mixtures and gives an extra unit in the cutoff when the unions are disjoint. Candidate centers can also send arcs outside the assigned sets under the local probability condition in (16).

I do not prove unrestricted CH, improve the general $0.3427n$ benchmark in the question, or settle matching on all tight regular graphs. The statements are mathematical proofs. The [exact verifier](verify_astra_w2_2.py) checks finite instances and certificates.

The starting points are [the supplied synthesis, §§1–3, 8 and 10](../astra_u6_sovereign_datg_field_and_full_ch_synthesis/report.md), including its attribution of the bipartite recurrence to Bo Ning, and [the ledger](../LEADS_LEDGER.md). All arguments used here are given below. There is no prescribed stationary marginal, entropy lower bound, stationary second-neighborhood conjecture, flux average or separate-copy packing assumption (D58, D67, D76, W19, W75).

## 1. One recurrence with two transition matrices

Use a finite vertex set, positive masses $b_y$, and a positive real $d$. Let $P$ be stochastic on the arcs with $P_{xy}\le b_y/d$. Such a choice is possible exactly when $b(O(x))\ge d$ for all $x$, by normalizing the masses on a row. Every stochastic $P$ admits caps, for instance by decreasing $d$ for fixed $b$. Take any stationary probability $\mu$. Existence follows by taking a limit point of Cesàro averages of the successive laws, whose change under one step has norm at most $2/N$ after $N$ terms. Define
$$
 \beta=d\sum_y\mu_y^2/b_y,\qquad
 \Phi(R)=\sum_x\mu_x\mu(R(x)).
$$
Every positive power of $P$ has the same caps by convexity of the final step, and the same stationary law.

Let $T,K$ be **any** two such capped stochastic matrices preserving $\mu$, supported respectively by relations $L,M$. Write $LRM$ for composition in walk order. Given a relation $R$, put $R'=L\cup LRM$, $U_z=\{y:z\in R(y)\}$ and $\alpha_{zy}=dK_{zy}/b_y$. Then
$$
 K_z(R'(x))=T_x(U_z)+\sum_{y\notin U_z} T_{xy}\alpha_{zy}+s(x,z). \tag{1}
$$
The following formulas define the nonnegative remainder.
$$
 s(x,z)=
 \begin{cases}
 \sum_{y\notin U_z}T_{xy}(1-\alpha_{zy}),&T_x(U_z)>0,\\[2mm]
 K_z(R'(x)\setminus L(x))+
 \sum_{y\in L(x)}K_{zy}(1-dT_{xy}/b_y),&T_x(U_z)=0.
 \end{cases}
$$
Indeed the first case gives $M(z)\subseteq R'(x)$, so the left side is one. In the second, the overlap is supported in $L(x)$, and terms with $y\in U_z$ have $T_{xy}=0$. The identity also holds with an enlarged $R'\supseteq L\cup LRM$, using that enlarged relation in the second case.

Average against $\mu_x\mu_z$. Stationarity on the right endpoint gives the left side below, and stationarity on the left endpoint gives both terms involving $T$.
$$
 \Phi(R')=\Phi(R)+\beta-
 \sum_{z,y:\ z\in R(y)}\mu_z\mu_y\alpha_{zy}+S,\qquad
 S=\sum_{x,z}\mu_x\mu_zs(x,z).                                  \tag{2}
$$
Here $\sum_{z,y}\mu_z\mu_y\alpha_{zy}=\beta$. For the starting relation write
$$
 \Phi(L)=\beta+J_L,\qquad
 J_L=\sum_x\sum_{y\in L(x)}\mu_x\mu_y(1-dT_{xy}/b_y)\ge0.        \tag{3}
$$
For unit masses, exact outdegree $d$ and $T=K=P=A/d$, $L=M=A$, (1) multiplied by $d$ is exactly the disjoint count in the synthesis. Even a zero transition on an available arc is allowed. Reach relations here use **all** allowed arcs unless explicitly restricted.

### Divisible returns

Let $D^a$ denote the relation of walks of exactly $a$ steps. Fix $\ell=a+c$ with $a,c\ge1$, use $L=D^a$, $M=D^c$, $T=P^a$, $K=P^c$. Set
$$
 R_j=\bigcup_{i=0}^{j-1}D^{a+i\ell},\quad F_j=\Phi(R_j),\quad
 \kappa(z,y)=\min\{i\ge1:z\in D^{i\ell-c}(y)\}
 \quad((z,y)\in M),
$$
with empty minimum infinite. This is the first closed length in units of $\ell$ after a prescribed $c$-step segment from $z$ to $y$. We have $R_{j+1}=L\cup LR_jM$. Summing (2) from (3) proves, for every $h\ge1$,
$$
 \boxed{1=\sum_{(z,y)\in M}\mu_z\mu_y\alpha_{zy}\min(h,\kappa(z,y))
       +J_L+\sum_{j=1}^{h-1} S_j+1-F_h.}                        \tag{4}
$$
Indeed each segment contributes once initially and once per $j<h$ for which $\kappa>j$. In particular choose **$a=\ell-1,c=1$** to keep the original arcs. With exact degree and uniform transitions the coefficient on each arc is exactly $\mu_z\mu_y$ for every $\ell$. Keeping both outside steps equal to one would always advance the old lengths by two. Changing the prefix is essential.

For $c=1$, unit masses, exact outdegree $d$ and uniform transitions set $\sigma=\sum\mu_x^2$, $b_e=(h-\kappa_e)_+$ (a scalar charge, distinct from the mass vector) and $\mathcal R=J_L+\sum S_j+1-F_h$. A graph with $n\le qd$ must satisfy, for **each** $\ell$ and $h>q$,
$$
 \sum_{z\to y} b_{zy}\mu_z\mu_y
   =hd\sigma-1+\mathcal R\ \ge\ (h-q)d\sigma+\mathcal R.          \tag{5}
$$
For example, if $h=q+1$ and $g=\lfloor q/\ell\rfloor+1<h$, the fraction of the arc weight $\mu_z\mu_y$ on $\kappa\le q$ is at least $(1+\mathcal R/(d\sigma))/(h-g)$ on a $q$-free counterexample. The total arc weight is $d\sigma$. At $\ell=2$ a return through $2q$ must be simple by $q$-freeness. For $\ell>2$ these returns can be nonsimple. Repeating a cycle can create a divisible walk without any divisible simple cycle.

There is also rigidity. In a strongly connected $d$-out-regular graph each arc lies on a simple cycle of length at most $n$, so $\kappa\le n$ by repetition. If $\ell\ge3$ and $\sum_{z\to y}\mu_z\mu_y\kappa_{zy}=1$, then $J_L=0$. All masses $\mu_x$ are positive by stationarity along paths. Thus every $D^{\ell-1}(x)$ has exactly $d$ elements. Every vertex has a preceding walk of length $\ell-3$, so $|D^2(v)|\le d$ and equality follows from any successor. The successors of each $v$ therefore have identical out-neighborhoods. Partitioning by identical rows gives a strongly connected quotient with one successor per class, hence a cycle. Every next class is the whole preceding row by positive indegrees, so all classes have size $d$ and joins are complete. Conversely on such a blowup with $r$ classes the sum is $1/\gcd(r,\ell)$, since each $\kappa=r/\gcd(r,\ell)$ and the stationary law is uniform.

### Nonuniform gaps

Choose marks $0=t_0<t_1<\cdots<t_{h-1}$, gaps $g_i=t_i-t_{i-1}\ge2$. Start with $R_1=D^{g_1-1}$, then form $R_i=D^{g_i-1}\cup D^{g_i-1}R_{i-1}D$ for $2\le i<h$. Its lengths are precisely $t_i-t_j-1$ for $0\le j<i$. Apply (2) at each step with $T=P^{g_i-1},K=P$. If no positive difference of marks is a closed length, all deductions vanish. Moreover $R_{h-1}$ is disjoint from reversed adjacency, so
$$
 1\ \ge\ \Phi(R_{h-1})+\Phi(D)\ \ge\ h\beta .                    \tag{6}
$$
This is stated for $h\ge2$. For $h=2$ the terminal exclusion uses $g_1$ directly. With returns present one subtracts exactly the deductions in (2) and the terminal intersection, and retains the two starting slacks and all $S$. Equivalently one may add an arbitrary final gap $\ge2$ in (2) to get $h$ gains without using terminal disjointness. The new deduction depends only on the earlier differences.

## 2. Weighted scores and odd cycles

For $r>0$ replace $x$ by $x^0,x^1$ of masses $rw_x,w_x$. Put $x^i\to y^j$ if there is a walk of length $1+i-j$ from $x$ to $y$ in $D$, using identity at length zero. Around any closed walk the shifts telescope. Conversely the primary copy is induced. Write
$$
 P_x^*=\{x^1\}\cup O(x)^0,\qquad
 O_L(x^0)=P_x^*,\qquad O_L(x^1)=\bigcup_{y\in O(x)}P_y^* .
$$
Without sinks the minimum outgoing mass in the lift is exactly $d=t_r(w)$. A sink proves the weighted inequality immediately. Use positive weights first and extend conclusions to zero weights by continuity.

In (4) on this lift write $\mathcal D=\sum\mu_z\mu_y\alpha_{zy}(h-\kappa_{zy})_+$ over the segment relation and $B=(r+1)W$. Completing a square gives the **weighted identity**
$$
 1=\frac{h t_r(w)}{B}
 +h t_r(w)\sum_v\frac{(\mu_v-b_v/B)^2}{b_v}
 -\mathcal D+J_L+\sum_{j<h} S_j+1-F_h.                         \tag{7}
$$
The sums in $j$ start at one. This holds for every choice of capped transitions on the lift. At $r=q,h=q+1$ the weighted conclusion follows whenever the positive terms after the leading term cover $\mathcal D$. In particular absence of closed walks of lengths $\ell,2\ell,\ldots,q\ell$ suffices for any $\ell\ge2$. More generally **$q+1$ marks as in (6) suffice**, since $\beta\ge t_q(w)/B$ by Cauchy–Schwarz.

**Weighted odd-cycle theorem.** Suppose $D$ is $q$-free with no odd cycle through $2q+1$. Take $k=\lfloor q/2\rfloor$ and the marks
$$
 \{0,2,\ldots,2k\}\ \cup\ \{2k+3,2k+5,\ldots,2q+1\}.
$$
There are $q+1$ marks. Differences within either block are at most $q$ and cross differences are odd through $2q+1$. Any nonsimple positive closed walk splits into two positive ones of total length at least $2q+2$. Thus the marks work in $D$ and its lift, giving $t_q(w)\le W$.

**Separation from the constant-modulus tests.** For $q\ge3$ let $c$ be the least even integer greater than $q$. Start with a directed $c$-cycle of independent cells with complete forward joins. Keep $X_0\to X_1$ and also put internally disjoint routes from $X_0$ to $X_1$ of lengths $1+L-c$ for
$$
 L=c+2,c+4,\ldots,2c-2,\quad\text{and}\quad L=2q+3 .
$$
Use nonempty independent cells on the routes, again with complete joins. Closed lengths are exactly the positive sums of $c$ and the displayed $L$'s, by cutting at $X_0$. The graph is strongly connected and aperiodic (the gcd divides $c,c+2,2q+3$). It has every even closed length at least $c$ by reducing modulo $c$, and no odd one through $2q+1$. For every $\ell\ge2$ some $j\ell$ with $1\le j\le q$ is such an even length. Take $j=q$ for even $\ell$ and $j=2\lfloor q/2\rfloor$ for odd $\ell$. Thus none of the constant-modulus absence tests works.

Take the original cells of size $d$ and the internal cells of size $d$ as well. On the original cycle alone there are $d^c$ short even cycles. To ensure failure of the synthesis's (22) on **every** degree-$d$ pruning, make just the first internal cells of the detours smaller, with total size $<d$ (choose $d$ large). Outdegrees are still at least $d$. Every pivot keeps a direct branch and all other rows of size $d$ remain unchanged. At each vertex in $X_{c-1}$ all $2d$ incident cycle arcs remain on $c$-cycles. Thus the maximum charge sum for $h>q$ is at least $2d(h-c/2)>2d(h-q)$.

These graphs have no selected-successor grading of the original type at any period $\ge2$. Selected vertices in the same cell have the same layer since they have the same nonempty row. There is a selected pivot in $X_0$ because $X_{c-1}$ can only go there. All first cells after that pivot are in its next layer. From a vertex of each such cell follow selected successors back to the pivot cell. This forces the period to divide every route's cycle length, a contradiction. Taking last $L=2q+1$ instead exhibits the distinction between the two odd-cycle hypotheses.

## 3. Opposite directions and the exact cost of odd returns

Let $m=\lceil q/2\rceil$, $k=\lfloor q/2\rfloor$. Set
$$
 U=D\cup D^3\cup\cdots\cup D^{2m-1},\qquad
 V=D^2\cup D^4\cup\cdots\cup D^{2k}.
$$
In the original $q$-free graph (2)–(3) give
$$
 \Phi(U)=m\beta+E_U,\qquad \Phi(V)=k\beta+E_V,\qquad E_U,E_V\ge0.
$$
For $U$ use the ordinary odd recurrence. For $V$ with $k=1$ use (3) with $P^2$. Otherwise build the first $k-1$ odd lengths and use **one last prefix of length two** and suffix of length one. This produces exactly $V$. All intermediate deductions test even returns of length at most $q$. Thus the $E$'s are explicit sums of $J$ and $S$, counting a shared initial calculation once for each reach mass in which it occurs.

Let $H=V\cap U^\top$, and let $Z$ be the off-diagonal complement of $V\cup U^\top$. Neither $U$ nor $V$ has loops. Inclusion-exclusion gives
$$
 1=\sum_x\mu_x^2+q\beta+E_U+E_V+\Phi(Z)-\Phi(H).                 \tag{8}
$$
Each pair in $H$ closes an odd walk through $2q-1$, necessarily a cycle. Conversely any odd cycle of length $q<L\le2q-1$ admits such a split, by taking the even leg $2k$ and the remaining positive odd leg $L-2k\le2m-1$.

**Literal odd-cycle theorem.** If no such cycle exists, then
$$
 1\ge\sum_x(1+qd/b_x)\mu_x^2,\qquad
 \sum_x\frac{b_x}{b_x+qd}\ge 1.                               \tag{9}
$$
The second inequality is Cauchy–Schwarz. With $b_x=1,d=d_0>0$ this gives $n\ge qd_0+1$, with sinks again immediate. Equality occurs at $d_0=1$ on an even $(q+1)$-cycle for odd $q$. For positive nonuniform masses (9) is a nonlinear open-neighborhood inequality. The extra two units in the weighted hypothesis of §2 have not been removed here.

**Sharpness within these length arguments.** Suppose $q\ge3$ and the only excluded lengths available are $1,\ldots,q$ and odd lengths through a cutoff $L$. Two nonempty families of positive lengths separated by at least two within each family, of total cardinality $q$, have largest cross sum at least $2q-2$. Indeed their maxima are at least $2r-1,2s-1$ for $r+s=q$. Equality gives an even sum greater than $q$. Thus certifying disjointness by excluding every cross sum requires $L\ge2q-1$. Similarly $q+1$ marks separated by at least two span at least $2q$, and equality again gives an even difference outside the excluded range. The marks proof requires $L\ge2q+1$. Both lower bounds on $L$ are attained by the length sets used here. This is sharpness for these two exclusion arguments only.

With exact outdegree $d$, uniform transitions and unit masses, a graph with $n\le qd$ needs
$$
 \Phi(H)\ge \sigma+E_U+E_V+\Phi(Z).
$$
This also holds after every $d$-out-regular pruning at that threshold. The condition $E_U+E_V+\Phi(Z)\ge\Phi(H)$ suffices for the literal conclusion. Retaining all terms as an equality is just accounting. The following local test uses only some of them.

**A triangle-cutoff criterion.** In a $3$-free $d$-out-regular graph put
$$
 c_{xz}=|O(x)\cap I(z)|,\qquad a_{xz}=|O(x)\cap O(z)|.
$$
For every $(x,z)\in H$ (a two-step path forward and a three-step path back), suppose
$$
                         2c_{xz}+a_{xz}\le d .                  \tag{10}
$$
Then $n\ge3d+1$. Indeed on this pair the coefficient of $\mu_x\mu_z$ in $E_V$ is $1-c_{xz}/d$ by (3). The active case of (1) gives $1-(c_{xz}+a_{xz})/d$ in $E_U$, since $I(z)$ and $O(z)$ are disjoint. Their sum pays one. One may instead sum the signed surplus $1-(2c_{xz}+a_{xz})/d$ on $H$ with weights $\mu_x\mu_z$ and ask for a nonnegative total. No lower bound on masses of other pairs is used.

For example take the Cartesian power of $C_7^{1,2}$ with $r\ge3$ factors. A step adds 1 or 2 in just one coordinate modulo 7. It is $3$-free and every arc lies on both a 4-cycle and a 5-cycle, using sums $1+2+2+2=1+1+1+2+2=7$ in its coordinate. For a pair in $H$ all five steps use the same coordinate since every used coordinate requires at least four. Thus $c_{xz}\le2$, $a_{xz}\le1$ (the rows along that coordinate are distinct two-term intervals, and steps in other coordinates cannot be common). Hence (10) holds at $d=2r$. Equal independent blowups scale all three counts together. In this family the even bound (22) at any $h>3$ gives only $2d$.

**Exact use of the slack near equality.** On the tight circulant with steps $1,\ldots,d$ modulo $qd+1$, $d\ge2$, walks of length $i$ give every sum from $i$ through $id$. The odd and even unions are the intervals $[1,(2m-1)d]$ and $[2,2kd]$. The even interval and reversed odd interval cover every nonzero residue except possibly 1. In fact 1 is missing from both when $q$ is even, and the reversed odd interval starts at 1 when $q$ is odd. Thus, with $\epsilon=1$ for even $q$ and 0 otherwise,
$$
 nE_U=(m-1)d,\qquad nE_V=kd-1,\qquad n\Phi(Z)=\epsilon,\qquad
 n\Phi(H)=(q-1)d-1+\epsilon .
$$
The slacks and uncovered mass pay the overlap exactly. At $q=3$, discarding just the branching remainder $S_1=E_U=d/n$ loses the certificate. These equalities use interval lengths, with no stationary entropy argument.

## 4. Choosing transitions and retaining local credit

For (4) take $c=1$. With $f_{zy}=\mu_zP_{zy}$ a stationary flow, the exact defect is
$$
 \mathcal D=d\sum_y(\mu_y/b_y)\sum_z b_{zy} f_{zy},
 \qquad b_{zy}=(h-\kappa_{zy})_+ .
$$
Only arcs are summed. For the **worst conditional mean** over heads of positive stationary mass, the linear feasibility test at a trial bound $\rho$ is
$$
 f\ge0,\quad \sum\mu=1,\quad
 \sum_y f_{zy}=\mu_z,\quad \sum_z f_{zy}=\mu_y,\quad
 df_{zy}\le b_y\mu_z,\quad
 \sum_z b_{zy}f_{zy}\le\rho\mu_y\quad(\forall y).                 \tag{11}
$$
Here the balance equations are imposed at every tail and head. Conversely divide positive rows by their mass and use any admissible row at zero mass, assuming every row has capacity $d$. Thus (11) is exact for that optimization. The smallest feasible $\rho$ exists by compactness, with $\rho\le h$ when the row caps are feasible. Feasibility gives $\mathcal D\le\rho\beta$, hence
$$
 1\ge (h-\rho)\beta+\mathcal R,\qquad
 \mathcal R=J_L+\sum_{j<h}S_j+1-F_h.
$$
For unit masses this gives $n\ge (h-\rho)d$ for $\rho\le h$, strictly if $\mathcal R>0$. For the lift replace $n$ here by $(r+1)W$. A common variant uses bounds $\rho_y\le h$ and gives $\sum b_y/[d(h-\rho_y)]\ge1$ when all denominators are positive, by Cauchy–Schwarz. Neither worst-case objective is asserted to optimize the entire identity.

There are two pitfalls. At exact outdegree $d$ with unit masses and the tight cap $1/d$ there is **no tilt**. All entries on the row are forced. Also minimizing the uncorrected product mean in the question can select a worse bound. Consider eight cyclic independent cells of size $d$ with complete successor joins and extra joins from each even cell to the cell two ahead. This is $3$-free. Ordinary arcs have $\kappa=3$ (four steps would all have to be shortcuts, and two suitably placed shortcuts allow six steps). Shortcuts have $\kappa=2$. Use $h=4$, and at even cells put probability $1-u$ on the shortcut and $u$ on the ordinary join, distributing uniformly within each cell. Odd cells take ordinary joins. Each even cell has stationary mass $p=1/[4(1+u)]$, each odd cell $up$, uniform inside.
$$
 \frac{\sum_{z\to y}\mu_z\mu_y\min(4,\kappa_{zy})}{\sigma}
 =d\,\frac{6u+2}{1+u^2},\qquad
 \frac{\sum_{z\to y}\mu_z\mu_y\,dP_{zy}\min(4,\kappa_{zy})}{\sigma}
 =d\left(3-\frac{1-u}{1+u^2}\right).
$$
The first expression is minimized on $[0,1]$ at $u=0$, the worst choice for the second. In (11) the exact optimum is 1, since all charges are at least one and $u=1$ attains it. This choice has $J_L=1/16$ from the omitted shortcuts, so gives $n>3d$. The uniform walk on the full rows ($u=1/2$) has conditional defect $3/2$ at even heads. This comparison fixes the original return graph throughout.

**A refinement of (22) at fixed degree.** In the uniform case let $C_{xz}$ be the arc charge $b_{xz}$, zero on nonarcs. Set
$$
 L_{xz}=\sum_{j<h}s_j(x,z)+{\bf1}_{z\notin R_h(x)},\quad
 D_{xz}=\tfrac12(C_{xz}+C_{zx}-L_{xz}-L_{zx})
$$
using the probability units of (1), with $c=1$, $a=\ell-1$. Any of the nonnegative terms of $L$ can be omitted. For any positive vector $v$ define
$$
 r_x=D_{xx}+\sum_{z\ne x}(D_{xz})_+v_z/v_x.
$$
Then
$$
 1\ge\sum_x(hd-r_x)\mu_x^2,\qquad n\ge hd-\max_x r_x.           \tag{12}
$$
Indeed drop $J_L$, symmetrize, discard negative off-diagonal costs and use $2\mu_x\mu_z\le(v_z/v_x)\mu_x^2+(v_x/v_z)\mu_z^2$. For a nonpositive final bound the conclusion is trivial. Taking $v=\mathbf1$ and $L=0$ gives the synthesis's (22) at $\ell=2$. Keeping $L$ first cancels costs on the same unordered pair. One may also use the reciprocal sum as in (9) if all coefficients are positive.

**Strict improvement with dense short even cycles.** Take eight cyclic cells of $t$ vertices, now putting both steps 1 and 2 at **every** cell, with complete joins. This is $3$-free, $d=2t$, and the charges at $h=4,\ell=2$ are 1 and 2 respectively. Indeed all four-step returns use only step 2 and six-step returns can use four steps of size 1 and two of size 2. The old bound gives $8t-3t=5t$.

In (12) keep just $s_1,s_2$. For $x$ in cell 0, $R_1(x)$ uses cells 1 and 2, $R_2(x)$ cells 1 through 6. For $z$ in cell 1 both updates are inactive, and exactly the half of its row in cell 3 is gained outside $O(x)$. For $z$ in cell 2 both are active, and exactly the half of $O(x)$ in cell 2 is outside $U_z\cup O(z)$. Thus $s_1(x,z)+s_2(x,z)=1$ on **each** arc by rotation. With $v=\mathbf1$ this leaves at most one unit per step-2 arc, so $r_x\le t$ and
$$
                         n\ge 7t>3d .
$$
This example uses no uncovered mass, cross-parity exclusion or kernel change. Each vertex is on both 4- and 5-cycles.

For a strict improvement using only terminal credit, take $h=2,\ell=2$ on a $3$-free graph. Then $C=0$ and the terminal diagonal contributes one, giving $n\ge2d+1$ instead of $2d$. The same argument gives $\lceil q/2\rceil d+1$ at $h=\lceil q/2\rceil$ when $2h-1\le q$ and $q$-freeness holds. The larger gains in §3 use opposite directions. No choice of $v$ alone fixes the loss from discarding all slack on a regular graph with constant incidence sum, since at a minimum coordinate the off-diagonal ratios are at least one.

## 5. Disjoint out-neighborhoods at $n=qd+1$

Assume $q\ge3$, exact outdegree $d\ge1$. Write $F$ for the simple graph joining distinct $u,v$ if $O(u)\cap O(v)=\varnothing$. The prescribed degrees are $p=(I+qA^\top)^{-1}\mathbf1$. The determinant is 1 modulo $q$, so the inverse exists. Summation gives $\sum p=1$ at tight order. In fact no coordinate is zero, by the adjugate formula modulo $q$. In the regular case $p=\mathbf1/n$.

For clarity, nonnegative edge weights on $F$ with degrees $p$ exist exactly when $p\ge0$ and $p(S)\le p(N_F(S))$ for independent $S$. Indeed the inequalities extend to arbitrary $U$ by applying the independent case to $U\setminus N_F(U)$, whose neighbors lie in $N_F(U)\setminus U$. Make two copies of the vertices with supplies and demands $p$, allowing shipments along both orientations of $F$. The cut conditions for full shipment are exactly the inequalities for all $U$ (allowed arcs can have capacity two). Average the two flows on each undirected edge to obtain the weights. Conversely copy edge weights in each direction. This is the matching criterion of the synthesis's Theorem 9 for unrestricted full-fan pairs with $h\ge2$.

**Why this criterion describes the packing.** Use the lift at $r=q$. A pair consists of two nonempty shores of lifted vertices (counting both copies of a shore overlap) and a bipartite relation in which every row contains at least one full fan $P_v^*$. Exclude closed walks of lengths $2,4,\ldots,2(h-1)$, where $h\ge2$. Give each pair weight $\lambda\ge0$. If $l$ is total weighted shore incidence, require $ql(x^0)+l(x^1)\le q+1$ for all $x$ and $2\sum h\lambda\ge q+1$.

At $w=\mathbf1$ every fan has mass $n$. As in the bipartite proof of §6, each pair needs total mass at least $2hn$. Summing forces equality for every positive pair and every joint load. Equality in Cauchy–Schwarz gives stationary probability proportional to the masses, and (3) gives zero first slack. Hence all rows are precisely one fan with probabilities $b_y/n$. Both shores have mass $hn$. For a secondary $v^1$ in a shore the stationarity equation forces the opposite rows assigned to $P_v^*$ to have total source mass $n$. An absent secondary has no such rows. At each primary in the shore the same equation now says exactly one present center targets it. Thus each shore partitions into $h$ disjoint fans, whose centers form a clique of $F$. Total weighted center incidences $r$ have $B_q^\top r=(q+1)\mathbf1$. Giving each clique edge $\lambda/((q+1)(h-1))$ per shore therefore realizes degrees $p$.

Conversely for an edge $uv$ of weight $\gamma$ take two shores each equal to $P_u^*\sqcup P_v^*$. Join the parts completely in the cyclic order $u_L,u_R,v_L,v_R,u_L$. There is no digon. Use $h=2$ and $\lambda=(q+1)\gamma/2$. The weighted center incidences are $(q+1)p$, and $\sum\gamma=1/2$ gives the required reward. These cross arcs are abstract. They need not come from short lift walks.

### 5.1. The obstruction in the out-regular question

At each fixed $q$, universal positivity of $p$ on tight $q$-free out-regular graphs is **equivalent to literal CH at $q$**. For one direction suppose there is a counterexample of order $m\le qd$. Prune to exact outdegree $d$ and add $qd+1-m$ sources, giving each $d$ old targets. No new cycle is created. Each source has $p_i=1$, so some coordinate is negative by the sum and nonvanishing.

For the converse, literal CH for all sizes implies weighted CH. If $w_x+q w(O(x))>W$ throughout, approximate by positive rationals preserving strictness and scale to positive integer entries. Substitute for $x$ a circulant on $qNw_x+1$ vertices with steps $1,\ldots,Nw_x$ and use full joins over the old arcs. This is $q$-free since a mixed cycle projects, after deleting internal steps, to a positive closed walk, and an internal walk of at most $q$ steps cannot wrap. Outdegrees are at least $N(w_x+q w(O(x)))$ against order $qNW+n$, contradicting literal CH for large $N$. By finite minimax weighted CH gives a probability $p'$ with $B_q^\top p'\le\mathbf1$ (equivalently separate the convex hull of the columns of $B_q$ from the open orthant above $\mathbf1$). At tight order the sum is $n$, hence equality throughout and $p'=p$. Nonvanishing gives strict positivity. Under literal CH the tight graph is also maximal. Adding any missing arc while retaining $q$-freeness would give a dual probability for the larger graph, necessarily $p$ for the smaller one, contradicting the increased load at the new head.

Even the **unprescribed** fractional perfect matching assertion on tight out-regular instances implies literal CH. Blow up every old vertex of the hypothetical counterexample into $t$ independent clones with full joins, where $td\ge m$. Add $t(qd-m)+1$ sources to get order $q(td)+1$. Give every source the same $td$ old targets containing one representative of each old block (there are $tm\ge td$ old vertices). Every old row hits those targets. Each source is isolated in $F$. This reduction does not preserve regularity or strong connectivity. Below tight order, $\sum p=n/(1+qd)<1$ if $n\le qd$, so even the normalization used by the tight packing proof changes. No actual $q$-free counterexample is asserted.

### 5.2. Classification with full vertex connectivity

**Theorem.** If a $q$-free graph of order $qd+1$ and exact outdegree $d$ has directed vertex connectivity $d$, it is isomorphic to the circulant with steps $1,\ldots,d$. Thus every edge $\{i,i+d\}$ in this cyclic order belongs to $F$, and giving each weight $1/(2n)$ realizes $p$. In particular any failure in a tight regular graph requires a directed vertex cut of size $<d$ (possibly empty).

Use the equivalent expansion consequence of connectivity. For any nonempty $S$ put $W(S)=S\cup O(S)$ with $O(S)$ the union of its rows. If $W(S)\ne V$, then $|W(S)|\ge |S|+d$, since deleting the external boundary separates $S$ from the exterior. The reverse graph has the same property. All indegrees are at least $d$ and hence exactly $d$ by summing. Write $W(x)=W(\{x\})$, $B_j(x)=W^j(\{x\})$. Up to $q-1$ these balls avoid $I(x)$, so expansion and the tight order give
$$
 |B_j(x)|=jd+1\quad(0\le j\le q-1),\qquad B_{q-1}(x)=V\setminus I(x).
$$
The reverse statements hold too. Call a nonempty $S$ a fragment when $W(S)\ne V$ and $|W(S)|=|S|+d$. Intersecting fragments have fragment intersection and union whenever the expansion of their union is proper. Indeed $W$ preserves unions and $W(S\cap T)\subseteq W(S)\cap W(T)$, so both expansion lower bounds must be equalities.

**Step 1. Local acyclicity follows from expansion.** Both $W(x)$ and $O(x)$ are fragments, the latter since $W(O(x))=B_2(x)\setminus\{x\}$. Suppose there is a cycle in $O(x)$ and choose an inclusion-minimal cyclic fragment $A\subseteq O(x)$. Write $T=W(A)\setminus A$, of size $d$. For $v\in A$, $W_A(v)=W(v)\cap A$ is a fragment, since $W(W(v)\cup A)$ misses $x$ by $q\ge3$. Hence the union $W_A(P)$ over the vertices of any nonempty directed path in $A$ is a fragment, by successive overlapping unions inside $A$.

Take a shortest cycle $C=(v_i)_{i\bmod s}$ in $A$. It is chordless and $s\ge4$. Define
$$
 A_i=W_A(C\setminus\{v_i,v_{i+1}\}),\qquad E_i=A\setminus A_i .
$$
The remaining vertices form a path. Thus $A_i$ is a fragment, containing all cycle vertices except $v_{i+1}$, which is missed by chordlessness. Each $A_i$ is acyclic by minimality. For $i\ne j$ the two fragments intersect, and their union contains $C$, so their union equals $A$. Consequently the nonempty $E_i$ are pairwise disjoint. Also $W_A(C\setminus\{v_{i+1}\})=A$ by the same minimality, so $E_i\subseteq W_A(v_i)$. As $v_i\in A_i$, $W(A_i)$ contains $A$.

Set $T_i=T\setminus O(A_i)$. The fragment equation now gives $|T_i|=|E_i|$, and $T_i$ are pairwise disjoint since $A_i\cup A_j=A$. Thus each $u\in A$ has
$$
 d_A^+(u)=|T\setminus O(u)|\ge\sum_{i:u\in A_i}|E_i|.
$$
Write $N=\sum_i|E_i|$, $X=A\setminus\bigcup_i E_i$. If $X$ is nonempty, a sink of $D[X]$ exists since $X\subseteq A_0$. It has at least $N$ successors in $A$ and therefore dominates every $E_i$, including all of $C$. Yet $W_A(C)=A$, so a cycle vertex points to it, a digon. Hence $X$ is empty. Finally $v_i\in E_{i-1}$, while $W_A(v_i)\subseteq A_j$ for $j\notin\{i-1,i\}$. It follows that
$$
 N-|E_{i-1}|\le d_A^+(v_i)\le |E_{i-1}|+|E_i|-1.
$$
Summation gives $(s-1)N\le2N-s$, impossible. Reversing proves acyclicity of the in-neighborhoods.

**Step 2. Arc labels and their extreme values.** For $x\to y$ let $k_{xy}=|O(x)\cap O(y)|$. Expand $W(x)\cap W(y)$ another $q-2$ times. It starts with $1+k_{xy}$ vertices and ends inside
$B_{q-1}(x)\cap B_{q-1}(y)$ of size $(q-2)d+1+|I(x)\cap I(y)|$. All expansions are proper. Hence $k_{xy}\le|I(x)\cap I(y)|$, and the reverse argument gives equality. In particular $W(x)\cap W(y)$ is a fragment. For a transitive triangle $x\to y\to z$, $x\to z$, both $W(y)$ and $W(z)$ lie inside its expansion, of size $1+k_{xy}+d$. Their intersection has size $1+k_{yz}$, so
$$
                         k_{xy}+k_{yz}\ge d.                    \tag{13}
$$

If every label is zero, each successor of $x$ has the same row $B_2(x)\setminus W(x)$ of size $d$. Two intersecting out-neighborhoods then coincide, since all members of their union have the same row and each member of that row has only $d$ predecessors. These neighborhoods cover the vertices, so $d\mid n$ and $d=1$. Strong connectivity finishes this case.

Otherwise let $m$ be the least positive label. Call the zero-label digraph $H$. The $H$-successors of $x$ are exactly the sinks of $D[O(x)]$. There are at least $m$ of them, since in a topological ordering the last nonsink has at least $m$ successors, or all vertices are sinks. Reversal gives the same bound on $H$-indegrees.

For $u\to x$ the $k_{ux}$ common successors occupy the **first** $k_{ux}$ places in every topological ordering of $O(x)$. By (13) each has at least $d-k_{ux}$ later successors there. In particular the label on the $j$th successor of $x$ is
$$
              \#\{u\in I(x): k_{ux}\ge j\},                    \tag{14}
$$
by counting common predecessors. All labels are at most $M=d-m$ since at least $m$ incoming labels are zero. A label $m$ forces an outgoing label at its head of at least $d-m$ by (13). Thus $M$ is attained and positive.

Write $P_x$ for successors by label $M$ and $B$ for vertices with $P_x\ne\varnothing$. By (14), $x\in B$ exactly when its $H$-indegree is $m$. The first $m$ successors then have label $M$, and a vertex of label $M$ can occur only in the first $m$ places by its local outdegree. Thus $|P_x|=m$. They are independent, since any two share the $M$ positive-label predecessors of $x$ as well as $x$, exceeding the maximum common predecessor count on an arc. They all dominate $Z_x=O(x)\setminus P_x$, of size $M$. In reverse, the set $B'$ of vertices receiving label $M$ is exactly the set with $H$-outdegree $m$, and each receives $m$ such arcs. Hence $|B'|=|B|$.

For $x\in B$, $y\in P_x$, one has $O(y)=Z_x\sqcup R$ with $|R|=m$, and every $z\in Z_x$ has $k_{yz}\ge m$ by (13). If $z$ is an $H$-successor of $x$, then $O(z)$ misses $O(x)$, giving $k_{yz}\le m$. Hence $k_{yz}=m$ and $z\in B$. Thus all $H$-arcs out of $B$ stay in $B$. Counting them against $H$-indegrees $m$ in $B$ gives $H$-outdegree exactly $m$ throughout $B$. Therefore $B=B'$, and maximum-label arcs also stay inside $B$. If $z\notin B$ is a successor of some $x\in B$, then $z\in Z_x$, and every $y\in P_x$ still points to $z$. Iterating gives a cycle inside $I(z)$, impossible. Strong connectivity gives $B=V$.

**Step 3. The cyclic order.** Both zero- and maximum-label digraphs are now $m$-regular. For $y\in P_x$ we have $O(y)=Z_x\sqcup H(y)$ where $H(y)$ denotes zero-label successors, since all labels toward $Z_x$ are positive. For $z\in Z_x$, no arc goes from $z$ to $P_x$, so
$$
 k_{yz}-k_{xz}=|O(z)\cap H(y)|\le m.
$$
Put $t_x=\sum_{z\in O(x)}k_{xz}$. Then $t_y-t_x\le m|Z_x|-mM=0$. Summing over all maximum-label arcs gives zero by regularity. Every difference therefore attains equality, including $k_{yz}=k_{xz}+m$ for each $z\in Z_x$.

Along any walk of maximum-label arcs, a fixed initial successor of label zero remains a successor with label increasing by $m$ until it reaches $M$. Thus $m\mid M$, so $m\mid d$. Also $P_y=\{z\in Z_x:k_{xz}=M-m\}$ is identical for all $y\in P_x$. If two sets $P_x$ intersect, all members of their union have the same maximum-label row, so its indegree bound $m$ forces the sets to coincide. They cover $V$, giving $m\mid n$, hence $m=1$. The maximum-label permutation $f$ now lists every successor of $x$ within $f(x),\ldots,f^d(x)$ by the same label increase. There are exactly $d$ successors, and strong connectivity makes $f$ a single cycle. The asserted matching follows because the intervals of $d$ targets at cyclic separation $d$ are disjoint. This proves the theorem.

### 5.3. A reduction using closed neighborhoods

Let $F_{\rm cl}(H)$ join distinct vertices with disjoint **closed** out-neighborhoods. For $q\ge3$, universal matching on tight regular instances is equivalent to universal matching with this smaller graph. This also gives examples with small cuts.

In fact take a $q$-free tight out-regular outer graph $H$ of degree $a\ge1$, and at each $i$ substitute a $q$-free tight out-regular graph $G_i$ of the same order $b=qe+1$ and degree $e\ge1$. Use complete joins on the outer arcs. The product $D$ is $q$-free by projection as in §5.1, has degree $ab+e$ and order $(qa+1)b=q(ab+e)+1$. Write $p_H,p_i$ for the respective prescribed vectors. Direct substitution into the column equations gives
$$
                         p_D(i,x)=p_H(i)p_i(x).
$$
Indeed the internal contribution is $p_H(i)$ and the external one is $q\sum_{j\to i}p_H(j)$. Thus nonnegativity is equivalent to positivity of all factors, by nonvanishing and summing in each block.

Two vertices in one block share external targets. Between distinct blocks every pair is an edge of $F(D)$ precisely when their outer closed neighborhoods are disjoint. A common external target block gives intersection, and an arc between the blocks gives intersection because the head vertex has an internal successor. Disjoint outer closed neighborhoods clearly suffice. Consequently matching for $p_D$ is equivalent to positivity of all factors and matching for $p_H$ in $F_{\rm cl}(H)$. Sum weights across blocks for necessity. For sufficiency spread an outer edge weight $\gamma_{ij}$ by the product $\gamma_{ij}p_i(x)p_j(y)$. For regular factors all prescribed vectors are uniform. Taking every inner factor to be the $(q+1)$-cycle proves the claimed universal implication, and the converse follows from $F_{\rm cl}\subseteq F$.

In particular if $H$ has full connectivity as in §5.2, pair its cyclic intervals at offset $a+1$. Their closed neighborhoods are disjoint since $2(a+1)\le qa+1$. Symmetrizing the uniform permutation flow realizes $p_H$, so arbitrary regular tight interiors work. Taking two $(q+1)$-cycles gives degree $q+2$, order $(q+1)^2$ and a cut of size $q+1$. The connectivity assumption in §5.2 is substantive.

## 6. Separate layers for centers and targets

Let $\ell\ge2$, $h\ge1$, $m=\ell h$ and suppose there are no closed walks of lengths $j\ell$ for $1\le j<h$. For a $q$-free graph take $h=1+\lfloor q/\ell\rfloor$. Assume no sinks. Use indices modulo $\ell$ and nonempty sets $C_i,Y_i$ such that

* the $C_i$ are pairwise disjoint, the $Y_i$ are pairwise disjoint, and $O(C_i)\subseteq Y_i$,
* for some $1\le p<\ell$, for each $a\in\{p,\ell-p\}$ every $x\in Y_i$ reaches some $c\in C_{i+a}$ by a walk of exactly $a-1$ steps.

There is no requirement on the relative locations of a vertex in the two families. Neither family needs to cover $V$. Put $C=\bigcup C_i$, $Y=\bigcup Y_i$. Then for every real $r>0$,
$$
                    m t_r(w)\le r w(Y)+w(C).                   \tag{15}
$$
In particular $t_{m-1}\le W$ and, if $C\cap Y=\varnothing$, even $t_m\le W$. In the latter case the bound uses $m\ge2$. Letting $r$ tend to infinity at unit weights gives $|Y|\ge m d_0$.

**Proof.** In the lift take $U_i=Y_i^0\sqcup C_i^1$. By walks of exactly $a$ steps from $x^0$ in $U_i$ one reaches all of $P_c^*$ in $U_{i+a}$, using the stated path and a final fan. From $v^1$ first choose $x\in O(v)\subseteq Y_i$ in the projection. The resulting projected paths to $c^1$ and $O(c)^0$ have lengths $a$ and $a+1$, as required. Indeed a projected walk of length $a+i-j$ lifts between indices $i,j$ in $a\ge1$ steps by taking all intermediate indices zero and splitting into the prescribed nonnegative lengths.

Between $U_i,U_{i+p}$ take all such exact-length reaches of lengths $p,\ell-p$ respectively. The bipartite relation has minimum outgoing mass at least $t_r(w)$ and a return in $2j$ steps would project to length $j\ell$. A stationary probability has half its mass on each shore. Apply (4) at modulus two, with $d=t_r(w)$ and no deductions through $h-1$. The odd reach mass $F_h$ is at most $1/2$ since it goes to the opposite shore. Thus
$$
 \tfrac12\ge h\beta\ge h t_r(w)/(b(U_i)+b(U_{i+p})).
$$
This includes $h=1$. Sum over $i$ and divide by two to obtain (15). Positive weights suffice by continuity.

For even $\ell\ge4$ it is enough to check the requirement at $a=2$ only. The two-step reach to the next indicated lift shore can be repeated, retaining the entire last fan, so the proof works with $p=2$. The old selected sets at layer $i-1$ can serve as $C_i$, with $Y_i$ the entire old layer $i$ (for odd $\ell\ge5$ follow selected successors for both required lengths with $p=2$). More generally one can average (15) for different systems with the same $m$ using probability weights. The sufficient condition at $r$ is that the average of $r{\bf1}_Y(v)+{\bf1}_C(v)$ be at most $m$ at every vertex. This accounts for both copies jointly.

**Example outside the original selection rule.** Take $N$ a multiple of four with $N\ge q+2$. Use nonempty independent cells $A_i,B_i$ modulo $N$, complete joins
$$
 A_i\to B_{i+1},\quad B_i\to A_{i+1},\quad B_i\to B_{i+1},
 \qquad B_0\to B_2 .
$$
Every closed walk advances a multiple of $N$ and uses the shortcut at most once per turn, so has length at least $N-1$. There are cycles of lengths $N,N-1$, and the graph is strongly connected. Use $\ell=4$, $Y_i$ the union of $B_j$ for $j\equiv i$, $C_i$ the union of $A_{j-1}$ for the same indices. The two-step condition holds and $Y,C$ are disjoint. In the old rule every $B_i$ must contain a selected vertex because all successors of $A_{i-1}$ are there. Selected representatives in $B_0,B_1,B_2$ would force both one and two layer advances between the first and third, impossible at every period $\ge2$. The argument also excludes a rigid grading.

### Allowing arcs outside the assigned targets

Retain disjointness within each family and require only that each $c\in C_i$ has **at least one** successor in $Y_i$. For every $x\in Y_i$ and each prescribed length $a$, take a nonempty list of candidate centers $c\in C_{i+a}$ reachable in $a-1$ steps. Define
$$
 \eta=\max_{i,x,a}\min_{c\text{ on its list}} w(O(c)\setminus Y_{i+a}).
$$
Then the proof of (15) gives
$$
                 m(t_r(w)-r\eta)\le r w(Y)+w(C).                \tag{16}
$$
Indeed one may discard all primary targets outside the destination shore, use the least costly candidate for the last fan and keep its secondary. A secondary source can still choose an initial successor in its own target set. If the new lower bound on row mass is nonpositive the result is immediate. The length-two-only version for even $\ell\ge4$ still holds by concatenating these restricted rows.

Here is a sufficient condition independent of $w$. Suppose $C\subseteq Y$ and $r=q\le m-1$. On every list allow a probability on its candidates such that no vertex of $Y$ occurs in a candidate's omitted set with positive probability, and each vertex outside $Y$ occurs with probability at most $1/q$. The average bounds the minimum, so $q\eta\le w(V\setminus Y)$, and (16) gives $t_q(w)\le W$. It suffices to have $q$ candidates with pairwise disjoint omitted sets outside $Y$ and no other omissions. Disjointness is needed only within a single list.

For example let $N$ be a multiple of four greater than $q$, put $q$ vertices in each cyclic cell $X_j$, and use complete forward joins. Every core vertex $x\in X_j$ also points to its own new vertex $s_x$, which sends its entire row to $X_{j+1}$ by a complete join. Every turn takes at least $N$ steps. With $\ell=4$, $Y_i=\bigcup_{j\equiv i} X_j$ and $C_i=Y_{i-1}$, each length-two list consists of the $q$ vertices in the next core cell. Every center has an omission and the omissions on each list are private. The old rule would require some selected core vertex because each $s_x$ can only go to the core. But a selected $x$ puts $s_x$ and all its successors in the same layer, so $s_x$ cannot reach a selected successor in the next layer. This works for every $q\ge3$.

**Homomorphisms and partial control of fibers.** Suppose a graph $H$ satisfies weighted CH at $q$, for example by a fractional packing in the synthesis. Partition $D$ into nonempty $V_i$ indexed by $H$. In each choose nonempty $G_i\subseteq V_i$ inducing a graph satisfying weighted CH at $q$, and require
$$
 O(G_i)\subseteq G_i\cup\bigcup_{i\to j\text{ in }H}V_j.
$$
Rows outside the $G_i$ are unrestricted. Minimizing the internal score in each $G_i$ gives
$$
 t_q(D,w)\le\min_i\left(w(G_i)+q\sum_{i\to j}w(V_j)\right)\le W
$$
by applying the result on $H$ to the fiber masses. An onto homomorphism is the singleton-choice case. No claim is made that an arbitrary quotient of a $q$-free graph remains $q$-free.

## 7. Verification

From the repository root run

~~~bash
/home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w2_2_even_return_stationary_allq_ch/verify_astra_w2_2.py
~~~

The verifier uses integers and rational numbers, with no input files or random choices. For $q=3,d=2,n=7$ it exhausts labeled regular instances with $O(0)=\{1,2\}$ by filling rows, pruning digons, triangles and impossible indegrees. Every isomorphism class admits such a labeling. All 48 instances have connectivity two and the claimed cyclic order. The other checks cover the local formulas, stationary sums and independently computed return lengths, variable marks, both odd-cycle bounds, the $5t$ to $7t$ improvement, transition tilts, the tight substitution and fan weights, both layer constructions and the condition on omitted targets. Finite tests do not establish the quantified results. No formal proof checking or literature-wide priority claim is intended.

