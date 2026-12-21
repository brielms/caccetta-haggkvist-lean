# Turn 6 · Exact replacement duals and a two-link obstruction

**OPEN.** CH(3) remains unresolved. There are three different questions here. Can a prescribed collection of vertices with prescribed hits be reweighted? Can continuously divisible mass cover the demands? Can the cover be implemented by a small graph? They have different answers. Sections 1–3 give exact duals and limitations, §4 couples the canonical cover to the two laws and scalar descent, §5 treats the cyclic remainder, and §6 gives exact diagnostics.

## 1. PROVED · Theorem R, arbitrary internal digraphs

All graphs here are finite and oriented. At three, “free” means free of directed triangles. Write \(O_v,I_v,Z_v\) for successors, predecessors and distinct nonneighbors. Set \(B_D=\mathrm{Id}+3A_D,\ K_D=B_D-\mathbf1\mathbf1^T\), with outgoing rows. Use \(w(C)=\sum_{v\in C}w_v\).

### Extremal setting

By finite minimax the value \(\max_{x\in\Delta}\min_v(B_Dx)_v\) equals \(\min_{\rho\in\Delta}\max_v(B_D^T\rho)_v\). The existence of a strict value above one is equivalent to failure of ordinary CH. Unit weights give one direction. For the other, restrict to positive support, approximate a large multiple of a strict right witness coordinatewise by positive integers \(w_i\equiv1\bmod3\) with bounded error, and substitute an interval digraph of order \(w_i\) and steps \(1,\ldots,(w_i-1)/3\) at \(i\). Between blocks put all old arcs. A short internal cycle cannot wind around the interval, and a mixed one projects to a short closed walk. The new closed degrees are \(w_i+3w(O_i)>\sum w_i\).

Assume the least strict order is \(n\), and maximize the value there. Write \(\Lambda=1+\eta>1\). The following facts fix exactly what is being assumed.

* In a strict graph of this order any nonnegative strict witness is positive by restriction. If \(Kv\ge0\) and \(v\) has a negative coordinate, move from a positive strict witness in direction \(v\) until the first zero, a contradiction. Applying this to both signs of any kernel vector, then to the inverse columns, proves \(H=K^{-1}\ge0\). Its off-diagonals are positive since \(\operatorname{adj}K\equiv J-(n-1)\mathrm{Id}\bmod3\), by taking cofactors of \(\mathrm{Id}-J\), with \(J=\mathbf1\mathbf1^T\).
* Normalizing \(H\mathbf1,H^T\mathbf1\) gives positive optimal probabilities \(x,y\), with \(Bx=B^Ty=\Lambda\mathbf1\). Pairing with the opposite law forces equality in every optimal coordinate. Invertibility of \(B\) follows modulo three. Reversal exchanges the laws. Thus any graph of this order with all scores at least \(\Lambda\) has all scores equal and is saturated, since any safe addition would increase one score. Each ordered gap therefore has a reverse two-step path.
* These maximizers are prime. A proper nontrivial module can be collapsed to one representative of the total mass. Smaller-order CH on the module bounds some internal score by that mass, and exterior contributions agree, a contradiction. Also no two distinct vertices have nested outsets. If \(O_a\subseteq O_b\), merge them with common exits and union of predecessors. The merged row dominates the old row at \(a\), old exterior scores do not decrease, and a short cycle lifts using whichever vertex received its entry arc. Reversal excludes nested insets. In particular every \(w\in I_k\) receives from \(Z_k\), and every \(u\in O_k\) sends into \(Z_k\), by comparing with the sets at \(k\).

Fix \(k\), put \(O=O_k,\ Z=Z_k,\ I=I_k,\ b=x_k,\ o=x(O),\ i=x(I)\). A high root means \(|I|>\min(|O|,|Z|)\). Such roots exist in both orientations since \(\sum_k x_k|I_k|=\sum_jx(O_j)=(n\Lambda-1)/3>(n-1)/3\). No arc goes from \(O\) to \(I\).

### Surgery and the exact loss

For nonempty \(T\subseteq I\), write \(p=x(T),\,W=Z\cup(I\setminus T),\, r_v=x(O_v\cap T)\) and choose \(\max_{v\in Z}r_v\le L\le p\). Define
\[
 h_v=(r_v-(p-L)[v\in I\setminus T])_+,\quad
 V=\{v\in W:h_v>0\},\quad U=O\cup(W\setminus V),\quad Q=p+2b/3.
\]
For \(H'\subseteq V\), let \(N(H')=\{u\in U:O_u\cap H'\ne\varnothing\}\) and \(g(H')=o-x(U)+x(N(H'))\). In particular \(g\) may have a negative floor \(g_0=g(\varnothing)\).

Use **any** free \(R\) on \(d\) vertices with masses \(\ell_j>0\), \(\sum\ell_j=L\), hits \(H_j\subseteq V\), and coverage \(a_v=\sum_{j:v\in H_j}\ell_j\ge h_v\) (zero outside \(V\)). Keep the exterior induced graph. Give \(k\) mass \(b+p-L\), give vertex \(j\) of \(R\) exterior predecessors \(H_j\) and exterior successors \(\{k\}\cup(U\setminus N(H_j))\).

**Theorem R.** This graph is free. With \(g_j=g(H_j)\), its new rows have scores
\[
 \boxed{\Lambda+3(Q-m_j),\qquad m_j=g_j+L-(B_R\ell)_j/3.} \tag{97}
\]
The old gains \(\Delta_v\) are \(p-L\) at \(k\), zero on \(O\), and \(3(a_v-r_v+(p-L)[v\in I\setminus T])\) on \(W\). All are nonnegative. If \(d<|T|\), then
\[
                       \max_j m_j>Q+\eta.                       \tag{98}
\]
At \(d=|T|,\ \max m_j\le Q\) forces \(L=p,\ a_v=r_v,\ m_j=Q\) for every indicated index.

**Proof.** No exterior vertex both enters and receives from \(R\), excluding triangles with two new vertices. With one new vertex a triangle would require an exit pointing to its hit set. This is excluded by \(N\) and \(O_k=O\). Direct summation gives the gains, and the new row is \((B_R\ell)_j+3(b+p-L+o-g_j)\). Use \(b+3o=\Lambda\).

At smaller order take any probability \(\rho\) with \(B_{\rm new}^T\rho\le\mathbf1\). Let \(\beta=\rho(R)\), \(x'\) be the new weights and \(\epsilon=(x')^T(\mathbf1-B_{\rm new}^T\rho)\ge0\). Then
\[
 3\sum_{j\in R}\rho_j(m_j-Q)=\eta+\rho_{\rm old}^T\Delta+\epsilon,\qquad
 3\beta\le1-\rho_k-3\rho(I\setminus T).                         \tag{99}
\]
In particular \(\beta>0\). Divide the right side of the equality by \(3\beta\) to bound \(\max m_j-Q\) from below. The column bound improves the denominator whenever either indicated old price is positive. Positivity of those prices for every smaller CH dual is unnecessary. Equality at \(\eta\) would require \(\beta=1/3,\rho_k=0,\epsilon=0\). Since \(x'>0\), all columns would price at one. The unique rational solution to this system is entrywise \(1\bmod3\) in rationals with denominator prime to three, excluding \(\rho_k=0\). Equal order follows from maximality and the positive opposite law. \(\square\)

**Additional equal-order rigidity.** The new graph must be prime and saturated. Its internal \(R\) must itself be saturated, since a triangle using two of its vertices cannot be mixed. Every \(H_j\) must be closed under
\[
 \operatorname{cl}(H')=\{v\in V:N(\{v\})\subseteq N(H')\}.
\]
Indeed adding a missing such predecessor is safe by the same triangle test. Both old and new right laws divided by \(\Lambda\) are entrywise \(1\bmod3\). Hence \(\#\{j:v\in H_j\}\equiv |O_v\cap T|\bmod3\) at equality. These conclusions also apply to a nontransitive \(R\).

### Comparison of the internal graphs

The cost added to \(g_j\) is as follows. Here \(A\) is mass in earlier blocks, and \(a\) is earlier mass within a transitive block.

| Block with all forward arcs between blocks | Added cost |
|---|---:|
| Ordered singleton of mass \(\ell\) | \(A+a+2\ell/3\) |
| Uniform \(C_{3r+1}^{1,\ldots,r}\) of total mass \(c\) | \(A+2c/3\) |
| General block \(P\) of mass \(c\) | \(A+c-(B_P\ell)_j/3\) |

All later mass cancels in (97). The cyclic formula uses \(1+3r=|P|\). For a transitive list, cost at most \(M\) means completion by \(M-g_j+\ell_j/3\), so sorting by decreasing \(g_j-\ell_j/3\) is optimal. Indeed all jobs due by each deadline have to fit by it, which suffices in deadline order. For two blocks, one singleton of mass \(a\) and a cycle of mass \(c\), singleton first gives penalties \(2a/3,a+2c/3\), while cycle first gives \(2c/3,c+2a/3\). Any internally free deletion or merge can be used provided the masses and hits meet coverage. In particular for a pair merge use the sum of the masses, union of hits, common internal exits and union of internal predecessors. Each short internal cycle lifts at its entering endpoint. Recompute all costs, since a lost internal exit has a price.

For girth \(>q\), replace three by \(q\), \(2/3\) by \((q-1)/q\) and \(Q\) by \(p+(q-1)b/q\) in the score and column arguments. The interval size becomes \(qr+1\). The surgery requires an additional girth check. A sufficient condition is no exterior path of length at most \(q-2\) from any used exit to any used predecessor, since a mixed cycle contains such an exterior segment. At four, \(s_1\to s_2\to u\to v\to s_1\) already evades the individual triangle tests. The \(q=3\) freedom to choose all internal arcs does not extend automatically.

## 2. PROVED · Theorem S, finite prices before relaxation

Let \(C_{vj}=[v\in H_j]\). Fix the **actual** graph \(R\), hits and total \(L\). Allow nonnegative lengths and impose the score bound on every listed row, including any that receive zero mass. After feasibility has been checked one may discard zero vertices. To omit a row constraint entirely, run the test on the smaller list. A solution of the coverage and score inequalities at threshold \(M\) exists exactly when, for **every** \(\alpha\ge0,\pi\in\Delta_R\),
\[
 \boxed{\alpha^Th+\pi^Tg\le M-L+
 L\max_j\{\alpha(H_j)+(B_R^T\pi)_j/3\}.}                       \tag{100}
\]
This is a finite-dimensional LP dual, even when \(R\) is cyclic. To prove it, separate the compact convex set of residuals \((C\ell-h,\ B_R\ell/3-g+(M-L)\mathbf1)\), for \(\ell\ge0,\sum\ell=L\), from the nonnegative orthant if disjoint. The separator has nonnegative coordinates. A strictly separating one with zero second block can be perturbed to have positive second-block sum by compactness. Normalize that sum to one, then maximize the linear form over the mass simplex. This gives (100) and its converse. For \(T=I\) with all \(Z\) active, \(g,h\) are independent of \(L\). Allowing \(0\le L\le i\) replaces the right side by
\[
 M+i\left(\max_j\{\alpha(H_j)+(B_R^T\pi)_j/3\}-1\right)_+ .
\]
Coverage then enforces the lower bound on \(L\). The quantifier on the hits matters. A different family may need a different separator.

### One price system for the entire inverse cone

Here is a strengthening at a first failure. Fix \(T=I,\ d<|I|\), and use a family \(H_j\subseteq Z\) capable of covering \(r\) within mass \(i\), irrespective of costs. For example a family containing \(Z\) always qualifies. The new unweighted graph is fixed. For **any** smaller CH dual \(\rho\) of that graph, \(\beta=\rho(R)>0\), by testing a covering allocation at the original \(x\) in (99), allowing zero weights. Define
\[
 \pi=\rho_R/\beta,\quad \alpha=\rho_Z/\beta,\quad
 s=\max\left\{\frac{\rho_k}{3\beta},
        \max_j\big(\alpha(H_j)+(B_R^T\pi)_j/3-1\big)\right\}.
\]
Column \(k\) and the \(R\)-columns give \(0\le s\le1/(3\beta)-1\).

For each \(z=HD\), \(D\ge0\), denote by \(r(z),g(z),Q(z),i(z)\) the linear full-set quantities using \(z\), with the same fixed sets \(O,Z,I\). Then **simultaneously**
\[
 \boxed{\alpha^Tr(z)+\pi^Tg(z)-Q(z)-s\,i(z)
 \ \ge\ D_k/3+\frac{\rho_kD_k+\rho_O^TD_O+\rho_Z^TD_Z}{3\beta}.} \tag{101}
\]
In particular the left side, a linear functional \(f^Tz\), satisfies a componentwise inequality on \(H^Tf\). There is no restriction that \(z\) equalize the original rows.

**Proof.** Keep the old exterior masses, distribute \(i(z)\) arbitrarily between the root increment and the new vertices, and let \(L\) be their total. Coverage need not hold for this calculation. Scores relative to total mass are \(D_O\), \(D_Z+3(C\ell-r(z))\), \(D_k+i(z)-L\), and \(D_k\mathbf1+3(Q(z)\mathbf1-g(z)-L\mathbf1)+B_R\ell\), respectively. Their \(\rho\)-average is nonpositive. Divide by \(3\beta\) and maximize the allocation term over the simplex including the root. Its maximum is exactly \(s\,i(z)\). This proves (101). \(\square\)

At \(x\) the right side is \(\eta/(3\beta)\ge\eta\). Taking \(D=e_j\) gives every column individually. Taking \(E=\mathbf1-e_k,\ S=E^THE,\ z=HE/S\) gives the deletion law of Theorem J. Indeed \(z\) off \(k\) sums to one, \(3z(O)=1\), and on the deletion \(B_{D-k}z_{-k}=(1+1/S+z_k)\mathbf1-3z_k\mathbf1_I\). The right side of (101) is now \((1-\beta-\rho_k)/(3\beta S)\). Reversing the whole calculation uses \(H^TE/S\) with the same \(S\), interchanges \(I,O\), and gives the other law with \(3z^{\rm rev}(I)=1\). Prices on the two replacement graphs may differ. This is a finite necessary system available even if the continuous relaxation passes.

## 3. PROVED · Continuous duality, finite obstructions and universal bounds

For a nonnegative price vector \(\alpha\) on \(V\), set
\[
 \Phi_\alpha(t)=\max_{H'\subseteq V,\ g(H')\le t}\alpha(H').
\]
Extend by zero below \(g_0\) when evaluating integrals. The hard floor must be checked separately if all slots have to be filled. One can restrict the maximum to closed sets. In fact the sets \(H_X=\{v:N(\{v\})\subseteq X\}\) with \(X\subseteq U\) include every closure. Their intersections satisfy \(H_X\cap H_Y=H_{X\cap Y}\), and one takes the closure of a union by taking the union of its actual neighborhoods. Taking \(X=U\setminus\{u\}\) gives all labels avoiding that resource at once.

### The support functions

Continuous EDF (earliest deadline first) of total mass \(L\) permits subdivision at will and has **no** atom bonus. It requires \(M-L\ge g_0\), \(\sum\mu_{H'}=L\), nonnegative masses, coverage at least \(h\), and
\[
 \sum_{g(H')\ge t}\mu_{H'}\le [M-t]_0^L,\qquad
 [u]_0^L=\min(L,\max(0,u)).
\]
It suffices to check the attained costs. Indeed sort the mass in decreasing cost, filling the interval of budgets \([M-L,M]\) from the top. Each cost must fit at the bottom of its own occupied interval, precisely the tail test. Conversely a measurable feasible assignment to budgets satisfies every tail test. If unused mass is allowed, insert idle slots with zero coverage and no floor.

For each of the following *divisible* models infeasibility, after the floor check, is equivalent to the existence of \(\alpha\ge0\) with \(\alpha^Th\) strictly larger than the displayed support. In the two hybrids \(a+c=L\), the transitive mass \(a\) is continuous.

| Model | Support |
|---|---|
| EDF | \(\displaystyle\int_{M-L}^{M}\Phi_\alpha(t)\,dt\) |
| Uniform cyclic slots, divisible | \(L\Phi_\alpha(M-2L/3)\) |
| EDF then cycle | \(\displaystyle\int_{M-a}^M\Phi_\alpha(t)\,dt+c\Phi_\alpha(M-a-2c/3)\) |
| Cycle then EDF | \(\displaystyle c\Phi_\alpha(M-2c/3)+\int_{M-L}^{M-c}\Phi_\alpha(t)\,dt\) |
| Prescribed \(R,\ell\), each slot divisible | \(\displaystyle\sum_j\ell_j\Phi_\alpha(M-L+(B_R\ell)_j/3)\) |

For one actual singleton in a hybrid, replace the corresponding integral by its mass times the profile at its budget in §1, if it too is relaxed. Each occupied slot type must have a nonempty menu, almost everywhere in the interval case. A variable split is an existential choice of \(a\) **before** the test against all \(\alpha\).

**Proof.** Cut each interval at the finitely many changes of the menu. In each piece the attainable coverage vectors form its length times the convex hull of the allowed incidence vectors, by ordinary partition of that piece. The total is their Minkowski sum. Its downward closure is closed and convex. A separating functional has nonnegative coordinates and the support is the sum of the individual maxima. This proves the table, including strict separation on infeasibility. Finite EDF instead permits a single unsplit job to finish an extra \(\ell_j/3\) late. A continuous assignment can always be grouped by hit set and run as finite EDF, with strict improvement on each positive job by at least its own bonus. Thus a continuous solution at \(Q\) using at most \(|T|\) sets is already impossible at the extremum, even if its support equals \(|T|\). At \(Q+\eta\) the direct guarantee uses fewer than \(|T|\) sets.

### BARRIER · The sign of the jump comparison

Normalize \(\alpha(V)=1\), put \(c=M-2L/3\), and suppose the EDF floor holds. At each jump \(s\) let the jump size be \(\Delta_s\). The cyclic support minus the EDF support is exactly
\[
 \sum_{s\le c}[s-(M-L)]_+\Delta_s -
 \sum_{c<s<M}(M-s)\Delta_s .                                  \tag{102}
\]
This follows separately for each indicator \([t\ge s]\). The gain is at most \(L/3\), attained by a unit jump at \(c\), and approached from below. A single early jump with no later loss gives strict improvement. An early jump alone does not determine the sign. For two disjoint single-resource labels of costs \(1/4,2/5\), prices \(2/5,3/5\), and \(L=M=1\), the cyclic support is \(2/5\) and EDF gives \(14/25\).

There is an actual separation on abstract incidence data even against finite transitive schedules. Take four matching resources of unit cost, demands \(1/4\) each and \(L=1\). A uniform four-cycle with one label per slot has cost \(5/3\). Below cost two no joint label is allowed. All the time is needed for exact singleton coverage, so the last transitive job has length at most \(1/4\) and costs at least \(1+1-1/12=23/12\). Four equal transitive jobs attain this. Continuous EDF needs two. These incidence examples do not assert realizability at a first failure.

### PROVED · What a finite failure actually separates

For full \(T=I\) at a cutoff \(c\), let \(\tau(c)\) be minimum fractional cover mass for demands \(r\) with \(g\le c\), infinite if a label is missing. Put \(L_c=\min(i,3(M-c)/2)>0\). It suffices to use attained cutoffs. For a cyclic interval of size \(d=3r'+1\), the fractional test at this cutoff is \(\tau(c)\le L_c\). The exact finite test asks for **at most \(d\) sets with repetitions** meeting multiplicities \(\lceil d r_v/L_c\rceil\). Use the largest allowed mass \(L_c\) since this only helps, and pad the list as needed. In particular the support function of divisible slots is insufficient for the finite test.

A basic minimum fractional cover needs at most \(|Z|\) positive sets, by the rank of the coverage inequalities after introducing slacks. One can retain only maximal closed admissible sets. Their distinct neighborhoods are incomparable, so at most \(\binom{|O|}{\lfloor |O|/2\rfloor}\) survive. Indeed a uniformly random maximal subset chain hits each particular \(j\)-set with probability \(1/\binom{|O|}j\) and hits at most one member. Let \(s_0\) be the smaller of these two bounds. If a basic solution uses \(s\le s_0\) sets, rounding each mass up to a multiple of \(L_c/d\) uses strictly fewer than \(d\tau(c)/L_c+s\) slots. Consequently finite failure at this cutoff implies
\[
 \tau(c)>L_c(1-(s_0-1)/d),\qquad
 \exists\alpha\in\Delta_Z:\quad
 \alpha^Tr>L_c(1-(s_0-1)/d)\Phi_\alpha(c).                    \tag{103}
\]
For a positive right-hand coefficient this follows by applying the divisible cyclic support test with that coefficient as the total available cover mass and the cutoff held fixed. At zero or below any positive-demand label suffices. For an uncovered label use its point mass. At a high root with \(|Z|<|I|\) this is informative when an allowed \(d\) reaches \(s_0\). The congruence restriction on \(d\) remains.

For EDF one obtains a different exact alternative. For **each** subfamily of at most \(|I|-1\) closed nonempty sets, use just that menu with idling, horizon \(i\), \(M=Q+\eta\). Its own profile must have a separating price. Otherwise grouping the occupied jobs, discarding idle time and increasing the root by the unused mass would contradict (98). The same holds with \(|I|\) sets at \(Q\) by the strict bonus. The price can depend on the menu. This dependence is lost in an unrestricted continuous separator.

### BARRIER · Cardinality is a genuine extra condition

* Six unit resources with one label per two-element neighborhood and cutoff two require fifteen distinct sets for strictly positive cyclic demands of \(L/15\) each. No bound of \(|O|+1\) follows from resource count. Even three matching labels of cost 12 with demands 10 each, \(p=30,M=32\), pass the divisible cyclic test at mass 30 but fail at every finite cyclic size \(3r'+1\) and every admissible mass. Above mass 12 only singletons fit, forcing mass 30 and exact thirds. At mass at most 12 at most pairs fit, giving total coverage at most 24.
* For EDF take \(m\) matching resource costs \(2^{j-1}\), \(L=2^m-1,\ M=L+1/2\), and every demand \(L/2\). At budget \(t\in[1/2,M]\) choose the binary subset for \(\lfloor t\rfloor\). The endpoint subsets get length \(1/2\), all others length one. Each label gets \(L/2\). Pricing each label by its resource cost gives profile \(\lfloor t\rfloor\) on the horizon and integral \(L^2/2=\alpha^Th\). The unique maximizer almost everywhere must therefore be used, forcing all \(2^m-1\) nonempty sets. Basic feasibility does not give \(|Z|+1\) here.
* The finite bonus need not repair the shortfall. Use matching costs \(26,44\), \(p=L=100,M=102\), demands \(50,58\). Three canonical masses \(8,42,50\) hitting both, only the first, only the second realize the demands. Continuous EDF uses both, second, first, empty with masses \(32,26,18,24\). No two active transitive layers work even with variable total mass. If a joint layer occurs it must have length at least 50 and costs at least \(70+100/3>102\). Separate layers need total at least 108. At fixed mass 100 even three layers fail. A last layer with the first label needs length at least \(3(26+100-102)=72\), leaving too little for the second unless joint. A last layer with the second needs at least 114. An empty last layer reduces to the two-layer case. Every free graph on at most three vertices has a transitive completion, so arbitrary internal arcs cannot fix this example. Here \(|Z|=|O|=2<3=|I|\) as incidence counts.

### PROVED · Theorem T, bounds shared by every internal graph

Suppose an actual assignment has \(\max m_j\le M\) with \(d\le |T|\). Define \(t_j=M-L+(B_R\ell)_j/3\). Then
\[
 \sum_{t_j\ge t}\ell_j\le [3(M-t)/2]_0^L,\qquad
 \alpha^Th\le\tfrac32\int_{M-2L/3}^M\Phi_\alpha(t)\,dt.         \tag{104}
\]
Indeed on the indicated subset of mass \(a>0\), smaller CH bounds some restricted score by \(a\). Its full score is at most \(a+3(L-a)\) and at least \(3(L-M+t)\). Integrating the jumps of the profile proves the second assertion from \(\alpha^Th\le\sum\ell_j\Phi_\alpha(t_j)\). At equality \(a=3(M-t)/2>0\), all restricted scores are at least \(a\). Pair with a CH law on the subset. Positive weights force all its columns tight, hence the law is positive by reduction modulo three, so every restricted score equals \(a\). All exits to the complement must be present. Thus all budgets on this tail equal \(t\), and two distinct positive linear tail bounds cannot both be tight.

There is also a convex comparison independent of smaller CH. For every finite convex nondecreasing majorant \(\psi\) of \(\Phi_\alpha\) on the budget range,
\[
 \alpha^Th\le
 \max_{\ell'\ge0,\ \sum\ell'_j=L}
 \sum_{j=1}^d\ell'_j\psi(M-A'_{j-1}-2\ell'_j/3)
 \le\int_{M-L}^M\psi(t)\,dt .                                 \tag{105}
\]
Take the majorant on the real line, or extend it past the range with finite end slopes. At the original budgets take nonnegative subgradients \(a_j\). For fixed masses the linearized objective gains \(a_j\ell_j\ell_k\) from an arc \(j\to k\). Sorting by decreasing \(a_j\) and filling every forward arc maximizes each pair's contribution. The supporting-line inequality gives the first bound. On each corresponding interval the sampled budget is below the midpoint, so monotonicity and Jensen give the second. Thus transitive tournaments maximize the convex objective exactly even though a discontinuous profile may favor a cycle.

For an explicit joint LP obstruction, put \(S=\{j:g_j>t\}\), \(a=\ell(S)\), let \(G_S\) count unordered gap mass in \(R[S]\), and \(C_S=\sum_{j\in S}\ell_j\ell((R\setminus S)\setminus O_j^R)\). Counting each internal unordered pair once gives
\[
 \sum_{j\in S}\ell_j(L-(B_R\ell)_j/3)
 =a^2/2+\sum_{j\in S}\ell_j^2/6+G_S+C_S.
\]
Hence the hit-set masses satisfy
\[
 \sum_{H'}\mu_{H'}(g(H')-t)_+\le
 \max_{0\le a\le L}\{a(M-t)-(1/2+1/(6d))a^2\}.                \tag{106}
\]
This and the tail constraints from (104) on \(g\) can be imposed together, using any finite set of test levels. Their failure rules out even arbitrary \(R\) of that size. Passing them is only necessary. At general \(q\), (104) uses \(q/(q-1)\) in place of \(3/2\), with matching lower endpoint \(M-(q-1)L/q\), and \(1/(6d)\) becomes \((q-2)/(2qd)\) in (106).

## 4. PROVED · Canonical prices, global sums and descent

In this section \(T=I,\ L=i,\ U=O,\ V=Z\). Put
\[
 H_w=I_w\cap Z,\qquad X_w=O_w\cap O,\qquad
 s_w=x(O_w\cap(I\cup Z)),\qquad \gamma_w=x(O_w\cap Z).
\]
For all \(w\in I\) one has the exact identities
\[
 \begin{aligned}
 \sum_{w:v\in H_w}x_w&=r_v, & N(H_w)&=O\setminus X_w,\\
 g_w:=g(H_w)&=2b/3+x_w/3+s_w, &
 y(H_w)&=(\Lambda-(B_{D[I]}^Ty_I)_w)/3 .                     \tag{107}
 \end{aligned}
\]
The first equality counts hits. Triangle exclusion gives one inclusion for the second. A missing \(w\to u\) for \(u\in O\) is a gap, so saturation supplies \(u\to v\to w\). Its middle must lie in \(Z\). The remaining formulas follow from the row at \(w\), the row at \(k\), and the column at \(w\). Thus \(H_{O\setminus X_w}\) is a free enlargement for coverage, and every price vector, including a restricted left law, has
\[
 \alpha^Tr=\sum_{w\in I}x_w\alpha(H_w)
 \le\sum_{w\in I}x_w\Phi_\alpha(g_w).
\]
In particular \(3y_Z^Tr=i\Lambda-y_I^TB_{D[I]}x_I\). The same incidence counting with the right deletion law \(z\) and left deletion law \(\tilde z\) of §2 gives
\(3\tilde z_Z^Tr(z)=i(z)(1+1/S+\tilde z_k)-\tilde z_I^TB_{D[I]}z_I\) by the deletion columns on \(I\).

**A localized price obstruction.** Suppose a *full-menu* continuous EDF separator at \(M=Q+\eta\), normalized to sum one, has deficit \(\epsilon>0\). Summing the previous inequality by jumps gives
\[
 \epsilon\le\sum_t\Delta_t\big(x\{w:g_w\ge t\}-[M-t]_0^i\big).
\]
The jumps total one. At some jump \(t\) the bracket is at least \(\epsilon\). More precisely choose \(t_a=\min\{g(H'):\alpha(H')\ge a\}\) for \(0<a\le1\). Integrating the indicators of \(\alpha(H_w)\ge a\) instead shows that some set
\(A=\{w:\alpha(H_w)\ge a\}\) satisfies
\[
 x(A)\ge [M-t_a]_0^i+\epsilon,\qquad
 x_w+3s_w\ge 3t_a-2b\quad(w\in A).                             \tag{108}
\]
The second assertion uses (107). A divisible cyclic deficit \(\epsilon\) at \(c=M-2i/3\) forces \(x\{g_w>c\}\ge\epsilon/(1-\Phi_\alpha(c))\), by bounding \(\Phi_\alpha(g_w)\) by \(\Phi_\alpha(c)\) below the cutoff and one above. Every such expensive row has \(x_w+3s_w>i+3\eta\). These are conditional conclusions. At a high root only (100)–(103) and restricted-menu separation are automatic. In particular a separator for a menu omitting canonical columns cannot simply be used in (108).

**Canonical reordering and merges.** For the original hits and masses, use any \(R\) indexed by \(I\). Then
\[
 m_w-Q=s_w-x(O_w^R),\qquad
 \sum_w x_w(m_w-Q)=e_x(I,Z)-f_x(I)+f_x^R(I).                  \tag{109}
\]
Here \(e_x(A,B)\) is the sum of products on arcs from \(A\) to \(B\), and \(f_x(A)\) is the sum on unordered gaps in \(A\). The first equality follows by substitution, and the second counts internal pairs. In particular \(D[I]\) pays exactly \(\gamma_w\) row by row. Transitive EDF sorts by decreasing \(s_w\). Its excess is \(s_w\) minus the mass strictly later. At a successful equal-order test every such difference vanishes, and \(e_x(I,Z)=f_x(I)\). The last row has \(s_w=0\).

Merging \(w,v\) keeps coverage at least \(r\) and has new priority
\[
 g(H_w\cup H_v)-(x_w+x_v)/3
 =o-x(X_w\cap X_v)-(x_w+x_v)/3 .
\]
Sorting the resulting list tests this entire one-merge family. In any transitive schedule an earlier hit set contained in a later one can be merged into the later job. Intermediate starts move earlier, the later job's cost drops by one third of the moved mass, and all other costs are unchanged. Thus equality rules out such a pair. If a canonical schedule succeeds, all its Galois closures must also have identical hits to the original ones by exact coverage and positivity.

For a global comparison put \(d_k=x(I_k)-x(O_k)\). Then
\[
 \begin{aligned}
 \sum_k x_k e_x(I_k,Z_k)&=2\sum_k x_k f_x(O_k),\\
 \sum_k x_k(f_x(I_k)-f_x(O_k))
   &=\tfrac12\sum_k x_k d_k^2+\tfrac16\sum_k x_k^2d_k .        \tag{110}
 \end{aligned}
\]
The first counts each fork whose heads form a gap in both orders. In the second expand the gap sums as total unordered pair mass less arc mass. The arc contributions cancel by counting transitive triples at source and sink. The difference of the diagonal sums inside the pair expansions is \(-\sum_k x_k^2d_k\). Substitute \(x(O_k)=(\Lambda-x_k)/3\) and \(\sum_k x_kd_k=0\). Both laws give these identities in their respective orientations.

### A descent test for nontransitive replacements

Write \(\varphi_v=x_v+x(I_v)-x(O_v)\) for the scalar of Turn 5. In **any** maximizing graph and for \(w\in I_k\), put \(P_w=x(I_w\cap I),\, F_w=x(Z_w\cap I)\), and \(Y_w=Z\setminus H_w\). Then
\[
 \boxed{\varphi_w-\varphi_k+\eta
 =2x(X_w)+2\gamma_w-P_w-2F_w-x(Y_w).}                         \tag{111}
\]
Indeed \(x(I_w)=P_w+x(Z)-x(Y_w)\). Substituting the two row equations makes the left side \(2(x_w+x(O_w)-b-i)+P_w-x(Y_w)\), which yields the formula.

Choose \(k\) minimizing \(\varphi\) across all maximizers and roots in that orientation. If a full equal-order replacement succeeds at \(Q\), \(k\) retains its weight and both adjacent masses, hence is still a minimizer. Work now in the new graph. There are no exits \(I\to Z\), so \(\gamma_w=0\). Each \(X_w\ne\varnothing\) by (111). Moreover
\[
 Y_w=O^+(X_w)\cap Z,\qquad
 4x(X_w)\ge b+3\eta+3P_w+6F_w,\qquad
 4 e_x(I,O)\ge (b+3\eta)i+3e_x(I,I)+12 f_x(I).               \tag{112}
\]
Here \(O^+(X)\) denotes the union of the outsets. Triangle exclusion gives one inclusion for \(Y_w\), and any missing \(v\to w\) for \(v\in Z\) has a return through \(X_w\), since neither \(I\) nor \(k\) hits \(Z\). Smaller CH on \(X_w\) bounds some full row by \(x(X_w)+3(o-x(X_w)+x(Y_w))\), using \(O\nrightarrow I\). Hence \(3x(Y_w)\ge b+2x(X_w)\). Substitute into (111) and sum with \(x_w\) to obtain (112).

This excludes every equal-order replacement with even one layer blocking all of \(O\), regardless of the internal arcs. A prefix success has such a first layer. The canonical transitive success has a last row with \(s_w=0\), but its other exits need not vanish. The descent test on its own does not rule out all non-prefix assignments. Nor is a global scalar minimizer known to be a high root.

## 5. PROVED · Theorem U, a smaller obstruction after two successes

We take the two-success incidence of Theorem Q as the hypothesis, so the following results can be checked without running either replacement. There are forward transitive sequences \(S=(s_1,\ldots,s_{d+1})\) and \(A=(a_1,\ldots,a_d)\), and nonempty groups \(B_1,\ldots,B_d\) with union \(B_*\). The only cross arcs are
\[
 s_l\to a_j\iff j<l,\qquad a_j\to B_h\iff h\le j,\qquad
 B_h\to s_l\iff l\le h .
\]
Use \(p_l=x_{s_l},q_j=x_{a_j},q_0=p_{d+1},c_j=x(B_j)\). Subtract consecutive rows along \(S,A\), including the transition between them. The lost next vertex and the gained group give
\[
 3q_j=p_j+2p_{j+1},\qquad 3c_j=q_{j-1}+2q_j,\qquad
 (B_{D[B_*]}x_{B_*})_v=T_j=\Lambda-3\sum_{l\le j}p_l \quad(v\in B_j).
\]
The rows at \(s_1,s_{d+1},a_d\) give \(3x(S)=\Lambda+2p_1,\ 3x(A)=\Lambda-p_{d+1},\ 3x(B_*)=\Lambda-q_d\). Thus \(3\eta=p_{d+1}+q_d-2p_1\). Define
\[
 D_j=c_j+3\sum_{l>j}c_l-T_j.
\]
Summing the recurrences gives \(3\sum_{l\le j}c_l=3\sum_{l\le j}q_l+q_0-q_j\) and \(3\sum_{l\le j}q_l=3\sum_{l\le j}p_l+2(p_{j+1}-p_1)\). Substitution and the three mass equations give
\[
 D_j=-3\eta+q_j+c_j-2p_{j+1},\qquad \sum_jD_j=-(3d+1)\eta.    \tag{113}
\]
These are the inputs from (93)–(94). For \(d=1\) smaller CH on \(B_1\) gives \(D_1\ge0\) immediately.

### A local functional and all prefix cuts

For any proper induced graph \(C\), use inherited weights, \(W=x(C)\), and write
\[
 t_v=(B_Cx_C)_v,\qquad m_v^C=\min_{u\in\{v\}\cup O_v(C)}t_u,\qquad
 \mathcal J(C)=\sum_{v\in C}x_v(t_v+m_v^C)-2W^2 .
\]
Write \(B_{\le h}=\bigcup_{j\le h}B_j\) and \(B_{>h}=B_*\setminus B_{\le h}\). Let \(G_{\le h}\) be unordered gap mass between different groups with both indices at most \(h\). Write \(G_\partial,R_\partial\) for gap mass and backward arc mass across the cut \(B_{\le h},B_{>h}\), respectively. Then
\[
 \boxed{\sum_{j\le h}\mathcal J(B_j)
 \ \ge -2\sum_{j\le h}c_jD_j+3G_\partial+6R_\partial.}          \tag{114}
\]

**Proof.** Work with \(t_v\) internal to its group. For an internal arc \(v\to u\) in group \(j\), put \(E_v=O_v\cap(B_*\setminus B_j)\), and likewise for \(u\). Equal full internal-to-\(B_*\) scores give
\(t_v-t_u=3(x(E_u)-x(E_v))\). Every member of \(E_u\setminus E_v\) is a gap of \(v\), by triangle exclusion. Consequently the sum of \(x_v(t_v-m_v^{B_j})\) over the prefix is at most \(6G_{\le h}+3G_\partial\). On the other hand
\[
 \sum_{j\le h}c_jD_j
 =\sum_{j\le h}\sum_{v\in B_j}x_v(c_j-t_v)
   +3G_{\le h}+3G_\partial+3R_\partial.
\]
Indeed within the prefix a backward arc still contributes one unordered pair's worth, whereas across the cut only actual forward arcs are counted in the row sum. Subtract the drop estimate from twice the rearranged identity to get (114). \(\square\)

In particular if every group has \(\mathcal J\le0\), every weighted prefix sum is at least \(3G_\partial/2+3R_\partial\). This also proves an all-\(d\) alternative. Put \(P_h=\sum_{j\le h}c_jD_j\). If all groups have nonpositive functional, Abel summation forces
\[
 \sum_{h<d:\ c_{h+1}<c_h}P_h(1/c_{h+1}-1/c_h)
 =(3d+1)\eta+P_d/c_d+
 \sum_{h<d:\ c_{h+1}>c_h}P_h(1/c_h-1/c_{h+1}).
\]
In particular nondecreasing group masses already force a positive functional in some group, in any number of labels. Otherwise the weighted prefix sums at the downward jumps must pay the full displayed amount. One cannot just replace the weighted sum by (113). To display the correction set \(p_0=3p_{d+1}-2p_1,\ U_j=(p_{j-1}+8p_j)/9,\ \delta_j=p_j-p_{j+1}\). Directly from the recurrences
\[
 D_j=U_j-U_{j+1}-3\eta,\quad U_{d+1}-U_1=\eta,\quad
 c_j=(U_j+U_{j+1})/2+\delta_{j-1}/18.
\]
Multiplication and telescoping give the exact expression
\[
 \sum_j c_jD_j=-\eta(U_1+U_{d+1})/2-3\eta\sum_jc_j+
 \tfrac1{162}\sum_j(\delta_{j-1}^2+8\delta_{j-1}\delta_j).       \tag{115}
\]
The mixed sum is an outstanding term in using this route at larger \(d\).

### The strict case at two labels

**Theorem U.** At \(d=2,\ \Lambda>1\), some single group contains a strongly connected component \(C\) of its induced graph with \(\mathcal J(C)>0\). Such a component contains a vertex opposite at least two distinct vertices on directed four-cycles. It cannot be a cyclic interval \(C_{3r+1}^{1,\ldots,r}\) of any order. There is also such a component in the reversed calculation with \(y\), possibly a different one.

**Proof of the reduction.** Put \((p_1,p_2,p_3)=(a,b',c)\). The recurrences give
\[
 9\eta=b'+5c-6a,\quad 9D_1=23a-11b'-12c,\quad 9(c_2-c_1)=c-a.
\]
Smaller CH on \(B_1\) gives \(T_1\le c_1+3c_2\), hence \(D_1\ge0\). Combining \(6a-5c<b'\le(23a-12c)/11\) gives \(c>a\), then \(b'<a\). Therefore
\[
 c_1D_1+c_2D_2=(c_1-c_2)D_1-7c_2\eta\le-7c_2\eta,\qquad
 \mathcal J(B_1)+\mathcal J(B_2)\ge14c_2\eta>0.              \tag{116}
\]

For any proper induced graph \(C\) with strongly connected components \(P\) in topological order,
\[
                        \mathcal J(C)\le\sum_P\mathcal J(P).   \tag{117}
\]
To see this fix \(v\in P\), let \(W'\) be all mass later than \(P\) and \(e\) the mass hit by \(v\) there. Then \(t_v^C=t_v^P+3e\). If \(e=0\), a minimizer in the closed outset inside \(P\) might itself have later exits. In that case \(m_v^C\le m_v^P+3W'\), which suffices. If \(e>0\), take the last component hit and the nonempty set \(H'\) of its vertices hit by \(v\). Smaller CH on \(H'\) supplies a successor with restricted score at most \(x(H')\). Its other exits lie later than \(P\) and outside all the later hits of \(v\), by the choice of last component and topological order. Thus \(m_v^C\le x(H')+3(W'-e)\le e+3(W'-e)\). In either case \(t_v^C+m_v^C\le t_v^P+m_v^P+4W'\). Summing costs at most four times the unordered cross-component mass, exactly the difference of the two quadratic subtractions in (117). A singleton has \(\mathcal J=0\). Equations (116)–(117) give a nontrivial component with positive functional. Reversal replaces the concatenation \(S,A\) by \(a_d,\ldots,a_1,s_{d+1},s_d,\ldots,s_1\), split after \(d+1\) vertices, and replaces \(B_j\) by \(B_{d+1-j}\). This proves the assertion with the other law.

**A four-cycle restriction.** For \(v\) in \(C\), let \(R_v\) consist of gaps in \(C\) reached from \(v\) in two steps. If \(v\) is not a sink, smaller CH on its outset bounds \(m_v^C\) by \(x(O_v(C))+3x(R_v)\). A successor cannot point to \(v\) or its predecessors. For sinks use \(m_v^C=x_v\). Expanding and canceling the weighted out- and in-masses gives
\[
 \mathcal J(C)\le-\sum_{v\ {\rm nonsink}}x_v^2
      -\sum_{\{v,u\}\ {\rm gap}}(4-3a_{vu})x_vx_u,             \tag{118}
\]
where \(a_{vu}\) counts directions bridged by a two-step path in \(C\). Only \(a_{vu}=2\) gives a positive contribution. These are opposite pairs of directed four-cycles, since the two middle vertices must differ. If these pairs form a matching, their contributions \(2x_vx_u\) are paid by distinct nonsink squares. This excludes, in particular, all single directed cycles.

**All interval orders.** On \(C_{3r+1}^{1,\ldots,r}\) let \(Z\) act by \((Zx)_j=x_{j+1}\) cyclically, \(B=\mathrm{Id}+3\sum_{h=1}^r Z^h\). Any convex combination \(P\) of the allowed closed shifts gives \(m^C\le PBx\), hence
\(\mathcal J(C)\le x^T(\mathrm{Id}+P)Bx-2W^2\).
At \(r=1\) choose \(P=Z\). The bound is \(-(x_0-x_2)^2-(x_1-x_3)^2\). At \(r=2\) take \(P=(Z+Z^2)/2\). With \(T=(2\mathrm{Id}+Z+Z^2)B\), the matrix \(8J-T-T^T\) kills constants and its first six leading principal determinants are \(4,15,36,84,52,7\). Its restriction to the first six coordinates is positive definite. Subtracting a constant from any vector to zero its last coordinate proves positive semidefiniteness on the whole space.

For \(r\ge3\) choose
\[
 P=(7Z+3Z^2+12Z^r+6Z^{r-1}+2Z^{r-2})/30.
\]
At a nonconstant Fourier mode \(z^{3r+1}=1\) of \(Z\), put \(t=z^{-r}\), \(c=\Re t\). Then \(t^3=z\), and the shifts \(Z^r,Z^{r-1},Z^{r-2}\) have eigenvalues \(t^{-1},t^{-4},t^{-7}\). The geometric sum gives
\(B(z)=(1-t)(1+2t)/(1+t+t^2)\), with nonzero denominator. Taking half the sum of the expression at \(t\) and \(t^{-1}\) gives
\[
 \Re((1+P(z))B(z))=-\frac{1-c}{15}
 (64c^6-32c^5-120c^4+72c^3+52c^2-44c+9)<0 .
\]
For a direct sign certificate call the parenthesized polynomial \(f\). On each successive interval \([a,b]\) with endpoints \(-1,0,1/2,3/4,1\), the coefficients of \(64(1+u)^6f((a+bu)/(1+u))\) in descending powers are the following rows.
\[
 \begin{pmatrix}
 576&6272&26048&48384&35264&3712&576\\
 96&448&800&1344&2432&2048&576\\
 93&662&1826&2472&1760&640&96\\
 64&64&112&536&786&454&93
 \end{pmatrix}.
\]
Every entry is positive, covering \(u\ge0\) and the endpoints by the leading and constant coefficients. Equivalently the exact root count on \([-1,1]\) is zero. The lab's `fourier()` checks that count, the Laurent identity after substituting \(c=(t+t^{-1})/2\), and both small cases. Orthogonality of the cyclic Fourier basis leaves the constant contribution \(2W^2\) and nonpositive remaining contributions. This completes the proof of Theorem U.

**A two-law consequence.** At \(d=2\) write \(W=x(B_*), H_1=T_1,H_2=T_2\). By smaller CH on \(B_*\), \(H_2\le W\), and (113) gives \(H_1+H_2=W+3c_2+7\eta\). Thus \(H_1>3W/2\). Also \(D_2<0\), so some backward arc \(v\in B_2\to u\in B_1\) must exist by CH on \(B_2\). For every such arc, the closed internal outset of \(u\) and the closed internal inset of \(v\) are disjoint. Write \(W',H'_1\) for the reversed quantities with \(y\). Evaluating total variation on the first set gives
\[
 \operatorname{TV}(x_{B_*}/W,y_{B_*}/W')
 \ \ge\ \frac{H_1+2x_u}{3W}+\frac{H'_1+2y_v}{3W'}-1>0 .
\]
Here the fractions are precisely the two closed-set probabilities. This explicitly excludes proportional restricted laws.

**OPEN.** Positivity of \(\mathcal J\) has been forced in a proper subgraph at \(d=2\), not ruled out in every such subgraph. A universal proof of \(\mathcal J\le0\) for arbitrary weights would itself imply CH, since a strict witness makes every \(t_v,m_v^C\) greater than \(W\). Smaller-order CH alone has not been shown to supply this stronger statement. At larger \(d\) the prefix constraints (114) and correction (115) remain necessary.


## 6. Exact diagnostics and barriers

Run from this directory with

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn6_lab.py
~~~

The script imports the earlier local controls, exact solver and mutation routines. Indices are zero based. Each named parent contributes every root in both orientations, counting isomorphic presentations separately. The additional sample uses unrestricted saturated mutations, 650 proposals at each order 10 through 17, seed \(8730+n\), ranking high-degree imbalance and game value. At most two parents of distinct values per order were retained. All 13 retained parents were certified prime, saturated and free, with distinct positive right and left equalizers. Only their 88 high roots were used in the additional cut sample. This is a diagnostic sample.

### Exact methods

* The prefix comparator \(\mathcal B\) is the unrestricted optimum (81) for \(T=I\). In the notation of (82), \(F(a)=\sum_{u\in O}x_u[\max_{v\in O_u\cap Z}r_v>a]\). On knots \(0=t_0<\cdots<t_e=\max r_v\) the cost is \(\max_{j\ge1}(\min_{l<j}(F(t_l)+t_l/3)+2t_j/3)\). Indeed each path crosses each cut, and walking consecutive strict record minima of \(F(t_l)+t_l/3\) followed by the terminal knot attains that bound. Rounding an interior endpoint down to a knot preserves its starting \(F\) and weakly improves costs, after deleting duplicates. The lab also checks the bounded path comparison. Prefix can return unused mass to \(k\).
* For continuous EDF use \(L=i\) unless specified. Enumerate unions of the actual neighborhoods in \(O\), then take the corresponding maximal hit sets. For each candidate interval between costs, the tail inequalities for allowed columns are linear in \(M,\mu\). A floating LP locates a basis. Rational solves check the entire primal, dual, and equal objectives. For a global certificate at \(m>i\) the code also checks \(\alpha^Tr=\int_{m-i}^m\Phi_\alpha\) and \(\Phi_\alpha(m^-)>\Phi_\alpha((m-i)^-)\). This certifies failure immediately to the left and hence everywhere below by monotonicity. At \(m=i\) the floor suffices. Allowing idle time removes that floor, implemented by dropping the zero-cost tail and padding with an empty set. This changes the optimum in eight sampled cases and cannot change the test at \(Q\ge i\). Separately, at every failed \(Q\), the code maximizes the **normalized separating deficit**. It finds a cover missing each demand by at most \(\delta\) and a probability price with deficit exactly \(\delta\). The cover upper-bounds every such normalized deficit, proving optimality.
* For fixed uniform \(d,L\) each slot has a known penalty. The optimum is one of the finitely many costs plus penalties. At a trial bound, discard dominated hit sets per slot and recursively subtract their masks from the remaining integer multiplicities, truncating at zero. Each branch selects one allowed set and the memoized state includes the slot and all remaining counts. Pruning uses only unavoidable hits and insufficient remaining slots. Thus failure at the preceding candidate and success at the reported one certify the optimum. To vary total mass, it suffices to test \(L=d r_v/j,\ 1\le j\le d\), in \([\max r_v,i]\), plus \(i\). For a fixed hit assignment the smallest admissible mass is the largest required ratio, and all penalties increase with mass. The actual graphs of the selected schedules are formed and checked for freeness and exact scores. The comparison with transitive schedules uses all uniform sizes \(1,\ldots,|I|-1\), with additional nonuniform schedules explicitly identified below. The tests do not enumerate all nonuniform choices of hits and lengths.
* Every canonical list, best pair merge when defined, and canonical list on the induced internal graph is replayed as an actual surgery. The variable-length LP for prescribed hits in (100) is separately checked by rational primal and dual equality on the indicated \(Z_{31}\) cases. Zero-length vertices are discarded on replay, and the actual bottleneck is recomputed. The LP optimum in this test still counts every prescribed row.

### Results at \(Q\) and against prefix

Each entry after the high-root count is a number of oriented roots. The last three columns use strict comparisons. A merge means the best single pair union with the remaining jobs reordered by EDF.

| Parent | Roots | High | Prefix \(\le Q\) | Canonical \(\le Q\) | Merged \(\le Q\) | Continuous \(\le Q\) | Canonical \(<\mathcal B\) | Merge \(<\mathcal B\) | Continuous \(<\mathcal B\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Mirror14 | 28 | 12 | 4 | 2 | 0 | 0 | 12 | 12 | 6 |
| Best14 | 28 | 8 | 0 | 0 | 0 | 0 | 8 | 4 | 6 |
| Prime10 | 20 | 8 | 2 | 2 | 0 | 0 | 14 | 8 | 2 |
| Arc12 | 24 | 12 | 0 | 4 | 0 | 0 | 8 | 2 | 4 |
| \(Z_{31}\) | 62 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 62 |
| Edited31 | 62 | 4 | 0 | 0 | 0 | 0 | 2 | 2 | 62 |
| \(C_7^{1,2}[C_4^7]\) | 56 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Mirror10 | 20 | 8 | 2 | 2 | 0 | 0 | 14 | 8 | 2 |
| Intervals \(d=2,\ldots,8\) | 224 | 0 | 224 | 224 | 0 | 0 | 0 | 0 | 0 |
| **Named total** | **524** | **52** | **232** | **234** | **0** | **0** | **58** | **36** | **144** |
| **Additional high roots** | **88** | **88** | **20** | **0** | **0** | **10** | **8** | **8** | **15** |

There were 518 eligible merge cuts in the named sample and 88 in the additional sample. Of the ten continuous passes, five returned fewer nonempty atoms than the original indegree. All ten were replayed with the atom bonus. At \(C_{3d+1}^{1,\ldots,d}\), in units of the common mass \(b\), the canonical order has costs \(d+2/3\). EDF requires \(d+1\). Indeed the label of demand \(db\) must be hit throughout and has cost \(b\), while the usual nested layers attain the bound. Thus a continuous witness can coexist with exact finite equality.

**Prices.** At \(Q\) the certified maximizing price support sizes on the named controls have counts
\[
 1:396,\quad 2:12,\quad 3:10,\quad 4:10,\quad 5:72,\quad
 6:18,\quad 7:4,\quad 9:2 .
\]
On the 78 additional failures the counts are \(1:62,\ 2:12,\ 3:4\). This describes one optimum per cut, with no uniqueness assertion. At Mirror14 root zero the point mass at 4 gives deficit \(1058069/13891611\). At \(Z_{31}\) root zero the uniform law on \(11,12,18,19,20\) gives \(17/465\), and \(M_{\rm EDF}=49/155\) against \(Q=26/93,\ \mathcal B=1/3\). At Edited31 forward root 9, a supporting price at the **optimal threshold** has weights \((4,1,1,5,4,1,8,2,2)/28\) on \((3,4,15,20,21,22,27,28,29)\), respectively. The threshold is \(8808634824581886111/28502363893762283812\). Supporting prices at the optimum and largest-deficit prices at \(Q\) are distinct optimization tasks.

### Finite internal graphs

At mass \(i\), on the named cuts, the best strictly smaller uniform transitive list beats prefix 94 times and reaches \(Q\) twice. The corresponding counts on the additional cuts are six and five. For the four nontransitive families the numbers of vertex-saving tests were as follows.

| Family | Named | Additional | Strict improvements over prefix with optimized common length |
|---|---:|---:|---:|
| \(C_4\) | 372 | 51 | 1 |
| \(C_7^{1,2}\) | 228 | 25 | 0 |
| \(K_1\Rightarrow C_4\) | 318 | 9 | 0 |
| \(C_4\Rightarrow K_1\) | 318 | 9 | 0 |

At fixed \(L=i\), two saving four-cycles on Mirror14 meet \(Q\). None of the saving nontransitive tests beats prefix at that mass. The sole gain over the best fixed-mass **uniform** transitive test is a cycle followed by a singleton at SA17-1 root 8. There all four cycle hits are identical, so replacing that block by one transitive vertex of the same total mass gives exactly the same cost \(139916038823/330355563850\). This is checked by constructing the two-vertex internal replacement.

Allowing the common length to vary, **none of the 1,305 saving cycle or hybrid tests beats the available transitive schedules**. The one strict gain over prefix is at forward root 10 of the following saturated two-sided prime, in outgoing bit masks.
~~~
(99392,65697,4355,8708,17676,35352,71216,8297,16514,
 33028,66312,1809,3106,6212,12424,24848,49704)
~~~
Here \(I=(0,4,6,11,12)\), \(Z=(1,2,5,7,13,14,15)\). Use this order for bits of the hits. The cycle has total mass \(991209936/6607111277\) and masks \((61,86,61,27)\). The uniform four-vertex transitive graph in reverse list order has mass \(5434620941/33035556385\) and masks \((18,25,86,61)\), with higher index pointing to lower. The exact comparison is
\[
 Q=\frac{42676492289}{198213338310}
 <\frac{94566719887}{396426676620}\quad(\text{transitive})
 <\frac{9034557664}{33035556385}\quad(C_4)
 <\frac{4302329677}{15247179870}=\mathcal B .
\]
This is an improvement in cost only. Neither surgery reaches \(Q\).

At \(Z_{31}\) root zero the canonical EDF and best single transitive merge cost \(35/93\). The induced internal graph with canonical hits, after optimizing lengths subject to all prescribed rows, costs \(38/93\). The best of its 28 pair contractions by common exits, union of predecessors and union of hits costs \(253/651\) in that LP. For the chosen variable-mass uniform optima of the two cycles and two hybrids, reoptimizing lengths at their prescribed hits gives \(34/93,34/93,32/93,32/93\). A five-position transitive menu gives \(29/93\) even with all its row constraints. Its masks in reverse order are \((118,10054,16246,16383,16383)\), its optimized masses \((1,1,1,2,0)/31\). In (100) with variable mass the exterior prices \(2/3,1/3\) are on labels \(19,25\), and the internal price is one on the second displayed position. Dropping the zero position preserves the cost. This beats both the prefix and continuous EDF optima on a named prime, while still exceeding \(Q\).

### Cyclic residual enumeration

For each \(m=|B_*|=4,5,6\) the script fixes a shortest directed cycle of length \(4,\ldots,m\) on initial vertices. It must be induced, since either direction of any chord shortens the cycle. All remaining unordered pairs are assigned one of three states. Retain saturated free internal graphs and remove isomorphic copies by all permutations. Internal saturation is necessary since no exterior vertex both sends to and receives from \(B_*\). For each representative enumerate every surjective labeling, construct the parent, check saturation and primeness, then solve both equalizer equations exactly, rejecting nonpositive laws. Counts retain equivalent labelings under automorphisms of the chosen base. Every surviving value is \(1/\sum (B_D^{-1}\mathbf1)_v\).

| \(m\) | \(d\) | Bases | Labeled tests | Prime | Both positive | Maximum \(\Lambda\) on that last class |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 1 | 14 | 14 | 2 | \(4532/4623\) |
| 4 | 3 | 1 | 36 | 36 | 0 | — |
| 5 | 2 | 3 | 90 | 72 | 0 | — |
| 5 | 3 | 3 | 450 | 414 | 8 | \(88837/89496\) |
| 6 | 2 | 10 | 620 | 348 | 4 | \(128426/130087\) |
| 6 | 3 | 10 | 5400 | 3990 | 29 | \(79457/80900\) |

These are maxima for the incidence and positivity conditions. No claim that a tested graph maximizes the game over its entire order is needed. The script prints attaining masks and labels. As a separate screen of (114)'s local functional, 6,000 integer-weight evaluations in the two orientations of the named and sampled parents plus the nested and 13-vertex edited controls gave no positive \(\mathcal J\). Each of the four triangle-containing \(q=3\) controls gives a positive value at unit weights. The fifth short-cycle control is rejected by its \(q=4\) girth test. The finite screen cannot establish the sign on arbitrary induced components.

## 7. OPEN · Next exact strike

The primary remaining task is to contradict the simultaneous finite price system (101) at one high root. A concrete next test is to take a common collection of at most \(|I|-1\) closed sets formed from unions of canonical neighborhoods, allow all transitive orders and cyclic blocks on that collection, and use the full inverse-column inequalities in both orientations to rule out their individual price certificates. A proof must account for the dependence of the prices on the chosen incidence. A single unrestricted continuous separator does not follow from the finite obstruction. Independently, (114)–(118) identify the specific smaller cyclic components that still prevent the two-success argument from closing.
