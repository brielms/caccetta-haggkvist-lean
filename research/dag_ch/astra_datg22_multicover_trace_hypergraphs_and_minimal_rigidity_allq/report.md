# Multiple covers of directed balls and two-sided rigidity at a first failure

**Directed Algebraic and Topological Graph Theory · Pillar 22 · Integer cutoffs \(q\ge2\)**

## Abstract

The least integral \(b\)-cover cost at a root equals the least size of a positive \(q\)-ball at minimum outdegree \(b\), with the minima taken over graphs. Both minima are attained on strong graphs. We prove the pointwise bound \(3q\) for **every \(q\ge3\)** by a contraction at the first layer. At the exceptional endpoint the minimum is \(f(2,3)=5\). More generally \(f(2,b)=2b-\lfloor(b-1)/2\rfloor\). A finite signed sum determines \(f(q,b)\) for arbitrary inputs, with a separate decoding algorithm for smallest strong witnesses. These formulas are exponential or worse. We do not have a uniform classification of the interval \(4\le b\le q\).

For trace covers, the triple bound excludes denominator three and extends the determinant test. We give a signed reduction of the exact forbidden submatrices in center degree at most three, a sufficient condition via total unimodularity after this reduction, and a global certificate allowing some active roots to have packing mass below \(q\).

There are strong **prime, vertex-transitive** graphs with every rooted packing strictly deficient in **both** orientations, in both possible states of the unanchored packing test. All four combinations of existence of a good root and unanchored feasibility occur with weighted CH. Proving that a single good root always implies weighted CH, even under an arbitrarily high fixed lower bound below one on the proportion of good roots, is equivalent to the full conjecture.

A smallest-order weighted failure would have diameter exactly \(q\) even after minimizing the arc count. We derive a bilinear identity on the two families of active trace constraints, a simultaneous spectral deletion test, an exact threshold for any replacement of one outgoing row, and order and cut restrictions. The joint obstruction remains open.

## 1. Conventions and logical scope

All graphs are finite, simple and nonempty. A \(q\)-free graph has no positive closed walk of length at most \(q\), equivalently no directed cycle that short. Thus it is oriented. Write \(g=q+1\), \(A_{xy}=[x\to y]\), \(O(x),I(x)\) for the open outgoing and incoming sets, \(J=\mathbf1\mathbf1^\top\), and \(M=I+qA\). The graph assertions are
\[
  n\ge q\delta^++1,\qquad
  \min_x (Mw)_x\le W=\sum_x w_x\quad (w\ge0).                         \tag{1}
\]
The second implies the first by unit weights. It is equivalent by finite minimax to \(M^\top p\le\mathbf1\) for a probability \(p\). Throughout, failure means **strict** failure in every row for a single law. A sink settles (1). At \(q=2\), \(w^\top Mw\le W^2\) by counting each unordered pair at most once, so weighted CH holds.

For clarity, universal equivalence at a fixed cutoff follows from the scaling argument of [Pillar 9, §10](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md#10-what-a-minimal-obstruction-would-have-to-satisfy). Perturb a strict failure to positive rational weights, then clear denominators to \(a\). Replace vertex \(i\) by a cyclic interval digraph on \(qLa_i+1\) points with forward steps \(1,\ldots,La_i\), using complete joins for old arcs. A mixed short closed walk projects to a forbidden walk after dropping internal steps, and an internal one is impossible by step sums. Each degree is at least \(L(Ma)_i\ge L(a(V)+1)\). The order is \(qLa(V)+n\), so \(qL>n\) suffices. This argument changes the graph.

Use \(B_j^+(r)\) for endpoints at **positive** lengths at most \(j\). Put
\[
 C_r=\{r\}\cup B_{q-1}^+(r),\qquad H_r=B_q^+(r),\qquad
 T_y=I(y)\cap C_r .
\]
Assume sinklessness in the rooted problem. In the matrix \(R_r\) of centers against traces retain only the distinct inclusion-maximal nonempty \(T_y\), with a representative head for each. With all variables nonnegative, define
\[
 \tau_b(r)=\min\{\mathbf1^\top a:R_r a\ge b\mathbf1,\ a\text{ integral}\},\qquad
 \nu_r=\min_{R_r a\ge\mathbf1}\mathbf1^\top a
      =\max_{R_r^\top\ell\le\mathbf1}\mathbf1^\top\ell .             \tag{2}
\]
Throughout, multiplicities may repeat a head. Moving its whole price to any dominating trace preserves feasibility. Thus one can equally price all actual heads. The second equality is LP duality. Clearing an optimal vertex's denominator gives \(\nu_r=\min_b\tau_b(r)/b\). A packing is extended by zero outside \(C_r\), so \(A^\top\ell\le\mathbf1-e_r\). In particular \(|H_r|\ge\delta^+\nu_r\). Reversal interchanges the conventions.

We use the pointwise degree-two theorem [in Lean](../../../LeanCH/DATG/ParabolicAndPKER.lean#L2277). The [strong connectivity theorem](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean#L727) gives an **existential** backward conclusion under two degree floors. Its walk hypergraph differs from (2), and its quantifiers alone do not give the triple result below. Our new arguments are paper proofs. The [script](verify_astra_datg22.py) supplies independent finite checks.

## 2. Pointwise growth and exact minima

**Theorem 2.1 (equivalence with sharp constants).** For each \(q,b\), the following four minima are the same integer \(f(q,b)\).

* Minimize \(\tau_b(r)\) over sinkless \(q\)-free graphs and roots, with or without strong connectivity.
* Minimize \(|B_q^+(r)|\) over \(q\)-free graphs of minimum outdegree at least \(b\) and roots, with or without strong connectivity.

**Proof.** In a degree-\(b\) lower bound problem unit prices on \(H_r\) give a cover. Conversely choose an integral cover on actual heads with cost \(N\). Make \(b\) copies of the root and \(a_y\) independent copies of each priced head. For a copy of a center keep all projected arcs to copies of priced heads. From every copy of a head at distance \(q\) send to all root copies instead. The degrees are at least \(b\). Any walk from a root copy to a last-layer copy needs at least \(q\) steps before the first reset. Other cycles project to the old graph. Thus the new graph is \(q\)-free and its chosen root has at most \(N\) positive endpoints. In a terminal strong component containing a root copy use that root. A terminal component missing all root copies has order at most \(N\), so any vertex in it suffices. Restriction preserves the degree floor. This proves all equalities. The directed \(g\)-cycle with independent layers of size \(b\) and full joins gives the upper bound \(bq\). \(\square\)

The equality concerns minima over inputs. On a particular graph the unit cover need not be optimal.

**Theorem 2.2 (the triple bound).** For every \(q\ge3\) and \(1\le k\le q\), every vertex in a \(q\)-free graph of minimum outdegree at least three has at least \(3k\) positive endpoints through radius \(k\). Consequently
\[
 f(q,1)=q,\qquad f(q,2)=2q,\qquad f(q,3)=3q\quad(q\ge3)
\]
where the first two statements also hold for \(q=2\).

We give the details of the descent. It is useful to isolate the operation valid at arbitrary degree. A failure at horizon \(k\) is considered among all graphs with girth greater than or equal to \(1+\max(b,k)\). Trim each outgoing row to \(b\) choices. This preserves a failure. Let \(S_i\) be the exact distance layers, \(X_i=\bigcup_{1\le j\le i}S_j\), \(F=D[X_{k-1}]\), \(Z=S_k\), \(s=|Z|\), \(N=|X_k|\). No interior vertex hits the root.

**Lemma 2.3 (short horizons).** Suppose the cutoff is at least \(b\). Then \(|X_2|\ge2b\). At cutoff at least \(\max(3,b)\), \(|X_3|\ge3b\) for \(b=3\). Once Theorem 2.2 is proved, the three-step assertion holds for **all** \(b\).

**Proof.** It suffices to work after trimming. The first layer has size \(b\) and induces a DAG. Its sink sends to \(b\) distinct points of the second layer. For \(b\ge3\), write \(|S_2|=b+t\). If \(|X_3|<3b\), then \(0\le t\le b-1\), and the graph on \(X_2\) has minimum outdegree at least \(t+1\), with the first layer still of degree \(b\).

If \(t\ge2\), for \(b=3\) apply the two-step bound at degree three within this graph and add a vertex and its at least three predecessors, disjoint by girth. This requires order at least ten, larger than \(2b+t\). For general \(b\) after Theorem 2.2 the order is at least \(3q+1\) at cutoff \(q\ge b\), again impossible. If \(t=1\), minimum outdegree two and the extra degree in the first layer give a vertex with indegree at least three. Its positive \((q-1)\)-ball has size at least \(2(q-1)\) by the degree-two theorem, disjoint from the vertex and its predecessors. This forces \(2b+1\ge2q+2\).

If \(t=0\), all sinks of \(S_1\) send to all of \(S_2\). A sink of the acyclic \(S_2\) must send back to \(S_1\). For any such back arc \(y\to a\), a shortest path inside \(S_1\) from \(a\) to a sink must have length at least \(q-1\), by returning to \(y\). Thus \(q=b\), the path exhausts \(S_1\), and \(a\) is its unique source. All back arcs therefore enter \(a\). No skip on that path is possible, so \(a\) sends to at least \(b-1\) of the \(b\) vertices of \(S_2\). Each of them can reach \(a\) through \(S_2\) by following a path to a sink. A shortest return from \(a\) through that layer uses at most two layer vertices, since only one can be outside \(O(a)\). This is forbidden. Degrees one and two use a walk and the degree-two theorem. \(\square\)

**Lemma 2.4 (contraction into the first layer).** Fix \(b\ge3\). Suppose \(k>b\) is a least failing horizon in the class just defined, so the smaller-horizon bounds hold and \(N\le bk-1\). Then \(1\le s\le b-2\). More precisely, the following construction produces a nonempty deletable set \(P'\) for which
\[
                    N\ \ge\ b(k-1)+s+|P'| .                       \tag{3}
\]

**Proof.** The smaller-horizon bound gives \(s\le b-1\). If \(s=0\), the graph \(F\) has minimum outdegree \(b\). A vertex with at least \(b\) predecessors, together with them and its \((k-1)\)-ball in \(F\), requires \(bk+1\) points. Hence \(s\ge1\).

Each \(a\in S_1\) reaches at least \(b(k-1)\) points in \(X_k\setminus\{a\}\) in at most \(k-1\) steps. Such a path does not use the root or pass through \(Z\) before its end. At most \(b-2\) other labels are missed, including all its predecessors in \(F\). Peel first-layer vertices with no incoming arc from the remaining \(F\) until none qualifies. Denote the peeled set by \(U\). A vertex left in \(S_1\) misses all of \(U\), by reversing the peeling order. The last vertex could not itself be peeled since it would miss \(b-1\) others. Choose a source \(a\) in the DAG on \(S_1\setminus U\). Its predecessors \(P\) in \(F-U\) are nonempty, external to \(S_1\), and
\[
                        |U|+|P|\le b-2 .
\]
In particular \(P\) induces a DAG. Choose \(P'\subseteq P\) nonempty such that no remaining vertex of \(F-U-P'\) hits two members of \(\{a\}\cup P'\). A singleton source of \(P\) works, since a vertex hitting both that source and \(a\) would itself belong to \(P\).

Discard the old root. Delete \(P'\), redirecting every arc from \(F-U-P'\) into \(P'\) to \(a\). No duplicate or loop results, since \(a\) cannot hit a member of \(P\) by the digon exclusion. Give each peeled vertex \(b\) distinct successors in
\((S_2\setminus P')\cup(S_1\setminus U)\), possible by the two-step proof and the bound on \(|U|+|P|\). Give every \(z\in Z\) outgoing set \(S_1\). No unpeeled vertex of \(F\) sent to \(U\). All vertices now have at least \(b\) successors.

A cycle through \(Z\) takes at least \(k\) steps by the layer labels, since every arc away from \(Z\) increases the label by at most one. A cycle avoiding \(Z\) misses \(U\), and a simple such cycle uses at most one redirected arc because all enter \(a\). Expanding it costs at most one step, so it also has length at least \(k\). In this \((k-1)\)-free graph a vertex of \(Z\) cannot reach another vertex of \(Z\) within \(k-1\) steps. The smaller-horizon bound applies since \(k-1\ge b\). Thus \(N-|P'|-s\ge b(k-1)\), proving (3). \(\square\)

**Proof of Theorem 2.2.** The cases of demands one and two follow by walking and by the degree-two theorem, with sharpness from Theorem 2.1. For degree three take a least failing horizon if any. Lemma 2.3 gives \(k>3\). Lemma 2.4 forces \(s=1\), \(|P'|=1\), \(U=\varnothing\), and the graph after contraction has order at most \(3k-2\). Its \((k-2)\)-balls have at least \(3(k-2)\) points by minimality (the cutoff here is \(k-1\ge3\)). Each excludes its center and all predecessors. Consequently every indegree is at most three and the degree floor makes them all three. But each member of \(S_1\setminus\{a\}\) has at most one incoming arc from \(F\), by the missed-label bound before contraction, and at most one from \(Z\). No new arc enters it. This contradiction proves the assertion. \(\square\)

The contraction can decrease girth by one, as the finite models in §10 illustrate. When \(k=b\) one cannot assume the smaller-radius bound on the modified graph at cutoff \(b-1\). Also, contracting at several **different** heads may shorten a cycle more than once.

## 3. Exact functions, a finite sieve and smallest witnesses

**Proposition 3.1.** At the boundary cutoff,
\[
                       f(2,b)=2b-\lfloor(b-1)/2\rfloor .           \tag{4}
\]
After trimming, the \(b\) first neighbors contain a vertex of internal outdegree at most \(\lfloor(b-1)/2\rfloor\) by oriented edge counting. This proves the bound. For equality use a regular tournament on \(b\) labels if \(b\) is odd, or delete one point of the regular tournament on \(b+1\) labels otherwise. The odd tournament uses the first half of the nonzero cyclic increments. Join every tournament vertex to \(b-\lfloor(b-1)/2\rfloor\) common new heads, with the root sending to the tournament. Return the new heads to the root. Unit prices off the root suffice, and Theorem 2.1 gives the degree version. In particular the first triple failure costs five. The smallest strong graph realizing a strict triple failure here has **five vertices** (see the support bound below, or take the directed triangle with a common exit, root and reset).

For all \(b\ge3\), the smallest strong **degree** counterexample at cutoff two has order \(2b+2\). Indeed orientation gives \(n\ge2b+1\), with equality forcing a regular tournament. In that tournament a missed head would send to the root and all its \(b\) successors, impossible. To attain \(2b+2\) take \(r\), sets \(U,V\) of sizes \(b,b-1\), and two points \(W\). Send \(r\) to \(U\), \(V\) to \(W\cup\{r\}\), and \(W\) to \(\{r\}\cup U\), completely. Within \(U,V\) use the same nearly regular tournaments as above. Put \(t=\lfloor(b-1)/2\rfloor\). Vertex \(j\) of \(V\), numbered from zero, sends to the \(t-1\) consecutive points of \(U\) starting at \(j\bmod b\). Orient all remaining cross pairs from \(U\) to \(V\). At most \(t-1\) members of \(V\) hit each point of \(U\), so the degree floor on \(U\) is \(t+b-1-(t-1)=b\). On \(V\) it is \(3+\lfloor(b-2)/2\rfloor+t-1=b\). Every point of \(U\) sends to \(V\), and every point of \(V\) receives from \(U\). Hence the graph is strong and the two points in \(W\) are missed. This illustrates why minimum order and minimum ball size are different optimizations.

**A numerical lower bound at arbitrary demand.** In addition to (5) below one has
\[
   f(q,b)\ge\min\{N\ge q:\tbinom Nq\ge b^q\},\qquad
   \nu_r\ge(q!)^{1/q}.
\]
There are at least \(b^q\) walks of length \(q\) from the root under the degree floor. The \(q\) positive endpoints of any such walk are distinct. On their unordered set there is at most one possible path order, since it induces a DAG and a Hamilton path fixes its topological order. This proves the binomial estimate. Apply it to each multiple of a denominator attaining (2), and use \(\binom Nq\le N^q/q!\). Equivalently for a fractional cover \(a\) the sum over \(q\)-subsets of products of their prices is at least one, since extending any positive walk prefix of length below \(q\) multiplies its aggregate price by at least one. This argument needs no general order conjecture.

**Theorem 3.2 (all-input integer formula).** The following is one exact way to evaluate the sharp lower bound for every \(q,b\). It uses only bounded sums, binomial coefficients and zero tests. It is useful to distinguish this computational determination from a closed threshold law.

For each \(m\le bq\) take the ordered positive compositions \(h_1+\cdots+h_q=m\) with \(h_1=b\), \(h_{i+1}\le b h_i\). Put the labels \(1,\ldots,m\) consecutively at these heights, with height function \(h(x)\). A label below height \(q\) has slots
\[
           E_x=\{y\ne x:h(y)\le h(x)+1\}.
\]
The root, outside these labels, points to the first layer. The final layer has empty rows for now. Let \(\mathcal C\) be all cyclic permutations of distinct interior labels of lengths \(2,\ldots,q\) using allowed slots, taken once up to rotation. For \(L\subseteq\mathcal C\) let \(d_L(x)\) count distinct arcs out of \(x\) in the union. Define
\[
 \begin{aligned}
 P(h)&=\sum_{L\subseteq\mathcal C}(-1)^{|L|}
       \prod_{x:h(x)<q}\binom{|E_x|-d_L(x)}{b-d_L(x)},\\
 c_m&=\sum_{h}P(h),\qquad
 f(q,b)=\sum_{j=0}^{bq-1}\left[\sum_{m=1}^j c_m=0\right].
 \end{aligned}\tag{5}
\]
An impossible choice contributes zero. In particular, putting \(u_b=[\sum_{m<bq}c_m=0]\) (positive \(m\)), the last multiplicity in the initial universally valid range is
\[
 b_*(q)=\sum_{i=1}^{q}\prod_{b=1}^i u_b .
                                                                    \tag{6}
\]
The first failure is \(b_*+1\). The test for any individual higher multiplicity is \(u_b\), with no monotonicity assumption inside the range.

**Proof.** Inclusion-exclusion counts assignments of \(b\) distinct outgoing slots per interior row avoiding every short cycle. The labels need not be reached at their assigned times. From a successful assignment, supply \(b\) copies of the root and send the entire last layer to those copies. The height rule makes every reset safe. The positive ball at a root copy has at most \(m\) points.

Conversely take an attaining graph and trim to degree \(b\). Its last layer cannot be empty. Otherwise the positive ball is closed, since the root cannot be hit from the interior. Any vertex therein would have a strictly smaller positive ball. Actual distances give one of the compositions and a counted assignment. Nonnegative counts now prove (5). In a least assignment every label is reached, and each can reach the last layer, since otherwise there would be a smaller closed positive subproblem. Thus the completion at the minimum is strong of order \(f(q,b)+b\). Formula (6) follows from the failure for every \(b>q\) proved below. \(\square\)

**Smallest-order decoding.** There is also a finite formula for the smallest *strong graph admitting a bad cover*, as distinct from minimizing the cover cost or requiring a degree floor. For each \(q+2\le m<bq\) take all positive \(q\)-part compositions of \(m\), omitting the constraints on the first width and its ratios. Give each label an integer price in \([1,b]\), sorted within each layer, of total below \(bq\), with first-layer total at least \(b\). In (5) replace the binomial factor at \(x\) by
\[
       \sum_{Y\subseteq E_x\setminus D_L(x)}
          [\,a(Y)+a(D_L(x))\ge b\,],                              \tag{7}
\]
where \(D_L(x)\) is the set of forced heads of \(x\). Sum over prices and compositions. The first positive index plus one is the smallest strong order, with no witness if the list is empty. Decode rows successively by taking the first choice with positive remaining count, then send last-layer vertices to the root. Equivalently use the row recursion in `smallest_tau_order(q,b)` in the script, which returns the graph and prices.

Indeed, keep only the root and positive heads from any counterexample, capping prices at \(b\). Retain rows through depth \(q-1\) and remove inaccessible labels. A terminal component unable to reach depth \(q\) permits rerooting inside it, dropping at least the old root, with all its rows still covered. The new root's own price can be discarded since no center reaches it in one step. At smallest order these reductions are impossible. The first layer of cost \(<b\) has a nonempty earlier positive part with internal minimum degree at least one, since all earlier rows need \(b\). A cycle there needs at least \(q+1\) labels, and the last layer needs another. This proves the lower limit in (7), also for the number of positive heads of any failing cover after reduction. Conversely a smallest successful assignment cannot contain an unreachable label or a closed interior part by the same argument, so its reset is strong. In implementing (7) one can reduce every row to an inclusion-minimal choice. If exactly \(q+1\) labels precede a deficient layer, they induce a chordless cycle. Each successor costs at least the shortfall, and each row before the immediately preceding layer has a successor priced \(b\). This justifies the additional pruning in the script.

For the **degree** version of minimum strong counterexample order, it suffices to check orders through \(bq+b-1\) by (5). An explicit sieve uses labels \(0,\ldots,n-1\) with root 0, positive heights \(1,\ldots,q+1\) for the others and fewer than \(bq\) labels at heights through \(q\). Allow increases by at most one, omitting loops and forbidding arrivals at 0 from heights below \(q\). Count row subsets of size at least \(b\) by inclusion-exclusion over short cycles and nonempty proper subsets with no outgoing arc. A selected cycle forces its arcs, a selected cut forbids its outgoing arcs. A conflict contributes zero, otherwise a row with \(d\) forced and \(e\) free slots contributes \(\sum_{j\ge\max(0,b-d)}\binom ej\). Actual distances capped at \(q+1\) prove necessity. The height bound, cycle test and cut test prove sufficiency. First positive order and successive conditioning again decode a smallest graph.

### 3.1. A family with consecutive discounts

**Theorem 3.3.** Take \(m\ge1,\ d\ge0,\ qd<m\). Use a root followed by \(q\) layers of size \(m\), complete joins to the next layer, complete return from the last to the root, and steps \(1,\ldots,d\) cyclically within each layer. At the root put \(s_1=b\) and
\[
 s_{i+1}=b-\lfloor d s_i/m\rfloor .
 \qquad \tau_b=\sum_{i=1}^q s_i,\qquad
 \nu=\sum_{i=0}^{q-1}(q-i)(-d/m)^i .                               \tag{8}
\]
The graph is strong and \(q\)-free by projection around the layers and the internal step sums.

**Proof.** Actual layer costs \(z_i\) must satisfy \(z_1\ge b\) and \(m z_{i+1}+d z_i\ge mb\) by summing the row inequalities. The lower bound on \(z_{i+1}\) is nonincreasing and drops by at most one when \(z_i\) increases by one. Reduce \(z_1\) to \(b\), increasing \(z_2\) if necessary at no net cost. Repeat left to right, which cannot damage a later constraint. This proves optimality of the displayed totals in the scalar problem. At layer \(i\) give position \(j=0,\ldots,m-1\) the difference
\(\lfloor(j+1)s_i/m\rfloor-\lfloor j s_i/m\rfloor\).
Every cyclic interval of length \(d\) receives at least \(\lfloor d s_i/m\rfloor\) by telescoping. Uniform fractional prices solve the unfloored recurrence at demand one, yielding (8). Equivalently, if \(v_1=1,\ v_{i+1}=1-(d/m)v_i\), put packing mass \(v_q\) at the root and total \(v_{q-i}\) uniformly on layer \(i<q\). All capacities are tight. \(\square\)

With \(m=q+1,d=1\), every \(b>q\) fails already on the second layer, and subsequent totals are at most \(b\). One can also take \(m=b,\ d=\lfloor(b-1)/q\rfloor\), giving
\[
 f(q,b)\le qb-\lfloor q/2\rfloor\lfloor(b-1)/q\rfloor .             \tag{9}
\]
Indeed if \(e_i=b-s_i\), then \(e_{i+1}=d-\lceil d e_i/b\rceil\ge d-e_i\). A sparse alternative is the single rim of [Pillar 9, Theorem 9.4](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md#93-the-first-bad-denominator-can-be-arbitrarily-late). Use a chain of \(q-2\) steps to a vertex sending to all of a directed \(L\)-cycle, \(L\ge g\). Each cycle point also sends to a common exit, which may return directly to the root. The prefix costs \((q-2)b\). At exit price \(b-j\), the rim costs \(\max(b,Lj)\), giving \(\tau_b=qb-\lfloor b/L\rfloor\) by minimizing over integer \(0\le j\le b\). Fractionally \(\nu=q-1/L\). This realizes order \(2q+1\) when \(L=g\).

Thus \(b_*(2)=2,\ b_*(3)=3\), and \(\min(q,3)\le b_*(q)\le q\). In particular a conjecture that the single rim always minimizes the cost is false whenever (9) gives a larger discount than \(\lfloor b/(q+1)\rfloor\), for example \(b=q+1,\ q\ge4\).

## 4. Trace matrices and their obstructions

**Theorem 4.1 (denominators and minors).** A root is deficient if and only if there are equally many selected rows and columns of \(R=R_r\), giving a nonsingular \(H=R[I,J']\), such that
\[
 t=H^{-1}\mathbf1>0,\quad R[C_r,J']t\ge\mathbf1,\quad
 \mathbf1^\top t<q.                                                 \tag{10}
\]
Its least common denominator \(b\) divides \(|\det H|\) and satisfies \(u_b=0\). In particular \(b\ge4\) for \(q\ge3\), and \(b\ge3\) at the boundary \(q=2\). There are at least \(q+2\) selected columns and representatives contain a directed cycle within \(C_r\setminus\{r\}\).

**Proof.** At an optimal vertex of the cover LP, tight rows restricted to positive columns span the column dimension, or there is a two-sided feasible perturbation. Select a basis. Conversely (10) extends by zero to a cover. Cramer's rule gives the divisibility and multiplying by \(b\) forces \(\tau_b<bq\). The columns of \([H\mid-\mathbf1]\) have one dependence with primitive positive coefficients \((bt,b)\), a circuit in the represented linear matroid. On the root and positive heads with induced arcs, follow positive successors. A distance layer among the first \(q\) has price less than one. The preceding positive labels each have an internal successor, as their outgoing price is at least one and they cannot hit the root. This gives the claimed cycle. If there were only \(q+1\) positive labels they would be a chordless cycle and all would have to pay one. This proves the support assertion. \(\square\)

Consequently each of the following tests suffices at a root.

* Every nonsingular square submatrix has determinant of magnitude at most \(b_*(q)\). The explicit unconditional cutoff is \(\min(q,3)\). One can instead test just the feasible positive bases and exclude only denominators with \(u_b=0\). For example the exponent of the cokernel, the largest Smith factor, suffices in place of the determinant, since it clears every integral right hand side.
* The incidence matrix is balanced, meaning it has no odd-order square submatrix with exactly two ones in every row and column. Here we use the classical [balanced matrix covering theorem, Theorem 2.1](https://eprints.whiterose.ac.uk/id/eprint/74351/2/surveyFINAL.pdf), which gives an integral cover optimum after capping each price at one. Then the transversal walk gives \(\nu_r\ge q\). Indeed a walk taking \(q\) successive steps into a transversal cannot repeat. Total unimodularity also suffices directly by Cramer's rule.
* For \(q\ge3\), every center belongs to exactly three maximal traces and there exists a nonnegative vector \(\lambda\) on centers with \(R^\top\lambda=\mathbf1\). This includes any such incidence system having constant positive column sum. With \(c\) columns the all-ones integral triple cover gives \(c\ge3q\). Summing the equalities gives \(\lambda(V)=c/3\). More generally a feasible packing of mass \(c/3\) suffices whenever all rows have size three. Row regularity alone does not imply column balance.

At every root passing a test we obtain \(\nu_r\ge q\). If all roots pass, choose a maximum-weight root and use §5, proving weighted (and therefore ordinary) CH. For a **weighted CH** conclusion alone the determinant bound three works also for \(q=2\) by (1), despite the failure of the rooted conclusion there.

There is a ceiling on a criterion using the largest minor alone. The single rim at \(L=g\) has a block identity for the prefix and, up to permutations, the block
\(\left(\begin{smallmatrix}\mathbf1^\top&0\\I_L&\mathbf1\end{smallmatrix}\right)\).
Its determinant has magnitude \(L\), and all smaller minors have magnitude at most \(L\). Indeed without the top row or the last column they have magnitude at most one, and expansion on the top row gives at most \(L\) such terms. Thus the best universal **rooted** determinant cutoff lies between \(b_*(q)\) and \(q\), with equality of the bounds for \(q=2,3\).

### 4.1. Exact signed test in center degree at most three

Here is a characterization by row and column deletion with an explicit extension check. A bare submatrix forbidden independently of the remaining rows would be inappropriate. Adding disjoint singleton requirements can raise the optimum without destroying any submatrix.

Start with any set \(J'\) of columns and any list of rows declared tight after restriction to \(J'\). Reject empty tight rows. A singleton pins its variable at one. Each pair imposes \(t_i+t_j=1\). On the graph of these pairs propagate a parameter and its complement. A pin fixes the component, and an odd cycle fixes it at \(1/2\). Reject inconsistent or nonpositive assignments. Each unpinned bipartite component, including an isolated variable, has one free coordinate \(z_j\). Write its entries as \(z_j,1-z_j\), in either consistent coloring. Substitute into every tight triple, to obtain
\[
                Kz=h/2,\qquad K\text{ integral},\quad
                \|K_{i,*}\|_1\le3,\quad h\text{ integral}.          \tag{11}
\]
Choose as many independent triple equations as free components. If this is impossible discard the list. Solve that square system \(K_0\) (empty determinant one), and check all tight equations, strict positivity, all omitted covering inequalities, and total price \(<q\). These are **exactly** the forbidden configurations in this rank. At an extreme cover the remaining triple equations must have full column rank by the perturbation argument. Conversely any accepted list gives a cover in (10), taking a basis of its tight equations. The denominator divides \(2|\det K_0|\), and for an integral chosen right side divides \(\operatorname{lcm}(e,|\det K_0|)\), where \(e=2\) if any component is fixed at one half and \(e=1\) otherwise. There is no hidden lifting condition besides testing the deleted rows.

**Corollary 4.2.** It suffices that every such reduced system has a unimodular basis whenever full rank. More generally for integral right sides allow a basis of determinant magnitude two, or magnitude three when \(q\ge3\) and \(e=1\). For nonintegral right sides the unimodular basis still suffices. The qualification on three is necessary for this denominator argument. A triangle of pair equations alongside the independent block \(J_4-I_4\) gives reduced determinant magnitude three and integral right side, but full denominator six. The unimodular case allows arbitrary odd pair components. One check for total unimodularity of \(K\) is that, after signing rows, each column has at most two nonzeros, all units and opposite if both present. Indeed expand a square determinant on a column of size at most one, or use the all-ones left null vector if every column has two. This is the directed incidence case of the regular matroid test. No assumption that a general triple system is a matching or a regular matroid is required.

**Why the degree-three test needs information beyond row size.** For each \(h\ge1\) take variables \(x_i,z_i,y_i\) and rows
\[
 x_i+y_i,\quad z_i+y_i,\quad x_1+z_1,\quad
 y_{i-1}+x_i+z_i\ (2\le i\le h)
\]
where the first two rows run through all \(i\), and every row must be at least one. The unique optimum has \(x_i=z_i=2^{-i},\ y_i=1-2^{-i}\). In fact take dual prices \(a_i\) on the last type (including \(x_1+z_1\) for \(i=1\)) and \(1-a_i\) on each pair, with \(a_{h+1}=0,\ a_i=(1+a_{i+1})/2\). All prices are strictly positive and all column loads one. Equality forces all rows tight and the indicated unique solution. Eliminating the two pair pivots at each stage leaves a triangular matrix with diagonal two, hence determinant magnitude \(2^h\).

These are actual maximal traces. Use a \(q-2\) step chain, send its end to one point for each row above, send those points to their column labels, and send the labels back to the root. All cycles have length \(g\). Column supports are incomparable (the pair rows distinguish the two copies and the third row of each stage distinguishes them from \(y_i\)). The prefix contributes \(q-1\) singleton trace constraints. Every center belongs to at most three maximal traces and the large denominator survives. This graph passes the rooted test at the designated root. Thus rank alone cannot bound optimal denominators. The rank-three packing question survives this example.

### 4.2. Two further sufficient tests

The following forms need only a subfamily of candidate centers. Neither requires a size bound on a trace.

**Linear matroid parity.** Give each candidate \(x\) two independent rational vectors \(u_x,v_x\) in a common space so that the planes of any two candidates sharing a trace meet in a nonzero vector. It suffices that for some rational scalars \(t_x\)
\[
                \operatorname{rank}\sum_x t_x
                     (u_x v_x^\top-v_x u_x^\top)\ \ge 2q .
\]
Indeed a skew form of rank at least \(2q\) has nonzero \(q\)-th exterior power by reducing to independent alternating pairs. On expanding the corresponding bivector power, a nonzero term uses \(q\) distinct pairs with all \(2q\) vectors independent. No two selected centers share a head. Conversely any such set of independent pairs gives rank \(2q\) by setting its coefficients to one and the rest to zero. This is a linear matroid parity certificate. In the pair-incidence model assign coordinate vectors for the two traces (a private coordinate for a missing second trace). Higher degrees are allowed when several common lines fit into the same plane.

**Fractional Helly for intervals.** Assign a nonempty closed bounded interval to each of \(N\ge q\) candidate centers, such that intersecting intervals imply disjoint outgoing rows. If the number of intersecting unordered pairs exceeds
\[
                        \sum_{i=1}^{N}\min(q-2,N-i),
\]
then \(q\) rows can be packed integrally. Sort by increasing right endpoint, breaking ties arbitrarily. Every later neighbor contains the earlier interval's right endpoint. Without a common point of \(q\) intervals there are therefore at most \(\min(q-2,N-i)\) later neighbors at position \(i\). The count is sharp for the interval statement by taking \([i,i+q-2]\). The test depends on having such an interval representation.

## 5. From selected roots to a global law

For a weight \(w\ge0\), one feasible row \(\ell\) of positive mass \(c\) at \(r\) suffices if
\[
                 \ell^\top w+q\, w(H_r)\le c W.                   \tag{12}
\]
Indeed the left side majorizes \(\ell^\top Mw\). At mass \(q\) it suffices that the mean center weight under \(\ell/q\) is at most \(w_r+w(V\setminus(H_r\cup\{r\}))\). In particular one good maximum-weight root suffices for this law. At arbitrary mass the cruder condition \(c(W-\max_{C_r}w)\ge q w(H_r)\) also works. The choice of root may depend on \(w\).

**Theorem 5.1 (variable row masses).** Choose any feasible rooted rows of (2), forming \(L\). Each of the following implies weighted CH.

1. There is a probability \(p\) with \(p^\top L\ge q p^\top\). For a fixed \(L\) this is equivalent to \(\rho(L)\ge q\).
2. All row masses \(c_r\) are positive and a stationary law \(\pi\) of \(K_{rx}=L_{rx}/c_r\) satisfies \(\prod_r c_r^{\pi_r}\ge q\). In particular one can take optimal rows and test this geometric mean of the \(\nu_r\).

**Proof.** Multiply the first inequality by \(A\) and use \(LA\le J-I\). Perron–Frobenius gives the reverse spectral implication by a left eigenvector, while iteration and the spectral radius formula give the forward one. For a stationary \(K\)-chain,
\[
 \pi^\top L^t\mathbf1=\mathbb E_\pi\prod_{i=0}^{t-1}c_{X_i}
            \ge \exp(t\sum_r\pi_r\log c_r).
\]
Use the spectral radius formula again. \(\square\)

Existence in part 1 is one LP. Replace \(p_r L_{rx}\) by nonnegative variables supported on \(x\in C_r\), impose each trace capacity \(p_r\), impose column lower bounds \(q p_x\) and normalize \(p\). Rows with \(p_r=0\) vanish by sinklessness. Equivalently the convex hull of the vectors \(\ell-qe_r\) meets the nonnegative orthant, since rows at the same root can be averaged. Strict separation gives the exact alternative, a vector \(f\ge0\) with \(\ell^\top f<q f_r\) at every root and for every feasible row. In fact \(f>0\) by taking zero rows. An arithmetic mean of the masses is only a necessary scalar consequence of the column bounds for that law. We make no claim of sufficiency of an arithmetic mean alone.

**Strict extension of the closed-support test.** In the single-rim example of §3.1 with \(L=g\), replace the return from the exit \(u\) by \(K=q^5\) branches \(u\to a_i\to b_i\to r\). Fix a rim point \(y\). The following rows choose unit masses on the indicated centers. All prefix vertices including \(r\) choose \(y\), all rim vertices choose \(u\), the exit chooses every \(a_i\), each \(a_i\) chooses \(b_i\), and each \(b_i\) chooses \(r\). The choices are eligible and the \(a_i\) have private heads. On \(r,y,u,a_i,b_i\) respectively use unnormalized left weights \(1,q^{-1},q^{-2},q^{-3},q^{-4}\) per vertex, zero elsewhere. This is a left eigenvector of eigenvalue \(q\). The normalized transition has a stationary law assigning total \(1/5\) to each of these five classes, giving geometric mean \(K^{1/5}=q\).

No nonempty subset can supply mass \(q\) at all its roots using only its own centers, as in [Pillar 4, Theorem 4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#4-packing-outgoing-rows-in-balls). First remove \(r\) by its strict fractional cover. Then remove the \(b_i\), the \(a_i\), and \(u\) in that order. Each sees at most itself and the \(q-2\) nonroot prefix vertices among remaining centers, since the rim is at distance \(q-1\) from \(r\). Next each rim root has at most one unit on all rim centers because they share \(u\), plus at most \(q-2\) other units. The remaining prefix has fewer than \(q\) members. Thus the variable masses have a genuine effect.

## 6. The four predicates on strong prime graphs

Use the following labels to avoid confusing an inverse with a packing matrix.
\[
\begin{array}{ll}
 P_1& \forall r,\ \nu_r\ge q,\\
 P_2& \exists r,\ \nu_r\ge q,\\
 P_3& \exists L\ge0,\ L\mathbf1=q\mathbf1,\ LA\le J-I,\\
 P_4& \exists p\in\Delta_V,\ M^\top p\le\mathbf1 .
\end{array}
\]
A module has identical external arrivals and exits for all its members. Prime means there is no proper module with at least two members. We work here with nontrivial strong graphs. If the isolated singleton is allowed, its zero outgoing row gives unbounded packing and all four tests pass.

**Theorem 6.1.** The unconditional arrows are \(P_1\Rightarrow P_2\), \(P_1\Rightarrow P_3\Rightarrow P_4\) and their consequences. The table gives strong prime witnesses at every cutoff for every separation among these arrows and for the incomparability of \(P_2,P_3\). The only remaining nontrivial implication, \(P_2\Rightarrow P_4\), is equivalent at each fixed cutoff to universal CH.

| Graph | \(P_1\) | \(P_2\) | \(P_3\) | \(P_4\) |
|---|---|---|---|---|
| Directed \(C_g\) | yes | yes | yes | yes |
| Markers, \(m=g\) | no | no | no | yes |
| Markers, \(m=g+2\) | no | no | yes | yes |
| Chain, \(m=g\) | no | yes | no | yes |
| Chain, \(m=g+2\) | no | yes | yes | yes |

**Proof of the arrows and table.** Stack scaled rooted packings for the arrow to \(P_3\). The omitted root column is zero by girth. Use any stationary law of \(L/q\) for the arrow from \(P_3\). A directed cycle is prime since a proper block with a predecessor outside cannot have two members. It supplies \(q\) disjoint successive rows.

Start with \(m\) blocks \(B_i\) indexed cyclically, each a directed \(g\)-cycle, adding complete joins \(B_i\to B_{i+1}\). Projection and step counts give freeness. These constructions extend [Pillar 4, (18)](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#43-equality-and-two-strict-separations) and the prime marker obstruction of [Pillar 6, §6.3](../astra_datg6_first_return_cohomology_and_positive_cocycles_allq/report.md#63-a-strong-prime-barrier-to-every-packing-8). Write \(O_0\) for old outgoing sets.

* **Markers.** Designate \(r_i\in B_i\). Add \(p_i\) with only arrival \(r_{i-1}\to p_i\), and \(O(p_i)=O_0(r_i)\). Mapping each marker to its designation preserves all arcs.
* **Chain.** Choose one omission \(t_i\) per block, \(y=t_0\), \(x\in B_1\setminus\{t_1\}\). Add \(y\to u_1\to\cdots\to u_{q-1}=z\). Every earlier \(u_j\) also sends to \(x\). The last point \(z\) sends to every old point except the omissions. A cycle leaving early must return from \(x\) to \(y\), requiring at least \(m-1\) old steps. Leaving at \(z\) already costs \(q\) steps from \(y\), and \(y\) is omitted. Thus no short cycle occurs.

Both extensions are strong. Uniform mass on the \(mg\) old rows gives \(P_4\), since old columns cost \((1+q(g+1))/(mg)=g/m\), and a new column receives at most one old arc.

At any old or marker root of block index \(i\) in the marker construction, price the old heads in \(B_{i+1}\) at \(1/g\) each and those in \(B_{i+2},\ldots,B_{i+q}\) at \(1/(g+1)\) each. Every possible center has index \(i,\ldots,i+q-1\), and its row contains the necessary old heads, so
\[
                 \nu_r\le 1+(q-1)g/(g+1)<q.                       \tag{13}
\]
Thus the maximum over all roots is strictly below the cutoff. In the chain construction the same proof works at \(x\) since \(y\) is too far to reach a chain vertex in the center ball. At \(z\), take \(1/g\) on each nonomitted old vertex of any \(g\) blocks. These centers are eligible, their mass is \(q\), and each old head sees at most \(g-1\) selected incoming tails from the preceding block and one internal tail. New heads see at most one. This proves the two claims about \(P_2\).

For \(m=g\), a row excluding the old head \(x\in B_1\) (choose any such head for markers) can use only tails avoiding \(x\). Use the prices from (13) for index 1. Every old tail avoiding \(x\) is covered, since none is in \(B_0\), and the same holds by projection for markers. All chain tails hit \(x\). The price is below \(q\), ruling out this row of \(P_3\). For \(m=g+2\), to exclude any old or marker head of index \(i\), distribute \(q\) uniformly on all old tails except blocks \(i-1,i\). For a chain head use \(i=0\). The excluded load is zero, and all loads are at most \(q(g+1)/((m-2)g)<1\).

For primality, the old part of a module is empty, a singleton, one block or the entire old graph. Indeed indices of a multiblock module form a module of the outer cycle, and an omitted old point would then distinguish its preceding and following blocks. Within a single block use primality of the inner cycle. All old vertices force all markers by asymmetric arrivals, or the whole chain successively. An entire block \(B_i\) forces \(p_{i+1}\) in the first construction, which sends to \(B_{i+2}\) unlike \(B_i\). In the second it forces \(z\), which hits points in the previous block unlike \(B_i\). For a single old point grouped with a marker, their old outgoing profiles outside the point would have to coincide. Equal sizes force full coincidence, identifying the designated point, which is distinguished by a nondesignated predecessor-block point. For the chain the old outdegrees off a single old point have incompatible sizes \(g+1\) versus at most one or at least \(mg-m-1>g+1\). Distinct markers have distinct old profiles, and the predecessor of the earliest of several chain points distinguishes it from the others. This proves primality. \(\square\)

### 6.1. Why even almost all good roots would be a full reduction

**Theorem 6.2.** Fix any \(\eta<1\). If weighted CH fails at this cutoff, there is a strong prime failure with a proportion greater than \(\eta\) of roots admitting **integral** packings of size \(q\).

**Proof.** Choose a minimum-order failure \(D\) with law \(w>0\) of mass one and minimum score \(1+\epsilon\), \(\epsilon>0\). It is strong and prime by the proof of §7 below. Use the outer interval \(Q\) of order \(m=qd+1\), steps \(1,\ldots,d\). Substitute \(D\) at 0, leaving the other positions single. With \(M_Q=I+qA_Q\) solve
\[
       M_Q h=\mathbf1-m e_0,\qquad a=\mathbf1+\delta h .
\]
The determinant is one modulo \(q\), and column sums are \(m\), hence \(\sum h_i=0\). Split mass \(a_0\) as \(a_0 w\). For sufficiently small positive \(\delta\), all masses are positive, the total is \(m\), singleton surpluses are \(\delta\), and inner surpluses are at least \(a_0\epsilon-(m-1)\delta>0\).

For an inner arc \(u\to v\) add one zero-weight point \(z\) with sole arrival from \(u\) and outgoing set \(\{v\}\cup O_{\rm old}(v)\). Its score exceeds \(v\)'s by \((q-1)a_0w_v\). A short cycle through it can replace \(z\) by \(v\), or shortcut \(u,z,v\) to \(u,v\). Thus freeness and strong connectivity hold.

The outer interval is prime. For a pair in a module write it as \(i,i+s\) with \(1\le s\le\lfloor m/2\rfloor\). The point \(i-d\) hits just the first of them because \(s+d<m\). It must be included, and iteration with displacement \(d\) gives the whole cycle since \(\gcd(d,m)=1\). As above the old part of a nontrivial module can only be the inner block, all old vertices, or a singleton paired with \(z\). The inner block forces \(z\) by the sole arrival, but an outer predecessor of 0 distinguishes it from that block. All old points force \(z\) too. The same predecessor distinguishes an inner singleton from \(z\). An outer singleton missing the inner block differs from \(z\) on \(v\). A predecessor singleton has only \(d-1\) exterior successors whereas \(z\) has \(d\), all different from the singleton. This proves primality.

At every singleton \(r\) for which \(r+jd\) for \(0\le j<q\) avoids 0, these \(q\) tails are eligible via the indicated step-\(d\) path and have disjoint outgoing rows. Duplicating the head 0 preserves disjointness. There are \(m-q\) such roots among \(m+|D|\) points. Let \(d\) grow. \(\square\)

The construction depends on the existence of a failure. In particular \(P_2\Rightarrow P_4\) is true at cutoff two, and a general proof of it would settle (1) at every cutoff.

### 6.2. Simultaneous failure at every root in both directions

**Theorem 6.3.** There are strong prime vertex-transitive \(q\)-free graphs with both open neighborhood families antichains, positive constant equalizers, and
\[
       \max_r\nu_r(D)<q,\qquad \max_r\nu_r(D^{\rm rev})<q.
\]
They can have \(P_3\) true or false. In the false case **no** head admits even one unanchored mass-\(q\) row avoiding it. Both graphs satisfy strict weighted CH for every nonzero weight.

**Construction.** Put \(d=4q,\ L=qd+1\), and \(m\in\{g,g+2\}\). On \(\mathbb Z_m\times\mathbb Z_L\) use internal steps \((0,j)\), \(1\le j\le d\), and forward steps \((1,j)\) for **all nonzero** residues \(j\bmod L\). Thus each join omits a perfect matching. There is no short cycle by the two step sums. Internal step one and cross arcs give strong connectivity. Translations act transitively, and negation is an isomorphism to the reverse graph. The common degree is \(D_0=L+d-1\). Rows are distinct by their two block indices and their single missing forward label, and equal sizes give the antichains on both sides. Uniform probabilities are equalizers at
\[
                 v=\frac{1+qD_0}{mL}<1,
\]
since \(gL-(1+qD_0)=q\). Thus the global inequality has strict slack.

To see primality, any module meeting two different blocks must contain two points of a single block. Indeed choose one of the two occupied blocks whose predecessor block is different from the other occupied block. All but one point of that predecessor block hit a given member of the chosen block and miss the other member. Two different labels in any one block force their two matching labels in the next block, since those split the pair. This propagates to every block. Any point still outside the module hits at least one member of the next block and none of the previous one, a contradiction.

**Prices.** Fix a root \(x\) in block 0. Give block 1 price \(1/(L-1)\) per point and blocks \(2,\ldots,q\) price \(1/D_0\) per point. The other prices vanish. Centers have block indices \(0,\ldots,q-1\), and all rows there cost at least one. The total
\[
       \frac{L}{L-1}+(q-1)\frac{L}{D_0}<q
\]
since \(1/(qd)<(q-1)(d-1)/D_0\). This proves both rooted claims. When \(m=g+2\), spread mass \(q\) uniformly over all blocks except \(0,m-1\). It avoids \(x\), and \(qD_0<(m-2)L\) bounds every load. Translate for \(P_3\).

When \(m=g\), write \(\alpha=1/(2q)\) and \(\beta=(1-\alpha/q)/(L-1)\). Give block 0 total \(\alpha\) uniformly **off** \(x\), and every point of blocks \(1,\ldots,q-1\) price \(\beta\). Exactly one tail \(t\) in block \(q\) avoids \(x\), namely its matching label. Give its \(d\) internal successors total \(1-\alpha\) uniformly, with remaining prices zero. All eligible tails cost at least one.

* At \(t\) this is equality. An eligible block-0 tail sees \(d\alpha/(L-1)+(L-1)\beta=1\).
* At an index \(1,\ldots,q-2\) the cost is \(D_0\beta=(1+1/q)(1-\alpha/q)\ge1\).
* At block \(q-1\) the cost is at least \(d\beta+(1-1/d)(1-\alpha)\). Indeed \(d\beta=(1-\alpha/q)/q\ge 7/(8q)\), whereas \(\alpha+(1-\alpha)/d\le3/(4q)\).

The total price is \(1+(q-1)L\beta<q\) since \(L\beta=(1+1/(4q^2))(1-1/(2q^2))<1\). This disproves unanchored feasibility at \(x\), hence everywhere in either direction. \(\square\)

This example distinguishes the sign of \(v-1\) from the mere coexistence of positive equalizers and local deficiencies. In particular, the implication from high weight in a strict equalizer failure to a bad root has no converse of that kind.


## 7. The geometry of a hypothetical minimum failure

Choose a failure of smallest order among **all** \(q\)-free graphs at the fixed cutoff, then with fewest arcs at that order. In this section only the explicitly marked deletion bounds need the latter choice. Set
\[
 B=M-J,\quad T=B^{-1},\quad \epsilon=(\mathbf1^\top T\mathbf1)^{-1},
 \quad \Pi=\epsilon T,\quad w=\Pi\mathbf1,\quad p=\Pi^\top\mathbf1 .
\]

**Proposition 7.1 (the inverse and antichains).** These definitions are valid, \(T\ge0\) and \(T_{ij}>0\) for \(i\ne j\). Both margins are strictly positive probabilities and
\[
                Mw=M^\top p=(1+\epsilon)\mathbf1 .                \tag{14}
\]
The failure is strong, prime, and both open neighborhood families are antichains. Every safe supergraph on the same vertices has these properties too.

**Proof.** We detail the reductions from [Pillar 4, §§8–9](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#8-two-reductions-at-exact-order) to specify their minimality hypotheses. A strict witness has full support by restriction. A proper terminal strong component would inherit strictness. If \(Bz\ge0\) with a negative coordinate of \(z\), follow a positive strict witness along \(z\) to its first zero coordinate, contradicting full support. Apply this to both signs of a kernel vector, then to each inverse column. Off-diagonal positivity follows from
\(\operatorname{adj}B\equiv(1-n)I+J\pmod q\), by evaluating cofactors of \(I-J\). Nonzero rows and columns give positive margins and (14). Pairing the two equalizers fixes the game value at \(v=1+\epsilon\). The reverse graph also fails and is of minimum order.

A proper nonsingleton set \(U\) with no walk of length at most \(q\) leaving and returning to it is impossible. Collapsing it, dropping internal loops, gives a smaller \(q\)-free quotient, since any short simple quotient cycle at the collapsed point lifts to such an excursion. The quotient and \(D[U]\) both pass. Give the quotient point the block mass. If it is the winning row, take a winning row inside \(U\) and add the cost of the exterior joins. Otherwise the winning exterior row itself suffices. A module has this no-excursion property, since one could change the first tail to the last head and close the excursion.

If \(O(x)\subseteq O(y)\) for \(x\ne y\), then \(x\not\to y\). Insert \(y\to x\) if absent. A path \(x\leadsto y\) of length at most \(q-1\) could already have been closed by changing its first tail. So insertion is safe and the new graph still fails at minimum order. Its positive equalizer gives a strictly greater score at \(y\) than at \(x\), impossible. Apply the argument in reverse for incoming sets. Safe supergraphs inherit strictness by monotonicity and have the same minimal order. \(\square\)

**Theorem 7.2 (no diameter slack).** For every pair \(x\ne y\) with \(x\not\to y\), some \(z\in O(x)\setminus O(y)\) satisfies \(d(z,y)\le q-1\). Consequently
\[
       \operatorname{diam}D=q,\qquad \operatorname{girth}D=q+1,
       \qquad d(y,x)=q\quad(x\to y).                              \tag{15}
\]
In particular \(H_r=V\setminus\{r\}\) and \(C_r=V\setminus\{z:d(r,z)=q\}\). The reverse conclusions hold, with no saturation assumption.

**Proof.** Otherwise insert all the missing arcs from \(y\) to \(O(x)\) at once. A simple cycle uses at most one of them, so this is safe. The resulting inclusion contradicts Proposition 7.1. This gives diameter at most \(q\). Every arc needs a return of length at least \(q\), giving all equalities. \(\square\)

**Cut and connectivity consequences.** Let \(U,W\) partition the vertices into two nonempty sets. Every \((u,v)\in U\times W\) belongs to at least one of the sets
\[
 D_{ij}=\{(u,v):d(u,i)+d(j,v)\le q-1\},\qquad i\in U,\ j\in W,\ i\to j .
\]
Take a crossing on a shortest path. Thus the cut size is at least \(\lceil |U||W|/\max |D_{ij}|\rceil\). If \(i\to j\) is the sole exit, put \(a=\max_{u\in U}d(u,i)\), \(b=\max_{v\in W}d(j,v)\). Then \(a+1+b\le q\). Each crossing back \(v\to u\) gives \(d(j,v)+1+d(u,i)\ge q\), by the distance from \(j\) to \(i\). Thus equality holds, and **every** return crossing joins both extremal levels. Whether such cuts can be excluded remains open.

For every \(t\ge0\) with \(a=Tt>0\), and every proper \(S\) of size at least two, one has
\[
          a(S)+q a(O(S)\setminus S)>a(V)+\min_{i\in S}t_i .       \tag{16}
\]
Indeed if it failed, every score on \(D[S]\) would be at least \(a(S)\). A strict row \(i\) permits strictification. For the internal matrix \(M_S\), let \(z=M_S^{-\top}\mathbf1\). Each coordinate is nonzero since both determinant and the relevant adjugate sums are one modulo \(q\). Add a small positive multiple of \(M_S^{-1}(\mathbf1-(\mathbf1^\top z/z_i)e_i)\) to the inner weights. This preserves the mass and makes all rows strict. If all rows were equal, positivity forces every member of \(S\) to hit the entire external boundary, making an excursion impossible as in Proposition 7.1. This proves (16) and its transpose. In particular a cut with \(2\le |S|<n\) needs more than \((w(V\setminus S)+\epsilon)/(q\max_{O(S)\setminus S}w)\) distinct exit heads. The reverse version bounds exit tails when the complement is nonsingleton.

### 7.1. An order bound from a shortest cycle

**Theorem 7.3.** Every smallest-order failure satisfies
\[
                        n\ge g+\lceil 2g/3\rceil .                 \tag{17}
\]
In either direction there are at most \(q-1\) degree-one vertices. Degree one at the tail of an arc is equivalent to indegree one at its head. If either minimum degree is at least \(d\in\{1,2,3\}\), then \(n\ge qd+1\) as well.

**Proof.** The private-arc equivalence follows from the two antichains. The corresponding singleton rows are disjoint from each other and from any other row. Any \(g\) pairwise disjoint outgoing rows give a dual by taking their uniform law. If every row is private the strong graph is a cycle and passes. This proves the degree-one count, and the last assertion follows from §2 and exclusion of \(q=2\).

For (17) assume \(q\ge3\). Fix a shortest cycle \(C\), indexed modulo \(g\), and write \(X=V\setminus C\), \(k=|X|<2g/3\). The cycle is chordless and \(X\) is acyclic. It is nonempty since the cycle alone passes. Let \(S\) be the cycle indices sending to \(X\). Exactly \(S+1\) receive from \(X\) by the private-arc equivalence.

For each path \(i\to X\to\cdots\to X\to j+1\) with \(s\ge1\) internal vertices, record the transition \(i\to j\). Its clockwise advance \([j-i]_g\) in \(\{0,\ldots,g-1\}\) is at most \(s\), by closing on \(C\), including the case \(j+1=i\). Keep only positive advances. Every index of \(S\) has an outgoing and an incoming transition. Indeed extend into \(X\) to a sink there. It has at least two exits to \(C\), since a sole target already has a cycle predecessor. At least one exit gives positive advance. Reverse the argument through a source for incoming transitions.

Here are details of the path-intersection argument. Two transition paths meeting in \(X\) can exchange suffixes there. Both new paths exist as simple paths internally, since \(X\) is acyclic. On a simple cyclic list of transitions this splits the list into two shorter cyclic lists. A singleton list may be a zero advance, but every list of length at least two still has distinct consecutive indices and positive advances. Every cyclic list of positive advances has sum at least \(g\), so its paths cannot all be disjoint in \(X\).

A shortest directed cycle of transitions must therefore have length two. For such a reciprocal pair the two paths share at least \(g-k\) vertices of \(X\), since their advances sum to \(g\). There cannot be two distinct reciprocal pairs. Their shared-vertex sets would intersect since \(2(g-k)>k\). At a common vertex at least three distinct cycle indices can all reach each other's successors through \(X\). Among three indices some cyclic gap is at most \(g/3\), so the opposite advance is at least \(2g/3>k\), impossible.

If there is a longer simple cycle take a shortest one of length at least three. The splitting argument forces a triangle, since otherwise it gives a shorter cycle of length at least three or two distinct reciprocal pairs. In this triangle let the intersecting paths represent \(i\to z,\ z\to j\). Their exchange gives \(i\to j\), so \(i,j\) are the reciprocal pair. The third path \(j\to i\) meets neither of the first two, since another exchange would give a different reciprocal pair. For the advances \(a\) of the third and \(b,c\) of the other paths,
\[
         k\ge a+\max(b,c)\ge(g+a)/2\ge g-k/2>k,
\]
using \(g-a\le k\) from the reciprocal transition. This excludes longer cycles. Since every index has positive in- and outdegree, each lies between cyclic strong components. There is just one such component, with exactly the reciprocal pair (every vertex in a nontrivial strong component lies on a simple cycle). Thus \(S=\{i,j\}\).

Any source in \(X\) receives from both \(i,j\) by the private-arc equivalence. It cannot send to \(C\), since one of the two advances to that exit would be positive, hence at least \(g-k\ge2\), through just one vertex. A sink of \(X\) sends to \(i+1,j+1\). A source and a sink therefore have disjoint rows, also disjoint from the \(g-2\) private rows on \(C\). Their uniform law gives the contradiction. \(\square\)

## 8. Forward and reverse circuits in a common matrix

Let \(\ell\) be any optimal forward packing at \(r\), and \(k\) any optimal reverse packing at \(s\). Let their masses be \(\nu,\mu\), deficits \(\Delta=q-\nu,\ \Gamma=q-\mu\), and unused capacities
\[
                  D=\mathbf1-A^\top\ell\ge e_r,\qquad
                  E=\mathbf1-Ak\ge e_s .
\]
The letters \(D,E\) in this section denote vectors. Choose optimal basic covers in both directions, with positive head sets \(J_r,J'_s\) and tight rows \(I_r,I'_s\). Complementary slackness says \(D|_{J_r}=0,\ E|_{J'_s}=0\). Positive packing rows are tight for the associated full cover. These statements follow by expanding the zero duality gap into nonnegative terms. They apply to **every pairing** of optima. A chosen independent row basis need not contain every tight row.

**Theorem 8.1 (exact coupling).** With \(\Pi,w,p,\epsilon\) as in §7,
\[
\begin{aligned}
 q\Pi^\top D&=\Delta p+\Pi^\top\ell-\epsilon\ell,\qquad
 q\Pi E=\Gamma w+\Pi k-\epsilon k,\\
 \Delta&=\epsilon\nu+q D^\top w-\ell^\top w,\qquad
 \Gamma=\epsilon\mu+q p^\top E-p^\top k .
\end{aligned}\tag{18}
\]
\[
\begin{aligned}
 q^2D^\top\Pi E+\epsilon\big(\Delta\mu+\Gamma\nu+\ell^\top k+
                       \nu\mu-q\ell^\top Ak\big)
     &=\Delta\Gamma+\Delta p^\top k+\Gamma\ell^\top w+\ell^\top\Pi k .
\end{aligned}\tag{19}
\]
In particular the right hand side of (19) is at least
\[
       q^2\Pi_{rs}+\epsilon\big(\max(\Delta\mu,\Gamma\nu)+\ell^\top k\big).
\]

**Proof.** Expand \(qD=\Delta\mathbf1+\ell-B^\top\ell\) and \(qE=\Gamma\mathbf1+k-Bk\), using \(B\Pi=\Pi B=\epsilon I\). This gives the first line, whose coordinate sums give the second. Multiplying the two expansions across \(\Pi\) gives the scalar identity, using \(\ell^\top Bk=\ell^\top k+q\ell^\top Ak-\nu\mu\). The inequality follows from \(\ell^\top Ak\le\min(\mu,\nu)\). \(\square\)

Thus (19) couples the active faces of the two trace LPs, with the term \(D^\top\Pi E\) supported off the two positive column sets. There is no assertion that the selected circuit bases are canonical or mutual transposes.

**Corollary 8.2 (slack at high roots).** Put \(m_w=\max_i w_i\). Then
\[
 \Delta(v-m_w)= q(\epsilon+w_r-m_w)
               +q(D-e_r)^\top w+\sum_x\ell_x(m_w-w_x).             \tag{20}
\]
There is a simultaneous transpose identity with \(p\). Hence every \(w_r>m_w-\epsilon\) gives a deficient root. At a maximum,
\[
        \epsilon\le \frac{(1-m_w)\Delta}{q-\Delta}.
\]
The identical reverse bound applies, so the smaller of the two bounds over the maximizing roots controls the common slack. Equation (20) is exact, including the penalties for unused capacity and for weight away from maxima. It follows by rearranging (18). For **any** \(t>0\), every maximizer of \(Tt\) is deficient as well. Otherwise take a mass-\(q\) row at it and use \(qD^\top Tt=\ell^\top Tt-\ell^\top t\), impossible at a maximum. For \(t\ge0\) with a unique maximizer use a sufficiently small positive perturbation. This exposes whole sets of forward and reverse roots from the same inverse.

At all these roots the circuits of §4 are mandatory. Their interior cycles miss \(r\) and \(I(r)\), giving \(n\ge q+2+d^-(r)\) and the reverse inequality at the corresponding reverse roots. In addition, if a chosen optimal cover has denominator \(b\), then \(b\Delta\) is a positive integer at a deficient root, bounded above by \(bq-f(q,b)\). This links the finite sieve to the exact slack formula.

### 8.1. Coupling the actual circuit coefficients

The same algebra gives a second identity using just the two price bases. Take the embedded vectors \(a|_{J_r}=(H_r^{\mathrm{bas}})^{-1}\mathbf1\) and \(b|_{J'_s}=(H_s^{\mathrm{rev}})^{-1}\mathbf1\), zero elsewhere, where the superscripted matrices are the selected square incidences in (10), distinct from the ball \(H_r\). Write
\[
   U=\mathbf1-Aa,\quad V'=\mathbf1-A^\top b,\quad
   L_r^+=\{i:d(r,i)=q\},\quad L_s^-=\{i:d(i,s)=q\}.
\]
These are **signed** residuals. \(U\) vanishes on the selected forward basis rows and is nonpositive off \(L_r^+\). The reverse statement holds for \(V'\). Without any dual-basis assumption,
\[
\begin{aligned}
 q\Pi U&=\Delta w+\Pi a-\epsilon a,\\
 q(V')^\top\Pi&=\Gamma p^\top+b^\top\Pi-\epsilon b^\top,\\
 q^2(V')^\top\Pi U
 &=(b+\Gamma\mathbf1)^\top\Pi(a+\Delta\mathbf1)
   -\epsilon\big(b^\top a+\nu\mu-q b^\top Aa+\Delta\mu+\Gamma\nu\big).
\end{aligned}\tag{20a}
\]
Indeed \(qU=\Delta\mathbf1+a-Ba\), and similarly in reverse. Expand as in (19). Here one cannot use the unsigned lower bound following (19).

In particular set \(X=L_s^-\setminus J_r\) and \(Y=L_r^+\setminus J'_s\). Write \(\Pi(S,T)\) for the sum on a rectangle and \(\Pi(S,a)=\mathbf1_S^\top\Pi a\), with the analogous left notation. A common rectangle must satisfy
\[
 q\Pi(L_s^-,L_r^+)\ \ge\
 \max\{\Delta w(X)+\Pi(X,a),\ \Gamma p(Y)+\Pi(b,Y)\}.                \tag{20b}
\]
To obtain the first bound use \(U\le\mathbf1_{L_r^+}\) and sum over \(X\) in (20a). Use \(V'\le\mathbf1_{L_s^-}\) and sum over \(Y\) for the second. The accompanying upper bound is \(q\min(w(L_s^-),p(L_r^+))\) by the two margins. This is an explicit test on **each pair of positive circuit solutions**, including pairs with overlapping supports. Empty \(X\) or \(Y\) can make it weak. Integer versions follow by multiplying (20a) by both primitive denominators and by \(\epsilon^{-1}|\det B|\).

## 9. Deletions, replacements and the inverse

**Theorem 9.1 (simultaneous deletion threshold).** Given \(T=B^{-1}\ge0\), for any \(0\le F\le A\) the score matrix after subtracting \(qF\) still admits a strict violation if and only if
\[
                          \rho(qFT)<1 .                            \tag{21}
\]
At equality the game value is one. Fractional \(F\) is allowed in this matrix statement.

**Proof.** Write \(R=qFT\). Below the threshold the inverse is \(T(I-R)^{-1}\ge0\) by the convergent geometric series. Apply it to \(\mathbf1\) for a strict witness. At or above the threshold let \(u\ge0\) be a nonzero left Perron vector of \(R\) with eigenvalue \(\rho\). Then
\(u^\top(B-qF)=(1-\rho)u^\top qF/\rho\le0\).
Normalizing gives a dual. At equality a nonzero right Perron vector \(z\ge0\) yields \((B-qF)Tz=0\) with \(Tz\ge0\) nonzero. \(\square\)

In particular the least arc representative satisfies \(qT_{ji}\ge1\) on every \(i\to j\). This recovers [Pillar 12, (27)](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md#63-a-finite-obstruction-for-a-minimal-failure) and gives the exact fractional deletion threshold \(1/(qT_{ji})\). If \(e\) is the arc count, taking the trace of \(BT=I\) gives
\[
 \epsilon^{-1}= e-n+\operatorname{tr}T+\sum_{i\to j}(qT_{ji}-1)>e-n.
                                                                    \tag{22}
\]
Equality would require a zero diagonal, hence \(n\equiv2\bmod q\) by the cofactor congruence, and arc equality, hence \(\det B\equiv1-n\equiv0\bmod q\), incompatible. Neither degree sequence can be constant. Constant outdegree \(d\) gives \(\epsilon^{-1}=n/(1+qd-n)\le n\) since the denominator is a positive integer. This contradicts (22) for \(d\ge2\), and a strong graph of outdegree one is a cycle. Transpose for indegrees. Entrywise, \(q w_i\ge\epsilon d_i^-\), \(q p_i\ge\epsilon d_i^+\) by summing the arc inequalities.

**Theorem 9.2 (entire stars).** At a smallest-order failure set
\[
 P_x=\{y:d(y,x)=q\},\qquad F_x=P_x\setminus O(x),\qquad
 c_x=\sum_i T_{ix}.
\]
The possible \(q\)-free replacements of row \(x\) are exactly \(Y\subseteq P_x\), and the resulting graph fails strictly if and only if
\[
                        q\sum_{y\in Y}T_{yx}>c_x-T_{xx}.            \tag{23}
\]
For any \(z\ne x\),
\[
 q\sum_{y\in O(x)\setminus O(z)}T_{yx}
    \ge 1+q\sum_{y\in F_x\cap O(z)}T_{yx}.                         \tag{24}
\]
Moreover for all \(i,j\),
\[
 q\sum_{y\in F_x}(T_{ix}T_{yj}-T_{ij}T_{yx})_+
                         \le T_{ij},                              \tag{25}
\]
strictly for \(i\ne j\). The same assertions hold with the reverse data.

**Proof.** Shortest paths to \(x\) do not use its outgoing row. Apply (15) and the fact that any simple cycle uses at most one new arc. First insert all of \(F_x\). This is a minimum-order failure with nonnegative inverse \(T^+\) and
\[
                T^+e_x=Te_x/(1+q\sum_{y\in F_x}T_{yx})
\]
by rank-one inversion. Delete \(P_x\setminus Y\). The rank-one form of (21) gives \(q\sum_{y\in P_x\setminus Y} T^+_{yx}<1\). Rearrangement using \((BT)_{xx}=1\) yields (23). The row \(P_x\cap O(z)\) would be comparable, hence cannot fail by Proposition 7.1. This gives (24). Finally for any \(U\subseteq F_x\) adding that subset gives inverse entries
\[
 T_{ij}-\frac{q T_{ix}\sum_{y\in U}T_{yj}}
                  {1+q\sum_{y\in U}T_{yx}}.
\]
These are nonnegative and strictly positive off the diagonal. Take exactly the positive summands after clearing the denominator. \(\square\)

In particular a zero \(T_{ii}\) forces every safely insertable arc to meet \(i\), since both off-diagonal factors in (25) would otherwise be strictly positive. The simultaneous constraints (21)–(25) do not assume a graph is both saturated and arc-minimal.


## 10. Exact finite verification

Run from the repository root with Python 3.10 or newer. The supplied script uses the standard library, exact integers, bit sets and rational Gaussian elimination. It rejects disabled assertions.

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/verify_astra_datg22.py
```

The recorded run returned **exit 0**, with warnings promoted to errors, **0 warnings**, **3.11 s** wall time and **38,636 KiB** maximum resident set size. No bytecode cache was generated in the deliverable directory. Timings for arbitrary inputs to the exponential solver can be much larger.

| Check | Exact finite result |
|---|---|
| Inclusion-exclusion versus independent row generation | 30 layer profiles, 433 labeled assignments in total, 13 sharp minima decoded with strong completions |
| Minimum strong order for a strict cover failure | \((q,b,n)=(2,3,5),(3,4,7),(4,5,9)\) by price and row enumeration |
| Boundary and path tests | 29 tournament price examples, 29 minimum-order degree examples and 29 regular controls, 18 interval path counts and six fractional product bounds |
| Layer and rim formulas | 392 layered costs, 16 independent integer-cover DP comparisons for the layers, 14 copy completions, 28 matched fractional bounds, 256 single-rim costs and 16 matching primal/dual circuit bases |
| Contraction | 10 strong models where the redirection reduces girth by exactly one. These have room in the order bound |
| Trace reduction | All 343 nonempty-row \(3\times3\) binary matrices, including 337 balanced matrices, 1,020 positive bases, seven regular-block and 28 dyadic realizations, plus the mixed denominator-six check |
| Auxiliary sufficient tests | Eight exterior-rank examples, 16 sharp interval counts, five stationary spectral examples |
| Hierarchy | Five cycles and 20 prime separations through cutoff six, 390 strict rooted covers, 15 conditional substitution checks with 135 integral good roots |
| Two orientations | Eight vertex-transitive prime graphs, 5,400 oriented roots certified by explicit automorphisms, including 1,012 direct integer checks |
| Geometry | 88 one-arc cuts of tight cycles and eight common-corridor controls |
| Algebra outside the girth hypothesis | Eight positive-inverse cycle controls, 1,920 cone cuts, 326 packing pairs, 86 signed rectangle checks (seven with negative residuals), 44 single-arc thresholds, 21 fractional replacements and 24 simultaneous deletions |

For the sieve, `exact_f(q,b,witness=True)` returns the least cost, widths and partially specified rows of (5). The independent cycle sum merges families with the same union of forced arcs. The row generator instead rules out choices by reverse breadth-first search. The price solver tests all smaller orders using (7) with the reductions proved there. The three minimum-order results in the table concern covers. Only (4) and the construction following it make a uniform minimum-order assertion for the degree problem.

For the graph tests, all counts of module closures use the least module containing a pair. Adjoin any outside point distinguishing two current members by incoming or outgoing incidence. A fixed first member suffices for comparisons, and induction shows every member added is forced. In the transitive family the verifier first checks the translation generators and negation, then closes pairs through 0. This reduces the number of closures without assuming primality. The large branching example uses the five types in §5, with explicit full graphs at the two smallest cutoffs. The conditional lift uses a tight inner cycle and checks its surplus formula separately with a formal positive increment. The graph itself satisfies weighted CH. For this control use equal masses \(1/m\) on outer positions, splitting the inner mass uniformly on its cycle, and give the marker zero. Every old column has score one and the marker column has score \(q/(mg)<1\).

In the geometric controls a cycle of length \(g\) has a second directed path of \(\lceil g/2\rceil\) new vertices, entered from indices \(0,\lfloor g/2\rfloor\), exiting to their successors. The tests check girth, both antichains and the disjoint rows used in §7. The algebraic controls deliberately use a cycle of length **\(q\)** and fractional perturbations of its adjacency matrix. They test signs, exact identities, and threshold behavior in nonvacuous cases. No graph meeting the hypotheses of a minimum weighted failure is known from these checks. The universal implications follow from the proofs above.

## 11. What remains open

1. Equations (5)–(7) are finite, input-by-input answers. A uniform proof or refutation of \(b_*(q)=q\) is missing. We have neither a counterexample with \(4\le b\le q\) nor a proof covering that whole range. Consecutive discounts give upper bounds for \(b>q\), with no assertion of their general optimality. A more usable closed formula for \(f\) would improve substantially on the sieve.
2. The signed triple reduction gives an exact obstruction test with the deleted rows checked. We have not shown that every realizable center-degree-three system passes it for \(q\ge3\), or obtained a finite list of forbidden ordinary minors. The dyadic family shows why a universal denominator bound cannot follow from row size alone.
3. Existence of a good root is false in general. The converse question of its sufficiency for weighted CH is exactly as hard as universal CH by Theorem 6.2. The variable-mass test uses a specific transition law. An implication based only on an arithmetic average has not been established here.
4. The inverse, order, cut and degree bounds are necessary conditions. Optimal minimum degree, order and arc connectivity of a hypothetical failure are unknown. In particular we do not rule out a private arc or a one-arc cut. The common matrix in (18)–(20b) must satisfy all the positive circuit constraints together with the deletion and star inequalities. The missing contradiction is to show that directed girth prevents this simultaneous system with \(\epsilon>0\). Neither the examples with \(v<1\) nor the positive-inverse controls violating girth answer that question.

**Status.** Unrestricted weighted CH and unrestricted `LiteralAllQCH q` remain unresolved here. The results are paper proofs with exact finite verification, without new Lean declarations or a historical-priority claim.
