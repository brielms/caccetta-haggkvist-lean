# Deletion losses, simultaneous certificates and directed girth

**Directed Algebraic and Topological Graph Theory · Pillar 70**

## Abstract

The minimum-weight question in [Pillar 60, §9, (10)](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) has a negative answer as quantified. A nine-vertex graph with a unique minimum in both orientations has losses \(23/25\) and \(19/25\) against a threshold of one. It belongs to an infinite sequence at the lower endpoint of the cutoff range. **This does not give a counterexample at every cutoff.** A uniform extension of the example encounters a rigidity theorem for cyclic intervals.

For every integer \(q\ge2\) we characterize the minimum-weight test by the support of the deletion slack, by an inverse-matrix test and by a dual price. At positive equality the proposed lower bound is the largest possible loss there. In a simultaneous choice of loss maximizers the correct average is exactly \(q-1-n(v-1)\), with coefficients determined by the simplex. This identity yields a replacement valid at positive equality and a strengthened upper bound on a possible strict margin.

Two sufficient conditions use a principal submatrix of the normalized slacks and the dimension of a family of laws on overlapping shores. Among genuinely overloaded singleton deletions, the least number needed for the first test can be arbitrarily large at each fixed cutoff, even on strong prime irregular nonnormal tight graphs. The second test can work when no singleton deletion can be overloaded. A two-step linear optimization improves the summed bound of Pillar 60, (P12), strictly unless that bound is already exact. We give arithmetic restrictions on this exception, and a simultaneous version using several shores. The unrestricted conjecture remains open.

## 1. The game and the two kinds of minimality

Write \(O_i,I_i\) for the open out- and in-neighborhoods and \(d_i=|O_i|\). A graph here is finite, nonempty, simple and has no closed directed walk of length \(1,\ldots,q\). In particular it is oriented. We use tail rows, column probability vectors, \(J=\mathbf1\mathbf1^\top\), \(g=q+1\) and
\[
 M=I+qA,\qquad N=M-J,\qquad
 v=\max_{w\in\Delta_V}\min_i(Mw)_i
  =\min_{p\in\Delta_V}\max_j(M^\top p)_j,\qquad \varepsilon=v-1 .
 \tag{1}
\]
The equality follows by finite minimax, or by separating the convex hull of the columns from the open orthant above the maximum. The separating functional is nonnegative and can be normalized to a probability. We use finite linear programming duality, including attainment for feasible bounded rational programs. A dual law is a probability \(u\) with \(u^\top N\le0\). Tight means \(v=1\). A **positive tight pair** also satisfies \(Mw=M^\top p=\mathbf1\) with both laws strictly positive. These qualifications matter. A proper nonsingleton module is a set of at least two vertices, different from \(V\), with identical external incidence in both directions. Prime excludes such modules. Nonnormal means \(AA^\top\ne A^\top A\).

The determinant of \(M\) is \(1\bmod q\), as is every numerator in the adjugate solution to \(Mx=\mathbf1\) or its transpose. This also holds on principal submatrices. A positive pair of equalizers at a common value is a saddle. Pairing with a positive opponent forces all constraints of any optimum to bind, so the laws are unique. Reversing arcs exchanges the two equalizers. Without a positive pair the two game values can differ.

We record the minimality argument from [Pillar 15, §3](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) and [Pillar 22, §§7–9](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). At an induced-minimal failure every \(x\ge0\) with \(Nx>0\) is positive, by restriction to its support. If \(Nz\ge0\) and some \(z_i<0\), move \(x\) along \(z\) until a coordinate first becomes zero. This contradicts the same observation. Applying the implication to both signs of a null vector and then to inverse columns gives
\[
 T=N^{-1}\ge0,\qquad T_{ij}>0\ (i\ne j),\qquad
 \varepsilon^{-1}=\mathbf1^\top T\mathbf1,\quad
 w=\varepsilon T\mathbf1,\quad p=\varepsilon T^\top\mathbf1.
 \tag{2}
\]
Indeed \(\operatorname{adj}N\equiv(1-n)I+J\bmod q\) by computing the cofactors of \(I-J\), and the displayed laws equalize at \(1+\varepsilon\). Transposition gives a reverse failure, also induced-minimal since a proper reverse failure could be reduced to an induced-minimal one and transposed back. A proper terminal strong component inherits strictness by restriction and renormalization, so the graph is strong.

When using global minimality we first minimize order among all failures at this cutoff. Every safe addition of arcs then gives another minimum-order failure. If \(O_i\subseteq O_j\) for distinct vertices, adding \(j\to i\) if needed is safe. A short return from \(i\) to \(j\) could be closed by changing the first tail to \(j\). In the enlarged graph row \(j\) strictly beats \(i\) at its positive equalizer, impossible. Reverse for incoming sets. For a missing \(i\to j\), some \(z\in O_i\setminus O_j\) has \(d(z,j)\le q-1\), where \(d(\cdot,\cdot)\) denotes directed distance. Otherwise adding all the missing exits from \(j\) to \(O_i\) is safe and creates an inclusion. Thus the diameter is \(q\), since each arc needs a return of at least \(q\) steps. Every arc belongs to a \(g\)-cycle.

A proper nonsingleton set with no exterior excursion of length at most \(q\) contracts safely, using existential exterior incidences. A short cycle through the contracted point would lift to an excursion. For any law use the block mass in the quotient. Exterior scores can only increase, and some interior row scores at most the quotient score by the internal weighted bound. Both smaller graphs pass by order. A module excludes such excursions by changing the first tail to the final vertex. This proves primality. Only when specified do we further minimize the number of arcs.

Finally \(v\le1\) gives \(1+q\delta^+\le n\) by uniform input. Conversely a strict failure gives a positive integral \(a\) with \(Ma\ge(a(V)+1)\mathbf1\) by perturbation and clearing denominators. Replace \(i\) by the cyclic interval with \(qLa_i+1\) points and steps \(1,\ldots,La_i\), with complete joins on arcs. A short return cannot wrap internally or project to a positive short base return. Every outdegree is at least \(L(a(V)+1)\) on \(qLa(V)+n\) vertices. Take \(qL>n\). Thus the two universal questions agree at each cutoff.

## 2. Exact deletion calculus

For \(\varnothing\ne S\subsetneq V\) let \(B\subseteq V\setminus S\) contain all exterior successors of \(S\). Assume the following polytope is nonempty, and extend its laws by zero.
\[
 \mathcal P_S=\{u\in\Delta_S:M_S^\top u\le\mathbf1\},\qquad
 \ell(S)=\min_{u\in\mathcal P_S}d^\top u,\qquad
 \eta(S,B)=|S|-1+q|B|-q\ell(S).
 \tag{3}
\]
For \(S=C_i=V\setminus\{i\}\), \(B=\{i\}\) write \(\ell_i,\eta_i\). Thus every reported loss also gives the exact minimum degree and its dual optimum by \(\ell_i=(n-2+q-\eta_i)/q\). Degrees always refer to the original graph.

### Theorem 1. Prices and the sharp equality test

For every such shore,
\[
 \ell(S)=\max_{y\ge0,\ \operatorname{supp}y\subset S}
                 \min_{k\in S}\{d_k+(Ny)_k\}.
 \tag{4}
\]
Here and below support inclusion allows equality. Equivalently use \(y=\lambda z\), \(z\in\Delta_S,\lambda\ge0\). The multiplier \(\lambda\) is essential. In particular
\[
 \delta_i:=q-1-\eta_i
   =\min_{u\in\mathcal P_{C_i}}u^\top N\mathbf1
   =\max_{h_i=1,\ h\ge\mathbf1}\min_{k\ne i}(Nh)_k .
 \tag{5}
\]
Hence the failure of (10) at \(i\) means that some positive price with a minimum at \(i\) beats zero on *every other row*. It makes no demand at \(i\).

For a positive equalizer pair at \(v\ge1\), let \(m=\min w\), \(L=\{i:w_i=m\}\). For a deletion law put
\[
 t_i=q u(I_i)-1,\quad Z_{ij}=1-(M^\top u)_j\ (j\ne i),\quad Z_{ii}=0,
 \qquad u^\top N=t_i e_i^\top-Z_{i:}.
 \tag{6}
\]
Then \(0<t_i\le q-1\). At \(i\in L\),
\[
 \boxed{\quad
 \delta_i=\frac{\varepsilon}{m}+
    \frac1m\min_{u\in\mathcal P_{C_i}}\sum_{j\ne i} Z_{ij}(w_j-m).
 \quad} \tag{7}
\]
At positive equality the test of Pillar 60, (10), holds there exactly when a deletion law has no slack off \(L\). In particular a unique minimum defeats (10) in its orientation. More generally, if \(L\ne V\), put \(b=\min_{j\notin L}(w_j-m)\). Then
\[
 \varepsilon\le m\delta_i-b\min_{u\in\mathcal P_{C_i}}Z_i(V\setminus L).
 \tag{8}
\]
Equality requires and suffices that some minimizer of this latter mass use only weights \(m+b\) for its slack outside \(L\).

**Proof.** Introduce multipliers \(y\ge0\) on \(u^\top N|_S\le0\). Minimizing the Lagrangian on the simplex gives (4), with equality by LP duality. The identity \(N\mathbf1=qd-(n-1)\mathbf1\) and \(h=\mathbf1+qy\) give (5). Pairing (6) with \(w\) gives \(t_iw_i=\varepsilon+Z_iw\). A zero \(t_i\) would force equality and zero slack, making \(u=p\), impossible since \(u_i=0\). At a minimum subtract \(mZ_i(V)\), divide by \(m\) and minimize. This proves (7) and (8), including the equality condition by compactness. If \(L=\{i\}\), zero exterior slack would force \(t_i=0\) at equality. \(\square\)

At the other extreme, every maximum-weight vertex in a positive tight pair satisfies the degree test for **every** feasible deletion law. Indeed \(t_i w_i=Z_iw\le w_iZ_i(V)\). If the maximum is unique the comparison is strict. Moving the test from minimum to maximum would therefore remove the equality obstruction, but the implication from (7) to exclusion of a failure would also be lost.

There is a finite inverse test at positive equality. Write \(H=M^{-1}\). For \(i\in L\), the minimum-weight test is equivalent to the existence of \(b\in\Delta_{L\setminus\{i\}}\) such that, writing \(r^\top=(b-e_i)^\top H\),
\[
             r_i/p_i=\max_j r_j/p_j>0 .                     \tag{9}
\]
Indeed (7) requires \(Z_i=t_i b^\top\) since \(Z_iw=t_i m\). Then \(u^\top=p^\top-t_i r^\top\). Its zero at \(i\) fixes \(t_i\), and nonnegativity on the other coordinates gives (9). Conversely \(r^\top\mathbf1=0\) because \(H\mathbf1=w\). Taking \(t_i=p_i/r_i\) gives a probability with precisely the required loads. So a nonempty minimum level alone does not decide the question.

For use in symbolic formulas, a finite expression for any linear objective on \(\mathcal P_S\) is as follows. Choose index sets of sizes \(|R|=|J_0|+1\) with \(R,J_0\subseteq S\), form the square matrix with first row \(\mathbf1_R^\top\) and subsequent rows \(N_{R,j}^\top\) for \(j\in J_0\). Discard singular matrices. Replace its column \(k\in R\) by the first unit vector to obtain the Cramer numerator for \(u_k\), divide by its determinant and extend by zero. Discard infeasible vectors. The minimum of the objective over this list is exact. A minimizing vertex exists, and on its positive support the binding columns together with normalization must span the full dual space, since a nonzero annihilator would permit small moves in both directions. This also gives a determinant formula for every quantity below involving a coordinate minimum.


## 3. A falsification of the universal quantifier

### 3.1. An exact finite witness

The following instance is at the allowed lower endpoint \(q=2\). It is sufficient to disprove the universal assertion in §9 of Pillar 60. It does not decide whether examples occur for unbounded cutoffs.

On \(0,\ldots,8\) use the following out-rows, with a string denoting a set of individual digits.
\[
\begin{array}{c|rrrrrrrrr}
 i&0&1&2&3&4&5&6&7&8\\ \hline
 O_i&1356&23678&057&245&01278&146&2347&0358&02356\\
 a_i&1&7&3&3&15&23&9&17&7
\end{array}                                                     \tag{10}
\]
There is exactly one arc on each pair, so \(N\) is skew-symmetric. Every induced subgame has value zero after centering, by minimax and skew symmetry. Direct summation gives \(Na=0,\ \sum a_i=85\). Thus \(p=w=a/85\), and 0 is the unique minimum. At a pair \(i\to j\) with no return in two steps, every exit of \(j\) would be an exit of \(i\). Then row \(i\) strictly beats \(j\) at the positive equalizer. In a tournament any inclusion between open out-rows must place the smaller row at the head of the arc between the two vertices. The same strict score comparison precludes that inclusion, and reversal handles the incoming rows. Hence the graph is strong of diameter two and has both antichains. The two degrees at 1 are 5 and 3, proving irregularity and nonnormality.

Here is a short reproducible finite primality proof. For each pair \(i<j\) start with \(X=\{i,j\}\), and repeatedly adjoin all vertices in \(O_i\triangle O_k\) or \(I_i\triangle I_k\) for \(k\in X\). A module containing the pair must contain every addition. The numbers of pairs ending at size nine, grouped by initial \(i=0,\ldots,7\), are \(8,7,6,5,4,3,2,1\). For a second finite check one may test all \(2^9-11\) proper nonsingleton subsets directly by the condition \(|O_j\cap X|\in\{0,|X|\}\) for every \(j\notin X\). None passes.

At deletion 0 the unnormalized rows and the dual increments for (5) are
\[
\begin{array}{c|rrrrrrrrr|c}
 &0&1&2&3&4&5&6&7&8&\text{residual or price}\\ \hline
 b^+&0&1&1&0&5&7&3&5&3&3e_0-e_3\\
 b^-&0&5&1&3&3&7&1&5&0&7e_0-e_8\\
 c^+&0&84&44&0&384&548&234&406&200&2\\
 c^-&0&348&68&200&248&556&98&382&0&6
\end{array}                                                     \tag{11}
\]
Use \(N_+=N,\ N_-=N^\top\). The last column gives \((b^\pm)^\top N_\pm\) transposed and the common value on rows \(1,\ldots,8\) of \(N_\pm(25\mathbf1+c^\pm)\), respectively. Both \(b\)'s sum to 25. Taking \(u=b/25\), \(h=\mathbf1+c/25\) verifies primal and dual optimality in (5). Thus
\[
 (\ell_0^+,\ell_0^-)=(101/25,103/25),\qquad
 (\eta_0^+,\eta_0^-)=(23/25,19/25)<(1,1) .                      \tag{12}
\]
The vector comparison is componentwise. The graph meets every hypothesis in the question, including hereditary weighted CH. In particular lying on a shortest possible cycle is insufficient.

### 3.2. Repetition of the witness and the limits of its cutoff

There are arbitrarily large instances of this falsification at the same endpoint. Append \(k\ge0\) pairs \(A_s,B_s\), one pair at a time. Direct \(A_s\to B_s\). Mark the old vertices positive except for 5, 7 and each earlier \(B_j\). A positive old \(i\) sends to \(A_s\) and receives from \(B_s\). Reverse both incidences for a negative old vertex. Append \((5,5)\) to \(a\) and \((1,1)\) to each row \(b^\pm\) at each step. The equalizer denominator is \(85+10k\), and the exact losses remain strictly below one,
\[
     \eta_0^+=1-\frac{2}{25+2k},\qquad
     \eta_0^-=1-\frac{6}{25+2k}.                                \tag{13}
\]
The corresponding optima in (4) are \((9+2k-\eta_0^\pm)/2\).

**Verification for the whole sequence.** The sign sums of \(a,b^+,b^-\) are \(5,1,1\), and every previous appended pair cancels. These sums give zero new coordinates in the kernel and residual calculations, while the equal paired entries leave all old coordinates unchanged. There is still a unique minimum. On any induced tournament two feasible row laws for the centered game pair to zero by skew symmetry. Both therefore bind on the union of their supports. Any even principal submatrix is invertible modulo two, being \(I-J\) there. An odd principal submatrix has nullity at most one by deleting one index. Hence the two laws coincide. This proves optimality of the extended deletion laws and (13).

For primality, the old intersection of any module is a module on the old vertices. If the full old set is included and one new vertex is outside, that vertex splits the old set. Every old vertex distinguishes the new pair. A proper mixed module can therefore only consist of one new and one old vertex. For an original old vertex \(i\), neither its incoming incidence on the other eight original points nor its complement equals the positive sign pattern there, as read from (10). For an earlier pair the original points allow only \(A_j,A_s\) or \(B_j,B_s\). The first pair is distinguished by \(B_s\), the second by \(A_j\). This proves the induction. Old degree imbalances persist. All other assertions follow as for (10).

### 3.3. A uniform obstruction to extending by a balanced set

We give a restriction valid at **every** cutoff on a natural attempt to enlarge a tight base. It explains a difficulty with extrapolating the pair construction. Let the old graph be \(I(n,d)\), \(n=qd+1,\ d\ge1\), with forward steps \(1,\ldots,d\) modulo \(n\). Adjoin \(q\) vertices. Suppose each old vertex sends to exactly one new vertex and receives from exactly one new vertex. Suppose the two equalizing laws, in units giving each old point weight one, have constant new weights \(r,t>0\) on the column and row sides. Assume tightness and freeness.

**Theorem 2.** If the enlarged graph is prime, then
\[
                  (q-2)(r+t-2)=0,\qquad r,t\ge1 .                \tag{14}
\]
In particular when \(q>2\) both degree sequences are constant and (10) of Pillar 60 holds on every feasible deletion.

**Proof.** Let \(F\) be the new induced graph and \(X_v,Y_v\) the old targets and old predecessors of a new vertex \(v\). Each family partitions the old points, allowing empties. The two equalizations give
\[
 |X_v|=d-a+r(1-d_F^+(v)),\quad |Y_v|=d-b+t(1-d_F^-(v)),
 \qquad a=(r-1)/q,\ b=(t-1)/q.                                 \tag{15}
\]
Summing gives \(e(F)=q-1\). The graph \(F\) is acyclic by its order. A sink gives \(d+1+(q-1)a\) integral and a source gives \(d+1+(q-1)b\) integral. In particular positivity of \(r,t\) forces \(a,b\ge0\) since any negative such number is at most \(-1/(q-1)\). The same counts bounded by \(n\) give \(a,b\le d\).

At least one weak component is a tree since \(F\) has only \(q-1\) edges. Take a source \(c\) there, let \(R\) be its descendants including itself and \(L\) the maximum path length from it. The descendants form a subtree with no outgoing edges to its complement. Hence \(|X_R|=|R|(d-a)+r\) for their union. If \(L\le q-2\), its closed forward interval expansion through \(q-2-L\) steps misses \(Y_c\), by freeness. A nonempty subset of the circle expanded by steps \(0,\ldots,h\) grows by at least \(h\) unless it fills the circle, by iterating step one. Since \(Y_c\ne\varnothing\), we obtain
\[
 |R|(d-a)+r+d+1+(q-1)b\le(L+2)d+1 .
\]
This is impossible since \(|R|\ge L+1\) and \(r=1+qa>|R|a\). Thus \(F\) is a spanning path. If \(r=n\), its sink hits every old vertex. All old points must then send to the source, since entry later would close a walk through length \(q\). This gives an old module, and the reverse excludes \(t=n\). Both fibers at each endpoint are therefore nonempty. The same expansion argument for a single vertex gives \(|X_v|+|Y_v|\le2d+1\) there. At the two endpoints this reads \((q-1)a\le b,\ (q-1)b\le a\). Adding proves (14). Uniform equalizers give \(qd_i=|V|-1\) in each orientation, as required. \(\square\)

This excludes one explicitly specified construction. It gives no reduction of arbitrary positive tight prime graphs to that construction.


## 4. Exact families and the role of support

### 4.1. Intervals and substitution

Every induced subgraph of \(I(qd+1,d)\) satisfies weighted CH. To see this, take the surviving vertices in cyclic order. A sink suffices. Otherwise follow the last available forward exit, starting on a periodic orbit of this map. The next \(q\) open rows lie on disjoint successive intervals missing the start since the total advance is at most \(qd\). For a probability \(w\) their total successor mass is at most one minus the starting weight. Average over the orbit. The mean of \(w_i+qw(O_i)\) is at most one. Uniform laws give equality on the full interval. Every deletion has
\[
                  \ell_i=d,\qquad \eta_i=q-1 .                   \tag{16}
\]
In fact (16) holds for every out-regular graph with \(qd=n-1\) on every feasible deletion.

In a complete substitution \(G[H_i]\) crossing walks project to walks after removal of stationary steps. A distribution on the leaves with masses \(a_i\) in the children has best possible internal minimum \(a_i v(H_i)\) independently in each child, plus external term \(q(A_Ga)_i\). This proves hereditary closure when all factors pass hereditarily, by applying the same argument on surviving cells. Positive tight laws multiply along the branches, by direct multiplication of the equations. These are the parts of the substitution rule of Pillar 15 needed here.

Suppose a global minimum lies in a nonsingleton child, where the local minimum passes (10). Keep the product row law except in that child, replacing its internal law by the successful deletion law, at unchanged total mass. Exterior columns keep load one. Internal residuals are multiplied by the row mass of the child. They vanish off its minimum level apart from the deleted column. Thus (7) gives \(\eta_i=q-1\). In particular **every minimum** of every iterated substitution of tight regular intervals passes. Indeed at the last parent of a minimizing leaf all siblings must be singleton leaves, since any nonsingleton sibling would split an equal mass and supply a smaller coordinate.

For a full profile take \(U=I(l,d)\), \(l=qd+1\), followed by \(y_1,\ldots,y_q\) around a \(g\)-cycle with complete joins. Put
\[
 r_0=0,\quad r_j=(1-r_{j-1})/q,\qquad K=\sum_{j=1}^{q-2}r_j .
 \tag{17}
\]
The losses on \(U,y_1,\{y_2,\ldots,y_q\}\), respectively, are
\[
                  q-1,\qquad q-1+qdK,\qquad q-1+qd.              \tag{18}
\]
For the last group use the point law on the preceding singleton, which has minimum possible degree one. At \(y_1\) write \(a=u(U)\), \(b_j=u_{y_j}\). The degree objective is \(1+d(a+qb_q)\). The constraints \(q b_j+b_{j+1}\le1\) for \(2\le j<q\) imply \(\sum_{2\le j<q} b_j\le K\). Indeed replace \(b_q\) by zero and maximize from the right. To justify this rule for a chain with nonnegative coefficients \(c_j\), multiply consecutive inequalities from left to right by \(\lambda_j=(c_j-\lambda_{j-1})/q\), starting with previous multiplier zero. When the multipliers are nonnegative, summation proves optimality of simultaneous saturation with right endpoint zero. This holds for all coefficients one. Thus \(a+qb_q\ge1-K\), attained by the stated chain with remaining mass uniform on \(U\). The first group follows from the preceding lifting argument.

### 4.2. A prime extension of the substituted cycle

Adjoin \(z\) with sole arrival \(0\to z\) from \(U\) and exits \(z\to y_1,y_2\). This is the unsplit construction of [Pillar 60, Theorem A′](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md), here for arbitrary \(d\ge1\). The two old laws extended by zero certify equality. The exterior row is strict and the exterior column slack. A return through \(z\) costs at least \(2+q-1\). The graph is strong, irregular and nonnormal since \(z\) has degrees one and two and the other degrees vary.

For clarity, a proper module of a strong graph has an outside predecessor and successor. In an interval such a module fits in a predecessor's \(d\)-window. Its first position minus \(d\) lies outside and distinguishes its extremes if there are two. Thus an interval is prime. In the old substituted cycle a module meeting several positions projects to a module of the cycle and must meet all positions. An omitted point then distinguishes two adjacent positions. A proper nonsingleton old module can therefore only be \(U\), which \(z\) splits. A module containing \(z\) and just one old vertex is split by an old predecessor other than 0 of that vertex. Such a predecessor exists also in \(U\) by the complete incoming join. The set \(U\cup\{z\}\) is split by \(y_2\). This proves primality.

Let \(c_i\) be the minimum of \(u_0\) on the internal interval deletion \(U-i\), with \(c_0=0\). The determinant formula after (9), with objective \(e_0\), expresses \(c_i\) by integers depending only on \(q,d,i\). The complete profile is
\[
\begin{array}{c|c}
 \text{deleted vertex}&\eta\\ \hline
 i\in U&q-qc_i/g\\
 y_1&q+qdK+q(d-1)r_{q-1}\\
 y_j,\ 2\le j\le q&q+qd\\
 z&q-q/(gl)
\end{array}                                                       \tag{19}
\]
The last line follows from uniqueness of the old dual, with degree increment \(1/(gl)\). The rows at \(y_j\), \(j\ge2\), again use a predecessor point mass.

**Proof of the other lines.** Put \(c=u_z\) and use \(a,b_j\) as above. The cost is
\[
                 1+d(a+qb_q)+u_0+c .                            \tag{20}
\]
For \(y_1\) deleted, maximize \((d-1)c+d\sum_{j=2}^{q-1}b_j\) under the chain constraints with \(c\) immediately preceding \(b_2\), or preceding \(b_q\) if the sum is empty. In computing the upper bound discard the nonpositive term \(-d(q-1)b_q\) from the saving relative to \(1+d\), and use endpoint \(b_q=0\). The multiplier rule for (18) applies since the coefficients are nondecreasing. It gives \(c=r_{q-1}\), with sum \(K\) on the intermediate vertices. Place the remainder \(a=1-\sum_{j=1}^{q-1}r_j\) uniformly on \(U\setminus\{0\}\). This is nonnegative since \(r_j\le1/q\). To verify the internal loads, \(a\le1-1/q\) and \(a l/(l-1)\le1\) because \(l\ge q\). The column at \(z\) costs \(c\). Thus the bound is attained.

For \(i\in U\) deleted, sum the nonnegative slacks at \(y_1,\ldots,y_q\). The sum is \(E-(q-1)c\), where \(E=a+qb_q-1\). Hence \(E\ge(q-1)c\). If \(a>0\), the internal law divided by \(a\) is feasible on \(U-i\), since its unnormalized internal loads are at most \(1-qb_q=a-E\). Thus \(u_0\ge ac_i\), also true at \(a=0\). For the cyclic list \(x=(a,b_1,\ldots,b_q)\), every residual \(qx_{j-1}+x_j-1\) has absolute value at most \(E+c\). This follows at the first two singleton columns by adding \(qc\) to their slacks and at the other singleton columns by the sum bound. At position zero the residual is \(E\). Consequently \((q-1)\max_j|x_j-1/g|\le E+c\) by taking a largest absolute deviation as the preceding coordinate. In particular \(dE+c+u_0\ge c_i/g\). Use the uniform outer law and an internal minimizing deletion law at mass \(1/g\), with \(c=0\). The extra column load is at most \(q/g\). This attains the lower bound in (20), proving (19). \(\square\)

### 4.3. A second boundary example

In [Pillar 56, Theorem 9](../astra_datg56_directed_coarse_hyperbolic_cat0_helly_allq/report.md) the cycle on \(0,\ldots,q\) is extended by \(q\to a,\ a\to b,\ a,b\to0,1\). The uniform cycle laws extended by zero certify equality. Giving \(a,b\) phase zero proves freeness by counting advances, since within-phase moves are acyclic. The graph is strong. The possible nonsingleton modules fit in a row and have a common exterior successor. In the rows \(\{0,a\},\{0,1,b\},\{0,1\}\) the pairs with 1 have no common successor. Vertex \(b\) separates \(0,a\), and \(q\) sends to 0 and misses \(b\). Thus the graph is prime. Unequal degrees at \(a\) prove nonnormality. Its losses are
\[
        \eta_0=q+1-2q/g,\qquad
        \eta_1=\cdots=\eta_q=q+1,\qquad
        \eta_a=\eta_b=q+1/g .                                  \tag{21}
\]
At a positive index use the preceding point mass. For deletion of 0 merge \(a,b\) into position 0 of a probability \(x\) on the cycle. For deletion of \(a\) or \(b\) merge the surviving extra vertex into the old 0. In all cases \(x_j+qx_{j-1}\le1\) for \(1\le j\le q\). Cost beyond one is at least \(x_q+C x_0\), with \(C=1\) for the first problem and \(C=0\) for the others. This functional is minimized at uniform \(x\). To prove it, choose \(\lambda\in[1,2]\), \(s_1=(\lambda-C)/q,\ s_{j+1}=(\lambda-s_j)/q\) up to \(s_q\), so that \(s_q=\lambda-1\). Such a choice exists by continuity, since \(0\le s_j\le1\) throughout. Then the objective plus \(\sum_{j=1}^q s_j(x_j+qx_{j-1}-1)\) is constant on the simplex, giving the lower bound with equality at uniformity. Use uniform mass on \(1,\ldots,q,b\) for deletion 0 and on the original cycle for the other two deletions. These satisfy the remaining constraints and realize the costs. This proves (21).

The last two families have vanishing optimal coordinates. In particular at the extra vertex of (19) the old row law leaves a strictly slack column. They cannot furnish positive equalizers. The same care is needed with the damaged substitutions of [Pillar 15](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) and [Pillar 23](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) and with the marker and chain constructions of [Pillar 22](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Section 9 reports the measured games separately.


## 5. Two simultaneous certificates

These results require only the displayed local laws. A singleton law with nonpositive residual at its deleted column already gives a global dual. To measure what simultaneous use adds we call a singleton deletion **overloaded** when \(t_i>0\). Likewise a shore law is overloaded if it has at least one positive coordinate in \(u^\top N\). The restrictions in the separation statements refer to these definitions.

### Theorem 3. A principal submatrix certificate

Select one overloaded deletion law at each root of a nonempty set \(F\), and form
\[
 R_{ij}=Z_{ij}/t_i,\qquad R_F=R[F,F],\qquad
 B_F=(UN)[F,F]=D_t[F,F](I-R_F) .                               \tag{22}
\]
Only these rows of \(U\) are needed. Then a convex combination of the selected rows is a global dual **if and only if** \(\rho(R_F)\ge1\). This also holds with one selected row per root when a proposed combination originally used several at the same root, by averaging them at that root. In particular \(\det B_F\le0\) suffices. More generally failure of positivity of *any* principal minor suffices.

**Proof.** On the exterior all loads are already bounded. The remaining condition for mixture coefficients \(\gamma\) is \(\gamma^\top D_t(I-R_F)\le0\). If the spectral radius is below one the inverse geometric series is nonnegative and this is impossible for a nonzero nonnegative row. Otherwise take a nonnegative left Perron vector \(\pi\) and normalize \(\pi^\top D_t^{-1}\) to sum one. For the determinant test, when the radius is below one the determinant of \(I-sR_F\) stays positive from \(s=0\) to 1. Apply this also to subsets. \(\square\)

Here and in what follows the finite Perron assertion can be obtained by adding a positive constant to every entry. Normalizing multiplication on the simplex has a fixed point by Brouwer. Comparison in the weighted maximum norm with this positive eigenvector bounds all eigenvalue moduli by its eigenvalue. Pass to a subsequence as the constant goes to zero, using continuity of roots of the characteristic polynomial. Transpose for left vectors.

**Exact equality conditions.** Let \(u_*\) be the resulting probability and \(c=\sum_{i\in F}\pi_i/t_i\). Its centered loads are
\[
 (u_*^\top N)_j=
 \begin{cases}
  (1-\rho)\pi_j/c &j\in F,\\
  -\sum_{i\in F}\pi_i R_{ij}/c &j\notin F .
 \end{cases}                                                     \tag{23}
\]
Equality of the game with one holds precisely when some probability \(w\) is supported on the zero columns in (23), has \((Nw)_k=0\) on the union of the supports of the participating rows, and has nonnegative scores on the rest. Necessity follows by zero duality gap and sufficiency by pairing. For a positive tight pair one must have \(\rho=1\), no slack escaping the Perron support, and \(u_*=p\). In fact \(Rw=w\) on the selected rows with the full set of columns retained, so any subset passes exactly when it contains a nonempty class closed under positive slacks. Conjugate by \(D_w\) to get a stochastic transition on the full rows. In a subset without a closed class every state has a positive path out within \(|F|\) steps. The corresponding power has maximum row sum below one. A closed class instead gives eigenvalue one on its diagonal block.

If all vertices are used, the alternative \(\rho<1\) proves strict failure, since
\[
           UN=D_t-Z,\qquad T=(I-R)^{-1}D_t^{-1}U                 \tag{24}
\]
is a nonnegative inverse of \(N\) and \(T\mathbf1>0\). Thus the full test is an equivalence when all deletion laws exist, including the easy alternative \(t_i\le0\). The principal tests can use much less information.

A useful lower bound on the radius uses no eigenvalue computation. Choose a stochastic \(Q\) supported on the positive entries of \(R_F\) and a stationary law \(\nu\). If
\[
                 \sum_{ij}\nu_i Q_{ij}\log(R_{ij}/Q_{ij})\ge0,     \tag{25}
\]
omitting zero coefficients, the test passes. Indeed a radius below one gives \(h=(I-R_F)^{-1}\mathbf1>R_Fh\). Weighted arithmetic-geometric mean on the positive entries of each \(Q\)-row gives a strict upper bound on the sum in (25), namely \(\sum_{ij}\nu_iQ_{ij}\log(h_i/h_j)=0\). For a positive tight pair use \(h=w|_F\). Equality in (25) then requires and suffices that on every row of positive \(\nu\), **all** positive slack is included and \(Q_{ij}=R_{ij}w_j/w_i\). For rational data clearing denominators in the logarithmic sum gives an exact product comparison. In particular one may normalize the rows inside a closed class, giving the geometric mean of their sums. The full row sums for loss maximizers are \(1+(\eta_i-q+1)/t_i\).

### Theorem 4. Overlapping shores and the dimension of their laws

For each label \(a\) in a finite nonempty list \(\mathcal A\) take \(u^a\in\mathcal P_{S_a}\), and set
\[
 E_a=\{j:((u^a)^\top N)_j>0\}\subseteq B_a,\quad
 d_*=\operatorname{rank}(u^a)_a,\qquad r_*=\max_j|\{a:j\in E_a\}| .
\]
The following test uses arbitrary simultaneous deletions, including repeated exterior columns.
\[
 \boxed{\quad |\mathcal A|>r_*d_*\quad\Longrightarrow\quad v\le1 .\quad}
 \tag{26}
\]
In fact it is enough that **no** \(d_*\) columns meet every \(E_a\), even if the numerical inequality fails. Exterior sets \(B_a\) may replace \(E_a\) for a weaker test. In (26) the size of the union of row supports may replace \(d_*\).

**Proof.** For each target \(j\) take the convex hull \(C_j\) of the laws with \(j\notin E_a\). Every point in \(C_j\) passes column \(j\). The affine span of the laws has dimension \(d_*-1\), since all sum to one. Each collection of at most \(d_*\) hulls shares at least one listed law by the hitting assumption, which follows from (26) by counting. Hence all hulls intersect. For completeness, if a minimal empty intersection has \(m>d_*\) members, choose for each omitted member a point in all the others. The \(m\) points are affinely dependent. Separate positive and negative coefficients of a dependence and normalize them to produce two equal convex combinations on disjoint index sets. For each hull at least one combination lies inside it, a contradiction. A common point is a global dual. \(\square\)

**Rigidity.** For any common point \(p_*\), the zero-gap condition of (23) applies with its own centered loads and support. More precisely, at equality for any optimal column law \(w\) and each \(j\) with \(w_j>0\), *every* representation of \(p_*\) in \(C_j\) uses only laws binding at \(j\), because the average of nonpositive centered loads is zero. Their positive row supports are contained in the binding rows of \(w\). Conversely, these support restrictions together with nonnegative scores at the remaining rows give equality. At positive tightness the intersection is the singleton \(p\). For overloaded singleton deletions at different roots, a linear dependence alone suffices. Splitting it by signs gives two equal mixtures whose possible overload sets are disjoint. This directly explains the rank and Hall obstructions behind (P12), even when only some roots are available. The hitting test treats intersections between several exterior sets as well.

### 5.1. An unbounded number of necessary roots at each cutoff

Take \(C=I(l,d)\), \(l=qd+1,\ d\ge2\), and add a vertex \(a\) with \(0\to a\to\{1,\ldots,d+1\}\), retaining the interval. An excursion using \(a\) cannot return through length \(q\) since \(d+1+(q-2)d<l\). Strength is immediate. The core is prime by the interval argument. Vertex \(a\) splits it and cannot belong to a module with just one core vertex, since that core vertex has at least two old predecessors and \(a\) has just one. Unequal degrees at \(a\) give nonnormality, and both degree sequences vary. Uniform core laws give equality, with a strict exterior row and a slack exterior column. Pairing forces every dual to be uniform on \(C\) and zero at \(a\). The uniform law on all vertices fails at a column of indegree \(d+1\). The hereditary assertion is proved below.

**Claim.** The least size of an overloaded singleton family certifying by Theorem 3 is exactly \(l\). No such family of distinct roots certifies by linear dependence or failure of a system of distinct representatives.

For every \(i\in C\) take any dual on \(C-i\). It extends by zero at \(a\), since each remaining tail retains at least one old exit and hence has mass at most \(1/q\). The overload at \(i\) must be positive by uniqueness on \(C\). On the core the slack sums to the overload by regularity. Thus \(R_C\) is stochastic. Conversely every contributing law in any successful mixture must be supported on the core by uniqueness. Deletion of \(a\) itself can use only the uniform core dual, which does not overload \(a\).

We show that **every** deletion law on \(C-i\) has positive slack at \(i+d\). Translate \(i\) to 0 and denote the loads by \(L_j\). If \(L_d=1\), then
\[
                 L_{j+1}-L_j=u_{j+1}+(q-1)u_j-qu_{j-d}.          \tag{27}
\]
At \(j=d\) feasibility forces \(u_d=u_{d+1}=0\), \(L_{d+1}=1\) and \(u([1,d-1])=1/q\). Let \(s\) be the first positive location in this interval. Applying (27) through \(j=d+s-1\) forces zeros through \(d+s\). The interval \([d+s+1,(q-1)d+s]\) consists of \(q-2\) blocks of length \(d\), each of mass at most \(1/q\) by its next column. The remaining tail \([(q-1)d+s+1,qd]\) has mass at most \((1-u_s)/q\) by column \(s\). The total is strictly less than one, impossible.

Every core column binds in a successful mixture, so a participating \(i\) forces \(i+d\) to participate. This is a Hamilton cycle since \(\gcd(l,d)=1\). A dependence would give a successful mixture on strictly fewer than \(l\) roots by splitting signs, as there are only \(l\) possible overloaded roots. Full row rank implies a nonzero square minor of maximal row size, whose determinant supplies distinct representatives. This proves the claim. The qualification on overload is essential because the deletion at \(a\) already gives a global law.

For heredity only subsets containing \(a\) and some old points need attention. If 0 is absent, extend an old dual. If 0 retains an old exit, every old dual puts at most \(1/q\) at 0 and again extends. Otherwise all positions \(1,\ldots,d\) are absent. Put \(a\) immediately after 0. Its only possible exit is \(d+1\), and no old interval crossing 0 reaches beyond the missing positions. Thus every nonempty row is an initial segment in the forward order. When sinkless, following last exits cannot complete a turn in \(q\) steps. A first completion could shorten its last step to the starting vertex, contradicting freeness. The disjoint-interval averaging proof of §4.1 now applies.

The same family admits a reduction of its **whole loss profile** to the interval. Let \(c_i\) be as in (19). On the unextended interval take the probability polytope
\[
 \mathcal L=\{x\in\Delta_C:(M_C^\top x)_j\le1\ (j\ne1),\quad x_1+q x_0\le1\}.
\]
Then
\[
 \eta_a=q-q/l,\qquad
 \eta_i=q-qc_i\ (i\in C\setminus\{1\}),\qquad
 \eta_1=q-q\min_{x\in\mathcal L}(x_0+x_1).                       \tag{27a}
\]
As after (9), one can take a finite minimum of Cramer ratios by using the modified column at 1 in the last formula. Indeed the full outdegree is \(d\) plus one at 0 and \(a\) only. At deletion \(a\) the core law is unique. At any other deletion except 1, transferring all mass from \(a\) to 1 does not increase any core load. The exits of 1 are \(2,\ldots,d+1\) and its diagonal costs less than the arrival from \(a\). Conversely every core deletion law extends as shown above. At deletion 1 simply relabel \(a\) as 1. Its remaining exits are exactly the old exits of 1 and its sole predecessor is 0. This gives precisely \(\mathcal L\) and proves (27a).

### 5.2. Two roots suffice despite an SDR

On the cycle of length \(2q+8\) add \(r\to6\) for \(0\le r\le4\). Every simple cycle uses at most one added arc and has length at least \(2q+3\). A proper nonsingleton module must lie in some two-head row \(\{r+1,6\}\), split by 7. The graph is strong, irregular in both directions and nonnormal at 6. Its all-vertex uniform dual fails since \(1+6q>2q+8\). For an overloaded deletion \(i\ne6\) the unique predecessor must have mass above \(1/q\), so it has no other exit. These representatives are distinct and avoid \(0,\ldots,5\), leaving all possible predecessors of 6 available for that root.

Take \(R_0=\{6,8,\ldots,6+2q\}\), \(r,s\) distinct in \(R_0\). For deletion \(r+1\) put \(3/(2q)\) at \(r\), zero at \(s\), and divide the remainder equally among the other \(q-1\) elements of \(R_0\). Exchange \(r,s\) for deletion \(s+1\). The selected tails have distinct singleton heads disjoint from \(R_0\). Each filler has mass strictly below \(1/q\), so the two overloads are \(1/2\), the cross-slacks are one and all other loads are strictly below one. The active determinant is \(-3/4\). Equal mixing proves strict slack. No one overloaded row suffices.

### 5.3. A multi-deletion certificate when singleton overloads are impossible

Use \(g\) cyclic phases. In each phase take six groups indexed in order by
\[
                  01,\ 12,\ 23,\ 30,\ 02,\ 13 .
\]
A group has two points, except in phase zero where it has six. Give the first point of each of the first four groups mark \(j=0,1,2,3\), in order. A marked point sends to the three groups of the next phase whose pair contains its mark. In each of the final two groups the first point sends to the whole next phase except group number 5 (groups numbered from zero). Every second point sends to the whole next phase. In phase zero the four additional points of each group send to the next phase omitting respectively groups \(1,2,3,4\).

All arcs advance one phase. Full rows allow passage to any next phase, and every row reaches a full row. This gives freeness and strength. A proper module fits within one phase by an exterior predecessor. Different groups have different marked predecessors. Members of one group have distinct external rows. Thus the graph is prime. A column in group 0 of phase one has indegree \(2+32=34\) on \(12g+24\) vertices. Its outdegree is at most 12, and \(1+34q>12g+24\). This proves nonnormality and the uniform obstruction. Other phases have smaller indegrees, and row sizes also differ.

Every target has an incoming twin, so a singleton overload would also violate the twin column. For each group \(B\) delete the whole group. Put \(s=3/(5q)\) on each of its two marked predecessors and spread the remainder uniformly over the other marked points outside \(B\). Each filler has mass at most \(f=(1-2s)/(4q+1)\). Every group has a unique pair of marked predecessors across the entire graph. Consequently the deleted loads are \(6/5\) and all other loads are at most \(q(s+f)+s<1\), the latter inequality reducing to \(3q^2-4q-3>0\). The \(6g\) laws have disjoint overload sets and rank at most \(4g\). Theorem 4 applies. In fact every common point gives strictly subunit loads by its representation avoiding each target. This separates the overlapping-shore criterion from all genuine singleton overload tests. A uniform law restricted to the marks would also suffice. No separation from that unrestricted choice is asserted.


## 6. The simplex average and the margin

Assume all deletion polytopes are nonempty. In this section we consider either an induced-minimal failure or a positive tight pair. In the latter case there is no inverse \(N^{-1}\). The distinction is important for the averaging law. Define
\[
       \eta_i(u^i)=q-1-t_i+Z_i(V),\qquad D=q-1,\qquad
       \eta_*=\min_i\eta_i,\quad s_i=\eta_i-\eta_* .               \tag{28}
\]
Here \(\eta_i\) without an argument always denotes the **maximum** of \(\eta_i(u^i)\) on that deletion.

### Theorem 5. Conservation with the simplex coefficients

For **every** simultaneous choice of deletion laws there is a probability \(\gamma\) with
\[
 \gamma^\top U=p^\top,\qquad
 \gamma^\top(D_t-Z)=\varepsilon\mathbf1^\top,\qquad
 \sum_i\gamma_i\eta_i(u^i)=D-n\varepsilon .                         \tag{29}
\]
At a failure it is unique, and
\[
 \gamma_i=\frac{\varepsilon+\sum_k\gamma_k Z_{ki}}{t_i}
 \ge \varepsilon/t_i,\qquad \gamma_i\le1-p_i .                      \tag{30}
\]
At positive equality all solutions are obtained by taking a stationary probability \(\pi\) of \(D_w^{-1}R D_w\) and normalizing \(\gamma_i=\mathrm{const}\cdot\pi_i/(w_i t_i)\). The upper bound in (30) still holds.

**Proof.** In a failure \(Rw<w\) by (6), so the matrix conjugated by \(D_w\) with the inverse on the left has maximum row sum below one. Thus \((D_t-Z)^{-1}\ge D_t^{-1}\) and its determinant is positive by the same continuity argument as in Theorem 3. Equation (24) gives \(\det U\) the sign of \(\det N\) and
\[
       \gamma^\top=\varepsilon\mathbf1^\top(D_t-Z)^{-1},\qquad
       \gamma^\top U=\varepsilon\mathbf1^\top T=p^\top .
\]
Testing on \(\mathbf1\) normalizes the coefficients. At equality \(Rw=w\) and the conjugate is stochastic. A stationary law exists by taking a limit of Cesàro averages. Undoing the conjugation gives precisely the stated nonnegative left null vectors of \(D_t-Z\). Their mixtures of \(U\) are duals and hence equal \(p\). Conversely a representation of \(p\) must give such a null vector. Now \(u^i_i=0\) implies \(p_i\le1-\gamma_i\). Multiplying the middle identity of (29) by \(\mathbf1\) proves the loss identity. Equivalently \(q p^\top d=nv-1\). \(\square\)

**A sharp replacement for the single minimum.** Choose a loss maximizer at every root. With exactly those choices the actual mean of the optimized \(\eta_i\) is \(D-n\varepsilon\). A version requiring no knowledge of \(p,w\) is to find \(\gamma\in\Delta\) for which \(\gamma^\top(D_t-Z)\) is constant across columns and \(\gamma^\top\eta\ge D\). The constant is \((D-\gamma^\top\eta)/n\), so the mixture is a dual. This always works at positive equality, for *any* maximizing choices, even on (10)–(13). In a failure no such coefficients exist. Thus this replacement is exact on the domain of Target 3. It is a simultaneous linear feasibility test. The column equations are necessary for this particular inference. Concentrating \(\gamma\) at a maximum of \(w\) at positive equality passes the scalar test by §2, yet the resulting single row still overloads its own column.

There is also an exact description of what is lost by fixing the averaging law. For any probability \(\mu\), with the same maximizing choices,
\[
 \begin{aligned}
 \mu^\top\eta
 &=D-n\varepsilon+\sum_i(\mu_i-\gamma_i)s_i,\\
 &=D-\varepsilon\sum_i\mu_i/w_i
       -\sum_{ij}\frac{\mu_i Z_{ij}}{w_i}(w_j-w_i).
 \end{aligned}                                                    \tag{31}
\]
The second identity follows by substituting \(t_iw_i=\varepsilon+Z_iw\). In particular for \(\mu=w\) the last sum is \(\sum_{ij}Z_{ij}(w_j-w_i)\). For \(\mu=p\) the factors \(p_i/w_i\) remain. Even at positive equality these are not generally the conserving laws. In (10), \(w=p\) gives forward and reverse means \(34057/19125\) and \(30347/19125\), respectively, both strictly above one.

For any positive \(\mu\), a concrete comparison stronger than the minimum alone is
\[
 \mu^\top\eta\ \ge\ \eta_*+
    \min_i\frac{\mu_i}{1-p_i}\,(D-n\varepsilon-\eta_*) .           \tag{32}
\]
Indeed \(s_i\ge0\) and (30) bounds \(\gamma_i\). Equality requires \(\mu_i=(\min_j\mu_j/(1-p_j))\gamma_i\) whenever \(s_i>0\). At a failure this strictly improves the floor \(\eta_*\) whenever the losses differ. It is data dependent. We have no positive lower bound depending only on \(q\) for these two prescribed means in a hypothetical failure.

### Corollary 6. A dispersion term in the margin

At an induced-minimal failure put \(\delta=D-\eta_*\), and for each \(i\) choose a loss maximizer with the smallest possible \(t_i\). All these choices are compact optimizations and \(t_i>0\). Then
\[
 \boxed{\quad
 \frac1\varepsilon=
 \frac{n+\sum_i s_i/t_i+
       \varepsilon^{-1}\sum_{ki}\gamma_k Z_{ki}s_i/t_i}{\delta}
 \ \ge\ \frac{n+\sum_i s_i/t_i}{\delta}
 \ \ge\ \frac{n+\sum_i s_i/D}{\delta}.
 \quad}                                                         \tag{33}
\]
In particular \(\varepsilon\le\delta/(n+\sum_i s_i/t_i)\). The first inequality is strict exactly when a positive slack enters some root with \(s_i>0\). The second is strict exactly when \(t_i<D\) at some such root. Both sharpen the old \(n/\delta\) reciprocal bound if the losses are nonconstant. The weight-sensitive bound \(\varepsilon\le m\delta\) and (8) may be taken simultaneously. No dominance over (8) is needed.

**Proof.** Equation (29) gives \(\delta=n\varepsilon+\gamma^\top s>0\). Substitute (30). Strict positivity of the coefficients gives exactly the stated tests. For completeness \(\eta_i>0\) here. A zero loss would require all internal columns to bind and \(u(I_i)=1\), since the loss is the sum of these slacks and \(q(1-u(I_i))\). The internal solution would be strictly positive by the adjugate congruence. An exit of \(i\) lies outside \(I_i\), a contradiction. \(\square\)

An additional local bound can be used before solving for \(\gamma\). For each \(i\), let \(a_i\) maximize \((\eta_i(u)-\eta_*)/t_i(u)\) over all its deletion laws. Here \(a_i\) denotes the maximum value. Repeating (29) with these independent choices, all numerators are nonnegative since the maximum is nonnegative. Hence
\[
                    \varepsilon^{-1}\ge(n+\sum_i a_i)/\delta .   \tag{34}
\]
This dominates the first lower bound in (33) without its remainder. Equality is equivalent to absence of incoming slack at every root with \(a_i>0\) for the maximizing choices. The quotient is a linear program by the normalization in the next section.

## 7. Dual prices and a strict two-step improvement of (P12)

All assertions involving \(T\) now assume induced-minimal failure. For root \(i\) rescale \(a=u/t_i\). Then
\[
 \mathcal A_i=\{a\ge0:a_i=0,\ (a^\top N)_i=1,\
            (a^\top N)_k\le0\ (k\ne i)\},\qquad
 R_{ik}=-(a^\top N)_k\quad(k\ne i).                               \tag{35}
\]
The inverse is \(u=a/a(V)\), with \(t_i=1/a(V)\). These polytopes are compact because every \(t_i\) has a positive minimum. For any vector \(c\) the precise dual is
\[
 \mathcal H_i(c)=\max_{a\in\mathcal A_i}a^\top c
 =\min\{\beta:\ \beta\in\mathbb R,\ y\ge0,\ y_i=0,\
             (\beta N_{:i}+Ny)_k\ge c_k\ (k\ne i)\}.               \tag{36}
\]
Indeed the equality constraint contributes the free multiplier and the other columns contribute the nonnegative ones. Multiplication by a feasible \(a\) gives weak duality and LP duality gives equality. The gap vanishes exactly when positive coordinates of \(a\) meet equality and \(y\) vanishes wherever the off-root load is negative. Taking \(c=e_j\) dualizes each summand of (P12). Formula (34) uses \(-N\mathbf1+(D-\eta_*)\mathbf1\) as \(c\).

### Theorem 7. Two optimizations suffice for strict improvement whenever possible

Define \(L^0=0\) and use the following formula just twice, for \(h=0,1\).
\[
 \begin{aligned}
 L^{h+1}_{ij}
 &=\max_{a\in\mathcal A_i}\left(a_j+\sum_{k\ne i}R_{ik}L^h_{kj}\right)
   =L^h_{ij}+\mathcal H_i(e_j-NL^h_{:j}),\\
 0&\le L^1\le L^2\le T,\qquad
 \varepsilon^{-1}\ge\sum_{ij}L^2_{ij}\ge\sum_{ij}L^1_{ij}.
 \end{aligned}                                                   \tag{37}
\]
The last comparison is **strict unless (P12) is exact in total**. Equality in that comparison, \(L^1=T\), vanishing of every \(T_{ii}\), and positive tightness of every one-vertex deletion are equivalent. In this exception every deletion polytope is a singleton. For any entry the upper equality \(L^{h+1}_{ij}=T_{ij}\) holds exactly when some action in (35) has all its positive slack at \(k\) with \(L^h_{kj}=T_{kj}\).

**Proof.** The identity \(a^\top N T=a^\top\) gives
\[
 T_{ij}=a_j+\sum_{k\ne i}R_{ik}T_{kj}
 \quad\text{for every admissible }a .                             \tag{38}
\]
Monotonicity gives the bounds and subtracting gives the equality test by compactness. Column summation of \(L^1\) gives precisely the earlier (P12) right side divided by \(\varepsilon\). If the totals of the two arrays agree, they coincide entrywise. For each fixed column choose maximizing rows in the second calculation. Then \(L^1_{:j}=D_t^{-1}U_{:j}+RL^1_{:j}\) for this selection. The inverse of \(I-R\) exists by (24), so this column equals \(T_{:j}\). This finite argument uses no limiting improvement procedure.

Now \(L^1_{ii}=0\). If \(T_{ii}=0\), (38) at \(j=i\) and strict off-diagonal positivity force \(R_{ik}=0\) for every action. Thus \(a=T_{i:}^\top\) and the deletion polytope is a singleton. Row \(i\) and column \(i\) of \(T\), restricted and separately normalized, give positive tight laws on the deletion, by \(TN=NT=I\). Conversely positive tightness makes \(N_{C_i}\) singular, so \(T_{ii}=0\) by the cofactor formula. These facts give all implications. \(\square\)

**Arithmetic of the exact exception.** If all these diagonals vanish, then
\[
 \begin{aligned}
 q^2&\mid 2(n-2),\qquad
 d_i^++d_i^-\equiv e-(n-2)/q\pmod q,\\
 n&\equiv\sum_{k=0}^{q}(-q)^k(n-k-1)\,\mathbf1^\top A^k\mathbf1
                                      \pmod {q^{q+1}},
 \end{aligned}                                                    \tag{39}
\]
where \(e\) is the arc count. Indeed on each deletion \(\mathbf1^\top M_{C_i}^{-1}\mathbf1=1\). Truncate the geometric inverse modulo \(q^2\) to get \(1\equiv n-1-q(e-d_i^+-d_i^-)\). Thus \(q\mid n-2\) and summing yields \(q^2\mid n(n-2)\), equivalent here to the first condition. Modulo \(q^{q+1}\) keep the terms through degree \(q\). Each such walk has distinct vertices by freeness, surviving exactly \(n-k-1\) deletions. This gives the second line. No primality of the modulus is assumed.

### 7.1. Using the opposite orientation and the arc budget

Take the entrywise maximum \(L\) of \(L^2\) and the transpose of its reverse counterpart. Both are lower bounds on the same \(T\). Thus \(p_j\ge\varepsilon\sum_i L_{ij}\) and \(w_i\ge\varepsilon\sum_j L_{ij}\). For a least-order, least-arc failure a second simultaneous estimate is
\[
 \frac1\varepsilon\ \ge\
 \max\left\{\sum_{ij}L_{ij},\
      e-n+\operatorname{tr}L+\sum_{i\to j}(qL_{ji}-1)_+\right\}.   \tag{40}
\]
Indeed deleting \(i\to j\) when \(qT_{ji}<1\) gives the nonnegative inverse \(T+qTe_i e_j^\top T/(1-qT_{ji})\) and hence another failure. Thus \(qT_{ji}\ge1\). Tracing \(NT=I\) gives the second expression with \(T\) in place of \(L\) and equality. Equality in that lower estimate requires exactly that the diagonal entries be exact and that each arc either have \(qT_{ji}=1\) or be exact in \(L\). In particular \(\varepsilon^{-1}>e-n\), since a zero diagonal forces \(n\equiv2\bmod q\) whereas an arc equality forces \(\det N\equiv1-n\equiv0\bmod q\). The sum bound and (33)–(34) can be combined by maximum. Every positive reciprocal lower bound gives its reciprocal as an upper bound on \(\varepsilon\).

There is a direct link to the two-sided matrix method of Pillar 22. For any forward and reverse proper-shore laws \(u,v'\), split \(N^\top u=b-z,\ Nv'=c-h\) into positive and negative parts. Then
\[
 b^\top T c = u^\top N v' + u^\top h+z^\top v'+z^\top T h .       \tag{41}
\]
Expand using \(b=N^\top u+z,\ c=Nv'+h\). The last term is bounded below by \(z^\top Lh\), with equality precisely when the entries on its positive rectangle are exact. This keeps both selected shores and their slacks in the same inverse. The bilinear term \(u^\top N v'\) is signed.


## 8. Conservation on arbitrary shores

Fix a positive equalizing column law at \(v=1+\varepsilon\). For every shore in (3) choose an optimizing law and let
\[
 \begin{aligned}
 c^{S,B}_j&=
 \begin{cases}
 1-(M^\top u)_j &j\in S,\\
 q(1-u(I_j)) &j\in B,\\
 0 &\text{otherwise},
 \end{cases}\\
 W(S,B)&=\sum_j(w_j-m)c^{S,B}_j .
 \end{aligned}
\]
Thus \(c\ge0,\ \sum c_j=\eta(S,B)\). The exact version of Pillar 60, (B5), is
\[
        w(S)+q w(B)-1-\varepsilon=m\eta(S,B)+W(S,B).              \tag{42}
\]
This follows by subtracting \(u^\top Mw\) from the first two terms. Although the optimizing face may have several points, \(W\) is constant on that face. For any probability \(\lambda\) on any list of such shores let \(f_j=\sum_a\lambda_a([j\in S_a]+q[j\in B_a])\). Summation gives
\[
 \begin{aligned}
 \varepsilon
   &=\sum_j w_j(f_j-1)-m\sum_a\lambda_a\eta(S_a,B_a)
                         -\sum_a\lambda_a W(S_a,B_a),\\
 \varepsilon
   &=D\,\mu^\top w-m\,\mu^\top\eta-\sum_i\mu_i W(C_i,\{i\})
                       \qquad\text{for singleton deletions}.      \tag{43}
 \end{aligned}
\]
In the second line the first term is \(D\sum_i w_i^2\) for \(\mu=w\) and \(D p^\top w\) for \(\mu=p\). Dropping the last term is sharp exactly when all positively weighted shores have every positive loss coefficient at a minimum coordinate. This describes both the benefit and the expense of averaging. Large losses away from minima also receive a larger first term.

### 8.1. All least corner cuts, with the remainder retained

For a root \(x\) minimize \(w(\partial_x S)\) on \(S\subseteq V\setminus(I_x\cup\{x\})\), where
\(\partial_x S=(O_x\cup\bigcup_{i\in S}O_i)\setminus S\).
Write \(K_x\) for the least minimizer, \(B_x=\partial_x K_x\), \(\kappa_x=w(B_x)\), \(k_x=w(K_x)\), \(g_x=w(O_x)-\kappa_x\). The boundary weight is submodular because the weight of the union of the fixed set \(O_x\) and the closed neighborhoods indexed by \(S\) is submodular, and one subtracts \(w(S)\). Thus intersections preserve optimality.

At a failure \(g_x>0\). Indeed use the feasible sets of vertices reached in positive lengths through \(j\), \(0\le j\le q-1\), with the first set empty. Freeness keeps these away from \(x,I_x\), and the \(q\) successive boundary shells are disjoint and miss \(x\). Consequently \(q\kappa_x\le1-w_x<q w(O_x)\), and \(K_x\ne\varnothing\). Write \(\eta_x^K=\eta(K_x,B_x)\), \(W_x^K=W(K_x,B_x)\). For **any** averaging law \(\mu\),
\[
 \begin{aligned}
 k_x&=w_x+qg_x+m\eta_x^K+W_x^K,\\
 \sum_x\mu_x k_x
   &=\mu^\top w+q\sum_x\mu_x g_x+m\sum_x\mu_x\eta_x^K
                                  +\sum_x\mu_x W_x^K .             \tag{44}
 \end{aligned}
\]
Substitute \(v=w_x+qw(O_x)\) in (42). In the notation of Pillar 60, (B9), the term \(qg_x\) is \(q(\varepsilon+P_x+Z_x)/(q-1)\), by substituting \(P_x=A_2^w(x)-(q-1)\kappa_x\) and \(Z_x=1-w_x-w(O_x)-A_2^w(x)\). This use of \(Z_x\) is separate from the matrix of deletion slacks.

For the cancellation at \(\mu=w\), mark \(x\to y\) when \(y\in K_x\). Put a marked pair in \(R_0\) if \(x\) receives from \(K_y\), and in \(D_0\) otherwise. The tails \(R_0^x\) of pairs in \(R_0\) ending at \(x\) lie in \(I_x\cap B_x\). Put \(L_x=w(B_x\setminus((O_x\setminus K_x)\cup R_0^x))\). The two removed sets are disjoint by orientation. Thus \(g_x=w(O_x\cap K_x)-w(R_0^x)-L_x\). The two marginals on \(R_0\) cancel under \(w\), proving the exact refinement of (B11),
\[
 \sum_x w_x k_x=\|w\|_2^2+
 q\big((w\otimes w)(D_0)-\sum_x w_x L_x\big)
           +m\sum_x w_x\eta_x^K+\sum_x w_x W_x^K .                \tag{45}
\]
At \(\mu=p\) the extra signed term before multiplication by \(q\) is
\(\sum_{(x,y)\in R_0}(p_xw_y-w_xp_y)\), with \(D_0\) counted under \(p\otimes w\).

For the intermediate layers use \(S_1=K_x\cap O_x\), \(S_{j+1}=K_x\cap(S_j\cup\partial_x S_j)\), \(a_j=w(S_j)\). The first set is nonempty since \(g_x>0\). Let \(E_j\) be the part of \(B_x\) reached through \(j+1\) positive steps and \(B_j'=(S_{j+1}\setminus S_j)\cup E_j\). Then for \(1\le j\le q-2\)
\[
 a_{j+1}-a_j \ge w(B_x\setminus E_j)+
 \max\left(0,\frac{w_x+qg_x+m\eta(S_j,B_j')+W(S_j,B_j')-a_j}{q}\right).
                                                                    \tag{46}
\]
Every \(S_j\) is reached through \(j\) steps, so \(B_j'\) contains its exterior successors and \(\partial_x S_j\). The cut inequality gives the first term. Inserting \(B_j'\) into (42) gives the second branch exactly. For a minimum-order failure a nonsingleton shore has strictly positive loss. Otherwise the internal solution binds everywhere and is positive by congruence, and every member hits every exterior head. Such a shore admits no short exterior excursion and contradicts §1.

### 8.2. A simultaneous packing of shore inequalities

The scalar sum in (43) can be strengthened by keeping separate demands for each column of the inverse. Take a finite menu of arbitrary proper-shore laws at an induced-minimal failure. Write \(N^\top u^a=b^a-z^a\) as the disjoint positive and negative parts. The positive part is nonzero by pairing with \(w\). For \(H\ge0\), \(H\le T\) entrywise, and \(h\ge0\), define
\[
 \begin{aligned}
 F_j(h,H)&=\max_{\theta\ge0,\ \sum_a\theta_a b^a\le h}
        \sum_a\theta_a\big(u_j^a+(z^a)^\top H_{:j}\big)\\
 &=\min_{y\ge0}\{h^\top y:(b^a)^\top y\ge
                  u_j^a+(z^a)^\top H_{:j}\text{ for all }a\}
 \ \le\ h^\top T_{:j}.                                            \tag{47}
 \end{aligned}
\]
Duality gives the middle equality. The difference from the upper bound for a feasible packing is exactly
\[
 (h-\sum_a\theta_a b^a)^\top T_{:j}
       +\sum_a\theta_a(z^a)^\top(T-H)_{:j},                         \tag{48}
\]
by multiplying the residual identities by \(T\). This proves sharpness conditions term by term. One may use all vertices of each shore polytope **after splitting by the signs of exterior loads**. On each resulting polytope the demand and reward are affine, so a convex decomposition splits the packing variable with no change. The split is needed because the positive part is nonlinear.

In particular, take \(h=\mathbf1,\ H=L^1\) and include the singleton actions. The singleton packing alone separates by root, giving \(\sum_i L^2_{ij}\) at column \(j\). Adding other shores can only raise the bound. Thus
\[
           \varepsilon^{-1}\ge\sum_j F_j(\mathbf1,L^1)
                         \ge\sum_{ij}L^2_{ij}.                    \tag{49}
\]
For example a strict improvement at column \(j\) occurs precisely when the vector \(L^2_{:j}\) violates at least one additional inequality in the dual of (47). Indeed singleton demands force every dual entry individually at least \(L^2_{ij}\), and the objective is their sum. This is a finite separation test for whether a proposed new shore adds information. No strict gain is claimed if the singleton bound has exhausted that column.

The same construction applies to actual corner cuts and their layers from (44)–(46), simultaneously with the transpose constraints in (41). A different packing is allowed for each column. Imposing a single common packing would weaken (49).


## 9. Exact verification and scope of the calculations

The [standalone verifier](verify_astra_datg70.py) uses Python integers and rational numbers. Its linear programs use a two-phase dictionary with integer entries and a common denominator. The proof of optimality of every returned answer is independent of how the pivot sequence was chosen. The program tests primal and dual feasibility against the original matrix and equality of their objectives. For (4) it also tests the minimum of the priced degrees, complementary slackness and the sum of the actual shore coefficients. For the game it maximizes mass under \(M^\top u\le\mathbf1\) and minimizes cost under \(Mw\ge\mathbf1\). Normalizing the two solutions gives the same game value by reciprocity. The following are finite checks. The proofs of the parameterized results do not rely on extrapolation from them.

### 9.1. The endpoint

In vertex order the complete loss profiles for (10) are
\[
\begin{aligned}
 \eta^+&=(23/25,1,11/25,1,19/9,7/3,13/9,17/9,31/25),\\
 \eta^-&=(19/25,7/5,1,27/25,5/3,19/9,11/9,39/25,1).
\end{aligned}                                                     \tag{50}
\]
For example the first entries give (12) by (3). In the repetition construction the verifier checks both minimizing deletions through \(k=12\) (order 33), and all deletions in both orientations through \(k=3\). It verifies freeness, diameter, primality by pair closure, the two strict antichains, irregularity and nonnormality. Direct proper-subset testing supplies another check on primality of the seed.

Two additional finite searches test sensitivity to the choice of arcs.

* Reverse one cyclic triangle of (10), trying each of the 27 such triples. Five resulting tournaments have positive equalizers, all five are prime and one fails the target in both orientations.
* Try all \(2^9\) sign patterns for one ordered added pair, restricting to the positive sign sum \(t=\sum_i\sigma_i a_i\). Exactly 256 qualify, since the total is odd and reversing signs negates the sum. The pair has weights \((t,t)\) by the kernel calculation in §3.2. Exactly 255 are prime. All their deletion values were computed in both orientations. Thirteen have a tied minimum and the other 242 fail in both orientations. The prescribed \(w=p\) mean is at least one in both orientations in this finite list.

These are labeled counts, with no isomorphism quotient. No claim about cutoffs greater than two follows from them.

### 9.2. Other graphs and earlier constructions

Here is the coverage of the parameter checks. For rotation-invariant inputs only the indicated orbit representatives are needed. The program prints the numerical profiles for the earlier damaged graphs and the exceptional endpoint examples. Equations (3)–(4) specify both LP values for every displayed loss.

| Model | Coverage and results |
|---|---|
| Interval, (18), (19), (21), §5.1 | Cutoffs 2 through 8 and interval steps 1 through 3 where applicable. The verifier compares 973 deletion calculations, counting one root per bare interval. It checks every root in each substituted or extended graph and independent optimizations for (19) and (27a). |
| Variable exits in §5.1 | For degree two, all five subsets of \(\{1,2,3,4\}\) of size at least three at every cutoff 2 through 8. All are strong prime irregular nonnormal tight examples with exterior mass zero. |
| [Pillar 23, §4](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) | Balanced reversals at their free endpoint, with interval parameter \(t=1,2,3\), of orders 19, 31, 43. In both orientations every nonsingleton-slot vertex has loss 1. The remaining singleton losses are respectively \(53/39,9/5,11/5\). |
| Pillar 23, §2 | Depth three, every deletion, cutoffs 2 through 5. Strict slack with positive laws. At the two ends of this range the values are \(6553/6555\) and \(728937719/728939889\). |
| Pillar 15, §7.1 | The damaged cyclic square, deleting \((i,1)\to(i+1,0)\) at every join. All local coordinates in one block at cutoffs 2 through 5. This samples the construction also below the stated range of its packing separation. All four games are slack. |
| Pillar 22, §6 | Outer length \(g\), internal \(g\)-cycles, cutoffs 2 through 5. All old local coordinates and one marker for the marker graphs, and every vertex of the chain graphs. The markers are slack throughout. The chain at the lower endpoint is tight with loss profile \((2,4/3,2,16/9,\ldots,16/9)\) of length ten. The other sampled chains are slack. |
| Theorems 3 and 4 | Two-root certificates at cutoffs 2 through 9 and group deletions through 7. Pair closure, distances, degrees and loads are checked on the actual graphs. |
| Conservation | The seed, its reverse, the three-pair extension, and the single expanded cycle slot through cutoff 7. The checks include a probability in the left kernel of the residual matrix, both prescribed means, proper shores and the zero-gap identities. Every eligible corner set is enumerated for the seed, its reverse and the single expanded cycle slot through cutoff 5. |

For clarity on the source comparisons, the marker in block \(i\) receives only from the previous block's designation and copies the original exits of its own designation. The chain starts at an omission in block zero, has \(q-1\) new points, and exits early to a fixed nonomitted point of block one. Its last point sends to all old points except one omission per block. The balanced reversal uses \(I(3q+1,3)\) with its first \(3q\) slots expanded into \(I(qt+1,t)\), reversing the marked arcs of increment two modulo \(3q\). It contains a triangle through marks in slots 0 and 2 and an unmarked vertex of slot 1. Hence this last model is inadmissible above the endpoint. The damaged depth-three example uses two neighboring expanded slots, each formed by nesting three cycles at slot zero, with the arc between the innermost marks removed. These distinctions prevent a boundary saddle or a strict game from being counted as a positive tight pair.

The formal matrix check for (37) is separate from every graph assertion. For orders \(3,\ldots,13\) take \(B=J-aI\), \(a=n-1\) or \(n-1/2\). The inverse is \((J/(n-a)-I)/a\). A normalized action at \(i\) is zero there, sums to one because its overload is one, and has each other coordinate at least \(1/a\). Thus the vertices put the remaining mass at one coordinate. Exhausting these actions checks both the exact and strict branches of (37). Through order seven the verifier independently solves the prices in (36) and the packing in (47), adding laws uniform outside each pair of deleted indices. These matrices do not represent graph counterexamples.

### 9.3. Reproduction

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg70_deletion_loss_eta_and_simplex_strike4_allq/verify_astra_datg70.py
~~~

The timed run on this host exited 0, with zero warnings, 28.48 seconds elapsed and 15,312 KiB peak resident memory. A directory scan found no bytecode cache. These measurements concern the finite run. The mathematical results above are paper proofs.

## 10. The remaining obstruction

The universal minimum-weight assertion is **false at equality**. The failure occurs already on a prime graph satisfying both antichains, the diameter condition, positive equalizers and hereditary weighted CH. We have an infinite sequence at one cutoff. We do **not** have a positive tight counterfamily for every cutoff, or a decision on that stronger existence question above the endpoint. Theorem 2 limits one route to such a construction. Separately, the all-cutoff examples of §5 establish separations of certificate requirements, with their support restrictions made explicit.

A precise remaining question can be phrased without reference to an unknown positive equalizer. At a fixed cutoff consider free graphs of order greater than one for which all proper induced subgraphs pass. Choose one loss-maximizing law independently on each one-vertex deletion. Is it impossible that
\[
              t_i>0\ \text{for all }i,\qquad
              \rho(D_t^{-1}Z)<1\ ?                              \tag{51}
\]
A single such selection yields a strict failure by (24). Conversely any failure contains an induced-minimal one, where **every** selection has (51). Thus exclusion is equivalent to the unrestricted bound. An equivalent finite feasibility formulation on these graphs asks for a common mixture with constant centered loads and loss mean at least \(q-1\) whenever a positive pair exists at \(v\ge1\), as in §6. This formulation retains the column equations that the one-root scalar test discards.

At global minimum order and then minimum arc count the same graph would have to meet §1 in both directions. It would have to satisfy the applicable bounds in (33)–(41) and (43)–(49), evade the hitting condition of Theorem 4 for every menu of shores, and either improve strictly over (P12) by (37) or satisfy all the congruences (39). Neither degree sequence could be constant. In fact constant outdegree \(d\) would give \(\varepsilon^{-1}=n/(1+qd-n)\le n\) by (2). If \(d\ge2\) this conflicts with \(\varepsilon^{-1}>e-n\) from (40), and if \(d=1\) strength gives a cycle. Reverse for indegrees. Ordinary nonnormality is not a premise of this reduction.

A more local sufficient goal is to show that under these minimality restrictions, in one orientation some nonempty collection of overloaded roots admits a stationary flow meeting (25), or that a shore menu must evade every hitting set of size at most its row rank. The unbounded example of §5.1 cautions against fixing a small number of genuinely overloaded roots in advance. The present results do not exclude (51). **Unrestricted weighted and literal Caccetta–Häggkvist remain open.**

