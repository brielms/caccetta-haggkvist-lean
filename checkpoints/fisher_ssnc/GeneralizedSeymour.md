# Weighted generalized Seymour at every girth cutoff

For a finite nonempty digraph with no positive closed walk of length at most \(q\), \(q\ge3\), every nonnegative real weight vector \(w\) has a vertex \(u\) satisfying
\[
 w(B^+_{q-1}(u)\setminus\{u\})\ \ge\ R(q)\,w(N^+(u)).
\]
Here \(B^+_j(u)\) is the closed out-ball of radius \(j\). Taking unit weights gives the cardinality theorem. A second theorem gives one probability density \(p\) such that, simultaneously for every vertex \(z\),
\[
 p(z)+R(q)\,p(N^-(z))+p(N^+(z))\le1.
\]
With \(A_{ij}=1\) for \(i\to j\), this states \(\min_{p\in\Delta}\max_z (p^\top(I+R(q)A+A^\top))_z\le1\). The proof also gives \(1+R(q)d^+(u)+d^-(u)\le |V|\) at a single vertex. Consequently a common lower bound \(r\) on both degrees satisfies \((R(q)+1)r<|V|\). [Project-facing theorems](AllQGrowth.lean)

## Exact coefficient

Let \(m=\lfloor q/2\rfloor\). There is a unique solution \(d>1\) of
\[
 (d^m-2)d^{m-1} =
 \begin{cases}
 0 & q\text{ odd},\\
 d-1 & q\text{ even}.
 \end{cases}
 \qquad R(q)=\frac{d}{d-1}.
\]
Thus \(R(3)=2\), \(R(4)=1+2\cos(\pi/9)\), and \(R(5)=2+\sqrt2\). Lean checks all three equalities. For example the same polynomial gives \(R(6)\approx4.3797141193\), \(R(7)\approx4.8473221019\), and \(R(10)\approx7.3037192106\). [Coefficient and uniqueness proofs](GrowthCoefficient.lean)

## Proof

1. Fix the weights and choose a failing spanning subgraph with as few arcs as possible. For a set \(S\), put \(I=N^+(S)\cap S\) and \(E=N^+(S)\setminus S\). At radius \(L\), track the weight of \(B^+_{L-1}(T)\setminus I\) for \(T\subseteq E\). Delete the arcs from \(S\) into \(E\setminus T\). A vertex that now passes supplies a nonempty batch \(Q\) of lost first neighbors. Every newly charged vertex lies in its old positive ball and outside its new positive ball, so the increase costs strictly less than \(R\,w(Q)\). A maximal feasible \(T\) exhausts \(E\). This proves strict subset deficit when \(E\) is nonempty and the weak closed-ball budget for every \(S\). [Weighted deletion](GrowthDeletion.lean)
2. The directed \(m\)-th power is oriented because opposite power arcs would give a return of length at most \(2m\le q\). The vendored OAI theorem, through the project's weighted adapter, gives a vertex where the outer \(m\) layers have at least the weight of the inner \(m\) layers. Paths in this step and the deletion inequalities all use the same minimal subgraph and the same weights. [Power-graph lemma](GrowthBalls.lean) · [Weighted OAI adapter](SeymourCompatibility.lean)
3. At that vertex put \(F(k)=w(B^+_k(u))\). Deletion at \(S=B^+_k(u)\) gives \(F(k+L)-F(k)\le R(F(k+1)-F(k))\), with a strict first window from failure at \(u\). For \(L=q-1\), let \(E_k=F(2m)-F(k)\). Every window starting at \(1\le k<2m\) gives \(dE_{k+1}\le E_k\). The first window gives \(dE_1<E_0\) for odd \(q\), and \(dE_1<E_0+(d-1)E_{2m-1}\) for even \(q\). Iterating, with \(d^{m-1}E_{2m-1}\le E_m\), yields \(2E_m<E_0\) at the exact coefficient. The power-graph vertex satisfies \(E_0\le2E_m\). [Polynomial shell certificate](GrowthRecurrence.lean) · [Graph argument](GeneralizedSeymour.lean)
4. The closed radius-\((q-1)\) out-ball and the in-neighborhood of its root are disjoint. Adding the root and incoming weights gives the pointwise row inequality against every nonnegative \(w\). Finite minimax gives a common \(p\) for all columns. [Minimax proof](GeneralizedSeymour.lean)
