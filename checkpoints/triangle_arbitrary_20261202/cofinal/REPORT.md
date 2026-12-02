# Cofinal degrees and weighted blow-ups

## 2 December 2026

**Lean verified, zero diagnostics and standard axioms.** A graph of order $n$ and minimum outdegree $d$ without closed walks of lengths one through $q$ produces, for every $t≥0$, a graph of order $n^{t+1}$ and minimum outdegree at least $dM$ with the same forbidden lengths, where $M=1+n+⋯+n^t$. The new order is exactly $(n-1)M+1$. Between copies of adjacent vertices, take every cross arc. Inside each copy, use the original graph. A single theorem for degree $dM$ at this order proves the base order theorem. All graph parameters are free. [LexPower.lean](LexPower.lean)

For a hypothetical failure at the boundary $n=qd$, the shortfall of the larger order below $qdM$ is $M-1$. Its fraction of the degree tends to $1/d$. Thus a counterexample of degree $d$ creates infinitely many failures at orders asymptotic to $(q-1/d)D$ for increasing degrees $D$, when $n>1$. Using boundary circulants as fibres gives limiting shortfall fraction $q/(qd+1)$. Proving a theorem at one of the larger orders still requires a graph argument.

**Lean verified, zero diagnostics and standard axioms.** Fix any verified rung $q,d$. Assign nonnegative integer weights to an arbitrary $q$-free finite graph, summing to $qd>0$. Some positive-weight vertex $i$ satisfies the following inequality.

$$w_i+q\sum_{i\to j} w_j\le qd.$$

Replace vertex $i$ by $w_i$ labels and add steps one through $\lfloor(w_i-1)/q\rfloor$ on the cyclically ordered fibre. Each row above $i$ then has degree $\sum_{i\to j}w_j+\lfloor(w_i-1)/q\rfloor$. If the displayed bound fails everywhere, all $qd$ labels have degree at least $d$, contradicting the rung. Fibres of size zero contribute no vertices. This supplies rational grid tests on every finite host at the verified rungs. For $q=3$ and $d=17$, the mass is 51. [WeightedGrid.lean](WeightedGrid.lean)

**Remaining obligation.** A strict weighted counterexample on an arbitrary finite support has some rational denominator. Excluding a fixed finite list of denominators leaves all larger ones available. The bound at denominator $qd$ includes the original rung at order $qd$ by taking every weight equal to one. To deduce the unrestricted result, one needs a structural bound or compression on the denominator of a strict witness, or graph exclusions along unbounded degrees.

**Durable Colab probe.** On the interval circulants of orders 4, 7 and 10, exhaustive enumeration covered 2,186, 26,041 and 19,682 admissible weightings respectively. All passed the row-bound and strict-inequality equivalence checks. The numbers attaining equality were 10, 15 and 0 in the three specified ranges. The detached job exited 0, PID 75229 in session `tri17-paired-kernel`. Its files share the stem `/content/triangle_cofinal_weight_probe` and have suffixes `.pid`, `.rc` and `.log`. [Probe](weight_probe.py) and [log](weight_probe.log)

**Arbitrary rational weights on constant-indegree quotients.** For a $q$-free quotient on $I$ vertices with constant indegree $k$, the rung $q,k$ implies $qk+1≤|I|$ by applying it to the reversed quotient. Summing the weighted rows counts each vertex weight exactly $1+qk$ times, so at least one row is at most the total mass. Every substitution over such a quotient inherits this inequality whenever its fibres satisfy it. The fibres can have different orders and degrees. The argument iterates through arbitrarily many levels. Both the universal weighted ceiling and its use for substitutions passed Lean with zero diagnostics and standard axioms. [RegularQuotients.lean](RegularQuotients.lean)

**Concrete applications.** The degree-17 theorem supplies the 51-token inequality on arbitrary hosts and the unrestricted rational weighting result on any triangle-free quotient with constant indegree 17. Both concrete declarations passed Lean with zero diagnostics and standard axioms. [Seventeen.lean](Seventeen.lean)

**Logical status of the universal weighted law.** Clearing denominators in a nonnegative rational weighting gives integer weights $z_i$ of total $d$. Apply the grid theorem at degree $d$ to the weights $qz_i$ and divide out the common multiplier. In reverse, unit weights turn a universal weighted bound into the ordinary rungs. For fixed positive $q$ the universal weighted law and the full unweighted conjecture are therefore equivalent. This argument requires unbounded available degrees. The equivalence passed Lean with zero diagnostics and standard axioms. [RationalEquivalence.lean](RationalEquivalence.lean)
