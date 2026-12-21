# Turn 6 · Results

**CH(3) remains open.** I obtained four exact theorems and identified a genuine obstruction to the proposed continuous-duality route.

### PROVED

- **Theorem R.** Arbitrary 3-free internal replacements, with the strict \(Q+\eta\) threshold and equal-order rigidity.
- **Theorem S.** Exact finite reweighting duality. Equation (101) forces one price system to satisfy inequalities simultaneously on every inverse column of the extremal graph.
- **Theorem T.** Universal tail and convex-profile bounds covering all internal replacement graphs.
- **Theorem U.** At \(d=2\), two consecutive successes force a strongly connected obstruction inside a single label class, containing overlapping directed four-cycles. Every cyclic interval of every order is excluded.

### Exact diagnostics

| Test | Result |
|---|---:|
| Named oriented cuts | 524 |
| Additional high-indegree cuts | 88 |
| Continuous EDF passes at \(Q\) | 10/612 |
| Canonical single-merge passes at \(Q\) | 0/606 |
| Vertex-saving cyclic/hybrid tests | 1,305 |
| Cyclic/hybrid improvements over prefix | 1 |
| Cyclic/hybrid improvements over available transitive constructions | 0 |

All exact verification runs completed successfully.

**BARRIER.** Continuous EDF can require exponentially many hit sets. Fractional cyclic feasibility can coexist with failure at every finite uniform cyclic order. Consequently, finite replacement failure alone does not supply the proposed unrestricted Farkas witness.

### Highest-leverage Turn 7 strike

Attack **equation (101)** using both orientations and a shared collection of closed canonical neighborhoods. The objective is to eliminate the finite price certificates at one high-indegree root, bypassing the cardinality gap.

### Deliverables

- [Complete mathematical report](dag_turn6.md)
- [Exact Python laboratory](dag_turn6_lab.py)
- [Executive summary](turn6_report.md)