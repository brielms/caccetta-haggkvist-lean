**CH(3) remains open.** Turn 1 produced an exact all-\(q\) reduction, two additional proof mechanisms, and three rigorously verified counterexamples to stronger intermediate claims.

### Main result

I proved that any CH failure would produce a strongly connected, \(q\)-free, \(d\)-outregular graph with **exactly \(n=qd+1\)**, positive left equalizer, arbitrarily small relative indegree deviations, and more than \(n/(q+1)\) vertices satisfying

\[
d_i^-=d,\qquad \sum_{j\in O_i}d_j^->d^2.
\]

The construction converts a strict mass defect into an exact boundary violation with \(P=1,\ z_i=h,\ b_i>0\).

I also proved an interval-substitution sum-of-squares identity and a Green-matrix first-return criterion for reciprocal heights.

### Python torture tests

| Test | Result |
|---|---:|
| Short-cycle negative controls detected | 5/5 |
| Named \(q\)-free controls passed | 20/20 |
| Unrestricted SA mutations | 380,000 |
| Distinct eligible asymmetric primes | 1,982 |
| Additional substituted graphs | 1,982 |
| Reciprocal first-return failures | 0 |
| Stronger intermediate claims killed | 3 |

All retained graphs underwent exact rational replay. The prime samples at \(q=4,5\) had no strictly low labels, so their separate substitution tests were important.

### Turn 2 strike

At \(q=3\), prove the following inequality at an exactly balanced vertex, with \(U=O_i,\ W=I_i,\ Z=F_i\):

\[
\boxed{e(U,Z)\ge d+e(W,U)+e(Z,U).}
\]

The new reduction proves that this would close CH(3) exactly. Controlling overlapping forbidden rectangles remains the missing argument.

### Deliverables

- [dag_foundation.md](./dag_foundation.md) — proofs, conjectures, counterexamples and remaining gap
- [dag_lab.py](./dag_lab.py) — reproducible offline laboratory
- [dag_results.json](./dag_results.json) — exact results
- [dag_search.json](./dag_search.json) — retained graph masks and annealing parameters

All changes stayed inside `research/dag_ch/`. No Lean verification is claimed.