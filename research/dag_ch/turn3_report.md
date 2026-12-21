**Turn 3 complete. CH(3) remains open.** The strongest advance is an exact all-\(q\) reduction to a weighted inequality on a graph with one fewer vertex, without assuming boundary rigidity.

### New theorems proved

- **Theorem F — Single-arc reduction.** Under simultaneous induction on CH and balanced rigidity, at most one inverse diagonal can vanish. An arc avoiding that diagonal gives the desired positive, unequal boundary equalizers with just one weakened coefficient.
- **Theorems G–H — Hereditary descent.** Successive score tests and a single-surplus equation reduce the obstruction to proper-order graphs.
- **Theorem I — CH alone.** At three, CH is equivalent to proving
  \[
  \boxed{\min_V Bw+2\min_{V\setminus I}Bw\le3W}
  \]
  whenever \(O,I\) are disjoint, \(O\to I\) is empty, \(3w(O)=W\), and \(3w(I)\ge W\).

### Exact diagnostics

| Test | Result |
|---|---|
| Wrapped crown \(T^2(1/z)\le1/z\) | **PROVED** at every depth |
| Wrapped crown reciprocal first-return | **PROVED** at every depth |
| Wrapped crown A3 | **PROVED** at every depth |
| New separator inequality | 2,611 exact passes |
| Fresh asymmetric annealing | 202 additional eligible primes |
| Short-cycle separator controls | 5/5 detected |
| Earliest-clock conditional bound | **KILLED** |
| Unconditionally fixing dual mass at \(1/3\) | **KILLED** |

The wrap proofs cover every permitted auxiliary rounding. The original low-label failure is independently certified at layer 3,578.

### Highest-leverage Turn 4 strike

Prove the dual of Theorem I, equation (52), in its remaining hard branch. Find a probability \(\sigma\) with \(\sigma(I)=1/3\) satisfying

\[
\max_O B^T\sigma+\max_I B^T\sigma+
\max_{V\setminus O}B^T\sigma\le3.
\]

The report proves exactly when fixing that mass is justified. This would close CH(3) without requiring simultaneous balanced rigidity.

**Deliverables**

- [dag_turn3.md — complete proofs and barriers](./dag_turn3.md)
- [dag_turn3_lab.py — reproducible exact verification](./dag_turn3_lab.py)

The offline lab completed successfully with exit code 0. All new files stayed inside the requested directory.