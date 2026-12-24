**[PROVED] Rank-two Eulerian kernels are impossible.** Together with rank-one exclusion, every nonzero generic kernel matrix \(Z\) must have rank at least three.

**[CONJECTURE] Full injectivity remains open.** I did not close weighted-Eulerian CH(4) or unrestricted CH(3)/CH(4).

The report also establishes:

- An exact kernel-dimension transfer between Eulerian graphs and coordinated arm selection on arbitrary oriented graphs.
- Generic injectivity for consistent positive lengths.
- **[OBSTRUCTION]** Arbitrarily large first-order Laurent defects despite full Jacobian rank.
- **[OBSTRUCTION]** Exact counterexamples to the proposed finite-skew rank bound at both requested coefficients. The underlying game inequalities remain intact.

### Deliverables

- [Mathematical report](research/dag_ch/astra_ch_closure_sylvester/report.md)
- [Standalone deterministic verifier](research/dag_ch/astra_ch_closure_sylvester/verify_sylvester.py)

**Verification passed.** `python3 -B -W error` exited 0 with zero warnings. The verifier independently reproduced all 8,072 exhaustive cases and certified additional Eulerian examples through 155 vertices.

No Lean files or other strike directories were modified. No Colab VM was started.