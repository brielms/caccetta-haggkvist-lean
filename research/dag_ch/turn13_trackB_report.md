Turn 13 is complete. **Both linear two-step laws are KILLED. CH(3) and general CH remain OPEN.**

### Deliverables

- [Mathematical treatise](dag_turn13_trackB.md)
- [Executive report](turn13_trackB_report.md)
- [Exact verification lab](dag_turn13_trackB_lab.py)

### Principal results

**BARRIER / KILLED — Prime counterexamples.** Both \(\mathcal A(Rm)\ge0\) and \(R^2m\ge0\) fail on genuine strong prime \(q\)-free graphs with positive equalizers.

| \(q\) | Vertices | \(\mathcal A(Rm)\) | \(\min R^2m\) |
|---|---:|---:|---:|
| 3 | 1,330 | −0.010075 | −0.006338 |
| 4 | 4,323 | −0.002491 | −0.002487 |

**PROVED — Stronger obstruction.** For every \(q\ge4\), a single prime graph can violate every power through
\[
t\le\max\{q,\lfloor q^2/128\rfloor\}.
\]
This rules out any fixed power as a universal all-\(q\) closer.

**PROVED — Green minimax results.**

| Test | A2 | Two-sided |
|---|---:|---:|
| Fixed divergence, quadratic | 17/26 | 21/26 |
| Free divergence, quadratic | 24/26 | 26/26 |
| Full exact edge criterion | 26/26 | 26/26 |

All 52 quadratic optima have rational or isolated algebraic certificates.

**PROVED — Coalescence improvement.** The coefficient improves from \(4/13\) to \(1/2\), without minimality:
\[
U\ge \frac12P(1-P)+\frac16V_1.
\]

The 9,578-layer example passes both linear tests strictly. All ten coalescence LPs have matching rational primal and dual certificates.

### Remaining frontier

The counterexamples are unsaturated and have \(P>1\). The saturated prime case, the hypothetical pure minimum, and \(R^3m\ge0\) at \(q=3\) remain open.

Both requested verification mode and detailed certificate mode exited successfully. Only the three requested files were created. No Turn 12 files were accessed. The proofs have not been formalized in Lean.