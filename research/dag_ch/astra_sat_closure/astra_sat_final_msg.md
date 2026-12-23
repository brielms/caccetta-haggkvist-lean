**OPEN — Unrestricted CH(3) remains unproved.** I found no counterexample to CH(3), saturated Gap-Product, or Tight-Balance Rigidity.

### PROVED — Main advances

- **Global Hall obstruction.** Every strict counterexample forces two opposing Hall deficits at a common root. In the integral lift, the resulting out-neighborhood subset must contain a directed cycle, with minimum internal outdegree at least half the global excess.
- **Variance reduction.** A CH(3) failure would produce saturated, out-regular graphs of order \(3d+2\) with a persistent macroscopic indegree gap for every sufficiently large \(d\). Even a subsequential uniform variance-collapse theorem would therefore close CH(3).
- **Tight-balance equivalence.** Universal tight-balance rigidity reduces to in-regularity of saturated uniform tight graphs with positive left equalizers.
- **Exact Coffee Drop certificate.** On the leading 12-vertex extremizer, six Hall cuts and a matching primal solution establish
  \[
  \mathcal R-\mathcal B<-0.00089
  \]
  throughout the entire rising interval.

### Deliverables

- [Full mathematical report](research/dag_ch/astra_sat_closure/astra_sat_report.md)
- [Exact verification script](research/dag_ch/astra_sat_closure/astra_sat_lab.py)

**PROVED — Verification passed.** The requested command completed with `EXIT=0` under `-B -W error`. No Lean files were modified.

The remaining gap is a universal contradiction from the simultaneous Hall deficits and minimality. The report identifies precisely where the current argument stops.