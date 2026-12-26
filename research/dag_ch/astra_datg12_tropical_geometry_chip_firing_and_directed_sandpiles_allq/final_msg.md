Completed both Pillar 12 deliverables.

- [Mathematical report](research/dag_ch/astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/verify_astra_datg12.py)

**Principal all-\(q\) results**

- Exact directed gonality for interval circulants, for \(d\ge2\),
  \[
  \operatorname{gon}I(n,d)=
  \min\left\{\binom{d+1}{2},n-\left\lfloor n/d\right\rfloor\right\}.
  \]
- A structural bridge between the two Jacobians at \(n=qd+1\),
  \[
  |\operatorname{Jac}_q(I(n,d))|
  =n^2\kappa(I(n,q-1)).
  \]
- Exact Smith presentations, substitution formulas, firing certificates, and marked-group obstructions.
- An integer scoring invariant whose eventual correction period is exactly \(h_R\) under positive equalizers.

**Verification passed** using your mandated command.

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| Peak RSS | 21,732 KiB |
| Interval Smith checks | 104 |
| Exhaustive gonality checks | 36 |
| Riemann–Roch comparisons | 23,214 |
| `__pycache__` | None |

**Research boundary:** Universal all-\(q\) CH remains open. The report distinguishes proved formulas, conditional exclusion criteria, finite verification, and genuine obstructions.