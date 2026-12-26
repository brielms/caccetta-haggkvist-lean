Completed the three deliverables.

- [Mathematical report and closure scorecard](research/dag_ch/astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/report.md)
- [Standalone exact verifier](research/dag_ch/astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/verify_astra_datg105.py)
- [Executive summary](research/dag_ch/astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/final_msg.md)

### Closure scorecard

| Target | Result |
|---|---|
| Cut-convolution | Exact first-order bare limits of \(-1\) and \(0\). Order loss reduced to \(1-10^{-10}\) for \(q\ge10^{60}\). |
| Abelian three-orbit | **Proved for every finite Abelian action on at most three orbits, all \(q\ge2\).** |
| Ball growth | **Conjecture (31) proved.** Optimal fixed-degree slope \(c(d)=d\). SSG forces \(\delta^+\ge\lceil(k+4)/2\rceil\), with additional small-cutoff improvements. |
| Bounded-range and strips | Sharper general bounds, equivalent finite formulation, and new coupled-strip closure classes. |

The report also establishes an explicit family where adding PSD raises the twin-completed linear optimum from below one to above one.

**Verification passed.** Exit code 0, zero warnings, zero floating-point arithmetic, no bytecode cache. GNU time recorded 6.48 seconds and 24,640 KiB peak memory.

**Remaining open:** unrestricted `(B21)`, uniform bare-mask strictness, general Gate 2, the sharp bounded-range line inequality, and unrestricted all-\(q\) CH. No Lean formalization or optimal-cutoff claim is made.