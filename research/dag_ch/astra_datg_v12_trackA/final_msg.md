Completed **DATG v12 — Track A, Phases 1 and 3**.

- [Mathematical report](./research/dag_ch/astra_datg_v12_trackA/report.md)
- [Deterministic verifier](./research/dag_ch/astra_datg_v12_trackA/verify_trackA.py)

### Executive summary

The report establishes five principal results.

- **Spectral routing** — quantitative covariance bounds at every radius, geometric-time amplification, and a sharp universal alternating-cycle constant of \(1/16\).
- **Orientation recovery** — ordered endpoint covariance detects every failure of stationary reversibility at finite resolvent time.
- **Covariance-to-witness bridge** — exact shortest-path witness reconstruction, two-sided sampling estimates within a factor \(2^{r-1}\), and a direct spectral-gap-to-survival bound.
- **Dense realization** — necessary and sufficient conditions for minimum semidegree and uniform near-regularity, alongside exact-regular constructions and obstructions.
- **Nonlinear stability** — explicit sampling bounds for signed transport, all-\(q\) parabolic envelopes and Huber-Tilt, including reoptimized fractional marks.

The unrestricted exact-regularity characterization remains open and is explicitly tagged `[PROGRAM]`.

### Verification

**EXIT=0 · 0 warnings.** The requested command passed, including exhaustive checks of all 4,096 loopless labeled four-vertex digraphs and exact rational spectral calculations.

Only the two requested deliverables were written. No Lean, Lake or Colab commands were run. The results are paper proofs with independent finite checks, without a CH closure claim.