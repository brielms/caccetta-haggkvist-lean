Completed both requested files.

- [report.md](research/dag_ch/astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md) — eight main theorems with proofs and explicit limitations.
- [verify_astra_datg37.py](research/dag_ch/astra_datg37_proof_complexity_sos_certification_barriers_allq/verify_astra_datg37.py) — standalone exact-arithmetic verifier.

**Principal results**

- Sherali–Adams lower bounds extending to width \(q+\Omega(q^{2/3})\) for sufficiently large cutoffs.
- Explicit SoS moment matrices, a sharp quadrature threshold for the random-order witness, and structured certificates of degree at most \(2q+2\).
- Strong prime graphs with exact minimum certificate denominator \((q+1)^h\), including strictly feasible graphs requiring support \(n-2\).
- Quadratic adjacency-query lower bounds and a sharp \(\Theta(q)\) LOCAL complexity theorem.

The LOCAL result disproves the proposed fixed-\(q\) locality barrier under standard known-order, bidirectional communication assumptions.

**Verification passed.** Exit code 0, zero warnings, zero `__pycache__`, 3.56 seconds, and 55,604 KiB peak RSS in the independently timed run.

The unrestricted CH conjecture remains open. Higher-degree optimal thresholds receive an exact computational characterization, with closed-form sharpness established for the specified witnesses.