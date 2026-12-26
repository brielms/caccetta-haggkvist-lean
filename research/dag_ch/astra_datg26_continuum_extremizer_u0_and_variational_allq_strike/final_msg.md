Completed both Pillar 26 deliverables.

- [Research report — eight all-\(q\) theorems](./research/dag_ch/astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md)
- [Exact-arithmetic Python verifier](./research/dag_ch/astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/verify_astra_datg26.py)

**Principal results**

- CH for all compact-group convolution kernels, including non-Abelian groups.
- Sharp bounds for every nontrivial cyclic grading, implying exponential mixing of regular maximizers. The general periodic result uses the [Ai–Gutin–Hao–Liu preprint](https://arxiv.org/abs/2612.37087).
- Exact equality classification for circular-interval kernels.
- A continuum primality dichotomy, quantitative incoming-degree bounds, and an exact free-input entropy value of \(-\log\alpha_q\).
- An explicit variational inequality equivalent to unrestricted CH.

**Verification passed**

| Check | Result |
|---|---:|
| Exact assertions | 202,568 |
| Test families | 81 |
| Exit code | 0 |
| Warnings | 0 |
| Peak RSS | 17,276 KiB |
| Timed runtime | 3.63 seconds |
| `__pycache__` | None |

**Remaining open:** unrestricted all-\(q\) CH, unconditional return saturation, and unconditional measurable primality. The report isolates these gaps explicitly. The finite verifier checks the mathematical models and identities, without constituting formal certification of the infinite-dimensional proofs.