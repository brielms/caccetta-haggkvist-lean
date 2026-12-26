**Target B is resolved. The three-scale `(MASTER-CC-Q-LP)` is false in general.**

I proved an exact separation
\[
\boxed{c^*_{\mathrm{CC\text{-}Q\text{-}LP}}<1\le c^*_{\mathrm{DNN}}}
\]
for both masks, with the following guarantees.

| Result | Proven range |
|---|---|
| Outerplanar counterexamples on \(q+3\) vertices | Every \(q\ge46\) |
| Strongly connected counterexamples | Every \(q\ge46\) |
| Failure even with every positive real scale | Every \(q\ge126\) |
| DNN closure with arbitrary overlapping escape cliques and unbounded required rank | Every \(q\ge3\), on the constructed family |

**Unrestricted `LiteralAllQCH q` remains open.** The separation identifies a genuine obstruction to the proposed LP hierarchy while preserving the DNN route.

### Deliverables

- [report.md](research/dag_ch/astra_u2_allq_master_ccq_and_dnn/report.md) — self-contained proofs and exact rational Farkas certificates.
- [verify_astra_u2.py](research/dag_ch/astra_u2_allq_master_ccq_and_dnn/verify_astra_u2.py) — standalone deterministic verifier.

**Verification passed** in 5.177 seconds, exit code 0, zero warnings, zero floating-point literals, and zero bytecode caches. Only the two requested files were written.