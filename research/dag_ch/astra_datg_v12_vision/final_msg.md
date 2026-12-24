Completed the **DATG v12 architectural treatise**, with five proposed structures, mathematical proofs, an explicit conjecture, and a three-phase research program.

- [Read the report](research/dag_ch/astra_datg_v12_vision/report.md)
- [View the deterministic verifier](research/dag_ch/astra_datg_v12_vision/verify_datg_v12_prototypes.py)

### Central diagnosis

DATG’s deepest missing piece is a **comparison theory for observations of directed walks**. Its five generations repeatedly encounter different consequences of forgetting intermediate vertices, witness multiplicities, and shared coefficients.

The report develops five foundations around this insight.

| Structure | Principal result |
|---|---|
| Walk covariance | Spectral orders recover the radii at which independent path relations emerge. |
| Reciprocal channels | An exact operator bridge between coupling cones and gap cohomology. |
| Hall–Sylvester profiles | A separation of combinatorial deficiency from coefficient cancellation at every depth. |
| Directed distance limits | A realization theorem for bounded-distance sampling laws, including exactly Eulerian approximants. |
| Signed parabolic transport | A finite simultaneous certificate equivalent to the entire parabolic envelope. |

**My recommendation is to prioritize Sections I and IV.** Together, they establish how directed path structure becomes analytically observable and how sampling can erase its witnesses.

### Verification

`python3 -B -W error` passed with **EXIT=0 and zero warnings**, including exhaustive checks on all 729 labeled oriented graphs of order four.

The mathematical results are paper proofs, with finite computational checks. I make no claim of worldwide originality or Lean formalization. All writes were confined to the requested directory. No Lean, Lake, or Colab runs were launched.