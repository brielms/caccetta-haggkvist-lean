**Pillar 17 is complete.** All three deliverables are in the requested directory.

- [Mathematical paper](./research/dag_ch/astra_datg17_quantum_digraphs_noncommutative_allq/report.md)
- [Exact Python verifier](./research/dag_ch/astra_datg17_quantum_digraphs_noncommutative_allq/verify_astra_datg17.py)
- [Results summary](./research/dag_ch/astra_datg17_quantum_digraphs_noncommutative_allq/final_msg.md)

### Principal results

- **NC-CH fails for every \(q\ge2\)** under canonical Choi-projector normalization. The Weyl construction attains the sharp irreducibly symmetric value
  \[
  v_{\rm nc}=1+\frac{n-1}{n^2}>1,\qquad n=qd+1.
  \]
- **Quantum vertex-transitivity implies exact weighted and literal classical CH.** Three strongly connected families establish strict separations between classical transitivity, quantum transitivity, coherent homogeneity and rooted CP transport.
- Exact quantum substitution laws, stabilized Lovász formulas, interval spectra and quantum automorphism algebras are proved.
- Excluding a full local \(S_4^+\) action on tight strong outregular graphs is equivalent to `LiteralAllQCH q`.

### Mandatory verification

| Check | Result |
|---|---:|
| Exact verification groups | 14 passed |
| Exit code | 0 |
| Warnings | 0 |
| Runtime | 5.03 seconds |
| Peak RSS | 20,196 KiB |
| `__pycache__` | 0 |

**Remaining open:** unrestricted classical all-\(q\) CH and general entanglement-assisted capacity where the proved bounds differ. The universal results are paper proofs supported by exact finite computations, without a Lean formalization claim.