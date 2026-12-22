**Turn 61 completed. The unrestricted Fredholm–binomial conjecture remains OPEN.**

- [Mathematical treatise](dag_turn61_global_datg.md)
- [Executive report](turn61_global_datg_report.md)
- [Standalone exact verification lab](dag_turn61_global_datg_lab.py)

### PROVED
Exact Schur deletion identities, an optimized finite induction repair with a matching dual, and the circular Fredholm determinant formula at arbitrary width.

### KILLED
- **Circular determinant dominance.** A seven-site counterexample defeats it throughout \(0<R<14/5\).
- **No-spurious-minima inference.** Strict nonglobal minima persist even with variable masses and strictly positive resolvent gradients.
- **Reported global minimum at \(a=0.370\).** An explicit feasible kernel achieves \(0.0007875\), beating \(0.001255\) in the GPU normalization.

### BARRIER
The induction repair can create returns that lift to length \(q+1\). Their contribution cannot directly pay the parent cutoff-\(q\) deficit.

**Verification passed with exit code 0** under the prescribed offline interpreter. Only the three authorized files were created.