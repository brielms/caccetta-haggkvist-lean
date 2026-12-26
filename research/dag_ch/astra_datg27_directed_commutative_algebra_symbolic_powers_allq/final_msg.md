Completed both Pillar 27 deliverables.

- [report.md](research/dag_ch/astra_datg27_directed_commutative_algebra_symbolic_powers_allq/report.md) — mathematical paper with nine theorems and complete proofs.
- [verify_astra_datg27.py](research/dag_ch/astra_datg27_directed_commutative_algebra_symbolic_powers_allq/verify_astra_datg27.py) — standalone exact-arithmetic verifier.

### Principal results

- An exact squarefree realization of weighted CH, with Waldschmidt constant \(q/v_q(D)\).
- Exact cyclic-window resurgence, including
  \[
  \rho(I_{\rm out}(I(qd+1,d)))=\frac{(q+1)d}{qd+1}.
  \]
- All-\(q\) weighted CH criteria using symbolic Rees generation through degree two.
- Minimal resolutions, Betti tables, Hilbert series and substitution formulas.
- Strong separation pairs with identical labelled neighborhood ideals but different weighted scores.

### Verification

| Check | Result |
|---|---:|
| Exit code | 0 |
| Warnings | 0 |
| `__pycache__` | 0 |
| Runtime | 6.572 seconds |
| Peak RSS | 19,840 KiB |

The requested command passed, including 102 minimal-resolution comparisons and 84 substitution-table checks.

**Scope:** The unrestricted CH conjecture remains open. General path and substitution invariants are given by exact finite rank formulas, which can be exponential. The paper provides mathematical proofs and computational verification without claiming Lean formalization.