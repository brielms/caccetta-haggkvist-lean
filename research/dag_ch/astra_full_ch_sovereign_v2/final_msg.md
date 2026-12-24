**[PROVED] Round 2 breaches the half-circle threshold.** The recursive host bound now extends from depth \(q\) through depth \(2q-1\), for every \(q\ge3\).

The stronger result determines the exact extremal value throughout that range:

\[
\boxed{\beta(G_k)=\frac{2}{2q+1}<\frac1q \qquad (k\le2q-1).}
\]

A smallest maximizing support is the original step-\(1,2\) circle with uniform weights.

Additional **[PROVED]** results include the strengthened word-coefficient bound, simultaneous outside-vertex duality, multiscale nonreal spectral modes, and a quantitative winding obstruction applicable at arbitrary depth.

**[CONJECTURE] Full CH remains open.** The first possible failing depth is now \(2q\). The report identifies the remaining obstruction and the precise limits of the new arguments.

### Deliverables

- [Round 2 research report](research/dag_ch/astra_full_ch_sovereign_v2/report.md)
- [Deterministic Python verifier](research/dag_ch/astra_full_ch_sovereign_v2/verify_full_ch_v2.py)

**Verification completed with `EXIT=0` and zero warnings**, including checks on 733,287 host arcs. The finite checks support the paper proofs. No Lean, Lake, or Colab commands were run. Only the two requested files were written.