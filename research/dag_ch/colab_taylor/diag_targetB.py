import numpy as np
for q in [4, 5, 6, 7, 8, 9, 10]:
    X, rhs, mask = ansatz_features_np("excess", q, a_bank_init, T_bank_init)
    idxs = np.where(mask)[0]
    row_sums = X.sum(axis=1)
    bad = np.where((row_sums <= 1e-12) & (rhs > -1e-12))[0]
    wz = bad[np.argmax(rhs[bad])] if len(bad) else None
    print(f"q={q}: n_zero_X={len(bad)}, max_rhs_on_zero_X={rhs[wz] if wz is not None else None}, label={labels_init[idxs[wz]] if wz is not None else None}")
    pos = np.where(rhs > 1e-9)[0]
    if len(pos):
        ratios = rhs[pos] / np.maximum(row_sums[pos], 1e-30)
        top = np.argsort(ratios)[-4:][::-1]
        for ti in top:
            p = pos[ti]
            print(f"   hardest: {labels_init[idxs[p]]} a={a_bank_init[idxs[p]]:.5f} rhs={rhs[p]:.4e} T_j={T_bank_init[idxs[p], 3:q+1]} ratio={ratios[ti]:.2f}")
