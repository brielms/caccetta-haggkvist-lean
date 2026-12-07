"""Referee test of U1 (Q_sym(pi) >= 0) and U2 (Q_sym(1+t/r^2) >= 0) at q = 3 on lexicographic towers C_4[H].
H: g groups in a cycle; group i = s sources -> C_i = C_k(1..j) -> F_i (k-j labels) -> C_{i+1}.  k >= 3j+1.
Direct computation on the full graph (no reduction used)."""
import sys, numpy as np

def build(j, k, s, g):
    assert k >= 3 * j + 1 and g >= 2
    per = s + k + (k - j); L = g * per
    def src(i, a): return i * per + a
    def C(i, a): return i * per + s + (a % k)
    def F(i, a): return i * per + s + k + a
    H = [set() for _ in range(L)]
    for i in range(g):
        for a in range(s): H[src(i, a)] = {C(i, b) for b in range(k)}
        for a in range(k):
            H[C(i, a)] = {C(i, a + t) for t in range(1, j + 1)} | {F(i, b) for b in range(k - j)}
        for a in range(k - j): H[F(i, a)] = {C((i + 1) % g, b) for b in range(k)}
    assert all(len(o) == k for o in H)
    return L, H

def tower(L, H, layers=4):
    n = layers * L
    A = np.zeros((n, n), dtype=np.float32)
    for l in range(layers):
        o = l * L; nx = ((l + 1) % layers) * L
        for v in range(L):
            A[o + v, [o + w for w in H[v]]] = 1
            A[o + v, nx:nx + L] = 1
    return n, A

def report(name, A, q=3):
    n = A.shape[0]; outdeg = A.sum(1); r = int(outdeg[0]); assert (outdeg == r).all()
    A2 = (A @ A) > 0; A1 = A > 0
    A3 = ((A2.astype(np.float32)) @ A) > 0
    I = np.eye(n, dtype=bool)
    assert not (A1 & I).any() and not (A2 & I).any() and not (A3 & I).any(), "not 3-free"
    L2 = A2 & ~A1
    Asym = A1.astype(np.float64) + 0.5 * L2.astype(np.float64)
    P = A.astype(np.float64) / r
    pi = np.ones(n) / n
    for _ in range(4000):
        new = pi @ P
        if np.abs(new - pi).sum() < 1e-15: pi = new; break
        pi = new
    res = np.abs(pi @ P - pi).sum()
    t = np.einsum('ij,jk,ik->i', A, A, A, optimize=True) if n <= 1500 else np.array([A[np.ix_(np.flatnonzero(A[v]), np.flatnonzero(A[v]))].sum() for v in range(n)])
    def Q(psi): return n * float(psi @ Asym @ psi) / float(psi.sum()) ** 2 - 0.5 * q * r
    din = A.sum(0).astype(np.float64)
    ssym = (Asym + Asym.T).sum(1)
    print(f"{name}: n={n} r={r} q*r+1={q*r+1}  avg|L2|-r={L2.sum()/n - r:+.4f}  pi-residual={res:.1e}")
    print(f"   Q(1)={Q(np.ones(n)):+.4f}  Q(pi)={Q(pi):+.4f}  Q(1+t/r^2)={Q(1 + t / r**2):+.4f}  Q(d^-)={Q(din):+.4f}  Q(s+s^-)={Q(ssym):+.4f}   [CH needs > -0.5]", flush=True)
    return Asym, Q

if __name__ == "__main__":
    for (j, k, s, g) in [(2, 7, 40, 30), (3, 10, 30, 24), (2, 7, 12, 4), (3, 10, 20, 8)]:
        L, H = build(j, k, s, g)
        n, A = tower(L, H)
        Asym, Q = report(f"C4[H(j={j},k={k},s={s},g={g})]", A)
        # module-following weight: zero on sources
        per = s + k + (k - j)
        psi = np.array([0.0 if (v % L) % per < s else 1.0 for v in range(n)])
        print(f"   Q(1 off sources)={Q(psi):+.4f}", flush=True)
