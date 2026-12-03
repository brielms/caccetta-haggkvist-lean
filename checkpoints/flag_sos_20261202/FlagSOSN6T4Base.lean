import checkpoints.flag_sos_20261202.FlagSOSN6Base

/-!
# Generic `N = 6`, `t = 4` Symmetrization Collapse (`S_6 = 720 → 360 × 2`)

Provides the certificate-independent bijection `Fin 360 × Bool ≃ Perm (Fin 6)`
via pure-arithmetic Lehmer coding, plus the `t = 4` 6-trit root code (`0..728`)
and 4-trit free-vertex signature (`0..80`, zero canonicalization required).
-/

namespace LeanCH.FlagSOS

open Finset

/-- Base-3 code in `0..728` for the 6 directed relations among 4 ordered root vertices. -/
def code6T4H {N : Nat} (H : FinDigraph N) (r0 r1 r2 r3 : Fin N) : Nat :=
  edgeTritH H r0 r1 + 3 * edgeTritH H r0 r2 + 9 * edgeTritH H r0 r3 +
  27 * edgeTritH H r1 r2 + 81 * edgeTritH H r1 r3 + 243 * edgeTritH H r2 r3

/-- Base-3 code in `0..80` for the 4 directed relations from `(r0, r1, r2, r3)` to free vertex `u`. -/
def trit4H {N : Nat} (H : FinDigraph N) (r0 r1 r2 r3 u : Fin N) : Nat :=
  edgeTritH H r0 u + 3 * edgeTritH H r1 u + 9 * edgeTritH H r2 u + 27 * edgeTritH H r3 u

/-- Fast bitmask edge trit `(0 = none, 1 = u→v, 2 = v→u)` on a packed 6-vertex mask. -/
@[inline] def t4EdgeTritMask (m u v : Nat) : Nat :=
  edgeTrit (maskEdge 6 m u v) (maskEdge 6 m v u)

/-- Fast bitmask version of `code6T4H` on a packed 6-vertex mask. -/
@[inline] def code6T4Mask (m : Nat) (r0 r1 r2 r3 : Fin 6) : Nat :=
  t4EdgeTritMask m r0.val r1.val + 3 * t4EdgeTritMask m r0.val r2.val + 9 * t4EdgeTritMask m r0.val r3.val +
  27 * t4EdgeTritMask m r1.val r2.val + 81 * t4EdgeTritMask m r1.val r3.val + 243 * t4EdgeTritMask m r2.val r3.val

/-- Fast bitmask version of `trit4H` on a packed 6-vertex mask. -/
@[inline] def trit4Mask (m : Nat) (r0 r1 r2 r3 u : Fin 6) : Nat :=
  t4EdgeTritMask m r0.val u.val + 3 * t4EdgeTritMask m r1.val u.val +
  9 * t4EdgeTritMask m r2.val u.val + 27 * t4EdgeTritMask m r3.val u.val

lemma code6T4H_ofMask (m : Nat) (r0 r1 r2 r3 : Fin 6) :
    code6T4H (ofMask 6 m) r0 r1 r2 r3 = code6T4Mask m r0 r1 r2 r3 := rfl

lemma trit4H_ofMask (m : Nat) (r0 r1 r2 r3 u : Fin 6) :
    trit4H (ofMask 6 m) r0 r1 r2 r3 u = trit4Mask m r0 r1 r2 r3 u := rfl

def quads360Tree : BinTree Tup6 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 3, 4, 5)) (.leaf (4, 1, 2, 3, 0, 5))) (.node (.leaf (2, 0, 4, 5, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 3, 4, 2, 5)) (.leaf (5, 1, 3, 4, 0, 2))) (.node (.leaf (3, 1, 0, 2, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 3, 4, 5, 1, 2)) (.leaf (4, 5, 0, 1, 2, 3))) (.node (.leaf (2, 4, 1, 3, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 2, 3, 5)) (.leaf (5, 4, 1, 2, 0, 3))) (.node (.leaf (3, 4, 2, 5, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 3, 4, 1, 5)) (.leaf (4, 2, 3, 5, 0, 1))) (.node (.leaf (2, 3, 0, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 4, 5, 0, 3)) (.leaf (5, 3, 0, 1, 2, 4))) (.node (.leaf (3, 2, 1, 4, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 2, 3, 4)) (.leaf (5, 0, 2, 3, 1, 4))) (.node (.leaf (2, 5, 3, 4, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 2, 3, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 2, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 1, 4, 5, 2, 3)) (.leaf (4, 2, 0, 1, 3, 5))) (.node (.leaf (2, 1, 3, 4, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 3, 4, 5)) (.leaf (5, 2, 1, 3, 0, 4))) (.node (.leaf (3, 1, 4, 5, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 2, 3, 1, 5)) (.leaf (4, 5, 2, 3, 0, 1))) (.node (.leaf (2, 5, 0, 1, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 3, 5, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 1, 2, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 1, 2, 4, 5)) (.leaf (4, 3, 1, 2, 0, 5))) (.node (.leaf (2, 3, 4, 5, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 2, 4, 0, 5)) (.leaf (5, 3, 2, 4, 0, 1))) (.node (.leaf (3, 4, 0, 1, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 3, 4, 1, 2)) (.leaf (5, 1, 0, 2, 3, 4))) (.node (.leaf (3, 0, 2, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 1, 3, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 3, 5, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 3, 4, 2, 5)) (.leaf (4, 1, 3, 5, 0, 2))) (.node (.leaf (2, 1, 0, 3, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 4, 5, 2, 3)) (.leaf (5, 2, 0, 1, 3, 4))) (.node (.leaf (3, 1, 2, 4, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 2, 3, 5)) (.leaf (4, 5, 1, 2, 0, 3))) (.node (.leaf (2, 4, 3, 5, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 2, 3, 0, 5)) (.leaf (5, 4, 2, 3, 0, 1))) (.node (.leaf (3, 5, 0, 1, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 4, 5, 1, 3)) (.leaf (4, 3, 0, 1, 2, 5))) (.node (.leaf (2, 3, 1, 4, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 2, 4, 5)) (.leaf (5, 3, 1, 2, 0, 4))) (.node (.leaf (3, 2, 4, 5, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 2, 3, 1, 4)) (.leaf (5, 0, 3, 4, 1, 2))) (.node (.leaf (3, 0, 1, 2, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 3, 4, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 2, 3, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 1, 3, 4, 5)) (.leaf (4, 2, 1, 3, 0, 5))) (.node (.leaf (2, 1, 4, 5, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 3, 4, 0, 5)) (.leaf (5, 2, 3, 4, 0, 1))) (.node (.leaf (3, 2, 0, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 3, 5, 1, 2)) (.leaf (5, 0, 1, 2, 3, 4))) (.node (.leaf (2, 5, 1, 3, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 2, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 2, 4, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 2, 4, 1, 5)) (.leaf (4, 3, 2, 5, 0, 1))) (.node (.leaf (2, 4, 0, 1, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 4, 5, 0, 2)) (.leaf (5, 4, 0, 1, 2, 3))) (.node (.leaf (3, 4, 1, 2, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (1, 0, 2, 3, 4, 5)) (.leaf (5, 1, 2, 3, 0, 4))) (.node (.leaf (3, 0, 4, 5, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 3, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 1, 0, 2, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 5, 3, 4)) (.leaf (4, 1, 3, 0, 2, 5))) (.node (.leaf (2, 0, 5, 3, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 4, 2, 3, 5)) (.leaf (5, 1, 4, 2, 0, 3))) (.node (.leaf (3, 1, 0, 5, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 3, 5, 2, 1, 4)) (.leaf (4, 5, 0, 3, 1, 2))) (.node (.leaf (2, 4, 3, 0, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 5, 2, 3)) (.leaf (5, 4, 2, 0, 1, 3))) (.node (.leaf (3, 4, 5, 1, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 4, 1, 3, 5)) (.leaf (4, 2, 5, 1, 0, 3))) (.node (.leaf (2, 3, 0, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 5, 3, 0, 4)) (.leaf (5, 3, 0, 4, 1, 2))) (.node (.leaf (3, 2, 4, 0, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 4, 2, 3)) (.leaf (5, 0, 3, 1, 2, 4))) (.node (.leaf (2, 5, 4, 1, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 3, 0, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 5, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 1, 5, 3, 2, 4)) (.leaf (4, 2, 0, 5, 1, 3))) (.node (.leaf (2, 1, 4, 0, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 5, 3, 4)) (.leaf (5, 2, 3, 0, 1, 4))) (.node (.leaf (3, 1, 5, 2, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 3, 1, 2, 5)) (.leaf (4, 5, 3, 1, 0, 2))) (.node (.leaf (2, 5, 0, 4, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 5, 2, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 2, 0, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 1, 5, 2, 4)) (.leaf (4, 3, 2, 0, 1, 5))) (.node (.leaf (2, 3, 5, 1, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 4, 0, 2, 5)) (.leaf (5, 3, 4, 1, 0, 2))) (.node (.leaf (3, 4, 0, 5, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 4, 2, 1, 3)) (.leaf (5, 1, 0, 4, 2, 3))) (.node (.leaf (3, 0, 4, 1, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 1, 5, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 5, 2, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 4, 2, 3, 5)) (.leaf (4, 1, 5, 2, 0, 3))) (.node (.leaf (2, 1, 0, 5, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 5, 3, 2, 4)) (.leaf (5, 2, 0, 4, 1, 3))) (.node (.leaf (3, 1, 4, 0, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 5, 2, 3)) (.leaf (4, 5, 2, 0, 1, 3))) (.node (.leaf (2, 4, 5, 1, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 3, 0, 2, 5)) (.leaf (5, 4, 3, 1, 0, 2))) (.node (.leaf (3, 5, 0, 4, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 5, 3, 1, 4)) (.leaf (4, 3, 0, 5, 1, 2))) (.node (.leaf (2, 3, 4, 0, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 5, 2, 4)) (.leaf (5, 3, 2, 0, 1, 4))) (.node (.leaf (3, 2, 5, 1, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 3, 1, 2, 4)) (.leaf (5, 0, 4, 2, 1, 3))) (.node (.leaf (3, 0, 1, 5, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 4, 2, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 3, 1, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 1, 5, 3, 4)) (.leaf (4, 2, 3, 0, 1, 5))) (.node (.leaf (2, 1, 5, 3, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 4, 0, 3, 5)) (.leaf (5, 2, 4, 1, 0, 3))) (.node (.leaf (3, 2, 0, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 5, 2, 1, 3)) (.leaf (5, 0, 1, 4, 2, 3))) (.node (.leaf (2, 5, 3, 0, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 4, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 4, 1, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 4, 1, 2, 5)) (.leaf (4, 3, 5, 1, 0, 2))) (.node (.leaf (2, 4, 0, 5, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 5, 2, 0, 4)) (.leaf (5, 4, 0, 3, 1, 2))) (.node (.leaf (3, 4, 2, 0, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (1, 0, 2, 5, 3, 4)) (.leaf (5, 1, 3, 0, 2, 4))) (.node (.leaf (3, 0, 5, 2, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 4, 1, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 1, 0, 5, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 4, 3, 5)) (.leaf (4, 1, 2, 5, 0, 3))) (.node (.leaf (2, 0, 5, 1, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 3, 5, 2, 4)) (.leaf (5, 1, 4, 0, 2, 3))) (.node (.leaf (3, 1, 0, 4, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 3, 5, 1, 2, 4)) (.leaf (4, 5, 0, 2, 1, 3))) (.node (.leaf (2, 4, 1, 5, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 3, 2, 5)) (.leaf (5, 4, 1, 3, 0, 2))) (.node (.leaf (3, 4, 5, 0, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 3, 5, 1, 4)) (.leaf (4, 2, 5, 0, 1, 3))) (.node (.leaf (2, 3, 0, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 5, 0, 3, 4)) (.leaf (5, 3, 0, 2, 1, 4))) (.node (.leaf (3, 2, 1, 5, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 3, 2, 4)) (.leaf (5, 0, 2, 4, 1, 3))) (.node (.leaf (2, 5, 4, 0, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 2, 4, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 3, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 1, 5, 2, 3, 4)) (.leaf (4, 2, 0, 3, 1, 5))) (.node (.leaf (2, 1, 3, 5, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 4, 3, 5)) (.leaf (5, 2, 1, 4, 0, 3))) (.node (.leaf (3, 1, 5, 0, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 2, 5, 1, 3)) (.leaf (4, 5, 3, 0, 1, 2))) (.node (.leaf (2, 5, 0, 3, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 5, 0, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 1, 4, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 1, 4, 2, 5)) (.leaf (4, 3, 1, 5, 0, 2))) (.node (.leaf (2, 3, 5, 0, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 2, 5, 0, 4)) (.leaf (5, 3, 4, 0, 1, 2))) (.node (.leaf (3, 4, 0, 2, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 4, 1, 2, 3)) (.leaf (5, 1, 0, 3, 2, 4))) (.node (.leaf (3, 0, 2, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 1, 4, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 5, 1, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 3, 5, 2, 4)) (.leaf (4, 1, 5, 0, 2, 3))) (.node (.leaf (2, 1, 0, 4, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 5, 2, 3, 4)) (.leaf (5, 2, 0, 3, 1, 4))) (.node (.leaf (3, 1, 2, 5, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 3, 2, 5)) (.leaf (4, 5, 1, 3, 0, 2))) (.node (.leaf (2, 4, 5, 0, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 2, 5, 0, 3)) (.leaf (5, 4, 3, 0, 1, 2))) (.node (.leaf (3, 5, 0, 2, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 5, 1, 3, 4)) (.leaf (4, 3, 0, 2, 1, 5))) (.node (.leaf (2, 3, 1, 5, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 4, 2, 5)) (.leaf (5, 3, 1, 4, 0, 2))) (.node (.leaf (3, 2, 5, 0, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 2, 4, 1, 3)) (.leaf (5, 0, 4, 1, 2, 3))) (.node (.leaf (3, 0, 1, 4, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 4, 0, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 2, 5, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 1, 4, 3, 5)) (.leaf (4, 2, 1, 5, 0, 3))) (.node (.leaf (2, 1, 5, 0, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 3, 5, 0, 4)) (.leaf (5, 2, 4, 0, 1, 3))) (.node (.leaf (3, 2, 0, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 5, 1, 2, 3)) (.leaf (5, 0, 1, 3, 2, 4))) (.node (.leaf (2, 5, 1, 4, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 3, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 4, 0, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 2, 5, 1, 4)) (.leaf (4, 3, 5, 0, 1, 2))) (.node (.leaf (2, 4, 0, 3, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 5, 0, 2, 4)) (.leaf (5, 4, 0, 2, 1, 3))) (.node (.leaf (3, 4, 1, 5, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (1, 0, 2, 4, 3, 5)) (.leaf (5, 1, 2, 4, 0, 3))) (.node (.leaf (3, 0, 5, 1, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 3, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 1, 0, 3, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 3, 2, 4, 5)) (.leaf (4, 1, 3, 2, 0, 5))) (.node (.leaf (2, 0, 5, 4, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 4, 3, 2, 5)) (.leaf (5, 1, 4, 3, 0, 2))) (.node (.leaf (3, 1, 2, 0, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 3, 5, 4, 1, 2)) (.leaf (4, 5, 1, 0, 2, 3))) (.node (.leaf (2, 4, 3, 1, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 2, 0, 3, 5)) (.leaf (5, 4, 2, 1, 0, 3))) (.node (.leaf (3, 4, 5, 2, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 4, 3, 1, 5)) (.leaf (4, 2, 5, 3, 0, 1))) (.node (.leaf (2, 3, 1, 0, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 5, 4, 0, 3)) (.leaf (5, 3, 1, 0, 2, 4))) (.node (.leaf (3, 2, 4, 1, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 2, 1, 3, 4)) (.leaf (5, 0, 3, 2, 1, 4))) (.node (.leaf (2, 5, 4, 3, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 3, 2, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 2, 1, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 1, 5, 4, 2, 3)) (.leaf (4, 2, 1, 0, 3, 5))) (.node (.leaf (2, 1, 4, 3, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 3, 0, 4, 5)) (.leaf (5, 2, 3, 1, 0, 4))) (.node (.leaf (3, 1, 5, 4, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 3, 2, 1, 5)) (.leaf (4, 5, 3, 2, 0, 1))) (.node (.leaf (2, 5, 1, 0, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 5, 3, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 2, 1, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 2, 1, 4, 5)) (.leaf (4, 3, 2, 1, 0, 5))) (.node (.leaf (2, 3, 5, 4, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 4, 2, 0, 5)) (.leaf (5, 3, 4, 2, 0, 1))) (.node (.leaf (3, 4, 1, 0, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 4, 3, 1, 2)) (.leaf (5, 1, 2, 0, 3, 4))) (.node (.leaf (3, 0, 4, 2, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 3, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 5, 3, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 4, 3, 2, 5)) (.leaf (4, 1, 5, 3, 0, 2))) (.node (.leaf (2, 1, 3, 0, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 5, 4, 2, 3)) (.leaf (5, 2, 1, 0, 3, 4))) (.node (.leaf (3, 1, 4, 2, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 2, 1, 3, 5)) (.leaf (4, 5, 2, 1, 0, 3))) (.node (.leaf (2, 4, 5, 3, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 3, 2, 0, 5)) (.leaf (5, 4, 3, 2, 0, 1))) (.node (.leaf (3, 5, 1, 0, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 5, 4, 1, 3)) (.leaf (4, 3, 1, 0, 2, 5))) (.node (.leaf (2, 3, 4, 1, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 2, 0, 4, 5)) (.leaf (5, 3, 2, 1, 0, 4))) (.node (.leaf (3, 2, 5, 4, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 3, 2, 1, 4)) (.leaf (5, 0, 4, 3, 1, 2))) (.node (.leaf (3, 0, 2, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 4, 3, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 3, 2, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 3, 1, 4, 5)) (.leaf (4, 2, 3, 1, 0, 5))) (.node (.leaf (2, 1, 5, 4, 0, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 4, 3, 0, 5)) (.leaf (5, 2, 4, 3, 0, 1))) (.node (.leaf (3, 2, 1, 0, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 5, 3, 1, 2)) (.leaf (5, 0, 2, 1, 3, 4))) (.node (.leaf (2, 5, 3, 1, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 2, 0, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 4, 2, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 4, 2, 1, 5)) (.leaf (4, 3, 5, 2, 0, 1))) (.node (.leaf (2, 4, 1, 0, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 5, 4, 0, 2)) (.leaf (5, 4, 1, 0, 2, 3))) (.node (.leaf (3, 4, 2, 1, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (1, 0, 3, 2, 4, 5)) (.leaf (5, 1, 3, 2, 0, 4))) (.node (.leaf (3, 0, 5, 4, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 4, 3, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 1, 2, 0, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))))))))))

def quads360 (i : Fin 360) : Tup6 := quads360Tree.get i.val

def raw360 (p : Fin 360 × Bool) : Tup6 :=
  let (r0, r1, r2, r3, u, w) := quads360 p.1
  if p.2 then (r0, r1, r2, r3, w, u) else (r0, r1, r2, r3, u, w)

def inv360Fun (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let r1 := p1 - (if p0 < p1 then 1 else 0)
  let r2 := p2 - (if p0 < p2 then 1 else 0) - (if p1 < p2 then 1 else 0)
  let r3 := p3 - (if p0 < p3 then 1 else 0) - (if p1 < p3 then 1 else 0) - (if p2 < p3 then 1 else 0)
  let idx := ((p0 * 5 + r1) * 4 + r2) * 3 + r3
  idx * 2 + (if p5 < p4 then 1 else 0)

private def raw360Nat (i : Nat) (b : Bool) : Tup6 :=
  let (r0, r1, r2, r3, u, w) := quads360Tree.get i
  if b then (r0, r1, r2, r3, w, u) else (r0, r1, r2, r3, u, w)

private lemma raw360_check_bool :
    (List.range 30).all (fun g => (List.range 12).all (fun k =>
      let i := g * 12 + k
      [false, true].all (fun b =>
        let t := raw360Nat i b
        tup6InjBool t &&
        (inv360Fun t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val ==
         i * 2 + (if b then 1 else 0))))) = true := by decide

lemma raw360_spec (p : Fin 360 × Bool) :
    tup6InjBool (raw360 p) = true ∧
    inv360Fun (raw360 p).1.val (raw360 p).2.1.val (raw360 p).2.2.1.val
              (raw360 p).2.2.2.1.val (raw360 p).2.2.2.2.1.val (raw360 p).2.2.2.2.2.val =
    p.1.val * 2 + (if p.2 then 1 else 0) := by
  rcases p with ⟨i, b⟩
  have hg : i.val / 12 < 30 := by omega
  have hk : i.val % 12 < 12 := by omega
  have h1 := forall_lt_of_range_all (forall_lt_of_range_all raw360_check_bool (i.val / 12) hg) (i.val % 12) hk
  have heq : i.val / 12 * 12 + i.val % 12 = i.val := by omega
  have h2 : tup6InjBool (raw360Nat i.val b) = true ∧
      (inv360Fun (raw360Nat i.val b).1.val (raw360Nat i.val b).2.1.val
                 (raw360Nat i.val b).2.2.1.val (raw360Nat i.val b).2.2.2.1.val
                 (raw360Nat i.val b).2.2.2.2.1.val (raw360Nat i.val b).2.2.2.2.2.val ==
       i.val * 2 + (if b then 1 else 0)) = true := by
    rw [heq] at h1
    cases b <;> simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    · exact h1.1
    · exact h1.2
  exact ⟨h2.1, beq_iff_eq.mp h2.2⟩

noncomputable def mkPerm360 (p : Fin 360 × Bool) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (tup6ToFun (raw360 p)) (bij_of_tup6InjBool (raw360_spec p).1)

private lemma card_perm6_t4 : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  simp [Fintype.card_perm, Nat.factorial]

lemma mkPerm360_bij : Function.Bijective mkPerm360 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q hpq => ?_, by simp [card_perm6_t4]⟩
  rcases p with ⟨pi, pb⟩; rcases q with ⟨qi, qb⟩
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 6) => inv360Fun (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val) hpq
  change inv360Fun (raw360 (pi, pb)).1.val (raw360 (pi, pb)).2.1.val (raw360 (pi, pb)).2.2.1.val
                   (raw360 (pi, pb)).2.2.2.1.val (raw360 (pi, pb)).2.2.2.2.1.val (raw360 (pi, pb)).2.2.2.2.2.val =
         inv360Fun (raw360 (qi, qb)).1.val (raw360 (qi, qb)).2.1.val (raw360 (qi, qb)).2.2.1.val
                   (raw360 (qi, qb)).2.2.2.1.val (raw360 (qi, qb)).2.2.2.2.1.val (raw360 (qi, qb)).2.2.2.2.2.val at h1
  rw [(raw360_spec (pi, pb)).2, (raw360_spec (qi, qb)).2] at h1
  change pi.val * 2 + (if pb then 1 else 0) = qi.val * 2 + (if qb then 1 else 0) at h1
  cases pb <;> cases qb <;> simp only [↓reduceIte, Bool.false_eq_true] at h1
  all_goals first | omega | (have hpi : pi = qi := Fin.ext (by omega); subst hpi; rfl)

/-- Symmetrization collapse for any `t = 4` functional symmetric in vertices `4` and `5`. -/
lemma symmetrize_t4_collapse (F : FinDigraph 6 → Int)
    (hsym : ∀ (H : FinDigraph 6) (i : Fin 360),
      F (H.permute (mkPerm360 (i, true))) = F (H.permute (mkPerm360 (i, false))))
    (H : FinDigraph 6) :
    symmetrize F H = 2 * ∑ i : Fin 360, F (H.permute (mkPerm360 (i, false))) := by
  unfold symmetrize
  rw [← Fintype.sum_equiv (Equiv.ofBijective mkPerm360 mkPerm360_bij) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : Fin 360,
      (∑ b : Bool, F (H.permute (mkPerm360 (i, b)))) = 2 * F (H.permute (mkPerm360 (i, false))) := by
    intro i
    rw [Fintype.sum_bool, hsym H i]
    ring
  simp only [Equiv.ofBijective_apply]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]

/-- Nested 30×12 sum over `Fin 360` with recursion depth ≤ 30 for fast pure-kernel `decide`. -/
def sum360Aux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | g + 1 =>
    let base := g * 12
    sum360Aux f g +
      f base + f (base + 1) + f (base + 2) + f (base + 3) +
      f (base + 4) + f (base + 5) + f (base + 6) + f (base + 7) +
      f (base + 8) + f (base + 9) + f (base + 10) + f (base + 11)

lemma sum360Aux_eq (f : Nat → Int) :
    ∀ g : Nat, sum360Aux f g = ∑ i : Fin (g * 12), f i.val
  | 0 => by simp [sum360Aux]
  | g + 1 => by
    have ih := sum360Aux_eq f g
    simp only [sum360Aux, ih]
    have hsplit : (g + 1) * 12 = g * 12 + 12 := by omega
    rw [hsplit, Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    have h12 : (∑ j : Fin 12, f (g * 12 + j.val)) =
        f (g * 12) + f (g * 12 + 1) + f (g * 12 + 2) + f (g * 12 + 3) +
        f (g * 12 + 4) + f (g * 12 + 5) + f (g * 12 + 6) + f (g * 12 + 7) +
        f (g * 12 + 8) + f (g * 12 + 9) + f (g * 12 + 10) + f (g * 12 + 11) := by
      simp [Fin.sum_univ_succ]
      ring
    rw [h12]
    ring

lemma sum360_eq (f : Nat → Int) :
    sum360Aux f 30 = ∑ i : Fin 360, f i.val :=
  sum360Aux_eq f 30

end LeanCH.FlagSOS
