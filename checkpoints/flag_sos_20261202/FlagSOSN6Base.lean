import checkpoints.flag_sos_20261202.TriFreeCanon6
import checkpoints.flag_sos_20261202.FlagSOSN5

/-!
# Generic `N = 6` Symmetrization Collapse (`S_6 = 720 → 90 + 120`)

Provides certificate-independent `S_6` bijections (`Fin 90 × Bool × Bool × Bool ≃ Perm (Fin 6)`
and `Fin 120 × Fin 6 ≃ Perm (Fin 6)`), `t = 2` 5-edge code helpers, and the exact
finite-`n` `N = 6` out-degree-on-4-flags vanishing lemma.
-/

namespace LeanCH.FlagSOS

open Finset

abbrev Tup6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

/-- Base-3 code in `0..242` for the 5 edges `(r0,a),(r0,b),(r1,a),(r1,b),(a,b)`. -/
def code5T2H {N : Nat} (H : FinDigraph N) (r0 r1 a b : Fin N) : Nat :=
  edgeTritH H r0 a + 3 * edgeTritH H r0 b + 9 * edgeTritH H r1 a +
  27 * edgeTritH H r1 b + 81 * edgeTritH H a b

lemma code5T2H_lt {N : Nat} (H : FinDigraph N) (r0 r1 a b : Fin N) : code5T2H H r0 r1 a b < 243 := by
  unfold code5T2H
  have h1 := edgeTritH_lt H r0 a; have h2 := edgeTritH_lt H r0 b
  have h3 := edgeTritH_lt H r1 a; have h4 := edgeTritH_lt H r1 b; have h5 := edgeTritH_lt H a b
  omega

def swapAB_5 (c : Nat) : Nat :=
  (c / 3) % 3 + 3 * (c % 3) + 9 * ((c / 27) % 3) +
  27 * ((c / 9) % 3) + 81 * flipTrit ((c / 81) % 3)

lemma code5T2H_swapAB {N : Nat} {H : FinDigraph N} (h : H.TriFree) (r0 r1 a b : Fin N) :
    code5T2H H r0 r1 b a = swapAB_5 (code5T2H H r0 r1 a b) := by
  unfold code5T2H swapAB_5
  rw [edgeTritH_symm h a b]
  have h1 := edgeTritH_lt H r0 a; have h2 := edgeTritH_lt H r0 b
  have h3 := edgeTritH_lt H r1 a; have h4 := edgeTritH_lt H r1 b; have h5 := edgeTritH_lt H a b
  set s := edgeTritH H r0 a + 3 * edgeTritH H r0 b + 9 * edgeTritH H r1 a + 27 * edgeTritH H r1 b + 81 * edgeTritH H a b
  have d0 : s % 3 = edgeTritH H r0 a := by omega
  have d1 : s / 3 % 3 = edgeTritH H r0 b := by omega
  have d2 : s / 9 % 3 = edgeTritH H r1 a := by omega
  have d3 : s / 27 % 3 = edgeTritH H r1 b := by omega
  have d4 : s / 81 % 3 = edgeTritH H a b := by omega
  rw [d0, d1, d2, d3, d4]

def parts90Tree : BinTree Tup6 :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 3, 4, 5)) (.leaf (4, 1, 0, 3, 2, 5))) (.node (.leaf (2, 0, 1, 5, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 2, 4, 3, 5)) (.leaf (5, 1, 0, 4, 2, 3))) (.node (.leaf (3, 1, 0, 2, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 3, 1, 5, 2, 4)) (.leaf (4, 5, 0, 1, 2, 3))) (.node (.leaf (2, 4, 0, 3, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 2, 3, 5)) (.leaf (5, 4, 0, 2, 1, 3))) (.node (.leaf (3, 4, 0, 5, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 1, 4, 3, 5)) (.leaf (4, 2, 0, 5, 1, 3))) (.node (.leaf (2, 3, 0, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 5, 3, 4)) (.leaf (5, 3, 0, 1, 2, 4))) (.node (.leaf (3, 2, 0, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 2, 3, 4)) (.leaf (5, 0, 1, 3, 2, 4))) (.node (.leaf (2, 5, 0, 4, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 3, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 2, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 5, 3, 4)) (.leaf (4, 2, 0, 1, 3, 5))) (.node (.leaf (2, 1, 0, 4, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 3, 4, 5)) (.leaf (5, 2, 0, 3, 1, 4))) (.node (.leaf (3, 1, 0, 5, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 3, 2, 5)) (.leaf (4, 5, 0, 3, 1, 2))) (.node (.leaf (2, 5, 0, 1, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 5, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 0, 2, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 1, 2, 4, 5)) (.leaf (4, 3, 0, 2, 1, 5))) (.node (.leaf (2, 3, 0, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 4, 2, 5)) (.leaf (5, 3, 0, 4, 1, 2))) (.node (.leaf (3, 4, 0, 1, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 4, 2, 3)) (.leaf (5, 1, 0, 2, 3, 4))) (.node (.leaf (3, 0, 1, 4, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 1, 3, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 5, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 1, 2, 4, 3, 5)) (.leaf (4, 1, 0, 5, 2, 3))) (.node (.leaf (2, 1, 0, 3, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 0, 2, 5, 3, 4)) (.leaf (5, 2, 0, 1, 3, 4))) (.node (.leaf (3, 1, 0, 4, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 2, 3, 5)) (.leaf (4, 5, 0, 2, 1, 3))) (.node (.leaf (2, 4, 0, 5, 1, 3)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 4, 0, 3, 2, 5)) (.leaf (5, 4, 0, 3, 1, 2))) (.node (.leaf (3, 5, 0, 1, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 2, 1, 5, 3, 4)) (.leaf (4, 3, 0, 1, 2, 5))) (.node (.leaf (2, 3, 0, 4, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 2, 4, 5)) (.leaf (5, 3, 0, 2, 1, 4))) (.node (.leaf (3, 2, 0, 5, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 5, 1, 3, 2, 4)) (.leaf (5, 0, 1, 4, 2, 3))) (.node (.leaf (3, 0, 1, 2, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 4, 2, 3)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 0, 1, 3, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 1, 3, 4, 5)) (.leaf (4, 2, 0, 3, 1, 5))) (.node (.leaf (2, 1, 0, 5, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 2, 0, 4, 3, 5)) (.leaf (5, 2, 0, 4, 1, 3))) (.node (.leaf (3, 2, 0, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 4, 1, 5, 2, 3)) (.leaf (5, 0, 1, 2, 3, 4))) (.node (.leaf (2, 5, 0, 3, 1, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 5, 0, 2, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (3, 5, 0, 4, 1, 2)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 1, 4, 2, 5)) (.leaf (4, 3, 0, 5, 1, 2))) (.node (.leaf (2, 4, 0, 1, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (1, 3, 0, 5, 2, 4)) (.leaf (5, 4, 0, 1, 2, 3))) (.node (.leaf (3, 4, 0, 2, 1, 5)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (1, 0, 2, 3, 4, 5)) (.leaf (5, 1, 0, 3, 2, 4))) (.node (.leaf (3, 0, 1, 5, 2, 4)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (2, 0, 1, 4, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (4, 1, 0, 2, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))))))))
def pairs120Tree : BinTree Tup6 :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf (0, 3, 4, 5, 1, 2)) (.leaf (3, 2, 4, 5, 1, 0))) (.node (.leaf (1, 2, 3, 5, 4, 0)) (.leaf (4, 1, 2, 3, 5, 0)))) (.node (.node (.leaf (0, 2, 3, 4, 5, 1)) (.leaf (4, 2, 3, 5, 0, 1))) (.node (.leaf (2, 1, 4, 5, 3, 0)) (.leaf (5, 1, 2, 4, 3, 0))))) (.node (.node (.node (.leaf (0, 2, 4, 5, 3, 1)) (.leaf (3, 1, 2, 5, 4, 0))) (.node (.leaf (2, 3, 4, 5, 0, 1)) (.leaf (5, 2, 3, 4, 1, 0)))) (.node (.node (.leaf (1, 3, 4, 5, 2, 0)) (.leaf (4, 1, 3, 5, 2, 0))) (.node (.leaf (2, 1, 3, 4, 5, 0)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 3, 4, 5, 2, 1)) (.leaf (3, 1, 4, 5, 2, 0))) (.node (.leaf (1, 2, 3, 4, 5, 0)) (.leaf (5, 2, 3, 4, 0, 1)))) (.node (.node (.leaf (1, 3, 4, 5, 0, 2)) (.leaf (4, 2, 3, 5, 1, 0))) (.node (.leaf (2, 1, 3, 5, 4, 0)) (.leaf (5, 1, 2, 3, 4, 0))))) (.node (.node (.node (.leaf (0, 2, 3, 5, 4, 1)) (.leaf (3, 1, 2, 4, 5, 0))) (.node (.leaf (2, 3, 4, 5, 1, 0)) (.leaf (5, 1, 3, 4, 2, 0)))) (.node (.node (.leaf (1, 2, 4, 5, 3, 0)) (.leaf (4, 1, 2, 5, 3, 0))) (.node (.leaf (3, 2, 4, 5, 0, 1)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 3, 5, 1, 4)) (.leaf (3, 0, 2, 5, 1, 4))) (.node (.leaf (1, 0, 2, 5, 4, 3)) (.leaf (4, 0, 1, 3, 5, 2)))) (.node (.node (.leaf (0, 1, 2, 4, 5, 3)) (.leaf (4, 1, 2, 5, 0, 3))) (.node (.leaf (2, 0, 1, 5, 3, 4)) (.leaf (5, 0, 1, 4, 3, 2))))) (.node (.node (.node (.leaf (0, 1, 2, 5, 3, 4)) (.leaf (3, 0, 1, 5, 4, 2))) (.node (.leaf (2, 1, 3, 5, 0, 4)) (.leaf (5, 0, 2, 4, 1, 3)))) (.node (.node (.leaf (1, 0, 3, 5, 2, 4)) (.leaf (4, 0, 1, 5, 2, 3))) (.node (.leaf (2, 0, 1, 4, 5, 3)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 1, 3, 5, 2, 4)) (.leaf (3, 0, 1, 5, 2, 4))) (.node (.leaf (1, 0, 2, 4, 5, 3)) (.leaf (5, 1, 2, 4, 0, 3)))) (.node (.node (.leaf (1, 2, 3, 5, 0, 4)) (.leaf (4, 0, 2, 5, 1, 3))) (.node (.leaf (2, 0, 1, 5, 4, 3)) (.leaf (5, 0, 1, 3, 4, 2))))) (.node (.node (.node (.leaf (0, 1, 2, 5, 4, 3)) (.leaf (3, 0, 1, 4, 5, 2))) (.node (.leaf (2, 0, 3, 5, 1, 4)) (.leaf (5, 0, 1, 4, 2, 3)))) (.node (.node (.leaf (1, 0, 2, 5, 3, 4)) (.leaf (4, 0, 1, 5, 3, 2))) (.node (.leaf (3, 1, 2, 5, 0, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, 2, 4, 5, 1, 3)) (.leaf (3, 0, 4, 5, 1, 2))) (.node (.leaf (1, 0, 3, 5, 4, 2)) (.leaf (4, 0, 2, 3, 5, 1)))) (.node (.node (.leaf (0, 1, 3, 4, 5, 2)) (.leaf (4, 1, 3, 5, 0, 2))) (.node (.leaf (2, 0, 4, 5, 3, 1)) (.leaf (5, 0, 2, 4, 3, 1))))) (.node (.node (.node (.leaf (0, 1, 4, 5, 3, 2)) (.leaf (3, 0, 2, 5, 4, 1))) (.node (.leaf (2, 1, 4, 5, 0, 3)) (.leaf (5, 0, 3, 4, 1, 2)))) (.node (.node (.leaf (1, 0, 4, 5, 2, 3)) (.leaf (4, 0, 3, 5, 2, 1))) (.node (.leaf (2, 0, 3, 4, 5, 1)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 1, 4, 5, 2, 3)) (.leaf (3, 0, 4, 5, 2, 1))) (.node (.leaf (1, 0, 3, 4, 5, 2)) (.leaf (5, 1, 3, 4, 0, 2)))) (.node (.node (.leaf (1, 2, 4, 5, 0, 3)) (.leaf (4, 0, 3, 5, 1, 2))) (.node (.leaf (2, 0, 3, 5, 4, 1)) (.leaf (5, 0, 2, 3, 4, 1))))) (.node (.node (.node (.leaf (0, 1, 3, 5, 4, 2)) (.leaf (3, 0, 2, 4, 5, 1))) (.node (.leaf (2, 0, 4, 5, 1, 3)) (.leaf (5, 0, 3, 4, 2, 1)))) (.node (.node (.leaf (1, 0, 4, 5, 3, 2)) (.leaf (4, 0, 2, 5, 3, 1))) (.node (.leaf (3, 1, 4, 5, 0, 2)) (.leaf (0, 1, 2, 3, 4, 5))))))) (.node (.node (.node (.node (.node (.leaf (0, 2, 3, 4, 1, 5)) (.leaf (3, 0, 2, 4, 1, 5))) (.node (.leaf (1, 0, 2, 3, 4, 5)) (.leaf (4, 0, 1, 2, 5, 3)))) (.node (.node (.leaf (0, 1, 2, 3, 5, 4)) (.leaf (4, 1, 2, 3, 0, 5))) (.node (.leaf (2, 0, 1, 4, 3, 5)) (.leaf (5, 0, 1, 2, 3, 4))))) (.node (.node (.node (.leaf (0, 1, 2, 4, 3, 5)) (.leaf (3, 0, 1, 2, 4, 5))) (.node (.leaf (2, 1, 3, 4, 0, 5)) (.leaf (5, 0, 2, 3, 1, 4)))) (.node (.node (.leaf (1, 0, 3, 4, 2, 5)) (.leaf (4, 0, 1, 3, 2, 5))) (.node (.leaf (2, 0, 1, 3, 5, 4)) (.leaf (0, 1, 2, 3, 4, 5)))))) (.node (.node (.node (.node (.leaf (0, 1, 3, 4, 2, 5)) (.leaf (3, 0, 1, 4, 2, 5))) (.node (.leaf (1, 0, 2, 3, 5, 4)) (.leaf (5, 1, 2, 3, 0, 4)))) (.node (.node (.leaf (1, 2, 3, 4, 0, 5)) (.leaf (4, 0, 2, 3, 1, 5))) (.node (.leaf (2, 0, 1, 3, 4, 5)) (.leaf (5, 0, 1, 2, 4, 3))))) (.node (.node (.node (.leaf (0, 1, 2, 3, 4, 5)) (.leaf (3, 0, 1, 2, 5, 4))) (.node (.leaf (2, 0, 3, 4, 1, 5)) (.leaf (5, 0, 1, 3, 2, 4)))) (.node (.node (.leaf (1, 0, 2, 4, 3, 5)) (.leaf (4, 0, 1, 2, 3, 5))) (.node (.leaf (3, 1, 2, 4, 0, 5)) (.leaf (0, 1, 2, 3, 4, 5)))))))))

def parts90 (i : Fin 90) : Tup6 := parts90Tree.get i.val
def pairs120 (i : Fin 120) : Tup6 := pairs120Tree.get i.val

def tup6ToFun (t : Tup6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1 | ⟨4, _⟩ => t.2.2.2.2.1 | ⟨5, _⟩ => t.2.2.2.2.2

def raw90 (p : Fin 90 × Bool × Bool × Bool) : Tup6 :=
  let (r0, r1, a, b, c, d) := parts90 p.1
  let (p2, p3) := if p.2.2.1 then (b, a) else (a, b)
  let (p4, p5) := if p.2.2.2 then (d, c) else (c, d)
  if p.2.1 then (r0, r1, p4, p5, p2, p3) else (r0, r1, p2, p3, p4, p5)

def raw120 (p : Fin 120 × Fin 6) : Tup6 :=
  let (r, a, b, c, z, u) := pairs120 p.1
  match p.2 with
  | ⟨0, _⟩ => (r, a, b, c, z, u)
  | ⟨1, _⟩ => (r, a, c, b, z, u)
  | ⟨2, _⟩ => (r, b, a, c, z, u)
  | ⟨3, _⟩ => (r, b, c, a, z, u)
  | ⟨4, _⟩ => (r, c, a, b, z, u)
  | ⟨5, _⟩ => (r, c, b, a, z, u)

def tup6InjBool (t : Tup6) : Bool :=
  let p0 := t.1.val; let p1 := t.2.1.val; let p2 := t.2.2.1.val
  let p3 := t.2.2.2.1.val; let p4 := t.2.2.2.2.1.val; let p5 := t.2.2.2.2.2.val
  (((1 <<< p0) ||| (1 <<< p1) ||| (1 <<< p2) ||| (1 <<< p3) ||| (1 <<< p4) ||| (1 <<< p5)) == 63)

private lemma testBit_one_shift6 (a k : Nat) (ha : a < 6) (hk : k < 6) :
    (1 <<< a).testBit k = decide (a = k) := by
  interval_cases a <;> interval_cases k <;> decide

lemma bij_of_tup6InjBool {t : Tup6} (h : tup6InjBool t = true) :
    Function.Bijective (tup6ToFun t) := by
  apply Finite.surjective_iff_bijective.mp
  intro k
  unfold tup6InjBool at h
  rw [beq_iff_eq] at h
  have h63 : (63 : Nat).testBit k.val = true := by rcases k with ⟨kv, hkv⟩; dsimp; interval_cases kv <;> decide
  have hbit : (((1 <<< t.1.val) ||| (1 <<< t.2.1.val) ||| (1 <<< t.2.2.1.val) |||
      (1 <<< t.2.2.2.1.val) ||| (1 <<< t.2.2.2.2.1.val) ||| (1 <<< t.2.2.2.2.2.val)).testBit k.val) = true := by
    rw [h]; exact h63
  simp only [Nat.testBit_or, Bool.or_eq_true] at hbit
  rw [testBit_one_shift6 _ _ t.1.isLt k.isLt, testBit_one_shift6 _ _ t.2.1.isLt k.isLt,
      testBit_one_shift6 _ _ t.2.2.1.isLt k.isLt, testBit_one_shift6 _ _ t.2.2.2.1.isLt k.isLt,
      testBit_one_shift6 _ _ t.2.2.2.2.1.isLt k.isLt, testBit_one_shift6 _ _ t.2.2.2.2.2.isLt k.isLt] at hbit
  rcases hbit with ((((h' | h') | h') | h') | h') | h'
  · exact ⟨0, Fin.ext (of_decide_eq_true h')⟩
  · exact ⟨1, Fin.ext (of_decide_eq_true h')⟩
  · exact ⟨2, Fin.ext (of_decide_eq_true h')⟩
  · exact ⟨3, Fin.ext (of_decide_eq_true h')⟩
  · exact ⟨4, Fin.ext (of_decide_eq_true h')⟩
  · exact ⟨5, Fin.ext (of_decide_eq_true h')⟩

def pairIdx6 (a b : Nat) : Nat := a * 5 + (if b < a then b else b - 1)

def inv90Fun (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let b1 := decide (p3 < p2)
  let a0 := if b1 then p3 else p2; let b0 := if b1 then p2 else p3
  let b2 := decide (p5 < p4)
  let c0 := if b2 then p5 else p4; let d0 := if b2 then p4 else p5
  let b3 := decide (c0 < a0)
  let b0' := if b3 then d0 else b0
  let c0' := if b3 then a0 else c0; let d0' := if b3 then b0 else d0
  let rk := (if c0' < b0' then 1 else 0) + (if d0' < b0' then 1 else 0)
  let idx := pairIdx6 p0 p1 * 3 + rk
  let b1' := if b3 then b2 else b1; let b2' := if b3 then b1 else b2
  idx * 8 + (if b3 then 4 else 0) + (if b1' then 2 else 0) + (if b2' then 1 else 0)

def inv120Fun (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let u_rk := p5 - (if p0 < p5 then 1 else 0) - (if p4 < p5 then 1 else 0)
  let idx := pairIdx6 p0 p4 * 4 + u_rk
  let c12 := decide (p1 < p2); let c13 := decide (p1 < p3); let c23 := decide (p2 < p3)
  let s := if c12 && c23 then 0 else if c13 && !c23 then 1 else if !c12 && c13 then 2
           else if c12 && !c13 then 3 else if !c13 && c23 then 4 else 5
  idx * 6 + s

private def raw90Nat (i : Nat) (b3 b1 b2 : Bool) : Tup6 :=
  let (r0, r1, a, b, c, d) := parts90Tree.get i
  let (p2, p3) := if b1 then (b, a) else (a, b)
  let (p4, p5) := if b2 then (d, c) else (c, d)
  if b3 then (r0, r1, p4, p5, p2, p3) else (r0, r1, p2, p3, p4, p5)

private def raw120Nat (i s : Nat) : Tup6 :=
  let (r, a, b, c, z, u) := pairs120Tree.get i
  match s with
  | 0 => (r, a, b, c, z, u) | 1 => (r, a, c, b, z, u) | 2 => (r, b, a, c, z, u)
  | 3 => (r, b, c, a, z, u) | 4 => (r, c, a, b, z, u) | _ => (r, c, b, a, z, u)

private lemma raw90_check_bool :
    (List.range 30).all (fun g => (List.range 3).all (fun k =>
      let i := g * 3 + k
      [false, true].all (fun b3 => [false, true].all (fun b1 => [false, true].all (fun b2 =>
        let t := raw90Nat i b3 b1 b2
        tup6InjBool t &&
        (inv90Fun t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val ==
         i * 8 + (if b3 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0))))))) = true := by decide

private lemma raw120_check_bool :
    (List.range 30).all (fun g => (List.range 4).all (fun k =>
      let i := g * 4 + k
      (List.range 6).all (fun s =>
        let t := raw120Nat i s
        tup6InjBool t &&
        (inv120Fun t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val ==
         i * 6 + s)))) = true := by decide

lemma raw90_spec (p : Fin 90 × Bool × Bool × Bool) :
    tup6InjBool (raw90 p) = true ∧
    inv90Fun (raw90 p).1.val (raw90 p).2.1.val (raw90 p).2.2.1.val
             (raw90 p).2.2.2.1.val (raw90 p).2.2.2.2.1.val (raw90 p).2.2.2.2.2.val =
    p.1.val * 8 + (if p.2.1 then 4 else 0) + (if p.2.2.1 then 2 else 0) + (if p.2.2.2 then 1 else 0) := by
  rcases p with ⟨i, b3, b1, b2⟩
  have hg : i.val / 3 < 30 := by omega
  have hk : i.val % 3 < 3 := by omega
  have h1 := forall_lt_of_range_all (forall_lt_of_range_all raw90_check_bool (i.val / 3) hg) (i.val % 3) hk
  have heq : i.val / 3 * 3 + i.val % 3 = i.val := by omega
  have h2 : tup6InjBool (raw90Nat i.val b3 b1 b2) = true ∧
      (inv90Fun (raw90Nat i.val b3 b1 b2).1.val (raw90Nat i.val b3 b1 b2).2.1.val
                (raw90Nat i.val b3 b1 b2).2.2.1.val (raw90Nat i.val b3 b1 b2).2.2.2.1.val
                (raw90Nat i.val b3 b1 b2).2.2.2.2.1.val (raw90Nat i.val b3 b1 b2).2.2.2.2.2.val ==
       i.val * 8 + (if b3 then 4 else 0) + (if b1 then 2 else 0) + (if b2 then 1 else 0)) = true := by
    rw [heq] at h1
    cases b3 <;> cases b1 <;> cases b2 <;> simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    · exact h1.1.1.1
    · exact h1.1.1.2
    · exact h1.1.2.1
    · exact h1.1.2.2
    · exact h1.2.1.1
    · exact h1.2.1.2
    · exact h1.2.2.1
    · exact h1.2.2.2
  exact ⟨h2.1, beq_iff_eq.mp h2.2⟩

private lemma raw120_eq_nat (i : Fin 120) (s : Fin 6) : raw120 (i, s) = raw120Nat i.val s.val := by
  rcases s with ⟨sv, hsv⟩; interval_cases sv <;> rfl

lemma raw120_spec (p : Fin 120 × Fin 6) :
    tup6InjBool (raw120 p) = true ∧
    inv120Fun (raw120 p).1.val (raw120 p).2.1.val (raw120 p).2.2.1.val
              (raw120 p).2.2.2.1.val (raw120 p).2.2.2.2.1.val (raw120 p).2.2.2.2.2.val =
    p.1.val * 6 + p.2.val := by
  rcases p with ⟨i, s⟩
  rw [raw120_eq_nat]
  have hg : i.val / 4 < 30 := by omega
  have hk : i.val % 4 < 4 := by omega
  have h1 := forall_lt_of_range_all (forall_lt_of_range_all (forall_lt_of_range_all raw120_check_bool (i.val / 4) hg) (i.val % 4) hk) s.val s.isLt
  have heq : i.val / 4 * 4 + i.val % 4 = i.val := by omega
  rw [heq, Bool.and_eq_true] at h1
  exact ⟨h1.1, beq_iff_eq.mp h1.2⟩

noncomputable def mkPerm90 (p : Fin 90 × Bool × Bool × Bool) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (tup6ToFun (raw90 p)) (bij_of_tup6InjBool (raw90_spec p).1)
noncomputable def mkPerm120 (p : Fin 120 × Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (tup6ToFun (raw120 p)) (bij_of_tup6InjBool (raw120_spec p).1)

private lemma card_perm6 : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  simp [Fintype.card_perm, Nat.factorial]

lemma mkPerm90_bij : Function.Bijective mkPerm90 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q hpq => ?_, by simp [card_perm6]⟩
  rcases p with ⟨pi, pb3, pb1, pb2⟩; rcases q with ⟨qi, qb3, qb1, qb2⟩
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 6) => inv90Fun (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val) hpq
  change inv90Fun (raw90 (pi, pb3, pb1, pb2)).1.val (raw90 (pi, pb3, pb1, pb2)).2.1.val
                  (raw90 (pi, pb3, pb1, pb2)).2.2.1.val (raw90 (pi, pb3, pb1, pb2)).2.2.2.1.val
                  (raw90 (pi, pb3, pb1, pb2)).2.2.2.2.1.val (raw90 (pi, pb3, pb1, pb2)).2.2.2.2.2.val =
         inv90Fun (raw90 (qi, qb3, qb1, qb2)).1.val (raw90 (qi, qb3, qb1, qb2)).2.1.val
                  (raw90 (qi, qb3, qb1, qb2)).2.2.1.val (raw90 (qi, qb3, qb1, qb2)).2.2.2.1.val
                  (raw90 (qi, qb3, qb1, qb2)).2.2.2.2.1.val (raw90 (qi, qb3, qb1, qb2)).2.2.2.2.2.val at h1
  rw [(raw90_spec (pi, pb3, pb1, pb2)).2, (raw90_spec (qi, qb3, qb1, qb2)).2] at h1
  change pi.val * 8 + (if pb3 then 4 else 0) + (if pb1 then 2 else 0) + (if pb2 then 1 else 0) =
         qi.val * 8 + (if qb3 then 4 else 0) + (if qb1 then 2 else 0) + (if qb2 then 1 else 0) at h1
  cases pb3 <;> cases pb1 <;> cases pb2 <;> cases qb3 <;> cases qb1 <;> cases qb2 <;> simp only [↓reduceIte, Bool.false_eq_true] at h1
  all_goals first | omega | (have hpi : pi = qi := Fin.ext (by omega); subst hpi; rfl)

lemma mkPerm120_bij : Function.Bijective mkPerm120 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q hpq => ?_, by simp [card_perm6]⟩
  rcases p with ⟨pi, ps⟩; rcases q with ⟨qi, qs⟩
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 6) => inv120Fun (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val) hpq
  change inv120Fun (raw120 (pi, ps)).1.val (raw120 (pi, ps)).2.1.val (raw120 (pi, ps)).2.2.1.val
                   (raw120 (pi, ps)).2.2.2.1.val (raw120 (pi, ps)).2.2.2.2.1.val (raw120 (pi, ps)).2.2.2.2.2.val =
         inv120Fun (raw120 (qi, qs)).1.val (raw120 (qi, qs)).2.1.val (raw120 (qi, qs)).2.2.1.val
                   (raw120 (qi, qs)).2.2.2.1.val (raw120 (qi, qs)).2.2.2.2.1.val (raw120 (qi, qs)).2.2.2.2.2.val at h1
  rw [(raw120_spec (pi, ps)).2, (raw120_spec (qi, qs)).2] at h1
  change pi.val * 6 + ps.val = qi.val * 6 + qs.val at h1
  have hpi : pi = qi := Fin.ext (by omega)
  have hps : ps = qs := Fin.ext (by omega)
  subst hpi; subst hps; rfl

/-- Restrict a 6-vertex digraph to its first 4 vertices `0..3`. -/
def sub4of6 (H : FinDigraph 6) : FinDigraph 4 :=
  ⟨fun i j => H.adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩⟩

/-- Exact finite-`n` vanishing of the `rf4` out-degree term on `Fin 6 → Fin n` for out-regular `G`. -/
theorem sum_out6_eq_zero_of_regular {n : Nat} (G : CH.Digraph) (p q : Int)
    (y : FinDigraph 4 → Int)
    (hreg : ∀ v : Fin n, q * (outDeg G n v : Int) = p * (n : Int)) :
    ∑ τ : Fin 6 → Fin n,
      y (sub4of6 (induced G τ)) *
        (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨4, by omega⟩).val = true then 1 else 0) - p) = 0 := by
  have heq :
      ∑ τ : Fin 6 → Fin n,
        y (sub4of6 (induced G τ)) *
          (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨4, by omega⟩).val = true then 1 else 0) - p) =
      ∑ pair : (Fin 5 → Fin n) × Fin n,
        y (subInit (induced G pair.1)) *
          (q * (if G (pair.1 ⟨0, by omega⟩).val (pair.1 ⟨4, by omega⟩).val = true then 1 else 0) - p) := by
    refine Fintype.sum_equiv (splitLastEquiv (by omega : 1 ≤ 6)) _ _ (fun τ => ?_)
    rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero (fun _u _ => ?_)
  exact sum_out_eq_zero_of_regular (by omega : 2 ≤ 5) G p q y hreg

end LeanCH.FlagSOS
