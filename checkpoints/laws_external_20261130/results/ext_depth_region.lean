import checkpoints.laws_external_20261130.results.ext_retained_segment

namespace LeanCH.BR.ExtDepthRegion
open Finset BRq2 BRq3 ExtMarkedPuncture ExtRetainedSegment
open ExtTightDipAndWindow (bfs bfs_sub)
open ExtRowInduction (CHdegAt)

/-- If the whole next layer can be removed, the punctured prefix already
has minimum degree d. This includes an empty next layer. -/
theorem prefix_order {D : CH.Digraph} {V : Finset ℕ} {u q r d k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 1 ≤ q) (small : (bfs D V u (k + 1)).card + d ≤ r)
    (ne : (puncture D V u k).Nonempty) (ch : CHdegAt q d) :
    q*d < (puncture D V u k).card := by
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  have uv : U ⊆ V := by
    intro x hx
    obtain ⟨i,_,ix⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i ix
  apply ch D U ne _ (free.mono_set uv)
  intro v hv
  have kept : outN D V v \ N ⊆ outN D U v := by
    intro x hx
    obtain ⟨xa,xn⟩ := mem_sdiff.mp hx
    have loc := puncture_step free hu kq hv xa
    rw [puncture_succ] at loc
    exact mem_outN.mpr ⟨(mem_union.mp loc).resolve_right xn,(mem_outN.mp xa).2⟩
  have := card_le_card kept
  have := card_le_card_sdiff_add_card (s := outN D V v) (t := N)
  have := deg v (uv hv)
  change N.card+d ≤ r at small
  omega

/-- Exact arithmetic certificate for arbitrary earlier excess p and current
excess e, including the clipped h=0 case. k is the depth before the top. -/
theorem surplus_payment_of_order {D : CH.Digraph} {V : Finset ℕ} {u q r k d p e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (ed : e < d)
    (ch : CHdegAt q d) (nq : (bfs D V u (k + 1)).card ≤ q)
    (core : (puncture D V u k).card = k * r+p) (width : (bfs D V u (k + 1)).card + p = r+e)
    (budget : if p < d + e then k * r + d*d ≤ q * d + e*e+p*(d - (e + 1)) else k * r + p ≤ q * d) :
    ∃ z ∈ bfs D V u (k+1), (outN D V z \ bfs D V u (k+2)).card ≤ e ∧
      r ≤ (bfs D V u (k+2)).card+e := by
  by_cases hp : p < d+e
  · simp only [hp, ↓reduceIte] at budget
    let h := d+e-p
    have hh : h+p=d+e := Nat.sub_add_cancel (by omega)
    have ha : d-(e+1)+(e+1)=d := Nat.sub_add_cancel (by omega)
    have identity : p+h+h*(d-(e+1)) + e*e + p*(d-(e+1)) = d*d := by
      let a := d-(e+1)
      change p+h+h*a+e*e+p*a = d*d
      calc
        _ = (h+p)*(a+1)+e*e := by ring
        _ = (d+e)*(a+1)+e*e := by rw [hh]
        _ = d*d := by
          have eq : d=a+(e+1) := ha.symm
          conv_lhs => rw [eq]
          conv_rhs => rw [eq]
          ring
    have cost : (puncture D V u k).card+h+h*(d-(e+1)) ≤ q*d := by omega
    obtain ⟨z,hz,hl,hw⟩ := retained_segment (h := h) (t := e+1) free hu deg
      kq nq (by omega) (by omega) (by omega) (by omega) (by omega) cost ch
    exact ⟨z,hz,by omega,by omega⟩
  · simp only [hp, ↓reduceIte] at budget
    have kr := Nat.mul_pos (by omega : 0<k) (by omega : 0<r)
    have lb := prefix_order free hu deg (by omega : k+1 ≤ q) (by omega : (bfs D V u (k+1)).card+d ≤ r)
      (card_pos.mp (by omega)) ch
    omega

theorem surplus_payment {D : CH.Digraph} {V : Finset ℕ} {u q r k d p e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (ed : e < d)
    (window : 2 * d - 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ q)
    (core : (puncture D V u k).card = k * r+p) (width : (bfs D V u (k + 1)).card + p = r+e)
    (budget : if p < d + e then k * r + d*d ≤ q * d + e*e+p*(d - (e + 1)) else k * r + p ≤ q * d) :
    ∃ z ∈ bfs D V u (k+1), (outN D V z \ bfs D V u (k+2)).card ≤ e ∧
      r ≤ (bfs D V u (k+2)).card+e := by
  exact surplus_payment_of_order free hu deg k1 kq d2 dr ed (shen_degree d2 window) nq core width budget

/-- Every zero return in this depth region has a clean top vertex, for
arbitrary nonnegative earlier excess p and arbitrary earlier widths. -/
theorem zero_return_at_depth {D : CH.Digraph} {V : Finset ℕ} {u q r k d p : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (rq : r ≤ q)
    (window : 2 * d - 2 ≤ q) (sq : r ≤ d * d) (reach : k * r + d*d ≤ q * d)
    (core : (puncture D V u k).card = k * r+p) (width : (bfs D V u (k + 1)).card + p = r) :
    ∃ z ∈ bfs D V u (k+1), outN D V z ⊆ bfs D V u (k+2) ∧ r ≤ (bfs D V u (k+2)).card := by
  obtain ⟨z,hz,hl,hw⟩ := surplus_payment (e := 0) free hu deg k1 kq d2 dr (by omega)
    window (by omega) core (by simpa using width) (by split <;> omega)
  exact ⟨z,hz,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)),by omega⟩

#print axioms surplus_payment
#print axioms zero_return_at_depth
end LeanCH.BR.ExtDepthRegion
