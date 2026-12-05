import checkpoints.laws_external_20261130.results.ext_next_return

namespace LeanCH.BR.ExtRowWideDiscount
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- Each retained row can use its own loss bound even when the top has
more than q vertices. The excess of the top is charged exactly once. -/
theorem cheap_row_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (loss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h) (e1 : 1 ≤ e)
    (inc : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ 2 * q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  by_contra! short
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  let T := bfs D V u (k+2)
  have nv : N ⊆ V := bfs_sub hu _
  obtain ⟨S,sn,sc,one,total⟩ := ExtWideSegment.cheap_segment (by omega) (free.mono_set nv) ns h hs
  let Z := (U \ H) ∪ S
  have keep (z : ℕ) (zs : z ∈ S) : e+1 ≤ (outN D Z z).card+(outN D (N \ S) z).card := by
    have cover : outN D V z ⊆ (outN D Z z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      have zm : z ∈ puncture D V u (k+1) := by rw [puncture_succ]; exact mem_union_right _ (sn zs)
      have old := puncture_step free hu kq zm hx
      rw [puncture_succ (k := k+1),puncture_succ (k := k)] at old
      rcases mem_union.mp old with past | fresh
      · apply mem_union_left
        rcases mem_union.mp past with xu | xn
        · have xh : x ∉ H := fun hh => blind (k+1) (by omega) le_rfl z (sn zs) x hh (mem_outN.mp hx).2
          exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨xu,xh⟩),(mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs,(mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn,xs⟩,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ fresh
    have cnt := (deg z (nv (sn zs))).trans ((card_le_card cover).trans (card_union_le _ _))
    have := card_union_le (outN D Z z) (outN D (N \ S) z)
    change T.card+e<r at short
    omega
  have lower := ExtNextReturn.cut_cost free hu deg kq (H := H) (d := d) loss d1 h1 inc hc blind S sn sc fit ch (fun z zs => by change 1 ≤ (outN D Z z).card; have := keep z zs; have := one z zs; omega)
  have cost : (∑ z ∈ S, (d-(outN D Z z).card)) ≤ h*(d-(e+1))+(N.card-q) := by
    calc
      _ ≤ ∑ z ∈ S, (d-(e+1)+(outN D (N \ S) z).card) := sum_le_sum (fun z zs => by have := keep z zs; omega)
      _ = h*(d-(e+1))+(∑ z ∈ S, (outN D (N \ S) z).card) := by rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sc]
      _ ≤ _ := Nat.add_le_add_left total _
  change q*d<U.card-p+h+∑ z ∈ S, (d-(outN D Z z).card) at lower
  change U.card-p+h+h*(d-(e+1))+(N.card-q) ≤ q*d at bill
  omega

/-- Choose the zero-loss or one-loss top slice according to its actual order. -/
theorem row_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (loss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h) (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e)
    (inc : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ 2 * q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  rcases allow with small | e1
  · apply ExtOneRiseGap.retained_row_floor free hu deg kq loss d1 h1 inc hc blind small hs fit ch
    omega
  · exact cheap_row_floor free hu deg kq loss d1 h1 e1 inc hc blind ns hs fit ch bill

#print axioms row_floor
#print axioms cheap_row_floor
end LeanCH.BR.ExtRowWideDiscount
