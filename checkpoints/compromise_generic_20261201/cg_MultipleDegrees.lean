import checkpoints.compromise_generic_20261201.cg_CofinalDegrees

namespace LeanCH.BR.CofinalDegrees
open Finset BRq2

/-- Independent copies let a theorem at any positive multiple of a degree
recover that degree, with the same cycle cutoff. -/
theorem of_multiple {q d k : ℕ} (kp : 0<k) (higher : Rung q (d*k)) : Rung q d := by
  intro n np room G loops deg
  by_contra missing
  let E : CH.Digraph := fun a b => G (a/k) (b/k)
  have within {a : ℕ} (ha : a<n*k) := (Nat.div_lt_iff_lt_mul kp).mpr ha
  have eloop : CH.Loopless E (n*k) := fun _ hv => loops _ (within hv)
  have free := qfree_of_noShort loops missing
  have project {a b m : ℕ} (w : Walk E (range (n*k)) a b m) : Walk G (range n) (a/k) (b/k) m := by
    induction w with
    | refl => exact .refl _
    | step hb e _ ih => exact .step (mem_range.mpr (within (mem_range.mp hb))) e ih
  have efree : QFree E (range (n*k)) q := fun _ _ hp hq w => free _ _ hp hq (project w)
  apply ShenReachTransition.no_cycle_of_free efree
  apply higher _ (Nat.mul_pos np kp) (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ room) _ eloop
  intro a ha
  let R := (range n).filter (fun u => G (a/k) u=true)
  let P := R ×ˢ range k
  let label := fun z : ℕ×ℕ => z.1*k+z.2
  have div (z : ℕ×ℕ) (hz : z∈P) : label z/k=z.1 := by
    have h := mem_range.mp (mem_product.mp hz).2
    simp [label,Nat.add_comm (z.1*k),Nat.add_mul_div_right _ _ kp,Nat.div_eq_of_lt h]
  have inject : Set.InjOn label (P : Set (ℕ×ℕ)) := by
    intro z hz w hw eq
    have first := (div z hz).symm.trans ((congrArg (fun t => t/k) eq).trans (div w hw))
    exact Prod.ext first (Nat.add_left_cancel (by simpa only [label,first] using eq : w.1*k+z.2=w.1*k+w.2))
  have count : d*k≤(P.image label).card := by
    rw [card_image_iff.mpr inject,card_product,card_range]
    exact Nat.mul_le_mul_right _ (Compose.FloorSix.out_card deg (within ha))
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq count
  refine ⟨T.toList,by simpa using sz,T.nodup_toList,?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub (mem_toList.mp hb))
  obtain ⟨low,edge⟩ := mem_filter.mp (mem_product.mp hz).1
  exact ⟨(Nat.div_lt_iff_lt_mul kp).mp ((div z hz).symm ▸ mem_range.mp low),by simpa only [E,div z hz] using edge⟩

end LeanCH.BR.CofinalDegrees

/-- info: 'LeanCH.BR.CofinalDegrees.of_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CofinalDegrees.of_multiple