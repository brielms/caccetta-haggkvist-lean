import checkpoints.graph_classes_20261130.GraphCover
import checkpoints.kernel_20261201.kn_PairBoost
import checkpoints.kernel_20261201.kn_GradedKernelBase

namespace LeanCH.BR.VoltageCompression
open Finset BRq2 BRq3 GraphCover ExtRowInduction LeanCH.Kernel.GradedLinear

/-- The new strip theorem applies after a cyclic cover, leaving a concrete
winding requirement on the original graph. -/
theorem from_winding {D : CH.Digraph} {V : Finset ℕ} {M q d : ℕ} (mp : 0<M)
    (live : V.Nonempty) (floor : ∀x∈V,d≤(outN D V x).card)
    (wind : Windable D V M q) (strip : d+10≤M*q ∨ 80≤d ∧ d≤M*q) :
    q*d<V.card := by
  apply ch_of_windable mp live floor wind
  rcases strip with gap | ⟨large,row⟩
  · exact LeanCH.Kernel.PairBoost.ch_above_diagonal_10 gap
  · exact LeanCH.Kernel.PairBoost.ch_from_80 large row

private theorem pair_inside {V : Finset ℕ} {M v i : ℕ} (hv : v∈V) (hi : i<M) :
    Nat.pair v i∈vertices V M :=
  mem_image.mpr ⟨(v,i),mem_product.mpr ⟨hv,mem_range.mpr hi⟩,rfl⟩

/-- A path lifts from any prescribed initial sheet. -/
theorem lift_walk {D : CH.Digraph} {V : Finset ℕ} {M : ℕ} [NeZero M]
    (φ : ℕ → ℕ → ZMod M) {a b l : ℕ} (walk : Walk D V a b l) (i : ZMod M) :
    ∃ j : ZMod M, Walk (cover D φ) (vertices V M) (Nat.pair a i.val) (Nat.pair b j.val) l := by
  induction walk generalizing i with
  | refl a => exact ⟨i,.refl _⟩
  | @step a b _ _ hb edge _ ih =>
    obtain ⟨j,tail⟩ := ih (i+φ a b)
    refine ⟨j,.step (pair_inside hb (ZMod.val_lt _)) ?_ tail⟩
    simp [cover,base,sheet,edge]

/-- Compress paths of at most k arcs between specified labels. If their
compressed minimum outdegree is h, any successful cover must obey the
ordinary CH bound for this new graph on M times the number of labels. -/
theorem compressed_order {D E : CH.Digraph} {V S : Finset ℕ} {M q k h : ℕ}
    (mp : 0<M) (kp : 0<k) (live : S.Nonempty) (sub : S⊆V)
    (row : ∀a∈S,h≤(outN E S a).card)
    (paths : ∀a∈S,∀b∈outN E S a, ∃l,0<l ∧ l≤k ∧ Walk D V a b l)
    (wind : Windable D V M q) (cert : CHdegAt (M*q/k) h) :
    (M*q/k)*h<M*S.card := by
  classical
  let : NeZero M := ⟨mp.ne'⟩
  obtain ⟨φ,condition⟩ := wind
  let F := powDigraph (cover D φ) (vertices V M) k
  have vs : vertices S M⊆vertices V M := by
    intro x hx
    obtain ⟨⟨a,i⟩,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hi⟩ := mem_product.mp mem
    exact pair_inside (sub ha) (mem_range.mp hi)
  obtain ⟨v,hv⟩ := live
  have free : QFree F (vertices S M) (M*q/k) :=
    (powDigraph_qfree kp (cover_free condition)).mono_set vs
  rw [←cover_card]
  apply cert F _ ⟨_,pair_inside hv mp⟩ _ free
  intro x hx
  obtain ⟨⟨a,i⟩,mem,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hi⟩ := mem_product.mp mem
  let H := outN F (vertices S M) (Nat.pair a i)
  have seen : outN E S a ⊆ H.image base := by
    intro b hb
    obtain ⟨l,lp,lk,path⟩ := paths a ha b hb
    obtain ⟨j,up⟩ := lift_walk φ path (i : ZMod M)
    have val : (i : ZMod M).val=i := ZMod.val_natCast_of_lt (mem_range.mp hi)
    rw [val] at up
    refine mem_image.mpr ⟨Nat.pair b j.val,mem_outN.mpr
      ⟨pair_inside (mem_outN.mp hb).1 (ZMod.val_lt _),?_⟩,by simp [base]⟩
    exact decide_eq_true (show ∃ len,1≤len ∧ len≤k ∧
      Walk (cover D φ) (vertices V M) (Nat.pair a i) (Nat.pair b j.val) len from ⟨l,lp,lk,up⟩)
  exact (row _ ha).trans ((card_le_card seen).trans card_image_le)

end LeanCH.BR.VoltageCompression

/-- info: 'LeanCH.BR.VoltageCompression.compressed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.VoltageCompression.compressed_order
