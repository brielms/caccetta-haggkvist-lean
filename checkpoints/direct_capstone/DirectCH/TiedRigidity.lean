import checkpoints.direct_capstone.DirectCH.TiedRotation

/-! # Rigidity of the minimum-price set

An active vertex outside the minima cannot receive from any minimum.
Expansion supplies two-step paths, which eliminate such vertices. A
second use of the three-step shift excludes nonadjacent active parents.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.TiedNeighborhoods
open Finset UnitLoads.Pressure
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {r : ℕ} {p : V → ℝ}

namespace Rotation
variable {f : V → V} (T : Rotation D p f)
include T

/-- For an outside label, the minima pointing to it are preserved by
three steps. A single step from such a minimum gives a nonneighbor. -/
lemma no_exterior {s} (hs : s ∈ active p) (ext : s ∉ bottom D p) {i}
    (hi : i ∈ bottom D p) : ¬D i s := by
  intro is'
  let B := parents D (bottom D p) s
  have step (j) (hj : j ∈ B) : f (f (f j)) ∈ B := by
    obtain ⟨jm, js⟩ := mem_parents.mp hj
    have h1 := T.next jm
    have h2 := T.next h1
    have h3 := T.next h2
    have e2 := (T.pred h1 hs).mpr (T.side jm hs js)
    refine mem_parents.mpr ⟨h3, ?_⟩
    by_contra no
    have ne : s ≠ f (f (f j)) := fun e => ext (e ▸ h3)
    have e4 := (T.pred h3 hs).mpr ⟨ne, fun e => (T.pred h2 hs).mp e |>.2.1 e2, no⟩
    have j3 := (T.third jm jm).mpr
      ⟨.inl rfl, (distinct T.free (T.step j jm).1).symm⟩
    have j4 : j ≠ f (f (f (f j))) := fun e => asym T.free js (e ▸ e4)
    exact isQFree_no_tri le_rfl T.free js e4 ((T.transfer h3 jm).mpr ⟨.inr j3, j4⟩)
  obtain ⟨j, hj, hf⟩ := T.consecutive B ⟨i, mem_parents.mpr ⟨hi, is'⟩⟩
    (fun _ h => (mem_parents.mp h).1) step
  obtain ⟨jm, js⟩ := mem_parents.mp hj
  exact (T.side jm hs js).2.2 (mem_parents.mp hf).2

/-- The third-step rule prevents nonadjacent minima from sharing a
successor among the minima. -/
lemma clique (k) (hk : k ∈ bottom D p) : Clique D (parents D (bottom D p) k) := by
  intro a ha b hb ne
  obtain ⟨am, ak⟩ := mem_parents.mp ha
  obtain ⟨bm, bk⟩ := mem_parents.mp hb
  by_contra bad
  obtain ⟨ab, ba⟩ := not_or.mp bad
  let B := children D (bottom D p) a ∩ children D (bottom D p) b
  let g := fun j => f (f (f j))
  have back (j) (jm : j ∈ bottom D p) (hj : g j ∈ B) : j ∈ B := by
    obtain ⟨u, v⟩ := mem_inter.mp hj
    have a' := ((T.third jm am).mp (mem_children.mp u).2).1
    have b' := ((T.third jm bm).mp (mem_children.mp v).2).1
    have aj : a ≠ j := fun e => b'.elim (fun h => ne (e.trans h.symm)) (fun h => ba (e ▸ h))
    have bj : b ≠ j := fun e => ab (e ▸ a'.resolve_left aj)
    exact mem_inter.mpr ⟨mem_children.mpr ⟨jm, a'.resolve_left aj⟩,
      mem_children.mpr ⟨jm, b'.resolve_left bj⟩⟩
  have sub : B ⊆ bottom D p := fun _ h => (mem_children.mp (mem_inter.mp h).1).1
  have surj : B ⊆ B.image g := by
    intro j hj
    obtain ⟨u, hu, rfl⟩ := T.perm.surjOn (sub hj)
    obtain ⟨v, hv, rfl⟩ := T.perm.surjOn hu
    obtain ⟨w, hw, rfl⟩ := T.perm.surjOn hv
    exact mem_image.mpr ⟨w, back w hw hj, rfl⟩
  have same := eq_of_subset_of_card_le surj card_image_le
  have kn : k ∈ B := mem_inter.mpr
    ⟨mem_children.mpr ⟨hk, ak⟩, mem_children.mpr ⟨hk, bk⟩⟩
  obtain ⟨i, hi, hf⟩ := T.consecutive B ⟨k, kn⟩ sub (fun i ih => by
    change g i ∈ B
    rw [same]
    exact mem_image_of_mem _ ih)
  have ai := (mem_children.mp (mem_inter.mp hi).1).2
  have af := (mem_children.mp (mem_inter.mp hf).1).2
  exact ((T.pred (sub hi) (mem_bottom.mp am).1).mp af).2.1 ai

end Rotation

namespace Data
variable (C : Data D r p)
include C

lemma all_bottom {f : V → V} (T : Rotation D p f) :
    bottom D p = active p := by
  refine Subset.antisymm (fun _ h => (mem_bottom.mp h).1) ?_
  intro s hs
  by_contra outside
  have back (i) (hi : i ∈ bottom D p) : D s i := by
    by_contra si
    obtain ⟨u, hu, iu, us⟩ := C.via_active (k := s) (mem_bottom.mp hi).1
      (fun e => outside (e ▸ hi)) (T.no_exterior hs outside hi) si
    by_cases um : u ∈ bottom D p
    · exact T.no_exterior hs outside um us
    exact T.no_exterior hu um hi iu
  obtain ⟨i, hi⟩ := C.bottom_nonempty
  exact ((T.pred hi hs).mp (back _ (T.next hi))).2.1 (back i hi)

/-- All active labels have the same price. Each relation has mass d
strictly below one third. -/
lemma uniform {f : V → V} (T : Rotation D p f) :
    ∃ d : ℝ, 3 * d < 1 ∧ ∀ i ∈ active p,
      incoming D p i = d ∧ outgoing D p i = d ∧ p i = 1 - 3 * d := by
  have eq := C.all_bottom T
  obtain ⟨i, hi⟩ := C.nonempty
  let d := incoming D p i
  have fixed (j) (hj : j ∈ active p) : incoming D p j = d :=
    le_antisymm ((mem_bottom.mp (eq.symm ▸ hj)).2 i hi)
      ((mem_bottom.mp (eq.symm ▸ hi)).2 j hj)
  have all (j) (hj : j ∈ active p) :
      incoming D p j = d ∧ outgoing D p j = d ∧ p j = 1 - 3 * d := by
    have jm : j ∈ bottom D p := eq.symm ▸ hj
    have out := T.saturated jm
    rw [eq] at out
    have h : outgoing D p j = d := by
      rw [← C.out_active, out, C.missing_mass, fixed _ (mem_bottom.mp (T.next jm)).1]
    exact ⟨fixed j hj, h, by linarith only [C.balance j, h, fixed j hj]⟩
  exact ⟨d, by linarith only [(all i hi).2.2, mem_active.mp hi], all⟩

end Data

end
end LeanCH.DirectCapstone.TiedNeighborhoods
