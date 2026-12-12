import checkpoints.direct_capstone.DirectCH.RankBlocks

/-! # From exits outside a list to the literal cycle bound

Each list has at most r slots. No partition assumption is needed.
A bound on exits outside the next list also bounds the number of
slots missed there.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {v : I → ℕ → V}

variable [Fintype V] [DecidableEq V] {r : ℕ}

def outside (D : V → V → Prop) [DecidableRel D] (e : Equiv.Perm I) (v : I → ℕ → V)
    (m : ℕ) (i : I) (x : ℕ) :=
  (outN D (v i x) \ (range m).image (v (e i))).card

omit [Fintype I] [DecidableEq I] in
lemma miss_le_outside (deg : ∀ z, r ≤ (outN D z).card) (width : m ≤ r)
    (e : Equiv.Perm I) (v : I → ℕ → V) (i : I) (x : ℕ) :
    miss D e v m i x ≤ outside D e v m i x := by
  let S := outN D (v i x)
  let T := (range m).image (v (e i))
  let Y := (range m).filter fun y => D (v i x) (v (e i) y)
  have sub : S ∩ T ⊆ Y.image (v (e i)) := by
    intro z hz
    obtain ⟨hit, mem⟩ := mem_inter.mp hz
    obtain ⟨y, ry, rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨ry, mem_outN.mp hit⟩, rfl⟩
  have enough : (S ∩ T).card ≤ Y.card := (card_le_card sub).trans card_image_le
  have full : Y.card + miss D e v m i x = m :=
    (card_filter_add_card_filter_not _).trans (card_range _)
  have count := card_inter_add_card_sdiff S T
  have ge : r ≤ S.card := deg _
  change _ ≤ (S \ T).card
  omega

theorem outside_walk (deg : ∀ z, r ≤ (outN D z).card) (width : m ≤ r)
    (pos : 0 < L) (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (cost : ∀ i x y, x ≤ y → y < m → outside D e v m i x ≤ d i y)
    (small : L ^ 2 * upperArea m d < lowerArea m d) : ∃ z, hasWalk D (L + 1) z z := by
  have h : Ceiling D e v m d :=
    fun i x y le ym => (miss_le_outside deg width e v i x).trans (cost i x y le ym)
  exact midpoint_walk h pos cycle small

theorem block_walk [Nonempty I] (deg : ∀ z, r ≤ (outN D z).card)
    (hm : 0 < m) (width : m ≤ r) (pos : 0 < L) (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (blocks : ∀ i, Blocks (L + 1) m (outside D e v m i)) :
    ∃ z, hasWalk D (L + 1) z z := by
  choose d bound using fun i => (blocks i).envelope
  refine outside_walk (v := v) (d := d) deg width pos cycle (fun i => (bound i).1) ?_
  rw [upperArea, lowerArea, grid, sum_product, sum_product, mul_sum]
  exact sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (bound i).2.2 hm)


end
end LeanCH.DirectCapstone.RankPath

namespace LeanCH.DirectCapstone
open Finset RankPath
variable {I : Type*} [Fintype I] [DecidableEq I] {G : CH.Digraph} {n r m L : ℕ}
    {e : Equiv.Perm I} {v : I → ℕ → Fin n} {d : I → ℕ → ℕ}

theorem literal_CH_of_rank_area (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (width : m ≤ r)
    (pos : 0 < L) (le : L + 1 ≤ CH.ceilDiv n r)
    (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (cost : ∀ i x y, x ≤ y → y < m → outside (chAdj G n) e v m i x ≤ d i y)
    (small : L ^ 2 * upperArea m d < lowerArea m d) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_contra bad
  obtain ⟨z, walk⟩ := outside_walk (ch_minOutdeg_to_finset_card hmin) width pos cycle cost small
  exact ch_noCycle_to_isQFree hloop bad _ (by omega) le z walk

theorem literal_CH_of_rank_blocks [Nonempty I] (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hm : 0 < m) (width : m ≤ r)
    (pos : 0 < L) (le : L + 1 ≤ CH.ceilDiv n r)
    (cycle : ∀ i, (e ^ (L + 1)) i = i)
    (blocks : ∀ i, Blocks (L + 1) m (outside (chAdj G n) e v m i)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_contra bad
  obtain ⟨z, walk⟩ := block_walk (ch_minOutdeg_to_finset_card hmin) hm width pos cycle blocks
  exact ch_noCycle_to_isQFree hloop bad _ (by omega) le z walk

end LeanCH.DirectCapstone
