import checkpoints.direct_capstone.DirectCH.HeadExit
import checkpoints.direct_capstone.DirectCH.SquareClose

/-! # Independent replies to ranked choices on short closed walks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open PathPrune SquareRate
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q t : ℕ} {w : V → ℝ}

/-- For i → j take the highest priority endpoint k at distance t by a
walk from j, among the nonneighbors of i. A tie means no selection. -/
def selected (D : V → V → Prop) [DecidableRel D] (t : ℕ)
    (p : V → V → ℕ) (i j k : V) : Prop :=
  D i j ∧ hasWalk D t j k ∧ (i,k) ∈ gaps D ∧
    ∀ b, hasWalk D t j b → (i,b) ∈ gaps D → k ≠ b → p j k < p j b

/-- For the arc k → l, a reply i collects every j which chose k through i. -/
def collect (D : V → V → Prop) [DecidableRel D] (q t : ℕ)
    (p : V → V → ℕ) (l k i : V) : Finset V :=
  univ.filter fun j => hasWalk D (q - 1 - t) l i ∧ selected D t p i j k

def reward (D : V → V → Prop) [DecidableRel D] (q t : ℕ)
    (p : V → V → ℕ) (w : V → ℝ) (l k : V) :=
  (univ.image (fun i => ∑ j ∈ collect D q t p l k i, w j)).max'
    ⟨_,mem_image_of_mem _ (mem_univ l)⟩

def score (D : V → V → Prop) [DecidableRel D] (q t : ℕ)
    (p : V → V → ℕ) (w : V → ℝ) :=
  ∑ l, w l * ∑ k ∈ inN D l, reward D q t p w l k

/-- A head j credited to l via k must rank k ahead of every other
candidate for that pair. All such candidates are available even if
the reply i is changed. -/
theorem unique (hf : IsQFree D q) (ht : t ∈ positions q)
    {p : V → V → ℕ} {l k b i a j : V} (kl : D k l) (bl : D b l)
    (s : j ∈ collect D q t p l k i) (r : j ∈ collect D q t p l b a) : k = b := by
  obtain ⟨li,ij,jk,_,hp⟩ := (mem_filter.mp s).2
  obtain ⟨la,aj,jb,_,hq⟩ := (mem_filter.mp r).2
  have g := (band_corners hf ht i j b l (mem_arrows.mpr ij) (mem_arrows.mpr bl) jb li).1
  have h := (band_corners hf ht a j k l (mem_arrows.mpr aj) (mem_arrows.mpr kl) jk la).1
  by_contra ne
  exact (hp b jb (band_mem.mp g).1 ne).not_ge (hq k jk (band_mem.mp h).1 (Ne.symm ne)).le

theorem reward_max (D : V → V → Prop) [DecidableRel D] (q t : ℕ)
    (p : V → V → ℕ) (w : V → ℝ) (l k : V) :
    ∃ i, (∑ j ∈ collect D q t p l k i, w j) = reward D q t p w l k ∧
      ∀ a, (∑ j ∈ collect D q t p l k a, w j) ≤ reward D q t p w l k := by
  unfold reward
  obtain ⟨i,_,eq⟩ := mem_image.mp (max'_mem
    (univ.image (fun i => ∑ j ∈ collect D q t p l k i, w j))
    ⟨_,mem_image_of_mem _ (mem_univ l)⟩)
  exact ⟨i,eq,fun a => le_max' _ _ (mem_image_of_mem (fun i =>
    ∑ j ∈ collect D q t p l k i, w j) (mem_univ a))⟩

theorem column_bound (hf : IsQFree D q) (ht : t ∈ positions q) (nw : ∀ i, 0 ≤ w i)
    (p : V → V → ℕ) (l : V) :
    (∑ k ∈ inN D l, reward D q t p w l k) ≤
      ∑ j ∈ rowSet (flipSet (band D q t)) l, w j := by
  choose f best _ using reward_max D q t p w l
  let C := fun k => collect D q t p l k (f k)
  have dis : Set.PairwiseDisjoint (↑(inN D l) : Set V) C := by
    intro k hk b hb ne
    exact disjoint_left.mpr fun _ x y => ne (unique hf ht (mem_inN.mp hk) (mem_inN.mp hb) x y)
  have sub : (inN D l).biUnion C ⊆ rowSet (flipSet (band D q t)) l := by
    intro j hj
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hj
    obtain ⟨li,ij,jk,_⟩ := (mem_filter.mp h).2
    exact row_mem.mpr (flip_mem.mpr
      (band_corners hf ht _ _ _ _ (mem_arrows.mpr ij) (mem_arrows.mpr (mem_inN.mp hk)) jk li).2)
  have cap := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => nw j)
  rw [sum_biUnion dis] at cap
  exact (sum_congr rfl (fun k _ => (best k).symm)).le.trans cap

theorem score_bound (hf : IsQFree D q) (ht : t ∈ positions q) (nw : ∀ i, 0 ≤ w i)
    (p : V → V → ℕ) : score D q t p w ≤ pairMass w (band D q t) := by
  have le := sum_le_sum (s := univ) fun l _ =>
    mul_le_mul_of_nonneg_left (column_bound hf ht nw p l) (nw l)
  rw [← pair_rows] at le
  exact le.trans_eq (flip_mass w w _)

def total (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (p : ℕ → V → V → ℕ) (w : V → ℝ) :=
  ∑ t ∈ positions q, score D q t (p t) w

theorem total_bound (hf : IsQFree D q) (nw : ∀ i, 0 ≤ w i)
    (p : ℕ → V → V → ℕ) : total D q p w ≤ pairMass w (gaps D) :=
  (sum_le_sum (s := positions q) fun t ht => score_bound hf ht nw (p t)).trans
    (bands_mass hf nw)

end Ranked

end
end LeanCH.DirectCapstone.SquareLift
