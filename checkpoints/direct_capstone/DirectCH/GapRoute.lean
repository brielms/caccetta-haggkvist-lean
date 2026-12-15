import checkpoints.direct_capstone.DirectCH.GapTarget

/-! # Arbitrary rerouting of one side of the signed comparison -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {p : V → V → ℝ}

/-- The mass at k in the row of i is w k * p i k. No capacity bound
or canonical rate is imposed on the chosen routing. -/
structure Route (D : V → V → Prop) [DecidableRel D] (w a : V → ℝ)
    (p : V → V → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ a j
  prices : ∀ i, ∀ k ∈ rowSet (gaps D) i, 0 ≤ p i k
  mass : ∀ i, (∑ k ∈ rowSet (gaps D) i, w k * p i k) = ∑ j ∈ outN D i, a j
  cover : ∀ i, ∀ T ⊆ outN D i, (∑ j ∈ T, a j) ≤ ∑ k ∈ reached D i T, w k * p i k

theorem canonical (L : Law D w a f) : Route D w a (quote D f) := by
  have nn (i k) : 0 ≤ quote D f i k := by
    rcases quote_cases D f i k with e|⟨j,hj,_,e⟩
    · exact e.ge
    rw [e]; exact one_div_nonneg.mpr (L.pos i j hj).le
  refine ⟨fun j => (L.pv j).le,fun i k _ => nn i k,
    quote_mass L.pw L.pv L.front L.pos,?_⟩
  intro i T sub
  have le := quote_test L.pw L.pv L.front L.pos i
    (fun k => if k ∈ reached D i T then 0 else 1) (fun j => if j ∈ T then 0 else 1) (by
      intro j _ k hk jk
      by_cases h : j ∈ T
      · have mem : k ∈ reached D i T := reach_mem.mpr
          ⟨row_mem.mp hk,j,h,jk⟩
        simp [h,mem]
      simp only [ite_eq_right h]; split <;> norm_num)
  have inc : reached D i T ⊆ rowSet (gaps D) i := fun _ g => row_mem.mpr (reach_mem.mp g).1
  have split {B R : Finset V} (s : R ⊆ B) (u : V → ℝ) :
      (∑ k ∈ B, u k * (if k ∈ R then 0 else 1)) =
        (∑ k ∈ B, u k) - ∑ k ∈ R, u k := by
    rw [← sum_sdiff_eq_sub s]
    rw [show B \ R = B.filter fun i => i ∉ R by ext; simp,sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j ∈ R <;> simp [h]
  simp only [← mul_assoc] at le
  rw [split inc (fun k => w k * quote D f i k), split sub a,
    quote_mass L.pw L.pv L.front L.pos i] at le
  linarith only [le]

theorem Route.test (P : Route D w a p) (pw : ∀ j, 0 < w j)
    (i : V) (u z : V → ℝ)
    (cmp : ∀ j ∈ outN D i, ∀ k ∈ rowSet (gaps D) i, D j k → u k ≤ z j) :
    (∑ k ∈ rowSet (gaps D) i, w k * (p i k * u k)) ≤
      ∑ j ∈ outN D i, a j * z j := by
  have live : (univ : Finset V).Nonempty := ⟨i,mem_univ _⟩
  obtain ⟨x,_,hi⟩ := exists_max_image univ u live
  obtain ⟨y,_,lo⟩ := exists_max_image univ z live
  let M := max (u x) (z y)
  have tr : (∑ j ∈ outN D i, a j * (M - z j)) ≤
      ∑ k ∈ rowSet (gaps D) i, w k * p i k * (M - u k) := by
    refine transfer (fun j _ => P.nonneg j)
      (fun k hk => mul_nonneg (pw k).le (P.prices i k hk))
      (fun j _ => sub_nonneg.mpr ((lo j (mem_univ _)).trans (le_max_right _ _)))
      (fun k _ => sub_nonneg.mpr ((hi k (mem_univ _)).trans (le_max_left _ _))) ?_
    intro S hs
    apply (P.cover i S hs).trans
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun k hk _ =>
      mul_nonneg (pw k).le (P.prices i k (mem_filter.mp hk).1))
    intro k hk
    obtain ⟨g,j,hj,jk⟩ := reach_mem.mp hk
    exact mem_filter.mpr ⟨row_mem.mpr g,j,hj,sub_le_sub_left (cmp j (hs hj) k
      (row_mem.mpr g) jk) M⟩
  simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at tr ⊢
  linarith only [tr,congrArg (fun q => q * M) (P.mass i)]

theorem Route.pair (P : Route D w a p) (hf : IsQFree D 3)
    (L : Law D w w h) :
    pairing D w w (fun i k => p i k * quote D h k i) ≤
      crossMass a w (diagonals D) := by
  obtain ⟨g,G⟩ := SquareRate.prices (revAdj D) (flipSet (arrows D)) (diagonals D) L.pw
    (fun j => (L.pw j).le)
  have opposite (i j k : V) (ij : j ∈ outN D i) (jk : D j k) : quote D h k i ≤ g j i := by
    rcases quote_cases D h k i with zero|⟨l,kl,li,eq⟩
    · rw [zero]; exact (G j).nn i
    have rel := reciprocal L.pw L.pv L.front G (i := k) (l := j) (by
      intro x y kx jy xy
      have yj := flip_mem.mp jy
      have u := arc_corners hf k x y j kx yj xy jk
      exact ⟨Cost.gap_symm _ _ _ u.1, mem_filter.mpr ⟨Cost.gap_symm _ _ _ u.2,
        ⟨k,jk,x,mem_arrows.mp kx,rfl⟩,⟨y,xy,j,mem_arrows.mp yj,rfl⟩⟩⟩)
      (mem_arrows.mpr (mem_outN.mp kl)) (flip_mem.mpr (mem_arrows.mpr (mem_outN.mp ij))) li
    rw [eq,div_le_iff₀ (L.pos k l kl),mul_comm]
    exact rel
  have flip : (∑ i, w i * ∑ j ∈ outN D i, a j * g j i) =
      ∑ j, a j * ∑ i ∈ rowSet (flipSet (arrows D)) j, w i * g j i := by
    simp only [outN,rowSet,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [flip_mem,mul_left_comm]
  have pay (i : V) := P.test L.pw i (fun k => quote D h k i) (fun j => g j i)
    (fun j ij k _ jk => opposite i j k ij jk)
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (pay i) (L.pw i).le).trans ?_
  rw [flip,← Cost.sum_rows_cross]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (G.cap (fun j => (L.pw j).le) i) (P.nonneg i)

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
