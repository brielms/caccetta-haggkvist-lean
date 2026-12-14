import checkpoints.direct_capstone.DirectCH.EchoTest

/-! # Two independent rows of coverage prices on opposite directed paths -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex
variable {v : V → ℝ} {h : V → V → ℝ}

open SquareRate
variable {a b : V → ℝ} {f : V → V → ℝ}

def pairing (D : V → V → Prop) [DecidableRel D] (b w : V → ℝ) (F : V → V → ℝ) :=
  ∑ i, b i * ∑ k ∈ rowSet (gaps D) i, w k * F i k

theorem quote_pair (free : IsQFree D 3)
    (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (pb : ∀ i, 0 < b i) (pa : ∀ i, 0 < a i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (F : SquareRate.Prices D (arrows D) (gaps D) a b f)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j) :
    pairing D b w (fun i k => quote D h i k * quote D f k i) ≤
      crossMass v a (diagonals D) := by
  obtain ⟨g,G⟩ := prices (revAdj D) (flipSet (arrows D)) (diagonals D) pb (fun j => (pa j).le)
  have opposite (i j k : V) (ij : j ∈ outN D i) (jk : D j k) :
      quote D f k i ≤ g j i := by
    rcases quote_cases D f k i with zero|⟨l,kl,li,eq⟩
    · rw [zero]; exact (G j).nn i
    have rel := reciprocal pb pa F G (i := k) (l := j) (by
      intro x y kx jy xy
      have yj := flip_mem.mp jy
      have u := arc_corners free k x y j kx yj xy jk
      exact ⟨Cost.gap_symm _ _ _ u.1, mem_filter.mpr ⟨Cost.gap_symm _ _ _ u.2,
        ⟨k,jk,x,mem_arrows.mp kx,rfl⟩,⟨y,xy,j,mem_arrows.mp yj,rfl⟩⟩⟩)
      (mem_arrows.mpr (mem_outN.mp kl)) (flip_mem.mpr (mem_arrows.mpr (mem_outN.mp ij))) li
    have hp : 0 < f k l := ((F k).nn l).lt_of_ne (by
      intro e; rw [← e, zero_mul] at rel; norm_num at rel)
    rw [eq,div_le_iff₀ hp,mul_comm]
    exact rel
  have flip : (∑ i, b i * ∑ j ∈ outN D i, v j * g j i) =
      ∑ j, v j * ∑ i ∈ rowSet (flipSet (arrows D)) j, b i * g j i := by
    simp only [outN,rowSet,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases e : D i j <;> simp [flip_mem,e,mul_left_comm]
  have pay (i : V) := quote_test pw pv H pos i (fun k => quote D f k i) (fun j => g j i)
    (fun j ij k _ jk => opposite i j k ij jk)
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (pay i) (pb i).le).trans ?_
  rw [flip, ← Cost.sum_rows_cross]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (G.cap (fun j => (pa j).le) i) (pv i).le

lemma quote_bill (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j) (b : V → ℝ) :
    pairing D b w (quote D h) = crossMass b v (arrows D) := by
  rw [pairing, ← Cost.sum_rows_cross]
  simp_rw [quote_mass pw pv H pos, arcs_row]

lemma pair_flip (D : V → V → Prop) [DecidableRel D] (w b : V → ℝ) (f : V → V → ℝ) :
    pairing D b w (fun i k => f k i) = pairing D w b f := by
  simp only [pairing, rowSet, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eq : (j,i) ∈ gaps D ↔ (i,j) ∈ gaps D := ⟨Cost.gap_symm _ _ _, Cost.gap_symm _ _ _⟩
  simp [eq, mul_left_comm]

theorem mixed_product (free : IsQFree D 3)
    (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (pb : ∀ i, 0 < b i) (pa : ∀ i, 0 < a i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (F : SquareRate.Prices D (arrows D) (gaps D) a b f)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j)
    (pf : ∀ i, ∀ j ∈ outN D i, 0 < f i j) :
    pairing D b w (fun i k => (1 - quote D h i k) * (1 - quote D f k i)) +
      crossMass b v (arrows D) + crossMass w a (arrows D) ≤
      crossMass b w (gaps D) + crossMass v a (diagonals D) := by
  have t := quote_pair free pw pv pb pa H F pos
  have q := quote_bill pw pv H pos b
  have u := (pair_flip D w b (quote D f)).trans (quote_bill pb pa F pf w)
  have e (i k) : (1 - quote D h i k) * (1 - quote D f k i) =
      1 - quote D h i k - quote D f k i + quote D h i k * quote D f k i := by ring
  rw [← Cost.sum_rows_cross b w]
  simp only [pairing,e,mul_one,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at t q u ⊢
  linarith only [t,q,u]

end
end LeanCH.DirectCapstone.DiagonalRepair
