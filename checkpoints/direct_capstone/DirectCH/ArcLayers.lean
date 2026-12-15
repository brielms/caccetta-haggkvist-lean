import checkpoints.direct_capstone.DirectCH.PriceSlices

/-! # Independent arc prices through the two diagonals of a square -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.ArcLayer
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w b : V → ℝ} {a m : V → V → ℝ}

/-- Each ordered nonedge only pays a price on arcs that can
use it as the diagonal of a directed square. -/
def Backs (D : V → V → Prop) (a m : V → V → ℝ) :=
  ∀ i j k l, D i j → D j k → D k l → D l i → a i j ≤ m j l

def Cuts (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (a : V → V → ℝ)
    (b : V → ℝ) :=
  ∀ i, ∀ U ⊆ outN D i, (∑ j ∈ U, a i j) ≤ (∑ k ∈ reached D i U, w k) + b i

def reward (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (a : V → V → ℝ) :=
  ∑ e ∈ arrows D, w e.1 * a e.1 e.2

def charge (D : V → V → Prop) [DecidableRel D] (m : V → V → ℝ) :=
  ∑ e ∈ gaps D, m e.1 e.2 * m e.2 e.1

namespace Scale
variable (L : Scale)

def step (D : V → V → Prop) (x y : L.Node V) : Prop := D x.1 y.1

instance stepDec (D : V → V → Prop) [DecidableRel D] : DecidableRel (L.step D) :=
  fun x y => inferInstanceAs (Decidable (D x.1 y.1))

def fee (w b : V → ℝ) (x : L.Node V) := if x.2.val ≤ w x.1 then b x.1 else 0

omit [DecidableEq V] in
private lemma fees (w b : V → ℝ) (ok : ∀ i, w i ∈ L.levels) :
    budget L.price (L.fee w b) = budget w b := by
  rw [budget, Fintype.sum_prod_type, budget]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← L.at_price _ (ok i),sum_mul]
  simp [price,fee,mul_ite,ite_mul]

private lemma cover (c : Cuts D w a b) (ww : ∀ i, w i ∈ L.levels)
    (aa : ∀ i j, D i j → a i j ∈ L.levels) :
    RowBound (L.step D) (L.mask (arrows D) (fun i _ => w i) a)
      (L.mask (gaps D) (fun i _ => w i) (fun _ k => w k))
      L.price (L.fee w b) := by
  intro x T sub
  have props (y) (hy : y ∈ T) := (L.mem_mask.mp (row_mem.mp (sub hy)))
  by_cases live : x.2.val ≤ w x.1
  swap
  · have emp : T = ∅ := eq_empty_of_forall_notMem fun y hy => live (props y hy).2.1
    simp [emp,fee,live,targets]
  let U := T.image Prod.fst
  have low : U ⊆ outN D x.1 := by
    intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact mem_outN.mpr (mem_arrows.mp (props y hy).1)
  have inc : T ⊆ L.block U (a x.1) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,mem_image_of_mem Prod.fst hy,(props y hy).2.2⟩
  have incl : L.block (reached D x.1 U) w ⊆ targets (L.step D)
      (L.mask (gaps D) (fun i _ => w i) (fun _ k => w k)) x T := by
    intro z hz
    obtain ⟨rz,bz⟩ := (mem_filter.mp hz).2
    obtain ⟨gap,j,hj,edge⟩ := reach_mem.mp rz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact mem_targets.mpr ⟨L.mem_mask.mpr ⟨gap,live,bz⟩,y,hy,edge⟩
  have up := sum_le_sum_of_subset_of_nonneg inc (f := L.price) (fun z _ _ => L.nn z.2)
  rw [L.block_sum U (a x.1) (fun j hj => aa _ _ (mem_outN.mp (low hj)))] at up
  have down := sum_le_sum_of_subset_of_nonneg incl (f := L.price) (fun z _ _ => L.nn z.2)
  rw [L.block_sum _ w (fun j _ => ww j)] at down
  rw [fee,ite_eq_left live]
  exact (up.trans (c _ _ low)).trans (add_le_add_left down _)

end Scale

/-- Arc-specific demands and diagonal-specific charges, with arbitrary
row allowances. No restriction on the number of different prices. -/
theorem bound (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (na : ∀ i j, D i j → 0 ≤ a i j) (nm : ∀ i j, (i, j) ∈ gaps D → 0 ≤ m i j)
    (back : Backs D a m) (cut : Cuts D w a b) :
    2 * reward D w a ≤ pairMass w (gaps D) + charge D m + 2 * budget w b := by
  let S := univ.image w ∪ (arrows D).image (fun e => a e.1 e.2) ∪
    (gaps D).image (fun e => m e.1 e.2)
  have nn (r) (hr : r ∈ S) : 0 ≤ r := by
    rcases mem_union.mp hr with x | x
    · rcases mem_union.mp x with y | y
      · obtain ⟨i,_,rfl⟩ := mem_image.mp y
        exact nw i
      obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp y
      exact na i j (mem_arrows.mp h)
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp x
    exact nm i j h
  obtain ⟨L,hL⟩ := scale_of S nn
  have ww (i) : w i ∈ L.levels := by
    rw [hL]
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem w (mem_univ i)))
  have aa (i j) (g : D i j) : a i j ∈ L.levels := by
    rw [hL]
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(i, j),mem_arrows.mpr g,rfl⟩))
  have mm (i j) (g : (i, j) ∈ gaps D) : m i j ∈ L.levels := by
    rw [hL]
    exact mem_union_right _ (mem_image.mpr ⟨(i, j),g,rfl⟩)
  let A := L.mask (arrows D) (fun i _ => w i) a
  let E := L.mask (gaps D) (fun i _ => w i) (fun _ j => w j)
  let F := L.mask (gaps D) m (fun i j => m j i)
  have link : Corners (L.step D) A E F := by
    intro x y z t xy zt yz tx
    obtain ⟨ij,wx,ay⟩ := L.mem_mask.mp xy
    obtain ⟨kl,wz,at'⟩ := L.mem_mask.mp zt
    obtain ⟨ki,jl⟩ := arc_corners hf x.1 y.1 z.1 t.1 ij kl yz tx
    have u := mem_arrows.mp ij
    have v := mem_arrows.mp kl
    exact ⟨L.mem_mask.mpr ⟨ki,wz,wx⟩, L.mem_mask.mpr ⟨jl,
      ay.trans (back _ _ _ _ u yz v tx),at'.trans (back _ _ _ _ v tx u yz)⟩⟩
  have sym {i j : V} (a : (i, j) ∈ gaps D) : (j, i) ∈ gaps D := by
    obtain ⟨ne,x,y⟩ := mem_gaps.mp a
    exact mem_gaps.mpr ⟨ne.symm,y,x⟩
  have rev (x y) (xy : (x, y) ∈ E) : (y, x) ∈ E := by
    obtain ⟨g,u,v⟩ := L.mem_mask.mp xy
    exact L.mem_mask.mpr ⟨sym g,v,u⟩
  have result := link.weighted (w := L.price) rev (fun x => L.nn x.2) (L.cover cut ww aa)
  unfold A E F at result
  rw [L.mask_sum _ _ _ (fun i j ij => ⟨ww i,aa i j (mem_arrows.mp ij)⟩),
    L.mask_sum _ _ _ (fun i j _ => ⟨ww i,ww j⟩),
    L.mask_sum _ _ _ (fun i j ij => ⟨mm i j ij, mm j i (sym ij)⟩),
    L.fees w b ww] at result
  exact result

end
end LeanCH.DirectCapstone.PathPrune.ArcLayer
