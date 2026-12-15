import checkpoints.direct_capstone.DirectCH.DuplexCut

/-! # Bounding all missing exterior targets at relative scale -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive

def inside (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (j : V) :=
  mass w (outN D j ∩ S)

lemma escape (F : Data D w d) (S : Selection D w T) (hj : j ∈ T i) (e : D j k)
    (out : k ∉ T i) : k ∈ extSet D T i := by
  by_cases ik : k ∈ outN D i
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ik, out⟩)
  have ij := mem_outN.mp (S.sub i hj)
  refine mem_union_right _ (reach_mem.mpr
    ⟨mem_gaps.mpr ⟨?_, fun h => ik (mem_outN.mpr h), isQFree_no_tri le_rfl F.free ij e⟩, j, hj, e⟩)
  intro eq
  subst k
  exact isQFree_asym (by decide) F.free ij e

lemma interior (F : Data D w d) (S : Selection D w T) (hj : j ∈ T i) :
    (1 - cutoff) * mass w (T i) + mass w (extSet D T i \ outN D j) ≤ inside D w (T i) j := by
  have dis : Disjoint (outN D i \ T i) (reached D i (T i)) :=
    disjoint_left.mpr fun _ a b =>
      (mem_gaps.mp (reach_mem.mp b).1).2.1 (mem_outN.mp (mem_sdiff.mp a).1)
  have ce : mass w (extSet D T i) ≤ d - mass w (T i) + cutoff * mass w (T i) := by
    unfold extSet mass
    rw [sum_union dis, sum_sdiff_eq_sub (S.sub i)]
    exact add_le_add (sub_le_sub (F.reg i).le le_rfl) (S.upper i)
  have sub : outN D j \ T i ⊆ extSet D T i ∩ outN D j := by
    intro k hk
    obtain ⟨a,b⟩ := mem_sdiff.mp hk
    exact mem_inter.mpr ⟨escape F S hj (mem_outN.mp a) b,a⟩
  have inc := sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => F.nn k)
  have reg := F.reg j
  unfold inside mass at *
  linarith only [ce,reg,inc,sum_inter_add_sum_sdiff (outN D j) (T i) w,
    sum_inter_add_sum_sdiff (extSet D T i) (outN D j) w]

lemma floor_in (F : Data D w d) (S : Selection D w T) (hj : j ∈ T i) :
    (1 - cutoff) * mass w (T i) ≤ inside D w (T i) j :=
  (le_add_of_nonneg_right (show 0 ≤ mass w (extSet D T i \ outN D j) from
    sum_nonneg fun _ _ => F.nn _)).trans (interior F S hj)

theorem totals (F : Data D w d) (S : Selection D w T) (i : V) :
    (∑ j ∈ T i, w j * inside D w (T i) j) ≤ 357 / 1000 * mass w (T i) ^ 2 ∧
    (∑ k ∈ extSet D T i, w k * mass w (T i \ inN D k)) ≤ 29 / 1000 * mass w (T i) ^ 2 := by
  let f := (1 - cutoff) * mass w (T i)
  let z j := inside D w (T i) j - f
  have nz (j) (hj : j ∈ T i) : 0 ≤ z j := sub_nonneg.mpr (floor_in F S hj)
  have paid := subset_surplus F.free (T i) (fun j _ => F.pos j) nz (f := f) (by
    intro j _
    dsimp [z, inside, mass]; linarith)
  have bound : (∑ j ∈ T i, w j * z j) ≤ 29 / 1000 * mass w (T i) ^ 2 := by
    apply le_trans _ (le_trans paid _)
    · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (div_nonneg (F.nn j) (by norm_num))) (F.nn j)
    unfold f cutoff factor c beta mass
    linarith only [sq_nonneg (∑ j ∈ T i, w j)]
  constructor
  · unfold z f cutoff c beta mass at bound
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at bound
    unfold mass
    linarith only [bound,sq_nonneg (∑ j ∈ T i, w j)]
  unfold mass
  rw [Trap.reverse_missing]
  refine le_trans (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (F.nn j)) bound
  exact le_sub_iff_add_le'.mpr (interior F S hj)

end
end LeanCH.DirectCapstone.PathPrune.Duplex
