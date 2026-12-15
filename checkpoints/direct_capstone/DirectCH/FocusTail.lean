import checkpoints.direct_capstone.DirectCH.FocusCuts
import checkpoints.direct_capstone.DirectCH.TailBound

/-! # Testing the extra price on the least expensive 52 percent of targets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S C G : Finset V} {i j k : V} {u f b θ : ℝ}

/-- The good targets have no return to S. Since they also cannot pay
one another's diagonals, internal exits are debited only once. -/
private lemma outside (B : Zone D w S C G f) (F : Uniform D w) (k : V) :
    mass w (SeymourCuts.holes D k \ G) + mass w (S ∩ inN D k) + 1 ≤
      (∑ i, w i) - mass w G + mass w (outN D k ∩ G) := by
  have a : Disjoint (SeymourCuts.holes D k \ G) (S ∩ inN D k) :=
    disjoint_left.mpr fun _ x y => (mem_filter.mp (mem_sdiff.mp x).1).2.2.2
      (mem_inN.mp (mem_inter.mp y).2)
  have b : Disjoint ((SeymourCuts.holes D k \ G) ∪ (S ∩ inN D k)) (outN D k \ G) := by
    refine disjoint_left.mpr fun i x y => ?_
    have e := mem_outN.mp (mem_sdiff.mp y).1
    rcases mem_union.mp x with h | h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).2.2.1 e
    exact isQFree_asym (by decide) F.free e (mem_inN.mp (mem_inter.mp h).2)
  have sub : ((SeymourCuts.holes D k \ G) ∪ (S ∩ inN D k)) ∪ (outN D k \ G) ⊆ univ \ G := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with x | x
    · rcases mem_union.mp x with y | y
      · exact (mem_sdiff.mp y).2
      exact fun g => disjoint_left.mp B.dis (mem_inter.mp y).1 (B.sub g)
    exact (mem_sdiff.mp x).2
  have le := sum_le_sum_of_subset_of_nonneg sub (f := w) (fun i _ _ => F.nn i)
  rw [sum_union b,sum_union a,sum_sdiff_eq_sub (subset_univ G)] at le
  have reg := F.reg k
  unfold mass at reg ⊢
  linarith only [le,reg,sum_inter_add_sum_sdiff (outN D k) G w]

def missed (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V) (k : V) :=
  mass w (S \ inN D k)

theorem Zone.point (B : Zone D w S C G f) (F : Uniform D w) (hk : k ∈ G)
    (p : 0 ≤ θ) (ub : θ ≤ f - c * mass w (C \ G)) :
    2 * θ * ((1+c) * mass w S + c * (mass w G + 1 - ∑ j, w j) -
      ((1+c) * missed D w S k + c * mass w (outN D k ∩ G))) ≤
        error (∑ j, w j) := by
  refine le_trans ?_ (single F B.no k p (B.cuts F hk ub))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) p)
  have eq : mass w (S ∩ inN D k) + missed D w S k = mass w S :=
    sum_inter_add_sum_sdiff S (inN D k) w
  linarith only [eq,congrArg (fun r : ℝ => c * r) eq,
    mul_le_mul_of_nonneg_left (outside B F k) c_pos.le]

private lemma light_part [Nonempty V] (F : Uniform D w) (pos : 0 < mass w G) :
    ∃ z : V → ℝ, (∀ k, 0 ≤ z k) ∧ (∀ k, z k ≤ w k) ∧
      (∑ k ∈ G, z k) = 13 / 25 * mass w G ∧
      (∑ k ∈ G, z k * mass w (outN D k ∩ G)) ≤ 13 / 25 * beta * mass w G ^ 2 := by
  let g := mass w G
  let u (k) := if k ∈ G then w k / g else 0
  have nn (k) : 0 ≤ u k := by
    unfold u
    split <;> [exact div_nonneg (F.nn k) pos.le; exact le_rfl]
  have tot : ∑ k, u k = 1 := by
    simp only [u,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
    exact div_self pos.ne'
  obtain ⟨y,ny,lim,sy,low⟩ := SquareLift.Tail.outgoing F.free nn tot
  have cost : (∑ k ∈ G, y k * outLoad D u k) ≤ 13 / 25 * beta := by
    apply le_trans _ low
    have non (i) : 0 ≤ outLoad D u i := sum_nonneg fun j _ => nn j
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ G)
      (f := fun k => y k * (outLoad D u k + y k / 2)) (fun i _ _ =>
        mul_nonneg (ny i) (add_nonneg (non i) (div_nonneg (ny i) (by norm_num)))))
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (ny k) (by norm_num))) (ny k)
  refine ⟨fun k => y k * g,fun k => mul_nonneg (ny k) pos.le,?_,?_,?_⟩
  · intro k
    have h := mul_le_mul_of_nonneg_right (lim k) (show 0 ≤ g from pos.le)
    by_cases kG : k ∈ G
    · simpa only [u,ite_eq_left kG,div_mul_cancel₀ _ (show g ≠ 0 from pos.ne')] using h
    simp only [u,ite_eq_right kG,zero_mul] at h
    exact h.trans (F.nn k)
  · rw [← sum_mul, ← sy]
    congr 1
    refine sum_subset (subset_univ G) fun k _ kG => le_antisymm ?_ (ny k)
    simpa only [u,ite_eq_right kG] using lim k
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right cost (sq_nonneg (mass w G)))
    rw [sum_mul]
    refine sum_le_sum fun k _ => le_of_eq ?_
    have eq : outLoad D u k = mass w (outN D k ∩ G) / g := by
      simp only [outLoad,u,← sum_filter,filter_mem_eq_inter,← sum_div,mass]
    rw [eq]
    change y k * g * _ = _ * g ^ 2
    have pg : 0 < g := pos
    field_simp

/-- Combine all single-target tests by averaging over the cheaper
outgoing rows of the induced graph on G. -/
theorem Zone.total [Nonempty V] (B : Zone D w S C G f) (F : Uniform D w)
    (pos : 0 < mass w G) (p : 0 ≤ θ) (ub : θ ≤ f - c * mass w (C \ G)) :
    2 * θ * ((13 / 25 * mass w G) *
      ((1+c) * mass w S + c * (1 - ∑ i, w i) + c^2 * mass w G) -
        (1+c) * ∑ k ∈ G, w k * missed D w S k)
      ≤ error (∑ j, w j) * (13 / 25 * mass w G) := by
  obtain ⟨z,nz,cap,total,low⟩ := light_part F pos
  have cost : (∑ k ∈ G, z k * missed D w S k) ≤ ∑ k ∈ G, w k * missed D w S k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (cap k)
      (sum_nonneg fun i _ => F.nn i)
  have test := sum_le_sum (s := G) fun k hk =>
    mul_le_mul_of_nonneg_left (B.point F hk p ub) (nz k)
  let a := (1+c) * mass w S + c * (mass w G + 1 - ∑ j, w j)
  change (∑ k ∈ G, z k * (2 * θ * (a - ((1+c) * missed D w S k +
    c * mass w (outN D k ∩ G))))) ≤ _ at test
  simp only [mul_left_comm (z _) (2 * θ), mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    mul_left_comm (z _) (1+c), mul_left_comm (z _) c, ← mul_sum, ← sum_mul, total] at test
  rw [mul_comm (error _)]
  refine le_trans ?_ test
  conv_rhs => rw [← mul_add, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) p)
  dsimp only [a]
  unfold c
  unfold beta at low ⊢
  linarith only [low,cost]

end
end LeanCH.DirectCapstone.PathPrune.Focus
