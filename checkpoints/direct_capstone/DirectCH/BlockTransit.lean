import checkpoints.direct_capstone.DirectCH.WalkSlack
import checkpoints.direct_capstone.DirectCH.LinkClosure

/-! # Charging a real internal arc when a quotient walk repeats one vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ}

theorem separator [Nonempty V] (free : IsQFree D 3) (no : ¬OpenDual D 4) :
    ∃ w : V → ℝ, (∀ x, 0 < w x) ∧ ∀ a b d e f, D a b → D b d → D d e → D e f →
      1 ≤ psi2Weight D w a b + psi2Weight D w b d + psi2Weight D w d e +
        psi2Weight D w e f := by
  rcases WalkTable.alternative (D := D) (by decide : 0 < 4) with ok | ⟨_,S,r,w,bas⟩
  · exact absurd ok.1 no
  have floor (x : V) : 1 ≤ w x := by
    simpa [Table.eval,Table.augment,ite_mul] using bas.high (.inr x)
  refine ⟨w,fun x => zero_lt_one.trans_le (floor x),?_⟩
  intro a b d e f ab bd de ef
  let p : ℕ → V := fun
    | 0 => f
    | 1 => e
    | 2 => d
    | 3 => b
    | _ => a
  obtain ⟨i,hi⟩ := WalkTable.lift (D := D) (k := 4) p
    (by intro t ht; interval_cases t <;> assumption)
  have lo : 1 ≤ Table.eval (WalkTable.rows D 4) w i := bas.high (.inl i)
  simp only [Table.eval,hi,walkCost,show 4 = 3 + 1 from rfl,sum_range_succ,
    sum_range_zero,zero_add,Int.cast_add,charge_cast free,add_mul,sum_add_distrib,score] at lo
  change 1 ≤ psi2Weight D w e f + psi2Weight D w d e + psi2Weight D w b d +
    psi2Weight D w a b at lo
  linarith only [lo]

def part (c : V → I) (w : V → ℝ) (i : I) (x : V) : ℝ := if c x = i then w x else 0
def total (c : V → I) (w : V → ℝ) (i : I) := ∑ x, part c w i x
def inside (D : V → V → Prop) [DecidableRel D] (c : V → I) (w : V → ℝ) (u : V) :=
  ∑ x, incoming D c x u * w x

omit [DecidableEq V] in
theorem group (w : V → ℝ) (u v : I) :
    (∑ x, coef B u v (c x) * w x) = psi2Weight B (total c w) u v := by
  rw [← score]
  simp only [total,part,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun x _ => by simp [mul_ite]

theorem cross (S : Sub B D c s) (w : V → ℝ) {u v : V} (uv : B (c u) (c v)) :
    psi2Weight D w u v = psi2Weight B (total c w) (c u) (c v) +
      (inside D c w u + w u - total c w (c u)) + 2 * inside D c w v := by
  rw [← score,← group]
  have h : ∑ x, Sub.tailTerm D c x u * w x =
      inside D c w u + w u - total c w (c u) := by
    simp [Sub.tailTerm,inside,total,part,add_mul,sub_mul,ite_mul,
      sum_add_distrib,sum_sub_distrib,eq_comm]
  simp only [fun x => S.split x u v uv,add_mul,sum_add_distrib,h,inside,mul_assoc,← mul_sum]

theorem internal (S : Sub B D c s) (w : V → ℝ) {u v : V} (same : c u = c v) :
    psi2Weight D w u v = psi2Weight B (total c w) (c u) (c u) +
      psi2Weight D (part c w (c u)) u v := by
  rw [← score,← group,← score,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : c x = c u
  · simp [part,h,coef,isQFree_irrefl (by decide) S.base]
  have hx : x ≠ u := fun e => h (congrArg c e)
  have xv : c x ≠ c v := by rwa [← same]
  simp [part,xv,coef,hx,S.between u x (Ne.symm h),S.between v x (Ne.symm xv),
    S.between x v xv,same]


omit [Fintype I] [DecidableEq V] [DecidableRel B] in
lemma weighted (S : Sub B D c s) (i : I) (w : V → ℝ) (nn : ∀ x, 0 ≤ w x) :
    ∑ u ∈ univ.filter (fun u => c u = i), s u * (3 * inside D c w u + w u) ≤
      total c w i := by
  let T := univ.filter fun u => c u = i
  have e (u) (hu : u ∈ T) : s u * (3 * inside D c w u + w u) =
      ∑ x, (s u * (3 * incoming D c x u + if u = x then 1 else 0)) * part c w i x := by
    have su := (mem_filter.mp hu).2
    have hit (x : V) : incoming D c x u * part c w i x = incoming D c x u * w x := by
      by_cases h : c x = i
      · simp [part,h]
      simp [incoming,su,Ne.symm h]
    simp only [mul_assoc,add_mul,hit,ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum,inside]
    simp [part,su]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun x _ => ?_
  have cap : ∑ u ∈ T, s u * (3 * incoming D c x u + if u = x then 1 else 0) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T) ?_) ?_
    · intro u _ _
      refine mul_nonneg (S.nn _) ?_
      unfold incoming
      split_ifs <;> norm_num
    simp only [mul_add,sum_add_distrib,mul_left_comm (s _) (3 : ℝ),← mul_sum]
    simpa [mul_ite,add_comm] using S.cap x
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by unfold part; split; exact nn _; exact le_rfl) cap

omit [Fintype I] [DecidableEq V] [DecidableRel B] in
theorem representative (S : Sub B D c s) (w : V → ℝ) (nn : ∀ x, 0 ≤ w x) (i : I) :
    ∃ u, c u = i ∧ 3 * inside D c w u + w u ≤ total c w i := by
  let T := univ.filter fun u => c u = i
  have ne : 0 < ∑ u ∈ T, s u := by
    have one : ∑ u ∈ T, s u = 1 := S.unit i
    exact one.symm ▸ zero_lt_one
  obtain ⟨u,hu,nu⟩ := exists_ne_zero_of_sum_ne_zero ne.ne'
  by_contra! none
  have h (v) (hv : v ∈ T) := none v (mem_filter.mp hv).2
  have lt : ∑ v ∈ T, s v * total c w i < ∑ v ∈ T, s v * (3 * inside D c w v + w v) :=
    sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (h v hv).le (S.nn _))
      ⟨u,hu,mul_lt_mul_of_pos_left (h u hu) ((S.nn _).lt_of_ne nu.symm)⟩
  have one : ∑ u ∈ T, s u = 1 := S.unit i
  rw [← sum_mul,one,one_mul] at lt
  exact lt.not_ge (weighted S i w nn)

end Transit

end
end LeanCH.DirectCapstone.SquareLift
