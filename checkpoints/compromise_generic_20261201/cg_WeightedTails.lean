import checkpoints.shen_extension.WeightedJoint

namespace LeanCH.BR.WeightedTails
open Finset BRq2 BRq3 BypassRepair

/-- Retain any prescribed number of copies of a finite weighted population. -/
theorem trim {V : Type*} [DecidableEq V] (S : Finset V) (μ : V → ℕ) (m : ℕ)
    (enough : m≤∑ v∈S, μ v) : ∃ ν : V → ℕ, (∀ v, ν v≤μ v) ∧ ∑ v∈S, ν v=m := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simpa using enough.antisymm (Nat.zero_le _) |>.symm⟩
  | @insert a S fresh ih =>
    rw [sum_insert fresh] at enough
    let take := min m (μ a)
    have count : m-take ≤ ∑ x∈S, μ x := by dsimp [take]; omega
    obtain ⟨ν,bound,total⟩ := ih _ count
    let f := fun x => if x=a then take else ν x
    refine ⟨f,?_,?_⟩
    · intro x; dsimp [f]; split
      · next h => subst x; exact min_le_right ..
      · exact bound x
    · have same : ∑ x∈S, f x=∑ x∈S, ν x := sum_congr rfl (fun x hx => by
        have ne : x≠a := fun e => fresh (e ▸ hx)
        simp [f,ne])
      rw [sum_insert fresh,same,total]
      have first : f a=take := by simp [f]
      rw [first]; dsimp [take]; omega

/-- If order m is covered at degree t, then an integer weighting of total
mass M≥m has more than M−m units on vertices sending at most t−1+M−m.
The weights are arbitrary, including zero. -/
theorem weighted_tail {D : CH.Digraph} {W : Finset ℕ} {q t m : ℕ} (safe : QFree D W q)
    (none : NoHost q t) (μ : ℕ → ℕ) (positive : 0<m) (covered : m≤q*t) (enough : m≤∑ v∈W, μ v) :
    let M := ∑ v∈W, μ v
    M-m < ∑ v∈W.filter (fun v => (∑ x∈outN D W v, μ x)≤t-1+(M-m)), μ v := by
  classical
  let M := ∑ v∈W, μ v
  let low := fun v => (∑ x∈outN D W v, μ x)≤t-1+(M-m)
  change M-m < ∑ v∈W.filter low, μ v
  by_contra! few
  let available := fun v => if low v then 0 else μ v
  have all : (∑ v∈W, available v)+(∑ v∈W.filter low, μ v)=M := by
    rw [sum_filter,←sum_add_distrib]
    exact sum_congr rfl (fun v _ => by simp [available]; split <;> simp_all)
  obtain ⟨ν,cap,total⟩ := trim W available m (by omega)
  have small (x : ℕ) : ν x≤μ x := (cap x).trans (by dsimp [available]; split <;> omega)
  have loss : (∑ v∈W, (μ v-ν v)) + m=M := by
    rw [←total,←sum_add_distrib]
    exact sum_congr rfl (fun v _ => Nat.sub_add_cancel (small v))
  refine WeightedJoint.weighted_exit none ν safe ?_ (total ▸ covered) ?_
  · by_contra! missing
    have z : ∑ v∈W, ν v=0 := sum_eq_zero (fun v hv => Nat.eq_zero_of_le_zero (missing v hv))
    omega
  · intro v hv pos
    have high : ¬low v := by intro h; have := cap v; simp [available,h] at this; omega
    have lost := sum_le_sum_of_subset_of_nonneg (outN_subset (D:=D) (W:=W) (y:=v))
      (fun x _ _ => Nat.zero_le (μ x-ν x))
    have eq : (∑ x∈outN D W v, (μ x-ν x))+(∑ x∈outN D W v, ν x)=∑ x∈outN D W v, μ x := by
      rw [←sum_add_distrib]; exact sum_congr rfl (fun x _ => Nat.sub_add_cancel (small x))
    dsimp only [low] at high
    omega

end LeanCH.BR.WeightedTails

/-- info: 'LeanCH.BR.WeightedTails.weighted_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.WeightedTails.weighted_tail
