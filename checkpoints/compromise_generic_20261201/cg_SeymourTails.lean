import checkpoints.compromise_generic_20261201.cg_WeightedSeymour
import checkpoints.compromise_generic_20261201.cg_WeightedTails

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven CH.CompromiseWeighted

/-- Any bounded nonnegative kernel with a positive-support witness has a lower
bound on the mass of witnesses at every relaxed threshold. -/
theorem tail {V : Type*} [Fintype V] (K : V → V → ℕ) {B C : ℕ} (bound : ∀ v u, K v u≤B)
    (witness : ∀ ν : V → ℕ, (∃ u, 0<ν u) → ∃ v, 0<ν v ∧ ∑ u, K v u*ν u ≤ C*∑ u, ν u)
    (μ : V → ℕ) {m : ℕ} (pos : 0<m) (room : m≤∑ u, μ u) :
    let M := ∑ u, μ u
    M-m < ∑ v ∈ univ.filter (fun v => (∑ u, K v u*μ u) ≤ C*m+B*(M-m)), μ v := by
  classical
  let M := ∑ u, μ u
  let low := fun v => (∑ u, K v u*μ u) ≤ C*m+B*(M-m)
  change M-m < ∑ v ∈ univ.filter low, μ v
  by_contra! few
  let high := fun v => if low v then 0 else μ v
  have partition : (∑ u, high u)+(∑ u∈univ.filter low, μ u)=M := by
    rw [sum_filter,←sum_add_distrib]
    exact sum_congr rfl (fun u _ => by simp [high]; split <;> simp_all)
  obtain ⟨ν,cap,total⟩ := LeanCH.BR.WeightedTails.trim univ high m (by omega)
  have small (u : V) : ν u≤μ u := (cap u).trans (by dsimp [high]; split <;> omega)
  have loss : (∑ u, (μ u-ν u))+m=M := by
    rw [←total,←sum_add_distrib]
    exact sum_congr rfl (fun u _ => Nat.sub_add_cancel (small u))
  have live : ∃ u, 0<ν u := by
    by_contra! z
    have h := sum_eq_zero (s:=(univ:Finset V)) (fun u _ => Nat.eq_zero_of_le_zero (z u))
    omega
  obtain ⟨v,hv,cheap⟩ := witness ν live
  have absent : ¬low v := by intro h; have := cap v; simp [high,h] at this; omega
  apply absent
  change ∑ u, K v u*μ u ≤ C*m+B*(M-m)
  have split (u : V) : K v u*μ u=K v u*ν u + K v u*(μ u-ν u) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le (small u)]
  rw [sum_congr rfl (fun u _ => split u),sum_add_distrib]
  apply Nat.add_le_add (total ▸ cheap)
  have size : M-m=∑ u, (μ u-ν u) := by omega
  rw [size,mul_sum]
  exact sum_le_sum (fun u _ => Nat.mul_le_mul_right _ (bound v u))

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A]

def coefficient (v u : V) : ℕ :=
  (if v=u then 1 else 0)+(if A v u then 2 else 0)+(if A u v then 1 else 0)

omit [Fintype V] [Nonempty V] in
theorem coefficient_cap (di : ∀ v u, A v u → ¬A u v) (v u : V) : coefficient A v u ≤ 2 := by
  by_cases e : v=u
  · subst u; have lo : ¬A v v := fun h => di v v h h
    simp [coefficient,lo]
  · by_cases f : A v u <;> by_cases g : A u v <;> simp_all [coefficient]

omit [Nonempty V] in
theorem coefficient_sum (μ : V → ℕ) (v : V) :
    (∑ u, coefficient A v u * μ u) = μ v+2*(∑ u∈outN A v, μ u)+(∑ u∈inN A v, μ u) := by
  classical
  simp [coefficient,add_mul,sum_add_distrib,outN,inN,sum_filter,mul_sum,ite_mul,mul_ite]

theorem seymour_tail (di : ∀ v u, A v u → ¬A u v) (tri : ∀ v u z, A v u → A u z → ¬A z v)
    (μ : V → ℕ) {m : ℕ} (pos : 0<m) (room : m≤∑ u, μ u) :
    let M := ∑ u, μ u
    M-m < ∑ v∈univ.filter (fun v => μ v+2*(∑ u∈outN A v, μ u)+(∑ u∈inN A v, μ u)≤M+(M-m)), μ v := by
  classical
  have witness (ν : V → ℕ) (live : ∃ u, 0<ν u) :
      ∃ v, 0<ν v ∧ ∑ u, coefficient A v u*ν u ≤ 1*∑ u, ν u := by
    let w := fun u => (ν u:ℝ)
    have nn (u : V) : 0≤w u := Nat.cast_nonneg _
    obtain ⟨u,pos⟩ := live
    obtain ⟨v,hv,good⟩ := real_good A di w nn ⟨u,by dsimp [w]; exact_mod_cast pos⟩
    have ball := CH.WeightSeparation.ball_weight_le A di tri w nn v
    have cheap : w v+2*outWeight A w v+inWeight A w v≤∑ x, w x := by linarith
    refine ⟨v,by dsimp only [w] at hv; exact_mod_cast hv,?_⟩
    rw [coefficient_sum,one_mul]
    dsimp only [outWeight,inWeight,mass,w] at cheap
    exact_mod_cast cheap
  have h := tail (coefficient A) (coefficient_cap A di) witness μ pos room
  have arithmetic : 1*m+2*((∑ u, μ u)-m)=(∑ u, μ u)+((∑ u, μ u)-m) := by omega
  simpa only [coefficient_sum,arithmetic] using h

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.seymour_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.seymour_tail
