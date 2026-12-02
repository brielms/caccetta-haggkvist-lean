import checkpoints.compromise_generic_20261201.cg_MaximumCount

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- At ceiling d+1, distinct partners with indegree at most j consume at
least d-j units each from the global indegree deficit. -/
theorem partners_use_deficit (reg : ∀ u, (outN A u).card=d) (cap : ∀ u, (inN A u).card≤d+1)
    (S : Finset V) (f : V → V) (injective : Set.InjOn f S) {j : ℕ} (low : ∀ u∈S, (inN A (f u)).card≤j) :
    S.card*(d-j)≤(univ.filter (fun u => (inN A u).card=d+1)).card := by
  rw [←deficit_eq_maxima reg cap]
  have within (v : V) (hv : v∈S.image f) : d-j≤d-(inN A v).card := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have := low u hu
    omega
  calc
    S.card*(d-j) = ∑ _v∈S.image f,(d-j) := by simp [card_image_of_injOn injective]
    _ ≤ ∑ v∈S.image f,(d-(inN A v).card) := sum_le_sum within
    _ ≤ ∑ v,(d-(inN A v).card) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- A lower bound m on the number of maxima and an upper bound z on the
exceptions already contradict distinct low-indegree partners whenever
(m-z)(d-j)>m. The gap then persists at every larger maximum count. -/
theorem incompatible_partners (reg : ∀ u, (outN A u).card=d) (cap : ∀ u, (inN A u).card≤d+1)
    (S : Finset V) (f : V → V) (injective : Set.InjOn f S) {m z j : ℕ}
    (low : ∀ u∈S, (inN A (f u)).card≤j)
    (lower : m≤(univ.filter (fun u => (inN A u).card=d+1)).card)
    (exceptions : (univ.filter (fun u => (inN A u).card=d+1)).card≤S.card+z)
    (width : z≤m) (gap : m<(m-z)*(d-j)) : False := by
  let M := (univ.filter (fun u => (inN A u).card=d+1)).card
  change m≤M at lower
  change M≤S.card+z at exceptions
  have spent := partners_use_deficit reg cap S f injective low
  change S.card*(d-j)≤M at spent
  have positive : 1≤d-j := by
    by_contra! small
    have zero : d-j=0 := by omega
    simp [zero] at gap
  have total := Nat.mul_le_mul_right (d-j) (show (m-z)+(M-m)≤S.card by omega)
  have extra := Nat.mul_le_mul_left (M-m) positive
  rw [Nat.add_mul] at total
  rw [Nat.mul_one] at extra
  omega

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.partners_use_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.partners_use_deficit
