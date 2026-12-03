import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven
variable {V I : Type*} [Fintype I] [DecidableEq I]

def amount (col : V → I) (B : Finset V) (i : I) := (B.filter fun x => col x=i).card

theorem priced_amount (col : V → I) (B : Finset V) (p : I → ℤ) :
    (∑ i, p i*(amount col B i:ℤ))=∑ x∈B, p (col x) := by
  calc
    _ = ∑ i, ∑ x∈B.filter (fun x => col x=i), p (col x) := by
      apply sum_congr rfl
      intro i _
      have eq : (∑ x∈B.filter (fun x => col x=i), p (col x))=
          ∑ _x∈B.filter (fun x => col x=i), p i :=
        sum_congr rfl fun x hx => congrArg p (mem_filter.mp hx).2
      rw [eq]; simp [amount,mul_comm]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

variable [Fintype V] {A : V → V → Prop} [DecidableRel A]

/-- A weighted edge contributes the same amount at its source and its target,
even when the weight depends on both colors. -/
theorem port_balance (col : V → I) (w : I → I → ℤ) :
    (∑ u, ∑ j, w (col u) j*(amount col (outN A u) j:ℤ))=
    ∑ u, ∑ j, w j (col u)*(amount col (inN A u) j:ℤ) := by
  simp only [priced_amount]
  unfold outN inN
  simp only [sum_filter]
  exact sum_comm

/-- A pointwise linear bound on incoming and outgoing colors rules out the
whole graph when its summed population price is positive. -/
theorem port_excludes (col : V → I) (w : I → I → ℤ) (p : I → ℤ)
    (localPrice : ∀ u, p (col u)+(∑ j, w (col u) j*(amount col (outN A u) j:ℤ))≤
      ∑ j, w j (col u)*(amount col (inN A u) j:ℤ))
    (positive : 0<∑ i, p i*(amount col univ i:ℤ)) : False := by
  have h := sum_le_sum (s:=univ) fun u _ => localPrice u
  rw [sum_add_distrib,port_balance col w] at h
  rw [priced_amount] at positive
  omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.port_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.port_excludes
