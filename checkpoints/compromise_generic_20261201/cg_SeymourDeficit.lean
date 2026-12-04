import checkpoints.compromise_generic_20261201.cg_SeymourThree

namespace CH.CompromiseGeneric.WeightedSeymour
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {A : V → V → Prop} [DecidableRel A]

private theorem rigid_product {a b d : ℕ} (prod : d*d≤a*b) (sum : a+b≤2*d) : a=d ∧ b=d := by
  have upper := Nat.mul_self_le_mul_self sum
  have eq : (a:ℤ)=b := by
    by_contra different
    zify at upper prod
    nlinarith only [upper,prod,sq_pos_of_ne_zero (sub_ne_zero.mpr different)]
  obtain rfl : a=b := by exact_mod_cast eq
  have lower : d≤a := by
    by_contra! lt
    have := Nat.mul_self_lt_mul_self lt
    omega
  omega

/-- The total shortfall of indegrees below the minimum outdegree exceeds
twice the distance of the order from 3d+1. Equality in the two-vertex product
would concentrate the entire shortfall on two full rows, which is impossible. -/
theorem indegree_deficit {d : ℕ} (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (pos : 0<d) (degree : ∀ u, d≤(outN A u).card) (order : Fintype.card V≤3*d) :
    2*(3*d+1-Fintype.card V)<∑ u, (d-(inN A u).card) := by
  let t := 3*d+1-Fintype.card V
  let deficit := fun u => d-(inN A u).card
  let Z := fun u => (neutral A u).card
  change 2*t<∑ u,deficit u
  have tp : 0<t := by dsimp [t]; omega
  have geom (u : V) : Z u+t≤d+deficit u := by
    obtain ⟨l,r⟩ := partition_sizes (fun x h => di x x h h) di u
    have deg := degree u
    dsimp [Z,t,deficit]; omega
  obtain ⟨a,b,ab,prod⟩ := second_product A di pos degree
  have zp : d*d≤Z a*Z b := prod.trans (Nat.mul_le_mul (card_le_card (second_subset_neutral tri a))
    (card_le_card (second_subset_neutral tri b)))
  have subtotal (S : Finset V) : (∑ u∈S,deficit u)≤∑ u,deficit u :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have two := subtotal {a,b}
  simp [ab] at two
  by_contra! few
  obtain ⟨za,zb⟩ := rigid_product zp (by have := geom a; have := geom b; omega)
  have da : deficit a=t := by have := geom a; have := geom b; omega
  have db : deficit b=t := by have := geom b; omega
  have off (u : V) (ua : u≠a) (ub : u≠b) : deficit u=0 := by
    have h := subtotal {u,a,b}; simp [ua,ub,ab,da,db] at h; omega
  have small (u : V) : Z u≤(outN A u).card := by
    have du := degree u; have cap := geom u
    by_cases ua : u=a; · subst u; omega
    by_cases ub : u=b; · subst u; omega
    have := off u ua ub; omega
  have many := three_full_rows di tri (fun u => card_pos.mp (pos.trans_le (degree u))) small
  have sub : (univ.filter (fun u => second A u=neutral A u ∧ (outN A u).card=(neutral A u).card))⊆{a,b} := by
    intro u hu
    have good : (outN A u).card=Z u := (mem_filter.mp hu).2.2
    simp only [mem_insert,mem_singleton]
    by_contra! other
    have dz := off u other.1 other.2
    have := degree u; have := geom u; omega
  have upper := card_le_card sub
  simp [ab] at upper
  omega

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.indegree_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.indegree_deficit