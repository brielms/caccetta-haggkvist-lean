import checkpoints.compromise_generic_20261201.cg_CompleteIndegree
import checkpoints.compromise_generic_20261201.cg_IndegreeSwitch

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- The fresh parents of a root. They are precisely its neutral vertices
outside its strict second neighbourhood. -/
def freshParents (A : V → V → Prop) [DecidableRel A] (y : V) :=
  eligible A y \ inN A y

/-- Install a collection of eligible parents, with a prescribed outgoing
arc deleted at each tail. Retain the exact new relation for later counting. -/
theorem prescribed_switch (g : Regular A d) (y : V) (T : Finset V) (donor : V → V)
    (safe : T ⊆ freshParents A y) (old : ∀ x∈T, A x (donor x)) :
    let E := fun u v => if u∈T then v=y ∨ (v≠donor u ∧ A u v) else A u v
    Regular E d := by
  let E := fun u v => if u∈T then v=y ∨ (v≠donor u ∧ A u v) else A u v
  have fresh {x : V} (hx : x∈T) : ¬ A x y :=
    fun e => (mem_sdiff.mp (safe hx)).2 ((mem_inN ..).mpr e)
  have ok {x : V} (hx : x∈T) := (eligible_iff y x).mp (mem_sdiff.mp (safe hx)).1
  have sub {u v : V} (e : E u v) : A u v ∨ (u∈T ∧ v=y) := by
    by_cases h : u∈T <;> simp [E,h] at e ⊢ <;> tauto
  change Regular E d
  refine ⟨?_,?_,?_⟩
  · intro u v uv vu
    have := sub uv
    have := sub vu
    grind [g.digon]
  · intro u v w uv vw wu
    have := sub uv
    have := sub vw
    have := sub wu
    grind [g.triangle]
  · intro u
    by_cases h : u∈T
    · have eq : outN E u=outN (replace A u (donor u) y) u := by ext v; simp [E,h,replace]
      rw [eq]
      exact (regular_replace g (old u h) (fresh h) (ok h).1 (ok h).2.1 (ok h).2.2).degree u
    · have eq : outN E u=outN A u := by ext v; simp [E,h]
      rw [eq,g.degree]

/-- If the sum of squared indegrees is maximal, moving all shared eligible
parents from a donor b to a recipient y bounds their count by the indegree
gap. Both the degree and the order are free. -/
theorem donor_capacity (g : Regular A d)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → energy F≤energy A)
    (y b : V) :
    (inN A b ∩ freshParents A y).card ≤ (inN A b).card-(inN A y).card := by
  let T := inN A b ∩ freshParents A y
  change T.card≤_
  by_cases live : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp live]
  have pos := card_pos.mpr live
  have old (x : V) (hx : x∈T) := (mem_inN ..).mp (mem_inter.mp hx).1
  have sub : T ⊆ freshParents A y := inter_subset_right
  have fresh {x : V} (hx : x∈T) : ¬ A x y :=
    fun e => (mem_sdiff.mp (sub hx)).2 ((mem_inN ..).mpr e)
  have by' : b≠y := by
    obtain ⟨x,hx⟩ := live
    rintro rfl; exact fresh hx (old x hx)
  let E := fun u v => if u∈T then v=y ∨ (v≠b ∧ A u v) else A u v
  have reg : Regular E d := prescribed_switch g y T (fun _ => b) sub old
  have lift : inN E y=T ∪ inN A y := by ext u; by_cases h : u∈T <;> simp [E,h]
  have drop : inN E b=inN A b \ T := by ext u; by_cases h : u∈T <;> simp [E,h,by']
  have apart : Disjoint T (inN A y) := disjoint_left.mpr (fun _ hx e => fresh hx ((mem_inN ..).mp e))
  have gainCount := congrArg card lift
  rw [card_union_of_disjoint apart] at gainCount
  have lossCount : (inN E b).card+T.card=(inN A b).card := by
    rw [drop,card_sdiff_add_card_eq_card (show T⊆inN A b from inter_subset_left)]
  let S := (univ.erase b).erase y
  have same (u : V) (hu : u∈S) : inN E u=inN A u := by
    obtain ⟨uy,h⟩ := mem_erase.mp hu
    have ub := (mem_erase.mp h).1
    ext v; by_cases hv : v∈T <;> simp [E,hv,uy,ub]
  have rest := sum_congr (s₁:=S) rfl (fun u hu => congrArg (fun B : Finset V => B.card^2) (same u hu))
  have keep := mem_erase.mpr ⟨Ne.symm by',mem_univ y⟩
  have expand (F : V → V → Prop) [DecidableRel F] : energy F =
      (∑ u∈S,(inN F u).card^2)+(inN F y).card^2+(inN F b).card^2 := by
    rw [energy,←sum_erase_add _ _ (mem_univ b),←sum_erase_add _ _ keep]
  have limit := maximal E reg
  rw [expand E,expand A,rest,gainCount,←lossCount] at limit
  by_contra! bad
  have lt : (inN E b).card<(inN A y).card := by omega
  nlinarith only [limit,Nat.mul_lt_mul_of_pos_left lt pos]

/-- At a fixed root every unreached neutral sends its entire row into the
sum of the positive indegree gaps above this root. -/
theorem fresh_parent_budget (g : Regular A d)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → energy F≤energy A) (y : V) :
    (freshParents A y).card*d ≤ ∑ b, ((inN A b).card-(inN A y).card) := by
  have count := double_count A (freshParents A y) univ
  simp only [inter_univ,g.degree,sum_const,smul_eq_mul] at count
  exact count.trans_le (sum_le_sum fun b _ => donor_capacity g maximal y b)

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.fresh_parent_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.fresh_parent_budget
