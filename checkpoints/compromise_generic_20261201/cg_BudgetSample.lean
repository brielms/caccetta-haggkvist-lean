import checkpoints.compromise_generic_20261201.cg_AffineScore
import checkpoints.compromise_eleven_20261201.el_FlagSample

namespace CH.CompromiseGeneric.BudgetTable
open Finset
open CH.CompromiseEleven.Flags (mode populationKey sampleKey sampleKey_pair mode_self quad_sum reverse_mode sorted_four)
open Four

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

def rawTerm (k : Nat) (f : Forms) (colour : V → Nat) (S : Finset V) (u v : V) : ℤ :=
  let key := sampleKey adj colour S u
  f.bias key (colour u) + (∑ x ∈ S, f.rate key (colour u) (colour x) (mode adj u x)) +
    (k : Int)*f.rate key (colour u) (colour v) (mode adj u v)

theorem raw_on_three (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u) (k : Nat) (f : Forms) (colour : V → Nat) (S : Finset V)
    (u b c v : V) (ub : u ≠ b) (uc : u ≠ c) (bc : b ≠ c) (hs : S = {u,b,c}) :
    rawTerm (adj := adj) k f colour S u v =
      affineTerm k f (colour u) (colour b) (colour c) (colour v)
        (mode adj u b) (mode adj u c) (mode adj b c) (mode adj u v) := by
  subst S
  have erase : ({u,b,c} : Finset V).erase u = {b,c} := erase_insert (by simp [ub,uc])
  have keys := sampleKey_pair di colour _ u b c bc erase
  have self : mode adj u u = 0 := by simp [mode,lo]
  simp [rawTerm,affineTerm,keys,populationKey,self,ub,uc,bc]
  ring

theorem score_on_four (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u) (k : Nat) (f : Forms) (colour : V → Nat)
    (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (∑ v ∈ ({a,b,c,d} : Finset V), ∑ u ∈ ({a,b,c,d} : Finset V).erase v,
      rawTerm (adj := adj) k f colour (({a,b,c,d} : Finset V).erase v) u v) =
    fourScore (affineTerm k f) (colour a) (colour b) (colour c) (colour d)
      (mode adj a b) (mode adj a c) (mode adj a d) (mode adj b c) (mode adj b d) (mode adj c d) := by
  rw [quad_sum _ a b c d ab ac ad bc bd cd]
  have e01 := raw_on_three lo di k f colour {a,c,d} a c d b ac ad cd rfl
  have e02 := raw_on_three lo di k f colour {a,b,d} a b d c ab ad bd rfl
  have e03 := raw_on_three lo di k f colour {a,b,c} a b c d ab ac bc rfl
  have e10 := raw_on_three lo di k f colour {b,c,d} b c d a bc bd cd rfl
  have e12 := raw_on_three lo di k f colour {a,b,d} b a d c (ab).symm bd ad (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e13 := raw_on_three lo di k f colour {a,b,c} b a c d (ab).symm bc ac (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e20 := raw_on_three lo di k f colour {b,c,d} c b d a (bc).symm cd bd (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e21 := raw_on_three lo di k f colour {a,c,d} c a d b (ac).symm cd ad (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e23 := raw_on_three lo di k f colour {a,b,c} c a b d (ac).symm (bc).symm ab (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e30 := raw_on_three lo di k f colour {b,c,d} d b c a (bd).symm (cd).symm bc (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e31 := raw_on_three lo di k f colour {a,c,d} d a c b (ad).symm (cd).symm ac (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e32 := raw_on_three lo di k f colour {a,b,d} d a b c (ad).symm (bd).symm ab (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  rw [e01,e02,e03,e10,e12,e13,e20,e21,e23,e30,e31,e32]
  simp only [fourScore,reverse_mode di]

end CH.CompromiseGeneric.BudgetTable
