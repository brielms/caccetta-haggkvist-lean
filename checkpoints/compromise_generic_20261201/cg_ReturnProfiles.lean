import checkpoints.compromise_generic_20261201.cg_StarRoot
import checkpoints.compromise_generic_20261201.cg_SplitExclusion

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven StarSampling BudgetTable PairMoment

/-- An integer neighbourhood certificate for a zero-return frame. -/
def ZeroProfile (d h z : ℕ) : Prop :=
  ∃ (w : ℕ → Row) (f : ℕ → Factors) (ws : List Weight),
    (∀ t ∈ ws, t.pattern.length≤3) ∧
    (∀ t ∈ ws, ∀ i ∈ t.pattern, i∈[1,2,7,8,10,11]) ∧
    (∀ a (s : Counts), s.valid d h z a=true → eval (stateScale 3) a s.entry ws≤0) ∧
    ∀ p : Fin 256, FullFour.checkPalette (fun a b c e ab ac ae bc be ce =>
      netScore ⟨d,h,z,0,true⟩ w (fun i => dot (f i)) a b c e ab ac ae bc be ce +
      sampleScore (d+z+h) ws a b c e ab ac ae bc be ce) (admit ⟨d,h,z,0,true⟩) p.val=true

/-- A polynomial certificate at zero and ordinary split certificates at every
positive return count suffice for any degree, order and maximum indegree. -/
theorem excludes_return_profiles {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (d : ℕ) (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d) (y : V)
    (largest : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V)
    {h z : ℕ} (hi : (inN A y).card=h) (neutrals : (neutral A y).card=z) (width : z≤d)
    (zero : ZeroProfile d h z) (positive : ∀ r, 0<r → r≤z → Certificate ⟨d,h,z,r,true⟩) : False := by
  let r := (mark A y true).card
  have lim : r≤z := (card_le_card (filter_subset _ _)).trans_eq neutrals
  have shape : rootShape A y true=⟨d,h,z,r,true⟩ := by simp [rootShape,reg,hi,neutrals,r]
  by_cases no : r=0
  · obtain ⟨w,f,ws,fit,supp,legal,table⟩ := zero
    apply excludes_zero lo di tri d reg small y largest room (card_eq_zero.mp no) (by omega) w f ws fit supp
    · simpa only [hi,neutrals] using legal
    · have parts := partition_sizes lo di y
      have rows := reg y
      have order : Fintype.card V-1=d+z+h := by omega
      simpa only [shape,no,order] using table
  · exact excludes_certificate lo di tri d reg small y largest room true shape (positive r (by omega) lim)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.excludes_return_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.excludes_return_profiles
