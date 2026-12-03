import checkpoints.compromise_eighteen_20261202.max20.Window
import checkpoints.compromise_eighteen_20261202.max20.Palette

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
variable {s : Frame} {y : V}

theorem Context.not_two_high_neutrals (H : Context A s y) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) (room : Fintype.card V<3*s.d+3)
    {a b : V} (ay : a≠y) (by_ : b≠y) (ab : a≠b) :
    ¬(tagCol A s y a=3 ∧ tagCol A s y b=3) := by
  rintro ⟨ha,hb⟩
  have rank (x : V) (hx : tagCol A s y x=3) : (inN A x).card=s.h := by
    have yes : rich (tagCol A s y x)=true := by rw [hx]; decide
    simpa [tag_rich] using yes
  have ra := rank a ha
  have rb := rank b hb
  have y_a : ¬(A y a ∨ A a y) := fun e => (H.incident_below narrow width e).ne ra
  have y_b : ¬(A y b ∨ A b y) := fun e => (H.incident_below narrow width e).ne rb
  have a_b : ¬(A a b ∨ A b a) := fun e => ((H.at_maximum ra).incident_below narrow width e).ne rb
  have bound := independent_three H.loop (Ne.symm ay) (Ne.symm by_) ab (H.zero y H.full)
    (H.zero a ra) y_a y_b a_b
  simp only [H.reg.degree] at bound
  omega

theorem Context.packed_palette (H : Context A s y) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) (room : Fintype.card V<3*s.d+3)
    {a b c d : V} (ay : a≠y) (by_ : b≠y) (cy : c≠y) (dy : d≠y)
    (ab : a≠b) (bc : b≠c) (cd : c≠d) :
    packedPalette (tagCol A s y a) (tagCol A s y b) (tagCol A s y c) (tagCol A s y d)=true := by
  have ends := H.tag_away_from_odd_ends narrow width
  have h₁ := H.not_two_high_neutrals narrow width room ay by_ ab
  have h₂ := H.not_two_high_neutrals narrow width room by_ cy bc
  have h₃ := H.not_two_high_neutrals narrow width room cy dy cd
  simp [packedPalette,(ends a).1,(ends a).2,(ends b).1,(ends b).2,
    (ends c).1,(ends c).2,(ends d).1,(ends d).2]
  tauto

private def five (a b c d y : V) : ℕ → V | 0=>a | 1=>b | 2=>c | 3=>d | _=>y

/-- A single tagged table proves the exclusion for every width at which the
closed rows of three maxima cannot fit and adjacent maxima are impossible. -/
theorem Context.excludes_packed (H : Context A s y) (enough : 4≤s.pop) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) (room : Fintype.card V<3*s.d+3)
    (w : ℕ → Weights) (g : PairMoment.Gram) (fs : ℕ → PairMoment.Factors) (idx : ℕ → ℕ → ℕ)
    (gram_ok : ∀ p x z, g p x z=PairMoment.dot (fs p) (idx p x) (idx p z))
    (checks : ∀ a b c d : Fin 6, a.val≤b.val → b.val≤c.val → c.val≤d.val →
      packedPalette a b c d=true → palette s false (score s w g 0) a b c d=true) : False := by
  apply H.excludes_on enough w g fs idx gram_ok
  intro a b c d ab ac ad bc bd cd ay by_ cy dy col c1 c2 c3
  let F := five a b c d y
  have inj : ∀ i<5, ∀ j<5, F i=F j → i=j := by
    intro i hi j hj; interval_cases i <;> interval_cases j <;>
      simp [F,five,ab,ac,ad,bc,bd,cd,ay,by_,cy,dy,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,
        Ne.symm bd,Ne.symm cd,Ne.symm ay,Ne.symm by_,Ne.symm cy,Ne.symm dy]
  have live := H.legal_strong_sample F rfl inj
  have packed := H.packed_palette narrow width room ay by_ cy dy ab bc cd
  have gate := checks ⟨col a,tag_lt a⟩ ⟨col b,tag_lt b⟩ ⟨col c,tag_lt c⟩ ⟨col d,tag_lt d⟩ c1 c2 c3 packed
  have digit (u v : V) : mode A u v<3 := by unfold mode; split_ifs <;> decide
  exact positive s false (score s w g 0) _ _ _ _ _ _ _ _ _ _ gate
    ⟨digit _ _,digit _ _,digit _ _,digit _ _,digit _ _,digit _ _⟩ live

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.excludes_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.excludes_packed
