import checkpoints.compromise_eighteen_20261202.low19.Profile
import checkpoints.compromise_eighteen_20261202.low19.Overlap7
import checkpoints.compromise_eighteen_20261202.low19.Overlap8
import checkpoints.compromise_eighteen_20261202.low19.Overlap9
import checkpoints.compromise_eighteen_20261202.low19.Overlap10
import checkpoints.compromise_eighteen_20261202.low19.Overlap11

namespace CH.CompromiseEighteen.Low19
open Finset CH.CompromiseSeven CH.CompromiseGeneric
open CH.CompromiseGeneric.Paired
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def fr : Tagged.Frame := ⟨18,19,16⟩
def population (t : ℕ) (j : Index) := if j.val<6 then sizes fr t j.val else 1

theorem prices {t : ℕ} (lo : 7≤t) (hi : t≤11) :
    ∃ p : Index → ℤ, ∃ w : Index → Index → ℤ,
      (0<∑ j, p j*(population t j:ℤ)) ∧
      ∀ c o i, Profile (population t) c o i → p c+(∑ j, w c j*(o j:ℤ))≤∑ j, w j c*(i j:ℤ) := by
  rcases (show t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [show population 7=Overlap7.pop by funext j; fin_cases j <;> rfl]
    exact ⟨Overlap7.price,Overlap7.weight,Overlap7.mass,Overlap7.valid⟩
  · rw [show population 8=Overlap8.pop by funext j; fin_cases j <;> rfl]
    exact ⟨Overlap8.price,Overlap8.weight,Overlap8.mass,Overlap8.valid⟩
  · rw [show population 9=Overlap9.pop by funext j; fin_cases j <;> rfl]
    exact ⟨Overlap9.price,Overlap9.weight,Overlap9.mass,Overlap9.valid⟩
  · rw [show population 10=Overlap10.pop by funext j; fin_cases j <;> rfl]
    exact ⟨Overlap10.price,Overlap10.weight,Overlap10.mass,Overlap10.valid⟩
  · rw [show population 11=Overlap11.pop by funext j; fin_cases j <;> rfl]
    exact ⟨Overlap11.price,Overlap11.weight,Overlap11.mass,Overlap11.valid⟩

theorem excludes_zero_edge {y a : V} (H : LocalMax A fr y) (good : Good A fr a) (edge : A y a) : False := by
  have ranks := H.interval (by decide) edge good
  let t := (outN A y∩outN A a).card
  change 3*(18-16)<t ∧ t+3*(18-16)<18 at ranks
  obtain ⟨p,w,mass,price⟩ := prices (t:=t) (by omega) (by omega)
  let col := col8 A y a
  have pop : amount col univ=population t :=
    funext fun i => col8_size H (by decide) edge good i
  apply port_excludes (A:=A) col w p
  · intro u
    have prof := actual_profile (by rfl) (by rfl) H (by decide) edge good u
    change Profile (amount col univ) (col u) _ _ at prof
    rw [pop] at prof
    exact price _ _ _ prof
  · rwa [pop]

/-- At order 54 at most two zero-return vertices attain the indegree ceiling 19. -/
theorem at_most_two_zero (g : RowReplacement.Regular A 18) (small : SmallUpTo A 18)
    (order : Fintype.card V=54) (cap : ∀ u, (inN A u).card≤19) :
    (univ.filter fun u => (inN A u).card=19 ∧ MaxRoot.mark A u true=∅).card≤2 := by
  let S := univ.filter fun u => (inN A u).card=19 ∧ MaxRoot.mark A u true=∅
  have localData (u : V) (hu : u∈S) : LocalMax A fr u := by
    obtain ⟨full,clear⟩ := (mem_filter.mp hu).2
    have parts := MaxRoot.partition_sizes (fun v e => g.digon v v e e) g.digon u
    have degree := g.degree u
    exact ⟨g,small,cap,full,(by change (MaxRoot.neutral A u).card=16; omega),clear,by decide⟩
  have bound := MaxRoot.independent_return_bound (r:=0) (d:=18) (k:=2) S
    (fun u hu v hv edge => excludes_zero_edge (localData u hu) ⟨(localData v hv).full,(localData v hv).clear⟩ edge)
    (fun u _ => (g.degree u).ge) (fun u hu => by rw [(localData u hu).clear]; simp)
    (by rw [order]; decide)
  simpa [S] using bound

theorem positive_maximum [Nonempty V] (g : RowReplacement.Regular A 18) (small : SmallUpTo A 18)
    (order : Fintype.card V=54) (cap : ∀ u, (inN A u).card≤19) :
    ∃ y, (inN A y).card=19 ∧ (MaxRoot.mark A y true).Nonempty := by
  have lower := WeightedSeymour.max_count_lower g (by decide) (by omega) cap
  change 2*(3*18+1-Fintype.card V)<(univ.filter fun u => (inN A u).card=19).card at lower
  have z := at_most_two_zero g small order cap
  by_contra! empty
  have sub : (univ.filter fun u => (inN A u).card=19)⊆
      univ.filter fun u => (inN A u).card=19 ∧ MaxRoot.mark A u true=∅ := by
    intro u hu
    have full := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,full,by simpa using empty u full⟩
  have bound := card_le_card sub
  omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.at_most_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.at_most_two_zero

/-- info: 'CH.CompromiseEighteen.Low19.positive_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.positive_maximum
