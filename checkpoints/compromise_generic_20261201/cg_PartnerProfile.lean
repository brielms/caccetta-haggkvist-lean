import checkpoints.compromise_generic_20261201.cg_PartnerCells

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven MaxRoot

structure Profile where
  shared : ℕ
  paths : ℕ
  neutralParents : ℕ
  indegree : ℕ
  outgoingParents : ℕ

def supported (p : Port) : Prop := p.source=1 ∧
  ((p.target=0 ∧ p.orientation=1) ∨ (p.target=0 ∧ p.orientation=2) ∨
   (p.target=2 ∧ p.orientation=2) ∨ (p.target=3 ∧ p.orientation=1) ∨ (p.target=4 ∧ p.orientation=2))

instance (p : Port) : Decidable (supported p) := by unfold supported; infer_instance

def Profile.read (v : Profile) (p : Port) := match p.target,p.orientation with
  | 0,1 => v.shared | 0,2 => v.paths | 2,2 => v.neutralParents | 3,1 => v.outgoingParents | _,_ => v.indegree

def Profile.fits (v : Profile) (ps : List Port) := ∀ p∈ps, p.low≤v.read p ∧ v.read p≤p.high

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def observed (A : V → V → Prop) [DecidableRel A] (y x : V) : Profile :=
  ⟨(outN A x∩outN A y).card,(inN A x∩outN A y).card,(inN A x∩unmarked A y).card,
    (inN A x).card,(outN A x∩inN A y).card⟩

theorem observed_population (di : ∀ u v, A u v → ¬A v u) {y x : V} (non : x∈neutral A y) (p : Port)
    (ok : supported p) : population A y x p=(observed A y x).read p := by
  rcases p with ⟨a,c,m,l,h⟩
  obtain ⟨rfl,orient⟩ := ok
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact out_row di ..
  · exact in_row di ..
  · rw [class_in di 2 1 l h (by decide),cell_unmarked]; rfl
  · rw [class_out 3 1 l h (by decide),cell_parents di]; rfl
  · exact Ports.indegree di non ..

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.observed_population' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.observed_population
