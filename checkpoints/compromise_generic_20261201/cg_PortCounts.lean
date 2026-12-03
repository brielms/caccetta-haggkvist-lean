import checkpoints.compromise_generic_20261201.cg_PortReplay

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven MaxRoot BudgetTable PairMoment
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def population (A : V → V → Prop) [DecidableRel A] (y u : V) (p : Port) :=
  ((univ.erase y).filter (fun x => p.accept (tag A y true x) (mode A u x))).card

theorem out_row (di : ∀ u v, A u v → ¬A v u) (y u : V) (a l h : ℕ) :
    population A y u ⟨a,0,1,l,h⟩=(outN A u∩outN A y).card := by
  unfold population
  congr 1; ext x
  have one : mode A u x=1 ↔ A u x := by unfold mode; split_ifs <;> simp_all
  simp only [mem_filter,mem_erase,mem_univ,and_true,Port.accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    mem_inter,mem_outN,one,tag_zero]
  constructor
  · rintro ⟨_,⟨ha|ha,hb⟩⟩ <;> first | contradiction | exact ⟨hb,ha⟩
  · rintro ⟨ux,yx⟩; exact ⟨by rintro rfl; exact di _ _ yx yx,Or.inr yx,ux⟩

theorem in_row (di : ∀ u v, A u v → ¬A v u) (y u : V) (a l h : ℕ) :
    population A y u ⟨a,0,2,l,h⟩=(inN A u∩outN A y).card := by
  unfold population
  congr 1; ext x
  have two : mode A u x=2 ↔ A x u := by unfold mode; split_ifs <;> simp_all
  simp only [mem_filter,mem_erase,mem_univ,and_true,Port.accept,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    mem_inter,mem_outN,mem_inN,two,tag_zero]
  constructor
  · rintro ⟨_,⟨ha|ha,hb⟩⟩ <;> first | contradiction | exact ⟨hb,ha⟩
  · rintro ⟨xu,yx⟩; exact ⟨by rintro rfl; exact di _ _ yx yx,Or.inr yx,xu⟩

theorem indegree (di : ∀ u v, A u v → ¬A v u) {y u : V} (neutral_ : u∈neutral A y) (a l h : ℕ) :
    population A y u ⟨a,4,2,l,h⟩=(inN A u).card := by
  unfold population
  congr 1; ext x
  have two : mode A u x=2 ↔ A x u := by unfold mode; split_ifs <;> simp_all
  simp only [Port.accept,beq_self_eq_true,Bool.true_or,Bool.true_and,mem_filter,mem_erase,mem_univ,
    and_true,beq_iff_eq,two,mem_inN]
  exact ⟨And.right,fun e => ⟨by rintro rfl; exact ((RowReplacement.neutral_iff ..).mp neutral_).2.2 e,e⟩⟩

def Certificate (s : Shape) (ps : List Port) := ∃ (base : ℕ → Row) (w : ℕ → Port → Weight) (fs : ℕ → Factors),
  ∀ p : Fin 256, FullFour.checkPalette (score s base ps w (fun i => dot (fs i))) (admit s) p.val=true

theorem excludes_single {d : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d) {y x : V}
    (max : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V) (single : mark A y true={x})
    (ps : List Port) (source : ∀ p∈ps, p.source=1) (bounds : ∀ p∈ps, p.low≤population A y x p ∧ population A y x p≤p.high)
    {s : Shape} (shape : rootShape A y true=s) (checked : Certificate s ps) : False := by
  obtain ⟨base,w,fs,cert⟩ := checked
  refine excludes g small y max room ps ?_ base w fs (by simpa only [shape] using cert)
  intro u _ p hp col
  rw [source p hp] at col
  have hu := (tag_one y u true).mp col
  rw [single,mem_singleton] at hu
  subst u
  exact bounds p hp

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.excludes_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.excludes_single
