import checkpoints.compromise_generic_20261201.cg_PortCounts
import checkpoints.compromise_generic_20261201.cg_PartialBudget
import checkpoints.compromise_generic_20261201.cg_StarRoot

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def cell (A : V → V → Prop) [DecidableRel A] (y : V) (c : ℕ) :=
  (univ.erase y).filter fun v => tag A y true v=c

theorem class_out (c a l h : ℕ) (proper : c<4) (y u : V) :
    population A y u ⟨a,c,1,l,h⟩=(outN A u∩cell A y c).card := by
  have one (v : V) : mode A u v=1 ↔ A u v := by unfold mode; split_ifs <;> simp_all
  have ne : c≠4 := by omega
  unfold population; congr 1; ext v
  simp only [cell,mem_filter,Port.accept,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,mem_inter,mem_outN,one]
  tauto

theorem class_in (di : ∀ u v, A u v → ¬A v u) (c a l h : ℕ) (proper : c<4) (y u : V) :
    population A y u ⟨a,c,2,l,h⟩=(inN A u∩cell A y c).card := by
  have two (v : V) : mode A u v=2 ↔ A v u := by unfold mode; split_ifs <;> simp_all
  have ne : c≠4 := by omega
  unfold population; congr 1; ext v
  simp only [cell,mem_filter,Port.accept,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true,mem_inter,mem_inN,two]
  tauto

theorem cell_unmarked (y : V) : cell A y 2=unmarked A y := by
  ext v
  by_cases vy : v=y
  · subst v; simp [cell,unmarked,neutral,available]
  · simp [cell,unmarked,vy,tag_two y v true vy]

theorem cell_parents (di : ∀ u v, A u v → ¬A v u) (y : V) : cell A y 3=inN A y := by
  ext v
  simp only [cell,mem_filter,mem_erase,mem_univ,and_true,tag_three di,mem_inN]
  exact ⟨And.right,fun e => ⟨by rintro rfl; exact di _ _ e e,e⟩⟩

theorem partner_in_available (di : ∀ u v, A u v → ¬A v u) {x y : V} (single : mark A y true={x}) :
    (inN A x∩outN A y).card+(inN A x∩unmarked A y).card=(inN A x∩available A y).card := by
  have rows := StarSampling.split_inter (inN A x) (available A y) (outN A y) (rows_available di y)
  have left : inN A x∩unmarked A y=inN A x∩neutral A y := by
    ext v; simp only [unmarked,single,mem_inter,mem_sdiff,mem_singleton]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by rintro rfl; exact (fun a => di _ _ a a) ((mem_inN ..).mp h.1)⟩⟩
  rw [left]
  exact rows

/-- A neutral partner has at most z-1 outgoing heads in the root's neutral
class. Together with its common heads this bounds arcs into the root's parents. -/
theorem partner_out_parents {d : ℕ} (g : RowReplacement.Regular A d) {y x : V} (non : x∈neutral A y) :
    (outN A x∩outN A y).card+(outN A x∩inN A y).card≤d ∧
    d+1≤(neutral A y).card+(outN A x∩outN A y).card+(outN A x∩inN A y).card := by
  have no := ((RowReplacement.neutral_iff ..).mp non).2.1
  have eq := StarSampling.root_parts (fun u e => g.digon u u e e) g.digon y (outN A x)
  rw [ite_eq_right (by simpa only [mem_outN] using no),g.degree] at eq
  have sub : outN A x∩neutral A y⊆(neutral A y).erase x := by
    intro u hu
    obtain ⟨xu,uz⟩ := mem_inter.mp hu
    exact mem_erase.mpr ⟨by rintro rfl; exact (fun e => g.digon _ _ e e) ((mem_outN ..).mp xu),uz⟩
  have b := card_le_card sub
  have c := card_erase_add_one non
  omega

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.partner_in_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.partner_in_available
