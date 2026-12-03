import checkpoints.compromise_generic_20261201.cg_NeighbourhoodBudget

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- The labels available to a head of the root, including neutral labels at any distance. -/
def available (y : V) := (univ.erase y) \ inN adj y
def neutral (y : V) := available adj y \ outN adj y

variable {adj}

theorem rows_available (digon : ∀ u v, adj u v → ¬ adj v u) (y : V) :
    outN adj y ⊆ available adj y := by
  intro u hu
  have arc := (mem_outN _ _ _).mp hu
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact digon _ _ arc arc,mem_univ _⟩,
    fun h => digon y u arc ((mem_inN _ _ _).mp h)⟩

theorem row_heads_available (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (y : V) {a : V} (ha : a ∈ outN adj y) : outN adj a ⊆ available adj y := by
  intro v hv
  have ya := (mem_outN _ _ _).mp ha
  have av := (mem_outN _ _ _).mp hv
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by rintro rfl; exact digon _ _ ya av,mem_univ _⟩,
    fun h => triangle y a v ya av ((mem_inN _ _ _).mp h)⟩

theorem partition_sizes (loops : ∀ u, ¬ adj u u) (digon : ∀ u v, adj u v → ¬ adj v u)
    (y : V) : (outN adj y).card + (neutral adj y).card = (available adj y).card ∧
      1 + (available adj y).card + (inN adj y).card = Fintype.card V := by
  have inc : inN adj y ⊆ univ.erase y := by
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact loops _ ((mem_inN _ _ _).mp hx),mem_univ _⟩
  have left := card_sdiff_add_card_eq_card (rows_available digon y)
  have right := card_sdiff_add_card_eq_card inc
  rw [card_erase_of_mem (mem_univ y),card_univ] at right
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
  change (neutral adj y).card + (outN adj y).card = _ at left
  change (available adj y).card + (inN adj y).card = _ at right
  omega

/-- The exact hypothesis for applying the budget is a single arc into the rows.
Whether u belongs to the available part determines the additive constant. -/
theorem budget (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y u : V) (hit : (outN adj u ∩ outN adj y).Nonempty) :
    3*(inN adj u ∩ available adj y).card + 2*(outN adj u ∩ outN adj y).card +
      (if u ∈ available adj y then 4 else 1) ≤ 3*(neutral adj y).card := by
  have heads (v : V) (hv : v ∈ outN adj y) : d ≤ (outN adj v ∩ available adj y).card := by
    rw [inter_eq_left.mpr (row_heads_available digon triangle y hv),regular]
  have low (Q : Finset V) (sub : Q ⊆ outN adj y) (live : Q.Nonempty) :=
    small Q live ((card_le_card sub).trans (le_of_eq (regular y)))
  have pack := row_parent_budget loops digon triangle _ _ (rows_available digon y) d 3 heads low u hit
  have sizes := (partition_sizes loops digon y).1
  rw [regular] at sizes
  have pos := card_pos.mpr hit
  by_cases member : u ∈ available adj y
  · rw [card_erase_of_mem member] at pack
    simp only [ite_eq_left member]
    omega
  · rw [erase_eq_of_notMem member] at pack
    simp only [ite_eq_right member]
    omega

theorem exists_max_root [Nonempty V] (loops : ∀ v, ¬ adj v v)
    (digon : ∀ u v, adj u v → ¬ adj v u) (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (positive : 0 < d) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d) :
    ∃ y, (∀ v, (inN adj v).card ≤ (inN adj y).card) ∧ d ≤ (inN adj y).card ∧
      3*(inN adj y).card + 5*d + 4 ≤ 3*Fintype.card V := by
  obtain ⟨y,_,largest⟩ := exists_max_image univ (fun v => (inN adj v).card) univ_nonempty
  refine ⟨y,fun v => largest v (mem_univ v),?_,indegree_order_budget loops digon triangle d positive regular small y⟩
  by_contra! less
  have strict := sum_lt_sum_of_nonempty univ_nonempty (fun v hv =>
    lt_of_le_of_lt (largest v hv) less)
  have same := double_count adj univ univ
  simp only [inter_univ,regular] at same
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.budget
