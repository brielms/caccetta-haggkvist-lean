import checkpoints.compromise_generic_20261201.cg_RootColours

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def farSide (y : V) := neutral adj y ∪ inN adj y
variable {adj}

theorem neutral_heads (y : V) (none : mark adj y true = ∅) {a : V} (ha : a ∈ neutral adj y) :
    outN adj a ⊆ farSide adj y := by
  intro x hx
  have noRows : x ∉ outN adj y := by
    intro row
    have marked : a ∈ mark adj y true := mem_filter.mpr ⟨ha,Or.inr ⟨x,mem_inter.mpr ⟨hx,row⟩⟩⟩
    simp [none] at marked
  by_cases par : x ∈ inN adj y
  · exact mem_union_right _ par
  refine mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,par⟩,noRows⟩)
  rintro rfl
  exact (mem_sdiff.mp (mem_sdiff.mp ha).1).2 ((mem_inN _ _ _).mpr ((mem_outN _ _ _).mp hx))

theorem neutral_budget (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y u : V) (none : mark adj y true = ∅) (width : (neutral adj y).card ≤ d)
    (hit : (outN adj u ∩ neutral adj y).Nonempty) :
    3*(inN adj u ∩ farSide adj y).card + 2*(outN adj u ∩ neutral adj y).card +
      (if u ∈ farSide adj y then 4 else 1) + 3*d ≤ 3*((neutral adj y).card+(inN adj y).card) := by
  let Z := neutral adj y
  let P := inN adj y
  have deg (x : V) (hx : x ∈ Z) : d ≤ (outN adj x ∩ farSide adj y).card := by
    rw [inter_eq_left.mpr (neutral_heads y none hx),regular]
  have low (Q : Finset V) (sub : Q ⊆ Z) (live : Q.Nonempty) := small Q live ((card_le_card sub).trans width)
  have pack := row_parent_budget loops digon triangle Z (farSide adj y) subset_union_left d 3 deg low u hit
  have separate : Disjoint Z P := disjoint_left.mpr fun _ hz hp => (mem_sdiff.mp (mem_sdiff.mp hz).1).2 hp
  have size : (farSide adj y).card = Z.card + P.card := card_union_of_disjoint separate
  have pos := card_pos.mpr hit
  change 0 < (outN adj u ∩ Z).card at pos
  change 3*(inN adj u ∩ farSide adj y).card + 2*(outN adj u ∩ Z).card +
    (if u ∈ farSide adj y then 4 else 1) + 3*d ≤ 3*(Z.card+P.card)
  by_cases live : u ∈ farSide adj y
  · rw [card_erase_of_mem live,size] at pack
    rw [ite_eq_left live]; omega
  · rw [erase_eq_of_notMem live,size] at pack
    rw [ite_eq_right live]; omega

theorem row_hits_neutral (loops : ∀ u, ¬ adj u u) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d)
    (y : V) {u : V} (row : u ∈ outN adj y) : (outN adj u ∩ neutral adj y).Nonempty := by
  by_contra! empty
  have incl : outN adj u ⊆ (outN adj y).erase u := by
    intro x hx
    refine mem_erase.mpr ⟨by rintro rfl; exact loops _ ((mem_outN _ _ _).mp hx),?_⟩
    by_contra no
    have nz : x ∈ neutral adj y := mem_sdiff.mpr ⟨row_heads_available digon triangle y row hx,no⟩
    exact notMem_empty x (empty ▸ (mem_inter.mpr ⟨hx,nz⟩ : x ∈ outN adj u ∩ neutral adj y))
  have count := card_le_card incl
  rw [card_erase_of_mem row,regular,regular] at count
  have pos := card_pos.mpr ⟨u,row⟩
  rw [regular] at pos
  omega

theorem row_hits_row (digon : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (reg : ∀ v, (outN adj v).card = d)
    (y : V) {u : V} (row : u ∈ outN adj y) (tight : (neutral adj y).card < d) :
    (outN adj u ∩ outN adj y).Nonempty := by
  by_contra! empty
  have inc : outN adj u ⊆ neutral adj y := by
    intro x hx
    exact mem_sdiff.mpr ⟨row_heads_available digon tri y row hx,fun r =>
      notMem_empty x (empty ▸ (mem_inter.mpr ⟨hx,r⟩ : x ∈ outN adj u ∩ outN adj y))⟩
  have size := card_le_card inc
  rw [reg] at size
  omega

/-- In the absence of a return from a neutral vertex, both tested groups confine
their heads. Adding their budgets cancels the outgoing distribution of every row. -/
theorem row_ceiling (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (reg : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y : V) (none : mark adj y true = ∅) (tight : (neutral adj y).card < d)
    {u : V} (row : u ∈ outN adj y) : 3*(inN adj u).card + 5*d + 2 ≤
      6*(neutral adj y).card + 3*(inN adj y).card := by
  let K := available adj y
  let A := outN adj y
  let Z := neutral adj y
  let F := farSide adj y
  have inside := rows_available digon y row
  have outside : u ∉ F := by
    intro hf
    rcases mem_union.mp hf with hz | hp
    · exact (mem_sdiff.mp hz).2 row
    · exact (mem_sdiff.mp inside).2 hp
  have first := budget loops digon tri d reg small y u (row_hits_row digon tri d reg y row tight)
  have other := neutral_budget loops digon tri d reg small y u none tight.le (row_hits_neutral loops digon tri d reg y row)
  rw [ite_eq_left inside] at first
  rw [ite_eq_right outside] at other
  have union : A ∪ Z = K := by rw [union_comm]; exact sdiff_union_of_subset (rows_available digon y)
  have disj : Disjoint A Z := disjoint_sdiff_self_right
  have out := card_union_of_disjoint (disj.mono
    (inter_subset_right : outN adj u ∩ A ⊆ A) (inter_subset_right : outN adj u ∩ Z ⊆ Z))
  rw [← inter_union_distrib_left,union,inter_eq_left.mpr (row_heads_available digon tri y row),reg] at out
  have cover : (inN adj u).erase y ⊆ (inN adj u ∩ K) ∪ (inN adj u ∩ F) := by
    intro x hx
    obtain ⟨ne,par⟩ := mem_erase.mp hx
    by_cases hp : x ∈ inN adj y
    · exact mem_union_right _ (mem_inter.mpr ⟨par,mem_union_right _ hp⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨par,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,hp⟩⟩)
  have parents := (card_le_card cover).trans (card_union_le _ _)
  have ypar : y ∈ inN adj u := (mem_inN _ _ _).mpr ((mem_outN _ _ _).mp row)
  rw [card_erase_of_mem ypar] at parents
  change 3*(inN adj u ∩ K).card + 2*(outN adj u ∩ A).card + 4 ≤ 3*Z.card at first
  change 3*(inN adj u ∩ F).card + 2*(outN adj u ∩ Z).card + 1 + 3*d ≤ 3*(Z.card+(inN adj y).card) at other
  change 3*(inN adj u).card + 5*d+2 ≤ 6*Z.card + 3*(inN adj y).card
  omega

end CH.CompromiseGeneric.MaxRoot
