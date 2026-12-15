import checkpoints.direct_capstone.DirectCH.GroupExits
import checkpoints.direct_capstone.DirectCH.WindowExit

/-! # Choosing a terminal class at each vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace GroupExits
open UnitLoads PathPrune
variable {V I : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {c : V → I} {w : V → ℝ}
    {R : I → I → Prop}

/-- The classes need only form an oriented graph. Directed triangles
are allowed in R, even when every class on one is used. -/
structure Layout (D : V → V → Prop) (c : V → I) (R : I → I → Prop) : Prop where
  asymm : ∀ {a b}, R a b → ¬ R b a
  across : ∀ i j, D i j → c j ≠ c i → R (c i) (c j)
  last : ∀ i, ∃ y, (i = y ∨ D i y) ∧ ∀ k, D i k → ¬ R (c y) (c k)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableRel D] in
private theorem from_class (h : Layout D c R) {i j : V} (a : i = j ∨ D i j) :
    ¬ R (c j) (c i) := by
  intro g
  have ne : c j ≠ c i := fun eq => h.asymm g (by rw [eq] at g ⊢; exact g)
  rcases a with eq | b
  · exact ne (congrArg c eq.symm)
  exact h.asymm g (h.across i j b ne)

omit [DecidableEq V] in
theorem Layout.at_rows (h : Layout D c R) (hf : IsQFree D 3) (f : V → V)
    (hit : ∀ i, i = f i ∨ D i (f i)) (stop : ∀ i k, D i k → ¬ R (c (f i)) (c k)) :
    Plan D c (c ∘ f) (fun i => outer D c (f i)) := by
  have after (i k : V) (hk : k ∈ outer D c (f i)) : R (c (f i)) (c k) :=
    h.across _ _ (mem_outN.mp (mem_filter.mp hk).1) (mem_filter.mp hk).2
  constructor
  · intro i k hk
    have g := after i k hk
    refine ⟨fun eq => from_class h (hit i) (eq ▸ g), fun a => stop i k a g, ?_, ?_⟩
    · have edge := mem_outN.mp (mem_filter.mp hk).1
      rcases hit i with eq | link
      · exact isQFree_asym (by decide : 2 ≤ 3) hf (eq.symm ▸ edge)
      exact isQFree_no_tri le_rfl hf link edge
    · change c (f k) ≠ c (f i)
      intro eq
      exact from_class h (hit k) (eq.symm ▸ g)
  · intro i j hj k edge _
    obtain ⟨hj,eq⟩ := mem_filter.mp hj
    change c (f j) = c (f i) at eq
    obtain ⟨link,diff⟩ := mem_filter.mp hj
    have r := h.across i j (mem_outN.mp link) diff
    refine ⟨?_,fun hk => stop j k edge (eq.symm ▸ after i k hk)⟩
    intro same
    exact h.asymm r (same ▸ h.across j k edge (by rw [same]; exact Ne.symm diff))

omit [DecidableEq V] in
theorem Layout.plan (h : Layout D c R) (hf : IsQFree D 3) :
    ∃ f : V → V, Plan D c (c ∘ f) (fun i => outer D c (f i)) := by
  choose f hit stop using h.last
  exact ⟨f,h.at_rows hf f hit stop⟩

/-- Arbitrarily many ordered classes within each of three banks.
All cross-bank arrows go to the next bank. -/
def turns (bank : I → Fin 3) (level : I → ℕ) (a b : I) : Prop :=
  (bank b = bank a ∧ level a < level b) ∨ bank b = bank a + 1

omit [DecidableEq V] [DecidableEq I] in
theorem three (bank : I → Fin 3) (level : I → ℕ)
    (moves : ∀ i j, D i j → c j ≠ c i → turns bank level (c i) (c j)) :
    Layout D c (turns bank level) := by
  classical
  have turn : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 1 + 1 ≠ a := by decide
  have colors (i k) (ik : D i k) : bank (c k) = bank (c i) ∨ bank (c k) = bank (c i) + 1 := by
    by_cases eq : c k = c i
    · exact .inl (congrArg bank eq)
    exact (moves i k ik eq).imp_left And.left
  refine ⟨?_,moves,?_⟩
  · intro a b ab ba
    rcases ab with ⟨u,v⟩ | u <;> rcases ba with ⟨s,t⟩ | s
    · exact v.not_ge t.le
    · exact (turn _).1 (s.symm.trans u.symm)
    · exact (turn _).1 (u.symm.trans s.symm)
    rw [u] at s
    exact (turn _).2 s.symm
  intro i
  let S := (outN D i).filter (fun j => bank (c j) = bank (c i) + 1)
  by_cases ne : S.Nonempty
  · obtain ⟨y,hy,mx⟩ := exists_max_image S (fun j => level (c j)) ne
    obtain ⟨hy,col⟩ := mem_filter.mp hy
    refine ⟨y,Or.inr (mem_outN.mp hy),?_⟩
    intro k hk arc
    rcases arc with ⟨same,lt⟩ | nxt
    · exact lt.not_ge (mx k (mem_filter.mpr ⟨mem_outN.mpr hk,same.trans col⟩))
    rw [col] at nxt
    rcases colors i k hk with a | a
    · exact (turn _).2 (nxt.symm.trans a)
    exact (turn _).1 (nxt.symm.trans a)
  have same (k) (hk : D i k) : bank (c k) = bank (c i) :=
    (colors i k hk).resolve_right fun r => ne ⟨k,mem_filter.mpr ⟨mem_outN.mpr hk,r⟩⟩
  obtain ⟨y,hy,mx⟩ := exists_max_image (insert i (outN D i)) (fun j => level (c j))
    (insert_nonempty _ _)
  have hit : i = y ∨ D i y := (mem_insert.mp hy).imp Eq.symm mem_outN.mp
  have col : bank (c y) = bank (c i) := hit.elim
    (fun eq => congrArg (fun j => bank (c j)) eq.symm) (same _)
  refine ⟨y,hit,?_⟩
  intro k hk arc
  rcases arc with ⟨_,lt⟩ | nxt
  · exact lt.not_ge (mx k (mem_insert_of_mem (mem_outN.mpr hk)))
  rw [col] at nxt
  exact (turn _).1 (nxt.symm.trans (same k hk))

variable [Fintype I]

theorem Layout.weighted [Nonempty V] (h : Layout D c R) (hf : IsQFree D 3)
    (nw : ∀ i, 0 ≤ w i) (small : ∀ i, inner D c w i ≤ mass w c (c i)) :
    ∃ i, w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨f,plan⟩ := h.plan hf
  exact plan.of_small hf nw f small (fun _ => rfl) (fun _ => Subset.rfl)

/-- The local size check for the counting measure. -/
def InternalBound (D : V → V → Prop) [DecidableRel D] (c : V → I) : Prop :=
  ∀ i, 1 + 3 * ((outN D i).filter (fun j => c j = c i)).card ≤
    (univ.filter (fun j => c j = c i)).card

theorem Layout.count [Nonempty V] (h : Layout D c R) (hf : IsQFree D 3)
    (small : InternalBound D c) :
    ∃ i, 1 + 3 * (outN D i).card ≤ Fintype.card V := by
  have bound (i : V) : inner D c 1 i ≤ mass 1 c (c i) := by
    unfold mass inner
    rw [← sum_filter]
    simp only [Pi.one_apply, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast small i
  obtain ⟨i,le⟩ := h.weighted hf (fun _ => zero_le_one) bound
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at le
  exact ⟨i,by exact_mod_cast le⟩

theorem Plan.threshold {p : V → I} {e : V → Finset V}
    (h : Plan D c p e) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i)
    (f : V → V) {t : ℝ} (low : ∀ i, t ≤ excess D w i) :
    6 * (∑ i, w i) * t ≤ ∑ i, w i * bill D w c p e f i := by
  have floor : Floor D w c p f (fun _ => t) :=
    fun i => ⟨low i,low _,fun j _ => low j⟩
  have gain : (∑ i, w i) * (18 * t) ≤ ∑ i, w i * (8 * excess D w i + 10 * t) := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith only [low i]) (nw i)
  linarith only [gain,h.discount hf nw floor]

/-- The partition, the price assignment, and every choice of external
targets and comparison rows may depend on the weights. -/
def GroupPaid (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ (m : ℕ) (c p : V → Fin m) (e : V → Finset V) (f : V → V),
    Plan D c p e ∧ (∑ i, w i * bill D w c p e f i) < 6 * ∑ i, w i

theorem GroupPaid.excludes [Nonempty V] (t : GroupPaid D (forward D)) (F : ShiftFirst D 3) :
    False := by
  obtain ⟨_,_,_,_,f,plan,ok⟩ := t
  have low (i) : 1 ≤ excess D (forward D) i := by
    unfold excess
    linarith only [(forward_exact F i).2]
  have le := plan.threshold F.free (fun i => (forward_exact F i).1.le) f low
  linarith only [le,ok]

end GroupExits

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift.GroupExits UnitLoads PathPrune TiedNeighborhoods

/-- A positive total charge can suffice. In the equality case n = 3r
the cutoff is 6n, strictly. -/
theorem literal_CH3_of_group_charge {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {I : Type} [Fintype I] [DecidableEq I] {c p : Fin n → I} {e : Fin n → Finset (Fin n)}
    (plan : Plan (chAdj G n) c p e) (f : Fin n → Fin n)
    (ok : (∑ i, bill (chAdj G n) 1 c p e f i) < 6 * n * (1 + 3 * (r : ℝ) - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  have low (i : Fin n) : 1 + 3 * (r : ℝ) - n ≤ SquareLift.GroupExits.excess (chAdj G n) 1 i := by
    simp only [SquareLift.GroupExits.excess, Pi.one_apply, sum_const, nsmul_eq_mul,
      mul_one, card_univ, Fintype.card_fin]
    have ri : (r : ℝ) ≤ ((outN (chAdj G n) i).card : ℝ) := by exact_mod_cast rows i
    linarith only [ri]
  have le := plan.threshold hf (fun _ => zero_le_one) f low
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, card_univ,
    Fintype.card_fin] at le
  exact ok.not_ge le

/-- Literal CH at cutoff three for a graph admitting a layout with
small internal rows. The layout can use the original labels. -/
theorem literal_CH3_of_terminal_classes {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {I : Type} [Fintype I] [DecidableEq I] {c : Fin n → I} {R : I → I → Prop}
    (layout : Layout (chAdj G n) c R) (small : InternalBound (chAdj G n) c) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,le⟩ := layout.count hf small
  rw [Fintype.card_fin] at le
  have := rows i
  omega

/-- The open alternative is needed only at the two inverse weights
and only if the smaller quotient and circular reductions both fail. -/
theorem literal_CH3_of_group_or_lift
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 → Prime D →
      SquareLift.Donor.Ready D → SquareLift.Donor.Ready (revAdj D) →
      (¬ SquareLift.Window.Reduction D (forward D)) →
      (¬ SquareLift.Window.Reduction (revAdj D) (forward (revAdj D))) →
      GroupPaid D (forward D) ∨ GroupPaid (revAdj D) (forward (revAdj D)) ∨
        SquareLift.Donor.Lift D ∨ SquareLift.Donor.Lift (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_window_or_lift
  intro m hm D _ F sat pri a b r s
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases rule m hm D F sat pri a b r s with t | u | done
  · exact (t.excludes F).elim
  · exact (u.excludes F.reverse).elim
  exact done

end LeanCH.DirectCapstone
