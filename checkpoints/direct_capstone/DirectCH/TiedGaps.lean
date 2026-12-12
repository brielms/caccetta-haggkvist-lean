import checkpoints.direct_capstone.DirectCH.TiedParents
import checkpoints.direct_capstone.DirectCH.PhiVectorSPN

/-! # The two gaps between nonadjacent interval classes

For labels a,b at distance more than d in either direction, remove
both forward intervals. The remaining labels lie in two disjoint
backward intervals with no arcs between the two pieces.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open Finset
noncomputable section

abbrev Label (d : ℕ) := Fin (3 * d + 1)
variable {d : ℕ}

abbrev step (a b : Label d) := intervalCirculant (3 * d + 1) d a b

def Far (a b : Label d) := a ≠ b ∧ ¬ step a b ∧ ¬ step b a

instance decFar : DecidableRel (@Far d) :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬ step a b ∧ ¬ step b a))

def Gap (a b x : Label d) : Prop :=
  ¬ step a x ∧ ¬ step b x ∧ (x = a ∨ step x a)

def start (a : Label d) := if hd : 0 < d then
  a + (⟨2 * d + 1, by omega⟩ : Label d) else a

private lemma first_offset (hd : 0 < d) (a : Label d) : (start a - a).val = 2 * d + 1 := by
  rw [start, dite_eq_left hd, add_sub_cancel_left]

private lemma forward (a b : Label d) :
    step a b ↔ 1 ≤ (b - a).val ∧ (b - a).val ≤ d := by
  rw [Fin.val_sub, show 3 * d + 1 - a.val + b.val = b.val + (3 * d + 1) - a.val by omega]
  rfl

private lemma change_origin (a b c : Label d) : step b c ↔
    ((b - a).val < (c - a).val ∧ (c - a).val ≤ (b - a).val + d) ∨
      (c - a).val + 2 * d < (b - a).val := by
  rw [forward, ← sub_sub_sub_cancel_right c b a, Fin.val_sub]
  by_cases le : (b - a).val ≤ (c - a).val
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma back (a b : Label d) : step b a ↔ 2 * d < (b - a).val := by
  rw [change_origin a b a, sub_self, Fin.val_zero]
  omega

private lemma same (a b : Label d) : b = a ↔ (b - a).val = 0 := by
  rw [← sub_eq_zero]
  exact Fin.ext_iff

theorem far_iff (a b : Label d) :
    Far a b ↔ d < (b - a).val ∧ (b - a).val ≤ 2 * d := by
  unfold Far
  rw [ne_comm, Ne, same, forward, back]
  omega

theorem free (d : ℕ) : IsQFree (@step d) 3 := by
  intro k lo hi a h
  interval_cases k
  · obtain ⟨b, e, eq⟩ := h
    change b = a at eq
    subst b
    simp [forward] at e
  · obtain ⟨b, e, c, g, eq⟩ := h
    change c = a at eq
    subst c
    rw [forward] at e
    rw [back] at g
    omega
  obtain ⟨b, e, c, g, z, f, eq⟩ := h
  change z = a at eq
  subst z
  rw [forward] at e
  rw [change_origin a] at g
  rw [back] at f
  omega

theorem Far.symm {a b : Label d} (h : Far a b) : Far b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma compare (a b c : Label d) (le : (b - a).val ≤ (c - a).val + d)
    (ge : (c - a).val ≤ (b - a).val + d) : b = c ∨ step b c ∨ step c b := by
  rw [change_origin a b c, change_origin a c b]
  by_cases e : (b - a).val = (c - a).val
  · exact Or.inl (sub_left_inj.mp (Fin.ext e))
  omega

theorem Far.no_parent {a b x : Label d} (h : Far a b) (xa : step x a) (xb : step x b) :
    False := by
  rw [forward] at xa xb
  exact (compare x a b (by omega) (by omega)).elim h.1 (fun e => e.elim h.2.1 h.2.2)

theorem Far.disjoint {a b x : Label d} (h : Far a b) (ax : Far a x) (bx : Far b x) :
    False := by
  rw [far_iff] at h ax
  exact (compare a b x (by omega) (by omega)).elim bx.1 (fun e => e.elim bx.2.1 bx.2.2)

theorem split_gaps {a b x : Label d} (h : Far a b) (ax : ¬step a x) (bx : ¬step b x) :
    Gap a b x ∨ Gap b a x := by
  by_cases A : x = a ∨ step x a
  · exact Or.inl ⟨ax, bx, A⟩
  refine Or.inr ⟨bx, ax, ?_⟩
  by_contra B
  exact h.disjoint ⟨fun e => A (.inl e.symm), ax, fun e => A (.inr e)⟩
    ⟨fun e => B (.inl e.symm), bx, fun e => B (.inr e)⟩

theorem Gap.far {a b x : Label d} (g : Gap a b x) (h : Far a b) : Far b x := by
  refine ⟨?_, g.2.1, ?_⟩
  · intro e
    subst x
    exact g.2.2.elim h.1.symm h.2.2
  intro xb
  rcases g.2.2 with e | xa
  · exact h.2.1 (e ▸ xb)
  exact h.no_parent xa xb

theorem Gap.cross {a b x y : Label d} (g : Gap a b x) (h : Far a b) (u : Gap b a y) :
    Far x y := by
  have miss {c z t l : Label d} (p : Gap c z t) (q : Gap z c l) (far : Far c z) :
      ¬step t l := by
    intro e
    rcases p.2.2 with r | tc
    · exact q.2.1 (r ▸ e)
    exact (q.far far.symm).no_parent tc e
  refine ⟨?_, miss g u h, miss u g h.symm⟩
  intro e
  subst y
  exact g.2.2.elim (u.far h.symm).1.symm (u.far h.symm).2.2

theorem before_start (hd : 0 < d) (a k : Label d) :
    step k (start a) ↔ Far k a := by
  rw [change_origin a, first_offset hd, show Far k a ↔ Far a k from
    ⟨Far.symm, Far.symm⟩, far_iff]
  omega

theorem before_twice (hd : 0 < d) (a k : Label d) :
    step k (start (start a)) ↔ step a k := by
  rw [before_start hd, far_iff, forward]
  rw [show start a - k = start a - a - (k - a) from
    (sub_sub_sub_cancel_right _ _ _).symm, Fin.val_sub, first_offset hd]
  by_cases h : (k - a).val ≤ 2 * d + 1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem three_starts (hd : 0 < d) (a : Label d) :
    start (start (start a)) = a + 1 := by
  have val : (1 : Label d).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  simp only [start, hd, ↓reduceDIte, add_assoc]
  congr 1
  rw [Fin.ext_iff, Fin.val_add, Fin.val_add, val]
  dsimp only
  have inner : (2 * d + 1 + (2 * d + 1)) % (3 * d + 1) = d + 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [inner, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem unique_end (hd : 0 < d) {a b : Label d} (e : a = b ∨ step a b)
    (h : start a = b ∨ step (start a) b) : a = b := by
  rcases e with e | e
  · exact e
  rw [forward] at e
  rw [same, change_origin a, first_offset hd] at h
  rcases h with h | h
  · have eq : start a = b := (same b _).mpr h
    have off := first_offset hd a
    rw [eq] at off
    omega
  omega

theorem start_step (hd : 0 < d) (a : Label d) : step (start a) a := by
  rw [back, first_offset hd]
  omega

theorem Far.to_start {a b : Label d} (h : Far a b) : step b (start a) := by
  rw [far_iff] at h
  rw [change_origin a, first_offset (by omega)]
  omega

theorem to_next (hd : 0 < d) {a x : Label d} (h : x = a ∨ step x a)
    (ne : x ≠ start a) : step x (a + 1) := by
  have one : ((1 : Label d)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have no : (x - a).val ≠ 2 * d + 1 := by
    intro eq
    apply ne
    exact sub_left_inj.mp (Fin.ext (eq.trans (first_offset hd a).symm))
  rw [same, back] at h
  rw [change_origin a, add_sub_cancel_left, one]
  omega

theorem Gap.to_next {a b x : Label d} (g : Gap a b x) (h : Far a b) :
    step x (a + 1) := by
  have hd := (far_iff _ _).mp h
  exact Interval.to_next (by omega) g.2.2 fun e => g.2.1 (e.symm ▸ h.to_start)

/-- A nonempty clique is contained in a closed backward interval. -/
theorem clique_end {U : Finset (Label d)} (ne : U.Nonempty) (cl : Clique step U) :
    ∃ b ∈ U, ∀ x ∈ U, x = b ∨ step x b := by
  obtain ⟨b, hb, top⟩ := exists_max_image U (fun k => (parents step U k).card) ne
  refine ⟨b, hb, fun x hx => or_iff_not_imp_left.mpr fun e => ?_⟩
  rcases cl hx hb e with g | h
  · exact g
  have sub : parents step U b ⊂ parents step U x := by
    refine ⟨fun y hy => mem_parents.mpr ⟨(mem_parents.mp hy).1, ?_⟩, fun rev => ?_⟩
    · have yb := (mem_parents.mp hy).2
      exact (cl (mem_parents.mp hy).1 hx (fun eq => asym (free d) h (eq ▸ yb))).resolve_right
        (isQFree_no_tri le_rfl (free d) yb h)
    exact no_self (free d) _ (mem_parents.mp (rev (mem_parents.mpr ⟨hb, h⟩))).2
  exact ((card_lt_card sub).not_ge (top x hx)).elim

theorem gap_clique {a b : Label d} {U : Finset (Label d)}
    (sub : ∀ x ∈ U, Gap a b x) : Clique step U := by
  intro x hx y hy ne
  have h := (sub x hx).2.2
  have k := (sub y hy).2.2
  rw [same, back] at h k
  rcases h with h | h
  · right
    rcases k with k | k
    · exact (ne ((same _ _).mpr h |>.trans ((same _ _).mpr k).symm)).elim
    exact ((same _ _).mpr h).symm ▸ (back a y).mpr k
  rcases k with k | k
  · exact Or.inl (((same _ _).mpr k).symm ▸ (back a x).mpr h)
  exact (compare a x y (by omega) (by omega)).resolve_left ne

end
end LeanCH.DirectCapstone.TiedNeighborhoods.Interval
