import checkpoints.direct_capstone.DirectCH.CycleEquality

/-! # Equality in the directed two-cycle count -/
set_option autoImplicit false

namespace LeanCH.DirectCapstone.CycleContacts
open Finset
noncomputable section
namespace Pattern
variable {q : ℕ} {P : Pattern q} {p i j : Fin (q + 1)}

/-- The analogous contact constraints on incoming neighborhoods. -/
structure Incoming (P : Pattern q) : Prop where
  inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j
  inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i

lemma Incoming.active (h : P.Incoming) (i) (e : ∃ j, P.L i j) : ∃ k, P.M k i := by
  obtain ⟨j, hj⟩ := e
  obtain ⟨k, hk, _⟩ := h.inL i j hj
  exact ⟨k, hk⟩

lemma Incoming.flip (h : P.Incoming) : P.flip.Incoming := ⟨h.inM, h.inL⟩

lemma Incoming.shift (h : P.Incoming) (a b) : (P.shift a b).Incoming := by
  constructor
  · intro i j e
    obtain ⟨k, hk, ne⟩ := h.inL _ _ e
    exact ⟨k - b, by simpa [Pattern.shift] using hk, fun he => ne (by rw [← he, add_sub_cancel])⟩
  · intro j i e
    obtain ⟨k, hk, ne⟩ := h.inM _ _ e
    exact ⟨k - a, by simpa [Pattern.shift] using hk, fun he => ne (by rw [← he, add_sub_cancel])⟩

/-- Transpose both incidence tables and reverse the cyclic order. -/
def mirror (P : Pattern q) (h : P.Incoming) : Pattern q where
  L i j := P.L (-j) (-i)
  M j i := P.M (-i) (-j)
  sep := by
    intro i j k l a b ne
    have e := P.flip.sep b a (by simpa only [ne_eq, neg_inj] using (Ne.symm ne))
    rw [neg_sub_neg, neg_sub_neg] at e
    exact e
  left := by
    intro i j e
    obtain ⟨k, hk, ne⟩ := h.inL _ _ e
    exact ⟨-k, by simpa using hk, fun eq => ne (by rw [← eq, neg_neg])⟩
  right := by
    intro i j e
    obtain ⟨k, hk, ne⟩ := h.inM _ _ e
    exact ⟨-k, by simpa using hk, fun eq => ne (by rw [← eq, neg_neg])⟩

lemma Incoming.mirror (h : P.Incoming) : (P.mirror h).Incoming := by
  constructor
  · intro i j e
    obtain ⟨k, hk, ne⟩ := P.left e
    exact ⟨-k, by simpa [Pattern.mirror] using hk, fun eq => ne (by rw [← eq, neg_neg])⟩
  · intro j i e
    obtain ⟨k, hk, ne⟩ := P.right e
    exact ⟨-k, by simpa [Pattern.mirror] using hk, fun eq => ne (by rw [← eq, neg_neg])⟩

def count (D : Fin (q + 1) → Fin (q + 1) → Prop) [DecidableRel D] : ℕ :=
  ∑ i, (univ.filter (D i)).card

lemma count_shift (D : Fin (q + 1) → Fin (q + 1) → Prop) [DecidableRel D]
    (a b : Fin (q + 1)) [DecidableRel (fun i j => D (a + i) (b + j))] :
    count (fun i j => D (a + i) (b + j)) = count D := by
  simp only [count, card_filter]
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro i
  exact Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun j => by by_cases h : D (a + i) (b + j) <;> simp [h])

lemma count_mirror (D : Fin (q + 1) → Fin (q + 1) → Prop) [DecidableRel D]
    [DecidableRel (fun i j => D (-j) (-i))] :
    count (fun i j => D (-j) (-i)) = count D := by
  simp only [count, card_filter]
  rw [sum_comm]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro i
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by simp)

/-- Choose the full row at equality and rotate its anchor to the origin. -/
theorem anchor_at_zero [DecidableRel P.L] (hq : 3 ≤ q)
    (h : P.Incoming) (e : count P.L = q + 2) :
    ∃ a b p, (P.shift a b).Full 0 0 p ∧
      ∀ i, p.val < i.val → ¬ ∃ j, (P.shift a b).L i j := by
  obtain ⟨⟨a, b, p, full, prev⟩, _⟩ := (P.ledger hq h.active).2 e
  have f := full.shift a b
  rw [sub_self, sub_self] at f
  refine ⟨a, b, p - a, f, ?_⟩
  intro i hi
  rintro ⟨j, hj⟩
  have zp : p - a ≠ 0 := sub_ne_zero.mpr (Ne.symm full.2.1)
  have h0 := Fin.val_zero (n := q + 1)
  have zi : i ≠ 0 := by omega
  have ne : a ≠ a + i := by simpa using zi
  have le := prev (a + i) ⟨b + j, hj⟩ ne
  rw [show a - p = 0 - (p - a) by abel, show a - (a + i) = 0 - i by abel,
    dist 0 (p - a), dist 0 i] at le
  split_ifs at le <;> omega

/-- Normal form when every row and every column is represented and
there are q + 2 contacts from the first cycle to the second. -/
private theorem full_layout [DecidableRel P.L] (hq : 4 ≤ q) (h : P.Full 0 0 p)
    (inc : P.Incoming) (last : p.val = q)
    (all : ∀ i, ∃ j, P.L i j) (cols : ∀ j, ∃ i, P.L i j) :
    (∀ i j, P.L i j → i.val = 0 ∨ (i.val = 1 ∧ j.val ≤ 2) ∨ (1 ≤ j.val ∧ j.val ≤ i.val)) ∧
    (∀ i j k, i ≠ 0 → P.L i j → P.L i k → j = k) ∧
    (∀ j : Fin (q + 1), q ≤ j.val + 1 → P.L j j) := by
  have h3 : 3 ≤ q := by omega
  have z := Fin.val_zero (n := q + 1)
  have o := unit h3
  have back := P.consecutive h3 h.first (h.second h3)
  rw [zero_add] at back
  have tri (i j) (e : P.L i j) :
      i.val = 0 ∨ (i.val = 1 ∧ j.val ≤ 2) ∨ (1 ≤ j.val ∧ j.val ≤ i.val) := by
    by_cases hi : i.val = 0
    · exact Or.inl hi
    by_cases hi' : i.val = 1
    · have := P.sep e h.1 (by omega)
      rw [dist, dist] at this
      split_ifs at this <;> omega
    have := P.sep e back (by omega)
    rw [dist, dist] at this
    split_ifs at this <;> omega
  have single (i j k) (ne : i ≠ 0) (e : P.L i j) (e' : P.L i k) : j = k := by
    classical
    let u : Fin (q + 1) := ⟨i.val - 1, by omega⟩
    have hu : u.val = i.val - 1 := rfl
    obtain ⟨v, hv⟩ := inc.active _ (all u)
    have cap := P.row_cap hv (by omega : i ≠ u)
    have miss : ¬ P.Full i v u := fun full => ne (P.full_unique h3 full h)
    rw [ite_eq_right miss, dist] at cap
    have le := le_trans cap (show _ ≤ 1 by split <;> omega)
    exact card_le_one.mp le j (mem_filter.mpr ⟨mem_univ _, e⟩) k (mem_filter.mpr ⟨mem_univ _, e'⟩)
  have top (i j) (hj : q ≤ j.val + 1) (e : P.L i j) : j.val ≤ i.val := by
    have h0 : i ≠ 0 := by
      intro he; subst i
      have := P.sep e h.1 h.2.1
      rw [dist, dist] at this
      split_ifs at this <;> omega
    have := tri i j e
    omega
  obtain ⟨u, hu⟩ := cols p
  have up := top u p (by omega) hu
  have eq : u = p := by omega
  subst u
  refine ⟨tri, single, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ := cols j
  have lower := top v j hj hv
  by_cases e : v = p
  · subst v
    have je := single p j p (by omega) hv hu
    rwa [je]
  have same : v = j := by omega
  rwa [same] at hv

/-- Once every position is active on both sides, a full row on one
side precludes any two contacts from the same tail on the other. -/
theorem opposite_single [DecidableRel P.L] (hq : 4 ≤ q) (h : P.Full 0 0 p)
    (inc : P.Incoming) (last : p.val = q)
    (all : ∀ i, ∃ j, P.L i j) (cols : ∀ j, ∃ i, P.L i j)
    (v i j : Fin (q + 1)) (hi : P.M v i) (hj : P.M v j) : i = j := by
  obtain ⟨tri, single, top⟩ := full_layout hq h inc last all cols
  have h3 : 3 ≤ q := by omega
  have z := Fin.val_zero (n := q + 1)
  have o := unit h3
  let a : Fin (q + 1) := ⟨2, by omega⟩
  have va : a.val = 2 := rfl
  have one : P.L 0 1 := by simpa using h.second h3
  have b1 := P.consecutive h3 h.first (h.second h3)
  rw [zero_add] at b1
  by_contra ne
  obtain ⟨u, uv⟩ : ∃ u : Fin (q + 1), u + 1 = v := ⟨v - 1, sub_add_cancel _ _⟩
  have vu := next_val h3 u
  rw [uv] at vu
  obtain ⟨w, hw⟩ := cols u
  have two (x) (e : P.M v x) : x = w ∨ x = w + 1 := by
    have d := P.flip.sep e hw (by split at vu <;> omega)
    have he : (v - u).val = 1 := by rw [← uv, add_sub_cancel_left, o]
    rw [he] at d
    rw [dist] at d
    have := next_val h3 w
    split_ifs at d this <;> omega
  have both : P.M v w ∧ P.M v (w + 1) := by
    rcases two i hi with h1 | h1 <;> rcases two j hj with h2 | h2 <;> grind
  have follow : P.L (w + 1) (v + 1) := P.flip.consecutive h3 both.1 both.2
  by_cases v0 : v = 0
  · clear uv; subst v
    have up : u = p := by split at vu <;> omega
    have wp : w = p := by
      subst u
      by_cases h0 : w = 0
      · subst w
        have e := P.sep hw h.1 h.2.1
        rw [dist, dist] at e
        split_ifs at e <;> omega
      have := tri w p hw
      omega
    have back : P.M 0 0 := by
      have he : w + 1 = 0 := by have ve := next_val h3 w; split at ve <;> omega
      exact he ▸ both.2
    obtain ⟨x, hx, xn⟩ := inc.inM _ _ back
    have x1 : x = 1 := by have := tri x 0 hx; omega
    subst x
    obtain ⟨t, ht, tn⟩ := inc.inL _ _ h.first
    have e := P.sep hx ht (by omega)
    rw [dist, dist] at e
    have htq : t.val = q := by split_ifs at e <;> omega
    let y : Fin (q + 1) := ⟨q - 1, by omega⟩
    have vy : y.val = q - 1 := rfl
    have c := P.flip.sep ht (top y (by omega)) (by omega)
    rw [dist, dist] at c
    split_ifs at c <;> omega
  by_cases v1 : v = 1
  · clear uv; subst v
    have u0 : u = 0 := by split at vu <;> omega
    have wp : w = 0 := by
      have lo := P.flip.sep both.1 h.first (by omega)
      have ln := P.flip.sep both.2 h.first (by omega)
      rw [dist, dist] at lo ln
      have st := next_val h3 w
      split_ifs at lo ln st <;> omega
    subst w
    rw [zero_add] at follow
    obtain ⟨t, ht, tn⟩ := inc.inL _ _ one
    have e := P.sep follow ht (by omega)
    rw [dist, dist, next_val h3] at e
    have et : t = a := by split_ifs at e <;> omega
    subst t
    obtain ⟨x, hx, xn⟩ := inc.inM _ _ both.1
    have le := P.sep hx ht xn
    rw [dist, dist] at le
    have xq : x.val = q := by split_ifs at le <;> omega
    have eq := single x _ _ xn hx (top x (by omega))
    omega
  have high (x) (e : P.M v x) : x.val < v.val := by
    have := P.flip.sep e one v1
    rw [dist, dist] at this
    split_ifs at this <;> omega
  have l₀ := high w both.1
  have l₁ := high (w + 1) both.2
  have wn := next_val h3 w
  have vn := next_val h3 v
  have le := tri (w + 1) (v + 1) follow
  have eq : w = 0 := by split_ifs at wn vn <;> omega
  subst w
  have t := P.sep hw h.1 h.2.1
  rw [sub_zero, dist] at t
  have lt : u.val ≤ 1 := by split at t <;> omega
  split_ifs at vu vn wn <;> omega

/-- Every row is active at equality if the other side has at least
q+1 contacts. The rotation in the proof is undone in the conclusion. -/
theorem all_rows [DecidableRel P.L] [DecidableRel P.M] (hq : 5 ≤ q) (inc : P.Incoming)
    (total : count P.L = q + 2) (many : q + 1 ≤ count P.M) :
    ∀ i, ∃ j, P.L i j := by
  classical
  have h3 : 3 ≤ q := by omega
  obtain ⟨a, b, r, full, last⟩ := anchor_at_zero h3 inc total
  let Q := P.shift a b
  let _ : DecidableRel (P.shift a b).L := fun i j => inferInstanceAs (Decidable (P.L (a + i) (b + j)))
  let _ : DecidableRel (P.shift a b).M := fun i j => inferInstanceAs (Decidable (P.M (b + i) (a + j)))
  have hQ : Q.Incoming := inc.shift a b
  have size : count Q.L = q + 2 := (count_shift P.L a b).trans total
  have size' : q + 1 ≤ count Q.M := many.trans_eq (count_shift P.M b a).symm
  have tight : Q.TightRows := Q.preceding h3 hQ.active size ⟨0, full.first⟩
  intro i
  obtain ⟨j, hj⟩ := all_active hq full last tight hQ.inL hQ.inM size' (i - a)
  exact ⟨b + j, by simpa [Q, shift] using hj⟩

/-- At directed equality the reverse incidence table has exactly one
contact at every tail, with no empty row in either direction. -/
theorem directed_equality [DecidableRel P.L] [DecidableRel P.M]
    (hq : 5 ≤ q) (inc : P.Incoming)
    (total : count P.L = q + 2) (many : q + 1 ≤ count P.M) :
    count P.M = q + 1 ∧ (∀ i, ∃ j, P.L i j) ∧ (∀ j, ∃ i, P.M j i) := by
  classical
  have h3 : 3 ≤ q := by omega
  have all := all_rows hq inc total many
  have cols (j) : ∃ i, P.L i j := by
    let _ : DecidableRel (P.mirror inc).L := fun i j => inferInstanceAs (Decidable (P.L (-j) (-i)))
    let _ : DecidableRel (P.mirror inc).M := fun i j => inferInstanceAs (Decidable (P.M (-j) (-i)))
    have a : count (P.mirror inc).L = q + 2 := (count_mirror P.L).trans total
    have b : q + 1 ≤ count (P.mirror inc).M := many.trans_eq (count_mirror P.M).symm
    obtain ⟨k, hk⟩ := all_rows hq inc.mirror a b (-j)
    exact ⟨-k, by simpa [mirror] using hk⟩
  have other (j) : ∃ i, P.M j i := by
    obtain ⟨k, hk⟩ := cols j
    obtain ⟨i, hi, _⟩ := P.left hk
    exact ⟨i, hi⟩
  refine ⟨le_antisymm ?_ many, all, other⟩
  obtain ⟨a, b, r, full, last⟩ := anchor_at_zero h3 inc total
  let Q := P.shift a b
  let _ : DecidableRel (P.shift a b).L := fun i j => inferInstanceAs (Decidable (P.L (a + i) (b + j)))
  let _ : DecidableRel (P.shift a b).M := fun i j => inferInstanceAs (Decidable (P.M (b + i) (a + j)))
  have he : Q.Incoming := inc.shift a b
  have allQ (i) : ∃ j, Q.L i j := by
    obtain ⟨j, hj⟩ := all (a + i)
    exact ⟨j - b, by simpa [Q, shift] using hj⟩
  have colsQ (j) : ∃ i, Q.L i j := by
    obtain ⟨i, hi⟩ := cols (b + j)
    exact ⟨i - a, by simpa [Q, shift] using hi⟩
  have rtop : r.val = q := by
    have heq : (Fin.last q).val = q := rfl
    by_contra ne
    exact last (Fin.last q) (by omega) (allQ _)
  have cap (j) : (univ.filter (Q.M j)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact opposite_single (by omega) full he rtop allQ colsQ j x y
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have size : count Q.M = count P.M := count_shift P.M b a
  rw [← size]
  simpa [count] using sum_le_sum (s := univ) (fun j _ => cap j)

/-- At most 2q+3 cross-arcs in both directions together. If all
2q+3 occur there is no inactive tail on either side. -/
theorem combined_count [DecidableRel P.L] [DecidableRel P.M] (hq : 5 ≤ q)
    (inc : P.Incoming) :
    count P.L + count P.M ≤ 2 * q + 3 ∧
    (2 * q + 3 ≤ count P.L + count P.M →
      (∀ i, ∃ j, P.L i j) ∧ (∀ j, ∃ i, P.M j i)) := by
  classical
  have h3 : 3 ≤ q := by omega
  let _ : DecidableRel P.flip.L := inferInstanceAs (DecidableRel P.M)
  let _ : DecidableRel P.flip.M := inferInstanceAs (DecidableRel P.L)
  have left : count P.L ≤ q + 2 := P.cross_count h3 inc.active
  have right : count P.M ≤ q + 2 := P.flip.cross_count h3 inc.flip.active
  by_cases low : count P.L + count P.M < 2 * q + 3
  · exact ⟨low.le, by omega⟩
  by_cases e : count P.L = q + 2
  · obtain ⟨h, a, b⟩ := directed_equality hq inc e (by omega)
    exact ⟨by omega, fun _ => ⟨a, b⟩⟩
  have a : count P.flip.L = q + 2 := by change count P.M = _; omega
  have b : q + 1 ≤ count P.flip.M := by change _ ≤ count P.L; omega
  obtain ⟨h, a', b'⟩ := directed_equality hq inc.flip a b
  change count P.L = q + 1 at h
  exact ⟨by omega, fun _ => ⟨b', a'⟩⟩

end Pattern
end
end LeanCH.DirectCapstone.CycleContacts
