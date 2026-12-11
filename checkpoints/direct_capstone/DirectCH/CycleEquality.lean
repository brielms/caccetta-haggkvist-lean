import checkpoints.direct_capstone.DirectCH.CycleContacts

/-! # Equality in the cross-arc count between two shortest cycles

A full row can be rotated so that it starts at column zero. In those
coordinates the remaining rows form a staircase. Missing entries in
each admissible interval are counted against the row lower bounds.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleContacts
namespace Pattern

variable {q : ℕ} {P : Pattern q} {p i j k l : Fin (q + 1)}

/-- Every active nonzero row scores at least its distance from the last
active row. -/
def TightRows (P : Pattern q) [DecidableRel P.L] : Prop :=
  ∀ i : Fin (q + 1), i ≠ 0 → (∃ x, P.L i x) →
    ∃ p : Fin (q + 1), p.val < i.val ∧ (∃ j, P.M j p) ∧
      (∀ k : Fin (q + 1), p.val < k.val → k.val < i.val → ¬ ∃ x, P.L k x) ∧
      i.val - p.val ≤ (univ.filter (P.L i)).card

private lemma anchor (h : P.Full 0 0 p) : p.val + (0 - p).val = q + 1 := by
  have ne := h.2.1
  have hz := Fin.val_zero (n := q + 1)
  rw [dist]
  split <;> omega

private lemma anchored_L (h : P.Full 0 0 p) (hj : j.val ≤ (0 - p).val) : P.L 0 j := by
  simpa using h.2.2 j hj

private lemma anchored_M (hq : 3 ≤ q) (h : P.Full 0 0 p)
    (hj : 1 ≤ j.val) (hd : j.val ≤ (0 - p).val) : P.M j 1 := by
  have hprev : (j - 1).val < j.val := by
    rw [dist, unit hq]; split <;> omega
  have m := P.consecutive hq (anchored_L h (hprev.le.trans hd))
    (show P.L 0 (j - 1 + 1) by rw [sub_add_cancel]; exact anchored_L h hd)
  simpa using m

/-- The full first row forces every later row i ≥ 2 into [d,i],
where d is its predecessor distance. -/
lemma triangle_L (hq : 3 ≤ q) (h : P.Full 0 0 p)
    (hi : 2 ≤ i.val) (e : P.L i j) : (0 - p).val ≤ j.val ∧ j.val ≤ i.val := by
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit hq
  have hd := anchor h
  have m1 := anchored_M hq h (j := 1) (by omega) (by omega)
  have s := P.sep e m1 (by omega)
  rw [dist, dist] at s
  have up : j.val ≤ i.val := by split_ifs at s <;> omega
  refine ⟨?_, up⟩
  by_contra! ht
  have hn := next_val hq j
  have m := anchored_M hq h (j := j + 1) (by split at hn <;> omega) (by split at hn <;> omega)
  have s' := P.sep e m (by omega)
  rw [dist, dist] at s'
  split_ifs at hn s' <;> omega

lemma triangle_M (hq : 3 ≤ q) (h : P.Full 0 0 p) (hi : 2 ≤ i.val)
    (e : P.M j i) : j.val = 0 ∨ (0 - p).val + i.val ≤ j.val := by
  have h0 := Fin.val_zero (n := q + 1)
  by_cases z : j.val = 0
  · exact Or.inl z
  right
  by_cases small : j.val ≤ (0 - p).val
  · have prev : (j - 1).val = j.val - 1 := by rw [dist, unit hq]; split <;> omega
    have s := P.flip.sep e (anchored_L h (j := j - 1) (by omega)) (by omega)
    rw [dist, dist] at s
    split_ifs at s <;> omega
  have s := P.flip.sep e (anchored_L h (j := 0 - p) le_rfl) (by omega)
  rw [dist, dist] at s
  split_ifs at s <;> omega

private lemma no_consecutive (hq : 3 ≤ q) (h : P.Full 0 0 p)
    (hi : 2 ≤ i.val) (hiq : i.val < q) (e : P.L i j) (e' : P.L i (j + 1)) : False := by
  have b := triangle_L hq h hi e
  have b' := triangle_L hq h hi e'
  have t := P.consecutive hq e e'
  have ni := next_val hq i
  have nj := next_val hq j
  have hm := triangle_M hq h (i := i + 1) (by split at ni <;> omega) t
  have hd := anchor h
  split_ifs at ni nj <;> omega

/-- Sending a row into a natural interval of the same size fills the
whole interval. -/
private lemma filled [DecidableRel P.L] {lo up : ℕ}
    (comp : ∀ j, P.L i j → lo ≤ j.val ∧ j.val ≤ up)
    (n : up + 1 - lo ≤ (univ.filter (P.L i)).card) :
    ∀ j, lo ≤ j.val → j.val ≤ up → P.L i j := by
  let S := (univ.filter (P.L i)).image Fin.val
  have sub : S ⊆ Icc lo up := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr (comp j (mem_filter.mp hj).2)
  have eq : S = Icc lo up := by
    apply eq_of_subset_of_card_le sub
    rw [Nat.card_Icc, show S.card = _ from card_image_of_injective _ Fin.val_injective]
    exact n
  intro j hj hj'
  have mem : j.val ∈ S := eq.symm ▸ mem_Icc.mpr ⟨hj, hj'⟩
  obtain ⟨u, hu, he⟩ := mem_image.mp mem
  exact (Fin.ext he : u = j) ▸ (mem_filter.mp hu).2

private lemma no_wrap [DecidableRel P.L] (hq : 3 ≤ q) (h : P.Full 0 0 p)
    {r : Fin (q + 1)} (hi : 2 ≤ i.val) (hiq : i.val < q) (hr : r.val < i.val)
    (m : P.M j r) (size : i.val - r.val ≤ (univ.filter (P.L i)).card) :
    j.val + (i.val - r.val) ≤ q := by
  by_contra! wrap
  let S := univ.filter (P.L i)
  let T := S.image (fun z => (z - j).val)
  let n := i.val - r.val
  have ht : T.card = S.card := card_image_of_injOn (by
    intro a _ b _ he
    have e : a - j = b - j := Fin.ext he
    simpa using congrArg (fun x => x + j) e)
  have sub : T ⊆ range (n + 1) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have u := P.sep (mem_filter.mp hz).2 m (by omega)
    rw [dist i r] at u
    exact mem_range.mpr (by unfold n; split at u <;> omega)
  have miss (a : ℕ) (ha : q - j.val ≤ a) (hb : a ≤ q + 1 - j.val) : a ∉ T := by
    intro hmem
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hmem
    have bounds := triangle_L hq h hi (mem_filter.mp hz).2
    have hb' := anchor h
    rw [dist] at ha hb
    split_ifs at ha hb <;> omega
  let x := q - j.val
  let y := q + 1 - j.val
  have hx : x ∉ T := miss x le_rfl (by unfold x; omega)
  have hy : y ∉ insert x T := by
    rw [mem_insert]
    exact not_or.mpr ⟨by unfold y x; omega, miss y (by unfold y; omega) le_rfl⟩
  have le := card_le_card (insert_subset (mem_range.mpr (show y < n + 1 by unfold y n; omega))
    (insert_subset (mem_range.mpr (show x < n + 1 by unfold x n; omega)) sub))
  rw [card_insert_of_notMem hy, card_insert_of_notMem hx, ht, card_range] at le
  change n ≤ S.card at size
  omega

/-- Any interior row following a predecessor of index at least two
lies in an interval of exactly its lower bound in size. -/
private lemma next_singleton [DecidableRel P.L] (hq : 3 ≤ q) (h : P.Full 0 0 p)
    {r : Fin (q + 1)} (hr : 2 ≤ r.val) (lt : r.val < i.val) (hiq : i.val < q)
    (m : P.M j r) (size : i.val - r.val ≤ (univ.filter (P.L i)).card) :
    (0 - p).val = 1 ∧ i.val = r.val + 1 := by
  have hi : 2 ≤ i.val := by omega
  have hd := anchor h
  have nw := no_wrap hq h hi hiq lt m size
  have h1 := unit hq
  rcases triangle_M hq h hr m with z | large
  · have sub (k : Fin (q + 1)) (e : P.L i k) : 1 ≤ k.val ∧ k.val ≤ i.val - r.val := by
      have lo := triangle_L hq h hi e
      have sm := P.sep e m (by omega)
      rw [dist, dist] at sm
      split_ifs at sm <;> omega
    have all := filled sub (by omega)
    have at1 := all 1 (by omega) (by omega)
    have bound := triangle_L hq h hi at1
    refine ⟨by omega, ?_⟩
    by_contra ne
    exact no_consecutive hq h hi hiq at1
      (all (1 + 1) (by rw [next_val hq]; split <;> omega)
        (by rw [next_val hq]; split <;> omega))
  · have sub (k : Fin (q + 1)) (e : P.L i k) : r.val + 1 ≤ k.val ∧ k.val ≤ i.val := by
      have lo := triangle_L hq h hi e
      have sm := P.sep e m (by omega)
      rw [dist, dist] at sm
      split_ifs at sm <;> omega
    have all := filled sub (by omega)
    have eq : (r + 1).val = r.val + 1 := by rw [next_val hq]; split <;> omega
    have at1 := all (r + 1) eq.ge (by omega)
    have sm := P.sep at1 m (by omega)
    rw [dist, dist] at sm
    refine ⟨by split_ifs at sm <;> omega, ?_⟩
    by_contra ne
    exact no_consecutive hq h hi hiq at1
      (all (r + 1 + 1) (by rw [next_val hq]; split <;> omega)
        (by rw [next_val hq]; split <;> omega))

/-- At equality on six or more positions, a full row always has
predecessor distance one. -/
theorem full_width_one [DecidableRel P.L] (hq : 5 ≤ q)
    (h : P.Full 0 0 p) (last : ∀ i, p.val < i.val → ¬ ∃ x, P.L i x)
    (tight : P.TightRows)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i) :
    p.val = q := by
  by_contra ne
  have h3 : 3 ≤ q := by omega
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit h3
  have hd := anchor h
  have hp : 2 ≤ p.val := by
    by_contra! small
    have all (j : Fin (q + 1)) : P.L 0 j := anchored_L h (by omega)
    have hit (k : Fin (q + 1)) (e : P.M k 0) : P.L 1 k := by
      obtain ⟨i, hi, ni⟩ := inM k 0 e
      have le : i.val ≤ p.val := le_of_not_gt (fun ht => last i ht ⟨k, hi⟩)
      have eq : i = 1 := by omega
      rwa [← eq]
    obtain ⟨j, hj, _⟩ := inL 0 0 h.first
    obtain ⟨k, hk, nk⟩ := inL 0 j (all j)
    have e1 := P.sep (hit j hj) hk (by omega)
    have e2 := P.sep (hit k hk) hj (by omega)
    rw [dist, dist] at e1 e2
    split_ifs at e1 e2 <;> omega
  obtain ⟨j, hj, _⟩ := P.right h.1
  obtain ⟨r, lt, ⟨l, he⟩, prev, size⟩ := tight p (by omega) ⟨j, hj⟩
  have hri : 1 ≤ r.val := by
    obtain ⟨x, hx, _⟩ := P.right (anchored_M h3 h (j := 1) (by omega) (by omega))
    by_contra! bad
    exact prev 1 (by omega) (by omega) ⟨x, hx⟩
  by_cases hi : 2 ≤ r.val
  · have := (next_singleton h3 h hi lt (by omega : p.val < q) he size).1
    omega
  have sub (u : Fin (q + 1)) (hu : P.L p u) : 2 ≤ u.val ∧ u.val ≤ p.val := by
    have := triangle_L h3 h hp hu
    omega
  have all := filled sub (by omega)
  let a : Fin (q + 1) := ⟨2, by omega⟩
  have ha : a.val = 2 := rfl
  have eat := all a ha.ge (by omega)
  have two := triangle_L h3 h hp eat
  exact no_consecutive h3 h hp (by omega) eat
    (all (a + 1) (by rw [next_val h3]; split <;> omega) (by rw [next_val h3]; split <;> omega))

/-- At most one hole may occur in a tight row interval. -/
private lemma one_hole {S : Finset ℕ} {n a b : ℕ} (sub : S ⊆ range (n + 1))
    (size : n ≤ S.card) (ha : a ≤ n) (hb : b ≤ n) (na : a ∉ S) (nb : b ∉ S) :
    a = b := by
  by_contra ne
  have ny : b ∉ insert a S := by simp [Ne.symm ne, nb]
  have inc := insert_subset (mem_range.mpr (Nat.lt_succ_of_le hb))
    (insert_subset (mem_range.mpr (Nat.lt_succ_of_le ha)) sub)
  have le := card_le_card inc
  rw [card_insert_of_notMem ny, card_insert_of_notMem na, card_range] at le
  omega

private lemma interior_step [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (tight : P.TightRows) (hi : 2 ≤ i.val) (hiq : i.val < q) (act : ∃ j, P.L i j) :
    ∃ r : Fin (q + 1), r.val + 1 = i.val ∧ ∃ j, P.L r j := by
  have h3 : 3 ≤ q := by omega
  have h1 := unit h3
  have h0 := Fin.val_zero (n := q + 1)
  have hd := anchor h
  obtain ⟨r, lt, ⟨j, e⟩, prev, size⟩ := tight i (by omega) act
  obtain ⟨x, hx, _⟩ := P.right e
  refine ⟨r, ?_, x, hx⟩
  by_cases hr : 2 ≤ r.val
  · exact (next_singleton h3 h hr lt hiq e size).2.symm
  let S := (univ.filter (P.L i)).image (fun j => j.val - 1)
  have inS (z : Fin (q + 1)) (hz : 1 ≤ z.val) : z.val - 1 ∈ S ↔ P.L i z := by
    constructor
    · intro m
      obtain ⟨k, hk, eq⟩ := mem_image.mp m
      have hki := (mem_filter.mp hk).2
      have lo := triangle_L h3 h hi hki
      have : k = z := by omega
      rwa [← this]
    exact fun hit => mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hit⟩, rfl⟩
  have sub : S ⊆ range (i.val - 1 + 1) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
    have lo := triangle_L h3 h hi (mem_filter.mp hk).2
    exact mem_range.mpr (by omega)
  have large : i.val - 1 ≤ S.card := by
    unfold S
    rw [card_image_of_injOn]
    · omega
    intro j hj k hk eq
    have h1' := triangle_L h3 h hi (mem_filter.mp hj).2
    have h2' := triangle_L h3 h hi (mem_filter.mp hk).2
    change j.val - 1 = k.val - 1 at eq
    omega
  have pair (a b : Fin (q + 1)) (ha : 1 ≤ a.val) (hb : b.val ≤ i.val) (lt' : a.val < b.val) :
      P.L i a ∨ P.L i b := by
    by_contra! miss
    have eq := one_hole sub large (a := a.val - 1) (b := b.val - 1) (by omega) (by omega)
      (mt (inS a ha).mp miss.1) (mt (inS b (by omega)).mp miss.2)
    omega
  have hn : r.val ≠ 0 := by
    intro e0
    obtain ⟨z, h1z, _⟩ := P.right (anchored_M h3 h (j := 1) (by omega) (by omega))
    exact prev 1 (by omega) (by omega) ⟨z, h1z⟩
  by_contra bad
  let a : Fin (q + 1) := 1 + 1
  let b : Fin (q + 1) := a + 1
  have va : a.val = 2 := by unfold a; rw [next_val h3]; split <;> omega
  have vb : b.val = 3 := by unfold b; rw [next_val h3]; split <;> omega
  have na : ¬P.L i a := by
    intro ee
    rcases pair 1 b (by omega) (by omega) (by omega) with e1 | e3
    · exact no_consecutive h3 h hi hiq e1 ee
    exact no_consecutive h3 h hi hiq ee e3
  have e1 := (pair 1 a (by omega) (by omega) (by omega)).resolve_right na
  have e3 := (pair a b (by omega) (by omega) (by omega)).resolve_left na
  have three : i.val = 3 := by
    by_contra hne
    have v4 : (b + 1).val = 4 := by rw [next_val h3]; split <;> omega
    exact no_consecutive h3 h hi hiq e3
      ((pair a (b + 1) (by omega) (by omega) (by omega)).resolve_left na)
  obtain ⟨k, hbk, nk⟩ := P.left e3
  have low : k.val ≤ 2 := by
    by_cases hk : 2 ≤ k.val
    · have := triangle_M h3 h hk hbk
      omega
    omega
  have s := P.sep e1 hbk nk.symm
  rw [dist, dist] at s
  split_ifs at s <;> omega

private lemma final_R [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (hp : p.val = q) {r : Fin (q + 1)} (hr : r.val < q)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) (allow : j.val = 0 ∨ r.val < j.val) :
    ∀ z : Fin (q + 1), 0 < z.val → (z - j).val ≤ q - r.val → P.L p z := by
  have h3 : 3 ≤ q := by omega
  have hd := anchor h
  let S := univ.filter (P.L p)
  let T := S.image (fun z => (z - j).val)
  let n := q - r.val
  have ht : T.card = S.card := card_image_of_injOn (by
    intro a _ b _ he
    have eq : a - j = b - j := Fin.ext he
    simpa using congrArg (fun x => x + j) eq)
  have sub : T ⊆ range (n + 1) := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ha
    have u := P.sep (mem_filter.mp hz).2 m (by omega)
    rw [dist p r] at u
    exact mem_range.mpr (by unfold n; split at u <;> omega)
  have inv (z : Fin (q + 1)) (hz : (z - j).val ∈ T) : P.L p z := by
    obtain ⟨k, hk, eq⟩ := mem_image.mp hz
    have e : k - j = z - j := Fin.ext eq
    rw [show z = k by simpa using congrArg (fun x => x + j) e.symm]
    exact (mem_filter.mp hk).2
  have h0 := Fin.val_zero (n := q + 1)
  have nh : (0 - j).val ∉ T := by
    intro hit
    have := triangle_L h3 h (by omega : 2 ≤ p.val) (inv 0 hit)
    omega
  have le : (0 - j).val ≤ n := by unfold n; rw [dist]; split <;> omega
  intro z hz lz
  by_contra miss
  have he := one_hole sub (by rw [ht]; exact size) le lz nh (mt (inv z) miss)
  rw [dist, dist] at he
  split_ifs at he <;> omega

private lemma last_unique [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (hp : p.val = q) {r : Fin (q + 1)} (hr : r.val < q)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) (allow : j.val = 0 ∨ r.val < j.val)
    (m' : P.M k r) (other : k.val = 0 ∨ r.val < k.val) (rpos : 1 ≤ r.val) : j = k := by
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit (by omega : 3 ≤ q)
  have last (a b : Fin (q + 1)) (ma : P.M a r) (mb : P.M b r)
      (ok : r.val < a.val) (ok' : r.val < b.val ∨ b.val = 0)
      (lt : a.val < b.val ∨ b.val = 0) : False := by
    let z : Fin (q + 1) := if b.val = 0 then p else ⟨b.val - 1, by omega⟩
    have vz : z.val = if b.val = 0 then q else b.val - 1 := by unfold z; split <;> simp [*]
    have good := final_R hq h hp hr size ma (Or.inr ok) z
      (by split at vz <;> omega) (by rw [dist]; split_ifs at vz ⊢ <;> omega)
    have bound := P.sep good mb (by omega)
    rw [dist, dist] at bound
    split_ifs at vz bound <;> omega
  by_contra ne
  by_cases j0 : j.val = 0
  · exact last k j m' m (by omega) (Or.inr j0) (Or.inr j0)
  by_cases k0 : k.val = 0
  · exact last j k m m' (by omega) (Or.inr k0) (Or.inr k0)
  rcases lt_or_gt_of_ne (show j.val ≠ k.val by omega) with lt | gt
  · exact last j k m m' (by omega) (by omega) (Or.inl lt)
  exact last k j m' m (by omega) (by omega) (Or.inl gt)

private lemma descend [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (tight : P.TightRows) {i : Fin (q + 1)} (hiq : i.val < q) (act : ∃ j, P.L i j)
    (k : Fin (q + 1)) (hk : 1 ≤ k.val) (le : k.val ≤ i.val) : ∃ j, P.L k j := by
  by_cases e : i = k
  · rwa [← e]
  obtain ⟨r, hr, er⟩ := interior_step hq h tight (by omega : 2 ≤ i.val) hiq act
  exact descend hq h tight (i := r) (by omega : r.val < q) er k hk (by omega)
termination_by i.val
decreasing_by omega

private lemma last_pair [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (hp : p.val = q) {r : Fin (q + 1)} (rlo : 2 ≤ r.val) (rhi : r.val + 2 ≤ q)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) :
    (P.L p 1 ∧ P.L p (1 + 1)) ∨
      (P.L p 1 ∧ P.L p p) ∨ (P.L p (p - 1) ∧ P.L p p) := by
  have h3 : 3 ≤ q := by omega
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit h3
  have hd := anchor h
  have opt := triangle_M h3 h rlo m
  have fill := final_R hq h hp (by omega : r.val < q) size m (by omega)
  by_cases j0 : j.val = 0
  · have h2 : ((1 : Fin (q + 1)) + 1).val = 2 := by rw [next_val h3]; split <;> omega
    exact Or.inl ⟨fill 1 (by omega) (by rw [dist]; split <;> omega),
      fill (1 + 1) (by omega) (by rw [dist]; split <;> omega)⟩
  have right := fill p (by omega) (by rw [dist]; split <;> omega)
  by_cases eq : j.val = r.val + 1
  · have hp1 : (p - 1).val = q - 1 := by rw [dist]; split <;> omega
    exact Or.inr (Or.inr ⟨fill (p - 1) (by omega) (by rw [dist]; split <;> omega), right⟩)
  exact Or.inr (Or.inl ⟨fill 1 (by omega) (by rw [dist]; split <;> omega), right⟩)

private lemma no_long_gap [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (hp : p.val = q) (tight : P.TightRows) {r : Fin (q + 1)}
    (rlo : 3 ≤ r.val) (rhi : r.val + 2 ≤ q)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) : False := by
  have h3 : 3 ≤ q := by omega
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit h3
  have hd := anchor h
  let a : Fin (q + 1) := ⟨2, by omega⟩
  let b : Fin (q + 1) := ⟨3, by omega⟩
  have ha : a.val = 2 := rfl
  have hb : b.val = 3 := rfl
  obtain ⟨y, hy, _⟩ := P.right m
  have aact := descend hq h tight (by omega : r.val < q) ⟨y, hy⟩ a (by omega) (by omega)
  obtain ⟨z, hz⟩ := descend hq h tight (by omega : r.val < q) ⟨y, hy⟩ b (by omega) (by omega)
  obtain ⟨u, hu, ⟨w, hw⟩, prev, _⟩ := tight b (by omega) ⟨z, hz⟩
  have ua : u = a := by
    by_contra ne
    exact prev a (by omega) (by omega) aact
  subst u
  have opt := triangle_M h3 h (by omega : 2 ≤ a.val) hw
  obtain ⟨zlo, zhi⟩ := triangle_L h3 h (by omega : 2 ≤ b.val) hz
  have zw := P.sep hz hw (by omega)
  rw [dist, dist] at zw
  have w0 : (w.val = 0 ∧ z.val = 1) ∨ (w.val = 3 ∧ z.val = 3) := by
    split_ifs at zw <;> omega
  rcases last_pair hq h hp (by omega : 2 ≤ r.val) rhi size m with ⟨x, x'⟩ | ⟨x, x'⟩ | ⟨x, x'⟩
  · have em := P.consecutive h3 x x'
    have ev : p + 1 = 0 := by have := next_val h3 p; split at this <;> omega
    rw [ev] at em
    have e2 := P.sep hz em (by omega)
    have e3 := P.sep x hw (by omega)
    have h2 : ((1 : Fin (q + 1)) + 1).val = 2 := by rw [next_val h3]; split <;> omega
    rw [dist, dist] at e2 e3
    split_ifs at e2 e3 <;> omega
  · have e2 := P.sep x hw (by omega)
    have e3 := P.sep x' hw (by omega)
    rw [dist, dist] at e2 e3
    split_ifs at e2 e3 <;> omega
  · have em := P.consecutive h3 x (show P.L p (p - 1 + 1) by rwa [sub_add_cancel])
    have ev : p + 1 = 0 := by have := next_val h3 p; split at this <;> omega
    rw [ev, sub_add_cancel] at em
    have e2 := P.sep hz em (by omega)
    have e3 := P.sep x' hw (by omega)
    rw [dist, dist] at e2 e3
    split_ifs at e2 e3 <;> omega

private lemma second_last [DecidableRel P.L] (hq : 5 ≤ q) (h : P.Full 0 0 p)
    (hp : p.val = q) {r : Fin (q + 1)} (rval : r.val = 2)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) (e : P.M k 1) : k = 1 := by
  have h3 : 3 ≤ q := by omega
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit h3
  have hd := anchor h
  have opt := triangle_M h3 h (by omega : 2 ≤ r.val) m
  have fill := final_R hq h hp (by omega : r.val < q) size m (by omega)
  have ev : p + 1 = 0 := by have := next_val h3 p; split at this <;> omega
  obtain ⟨z, hz, _⟩ := P.right m
  have nz := triangle_L h3 h (by omega : 2 ≤ r.val) hz
  have zk := P.sep hz e (by omega)
  rw [dist, dist] at zk
  by_contra bad
  by_cases high : 0 < j.val ∧ j.val < q
  · have endq := fill p (by omega) (by rw [dist]; split <;> omega)
    have vp : (p - 1).val = q - 1 := by rw [dist]; split <;> omega
    have prev := fill (p - 1) (by omega) (by rw [dist]; split <;> omega)
    have ret := P.consecutive h3 prev (show P.L p (p - 1 + 1) by rwa [sub_add_cancel])
    rw [sub_add_cancel, ev] at ret
    have d1 := P.sep hz ret (by omega)
    have d2 := P.sep endq e (by omega)
    rw [dist, dist] at d1 d2
    split_ifs at zk d1 d2 <;> omega
  · have eq : (1 : Fin (q + 1)) + 1 = r := by have := next_val h3 1; split at this <;> omega
    have x1 := fill 1 (by omega) (by rw [dist]; split <;> omega)
    have x2 := fill r (by omega) (by rw [dist]; split <;> omega)
    have ret := P.consecutive h3 x1 (show P.L p (1 + 1) by rwa [eq])
    rw [eq, ev] at ret
    obtain ⟨u, hu, neu⟩ := P.right e
    have d1 := P.sep hz ret (by omega)
    have d2 := P.sep hu ret (by omega)
    have d3 := P.sep hu h.1 (by omega)
    rw [dist, dist] at d1 d2 d3
    split_ifs at zk d1 d2 d3 <;> omega

private lemma too_few [DecidableRel P.L] [DecidableRel P.M]
    (hq : 5 ≤ q) (h : P.Full 0 0 p) (hp : p.val = q)
    {r : Fin (q + 1)} (hr : 1 ≤ r.val) (hr' : r.val ≤ 2)
    (size : q - r.val ≤ (univ.filter (P.L p)).card)
    (m : P.M j r) (prev : ∀ i : Fin (q + 1), r.val < i.val → i.val < p.val → ¬ ∃ x, P.L i x) :
    ∑ k, (univ.filter (P.M k)).card ≤ 5 := by
  have h3 : 3 ≤ q := by omega
  have h0 := Fin.val_zero (n := q + 1)
  have h1 := unit h3
  have hd := anchor h
  let incoming := fun i => univ.filter (fun j => P.M j i)
  have s0 : (incoming 0).card ≤ 2 := by
    have m1 := anchored_M h3 h (j := 1) (by omega) (by omega)
    obtain ⟨u, hu, _⟩ := P.right m1
    have sub : incoming 0 ⊆ {u, u - 1} := by
      intro k hk
      have sm := P.sep hu (mem_filter.mp hk).2 (by omega)
      rw [dist, dist] at sm
      simp only [mem_insert, mem_singleton]
      have du := dist u 1
      split_ifs at sm du <;> omega
    exact (card_le_card sub).trans (by simpa using card_insert_le u ({u - 1} : Finset (Fin (q + 1))))
  have sp : (incoming p).card ≤ 1 := by
    have sub : incoming p ⊆ {0} := by
      intro k hk
      have o := triangle_M h3 h (by omega : 2 ≤ p.val) (mem_filter.mp hk).2
      exact mem_singleton.mpr (by omega)
    exact (card_le_card sub).trans (by simp)
  have remove : ((incoming r).erase 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨nu, hu⟩ := mem_erase.mp hu
    obtain ⟨nv, hv⟩ := mem_erase.mp hv
    have allowed (a : Fin (q + 1)) (na : a ≠ 1) (ha : a ∈ incoming r) :
        a.val = 0 ∨ r.val < a.val := by
      by_cases r2 : r.val = 2
      · have := triangle_M h3 h (by omega : 2 ≤ r.val) (mem_filter.mp ha).2
        omega
      omega
    exact last_unique hq h hp (by omega : r.val < q) size (mem_filter.mp hu).2
      (allowed u nu hu) (mem_filter.mp hv).2 (allowed v nv hv) hr
  have sc (i : Fin (q + 1)) : (incoming i).card ≤
      (if i = 0 then 2 else 0) + (if i = 1 then 1 else 0) +
      (if i = r then 1 else 0) + (if i = p then 1 else 0) := by
    by_cases e0 : i = 0
    · rw [e0]; split_ifs <;> omega
    by_cases ep : i = p
    · rw [ep]; split_ifs <;> omega
    by_cases e1 : i = 1
    · subst i
      by_cases r1 : r = 1
      · subst r
        have le : (incoming 1).card ≤ ((incoming 1).erase 1).card + 1 := by
          rw [card_erase_eq_ite]; split <;> omega
        split_ifs <;> omega
      have sub : incoming 1 ⊆ {1} := by
        intro a ha
        exact mem_singleton.mpr (second_last hq h hp (by omega : r.val = 2) size m (mem_filter.mp ha).2)
      have le := (card_le_card sub).trans (show ({1} : Finset (Fin (q + 1))).card ≤ 1 by simp)
      split_ifs <;> omega
    by_cases er : i = r
    · subst i
      have no : (1 : Fin (q + 1)) ∉ incoming r := by
        intro he
        have := triangle_M h3 h (by omega : 2 ≤ r.val) (mem_filter.mp he).2
        omega
      rw [erase_eq_of_notMem no] at remove
      split_ifs <;> omega
    have empty : incoming i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨u, hu, _⟩ := P.right (mem_filter.mp ha).2
      exact prev i (by omega) (by omega) ⟨u, hu⟩
    rw [empty, card_empty]
    exact Nat.zero_le _
  have sum : (∑ k, (univ.filter (P.M k)).card) = ∑ i, (incoming i).card := by
    simp only [incoming, card_filter]
    rw [sum_comm]
  rw [sum]
  exact (sum_le_sum (fun i _ => sc i)).trans (by simp [sum_add_distrib])

/-- At equality in one direction and at least one full turn of
contacts in the other, every first-cycle row is active. -/
theorem all_active [DecidableRel P.L] [DecidableRel P.M] (hq : 5 ≤ q)
    (h : P.Full 0 0 p) (last : ∀ i, p.val < i.val → ¬ ∃ x, P.L i x)
    (tight : P.TightRows)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (many : q + 1 ≤ ∑ j, (univ.filter (P.M j)).card) :
    ∀ i, ∃ j, P.L i j := by
  have hp := full_width_one hq h last tight inL inM
  have h3 : 3 ≤ q := by omega
  have h1 := unit h3
  have hd := anchor h
  have h0 := Fin.val_zero (n := q + 1)
  obtain ⟨a, ha, _⟩ := P.right h.1
  obtain ⟨r, hr, ⟨j, m⟩, prev, size⟩ := tight p (by omega) ⟨a, ha⟩
  have hri : 1 ≤ r.val := by
    obtain ⟨x, hx, _⟩ := P.right (anchored_M h3 h (j := 1) (by omega) (by omega))
    by_contra! bad
    exact prev 1 (by omega) (by omega) ⟨x, hx⟩
  rw [hp] at size
  have hr3 : 3 ≤ r.val := by
    by_contra! small
    have := too_few hq h hp hri (by omega) size m prev
    omega
  have eq : r.val + 1 = q := by
    by_contra ne
    exact no_long_gap hq h hp tight hr3 (by omega) size m
  obtain ⟨b, hb, _⟩ := P.right m
  intro i
  by_cases i0 : i = 0
  · exact ⟨0, i0 ▸ h.first⟩
  by_cases ip : i = p
  · exact ⟨a, ip ▸ ha⟩
  exact descend hq h tight (by omega : r.val < q) ⟨b, hb⟩ i (by omega) (by omega)

end Pattern
end CycleContacts
end
end LeanCH.DirectCapstone
