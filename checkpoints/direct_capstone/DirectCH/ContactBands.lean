import checkpoints.direct_capstone.DirectCH.Contact

/-! # Interior gaps in a contact profile

If a parent interval touches an interior gap and avoids the occupied
classes of the profile, the full interval lies in the gap. Its mass
is then too small for its own profile to have no interior gaps.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S : Finset V} {c : V → Label d} {m : ℝ}
    {x y : V} {b a : Label d} {s l : ℕ}

abbrev Profile (D : V → V → Prop) [DecidableRel D] (S : Finset V)
    (c : V → Label d) (x : V) (b : Label d) (s : ℕ) :=
  Shape S c (children D S x) (parents D S x) (missing D S x) b s

def interior (D : V → V → Prop) [DecidableRel D] (S : Finset V)
    (c : V → Label d) (x : V) (b : Label d) (s : ℕ) :=
  (missing D S x).filter fun i => 0 < offset b (c i) ∧ offset b (c i) ≤ s

lemma inside_iff {i : V} :
    i ∈ interior D S c x b s ↔
      i ∈ missing D S x ∧ 0 < offset b (c i) ∧ offset b (c i) ≤ s := mem_filter

private lemma segment {p q r z : Label d} (l s : ℕ)
    (h₀ : offset p q ≤ l + d) (hs : offset q z = s) (h₁ : offset p z ≤ l + d)
    (rpos : 0 < offset q r) (rle : offset q r ≤ s)
    (inR : r = p ∨ l + d < offset p r) :
    ∀ k, k = p ∨ l + d < offset p k → 0 < offset q k ∧ offset q k ≤ s := by
  rw [offset_shift q p q, show offset q q = 0 from offset_zero.mpr rfl] at h₀
  rw [offset_shift q p z, hs] at h₁
  have endp : 0 < offset q p ∧ offset q p ≤ s := by
    rcases inR with rfl | rv
    · exact ⟨rpos, rle⟩
    rw [offset_shift q p r] at rv
    split_ifs at h₀ h₁ rv <;> omega
  intro k inside
  rcases inside with rfl | kbig
  · exact endp
  rw [offset_shift q p k] at kbig
  have lt := offset_lt q k
  split_ifs at h₀ kbig <;> omega

/-- K of the intermediary is contained in the interior of the target.
No hypothesis on how many targets can use one intermediary is needed. -/
lemma confined (hf : IsQFree D 3) (off : y ∉ S)
    (A : Profile D S c x a l) (B : Profile D S c y b s) (xy : D x y)
    {i} (hit : i ∈ interior D S c y b s) (ix : D i x) :
    parents D S x ⊆ interior D S c y b s := by
  obtain ⟨mi, pos, le⟩ := inside_iff.mp hit
  obtain ⟨u, hu, eq⟩ := B.first
  obtain ⟨v, hv, last⟩ := B.last
  have avoid (t) (ht : t ∈ children D S y) : offset a (c t) ≤ l + d := by
    obtain ⟨htS, yt⟩ := mem_children.mp ht
    by_contra! large
    exact isQFree_no_tri le_rfl hf xy yt (mem_parents.mp (A.full t htS large)).2
  have left : offset a b ≤ l + d := eq ▸ avoid u hu
  have bound := segment l s left last (avoid v hv) pos le
    (A.cover i (mem_parents.mpr ⟨(mem_missing.mp mi).1, ix⟩))
  intro k hk
  obtain ⟨ks, kx⟩ := mem_parents.mp hk
  obtain ⟨ka, kb⟩ := bound (c k) (A.cover k hk)
  refine inside_iff.mpr ⟨mem_missing.mpr ⟨ks, fun e => off (e ▸ ks), ?_,
    isQFree_no_tri le_rfl hf kx xy⟩, ka, kb⟩
  intro ky
  rcases B.cover k (mem_parents.mpr ⟨ks, ky⟩) with z | t
  · exact ka.ne' (offset_zero.mpr z)
  omega

variable (L : Level D w S c m)
include L

lemma small_interior (B : Profile D S c y b s)
    (off : y ∉ S) (inc : (parents D S y).Nonempty)
    (bal : ∑ i ∈ children D S y, w i = ∑ i ∈ missing D S y, w i)
    (hf : IsQFree D 3) :
    (∑ i ∈ interior D S c y b s, w i) < d * m := by
  let W := S.filter fun i => s + 1 ≤ offset b (c i) ∧ offset b (c i) < s + 1 + d
  have dis : Disjoint W (interior D S c y b s) := by
    refine disjoint_left.mpr fun i hi h => ?_
    have lb := (mem_filter.mp hi).2.1
    have ub := (inside_iff.mp h).2.2
    omega
  have part : W ∪ interior D S c y b s ⊆ missing D S y := by
    intro i hi
    rcases mem_union.mp hi with a | z
    · obtain ⟨e, lo, high⟩ := mem_filter.mp a
      exact B.gap _ e lo (by omega)
    exact (inside_iff.mp z).1
  have sub := sum_le_sum_of_subset_of_nonneg part (f := w)
    (fun i hi _ => (L.pos i (mem_missing.mp hi).1).le)
  have h : (∑ i ∈ W, w i) = d * m := L.offset_mass b (s + 1) d (by have := B.limit; omega)
  rw [sum_union dis, h] at sub
  have sum := split (S := S) hf w y
  rw [ite_eq_right off, L.total] at sum
  push_cast at sum
  have positive : 0 < ∑ i ∈ parents D S y, w i :=
    sum_pos (fun i hi => L.pos i (mem_parents.mp hi).1) inc
  have dm : m ≤ d * m := le_mul_of_one_le_left L.unit.le (by exact_mod_cast L.hd)
  linarith only [positive, bal, sum, sub, dm]

lemma no_gaps (A : Profile D S c x a l) (off : x ∉ S)
    (bal : ∑ i ∈ children D S x, w i = ∑ i ∈ missing D S x, w i)
    (em : interior D S c x a l = ∅) :
    (l = d ∨ l + 1 = d) ∧
    (∀ i ∈ S, 0 < offset a (c i) → offset a (c i) ≤ l → D x i) ∧
    (l + 1 = d → ∀ i ∈ cell S c a, D x i) := by
  have side (i) (hi : i ∈ S) (pos : 0 < offset a (c i)) (le : offset a (c i) ≤ l) :
      D x i := by
    by_contra no
    have miss : ¬D i x := by
      intro ix
      rcases A.cover i (mem_parents.mpr ⟨hi, ix⟩) with e | e
      · exact pos.ne' (offset_zero.mpr e)
      omega
    have bad : i ∈ interior D S c x a l :=
      inside_iff.mpr ⟨mem_missing.mpr ⟨hi, fun h => off (h ▸ hi), miss, no⟩, pos, le⟩
    simp [em] at bad
  let Y := S.filter fun i => 1 ≤ offset a (c i) ∧ offset a (c i) < 1 + l
  let J := (children D S x).filter fun i => c i = a
  have all : children D S x = J ∪ Y := by
    ext i
    constructor
    · intro e
      have span := A.span _ e
      by_cases eq : c i = a
      · exact mem_union_left _ (mem_filter.mpr ⟨e, eq⟩)
      have ne : offset a (c i) ≠ 0 := mt offset_zero.mp eq
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_children.mp e).1, by omega, by omega⟩)
    intro g
    rcases mem_union.mp g with e | e
    · exact (mem_filter.mp e).1
    obtain ⟨h, lo, up⟩ := mem_filter.mp e
    exact mem_children.mpr ⟨h, side _ h lo (by omega)⟩
  have dis : Disjoint J Y := disjoint_left.mpr fun i hi he =>
    (show 0 < offset a (c i) from (mem_filter.mp he).2.1).ne'
      (offset_zero.mpr (mem_filter.mp hi).2)
  have pos : 0 < ∑ i ∈ J, w i := by
    obtain ⟨i, hi, eq⟩ := A.first
    exact sum_pos (fun _ h => L.pos _ (mem_children.mp (mem_filter.mp h).1).1)
      ⟨i, mem_filter.mpr ⟨hi, eq⟩⟩
  have sub : J ⊆ cell S c a := fun i hi => mem_filter.mpr
    ⟨(mem_children.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have upper := (sum_le_sum_of_subset_of_nonneg sub
    (f := w) fun _ h _ => (L.pos _ (mem_filter.mp h).1).le).trans_eq (L.mass _)
  have forward : (∑ i ∈ Y, w i) = l * m := L.offset_mass a 1 l (by have := A.limit; omega)
  have low : d * m ≤ (∑ i ∈ missing D S x, w i) := by
    rw [← L.offset_mass a (l + 1) d (by have := A.limit; omega)]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ h _ => (L.pos _ (mem_missing.mp h).1).le
    intro i hi
    obtain ⟨e, lo, up⟩ := mem_filter.mp hi
    exact A.gap i e lo (by omega)
  have upperN : (∑ i ∈ missing D S x, w i) ≤ (d + 1 : ℕ) * m := by
    let E := S.filter fun i => l + 1 ≤ offset a (c i) ∧ offset a (c i) < l + 1 + d
    have part : missing D S x ⊆ cell S c a ∪ E := by
      intro i hi
      obtain ⟨is, _, ix, xi⟩ := mem_missing.mp hi
      by_cases h : c i = a
      · exact mem_union_left _ (mem_filter.mpr ⟨is, h⟩)
      have ne : offset a (c i) ≠ 0 := mt offset_zero.mp h
      have lb : l < offset a (c i) := lt_of_not_ge fun k => xi (side i is (by omega) k)
      have ub : offset a (c i) ≤ l + d := le_of_not_gt fun k =>
        ix (mem_parents.mp (A.full i is k)).2
      exact mem_union_right _ (mem_filter.mpr ⟨is, lb, by omega⟩)
    have le := sum_le_sum_of_subset_of_nonneg part
      (f := w) fun i h _ => (L.pos _ (by
        rcases mem_union.mp h with z | z <;> exact (mem_filter.mp z).1)).le
    have e : (∑ i ∈ E, w i) = d * m := L.offset_mass a (l + 1) d (by have := A.limit; omega)
    refine le.trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((d : ℝ) * m), ← e]
    conv_rhs => arg 1; rw [← L.mass a]
    exact (le_add_of_nonneg_right (sum_nonneg (s := cell S c a ∩ E)
      (f := w) fun i h => (L.pos i (mem_filter.mp (mem_inter.mp h).1).1).le)).trans_eq
        sum_union_inter
  have eq := bal
  rw [all, sum_union dis, forward] at eq
  have bot : d ≤ l + 1 := by
    have h : d * m ≤ (l + 1 : ℕ) * m := by push_cast; linarith
    exact_mod_cast (le_of_mul_le_mul_right h L.unit)
  have top : l ≤ d := by
    have h : l * m < (d + 1 : ℕ) * m := by linarith
    have lt : (l : ℝ) < ↑(d + 1) := lt_of_mul_lt_mul_right h L.unit.le
    have : l < d + 1 := by exact_mod_cast lt
    omega
  refine ⟨by omega, side, fun h i hi => ?_⟩
  have ineq : (∑ i ∈ J, w i) = ∑ i ∈ cell S c a, w i := by
    rw [L.mass]
    rw [← h, Nat.cast_add, Nat.cast_one] at low
    linarith only [eq, upper, low]
  by_contra no
  have ins : insert i J ⊆ cell S c a := insert_subset hi sub
  have le := sum_le_sum_of_subset_of_nonneg ins (f := w) fun j hj _ => (L.pos _ (mem_filter.mp hj).1).le
  rw [sum_insert (show i ∉ J from fun z => no (mem_children.mp (mem_filter.mp z).1).2), ineq] at le
  linarith only [le, L.pos i (mem_filter.mp hi).1]

end
end LeanCH.DirectCapstone.Contact
