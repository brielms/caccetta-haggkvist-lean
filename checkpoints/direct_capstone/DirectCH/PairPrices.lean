import checkpoints.direct_capstone.DirectCH.CyclePair

/-! # Returning prices from two contact tables to the full graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleContacts
variable {q : ℕ} {V : Type*} {D : V → V → Prop}

/-- Row prices a,b are attached to cycle tails and column prices c,d
to the corresponding cycle heads, one position later. -/
def Prices (L M : Fin (q + 1) → Fin (q + 1) → Prop) [DecidableRel L] [DecidableRel M] : Prop :=
  ∃ a b c d : Fin (q + 1) → ℕ, 0 < (∑ i, a i) + (∑ j, b j) ∧
    (∀ i, a i + q * (c i + ∑ j ∈ univ.filter (L i), d j) ≤ (∑ i, a i) + ∑ j, b j) ∧
    (∀ j, b j + q * (d j + ∑ i ∈ univ.filter (M j), c i) ≤ (∑ i, a i) + ∑ j, b j) ∧
    (∀ i, c i + q * (a i + ∑ j ∈ univ.filter (fun j => M j i), b j) ≤
      (∑ i, c i) + ∑ j, d j) ∧
    (∀ j, d j + q * (b j + ∑ i ∈ univ.filter (fun i => L i j), a i) ≤
      (∑ i, c i) + ∑ j, d j)

namespace Cover
variable (C : Cover D q)

def rotate (a b : Fin (q + 1)) : Cover D q where
  A i := C.A (a + i)
  B j := C.B (b + j)
  ringA i := by dsimp only; rw [← add_assoc]; exact C.ringA _
  ringB i := by dsimp only; rw [← add_assoc]; exact C.ringB _
  disj i j := C.disj _ _
  onto x := by
    rcases C.onto x with ⟨i, e⟩ | ⟨j, e⟩
    · exact Or.inl ⟨i - a, by simpa using e⟩
    exact Or.inr ⟨j - b, by simpa using e⟩

variable [Fintype V] [DecidableRel D]

lemma out_sum (hq : 3 ≤ q) (hf : IsQFree D q) (w : V → ℕ) (i) :
    ∑ y ∈ outN D (C.A i), w y = w (C.A (i + 1)) +
    ∑ j ∈ univ.filter (contact D C.A C.B i), w (C.B (j + 1)) := by
  have eq (j) : D (C.A i) (C.A (j + 1)) ↔ i = j :=
    ⟨C.ringA.chordless hq hf, by rintro rfl; exact C.ringA _⟩
  rw [outN, sum_filter, C.sum_cols hf, sum_filter]
  simp only [eq, sum_ite_eq, mem_univ, ↓reduceIte]
  rfl

lemma in_sum (hq : 3 ≤ q) (hf : IsQFree D q) (w : V → ℕ) (i) :
    ∑ x ∈ inN D (C.A (i + 1)), w x = w (C.A i) +
    ∑ j ∈ univ.filter (fun j => contact D C.B C.A j i), w (C.B j) := by
  have eq (j) : D (C.A j) (C.A (i + 1)) ↔ j = i :=
    ⟨C.ringA.chordless hq hf, by rintro rfl; exact C.ringA _⟩
  rw [inN, sum_filter, C.sum_rows hf, sum_filter]
  simp only [eq, sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

theorem of_prices [DecidableEq V] (hq : 3 ≤ q) (hm : 2 ≤ Fintype.card V) (hf : IsQFree D q)
    (prices : Prices (contact D C.A C.B) (contact D C.B C.A)) : DegreeProduct D q := by
  obtain ⟨a, b, c, d, pos, ha, hb, hc, hd⟩ := prices
  let p : V → ℕ := fun x => Sum.elim a b ((C.rows hf).symm x)
  let v : V → ℕ := fun x => Sum.elim c d ((C.cols hf).symm x)
  have left (i) : p (C.A i) = a i := by
    change p (C.rows hf (.inl i)) = _
    simp [p]
  have right (j) : p (C.B j) = b j := by
    change p (C.rows hf (.inr j)) = _
    simp [p]
  have left' (i) : v (C.A (i + 1)) = c i := by
    change v (C.cols hf (.inl i)) = _
    simp [v]
  have right' (j) : v (C.B (j + 1)) = d j := by
    change v (C.cols hf (.inr j)) = _
    simp [v]
  have sumP := C.sum_rows hf p
  have sumV := C.sum_cols hf v
  simp only [left, right] at sumP
  simp only [left', right'] at sumV
  apply DegreeProduct.of_integer_certificate hm p v (by omega)
  · intro x
    rcases C.onto x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [left, sumP, C.out_sum hq hf v i]
      simp only [left', right']
      exact ha i
    · have e := C.swap.out_sum hq hf v j
      simp only [swap] at e
      rw [right, sumP, e]
      simp only [left', right']
      exact hb j
  intro x
  obtain ⟨i | j, rfl⟩ := (C.cols hf).surjective x
  · change v (C.A (i + 1)) + q * (∑ u ∈ inN D (C.A (i + 1)), p u) ≤ _
    rw [left', sumV, C.in_sum hq hf p i]
    simp only [left, right]
    exact hc i
  · change v (C.B (j + 1)) + q * (∑ u ∈ inN D (C.B (j + 1)), p u) ≤ _
    have e := C.swap.in_sum hq hf p j
    simp only [swap] at e
    rw [right', sumV, e]
    simp only [left, right]
    exact hd j

/-- Shift a full row to zero before evaluating the four integer
inequalities. Normalization on the cycle changes no graph edges. -/
theorem of_full_prices [DecidableEq V] (hq : 3 ≤ q) (hm : 2 ≤ Fintype.card V)
    (hf : IsQFree D q) (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (total : arcCount D C.A C.B = q + 2)
    (law : ∀ P : Pattern q, ∀ [DecidableRel P.L] [DecidableRel P.M], P.Incoming →
      ∀ p, P.Full 0 0 p → (∀ i, p.val < i.val → ¬ ∃ x, P.L i x) →
      Pattern.count P.L = q + 2 → Prices P.L P.M) : DegreeProduct D q := by
  classical
  let P := C.table hq hf sep
  let _ : DecidableRel P.L := instDecContact D C.A C.B
  have inc : P.Incoming := C.incoming hq hf sep rev
  obtain ⟨a, b, r, full, last⟩ := Pattern.anchor_at_zero hq inc total
  let R := C.rotate a b
  let Q := R.table hq hf sep
  let _ : DecidableRel Q.L := instDecContact D R.A R.B
  let _ : DecidableRel Q.M := instDecContact D R.B R.A
  have iss (i j) : Q.L i j ↔ (P.shift a b).L i j := by
    simp only [Q, P, R, table, rotate, Pattern.shift, contact, add_assoc]
  have mss (j i) : Q.M j i ↔ (P.shift a b).M j i := by
    simp only [Q, P, R, table, rotate, Pattern.shift, contact, add_assoc]
  have hfull : Q.Full 0 0 r :=
    ⟨(mss _ _).mpr full.1, full.2.1, fun u h => (iss _ _).mpr (full.2.2 u h)⟩
  have hlast (i) (hi : r.val < i.val) : ¬ ∃ j, Q.L i j :=
    fun ⟨j, hj⟩ => last i hi ⟨j, (iss _ _).mp hj⟩
  have size : Pattern.count Q.L = q + 2 := by
    calc
      Pattern.count Q.L = Pattern.count (fun i j => P.L (a + i) (b + j)) := by
        unfold Pattern.count
        apply sum_congr rfl
        intro i _
        congr 1
        ext j
        simp only [mem_filter, iss, Pattern.shift]
      _ = Pattern.count P.L := Pattern.count_shift _ a b
      _ = _ := total
  exact R.of_prices hq hm hf (law Q (R.incoming hq hf sep rev) r hfull hlast size)

end Cover
end CycleContacts

open CycleContacts
namespace PurePSDCriticalObstruction

/-- A normalized certificate rule for full rows excludes the two-cycle
configuration, since one direction must attain the upper bound. -/
theorem no_pair_of_price_rule {q m : ℕ} (P : PurePSDCriticalObstruction q m)
    (hm : m = 2 * q + 2)
    (law : ∀ R : Pattern q, ∀ [DecidableRel R.L] [DecidableRel R.M], R.Incoming →
      ∀ p, R.Full 0 0 p → (∀ i, p.val < i.val → ¬ ∃ x, R.L i x) →
      Pattern.count R.L = q + 2 → Prices R.L R.M)
    (A B : Fin (q + 1) → Fin m) (ha : Ring P.adj A) (hb : Ring P.adj B)
    (apart : ∀ i j, A i ≠ B j) : False := by
  let _ := P.decAdj
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  let C := Cover.of_order P.hfree (by simpa using hm) A B ha hb apart
  have hq := P.hq
  have cap (K : Cover P.adj q) : arcCount P.adj K.A K.B ≤ q + 2 :=
    between hq P.hfree K.ringA K.ringB
      ⟨opposite hq P.hfree K.ringA K.ringB K.disj K.onto sep,
        fun i j => opposite hq P.hfree K.ringB K.ringA K.swap.disj K.swap.onto sep j i,
        opposite_in hq P.hfree K.ringA K.disj K.onto rev⟩
  have lower := (P.pair_order_edges hm).1
  rw [C.count_edges hq P.hfree] at lower
  have h1 := cap C
  have h2 : arcCount P.adj C.B C.A ≤ q + 2 := cap C.swap
  have size : 2 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  apply P.toPurePSDCriticalCore.not_degreeProduct
  by_cases e : arcCount P.adj C.A C.B = q + 2
  · exact C.of_full_prices hq size P.hfree sep rev e law
  exact C.swap.of_full_prices hq size P.hfree sep rev
    (show arcCount P.adj C.B C.A = q + 2 by omega) law

end PurePSDCriticalObstruction

end
end LeanCH.DirectCapstone
