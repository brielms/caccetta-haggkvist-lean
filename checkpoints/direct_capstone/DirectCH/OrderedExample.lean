import checkpoints.direct_capstone.DirectCH.EnergyExample

/-! # A prime obstruction to simple directions

Strictly positive dual prices exclude the original linear certificate.
Comparing shortfalls at nested rows restores descent on the same graph.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy.Eleven
open Finset Faces
noncomputable section
set_option maxHeartbeats 1800000

private abbrev V := Fin 11

private def mask : V → ℕ := ![16, 1765, 1785, 2033, 352, 576, 1536, 33, 1762, 1025, 129]

def edge (i j : Fin 11) : Prop := (mask i).testBit j.val = true

instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((mask i).testBit j.val = true))

theorem free : IsQFree edge 3 := by
  have loop : ∀ i, ¬ edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  have three : ∀ i j k, edge i j → edge j k → ¬ edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j k e f (eq ▸ g)

theorem maximal : ShortReturnComplete edge 3 := by
  have h : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases h i j with e | e | e | ⟨k, f, g⟩
  · exact .inl e
  · exact .inr ⟨0, by decide, e⟩
  · exact .inr ⟨1, by decide, j, e, rfl⟩
  exact .inr ⟨2, by decide, k, f, j, g, rfl⟩

theorem strong : StronglyConnected edge := by
  let next : V → V := ![4,2,3,5,8,6,9,0,1,10,7]
  have step : ∀ i, edge i (next i) := by unfold next; decide +kernel
  have cover : ∀ i j : V, ∃ k : V, next^[k.val] i = j := by unfold next; decide +kernel
  have walk (k : ℕ) (i : V) : hasWalk edge k i (next^[k] i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ⟨_, step i, ih _⟩
  intro i j
  obtain ⟨k, rfl⟩ := cover i j
  exact ⟨_, walk k.val i⟩

private def distinguishes (i j k : V) : Prop :=
  ¬ ((edge i k ↔ edge j k) ∧ (edge k i ↔ edge k j))

private instance decSep (i j k : V) : Decidable (distinguishes i j k) := by
  unfold distinguishes
  infer_instance

theorem prime (S : Finset (Fin 11)) (size : 2 ≤ S.card)
    (ext : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, (edge i k ↔ edge j k) ∧ (edge k i ↔ edge k j)) :
    S = univ := by
  have force (i j k : V) (hi : i ∈ S) (hj : j ∈ S) (split : distinguishes i j k) : k ∈ S :=
    Classical.byContradiction fun miss => split (ext i hi j hj k miss)
  let a := fun i : V => if i = 0 then (1 : V) else 0
  have reach : ∀ i j : V, i ≠ j → j ≠ a i →
      ∃ k, distinguishes i j k ∧ (k = a i ∨ distinguishes i k (a i)) := by
    unfold a
    decide +kernel
  have aux (i : V) (hi : i ∈ S) : a i ∈ S := by
    obtain ⟨j, mem⟩ := card_pos.mp (by have := card_erase_add_one hi; omega : 0 < (S.erase i).card)
    obtain ⟨ne, hj⟩ := mem_erase.mp mem
    by_cases eq : j = a i
    · exact eq ▸ hj
    obtain ⟨k, split, next⟩ := reach i j ne.symm eq
    have hk := force i j k hi hj split
    rcases next with h | h
    · exact h ▸ hk
    exact force i k _ hi hk h
  have zero : (0 : V) ∈ S := by
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S.card)
    by_cases eq : i = 0
    · exact eq ▸ hi
    simpa [a, eq] using aux i hi
  have one : (1 : V) ∈ S := by simpa [a] using aux 0 zero
  have all : ∀ i : V, i = 0 ∨ i = 1 ∨ distinguishes 0 1 i := by decide +kernel
  apply eq_univ_iff_forall.mpr
  intro i
  rcases all i with rfl | rfl | h
  · exact zero
  · exact one
  exact force _ _ _ zero one h

private def x : V → ℤ := ![96,3,3,3,96,111,63,111,3,111,111]
private def z : V → ℤ := ![79,1,1,32,1,1,1,1,33,1,23]

private theorem kernel (a : V → ℝ) (out : ∀ i, (∑ j ∈ outN edge i, a j) = 0)
    (miss : ∀ i, (∑ j ∈ noneAt edge i, a j) = 0) :
    ∀ i, a i = 0 := by
  have h8 : a 8 = 0 := by
    have h := miss 2
    rw [show noneAt edge 2 = {8} by decide +kernel] at h
    simpa using h
  have h1 : a 1 = 0 := by
    have h := miss 3
    rw [show noneAt edge 3 = {1} by decide +kernel] at h
    simpa using h
  have h4 : a 4 = 0 := by
    have h := out 0
    rw [show outN edge 0 = {4} by decide +kernel] at h
    simpa using h
  have h3 : a 3 = 0 := by
    have h := miss 1
    rw [show noneAt edge 1 = {3,4} by decide +kernel] at h
    simpa [h4] using h
  have h7 : a 7 = 0 := by
    have h := miss 9
    rw [show noneAt edge 9 = {4,7} by decide +kernel] at h
    simpa [h4] using h
  have h5 : a 5 = 0 := by
    have h := miss 10
    rw [show noneAt edge 10 = {4,5} by decide +kernel] at h
    simpa [h4] using h
  have h6 : a 6 = 0 := by
    have h := out 4
    rw [show outN edge 4 = {5,6,8} by decide +kernel] at h
    simpa [h5,h8] using h
  have h9 : a 9 = 0 := by
    have h := out 5
    rw [show outN edge 5 = {6,9} by decide +kernel] at h
    simpa [h6] using h
  have h10 : a 10 = 0 := by
    have h := out 6
    rw [show outN edge 6 = {9,10} by decide +kernel] at h
    simpa [h9] using h
  have h0 : a 0 = 0 := by
    have h := out 7
    rw [show outN edge 7 = {0,5} by decide +kernel] at h
    simpa [h5] using h
  have h2 : a 2 = 0 := by
    have h := miss 8
    rw [show noneAt edge 8 = {0,2} by decide +kernel] at h
    simpa [h0] using h
  intro i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10

theorem no_plain : ¬ ∃ d v r, Direction 3 edge d v r := by
  apply no_direction le_rfl (fun i => (x i : ℝ)) (fun i => (z i : ℝ))
  · intro i
    have h : ∀ j, 0 < x j := by decide +kernel
    exact_mod_cast h i
  · intro i
    have h : ∀ j, 0 < z j := by decide +kernel
    exact_mod_cast h i
  · intro j
    have h : ∀ a, (∑ i ∈ noneAt edge a, x i) = 3 * ∑ i ∈ inN edge a, z i := by decide +kernel
    rw [show ((3 : ℕ) : ℝ) * ((3 : ℕ) - (2 : ℝ)) = 3 by norm_num]
    exact_mod_cast h j
  · intro i
    have h : ∀ a, (∑ j, z j) - z a < ∑ j ∈ outN edge a, x j := by decide +kernel
    exact_mod_cast h i
  exact kernel

private def block {n : ℕ} (f : Fin n → V) (i j : Fin n) := edge (f i) (f j)
private instance {n : ℕ} (f : Fin n → V) : DecidableRel (block f) :=
  fun i j => inferInstanceAs (Decidable (edge (f i) (f j)))

private abbrev fourD := block ![0,4,6,10]

private lemma four : Safe 3 fourD := by
  let d : Fin 4 → ℤ := ![1,1,1,1]
  apply safe_three_int d ![1,1,1,1]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      (∃ j, ∀ l, fourD j l → l = i) := by
    unfold d
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact last h0 hx hi ht

private abbrev fiveAD := block ![0,4,6,8,10]

private lemma fiveA : Safe 3 fiveAD := by
  let d : Fin 5 → ℤ := ![0,0,-1,1,0]
  apply safe_three_int d ![0,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits fiveAD fourD ![0,1,2,4] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via four h0 hx hi ht

private abbrev fiveBD := block ![0,4,6,7,10]

private lemma fiveB : Safe 3 fiveBD := by
  let d : Fin 5 → ℤ := ![-1,0,0,1,0]
  apply safe_three_int d ![1,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits fiveBD fourD ![0,1,2,4] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via four h0 hx hi ht

private abbrev fiveCD := block ![0,4,6,9,10]

private lemma fiveC : Safe 3 fiveCD := by
  let d : Fin 5 → ℤ := ![0,0,0,1,-1]
  apply safe_three_int d ![0,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits fiveCD fourD ![0,1,2,4] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via four h0 hx hi ht

private abbrev sixAD := block ![0,4,6,7,8,10]

private lemma sixA : Safe 3 sixAD := by
  let d : Fin 6 → ℤ := ![0,1,-1,3,3,0]
  apply safe_three_transfer d ![3,0,1,2,0,0] ![0,0,0,3,0,0] 5
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      (∃ j, ∀ l, sixAD j l → l = i) ∨
      Fits sixAD fiveAD ![0,1,2,4,5] i ∨
      Fits sixAD fiveBD ![0,1,2,3,5] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  rcases branch i hp with h0 | h1 | h2
  · exact last h0 hx hi ht
  · exact via fiveA h1 hx hi ht
  · exact via fiveB h2 hx hi ht

private abbrev sixBD := block ![0,4,6,8,9,10]

private lemma sixB : Safe 3 sixBD := by
  let d : Fin 6 → ℤ := ![0,0,-1,1,0,0]
  apply safe_three_int d ![0,0,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits sixBD fiveCD ![0,1,2,4,5] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via fiveC h0 hx hi ht

private abbrev sevenAD := block ![0,4,6,7,8,9,10]

private lemma sevenA : Safe 3 sevenAD := by
  let d : Fin 7 → ℤ := ![0,0,0,0,0,1,-1]
  apply safe_three_int d ![0,0,0,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits sevenAD sixAD ![0,1,2,3,4,6] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via sixA h0 hx hi ht

private abbrev sevenBD := block ![0,4,5,6,8,9,10]

private lemma sevenB : Safe 3 sevenBD := by
  let d : Fin 7 → ℤ := ![0,0,1,-1,0,0,0]
  apply safe_three_int d ![0,0,0,0,0,0,0]
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits sevenBD sixBD ![0,1,3,4,5,6] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via sixB h0 hx hi ht

private abbrev eightD := block ![0,4,5,6,7,8,9,10]

private lemma eight : Safe 3 eightD := by
  let d : Fin 8 → ℤ := ![0,0,1,0,1,0,0,0]
  apply safe_three_transfer d ![1,0,1,0,0,0,1,0] ![0,0,2,1,0,0,0,0] 5
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits eightD sevenAD ![0,1,3,4,5,6,7] i ∨
      Fits eightD sevenBD ![0,1,2,3,5,6,7] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  rcases branch i hp with h0 | h1
  · exact via sevenA h0 hx hi ht
  · exact via sevenB h1 hx hi ht

theorem safe : Safe 3 edge := by
  let d : Fin 11 → ℤ := ![0,1,0,0,0,0,0,0,0,0,0]
  apply safe_three_transfer d ![1,0,0,0,0,0,0,0,0,0,0] ![0,0,0,0,0,1,1,0,0,0,0] 8
    (by unfold d; decide +kernel)
  have branch : ∀ i, 0 < d i →
      Fits edge eightD ![0,4,5,6,7,8,9,10] i := by
    unfold d Fits
    decide +kernel
  intro i hp w hx hi t ht
  have h0 := branch i hp
  exact via eight h0 hx hi ht

theorem corrected : AlignedClosed.Scalar 3 edge :=
  scalar_of_clipped le_rfl (fun k hk le => free k hk (by omega))
    (fun w hw => safe w hw 1 zero_le_one)

end
end LeanCH.DirectCapstone.NonedgeEnergy.Eleven
