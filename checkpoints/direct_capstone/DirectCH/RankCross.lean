import checkpoints.direct_capstone.DirectCH.RankProfile

/-! # Two comparisons along a chain of ranks

A rise of more than Lk along L steps requires a step rising by
more than k. An initial fall of more than Lk either leaves a fall
of more than k at the end or requires such a rise at a later step.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

/-- For every trial sequence from x ending below c(i,x), at least
one transition asks for too small a rank. -/
def Crossing (e : Equiv.Perm I) (m L : ℕ) (d c : I → ℕ → ℕ) : Prop :=
  ∀ i x, x < m → ∀ y : ℕ → ℕ, y 0 = x → (∀ t ≤ L, y t < m) → y L < c i x →
    ∃ t < L, y (t + 1) < d ((e ^ t) i) (y t)

private def forward (e : Equiv.Perm I) (m : ℕ) (d : I → ℕ → ℕ) (k t : ℕ) :=
  (grid I m).filter fun z => ((e ^ t) z.1, z.2 + t * k) ∈ high m d k

private def back (e : Equiv.Perm I) (m : ℕ) (d : I → ℕ → ℕ) (L k t : ℕ) :=
  (grid I m).filter fun z => L * k < z.2 ∧
    ((e ^ (t+1)) z.1, z.2 - (L*k+1) + t*k) ∈ high m d k

private lemma forward_le (e : Equiv.Perm I) (m : ℕ) (d : I → ℕ → ℕ) (k t : ℕ) :
    (forward e m d k t).card ≤ (high m d k).card := by
  apply card_le_card_of_injOn (fun z => ((e ^ t) z.1, z.2 + t * k))
  · exact fun _ hz => (mem_filter.mp hz).2
  intro x _ y _ eq
  exact Prod.ext ((e ^ t).injective (congrArg Prod.fst eq))
    (Nat.add_right_cancel (congrArg Prod.snd eq))

private lemma back_le (e : Equiv.Perm I) (m : ℕ) (d : I → ℕ → ℕ) (L k t : ℕ) :
    (back e m d L k t).card ≤ (high m d k).card := by
  apply card_le_card_of_injOn
    (fun z => ((e ^ (t+1)) z.1, z.2 - (L*k+1) + t*k))
  · exact fun _ hz => (mem_filter.mp hz).2.2
  intro x hx y hy eq
  have h1 := (mem_filter.mp hx).2.1
  have h2 := (mem_filter.mp hy).2.1
  have h3 : x.2 - (L*k+1) = y.2 - (L*k+1) := Nat.add_right_cancel (congrArg Prod.snd eq)
  exact Prod.ext ((e ^ (t+1)).injective (congrArg Prod.fst eq)) (by omega)

theorem Crossing.high_count (P : Crossing e m L d c)
    (cap : ∀ i x, x < m → c i x ≤ m) (k : ℕ) :
    (high m c (L * k)).card ≤ L * (high m d k).card := by
  let A := forward e m d k
  have sub : high m c (L*k) ⊆ (range L).biUnion A := by
    rintro ⟨i, x⟩ hx
    obtain ⟨xm, h⟩ := high_mem.mp hx
    let y (t : ℕ) := x + t*k
    have fits (t) (le : t ≤ L) : y t < m :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right k le) _)
        (h.trans_le (cap i x xm))
    obtain ⟨t, lt, step⟩ := P i x xm y (by simp [y]) fits h
    refine mem_biUnion.mpr ⟨t, mem_range.mpr lt, mem_filter.mpr ⟨grid_mem.mpr xm,
      high_mem.mpr ⟨fits t lt.le, ?_⟩⟩⟩
    change x + t*k + k < d ((e ^ t) i) (x + t*k)
    simpa only [y, Nat.add_mul, one_mul, add_assoc] using step
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := range L) (fun t _ => forward_le e m d k t)

theorem Crossing.low_count (P : Crossing e m L d c) (pos : 0 < L) (k : ℕ) :
    (low m d (L * k)).card ≤ (low m c k).card + (L - 1) * (high m d k).card := by
  let A := back e m d L k
  have sub : low m d (L*k) ⊆ low m c k ∪ (range (L - 1)).biUnion A := by
    rintro ⟨i, x⟩ hx
    obtain ⟨xm, h⟩ := low_mem.mp hx
    by_cases endLow : c i x + k < x
    · exact mem_union_left _ (low_mem.mpr ⟨xm, endLow⟩)
    have big : L*k < x := (Nat.le_add_left _ _).trans_lt h
    let y : ℕ → ℕ := fun t => if t = 0 then x else x - (L*k+1) + (t-1)*k
    have fits (t) (le : t ≤ L) : y t < m := by
      have a := Nat.mul_le_mul_right k (show t-1 ≤ L by omega)
      change x < m at xm
      unfold y
      split <;> omega
    have last : y L < c i x := by
      rw [show y L = x - (L*k+1) + (L-1)*k from ite_eq_right pos.ne']
      have a : (L-1)*k + k = L*k := by
        rw [← Nat.succ_mul, show (L-1).succ = L by omega]
      omega
    obtain ⟨t, lt, step⟩ := P i x xm y (by simp [y]) fits last
    cases t with
    | zero =>
      have a : x - (L*k+1) < d i x := by simpa [y] using step
      change d i x + L*k < x at h
      omega
    | succ t =>
      refine mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr (by omega),
        mem_filter.mpr ⟨grid_mem.mpr xm, big, high_mem.mpr ⟨?_, ?_⟩⟩⟩)
      · simpa [y] using fits (t+1) lt.le
      change x - (L*k+1) + t*k + k < d ((e ^ (t+1)) i) (x - (L*k+1) + t*k)
      simpa [y, Nat.succ_mul, add_assoc] using step
  apply (card_le_card sub).trans
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  simpa using sum_le_sum (s := range (L-1)) (fun t _ => back_le e m d L k t)

end
end LeanCH.DirectCapstone.RankPath
