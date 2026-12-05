import checkpoints.fisher_ssnc.CdfMoment

namespace LeanCH.Fisher.CdfFlags
open Finset Classical LeanCH.DistFlagN4 LeanCH.DistFlagUniv
noncomputable section

private def incoming (i : ℕ) : ℤ := if i = 4 then 1 else 0

/-- Centered indegree second moment on two extensions of the same root. -/
def indegreeAtom (i j : ℕ) : ℤ :=
  125000000*incoming i*incoming j - 43437500*(incoming i + incoming j) + 15091773

private theorem variance_total {n r : ℕ} (G : CH.Digraph) (hn : 0 < n)
    (hl : CH.Loopless G n) (hd : CH.MinOutdegreeAtLeast G n r)
    (hr : 86659 * n ≤ 250000 * r) (hf : ¬CH.HasDirectedCycleAtMost G n 3)
    (f : Fin n → Fin n → ℕ) (inc : ∀ u w, f u w = 4 ↔ G w u = true) :
    (0 : ℤ) ≤ ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, ∑ z : Fin n, indegreeAtom (f u w) (f u z) := by
  classical
  have count (u : Fin n) : ∑ w : Fin n, incoming (f u w) = (indeg G u : ℤ) := by
    simp [incoming, inc, indeg]
  let term (u : Fin n) : ℤ := 125000000*(indeg G u:ℤ)^2 -
    86875000*(n:ℤ)*indeg G u + 15091773*(n:ℤ)^2
  have inner (u : Fin n) : ∑ w : Fin n, ∑ z : Fin n, indegreeAtom (f u w) (f u z) = term u := by
    simp only [indegreeAtom, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, count]
    simp only [← sum_mul, ← mul_sum, count]
    dsimp [term]
    ring
  have pos : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have moment := mul_le_mul_of_nonneg_right (finite_indegree_moment G hn hl hd hr hf) (sq_nonneg (n:ℝ))
  rw [sum_mul] at moment
  have cancel (u : Fin n) : ((139/400:ℝ) - indeg G u / n)^2 * (n:ℝ)^2 =
      ((139/400:ℝ)*n - indeg G u)^2 := by field_simp
  simp_rw [cancel] at moment
  have asReal (u : Fin n) : (term u : ℝ) =
      125000000*(((139/400:ℝ)*n - indeg G u)^2 - 11033/500000000*(n:ℝ)^2) := by
    dsimp [term]
    push_cast
    ring
  have realSum : (0 : ℝ) ≤ ∑ u : Fin n, (term u : ℝ) := by
    simp_rw [asReal]
    rw [← mul_sum, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
    linarith only [moment]
  have nonneg : (0 : ℤ) ≤ ∑ u : Fin n, term u := by exact_mod_cast realSum
  simp_rw [inner, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  exact mul_nonneg (Int.natCast_nonneg n) nonneg

/-- Add the OAI moment to a one-root SOS without changing the remaining flag blocks. -/
theorem root_with_moment {n r : ℕ} (G : CH.Digraph) (hn : 0 < n)
    (hl : CH.Loopless G n) (hd : CH.MinOutdegreeAtLeast G n r)
    (hr : 86659 * n ≤ 250000 * r) (hf : ¬CH.HasDirectedCycleAtMost G n 3)
    (gram adjusted : BinTree (BinTree ℤ)) (c : ℤ) (hc : 0 ≤ c)
    (entries : ∀ i j, i < 8 → j < 8 →
      (adjusted.get i).get j = (gram.get i).get j + c * indegreeAtom i j)
    (psd : ∀ f : Fin n → ℕ, (∀ w, f w ≤ 7) →
      (0 : ℤ) ≤ ∑ w : Fin n, ∑ z : Fin n, (gram.get (f w)).get (f z)) :
    let f := fun u w : Fin n => pairId3 (distCap G n 3 u w, distCap G n 3 w u)
    (0 : ℤ) ≤ ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      (adjusted.get (f u w)).get (f u z) := by
  classical
  let f (u w : Fin n) := pairId3 (distCap G n 3 u w, distCap G n 3 w u)
  have valid (u w : Fin n) : (distCap G n 3 u w, distCap G n 3 w u) ∈ validPairs3 := by
    refine spec3.hpair_mem _ _ (distCap_le_q ..) (distCap_le_q ..) ?_
    by_cases h : u = w
    · subst w
      exact Or.inl ⟨(distCap_eq_zero_iff G (by decide) u u).mpr rfl,(distCap_eq_zero_iff G (by decide) u u).mpr rfl⟩
    · have a := mt (distCap_eq_zero_iff G (q := 3) (by decide) u w).mp h
      have b := mt (distCap_eq_zero_iff G (q := 3) (by decide) w u).mp (Ne.symm h)
      exact Or.inr ⟨by omega,by omega,distCap_girth (by decide) hl hf h⟩
  have bound (u w : Fin n) : f u w < 7 := spec3.hpairId_lt _ (valid u w)
  have tag (p : ℕ × ℕ) (hp : p ∈ validPairs3) : pairId3 p = 4 ↔ p.2 = 1 := by
    simp [validPairs3] at hp
    rcases hp with h|h|h|h|h|h|h <;> subst p <;> decide
  have inc (u w : Fin n) : f u w = 4 ↔ G w u = true :=
    (tag _ (valid u w)).trans (distCap_eq_one_iff (by decide) hl w u)
  have atEntry (u w z : Fin n) := entries (f u w) (f u z) (by have := bound u w; omega) (by have := bound u z; omega)
  change 0 ≤ ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, ∑ z : Fin n, (adjusted.get (f u w)).get (f u z)
  simp_rw [atEntry, sum_add_distrib, ← mul_sum]
  exact add_nonneg (sum_nonneg (fun u _ => sum_nonneg (fun _ _ => psd (f u) fun w => (bound u w).le)))
    (mul_nonneg hc (variance_total G hn hl hd hr hf f inc))

end
end LeanCH.Fisher.CdfFlags

/-- info: 'LeanCH.Fisher.CdfFlags.root_with_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.Fisher.CdfFlags.root_with_moment
