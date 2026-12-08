import checkpoints.subdiagonal.BallWalkCH45
import checkpoints.subdiagonal.TentKernelCore

/-!
# Tent-kernel (mixed-radius) tilted walk on punctured balls
(`checkpoints/subdiagonal/TentKernelWalk.lean`)

Instantiates `TentKernelCore` with the ball family `puncture D V`.

* `puncture_pack`: in a `q`-free digraph, for `j + k ≤ q`, the vertices whose radius-`j` punctured
  ball contains `w`, the radius-`k` punctured ball of `w`, and `w` itself are pairwise disjoint.
* `tent_walk_order`: uniform depth weights on walk radii `a, …, a + m - 1` with `q = 2a + m + 1`.
  If every vertex has positive scaled margin against `q r`, then `q r < |V|`.
* `tent_clean_order`: clean fan / non-fan profiles on the window with `m ≥ 2` give `q r < |V|`,
  for both parities of `q`, with no out-regularity and no conservation hypothesis.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal

/-- Packing at total radius `j + k ≤ q` in a `q`-free digraph. -/
theorem puncture_pack {D : CH.Digraph} {V : Finset ℕ} {q j k w : ℕ}
    (free : QFree D V q) (hjk : j + k ≤ q) (hw : w ∈ V) :
    ((V.filter fun v => w ∈ puncture D V v j).card : ℝ) + ((puncture D V w k).card : ℝ) + 1 ≤
      (V.card : ℝ) := by
  have hdisj : Disjoint (V.filter fun v => w ∈ puncture D V v j) (puncture D V w k) :=
    disjoint_left.mpr fun u h1 h2 => by
      obtain ⟨m1, hm1, hum1⟩ := mem_biUnion.mp (mem_filter.mp h1).2
      obtain ⟨m2, hm2, hum2⟩ := mem_biUnion.mp h2
      have hw1 := bfs_depth m1 w hum1
      have hw2 := bfs_depth m2 u hum2
      exact free u (m1 + m2) (by have := (mem_Icc.mp hm1).1; omega)
        (by have := (mem_Icc.mp hm1).2; have := (mem_Icc.mp hm2).2; omega)
        (hw1.append hw2)
  have hnot1 : w ∉ V.filter (fun v => w ∈ puncture D V v j) :=
    fun hm => root_not_mem_puncture (mem_filter.mp hm).2
  have hnot2 : w ∉ puncture D V w k := root_not_mem_puncture
  have hsubV : insert w ((V.filter fun v => w ∈ puncture D V v j) ∪ puncture D V w k) ⊆ V :=
    insert_subset hw (union_subset (filter_subset _ _) (fun _ hx => puncture_sub hw hx))
  have hcardV := card_le_card hsubV
  rw [card_insert_of_notMem (by simp [hnot1, hnot2]), card_union_of_disjoint hdisj] at hcardV
  exact_mod_cast hcardV

/-- **Tent walk, margin form.** `q`-free `D` on `V`, uniform depth weights on the `m` walk radii
`a, …, a + m - 1` with `q = 2a + m + 1`, any positive tilt `ψ`. If at every vertex
`ψ(v) · (m (q r - 1) - ∑ |P_{a+2+i}(v)|) < ∑ ψ(P_{a+i}(v))`, then `q r < |V|`. -/
theorem tent_walk_order {D : CH.Digraph} {V : Finset ℕ} {q a m r : ℕ} {ψ : ℕ → ℝ}
    (hm : 0 < m) (hq : q = 2 * a + m + 1) (ne : V.Nonempty) (free : QFree D V q)
    (hψ : ∀ w ∈ V, 0 < ψ w)
    (hmargin : ∀ v ∈ V,
      ψ v * ((m : ℝ) * (((q * r : ℕ) : ℝ) - 1) -
          ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ)) <
        ∑ i ∈ range m, ∑ u ∈ puncture D V v (a + i), ψ u) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast hVcard
  have hmR : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine tent_uniform_no_host (V := V) (Pk := fun k v => puncture D V v k) (ψ := ψ) hm hq
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hψ (fun v hv => ?_)
  have hmV := mul_le_mul_of_nonneg_left hVR hmR
  have hmono := mul_le_mul_of_nonneg_left
    (show (m : ℝ) * ((V.card : ℝ) - 1) -
        ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ) ≤
      (m : ℝ) * (((q * r : ℕ) : ℝ) - 1) -
        ∑ i ∈ range m, ((puncture D V v (a + 2 + i)).card : ℝ) by linarith only [hmV])
    (hψ v hv).le
  exact lt_of_le_of_lt hmono (hmargin v hv)

/-- **Tent walk, clean-profile form.** If every vertex of a `q`-free digraph has a clean fan or
non-fan profile on radii `a, …, a + m + 1` with `m ≥ 2` and `q = 2a + m + 1`, then `q r < |V|`. -/
theorem tent_clean_order {D : CH.Digraph} {V F : Finset ℕ} {q a m r : ℕ}
    (hm : 2 ≤ m) (hq : q = 2 * a + m + 1) (hr : 2 ≤ r) (ne : V.Nonempty) (free : QFree D V q)
    (hprof : ∀ v ∈ V,
      (v ∉ F ∧ TentNonfanProfile (fun k v => puncture D V v k) F a m (r : ℝ) v) ∨
      (v ∈ F ∧ TentFanProfile (fun k v => puncture D V v k) F a m (r : ℝ) v)) :
    q * r < V.card := by
  by_contra hnot
  have hVcard : V.card ≤ q * r := by omega
  have hVR : (V.card : ℝ) ≤ (q : ℝ) * (r : ℝ) := by exact_mod_cast hVcard
  have hr1 : 1 < r := by omega
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  exact tent_clean_no_small_host (V := V) (F := F) (Pk := fun k v => puncture D V v k)
    (r := (r : ℝ)) hm hq hrR hVR
    (fun k v hv => puncture_sub hv) (fun j k hjk w hw => puncture_pack free hjk hw)
    (fun K h1 h2 => exists_markov_stationary ne h1 h2) hprof

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.tent_walk_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_walk_order
/-- info: 'LeanCH.Subdiagonal.tent_clean_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.tent_clean_order
