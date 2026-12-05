import checkpoints.fisher_ssnc.SeymourCompatibility

/-! Finite closed out-balls and the directed power used in the generalized
second-neighborhood argument. A ball started at the open image of a singleton
consists of the endpoints of positive walks. -/

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices reached in at most the given number of arcs from a set. -/
def ball (A : V → V → Prop) : ℕ → Finset V → Finset V
  | 0, S => S
  | n + 1, S => ball A n S ∪ image A (ball A n S)

theorem ball_step (A : V → V → Prop) (n : ℕ) (S : Finset V) :
    ball A n S ⊆ ball A (n+1) S := Finset.subset_union_left

theorem ball_time (A : V → V → Prop) {n k : ℕ} (h : n ≤ k) (S : Finset V) :
    ball A n S ⊆ ball A k S := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact ih.trans (ball_step A _ S)

theorem start_mem (A : V → V → Prop) (n : ℕ) (S : Finset V) : S ⊆ ball A n S :=
  ball_time A (Nat.zero_le n) S

theorem ball_mono {A B : V → V → Prop} (ab : ∀ x y, A x y → B x y)
    {S T : Finset V} (st : S ⊆ T) (n : ℕ) : ball A n S ⊆ ball B n T := by
  induction n with
  | zero => exact st
  | succ n ih =>
    exact Finset.union_subset_union ih ((image_relation_mono ab _).trans (image_mono B ih))

theorem ball_union (A : V → V → Prop) (n : ℕ) (S T : Finset V) :
    ball A n (S ∪ T) = ball A n S ∪ ball A n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ball, ih, image_union]
    ext x
    simp only [Finset.mem_union]
    tauto

theorem ball_empty (A : V → V → Prop) (n : ℕ) : ball A n ∅ = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ball, ih]

theorem ball_add (A : V → V → Prop) (n k : ℕ) (S : Finset V) :
    ball A (n+k) S = ball A k (ball A n S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun U => U ∪ image A U) ih

theorem ball_split (A : V → V → Prop) (n : ℕ) (S : Finset V) :
    ball A (n+1) S = S ∪ ball A n (image A S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ball A (n+1) S ∪ image A (ball A (n+1) S) = _
    rw [ih, image_union]
    have h := start_mem A n (image A S)
    ext x
    simp only [ball, Finset.mem_union]
    tauto

/-- No positive closed walk of length at most q. -/
def ShortFree (A : V → V → Prop) (q : ℕ) : Prop :=
  ∀ v n, n < q → v ∉ ball A n (image A {v})

theorem ShortFree.mono {A B : V → V → Prop} {q : ℕ} (h : ShortFree A q)
    (ba : ∀ x y, B x y → A x y) : ShortFree B q := by
  intro v n hn hv
  exact h v n hn (ball_mono ba (image_relation_mono ba _) n hv)

/-- The directed graph power, excluding the starting vertex. -/
def power (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  v ∈ ball A m {u} ∧ v ≠ u

theorem power_oriented {A : V → V → Prop} {m q : ℕ} (free : ShortFree A q)
    (bound : 2 * m ≤ q) : ∀ u v, power A m u v → ¬ power A m v u := by
  intro u v uv vu
  cases m with
  | zero =>
    exact uv.2 (Finset.mem_singleton.mp uv.1)
  | succ k =>
    have hit := uv.1
    rw [ball_split] at hit
    have pos := (Finset.mem_union.mp hit).resolve_left (fun h => uv.2 (Finset.mem_singleton.mp h))
    apply free u (k+(k+1)) (by omega)
    rw [ball_add]
    exact ball_mono (fun _ _ h => h) (Finset.singleton_subset_iff.mpr pos) _ vu.1

omit [Fintype V] [DecidableEq V] in
def mass (w : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, w i

omit [Fintype V] [DecidableEq V] in
theorem mass_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (h : S ⊆ T) :
    mass w S ≤ mass w T := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)

omit [Fintype V] in
theorem mass_diff (w : V → ℝ) {S T : Finset V} (st : S ⊆ T) :
    mass w (T \ S) = mass w T - mass w S := by
  unfold mass
  linarith only [Finset.sum_sdiff st (f := w)]

omit [DecidableEq V] in
theorem mass_weight (w : V → ℝ) (P : V → Prop) :
    weight w P = mass w (Finset.univ.filter P) := by
  simp [weight, mass, Finset.sum_filter, bit, mul_ite]

/-- OAI pruning applied to the directed m-th power supplies a vertex whose
outer m layers carry at least as much weight as its inner m layers. -/
theorem power_seymour [Nonempty V] {A : V → V → Prop} {m q : ℕ}
    (free : ShortFree A q) (bound : 2 * m ≤ q) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v, mass w (ball A m {v}) - mass w {v} ≤
      mass w (ball A (2*m) {v}) - mass w (ball A m {v}) := by
  obtain ⟨v, hv⟩ := weighted_seymour_from_project (power_oriented free bound) w hw
  simp only [add_zero, zero_mul, one_mul] at hv
  rw [mass_weight, mass_weight] at hv
  have first : Finset.univ.filter (power A m v) = ball A m {v} \ {v} := by
    ext x
    simp [power]
  have second : Finset.univ.filter (Second (power A m) v) ⊆
      ball A (2*m) {v} \ ball A m {v} := by
    intro x hx
    obtain ⟨ne, no, u, vu, ux⟩ := (Finset.mem_filter.mp hx).2
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, fun hx => no ⟨hx, ne.symm⟩⟩
    rw [two_mul, ball_add]
    exact ball_mono (fun _ _ h => h) (Finset.singleton_subset_iff.mpr vu.1) _ ux.1
  rw [first, mass_diff w (start_mem A m {v})] at hv
  exact ⟨v, (hv.trans (mass_mono hw second)).trans_eq (mass_diff w (ball_time A (by omega) {v}))⟩

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.power_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.power_seymour
