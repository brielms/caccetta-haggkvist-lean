import checkpoints.direct_capstone.DirectCH.LoadRigidity

/-! # Eliminating a whole set of vertices at a smaller cutoff

Charge a walk once whenever it enters the retained set T, including a
final return to its starting vertex there. The relation on T connects
two vertices when a path can go from the first to the second without
an intermediate visit to T. If the discarded part is acyclic, each
such row contains a full original row. The least cutoff therefore
controls the price of every set meeting every cycle many times.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
noncomputable section

variable {V : Type*} {D : V → V → Prop} {q k n d : ℕ} {x y z : V}

namespace Visits

variable [DecidableEq V] {T : Finset V}

/-- Length n and exactly k arrivals in T. -/
def walk (D : V → V → Prop) (T : Finset V) : ℕ → ℕ → V → V → Prop
  | 0, k, u, v => u = v ∧ k = 0
  | n + 1, k, u, v => ∃ t j, D u t ∧ k = (if t ∈ T then 1 else 0) + j ∧ walk D T n j t v

/-- Every positive closed walk has more than k arrivals in T. -/
def Many (D : V → V → Prop) (T : Finset V) (k : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ j, j ≤ k → ∀ u, ¬ walk D T n j u u

/-- The first subsequent visit to T. -/
def trace (D : V → V → Prop) (T : Finset V) (x y : T) : Prop :=
  ∃ n, walk D T n 1 x y

lemma walk.append {a b : ℕ} (h : walk D T n a x y) (g : walk D T d b y z) :
    walk D T (n + d) (a + b) x z := by
  induction n generalizing a x with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    simpa using g
  | succ n ih =>
    obtain ⟨u, j, e, eq, w⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, j + b, e, by rw [eq, add_assoc], ih w⟩

lemma walk.underlying (w : walk D T n k x y) : hasWalk D n x y ∧ k ≤ n := by
  induction n generalizing x k with
  | zero => exact ⟨w.1, w.2.le⟩
  | succ n ih =>
    obtain ⟨z, r, e, eq, rest⟩ := w
    obtain ⟨p, l⟩ := ih rest
    exact ⟨⟨_, e, p⟩, by split at eq <;> omega⟩

lemma zero_visits (w : hasWalk (fun u v => D u v ∧ v ∉ T) n x y) :
    walk D T n 0 x y := by
  induction n generalizing x with
  | zero => exact ⟨w, rfl⟩
  | succ n ih =>
    obtain ⟨z, ⟨e, hz⟩, tail⟩ := w
    exact ⟨z, 0, e, by simp [hz], ih tail⟩

lemma lift {a b : T} (h : hasWalk (trace D T) k a b) :
    ∃ n, walk D T n k a b := by
  induction k generalizing a with
  | zero => exact ⟨0, congrArg Subtype.val (show a = b from h), rfl⟩
  | succ k ih =>
    obtain ⟨u, ⟨d, path⟩, tail⟩ := h
    obtain ⟨n, w⟩ := ih tail
    exact ⟨d + n, by rw [Nat.add_comm k]; exact path.append w⟩

theorem Many.free (h : Many D T k) : IsQFree (trace D T) k := by
  intro j pos le u w
  obtain ⟨d, p⟩ := lift w
  exact h d (pos.trans p.underlying.2) _ le u p

variable [Fintype V]

/-- A vertex either has no discarded successors or reaches
a sink of the discarded part. All successors of that sink are retained. -/
theorem Many.full_exits (h : Many D T k) (i : V) :
    ∃ u, ∀ y, D u y → ∃ j : T, j.val = y ∧ ∃ n, walk D T n 1 i j := by
  classical
  by_cases edge : ∃ v, D i v ∧ v ∉ T
  · let E := fun a b => D a b ∧ b ∉ T
    have free : IsQFree E Tᶜ.card := by
      intro n hn _ x path
      exact h n hn 0 (Nat.zero_le _) x (zero_visits path)
    obtain ⟨v, e, no⟩ := edge
    obtain ⟨u, _, ⟨d, _, p⟩, sink⟩ := CycleExterior.reachable_sink free i Tᶜ le_rfl
      ⟨v, mem_compl.mpr no, e, no⟩
    refine ⟨u, fun y uy => ?_⟩
    have hy : y ∈ T := Classical.byContradiction fun hy => sink y (mem_compl.mpr hy) ⟨uy, hy⟩
    have step : walk D T 1 1 u y := ⟨y, 0, uy, by simp [hy], rfl, rfl⟩
    exact ⟨⟨y, hy⟩, rfl, d + 1, (zero_visits p).append step⟩
  refine ⟨i, fun y e => ?_⟩
  have hy : y ∈ T := Classical.byContradiction fun hn => edge ⟨y, e, hn⟩
  exact ⟨⟨y, hy⟩, rfl, 1, y, 0, e, by simp [hy], rfl, rfl⟩

theorem Many.unit_row [DecidableRel D] (h : Many D T k)
    (w : V → ℝ) (pos : ∀ i, 0 < w i) (rows : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j)
    [DecidableRel (trace D T)] (i : T) :
    1 ≤ ∑ j ∈ outN (trace D T) i, w j.val := by
  obtain ⟨u, hu⟩ := h.full_exits i
  let f := Function.Embedding.subtype (fun i => i ∈ T)
  have sub : outN D u ⊆ (outN (trace D T) i).map f := by
    intro y hy
    obtain ⟨j, eq, tr⟩ := hu y (mem_outN.mp hy)
    exact mem_map.mpr ⟨j, mem_outN.mpr tr, eq⟩
  have le := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (pos j).le)
  rw [sum_map] at le
  exact (rows u).trans le

/-- A nonempty discarded part has a source. Consequently a pair
of incoming rows from T inherits the same full exit set. -/
theorem Many.source (h : Many D T k) (proper : T ≠ univ) :
    ∃ u ∉ T, ∀ i, D i u → i ∈ T := by
  classical
  let S := Tᶜ
  let E := fun x y => D x y ∧ y ∉ T
  have free : IsQFree E S.card := by
    intro n hn _ x path
    exact h n hn 0 (Nat.zero_le _) x (zero_visits path)
  have ne : S.Nonempty := by
    by_contra bad
    apply proper
    ext x
    exact iff_of_true (Classical.byContradiction fun no => bad ⟨x, mem_compl.mpr no⟩)
      (mem_univ x)
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have sub := isQFree_subtype (isQFree_revAdj free) (fun i => i ∈ S)
  obtain ⟨i, none⟩ := exists_sink_of_isQFree (card_pos.mpr ne) le_rfl (isQFree_transport e sub)
  have miss : (e.symm i).val ∉ T := mem_compl.mp (e.symm i).property
  refine ⟨_, miss, fun j p => ?_⟩
  by_contra no
  let z : S := ⟨j, mem_compl.mpr no⟩
  apply none (e z)
  rw [e.symm_apply_apply]
  exact ⟨p, miss⟩

theorem Many.shared [DecidableRel D] (h : Many D T k)
    (proper : T ≠ univ) (inc : ∀ i, 2 ≤ (inN D i).card)
    (w : V → ℝ) (rows : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j)
    [DecidableRel (trace D T)] :
    ∃ (x y : T) (S : Finset T), x ≠ y ∧ 1 ≤ (∑ j ∈ S, w j.val) ∧
      S ⊆ outN (trace D T) x ∧ S ⊆ outN (trace D T) y := by
  classical
  obtain ⟨u, miss, enter⟩ := h.source proper
  obtain ⟨r, all⟩ := h.full_exits u
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (inc u)
  let f := Function.Embedding.subtype (fun i => i ∈ T)
  let S := univ.filter fun j : T => D r j
  have eq : S.map f = outN D r := by
    apply Subset.antisymm
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      exact mem_outN.mpr (mem_filter.mp hi).2
    intro j hj
    have e := mem_outN.mp hj
    obtain ⟨i, hi, _⟩ := all _ e
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ e⟩, hi⟩
  have reach (a : T) (e : D a u) : S ⊆ outN (trace D T) a := by
    intro j hj
    obtain ⟨i, hi, n, path⟩ := all j (mem_filter.mp hj).2
    have same : i = j := Subtype.ext hi
    subst i
    exact mem_outN.mpr ⟨n + 1, u, 1, e, by simp [miss], path⟩
  let a : T := ⟨x, enter x (mem_inN.mp hx)⟩
  let c : T := ⟨y, enter y (mem_inN.mp hy)⟩
  refine ⟨a, c, S, fun eq => xy (congrArg Subtype.val eq), ?_,
    reach a (mem_inN.mp hx), reach c (mem_inN.mp hy)⟩
  have low := rows r
  rw [← eq, sum_map] at low
  exact low

end Visits

variable [Fintype V] [DecidableEq V] [DecidableRel D] {w : V → ℝ} {T : Finset V}

/-- At any smaller cutoff, the retained set pays for its full
first-return loads and the selected vertex's own mass. -/
theorem First.trace_bound (F : First D q w) (lt : k < q) (ne : T.Nonempty)
    (many : Visits.Many D T k) [DecidableRel (Visits.trace D T)] :
    ∃ i : T, 1 ≤ (∑ j ∈ outN (Visits.trace D T) i, w j.val) ∧
      w i + (k : ℝ) * (∑ j ∈ outN (Visits.trace D T) i, w j.val) ≤ ∑ j ∈ T, w j := by
  let _ : Nonempty T := ne.to_subtype
  obtain ⟨i, h⟩ := F.prior.outward lt many.free (fun j => w j) (fun j => F.pos j)
  rw [sum_coe_sort T w] at h
  exact ⟨i, many.unit_row w F.pos F.fits.2 i, h⟩

/-- If every positive closed walk visits T at least k+1 times, its
total mass is at least k plus the price of some member of T. -/
theorem First.visit_bound (F : First D q w) (lt : k < q) (ne : T.Nonempty)
    (many : Visits.Many D T k) :
    ∃ i ∈ T, w i + (k : ℝ) ≤ ∑ j ∈ T, w j := by
  classical
  obtain ⟨i, lo, h⟩ := F.trace_bound lt ne many
  exact ⟨i, i.property, by linarith only [h,
    mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩

/-- Every proper retained set at a smaller cutoff k ≥ 2 admits a
strict witness, because its trace has two rows sharing a unit of mass. -/
theorem First.strict_visit [Nonempty V] (F : First D q w) (hk : 2 ≤ k) (lt : k < q)
    (proper : T ≠ univ) (many : Visits.Many D T k) :
    ∃ i ∈ T, w i + (k : ℝ) < ∑ j ∈ T, w j := by
  classical
  obtain ⟨_, _, _, B, _⟩ := F.balanced
  obtain ⟨x, y, S, ne, mass, xs, ys⟩ :=
    many.shared proper (fun i => B.branch i) w F.fits.2
  let _ : Nonempty T := ⟨x⟩
  obtain ⟨i, hi⟩ := F.prior.shared_strict hk lt many.free (fun j => w j) (fun j => F.pos _)
    (many.unit_row w F.pos F.fits.2) ne mass xs ys
  rw [sum_coe_sort T w] at hi
  exact ⟨i, i.property, hi⟩

end
end LeanCH.DirectCapstone.UnitLoads
