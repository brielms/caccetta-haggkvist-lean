import checkpoints.ch3_through_47.RowOrders

/-!
# Elementary Certificate-Free `CH(3)` Through Order `n ≤ 47`

Public entrypoint for the standalone elementary proof of the Caccetta–Häggkvist
conjecture at cutoff `q = 3` (`n ≤ 3r`) through order `n ≤ 47` (plus rounded
orders `n ≤ 83` when `n ≡ 2 (mod 3)` and `n ≤ 121` when `n ≡ 1 (mod 3)`),
together with the elementary cubic degree bound `171351 / 500000 = 0.342702`.

All end theorems are stated directly in the repository's original `CH.*`
definitions (`CH.Digraph`, `CH.Loopless`, `CH.MinOutdegreeAtLeast`,
`CH.HasDirectedCycleAtMost`, `CH.ceilDiv`) with zero `sorry`, zero
`native_decide`, and axioms pinned strictly to
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace LeanCH.CH3Through47.Public

/-- Elementary certificate-free `CH(3)` for every loopless digraph of order `1 ≤ n ≤ 47`
with minimum outdegree `r ≥ 1` and `n ≤ 3r`. -/
theorem literal_CH3_through_47 {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r) (small : n ≤ 47) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  LeanCH.CH3Through47.literal_CH3_through_47 hn hr loop deg size small

/-- Elementary certificate-free `CH(3)` for all `n ≤ 47`, `n ≤ 83` (`n ≡ 2 (mod 3)`),
and `n ≤ 121` (`n ≡ 1 (mod 3)`), with `n ≤ 3r`. -/
theorem literal_CH3_of_rounded_orders {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (h : n ≤ 47 ∨ (n % 3 = 2 ∧ n ≤ 83) ∨ (n % 3 = 1 ∧ n ≤ 121)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  LeanCH.CH3Through47.literal_CH3_of_rounded_orders hn hr loop deg size h

/-- Variable rational row-expansion test for `CH(3)` with purely arithmetic local premise. -/
theorem literal_CH3_of_integer_ratio {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) {t : ℝ} (tp : 0 ≤ t)
    (child : ∀ m d : ℕ, 0 < m → m ≤ r →
      500000 * d + 171351 ≤ 171351 * m → t * m + d ≤ (m : ℝ))
    (gap : (1 + t ^ 2) * ((n : ℝ) - 1 - 2 * r) < 2 * t * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  LeanCH.CH3Through47.literal_CH3_of_integer_ratio hn hr loop deg tp child gap

/-- Elementary `171351 / 500000 = 0.342702` minimum-outdegree bound on `3`-free digraphs. -/
theorem order_342702 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 3) {r : ℕ}
    (deg : ∀ i, r ≤ (outN D i).card) :
    500000 * r + 171351 ≤ 171351 * Fintype.card V :=
  LeanCH.CH3Through47.PathPrune.order_342702 hf deg

/-- Literal `CH` consequence of the elementary `171351 / 500000 = 0.342702` degree bound. -/
theorem literal_CH3_342702 {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (density : 171351 * n < 500000 * r + 171351) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  LeanCH.CH3Through47.literal_CH3_342702 hn hr hloop hmin density

/-- Literal `CH` consequence of the exact unrounded cubic polynomial bound. -/
theorem literal_CH3_of_cubic {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (density : 7 * r ^ 2 * (n - 1) + 2 * (n - 1) ^ 3 < 2 * r ^ 3 + 8 * r * (n - 1) ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  LeanCH.CH3Through47.literal_CH3_of_cubic hn hr hloop hmin density

/-- Satisfiability witness: a directed 3-cycle satisfies all hypotheses of `literal_CH3_through_47`. -/
example : CH.HasDirectedCycleAtMost (fun u v => decide (v = (u + 1) % 3)) 3 (CH.ceilDiv 3 1) := by
  refine literal_CH3_through_47 (by decide) (by decide) ?_ ?_ (by decide) (by decide)
  · intro v hv
    interval_cases v <;> decide
  · intro v _
    exact ⟨[(v + 1) % 3], rfl, List.nodup_singleton _, fun w hw => by
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨Nat.mod_lt _ (by decide), by simp⟩⟩

end LeanCH.CH3Through47.Public

/-- info: 'LeanCH.CH3Through47.Public.literal_CH3_through_47' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.literal_CH3_through_47

/-- info: 'LeanCH.CH3Through47.Public.literal_CH3_of_rounded_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.literal_CH3_of_rounded_orders

/-- info: 'LeanCH.CH3Through47.Public.literal_CH3_of_integer_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.literal_CH3_of_integer_ratio

/-- info: 'LeanCH.CH3Through47.Public.order_342702' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.order_342702

/-- info: 'LeanCH.CH3Through47.Public.literal_CH3_342702' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.literal_CH3_342702

/-- info: 'LeanCH.CH3Through47.Public.literal_CH3_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.CH3Through47.Public.literal_CH3_of_cubic
