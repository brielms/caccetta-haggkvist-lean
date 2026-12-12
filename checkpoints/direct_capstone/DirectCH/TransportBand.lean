import checkpoints.direct_capstone.DirectCH.TransportAffinity

/-! # Reciprocal prices on the two disjoint distance bands -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

/-- The two arcs are in forward order, separated by t and q-1-t steps. -/
def partners (D : V → V → Prop) (q t : ℕ) (e z : V × V) : Prop :=
  hasWalk D t e.2 z.1 ∧ hasWalk D (q - 1 - t) z.2 e.1

def request (u v : V → ℝ) (e : V × V) := u e.1 * v e.2

def Earns (D : V → V → Prop) [DecidableRel D] (q t : ℕ) (u v : V → ℝ) (d : ℝ) : Prop :=
  Pays (partners D q t) (arrows D) (arrows D) (request u v) (request u v) d

theorem Earns.bound {d : ℝ} (pay : Earns D q t u v d)
    (hf : IsQFree D q) (ht : t ∈ positions q) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) :
    d ≤ pairMass u (band D q t) + pairMass v (band D q t) := by
  classical
  let S := arrows D
  let E := band D q t
  let J := hasWalk D t
  obtain ⟨h, H⟩ := prices J S E pv (fun i => (pu i).le)
  obtain ⟨g, G⟩ := prices (revAdj J) (flipSet S) (flipSet E) pu (fun i => (pv i).le)
  have ok : ∀ e ∈ S, ∀ z ∈ S, partners D q t e z → 1 ≤ h e.1 e.2 * g z.2 z.1 := by
    rintro ⟨i, j⟩ a ⟨k, l⟩ b ⟨jk, li⟩
    refine reciprocal pu pv H G ?_ a (flip_mem.mpr b) jk
    intro x y ix ly xy
    obtain ⟨c, f⟩ := band_corners hf ht i x y l ix (flip_mem.mp ly) xy li
    exact ⟨c, flip_mem.mpr f⟩
  have gate := pay (fun e => h e.1 e.2) (fun z => g z.2 z.1)
    (fun e => (H _).nn _) (fun z => (G _).nn _) ok
  have a := H.total_cost (fun i => (pu i).le) (fun i => (pu i).le)
  have b := G.total_cost (fun i => (pv i).le) (fun i => (pv i).le)
  rw [flip_mass] at b
  have sw : (∑ z ∈ S, request u v z * g z.2 z.1) =
      ∑ z ∈ flipSet S, v z.1 * u z.2 * g z.1 z.2 := by
    rw [flipSet, sum_map]
    refine sum_congr rfl fun ⟨i, j⟩ _ => ?_
    change u i * v j * g j i = v j * u i * g j i
    rw [mul_comm (u i)]
  exact gate.trans (add_le_add a (sw.le.trans b))

theorem earnings_bound {d : ℕ → ℝ} (hf : IsQFree D q) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i)
    (pay : ∀ t ∈ positions q, Earns D q t u v (d t)) :
    (∑ t ∈ positions q, d t) ≤ pairMass u (gaps D) + pairMass v (gaps D) := by
  have h := sum_le_sum (s := positions q) fun t ht => (pay t ht).bound hf ht pu pv
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add (bands_mass hf fun i => (pu i).le)
    (bands_mass hf fun i => (pv i).le))

open UnitLoads

theorem inverse_affinity [Nonempty V] {d : ℕ → ℝ} (P : ShiftFirst D q)
    (pay : ∀ t ∈ positions q, Earns D q t (weights (revAdj D) q) (weights D q) (d t)) :
    let p := weights (revAdj D) q
    let w := weights D q
    2 * q * (∑ i, w i) + (q - 2 : ℝ) * (∑ i, (p i - w i) ^ 2) ≤
      q * (2 * (q - 2 : ℝ) * crossMass p w (arrows D) - ∑ t ∈ positions q, d t) := by
  dsimp only
  rw [← inverse_identity P]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (earnings_bound P.free (weights_positive P.reverse) (weights_positive P) pay) _) (Nat.cast_nonneg _)

end
end LeanCH.DirectCapstone.SquareRate
