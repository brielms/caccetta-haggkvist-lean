import checkpoints.direct_capstone.DirectCH.DuplexProduct

/-! # The mass of the selected arcs forced by the product inequality -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive

def cutoff : ℝ := c + 15 / 1000
def goal : ℝ := 342699 / 1000000

structure Data (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (d : ℝ) : Prop where
  free : IsQFree D 3
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1
  reg : ∀ i, mass w (outN D i) = d
  hi : d ≤ beta
  lo : goal ≤ d

structure Selection (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (T : V → Finset V) : Prop where
  sub : ∀ i, T i ⊆ outN D i
  upper : ∀ i, mass w (reached D i (T i)) ≤ cutoff * mass w (T i)

omit [DecidableEq V] in
lemma Data.nn (F : Data D w d) (i : V) : 0 ≤ w i := (F.pos i).le

lemma Data.rate (F : Data D w d) {S : Finset V} (sub : S ⊆ outN D i) :
    c * mass w S ≤ mass w (reached D i S) := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp [mass, reached]
  obtain ⟨j,hj,small⟩ := Cost.child_row F.free F.nn beta_pos.le beta_lt beta_cubic S ne
  have r := (F.reg i).trans (F.reg j).symm
  unfold c mass at *
  linarith only [r, leave_mass F.free F.nn sub hj, small, mul_nonneg beta_pos.le (F.nn j)]

lemma Data.floor (F : Data D w d) (H : Front D w h) : Floor D h c := by
  intro i j hj
  have a : j ∈ rowSet (arrows D) i := by rwa [arcs_row]
  obtain ⟨S, sub, js, p⟩ := (H i).witness _ a
  rw [arcs_row] at sub
  have u := p S (Subset.refl _)
  rw [sdiff_self, cost, reach_eq, cost, reach_eq] at u
  have zero : reached D i ∅ = ∅ := by ext; simp [reach_mem]
  rw [show (⊥ : Finset V) = ∅ from rfl, zero, sum_empty, sub_zero] at u
  exact le_of_mul_le_mul_right ((F.rate sub).trans u) (sum_pos (fun k _ => F.pos k) ⟨j,js⟩)

def size (w : V → ℝ) (T : V → Finset V) := ∑ i, w i * mass w (T i)

def mark (D : V → V → Prop) [DecidableRel D] (T : V → Finset V) (i k : V) : ℝ :=
  if k ∈ reached D i (T i) then 1 else 0

theorem mark_bound (F : Data D w d) (S : Selection D w T) :
    ledger D w (mark D T) ≤ cutoff * size w T := by
  unfold ledger mark size
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have sub : reached D i (T i) ⊆ rowSet (gaps D) i :=
    fun _ e => row_mem.mpr (reach_mem.mp e).1
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
  rw [mul_left_comm cutoff]
  exact mul_le_mul_of_nonneg_left (S.upper i) (F.nn i)

theorem low_product (F : Data D w d) (H : Front D w h) (S : Selection D w T)
    (pick : ∀ i, T i = (outN D i).filter fun j => h i j < cutoff) :
    484 / 1000000 * (pairMass w (gaps D) - 2 * cutoff * size w T) ≤
      ledger D w (fun i k => residual D h c i k * residual D h c k i) := by
  have away (i k) (hk : k ∈ rowSet (gaps D) i) (no : k ∉ reached D i (T i)) :
      22 / 1000 ≤ residual D h c i k := by
    unfold residual
    rcases quote_cases D h i k with e|⟨j,hj,jk,e⟩
    · rw [e]; norm_num
    have ge : cutoff ≤ h i j := le_of_not_gt fun l =>
      no (reach_mem.mpr ⟨row_mem.mp hk,j,by rw [pick]; exact mem_filter.mpr ⟨hj,l⟩,jk⟩)
    have pos := lt_of_lt_of_le (by norm_num [cutoff, c, beta] : 0 < cutoff) ge
    rw [e, ← mul_div_assoc, mul_one, le_sub_comm, div_le_iff₀ pos]
    unfold cutoff at ge
    unfold c beta at ge ⊢
    linarith only [ge]
  have point (i k : V) (hk : k ∈ rowSet (gaps D) i) :
      484 / 1000000 * (1 - mark D T i k - mark D T k i) ≤
        residual D h c i k * residual D h c k i := by
    have nn := mul_nonneg (nonneg c_pos (F.floor H) i k).2 (nonneg c_pos (F.floor H) k i).2
    have rev := row_mem.mpr (Cost.gap_symm D _ _ (row_mem.mp hk))
    unfold mark
    split_ifs with a b e
    · linarith only [nn]
    · linarith only [nn]
    · linarith only [nn]
    exact le_trans (by norm_num : (484:ℝ) / 1000000 * (1-0-0) ≤ 22/1000 * (22/1000))
      (mul_le_mul (away _ _ hk a) (away _ _ rev e) (by norm_num) (nonneg c_pos (F.floor H) i k).2)
  have main := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (point i k hk) (F.nn k)) (F.nn i)
  have flip := ledger_swap D w (mark D T)
  have cap := mark_bound F S
  rw [← Cost.self_chargeAt]
  simp only [ledger, Cost.chargeAt, mul_left_comm (w _) (484 / 1000000 : ℝ), mul_sub,
    sum_sub_distrib, mul_one, mul_comm (w _) (484 / 1000000 : ℝ), ← mul_sum] at main flip cap ⊢
  linarith only [main, flip, cap]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
