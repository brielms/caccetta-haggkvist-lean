import checkpoints.direct_capstone.DirectCH.TransportQuote

/-! # A price update with a certified gain at either endpoint -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {a b w x s : V → ℝ} {h g : ℕ → V × V → ℝ}

/-- The flag selects which endpoint to update. True means the left tail. -/
def Priced (D : V → V → Prop) [DecidableRel D] (q : ℕ) (left : Bool)
    (w a b : V → ℝ) (h g : ℕ → V × V → ℝ) : Prop :=
  ∀ t ∈ positions q, if left then
    Quote (partners D q t) (arrows D) (request a w) (request w b) (h t) (g t)
  else Quote (partners D q t) (arrows D) (request b w) (request w a) (g t) (h t)

def Updated (D : V → V → Prop) [DecidableRel D] (q : ℕ) (left : Bool)
    (w a b : V → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t ∈ positions q, EndpointPays D q t (if left then a else b)
    w w (if left then b else a) (d t)

def lead (left : Bool) (e : V × V) : V := if left then e.1 else e.2

def bill (left : Bool) (w : V → ℝ) (e : V × V) : ℝ := if left then w e.2 else w e.1

def pressure (D : V → V → Prop) [DecidableRel D] (q : ℕ) (left : Bool)
    (w : V → ℝ) (h : ℕ → V × V → ℝ) (i : V) : ℝ :=
  ∑ t ∈ positions q, ∑ e ∈ (arrows D).filter (fun e => lead left e = i), bill left w e * h t e

def charge (s a : V → ℝ) : ℝ := ∑ i, a i * s i

variable {left : Bool}

omit [DecidableEq V] in
theorem priced_exists (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (pw : ∀ i, 0 < w i) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    ∃ h g, Priced D q true w a b h g := by
  classical
  choose h g prices using fun t => quote_exists (partners D q t) (arrows D)
    (a := request a w) (b := request w b) (fun e => mul_pos (pa _) (pw _))
    (fun e => mul_pos (pw _) (pb _))
  exact ⟨h, g, fun t _ => prices t⟩

omit [DecidableEq V] in
theorem Priced.swap (P : Priced D q true w a b h g) : Priced D q false w b a g h :=
  fun t ht => P t ht

theorem Priced.raise (P : Priced D q left w a b h g) (x : V → ℝ) :
    ∃ d, Updated D q left w (tilt a x) b d ∧
      (∑ t ∈ positions q, d t) = 2 * ∑ i, a i * pressure D q left w h i * x i := by
  let d (t : ℕ) := 2 * ∑ e ∈ arrows D,
    a (lead left e) * bill left w e * h t e * x (lead left e)
  refine ⟨d, ?_, ?_⟩
  · intro t ht
    have Q := P t ht
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte] at Q ⊢
      have U := Q.swap.reweight (fun e => x e.2)
      have eq : request w (tilt a x) = fun e => request w a e * x e.2 ^ 2 := by
        funext e
        simp only [request, tilt, mul_assoc]
      rw [EndpointPays, eq]
      intro f k fn kn link
      rw [add_comm]
      have u := U k f kn fn (fun i hi j hj ij => by rw [mul_comm]; exact link j hj i hi ij)
      simpa only [d, lead, bill, request, Bool.false_eq_true, ↓reduceIte, mul_comm (a _) (w _)] using u
    · simp only [↓reduceIte] at Q ⊢
      have eq : request (tilt a x) w = fun e => request a w e * x e.1 ^ 2 := by
        funext e
        simp only [request, tilt]
        ring
      rw [EndpointPays, eq]
      exact Q.reweight (fun e => x e.1)
  · simp only [d, ← mul_sum]
    congr 1
    unfold pressure
    simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun e _ => ?_
    simp [mul_assoc]

/-- Re-optimize the chosen side by the square of its local price ratio. -/
def revise (s p a : V → ℝ) := tilt a (fun i => p i / s i)

def gain (s p a : V → ℝ) := ∑ i, a i * (p i - s i) ^ 2 / s i

omit [DecidableEq V] in
theorem revise_identity (sp : ∀ i, 0 < s i) (p a : V → ℝ) :
    charge s (revise s p a) = 2 * charge p a - charge s a + gain s p a := by
  unfold charge gain revise tilt
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := (sp i).ne'
  field_simp
  ring

/-- The next optimum is at least twice the updated budget. In
particular a single comparison of the two budgets suffices. -/
theorem Priced.improve (P : Priced D q left w a b h g) (sp : ∀ i, 0 < s i) :
    let a' := revise s (pressure D q left w h) a
    ∃ d, Updated D q left w a' b d ∧
      (∑ t ∈ positions q, d t) = 2 * charge s a' := by
  dsimp only
  obtain ⟨d, pay, eq⟩ := P.raise (fun i => pressure D q left w h i / s i)
  refine ⟨d, pay, eq.trans ?_⟩
  unfold charge revise tilt
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have := (sp i).ne'
  field_simp

theorem Priced.progress (P : Priced D q left w a b h g) (sp : ∀ i, 0 < s i) :
    let p := pressure D q left w h
    let a' := revise s p a
    ∃ d, Updated D q left w a' b d ∧
      (∑ t ∈ positions q, d t) - charge s a' - charge s b =
        2 * charge p a - charge s a - charge s b + gain s p a := by
  dsimp only
  obtain ⟨d, pay, eq⟩ := P.improve sp
  exact ⟨d, pay, by rw [eq, revise_identity sp]; ring⟩

/-- The exact budget comparison gives a small row even for vectors
other than inverse prices. -/
theorem Priced.row [Nonempty V] (P : Priced D q left w a b h g)
    (hf : IsQFree D q) (hq : 3 ≤ q) (pw : ∀ i, 0 < w i)
    (an : ∀ i, 0 ≤ a i) (bp : ∀ i, 0 < b i) (sp : ∀ i, 0 < allowance D q w i)
    (win : charge (allowance D q w) b ≤
      charge (allowance D q w) (revise (allowance D q w) (pressure D q left w h) a)) :
    ∃ i, w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  obtain ⟨d, pay, eq⟩ := P.improve sp
  let c := revise (allowance D q w) (pressure D q left w h) a
  have cn (j) : 0 ≤ c j := mul_nonneg (an j) (sq_nonneg _)
  have ln (i) : 0 ≤ (if left then c else b) i := by split; exact cn i; exact (bp i).le
  have rn (i) : 0 ≤ (if left then b else c) i := by split; exact (bp i).le; exact cn i
  have both (i) : (if left then c else b) i + (if left then b else c) i = c i + b i := by
    cases left <;> simp [add_comm]
  obtain ⟨k⟩ := ‹Nonempty V›
  have pos : 0 < (if left then c else b) k + (if left then b else c) k := by
    rw [both]
    exact add_pos_of_nonneg_of_pos (cn k) (bp k)
  have target : (∑ i, ((if left then c else b) i + (if left then b else c) i) *
      allowance D q w i) ≤ ∑ t ∈ positions q, d t := by
    simp_rw [both, add_mul, sum_add_distrib]
    rw [eq, two_mul]
    exact add_le_add le_rfl win
  obtain ⟨i, _, low⟩ := endpoint_row hf hq ln pw rn ⟨k, pos⟩ pay target
  exact ⟨i, low⟩

end
end LeanCH.DirectCapstone.SquareRate
