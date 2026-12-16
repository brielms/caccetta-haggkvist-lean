import checkpoints.direct_capstone.DirectCH.GramPressure
import checkpoints.direct_capstone.DirectCH.SelectorDual

/-! # Finite minimax gives a single transport matrix before any prices are chosen -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

namespace Transport
variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : V → V → Prop} [DecidableRel D] {S : Finset V}
  {v x : V → ι → ℝ} {z : V → ℝ} {p f : V → V} {e : V → Finset V}
variable [Fintype V] {B : V → V → ℝ}

/-- A fixed law using only the source and its successors. -/
structure Kernel (D : V → V → Prop) [DecidableRel D] (B : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  totalRow : ∀ i, ∑ j, B i j = 1
  support : SelectorLocal D B
  pay : ∀ (ι : Type) [Fintype ι] (v x : V → ι → ℝ), (∀ i j, 0 ≤ prod v v i j) →
    2 * (self D v univ + ∑ i, ∑ j, B i j * costs D v x univ i j) ≤
      4 * total v univ + size x univ - size v univ

omit [DecidableEq V] in
theorem Kernel.test (h : Kernel D B) : Test D univ := by
  intro ι _ v x nn z rows
  have le : (∑ i, z i) ≤ ∑ i, ∑ j, B i j * costs D v x univ i j := by
    refine sum_le_sum fun i _ => ?_
    have eq : (∑ j, B i j * z i) = z i := by rw [← sum_mul,h.totalRow,one_mul]
    rw [← eq]
    refine sum_le_sum fun j _ => ?_
    by_cases ne : B i j = 0
    · simp [ne]
    exact mul_le_mul_of_nonneg_left (rows i (mem_univ i) j (mem_univ j) (h.support i j ne))
      (h.nn i j)
  linarith only [le,h.pay ι v x nn]

private structure Trial (V : Type) where
  dim : Type
  inst : Fintype dim
  input : V → dim → ℝ
  ask : V → dim → ℝ
  nn : ∀ i j, 0 ≤ @prod V dim inst input input i j

attribute [local instance] Trial.inst

private def Actions (D : V → V → Prop) := {f : V → V // ∀ i, i = f i ∨ D i (f i)}

private def reward (D : V → V → Prop) [DecidableRel D] (f : Actions D) (g : Trial V) :=
  4 * total g.input univ + size g.ask univ - size g.input univ -
  2 * (self D g.input univ + ∑ i, costs D g.input g.ask univ i (f.val i))

omit [DecidableEq V] in
private theorem respond (h : Test D univ) (g : Trial V) :
    ∃ f : Actions D, 0 ≤ reward D f g := by
  let f := costs D g.input g.ask univ
  have pick (i) : ∃ j, (i = j ∨ D i j) ∧ ∀ k, i = k ∨ D i k → f i j ≤ f i k := by
    obtain ⟨j,hj,le⟩ := exists_min_image (univ.filter fun k => i = k ∨ D i k)
      (f i) ⟨i,mem_filter.mpr ⟨mem_univ _,.inl rfl⟩⟩
    exact ⟨j,(mem_filter.mp hj).2,fun k hk => le k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  choose a ha best using pick
  exact ⟨⟨a,ha⟩,sub_nonneg.mpr (h _ g.input g.ask g.nn (fun i => f i (a i))
    (fun i _ j _ adj => best i j adj))⟩

private def stack {n : ℕ} (g : Fin n → Trial V) (d : Fin n → ℝ)
    (u : ∀ k, V → (g k).dim → ℝ) (i : V) (t : Σ k, (g k).dim) :=
  u t.1 i t.2 * Real.sqrt (d t.1)

omit [DecidableEq V] [Fintype V] in
private theorem stack_prod {n : ℕ} (g : Fin n → Trial V) (d : Fin n → ℝ)
    (nn : ∀ k, 0 ≤ d k) (u y : ∀ k, V → (g k).dim → ℝ) (i j : V) :
    prod (stack g d u) (stack g d y) i j = ∑ k, prod (u k) (y k) i j * d k := by
  unfold prod
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  dsimp [stack]
  linear_combination (u k i t * y k j t) * Real.sq_sqrt (nn k)

omit [DecidableEq V] in
private theorem combine_trials (D : V → V → Prop) [DecidableRel D] {n : ℕ}
    (g : Fin n → Trial V) (d : Fin n → ℝ) (nn : ∀ k, 0 ≤ d k) :
    ∃ r : Trial V, ∀ f : Actions D, reward D f r = ∑ k, reward D f (g k) * d k := by
  let v := fun k => (g k).input
  let x := fun k => (g k).ask
  have nonneg (i j) : 0 ≤ prod (stack g d v) (stack g d v) i j := by
    rw [stack_prod g d nn]
    exact sum_nonneg fun k _ => mul_nonneg ((g k).nn i j) (nn k)
  refine ⟨⟨_,inferInstance,stack g d v,stack g d x,nonneg⟩,fun f => ?_⟩
  have agg (u : Fin n → V → V → ℝ) (a : V) :
      (∑ j, if D a j then ∑ k, u k a j * d k else 0) =
        ∑ k, (∑ j, if D a j then u k a j else 0) * d k := by
    simp only [← sum_filter,sum_mul]
    rw [sum_comm]
  have line (i j) : costs D (stack g d v) (stack g d x) univ i j =
      ∑ k, costs D (g k).input (g k).ask univ i j * d k := by
    simp only [costs,stack_prod g d nn,add_mul,mul_assoc,sum_add_distrib]
    rw [agg (fun k _ l => prod (v k) (v k) i l) j]
    simp only [v,x,sum_mul,mul_sum]
  have times (i) : score D (prod (stack g d v) (stack g d v) i) univ i =
      ∑ k, score D (prod (g k).input (g k).input i) univ i * d k := by
    simpa only [costs,score,stack_prod g d nn] using
      (show costs D (stack g d v) (stack g d v) univ i i =
        ∑ k, costs D (v k) (v k) univ i i * d k from by
          simp only [costs,stack_prod g d nn,add_mul,mul_assoc,sum_add_distrib]
          rw [agg (fun k _ l => prod (v k) (v k) i l) i]
          simp only [sum_mul,mul_sum])
  have re (u : V → Fin n → ℝ) : (∑ i, ∑ k, u i k * d k) =
      ∑ k, (∑ i, u i k) * d k := by simp only [sum_mul]; rw [sum_comm]
  dsimp only [reward,total,size,self]
  simp only [times,line,stack_prod g d nn,re,sub_mul,add_mul,mul_assoc,
    sum_sub_distrib,sum_add_distrib,← mul_sum,v,x]


omit [DecidableEq V] in
theorem Test.kernel (h : Test D univ) : ∃ B, Kernel D B := by
  classical
  let _ : Fintype (Actions D) := by unfold Actions; infer_instance
  let _ : Nonempty (Actions D) := ⟨⟨id, fun _ => .inl rfl⟩⟩
  have mix (n : ℕ) (g : Fin n → Trial V) (d : Fin n → ℝ) (nn : ∀ k, 0 ≤ d k) :
      ∃ f, 0 ≤ ∑ k, reward D f (g k) * d k := by
    obtain ⟨u,eq⟩ := combine_trials D g d nn
    obtain ⟨f,le⟩ := respond h u
    exact ⟨f,le.trans_eq (eq f)⟩
  obtain ⟨p,nn,unit,pay⟩ := ThinningDual.uniform (reward D) mix
  let B (i j : V) := ∑ f : Actions D, if f.val i = j then p f else 0
  have evalB (i) (c : V → ℝ) :
      (∑ j, B i j * c j) = ∑ f, p f * c (f.val i) := by
    simp only [B, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨B, fun i j => sum_nonneg fun f _ => ?_, fun i => ?_, ?_, ?_⟩
  · split <;> first | exact nn f | exact le_rfl
  · simpa only [mul_one,unit] using evalB i (fun _ => 1)
  · intro i j ne
    by_contra bad
    apply ne
    exact sum_eq_zero fun f _ => ite_eq_right (show f.val i ≠ j from fun e => bad (e ▸ f.property i))
  intro ι _ v x nonneg
  have le := pay ⟨ι,inferInstance,v,x,nonneg⟩
  dsimp only [reward] at le
  simp only [mul_sub, mul_add, mul_left_comm _ (2 : ℝ), sum_sub_distrib, sum_add_distrib,
    ← sum_mul, unit, one_mul, ← mul_sum] at le
  simp_rw [evalB]
  rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Actions D)))]
  simp only [← mul_sum]
  linarith only [le]

omit [DecidableEq V] in
theorem test_iff : Test D univ ↔ ∃ B, Kernel D B :=
  ⟨Test.kernel, fun ⟨_,h⟩ => h.test⟩


def deliver (B : V → V → ℝ) (v : V → ι → ℝ) (j : V) (k : ι) :=
  ∑ i, B i j * v i k

def outCost (D : V → V → Prop) [DecidableRel D] (B : V → V → ℝ) (v : V → ι → ℝ) :=
  ∑ i, ∑ j, B i j * ∑ k, if D j k then prod v v i k else 0

omit [DecidableEq V] in
private theorem bilinear (D : V → V → Prop) [DecidableRel D]
    (B : V → V → ℝ) (v x : V → ι → ℝ) :
    (∑ i, ∑ j, B i j * costs D v x univ i j) =
      (∑ j, prod (deliver B v) x j j) + 3 * outCost D B v := by
  simp only [costs, outCost, mul_add, sum_add_distrib, mul_left_comm _ (3 : ℝ), ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [prod,deliver,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

omit [DecidableEq V] in
private theorem square_loss (u x : V → ι → ℝ) :
    2 * (∑ j, prod u x j j) ≤ size u univ + size x univ := by
  simp only [prod,size,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => sum_le_sum fun k _ => by linarith only [sq_nonneg (u j k - x j k)]

/-- This test on B contains no auxiliary prices. In matrix notation it says
that J + 3E - B Bᵀ - 3(B A + Aᵀ Bᵀ) is nonnegative on DNN Gram matrices. -/
def Quadratic (D : V → V → Prop) [DecidableRel D] (B : V → V → ℝ) :=
  ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ), (∀ i j, 0 ≤ prod v v i j) →
    size (deliver B v) univ + 6 * outCost D B v ≤
      total v univ + gaps D v univ - size v univ

theorem Kernel.quadratic (h : Kernel D B) (hf : IsQFree D 3) : Quadratic D B := by
  intro ι _ v nn
  have le := h.pay ι v (deliver B v) nn
  rw [bilinear,show (∑ j, prod (deliver B v) (deliver B v) j j) = size (deliver B v) univ
    from rfl] at le
  linarith only [le,count hf v univ]

theorem Quadratic.kernel (q : Quadratic D B) (hf : IsQFree D 3)
    (nn : ∀ i j, 0 ≤ B i j) (unit : ∀ i, ∑ j, B i j = 1) (sub : SelectorLocal D B) :
    Kernel D B := by
  refine ⟨nn,unit,sub,?_⟩
  intro ι _ v x nv
  rw [bilinear]
  linarith only [q ι v nv, count hf v univ, square_loss (deliver B v) x]

theorem quadratic_iff (hf : IsQFree D 3) :
    Test D univ ↔ ∃ B, (∀ i j, 0 ≤ B i j) ∧ (∀ i, ∑ j, B i j = 1) ∧
      SelectorLocal D B ∧ Quadratic D B := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := h.kernel
    exact ⟨B,hB.nn,hB.totalRow,hB.support,hB.quadratic hf⟩
  rintro ⟨B,nn,unit,sub,q⟩
  exact (q.kernel hf nn unit sub).test


/-- The coefficient on the squared movement is 1 / k. -/
structure Scaled (D : V → V → Prop) [DecidableRel D] (B : V → V → ℝ) (k : ℝ) : Prop where
  positive : 0 < k
  nn : ∀ i j, 0 ≤ B i j
  totalRow : ∀ i, ∑ j, B i j = 1
  support : SelectorLocal D B
  pay : ∀ (ι : Type) [Fintype ι] (v : V → ι → ℝ), (∀ i j, 0 ≤ prod v v i j) →
    (∑ i, ∑ l, (2 * k * (v i l + deliver B v i l) *
      (v i l - ball D v (fun t => ∑ j, v j t) i l) + (deliver B v i l - v i l) ^ 2)) ≤ 0

omit [DecidableEq V] in
theorem Kernel.scaled (h : Kernel D B) : Scaled D B 1 := by
  refine ⟨one_pos,h.nn,h.totalRow,h.support,?_⟩
  intro ι _ v nn
  let r := deliver B v
  let x := ball D v (fun t => ∑ j, v j t)
  have c (i j) : costs D v x univ i j = ∑ k, prod v v i k := by
    unfold x
    rw [ball_cost]
    simp only [prod,mul_sum]
    rw [sum_comm]
  have id : (∑ i, prod v x i i) = total v univ - self D v univ + size v univ := by
    unfold total self size
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have a := c i i
    unfold costs at a
    unfold score
    linarith only [a]
  have e : (∑ i, prod r x i i) + 3 * outCost D B v = total v univ := by
    unfold r
    rw [← bilinear]
    simp only [c, ← sum_mul, h.totalRow,one_mul,total]
  have le := h.pay ι v r nn
  rw [bilinear] at le
  have key : (∑ i, ∑ l, (2 * 1 * (v i l + r i l) * (v i l - x i l) +
      (r i l - v i l) ^ 2)) = 3 * size v univ + size r univ -
      2 * (∑ i, prod v x i i) - 2 * ∑ i, prod r x i i := by
    simp only [size,prod,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  change 2 * (self D v univ + (size r univ + 3 * outCost D B v)) ≤ _ at le
  exact key.trans_le (by linarith only [le,id,e])

variable {k : ℝ}

omit [DecidableEq V] in
theorem Scaled.slice (h : Scaled D B k) (nn : ∀ i j, 0 ≤ prod v v i j) :
    k * (2 - k) * (∑ i, ∑ l, (v i l - ball D v (fun t => ∑ j, v j t) i l) ^ 2) +
      (∑ i, ∑ l, (deliver B v i l - v i l +
        k * (v i l - ball D v (fun t => ∑ j, v j t) i l)) ^ 2) ≤
      2 * k * vectorNormUsq 3 D v := by
  have le := h.pay ι v nn
  let x := ball D v (fun t => ∑ j, v j t)
  have phi : vectorNormUsq 3 D v = (∑ i, ∑ l, x i l ^ 2) - ∑ i, ∑ l, v i l ^ 2 := by
    simp [vectorNormUsq,x,ball]
  rw [phi,← sub_nonpos]
  apply le_trans _ le
  rw [mul_sub]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by unfold x; ring)

omit [DecidableEq V] in
theorem Scaled.phi (h : Scaled D B k) (hk : k ≤ 2) (nn : ∀ i j, 0 ≤ prod v v i j) :
    0 ≤ vectorNormUsq 3 D v := by
  have a := h.slice nn
  have pk := h.positive
  exact nonneg_of_mul_nonneg_right
    ((add_nonneg (mul_nonneg (mul_nonneg pk.le (sub_nonneg.mpr hk))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans a)
    (by positivity)

end Transport

end
end LeanCH.DirectCapstone.LoadCollision
