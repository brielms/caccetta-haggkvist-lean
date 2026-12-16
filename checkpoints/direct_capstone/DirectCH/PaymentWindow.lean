import checkpoints.direct_capstone.DirectCH.PaymentBlocks

/-! # Descent through nonuniform blocks while retaining the degree window -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop}
    {w : V → ℝ} {t : ℝ}

def load (D : V → V → Prop) (w : V → ℝ) (i : V) :=
  ∑ j, if D i j then w j else 0

/-- The common threshold lies above or at each external degree and
strictly below that degree with one third of the vertex weight added.
The threshold and degrees have been multiplied by three. -/
def Window (D : V → V → Prop) (w : V → ℝ) (t : ℝ) :=
  ∀ i, 3 * load D w i ≤ t ∧ t < w i + 3 * load D w i

lemma Window.pos (hw : Window D w t) (i) : 0 < w i := by linarith [(hw i).1,(hw i).2]

/-- A failure of the shared bound in this window. -/
structure Failure (D : V → V → Prop) (w : V → ℝ) (t : ℝ) : Prop where
  free : IsQFree D 3
  window : Window D w t
  unpaid : ¬ ∃ p, Law p ∧ 0 ≤ margin D p w

omit [Fintype V] in
lemma pull_free {U : Type*} {E : U → U → Prop} (f : U → V)
    (free : IsQFree D 3) (link : ∀ i j, E i j → D (f i) (f j)) : IsQFree E 3 := by
  have map (n : ℕ) (i j) (walk : hasWalk E n i j) : hasWalk D n (f i) (f j) := by
    induction n generalizing i with
    | zero => exact congrArg f (show i = j from walk)
    | succ n ih =>
      obtain ⟨k,e,h⟩ := walk
      exact ⟨f k,link _ _ e,ih k h⟩
  exact fun n a b i walk => free n a b (f i) (map n i i walk)

lemma Failure.relabel [Nonempty V] (bad : Failure D w t) {U : Type*} [Fintype U]
    [Nonempty U] (e : U ≃ V) :
    Failure (fun i j => D (e i) (e j)) (fun i => w (e i)) t := by
  let E (i j) := D (e i) (e j)
  have le (i) : load E (fun v => w (e v)) i = load D w (e i) := by
    exact e.sum_comp (fun j => if D (e i) j then w j else 0)
  refine ⟨pull_free e bad.free (fun _ _ h => h),fun i => ?_,?_⟩
  · rw [show load (fun i j => D (e i) (e j)) _ i = _ from le i]
    exact bad.window (e i)
  rintro ⟨p,hp,ok⟩
  apply bad.unpaid
  apply (iff_prices (fun j => (bad.window.pos j).le)).mpr
  intro x nx xw
  obtain ⟨i,hi⟩ := exists_row hp ok (fun j => nx (e j)) (fun j => xw (e j))
  have same (j : U) : second E i j ↔ second D (e i) (e j) := by
    unfold second E
    refine and_congr e.injective.ne_iff.symm (and_congr Iff.rfl ?_)
    exact ⟨fun ⟨k,a,b⟩ => ⟨e k,a,b⟩,fun ⟨k,a,b⟩ =>
      ⟨e.symm k,by simpa using a,by simpa using b⟩⟩
  refine ⟨e i,hi.trans_eq ?_⟩
  unfold score
  rw [← e.sum_comp (fun j => drift D (e i) j * w j + diff D (e i) j * x j)]
  apply sum_congr rfl
  intro j _
  have s : diff E i j = diff D (e i) (e j) := by
    simp only [diff,same]; rfl
  change drift E i j * _ + diff E i j * _ = _
  rw [s]
  rfl

namespace Blocks

variable {I : Type*} [Fintype I] {U : I → Type*} [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {E : I → I → Prop} {C : Sigma U → Sigma U → Prop} {H : ∀ i, U i → U i → Prop}
    {z : Sigma U → ℝ}

omit [∀ i, Nonempty (U i)] in
theorem split_load (h : Blocks C E H) (z : Sigma U → ℝ) (i : I) (x : U i) :
    load C z ⟨i, x⟩ = load E (fun j => ∑ y, z ⟨j, y⟩) i +
      load (H i) (fun y => z ⟨i, y⟩) x := by
  classical
  have each (j : I) :
      (∑ y : U j, if C ⟨i, x⟩ ⟨j, y⟩ then z ⟨j, y⟩ else 0) =
      (if E i j then ∑ y, z ⟨j, y⟩ else 0) +
        if j = i then load (H i) (fun y => z ⟨i, y⟩) x else 0 := by
    by_cases ij : i = j
    · subst j
      have no : ¬ E i i := fun a => h.oriented i i a a
      simp [h.inner,no,load]
    simp only [h.outer i j ij,ite_eq_right (Ne.symm ij),add_zero]
    by_cases hit : E i j <;> simp [hit]
  rw [load,Fintype.sum_sigma]
  simp only [each,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,load]

/-- Either one of the pieces already fails, or the graph on the pieces
fails at the original threshold with each piece replaced by its mass.
The proof uses the internal payment to justify the outer window. -/
theorem descend (h : Blocks C E H) (bad : Failure C z t) :
    (∃ i, Failure (H i) (fun x => z ⟨i, x⟩)
      (t - 3 * load E (fun j => ∑ y, z ⟨j, y⟩) i)) ∨
    Failure E (fun i => ∑ x, z ⟨i, x⟩) t := by
  let W (i : I) := ∑ x, z ⟨i, x⟩
  let y (i : I) (x : U i) := z ⟨i, x⟩
  have sub (i) : IsQFree (H i) 3 := pull_free (Sigma.mk i) bad.free
    (fun x v e => (h.inner i x v).mpr e)
  have win (i) : Window (H i) (y i) (t - 3 * load E W i) := by
    intro x
    have both := bad.window ⟨i,x⟩
    rw [h.split_load] at both
    change 3 * (load E W i + load (H i) (y i) x) ≤ t ∧
      t < y i x + 3 * (load E W i + load (H i) (y i) x) at both
    constructor <;> linarith
  by_cases small : ∀ i, ∃ p, Law p ∧ 0 ≤ margin (H i) p (y i)
  · choose q hq good using small
    right
    let a (i : I) := Classical.arbitrary (U i)
    refine ⟨pull_free (fun i => ⟨i,a i⟩) bad.free
      (fun i j e => (h.outer i j (fun eq => by subst j; exact h.oriented i i e e) _ _).mpr e),
      ?_,?_⟩
    · intro i
      obtain ⟨x,low⟩ := weighted (sub i) (hq i) (fun x => ((win i).pos x).le) (good i)
      rw [outN,sum_filter] at low
      change y i x + 3 * load (H i) (y i) x ≤ W i at low
      have inside := win i x
      have nn : 0 ≤ load (H i) (y i) x :=
        sum_nonneg fun v _ => by split <;> [exact ((win i).pos v).le; exact le_rfl]
      change 3 * load E W i ≤ t ∧ t < W i + 3 * load E W i
      constructor <;> linarith
    rintro ⟨p,hp,ok⟩
    have nonneg : 0 ≤ ∑ i, p i * margin (H i) (q i) (y i) :=
      sum_nonneg fun i _ => mul_nonneg (hp.1 i) (good i)
    exact bad.unpaid ⟨_,product_law hp hq,(add_nonneg ok nonneg).trans
      (h.margin_ge hp hq (fun v => (bad.window.pos v).le))⟩
  push Not at small
  obtain ⟨i,err⟩ := small
  exact Or.inl ⟨i,sub i,win i,fun ⟨p,law,ok⟩ => ok.not_gt (err p law)⟩

end Blocks

end
end LeanCH.DirectCapstone.SharedPayment
