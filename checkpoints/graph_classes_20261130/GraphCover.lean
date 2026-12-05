import checkpoints.laws_external_20261130.results.ext_capstone_degree
import Mathlib.Data.ZMod.Basic

namespace LeanCH.BR.GraphCover
open Finset BRq2 BRq3 ExtRowInduction

/-- Only the first n steps of a trace are used. -/
def Trace (D : CH.Digraph) (V : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, i<n → f (i+1) ∈ V ∧ D (f i) (f (i+1))=true

def voltage {M : ℕ} (φ : ℕ → ℕ → ZMod M) (f : ℕ → ℕ) (n : ℕ) : ZMod M :=
  ∑ i ∈ range n, φ (f i) (f (i+1))

def Windable (D : CH.Digraph) (V : Finset ℕ) (M q : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ → ZMod M, ∀ f n, Trace D V f n → f n=f 0 →
    1 ≤ n → n ≤ M*q → voltage φ f n ≠ 0

def vertices (V : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (V ×ˢ range M).image (fun p => Nat.pair p.1 p.2)

def base (x : ℕ) : ℕ := x.unpair.1
def sheet (M x : ℕ) : ZMod M := (x.unpair.2 : ZMod M)

def cover {M : ℕ} (D : CH.Digraph) (φ : ℕ → ℕ → ZMod M) : CH.Digraph :=
  fun x y => D (base x) (base y) && decide (sheet M y=sheet M x+φ (base x) (base y))

theorem cover_card (V : Finset ℕ) (M : ℕ) : (vertices V M).card=M*V.card := by
  unfold vertices
  rw [card_image_of_injective]
  · simp [Nat.mul_comm]
  · rintro ⟨a,i⟩ ⟨b,j⟩ eq
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp eq
    rfl

private theorem pair_mem {V M x i} (xm : x ∈ V) (hi : i < M) : Nat.pair x i ∈ vertices V M :=
  mem_image.mpr ⟨(x,i),mem_product.mpr ⟨xm,mem_range.mpr hi⟩,rfl⟩

private theorem base_mem {V M x} (xm : x ∈ vertices V M) : base x ∈ V := by
  obtain ⟨⟨a,i⟩,p,rfl⟩ := mem_image.mp xm
  simpa [base] using (mem_product.mp p).1

theorem cover_degree {D : CH.Digraph} {V : Finset ℕ} {M r : ℕ} [NeZero M]
    (φ : ℕ → ℕ → ZMod M) (deg : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ∀ x ∈ vertices V M, r ≤ (outN (cover D φ) (vertices V M) x).card := by
  intro x xm
  let lift := fun y => Nat.pair y (sheet M x+φ (base x) y).val
  have inj : Function.Injective lift := fun _ _ eq => (Nat.pair_eq_pair.mp eq).1
  have inc : (outN D V (base x)).image lift ⊆ outN (cover D φ) (vertices V M) x := by
    intro z zm
    obtain ⟨y,yo,rfl⟩ := mem_image.mp zm
    obtain ⟨ym,xy⟩ := mem_outN.mp yo
    refine mem_outN.mpr ⟨pair_mem ym (ZMod.val_lt _),?_⟩
    simp [cover,lift,base,sheet] at xy ⊢
    exact xy
  have cnt := card_le_card inc
  rw [card_image_of_injective _ inj] at cnt
  exact (deg _ (base_mem xm)).trans cnt

private theorem trace_of_walk {D : CH.Digraph} {V : Finset ℕ} {a b n}
    (w : Walk D V a b n) : ∃ f, f 0=a ∧ f n=b ∧ Trace D V f n := by
  induction w with
  | refl a => exact ⟨fun _ => a,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @step a b c k bm ab _ ih =>
    obtain ⟨f,start,last,path⟩ := ih
    refine ⟨fun i => Nat.casesOn i a f,rfl,last,?_⟩
    intro i hi
    cases i with
    | zero => simpa [start] using And.intro bm ab
    | succ i => exact path i (by omega)

theorem project_walk {D : CH.Digraph} {V : Finset ℕ} {M a b n}
    {φ : ℕ → ℕ → ZMod M} (w : Walk (cover D φ) (vertices V M) a b n) :
    ∃ f, f 0=base a ∧ f n=base b ∧ Trace D V f n ∧ sheet M b=sheet M a+voltage φ f n := by
  obtain ⟨g,first,last,path⟩ := trace_of_walk w
  let f := fun i => base (g i)
  have edge {i} (hi : i<n) := (Bool.and_eq_true_iff.mp (path i hi).2)
  have sum (t : ℕ) (tn : t ≤ n) : sheet M (g t)=sheet M (g 0)+voltage φ f t := by
    induction t with
    | zero => simp [voltage]
    | succ t ih =>
      have st := of_decide_eq_true (edge (show t<n by omega)).2
      change sheet M (g (t+1))=sheet M (g t)+φ (f t) (f (t+1)) at st
      rw [st,ih (by omega)]
      simp [voltage,sum_range_succ,add_assoc]
  exact ⟨f,congrArg base first,congrArg base last,fun i hi =>
    ⟨base_mem (path i hi).1,(edge hi).1⟩,by simpa only [first,last] using sum n le_rfl⟩

theorem cover_free {D : CH.Digraph} {V : Finset ℕ} {M q : ℕ} {φ : ℕ → ℕ → ZMod M}
    (wind : ∀ f n, Trace D V f n → f n = f 0 → 1 ≤ n → n ≤ M * q → voltage φ f n ≠ 0) :
    QFree (cover D φ) (vertices V M) (M*q) := by
  intro a n pos cap walk
  obtain ⟨f,first,last,tr,sum⟩ := project_walk walk
  exact wind f n tr (last.trans first.symm) pos cap (by exact add_left_cancel (show sheet M a+voltage φ f n=sheet M a+0 by simpa using sum.symm))

theorem ch_of_windable {D : CH.Digraph} {V : Finset ℕ} {M q r : ℕ} (mpos : 0 < M)
    (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wind : Windable D V M q) (ch : CHdegAt (M * q) r) : q*r<V.card := by
  let : NeZero M := ⟨by omega⟩
  obtain ⟨φ,condition⟩ := wind
  obtain ⟨x,xm⟩ := ne
  have lb := ch (cover D φ) (vertices V M) ⟨_,pair_mem xm mpos⟩ (cover_degree φ deg) (cover_free condition)
  rw [cover_card,Nat.mul_assoc] at lb
  exact lt_of_not_ge (fun le => lb.not_ge (Nat.mul_le_mul_left _ le))

theorem binary_window {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (ne : V.Nonempty) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (window : r - 2 ≤ q) (wind : Windable D V 2 q) : q*r<V.card := by
  by_cases r2 : 2 ≤ r
  · by_cases q2 : 2 ≤ q
    · exact ch_of_windable (by decide) ne deg wind (ExtCapstoneDegree.capstone_degree r2 (by omega) (by omega))
    rcases (show q=0 ∨ q=1 by omega) with rfl | rfl
    · simpa using card_pos.mpr ne
    obtain ⟨x,xm⟩ := ne
    have sub : outN D V x ⊆ V.erase x := by
      intro z zo
      exact mem_erase.mpr ⟨fun eq => loopfree free le_rfl xm (eq ▸ (mem_outN.mp zo).2),(mem_outN.mp zo).1⟩
    have cap := card_le_card sub
    rw [card_erase_of_mem xm] at cap
    have := deg x xm
    have := card_pos.mpr (show V.Nonempty from ⟨x,xm⟩)
    simpa only [Nat.one_mul] using (show r<V.card by omega)
  rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  · simpa using card_pos.mpr ne
  · exact base_one D V ne deg free

private theorem segment {D V f n} (tr : Trace D V f n) (i t : ℕ) (endAt : i + t ≤ n) :
    Walk D V (f i) (f (i+t)) t := by
  induction t with
  | zero => exact .refl _
  | succ t ih =>
    have step := tr (i+t) (by omega)
    exact (ih (by omega)).snoc step.1 step.2

/-- In a q-free graph a positive closed trace of length at most 2q is
simple before its final vertex. A repetition would split off two closed
walks, each of length at least q+1. -/
theorem short_trace_simple {D V q f n} (free : QFree D V q) (tr : Trace D V f n)
    (closed : f n = f 0) (cap : n ≤ 2 * q) :
    ∀ i j, i<j → j<n → f i ≠ f j := by
  intro i j ij jn same
  have middle := segment tr i (j-i) (by omega)
  rw [show i+(j-i)=j by omega,← same] at middle
  have left := segment tr j (n-j) (by omega)
  rw [show j+(n-j)=n by omega,closed] at left
  have right := segment tr 0 i (by omega)
  rw [Nat.zero_add] at right
  have outside := left.append right
  rw [same] at outside
  by_cases small : j-i ≤ q
  · exact free _ _ (by omega) small middle
  · exact free _ _ (by omega) (by omega) outside

/-- Testing odd voltage on simple cycles of lengths q+1 through 2q
suffices for the binary cover. -/
theorem windable_of_odd_cycles {D V q} (free : QFree D V q) (φ : ℕ → ℕ → ZMod 2)
    (odd : ∀ f n, Trace D V f n → f n = f 0 → q < n → n ≤ 2 * q →
      (∀ i j, i < j → j < n → f i ≠ f j) → voltage φ f n = 1) : Windable D V 2 q := by
  refine ⟨φ,?_⟩
  intro f n tr cl pos cap
  have long : q<n := by
    by_contra! small
    have walk := segment tr 0 n (by omega)
    rw [Nat.zero_add,cl] at walk
    exact free _ _ pos small walk
  rw [odd f n tr cl long cap (short_trace_simple free tr cl cap)]
  decide

#print axioms short_trace_simple
#print axioms windable_of_odd_cycles
#print axioms cover_card
#print axioms cover_degree
#print axioms project_walk
#print axioms cover_free
#print axioms ch_of_windable
#print axioms binary_window
end LeanCH.BR.GraphCover
