import checkpoints.laws_external_20261130.results.ext_inbox_joint_level

namespace LeanCH.BR.ExtInboxJointEnumerator
open Finset ExtInboxJointLevel ExtInboxGeometricTrace ExtInboxPairCredit

/-- Enumerate backwards within the terminal area budget. Each step prepends
one actual width to the suffix that will be passed to the shape test. -/
def Paths (rule : List ℕ → ℕ → Bool) (q r T last : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Prop
  | 0, _, _, _, _, _ => False
  | 1, A, b, _, suffix, need =>
    A=0 ∧ (need=true → T<b) ∧ rule ([r,r+b]++suffix) last=false
  | m+2, A, b, fuel, suffix, need =>
    A<r+b ∧ (need=true → max A b≤T → T<fuel) ∧
    ∃ p : Fin (min fuel (r+A-1)+1), (m=0 → p.val=0) ∧
      Step q r (m+1) p.val A b ∧
      Paths rule q r T last (m+1) p.val A (fuel-p.val) ((r+b-A)::suffix)
        (need && decide (max A b≤T))

instance decidePaths (rule : List ℕ → ℕ → Bool) (q r T last j A b fuel : ℕ)
    (suffix : List ℕ) (need : Bool) : Decidable (Paths rule q r T last j A b fuel suffix need) := by
  induction j generalizing A b fuel suffix need with
  | zero => unfold Paths; infer_instance
  | succ m ih =>
    cases m with
    | zero => unfold Paths; infer_instance
    | succ n =>
      letI (p z f : ℕ) (s : List ℕ) (b : Bool) :
          Decidable (Paths rule q r T last (n+1) p z f s b) := ih p z f s b
      unfold Paths
      infer_instance

private theorem word_succ (r j : ℕ) (X : ℕ → ℕ) :
    widthWord r (j+1) X=widthWord r j X++[r+X (j+2)-X (j+1)] := by
  simp [widthWord,List.range_succ (n := j+1)]

/-- Every admissible trace occurs in the backwards enumeration. The suffix
records widths already visited, and the budget spends each predecessor once. -/
theorem paths_of_trace {rule : List ℕ → ℕ → Bool} {q r T last : ℕ} {X : ℕ → ℕ}
    (zero : X 0=0) (one : X 1=0) (j : ℕ) (j1 : 1≤j)
    (positive : ∀ (i : ℕ), i < j+1 → X i < r+X (i+1))
    (local_ok : ∀ (m : ℕ), 1 ≤ m → m < j → Step q r m (X m) (X (m+1)) (X (m+2)))
    (fuel : ℕ) (paid : ∑ i ∈ range j,X i ≤ fuel) (suffix : List ℕ) (need : Bool)
    (peak : need=true → ∃ i, i≤j+1 ∧ T<X i)
    (hit : rule (widthWord r j X++suffix) last=false) :
    Paths rule q r T last j (X j) (X (j+1)) fuel suffix need := by
  induction j generalizing fuel suffix need with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨one,?_,?_⟩
      · intro yes
        obtain ⟨i,hi,high⟩ := peak yes
        interval_cases i
        · simp [zero] at high
        · simp [one] at high
        · exact high
      · simpa [widthWord,List.range_succ,zero,one] using hit
    | succ n =>
      change _ ∧ _ ∧ ∃ _, _ ∧ _ ∧ _
      have fund := paid
      rw [sum_range_succ] at fund
      have p := positive (n+1) (by omega)
      refine ⟨positive (n+2) (by omega),?_,⟨⟨X (n+1),by omega⟩,?_,local_ok (n+1) (by omega) (by omega),?_⟩⟩
      · intro yes low
        obtain ⟨i,hi,high⟩ := peak yes
        change max (X (n+2)) (X (n+3))≤T at low
        have ij : i<n+2 := by
          by_contra! late
          rcases (show i=n+2 ∨ i=n+3 by omega) with rfl|rfl <;> omega
        have one_le := single_le_sum (f := X) (fun v _ => Nat.zero_le (X v)) (mem_range.mpr ij)
        exact high.trans_le (one_le.trans paid)
      · rintro rfl
        exact one
      · apply ih (by omega) (fun i h => positive i (by omega)) (fun i a b => local_ok i a (by omega))
          (fuel-X (n+1)) (by omega) _ _
        · intro yes
          simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
          have low : max (X (n+2)) (X (n+3))≤T := yes.2
          obtain ⟨i,hi,high⟩ := peak yes.1
          refine ⟨i,?_,high⟩
          by_contra! late
          have eq : i=n+3 := by omega
          rw [eq] at high
          omega
        · rw [word_succ] at hit
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hit

/-- Endpoint-sized certificate. The auxiliary degree and resulting budget
can be chosen separately at every endpoint. -/
def Certificate (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Prop :=
  ∀ e : Fin r, e.val+a<r → ∀ x : Fin (r+e.val),
    r*(k+1)+e.val ≤ q*min (r-1) (e.val+a+1) ∨
    ∃ d : Fin (r+1), 2≤d.val ∧ d.val≤k+2 ∧ 2*d.val-5≤q ∧
      let N := r+e.val-x.val
      let B := budget r k e.val x.val N
      let P := demand q r k (e.val+a) N d.val x.val
      let f := (B-P).toNat/r
      B<P ∨ (B<P+(r:ℤ)*(f+1) ∧ ¬ Paths rule q r T (r-1-e.val-a) k x.val e.val f [] true)

instance (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Decidable (Certificate rule q r k a T) := by
  unfold Certificate
  infer_instance

theorem level_of_certificate {rule : List ℕ → ℕ → Bool} {q r k a T : ℕ}
    (k1 : 1≤k) (cert : Certificate rule q r k a T) : Level rule q r k a T := by
  intro s survives
  let X := value s
  let e := X (k+1)
  let x := X k
  let N := r+e-x
  rcases survives with ⟨zero,one,er,positive,order,local_ok,peak,bills,hit⟩
  have ep : e+a<r := er
  have xp : x<r+e := positive ⟨k,by omega⟩
  rcases cert ⟨e,by omega⟩ ep ⟨x,xp⟩ with bad | ⟨d,d2,dk,win,cut⟩
  · exact order.not_ge bad
  let B := budget r k e x N
  let P := demand q r k (e+a) N d.val x
  let f := (B-P).toNat/r
  let S := ∑ i ∈ range k, X i
  have bill : P+(r:ℤ)*(S:ℤ)≤B := by
    dsimp only [S]
    rw [Nat.cast_sum]
    exact bills d d2 dk win
  change B<P ∨ (B<P+(r:ℤ)*(f+1) ∧ ¬ Paths rule q r T (r-1-e-a) k x e f [] true) at cut
  rcases cut with cheap | ⟨bound,blocked⟩
  · have nonneg : 0≤(r:ℤ)*(S:ℤ) := by positivity
    omega
  have paid : S≤f := by
    by_contra! big
    have hf : (f:ℤ)+1≤(S:ℤ) := by exact_mod_cast big
    have cost := mul_le_mul_of_nonneg_left hf (show (0:ℤ)≤r by positivity)
    linarith only [cost,bound,bill]
  apply blocked
  apply paths_of_trace (X := X) zero one k k1 (fun i h => positive ⟨i,h⟩)
    (fun i hi hj => local_ok ⟨i,hj⟩ hi) f paid [] true
  · intro _
    obtain ⟨j,hj⟩ := peak
    exact ⟨j.val,by omega,hj⟩
  · simpa only [List.append_nil] using hit

/-- Pick the largest pair demand before searching the width words. Correctness
only needs the degree returned to pass the explicit admissibility tests. -/
def bestDegree (q r k loss N x : ℕ) : ℕ :=
  (List.range (r+1)).foldl (fun best d =>
    if 2≤d ∧ d≤k+2 ∧ 2*d-5≤q ∧
      (best=0 ∨ demand q r k loss N best x < demand q r k loss N d x) then d else best) 0

def Fast (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Prop :=
  ∀ e : Fin r, e.val+a<r → ∀ x : Fin (r+e.val),
    r*(k+1)+e.val ≤ q*min (r-1) (e.val+a+1) ∨
      let N := r+e.val-x.val
      let d := bestDegree q r k (e.val+a) N x.val
      let B := budget r k e.val x.val N
      let P := demand q r k (e.val+a) N d x.val
      let f := (B-P).toNat/r
      2≤d ∧ d≤r ∧ d≤k+2 ∧ 2*d-5≤q ∧
      (B<P ∨ (B<P+(r:ℤ)*(f+1) ∧ ¬ Paths rule q r T (r-1-e.val-a) k x.val e.val f [] true))

instance (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Decidable (Fast rule q r k a T) := by
  unfold Fast
  infer_instance

theorem level_of_fast {rule : List ℕ → ℕ → Bool} {q r k a T : ℕ}
    (k1 : 1≤k) (h : Fast rule q r k a T) : Level rule q r k a T := by
  apply level_of_certificate k1
  intro e er x
  obtain order | ⟨d2,dr,dk,win,bill⟩ := h e er x
  · exact Or.inl order
  · exact Or.inr ⟨⟨_,Nat.lt_succ_of_le dr⟩,d2,dk,win,bill⟩

/-- info: 'LeanCH.BR.ExtInboxJointEnumerator.level_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_of_certificate
/-- info: 'LeanCH.BR.ExtInboxJointEnumerator.level_of_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_of_fast
end LeanCH.BR.ExtInboxJointEnumerator
