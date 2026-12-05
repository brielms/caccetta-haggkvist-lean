import checkpoints.laws_external_20261130.results.ext_inbox_joint_level
import checkpoints.laws_external_20261130.results.ext_odd_allowance

namespace LeanCH.BR.ExtInboxDegreeAssembly
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtDeepFloor
open ExtOddAllowance (allowance)
open ExtInboxPairCredit (budget demand)

/-- A first-failure supplier may use the exact floors at all smaller radii. -/
def Successor (q r k : ℕ) : Prop :=
  ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
    (∀ v ∈ V, (outN D V v).card=r) →
    (∀ v ∈ V, ∀ j, j<k+2 → r*j ≤ (puncture D V v j).card) →
    (puncture D V u (k+1)).card=r*(k+1)+e →
    r ≤ (bfs D V u (k+2)).card+(e+allowance q (k+2))

def Covered (q r : ℕ) : Prop :=
  ∀ k, K q r<k+2 → k+2 ≤ q-q/2 → Successor q r k

theorem all_floors {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (cover : Covered q r)
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ j, j ≤ q-q/2 → ∀ u ∈ V, r*j ≤ (puncture D V u j).card+allowance q j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro half u hu
    by_cases shallow : j ≤ K q r
    · have floor := floor_through_K (by omega) (by omega) rq free reg hu shallow
      rw [← puncture_card] at floor
      omega
    by_cases base : j ≤ 1
    · have floor := first_floor (by omega) free reg hu base
      rw [← puncture_card] at floor
      omega
    let k := j-2
    have eq : j=k+2 := by dsimp [k]; omega
    have low : ∀ v ∈ V, ∀ i, i<k+2 → r*i ≤ (puncture D V v i).card := by
      intro v hv i ij
      have floor := ih i (by omega) (by omega) v hv
      have zero : allowance q i=0 := ite_eq_right (by omega)
      simpa only [zero,Nat.add_zero] using floor
    obtain ⟨e,prev⟩ := Nat.exists_eq_add_of_le (low u hu (k+1) (by omega))
    have w := cover k (by omega) (by omega) free hu reg low prev
    have next := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k+1)
    change (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card at next
    rw [eq,Nat.mul_succ,next,prev]
    omega

/-- Both parities use the same successor interface. The top odd radius
    contributes a one-unit allowance in the tight-pair theorem. -/
theorem ch_of_ball_floors {q r : ℕ}
    (floorsOn : ∀ {D : CH.Digraph} {V : Finset ℕ}, QFree D V q →
      (∀ v ∈ V, (outN D V v).card = r) → ∀ j, j ≤ q - q/2 → ∀ u ∈ V,
      r * j ≤ (puncture D V u j).card + allowance q j) :
    CHdegAt q r := by
  by_cases odd : q%2=1
  · intro D V ne deg free
    obtain ⟨F,_,fFree,reg⟩ := exists_out_regular free deg
    have floors := floorsOn fFree reg
    let m := q/2
    have qm : q=2*m+1 := by dsimp [m]; omega
    have idx : q-m=m+1 := by omega
    have left : ∀ v ∈ V, r*m+1 ≤ (ball F V v m).card := by
      intro v hv
      have f := floors m (by dsimp [m]; omega) v hv
      have al : allowance q m=0 := ite_eq_right (by dsimp [m]; omega)
      rw [al,Nat.add_zero] at f
      rw [ball_card_bfs hv,←puncture_card]
      omega
    have right : ∀ v ∈ V, r*(m+1) ≤ (ball F V v (q-m)).card := by
      intro v hv
      have f := floors (q-m) (by dsimp [m]; omega) v hv
      have al : allowance q (q-m)=1 := ite_eq_left ⟨odd,rfl⟩
      rw [al,idx] at f
      rw [idx,ball_card_bfs hv,←puncture_card]
      omega
    have one : ∀ v ∈ V, r+1 ≤ (ball F V v (q-2*m)).card := by
      intro v hv
      rw [show q-2*m=1 by omega,ReachLedger.ball_one fFree (by omega) hv,reg v hv]
    by_contra! small
    apply TightPair.tight_pair_false fFree (by omega : 2*m ≤ q) ne left right one
    all_goals rw [qm] at small; nlinarith
  · apply order_from_floors
    intro D V u j free reg hu half
    have floor := floorsOn free reg j half u hu
    simpa [allowance,odd,puncture_card] using floor

theorem ch_of_successors {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (cover : Covered q r) :
    CHdegAt q r := ch_of_ball_floors (all_floors r2 rq cover)

/-- The direct pair and punctured-order alternatives at a single radius. -/
def Direct (q r k a : ℕ) : Prop :=
  ∀ e : Fin r, e.val+a<r → ∀ x : Fin (r+e.val), (k ≤ 1 → x.val=0) →
    r*(k+1)+e.val ≤ q*min (r-1) (e.val+a+1) ∨
    ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k+2 ∧ 2*d.val-5 ≤ q ∧
      let N := r+e.val-x.val
      budget r k e.val x.val N < demand q r k (e.val+a) N d.val x.val

instance (q r k a : ℕ) : Decidable (Direct q r k a) := by unfold Direct; infer_instance

/-- Truncating the order witness at k+2 places it in the unconditional
    capstone degree range and still pays the whole punctured order. -/
theorem successor_of_direct {q r k : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (strip : q ≤ 2 * r-6) (half : k + 2 ≤ q - q/2)
    (cert : Direct q r k (allowance q (k + 2))) : Successor q r k := by
  intro D V u e free hu reg low prev
  let a := allowance q (k+2)
  change r ≤ (bfs D V u (k+2)).card+(e+a)
  by_contra! short
  have er : e<r := by omega
  have deg (v : ℕ) (hv : v ∈ V) := (reg v hv).ge
  obtain ⟨x,previous⟩ := Nat.exists_eq_add_of_le (low u hu k (by omega))
  let N := (bfs D V u (k+1)).card
  have np : 0<N := by
    by_contra! no
    exact ExtPairTheorem.empty_top free hu deg (by omega) rq strip half prev er (by change N=0; omega)
  have rel := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  change (puncture D V u (k+1)).card=(puncture D V u k).card+N at rel
  rw [prev,previous,Nat.mul_succ] at rel
  have base (small : k ≤ 1) : x=0 := by
    rcases (by omega : k=0 ∨ k=1) with h | h
    · simpa [h,puncture] using previous.symm
    · have first : (bfs D V u 1).card=r := by
        rw [bfs_pos one_ne_zero]
        exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
      rw [h,puncture_card] at previous
      simpa [first] using previous.symm
  rcases cert ⟨e,er⟩ (by change e+a<r; omega) ⟨x,by change x<r+e; omega⟩ base with
    order | ⟨d,d2,dk,window,bill⟩
  · let m := min (r-1) (e+a+1)
    let d := min m (k+2)
    have dp : 1 ≤ d := by dsimp [d,m]; omega
    have dq : d ≤ q := by dsimp [d,m]; omega
    have ch : CHdegAt q d := by
      by_cases one : d=1
      · rw [one]; exact base_one
      exact ExtCapstoneDegree.capstone_degree (by omega) dq (by dsimp [d]; omega)
    have pay : r*(k+1)+e ≤ q*d := by
      by_cases md : m ≤ k+2
      · simpa only [d,min_eq_left md] using order
      · rw [show d=k+2 by dsimp [d]; omega]
        have cap := Nat.mul_le_mul_right (k+2) rq
        rw [Nat.mul_succ r (k+1)] at cap
        omega
    exact ExtInboxWindowLevel.order_at free hu deg (by omega) ch prev r3 pay
      (by dsimp [d,m]; omega)
  · have dr : d.val ≤ r := by have := d.isLt; omega
    change budget r k e x (r+e-x)<demand q r k (e+a) (r+e-x) d.val x at bill
    rw [show r+e-x=N by omega] at bill
    have pc := ExtInboxPairCredit.area_cost free hu deg (by omega) (by omega) (show (bfs D V u (k+1)).card=N from rfl)
      np (by omega) (by omega) d2 dr (dr.trans rq) window dk short low previous prev
    have nn : 0 ≤ ∑ i ∈ range k, (((puncture D V u i).card:ℤ)-(r:ℤ)*i) := by
      apply sum_nonneg
      intro i hi
      have bound := low u hu i (by have := mem_range.mp hi; omega)
      exact sub_nonneg.mpr (by exact_mod_cast bound)
    have charge := mul_nonneg (show 0 ≤ (r:ℤ) by positivity) nn
    linarith only [bill,pc,charge]

def Joint (rule : List ℕ → ℕ → Bool) (q r k : ℕ) : Prop :=
  ∃ T C, 1 ≤ k ∧ k+3 ≤ q ∧ 2*r ≤ C*(C+1) ∧ C+T ≤ r ∧ r+T+1 ≤ q ∧
    ExtInboxWindowPeak.Prices q r T ∧ k+C+2*T ≤ q ∧
    ExtInboxJointLevel.Level rule q r k (allowance q (k+2)) T

def Mixed (rule : List ℕ → ℕ → Bool) (q r : ℕ) : Prop :=
  ∀ k, K q r<k+2 → k+2 ≤ q-q/2 →
    Direct q r k (allowance q (k+2)) ∨ Joint rule q r k

theorem covered_of_mixed {rule : List ℕ → ℕ → Bool} {q r : ℕ} (r3 : 3 ≤ r)
    (rq : r ≤ q) (strip : q ≤ 2 * r-6) (sound : ShapeClimbX.SoundX q r rule)
    (cert : Mixed rule q r) (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d) : Covered q r := by
  intro k deep half
  obtain direct | ⟨T,C,k1,time,tri,fit,slack,prices,clock,h⟩ := cert k deep half
  · exact successor_of_direct r3 rq strip half direct
  intro D V u e free hu reg low prev
  exact ExtInboxJointLevel.level_floor rule sound h free hu reg r3 rq strip k1 half time
    ind tri fit slack prices clock low prev

theorem ch_of_mixed {rule : List ℕ → ℕ → Bool} {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (sound : ShapeClimbX.SoundX q r rule) (cert : Mixed rule q r)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d) : CHdegAt q r := by
  by_cases strip : q ≤ 2*r-6
  · exact ch_of_successors (by omega) rq (covered_of_mixed r3 rq strip sound cert ind)
  · exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

/-- At fixed cutoff, isolated previously established degrees and fully covered
    induction steps may be interleaved up to any target degree. -/
theorem ch_downward {q R : ℕ} (rq : R ≤ q)
    (pass : ∀ r, 3 ≤ r → r ≤ R → CHdegAt q r ∨
      ((∀ d, 1 ≤ d → d < r → CHdegAt q d) → Covered q r)) :
    ∀ r, 1 ≤ r → r ≤ R → CHdegAt q r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro pos le
    by_cases small : r ≤ 2
    · rcases (by omega : r=1 ∨ r=2) with h | h
      · subst r; exact base_one
      · subst r; exact base_two (by omega)
    obtain bank | step := pass r (by omega) le
    · exact bank
    exact ch_of_successors (by omega) (le.trans rq)
      (step (fun d d1 dr => ih d dr d1 (by omega)))

#print axioms all_floors
#print axioms ch_of_successors
#print axioms successor_of_direct
#print axioms ch_of_mixed
#print axioms ch_downward
end LeanCH.BR.ExtInboxDegreeAssembly
