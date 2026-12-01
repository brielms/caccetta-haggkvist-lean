import checkpoints.laws_external_20261130.results.ext_inbox_paired_induction

namespace LeanCH.BR.ExtInboxPairedTests
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open ExtInboxWindowPeak ExtInboxPairCredit ExtInboxGeometricTrace ExtInboxPairedInduction
open DotTwoPassShellTransport (layer)

/-- An empty positive shell gives a closed punctured ball. The cutoff q is a
    valid upper bound on the previous excess throughout both F and S failures. -/
theorem empty_top_until_q {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2*r-6) (half : k+2 ≤ q-q/2)
    (prev : (puncture D V u (k+1)).card=r*(k+1)+e) (er : e<q)
    (empty : (bfs D V u (k+1)).card=0) : False := by
  let U := puncture D V u k
  let m := q-q/2
  have last : puncture D V u (k+1)=U := by rw [puncture_succ,card_eq_zero.mp empty,union_empty]
  rw [last] at prev
  have nonempty : U.Nonempty := card_pos.mp (by nlinarith)
  have inside : U ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i xi
  have mm : m ≤ r := by dsimp [m]; omega
  have base := ExtCapstoneDegree.capstone_degree (show 2 ≤ m by dsimp [m]; omega)
    (show m ≤ q by dsimp [m]; omega) (show 2*m-5 ≤ q by dsimp [m]; omega)
    D U nonempty (fun x hx => mm.trans ((deg x (inside hx)).trans (card_le_card (by
      intro y hy
      have loc := puncture_step free hu (by omega : k+1 ≤ q) hx hy
      exact mem_outN.mpr ⟨last ▸ loc,(mem_outN.mp hy).2⟩)))) (free.mono_set inside)
  have left := Nat.mul_le_mul_right (k+1) rq
  have right := Nat.mul_le_mul_left q (show k+2 ≤ m from half)
  rw [Nat.mul_succ q (k+1)] at right
  omega

private theorem earlier_positive {D : CH.Digraph} {V : Finset ℕ} {u i k : ℕ}
    (hu : u∈V) (ik : i≤k) (top : 0<(layer D V (k+1) u).card) :
    0<(layer D V (i+1) u).card := by
  by_contra! bad
  have empty : layer D V (i+1) u=∅ := card_eq_zero.mp (by omega)
  have onward (n : ℕ) : layer D V ((i+n)+1) u=∅ := by
    induction n with
    | zero => simpa using empty
    | succ n ih => exact ShapeClimbRoot.layer_empty_next hu ih
  have dead := onward (k-i)
  rw [show i+(k-i)=k by omega] at dead
  simp [dead] at top


abbrev Trace (q r k : ℕ) := Fin (k+2) → Fin (r*(k+1)+q+1)

def value {q r k : ℕ} (s : Trace q r k) (i : ℕ) : ℕ :=
  if h : i<k+2 then (s ⟨i,h⟩).val else 0

def loss (bounded : Bool) (q r k e : ℕ) : ℕ :=
  if bounded then e-(q-r) else e+ExtOddAllowance.allowance q (k+2)

def Window (q r k T C : ℕ) : Prop :=
  k+3≤q ∧ 2*r≤C*(C+1) ∧ C+T≤r ∧ r+T+1≤q ∧ Prices q r T ∧ k+C+2*T≤q

instance (q r k T C : ℕ) : Decidable (Window q r k T C) := by
  unfold Window Prices
  infer_instance

/-- Candidate first failures with the all-root F/S induction already in force.
    A priced terminal window is optional. Set C=T=0 to disable it at positive r. -/
def Survives (bounded : Bool) (rule : List ℕ → ℕ → Bool) (q r k c T C : ℕ)
    (s : Trace q r k) : Prop :=
  let X := value s
  let x := X k
  let e := X (k+1)
  let l := loss bounded q r k e
  let N := r+e-x
  X 0=0 ∧ X 1=0 ∧ (if bounded then e≤c else c<e) ∧ l<r ∧
  (∀ i : Fin (k+1), X i.val < r+X (i.val+1)) ∧
  (∀ i : Fin (k+1), X i.val≤c → X i.val≤X (i.val+1)+(X i.val-(q-r))) ∧
  q*min (r-1) (l+1)<r*(k+1)+e ∧
  (∀ m : Fin k, 1 ≤ m.val → Step q r m.val (X m.val) (X (m.val+1)) (X (m.val+2))) ∧
  (Window q r k T C → ∃ j : Fin (k+2), T<X j.val) ∧
  (∀ d : Fin (r+1), 2≤d.val → d.val≤k+2 → 2*d.val-5≤q →
    demand q r k l N d.val x+(r:ℤ)*(∑ i∈range k, (X i:ℤ)) ≤ budget r k e x N) ∧
  rule (ExtInboxJointLevel.widthWord r k X) (r-1-l)=false

instance (bounded : Bool) (rule : List ℕ → ℕ → Bool) (q r k c T C : ℕ)
    (s : Trace q r k) : Decidable (Survives bounded rule q r k c T C s) := by
  unfold Survives
  infer_instance

def Level (bounded : Bool) (rule : List ℕ → ℕ → Bool) (q r k c T C : ℕ) : Prop :=
  ∀ s : Trace q r k, ¬Survives bounded rule q r k c T C s

instance (bounded : Bool) (rule : List ℕ → ℕ → Bool) (q r k c T C : ℕ) :
    Decidable (Level bounded rule q r k c T C) := by unfold Level; infer_instance

theorem level_width {D : CH.Digraph} {V : Finset ℕ} {u q r k e c T C : ℕ}
    (bounded : Bool) (rule : List ℕ → ℕ → Bool) (sound : ShapeClimbX.SoundX q r rule)
    (cert : Level bounded rule q r k c T C) (free : QFree D V q) (hu : u∈V)
    (reg : ∀ z∈V, (outN D V z).card=r) (r3 : 3≤r) (rq : r≤q) (strip : q≤2*r-6)
    (half : k+2≤q-q/2) (ind : ∀ d, 1≤d → d<r → CHdegAt q d)
    (low : PriorFloor D V r (k+2)) (past : PriorBounded D V q r c (k+2))
    (terminal : (puncture D V u (k+1)).card=r*(k+1)+e)
    (kind : if bounded then e≤c else c<e) :
    r≤(bfs D V u (k+2)).card+loss bounded q r k e := by
  classical
  by_contra! short
  let l := loss bounded q r k e
  change (bfs D V u (k+2)).card+l<r at short
  have eqCut : e<q := by cases bounded <;> simp [l,loss] at short <;> omega
  let P := fun i => (puncture D V u i).card
  have mono : Monotone P := monotone_nat_of_le_succ fun i => by
    dsimp only [P]
    rw [ExtFloorDepth.next_card (k := i)]
    omega
  have ex_bound (i : Fin (k+2)) : P i.val-r*i.val < r*(k+1)+q+1 := by
    have h := mono (show i.val ≤ k+1 by omega)
    change P i.val ≤ (puncture D V u (k+1)).card at h
    rw [terminal] at h
    omega
  let s : Trace q r k := fun i => ⟨P i.val-r*i.val,ex_bound i⟩
  let X := value s
  have valX (i : ℕ) (hi : i<k+2) : X i = P i-r*i := by simp [X,value,hi,s]
  have rep (i : ℕ) (hi : i<k+2) : (puncture D V u i).card=r*i+X i := by
    rw [valX i hi]
    dsimp only [P]
    have := low u hu i hi
    omega
  have zero : X 0=0 := by simp [valX 0 (by omega),P,puncture]
  have width (i : ℕ) (hi : i<k+1) :
      X i+(bfs D V u (i+1)).card=r+X (i+1) := by
    have h := @ExtFloorDepth.next_card D V u i
    rw [rep i (by omega),rep (i+1) (by omega),Nat.mul_succ] at h
    omega
  have root : (bfs D V u 1).card=r := by
    rw [bfs_pos one_ne_zero]
    exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
  have one : X 1=0 := by
    have h := width 0 (by omega)
    rw [zero] at h
    change 0+(bfs D V u 1).card=r+X 1 at h
    omega
  have lastE : X (k+1)=e := by have h := rep (k+1) (by omega); omega
  let N := (bfs D V u (k+1)).card
  have deg (z : ℕ) (hz : z∈V) := (reg z hz).ge
  have np : 0<N := by
    by_contra! no
    exact empty_top_until_q free hu deg (by omega) rq strip half terminal
      eqCut (by change N=0; omega)
  have relation := width k (by omega)
  change X k+N = r+X (k+1) at relation
  rw [lastE] at relation
  have nEq : r+e-X k=N := by omega
  have top : 0<(layer D V (k+1) u).card := by simpa [N,bfs_pos (by omega : k+1 ≠ 0)] using np
  have widths (i : ℕ) (hi : i<k+1) :
      (layer D V (i+1) u).card=r+X (i+1)-X i := by
    have h := width i hi
    rw [bfs_pos (by omega)] at h
    omega
  apply cert s
  change X 0=0 ∧ X 1=0 ∧ (if bounded then X (k+1)≤c else c<X (k+1)) ∧
    loss bounded q r k (X (k+1))<r ∧
    (∀ i : Fin (k+1), X i.val < r+X (i.val+1)) ∧
    (∀ i : Fin (k+1), X i.val≤c → X i.val≤X (i.val+1)+(X i.val-(q-r))) ∧
    q*min (r-1) (loss bounded q r k (X (k+1))+1)<r*(k+1)+X (k+1) ∧
    (∀ m : Fin k, 1 ≤ m.val → Step q r m.val (X m.val) (X (m.val+1)) (X (m.val+2))) ∧
    (Window q r k T C → ∃ j : Fin (k+2), T<X j.val) ∧
    (∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ k+2 → 2*d.val-5 ≤ q →
      demand q r k (loss bounded q r k (X (k+1))) (r+X (k+1)-X k) d.val (X k)+(r:ℤ)*(∑ i ∈ range k, (X i:ℤ))
      ≤ budget r k (X (k+1)) (X k) (r+X (k+1)-X k)) ∧
    rule (ExtInboxJointLevel.widthWord r k X) (r-1-loss bounded q r k (X (k+1)))=false
  rw [lastE]
  rw [show loss bounded q r k e=l from rfl]
  refine ⟨zero,one,kind,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h := earlier_positive hu (show i.val≤k by omega) top
    rw [widths _ i.isLt] at h
    omega
  · intro i hi
    exact prior_width rq past (by have := i.isLt; omega) hu hi (rep i.val (by omega))
      (rep (i.val+1) (by omega))
  · by_contra! cheap
    let d := min (r-1) (l+1)
    exact ExtInboxWindowLevel.order_at free hu deg (by omega)
      (ind d (by dsimp [d]; omega) (by dsimp [d]; omega)) terminal r3 cheap (by dsimp [d]; omega)
  · intro m hm
    exact graph_step free hu deg r3 rq hm (by omega) (by omega) ind
      (fun v hv i hi => low v hv i (by omega)) (rep _ (by omega)) (rep _ (by omega))
      (rep _ (by omega))
  · rintro ⟨time,tri,fit,slack,prices,clock⟩
    by_contra! absent
    have bounded (j : ℕ) (hj : j<k+2) : (puncture D V u j).card≤r*j+T := by
      have b := absent ⟨j,hj⟩
      change X j≤T at b
      rw [rep j hj]
      omega
    have floor := no_dip (K := k+2) free hu deg r3 root time bounded tri fit slack prices
      (by simpa using clock) (k+2) (by omega) le_rfl
    omega
  · intro d d2 dk win
    have dr : d.val ≤ r := by omega
    have safe : 1≤l ∨ N≤q := by
      cases bounded <;> simp only [l,loss,Bool.false_eq_true,ite_false,ite_true] <;> omega
    have bill := area_cost free hu deg (by omega : 2*k≤q) (by omega) (show (bfs D V u (k+1)).card=N from rfl)
      np (by omega) safe d2 dr (dr.trans rq) win dk short low
      (rep k (by omega)) terminal
    have area : (∑ i ∈ range k, (X i:ℤ)) =
        ∑ i ∈ range k, (((puncture D V u i).card:ℤ)-(r:ℤ)*i) := by
      apply sum_congr rfl
      intro i hi
      rw [valX _ (by have := mem_range.mp hi; omega)]
      dsimp only [P]
      rw [Nat.cast_sub (low u hu i (by have := mem_range.mp hi; omega)),Nat.cast_mul]
    rw [nEq,area]
    exact bill
  · apply Bool.eq_false_iff.mpr
    intro hit
    apply sound D V u
      (ExtInboxJointLevel.widthWord r k X) (r-1-l) free deg hu (reg u hu) _ _ hit
    · intro i hi
      simp only [ExtInboxJointLevel.widthWord,List.length_map,List.length_range] at hi
      rw [widths i hi]
      simp [ExtInboxJointLevel.widthWord,List.getD_eq_getElem?_getD,hi]
    · simp only [ExtInboxJointLevel.widthWord,List.length_map,List.length_range]
      rw [← bfs_pos (by omega : k+1+1≠0)]
      change (bfs D V u (k+2)).card ≤ r-1-l
      omega


theorem paired_ch {q r c : ℕ} (r3 : 3≤r) (rq : r≤q)
    (rule : List ℕ → ℕ → Bool) (sound : ShapeClimbX.SoundX q r rule)
    (bounded : ∀ k, k+2≤q-q/2 → ∃ T C, Level true rule q r k c T C)
    (large : ∀ k, ExtDeepFloor.K q r<k+2 → k+2≤q-q/2 → ∃ T C, Level false rule q r k c T C)
    (ind : ∀ d, 1≤d → d<r → CHdegAt q d) : CHdegAt q r := by
  by_cases strip : q≤2*r-6
  · apply ch_of_paired (c := c) (by omega) rq
    · intro k half D V u e free hu reg low past prev ec
      obtain ⟨T,C,cert⟩ := bounded k half
      exact level_width true rule sound cert free hu reg r3 rq strip half ind low past prev ec
    · intro k deep half D V u e free hu reg low past prev ec
      obtain ⟨T,C,cert⟩ := large k deep half
      exact level_width false rule sound cert free hu reg r3 rq strip half ind low past prev ec
  · exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

#print axioms empty_top_until_q
#print axioms level_width
#print axioms paired_ch
end LeanCH.BR.ExtInboxPairedTests
