import checkpoints.laws_external_20261130.results.ext_inbox_geometric_level

namespace LeanCH.BR.ExtInboxJointLevel
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction
open DotTwoPassShellTransport (layer)
open ExtInboxWindowPeak ExtInboxPairCredit ExtInboxGeometricTrace

/-- Before the first failure each cumulative excess is bounded by the size
of the last punctured ball, which is strictly less than r(k+2). -/
abbrev Trace (r k : ℕ) := Fin (k+2) → Fin (r*(k+2)+1)

def value {r k : ℕ} (s : Trace r k) (i : ℕ) : ℕ :=
  if h : i<k+2 then (s ⟨i,h⟩).val else 0

def widthWord (r k : ℕ) (X : ℕ → ℕ) : List ℕ :=
  (List.range (k+1)).map (fun i => r+X (i+1)-X i)

/-- The same finite trace must pass the geometric, area, window and shape
tests. The registered rule uses the largest width consistent with failure. -/
def Survives (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) (s : Trace r k) : Prop :=
  let X := value s
  let x := X k
  let e := X (k+1)
  let N := r+e-x
  X 0=0 ∧ X 1=0 ∧ e+a<r ∧
  (∀ i : Fin (k+1), X i.val < r+X (i.val+1)) ∧
  q*min (r-1) (e+a+1)<r*(k+1)+e ∧
  (∀ m : Fin k, 1 ≤ m.val → Step q r m.val (X m.val) (X (m.val+1)) (X (m.val+2))) ∧
  (∃ j : Fin (k+2), T<X j.val) ∧
  (∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ k+2 → 2*d.val-5 ≤ q →
    demand q r k (e+a) N d.val x+(r:ℤ)*(∑ i ∈ range k, (X i:ℤ)) ≤ budget r k e x N) ∧
  rule (widthWord r k X) (r-1-e-a)=false

instance (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) (s : Trace r k) : Decidable (Survives rule q r k a T s) := by
  unfold Survives
  infer_instance

def Level (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Prop := ∀ s : Trace r k, ¬Survives rule q r k a T s

instance (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) : Decidable (Level rule q r k a T) := by
  unfold Level
  infer_instance

private theorem earlier_positive {D : CH.Digraph} {V : Finset ℕ} {u i k : ℕ}
    (hu : u ∈ V) (ik : i ≤ k) (top : 0 < (layer D V (k + 1) u).card) :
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

/-- For arbitrary strip parameters, exhaustive rejection of the joint finite
predicate supplies the successor floor under the ordinary induction inputs. -/
theorem level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (rule : List ℕ → ℕ → Bool)
    (sound : ShapeClimbX.SoundX q r rule)
    (cert : Level rule q r k a T) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r)
    (slack : r + T + 1 ≤ q) (prices : Prices q r T) (clock : k + C + 2*T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k+2)).card+(e+a) := by
  classical
  by_contra! short
  let P := fun i => (puncture D V u i).card
  have mono : Monotone P := monotone_nat_of_le_succ fun i => by
    dsimp only [P]
    rw [ExtFloorDepth.next_card (k := i)]
    omega
  have ex_bound (i : Fin (k+2)) : P i.val-r*i.val < r*(k+2)+1 := by
    have h := mono (show i.val ≤ k+1 by omega)
    change P i.val ≤ (puncture D V u (k+1)).card at h
    rw [terminal] at h
    rw [show r*(k+2)=r*(k+1)+r by ring]
    omega
  let s : Trace r k := fun i => ⟨P i.val-r*i.val,ex_bound i⟩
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
  have deg (z : ℕ) (hz : z ∈ V) := (reg z hz).ge
  have np : 0<N := by
    by_contra! no
    exact ExtPairTheorem.empty_top free hu deg (by omega) rq strip half terminal
      (by omega) (by change N=0; omega)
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
  change X 0=0 ∧ X 1=0 ∧ X (k+1)+a<r ∧
    (∀ i : Fin (k+1), X i.val < r+X (i.val+1)) ∧
    q*min (r-1) (X (k+1)+a+1)<r*(k+1)+X (k+1) ∧
    (∀ m : Fin k, 1 ≤ m.val → Step q r m.val (X m.val) (X (m.val+1)) (X (m.val+2))) ∧
    (∃ j : Fin (k+2), T<X j.val) ∧
    (∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ k+2 → 2*d.val-5 ≤ q →
      demand q r k (X (k+1)+a) (r+X (k+1)-X k) d.val (X k)+(r:ℤ)*(∑ i ∈ range k, (X i:ℤ))
      ≤ budget r k (X (k+1)) (X k) (r+X (k+1)-X k)) ∧
    rule (widthWord r k X) (r-1-X (k+1)-a)=false
  rw [lastE]
  refine ⟨zero,one,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have h := earlier_positive hu (show i.val ≤ k by omega) top
    rw [widths _ i.isLt] at h
    omega
  · by_contra! cheap
    let d := min (r-1) (e+a+1)
    exact ExtInboxWindowLevel.order_at free hu deg (by omega)
      (ind d (by dsimp [d]; omega) (by dsimp [d]; omega)) terminal r3 cheap (by dsimp [d]; omega)
  · intro m hm
    exact graph_step free hu deg r3 rq hm (by omega) (by omega) ind
      (fun v hv i hi => low v hv i (by omega)) (rep _ (by omega)) (rep _ (by omega))
      (rep _ (by omega))
  · by_contra! absent
    have bounded (j : ℕ) (hj : j<k+2) : (puncture D V u j).card ≤ r*j+T := by
      have b := absent ⟨j,hj⟩
      change X j ≤ T at b
      rw [rep j hj]
      omega
    have floor := no_dip (K := k+2) free hu deg r3 root time bounded tri fit slack prices
      (by simpa using clock) (k+2) (by omega) le_rfl
    omega
  · intro d d2 dk win
    have dr : d.val ≤ r := by omega
    have bill := area_cost free hu deg (by omega : 2*k ≤ q) (by omega) (show (bfs D V u (k+1)).card=N from rfl)
      np (by omega) (by omega : 1 ≤ e+a ∨ N ≤ q) d2 dr (dr.trans rq) win dk short low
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
      (widthWord r k X) (r-1-e-a) free deg hu (reg u hu) _ _ hit
    · intro i hi
      simp only [widthWord,List.length_map,List.length_range] at hi
      rw [widths i hi]
      simp [widthWord,List.getD_eq_getElem?_getD,hi]
    · simp only [widthWord,List.length_map,List.length_range]
      rw [← bfs_pos (by omega : k+1+1 ≠ 0)]
      change (bfs D V u (k+2)).card ≤ r-1-e-a
      omega

/-- info: 'LeanCH.BR.ExtInboxJointLevel.level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms level_floor
end LeanCH.BR.ExtInboxJointLevel
