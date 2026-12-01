import checkpoints.laws_external_20261130.results.ext_inbox_prefix_window
import checkpoints.laws_external_20261130.results.ext_positive_return
import checkpoints.laws_external_20261130.results.ext_diagonal_flat_core
import checkpoints.laws_external_20261130.results.ext_p1_one_unit
import checkpoints.laws_external_20261130.results.ext_p1_bounded_mass
import checkpoints.laws_external_20261130.results.ext_returning_target
import checkpoints.laws_external_20261130.results.ext_l2_raw_multiplicity

namespace LeanCH.BR.ExtInboxPrefixReturns
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtInboxPrefixWindow
open DotTwoPassShellTransport (layer)

def UnitBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let K := ws.length+1
  let m := ∑ i ∈ Icc 1 ws.length, (width ws i-r)
  last < r ∧ 10 ≤ r ∧ K ≤ q-q/2 ∧
    ((r+1 ≤ q ∧ q ≤ 2*r-6 ∧ m ≤ 1) ∨ (r+3 ≤ q ∧ m ≤ 2) ∨
      (r+2 ≤ q ∧ q ≤ 2*r ∧ ∃ w : Fin K, 2 ≤ w.val ∧
        ∀ i ∈ Icc 1 ws.length, width ws i=if i=w.val then r+1 else r))

def FlatBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  last < r ∧ 3 ≤ r ∧ r ≤ q ∧ 2 ≤ ws.length ∧
    (∀ i ∈ Icc 1 (ws.length-1), width ws i=r) ∧
    ((ws.length+1 ≤ r ∧ width ws ws.length ≤ r) ∨
      (r+2 ≤ q ∧ ws.length < q ∧ width ws ws.length ≤ q))

def EarlyBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let x := width ws ws.length-r-1
  1 ≤ ws.length ∧ 10 ≤ r ∧ r+2 ≤ q ∧ ws.length+1 ≤ q ∧
    mass ws (ws.length-1) ≤ 2*r ∧ 1 ≤ x ∧ x < r ∧ width ws ws.length=r+1+x ∧ last+x ≤ r

def ReturningBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let k := ws.length-1
  let E := mass ws ws.length-ws.length*r
  1 ≤ ws.length ∧ r ≤ q ∧ ws.length+1 ≤ q ∧ 0 < mass ws k ∧
    k*r ≤ mass ws k ∧ ws.length*r ≤ mass ws ws.length ∧ last < min r (q-E) ∧
    ∃ d : Fin r, 1 ≤ d.val ∧ r+E ≤ d.val*(E+d.val) ∧ k*r+d.val*(E+d.val) ≤ q*d.val

def RawBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let n := ws.length
  let d := r-last
  let l := mass ws (n-1)
  1 ≤ n ∧ n+1 ≤ q ∧ last < r ∧ l < d ∧ 0 < width ws n ∧ width ws n < q+(d-l)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (UnitBlock q r ws last) := by unfold UnitBlock; infer_instance
instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (FlatBlock q r ws last) := by unfold FlatBlock; infer_instance
instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (EarlyBlock q r ws last) := by unfold EarlyBlock; infer_instance
instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (ReturningBlock q r ws last) := by unfold ReturningBlock; infer_instance
instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RawBlock q r ws last) := by unfold RawBlock; infer_instance

def scalar (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  decide (UnitBlock q r ws last ∨ FlatBlock q r ws last ∨ EarlyBlock q r ws last ∨
    ReturningBlock q r ws last ∨ RawBlock q r ws last)

theorem scalar_sound {q r : ℕ} (ind : ∀ d, 1 ≤ d → d < r → ExtRowInduction.CHdegAt q d) :
    ShapeClimbX.SoundX q r (scalar q r) := by
  classical
  intro D V u ws last free deg hu root obs bound hit
  have top : (bfs D V u (ws.length+1)).card ≤ last := by
    simpa only [bfs_pos (Nat.succ_ne_zero ws.length)] using bound
  have pred (n : ℕ) (hn : 1 ≤ n) (hl : n ≤ ws.length) :=
    observed_width obs hn hl
  have acct (n : ℕ) (hl : n ≤ ws.length) := observed_mass obs hl
  rcases of_decide_eq_true hit with unit|flat|early|ret|raw
  · obtain ⟨short,r10,half,alt⟩ := unit
    have first (hq : 1 ≤ q) : (bfs D V u 1).card=r := by
      rw [bfs_pos one_ne_zero]
      exact ShapeClimbRoot.layer_one_card free hq hu root
    have sumEq : (∑ i ∈ Icc 1 (ws.length+1-1), ((bfs D V u i).card-r)) =
        ∑ i ∈ Icc 1 ws.length, (width ws i-r) := by
      rw [Nat.add_sub_cancel]
      apply sum_congr rfl
      intro i hi
      rw [pred i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
    rcases alt with ⟨slack,strip,small⟩|⟨slack,small⟩|⟨slack,strip,w,w2,profile⟩
    · have f := ExtP1OneRise.one_positive_no_dip free hu deg r10 slack strip half
        (first (by omega)) (sumEq.le.trans small) (ws.length+1) (by omega) le_rfl
      omega
    · have f := ExtP1BoundedMass.two_units_half_all free hu deg r10 slack half (first (by omega))
        (sumEq.le.trans small) (ws.length+1) (by omega) le_rfl
      omega
    · have f := ExtP1OneRise.no_repaid_dip_half free hu deg r10 slack strip w2 w.isLt half
        (fun i hi hj => (pred i hi (by omega)).trans (profile i (mem_Icc.mpr ⟨hi,by omega⟩)))
      omega
  · obtain ⟨short,r3,rq,n2,prior,near|wide⟩ := flat
    · obtain ⟨clock,lastw⟩ := near
      let k := ws.length-1
      have nk : k+1=ws.length := by dsimp [k]; omega
      have f := ExtDiagonalFlatCore.flat_prefix_narrow_next (k := k) free hu deg r3 rq (by dsimp [k]; omega)
        (by omega) (fun i hi hj => (pred i hi (by omega)).trans (prior i (mem_Icc.mpr ⟨hi,hj⟩)))
        (by rw [nk,pred _ (by omega) le_rfl]; exact lastw)
      rw [show k+2=ws.length+1 by omega] at f
      omega
    · obtain ⟨slack,nq,lastw⟩ := wide
      obtain ⟨z,hz,clean⟩ := ClaudeLawS2.clean_vertex (k := ws.length) (bfs D V u) free (bfs_sub hu)
        r3 slack n2 nq (fun i _ => bfs_depth i)
        (fun i hi hj => (pred i hi (by omega)).trans (prior i (mem_Icc.mpr ⟨hi,by omega⟩)))
        ((pred _ (by omega) le_rfl).le.trans lastw) (bfs_disj _ _ (by omega))
        (fun i _ _ v hv => deg v (bfs_sub hu i hv))
        (fun i hi hj => bfs_step free hu i hi (by omega))
        (fun z hz => ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ ws.length-1)
          (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ ws.length)]))
      have f := (deg z (bfs_sub hu _ hz)).trans (card_le_card clean)
      omega
  · obtain ⟨n1,r10,slack,clock,small,x1,xr,wide,short⟩ := early
    let k := ws.length-1
    have nk : k+1=ws.length := by dsimp [k]; omega
    have f := ExtPositiveReturn.no_positive_return_above (k := k) free hu deg r10 slack (by omega)
      ((acct k (by dsimp [k]; omega)).le.trans small) x1 xr (by rw [nk,pred _ n1 le_rfl]; exact wide)
    rw [show k+2=ws.length+1 by omega] at f
    omega
  · obtain ⟨n1,rq,clock,ne,prior,excess_floor,short,d,d1,lower,bill⟩ := ret
    let k := ws.length-1
    have nk : k+1=ws.length := by dsimp [k]; omega
    have pre := acct k (by dsimp [k]; omega)
    have fin := acct ws.length le_rfl
    have f := ExtReturningTarget.target_at_endpoint (k := k) free hu deg rq (by omega)
      d1 d.isLt.le (ind d.val d1 d.isLt) (card_pos.mp (by rw [pre]; exact ne))
      (by dsimp [k] at pre ⊢; omega)
      (by rw [nk,fin]; omega) lower bill
    rw [show k+2=ws.length+1 by omega] at f
    omega
  · obtain ⟨n1,clock,short,small,wpos,size⟩ := raw
    let k := ws.length-1
    have nk : k+1=ws.length := by dsimp [k]; omega
    let d := r-last
    let l := mass ws k
    have h := ExtL2RawMultiplicity.raw_rows (j := k) (d := d) (l := l) free hu (by omega) deg
      (by rw [show k+2=ws.length+1 by omega]; dsimp [d]; omega)
      (by rw [nk,pred _ n1 le_rfl]; exact size)
    have empty : ((bfs D V u (k+1)).filter (fun z => l < (outN D (puncture D V u k) z).card))=∅ := by
      apply filter_eq_empty_iff.mpr
      intro z _
      have cap := card_le_card (show outN D (puncture D V u k) z ⊆ puncture D V u k from
        fun y hy => (mem_outN.mp hy).1)
      rw [acct k (by dsimp [k]; omega)] at cap
      exact Nat.not_lt.mpr cap
    change min (bfs D V u (k+1)).card (d-l) ≤ _ at h
    rw [empty,card_empty,nk,pred _ n1 le_rfl] at h
    dsimp [d,l,k] at h
    omega

/-- info: 'LeanCH.BR.ExtInboxPrefixReturns.scalar_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_sound
end LeanCH.BR.ExtInboxPrefixReturns
