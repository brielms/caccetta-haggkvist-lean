import checkpoints.laws_external_20261130.results.ext_pair_sharp
import checkpoints.laws_external_20261130.results.ext_ch_q_le_6
import checkpoints.laws_external_20261130.results.ext_excess_area
import checkpoints.laws_external_20261130.results.ext_one_rise_gap

namespace LeanCH.BR.ExtResidualCore
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- Punctured order after the first j widths, indexed from zero in the list. -/
def order (ws : List ℕ) (j : ℕ) := ∑ i ∈ range j, ws.getD i 0

def endpoint (r k : ℕ) (ws : List ℕ) := order ws (k+1)-r*(k+1)

def hx (degs : Finset ℕ) (q r P N : ℕ) : Prop :=
  let loss := r-N
  loss=0 ∨ (q+1)*(loss+1) ≤ 2*P ∧ ∀ d ∈ degs, d ≤ loss → q*d<P

/-- The pair inequality evaluated using every actual width and the signed
height of the completion at degree d. -/
def pairSurvives (q r k e d : ℕ) (ws : List ℕ) : Prop :=
  let X := fun i => (order ws i : ℤ)-(r:ℤ)*i
  let n := (ws.getD k 0 : ℤ)-r
  let H := ExtPairSharp.height q r k e (ws.getD k 0) d
  (∑ i ∈ range k, (ws.getD i 0 : ℤ)*max 0 (H-(r:ℤ)*((k:ℤ)-1-i))) ≤
    (r:ℤ)*k*((r:ℤ)-1)+2*r*k*(X k+n)-2*r*(∑ i ∈ range k,X i)+(X k)^2-X k+2*n*X k

def windowSurvives (q r k : ℕ) (ws : List ℕ) : Prop :=
  let n := r/4
  let pos := ∑ i ∈ range (k+1), (ws.getD i 0-r)
  let early := ((range (n+1)).filter fun i => r<ws.getD i 0).card
  n<2 ∨ q<r ∨ (n+((n+1)/2-pos)/2<k ∧ (2*n ≤ pos ∨ n+((n+1)/2-early)/2<k))

def Survives (degs : Finset ℕ) (shape : List ℕ → ℕ → Bool) (q r k : ℕ) (ws : List ℕ) : Prop :=
  let e := endpoint r k ws
  let last := r-1-e
  ws.length=k+1 ∧ ws.getD 0 0=r ∧ (∀ i ∈ range (k+1), 0<ws.getD i 0) ∧
    (∀ i ∈ range (k+2), r*i ≤ order ws i) ∧ e<r ∧ q*(e+1)<order ws (k+1) ∧
    (∀ j ∈ Icc 1 (k+1), hx degs q r (order ws j) (ws.getD j last)) ∧
    (∀ d ∈ Icc 2 (min r (k+2)), 2*d-5 ≤ q → pairSurvives q r k e d ws) ∧
    windowSurvives q r k ws ∧ shape ws last=false

instance (degs : Finset ℕ) (q r P N : ℕ) : Decidable (hx degs q r P N) := by unfold hx; infer_instance
instance (q r k e d : ℕ) (ws : List ℕ) : Decidable (pairSurvives q r k e d ws) := by
  unfold pairSurvives; infer_instance
instance (q r k : ℕ) (ws : List ℕ) : Decidable (windowSurvives q r k ws) := by
  unfold windowSurvives; infer_instance
instance (degs : Finset ℕ) (shape : List ℕ → ℕ → Bool) (q r k : ℕ) (ws : List ℕ) : Decidable (Survives degs shape q r k ws) := by
  unfold Survives; infer_instance

private theorem actual_hx {D : CH.Digraph} {V degs : Finset ℕ} {u q r j N : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (cert : ∀ d ∈ degs, ExtRowInduction.CHdegAt q d) (jq : j + 1 ≤ q) (ne : (puncture D V u j).Nonempty)
    (next : (bfs D V u (j + 1)).card ≤ N) : hx degs q r (puncture D V u j).card N := by
  classical
  let U := puncture D V u j
  let W := bfs D V u (j+1)
  let loss := r-N
  change loss=0 ∨ _
  by_cases zero : loss=0
  · exact Or.inl zero
  apply Or.inr
  have uv : U ⊆ V := by
    intro x xm
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp xm
    exact bfs_sub hu i xi
  have lower (v : ℕ) (vm : v ∈ U) : loss ≤ (outN D U v).card := by
    have inc : outN D V v \ W ⊆ outN D U v := by
      intro x xm
      obtain ⟨xo,xn⟩ := mem_sdiff.mp xm
      have loc := puncture_step free hu jq vm xo
      rw [puncture_succ] at loc
      exact mem_outN.mpr ⟨(mem_union.mp loc).resolve_right xn,(mem_outN.mp xo).2⟩
    have := card_le_card inc
    have := card_le_card_sdiff_add_card (s := outN D V v) (t := W)
    have := deg v (uv vm)
    change W.card ≤ N at next
    dsimp [loss]
    omega
  exact ⟨ExtCHQLe6.chvatal_szemeredi q D U loss ne (by omega) lower (free.mono_set uv),
    fun d hd dl => cert d hd D U ne (fun v vm => dl.trans (lower v vm)) (free.mono_set uv)⟩

private theorem terminal_order {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r-6) (half : k + 2 ≤ q - q/2)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e) (er : e < r)
    (short : (bfs D V u (k + 2)).card + e < r) : q*(e+1)<(puncture D V u (k+1)).card := by
  let m := q-q/2
  let d := min (e+1) m
  have d1 : 1 ≤ d := by dsimp [d,m]; omega
  have dm : d ≤ m := min_le_right _ _
  have mr : m ≤ r := by dsimp [m]; omega
  have de : d ≤ e+1 := min_le_left _ _
  have ch : ExtRowInduction.CHdegAt q d := by
    by_cases one : d=1
    · rw [one]; exact ExtRowInduction.base_one
    exact ExtCapstoneDegree.capstone_degree (by omega) (dm.trans (mr.trans rq)) (by dsimp [m] at dm; omega)
  have ne : (puncture D V u (k+1)).Nonempty := card_pos.mp (by
    rw [prev]; have := Nat.mul_pos (by omega : 0<r) (by omega : 0<k+1); omega)
  have lb := ExtDepthRegion.prefix_order (k := k+1) free hu deg (by omega)
    (show (bfs D V u (k+2)).card+d ≤ r by omega) ne ch
  by_cases useE : e+1 ≤ m
  · simpa only [d,min_eq_left useE] using lb
  rw [show d=m from min_eq_right (by omega),prev] at lb
  have cap := Nat.mul_le_mul rq (show k+2 ≤ m from half)
  exfalso
  nlinarith only [lb,cap,er]

private theorem shift_sum (f : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ Icc 1 j, f i = ∑ i ∈ range j, f (i+1) := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

private theorem window_of_failure {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} {ws : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (observed : ∀ i, i < k + 1 → (bfs D V u (i + 1)).card = ws.getD i 0)
    (miss : (puncture D V u (k + 2)).card < (k + 2) * r) : windowSurvives q r k ws := by
  classical
  let n := r/4
  by_cases small : n<2
  · exact Or.inl small
  apply Or.inr
  apply Or.inr
  have h := ExtPairedCumulative.deficient_early_wide_or_mass free hu deg (by omega : 2 ≤ n) rfl rq miss
  have nk := h.1
  let pos := ∑ i ∈ range (k+1), (ws.getD i 0-r)
  have mass : (∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r))=pos := by
    rw [shift_sum]
    exact sum_congr rfl (fun i im => by rw [observed i (mem_range.mp im)])
  have width : ((Icc 1 (n+1)).filter (fun i => r<(bfs D V u i).card)).card=
      ((range (n+1)).filter (fun i => r<ws.getD i 0)).card := by
    rw [card_filter,shift_sum,card_filter]
    exact sum_congr rfl (fun i im => by rw [observed i (by have := mem_range.mp im; omega)])
  constructor
  · by_contra! range
    have floor := ExtPairedCumulative.cumulative_floor free hu deg (by omega : 2 ≤ n) rfl rq range mass.le
    exact miss.not_ge (floor _ le_rfl)
  rcases h.2 with big | few
  · exact Or.inl (big.trans mass.le)
  · rw [width] at few
    exact Or.inr (by dsimp [n] at *; omega)

private theorem pair_of_failure {D : CH.Digraph} {V : Finset ℕ} {u q r k e d : ℕ} {ws : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (half : k + 2 ≤ q - q/2) (observed : ∀ i, i < k + 1 → (bfs D V u (i + 1)).card = ws.getD i 0)
    (orders : ∀ j, j ≤ k + 1 → (puncture D V u j).card = order ws j)
    (prior : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (topPos : 0 < ws.getD k 0) (topSize : ws.getD k 0 ≤ 2 * q) (safe : 1 ≤ e ∨ ws.getD k 0 ≤ q)
    (d2 : 2 ≤ d) (dr : d ≤ r) (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + e < r) : pairSurvives q r k e d ws := by
  classical
  let h := max 1 (ws.getD k 0+d-r)
  let H := ExtPairSharp.height q r k e (ws.getD k 0) d
  have top := observed k (by omega)
  have raw := ExtPairTheorem.graph_budget (k := k) (e := e) (d := d) (h := h) free hu deg (by omega) (by omega) (by simpa [top] using topSize)
    (le_max_left 1 (ws.getD k 0+d-r)) (by rw [top]; omega)
    (by rw [top]; omega) (by simpa [top] using safe) d2 (dr.trans rq) win dk short prior H
    (by rw [top,add_sub_assoc]; exact le_rfl)
  have rows : (∑ i ∈ range k, ((bfs D V u (i+1)).card : ℤ)*max 0 (H-(r:ℤ)*((k:ℤ)-1-i)))=
      ∑ i ∈ range k, (ws.getD i 0 : ℤ)*max 0 (H-(r:ℤ)*((k:ℤ)-1-i)) :=
    sum_congr rfl (fun i im => by rw [observed i (by have := mem_range.mp im; omega)])
  have area : (∑ i ∈ range k, (((puncture D V u i).card : ℤ)-(r:ℤ)*i))=
      ∑ i ∈ range k, ((order ws i : ℤ)-(r:ℤ)*i) :=
    sum_congr rfl (fun i im => by rw [orders i (by have := mem_range.mp im; omega)])
  dsimp only at raw
  rw [rows,top,orders k (by omega),area] at raw
  exact raw

/-- Every first failure on an exact-degree root yields a numerical residual
on its actual sequence of widths. Previous floors apply at all roots. -/
theorem failure_profile {degs : Finset ℕ} {shape : List ℕ → ℕ → Bool} {D : CH.Digraph}
    {V : Finset ℕ} {u q r k : ℕ} (cert : ∀ d ∈ degs, ExtRowInduction.CHdegAt q d)
    (sound : ShapeClimbX.SoundX q r shape)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (root : (outN D V u).card = r) (r2 : 2 ≤ r) (rq : r ≤ q)
    (strip : q ≤ 2 * r-6) (half : k + 2 ≤ q - q/2)
    (prior : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (miss : (puncture D V u (k + 2)).card < r * (k + 2)) :
    ∃ ws, Survives degs shape q r k ws := by
  classical
  let w := fun i => (bfs D V u (i+1)).card
  let ws := (List.range (k+1)).map w
  have len : ws.length=k+1 := by simp [ws]
  have get (i : ℕ) (il : i<k+1) (x : ℕ) : ws.getD i x=w i := by
    have lim : i<ws.length := by omega
    rw [List.getD_eq_getElem _ _ lim]
    simp [ws,List.getElem_range]
  have observed (i : ℕ) (il : i<k+1) := (get i il 0).symm
  have orders (j : ℕ) (jl : j ≤ k+1) : (puncture D V u j).card=order ws j := by
    rw [puncture_card,shift_sum]
    exact sum_congr rfl (fun i im => (get i (by have := mem_range.mp im; omega) 0).symm)
  let e := endpoint r k ws
  have before := prior u hu (k+1) (by omega)
  have prev : (puncture D V u (k+1)).card=r*(k+1)+e := by
    dsimp only [e,endpoint]; rw [←orders (k+1) le_rfl]; omega
  have final : (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card :=
    ExtFloorDepth.next_card (k := k+1)
  have short : (bfs D V u (k+2)).card+e<r := by
    rw [show r*(k+2)=r*(k+1)+r by ring] at miss
    omega
  have er : e<r := by omega
  have topPos : 0<(bfs D V u (k+1)).card := by
    by_contra! zero
    exact ExtPairTheorem.empty_top free hu deg r2 rq strip half prev er (by omega)
  have topsmall : (bfs D V u (k+1)).card ≤ r+e := by
    have := prior u hu k (by omega)
    have := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    rw [Nat.mul_succ] at prev
    omega
  have earlier (i : ℕ) (il : i ≤ k) : (bfs D V u (i+1)).Nonempty := by
    obtain ⟨v,vm⟩ := card_pos.mp topPos
    have parent (j : ℕ) (ij : i ≤ j) : ∀ z ∈ bfs D V u (j+1), (bfs D V u (i+1)).Nonempty := by
      induction j, ij using Nat.le_induction with
      | base => exact fun z zm => ⟨z,zm⟩
      | succ j ij ih =>
        intro z zm
        obtain ⟨y,ym,_⟩ := ExtFlatTopTail.bfs_parent hu (by omega) zm
        exact ih y ym
    exact parent k il v vm
  have lastBound : (bfs D V u (k+2)).card ≤ r-1-e := by omega
  have first : w 0=r := by
    change (bfs D V u 1).card=r
    rw [bfs_pos one_ne_zero]
    exact ShapeClimbRoot.layer_one_card free (by omega) hu root
  refine ⟨ws,len,(get 0 (by omega) 0).trans first,?_,?_,er,?_,?_,?_,?_,?_⟩
  · intro i im
    have lim := mem_range.mp im
    rw [get i lim 0]
    exact card_pos.mpr (earlier i (by omega))
  · intro i im
    have lim := mem_range.mp im
    exact (prior u hu i lim).trans (orders i (by omega)).le
  · exact (terminal_order free hu deg r2 rq strip half prev er short).trans_le (orders _ le_rfl).le
  · intro j jm
    obtain ⟨j1,jl⟩ := mem_Icc.mp jm
    rw [←orders j jl]
    apply actual_hx free hu deg cert (by omega)
    · have pos := Nat.mul_pos (by omega : 0<r) (by omega : 0<j)
      exact card_pos.mp (pos.trans_le (prior u hu j (by omega)))
    by_cases old : j<k+1
    · exact (get j old _).ge
    rw [show j=k+1 by omega]
    rw [List.getD_eq_default ws (r-1-e) (show ws.length ≤ k+1 by omega)]
    exact lastBound
  · intro d dm win
    obtain ⟨d2,drk⟩ := mem_Icc.mp dm
    have desc := get k (by omega) 0
    apply pair_of_failure free hu deg rq half observed orders prior
      (by change 0<w k at topPos; omega) (by change w k ≤ r+e at topsmall; omega)
      (by change w k ≤ r+e at topsmall; omega) d2 (by omega) win (by omega) short
  · exact window_of_failure free hu deg rq observed (by simpa [Nat.mul_comm] using miss)
  by_contra! hit
  apply sound D V u ws (r-1-e) free deg hu root
  · intro i il
    rw [←bfs_pos (Nat.succ_ne_zero _)]
    exact (get i (by omega) 0).symm
  · rw [len,←bfs_pos (Nat.succ_ne_zero _)]
    exact lastBound
  simpa only [Bool.not_eq_false] using hit

/-- Residual emptiness certifies the desired level on a regularized graph.
It suffices to know earlier floors on regular spanning subgraphs on the same
vertex set. -/
theorem level_of_no_residual_with {degs : Finset ℕ} {shape : List ℕ → ℕ → Bool}
    {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ}
    (cert : ∀ d ∈ degs, ExtRowInduction.CHdegAt q d) (sound : ShapeClimbX.SoundX q r shape)
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r-6) (half : k + 2 ≤ q - q/2)
    (none : ∀ ws, ¬Survives degs shape q r k ws)
    (prior : ∀ F : CH.Digraph, QFree F V q → (∀ v ∈ V, (outN F V v).card=r) →
      ∀ v ∈ V, ∀ j, j<k+2 → r*j ≤ (puncture F V v j).card)
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∀ u ∈ V, r*(k+2) ≤ (puncture D V u (k+2)).card := by
  intro u hu
  obtain ⟨F,sub,fFree,reg⟩ := exists_out_regular free deg
  have floorF : r*(k+2) ≤ (puncture F V u (k+2)).card := by
    by_contra! miss
    obtain ⟨ws,h⟩ := failure_profile cert sound fFree hu (fun v hv => (reg v hv).ge)
      (reg u hu) r2 rq strip half (prior F fFree reg) miss
    exact none ws h
  have balls : ball F V u (k+2) ⊆ ball D V u (k+2) := by
    intro y ym
    obtain ⟨yv,j,jb,path⟩ := mem_ball.mp ym
    exact mem_ball.mpr ⟨yv,j,jb,walk_of_sub sub path⟩
  have inc := card_le_card balls
  rw [ball_card_bfs hu,ball_card_bfs hu,←puncture_card,←puncture_card] at inc
  omega

#print axioms failure_profile
#print axioms level_of_no_residual_with

end LeanCH.BR.ExtResidualCore
