import checkpoints.laws_external_20261130.results.ext_inbox_prefix_fast

namespace LeanCH.BR.ExtInboxPrefixRealization
open Finset BRq2 BRq3 ExtInboxPrefixFast
open DotTwoPassShellTransport (layer)

private def colour (x : ℕ) := x.unpair.1
private def fibre (size : ℕ → ℕ) (i : ℕ) : Finset ℕ := (range (size i)).image (Nat.pair i)
private def vertices (P : ℕ) (size : ℕ → ℕ) := (range P).biUnion (fibre size)
private def edge (P : ℕ) : CH.Digraph := fun x y => decide (colour y ≡ colour x+1 [MOD P])

private theorem fibre_size (size : ℕ → ℕ) (i : ℕ) : (fibre size i).card=size i := by
  unfold fibre
  rw [card_image_of_injective _ (fun _ _ h => (Nat.pair_eq_pair.mp h).2),card_range]

private theorem fibre_colour {size : ℕ → ℕ} {i x : ℕ} (h : x ∈ fibre size i) : colour x=i := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  simp [colour]

private theorem sub {P i : ℕ} {size : ℕ → ℕ} (h : i < P) : fibre size i ⊆ vertices P size :=
  fun _ hx => mem_biUnion.mpr ⟨i,mem_range.mpr h,hx⟩

private theorem own {P x : ℕ} {size : ℕ → ℕ} (hx : x ∈ vertices P size) :
    colour x < P ∧ x ∈ fibre size (colour x) := by
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
  simpa only [fibre_colour xj] using And.intro (mem_range.mp hj) xj

private theorem walk_colour {P u x m : ℕ} {V : Finset ℕ} (w : Walk (edge P) V u x m) :
    colour x ≡ colour u+m [MOD P] := by
  induction w with
  | refl => rfl
  | @step a b c k _ ab _ ih =>
    have step : colour b ≡ colour a+1 [MOD P] := of_decide_eq_true ab
    simpa only [Nat.add_right_comm (colour a) 1 k,Nat.add_assoc] using ih.trans (step.add_right k)

private theorem free {P q : ℕ} {V : Finset ℕ} (qp : q < P) : QFree (edge P) V q := by
  intro x m m1 mq cycle
  have h := walk_colour cycle
  have z : colour x+0 ≡ colour x+m [MOD P] := by simpa only [Nat.add_zero] using h
  have eq := (Nat.ModEq.add_left_cancel' _ z).eq_of_lt_of_lt (by omega) (by omega)
  omega

private theorem neighbours {P x : ℕ} {size : ℕ → ℕ} (pos : 0 < P) :
    outN (edge P) (vertices P size) x=fibre size ((colour x+1)%P) := by
  ext y
  constructor
  · intro yo
    obtain ⟨yv,arc⟩ := mem_outN.mp yo
    obtain ⟨yp,yf⟩ := own yv
    have h : colour y ≡ colour x+1 [MOD P] := of_decide_eq_true arc
    change colour y%P=(colour x+1)%P at h
    rw [Nat.mod_eq_of_lt yp] at h
    rwa [← h]
  · intro yf
    refine mem_outN.mpr ⟨sub (Nat.mod_lt _ pos) yf,?_⟩
    apply decide_eq_true
    change colour y%P=(colour x+1)%P
    rw [fibre_colour yf,Nat.mod_mod]

private theorem anchor {P : ℕ} {size : ℕ → ℕ} (nonempty : ∀ i, 0 < size i)
    (i : ℕ) (ip : i < P) :
    Walk (edge P) (vertices P size) (Nat.pair 0 0) (Nat.pair i 0) i := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    apply (ih (by omega)).snoc
    · exact sub ip (mem_image.mpr ⟨0,mem_range.mpr (nonempty _),rfl⟩)
    · apply decide_eq_true
      simp only [colour,Nat.unpair_pair]
      rfl

private theorem layer_at {P d : ℕ} {size : ℕ → ℕ} (nonempty : ∀ i, 0 < size i)
    (d1 : 1 ≤ d) (dp : d < P) :
    layer (edge P) (vertices P size) d (Nat.pair 0 0)=fibre size d := by
  classical
  have depth {y j : ℕ} (yv : y ∈ vertices P size) (jp : j < P)
      (w : Walk (edge P) (vertices P size) (Nat.pair 0 0) y j) : colour y=j := by
    have h := walk_colour w
    simp only [colour,Nat.unpair_pair,zero_add] at h
    exact h.eq_of_lt_of_lt (own yv).1 jp
  ext y
  constructor
  · intro yl
    obtain ⟨ball,short⟩ := mem_sdiff.mp yl
    obtain ⟨yv,j,jd,w⟩ := mem_ball.mp ball
    have eq : j=d := by
      by_contra h
      exact short (mem_ball.mpr ⟨yv,j,by omega,w⟩)
    rw [←eq,←depth yv (by omega : j < P) w]
    exact (own yv).2
  · intro yf
    have yv := sub dp yf
    have yc := fibre_colour yf
    apply mem_sdiff.mpr
    constructor
    · apply mem_ball.mpr
      refine ⟨yv,d,le_rfl,?_⟩
      have w := (anchor nonempty (d-1) (by omega : d-1 < P)).snoc yv (by
        apply decide_eq_true
        simpa only [colour,Nat.unpair_pair,Nat.sub_add_cancel d1] using
          (show colour y ≡ d [MOD P] from yc ▸ Nat.ModEq.rfl))
      simpa only [Nat.sub_add_cancel d1] using w
    · intro b
      obtain ⟨_,j,jd,w⟩ := mem_ball.mp b
      have := depth yv (by omega : j < P) w
      omega

/-- Make a cyclic chain of complete bipartite blocks. Their widths may be arbitrary
above the degree floor, since SoundX only requires exact outdegree at the root. -/
theorem realize {q r : ℕ} {ws : List ℕ} {last : ℕ} (h : Eligible r ws last) :
    ∃ (D : CH.Digraph) (V : Finset ℕ) (u : ℕ), QFree D V q ∧
      (∀ v ∈ V, r ≤ (outN D V v).card) ∧ u ∈ V ∧ (outN D V u).card=r ∧
      (∀ i < ws.length, (layer D V (i+1) u).card=ws.getD i 0) ∧
      (layer D V (ws.length+1) u).card ≤ last := by
  obtain ⟨r1,cap,head,floors⟩ := h
  let P := q+ws.length+3
  let size := fun i : ℕ => if i=0 then r else ws.getD (i-1) r
  have pos : 0 < P := by dsimp [P]; omega
  have floor (i : ℕ) : r ≤ size i := by
    dsimp [size]
    split
    · exact le_rfl
    · by_cases small : i-1 < ws.length
      · rw [List.getD_eq_getElem _ _ small]
        exact floors _ (List.getElem_mem small)
      · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : ws.length ≤ i-1)]
  have nonempty (i : ℕ) := r1.trans_le (floor i)
  refine ⟨edge P,vertices P size,Nat.pair 0 0,free (by dsimp [P]; omega),?_,?_,?_,?_,?_⟩
  · intro x _
    rw [neighbours pos,fibre_size]
    exact floor _
  · exact sub (by omega : 0 < P) (mem_image.mpr ⟨0,mem_range.mpr (nonempty 0),rfl⟩)
  · rw [neighbours pos,fibre_size]
    have p1 : 1 < P := by dsimp [P]; omega
    simp only [colour,Nat.unpair_pair,zero_add,Nat.mod_eq_of_lt p1]
    cases ws with
    | nil => rfl
    | cons w more => exact head
  · intro i il
    rw [layer_at nonempty (by omega) (by dsimp [P]; omega),fibre_size]
    change ws.getD i r=ws.getD i 0
    rw [List.getD_eq_getElem _ _ il,List.getD_eq_getElem _ _ il]
  · rw [layer_at nonempty (by omega) (by dsimp [P]; omega),fibre_size]
    simpa [size,List.getD_eq_getElem?_getD] using cap

theorem pruned_eq {q r : ℕ} {rule : List ℕ → ℕ → Bool} (sound : ShapeClimbX.SoundX q r rule) :
    pruned r rule=rule := by
  funext ws last
  by_cases h : Eligible r ws last
  · simp only [pruned,h,↓reduceIte]
    obtain ⟨D,V,u,fre,deg,hu,root,widths,bound⟩ := realize (q := q) h
    cases hit : rule ws last with
    | false => rfl
    | true => exact False.elim (sound D V u ws last fre deg hu root widths bound hit)
  · simp only [pruned,h,↓reduceIte]

theorem fast_eq (q r : ℕ) : fast q r=ExtInboxPrefixC2.rule q r := by
  unfold fast ExtInboxPrefixC2.rule
  rw [pruned_eq (rule := ExtRegisteredTerminal.registered q r)
    (ExtRestartClimb.withReturns_sound (ExtRegisteredTerminal.extra_sound q r))]

/-- info: 'LeanCH.BR.ExtInboxPrefixRealization.fast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fast_eq
end LeanCH.BR.ExtInboxPrefixRealization
