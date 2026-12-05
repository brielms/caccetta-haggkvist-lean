import LeanCH.BR.BRNearBoundaryRows

namespace LeanCH.BR.LayerWindowReach
open Finset BRq2 BRq3

/-- Vertices of W that can reach t within i steps. -/
noncomputable abbrev seen (D : CH.Digraph) (V : Finset ℕ) (t : ℕ) (W : Finset ℕ) (i : ℕ) :=
  W ∩ ball (fun a b => D b a) V t i

private theorem mono {D V t W} {i j : ℕ} (h : i ≤ j) :
    seen D V t W i ⊆ seen D V t W j :=
  fun _ hv => mem_inter.mpr ⟨(mem_inter.mp hv).1,ball_mono_radius h (mem_inter.mp hv).2⟩

/-- Once a layer of width at most q+1 has a reached label, the unreached
part has a sink. Its heads measure the next increase in the reverse ball. -/
theorem growth {D : CH.Digraph} {V W N : Finset ℕ} {q r t i : ℕ}
    (free : QFree D W q) (sub : W ⊆ V) (width : W.card ≤ q + 1)
    (seed : (seen D V t W (i + 1)).Nonempty) (degree : ∀ v ∈ W, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ W, v ∉ seen D V t W (i + 1) → outN D V v ⊆ W ∪ N) :
    W ⊆ seen D V t W (i+1) ∨
      (seen D V t W i).card + r ≤ (seen D V t W (i+1)).card + (N \ seen D V t N i).card := by
  classical
  let A := seen D V t W i
  let B := seen D V t W (i+1)
  let H := W \ B
  by_cases full : W ⊆ B
  · exact Or.inl full
  right
  obtain ⟨h,hw,hb⟩ := Finset.not_subset.mp full
  have hs : H ⊆ W := sdiff_subset
  obtain ⟨z,zb⟩ := seed
  have strict := card_lt_card ((ssubset_iff_of_subset hs).mpr
    ⟨z,(mem_inter.mp zb).1,fun hz => (mem_sdiff.mp hz).2 zb⟩)
  obtain ⟨v,vh,sink⟩ := exists_sink (free.mono_set hs) (show H.Nonempty from ⟨h,mem_sdiff.mpr ⟨hw,hb⟩⟩)
    (show H.card ≤ q by omega)
  have vw := hs vh
  have cover : outN D V v ⊆ (B \ A) ∪ (N \ seen D V t N i) := by
    intro y hy
    have edge := (mem_outN.mp hy).2
    have far : y ∉ ball (fun a b => D b a) V t i := fun close =>
      (mem_sdiff.mp vh).2 (mem_inter.mpr ⟨vw,ball_step close (sub vw) edge⟩)
    rcases mem_union.mp (keep v vw (mem_sdiff.mp vh).2 hy) with yw | yn
    · have yb : y ∈ B := by
        by_contra no
        exact sink y (mem_sdiff.mpr ⟨yw,no⟩) edge
      exact mem_union_left _ (mem_sdiff.mpr ⟨yb,fun a => far (mem_inter.mp a).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yn,fun a => far (mem_inter.mp a).2⟩)
  have heads := (degree v vw).trans ((card_le_card cover).trans (card_union_le _ _))
  have ab : A ⊆ B := mono (Nat.le_succ _)
  have split := card_sdiff_add_card_eq_card ab
  change A.card + r ≤ B.card + (N \ seen D V t N i).card
  omega

/-- In an underpaid top shell, a single exceptional tail is reached by
at least two shell vertices in one step and three in two steps. -/
theorem three_near {D : CH.Digraph} {V Z F : Finset ℕ} {q r t : ℕ} (three : 3 ≤ Z.card)
    (free : QFree D Z q) (sub : Z ⊆ V) (width : Z.card ≤ q + 1)
    (tail : t ∈ Z) (short : F.card < r) (degree : ∀ v ∈ Z, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ Z, v ≠ t → outN D V v ⊆ Z ∪ F) :
    2 ≤ (seen D V t Z 1).card ∧ 3 ≤ (seen D V t Z 2).card := by
  have has (j : ℕ) : t ∈ seen D V t Z j := mem_inter.mpr ⟨tail,self_mem_ball (sub tail)⟩
  have step (i : ℕ) : Z.card ≤ (seen D V t Z (i+1)).card ∨
      (seen D V t Z i).card + 1 ≤ (seen D V t Z (i+1)).card := by
    rcases growth (t:=t) (i:=i) free sub (by omega) ⟨t,has _⟩ degree
      (fun v vz far => keep v vz (fun e => far (e.symm ▸ has _))) with full | grows
    · exact Or.inl (card_le_card full)
    · have cap : (F \ seen D V t F i).card ≤ F.card := card_le_card sdiff_subset
      omega
  have zero := card_pos.mpr (show (seen D V t Z 0).Nonempty from ⟨t,has _⟩)
  have one := step 0
  have two := step 1
  norm_num only [Nat.reduceAdd] at one two
  omega

/-- Three near labels in the following layer give growth by g per step until
the preceding layer fills. The two relevant widths may both exceed r. -/
theorem fill_at {D : CH.Digraph} {V W Z : Finset ℕ} {q r t g m : ℕ} (time : 2 ≤ m)
    (free : QFree D W q) (sub : W ⊆ V) (width : W.card ≤ q + 1)
    (fits : W.card ≤ (m - 1) * g) (price : Z.card + g ≤ r + 3) (seed : (seen D V t W 1).Nonempty)
    (two : 2 ≤ (seen D V t Z 1).card) (three : 3 ≤ (seen D V t Z 2).card)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card) (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z) :
    W ⊆ seen D V t W m := by
  have advance (i : ℕ) : W ⊆ seen D V t W (i+1) ∨
      (seen D V t W i).card + (seen D V t Z i).card + r ≤ (seen D V t W (i+1)).card + Z.card := by
    rcases growth (t:=t) (i:=i) free sub (by omega) (seed.mono (mono (by omega))) degree
      (fun v vw _ => keep v vw) with full | inc
    · exact Or.inl full
    · have split := card_sdiff_add_card_eq_card (show seen D V t Z i ⊆ Z from inter_subset_left)
      omega
  have stages (a : ℕ) : W ⊆ seen D V t W (a+2) ∨ (a+1)*g ≤ (seen D V t W (a+2)).card := by
    induction a with
    | zero =>
      have pos := card_pos.mpr seed
      rcases advance 1 with full | inc
      · exact Or.inl full
      · norm_num only [Nat.reduceAdd] at inc
        right; simpa using (show g ≤ (seen D V t W 2).card by omega)
    | succ a ih =>
      rcases ih with full | prior
      · exact Or.inl (full.trans (mono (by omega)))
      rcases advance (a+2) with full | inc
      · exact Or.inl full
      · have more := three.trans (card_le_card (mono (show 2 ≤ a+2 by omega)))
        right
        rw [Nat.succ_add, Nat.succ_mul]
        change (a+1)*g + g ≤ (seen D V t W (a+2+1)).card
        omega
  have clock : (m-2)+2 = m := by omega
  rcases stages (m-2) with full | many
  · simpa only [clock] using full
  · rw [clock] at many
    rw [show m-2+1 = m-1 by omega] at many
    exact (Finset.eq_of_subset_of_card_le (show seen D V t W m ⊆ W from inter_subset_left)
      (by omega)).symm.subset

/-- The degree-dependent return time for a single exceptional top row. -/
theorem fill_preceding {D : CH.Digraph} {V W Z : Finset ℕ} {q r t g : ℕ} (r4 : 4 ≤ r)
    (free : QFree D W q) (sub : W ⊆ V) (width : W.card ≤ q + 1)
    (fits : W.card ≤ (r - 3) * g) (price : Z.card + g ≤ r + 3) (seed : (seen D V t W 1).Nonempty)
    (two : 2 ≤ (seen D V t Z 1).card) (three : 3 ≤ (seen D V t Z 2).card)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card) (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z) :
    W ⊆ seen D V t W (r-2) := by
  apply fill_at (g:=g) (by omega) free sub width
  · rwa [show r-2-1 = r-3 by omega]
  · exact price
  · exact seed
  · exact two
  · exact three
  · exact degree
  · exact keep

/-- A flat layer P, a layer W of width at most r+1, and a narrow or unit-wide
top Z. A single exceptional top vertex may reach back two layers. Full payment
holds unless Z has width q+1; in that case the only possible deficit is one
and every top row stays in Z and F. -/
theorem top_payment {D : CH.Digraph} {V P W Z F : Finset ℕ} {q r t : ℕ}
    (free : QFree D V q) (rq : r ≤ q) (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V)
    (pwidth : P.card ≤ r) (wwidth : W.card ≤ r + 1) (zlive : 3 ≤ Z.card)
    (regime : (5 ≤ r ∧ Z.card ≤ r) ∨ (7 ≤ r ∧ Z.card ≤ r + 1))
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (tz : t ∈ Z)
    (pred : ∃ w ∈ W, D w t = true)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zk : ∀ v ∈ Z, v ≠ t → outN D V v ⊆ Z ∪ F)
    (tk : outN D V t ⊆ (P ∪ W) ∪ (Z ∪ F)) :
    r ≤ F.card ∨ (Z.card = q+1 ∧ r ≤ F.card+1 ∧ ∀ v ∈ Z, outN D V v ⊆ Z ∪ F) := by
  classical
  by_cases paid : r ≤ F.card
  · exact Or.inl paid
  have short : F.card < r := Nat.lt_of_not_ge paid
  have zwidth : Z.card ≤ q+1 := by rcases regime with a | b <;> omega
  have r5 : 5 ≤ r := by rcases regime with a | b <;> omega
  obtain ⟨two,three⟩ := three_near zlive (free.mono_set zs) zs zwidth tz short
    (fun v vz => degree v (zs vz)) zk
  obtain ⟨w,ww,wt⟩ := pred
  have seed : (seen D V t W 1).Nonempty := ⟨w, mem_inter.mpr ⟨ww,ball_step
    (self_mem_ball (k:=0) (D:=fun a b => D b a) (zs tz)) (ws ww) wt⟩⟩
  have whole : W ⊆ seen D V t W (r-2) := by
    rcases regime with narrow | wide
    · exact fill_preceding (g:=3) (by omega) (free.mono_set ws) ws (by omega) (by omega)
        (by omega) seed two three (fun v hv => degree v (ws hv)) wk
    · exact fill_preceding (g:=2) (by omega) (free.mono_set ws) ws (by omega) (by omega)
        (by omega) seed two three (fun v hv => degree v (ws hv)) wk
  have previous (p) (pm : p ∈ P) : ∃ a ∈ W, D p a = true := by
    by_contra! none
    have small : outN D V p ⊆ P.erase p := by
      intro a ha
      have edge := (mem_outN.mp ha).2
      have ap : a ≠ p := fun eq => loopfree free (by omega) (ps pm) (eq ▸ edge)
      exact mem_erase.mpr ⟨ap,(mem_union.mp (pk p pm ha)).resolve_right (fun aw => by
        simp [none a aw] at edge)⟩
    have card := (degree p (ps pm)).trans (card_le_card small)
    have erase := card_erase_add_one pm
    omega
  have exclude (b) (old : b ∈ P ∪ W) (back : D t b = true) : False := by
    have near : b ∈ ball (fun a c => D c a) V t (r-1) := by
      rcases mem_union.mp old with bp | bw
      · obtain ⟨a,aw,ba⟩ := previous b bp
        have reached := ball_step (mem_inter.mp (whole aw)).2 (ps bp) ba
        rwa [show r-2+1 = r-1 by omega] at reached
      · exact ball_mono_radius (by omega : r-2 ≤ r-1) (mem_inter.mp (whole bw)).2
    obtain ⟨_,m,room,path⟩ := mem_ball.mp near
    exact free.reverse t (m+1) (by omega) (by omega) (path.snoc (zs tz) back)
  have closed (v) (vz : v ∈ Z) : outN D V v ⊆ Z ∪ F := by
    by_cases vt : v = t
    · subst v
      exact fun x hx => (mem_union.mp (tk hx)).resolve_left (fun old => exclude x old (mem_outN.mp hx).2)
    · exact zk v vz vt
  have noSink {v} (vz : v ∈ Z) (sink : ∀ y ∈ Z, ¬D v y = true) : False := by
    have onlyF : outN D V v ⊆ F := fun y hy =>
      (mem_union.mp (closed v vz hy)).resolve_left (fun yz => sink y yz (mem_outN.mp hy).2)
    exact paid ((degree v (zs vz)).trans (card_le_card onlyF))
  have big : q < Z.card := by
    by_contra! fits
    obtain ⟨v,vz,sink⟩ := exists_sink (free.mono_set zs) ⟨t,tz⟩ fits
    exact noSink vz sink
  have erase := card_erase_add_one tz
  have notEmpty : (Z.erase t).Nonempty := card_pos.mp (by omega)
  obtain ⟨v,hv,sink⟩ := exists_sink ((free.mono_set zs).mono_set (erase_subset t Z)) notEmpty (by omega)
  have vz := (mem_erase.mp hv).2
  have only : outN D V v ⊆ insert t F := by
    intro y hy
    rcases mem_union.mp (closed v vz hy) with yz | yf
    · by_cases eq : y = t
      · exact mem_insert.mpr (Or.inl eq)
      · exact (sink y (mem_erase.mpr ⟨eq,yz⟩) (mem_outN.mp hy).2).elim
    · exact mem_insert_of_mem yf
  exact Or.inr ⟨by omega,(degree v (zs vz)).trans ((card_le_card only).trans (card_insert_le ..)),closed⟩

end LeanCH.BR.LayerWindowReach

#print axioms LeanCH.BR.LayerWindowReach.growth
#print axioms LeanCH.BR.LayerWindowReach.three_near
#print axioms LeanCH.BR.LayerWindowReach.fill_at
#print axioms LeanCH.BR.LayerWindowReach.fill_preceding
#print axioms LeanCH.BR.LayerWindowReach.top_payment
