import checkpoints.triangle_arbitrary_20261202.deletion.MergedDonor
import checkpoints.triangle_arbitrary_20261202.cofinal.RationalEquivalence

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 WeightedSD

/-- If one additional copy of h would cover every row, realising all of
the quotas within order q*d+1, the original carrier already admits a
strict rational weighting at cutoff q. Its support does not increase. -/
theorem strict_weights_of_one_head {D : CH.Digraph} {V : Finset ℕ} {q d h : ℕ}
    (cutoff : 2≤q) (size : V.card≤q*d) (hv : h∈V)
    (paid : ∀ x∈V, d ≤ (outN D V x).card + (if D x h=true then 1 else 0)) :
    StrictPositiveRows q D V := by
  classical
  let w (x : ℕ) : ℚ := 1+(if x=h then 1 else 0)
  have weight (S : Finset ℕ) : mass S w=(S.card : ℚ)+(if h∈S then 1 else 0) := by
    simp [mass,w,sum_add_distrib]
  have whole : mass V w=(V.card : ℚ)+1 := by simp [weight,hv]
  have pos (x : ℕ) : 0<w x := by dsimp [w]; split <;> norm_num
  have tot : 0<mass V w := by rw [whole]; positivity
  have give (x) (xv : x∈V) : (d : ℚ)≤outW D V w x := by
    rw [outW_eq_mass,weight]
    by_cases hit : D x h=true
    · have hx := paid x xv
      simp only [hit,ite_true] at hx
      simpa [mem_outN,hv,hit] using (show (d : ℚ)≤(outN D V x).card+1 by exact_mod_cast hx)
    · have hx := paid x xv
      simp [hit] at hx
      simpa [mem_outN,hv,hit] using (show (d : ℚ)≤(outN D V x).card by exact_mod_cast hx)
  have bound : (V.card : ℚ)≤q*(d : ℚ) := by exact_mod_cast size
  have rows (x) (xv : x∈V) : mass V w≤row q D V w x := by
    have low : 1≤w x := by dsimp [w]; split <;> norm_num
    rw [whole,row]
    linarith [mul_le_mul_of_nonneg_left (give x xv) (Nat.cast_nonneg (α:=ℚ) q)]
  have strict : mass V w<row q D V w h := by
    rw [whole,row,show w h=2 by norm_num [w]]
    linarith [mul_le_mul_of_nonneg_left (give h hv) (Nat.cast_nonneg (α:=ℚ) q)]
  let z (x : ℕ) := w x/mass V w
  have norm : mass V z=1 := by rw [show mass V z=_ from mass_div V w _,div_self tot.ne']
  have zrows (x) (xv : x∈V) : 1≤row q D V z x := by
    rw [show row q D V z x=_ from row_div q D V w _ x]
    exact (le_div_iff₀ tot).mpr (by simpa using rows x xv)
  by_contra no
  have eq := (normalized_pair_of_no_strict cutoff z (fun x _ => div_pos (pos x) tot) norm zrows no).1 h hv
  rw [show row q D V z h=_ from row_div q D V w _ h] at eq
  exact (ne_of_gt ((one_lt_div tot).mpr strict)) eq

/-- The exceptional endpoint therefore supplies an actual strict weighted
counterexample on a proper induced subgraph. The new weights may have
large denominators, so this is descent in carrier size. -/
theorem three_marks_weighted_descent {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3) (prior : BypassRepair.NoHost 3 (t+1)) :
    LowTriple D (W \ T) (t+1) ∨
    ∃ S ⊆ W, S.card=3*(t+1) ∧ QFree D S 3 ∧ StrictPositiveRows 3 D S := by
  rcases single_defect_child safe pos order regular tw three prior with path |
    ⟨b,_,z,zt,a,_,size,member,short,other,_⟩
  · exact Or.inl path
  let S := insert z ((W \ T).erase b)
  have sw : S⊆W := insert_subset (tw zt) ((erase_subset ..).trans sdiff_subset)
  change (outN D S a).card=t at short
  obtain ⟨h,edge⟩ := card_pos.mp (show 0<(outN D S a).card from short ▸ pos)
  refine Or.inr ⟨S,sw,size,safe.mono_set sw,strict_weights_of_one_head (d:=t+1) (by decide)
    size.le (mem_outN.mp edge).1 ?_⟩
  intro x xs
  by_cases eq : x=a
  · subst x
    simp [short,(mem_outN.mp edge).2]
  · exact (other x xs eq).trans (Nat.le_add_right ..)


/-- The ordinary fixed-cutoff conjecture at all degrees is equivalent to
allowing every row to count one specified head twice. This also covers a
single row short by one when it has a surviving head. -/
theorem all_rungs_iff_double_head {q : ℕ} (cutoff : 2≤q) :
    (∀ d, 0<d → CofinalDegrees.Rung q d) ↔
      ∀ (D : CH.Digraph) (V : Finset ℕ) (d h : ℕ), QFree D V q → V.card≤q*d → h∈V →
        ∃ x∈V, (outN D V x).card+(if D x h=true then 1 else 0)<d := by
  constructor
  · intro all D V d h safe size hv
    by_contra! paid
    obtain ⟨w,positive,unit,large⟩ := strict_weights_of_one_head cutoff size hv paid
    have law := WeightedGrid.smallRow_of_all_rungs (by omega : 0<q) all safe
    exact law.no_strict ⟨h,hv⟩ w (fun x hx => (positive x hx).le)
      (fun x hx => unit ▸ large x hx)
  · intro law d _ n np nd G loops degrees
    by_contra missing
    obtain ⟨x,xn,short⟩ := law G (range n) d 0 (qfree_of_noShort loops missing)
      (by simpa using nd) (mem_range.mpr np)
    have low := Compose.FloorSix.out_card degrees (mem_range.mp xn)
    change d≤(outN G (range n) x).card at low
    omega

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.strict_weights_of_one_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.strict_weights_of_one_head

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.three_marks_weighted_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.three_marks_weighted_descent


/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.all_rungs_iff_double_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.all_rungs_iff_double_head
