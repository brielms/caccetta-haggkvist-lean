import checkpoints.shen_extension.LayerWindowPayment

namespace LeanCH.BR.LayerNativePrefix
open Finset BRq2 BRq3 BR45 LayerWindowPayment

/-- The positive shells form a proper induced host. Up to the cutoff no arc
from this prefix returns to its root. The fixed-cutoff small-row rule therefore
pays for every arrangement of shell widths satisfying the volume bound. -/
theorem payment {D : CH.Digraph} {V : Finset ℕ} {q r u k e : ℕ}
    (core : Core q V.card) (free : QFree D V q) (root : u ∈ V)
    (positive : 0 < r) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (depth : 1 ≤ k) (time : k + 1 ≤ q)
    (fits : (∑ i ∈ range k, (DotTwoPassShellTransport.layer D V (i + 1) u).card) ≤ q * (e + 1)) :
    r ≤ (DotTwoPassShellTransport.layer D V (k+1) u).card+e := by
  classical
  let U := (ball D V u k).erase u
  let F := DotTwoPassShellTransport.layer D V (k+1) u
  have uv : U ⊆ V := (erase_subset ..).trans ball_subset
  have order := card_lt_card ((ssubset_iff_of_subset uv).mpr ⟨u,root,by simp [U]⟩)
  have bsize := ShapeClimbRoot.card_ball_sum (D:=D) root k
  have era := card_erase_add_one (self_mem_ball (D:=D) (k:=k) root)
  have room : U.card ≤ q*(e+1) := by dsimp [U]; omega
  obtain ⟨x,xh⟩ := card_pos.mp (positive.trans_le (degree u root))
  obtain ⟨xv,ux⟩ := mem_outN.mp xh
  have ne : x ≠ u := fun eq => loopfree free (by omega) root (eq ▸ ux)
  have xb : x ∈ ball D V u 1 := ball_step (self_mem_ball (k:=0) root) xv ux
  have live : U.Nonempty := ⟨x,mem_erase.mpr ⟨ne,ball_mono_radius depth xb⟩⟩
  obtain ⟨v,vm,low⟩ := core order (free.mono_set uv) live room
  have vb := (mem_erase.mp vm).2
  have cover : outN D V v ⊆ outN D U v ∪ F := by
    intro y yh
    obtain ⟨yv,vy⟩ := mem_outN.mp yh
    by_cases old : y ∈ ball D V u k
    · have fresh : y ≠ u := fun eq => no_back_arc free root vb time (eq ▸ vy)
      exact mem_union_left _ (mem_outN.mpr ⟨mem_erase.mpr ⟨fresh,old⟩,vy⟩)
    · exact mem_union_right _ (ShapeClimbRoot.mem_layer.mpr
        ⟨ball_step vb yv vy,by simpa only [Nat.add_sub_cancel] using old⟩)
  have bound := (degree v (uv vm)).trans ((card_le_card cover).trans (card_union_le ..))
  change r ≤ F.card+e
  omega

/-- Arbitrarily long runs of unit-wide layers after a flat prefix. The last
shell may also have excess δ. The inequality in the statement is precisely
the remaining volume budget; all back arcs compatible with BFS are allowed. -/
theorem unit_run {D : CH.Digraph} {V : Finset ℕ} {q r u h w δ : ℕ}
    (core : Core q V.card) (free : QFree D V q) (root : u ∈ V)
    (positive : 0 < r) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (time : h + w + 2 ≤ q)
    (budget : h * r + w+δ ≤ (q - r) * (w + 1)) :
    let L := fun i => DotTwoPassShellTransport.layer D V i u
    (∀ i < h, (L (i+1)).card ≤ r) → (∀ i < w, (L (h+i+1)).card ≤ r+1) →
    (L (h+w+1)).card ≤ r+δ → r ≤ (L (h+w+2)).card+w := by
  intro L flat wide top
  apply payment (k:=h+w+1) core free root positive degree (by omega) time
  change (∑ i ∈ range (h+w+1), (L (i+1)).card) ≤ q*(w+1)
  have first : (∑ i ∈ range h, (L (i+1)).card) ≤ h*r := by
    simpa using (sum_le_sum (fun i hi => flat i (mem_range.mp hi)) :
      (∑ i ∈ range h, (L (i+1)).card) ≤ ∑ _i ∈ range h, r)
  have middle : (∑ i ∈ range w, (L (h+i+1)).card) ≤ w*(r+1) := by
    simpa using (sum_le_sum (fun i hi => wide i (mem_range.mp hi)) :
      (∑ i ∈ range w, (L (h+i+1)).card) ≤ ∑ _i ∈ range w, (r+1))
  rw [sum_range_succ,sum_range_add]
  calc
    _ ≤ h*r + w*(r+1) + (r+δ) := Nat.add_le_add (Nat.add_le_add first middle) top
    _ = r*(w+1) + (h*r+w+δ) := by ring
    _ ≤ r*(w+1) + (q-r)*(w+1) := Nat.add_le_add_left budget _
    _ = q*(w+1) := by rw [←Nat.add_mul,show r+(q-r)=q by omega]

end LeanCH.BR.LayerNativePrefix

#print axioms LeanCH.BR.LayerNativePrefix.payment
#print axioms LeanCH.BR.LayerNativePrefix.unit_run
