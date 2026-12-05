import checkpoints.fisher_ssnc.CdfLaw
import checkpoints.dist_flag_univ_20261203.DistFlagUnivBase

namespace LeanCH.Fisher.CdfFlags
open Finset Classical LeanCH.DistFlagN4
noncomputable section

private def layer (h b d : ℝ) (j : ℕ) :=
  if d ≤ b-((j:ℝ)+1)*h then (2*(j:ℝ)+1)*h^2 else 0

private lemma layer_cap (h b d : ℝ) (m : ℕ) :
    ∑ j ∈ range m, layer h b d j ≤ (m:ℝ)^2*h^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have one : layer h b d m ≤ (2*(m:ℝ)+1)*h^2 := by
      unfold layer
      split <;> first | exact le_rfl | positivity
    push_cast
    nlinarith only [ih,one]

private lemma layer_square {h : ℝ} (hh : 0 ≤ h) (b d : ℝ) (m : ℕ) :
    ∑ j ∈ range m, layer h b d j ≤ (b-d)^2 := by
  induction m with
  | zero => simpa using sq_nonneg (b-d)
  | succ m ih =>
    rw [sum_range_succ]
    rw [layer]
    split_ifs with e
    · have nonneg : 0 ≤ ((m:ℝ)+1)*h := by positivity
      have sq := mul_self_le_mul_self nonneg (show ((m:ℝ)+1)*h ≤ b-d by linarith only [e])
      nlinarith only [layer_cap h b d m,sq]
    · linarith only [ih]

/-- Integrate an indegree CDF envelope on an equally spaced rational grid. -/
private theorem grid_moment {I : Type*} [Fintype I] (D : I → ℝ)
    (m : ℕ) {b h : ℝ} (hh : 0 ≤ h)
    (lo : ∀ j ∈ range m, ((m : ℝ) - ((j : ℝ) + 1)) * h * (Fintype.card I) ≤
      ((univ.filter (fun u => D u ≤ b - ((j : ℝ) + 1) * h)).card : ℝ)) :
    (∑ j ∈ range m, (2*(j:ℝ)+1)*((m:ℝ)-((j:ℝ)+1))) * h^3 * Fintype.card I ≤
      ∑ u, (b-D u)^2 := by
  classical
  have bound := sum_le_sum (s := univ) (fun u _ => layer_square hh b (D u) m)
  rw [sum_comm] at bound
  have inner (j : ℕ) : ∑ u, layer h b (D u) j =
      (2*(j:ℝ)+1)*h^2*((univ.filter (fun u => D u ≤ b-((j:ℝ)+1)*h)).card:ℝ) := by
    simp [layer, sum_ite, mul_comm]
  simp_rw [inner] at bound
  apply le_trans _ bound
  simp only [sum_mul]
  apply sum_le_sum
  intro j hj
  have a := mul_le_mul_of_nonneg_left (lo j hj) (by positivity : 0 ≤ (2*(j:ℝ)+1)*h^2)
  linarith only [a]

private lemma grid_total (m : ℕ) :
    (∑ j ∈ range m, (2*(j:ℝ)+1)*((m:ℝ)-((j:ℝ)+1))) =
      (m:ℝ)*((m:ℝ)-1)*(2*(m:ℝ)-1)/6 := by
  have odds (l : ℕ) : (∑ j ∈ range l, (2*(j:ℝ)+1)) = (l:ℝ)^2 := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ,ih]; push_cast; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have splitTerm (j : ℕ) :
        (2*(j:ℝ)+1)*((m:ℝ)+1-((j:ℝ)+1)) =
          (2*(j:ℝ)+1)*((m:ℝ)-((j:ℝ)+1)) + (2*(j:ℝ)+1) := by ring
    simp_rw [splitTerm]
    rw [sum_add_distrib, ih, odds]
    ring

def indeg {n : ℕ} (G : CH.Digraph) (u : Fin n) : ℕ :=
  (univ.filter (fun w : Fin n => G w u = true)).card

/-- Centered second moment used in the finite four-vertex certificate. -/
theorem finite_indegree_moment {n r : ℕ} (G : CH.Digraph) (hn : 0 < n)
    (hl : CH.Loopless G n) (hd : CH.MinOutdegreeAtLeast G n r)
    (hr : 86659 * n ≤ 250000 * r) (hf : ¬CH.HasDirectedCycleAtMost G n 3) :
    (11033/500000000 : ℝ)*n ≤ ∑ u : Fin n, ((139/400:ℝ) - indeg G u / (n:ℝ))^2 := by
  classical
  let A (u v : Fin n) := G u v = true
  have free := LeanCH.BR.BRq2.qfree_of_noShort hl hf
  have mem (u : Fin n) : (u:ℕ) ∈ range n := mem_range.mpr u.isLt
  have ori (u v : Fin n) (uv : A u v) (vu : A v u) : False :=
    free u 2 (by decide) (by decide) (.step (mem v) uv (.step (mem u) vu (.refl _)))
  have tri (u v z : Fin n) (uv : A u v) (vz : A v z) (zu : A z u) : False :=
    free u 3 (by decide) (by decide) (.step (mem v) uv (.step (mem z) vz (.step (mem u) zu (.refl _))))
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have bounds : (86659:ℝ)*n ≤ 250000*r := by exact_mod_cast hr
  let prob (_ : Fin n) : ℝ := 1/n
  have nonneg (u : Fin n) : 0 ≤ prob u := by dsimp [prob]; positivity
  have size (P : Fin n → Prop) [DecidablePred P] :
      weight prob P = ((univ.filter P).card : ℝ)/n := by
    simp [weight,prob,bit,mul_ite,sum_ite,div_eq_mul_inv]
  have total : (∑ i : Fin n,prob i) = 1 := by simp [prob, pos.ne']
  have out (u : Fin n) : (86659/250000 : ℝ) ≤ weight prob (A u) := by
    rw [size, le_div_iff₀ pos]
    have d := outDeg_ge_of_minOutdegree hd u
    change r ≤ (univ.filter (A u)).card at d
    have dr : (r:ℝ) ≤ _ := Nat.cast_le.mpr d
    linarith
  let D (u : Fin n) := (indeg G u : ℝ)/n
  let b : ℝ := 139/400
  let h : ℝ := (b+2*(86659/250000:ℝ)-1)/80
  have inc (u : Fin n) : weight prob (fun i => A i u) = D u := size _
  have grid := grid_moment D 80 (b := b) (h := h) (by norm_num [h,b]) (by
    intro j hj
    let t := b-((j:ℝ)+1)*h
    have cdf := indegree_cdf ori tri prob nonneg (t := t) out
    dsimp only at cdf
    have same : univ.filter (fun u => weight prob (fun i => A i u) ≤ t) =
        univ.filter (fun u => D u ≤ t) := by simp_rw [inc]
    rw [total, same] at cdf
    have low : 2*(86659/250000:ℝ)+t-1 ≤ 1 := by
      dsimp [t,h,b]
      nlinarith only [Nat.cast_nonneg (α := ℝ) j]
    have c := le_trans (le_min low ((le_max_left _ _).trans (le_max_right _ _))) cdf
    simp only [prob, sum_const,nsmul_eq_mul,Fintype.card_fin] at c ⊢
    have target := (le_div_iff₀ pos).mp (show 2*(86659/250000:ℝ)+t-1 ≤
        ((univ.filter (fun u => D u ≤ t)).card:ℝ)/n by simpa only [div_eq_mul_inv,one_div,one_mul] using c)
    convert target using 1
    dsimp [t,h,b]
    ring)
  rw [grid_total] at grid
  simp only [Fintype.card_fin] at grid
  apply le_trans _ grid
  dsimp [h,b]
  apply mul_le_mul_of_nonneg_right _ pos.le
  norm_num

end
end LeanCH.Fisher.CdfFlags

/-- info: 'LeanCH.Fisher.CdfFlags.finite_indegree_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.Fisher.CdfFlags.finite_indegree_moment
