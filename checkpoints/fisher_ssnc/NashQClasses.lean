import checkpoints.fisher_ssnc.NashClasses

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual LeanCH.BR.WeightedSD Classical
noncomputable section

/-- In the original repository definitions, small rows on every induced host
supply a principal certificate for the all-q column matrix. -/
theorem principal_q_of_induced_smallRow {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (small : ∀ T ⊆ V, SmallRow q D T) :
    PrincipalCertificates (qGain q (fun i j : V => D i j = true)) := by
  classical
  let f : V ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  intro S hn
  let T := S.map f
  have sub : T ⊆ V := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_map.mp hi
    exact x.2
  have inside (i : V) (hi : i ∈ S) : i.val ∈ T := mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨d,hd⟩ := realDual_of_smallRow (small T sub) (Finset.Nonempty.map (f := f) hn)
  let p : V → ℝ := fun i => if i ∈ S then d i else 0
  have hp : p ∈ simplex := by
    refine ⟨fun i => ?_,?_⟩
    · by_cases hi : i ∈ S
      · simpa [p,hi] using hd.nonneg i (inside i hi)
      · simp [p,hi]
    · have norm := hd.normalized
      simp only [realMass,T,sum_map,f,Function.Embedding.coeFn_mk] at norm
      calc
        (∑ i, p i) = ∑ i ∈ S, p i := (sum_subset (subset_univ S) (fun i _ hi => by simp [p,hi])).symm
        _ = _ := (sum_congr rfl (fun i hi => by simp [p,hi])).trans norm
  refine ⟨p,hp,fun i hi => by simp [p,hi],fun z hz => ?_⟩
  have bound := hd.columns z (inside z hz)
  have same : qLoad q (fun i j : V => D i j = true) p z = realCol q D T d z := by
    simp only [qLoad,realCol,p,hz,ite_true]
    congr 1
    congr 1
    unfold weight realInW
    simp only [T,sum_map,f,Function.Embedding.coeFn_mk]
    calc
      _ = ∑ i ∈ S, (if i ∈ S then d i else 0) * bit (D i z = true) :=
        (sum_subset (subset_univ S) (fun i _ hi => by simp [hi])).symm
      _ = _ := sum_congr rfl (fun i hi => by simp [hi,bit])
  have load := q_gain_load q (fun i j : V => D i j = true) hp z
  rw [same] at load
  linarith only [load,bound]

open LeanCH.BR.BRq2 LeanCH.BR.OutFork in
/-- Every support equalizer of I+qAᵀ on a q-free NoOutFork host has value at most one. -/
theorem q_equalized_noOutFork {q : ℕ} (hq : 3 ≤ q) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (fork : NoOutFork D V) {p : V → ℝ} (hp : p ∈ simplex) {v : ℝ}
    (eq : Equalized (qLoad q (fun i j : V => D i j = true)) p v) : v ≤ 1 := by
  apply value_le_of_principal (M := qGain q (fun i j : V => D i j = true)) _ hp
    (fun i hi => (q_gain_load q _ hp i).trans (eq i hi))
  apply principal_q_of_induced_smallRow
  intro T sub
  exact smallRow_of_noOutFork hq (free.mono_set sub) (fun i hi j hj k hk =>
    fork i (sub hi) j (sub hj) k (sub hk))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.principal_q_of_induced_smallRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.principal_q_of_induced_smallRow

/-- info: 'LeanCH.Fisher.q_equalized_noOutFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_equalized_noOutFork
