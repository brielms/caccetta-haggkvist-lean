import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.shen_extension.ShortestCycleWeights
import checkpoints.fisher_ssnc.FourWay
import checkpoints.fisher_ssnc.TerminalTournament
import checkpoints.fisher_ssnc.ForkQuantitative
import checkpoints.fisher_ssnc.GrowthBalls
import checkpoints.fisher_ssnc.OutdegreeGrowth
import checkpoints.fisher_ssnc.PruningSeeds
import checkpoints.fisher_ssnc.Saturation

namespace LeanCH.Fisher.CatalogCarriers
open Finset BR.BRq2 BR.BRq3 BR.FiniteDual Classical
noncomputable section

theorem losing_density {D V q} (_free : QFree D V q) (ne : V.Nonempty) :
    ∃ p ∈ simplex, Losing (fun i j : V => D i j = true) p := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  exact exists_losing _

theorem terminal_strong {D V q} (_free : QFree D V q) (ne : V.Nonempty) :
    ∃ S : Finset V, S.Nonempty ∧ (∀ i ∈ S, ∀ j : V, D i j = true → j ∈ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, Relation.ReflTransGen (fun x y : V => D x y = true) i j := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  exact exists_terminal_strong_set _

theorem dual_from_law {D : CH.Digraph} {V : Finset ℕ} {c : ℝ} (ne : V.Nonempty)
    (law : Law (fun i j : V => D i j = true) c) :
    ∃ p ∈ simplex, ∀ z, 0 ≤ col (payoffEntry (fun i j : V => D i j = true) c) p z := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  exact (law_iff_dual _ _).mp law

theorem law_from_columns {D : CH.Digraph} {V : Finset ℕ} {c : ℝ} {p : V → ℝ} (ne : V.Nonempty)
    (hp : p ∈ simplex) (cols : ∀ z, 0 ≤ col (payoffEntry (fun i j : V => D i j = true) c) p z) :
    Law (fun i j : V => D i j = true) c := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  exact (law_iff_dual _ _).mpr ⟨p,hp,cols⟩

variable {I : Type*} [Fintype I]

theorem principal_from_rows {M : I → I → ℝ} (rows : PrincipalRows M) : PrincipalCertificates M :=
  (four_way_principal M).1.mp rows

theorem nash_from_principal {M : I → I → ℝ} (cert : PrincipalCertificates M) : PrincipalNashBound M :=
  (four_way_principal M).2.1.mp cert

theorem value_from_nash {q : ℕ} {A : I → I → Prop} {p : I → ℝ} {v : ℝ}
    (nash : PrincipalNashBound (qGain q A)) (hp : p ∈ simplex) (eq : Equalized (qLoad q A) p v) : v ≤ 1 :=
  ((q_four_way q A).2.2.mp nash) p hp v (fun i pi => (q_gain_load q A hp i).trans (eq i pi))

theorem dual_weighted_rows [Nonempty I] {M : I → I → ℝ} {p : I → ℝ} (hp : p ∈ simplex)
    (cols : ∀ i, 0 ≤ col M p i) :
    ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ i, 0 ≤ row M w i :=
  (pointwise_iff_dual M).mpr ⟨p,hp,cols⟩

variable [DecidableEq I]

theorem gain_columns {q : ℕ} {A : I → I → Prop} {p : I → ℝ} (_free : Growth.ShortFree A q)
    (hp : p ∈ simplex) : ∀ i, 1 + col (qGain q A) p i = qLoad q A p i := q_gain_load q A hp

theorem gain_rows {q : ℕ} {A : I → I → Prop} {p : I → ℝ} (_free : Growth.ShortFree A q)
    (hp : p ∈ simplex) : ∀ i, 1 + row (qGain q A) p i = qLoad q (fun u z => A z u) p i :=
  q_gain_out_load q A hp

theorem fork_mass_on_host {D V q} {p : ℕ → ℝ} (_free : QFree D V q) (_hp : (fun i : V => p i) ∈ simplex) :
    forkMass (fun i j : V => D i j = true) (fun i => p i) =
      ∑ u ∈ V, p u * ∑ s ∈ outN D V u, p s *
        ∑ y ∈ (outN D V u).filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false), p y :=
  forkMass_host_forkSet D V p

theorem host_self_skew {q : ℕ} {A : I → I → Prop} {p : I → ℝ} (_free : Growth.ShortFree A q)
    (_hp : p ∈ simplex) (U : Finset I) :
    (∑ u ∈ U, p u * (∑ v ∈ U, p v * skew A u v)) = 0 :=
  self_skew A p U

theorem host_same_saturated_energy {q : ℕ} {A : I → I → Prop} {p : I → ℝ} (_free : Growth.ShortFree A q)
    (_hp : p ∈ simplex)  :
    (∑ z, p z * (p z + weight p (A z) + 2 * weight p (fun u => A u z))) = ∑ z, p z * (p z + 3 * weight p (fun u => A u z)) :=
  same_saturated_energy A p

theorem host_forkMass_by_pairs {q : ℕ} {A : I → I → Prop} {p : I → ℝ} (_free : Growth.ShortFree A q)
    (_hp : p ∈ simplex)  :
    forkMass A p = ∑ u, ∑ v, p u*p v*bit (Missing A u v)*commonIn A p u v :=
  forkMass_by_pairs A p

-- The odd radius belongs to this graph's cutoff. Arbitrary positive degree
-- or cardinality hypotheses do not manufacture unrelated growth coefficients.
theorem odd_root_on_host {D V q} (_free : QFree D V q) (hq : 3 ≤ q) :
    Growth.shellRoot (2*(q/2)+1)^(q/2) = 2 := Growth.shellRoot_odd _ (by omega)

theorem full_radius_on_host {D V q} (_free : QFree D V q) (hq : 3 ≤ q) :
    Growth.coefficient (2*(q/2)+1) = (2:ℝ)^(((q/2 : ℕ):ℝ)⁻¹) / ((2:ℝ)^(((q/2 : ℕ):ℝ)⁻¹)-1) :=
  Growth.full_radius_coefficient _ (by omega)

theorem log_radius_on_host {D V q} (_free : QFree D V q) (hq : 3 ≤ q) :
    ((q/2 : ℕ):ℝ)/Real.log 2 + 1/2 < Growth.coefficient (2*(q/2)+1) :=
  Growth.log_lt_full_radius_coefficient _ (by omega)

theorem shell_root_on_host {D V q} (_free : QFree D V q) (hq : 3 ≤ q) :
    1 < Growth.shellRoot q ∧ Growth.shellRoot q ≤ 2 ∧ Growth.RootEquation q (Growth.shellRoot q) :=
  Growth.shellRoot_spec hq

theorem scale_on_host {D V q} (_free : QFree D V q) (hq : 3 ≤ q) :
    (Growth.shellRoot q - 1) * Growth.coefficient q = Growth.shellRoot q := Growth.coefficient_scale hq

ch_catalog_forward odd_root_on_host [_free, hq]
ch_catalog_forward full_radius_on_host [_free, hq]
ch_catalog_forward log_radius_on_host [_free, hq]
ch_catalog_forward shell_root_on_host [_free, hq]
ch_catalog_forward scale_on_host [_free, hq]

theorem coefficient_at_three {D V q} (_free : QFree D V q) (cut : q = 3) : Growth.coefficient q = 2 :=
  cut ▸ Growth.coefficient_three

theorem coefficient_at_four {D V q} (_free : QFree D V q) (cut : q = 4) : Growth.coefficient q = 1 + 2*Real.cos (Real.pi/9) :=
  cut ▸ Growth.coefficient_four

theorem coefficient_at_five {D V q} (_free : QFree D V q) (cut : q = 5) : Growth.coefficient q = 2 + Real.sqrt 2 :=
  cut ▸ Growth.coefficient_five

ch_catalog_forward losing_density [_free, ne]
ch_catalog_forward terminal_strong [_free, ne]
ch_catalog_forward dual_from_law [ne, law]
ch_catalog_forward law_from_columns [ne, hp, cols]
ch_catalog_forward principal_from_rows [rows]
ch_catalog_forward nash_from_principal [cert]
ch_catalog_forward value_from_nash [nash, hp, eq]
ch_catalog_forward dual_weighted_rows [hp, cols]
ch_catalog_forward gain_columns [_free, hp]
ch_catalog_forward gain_rows [_free, hp]
ch_catalog_forward fork_mass_on_host [_free, _hp]
ch_catalog_forward host_self_skew [_free, _hp]
ch_catalog_forward host_same_saturated_energy [_free, _hp]
ch_catalog_forward host_forkMass_by_pairs [_free, _hp]
ch_catalog_forward coefficient_at_three [_free, cut]
ch_catalog_forward coefficient_at_four [_free, cut]
ch_catalog_forward coefficient_at_five [_free, cut]

end
end LeanCH.Fisher.CatalogCarriers

namespace LeanCH.Fisher.CatalogCarriers
open BR.BRq2 BR.FiniteDual BR.Closure.ShortestCycleWeights

/-- Select a losing distribution on the actual weighted model's vertex set. -/
noncomputable def modelLosingWeight {q m} (X : Model q m) : X.V → ℝ :=
  (losing_density X.free X.live).choose

theorem model_losing_simplex {q m} (X : Model q m) : modelLosingWeight X ∈ simplex :=
  (losing_density X.free X.live).choose_spec.1

theorem model_losing {q m} (X : Model q m) :
    Losing (fun i j : X.V => X.D i j = true) (modelLosingWeight X) :=
  (losing_density X.free X.live).choose_spec.2

theorem simplex_nonnegative {I : Type*} [Fintype I] {p : I → ℝ} (hp : p ∈ simplex) :
    ∀ i, 0 ≤ p i := hp.1

theorem simplex_total {I : Type*} [Fintype I] {p : I → ℝ} (hp : p ∈ simplex) : ∑ i, p i = 1 := hp.2

ch_catalog_axioms modelLosingWeight
ch_catalog_forward model_losing_simplex [X]
ch_catalog_forward model_losing [X]
ch_catalog_forward simplex_nonnegative [hp]
ch_catalog_forward simplex_total [hp]

end LeanCH.Fisher.CatalogCarriers
