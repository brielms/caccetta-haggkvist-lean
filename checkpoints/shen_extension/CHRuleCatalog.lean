import checkpoints.shen_extension.CHRuleCatalogCore
import checkpoints.shen_extension.CHRootExclusions

namespace LeanCH.BR.CHRuleCatalog
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Apply all proven gates to the input and every literal CH child. -/
def rules : List Rule := rulesFor CHRootExclusions.gates (fun c b g _ =>
  let f := input_bounds c b
  CHRootExclusions.excludes b.order b.degree_pos f.2.1 f.2.2 b.loopless b.degree b.missing g)
  [⟨"retry all root exclusions on every certified CH descendant", .counterexample, .descendantExclusions, [],
    fun _ b _ d path g => by
      have bd := bad_descendant b path
      have f := input_bounds d bd
      exact CHRootExclusions.excludes bd.order bd.degree_pos f.2.1 f.2.2 bd.loopless bd.degree bd.missing g⟩]

theorem default_finished : (run rules).closed rules=true ∧ Family.contradiction ∉ (run rules).seen := by decide

theorem attachment_laws_reached : Family.attachmentLaws ∈ (run rules).seen := by decide

private theorem gates_reached : CHRootExclusions.gates.all
    (fun g => (run rules).seen.contains (.excluded g)) = true := by decide

theorem exclusion_from_run (c : Input) (b : Bad c) (g : CHRootExclusions.Gate) :
    ¬CHRootExclusions.Holds c.n c.s (cutoff c) c.D g := by
  apply run_sound c b rules _ (.excluded g)
  have member : g ∈ CHRootExclusions.gates := by cases g <;> decide
  simpa using List.all_eq_true.mp gates_reached g member



theorem shen_window_closes (c : Input) (b : Bad c) (win : Meaning c .shenWindow) : False := by
  let seeds : List Family := [.counterexample,.shenWindow]
  apply runFrom_sound c seeds (fun f hf=>by
    change f ∈ [Family.counterexample,Family.shenWindow] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact b
    · exact win) rules 32 Family.contradiction
  decide

-- Reordering the catalog must still wake the multi-premise rules.
example : (run rules.reverse).closed rules.reverse=true ∧ Family.smallInduced ∈ (run rules.reverse).seen := by decide

#print axioms run_sound
#print axioms shen_window_closes
/-- info: 'LeanCH.BR.CHRuleCatalog.exclusion_from_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exclusion_from_run
end LeanCH.BR.CHRuleCatalog
