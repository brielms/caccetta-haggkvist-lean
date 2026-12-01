import checkpoints.laws_external_20261130.results.ext_inbox_prefix_c2

namespace LeanCH.BR.ExtInboxPrefixFast
open ExtInboxPrefixWindow

def Eligible (r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  0 < r ∧ r ≤ last ∧ ws.headD r=r ∧ ∀ w ∈ ws, r ≤ w

instance (r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Eligible r ws last) := by
  unfold Eligible
  infer_instance

def pruned (r : ℕ) (rule : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) : Bool :=
  if Eligible r ws last then false else rule ws last

theorem pruned_sound {q r : ℕ} {rule : List ℕ → ℕ → Bool} (h : ShapeClimbX.SoundX q r rule) :
    ShapeClimbX.SoundX q r (pruned r rule) := by
  intro D V u ws last free deg hu root widths bound hit
  by_cases safe : Eligible r ws last
  · simp [pruned,safe] at hit
  · exact h D V u ws last free deg hu root widths bound (by simpa [pruned,safe] using hit)

def fast (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  closePrefixes (ExtInboxPrefixC2.direct q r) ws last ||
    closePrefixes (pruned r (ExtRegisteredTerminal.registered q r)) ws last

theorem fast_sound {q r : ℕ} (ind : ∀ d, 1 ≤ d → d < r → ExtRowInduction.CHdegAt q d) :
    ShapeClimbX.SoundX q r (fast q r) := by
  intro D V u ws last free deg hu root widths bound hit
  rcases Bool.or_eq_true_iff.mp hit with direct|reg
  · apply ExtInboxPrefixC2.rule_sound ind D V u ws last free deg hu root widths bound
    exact Bool.or_eq_true_iff.mpr (Or.inl direct)
  · exact closePrefixes_sound (pruned_sound (ExtRestartClimb.withReturns_sound
      (ExtRegisteredTerminal.extra_sound q r))) D V u ws last free deg hu root widths bound reg

/-- info: 'LeanCH.BR.ExtInboxPrefixFast.fast_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fast_sound
end LeanCH.BR.ExtInboxPrefixFast
