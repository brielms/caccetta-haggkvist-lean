import checkpoints.shen_extension.CHForwardCatalog
import Lean.Util.CollectAxioms

namespace LeanCH.BR.CatalogRegistration
open Lean Elab Command

/-- Check the transitive axiom set, including the exact printed diagnostic for projections
and constructive lemmas that use a proper subset of the three permitted axioms. -/
private def audit (decl : Ident) : CommandElabM Unit := do
  let name ← resolveGlobalConstNoOverload decl
  let axioms ← liftCoreM (collectAxioms name)
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axioms.all allowed.contains do throwErrorAt decl "unexpected axioms for {name}: {axioms}"
  let msg := if axioms.isEmpty then s!"'{name}' does not depend on any axioms"
    else s!"'{name}' depends on axioms: {axioms.qsort Name.lt |>.toList}"
  let cmd := s!"/-- info: {msg} -/\n#guard_msgs (whitespace := lax) in\nset_option pp.fullNames true in\n#print axioms {decl.getId}"
  let stx ← ofExcept (Parser.runParserCategory (← getEnv) `command cmd)
  withScope (fun sc => { sc with opts := sc.opts.setBool `linter.style.whitespace false }) <| elabCommand stx

elab "ch_catalog_axioms " decl:ident : command => audit decl

/-- Register a theorem on the labelled graph and weights already supplied by its caller.
Use `ch_catalog_forward theoremName [carrierProof, sideCondition]`, choosing immediate
inputs that fix the carrier and the intended numerical parameters. State the consequence
in the vocabulary a later rule consumes. Mark a witness with `ch_family_split_result`
when opening it supplies new premises on a finite, identifiable carrier. The command
audits the registered theorem's transitive axioms and installs its typed forward rule. -/
elab "ch_catalog_forward " decl:ident " [" hs:ident,+ "]" : command => do
  audit decl
  let name ← resolveGlobalConstNoOverload decl
  modifyEnv (CHForwardCatalog.catalogTraceRules.addEntry · name)
  elabCommand (← `(attribute [aesop safe forward (immediate := [$hs,*])
    (rule_sets := [CHGraphFamilies])] $decl))

end LeanCH.BR.CatalogRegistration
