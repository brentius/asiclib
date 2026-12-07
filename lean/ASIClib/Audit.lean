import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace ASIClib.Audit

open Lean Elab Command

private def stdAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Lean 4.35 records the result of native evaluation as a Boolean equality. -/
private def isNativeAxiom (env : Environment) (ax : Name) : Bool := Id.run do
  let .str (.str (.str _ "_native") tactic) leaf := ax | return false
  if !leaf.startsWith "ax_" then return false
  let lhsHead ← match tactic with
    | "bv_decide" => pure `Std.Tactic.BVDecide.Reflect.verifyBVExpr
    | "native_decide" => pure ``Decidable.decide
    | _ => return false
  let some (.axiomInfo ai) := (env.setExporting false).find? ax | return false
  if ai.isUnsafe || !ai.levelParams.isEmpty || !ai.type.isAppOfArity ``Eq 3 then return false
  let args := ai.type.getAppArgs
  return args[0]!.isConstOf ``Bool && args[1]!.isAppOfArity lhsHead 2 &&
    args[2]!.isConstOf ``Bool.true

private def audit (id : Syntax) (expected : Option (TSyntax `term)) (requiredNs : Option Name)
    (allowCompiled : Bool) : CommandElabM Unit := do
  let thmName ← resolveGlobalConstNoOverload id
  let .thmInfo ti ← getConstInfo thmName
    | throwError "asiclib audit failed: '{thmName}' is not a theorem"
  if let some expected := expected then
    liftTermElabM do
      let expTy ← Term.elabType expected
      Term.synthesizeSyntheticMVarsNoPostponing
      let expTy ← instantiateMVars expTy
      unless ← Meta.isDefEq ti.type expTy do
        throwError "asiclib audit failed: theorem '{thmName}' type mismatch\n  actual:   {← Meta.ppExpr ti.type}\n  expected: {← Meta.ppExpr expTy}"
  if let some requiredNs := requiredNs then
    unless ti.type.getUsedConstants.any (requiredNs.isPrefixOf ·) do
      throwError "asiclib audit failed: theorem '{thmName}' type does not reference namespace '{requiredNs}'"
  let axioms ← Lean.collectAxioms thmName
  let env ← getEnv
  if axioms.contains ``sorryAx then
    throwError "asiclib audit failed: theorem '{thmName}' depends on sorryAx"
  for ax in axioms do
    unless stdAxioms.contains ax do
      if ax == `Lean.ofReduceBool || ax == `Lean.trustCompiler || isNativeAxiom env ax then
        unless allowCompiled do
          throwError "asiclib audit failed: theorem '{thmName}' depends on compiled-evaluation axiom '{ax}' (disallowed in pure mode)"
      else
        throwError "asiclib audit failed: theorem '{thmName}' depends on unapproved axiom '{ax}'"
  let usedCompiled := axioms.any (!stdAxioms.contains ·)
  let sortedNames := (axioms.toList.map Name.toString).eraseDups.mergeSort (· ≤ ·)
  let names := ",".intercalate sortedNames
  logInfo m!"ASICLIB_AUDIT_OK {thmName} compiled={usedCompiled} axioms=[{names}]"

elab "#asiclib_audit " thm:ident " : " expected:term : command =>
  audit thm (some expected) none true

elab "#asiclib_audit_pure " thm:ident " : " expected:term : command =>
  audit thm (some expected) none false

elab "#asiclib_audit_in " thm:ident ns:ident : command =>
  audit thm none (some ns.getId) true

elab "#asiclib_audit_in_pure " thm:ident ns:ident : command =>
  audit thm none (some ns.getId) false

end ASIClib.Audit
