import Leck
import GoldbachReference

open Lean ResearchChecker

private def refusal (kind message : String) : String :=
  (formatReject kind message).2[0]!

private def namespaceError (foundation : Kernel.Environment) (data : ModuleData) : Option String :=
  data.constants.findSome? fun c =>
    if reserved.isPrefixOf c.name then some (refusal "reserved-name" s!"reserved declaration {c.name}")
    else if let some original := foundation.find? c.name then
      if ResearchChecker.sameTheorem c original then none else some (refusal "redeclares" s!"already declared: {c.name}")
    else none

private def inspectNamespace (foundation : Kernel.Environment) (files : Array System.FilePath) :
    IO (Option String × Array CompactedRegion) := do
  let parts ← readModuleDataParts files
  return (parts.back?.bind (fun p => namespaceError foundation p.1), parts.map (·.2))

/-- The controller admits this immutable foundation once, before issuing any goals against it. -/
private unsafe def validateFoundation : IO UInt32 := do
  match ← loadStmtContext with
  | .ok _ => return 0
  | .error r => emitResult r

private unsafe def premises (v : Leck.VerifiedModule) (thm : TheoremVal)
    (parent : Leck.Goal) (request : Json) : IO (Except String Json) := do
  let stmtEnv ← v.goalEnvironment
  let limits ← IO.ofExcept (request.getObjValAs? Leck.GoalLimits "limits")
  let mut opts := childPpOptions
  if let some n := limits.maxHeartbeats then opts := Lean.maxHeartbeats.set opts n
  if let some n := limits.maxRecDepth then opts := Lean.maxRecDepth.set opts n
  let header ← if thm.type.getUsedConstants.any (v.name.isPrefixOf ·) then do
    let source ← IO.ofExcept (request.getObjValAs? String "statement")
    readCutHeader stmtEnv v.name source opts
  else pure { levels := parent.levels, type := ← runMetaIn stmtEnv (Meta.letToHave parent.type) opts }
  let others := v.input.constants.filter (·.name != v.name)
  let extras := cutExtras v.foundation v.name others
  let raw := others.foldl (fun (m : NameMap ConstantInfo) c => m.insert c.name c) {}
  let checked := fun n => (v.env.find? n).filter fun c => !c.isUnsafe && !c.isPartial
  let result ← reduceShape stmtEnv (some extras) v.foundation.toKernelEnv checked raw.find? v.name thm header
  return (result.map (fun r => toJson (r.children.map (·.2)))).mapError fun (cls, msg) => refusal cls msg

/-- Goldbach owns namespace restrictions, its axiom allowlist, reduction rules and receipts.
    Leck supplies the actual theorem, exact axiom set, frozen proposition and kernel witness. -/
unsafe def judge (v : Leck.VerifiedModule) (thm : TheoremVal) (goal : Leck.Goal) (axs : Array Name) (request : Json) :
    IO (Except String Json) := do
  let kind ← IO.ofExcept (request.getObjValAs? String "kind")
  unless ["check", "refute", "reduce"].contains kind do throw <| IO.userError "invalid Goldbach judgment kind"
  if thm.name != v.name then return .error (refusal "no-theorem" s!"expected {v.name}")
  let libEnv := v.foundation.toKernelEnv
  let names := (v.dependencies.map (·.name.toName)).push v.name
  for m in names do
    unless isProject m && !isDefs m && !v.foundation.header.moduleNames.contains m do
      return .error (refusal "not-a-project-module" s!"unexpected proof module {m}")
  for dep in v.dependencies do
    let (problem, regions) ← inspectNamespace libEnv dep.parts
    for region in regions.reverse do region.free
    if let some why := problem then return .error why
  if let some why := namespaceError libEnv v.input then return .error why
  if axs.contains ``sorryAx then return .error (refusal "sorry" s!"{v.name} uses sorry")
  let extra := axs.filter (!allowedAxioms.contains ·)
  unless extra.isEmpty do return .error (refusal "axiom" s!"unapproved axioms {extra.toList}")
  if goal.levels.length != thm.levelParams.length then return .error (refusal "statement" "universe arity differs")
  let mut lines := #[]
  if kind == "reduce" then
    -- The trusted driver carries the inspector's result into this kernel-checked implication.
    -- The receipt reader compares all of these strings against the separate inspection witness.
    let children ← IO.ofExcept (request.getObjValAs? (Array String) "children")
    unless 2 ≤ children.size && children.size ≤ 4 do throw <| IO.userError "invalid inspection result"
    lines := lines.push s!"CHILDREN {children.size}"
    for h : i in [0:children.size] do lines := lines.push s!"CHILD {i+1} {children[i]}"
  lines := lines.push s!"MODULES {" ".intercalate (names.toList.map toString)}"
  let defs := v.foundation.header.moduleNames.filter isDefs
  lines := lines.push s!"DEFS {" ".intercalate (defs.toList.map toString)}"
  lines := lines.push s!"ACCEPTED ({kind}): {v.name}; axioms {axs.toList}"
  return .ok (toJson lines)

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["validate-foundation"] then return ← validateFoundation
  Leck.workerMain args none (some ⟨"goldbach.source/v1", judge⟩)
    (inspector := some ⟨"goldbach.premises/v1", premises⟩)
