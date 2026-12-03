import Lean

/-!
# Independent kernel replay

Section 8 of the paper describes this check. After building the library, run
`lake env lean --run Check.lean`. The program reads the compiled declarations, checks the
finite theorem against its specification, replays the library on top of its dependencies, and
prints the axioms used by the public theorem.
-/

open Lean

namespace SubcubicLocallyIrregular.Verification

/-- Follow the types and bodies of the constants used by a declaration, recording the
axioms reached. The visited set also handles mutual inductive declarations. -/
private partial def visit (env : Environment) (name : Name) :
    StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains name then return
  modify fun (seen, axioms) => (seen.insert name, axioms)
  let some info := env.find? name
    | modify fun (seen, axioms) => (seen, axioms.push (`unknown_constant ++ name))
  if info matches .axiomInfo _ then
    modify fun (seen, axioms) => (seen, axioms.push name)
  for c in info.type.getUsedConstants do visit env c
  if let some v := info.value? (allowOpaque := true) then
    for c in v.getUsedConstants do visit env c
  match info with
  | .inductInfo v => for c in v.ctors do visit env c
  | .ctorInfo v => visit env v.induct
  | .recInfo v => for c in v.all do visit env c
  | _ => pure ()

/-- Look up a declaration and verify the module in which it was made. -/
private def declaration (env : Environment) (name moduleName : Name) : IO ConstantInfo := do
  let some info := env.find? name | throw <| IO.userError s!"Missing declaration {name}"
  let some idx := env.getModuleIdxFor? name | throw <| IO.userError s!"Missing module for {name}"
  unless env.header.moduleNames[idx.toNat]! == moduleName do
    throw <| IO.userError s!"Expected {name} in {moduleName}"
  return info

/-- Lean emits additional recursive definitions for execution. Its standard kernel replay
checks the logical declarations. Submit the remaining definitions in their original mutual
blocks, after checking their dependencies, and verify that every library name is present. -/
private def replayCompilerBlocks (library : Std.HashMap Name ConstantInfo)
    (checked : Kernel.Environment) : IO Unit := do
  let mut blocks : Array (List DefinitionVal) := #[]
  for (name, info) in library do
    if (checked.find? name).isSome then continue
    let .defnInfo v := info | throw <| IO.userError s!"Unexpected unchecked declaration {name}"
    if v.all.head? == some name then
      let block ← v.all.mapM fun (member : Name) => do
        let some (ConstantInfo.defnInfo d) := library[member]?
          | throw <| IO.userError s!"Missing definition {member} in the block of {name}"
        return d
      blocks := blocks.push block
  let mut env := checked
  while !blocks.isEmpty do
    let mut waiting := #[]
    for block in blocks do
      let names := block.map (·.name)
      let ready := block.all fun d =>
        (ConstantInfo.defnInfo d).getUsedConstantsAsSet.toList.all fun dep =>
          names.contains dep || (env.find? dep).isSome
      if ready then
        match env.addDeclCore 0 0 (.mutualDefnDecl block) (cancelTk? := none) with
        | .ok next => env := next
        | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
      else
        waiting := waiting.push block
    if waiting.size == blocks.size then
      throw <| IO.userError "Unresolved dependencies between compiler-generated declarations"
    blocks := waiting
  for (name, _) in library do
    unless (env.find? name).isSome do
      throw <| IO.userError s!"Kernel replay omitted {name}"

/-- Check the numbered-vertex specification and theorem, replay all library declarations,
and print the axioms used by the theorem on arbitrary finite vertex types. -/
def check : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `SubcubicLocallyIrregular }] {}
    (trustLevel := 0) (loadExts := false)

  let spec ← declaration env `SubcubicLocallyIrregular.TargetProp
    `SubcubicLocallyIrregular.FinStatement
  unless (spec matches .defnInfo _) && spec.type == .sort .zero do
    throw <| IO.userError "Expected TargetProp to be a definition of type Prop"
  let finiteThm ← declaration env `SubcubicLocallyIrregular.targetProp
    `SubcubicLocallyIrregular.FinTheorem
  unless (finiteThm matches .thmInfo _) && finiteThm.levelParams.isEmpty &&
      finiteThm.type == mkConst spec.name do
    throw <| IO.userError "Expected the theorem targetProp to state TargetProp"
  let publicThm ← declaration env `SubcubicLocallyIrregular.exists_three_coloring
    `SubcubicLocallyIrregular.Main
  unless publicThm matches .thmInfo _ do
    throw <| IO.userError "Expected exists_three_coloring to be a theorem"

  let mut baseImports : Array Import := #[]
  let mut library : Std.HashMap Name ConstantInfo := {}
  for h : i in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[i]
    if (`SubcubicLocallyIrregular).isPrefixOf moduleName then
      for c in env.header.moduleData[i]!.constants do
        library := library.insert c.name c
    else
      baseImports := baseImports.push { module := moduleName }
  let baseEnv ← importModules baseImports {} (trustLevel := 0) (loadExts := false)
  let checked ← Kernel.Environment.replay library baseEnv.toKernelEnv
  replayCompilerBlocks library checked
  IO.println s!"KERNEL RECHECK OK ({library.size} declarations)"
  let ((), (_, axioms)) := (visit env publicThm.name).run ({}, #[])
  IO.println s!"AXIOMS: {(axioms.qsort Name.lt).toList}"

end SubcubicLocallyIrregular.Verification

/-- Run the independent check. A failure raises an IO error and exits with a failing status. -/
def main : IO Unit := SubcubicLocallyIrregular.Verification.check
