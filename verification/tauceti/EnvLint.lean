import Batteries.Tactic.Lint

/-! Environment lint for `PWExtremals`, adapted from Tau Ceti's `LocalLint.lean`
(TauCetiTools, Apache-2.0; see `README.md`). Imports every `PWExtremals` module and checks
the declarations originating there with all default environment linters except `docBlame`, and
the Tau Ceti docstring requirement for definitions, structures, inductives and axioms. Any
`@[nolint]` entry is reported. Exit code 1 if anything is found.

Run from the repository root after `lake build`:
`lake env lean --run scripts/tauceti/EnvLint.lean` -/

open Lean Core Meta Batteries.Tactic.Lint

/-- Match docBlame's declaration kinds, with legacy/private imports for doc visibility. -/
def documentable (name : Name) : MetaM Bool := do
  if (← getEnv).isPrivateOrAutoDecl name then return false
  if ← isInstance name then return false
  if let .str p _ := name then
    if ← isInstance p then return false
  if let .str _ s := name then
    if s == "parenthesizer" || s == "formatter" || s == "delaborator" || s == "quot" then
      return false
  match ← getConstInfo name with
  | .axiomInfo .. | .opaqueInfo .. | .inductInfo .. => return true
  | .defnInfo info => return !((← isProjectionFn name) && (← isProp info.type))
  | _ => return false

/-- The module name for a `.lean` source path. -/
def pathToModule (p : System.FilePath) : Name :=
  (p.withExtension "").components.foldl (fun n s => Name.mkStr n s) Name.anonymous

/-- Every `.lean` module under `dir`, recursively. -/
partial def collectLeanModules (dir : System.FilePath) : IO (Array Name) := do
  let mut acc := #[]
  for entry in (← dir.readDir) do
    if (← entry.path.isDir) then
      acc := acc ++ (← collectLeanModules entry.path)
    else if entry.path.extension == some "lean" then
      acc := acc.push (pathToModule entry.path)
  return acc

unsafe def main : IO UInt32 := do
  let modules := #[`PWExtremals] ++ (← collectLeanModules "PWExtremals")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let catalogs := [`Batteries.Tactic.Lint, `Mathlib.Tactic.Linter.Lint,
    `Mathlib.Tactic.Linter.Style, `Mathlib.Tactic.Linter.TacticDocumentation]
  let imports := modules ++ (catalogs.filter (!modules.contains ·)).toArray
  let env ← importModules (imports.map ({ module := · })) {} (trustLevel := 1024)
    (loadExts := true)
  let ctx : Core.Context := { fileName := "env-lint", fileMap := default }
  let (findings, summary) ← Prod.fst <$> (CoreM.toIO · ctx { env }) do
    let idxs := modules.filterMap env.getModuleIdx?
    unless idxs.size == modules.size do throwError "lint module missing from environment"
    let decls := env.constants.fold (init := #[]) fun names name _ =>
      if (env.getModuleIdxFor? name).any idxs.contains then names.push name else names
    let mut findings : Array String := #[]
    let mut scanned := 0
    unless (← findDocString? env `Lean.Expr).isSome do
      throwError "env-lint: imported docstrings unavailable (Lean.Expr calibration failed)"
    for name in decls do
      if ← MetaM.run' (documentable name) then
        scanned := scanned + 1
        unless (← findDocString? env name).isSome do
          findings := findings.push s!"docString: {name}: missing documentation string"
    for idx in idxs do
      for (name, linters) in Batteries.Tactic.Lint.nolintAttr.ext.getModuleEntries env idx do
        for linter in linters do findings := findings.push s!"nolint: {name}: {linter}"
    let linters ← getChecks (slow := true) (runOnly := none) (runAlways := none)
    let linters := linters.filter (·.name != `docBlame)
    if linters.isEmpty then throwError "env-lint: no default environment linters registered"
    let results ← lintCore decls linters (inIO := true)
    for (linter, violations) in results do
      for (name, message) in violations do
        let detail ← (← addMessageContext message).toString
        findings := findings.push s!"{linter.name}: {name}: {detail}"
    return (findings, s!"{modules.size} modules, {decls.size} declarations, \
      {scanned} documentable, {linters.size} linters")
  for f in findings do IO.println f
  IO.println s!"env-lint: {summary}; {findings.size} finding(s)"
  return if findings.isEmpty then 0 else 1
