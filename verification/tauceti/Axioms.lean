import Lean

/-! Axiom audit for `PWExtremals`, in the spirit of Tau Ceti's `scripts/Axioms.lean`
(TauCetiTools, Apache-2.0; see `README.md`). Imports every `PWExtremals` module and checks
that every declaration originating there depends (transitively) only on `propext`,
`Classical.choice` and `Quot.sound`; this rejects `sorryAx`, `Lean.ofReduceBool`
(`native_decide`), `Lean.trustCompiler` and any new axiom. Exit code 1 on a violation.

Run from the repository root after `lake build`:
`lake env lean --run scripts/tauceti/Axioms.lean` -/

open Lean

/-- The standard axioms. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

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

/-- Traversal state: finished results, and the constants whose traversal is in progress. -/
structure AxState where
  /-- The axioms of every constant whose traversal is complete. -/
  done : NameMap NameSet := {}
  /-- Constants on the current traversal stack. -/
  active : NameSet := {}

/-- The axioms that `c` depends on, together with the constants still on the stack that the
traversal met (cycles: an inductive and its constructors). A result is cached only when it met no
such constant other than `c` itself, so no partial result is ever reused. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM AxState (NameSet × NameSet) := do
  if let some axs := (← get).done.find? c then return (axs, {})
  if (← get).active.contains c then return ({}, NameSet.empty.insert c)
  modify fun s => { s with active := s.active.insert c }
  let union (a b : NameSet × NameSet) : NameSet × NameSet := (a.1.union b.1, a.2.union b.2)
  let ofNames (ns : List Name) : StateM AxState (NameSet × NameSet) :=
    ns.foldlM (init := ({}, {})) fun acc d => return union acc (← axiomsOf env d)
  let ofExpr (e : Expr) := ofNames e.getUsedConstants.toList
  let r : NameSet × NameSet ← match env.find? c with
    | some (.axiomInfo v) => pure (union (NameSet.empty.insert c, {}) (← ofExpr v.type))
    | some (.defnInfo v) => pure (union (← ofExpr v.type) (← ofExpr v.value))
    | some (.thmInfo v) => pure (union (← ofExpr v.type) (← ofExpr v.value))
    | some (.opaqueInfo v) => pure (union (← ofExpr v.type) (← ofExpr v.value))
    | some (.inductInfo v) => pure (union (← ofExpr v.type) (← ofNames v.ctors))
    | some (.ctorInfo v) => pure (union (← ofExpr v.type) (← axiomsOf env v.induct))
    | some (.recInfo v) => pure (union (← ofExpr v.type) (← ofNames v.all))
    | some (.quotInfo _) | none => pure ({}, {})
  let pending := r.2.erase c
  modify fun s => { s with active := s.active.erase c }
  if pending.isEmpty then modify fun s => { s with done := s.done.insert c r.1 }
  return (r.1, pending)

def main : IO UInt32 := do
  let modules := #[`PWExtremals] ++ (← collectLeanModules "PWExtremals")
  initSearchPath (← findSysroot)
  -- the private level: complete declarations, including proofs of theorems
  let env ← importModules (modules.map ({ module := · })) {} (trustLevel := 1024)
    (level := .private)
  let idxs := modules.filterMap env.getModuleIdx?
  unless idxs.size == modules.size do
    IO.eprintln "axioms: audited module missing from environment"; return 2
  let decls := env.constants.fold (init := #[]) fun names name _ =>
    if (env.getModuleIdxFor? name).any idxs.contains then names.push name else names
  -- one traversal with a shared cache; no precomputed axiom data is trusted
  let deps := (decls.mapM fun name => return (name, (← axiomsOf env name).1)).run' {}
  let bad := deps.foldl (init := (#[] : Array String)) fun bad (name, axs) =>
    axs.toList.foldl (init := bad) fun bad ax =>
      if allowed.contains ax then bad else bad.push s!"{name} depends on {ax}"
  let count := decls.size
  for b in bad do IO.println s!"axioms: {b}"
  IO.println s!"axioms: {modules.size} modules, {count} declarations, {bad.size} violation(s)"
  return if bad.isEmpty then 0 else 1
