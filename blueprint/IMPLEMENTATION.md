# Implementation phase: rules for implementers

The scaffold, the module guides and the ledger are reviewed. The implementation phase proves the
planned statements (kind *planned* in [STATUS.md](STATUS.md)) without changing any statement.

## Where proofs go

Proofs of the planned statements of module `M` go in the new file `PWExtremals/Proofs/M.lean`
(module `PWExtremals.Proofs.M`), which imports `PWExtremals.M` (and, if needed, other
`PWExtremals.*` or `PWExtremals.Proofs.*` modules — keep the graph acyclic). Do **not** edit
`PWExtremals/M.lean` or any other existing file: other implementers build against them
concurrently. This keeps every statement frozen and every build stable.

Name each theorem as in the guide's planned signature (section "Implementation plan" /
"Statements" of `blueprint/modules/M.md`; STATUS.md lists the statements). The theorem's type
must be **exactly** the planned signature, normally `theorem foo (hyps…) : FooStatement …`.
Helper lemmas are welcome (docstrings, Mathlib naming, in the same file or in
`PWExtremals/Proofs/MAux.lean`).

## Forbidden

`sorry`, `admit`, `axiom`, `native_decide`, `set_option linter.* false`, `@[nolint]`,
`set_option maxHeartbeats 0` (a finite larger value with a comment is acceptable only if
unavoidable), changing or adding hypotheses to a planned statement, editing existing files.
Warnings are errors; fix linter warnings by changing the code. Lines ≤ 100 characters.
Every declaration has a docstring. File header and module system as in
[CONVENTIONS.md](CONVENTIONS.md).

## Workflow

1. Read `blueprint/CONVENTIONS.md`, the guide `blueprint/modules/M.md` (detailed proof), the
   module `PWExtremals/M.lean`, and the relevant tex passage (`fixed/paper_reading_copy.tex`).
2. Develop in `PWExtremals/Proofs/M.lean`; check with `lake build PWExtremals.Proofs.M`
   (`lake env lean` ignores the project linter options). Probe Mathlib names in scratch files
   under `/tmp/claude-1000/s/435926756752/scratchpad/impl/<M>/`.
3. Easiest statements first. Keep the file compiling; commit nothing (the lead commits).
4. If a planned statement is false or unprovable as stated (missing hypothesis, junk value,
   wrong constant), do not change it: record a precise counterexample or the missing hypothesis
   in your report and move on.
5. Stop when every planned statement of your modules is proved, or when the remaining ones are
   genuinely blocked after serious attempts (missing Mathlib theory beyond reasonable scope).
   Partial progress (proved helper lemmas, a reduction to a smaller missing fact) is valuable;
   leave it compiling and describe it.

## Final report (≤ 500 words)

Per module: statements proved (theorem names), statements left open (why; what is missing),
helper lemmas of independent interest, any statement found false or ill-posed, and
`NB-candidate:` entries for new problems found in the source (format in CONVENTIONS.md).
Confirm that `lake build PWExtremals.Proofs.M` passes for each of your files.
