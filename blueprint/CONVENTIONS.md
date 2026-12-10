# Conventions for module guides and Lean files

These rules bind every contributor (human or agent) to the formalization.

## Project

- Lean and Mathlib v4.36.0. The project root is `/home/quim/cloud/IA/kristian/lean`.
- The source is `fixed/PW_extremals_unifiedv2_original.tex` (never edit it). A reading copy
  with the TikZ coordinate lines truncated is useful: lines longer than 1500 characters are
  figure data only.
- Shared files owned by the lead (do not edit, propose changes in your report instead):
  `PWExtremals/Basic.lean`, `PWExtremals/Objects.lean`, `PWExtremals/Inputs.lean`,
  `PWExtremals/Interfaces.lean`, `PWExtremals.lean`, `blueprint/README.md`,
  `blueprint/CONVENTIONS.md`, `blueprint/NOTEBOOK.md` (in preparation), `blueprint/STATUS.md`,
  `lakefile.toml`, `scripts/`.
- Canonical homes. Generic facts about `ℍ = upperHalfPlane` (open, convex, preconnected,
  `𝓝[ℍ] x ≠ ⊥`, `iε → 0` inside `ℍ`) are in `Basic`; boundary values (`boundaryValue`,
  `boundaryArg`) and generic `shiftedMap` lemmas in `Objects`; facts about extremal functions
  (`IsExtremal.lpMass_eq`, `IsExtremal.extremalValue_pos`, `IsExtremal.norm_le_one`,
  `IsExtremal.im_eq_zero`, reflections, `UniqueExtremal.even`, ...) in `Competitors`; external
  inputs used by several groups in `Inputs` (`HerglotzRepresentationInput`,
  `SchwarzReflectionInput`, `StieltjesInversionInput`); the geometry of the pockets `S_n^±` and
  of `Δ_p`, `Σ_p` (openness, simple connectivity, frontier points) in `ImageDomain`. Import
  these instead of restating them.
- Tools. `python3 scripts/mkstatus.py` regenerates `blueprint/STATUS.md` (and the import column,
  the topological order and the table of proof files of `blueprint/README.md`, and the section
  "Implementation status" of each module guide) from the Lean files; the notes of the ledger are
  in `scripts/status_data.py`. `python3 scripts/guidesync.py check PWExtremals
  blueprint/modules/*.md` checks that every Lean block of the guides quoting an existing
  declaration matches the compiled text (planned theorems are reported as `missing`).
  `bash verification/quality.sh` runs the build and the linters.

## Lean file format

Every file starts with the header below and uses the module system:

```lean
/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
-- further `public import PWExtremals.<Module>` lines for the modules whose results are used

/-!
# Title

Short description: which part of the paper (section, lemma numbers, equation labels).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

-- definitions, statements, proofs

end PWExtremals
```

- Mathlib is already imported through `PWExtremals.Basic` (`public import Mathlib`).
- Build one module with `lake build PWExtremals.<Module>` from the project root.
  Warnings are errors (`warningAsError = true`), and Mathlib's standard linter set is on.
- **Forbidden:** `sorry`, `admit`, `axiom`, `native_decide`, `set_option linter.* false`,
  `@[nolint]`, `set_option maxHeartbeats 0`. Fix linter warnings by changing the code.
  Long lines (> 100 characters) are a linter error.
- Every `def`, `structure`, `theorem` and `lemma` has a docstring.
- Names follow Mathlib conventions (`lowerCamelCase` for terms and proofs of props,
  `UpperCamelCase` for `Prop`-valued definitions and structures).

## How statements are represented

- A result of the paper is a `Prop`-valued definition whose name ends in `Statement`,
  e.g. `def TailEstimateStatement (p : ℝ) : Prop := ...`. The docstring names the paper
  result (Lemma 2.1, equation (2.1), ...), with the numbering of the compiled source (read it
  off the `.aux` file of a `pdflatex` build; the tex label may be added).
- External inputs (results the paper cites from the literature, or classical theorems that
  Mathlib does not have) are `Prop`-valued definitions whose name ends in `Input`, with a
  docstring giving the source, e.g. `/-- External input: [BCOS, Lemma 3.1] ... -/`.
  They are never assumed globally: a theorem that needs one takes it as an explicit
  hypothesis `(h : FooInput p φ)`.
- Results proved in a module are `theorem`s. A theorem whose proof needs external inputs or
  results of other groups takes them as hypotheses, so its dependencies are visible in its type.
- Cross-group results are referenced through `PWExtremals/Interfaces.lean`
  (`TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`,
  `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`,
  `LaplaceRepresentation`, `LogAxisGrowth`, `EnvelopeBound`, `ImagAxisPhaseStatement`,
  `HasBoundaryCorrespondence`) or by importing the module that
  states them. Cross-group imports are allowed provided the import graph stays acyclic (the
  graph is in `blueprint/README.md`). Do not restate a statement that another module already
  has; if you need a result that nobody states, state it as a local `...Statement` in your
  module and report it.
- Prefer statements that are *true as written*. Where the paper's statement is wrong,
  ambiguous or needs an extra hypothesis, formalize the corrected statement and record a
  notebook entry (see below).
- Avoid vacuous statements: hypotheses must be satisfiable. The case `p = 2`
  (`φ = sinc(π z)`, `𝓜_2 = 1`, `τ_n = n`, `G_2 = H_2/π²` (since `x |sinc(πx)|² = sin²(πx)/(π² x)`),
  `Δ_2 = Σ_2`, `ϱ_2 = id`) is the standard sanity check.

## Scaffold phase

In the scaffold phase each module file contains the definitions, the `...Input` and
`...Statement` propositions, and **no theorem without a proof**. Lemmas whose proofs are
short may already be proved. Everything must compile with `lake build PWExtremals.<Module>`.

## Module guide format (`blueprint/modules/<Module>.md`)

1. **Source.** Section, lemma/theorem numbers, equation labels and line numbers in the tex.
2. **Statements.** For each result: the mathematical statement, then the Lean statement
   (copied from the compiled Lean file, in a `lean` code block).
3. **Dependencies.** Which `Input`s (with literature source), which interface results
   (with supplying module) and which same-module results each proof uses.
4. **Detailed proof.** A step-by-step proof, more detailed than the paper, written so that
   an implementer can translate it into Lean. Name the Mathlib lemmas you expect to use
   (check that they exist with `#check` in a scratch file outside the project tree).
   Mark each step as *formalizable now*, *needs a missing Mathlib theory* (say which), or
   *external input*.
5. **Implementation plan.** Which theorems are to be proved in the implementation phase,
   which remain conditional, estimated difficulty.
6. **Source issues.** Errors, gaps, unclear points, possible simplifications found in the
   source while preparing the guide (these become notebook entries).

## Notebook entries

Report every issue in your final message as

```
NB-candidate: <short title>
Location: <section / lemma / equation / tex line>
Kind: error | gap | clarification | simplification | typo
Text: <what is wrong and the proposed correction, minimal change to the tex>
```
