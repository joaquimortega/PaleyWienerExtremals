# Verification

The modular development `PWExtremals` and the generated Mathlib-only source
`PWExtremalsStandalone.lean` both build on Lean and Mathlib v4.36.0, with warnings as errors.
[`comparator.json`](../comparator.json) compares 51 theorems of the modular development with
their counterparts in the standalone source.

## The Comparator check

- **Challenge** `PWExtremalsChallenge` ([`PWExtremalsChallenge.lean`](PWExtremalsChallenge.lean)):
  the single line `import PWExtremals`, that is, the modular development with its frozen
  statements (`PWExtremals/*.lean`) and proofs (`PWExtremals/Proofs/*.lean`).
- **Solution** `PWExtremalsStandalone` ([`PWExtremalsStandalone.lean`](PWExtremalsStandalone.lean)):
  one file generated from the 87 modules below the root `PWExtremals.lean` by
  [`assemble.py`](assemble.py). It imports only Mathlib, plus the Lean core module
  `Lean.Meta.Match.Match` (as `meta import`) for the cache reset described below.
- **Theorems**: the four main theorems from the literature inputs
  (`theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`,
  `theorem12_of_literature'`), the non-integer case of Theorem 1.4 from the literature inputs
  alone (`theorem14_nonInteger_of_literature`), the reductions `theorem11_of_inputs` and
  `theorem12_of_statements`, `theorem12_of_literature_only`, and results across the modules (including `regularizedIdentity`, `correctionInHardy`, `keyInequality`, `theorem14_of_literature_only`, `integerCaseHerglotz`, `endpointIntegrability_of_literature`, `positiveIntegral_of_literature`, `absolutelyMonotone_of_literature`, `phaseQuadrantAsymptotic_of_inputs`, `contourKernel_of_inputs`): the tail and local bounds
  (Lemmas 2.1–2.2), the beta-integral sign and the real simple zeros with their density
  (Lemma 2.3), the continuation of the Cauchy transform, the differential equation and the local
  expansions (§3), the boundary curve, the image domain and `Σ_p ⊆ Δ_p ↔ 2/p ∈ ℕ`, boundary
  surjectivity (Lemma 3.7), the conformal image (Theorem 3.6), the boundary correspondence of the
  shifted map and the conformal data, the periodic map (Lemmas 6.1–6.2), the correction limit
  (Lemma 5.2), Lemma 6.3, the real boundary values of the phase map, the phase splitting and
  continuation, the amplitude representation, the exact cosine formula and analyticity (§7),
  absolute monotonicity, the Herglotz radius and the zero expansion (§9), and the mass derivative
  (Lemma 5.1). Some of these, like `theorem14_of_literature'`, `theorem12_of_literature'` and
  `zeroExpansion`, take open statements as hypotheses; the Comparator check concerns the Lean
  theorems as stated, hypotheses included.
- **Permitted axioms**: `propext`, `Classical.choice`, `Quot.sound`.

Comparator checks that every listed theorem of the solution proves the same statement as in the
challenge (the definitions it depends on included), that it uses no axiom outside the permitted
list, and that the Lean kernel accepts it.

**Result (10 December 2026).** Comparator accepted all 51 listed theorems: "Lean default kernel
accepts the solution", "Your solution is okay!". The checked standalone file has 42,808 lines
and SHA-256 digest
`5bbd2c57887239c799dda9f50cb840945c3176acd686df4c12d23f6f4a94b14e`.

## Running it

```bash
python3 verification/run_comparator.py
```

The script regenerates the standalone file, builds both modules, exports the listed theorems,
the permitted axioms and the primitive declarations Comparator requests from each build with
`lake env leanexport`, and passes the two exports to
`lake comparator --challenge-from-export … --solution-from-export …` for statement
comparison, axiom inspection and kernel replay. Run without exports, `lake comparator` builds and
exports the project itself inside a `bwrap` sandbox; the script uses the local build instead, so
the export step is not sandboxed.

## The standalone file

`python3 verification/assemble.py` writes `PWExtremalsStandalone.lean`. It visits the imports of
`PWExtremals.lean` depth first and concatenates the modules in dependency order, with their
imports removed. Each module becomes a `section PartN … end PartN` block, headed by its module
name and the SHA-256 of its source, and the anonymous sections it leaves open are closed. The
generator clears Lean's auxiliary-lemma and matcher caches at each module boundary, so that the
auxiliary declarations generated inside definitions have the same names as in the modular build;
Comparator compares those definitions exactly. The modules declare no `private` names, and no two
modules declare the same name, so the flattening needs no renaming. `lake build
PWExtremalsStandalone` elaborates it in about 200 seconds.

## Quality checks

`bash verification/quality.sh` builds the library and runs, on the modules of `PWExtremals`:
the source-option policy (no option overrides or metaprogramming), the copyright-header check,
Mathlib's `lint-style`, the environment linters of Batteries/Mathlib with a docstring requirement,
a check that every module uses the module system, an axiom audit (only `propext`,
`Classical.choice`, `Quot.sound`) and a dot-notation lint. The checks in `tauceti/` are adapted
from Tau Ceti's tools (TauCetiTools, Apache-2.0). They report zero findings.

The script's `lake build` builds only the default target `PWExtremals`. To build the challenge
and the standalone file as well:

```bash
lake build PWExtremals PWExtremalsStandalone PWExtremalsChallenge
```
