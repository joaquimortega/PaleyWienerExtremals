# Paley–Wiener extremals via conformal maps: a Lean 4 formalization

A Lean 4 / Mathlib formalization of the draft *Paley–Wiener extremals via conformal maps* by
J. Ortega-Cerdà, D. Radchenko and K. Seip (version of 9 December 2026), produced by Claude Code
agents directed by J. Ortega-Cerdà (see [`formalization.yaml`](formalization.yaml)). For
`p > 0` the paper studies the extremal function `φ_p` minimizing `‖f‖_p^p` over the
Paley–Wiener space `PW^p` subject to `f(0) = 1`, through the map
`Ψ_p = W_p - log(𝓜_p/π)`, where `W_p` is the normalized primitive of `𝓜_p/G_p`,
`G_p(z) = z ∫ x|φ_p(x)|^p/(x - z) dx` and `𝓜_p` is the extremal value; `Ψ_p` maps the upper
half-plane conformally onto an explicit domain `Δ_p` (Theorem 3.6).

The tex source of the draft is not in the repository (it stays local and is ignored by git). The
repository does contain the corrected paper
[`fixed/PW_extremals_unifiedv2_fixed.pdf`](fixed/PW_extremals_unifiedv2_fixed.pdf), which
incorporates the formalization notebook [`blueprint/NOTEBOOK.md`](blueprint/NOTEBOOK.md), the list
of mistakes, gaps, clarifications and simplifications found in the draft during the
formalization.

Lean `v4.36.0`, Mathlib `v4.36.0`, and the [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
library at its tag `v4.36.0` (commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, same Lean and
Mathlib, Apache-2.0), from which nine of the literature inputs are proved. No `sorry`, no `axiom`,
no `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Main results and their status

The four main theorems are stated as the propositions `Theorem11`–`Theorem14` in
[`PWExtremals/MainTheorems.lean`](PWExtremals/MainTheorems.lean):

- **Theorem 1.1** (`Theorem11`): for every `p > 0` the extremal function is unique.
- **Theorem 1.2** (`Theorem12`, i.e. `MonotonicityStatement`): `p ↦ 𝓜_p` is `C¹`, with the
  derivative formula (1.6), and `p ↦ p 𝓜_p` is strictly increasing.
- **Theorem 1.3** (`Theorem13`): the cosine representation of `φ_p` and the analytic continuation
  of `(π² - ξ²)^{1-2/p} φ̂_p(ξ)` to `|Re ξ| < 3π`, positive at `±π`, entire of exponential type
  when `2/p ∈ ℤ`. Formula (1.7) is not part of `Theorem13` (see below).
- **Theorem 1.4** (`Theorem14`): the odd asymptotic expansion (1.8) of the zeros and its domain
  of convergence.

They are proved conditionally: the literature inputs (`...Input`) that the project does not prove
are explicit hypotheses of the Lean theorems. The final theorems are in
[`Proofs/FinalTheorems.lean`](PWExtremals/Proofs/FinalTheorems.lean):

| Result | Lean theorem | Remaining literature inputs (hypotheses) |
| --- | --- | --- |
| Theorem 1.1 | `theorem11_final` | 9: existence, uniqueness for `p ≥ 1`, the two [BCOS] inputs (only for `0 < p < 1`), Cartwright–Levinson, the reproducing formula, Bernstein, unimodular Parseval, the area inequality |
| Theorem 1.3 | `theorem13_final` | 9: those of Theorem 1.1, with the two [BCOS] inputs for every `p > 0` |
| Theorem 1.4 | `theorem14_final` | 9: those of Theorem 1.3 |
| Theorem 1.2 | `theorem12_final` | 12: those of Theorem 1.3, `HardyPoissonInput`, `BoundedImaginaryPartInput`, `ExtendedMinimumPrincipleInput` |
| Formula (1.7), `p > 2` | `positiveIntegral_final` | 8: those of Theorem 1.3 except `ExtremalExistenceInput` |

The final theorems apply the earlier assemblies to the theorems `...Input_holds` of
[`PWExtremals/Literature/`](PWExtremals/Literature) (see below). The earlier assemblies stay in
the library as reductions; they take every literature input they use as a hypothesis, the nine
proved ones included:

| Result | Earlier assembly (reduction) | File |
| --- | --- | --- |
| Theorem 1.1 | `theorem11_of_literature` | [`Proofs/Theorem11.lean`](PWExtremals/Proofs/Theorem11.lean) |
| Theorem 1.3 | `theorem13_of_literature'` | [`Proofs/PhaseRealBoundary.lean`](PWExtremals/Proofs/PhaseRealBoundary.lean) |
| Theorem 1.4 | `theorem14_of_literature_only` | [`Proofs/Theorem14.lean`](PWExtremals/Proofs/Theorem14.lean) |
| Theorem 1.4, non-integer `2/p` | `theorem14_nonInteger_of_literature` | [`Proofs/Theorem14NonInteger.lean`](PWExtremals/Proofs/Theorem14NonInteger.lean) |
| Theorem 1.2 | `theorem12_of_literature_only` | [`Proofs/Theorem12.lean`](PWExtremals/Proofs/Theorem12.lean) (the §5.2–5.3 steps are proved: `regularizedIdentity`, `correctionInHardy`, `keyInequality`) |
| Formula (1.7), `p > 2` | `positiveIntegral_of_literature` | [`Proofs/Formula17.lean`](PWExtremals/Proofs/Formula17.lean) (with `absolutelyMonotone_of_literature`) |

**No open formalization target remains.** Every `...Statement` used by the main theorems and by
formula (1.7) is proved; the hypotheses of the final theorems are literature inputs only. Literature
locators marked "to be checked" in the input docstrings have not been confirmed against the
sources.

Of the 159 statements of the project, 156 are proved (from literature inputs), none is
conditional or open, and 3 are hypothesis predicates. Of the 22 literature inputs, 9 are proved
from Tau Ceti and 13 remain hypotheses: the 12 assumed by the final theorems and
`PlancherelPolyaInput`, which no main theorem uses. The ledger
[`blueprint/STATUS.md`](blueprint/STATUS.md) gives, for every statement, the theorem and file
that prove it and their hypotheses, the exact hypothesis lists of the final theorems and of the
earlier assemblies, and, for every literature input, whether and where it is proved.

### Remaining literature inputs

The final theorems for Theorems 1.1, 1.3 and 1.4 assume the nine inputs below; Theorem 1.1
assumes `MultiplicityBoundInput` and `OrthogonalityInput` only for `0 < p < 1`. Locators marked
"to be checked" in the docstrings have not been confirmed against the books.

| Input | Content | Source |
| --- | --- | --- |
| `ExtremalExistenceInput` | an extremal function exists for every `p > 0` | Levin–Lubinsky, J. Anal. Math. 125 (2015); [BCOS, §2] |
| `UniquenessOneLeInput` | uniqueness of the extremal function for `p ≥ 1` | Levin–Lubinsky, J. Anal. Math. 125 (2015) |
| `MultiplicityBoundInput` | a zero of order `m ≥ 2` of an extremal function satisfies `mp ≤ 1` | [BCOS, Lemma 3.2], corrected form |
| `OrthogonalityInput` | the orthogonality relation (1.2) at the real zeros | [BCOS, Lemma 3.3(a)], from [BCOS, Lemma 3.1] |
| `CartwrightLevinsonInput` | zero density of functions of Cartwright class | Levin, *Lectures on entire functions*, Lecture 17 |
| `ReproducingInput` | reproducing formula `f = η ∗ f` in `PW^p` | Paley–Wiener–Schwartz theorem |
| `BernsteinInput` | Bernstein's inequality for functions of exponential type `π` | Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 |
| `UnimodularParsevalInput` | `Σ \|a_n\|² = 1` for a self-map of the disc with unimodular radial limits a.e. | Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces* |
| `AreaInequalityInput` | `Σ n \|a_n\|² ≤ 1` for a univalent self-map of the disc | Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3 |

Theorem 1.2 adds `HardyPoissonInput` (Garnett, Ch. II), `BoundedImaginaryPartInput` (a corollary
of M. Riesz's theorem, Garnett, Ch. III, not stated in this form in the literature; derivation in
its docstring) and `ExtendedMinimumPrincipleInput` (Ransford, *Potential Theory in the Complex
Plane*, Thm. 3.6.9). Formula (1.7) does not use `ExtremalExistenceInput`. [BCOS] is O. F. Brevig,
A. Chirre, J. Ortega-Cerdà and K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math.
153 (2024), 595–670.

### Literature inputs proved from Tau Ceti

Nine former literature inputs are proved in [`PWExtremals/Literature/`](PWExtremals/Literature),
each by a theorem `...Input_holds` without hypotheses, from the Tau Ceti library (tag `v4.36.0`,
commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`). The docstrings of these files describe the
bridges between the Tau Ceti statements and the inputs.

| Input | Classical result (former source) | Lean theorem (file) | Tau Ceti declaration |
| --- | --- | --- | --- |
| `SchwarzReflectionInput` | Schwarz reflection principle (Ahlfors, §4.6.5) | `schwarzReflectionInput_holds` ([`SchwarzReflection.lean`](PWExtremals/Literature/SchwarzReflection.lean)) | `TauCeti.differentiableOn_schwarzReflection_of_symmetric` |
| `RiemannMappingInput` | Riemann mapping theorem (Ahlfors, Ch. 6, Thm. 1) | `riemannMappingInput_holds` ([`RiemannMapping.lean`](PWExtremals/Literature/RiemannMapping.lean)) | `TauCeti.exists_isNormalizedRiemannMapOn` |
| `MontelInput` | Montel's theorem for entire functions (Conway, Thm. VII.2.9) | `montelInput_holds` ([`Montel.lean`](PWExtremals/Literature/Montel.lean)) | `TauCeti.montel` |
| `HopfLemmaInput` | lower Harnack inequality in a disc (Ransford, §1.3) | `hopfLemmaInput_holds` ([`HopfLemma.lean`](PWExtremals/Literature/HopfLemma.lean)) | `InnerProductSpace.HarmonicOnNhd.harnack_inequality_center` |
| `ConformalEquivalenceInput` | univalent maps of `ℍ` with the same image differ by a real Möbius map (Ahlfors; Rudin, Thm. 12.6) | `conformalEquivalenceInput_holds` ([`ConformalEquivalence.lean`](PWExtremals/Literature/ConformalEquivalence.lean)) | `TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp` (uniqueness of Riemann maps), with `TauCeti.isOpen_image_of_differentiableOn_of_injOn` and the Cayley map |
| `HadamardPartialFractionInput` | partial-fraction expansion (3.5) of `φ'/φ` (Levin, Ch. I §10) | `hadamardPartialFractionInput_holds` ([`HadamardPartialFraction.lean`](PWExtremals/Literature/HadamardPartialFraction.lean)) | `TauCeti.OrderLE.logDeriv_eq_add_tsum`, `TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div` |
| `HadamardEvenInput` | paired Hadamard product (4.1) of an even function (Levin, Lecture 4); used by no main theorem | `hadamardEvenInput_holds` ([`HadamardEven.lean`](PWExtremals/Literature/HadamardEven.lean)) | `TauCeti.hadamard_of_orderLE_one` |
| `HerglotzRepresentationInput` | Herglotz–Nevanlinna representation (Teschl, Thm. 3.20) | `herglotzRepresentationInput_holds` ([`Herglotz.lean`](PWExtremals/Literature/Herglotz.lean)) | `TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add` |
| `StieltjesInversionInput` | Stieltjes inversion formula (Teschl, §3.4) | `stieltjesInversionInput_holds` ([`StieltjesInversion.lean`](PWExtremals/Literature/StieltjesInversion.lean)) | `MeasureTheory.tendsto_intervalIntegral_im_resolventTransform` |

## Layout

- `PWExtremals/<Module>.lean`: the statements, one module per part of the paper. Results of the
  paper are `Prop`-valued definitions `...Statement`, literature inputs are `...Input`; these are
  frozen. `Basic`, `Objects`, `Inputs` and `Interfaces` hold the shared definitions,
  `MainTheorems` the four main theorems.
- `PWExtremals/Proofs/`: the proofs of the statements and the assembly of the main theorems
  (`Theorem11.lean`, `MainAssembly.lean`, `PhaseRealBoundary.lean`, …), and the final theorems
  (`FinalTheorems.lean`). `PWExtremals.lean` imports everything.
- `PWExtremals/Literature/`: the proofs of nine literature inputs from Tau Ceti.
- `blueprint/`: [README](blueprint/README.md) (module table and import graph), module guides
  (`modules/`), [STATUS.md](blueprint/STATUS.md) (ledger, generated by
  `python3 scripts/mkstatus.py`), [NOTEBOOK.md](blueprint/NOTEBOOK.md) (mistakes, gaps,
  clarifications and simplifications found in the source), conventions, reviews.
- `verification/`: the quality checks, the Comparator challenge `PWExtremalsChallenge.lean`, the
  generated standalone file `PWExtremalsStandalone.lean` with its generator `assemble.py`, and
  [README](verification/README.md) (the check and its result).
- `fixed/PW_extremals_unifiedv2_fixed.pdf`: the corrected paper incorporating the notebook.
- `scripts/`: ledger and guide tools.
- [`formalization.yaml`](formalization.yaml): formalization metadata (schema v0.4): sources,
  status, literature dependencies of the main theorems, divergences from the source, review and
  alignment of the paper's results with Lean declarations.
- [`comparator.json`](comparator.json): the Comparator configuration.

## Building and checking

Lake fetches the dependencies, Tau Ceti included, at the revisions pinned in
[`lake-manifest.json`](lake-manifest.json) (Tau Ceti is declared in
[`lakefile.toml`](lakefile.toml)); no `lake update` is needed. `lake exe cache get` downloads
only Mathlib's build cache, so the first build also compiles the Tau Ceti modules that the project
imports.

```bash
lake exe cache get        # download the Mathlib build cache
lake build PWExtremals PWExtremalsStandalone PWExtremalsChallenge   # warnings are errors
bash verification/quality.sh
python3 verification/run_comparator.py
```

A bare `lake build` builds only the default target `PWExtremals`.

`verification/quality.sh` builds the library and runs: the source-option policy (no option
overrides or metaprogramming), the copyright-header check, Mathlib's `lint-style`, the
environment linters of Batteries/Mathlib (with a docstring requirement), a check that every file
uses the module system, an axiom audit (only `propext`, `Classical.choice`, `Quot.sound`) and a
dot-notation lint. It exits with status 0 when there are no findings.

**Comparator.** `python3 verification/run_comparator.py` runs `lake comparator` with the
configuration [`comparator.json`](comparator.json). The challenge module `PWExtremalsChallenge` is
the modular development (`import PWExtremals`); the solution module `PWExtremalsStandalone` is a
single file importing only Mathlib (and a Lean core module for a cache reset), generated from it
by `verification/assemble.py`; it now also inlines the Tau Ceti modules that the development
imports (204 modules), so that it still imports nothing beyond Mathlib. For the 65 theorems listed
in `comparator.json` (the final theorems `theorem11_final`, `theorem12_final`, `theorem13_final`,
`theorem14_final` and `positiveIntegral_final`, the nine theorems `...Input_holds`, the earlier
assemblies from the literature inputs, the reductions `theorem11_of_inputs` and
`theorem12_of_statements`, and results across the modules), Comparator checks that the standalone
file proves the same statements, that only `propext`, `Classical.choice` and `Quot.sound` are
used, and that the Lean kernel accepts the proofs. Result with the Tau Ceti modules inlined: to be
updated (number of theorems accepted, size and SHA-256 of the checked standalone file). The
previous run (10 December 2026), before the Tau Ceti dependency, accepted all 51 theorems then
listed ("Your solution is okay!"), for a standalone file with SHA-256
`5bbd2c57887239c799dda9f50cb840945c3176acd686df4c12d23f6f4a94b14e`. Details in
[`verification/README.md`](verification/README.md).

## Third-party code

The project depends on the [Tau Ceti](https://github.com/TauCetiProject/TauCeti) library
(Apache-2.0), fetched by Lake at the commit pinned in `lake-manifest.json`; it is not vendored in
the repository. The generated standalone file `verification/PWExtremalsStandalone.lean` inlines the
source of the Tau Ceti modules that the development imports (Apache-2.0, copyright their authors).
The checks in `verification/tauceti/` are adapted from Tau Ceti's tools (TauCetiTools,
Apache-2.0).

## License

Apache 2.0, see [LICENSE](LICENSE).
