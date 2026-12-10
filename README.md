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

Lean `v4.36.0`, Mathlib `v4.36.0`. No `sorry`, no `axiom`, no `native_decide`; every theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.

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

They are proved conditionally: literature inputs (`...Input`) and the statements not yet
formalized (`...Statement`) are explicit hypotheses of the Lean theorems.

| Result | Lean theorem | File | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem11_of_literature` | [`Proofs/Theorem11.lean`](PWExtremals/Proofs/Theorem11.lean) | literature inputs only |
| Theorem 1.3 | `theorem13_of_literature'` | [`Proofs/PhaseRealBoundary.lean`](PWExtremals/Proofs/PhaseRealBoundary.lean) | literature inputs only |
| Theorem 1.4 | `theorem14_of_literature'` | [`Proofs/PhaseRealBoundary.lean`](PWExtremals/Proofs/PhaseRealBoundary.lean) | literature inputs and, for `2/p ∈ ℕ` only, the open `IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement` |
| Theorem 1.4, non-integer `2/p` | `theorem14_nonInteger_of_literature` | [`Proofs/Theorem14NonInteger.lean`](PWExtremals/Proofs/Theorem14NonInteger.lean) | literature inputs only (the 14 inputs of Theorem 1.3) |
| Theorem 1.2 | `theorem12_of_literature'` | [`Proofs/PhaseRealBoundary.lean`](PWExtremals/Proofs/PhaseRealBoundary.lean) | literature inputs and the open `RegularizedIdentityStatement`, `CorrectionInHardyStatement`, `KeyInequalityStatement` |

**Caveats.** The hypothesis lists of `CorrectionInHardyStatement` and
`IntegerCaseHerglotzStatement` may be incomplete (their docstrings say so); if either is false as
stated, the conditional theorem assuming it is vacuous. A paper-level argument (not machine-checked)
suggests both are true; the non-integer case of Theorem 1.4 does not depend on them
(`theorem14_nonInteger_of_literature`). `RegularizedIdentityStatement` lacks the
hypothesis `Im g(x) = π x² |φ(x)|^p`. Formula (1.7) (`PositiveIntegralStatement`) is proved only
conditionally on the open `ContourKernelStatement`, a gap of §8 of the source.

Of the 159 statements of the project, 144 are proved (from literature inputs), 5 are conditional
on open statements, 7 are open and 3 are hypothesis predicates. The ledger
[`blueprint/STATUS.md`](blueprint/STATUS.md) gives, for every statement, the theorem and file
that prove it and their hypotheses, and the exact hypothesis lists of the four main theorems.

### Literature inputs of Theorems 1.1 and 1.3

Theorem 1.1 assumes the first twelve inputs, `MultiplicityBoundInput` and `OrthogonalityInput`
only for `0 < p < 1`; Theorem 1.3 assumes all fourteen, those two for every `p > 0`. Locators
marked "to be checked" in the docstrings have not been confirmed against the books.

| Input | Content | Source |
| --- | --- | --- |
| `ExtremalExistenceInput` | an extremal function exists for every `p > 0` | Levin–Lubinsky, J. Anal. Math. 125 (2015); [BCOS, §2] |
| `UniquenessOneLeInput` | uniqueness of the extremal function for `p ≥ 1` | Levin–Lubinsky, J. Anal. Math. 125 (2015) |
| `ConformalEquivalenceInput` | univalent maps of `ℍ` with the same image differ by an automorphism of `ℍ` (real Möbius maps) | Ahlfors, *Complex Analysis*, Ch. 4 §3 and Ch. 6; Rudin, *Real and Complex Analysis*, Thm. 12.6 |
| `MultiplicityBoundInput` | a zero of order `m ≥ 2` of an extremal function satisfies `mp ≤ 1` | [BCOS, Lemma 3.2], corrected form |
| `OrthogonalityInput` | the orthogonality relation (1.2) at the real zeros | [BCOS, Lemma 3.3(a)], from [BCOS, Lemma 3.1] |
| `CartwrightLevinsonInput` | zero density of functions of Cartwright class | Levin, *Lectures on entire functions*, Lecture 17 |
| `ReproducingInput` | reproducing formula `f = η ∗ f` in `PW^p` | Paley–Wiener–Schwartz theorem |
| `BernsteinInput` | Bernstein's inequality for functions of exponential type `π` | Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 |
| `HadamardPartialFractionInput` | partial-fraction expansion (3.5) of `φ'/φ` (Hadamard factorization) | Levin, Ch. I §10; Boas, *Entire functions*, Ch. 2 |
| `RiemannMappingInput` | the Riemann mapping theorem | Ahlfors, *Complex Analysis*, Ch. 6, Thm. 1 |
| `UnimodularParsevalInput` | `Σ \|a_n\|² = 1` for a self-map of the disc with unimodular radial limits a.e. | Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces* |
| `AreaInequalityInput` | `Σ n \|a_n\|² ≤ 1` for a univalent self-map of the disc | Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3 |
| `HerglotzRepresentationInput` | Herglotz–Nevanlinna representation of Pick functions | Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §3.4, Thm. 3.20 |
| `SchwarzReflectionInput` | the Schwarz reflection principle | Ahlfors, *Complex Analysis*, §4.6.5 |

Theorem 1.4 adds `StieltjesInversionInput` (Teschl, §3.4). Theorem 1.2 adds `MontelInput`
(Conway, *Functions of One Complex Variable I*, Thm. VII.2.9), `HardyPoissonInput` (Garnett,
Ch. II), `BoundedImaginaryPartInput` (a corollary of M. Riesz's theorem, Garnett, Ch. III, not
stated in this form in the literature; derivation in its docstring), `HopfLemmaInput` (lower
Harnack inequality, Ransford, *Potential Theory in the Complex Plane*, §1.3; Gilbarg–Trudinger,
Lemma 3.4) and `ExtendedMinimumPrincipleInput` (Ransford, Thm. 3.6.9). [BCOS] is O. F. Brevig,
A. Chirre, J. Ortega-Cerdà and K. Seip, *Point evaluation in Paley–Wiener spaces*, J. Anal. Math.
153 (2024), 595–670.

## Layout

- `PWExtremals/<Module>.lean`: the statements, one module per part of the paper. Results of the
  paper are `Prop`-valued definitions `...Statement`, literature inputs are `...Input`; these are
  frozen. `Basic`, `Objects`, `Inputs` and `Interfaces` hold the shared definitions,
  `MainTheorems` the four main theorems.
- `PWExtremals/Proofs/`: the proofs of the statements and the assembly of the main theorems
  (`Theorem11.lean`, `MainAssembly.lean`, `PhaseRealBoundary.lean`). `PWExtremals.lean` imports
  everything.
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
by `verification/assemble.py`. For 40 listed
theorems (the four main theorems from the literature inputs, the non-integer case of Theorem 1.4
(`theorem14_nonInteger_of_literature`, literature inputs only), the reductions
`theorem11_of_inputs` and `theorem12_of_statements`, and 33 results across the modules), Comparator
checks that the standalone file proves the same statements, that only `propext`,
`Classical.choice` and `Quot.sound` are used, and that the Lean kernel accepts the proofs.
Result (10 December 2026): all 40 theorems accepted ("Your solution is okay!"); the checked
standalone file has SHA-256 `32f49fa82cff743464f05414e5ded5266cc2efc3fa9433db798aa9d2ce977a5c`.
Details in [`verification/README.md`](verification/README.md).

## Third-party code

The checks in `verification/tauceti/` are adapted from Tau Ceti's tools (TauCetiTools,
Apache-2.0).

## License

Apache 2.0, see [LICENSE](LICENSE).
