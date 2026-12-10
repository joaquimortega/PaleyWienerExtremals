"""Data for `mkstatus.py`: header text, source overrides and manual plan notes."""

HEADER = """# Implementation ledger

This file records, for every `...Statement` of `PWExtremals/`, whether it is proved, by which
theorem and in which file (the proofs are in `PWExtremals/Proofs/`), which statements and
literature inputs remain, and which literature inputs are proved in `PWExtremals/Literature/`
(from the Tau Ceti library or by new proofs). It is generated from the Lean files by
`python3 scripts/mkstatus.py`; the manual notes, sources and plan notes are kept in
`scripts/status_data.py`. Do not edit it by hand.

<<MAIN>>

## Conventions

The ledger is computed syntactically from the signatures of the theorems (`lake build` checks
that every theorem is proved; `bash verification/quality.sh` checks that no `sorry` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound` is used).

- A theorem **concludes** a statement when the conclusion of its signature is that statement,
  possibly applied to arguments (`theorem foo … : FooStatement p`). Its **hypotheses** are the
  named propositions among its binders: `...Input`, `...Statement`, the interface propositions
  of `Interfaces.lean` and result predicates such as `RegularizedIdentity` or `IsContourKernel`;
  bundles such as `MainAssemblyAux.LiteratureInputs` are expanded. Hypotheses that are ordinary
  data or facts (`0 < p`, `IsExtremal p φ`, `ZeroEnumeration φ τ`, `IsNormalizedPrimitive p φ W`,
  ...) are not listed. Quantifier ranges (`∀ p, 0 < p → …`) are ignored by this analysis; the
  main theorems above give them exactly.
- **Status of a statement.** *proved*: some theorem concludes it and each of its hypotheses is a
  literature input or is itself proved, recursively (the column names one such theorem and its
  hypotheses). *conditional*: theorems conclude it, but each of them depends, recursively, on an
  open statement; the open statements reached are listed. *open*: no theorem concludes it.
  *predicate*: a hypothesis predicate used inside other statements rather than a result; "supplied
  by" names the statement that provides it.
- **(iii) `...Input`**: an external result (from the literature or classical theory missing from
  Mathlib), never assumed globally: theorems that need it take it as an explicit hypothesis.
  Locators marked "to be checked" or "unverified" have not been confirmed against the book.
  All 22 inputs are proved, as theorems `...Input_holds` without hypotheses in
  `PWExtremals/Literature/`: nine from Tau Ceti declarations and thirteen by new proofs, partly
  ported from sibling projects (column "Proved in Lean" of the table "Literature inputs"). The
  main theorems (`Proofs/Unconditional.lean`) have no hypotheses.

{totals}
"""

# The section "Main theorems" at the top of STATUS.md. `<<hyps:NAME>>` is replaced by the binder
# types of the theorem `NAME` read from its signature, `<<n:NAME>>` by their number.
MAIN = """## Main theorems

The four main results are the frozen propositions `Theorem11`–`Theorem14` of
`PWExtremals/MainTheorems.lean`. They are proved, together with formula (1.7) for `p > 2`, **with
no hypotheses**, by the theorems below of `PWExtremals/Proofs/Unconditional.lean`; each depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean theorem | File | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11` | `Proofs/Unconditional.lean` | <<n:theorem11>> |
| Theorem 1.2 (monotonicity) | `theorem12` | `Proofs/Unconditional.lean` | <<n:theorem12>> |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13` | `Proofs/Unconditional.lean` | <<n:theorem13>> |
| Theorem 1.4 (zero expansion) | `theorem14` | `Proofs/Unconditional.lean` | <<n:theorem14>> |
| Formula (1.7), `p > 2` | `formula17` | `Proofs/Unconditional.lean` | <<n:formula17>> |

They apply the theorems of `Proofs/FinalTheorems.lean` below to the theorems `...Input_holds` of
`PWExtremals/Literature/`, which prove all 22 literature inputs without hypotheses (column
"Proved in Lean" of the table "Literature inputs"):

- nine from the Tau Ceti library (tag v4.36.0, commit
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, a Lake dependency, see `lakefile.toml`): Schwarz
  reflection, the Riemann mapping theorem, Montel's theorem, Harnack's inequality
  (`HopfLemmaInput`), the automorphisms of the half-plane (`ConformalEquivalenceInput`), the
  Hadamard partial-fraction expansion, the even Hadamard product (used by no main theorem), the
  Herglotz–Nevanlinna representation and Stieltjes inversion;
- thirteen by new proofs, partly ported from sibling formalizations: the area inequality,
  unimodular Parseval, Bernstein's inequality with the sharp constant `π`, the Cartwright–Levinson
  density for the class of the input, the reproducing formula, the Plancherel–Pólya theorem, the
  four inputs specific to the extremal problem (existence of extremals for every `p > 0`,
  uniqueness for `p ≥ 1` including `p = 1`, the multiplicity bound `mp ≤ 1` and the orthogonality
  relation (1.2), each by a short self-contained argument: NB-000a, NB-001a, NB-013a), the Poisson
  formula for `H²` of the half-plane, the bounded-imaginary-part corollary (by a Pick majorant,
  without M. Riesz's theorem) and the extended minimum principle.

The axiom audit of `verification/quality.sh` admits only `propext`, `Classical.choice` and
`Quot.sound`.

**Final theorems (from the remaining inputs).** These were the final theorems before the last
seven inputs were proved; they discharge the fifteen inputs proved first and take the other seven
as hypotheses, all now discharged in `Proofs/Unconditional.lean`.

| Result | Final theorem | File | Inputs taken as hypotheses (all proved) |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11_final` | `Proofs/FinalTheorems.lean` | <<n:theorem11_final>>: <<names:theorem11_final>> (the two [BCOS] inputs only for `0 < p < 1`) |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13_final` | `Proofs/FinalTheorems.lean` | <<n:theorem13_final>>: <<names:theorem13_final>> |
| Theorem 1.4 (zero expansion) | `theorem14_final` | `Proofs/FinalTheorems.lean` | <<n:theorem14_final>>: <<names:theorem14_final>> |
| Theorem 1.2 (monotonicity) | `theorem12_final` | `Proofs/FinalTheorems.lean` | <<n:theorem12_final>>: <<names:theorem12_final>> |
| Formula (1.7), `p > 2` | `positiveIntegral_final` | `Proofs/FinalTheorems.lean` | <<n:positiveIntegral_final>>: <<names:positiveIntegral_final>> |

**Earlier assemblies (reductions).** The final theorems apply the following theorems to the
`...Input_holds` theorems of `PWExtremals/Literature/`. These take every literature input they
use as a hypothesis; their hypothesis lists below mark them as proved.

| Result | Lean theorem | File | Status |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11_of_literature` | `Proofs/Theorem11.lean` | conditional only on literature inputs |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13_of_literature'` | `Proofs/PhaseRealBoundary.lean` | conditional only on literature inputs |
| Theorem 1.4 (zero expansion) | `theorem14_of_literature_only` | `Proofs/Theorem14.lean` | conditional only on literature inputs (the integer case via `integerCaseHerglotz` and `endpointIntegrability_of_literature`) |
| Formula (1.7), `p > 2` | `positiveIntegral_of_literature` | `Proofs/Formula17.lean` | conditional only on literature inputs (with `absolutelyMonotone_of_literature`) |
| Theorem 1.4, non-integer `2/p` | `theorem14_nonInteger_of_literature` | `Proofs/Theorem14NonInteger.lean` | conditional only on literature inputs |
| Theorem 1.2 (monotonicity) | `theorem12_of_literature_only` | `Proofs/Theorem12.lean` | conditional only on literature inputs (the three statements of §5.2–5.3 that `theorem12_of_literature'` assumes are proved: `regularizedIdentity`, `correctionInHardy`, `keyInequality`) |

**No open formalization target and no hypothesis remains.** All `...Statement`s used by the main
theorems and by formula (1.7) are proved, and so are the 22 literature inputs. Literature locators
marked "to be checked" in the input docstrings have not been confirmed against the sources; they
now only record where the classical results are stated.

**Hypotheses of the final theorems**, read from their signatures.

*Theorem 1.1*, `theorem11_final`:
<<hyps:theorem11_final>>

*Theorem 1.3*, `theorem13_final`:
<<hyps:theorem13_final>>

*Theorem 1.4*, `theorem14_final`:
<<hyps:theorem14_final>>

*Theorem 1.2*, `theorem12_final`:
<<hyps:theorem12_final>>

*Formula (1.7)*, `positiveIntegral_final`:
<<hyps:positiveIntegral_final>>

**Hypotheses of the earlier assemblies**, read from their signatures (confirmed with `#check`).
A literature input marked "proved" is discharged in the final theorems or in
`Proofs/Unconditional.lean`; a statement hypothesis marked "proved" is proved in the library.

*Theorem 1.1*, `theorem11_of_literature`:
<<hyps:theorem11_of_literature>>

*Theorem 1.3*, `theorem13_of_literature'`:
<<hyps:theorem13_of_literature'>>

*Theorem 1.4*, `theorem14_of_literature_only`:
<<hyps:theorem14_of_literature_only>>

*Formula (1.7)*, `positiveIntegral_of_literature`:
<<hyps:positiveIntegral_of_literature>>

*Theorem 1.4, reduction*, `theorem14_of_literature'`:
<<hyps:theorem14_of_literature'>>

*Theorem 1.4, non-integer case*, `theorem14_nonInteger_of_literature`:
<<hyps:theorem14_nonInteger_of_literature>>

*Theorem 1.2*, `theorem12_of_literature_only`:
<<hyps:theorem12_of_literature_only>>

*Theorem 1.2, reduction*, `theorem12_of_literature'`:
<<hyps:theorem12_of_literature'>>"""

NOTES = """## Notes on the formerly open statements and the statement hypotheses

- **Gaps of the source** among the formerly open statements (all proved now): `ContourKernelStatement` (`Positivity`, §8)
  and the uniform asymptotics `PhaseQuadrantAsymptoticStatement` (`PhaseMap`) that its planned
  proof needs; `CorrectionInHardyStatement` (`Monotonicity`, §5.2); `IntegerCaseHerglotzStatement`
  and `EndpointIntegrabilityStatement` (`ZeroExpansion`, §9). `RegularizedIdentityStatement` and
  `KeyInequalityStatement` (`Monotonicity`, §5.2–5.3) need Hardy-space theory, the Hopf lemma and
  boundary regularity. See §6 of the guides and `blueprint/NOTEBOOK.md`.
- **Possibly incomplete hypothesis lists.** `IntegerCaseHerglotzStatement` (the boundary identity
  `μ_p(s_n) = τ_n` for every `n ≥ 1` and the normalization `μ_p(z) - z → 0` are not hypotheses)
  and `CorrectionInHardyStatement` (hypothesis list of a gap of the source). If false as stated,
  every theorem assuming them is vacuous. `RegularizedIdentityStatement` lacks the hypothesis
  `Im g(x) = π x² |φ(x)|^p` (which would come from `CauchyContinuationStatement`).
- **Unused premises of frozen statements.** Some statements carry premises their proofs do not
  use (they are frozen, so the premises stay): `PhaseDomainThreeHalvesStatement` (evenness),
  `PhaseDistortionStatement` (`PeriodicImage`), `TipPreimageStatement`,
  `ArgBoundaryValuesStatement`, `PeriodicBoundaryCorrespondenceStatement` (`PeriodicImage`),
  `ExponentRegularityStatement` (`|φ_q| ≤ 1`), `BridgePositivityStatement` (`0 < p`).
- **Variants with an extra hypothesis.** `PhaseSplittingStatement`, `LaplaceRepresentationStatement`
  and `LaplaceRepresentationResonantStatement` quantify over a zero enumeration that the
  statement does not provide; they are proved through the `*_of_zeroEnumeration` variants, with
  `ZeroEnumerationExistsStatement`.
- **Theorem 1.2.** `MassDerivativeStatement` and `MonotonicityStatement` quantify over a family
  of extremal functions; its existence is `ExtremalExistenceInput p` for every `p > 0`.
  `CorrectionInHardyStatement` supplies the premise `InHardyTwo (correctionF p φ L)` of
  `RegularizedIdentityStatement`; the ledger does not follow premises inside an open statement, so
  the rows of `MonotonicityStatement` and `EntropyPositivityStatement` below list only
  `RegularizedIdentityStatement` and `KeyInequalityStatement`, while `theorem12_of_literature'`
  assumes all three open statements.
"""

# Source column of the input tables (overrides the citations found in the docstrings).
SRC = {
 'BernsteinInput': 'Bernstein inequality: Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 (locator unverified)',
 'ReproducingInput': 'reproducing formula `f = η ∗ f` of Paley–Wiener theory (Paley–Wiener–Schwartz theorem), tex line 297',
 'PlancherelPolyaInput': 'Plancherel–Pólya, Comment. Math. Helv. 10 (1937) 110–163; Levin, *Lectures on entire functions*, Lecture 20 (locator unverified)',
 'CartwrightLevinsonInput': 'Cartwright–Levinson: Levin, *Lectures on entire functions*, AMS 1996, Lecture 17 (the paper\'s [Levin, p. 129])',
 'MontelInput': 'Montel: Conway, *Functions of One Complex Variable I*, 2nd ed., Thm VII.2.9; Rudin, *Real and Complex Analysis*, 3rd ed., Thm 14.6 (reference to be checked)',
 'HopfLemmaInput': 'lower Harnack inequality: Ransford, *Potential Theory in the Complex Plane*, §1.3 (reference to be checked); Hopf lemma: Gilbarg–Trudinger, Lemma 3.4',
 'ExtendedMinimumPrincipleInput': 'Ransford, *Potential Theory in the Complex Plane*, Thm 3.6.9 (theorem number to be checked)',
 'BoundedImaginaryPartInput': 'corollary of M. Riesz / Zygmund, Garnett, *Bounded Analytic Functions*, Ch. III (not in this form in the literature; derivation in the docstring)',
 'HardyPoissonInput': 'Garnett, *Bounded Analytic Functions*, Ch. II (chapter-level reference)',
 'MultiplicityBoundInput': '[BCOS, Lemma 3.2] (corrected; proof via [BCOS, Lemma 3.1])',
 'OrthogonalityInput': '[BCOS, Lemma 3.3(a)], from the first-variation lemma [BCOS, Lemma 3.1] (the paper cites "[BCOS, Lemma 3.1]"); orthogonality relation (1.2)',
 'ExtremalExistenceInput': '[Levin–Lubinsky, J. Anal. Math. 125 (2015)]; [BCOS, §2] (locator to be checked)',
 'UniquenessOneLeInput': '[Levin–Lubinsky, J. Anal. Math. 125 (2015)] (strict convexity for `p > 1`; locator to be checked)',
 'HadamardPartialFractionInput': 'Hadamard factorization: [Levin, Ch. I, §10] or Boas, *Entire functions*, Ch. 2 (references to be checked)',
 'HerglotzRepresentationInput': 'Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, AMS 2014, §3.4, Thm. 3.20',
 'StieltjesInversionInput': 'Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, §3.4 (theorem number to be checked)',
}

# Literature inputs proved from the Tau Ceti library in `PWExtremals/Literature/`: the main Tau Ceti
# declarations used, as named in the docstrings of the `...Input_holds` theorems (`mkstatus.py`
# checks that each name occurs in the file of that theorem). The other proved inputs are in `OWN`.
TAUCETI = {
 'SchwarzReflectionInput': ['TauCeti.differentiableOn_schwarzReflection_of_symmetric'],
 'RiemannMappingInput': ['TauCeti.exists_isNormalizedRiemannMapOn'],
 'MontelInput': ['TauCeti.montel'],
 'HopfLemmaInput': ['InnerProductSpace.HarmonicOnNhd.harnack_inequality_center'],
 'ConformalEquivalenceInput': ['TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp',
                               'TauCeti.isOpen_image_of_differentiableOn_of_injOn'],
 'HadamardPartialFractionInput': ['TauCeti.OrderLE.logDeriv_eq_add_tsum',
                                  'TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div'],
 'HadamardEvenInput': ['TauCeti.hadamard_of_orderLE_one'],
 'HerglotzRepresentationInput': ['TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add'],
 'StieltjesInversionInput': ['MeasureTheory.tendsto_intervalIntegral_im_resolventTransform'],
}

# Literature inputs proved by new proofs in `PWExtremals/Literature/` (partly ported from sibling
# formalizations, as their docstrings say): the files of the proof besides the one of the
# `...Input_holds` theorem, and the method. `mkstatus.py` checks that the keys are exactly the
# proved inputs not in `TAUCETI` and that the files exist.
OWN = {
 'AreaInequalityInput': (['AreaInequalityAux'],
   "Tau Ceti's area formula `TauCeti.volume_image_eq_lintegral_enorm_deriv_sq` and "
   '`∫_𝔻 |g|² = π ∑ |b_n|²/(n + 1)`, with the measures, polar coordinates and Parseval on circles '
   'ported from the RudinDiag project (Rudin diagonal restriction)'),
 'UnimodularParsevalInput': ([],
   'Parseval on circles of radius `r < 1`, radial limit and monotone limit; the Cauchy-formula '
   'lemma `circleCoeff_eq_taylorCoeff` ported from the weighted `L¹` Dirichlet project, the '
   'termwise integration after RudinDiag'),
 'BernsteinInput': ([],
   "sharp constant `π`, from M. Riesz's interpolation formula in a truncated form "
   '(Phragmén–Lindelöf, Cauchy estimate, `∑ 1/(2j+1)² = π²/8`)'),
 'CartwrightLevinsonInput': (['CartwrightLevinsonBounded', 'CartwrightLevinsonPick',
                              'CartwrightLevinsonPoisson', 'CartwrightLevinsonCount'],
   'for the class of the input (real zeros): boundedness on `ℝ`, a Pick function '
   '(`herglotzRepresentationInput_holds`), Poisson sums over the zeros '
   '(`hadamardPartialFractionInput_holds`) and an elementary Tauberian count (NB-012a); the '
   'general Cartwright–Levinson theorem is not formalized'),
 'ReproducingInput': (['ReproducingGauss'],
   'kernel `η = 𝓕⁻¹ψ`, Gaussian regularization and Fourier inversion, with the Gaussian '
   'contour-shift bound ported from the Fourier frames project `MR1923965`; boundedness on `ℝ` '
   'from `plancherelPolyaInput_holds`'),
 'PlancherelPolyaInput': (['PlancherelPolyaAux'],
   'window integrals and two Phragmén–Lindelöf steps (Plancherel–Pólya 1937), with the '
   "sub-mean-value inequality from Tau Ceti's Jensen formula and maximum principle; assumed by no "
   'main theorem, used by `reproducingInput_holds`'),
 'ExtremalExistenceInput': ([],
   'minimizing sequence, a uniform bound on `ℝ` from the Plancherel–Pólya lemmas, '
   'Phragmén–Lindelöf, Montel (`montelInput_holds`) and Fatou; witness `sinc(πz/k)^k`, `kp > 1`'),
 'UniquenessOneLeInput': ([],
   'for every `p ≥ 1`, including `p = 1`: convex combinations of extremals are extremal and their '
   'zeros are common zeros, so `ψ/φ` omits `(-∞, 0]` and Liouville makes it constant (NB-000a); '
   'no strict convexity, no Levin–Lubinsky'),
 'MultiplicityBoundInput': ([],
   'direct competitor `(1 - s²z²/(z - t)²)φ`: loss `O(s^{mp+1})` near the zero against a gain of '
   'order `s²` near the origin (NB-013a); no first-variation lemma'),
 'OrthogonalityInput': ([],
   'first variation `φ(z)(1 + εz/(z - τ))`, `ε` real, with dominated convergence and '
   '`|(|1+εr|^p - 1)/ε| ≤ |1+r|^p + |1-r|^p + |r|`, for every `p > 0` (NB-001a)'),
 'HardyPoissonInput': (['HardyPoissonAux'],
   'Poisson formula for bounded holomorphic functions (Cauchy on rectangles), applied on '
   'horizontal slices, a Fatou bound and the limit by truncation and dominated convergence; '
   'guided by the Tau Ceti HEAD proof, one lemma copied from it (commit `ba0390d8`)'),
 'BoundedImaginaryPartInput': ([],
   'Pick majorant `i(G² + 2M²)` and the Poisson inequality for Pick functions from the Herglotz '
   'representation and Stieltjes inversion; no M. Riesz theorem'),
 'ExtendedMinimumPrincipleInput': ([],
   "minimum principle at the frontier and at infinity (Tau Ceti's strong minimum principle on "
   'discs) plus logarithmic barriers at the exceptional points'),
}

# Paper column overrides (where the docstring cites another paper's numbering).
PAPER = {
 'RealZerosStatement': 'Lemma 2.3 (first part); [BCOS, Lemma 3.2]',
 'UpperGrowthStatement': 'proofs of Lemma 5.2 (tex line 805) and Lemma 5.1 (tex line 759)',
}

# Manual difficulty (S/M/L/XL) and plan notes, condensed from §5 of the module guides.
D = {
# Amplitudes
'AmplitudeIdentityStatement': ('M', 'interior derivation from (4.3) `LogFormulaStatement`, (6.2) `UpsilonEqOnStatement` + `LogSinPiStatement` and `PhaseMapHolomorphicStatement` (guide §4.1)'),
'AmplitudeRepresentationStatement': ('M', 'from `AmplitudeIdentityStatement`, Lemma 6.3 and the Laplace kernel'),
'RealAmplitudeStatement': ('M', "from `AmplitudeRepresentationStatement` and the reality of the kernel; `ϱ_p'(x) = 1 + 𝓛B₁(x) ∈ (1/2, 3/2)` for large `x`. Gives `EnvelopeBound` (`envelopeBound_of_realAmplitude`)"),
'AmplitudeLaplaceStatement': ('L', 'Gamma integral with complex rate, Laplace convolution theorem, series bookkeeping'),
'AmpTRegularStatement': ('L', 'holomorphy of the convolution series; bounds (7.8) (proved)'),
'AmpTEntireStatement': ('M', 'reuse of the regularity proof on all of `ℂ`'),
# BetaIntegral
'BetaIntegrableStatement': ('M', 'continuity and tail bound'),
'BetaComparisonStatement': ('S', 'given `BetaIntegrableStatement`'),
'BetaTwoFormulaStatement': ('L', 'two substitutions and Tonelli on a triangle'),
'BetaTwoDiffStatement': ('M', 'cpow/rpow bookkeeping'),
'RealBetaStrictAntiStatement': ('M', 'integrability of the Beta integrands'),
'RealBetaGammaStatement': ('M', 'cpow/rpow bookkeeping'),
'BetaTwoSecStatement': ('M', 'secondary: only the sign is used'),
'BetaNegStatement': ('S', 'one line from the statements above (`betaI_neg_of`)'),
# BoundarySurjectivity
'BoundarySurjectivityStatement': ('L', 'from `RiemannMappingInput`, `UnimodularParsevalInput`, `AreaInequalityInput` and `coeff_eq_zero_of_hasSum`; about 450–600 lines (review C)'),
# CauchyTransform
'CauchyDerivStatement': ('M', 'differentiation under the integral sign'),
'CauchyGrowthStatement': ('M', 'from `CauchyGrowthExplicitStatement` and `TailBound`'),
'CauchyGrowthExplicitStatement': ('M', 'splitting of the integral (Lemma 3.3)'),
'CauchyNearZeroStatement': ('M', 'from `SegmentContinuationStatement`'),
'SegmentContinuationStatement': ('L', 'Plemelj continuation of Cauchy integrals; about 300 lines'),
'CauchyContinuationStatement': ('M', 'from `SegmentContinuationStatement`'),
'OrthogonalityIntegrableStatement': ('M', 'local integrability at the zeros'),
# ConformalImage
'BoundaryLimitStatement': ('M', 'hypothesis of Lemma 3.7 for `Ψ_p`; from `BoundaryArcStatement` and `FrontierImageDomainStatement`'),
'FrontierClusterStatement': ('M', 'from `BoundaryArcStatement` and `FrontierImageDomainStatement`'),
'BoundaryArcStatement': ('M', 'assembly of `PowerIdentity` boundary statements (`BoundaryCurveStatement`, Lemma 3.5) through `boundaryArc_eq`; the corner limits for `p < 1` are `ZeroCornerLimitStatement` (`PowerIdentity`), translated by `ZeroCornerLimitStatement.tendsto_shiftedMap`'),
# CorrectionLimit
'UpperGrowthStatement': ('M', 'Phragmén–Lindelöf: `PhragmenLindelof.right_half_plane_of_bounded_on_real` applied to `f(±iu) e^{-(π+ε)u}`; replaces the former input `ExpTypeBoundInput` (review D, R8)'),
'ImaginaryAxisLogStatement': ('L', 'steps C3–C8 of the guide, from `HerglotzRepresentationInput`'),
'CorrectionLimitComplexStatement': ('S', 'given `ImaginaryAxisLogStatement` and C1, C2, C9'),
'CorrectionLimitStatement': ('S', 'imaginary part of the complex form'),
# DifferentialEquation
'LinearZeroCountStatement': ('—', 'hypothesis predicate; supplied by `LinearZeroCountOfDensityStatement`'),
'LinearZeroCountOfDensityStatement': ('S', 'bridge from (2.7); plan in the guide §5'),
'IntegrationByPartsStatement': ('L', 'local absolute continuity of `|φ|^p` at the zeros, given `HadamardPartialFractionInput`'),
'PartialFractionSummabilityStatement': ('L', 'dyadic summation'),
'ZeroTermIdentityStatement': ('M', 'two uses of (1.2) (`OrthogonalityInput`)'),
'DifferentialEquationStatement': ('M', 'assembly of the three statements above'),
# FourierContinuation
'ExactCosineStatement': ('L', 'contour shift, Phragmén–Lindelöf and Liouville, given `Amplitudes`'),
'FourierFormulaStatement': ('—', 'conclusion of the proved `fourierFormula_of_exactCosine`'),
'RemainderVanishesStatement': ('M', 'Laplace injectivity (`laplace_eq_zero`, from Fourier inversion); needs `α_p ≠ 0`, i.e. `0 < 𝓜_p` and `0 < ℓ_p`'),
'ReflectionStatement': ('M', 'identity theorem on the strip'),
'AnalyticityStatement': ('M', 'assembly, given the statements above and the kernel data of `PhaseMap`'),
# ImageDomain
'FrontierImageDomainStatement': ('M', 'elementary geometry of the pockets, about 120 lines'),
# LocalCauchy
'LocalConstLargePosStatement': ('M', 'with `VerticalLimitStatement`'),
'LocalIntegralAStatement': ('M', 'a Mellin transform not in Mathlib (Beta/Gamma are)'),
'LocalJSmallStatement': ('L', 'homogeneity argument; the `q = 0` case is moderate'),
'LocalJOneStatement': ('M', 'logarithmic case'),
'LocalJDivisionStatement': ('S', 'division of the integrand'),
'VerticalLimitStatement': ('M', '(1.2) at `τ` and dominated convergence'),
'LocalZeroLimitStatement': ('S', 'from each of the three expansions'),
'LocalExpansionSmallStatement': ('L', 'bookkeeping of holomorphic remainders'),
'LocalExpansionOneStatement': ('L', 'bookkeeping of holomorphic remainders'),
'LocalExpansionLargeStatement': ('L', 'bookkeeping of holomorphic remainders'),
'CauchyBoundaryContinuityStatement': ('M', 'from the expansions and `CauchyContinuationStatement`'),
# LocalMaximal
'PeetreStatement': ('S', 'one line from `peetre_of_bounded` and `PeetreBoundedStatement`'),
'PeetreBoundedStatement': ('M', 'Schwartz decay API, conditional on `ReproducingInput`'),
'PeetreBootstrapStatement': ('—', ''),
'PeetreHolderStatement': ('M', 'Hölder in Mathlib form'),
'LocalBoundStatement': ('S', 'from `localBound_of`, `peetreBounded` (`ReproducingInput`) and `TailEstimate.tailBound` (`BernsteinInput`); needs an import of `TailEstimate` or a later home; S only after `peetreBounded` (review A, RC5)'),
'LocalHolderStatement': ('M', 'from `LocalBound` only'),
# MassDerivative
'MassDerivativeStatement': ('S', 'assembly with `massDerivative_of_exponentRegularity`'),
'ExtremalContinuityStatement': ('—', 'predicate on the family `φ`; supplied by `ExtremalContinuityOfInputsStatement`'),
'LebesgueRangeStatement': ('—', 'predicate on `(p, φ)`; supplied by `LebesgueRangeOfTailStatement`'),
'ExponentRegularityStatement': ('L', 'uniform tails, dominated convergence; about 400 lines'),
# Monotonicity
'MonotonicityStatement': ('—', ''),
'EntropyPositivityStatement': ('S', 'assembly of the chain of §5.2–5.3; integrability from `MassDerivativeStatement`'),
'RegularizedIdentityStatement': ('XL', 'conditional on `HardyPoissonInput` and `F ∈ H²`; about 600 lines'),
'CorrectionInHardyStatement': ('XL', 'gap of the source; hypothesis list open'),
'KeyInequalityStatement': ('XL', 'Hopf lemma, extended minimum principle and boundary regularity; about 800 lines. `ArgBoundaryValues` from `ArgBoundaryValuesStatement`, `HasBoundaryCorrespondence` from `ShiftedMapBoundaryCorrespondenceStatement`'),
'IntervalPositivityStatement': ('L', 'substitution `θ = arg g`; about 400 lines'),
'BridgePositivityStatement': ('M', 'about 250 lines'),
# PeriodicMap
'PeriodizationStatement': ('L', 'periodization of `H_p` (P3), about 150 lines'),
'PeriodicHDifferentiableStatement': ('M', 'differentiation under the integral sign (P2)'),
'PeriodicHImPosStatement': ('M', 'as for `G_p` (P1)'),
'PeriodicHPeriodicStatement': ('S', 'from the periodization (P4)'),
'PeriodicHReflectStatement': ('M', 'substitution `x ↦ -x` (P5)'),
'PeriodicODEStatement': ('M', 'about 120 lines (P6)'),
'PeriodicHAsymptoticStatement': ('M', 'Fourier expansion of the periodization (P15)'),
'LogSinPiStatement': ('S', 'P7'),
'UpsilonExistsStatement': ('S', 'given P1–P7 (P8)'),
'UpsilonEqOnStatement': ('S', '`UpsilonExistsStatement` and `IsPeriodicPrimitive.eqOn` (P8)'),
'PeriodicPowerIdentityStatement': ('S', 'P10'),
'UpsilonInjOnStatement': ('S', '`IsPeriodicPrimitive.injOn` of `Univalence` (P11)'),
'UpsilonQuasiPeriodicStatement': ('S', 'P12'),
'UpsilonImHalfLineStatement': ('S', 'P13'),
'UpsilonImAxisStatement': ('S', 'P13'),
'UpsilonMonotoneStatement': ('M', 'P14'),
'UpsilonAsymptoticStatement': ('M', 'P15'),
'PeriodicBoundaryArcStatement': ('L', 'contour deformation and local analysis at the integers (P16)'),
'PeriodicBoundaryFrontierStatement': ('M', 'from P16 and the geometry of `ImageDomain` (P17)'),
'PeriodicMapsToStatement': ('L', 'gap of the source; P16 and a local inverse (P18)'),
'PeriodicImageStatement': ('S', 'Lemma 3.7 with P11, P17, P18 (P19)'),
# PhaseMap
'PhaseDomainThreeHalvesStatement': ('M', 'monotonicity of `Im Ψ_p` on horizontal lines (Q3)'),
'PhaseDomainQuadrantStatement': ('L', 'boundary correspondence for `Ψ_p` (Q4)'),
'PhaseDistortionStatement': ('M', 'given `PeriodicMap` P12–P15 (Q5)'),
'PhaseRealBoundaryStatement': ('L', 'boundary correspondence for `Υ_p⁻¹`, `PeriodicBoundaryArcStatement`, Lemma 3.5 (Q6(a))'),
'PhaseSplittingStatement': ('L', '`SchwarzReflectionInput` twice, boundary correspondence, Laurent series (Q6)'),
'LaplaceCosineStatement': ('—', ''),
'BorelLaplaceStatement': ('M', 'Q7'),
'OddLaurentStatement': ('M', 'Laurent expansion on annuli via circle integrals (Q7)'),
'OddBorelStatement': ('M', 'Q7'),
'CosineTransformStatement': ('M', 'Q7'),
'LaplaceFromSplittingStatement': ('M', 'the three statements above (Q7)'),
'LaplaceRepresentationStatement': ('S', 'given Q1–Q7 (Q8)'),
'PhaseContinuationStatement': ('S', 'given Q1–Q7 (Q8)'),
'PhaseAxisResonantStatement': ('S', 'given P12–P14 (Q9)'),
'LaplaceRepresentationResonantStatement': ('S', 'given Q8, Q9; the interface follows by `LaplaceEntire.laplaceRepresentation` (proved)'),
# Positivity
'ImagAxisPhaseStatement': ('—', 'interface predicate (4.4); supplied by `imagAxisPhase_of_even` (`Uniqueness`)'),
'ContourKernelStatement': ('L', '**gap in §8**: not proved correctly in the source; plan in the guide §4.4, which needs `PhaseQuadrantAsymptoticStatement` (also a gap)'),
'PhaseStripStatement': ('—', 'conclusion of the proved `phaseStrip`'),
'ContourIdentityStatement': ('L', 'Cauchy on rectangles and three limits'),
'PositiveIntegralStatement': ('M', 'given `IsContourKernel` and the data of §3'),
'AbsolutelyMonotoneStatement': ('M', 'differentiation under the integral sign'),
# PowerIdentity
'UpperHalfPlanePrimitiveStatement': ('M', 'exhaustion of `ℍ` by discs (`DifferentiableOn.isExactOn_ball`)'),
'NormalizedPrimitiveExistsStatement': ('M', 'from `UpperHalfPlanePrimitiveStatement` and `CauchyNearZeroStatement`'),
'NormalizedPrimitiveBigOStatement': ('M', 'from `CauchyNearZeroStatement`'),
'LogBranchExistsStatement': ('M', 'real zeros and `φ(0) = 1`'),
'LogFormulaStatement': ('M', 'branch bookkeeping, given the ODE'),
'PrimitiveContinuationStatement': ('M', 'from `CauchyContinuationStatement`'),
'BoundaryRelationStatement': ('M', '`Im G_p(x + i0) = π x² |φ(x)|^p`'),
'AroundZeroStatement': ('M', 'from `CauchyNearZeroStatement`'),
'PositiveIntervalStatement': ('L', 'jump of `Im L` at the zeros, induction'),
'NegativeIntervalStatement': ('L', 'jump of `Im L` at the zeros, induction'),
'ZeroArgLimitStatement': ('L', 'from the local expansions of `LocalCauchy`'),
'ZeroImWLimitStatement': ('L', 'from the local expansions of `LocalCauchy`'),
'BoundaryCurveStatement': ('L', 'from the interval statements and Lemma 3.5'),
# SimpleZeros
'RealZerosStatement': ('M', 'identity theorem and a strict integral inequality'),
'ZeroOrderStatement': ('—', ''),
'ZeroSplitAdmissibleStatement': ('M', 'integrability glue'),
'ZeroSplitDecreaseStatement': ('L', 'dominated convergence, two cases; needs `BetaNegStatement`'),
'SimpleZerosStatement': ('S', '`simpleZeros_of` (proved) from the statements and input it takes'),
'ZeroDensityStatement': ('S', '`zeroDensity_of` (proved) from `CartwrightLevinsonInput`'),
# TailEstimate
'LocalMassStatement': ('—', ''), 'ThresholdStatement': ('—', ''), 'TailEstimateStatement': ('—', ''),
'TailEstimateUniformStatement': ('—', ''),
# Uniqueness
'BoundaryExtensionStatement': ('M', 'for `0 < p < 1`, from Lemma 3.4 and (3.6) (zeros go to corners)'),
'ConformalDataStatement': ('M', "assembled from Group B's statements, `conformalImage_of_boundary`, and `boundaryExtension_of_boundaryArc` applied to `BoundaryArcStatement` and `ZeroLimitExistsStatement` (review C, R2)"),
'PairedProductStatement': ('—', 'conclusion of the proved `pairedProduct_of_hadamard`'),
'CauchyGExpansionStatement': ('M', 'continuation of Lemma 3.3 and evenness'),
'FirstQuadrantStatement': ('—', 'conclusion of the proved `firstQuadrant_of_conformalImage`'),
# ZeroExpansion
'ZeroExpansionStatement': ('M', 'assembly from the statements below and the data of `PhaseMap`'),
'IntegerCaseHerglotzStatement': ('XL', 'derived statement, not a literature input: the integer case of Theorem 1.4 is conditional on it. Hypothesis list still open: `μ_p(s_n) = τ_n` for every `n ≥ 1` and `μ_p(z) - z → 0` are not listed (review F, RC4)'),
'EndpointIntegrabilityStatement': ('XL', 'gap of the source; needs a local boundary analysis'),
'HerglotzExpansionStatement': ('M', 'about 150 lines'),
'HerglotzRadiusStatement': ('M', 'about 250 lines'),
'LaplaceExpansionStatement': ('L', 'Watson lemma and reversion; about 500 lines'),
'LaplaceRadiusStatement': ('L', 'about 300 lines'),
'PhaseNotAnalyticStatement': ('L', 'symmetry argument; about 400 lines'),
'ZeroEnumerationExistsStatement': ('M', '`zeroEnumerationExists_of` from `ZeroDensityStatement` and the identity theorem (enumeration of a discrete subset of `ℝ`; review A, RC1)'),
'ZeroSplitMemStatement': ('M', 'integrability glue (`zeroSplitMem`); the admissible form follows by `zeroSplitAdmissible_of_mem`'),
'ZeroLimitExistsStatement': ('M', "from `LocalExpansionSmallStatement` (Lemma 3.2, (3.6)): `W_p'` is integrable near a zero for `p < 1`"),
'ZeroCornerLimitStatement': ('M', 'from `ZeroLimitExistsStatement`, `ZeroImWLimitStatement`, `BoundaryRelationStatement` and `ZeroArgLimitStatement` (review B, R1)'),
'ShiftedMapBoundaryCorrespondenceStatement': ('XL', 'Carathéodory-type boundary correspondence for `Ψ_p` (prime ends; guide §4); no detailed proof route yet. Unsupplied hypothesis of the chains of Theorems 1.2 and 1.4'),
'PeriodicBoundaryCorrespondenceStatement': ('XL', 'Carathéodory-type boundary correspondence for `Υ_p` (arcs and corners of `∂Σ_p`); no detailed proof route yet. Unsupplied hypothesis of `IntegerCaseHerglotzStatement`'),
'PhaseMapHolomorphicStatement': ('M', 'openness is `isOpen_phaseDomain` (proved); holomorphy from the inverse function theorem for the univalent `Υ_p` (review E, RC2)'),
'TipPreimageStatement': ('S', '`BoundaryArcStatement` with `n = 0`, `θ = π/2`, since `arcPoint p 0 (π/2) = -iπ/2` (review D, R6)'),
'PhaseQuadrantAsymptoticStatement': ('L', '**gap of the source** (used in §8, stated nowhere in §6): (6.5)–(6.6) on `{Re z ≥ 0, |z| > a_p}`, Cauchy integral of the real-analytic, exponentially decaying `ω` (review E, RC8)'),
'ExtremalContinuityOfInputsStatement': ('L', 'Montel, Fatou, uniqueness; about 300 lines (review F, RC9)'),
'LebesgueRangeOfTailStatement': ('M', 'dyadic Hölder from `TailBound` and `‖φ‖ ≤ 1`; about 200 lines (review F, RC9)'),
'ArgBoundaryValuesStatement': ('M', 'frontier points with `Im w < 0` are arc points or corners over `x > 0` (`FrontierImageDomainStatement`), then boundary correspondence; uses the uniqueness of zero enumerations (review F, RC2)'),
}

# Hypothesis predicates whose supply is a statement (or a theorem) rather than a theorem with that
# predicate as conclusion; merged with the notes "supplied by `X`" of `D`.
SUPPLIERS = {
 'IsLogBranch': 'LogBranchExistsStatement',
 'LogAxisGrowth': 'ImaginaryAxisLogStatement',
 'RegularizedIdentity': 'RegularizedIdentityStatement',
 'KeyInequality': 'KeyInequalityStatement',
 'IsContourKernel': 'ContourKernelStatement',
}

# Prop-valued bundles expanded into their fields when they occur among the hypotheses.
EXPAND = {'LiteratureInputs', 'SectionThree'}

# Prop-valued predicates on the data of a theorem (chosen objects), never listed as hypotheses.
DATA_PREDICATES = {'IsExtremal', 'IsNormalizedPrimitive', 'IsPeriodicPrimitive', 'ZeroEnumeration',
                   'IsLaplaceKernel', 'IsSegmentStar', 'HasExpTypeLE'}

# Extra text for the generated "Implementation status" paragraph of the guides.
GUIDE_NOTES = {
 'Amplitudes': 'The hypothesis `0 < p` of the planned signatures of `amplitudeRepresentation` and `realAmplitude` was unused and has been dropped.',
 'CauchyTransform': 'The hypothesis `0 < p` of the planned signatures of `cauchyContinuation` and `cauchyNearZero` was unused and has been dropped.',
 'DifferentialEquation': 'The hypothesis `RealSimpleZeros φ` of the planned signature of `partialFractionSummability` was unused and has been dropped.',
 'LocalCauchy': 'The hypothesis `0 < r` of the planned signature of `localJDivision` was unused and has been dropped (`r` is now explicit).',
 'PowerIdentity': 'Unused hypotheses of the planned signatures have been dropped: `CauchyDerivStatement` from `logFormula`; `0 < p` and `IsExtremal p φ` from `primitiveContinuation`; `0 < p` from `positiveInterval` and `negativeInterval`; `RealSimpleZeros φ` from `boundaryRelation`; the reality of `φ` on `ℝ` from `zeroArgLimit`.',
 'SimpleZeros': 'The hypothesis `0 < p` of the planned signature of `zeroEnumerationExists_of` was unused and has been dropped.',
 'Monotonicity': '`CorrectionInHardyStatement` supplies the premise `InHardyTwo (correctionF p φ L)` of `RegularizedIdentityStatement`. Theorem 1.2 (`theorem12_of_literature\'`, `Proofs/PhaseRealBoundary.lean`) assumes the three open statements for every `p > 0`, besides literature inputs.',
 'ZeroExpansion': 'Theorem 1.4 (`theorem14_of_literature\'`, `Proofs/PhaseRealBoundary.lean`) assumes the two open statements only for `2/p ∈ ℕ`, besides literature inputs.',
 'Positivity': 'Formula (1.7) (`PositiveIntegralStatement`) is not part of `Theorem13`; it is conditional on the open `ContourKernelStatement`, a gap of §8.',
 'PhaseMap': '`PhaseQuadrantAsymptoticStatement` is used by no theorem; it is the input of the planned proof of `ContourKernelStatement` (`Positivity`). Lemma 6.3 is `phaseDomainQuadrant` (`Proofs/PhaseQuadrant.lean`), the real boundary values of `ϱ_p` are `phaseRealBoundary_of_inputs` (`Proofs/PhaseRealBoundary.lean`).',
}
