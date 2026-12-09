"""Data for `mkstatus.py`: header text, source overrides and manual plan notes."""

HEADER = """# Implementation ledger

This file records, for every module of `PWExtremals/`, what is proved and what remains. The
declaration lists are generated mechanically from the Lean files by `python3 scripts/mkstatus.py`
(scaffold of 9 December 2026, after the independent reviews of groups A–F in `reviews/`;
`lake build` clean, no `sorry`, no `axiom`); the difficulty and plan columns are condensed from
§5 ("Implementation plan") of the module guides in `blueprint/modules/` and are kept in
`scripts/status_data.py`.

## Conventions

Every public declaration of a module is of one of the following kinds.

- **(i) Proved theorem** (`theorem`/`lemma`). "Conditional on" lists the named `...Input`,
  `...Statement` and interface propositions among its hypotheses; a theorem with no such
  hypothesis is unconditional. Hypotheses that are ordinary data or facts (`0 < p`,
  `IsExtremal p φ`, ...) are not listed.
- **(ii) `...Statement`**: a `Prop` stating a result of the paper (or a step of its proof) that is
  to be proved in the implementation phase. *Status* is `proved: ...` when a theorem of the
  scaffold already concludes it (from the propositions in parentheses), `predicate` when the
  statement is a hypothesis predicate supplied elsewhere rather than a result, and `planned`
  otherwise. *Diff.* estimates the implementation effort once its inputs are available:
  **S** a few dozen lines or an assembly of existing results; **M** up to about 250 lines with
  existing Mathlib; **L** several hundred lines, or delicate analysis (contour shifts, boundary
  behaviour, dominated convergence with uniformity); **XL** large missing theory (Hardy spaces,
  boundary regularity of conformal maps) or a gap of the source whose hypothesis list is still
  open. *Uses* lists the named propositions occurring in the statement itself, followed by the
  plan of the guide.
- **(iii) `...Input`**: an external result (from the literature or classical theory missing from
  Mathlib), never assumed globally: theorems and statements that need it take it as an explicit
  hypothesis. *Used by* lists the other modules whose Lean file or guide mentions it. Locators
  marked "to be checked" or "unverified" have not been confirmed against the book.

Other definitions are listed at the end of each module section; `Prop`-valued ones that are
neither statements nor inputs (predicates such as `IsExtremal`, interface propositions,
hypothesis packages) are listed separately.

{totals}
"""

NOTES = """## Gaps, conditional results and unsupplied hypotheses

- **Gaps of the source** (statements the source uses without a correct proof):
  `ContourKernelStatement` (`Positivity`, §8) and the uniform asymptotics it needs,
  `PhaseQuadrantAsymptoticStatement` (`PhaseMap`); `CorrectionInHardyStatement`
  (`Monotonicity`, §5.2); `IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement`
  (`ZeroExpansion`, §9); `PeriodicMapsToStatement` (`PeriodicMap`, §6.1). See the guides, §6.
- **Boundary correspondence (unsupplied hypothesis).** The interface `HasBoundaryCorrespondence`
  is a hypothesis of `KeyInequalityStatement`, `ArgBoundaryValuesStatement` (Theorem 1.2) and
  `IntegerCaseHerglotzStatement` (Theorem 1.4). Its suppliers are the planned Carathéodory-type
  statements `ShiftedMapBoundaryCorrespondenceStatement` (`ConformalImage`, for `Ψ_p`) and
  `PeriodicBoundaryCorrespondenceStatement` (`PeriodicMap`, for `Υ_p`); no detailed proof route
  (prime ends) is planned yet.
- **Theorem 1.4, integer case `2/p ∈ ℤ`.** Conditional on `IntegerCaseHerglotzStatement`, a
  derived statement (not a literature input) whose hypotheses list the Herglotz representation,
  Schwarz reflection, Stieltjes inversion (`StieltjesInversionInput`), the boundary arcs of
  `Υ_p` and both boundary correspondences. The list is still open: the boundary identity
  `μ_p(s_n) = τ_n` for every `n ≥ 1` and the normalization `μ_p(z) - z → 0` are not hypotheses
  yet. The closed disc also needs `EndpointIntegrabilityStatement`.
- **Theorem 1.2.** `MassDerivativeStatement` and `MonotonicityStatement` quantify over a family
  of extremal functions; its existence is `ExtremalExistenceInput p` for every `p > 0`
  (`Uniqueness`).
- **Suppliers settled by the reviews.** `EnvelopeBound` by `envelopeBound_of_realAmplitude`
  (`Amplitudes`, from `RealAmplitudeStatement`); `ArgBoundaryValues` by
  `ArgBoundaryValuesStatement` (`Monotonicity`); the holomorphy of `ϱ_p` on `Ω_p` by
  `PhaseMapHolomorphicStatement` and the point `a_p` by `TipPreimageStatement` (`PhaseMap`); (4.4)
  by `imagAxisPhase_of_even` (`Uniqueness`); `Tendsto τ atTop atTop` by
  `ZeroEnumeration.tendsto_atTop` (`SimpleZeros`); the existence of zero enumerations by
  `ZeroEnumerationExistsStatement` (`SimpleZeros`).
- **Inputs removed by the reviews.** `ExpTypeBoundInput` (`MassDerivative`) is the provable
  Phragmén–Lindelöf bound `UpperGrowthStatement` (`CorrectionLimit`).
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
