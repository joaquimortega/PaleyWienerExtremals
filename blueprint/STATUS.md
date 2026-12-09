# Implementation ledger

This file records, for every module of `PWExtremals/`, what is proved and what remains. The
declaration lists are generated mechanically from the Lean files (consolidated scaffold of
9 December 2026; `lake build` clean, no `sorry`, no `axiom`); the difficulty and plan columns are
condensed from §5 ("Implementation plan") of the module guides in `blueprint/modules/`.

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
  hypothesis. *Used by* lists the other modules whose Lean file or guide mentions it.

Other definitions are listed at the end of each module section; `Prop`-valued ones that are
neither statements nor inputs (predicates such as `IsExtremal`, interface propositions,
hypothesis packages) are listed separately. Totals: 238 proved theorems, 147 statements
(129 planned), 22 inputs, 120 other definitions.

Statements of particular note: `ContourKernelStatement` (`Positivity`) is a gap of §8 that the
source does not prove correctly; `CorrectionInHardyStatement` (`Monotonicity`),
`IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement` (`ZeroExpansion`) and
`PeriodicMapsToStatement` (`PeriodicMap`) also correspond to gaps of the source (see the guides,
§6).

## Summary

| Module | Group | Proved (i) | Statements (ii) | of which planned | Inputs (iii) |
| --- | --- | --- | --- | --- | --- |
| [Basic](#basic-shared) | shared | 7 | 0 | 0 | 0 |
| [Objects](#objects-shared) | shared | 4 | 0 | 0 | 0 |
| [Inputs](#inputs-shared) | shared | 0 | 0 | 0 | 2 |
| [Interfaces](#interfaces-shared) | shared | 0 | 0 | 0 | 0 |
| [Competitors](#competitors-group-a) | A | 40 | 0 | 0 | 0 |
| [TailEstimate](#tailestimate-group-a) | A | 13 | 4 | 0 | 1 |
| [LocalMaximal](#localmaximal-group-a) | A | 6 | 6 | 4 | 2 |
| [BetaIntegral](#betaintegral-group-a) | A | 2 | 8 | 7 | 0 |
| [SimpleZeros](#simplezeros-group-a) | A | 8 | 6 | 3 | 2 |
| [CauchyTransform](#cauchytransform-group-b) | B | 12 | 7 | 7 | 1 |
| [DifferentialEquation](#differentialequation-group-b) | B | 5 | 6 | 5 | 1 |
| [LocalCauchy](#localcauchy-group-b) | B | 3 | 11 | 11 | 0 |
| [Univalence](#univalence-group-b) | B | 5 | 0 | 0 | 0 |
| [PowerIdentity](#poweridentity-group-b) | B | 2 | 13 | 13 | 0 |
| [ImageDomain](#imagedomain-group-c) | C | 52 | 1 | 1 | 0 |
| [BoundarySurjectivity](#boundarysurjectivity-group-c) | C | 2 | 1 | 1 | 3 |
| [ConformalImage](#conformalimage-group-c) | C | 4 | 3 | 3 | 0 |
| [Uniqueness](#uniqueness-group-c) | C | 18 | 5 | 3 | 4 |
| [PeriodicMap](#periodicmap-group-d) | D | 3 | 21 | 21 | 0 |
| [CorrectionLimit](#correctionlimit-group-d) | D | 0 | 4 | 4 | 0 |
| [PhaseMap](#phasemap-group-d) | D | 2 | 15 | 14 | 0 |
| [Amplitudes](#amplitudes-group-e) | E | 21 | 6 | 6 | 0 |
| [FourierContinuation](#fouriercontinuation-group-e) | E | 2 | 5 | 4 | 0 |
| [Positivity](#positivity-group-e) | E | 6 | 6 | 4 | 0 |
| [ZeroExpansion](#zeroexpansion-group-f) | F | 7 | 8 | 8 | 0 |
| [MassDerivative](#massderivative-group-f) | F | 8 | 4 | 4 | 2 |
| [Monotonicity](#monotonicity-group-f) | F | 6 | 7 | 6 | 4 |

## `Basic` (shared)

Imports: `Mathlib`. 7 proved, 0 statements, 0 inputs, 10 other definitions.

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `isOpen_upperHalfPlane` | — |
| `convex_upperHalfPlane` | — |
| `isPreconnected_upperHalfPlane` | — |
| `ofReal_mul_I_mem_upperHalfPlane` | — |
| `nhdsWithin_upperHalfPlane_neBot` | — |
| `nhdsWithin_upperHalfPlane_zero_neBot` | — |
| `tendsto_ofReal_mul_I_nhdsWithin` | — |

Predicates (`Prop`-valued, neither statement nor input): `HasExpTypeLE`, `IsExtremal`, `ZeroEnumeration`.

Definitions: `upperHalfPlane`, `lpMass`, `PW`, `Admissible`, `extremalValue`, `zeroSet`, `referenceZero`.

## `Objects` (shared)

Imports: `Basic`. 4 proved, 0 statements, 0 inputs, 12 other definitions.

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `shiftedMap_im` | — |
| `injOn_shiftedMap` | — |
| `IsNormalizedPrimitive.differentiableOn_shiftedMap` | — |
| `boundaryValue_eq_of_tendsto` | — |

Predicates (`Prop`-valued, neither statement nor input): `IsNormalizedPrimitive`, `IsPeriodicPrimitive`.

Definitions: `cauchyG`, `periodicH`, `ellP`, `shiftedMap`, `boundaryValue`, `boundaryArg`, `pocketPlus`, `pocketMinus`, `imageDomain`, `periodicDomain`.

## `Inputs` (shared)

Imports: `Basic`. 0 proved, 0 statements, 2 inputs, 0 other definitions.

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `HerglotzRepresentationInput` | Teschl, *Mathematical Methods in Quantum Mechanics*, Thm. 3.20 | `CorrectionLimit`, `ZeroExpansion` |
| `SchwarzReflectionInput` | Ahlfors, *Complex Analysis*, §4.6.5 | `PhaseMap` |

## `Interfaces` (shared)

Imports: `Objects`, `Inputs`. 0 proved, 0 statements, 0 inputs, 13 other definitions.

Predicates (`Prop`-valued, neither statement nor input): `TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`, `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `LogAxisGrowth`, `EnvelopeBound`.

## `Competitors` (group A)

Imports: `Interfaces`. 40 proved, 0 statements, 0 inputs, 3 other definitions. Guide: [modules/Competitors.md](modules/Competitors.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `HasExpTypeLE.const_nonneg` | — |
| `HasExpTypeLE.mono` | — |
| `HasExpTypeLE.const` | — |
| `HasExpTypeLE.id` | — |
| `HasExpTypeLE.mul` | — |
| `HasExpTypeLE.add` | — |
| `HasExpTypeLE.const_mul` | — |
| `HasExpTypeLE.comp_mul` | — |
| `HasExpTypeLE.comp_add` | — |
| `HasExpTypeLE.comp_neg` | — |
| `HasExpTypeLE.conj_conj` | — |
| `HasExpTypeLE.dslope` | — |
| `norm_sin_le_exp_norm` | — |
| `hasExpTypeLE_sin` | — |
| `hasExpTypeLE_csinc` | — |
| `csinc_ofReal` | — |
| `norm_csinc_ofReal_le_one` | — |
| `norm_csinc_ofReal_le_inv` | — |
| `lpMass_nonneg` | — |
| `continuous_norm_rpow` | — |
| `eq_zero_of_integral_eq_zero` | — |
| `lpMass_comp_mul` | — |
| `lpMass_comp_mul_mul` | — |
| `mem_PW_comp_mul_mul` | — |
| `mem_PW_translate` | — |
| `IsExtremal.lpMass_eq` | — |
| `IsExtremal.lpMass_pos` | — |
| `IsExtremal.extremalValue_pos` | — |
| `IsExtremal.norm_le_one` | — |
| `IsExtremal.reflect` | — |
| `IsExtremal.conj_conj` | — |
| `IsExtremal.im_eq_zero` | — |
| `IsExtremal.deriv_zero` | — |
| `UniqueExtremal.even` | `UniqueExtremal` |
| `UniqueExtremal.conj_conj` | `UniqueExtremal` |
| `IsExtremal.comp_mul_not_mem_PW` | — |
| `sincCompetitor_mem_admissible` | — |
| `selfCompetitor_mem_admissible` | — |
| `lpMass_sincCompetitor` | — |
| `lpMass_selfCompetitor` | — |

Definitions: `csinc`, `sincCompetitor`, `selfCompetitor`.

## `TailEstimate` (group A)

Imports: `Interfaces`, `Competitors`. 13 proved, 4 statements, 1 inputs, 3 other definitions. Guide: [modules/TailEstimate.md](modules/TailEstimate.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `extremalValue_le_sincCompetitor` | — |
| `extremalValue_le_selfCompetitor` | — |
| `tail_le_of_threshold` | — |
| `two_le_tailThreshold` | — |
| `tailEstimate_of_threshold` | `ThresholdStatement` |
| `tailBound_of_tailEstimate` | `TailEstimateStatement` |
| `localMassConst_pos` | — |
| `localMassConst_le_one` | — |
| `threshold` | `LocalMassStatement` |
| `localMass` | `BernsteinInput` |
| `tailEstimate` | `BernsteinInput` |
| `tailBound` | `BernsteinInput` |
| `tailEstimateUniform` | `BernsteinInput` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `LocalMassStatement` | Lemma 2.1, tex lines 266–268 | proved: `localMass` (from `BernsteinInput`) | — | — |
| `ThresholdStatement` | Lemma 2.1, tex lines 264–275 | proved: `threshold` (from `LocalMassStatement`) | — | — |
| `TailEstimateStatement` | Lemma 2.1, (2.1) | proved: `tailEstimate_of_threshold`, `tailEstimate` (from `BernsteinInput`, `ThresholdStatement`) | — | — |
| `TailEstimateUniformStatement` | Lemma 2.1, Lemma 5.1 | proved: `tailEstimateUniform` (from `BernsteinInput`) | — | — |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `BernsteinInput` | Bernstein inequality: Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 | `LocalMaximal`, `MassDerivative` |

Definitions: `localMassConst`, `tailThreshold`, `tailConst`.

## `LocalMaximal` (group A)

Imports: `Interfaces`, `Competitors`. 6 proved, 6 statements, 2 inputs, 1 other definitions. Guide: [modules/LocalMaximal.md](modules/LocalMaximal.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `peetre_of_bounded` | `PeetreBoundedStatement`, `PlancherelPolyaInput` |
| `IsExtremal.exists_bound` | — |
| `peetreIntegral_two_le` | — |
| `localBound_of` | `PeetreBoundedStatement`, `TailBound` |
| `bootstrap_key` | — |
| `peetreBootstrap` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `PeetreStatement` | Lemma 2.2, (2.2) | proved: `peetre_of_bounded` (from `PeetreBoundedStatement`, `PlancherelPolyaInput`) | — | — |
| `PeetreBoundedStatement` | Lemma 2.2 | planned | M | Schwartz decay API, conditional on `ReproducingInput` |
| `PeetreBootstrapStatement` | Lemma 2.2, tex lines 301–310 | proved: `peetreBootstrap` | — | — |
| `PeetreHolderStatement` | Lemma 2.2 | planned | M | Hölder in Mathlib form |
| `LocalBoundStatement` | (2.5) | planned | S | `LocalBound`; one line from `localBound_of` and `TailEstimate.tailBound` |
| `LocalHolderStatement` | (2.6) | planned | M | from `LocalBound` only |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `ReproducingInput` | reproducing formula `f = η ∗ f` of Paley–Wiener theory (Paley–Wiener–Schwartz theorem), tex line 297 | this module only |
| `PlancherelPolyaInput` | Plancherel–Pólya, Comment. Math. Helv. 10 (1937); Levin, *Lectures on entire functions*, Lecture 20 | this module only |

Definitions: `peetreIntegral`.

## `BetaIntegral` (group A)

Imports: `Interfaces`. 2 proved, 8 statements, 0 inputs, 3 other definitions. Guide: [modules/BetaIntegral.md](modules/BetaIntegral.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `lt_half_of_mul_lt_one` | — |
| `betaI_neg_of` | `BetaComparisonStatement`, `BetaTwoDiffStatement`, `RealBetaStrictAntiStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BetaIntegrableStatement` | — | planned | M | continuity and tail bound |
| `BetaComparisonStatement` | tex lines 366–369 | planned | S | given `BetaIntegrableStatement` |
| `BetaTwoFormulaStatement` | tex line 372 | planned | L | two substitutions and Tonelli on a triangle |
| `BetaTwoDiffStatement` | — | planned | M | cpow/rpow bookkeeping |
| `RealBetaStrictAntiStatement` | — | planned | M | integrability of the Beta integrands |
| `RealBetaGammaStatement` | — | planned | M | cpow/rpow bookkeeping |
| `BetaTwoSecStatement` | tex line 373 | planned | M | secondary: only the sign is used |
| `BetaNegStatement` | Lemma 2.3 | proved: `betaI_neg_of` (from `BetaComparisonStatement`, `BetaTwoDiffStatement`, `RealBetaStrictAntiStatement`) | — | — |

Definitions: `betaIntegrand`, `betaI`, `realBeta`.

## `SimpleZeros` (group A)

Imports: `Interfaces`, `Competitors`, `BetaIntegral`. 8 proved, 6 statements, 2 inputs, 4 other definitions. Guide: [modules/SimpleZeros.md](modules/SimpleZeros.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `dslope_dslope_of_ne` | — |
| `differentiable_zeroSplit` | — |
| `zeroSplit_eq` | — |
| `zeroSplit_zero` | — |
| `zeroSplit_ofReal_add` | — |
| `simpleZeros_of` | `MultiplicityBoundInput`, `RealZerosStatement`, `ZeroOrderStatement`, `ZeroSplitDecreaseStatement` |
| `zeroDensity_of` | `CartwrightLevinsonInput`, `SimpleZerosStatement` |
| `zeroOrder` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `RealZerosStatement` | Lemma 3.2 | planned | M | identity theorem and a strict integral inequality |
| `ZeroOrderStatement` | Lemma 2.3 | proved: `zeroOrder` | — | — |
| `ZeroSplitAdmissibleStatement` | tex line 341 | planned | M | integrability glue |
| `ZeroSplitDecreaseStatement` | Lemma 2.3, tex lines 344–374 | planned | L | dominated convergence, two cases; needs `BetaNegStatement` |
| `SimpleZerosStatement` | Lemma 2.3 | proved: `simpleZeros_of` (from `MultiplicityBoundInput`, `RealZerosStatement`, `ZeroOrderStatement`, `ZeroSplitDecreaseStatement`) | — | `RealSimpleZeros` |
| `ZeroDensityStatement` | Lemma 2.3, (2.7) | proved: `zeroDensity_of` (from `CartwrightLevinsonInput`, `SimpleZerosStatement`) | — | — |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `MultiplicityBoundInput` | [BCOS, Lemma 3.2] (corrected; proof via [BCOS, Lemma 3.1]) | this module only |
| `CartwrightLevinsonInput` | Cartwright–Levinson: Levin, *Distribution of zeros of entire functions*, p. 129; *Lectures on entire functions*, Lecture 17 | `Competitors`, `DifferentialEquation` |

Predicates (`Prop`-valued, neither statement nor input): `HasZeroOfOrder`.

Definitions: `zeroSplit`, `zeroCountPos`, `zeroCountNeg`.

## `CauchyTransform` (group B)

Imports: `Interfaces`, `Competitors`. 12 proved, 7 statements, 1 inputs, 1 other definitions. Guide: [modules/CauchyTransform.md](modules/CauchyTransform.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `continuous_comp_ofReal_of_mem_PW` | — |
| `continuous_norm_rpow_of_mem_PW` | — |
| `ofReal_sub_ne_zero` | — |
| `im_le_norm_ofReal_sub` | — |
| `norm_inv_ofReal_sub_le` | — |
| `continuous_inv_ofReal_sub` | — |
| `integrable_massCauchy_integrand` | — |
| `integrable_cauchyG_integrand` | — |
| `cauchyG_eq_mass_add` | — |
| `im_mul_cauchyG_integrand` | — |
| `im_cauchyG` | — |
| `im_cauchyG_pos` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `CauchyDerivStatement` | (3.3) | planned | M | differentiation under the integral sign |
| `CauchyGrowthStatement` | Lemma 3.3, (3.10), Lemma 2.1 | planned | M | from `CauchyGrowthExplicitStatement` and `TailBound` |
| `CauchyGrowthExplicitStatement` | Lemma 3.3 | planned | M | splitting of the integral (Lemma 3.3) |
| `CauchyNearZeroStatement` | Lemma 3.3 | planned | M | from `SegmentContinuationStatement` |
| `SegmentContinuationStatement` | Lemmas 3.2–3.4 | planned | L | Plemelj continuation of Cauchy integrals; about 300 lines |
| `CauchyContinuationStatement` | Lemma 3.4 | planned | M | from `SegmentContinuationStatement` |
| `OrthogonalityIntegrableStatement` | (1.2) | planned | M | local integrability at the zeros |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `OrthogonalityInput` | [BCOS, Lemma 3.1] (first variation), orthogonality relation (1.2) | `DifferentialEquation`, `LocalCauchy`, `PowerIdentity` |

Definitions: `massCauchy`.

## `DifferentialEquation` (group B)

Imports: `CauchyTransform`, `SimpleZeros`. 5 proved, 6 statements, 1 inputs, 0 other definitions. Guide: [modules/DifferentialEquation.md](modules/DifferentialEquation.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `deriv_div_eq_of_differentialEquation` | `DifferentialEquationStatement` |
| `one_div_mul_sub_eq` | — |
| `one_div_sub_add_one_div` | — |
| `orthogonality_shift_identity` | — |
| `div_sub_eq_one_add` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `LinearZeroCountStatement` | (2.7), Lemma 2.3 | predicate | — | hypothesis predicate; supplied by `LinearZeroCountOfDensityStatement` |
| `LinearZeroCountOfDensityStatement` | Lemma 2.3, (2.7) | planned | S | `LinearZeroCountStatement`, `ZeroDensityStatement`; bridge from (2.7); plan in the guide §5 |
| `IntegrationByPartsStatement` | (3.4) | planned | L | local absolute continuity of `\|φ\|^p` at the zeros, given `HadamardPartialFractionInput` |
| `PartialFractionSummabilityStatement` | (3.5), (3.4) | planned | L | dyadic summation |
| `ZeroTermIdentityStatement` | (1.2), Lemma 3.1 | planned | M | two uses of (1.2) (`OrthogonalityInput`) |
| `DifferentialEquationStatement` | Lemma 3.1, (1.4), (3.2) | planned | M | assembly of the three statements above |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `HadamardPartialFractionInput` | Hadamard factorization, [Levin, Ch. I, §10] | `PowerIdentity` |

## `LocalCauchy` (group B)

Imports: `CauchyTransform`. 3 proved, 11 statements, 0 inputs, 5 other definitions. Guide: [modules/LocalCauchy.md](modules/LocalCauchy.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `localConstantA_pos` | — |
| `localConstSmall_pos` | — |
| `localConstOne_pos` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `LocalConstLargePosStatement` | — | planned | M | with `VerticalLimitStatement` |
| `LocalIntegralAStatement` | — | planned | M | a Mellin transform not in Mathlib (Beta/Gamma are) |
| `LocalJSmallStatement` | Lemma 3.2 | planned | L | homogeneity argument; the `q = 0` case is moderate |
| `LocalJOneStatement` | — | planned | M | logarithmic case |
| `LocalJDivisionStatement` | — | planned | S | division of the integrand |
| `VerticalLimitStatement` | (3.9), (1.2) | planned | M | (1.2) at `τ` and dominated convergence |
| `LocalZeroLimitStatement` | — | planned | S | from each of the three expansions |
| `LocalExpansionSmallStatement` | (3.6) | planned | L | bookkeeping of holomorphic remainders |
| `LocalExpansionOneStatement` | (3.7) | planned | L | bookkeeping of holomorphic remainders |
| `LocalExpansionLargeStatement` | (3.8) | planned | L | bookkeeping of holomorphic remainders |
| `CauchyBoundaryContinuityStatement` | — | planned | M | from the expansions and `CauchyContinuationStatement` |

Definitions: `localConstantA`, `localConstSmall`, `localConstOne`, `localConstLarge`, `localJ`.

## `Univalence` (group B)

Imports: `Interfaces`. 5 proved, 0 statements, 0 inputs, 0 other definitions. Guide: [modules/Univalence.md](modules/Univalence.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `injOn_of_re_mul_deriv_pos` | — |
| `injOn_of_im_deriv_neg` | — |
| `im_ofReal_div_neg` | — |
| `IsNormalizedPrimitive.injOn` | — |
| `IsPeriodicPrimitive.injOn` | — |

## `PowerIdentity` (group B)

Imports: `CauchyTransform`, `DifferentialEquation`, `LocalCauchy`, `Univalence`. 2 proved, 13 statements, 0 inputs, 4 other definitions. Guide: [modules/PowerIdentity.md](modules/PowerIdentity.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `IsNormalizedPrimitive.eqOn` | — |
| `powerIdentity_of_logFormula` | `IsLogBranch`, `LogFormulaStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `UpperHalfPlanePrimitiveStatement` | — | planned | M | exhaustion of `ℍ` by discs (`DifferentiableOn.isExactOn_ball`) |
| `NormalizedPrimitiveExistsStatement` | (3.13) | planned | M | from `UpperHalfPlanePrimitiveStatement` and `CauchyNearZeroStatement` |
| `NormalizedPrimitiveBigOStatement` | (3.13) | planned | M | from `CauchyNearZeroStatement` |
| `LogBranchExistsStatement` | — | planned | M | `IsLogBranch`; real zeros and `φ(0) = 1` |
| `LogFormulaStatement` | (3.14), (4.3) | planned | M | branch bookkeeping, given the ODE |
| `PrimitiveContinuationStatement` | Lemma 3.4 | planned | M | from `CauchyContinuationStatement` |
| `BoundaryRelationStatement` | Lemma 3.4, (3.15) | planned | M | `Im G_p(x + i0) = π x² \|φ(x)\|^p` |
| `AroundZeroStatement` | (3.16) | planned | M | from `CauchyNearZeroStatement` |
| `PositiveIntervalStatement` | (3.17)–(3.18), Lemma 3.5 | planned | L | jump of `Im L` at the zeros, induction |
| `NegativeIntervalStatement` | — | planned | L | jump of `Im L` at the zeros, induction |
| `ZeroArgLimitStatement` | Lemma 3.5 | planned | L | from the local expansions of `LocalCauchy` |
| `ZeroImWLimitStatement` | Lemma 3.5 | planned | L | from the local expansions of `LocalCauchy` |
| `BoundaryCurveStatement` | (3.17)–(3.18) | planned | L | from the interval statements and Lemma 3.5 |

Definitions: `vPlus`, `vMinus`, `arcStart`, `boundaryArc`.

## `ImageDomain` (group C)

Imports: `Interfaces`. 52 proved, 1 statements, 0 inputs, 3 other definitions. Guide: [modules/ImageDomain.md](modules/ImageDomain.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `reflectHalf_re` | — |
| `reflectHalf_im` | — |
| `reflectHalf_reflectHalf` | — |
| `continuous_reflectHalf` | — |
| `sin_pos_of_mem_strip` | — |
| `mem_pocketPlus_iff_exp` | — |
| `pocketPlus_eq_closed` | — |
| `isClosed_pocketPlus` | — |
| `re_nonpos_of_mem_pocketPlus` | — |
| `mem_pocketPlus_of_add` | — |
| `mem_pocketPlus_succ_iff` | — |
| `mem_pocketPlus_reflect_center` | — |
| `mem_pocketMinus_iff` | — |
| `pocketMinus_eq_preimage` | — |
| `isClosed_pocketMinus` | — |
| `re_nonpos_of_mem_pocketMinus` | — |
| `pocketMinus_eq_pocketPlus` | — |
| `mem_imageDomain` | — |
| `mem_periodicDomain` | — |
| `imageDomain_reflect` | — |
| `mem_imageDomain_of_re_pos` | — |
| `mem_periodicDomain_of_re_pos` | — |
| `add_ofReal_mem_imageDomain` | — |
| `add_ofReal_mem_periodicDomain` | — |
| `sub_period_mem_periodicDomain` | — |
| `strip_subset_imageDomain` | — |
| `tip_mem_pocketMinus_zero` | — |
| `eq_pi_div_two_of_sin_eq_one` | — |
| `periodicDomain_subset_imageDomain_iff` | — |
| `imageDomain_two` | — |
| `locallyFinite_pocketPlus` | — |
| `isClosed_iUnion_pocketPlus` | — |
| `isOpen_periodicDomain` | — |
| `isOpen_imageDomain` | — |
| `imageDomain_ne_univ` | — |
| `isSimplyConnected_imageDomain` | — |
| `isPathConnected_imageDomain` | — |
| `arcPoint_re` | — |
| `arcPoint_im` | — |
| `arcPoint_mem_pocketPlus` | — |
| `arcPoint_pi_div_two` | — |
| `tip_mem_pocketPlus` | — |
| `arcRange_subset` | — |
| `sin_le_sin_of_abs_le` | — |
| `arcPoint_add_mem_imageDomain` | — |
| `arcPoint_mem_frontier` | — |
| `reflectHalf_arcPoint_mem_frontier` | — |
| `arcPoint_corner` | — |
| `corner_mem_pocketPlus` | — |
| `pocketPlus_inter_succ_nonempty` | — |
| `corner_mem_frontier` | — |
| `pocketPlus_disjoint` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `FrontierImageDomainStatement` | (3.17)–(3.18), Lemma 3.5 | planned | M | elementary geometry of the pockets, about 120 lines |

Definitions: `reflectHalf`, `arcPoint`, `arcRange`.

## `BoundarySurjectivity` (group C)

Imports: `Interfaces`. 2 proved, 1 statements, 3 inputs, 1 other definitions. Guide: [modules/BoundarySurjectivity.md](modules/BoundarySurjectivity.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `coeff_eq_zero_of_hasSum` | — |
| `eq_mul_of_hasSum` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BoundarySurjectivityStatement` | Lemma 3.7 | planned | L | from `RiemannMappingInput`, `UnimodularParsevalInput`, `AreaInequalityInput` and `coeff_eq_zero_of_hasSum`; about 300 lines |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `RiemannMappingInput` | Ahlfors, *Complex Analysis*, Ch. 6, Thm. 1 | this module only |
| `UnimodularParsevalInput` | Duren, *Theory of H^p spaces*, §1.1 and §2.4 | this module only |
| `AreaInequalityInput` | Duren, *Univalent functions*, §2.1 (area theorem); Pommerenke, *Univalent functions*, §1.3 | this module only |

Definitions: `taylorCoeff`.

## `ConformalImage` (group C)

Imports: `ImageDomain`, `BoundarySurjectivity`. 4 proved, 3 statements, 0 inputs, 0 other definitions. Guide: [modules/ConformalImage.md](modules/ConformalImage.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `IsNormalizedPrimitive.tendsto_im_I_mul` | — |
| `notMem_image_of_mapClusterPt` | — |
| `mapsTo_imageDomain` | `FrontierClusterStatement` |
| `conformalImage_of_boundary` | `BoundaryLimitStatement`, `BoundarySurjectivityStatement`, `FrontierClusterStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BoundaryLimitStatement` | Lemma 3.7 | planned | M | hypothesis of Lemma 3.7 for `Ψ_p`; from `BoundaryArcStatement` and `FrontierImageDomainStatement` |
| `FrontierClusterStatement` | — | planned | M | from `BoundaryArcStatement` and `FrontierImageDomainStatement` |
| `BoundaryArcStatement` | (3.16)–(3.18), Lemma 3.5, tex line 550 | planned | M | assembly of `PowerIdentity` boundary statements; the corner limits for `p < 1` are not yet stated anywhere |

## `Uniqueness` (group C)

Imports: `ConformalImage`, `Competitors`. 18 proved, 5 statements, 4 inputs, 1 other definitions. Guide: [modules/Uniqueness.md](modules/Uniqueness.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `mobius_im` | — |
| `mobius_denom_ne_zero` | — |
| `mobius_mem` | — |
| `mobius_mobius_inv` | — |
| `mobius_inv_near` | — |
| `exists_eventually_le_im` | `BoundaryExtensionStatement` |
| `exists_norm_gt_im_lt` | `BoundaryExtensionStatement`, `ConformalImage` |
| `tendsto_re_shiftedMap_I_mul` | — |
| `eqOn_of_conformalImage` | `BoundaryExtensionStatement`, `ConformalEquivalenceInput`, `ConformalImage` |
| `eq_of_eqOn_normalizedPrimitive` | `PowerIdentity` |
| `uniqueExtremal_of_inputs` | `ConformalDataStatement`, `ConformalEquivalenceInput`, `ExtremalExistenceInput`, `UniquenessOneLeInput` |
| `cauchyG_neg_conj` | — |
| `conj_log_neg_conj` | — |
| `normalizedPrimitive_neg_conj` | — |
| `shiftedMap_neg_conj` | — |
| `im_shiftedMap_I_mul` | — |
| `pairedProduct_of_hadamard` | `HadamardEvenInput`, `RealSimpleZeros` |
| `firstQuadrant_of_conformalImage` | `ConformalImage` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BoundaryExtensionStatement` | Lemma 3.4, Lemma 3.2, (3.6) | planned | M | for `0 < p < 1`, from Lemma 3.4 and (3.6) (zeros go to corners) |
| `ConformalDataStatement` | §3, (3.13), (3.14), Theorem 3.6 | planned | M | `BoundaryExtensionStatement`, `ConformalImage`, `PowerIdentity`; assembly of §3 for `0 < p < 1` |
| `PairedProductStatement` | (4.1) | proved: `pairedProduct_of_hadamard` (from `HadamardEvenInput`, `RealSimpleZeros`) | — | — |
| `CauchyGExpansionStatement` | (4.2), Lemma 3.3 | planned | M | continuation of Lemma 3.3 and evenness |
| `FirstQuadrantStatement` | (4.4), Theorem 3.6, (4.2) | proved: `firstQuadrant_of_conformalImage` (from `ConformalImage`) | — | — |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `ConformalEquivalenceInput` | Ahlfors, *Complex Analysis*, Ch. 4, §3 (Schwarz lemma) and Ch. 6; Rudin, *Real and Complex Analysis*, Thm. 12.6, transported by a Cayley map | this module only |
| `ExtremalExistenceInput` | [Levin–Lubinsky]; [BCOS, §2] | this module only |
| `UniquenessOneLeInput` | [Levin–Lubinsky] (strict convexity for `p > 1`, Hörmander–Bernhardsson for `p = 1`) | this module only |
| `HadamardEvenInput` | Levin, *Lectures on entire functions*, Lecture 4; Boas, *Entire functions*, Thm. 2.10.1 | this module only |

Definitions: `mobius`.

## `PeriodicMap` (group D)

Imports: `Interfaces`, `BoundarySurjectivity`. 3 proved, 21 statements, 0 inputs, 3 other definitions. Guide: [modules/PeriodicMap.md](modules/PeriodicMap.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `ellP_pos` | — |
| `logSinPi_add_one` | — |
| `IsPeriodicPrimitive.eqOn` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `PeriodizationStatement` | Lemma 6.1 | planned | L | periodization of `H_p` (P3), about 150 lines |
| `PeriodicHDifferentiableStatement` | — | planned | M | differentiation under the integral sign (P2) |
| `PeriodicHImPosStatement` | — | planned | M | as for `G_p` (P1) |
| `PeriodicHPeriodicStatement` | — | planned | S | from the periodization (P4) |
| `PeriodicHReflectStatement` | — | planned | M | substitution `x ↦ -x` (P5) |
| `PeriodicODEStatement` | Lemma 6.1, (6.1) | planned | M | about 120 lines (P6) |
| `PeriodicHAsymptoticStatement` | — | planned | M | Fourier expansion of the periodization (P15) |
| `LogSinPiStatement` | — | planned | S | P7 |
| `UpsilonExistsStatement` | (6.1) | planned | S | given P1–P7 (P8) |
| `UpsilonEqOnStatement` | (6.2) | planned | S | `UpsilonExistsStatement` and `IsPeriodicPrimitive.eqOn` (P8) |
| `PeriodicPowerIdentityStatement` | (6.3) | planned | S | P10 |
| `UpsilonInjOnStatement` | Lemma 6.2 | planned | S | `IsPeriodicPrimitive.injOn` of `Univalence` (P11) |
| `UpsilonQuasiPeriodicStatement` | — | planned | S | P12 |
| `UpsilonImHalfLineStatement` | §8 | planned | S | P13 |
| `UpsilonImAxisStatement` | (8.1) | planned | S | P13 |
| `UpsilonMonotoneStatement` | — | planned | M | P14 |
| `UpsilonAsymptoticStatement` | — | planned | M | P15 |
| `PeriodicBoundaryArcStatement` | Lemma 6.2, (6.4), tex lines 974–976 | planned | L | contour deformation and local analysis at the integers (P16) |
| `PeriodicBoundaryFrontierStatement` | — | planned | M | from P16 and the geometry of `ImageDomain` (P17) |
| `PeriodicMapsToStatement` | — | planned | L | gap of the source; P16 and a local inverse (P18) |
| `PeriodicImageStatement` | Theorem 3.6, tex line 977, Lemma 3.7 | planned | S | `PeriodicImage`; Lemma 3.7 (`BoundarySurjectivityStatement`) with P11, P17, P18 (P19) |

Definitions: `logSinPi`, `periodicUpsilon`, `upsilonConst`.

## `CorrectionLimit` (group D)

Imports: `Interfaces`, `DifferentialEquation`. 0 proved, 4 statements, 0 inputs, 0 other definitions. Guide: [modules/CorrectionLimit.md](modules/CorrectionLimit.md).

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `UpperGrowthStatement` | — | planned | M | Phragmén–Lindelöf bookkeeping (Mathlib has PL in quadrants) |
| `ImaginaryAxisLogStatement` | Lemma 5.2, §5.2, §2 | planned | L | `IsLogBranch`, `LogAxisGrowth`; steps C3–C8 of the guide, from `HerglotzRepresentationInput` |
| `CorrectionLimitComplexStatement` | Lemma 5.2 | planned | S | `DifferentialEquationStatement`, `IsLogBranch`; given `ImaginaryAxisLogStatement` and C1, C2, C9 |
| `CorrectionLimitStatement` | Lemma 5.2 | planned | S | `CorrectionLimit`, `DifferentialEquationStatement`, `IsLogBranch`; imaginary part of the complex form |

## `PhaseMap` (group D)

Imports: `PeriodicMap`, `ImageDomain`. 2 proved, 15 statements, 0 inputs, 9 other definitions. Guide: [modules/PhaseMap.md](modules/PhaseMap.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `isPhaseMap_phaseMap` | `PeriodicImage` |
| `laplaceCosineStatement` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `PhaseDomainThreeHalvesStatement` | Lemma 6.3, (4.4), Theorem 3.6 | planned | M | `ConformalImage`; monotonicity of `Im Ψ_p` on horizontal lines (Q3) |
| `PhaseDomainQuadrantStatement` | Lemma 6.3 | planned | L | `ConformalImage`; boundary correspondence for `Ψ_p` (Q4) |
| `PhaseDistortionStatement` | Lemma 6.4, Lemma 5.2, (4.4) | planned | M | `CorrectionLimit`, `IsPhaseMap`, `PeriodicImage`; given `PeriodicMap` P12–P15 (Q5) |
| `PhaseRealBoundaryStatement` | tex line 993 | planned | L | `ConformalImage`, `CorrectionLimit`, `IsPhaseMap`, `PeriodicImage`; boundary correspondence for `Υ_p⁻¹`, `PeriodicBoundaryArcStatement`, Lemma 3.5 (Q6(a)) |
| `PhaseSplittingStatement` | (6.5)–(6.6), Lemma 6.3 | planned | L | `ConformalImage`, `CorrectionLimit`, `IsPhaseMap`, `PeriodicImage`; `SchwarzReflectionInput` twice, boundary correspondence, Laurent series (Q6) |
| `LaplaceCosineStatement` | — | proved: `laplaceCosineStatement` | — | — |
| `BorelLaplaceStatement` | — | planned | M | Q7 |
| `OddLaurentStatement` | (6.6) | planned | M | Laurent expansion on annuli via circle integrals (Q7) |
| `OddBorelStatement` | — | planned | M | Q7 |
| `CosineTransformStatement` | — | planned | M | Q7 |
| `LaplaceFromSplittingStatement` | (6.5)–(6.6), (6.7), Lemma 6.5 | planned | M | `LaplaceRepresentation`; the three statements above (Q7) |
| `LaplaceRepresentationStatement` | Lemma 6.5, (6.7) | planned | S | `ConformalImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; given Q1–Q7 (Q8) |
| `PhaseContinuationStatement` | §7, Lemma 6.3, Lemma 6.5 | planned | S | `ConformalImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; given Q1–Q7 (Q8) |
| `PhaseAxisResonantStatement` | (6.5) | planned | S | `IsPhaseMap`; given P12–P14 (Q9) |
| `LaplaceRepresentationResonantStatement` | Lemma 6.5 | planned | S | `ConformalImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; given Q8, Q9 |

Predicates (`Prop`-valued, neither statement nor input): `PhaseSplitting`, `PhaseRealOnRay`, `PhaseInterpolation`, `LaplaceEntire`.

Definitions: `phaseDomain`, `phaseMap`, `phaseCorrectionK`, `phaseCosineTransform`, `oddBorel`.

## `Amplitudes` (group E)

Imports: `Interfaces`. 21 proved, 6 statements, 0 inputs, 13 other definitions. Guide: [modules/Amplitudes.md](modules/Amplitudes.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `laplaceRepresentation_of_isLaplaceKernel` | — |
| `segConv_neg` | — |
| `convPow_neg_of_even` | — |
| `kernelOne_neg` | — |
| `convPow_kernelOne_neg` | — |
| `expSeries_neg` | — |
| `binomSeries_neg` | — |
| `ampKernel_neg` | — |
| `ampT_neg` | — |
| `ampT_zero` | — |
| `conj_intervalIntegral_zero_one` | — |
| `segConv_conj` | — |
| `convPow_conj` | — |
| `kernelOne_conj` | — |
| `expSeries_conj` | — |
| `binomSeries_conj` | — |
| `ampKernel_conj` | — |
| `ampT_conj` | — |
| `ampT_imaginaryAxis_im` | — |
| `norm_convPow_le` | — |
| `norm_convPow_le_of_linear` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `AmplitudeIdentityStatement` | (7.2) | planned | M | interior derivation from (4.3) `LogFormulaStatement` and (6.2) `UpsilonEqOnStatement` + `LogSinPiStatement` (guide §4.1) |
| `AmplitudeRepresentationStatement` | (7.4) | planned | M | from `AmplitudeIdentityStatement`, Lemma 6.3 and the Laplace kernel |
| `RealAmplitudeStatement` | (7.2) | planned | M | from `AmplitudeRepresentationStatement` and the reality of the kernel |
| `AmplitudeLaplaceStatement` | Lemma 7.1, (7.5) | planned | L | Gamma integral with complex rate, Laplace convolution theorem, series bookkeeping |
| `AmpTRegularStatement` | Lemma 7.1 | planned | L | holomorphy of the convolution series; bounds (7.8) (proved) |
| `AmpTEntireStatement` | §7.3 | planned | M | reuse of the regularity proof on all of `ℂ` |

Predicates (`Prop`-valued, neither statement nor input): `IsLaplaceKernel`, `IsSegmentStar`.

Definitions: `alphaP`, `horizontalStrip`, `laplacePhase`, `segConv`, `convPow`, `expSeries`, `kernelOne`, `binomSeries`, `ampKernel`, `ampT`, `amplitude`.

## `FourierContinuation` (group E)

Imports: `Amplitudes`. 2 proved, 5 statements, 0 inputs, 4 other definitions. Guide: [modules/FourierContinuation.md](modules/FourierContinuation.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `fourierDensity_neg` | — |
| `fourierFormula_of_exactCosine` | `ExactCosineStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `ExactCosineStatement` | Lemma 7.2, (7.12) | planned | L | contour shift, Phragmén–Lindelöf and Liouville, given `Amplitudes` |
| `FourierFormulaStatement` | (7.13) | proved: `fourierFormula_of_exactCosine` (from `ExactCosineStatement`) | — | — |
| `RemainderVanishesStatement` | §7.3 | planned | M | Laplace injectivity (`laplace_eq_zero`, from Fourier inversion) |
| `ReflectionStatement` | (7.14) | planned | M | identity theorem on the strip |
| `AnalyticityStatement` | Theorem 1.3 | planned | M | assembly, given the statements above and the kernel data of `PhaseMap` |

Predicates (`Prop`-valued, neither statement nor input): `CosineRepresentation`.

Definitions: `cosineIntegral`, `remainderKernel`, `fourierDensity`.

## `Positivity` (group E)

Imports: `Amplitudes`, `FourierContinuation`, `PeriodicMap`, `PhaseMap`. 6 proved, 6 statements, 0 inputs, 4 other definitions. Guide: [modules/Positivity.md](modules/Positivity.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `re_exp_mul_I_div_sin` | — |
| `re_exp_mul_I_div_sin_pos` | — |
| `re_mem_Ioo_of_im_strictAnti` | — |
| `phaseStrip` | `ImagAxisPhaseStatement`, `IsPhaseMap`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement` |
| `imaginaryAxis_real_pos` | — |
| `re_jFun_pos` | `AmplitudeIdentityStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `ImagAxisPhaseStatement` | (4.4) | predicate | — | predicate (4.4); supplied by `im_shiftedMap_I_mul` (`Uniqueness`, proved) |
| `ContourKernelStatement` | §8, §4.4, (6.5) | planned | L | `AmplitudeIdentityStatement`, `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; **gap in §8**: not proved correctly in the source; plan in the guide §4.4 |
| `PhaseStripStatement` | (8.2) | proved: `phaseStrip` (from `ImagAxisPhaseStatement`, `IsPhaseMap`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`) | — | — |
| `ContourIdentityStatement` | §8 | planned | L | Cauchy on rectangles and three limits |
| `PositiveIntegralStatement` | (1.7) | planned | M | given `IsContourKernel` and the data of §3 |
| `AbsolutelyMonotoneStatement` | (1.7) | planned | M | differentiation under the integral sign |

Predicates (`Prop`-valued, neither statement nor input): `IsContourKernel`.

Definitions: `closedQuadrant`, `jFun`, `coshTransform`.

## `ZeroExpansion` (group F)

Imports: `Interfaces`, `PhaseMap`. 7 proved, 8 statements, 0 inputs, 7 other definitions. Guide: [modules/ZeroExpansion.md](modules/ZeroExpansion.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `ZeroExpansion.eventually_referenceZero_pos` | — |
| `ZeroExpansion.inv_isBigO_inv_referenceZero` | — |
| `ZeroExpansion.inv_pow_add_two_isLittleO` | — |
| `ZeroExpansion.hasZeroExpansion_unique` | — |
| `ZeroExpansion.herglotzCoeff_pos` | — |
| `ZeroExpansion.neg_pi_div_two_mul_I_notMem_periodicDomain` | — |
| `ZeroExpansion.exists_int_of_periodicDomain_symm` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `ZeroExpansionStatement` | Theorem 1.4, (1.8) | planned | M | assembly from the statements below and the data of `PhaseMap` |
| `IntegerCaseHerglotzStatement` | — | planned | XL | `ConformalImage`, `HerglotzRepresentationInput`, `PeriodicImage`, `UniqueExtremal`; derived input: Herglotz representation, Schwarz reflection, Carathéodory; hypothesis list open |
| `EndpointIntegrabilityStatement` | — | planned | XL | gap of the source; needs a local boundary analysis |
| `HerglotzExpansionStatement` | (1.8) | planned | M | about 150 lines |
| `HerglotzRadiusStatement` | — | planned | M | about 250 lines |
| `LaplaceExpansionStatement` | (1.8) | planned | L | `LaplaceRepresentation`; Watson lemma and reversion; about 500 lines |
| `LaplaceRadiusStatement` | — | planned | L | `LaplaceRepresentation`; about 300 lines |
| `PhaseNotAnalyticStatement` | (4.4), §6.2, Lemma 6.3 | planned | L | `ConformalImage`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; symmetry argument; about 400 lines |

Predicates (`Prop`-valued, neither statement nor input): `HasZeroExpansion`, `HerglotzZeroData`, `HasBoundaryCorrespondence`, `NotAnalyticAtInfinity`.

Definitions: `oddExpansionPartial`, `herglotzHalfWidth`, `herglotzCoeff`.

## `MassDerivative` (group F)

Imports: `Interfaces`, `TailEstimate`. 8 proved, 4 statements, 2 inputs, 2 other definitions. Guide: [modules/MassDerivative.md](modules/MassDerivative.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `MassDerivative.rpow_mul_log_le_rpow_sub_rpow` | — |
| `MassDerivative.rpow_sub_rpow_le_rpow_mul_log` | — |
| `MassDerivative.integrable_rpow_of_le` | — |
| `MassDerivative.rpow_sub_rpow_eq_integral` | — |
| `MassDerivative.sandwich` | — |
| `MassDerivative.hasDerivAt_extremalValue_of_tendsto` | — |
| `MassDerivative.contDiffOn_one_of_hasDerivAt` | — |
| `MassDerivative.massDerivative_of_exponentRegularity` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `MassDerivativeStatement` | Lemma 5.1, (5.1), Theorem 1.1 | planned | S | assembly with `massDerivative_of_exponentRegularity` |
| `ExtremalContinuityStatement` | Lemma 5.1 | planned | L | Montel, Fatou, uniqueness; about 300 lines |
| `LebesgueRangeStatement` | Lemma 5.1, Lemma 2.1 | planned | M | dyadic Hölder from `TailBound` and `‖φ‖ ≤ 1`; about 200 lines |
| `ExponentRegularityStatement` | — | planned | L | `ExtremalContinuityStatement`, `TailEstimateUniformStatement`; uniform tails, dominated convergence; about 400 lines |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `MontelInput` | Montel theorem for entire functions; no literature reference in the docstring | this module only |
| `ExpTypeBoundInput` | Phragmén–Lindelöf, [Levin, Lecture 6] | `CorrectionLimit` |

Predicates (`Prop`-valued, neither statement nor input): `ExponentRegularity`.

Definitions: `logMoment`.

## `Monotonicity` (group F)

Imports: `MassDerivative`, `ZeroExpansion`. 6 proved, 7 statements, 4 inputs, 14 other definitions. Guide: [modules/Monotonicity.md](modules/Monotonicity.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `Monotonicity.tendsto_poissonWeight` | — |
| `Monotonicity.poissonWeight_mem` | — |
| `Monotonicity.bridgeLimit_of_regularizedIdentity` | `CorrectionLimit`, `LogAxisGrowth` |
| `Monotonicity.hasDerivAt_one_div_mul` | — |
| `Monotonicity.strictMonoOn_mul` | — |
| `Monotonicity.monotonicity_of_massDerivative` | `EntropyPositivityStatement`, `MassDerivativeStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `MonotonicityStatement` | Theorem 1.2, (1.6) | proved: `Monotonicity.monotonicity_of_massDerivative` (from `EntropyPositivityStatement`, `MassDerivativeStatement`) | — | — |
| `EntropyPositivityStatement` | (1.6), (5.6) | planned | S | assembly of the chain of §5.2–5.3 |
| `RegularizedIdentityStatement` | (5.5), (5.4) | planned | XL | `EnvelopeBound`, `HardyPoissonInput`, `IsLogBranch`, `RealSimpleZeros`, `UniqueExtremal`; conditional on `HardyPoissonInput` and `F ∈ H²`; about 600 lines |
| `CorrectionInHardyStatement` | §5.2, tex lines 774–775 | planned | XL | `BoundedImaginaryPartInput`, `EnvelopeBound`, `IsLogBranch`, `RealSimpleZeros`, `UniqueExtremal`; gap of the source; hypothesis list open |
| `KeyInequalityStatement` | Lemma 5.3, §5.3, (5.8), (5.7) | planned | XL | `ConformalImage`, `ExtendedMinimumPrincipleInput`, `HopfLemmaInput`, `PowerIdentity`, `RealSimpleZeros`, `UniqueExtremal`; Hopf lemma, extended minimum principle and boundary regularity; about 800 lines |
| `IntervalPositivityStatement` | §5.3 | planned | L | substitution `θ = arg g`; about 400 lines |
| `BridgePositivityStatement` | (5.6) | planned | M | about 250 lines |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `HardyPoissonInput` | Garnett, Ch. II | this module only |
| `BoundedImaginaryPartInput` | Garnett, Ch. III | this module only |
| `HopfLemmaInput` | Hopf lemma in a disc (from Harnack inequality); no literature reference in the docstring | this module only |
| `ExtendedMinimumPrincipleInput` | Ransford, Thm 3.6.9 | this module only |

Predicates (`Prop`-valued, neither statement nor input): `IsVerticalBoundaryValue`, `InHardyTwo`, `RegularizedIdentity`, `BridgeLimit`, `BoundaryArgumentData`, `KeyInequality`, `AnalyticContinuationAcross`, `ArcBoundaryValues`, `ArgBoundaryValues`, `IntervalPositivity`.

Definitions: `entropyIntegral`, `zeroCount`, `poissonWeight`, `correctionF`.

