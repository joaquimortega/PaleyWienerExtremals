# Implementation ledger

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

Totals: 260 proved theorems, 159 statements (136 planned), 22 inputs, 121 other definitions.

## Gaps, conditional results and unsupplied hypotheses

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

## Summary

| Module | Group | Proved (i) | Statements (ii) | of which planned | Inputs (iii) |
| --- | --- | --- | --- | --- | --- |
| [Basic](#basic-shared) | shared | 9 | 0 | 0 | 0 |
| [Objects](#objects-shared) | shared | 4 | 0 | 0 | 0 |
| [Inputs](#inputs-shared) | shared | 0 | 0 | 0 | 3 |
| [Interfaces](#interfaces-shared) | shared | 0 | 1 | 0 | 0 |
| [Competitors](#competitors-group-a) | A | 40 | 0 | 0 | 0 |
| [TailEstimate](#tailestimate-group-a) | A | 13 | 4 | 0 | 1 |
| [LocalMaximal](#localmaximal-group-a) | A | 6 | 6 | 4 | 2 |
| [BetaIntegral](#betaintegral-group-a) | A | 2 | 8 | 7 | 0 |
| [SimpleZeros](#simplezeros-group-a) | A | 12 | 8 | 4 | 2 |
| [CauchyTransform](#cauchytransform-group-b) | B | 12 | 7 | 7 | 1 |
| [DifferentialEquation](#differentialequation-group-b) | B | 5 | 6 | 5 | 1 |
| [LocalCauchy](#localcauchy-group-b) | B | 3 | 11 | 11 | 0 |
| [Univalence](#univalence-group-b) | B | 5 | 0 | 0 | 0 |
| [PowerIdentity](#poweridentity-group-b) | B | 2 | 15 | 15 | 0 |
| [ImageDomain](#imagedomain-group-c) | C | 57 | 1 | 1 | 0 |
| [BoundarySurjectivity](#boundarysurjectivity-group-c) | C | 2 | 1 | 1 | 3 |
| [ConformalImage](#conformalimage-group-c) | C | 7 | 4 | 4 | 0 |
| [Uniqueness](#uniqueness-group-c) | C | 20 | 5 | 2 | 4 |
| [PeriodicMap](#periodicmap-group-d) | D | 5 | 22 | 21 | 0 |
| [CorrectionLimit](#correctionlimit-group-d) | D | 0 | 4 | 4 | 0 |
| [PhaseMap](#phasemap-group-d) | D | 5 | 18 | 17 | 0 |
| [Amplitudes](#amplitudes-group-e) | E | 23 | 6 | 6 | 0 |
| [FourierContinuation](#fouriercontinuation-group-e) | E | 2 | 5 | 4 | 0 |
| [Positivity](#positivity-group-e) | E | 6 | 5 | 4 | 0 |
| [ZeroExpansion](#zeroexpansion-group-f) | F | 6 | 8 | 8 | 0 |
| [MassDerivative](#massderivative-group-f) | F | 8 | 6 | 4 | 1 |
| [Monotonicity](#monotonicity-group-f) | F | 6 | 8 | 7 | 4 |

## `Basic` (shared)

Imports: `Mathlib`. 9 proved, 0 statements, 0 inputs, 10 other definitions.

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
| `tendsto_add_ofReal_mul_I_nhdsWithin` | — |
| `tendsto_vertical_of_tendsto_nhdsWithin` | — |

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

Imports: `Basic`. 0 proved, 0 statements, 3 inputs, 0 other definitions.

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `HerglotzRepresentationInput` | Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, AMS 2014, §3.4, Thm. 3.20 | `CorrectionLimit`, `ZeroExpansion` |
| `SchwarzReflectionInput` | Ahlfors, *Complex Analysis*, §4.6.5 | `PhaseMap`, `Positivity`, `ZeroExpansion` |
| `StieltjesInversionInput` | Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, §3.4 (theorem number to be checked) | `ZeroExpansion` |

## `Interfaces` (shared)

Imports: `Objects`, `Inputs`. 0 proved, 1 statements, 0 inputs, 14 other definitions.

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `ImagAxisPhaseStatement` | (4.4), (4.2) | proved: `imagAxisPhase_of_even` | — | — |

Predicates (`Prop`-valued, neither statement nor input): `TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`, `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `LogAxisGrowth`, `EnvelopeBound`, `HasBoundaryCorrespondence`.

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
| `BernsteinInput` | Bernstein inequality: Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 (locator unverified) | `LocalMaximal`, `MassDerivative` |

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
| `LocalBoundStatement` | (2.5) | planned | S | `LocalBound`; from `localBound_of`, `peetreBounded` (`ReproducingInput`) and `TailEstimate.tailBound` (`BernsteinInput`); needs an import of `TailEstimate` or a later home; S only after `peetreBounded` (review A, RC5) |
| `LocalHolderStatement` | (2.6) | planned | M | from `LocalBound` only |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `ReproducingInput` | reproducing formula `f = η ∗ f` of Paley–Wiener theory (Paley–Wiener–Schwartz theorem), tex line 297 | this module only |
| `PlancherelPolyaInput` | Plancherel–Pólya, Comment. Math. Helv. 10 (1937) 110–163; Levin, *Lectures on entire functions*, Lecture 20 (locator unverified) | this module only |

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

Imports: `Interfaces`, `Competitors`, `BetaIntegral`. 12 proved, 8 statements, 2 inputs, 4 other definitions. Guide: [modules/SimpleZeros.md](modules/SimpleZeros.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `ZeroEnumerationExistsStatement.reflect` | `ZeroEnumerationExistsStatement` |
| `ZeroEnumeration.tendsto_atTop` | — |
| `ZeroEnumeration.exists_mem_Ioo` | — |
| `dslope_dslope_of_ne` | — |
| `differentiable_zeroSplit` | — |
| `zeroSplit_eq` | — |
| `zeroSplit_zero` | — |
| `zeroSplitAdmissible_of_mem` | `ZeroSplitMemStatement` |
| `zeroSplit_ofReal_add` | — |
| `simpleZeros_of` | `MultiplicityBoundInput`, `RealZerosStatement`, `ZeroOrderStatement`, `ZeroSplitDecreaseStatement` |
| `zeroDensity_of` | `CartwrightLevinsonInput`, `SimpleZerosStatement` |
| `zeroOrder` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `RealZerosStatement` | Lemma 2.3 (first part); [BCOS, Lemma 3.2] | planned | M | identity theorem and a strict integral inequality |
| `ZeroOrderStatement` | Lemma 2.3 | proved: `zeroOrder` | — | — |
| `ZeroSplitMemStatement` | tex line 341 | planned | M | integrability glue (`zeroSplitMem`); the admissible form follows by `zeroSplitAdmissible_of_mem` |
| `ZeroSplitAdmissibleStatement` | tex line 341 | proved: `zeroSplitAdmissible_of_mem` (from `ZeroSplitMemStatement`) | — | — |
| `ZeroSplitDecreaseStatement` | Lemma 2.3, tex lines 344–374 | planned | L | dominated convergence, two cases; needs `BetaNegStatement` |
| `SimpleZerosStatement` | Lemma 2.3 | proved: `simpleZeros_of` (from `MultiplicityBoundInput`, `RealZerosStatement`, `ZeroOrderStatement`, `ZeroSplitDecreaseStatement`) | — | `RealSimpleZeros` |
| `ZeroDensityStatement` | Lemma 2.3, (2.7) | proved: `zeroDensity_of` (from `CartwrightLevinsonInput`, `SimpleZerosStatement`) | — | — |
| `ZeroEnumerationExistsStatement` | tex line 192, (2.7) | planned | M | `zeroEnumerationExists_of` from `ZeroDensityStatement` and the identity theorem (enumeration of a discrete subset of `ℝ`; review A, RC1) |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `MultiplicityBoundInput` | [BCOS, Lemma 3.2] (corrected; proof via [BCOS, Lemma 3.1]) | this module only |
| `CartwrightLevinsonInput` | Cartwright–Levinson: Levin, *Lectures on entire functions*, AMS 1996, Lecture 17 (the paper's [Levin, p. 129]) | `Competitors`, `DifferentialEquation` |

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
| `OrthogonalityInput` | [BCOS, Lemma 3.3(a)], from the first-variation lemma [BCOS, Lemma 3.1] (the paper cites "[BCOS, Lemma 3.1]"); orthogonality relation (1.2) | `DifferentialEquation`, `LocalCauchy`, `PowerIdentity` |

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
| `HadamardPartialFractionInput` | Hadamard factorization: [Levin, Ch. I, §10] or Boas, *Entire functions*, Ch. 2 (references to be checked) | `PowerIdentity` |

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

Imports: `CauchyTransform`, `DifferentialEquation`, `LocalCauchy`, `Univalence`. 2 proved, 15 statements, 0 inputs, 4 other definitions. Guide: [modules/PowerIdentity.md](modules/PowerIdentity.md).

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
| `ZeroLimitExistsStatement` | (3.6) | planned | M | from `LocalExpansionSmallStatement` (Lemma 3.2, (3.6)): `W_p'` is integrable near a zero for `p < 1` |
| `ZeroCornerLimitStatement` | — | planned | M | from `ZeroLimitExistsStatement`, `ZeroImWLimitStatement`, `BoundaryRelationStatement` and `ZeroArgLimitStatement` (review B, R1) |
| `BoundaryCurveStatement` | (3.17)–(3.18) | planned | L | from the interval statements and Lemma 3.5 |

Definitions: `vPlus`, `vMinus`, `arcStart`, `boundaryArc`.

## `ImageDomain` (group C)

Imports: `Interfaces`. 57 proved, 1 statements, 0 inputs, 4 other definitions. Guide: [modules/ImageDomain.md](modules/ImageDomain.md).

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
| `isSimplyConnected_of_add_ofReal_mem` | — |
| `isSimplyConnected_imageDomain` | — |
| `isSimplyConnected_periodicDomain` | — |
| `isPathConnected_imageDomain` | — |
| `arcPoint_re` | — |
| `arcPoint_im` | — |
| `arcPoint_mem_pocketPlus` | — |
| `arcPoint_pi_div_two` | — |
| `tip_mem_pocketPlus` | — |
| `periodicDomain_ne_univ` | — |
| `arcRange_subset` | — |
| `sin_le_sin_of_abs_le` | — |
| `arcPoint_add_mem_periodicDomain` | — |
| `arcPoint_mem_frontier_periodicDomain` | — |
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

Definitions: `reflectHalf`, `arcPoint`, `arcRange`, `periodicArcRange`.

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
| `BoundarySurjectivityStatement` | Lemma 3.7 | planned | L | from `RiemannMappingInput`, `UnimodularParsevalInput`, `AreaInequalityInput` and `coeff_eq_zero_of_hasSum`; about 450–600 lines (review C) |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `RiemannMappingInput` | Ahlfors, *Complex Analysis*, Ch. 6, Thm. 1 | this module only |
| `UnimodularParsevalInput` | Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces*, §1.1 and §2.4 (sections to be checked) | this module only |
| `AreaInequalityInput` | Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3 (sections to be checked) | this module only |

Definitions: `taylorCoeff`.

## `ConformalImage` (group C)

Imports: `ImageDomain`, `BoundarySurjectivity`, `PowerIdentity`. 7 proved, 4 statements, 0 inputs, 0 other definitions. Guide: [modules/ConformalImage.md](modules/ConformalImage.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `boundaryArc_eq` | — |
| `arcPoint_corner_eq` | — |
| `ZeroCornerLimitStatement.tendsto_shiftedMap` | `ZeroCornerLimitStatement` |
| `IsNormalizedPrimitive.tendsto_im_I_mul` | — |
| `notMem_image_of_mapClusterPt` | — |
| `mapsTo_imageDomain` | `FrontierClusterStatement` |
| `conformalImage_of_boundary` | `BoundaryLimitStatement`, `BoundarySurjectivityStatement`, `FrontierClusterStatement` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BoundaryLimitStatement` | Lemma 3.7 | planned | M | hypothesis of Lemma 3.7 for `Ψ_p`; from `BoundaryArcStatement` and `FrontierImageDomainStatement` |
| `FrontierClusterStatement` | — | planned | M | from `BoundaryArcStatement` and `FrontierImageDomainStatement` |
| `BoundaryArcStatement` | (3.16)–(3.18), Lemma 3.5, tex line 550, Theorem 3.6 | planned | M | assembly of `PowerIdentity` boundary statements (`BoundaryCurveStatement`, Lemma 3.5) through `boundaryArc_eq`; the corner limits for `p < 1` are `ZeroCornerLimitStatement` (`PowerIdentity`), translated by `ZeroCornerLimitStatement.tendsto_shiftedMap` |
| `ShiftedMapBoundaryCorrespondenceStatement` | — | planned | XL | `ConformalImage`, `HasBoundaryCorrespondence`; Carathéodory-type boundary correspondence for `Ψ_p` (prime ends; guide §4); no detailed proof route yet. Unsupplied hypothesis of the chains of Theorems 1.2 and 1.4 |

## `Uniqueness` (group C)

Imports: `ConformalImage`, `Competitors`. 20 proved, 5 statements, 4 inputs, 1 other definitions. Guide: [modules/Uniqueness.md](modules/Uniqueness.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `mobius_im` | — |
| `mobius_denom_ne_zero` | — |
| `mobius_mem` | — |
| `mobius_mobius_inv` | — |
| `mobius_inv_near` | — |
| `boundaryExtension_of_boundaryArc` | `BoundaryArcStatement`, `ZeroLimitExistsStatement` |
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
| `imagAxisPhase_of_even` | — |
| `pairedProduct_of_hadamard` | `HadamardEvenInput`, `RealSimpleZeros` |
| `firstQuadrant_of_conformalImage` | `ConformalImage` |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `BoundaryExtensionStatement` | Lemma 3.4, Lemma 3.2, (3.6) | proved: `boundaryExtension_of_boundaryArc` (from `BoundaryArcStatement`, `ZeroLimitExistsStatement`) | — | — |
| `ConformalDataStatement` | §3, (3.13), (3.14), Theorem 3.6 | planned | M | `BoundaryExtensionStatement`, `ConformalImage`, `PowerIdentity`; assembled from Group B's statements, `conformalImage_of_boundary`, and `boundaryExtension_of_boundaryArc` applied to `BoundaryArcStatement` and `ZeroLimitExistsStatement` (review C, R2) |
| `PairedProductStatement` | (4.1) | proved: `pairedProduct_of_hadamard` (from `HadamardEvenInput`, `RealSimpleZeros`) | — | — |
| `CauchyGExpansionStatement` | (4.2), Lemma 3.3 | planned | M | continuation of Lemma 3.3 and evenness |
| `FirstQuadrantStatement` | (4.4), Theorem 3.6, (4.2) | proved: `firstQuadrant_of_conformalImage` (from `ConformalImage`) | — | — |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `ConformalEquivalenceInput` | Ahlfors, *Complex Analysis*, Ch. 4, §3 (Schwarz lemma) and Ch. 6; Rudin, *Real and Complex Analysis*, Thm. 12.6 (automorphisms of the disc), transported by a Cayley map | this module only |
| `ExtremalExistenceInput` | [Levin–Lubinsky, J. Anal. Math. 125 (2015)]; [BCOS, §2] (locator to be checked) | this module only |
| `UniquenessOneLeInput` | [Levin–Lubinsky, J. Anal. Math. 125 (2015)] (strict convexity for `p > 1`; locator to be checked) | this module only |
| `HadamardEvenInput` | Levin, *Lectures on entire functions*, Lecture 4; Boas, *Entire functions*, Thm. 2.10.1 | this module only |

Definitions: `mobius`.

## `PeriodicMap` (group D)

Imports: `Interfaces`, `BoundarySurjectivity`, `ImageDomain`. 5 proved, 22 statements, 0 inputs, 3 other definitions. Guide: [modules/PeriodicMap.md](modules/PeriodicMap.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `ellP_pos` | — |
| `logSinPi_add_one` | — |
| `IsPeriodicPrimitive.eqOn` | — |
| `periodicImage_of_boundary` | `BoundarySurjectivityStatement` |
| `periodicImageStatement_of` | `BoundarySurjectivityStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicMapsToStatement`, `UpsilonInjOnStatement` |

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
| `PeriodicImageStatement` | Theorem 3.6, tex line 977, Lemma 3.7 | proved: `periodicImageStatement_of` (from `BoundarySurjectivityStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicMapsToStatement`, `UpsilonInjOnStatement`) | — | `PeriodicImage` |
| `PeriodicBoundaryCorrespondenceStatement` | — | planned | XL | `HasBoundaryCorrespondence`, `PeriodicImage`; Carathéodory-type boundary correspondence for `Υ_p` (arcs and corners of `∂Σ_p`); no detailed proof route yet. Unsupplied hypothesis of `IntegerCaseHerglotzStatement` |

Definitions: `logSinPi`, `periodicUpsilon`, `upsilonConst`.

## `CorrectionLimit` (group D)

Imports: `Interfaces`, `DifferentialEquation`. 0 proved, 4 statements, 0 inputs, 0 other definitions. Guide: [modules/CorrectionLimit.md](modules/CorrectionLimit.md).

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `UpperGrowthStatement` | proofs of Lemma 5.2 (tex line 805) and Lemma 5.1 (tex line 759) | planned | M | Phragmén–Lindelöf: `PhragmenLindelof.right_half_plane_of_bounded_on_real` applied to `f(±iu) e^{-(π+ε)u}`; replaces the former input `ExpTypeBoundInput` (review D, R8) |
| `ImaginaryAxisLogStatement` | Lemma 5.2, §5.2, §2 | planned | L | `IsLogBranch`, `LogAxisGrowth`; steps C3–C8 of the guide, from `HerglotzRepresentationInput` |
| `CorrectionLimitComplexStatement` | Lemma 5.2 | planned | S | `DifferentialEquationStatement`, `IsLogBranch`; given `ImaginaryAxisLogStatement` and C1, C2, C9 |
| `CorrectionLimitStatement` | Lemma 5.2 | planned | S | `CorrectionLimit`, `DifferentialEquationStatement`, `IsLogBranch`; imaginary part of the complex form |

## `PhaseMap` (group D)

Imports: `PeriodicMap`, `ImageDomain`. 5 proved, 18 statements, 0 inputs, 9 other definitions. Guide: [modules/PhaseMap.md](modules/PhaseMap.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `isPhaseMap_phaseMap` | `PeriodicImage` |
| `isOpen_phaseDomain` | — |
| `laplaceCosineStatement` | — |
| `LaplaceRepresentation.phaseRealOnRay` | `LaplaceRepresentation` |
| `LaplaceEntire.laplaceRepresentation` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `PhaseMapHolomorphicStatement` | §7.1 | planned | M | `IsPhaseMap`, `PeriodicImage`; openness is `isOpen_phaseDomain` (proved); holomorphy from the inverse function theorem for the univalent `Υ_p` (review E, RC2) |
| `PhaseDomainThreeHalvesStatement` | Lemma 6.3, (4.4), Theorem 3.6 | planned | M | `ConformalImage`, `ImagAxisPhaseStatement`; monotonicity of `Im Ψ_p` on horizontal lines (Q3) |
| `TipPreimageStatement` | Lemma 3.5 | planned | S | `ConformalImage`; `BoundaryArcStatement` with `n = 0`, `θ = π/2`, since `arcPoint p 0 (π/2) = -iπ/2` (review D, R6) |
| `PhaseDomainQuadrantStatement` | Lemma 6.3 | planned | L | `ConformalImage`, `ImagAxisPhaseStatement`; boundary correspondence for `Ψ_p` (Q4) |
| `PhaseDistortionStatement` | Lemma 6.4, Lemma 5.2, (4.4) | planned | M | `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; given `PeriodicMap` P12–P15 (Q5) |
| `PhaseRealBoundaryStatement` | tex line 993 | planned | L | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; boundary correspondence for `Υ_p⁻¹`, `PeriodicBoundaryArcStatement`, Lemma 3.5 (Q6(a)) |
| `PhaseSplittingStatement` | (6.5)–(6.6), Lemma 6.3 | planned | L | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; `SchwarzReflectionInput` twice, boundary correspondence, Laurent series (Q6) |
| `PhaseQuadrantAsymptoticStatement` | §8, §6, Lemma 6.3, Lemma 6.4 | planned | L | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; **gap of the source** (used in §8, stated nowhere in §6): (6.5)–(6.6) on `{Re z ≥ 0, \|z\| > a_p}`, Cauchy integral of the real-analytic, exponentially decaying `ω` (review E, RC8) |
| `LaplaceCosineStatement` | — | proved: `laplaceCosineStatement` | — | — |
| `BorelLaplaceStatement` | — | planned | M | Q7 |
| `OddLaurentStatement` | (6.6) | planned | M | Laurent expansion on annuli via circle integrals (Q7) |
| `OddBorelStatement` | — | planned | M | Q7 |
| `CosineTransformStatement` | — | planned | M | Q7 |
| `LaplaceFromSplittingStatement` | (6.5)–(6.6), (6.7), Lemma 6.5 | planned | M | `LaplaceRepresentation`; the three statements above (Q7) |
| `LaplaceRepresentationStatement` | Lemma 6.5, (6.7) | planned | S | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; given Q1–Q7 (Q8) |
| `PhaseContinuationStatement` | §7, Lemma 6.3, Lemma 6.5 | planned | S | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; given Q1–Q7 (Q8) |
| `PhaseAxisResonantStatement` | (6.5) | planned | S | `ImagAxisPhaseStatement`, `IsPhaseMap`; given P12–P14 (Q9) |
| `LaplaceRepresentationResonantStatement` | Lemma 6.5 | planned | S | `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; given Q8, Q9; the interface follows by `LaplaceEntire.laplaceRepresentation` (proved) |

Predicates (`Prop`-valued, neither statement nor input): `PhaseSplitting`, `PhaseRealOnRay`, `PhaseInterpolation`, `LaplaceEntire`.

Definitions: `phaseDomain`, `phaseMap`, `phaseCorrectionK`, `phaseCosineTransform`, `oddBorel`.

## `Amplitudes` (group E)

Imports: `Interfaces`. 23 proved, 6 statements, 0 inputs, 13 other definitions. Guide: [modules/Amplitudes.md](modules/Amplitudes.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `laplaceRepresentation_of_isLaplaceKernel` | — |
| `LaplaceRepresentation.exists_isLaplaceKernel` | `LaplaceRepresentation` |
| `envelopeBound_of_realAmplitude` | `RealAmplitudeStatement` |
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
| `AmplitudeIdentityStatement` | (7.2) | planned | M | interior derivation from (4.3) `LogFormulaStatement`, (6.2) `UpsilonEqOnStatement` + `LogSinPiStatement` and `PhaseMapHolomorphicStatement` (guide §4.1) |
| `AmplitudeRepresentationStatement` | (7.4) | planned | M | from `AmplitudeIdentityStatement`, Lemma 6.3 and the Laplace kernel |
| `RealAmplitudeStatement` | (7.2) | planned | M | from `AmplitudeRepresentationStatement` and the reality of the kernel; `ϱ_p'(x) = 1 + 𝓛B₁(x) ∈ (1/2, 3/2)` for large `x`. Gives `EnvelopeBound` (`envelopeBound_of_realAmplitude`) |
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
| `RemainderVanishesStatement` | §7.3 | planned | M | Laplace injectivity (`laplace_eq_zero`, from Fourier inversion); needs `α_p ≠ 0`, i.e. `0 < 𝓜_p` and `0 < ℓ_p` |
| `ReflectionStatement` | (7.14) | planned | M | identity theorem on the strip |
| `AnalyticityStatement` | Theorem 1.3 | planned | M | assembly, given the statements above and the kernel data of `PhaseMap` |

Predicates (`Prop`-valued, neither statement nor input): `CosineRepresentation`.

Definitions: `cosineIntegral`, `remainderKernel`, `fourierDensity`.

## `Positivity` (group E)

Imports: `Amplitudes`, `FourierContinuation`, `PeriodicMap`, `PhaseMap`. 6 proved, 5 statements, 0 inputs, 4 other definitions. Guide: [modules/Positivity.md](modules/Positivity.md).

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
| `ContourKernelStatement` | §8, §4.4 | planned | L | `AmplitudeIdentityStatement`, `ConformalImage`, `CorrectionLimit`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `PeriodicImage`; **gap in §8**: not proved correctly in the source; plan in the guide §4.4, which needs `PhaseQuadrantAsymptoticStatement` (also a gap) |
| `PhaseStripStatement` | (8.2) | proved: `phaseStrip` (from `ImagAxisPhaseStatement`, `IsPhaseMap`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`) | — | — |
| `ContourIdentityStatement` | §8 | planned | L | Cauchy on rectangles and three limits |
| `PositiveIntegralStatement` | (1.7) | planned | M | given `IsContourKernel` and the data of §3 |
| `AbsolutelyMonotoneStatement` | (1.7) | planned | M | differentiation under the integral sign |

Predicates (`Prop`-valued, neither statement nor input): `IsContourKernel`.

Definitions: `closedQuadrant`, `jFun`, `coshTransform`.

## `ZeroExpansion` (group F)

Imports: `Interfaces`, `PhaseMap`. 6 proved, 8 statements, 0 inputs, 6 other definitions. Guide: [modules/ZeroExpansion.md](modules/ZeroExpansion.md).

**(i) Proved theorems**

| Theorem | Conditional on |
| --- | --- |
| `ZeroExpansion.eventually_referenceZero_pos` | — |
| `ZeroExpansion.inv_isBigO_inv_referenceZero` | — |
| `ZeroExpansion.inv_pow_add_two_isLittleO` | — |
| `ZeroExpansion.hasZeroExpansion_unique` | — |
| `ZeroExpansion.herglotzCoeff_pos` | — |
| `ZeroExpansion.exists_int_of_periodicDomain_symm` | — |

**(ii) Statements**

| Statement | Paper | Status | Diff. | Uses (in its type) and plan |
| --- | --- | --- | --- | --- |
| `ZeroExpansionStatement` | Theorem 1.4, (1.8) | planned | M | assembly from the statements below and the data of `PhaseMap` |
| `IntegerCaseHerglotzStatement` | Theorem 1.4, Lemma 6.5 | planned | XL | `ConformalImage`, `HasBoundaryCorrespondence`, `HerglotzRepresentationInput`, `PeriodicBoundaryArcStatement`, `PeriodicImage`, `SchwarzReflectionInput`, `StieltjesInversionInput`, `UniqueExtremal`; derived statement, not a literature input: the integer case of Theorem 1.4 is conditional on it. Hypothesis list still open: `μ_p(s_n) = τ_n` for every `n ≥ 1` and `μ_p(z) - z → 0` are not listed (review F, RC4) |
| `EndpointIntegrabilityStatement` | — | planned | XL | gap of the source; needs a local boundary analysis |
| `HerglotzExpansionStatement` | (1.8) | planned | M | about 150 lines |
| `HerglotzRadiusStatement` | — | planned | M | about 250 lines |
| `LaplaceExpansionStatement` | (1.8) | planned | L | `LaplaceRepresentation`; Watson lemma and reversion; about 500 lines |
| `LaplaceRadiusStatement` | — | planned | L | `LaplaceRepresentation`; about 300 lines |
| `PhaseNotAnalyticStatement` | (4.4), §6.2, Lemma 6.3 | planned | L | `ConformalImage`, `ImagAxisPhaseStatement`, `IsPhaseMap`, `LaplaceRepresentation`, `PeriodicImage`; symmetry argument; about 400 lines |

Predicates (`Prop`-valued, neither statement nor input): `HasZeroExpansion`, `HerglotzZeroData`, `NotAnalyticAtInfinity`.

Definitions: `oddExpansionPartial`, `herglotzHalfWidth`, `herglotzCoeff`.

## `MassDerivative` (group F)

Imports: `Interfaces`, `TailEstimate`, `CorrectionLimit`. 8 proved, 6 statements, 1 inputs, 2 other definitions. Guide: [modules/MassDerivative.md](modules/MassDerivative.md).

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
| `ExtremalContinuityStatement` | Lemma 5.1 | predicate | — | predicate on the family `φ`; supplied by `ExtremalContinuityOfInputsStatement` |
| `LebesgueRangeStatement` | Lemma 5.1, Lemma 2.1 | predicate | — | predicate on `(p, φ)`; supplied by `LebesgueRangeOfTailStatement` |
| `ExtremalContinuityOfInputsStatement` | Lemma 5.1, Lemma 2.1 | planned | L | `ExtremalContinuityStatement`, `MontelInput`, `TailBound`, `UniqueExtremal`, `UpperGrowthStatement`; Montel, Fatou, uniqueness; about 300 lines (review F, RC9) |
| `LebesgueRangeOfTailStatement` | Lemma 2.1 | planned | M | `LebesgueRangeStatement`, `TailBound`; dyadic Hölder from `TailBound` and `‖φ‖ ≤ 1`; about 200 lines (review F, RC9) |
| `ExponentRegularityStatement` | — | planned | L | `ExtremalContinuityStatement`, `TailEstimateUniformStatement`; uniform tails, dominated convergence; about 400 lines |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `MontelInput` | Montel: Conway, *Functions of One Complex Variable I*, 2nd ed., Thm VII.2.9; Rudin, *Real and Complex Analysis*, 3rd ed., Thm 14.6 (reference to be checked) | this module only |

Predicates (`Prop`-valued, neither statement nor input): `ExponentRegularity`.

Definitions: `logMoment`.

## `Monotonicity` (group F)

Imports: `MassDerivative`, `ConformalImage`. 6 proved, 8 statements, 4 inputs, 14 other definitions. Guide: [modules/Monotonicity.md](modules/Monotonicity.md).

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
| `EntropyPositivityStatement` | (1.6), (5.6) | planned | S | assembly of the chain of §5.2–5.3; integrability from `MassDerivativeStatement` |
| `RegularizedIdentityStatement` | (5.5), (5.4) | planned | XL | `EnvelopeBound`, `HardyPoissonInput`, `IsLogBranch`, `RealSimpleZeros`, `UniqueExtremal`; conditional on `HardyPoissonInput` and `F ∈ H²`; about 600 lines |
| `CorrectionInHardyStatement` | §5.2, tex lines 774–775 | planned | XL | `BoundedImaginaryPartInput`, `EnvelopeBound`, `IsLogBranch`, `RealSimpleZeros`, `UniqueExtremal`; gap of the source; hypothesis list open |
| `ArgBoundaryValuesStatement` | — | planned | M | `BoundaryArcStatement`, `ConformalImage`, `FrontierImageDomainStatement`, `HasBoundaryCorrespondence`, `ZeroCornerLimitStatement`; frontier points with `Im w < 0` are arc points or corners over `x > 0` (`FrontierImageDomainStatement`), then boundary correspondence; uses the uniqueness of zero enumerations (review F, RC2) |
| `KeyInequalityStatement` | Lemma 5.3, §5.3, (5.8), (5.7) | planned | XL | `ConformalImage`, `ExtendedMinimumPrincipleInput`, `HasBoundaryCorrespondence`, `HopfLemmaInput`, `PowerIdentity`, `RealSimpleZeros`, `UniqueExtremal`; Hopf lemma, extended minimum principle and boundary regularity; about 800 lines. `ArgBoundaryValues` from `ArgBoundaryValuesStatement`, `HasBoundaryCorrespondence` from `ShiftedMapBoundaryCorrespondenceStatement` |
| `IntervalPositivityStatement` | §5.3 | planned | L | substitution `θ = arg g`; about 400 lines |
| `BridgePositivityStatement` | (5.6) | planned | M | about 250 lines |

**(iii) External inputs**

| Input | Source | Used by (Lean or guide) |
| --- | --- | --- |
| `HardyPoissonInput` | Garnett, *Bounded Analytic Functions*, Ch. II (chapter-level reference) | this module only |
| `BoundedImaginaryPartInput` | corollary of M. Riesz / Zygmund, Garnett, *Bounded Analytic Functions*, Ch. III (not in this form in the literature; derivation in the docstring) | this module only |
| `HopfLemmaInput` | lower Harnack inequality: Ransford, *Potential Theory in the Complex Plane*, §1.3 (reference to be checked); Hopf lemma: Gilbarg–Trudinger, Lemma 3.4 | this module only |
| `ExtendedMinimumPrincipleInput` | Ransford, *Potential Theory in the Complex Plane*, Thm 3.6.9 (theorem number to be checked) | this module only |

Predicates (`Prop`-valued, neither statement nor input): `IsVerticalBoundaryValue`, `InHardyTwo`, `RegularizedIdentity`, `BridgeLimit`, `BoundaryArgumentData`, `KeyInequality`, `AnalyticContinuationAcross`, `ArcBoundaryValues`, `ArgBoundaryValues`, `IntervalPositivity`.

Definitions: `entropyIntegral`, `zeroCount`, `poissonWeight`, `correctionF`.
