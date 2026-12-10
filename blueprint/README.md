# Blueprint: *Paley–Wiener extremals via conformal maps*

Source: `fixed/PW_extremals_unifiedv2_original.tex` (local snapshot of the 9 December 2026
draft by Ortega-Cerdà, Radchenko and Seip). Theorem and equation numbers in this blueprint are
those of the compiled source (two `pdflatex` runs, read off the `.aux` file),
followed where useful by the tex label. The main results are

- **Theorem 1.1** (`thm:uniqueness`): for every `p > 0` the extremal function `φ_p` is unique.
- **Theorem 1.2** (`thm:monotonicity`): `p ↦ 𝓜_p` is `C¹` on `(0, ∞)`, with
  `d/dp (1/(p𝓜_p)) = -∫ |φ_p|^p (1 + p log|φ_p|) / (p² 𝓜_p²) < 0` (equation (1.6),
  `eq:monotonicity`).
- **Theorem 1.3** (`thm:analyticity`): `φ_p(z) = π⁻¹ ∫₀^π φ̂_p(ξ) cos(ξz) dξ`, and
  `(π² - ξ²)^{1-2/p} φ̂_p(ξ)` continues analytically to `|Re ξ| < 3π`, positive at `±π`;
  entire of exponential type when `2/p ∈ ℤ`. For `p > 2`, formula (1.7) (`eq:positive-integral`)
  writes `φ̂_p` as a positive cosh transform.
- **Theorem 1.4** (`thm:radius`): odd asymptotic expansion (1.8) (`eq:zero-expansion`) of the
  zeros `τ_n` in powers of `(n + 1/p - 1/2)⁻¹`; radius of convergence `0` unless `2/p ∈ ℤ`,
  closed disc otherwise.

Theorem 3.6 (`e:cf:onto`) is the conformal-image theorem `Ψ_p(ℍ) = Δ_p` and Lemma 3.7
(`lem:boundary-surjectivity`) the boundary surjectivity lemma; the power identity is (3.14)
(`u:eq:power-identity`) and the local bound (2.5) (`u:eq:local`). Lemmas 5.3 and 6.3 carry no
label in the source.

**What Mathlib has and lacks.** Mathlib (v4.36.0) has branches of logarithms and roots on
simply connected sets (`Mathlib/Analysis/Complex/BranchLogRoot.lean`), Jensen's formula
(`MeromorphicOn.circleAverage_log_norm`) and value distribution theory, the Phragmén–Lindelöf
principle in strips, sectors and quadrants (`Mathlib/Analysis/Complex/PhragmenLindelof.lean`),
the Hadamard three-lines theorem, the Schwarz lemma, the open mapping theorem, the Poisson and
Herglotz–Riesz formulas on discs (`Mathlib/Analysis/Complex/Poisson.lean`), primitives and
Morera's theorem on discs (`Complex.IsConservativeOn.isExactOn_ball`), and only partial results
towards the Riemann mapping theorem, as private lemmas
(`Mathlib/Analysis/Complex/RiemannMapping.lean`). It lacks Paley–Wiener spaces, the Riemann
mapping theorem itself, Hardy spaces of the half-plane, the Herglotz–Nevanlinna representation
of Pick functions and the Stieltjes inversion formula, the Schwarz reflection principle, the
Hopf lemma, Laplace transforms (and their injectivity), the Hadamard factorization, the
Cartwright–Levinson theorem, Bernstein's inequality, Montel's theorem, the area theorem and
Carathéodory's boundary correspondence. The
paper also imports results of [BCOS], [Levin–Lubinsky] and Levin's books. The formalization
therefore states the main theorems in full, proves the self-contained parts, and proves the main
theorems **conditionally** on explicitly named `...Input` propositions. There is no `sorry` and
no `axiom`. See [CONVENTIONS.md](CONVENTIONS.md) and the [implementation ledger](STATUS.md).

**Status (10 December 2026).** Theorems 1.1 and 1.3 are proved conditionally only on literature
inputs (`theorem11_of_literature`, `theorem13_of_literature'`); Theorem 1.4
(`theorem14_of_literature'`) also assumes the open statements `IntegerCaseHerglotzStatement` and
`EndpointIntegrabilityStatement` when `2/p ∈ ℕ`, and Theorem 1.2 (`theorem12_of_literature'`) the
open statements `RegularizedIdentityStatement`, `CorrectionInHardyStatement` and
`KeyInequalityStatement`. The exact hypothesis lists and the status of every statement are in
[STATUS.md](STATUS.md).

## Shared files

| File | Content |
| --- | --- |
| `PWExtremals/Basic.lean` | `PW p`, `lpMass`, `extremalValue` (`𝓜_p`), `IsExtremal`, `ZeroEnumeration`, `referenceZero`, `upperHalfPlane` and its topology (`isOpen_upperHalfPlane`, `convex_upperHalfPlane`, `isPreconnected_upperHalfPlane`, `ofReal_mul_I_mem_upperHalfPlane`, `nhdsWithin_upperHalfPlane_neBot`, `nhdsWithin_upperHalfPlane_zero_neBot`, `tendsto_ofReal_mul_I_nhdsWithin`, `tendsto_add_ofReal_mul_I_nhdsWithin`, `tendsto_vertical_of_tendsto_nhdsWithin`) |
| `PWExtremals/Objects.lean` | `cauchyG` (`G_p`), `periodicH` (`H_p`), `ellP` (`ℓ_p`), `IsNormalizedPrimitive` (`W_p`), `shiftedMap` (`Ψ_p`) with `shiftedMap_im`, `injOn_shiftedMap`, `IsNormalizedPrimitive.differentiableOn_shiftedMap`, `IsPeriodicPrimitive` (`Υ_p`), `pocketPlus/Minus` (`S_n^±`), `imageDomain` (`Δ_p`), `periodicDomain` (`Σ_p`), `boundaryValue` (`F(x + i0)`), `boundaryArg` (`θ_p`) |
| `PWExtremals/Inputs.lean` | Shared external inputs: `HerglotzRepresentationInput`, `SchwarzReflectionInput`, `StieltjesInversionInput` |
| `PWExtremals/Interfaces.lean` | Cross-group results: `TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`, `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation` (with a real kernel), `LogAxisGrowth`, `EnvelopeBound`, `ImagAxisPhaseStatement` ((4.4)), `HasBoundaryCorrespondence` |

## Modules and dependency graph

Every module imports `Interfaces` (hence `Basic`, `Objects`, `Inputs`), directly or through
another module. Cross-group imports are allowed as long as the graph stays acyclic; the column
"Direct imports" is generated from the `import` lines. A topological order is

`Basic`, `Objects`, `Inputs`, `Interfaces`, `Amplitudes`, `BetaIntegral`, `BoundarySurjectivity`,
`Competitors`, `CauchyTransform`, `FourierContinuation`, `ImageDomain`, `LocalCauchy`,
`LocalMaximal`, `PeriodicMap`, `PhaseMap`, `Positivity`, `SimpleZeros`, `DifferentialEquation`,
`CorrectionLimit`, `TailEstimate`, `MassDerivative`, `Univalence`, `PowerIdentity`,
`ConformalImage`, `Monotonicity`, `Uniqueness`, `ZeroExpansion`, `MainTheorems`.

The dependency graph is **not** the section order: §6 uses Lemma 5.2, so `CorrectionLimit` is
upstream of `PhaseMap` (through the interface `CorrectionLimit`); §5.2 uses the envelope
`sup x² |φ_p(x)|^p < ∞` of §7.1 (the interface `EnvelopeBound`; the paper attributes it to
Theorem 1.4) and `log |φ_p(iy)|/y → π` from the proof of Lemma 5.2 (the interface
`LogAxisGrowth`). The table and the topological order are rewritten by
`python3 scripts/mkstatus.py`.

| Group | Module | Paper | Direct imports |
| --- | --- | --- | --- |
| A | [Competitors](modules/Competitors.md) | §2: `‖φ_p(x)‖ ≤ 1`, `𝓜_p > 0`, reality on `ℝ` ([BCOS, Lemma 2.3]), exact type `π`, `φ_p'(0) = 0`, reflections, `UniqueExtremal.even`; the competitors of Lemma 2.1. Canonical home of the facts about extremal functions | `Interfaces` |
| A | [TailEstimate](modules/TailEstimate.md) | Lemma 2.1 (`u:lem:tail`, (2.1)), and its form uniform in the exponent used in Lemma 5.1 | `Interfaces`, `Competitors` |
| A | [LocalMaximal](modules/LocalMaximal.md) | Lemma 2.2 (`u:lem:local`, (2.2)), (2.5) `u:eq:local`, (2.6) `eq:local-holder` | `Interfaces`, `Competitors` |
| A | [BetaIntegral](modules/BetaIntegral.md) | `I(m,p)` and `I(2,p) = B(½, 1+p)(1 - sec πp) < 0` (proof of Lemma 2.3) | `Interfaces` |
| A | [SimpleZeros](modules/SimpleZeros.md) | Lemma 2.3 (`u:lem:zeros`), (2.7) `eq:LC`, (2.9)–(2.11) | `Interfaces`, `Competitors`, `BetaIntegral` |
| B | [CauchyTransform](modules/CauchyTransform.md) | `G_p` (3.1), (3.3), Lemma 3.3 ((3.10), (3.11)), `Im G_p > 0`; input (1.2) | `Interfaces`, `Competitors` |
| B | [DifferentialEquation](modules/DifferentialEquation.md) | Lemma 3.1 ((1.4)/(3.2)), (3.4)–(3.5); bridge from (2.7) to the linear zero count | `CauchyTransform`, `SimpleZeros` |
| B | [LocalCauchy](modules/LocalCauchy.md) | Lemma 3.2 ((3.6)–(3.9)) | `CauchyTransform` |
| B | [Univalence](modules/Univalence.md) | univalence parts of Lemmas 3.4 and 6.2 | `Interfaces` |
| B | [PowerIdentity](modules/PowerIdentity.md) | §3.3: `W_p` (3.13), Lemma 3.4 ((3.14)–(3.15)), (3.16)–(3.18), Lemma 3.5 | `CauchyTransform`, `DifferentialEquation`, `LocalCauchy`, `Univalence` |
| C | [ImageDomain](modules/ImageDomain.md) | `S_n^±`, `Δ_p`, `Σ_p`; `Σ_p ⊆ Δ_p ↔ 2/p ∈ ℤ` | `Interfaces` |
| C | [BoundarySurjectivity](modules/BoundarySurjectivity.md) | Lemma 3.7 (`lem:boundary-surjectivity`) | `Interfaces` |
| C | [ConformalImage](modules/ConformalImage.md) | Theorem 3.6 (`e:cf:onto`) | `ImageDomain`, `BoundarySurjectivity`, `PowerIdentity` |
| C | [Uniqueness](modules/Uniqueness.md) | §4, Theorem 1.1 (`thm:uniqueness`), (4.1)–(4.4) | `ConformalImage`, `Competitors` |
| D | [PeriodicMap](modules/PeriodicMap.md) | §6.1: Lemmas 6.1–6.2 ((6.1)–(6.4)), `Υ_p(ℍ) = Σ_p`, (8.1) | `Interfaces`, `BoundarySurjectivity`, `ImageDomain` |
| D | [CorrectionLimit](modules/CorrectionLimit.md) | Lemma 5.2 (`e:lem:correction`); `log ‖φ_p(iy)‖/y → π` | `Interfaces`, `DifferentialEquation` |
| D | [PhaseMap](modules/PhaseMap.md) | §6.2: `ϱ_p`, Lemmas 6.3–6.5, (6.5)–(6.7) | `PeriodicMap`, `ImageDomain` |
| E | [Amplitudes](modules/Amplitudes.md) | §7.1: (7.1)–(7.10), Lemma 7.1 | `Interfaces` |
| E | [FourierContinuation](modules/FourierContinuation.md) | §7.2–7.3: Lemma 7.2, (7.11)–(7.14), Theorem 1.3 (`thm:analyticity`) | `Amplitudes` |
| E | [Positivity](modules/Positivity.md) | §8: (8.1)–(8.2), formula (1.7) `eq:positive-integral` | `Amplitudes`, `FourierContinuation`, `PeriodicMap`, `PhaseMap` |
| F | [ZeroExpansion](modules/ZeroExpansion.md) | §9, Theorem 1.4 (`thm:radius`), (1.8) | `Interfaces`, `PhaseMap` |
| F | [MassDerivative](modules/MassDerivative.md) | Lemma 5.1 (`e:env:derivative`, (5.1)–(5.3)) | `Interfaces`, `TailEstimate`, `CorrectionLimit` |
| F | [Monotonicity](modules/Monotonicity.md) | §5.2–5.3 ((5.4)–(5.8)), Lemma 5.3, Theorem 1.2 (`thm:monotonicity`, (1.6)) | `MassDerivative`, `ConformalImage` |
| — | `MainTheorems` | Theorems 1.1–1.4 as the frozen propositions `Theorem11`–`Theorem14`; reductions `theorem11_of_inputs`, `theorem12_of_statements` | `Uniqueness`, `Monotonicity`, `FourierContinuation`, `ZeroExpansion` |

## Proof files

The proofs are in `PWExtremals/Proofs/` (module `PWExtremals.Proofs.<Name>`), written in the
implementation phase without changing any statement (see [IMPLEMENTATION.md](IMPLEMENTATION.md)).
The root file `PWExtremals.lean` imports every statement module and every proof file. The main
theorems are assembled in `Proofs/Theorem11.lean` (Theorem 1.1), `Proofs/MainAssembly.lean` and
`Proofs/PhaseRealBoundary.lean` (Theorems 1.2–1.4); their final status is the section "Main
theorems" of [STATUS.md](STATUS.md). The table is generated by `python3 scripts/mkstatus.py` from
the `import` lines and the theorem signatures ("Statements concluded" lists the statements that
some theorem of the file has as its conclusion).

<!-- proof-files:begin -->

| Proof file | Statements concluded (module) | Direct imports |
| --- | --- | --- |
| [`Proofs/Amplitudes.lean`](../PWExtremals/Proofs/Amplitudes.lean) | `AmpTEntireStatement`, `AmpTRegularStatement`, `AmplitudeIdentityStatement`, `AmplitudeLaplaceStatement`, `AmplitudeRepresentationStatement`, `RealAmplitudeStatement` (Amplitudes) | `Proofs.AmplitudesIdentity`, `Proofs.AmplitudesLaplace`, `Proofs.AmplitudesRegular`, `Proofs.AmplitudesConvolution` |
| [`Proofs/AmplitudesConvolution.lean`](../PWExtremals/Proofs/AmplitudesConvolution.lean) | `AmplitudeLaplaceStatement` (Amplitudes) | `Amplitudes` |
| [`Proofs/AmplitudesIdentity.lean`](../PWExtremals/Proofs/AmplitudesIdentity.lean) | `AmplitudeIdentityStatement` (Amplitudes) | `Amplitudes`, `PowerIdentity`, `PeriodicMap` |
| [`Proofs/AmplitudesLaplace.lean`](../PWExtremals/Proofs/AmplitudesLaplace.lean) | `AmplitudeRepresentationStatement`, `RealAmplitudeStatement` (Amplitudes) | `Amplitudes` |
| [`Proofs/AmplitudesRegular.lean`](../PWExtremals/Proofs/AmplitudesRegular.lean) | `AmpTEntireStatement`, `AmpTRegularStatement` (Amplitudes) | `Amplitudes` |
| [`Proofs/BetaIntegral.lean`](../PWExtremals/Proofs/BetaIntegral.lean) | `BetaComparisonStatement`, `BetaIntegrableStatement`, `BetaNegStatement`, `BetaTwoDiffStatement`, `BetaTwoFormulaStatement`, `BetaTwoSecStatement`, `RealBetaGammaStatement`, `RealBetaStrictAntiStatement` (BetaIntegral) | `BetaIntegral` |
| [`Proofs/BoundarySurjectivity.lean`](../PWExtremals/Proofs/BoundarySurjectivity.lean) | `BoundarySurjectivityStatement` (BoundarySurjectivity) | `BoundarySurjectivity` |
| [`Proofs/CauchyTransform.lean`](../PWExtremals/Proofs/CauchyTransform.lean) | `CauchyContinuationStatement`, `CauchyDerivStatement`, `CauchyGrowthExplicitStatement`, `CauchyGrowthStatement`, `CauchyNearZeroStatement`, `OrthogonalityIntegrableStatement`, `SegmentContinuationStatement` (CauchyTransform) | `CauchyTransform` |
| [`Proofs/ConformalImage.lean`](../PWExtremals/Proofs/ConformalImage.lean) | `BoundaryArcStatement`, `BoundaryLimitStatement`, `FrontierClusterStatement` (ConformalImage) | `ConformalImage`, `Proofs.ImageDomain` |
| [`Proofs/ContourKernel.lean`](../PWExtremals/Proofs/ContourKernel.lean) | `ContourKernelStatement` (Positivity) | `Proofs.PhaseQuadrantAsymptotic`, `Proofs.ContourKernelLocal`, `Proofs.Positivity` |
| [`Proofs/ContourKernelLocal.lean`](../PWExtremals/Proofs/ContourKernelLocal.lean) | — (helpers) | `Proofs.PeriodicMap` |
| [`Proofs/CorrectionInHardy.lean`](../PWExtremals/Proofs/CorrectionInHardy.lean) | `CorrectionInHardyStatement` (Monotonicity) | `Proofs.PhaseRealBoundary`, `Proofs.CorrectionInHardyStrip` |
| [`Proofs/CorrectionInHardyLogSin.lean`](../PWExtremals/Proofs/CorrectionInHardyLogSin.lean) | — (helpers) | `Proofs.PeriodicBoundary` |
| [`Proofs/CorrectionInHardyStrip.lean`](../PWExtremals/Proofs/CorrectionInHardyStrip.lean) | — (helpers) | `Monotonicity`, `Proofs.Theorem11`, `Proofs.CorrectionLimit`, `Proofs.CorrectionInHardyLogSin` |
| [`Proofs/CorrectionLimit.lean`](../PWExtremals/Proofs/CorrectionLimit.lean) | `CorrectionLimitComplexStatement`, `CorrectionLimitStatement`, `ImaginaryAxisLogStatement`, `UpperGrowthStatement` (CorrectionLimit) | `CorrectionLimit`, `Proofs.CauchyTransform` |
| [`Proofs/DifferentialEquation.lean`](../PWExtremals/Proofs/DifferentialEquation.lean) | `DifferentialEquationStatement`, `IntegrationByPartsStatement`, `LinearZeroCountOfDensityStatement`, `PartialFractionSummabilityStatement`, `ZeroTermIdentityStatement` (DifferentialEquation) | `DifferentialEquation`, `Proofs.CauchyTransform`, `Proofs.LocalMaximal` |
| [`Proofs/EndpointIntegrability.lean`](../PWExtremals/Proofs/EndpointIntegrability.lean) | `EndpointIntegrabilityStatement` (ZeroExpansion) | `Proofs.PhaseRealBoundary`, `Proofs.EndpointIntegrabilityAux` |
| [`Proofs/EndpointIntegrabilityAux.lean`](../PWExtremals/Proofs/EndpointIntegrabilityAux.lean) | — (helpers) | `ZeroExpansion`, `Proofs.CauchyTransform` |
| [`Proofs/FinalTheorems.lean`](../PWExtremals/Proofs/FinalTheorems.lean) | — (helpers) | `Proofs.Theorem12`, `Proofs.Theorem14`, `Proofs.Formula17`, `Literature.SchwarzReflection`, `Literature.RiemannMapping`, `Literature.Montel`, `Literature.HopfLemma`, `Literature.ConformalEquivalence`, `Literature.HadamardPartialFraction`, `Literature.Herglotz`, `Literature.StieltjesInversion`, `Literature.AreaInequality`, `Literature.UnimodularParseval`, `Literature.Bernstein`, `Literature.CartwrightLevinson`, `Literature.Reproducing` |
| [`Proofs/Formula17.lean`](../PWExtremals/Proofs/Formula17.lean) | `PositiveIntegralStatement` (Positivity) | `Proofs.ContourKernel` |
| [`Proofs/FourierContinuation.lean`](../PWExtremals/Proofs/FourierContinuation.lean) | `AnalyticityStatement`, `ExactCosineStatement`, `ReflectionStatement`, `RemainderVanishesStatement` (FourierContinuation) | `Proofs.Amplitudes`, `Proofs.FourierReflection`, `Proofs.FourierContinuationContour` |
| [`Proofs/FourierContinuationContour.lean`](../PWExtremals/Proofs/FourierContinuationContour.lean) | `ExactCosineStatement`, `RemainderVanishesStatement` (FourierContinuation) | `FourierContinuation` |
| [`Proofs/FourierReflection.lean`](../PWExtremals/Proofs/FourierReflection.lean) | `AnalyticityStatement`, `ReflectionStatement` (FourierContinuation) | `FourierContinuation` |
| [`Proofs/ImageDomain.lean`](../PWExtremals/Proofs/ImageDomain.lean) | `FrontierImageDomainStatement` (ImageDomain) | `ImageDomain` |
| [`Proofs/IntegerCaseHerglotz.lean`](../PWExtremals/Proofs/IntegerCaseHerglotz.lean) | `IntegerCaseHerglotzStatement` (ZeroExpansion) | `Proofs.IntegerCaseHerglotzBoundary` |
| [`Proofs/IntegerCaseHerglotzBoundary.lean`](../PWExtremals/Proofs/IntegerCaseHerglotzBoundary.lean) | — (helpers) | `Proofs.PhaseRealBoundary`, `Proofs.IntegerCaseHerglotzPeriodic`, `Proofs.IntegerCaseHerglotzMeasure` |
| [`Proofs/IntegerCaseHerglotzMeasure.lean`](../PWExtremals/Proofs/IntegerCaseHerglotzMeasure.lean) | — (helpers) | `Proofs.MainAssembly` |
| [`Proofs/IntegerCaseHerglotzPeriodic.lean`](../PWExtremals/Proofs/IntegerCaseHerglotzPeriodic.lean) | — (helpers) | `Proofs.PeriodicBoundary`, `Proofs.PhaseMap` |
| [`Proofs/KeyInequality.lean`](../PWExtremals/Proofs/KeyInequality.lean) | `KeyInequalityStatement` (Monotonicity) | `Proofs.KeyInequalityAux` |
| [`Proofs/KeyInequalityAux.lean`](../PWExtremals/Proofs/KeyInequalityAux.lean) | — (helpers) | `Monotonicity`, `Proofs.KeyInequalityGeometry`, `Proofs.PhaseQuadrant`, `Proofs.ConformalImage` |
| [`Proofs/KeyInequalityGeometry.lean`](../PWExtremals/Proofs/KeyInequalityGeometry.lean) | — (helpers) | `Proofs.ImageDomain` |
| [`Proofs/LocalCauchy.lean`](../PWExtremals/Proofs/LocalCauchy.lean) | `CauchyBoundaryContinuityStatement`, `LocalConstLargePosStatement`, `LocalExpansionLargeStatement`, `LocalExpansionOneStatement`, `LocalExpansionSmallStatement`, `LocalIntegralAStatement`, `LocalJDivisionStatement`, `LocalJOneStatement`, `LocalJSmallStatement`, `LocalZeroLimitStatement`, `VerticalLimitStatement` (LocalCauchy) | `LocalCauchy`, `Proofs.CauchyTransform` |
| [`Proofs/LocalMaximal.lean`](../PWExtremals/Proofs/LocalMaximal.lean) | `LocalBoundStatement`, `LocalHolderStatement`, `PeetreBoundedStatement`, `PeetreHolderStatement`, `PeetreStatement` (LocalMaximal) | `LocalMaximal`, `TailEstimate` |
| [`Proofs/MainAssembly.lean`](../PWExtremals/Proofs/MainAssembly.lean) | `AmplitudeRepresentationStatement` (Amplitudes); `BoundaryArcStatement` (ConformalImage); `AnalyticityStatement` (FourierContinuation); `PhaseSplittingStatement`, `TipPreimageStatement` (PhaseMap); `ZeroEnumerationExistsStatement` (SimpleZeros); `ZeroExpansionStatement` (ZeroExpansion) | `Proofs.Theorem11`, `Proofs.MassDerivative`, `Proofs.Monotonicity`, `Proofs.CorrectionLimit`, `Proofs.FourierContinuation`, `Proofs.Amplitudes`, `Proofs.PhaseSplitting`, `Proofs.PhaseMap`, `Proofs.PeriodicMap`, `Proofs.PeriodicBoundary`, `Proofs.ZeroExpansion`, `Proofs.ConformalImage`, `Proofs.ImageDomain`, `Proofs.LocalCauchy`, `Proofs.ShiftedBoundary`, `Proofs.PhaseQuadrant` |
| [`Proofs/MassDerivative.lean`](../PWExtremals/Proofs/MassDerivative.lean) | `ExponentRegularityStatement`, `ExtremalContinuityOfInputsStatement`, `LebesgueRangeOfTailStatement`, `MassDerivativeStatement` (MassDerivative) | `MassDerivative` |
| [`Proofs/Monotonicity.lean`](../PWExtremals/Proofs/Monotonicity.lean) | `ArgBoundaryValuesStatement`, `BridgePositivityStatement`, `EntropyPositivityStatement`, `IntervalPositivityStatement`, `MonotonicityStatement` (Monotonicity) | `Monotonicity`, `Proofs.MassDerivative` |
| [`Proofs/PeriodicBoundary.lean`](../PWExtremals/Proofs/PeriodicBoundary.lean) | `PeriodicBoundaryArcStatement`, `PeriodicBoundaryCorrespondenceStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicImageStatement`, `PeriodicMapsToStatement` (PeriodicMap) | `Proofs.PeriodicMap`, `Proofs.LocalCauchy`, `Proofs.ImageDomain`, `Proofs.BoundarySurjectivity` |
| [`Proofs/PeriodicMap.lean`](../PWExtremals/Proofs/PeriodicMap.lean) | `LogSinPiStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicHAsymptoticStatement`, `PeriodicHDifferentiableStatement`, `PeriodicHImPosStatement`, `PeriodicHPeriodicStatement`, `PeriodicHReflectStatement`, `PeriodicImageStatement`, `PeriodicODEStatement`, `PeriodicPowerIdentityStatement`, `PeriodizationStatement`, `UpsilonAsymptoticStatement`, `UpsilonEqOnStatement`, `UpsilonExistsStatement`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`, `UpsilonInjOnStatement`, `UpsilonMonotoneStatement`, `UpsilonQuasiPeriodicStatement` (PeriodicMap) | `Proofs.PeriodicMapAux`, `Univalence` |
| [`Proofs/PeriodicMapAux.lean`](../PWExtremals/Proofs/PeriodicMapAux.lean) | — (helpers) | `PeriodicMap`, `CauchyTransform` |
| [`Proofs/PhaseMap.lean`](../PWExtremals/Proofs/PhaseMap.lean) | `BorelLaplaceStatement`, `CosineTransformStatement`, `LaplaceFromSplittingStatement`, `LaplaceRepresentationResonantStatement`, `LaplaceRepresentationStatement`, `OddBorelStatement`, `OddLaurentStatement`, `PhaseAxisResonantStatement`, `PhaseContinuationStatement`, `PhaseDistortionStatement`, `PhaseDomainThreeHalvesStatement`, `PhaseMapHolomorphicStatement`, `TipPreimageStatement` (PhaseMap) | `PhaseMap`, `CauchyTransform`, `Univalence`, `ConformalImage`, `Proofs.PeriodicMap` |
| [`Proofs/PhaseQuadrant.lean`](../PWExtremals/Proofs/PhaseQuadrant.lean) | `PhaseDomainQuadrantStatement` (PhaseMap) | `Proofs.PhaseMap`, `Proofs.ShiftedBoundary`, `Proofs.ImageDomain` |
| [`Proofs/PhaseQuadrantAsymptotic.lean`](../PWExtremals/Proofs/PhaseQuadrantAsymptotic.lean) | `PhaseQuadrantAsymptoticStatement` (PhaseMap) | `Proofs.PhaseRealBoundary` |
| [`Proofs/PhaseRealBoundary.lean`](../PWExtremals/Proofs/PhaseRealBoundary.lean) | `PhaseRealBoundaryStatement` (PhaseMap) | `Proofs.MainAssembly` |
| [`Proofs/PhaseSplitting.lean`](../PWExtremals/Proofs/PhaseSplitting.lean) | `LaplaceRepresentationResonantStatement`, `LaplaceRepresentationStatement`, `PhaseContinuationStatement`, `PhaseSplittingStatement` (PhaseMap) | `Proofs.PhaseMap`, `Proofs.PhaseSplittingKernel`, `Proofs.PhaseSplittingFourier`, `Proofs.PhaseSplittingLaurent` |
| [`Proofs/PhaseSplittingFourier.lean`](../PWExtremals/Proofs/PhaseSplittingFourier.lean) | — (helpers) | `Basic` |
| [`Proofs/PhaseSplittingKernel.lean`](../PWExtremals/Proofs/PhaseSplittingKernel.lean) | — (helpers) | `Proofs.PhaseMap` |
| [`Proofs/PhaseSplittingLaurent.lean`](../PWExtremals/Proofs/PhaseSplittingLaurent.lean) | — (helpers) | `Basic` |
| [`Proofs/Positivity.lean`](../PWExtremals/Proofs/Positivity.lean) | `AbsolutelyMonotoneStatement`, `ContourIdentityStatement`, `PositiveIntegralStatement` (Positivity) | `Positivity` |
| [`Proofs/PowerIdentity.lean`](../PWExtremals/Proofs/PowerIdentity.lean) | `AroundZeroStatement`, `BoundaryCurveStatement`, `BoundaryRelationStatement`, `LogBranchExistsStatement`, `LogFormulaStatement`, `NegativeIntervalStatement`, `NormalizedPrimitiveBigOStatement`, `NormalizedPrimitiveExistsStatement`, `PositiveIntervalStatement`, `PrimitiveContinuationStatement`, `UpperHalfPlanePrimitiveStatement`, `ZeroArgLimitStatement`, `ZeroCornerLimitStatement`, `ZeroImWLimitStatement`, `ZeroLimitExistsStatement` (PowerIdentity) | `PowerIdentity` |
| [`Proofs/RegularizedIdentity.lean`](../PWExtremals/Proofs/RegularizedIdentity.lean) | `RegularizedIdentityStatement` (Monotonicity) | `Monotonicity`, `Uniqueness`, `Proofs.CauchyTransform`, `Proofs.PowerIdentity`, `Proofs.Monotonicity` |
| [`Proofs/ShiftedBoundary.lean`](../PWExtremals/Proofs/ShiftedBoundary.lean) | `ShiftedMapBoundaryCorrespondenceStatement` (ConformalImage) | `ConformalImage`, `Proofs.PowerIdentity`, `Proofs.CauchyTransform`, `Proofs.ImageDomain` |
| [`Proofs/SimpleZeros.lean`](../PWExtremals/Proofs/SimpleZeros.lean) | `RealZerosStatement`, `SimpleZerosStatement`, `ZeroDensityStatement`, `ZeroEnumerationExistsStatement`, `ZeroSplitDecreaseStatement`, `ZeroSplitMemStatement` (SimpleZeros) | `SimpleZeros`, `Proofs.BetaIntegral` |
| [`Proofs/Theorem11.lean`](../PWExtremals/Proofs/Theorem11.lean) | `ConformalDataStatement` (Uniqueness) | `MainTheorems`, `Proofs.Uniqueness`, `Proofs.PowerIdentity`, `Proofs.SimpleZeros`, `Proofs.BoundarySurjectivity`, `Proofs.DifferentialEquation`, `Proofs.LocalCauchy`, `Proofs.LocalMaximal`, `Proofs.CauchyTransform` |
| [`Proofs/Theorem12.lean`](../PWExtremals/Proofs/Theorem12.lean) | — (helpers) | `Proofs.PhaseRealBoundary`, `Proofs.RegularizedIdentity`, `Proofs.CorrectionInHardy`, `Proofs.KeyInequality` |
| [`Proofs/Theorem14.lean`](../PWExtremals/Proofs/Theorem14.lean) | — (helpers) | `Proofs.IntegerCaseHerglotz`, `Proofs.EndpointIntegrability` |
| [`Proofs/Theorem14NonInteger.lean`](../PWExtremals/Proofs/Theorem14NonInteger.lean) | `EndpointIntegrabilityStatement`, `ZeroExpansionStatement` (ZeroExpansion) | `Proofs.PhaseRealBoundary` |
| [`Proofs/Unconditional.lean`](../PWExtremals/Proofs/Unconditional.lean) | — (helpers) | `Proofs.FinalTheorems`, `Literature.ExtremalExistence`, `Literature.UniquenessOneLe`, `Literature.MultiplicityBound`, `Literature.Orthogonality`, `Literature.BoundedImaginaryPart`, `Literature.ExtendedMinimumPrinciple`, `Literature.HardyPoisson` |
| [`Proofs/Uniqueness.lean`](../PWExtremals/Proofs/Uniqueness.lean) | `CauchyGExpansionStatement`, `ConformalDataStatement` (Uniqueness) | `Uniqueness`, `Proofs.ConformalImage` |
| [`Proofs/ZeroExpansion.lean`](../PWExtremals/Proofs/ZeroExpansion.lean) | `HerglotzExpansionStatement`, `HerglotzRadiusStatement`, `LaplaceExpansionStatement`, `LaplaceRadiusStatement`, `PhaseNotAnalyticStatement`, `ZeroExpansionStatement` (ZeroExpansion) | `ZeroExpansion`, `SimpleZeros`, `Proofs.ZeroExpansionAux`, `Proofs.ZeroExpansionPhase`, `Proofs.AmplitudesLaplace` |
| [`Proofs/ZeroExpansionAux.lean`](../PWExtremals/Proofs/ZeroExpansionAux.lean) | — (helpers) | `ZeroExpansion` |
| [`Proofs/ZeroExpansionPhase.lean`](../PWExtremals/Proofs/ZeroExpansionPhase.lean) | — (helpers) | `Proofs.ZeroExpansionAux` |

<!-- proof-files:end -->

## Other blueprint files

- [CONVENTIONS.md](CONVENTIONS.md): rules for Lean files and module guides.
- [STATUS.md](STATUS.md): the implementation ledger (status of the main theorems; for every
  statement, the theorem and file proving it and its hypotheses; the open statements; the
  literature inputs with their sources).
- `staging/`: the groups' notebook candidates and shared proposals, as received.
- `reviews/`: the independent reviews of the six groups (`A.md` to `F.md`), with their required
  changes and verdicts on the staging entries. Their required changes were applied to the
  scaffold of 9–10 December 2026; the guides (§6) and the ledger record what remains open.
- [IMPLEMENTATION.md](IMPLEMENTATION.md): rules of the implementation phase.
- [NOTEBOOK.md](NOTEBOOK.md): the formalization notebook of mistakes, gaps, clarifications and
  simplifications found in the source (from `staging/`, the reviews, §6 of each guide and the
  implementation phase); `fixed/PW_extremals_unifiedv2_fixed.pdf` is the corrected paper that
  incorporates it.
- The repository [README](../README.md): overview, build and verification instructions.
