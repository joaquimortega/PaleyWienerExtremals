/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.Theorem11
public import PWExtremals.Proofs.MassDerivative
public import PWExtremals.Proofs.Monotonicity
public import PWExtremals.Proofs.CorrectionLimit
public import PWExtremals.Proofs.FourierContinuation
public import PWExtremals.Proofs.Amplitudes
public import PWExtremals.Proofs.PhaseSplitting
public import PWExtremals.Proofs.PhaseMap
public import PWExtremals.Proofs.PeriodicMap
public import PWExtremals.Proofs.PeriodicBoundary
public import PWExtremals.Proofs.ZeroExpansion
public import PWExtremals.Proofs.ConformalImage
public import PWExtremals.Proofs.ImageDomain
public import PWExtremals.Proofs.LocalCauchy
public import PWExtremals.Proofs.ShiftedBoundary
public import PWExtremals.Proofs.PhaseQuadrant

/-!
# Theorems 1.2, 1.3 and 1.4 from the literature inputs and the open targets

Assembly of the three remaining main theorems of `MainTheorems`, in the style of
`theorem11_of_literature` (`Proofs.Theorem11`). Every hypothesis of the final theorems is either

* an external **literature input** (`...Input`, a result cited from the literature), or
* an **open formalization target** (`...Statement`, a result of the paper that no module proves
  yet), listed separately in the signature and in the docstring.

Every other ingredient is a proved result of the modules:

* §§2–3 for every `p > 0` (`MainAssemblyAux.sectionThree`): real simple zeros, the differential
  equation (3.2), `W_p`, the power identity (3.14), the boundary relations (3.15), the boundary
  curves (3.17)–(3.18) and Lemma 3.5 (with the local expansions (3.6)–(3.8) in the three regimes
  `p < 1`, `p = 1`, `p > 1`); Theorem 3.6 (`conformalImage_of_inputs`) from Lemma 3.7;
* Theorem 1.1 (`theorem11_of_literature`), hence the evenness of `φ_p` and (4.4);
* Lemma 5.1 (`massDerivative`), Lemma 5.2 (`correctionLimit`), §5.3 (`intervalPositivity`,
  `bridgePositivity`, `argBoundaryValues`) and the boundary correspondence of `Ψ_p`
  (`shiftedMapBoundaryCorrespondence`);
* §6: `Υ_p` and `Υ_p(ℍ) = Σ_p` (`periodicImage_of_inputs`), the phase map and Lemmas 6.4–6.5
  (`phaseSplitting_of_realBoundary`, `laplaceRepresentation_of_splitting`, the resonant case and
  `phaseContinuation_of_splitting`), Lemma 6.3 (`phaseDomainQuadrant`, `Proofs.PhaseQuadrant`);
* §7: the amplitude identity and Lemma 7.1 (`amplitudeIdentity`, `amplitudeRepresentation`,
  `realAmplitude`) and Theorem 1.3 from them (`analyticity`); the envelope
  (`envelopeBound_of_realAmplitude`);
* §9: `zeroExpansion_of_data` and `phaseNotAnalytic`.

The literature inputs indexed by `p` (`MultiplicityBoundInput`, `OrthogonalityInput`) are now
used for every `p > 0` (Theorem 1.1 used them only for `p < 1`), since §§3–7 are needed in the
whole range. Open targets indexed by `p` are assumed only in the range where they are used.

## Main results

* `theorem13_of_literature`: Theorem 1.3; one open target, `PhaseRealBoundaryStatement`.
* `theorem14_of_literature`: Theorem 1.4; open targets `PhaseRealBoundaryStatement` (only for
  `2/p ∉ ℕ`), `IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement` (only for
  `2/p ∈ ℕ`).
* `theorem12_of_literature`: Theorem 1.2; open targets `PhaseRealBoundaryStatement`,
  `RegularizedIdentityStatement`, `CorrectionInHardyStatement` and `KeyInequalityStatement`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace MainAssemblyAux

/-! ### The literature inputs of §§2–6 for one exponent -/

/-- The literature inputs used for one exponent `p > 0` by Lemma 2.3, §3, Theorem 3.6, Lemma 5.2
and the periodic map of §6, bundled to shorten the signatures of the helpers. -/
structure LiteratureInputs (p : ℝ) : Prop where
  multiplicity : MultiplicityBoundInput p
  orthogonality : ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ
  cartwrightLevinson : CartwrightLevinsonInput
  reproducing : ReproducingInput
  bernstein : BernsteinInput
  hadamard : HadamardPartialFractionInput
  riemannMapping : RiemannMappingInput
  parseval : UnimodularParsevalInput
  area : AreaInequalityInput
  herglotz : HerglotzRepresentationInput

/-! ### Section 3 for every `p > 0` -/

/-- The hypothesis of `zeroArgLimit` in the three regimes: (3.6) for `p < 1`, (3.7) for `p = 1`
and (3.8) for `p > 1`, at a real zero `t`. -/
theorem localExpansions {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hO : OrthogonalityInput p φ)
    {t : ℝ} (ht : φ t = 0) :
    (p < 1 → LocalExpansionSmallStatement p φ t) ∧ (p = 1 → LocalExpansionOneStatement φ t) ∧
      (1 < p → LocalExpansionLargeStatement p φ t) := by
  refine ⟨fun h1 ↦ localExpansionSmall hp h1 hφ hreal hZ hO ht, fun h1 ↦ ?_,
    fun h1 ↦ localExpansionLarge h1 hφ hreal hZ hO ht⟩
  subst h1
  exact localExpansionOne hφ hreal hZ hO ht

/-- The data of §3 for an extremal function `φ` and a normalized primitive `W` (any `p > 0`):
realness and simplicity of the zeros, the continuation of `G_p`, the differential equation
(3.2), a branch `L` of `log φ` with the formula of `W_p`, the power identity (3.14), the boundary
relations (3.15), the boundary values on the intervals between zeros, Lemma 3.5 at the zeros and
the boundary curves (3.17)–(3.18). -/
structure SectionThree (p : ℝ) (φ W : ℂ → ℂ) : Prop where
  real : ∀ x : ℝ, (φ x).im = 0
  simpleZeros : RealSimpleZeros φ
  continuation : CauchyContinuationStatement p φ
  ode : DifferentialEquationStatement p φ
  logBranch : ∃ L : ℂ → ℂ, IsLogBranch φ L ∧ LogFormulaStatement p φ W L
  powerIdentity : PowerIdentity p φ W
  relation : BoundaryRelationStatement p φ W
  positive : ∀ τ : ℕ → ℝ, ZeroEnumeration φ τ → PositiveIntervalStatement p φ W τ
  negative : ∀ σ : ℕ → ℝ, ZeroEnumeration (fun z ↦ φ (-z)) σ → NegativeIntervalStatement p φ W σ
  zeroArg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t
  curve : ∀ τ σ : ℕ → ℝ, ZeroEnumeration φ τ → ZeroEnumeration (fun z ↦ φ (-z)) σ →
    BoundaryCurveStatement p W τ σ

/-- §§2–3 for every `p > 0` and every normalized primitive `W` (the chain of
`Theorem11Aux.exists_normalizedPrimitive_data`, extended to `p ≥ 1` by the local expansions
(3.7)–(3.8)). -/
theorem sectionThree {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ W : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W) : SectionThree p φ W := by
  have hreal : ∀ x : ℝ, (φ x).im = 0 := hφ.im_eq_zero hp
  have hO := hI.orthogonality φ hφ
  have hZ : RealSimpleZeros φ := realSimpleZeros hp hI.multiplicity hφ
  have hd : CauchyDerivStatement p φ := hasDerivAt_cauchyG hφ
  have h0 : CauchyNearZeroStatement p φ := cauchyNearZero hp hφ hreal
  have hc : CauchyContinuationStatement p φ := cauchyContinuation hp hφ hreal
  have hcount : LinearZeroCountStatement φ :=
    linearZeroCountOfDensity (zeroDensity hp hI.multiplicity hI.cartwrightLevinson) φ hφ
      (Theorem11Aux.finite_zeros_abs_le hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero))
  have hode : DifferentialEquationStatement p φ :=
    differentialEquation hp hφ hreal (hφ.deriv_zero hp) hZ
      (localBound hp hI.reproducing hI.bernstein φ hφ) hcount hO hI.hadamard
  have harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t := fun _ ht ↦
    zeroArgLimit hp hφ hreal hZ ht (localExpansions hp hφ hreal hZ hO ht) hc
  obtain ⟨L, hL⟩ := logBranchExists hφ.1.1 hφ.1.2 hZ
  have hF : LogFormulaStatement p φ W L := logFormula hp hφ hW hL hd hode h0
  have hrel : BoundaryRelationStatement p φ W := boundaryRelation hp hφ hreal hZ hW hL hF hc
  exact
    { real := hreal
      simpleZeros := hZ
      continuation := hc
      ode := hode
      logBranch := ⟨L, hL, hF⟩
      powerIdentity := powerIdentity_of_logFormula hL hF (hφ.extremalValue_pos hp)
        fun _ hz ↦ PowerIdentityAux.cauchyG_ne_zero hp hφ hz
      relation := hrel
      positive := fun _ hτ ↦ positiveInterval hp hφ hreal hZ hτ hW hL hF hc
      negative := fun _ hσ ↦ negativeInterval hp hφ hreal hZ hσ hW hL hF hc
      zeroArg := harg
      curve := fun _ _ hτ hσ ↦ boundaryCurve hp hφ hτ hσ hrel (aroundZero hp hφ hW h0 hc)
        (positiveInterval hp hφ hreal hZ hτ hW hL hF hc)
        (negativeInterval hp hφ hreal hZ hσ hW hL hF hc) harg }

/-- A normalized primitive `W_p` exists. -/
theorem exists_normalizedPrimitive {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W :=
  normalizedPrimitiveExists hp hφ (hasDerivAt_cauchyG hφ) (cauchyNearZero hp hφ (hφ.im_eq_zero hp))

/-- The zeros of an extremal function can be enumerated (from (2.7)). -/
theorem zeroEnumerationExists {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) :
    ZeroEnumerationExistsStatement p :=
  zeroEnumerationExists_of hp (zeroDensity hp hI.multiplicity hI.cartwrightLevinson)

/-- The boundary arcs of `Ψ_p` (Lemma 3.5 in the coordinates of `ImageDomain`). -/
theorem boundaryArc_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ W : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W) : BoundaryArcStatement p φ W := by
  have D := sectionThree hp hI hφ hW
  obtain ⟨τ, hτ, -⟩ := zeroEnumerationExists hp hI φ hφ
  obtain ⟨σ, hσ, -⟩ := (zeroEnumerationExists hp hI).reflect hφ
  exact boundaryArc_of_boundaryCurve hτ hσ D.relation (D.curve τ σ hτ hσ)

/-- Theorem 3.6: `Ψ_p` maps `ℍ` conformally onto `Δ_p`, for every `p > 0`. -/
theorem conformalImage_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ W : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W) : ConformalImage p W :=
  conformalImage_of_boundaryArc hp hφ hW (boundaryArc_of_inputs hp hI hφ hW)
    (boundarySurjectivity hI.riemannMapping hI.parseval hI.area)

/-- The point `a_p` of Lemma 6.3 exists. -/
theorem tipPreimage_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) :
    TipPreimageStatement p :=
  tipPreimage_of_boundaryArc fun _ _ hφ _ hW _ ↦ boundaryArc_of_inputs hp hI hφ hW

/-- Lemma 5.2 for every extremal function. -/
theorem correctionLimit_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ : ℂ → ℂ}
    (hφ : IsExtremal p φ) : CorrectionLimit p φ := by
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have D := sectionThree hp hI hφ hW
  obtain ⟨L, hL, -⟩ := D.logBranch
  exact correctionLimit hI.herglotz p hp φ L hφ D.real (hφ.norm_le_one hp) hL D.ode

/-- `Υ_p(ℍ) = Σ_p` for the explicit periodic map. -/
theorem periodicImage_upsilon {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) :
    PeriodicImage p (periodicUpsilon p) :=
  PeriodicBoundaryAux.periodicImage_of_inputs p hI.riemannMapping hI.parseval hI.area hp _
    (upsilonExists p hp)

/-! ### Section 6 for one exponent -/

/-- The representation (6.5)–(6.6) at one exponent, from Lemma 6.3 (`phaseDomainQuadrant`) and
the real boundary values of the phase map (with a zero enumeration from (2.7)). -/
theorem phaseSplitting_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hRB : PhaseRealBoundaryStatement p) :
    PhaseSplittingStatement p := by
  intro _ φ W Υ ρ a hφ hev hW hcorr hconf hax hΥ hImg hρ ha htip
  obtain ⟨τ, hτ, -⟩ := zeroEnumerationExists hp hI φ hφ
  refine phaseSplitting_of_realBoundary hS hp hφ hev hW hcorr hax hΥ hImg hρ ha
    (phaseDomainQuadrant p hp φ W a hφ hev hW hconf hax ha htip) fun x hx ↦ ?_
  obtain ⟨r, hr, -⟩ := hRB hp φ W Υ ρ a τ hφ hev hτ hW hcorr hconf hax hΥ hImg hρ ha htip x hx
  exact ⟨r, hr⟩

/-- An entire Laplace density of exponential type at most `a` is a Laplace kernel (the bound of
`LaplaceEntire.laplaceRepresentation`, kept with the same kernel `B`). -/
theorem isLaplaceKernel_of_entire {a : ℝ} (ha : 0 ≤ a) {B : ℂ → ℂ} (hd : Differentiable ℂ B)
    (hev : ∀ ξ, B (-ξ) = B ξ) (hconj : ∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ))
    (hb : ∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) :
    IsLaplaceKernel a B := by
  refine ⟨hd.differentiableOn, hev, hconj, fun ε hε δ _ _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb ε hε
  refine ⟨max C 0 * Real.exp ((a + ε) * δ), fun ξ hξ ↦ ?_⟩
  have hn : ‖ξ‖ ≤ |ξ.re| + δ := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
  have _hae : 0 ≤ a + ε := by linarith
  calc ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖) := hC ξ
    _ ≤ max C 0 * Real.exp ((a + ε) * (|ξ.re| + δ)) := by
        gcongr
        exact le_max_left _ _
    _ = max C 0 * Real.exp ((a + ε) * δ) * Real.exp ((a + ε) * |ξ.re|) := by
        rw [mul_add, Real.exp_add]; ring

/-! ### Section 7 -/

/-- Lemma 7.1 (7.4) for a phase map `ρ` on `Ω_p` with a Laplace kernel, from the amplitude
identity (7.1) on `Ω_p`, given a quarter-plane `{Re z > R, Im z > 0}` inside `Ω_p`. -/
theorem amplitudeRepresentation_of_phaseMap {p a : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    {φ W ρ B : ℂ → ℂ} (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hρ : IsPhaseMap p W (periodicUpsilon p) ρ (phaseDomain p W))
    (hB : IsLaplaceKernel a B) (hρB : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hR : ∃ R : ℝ, {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ phaseDomain p W) :
    AmplitudeRepresentationStatement p φ ρ := by
  have D := sectionThree hp hI hφ hW
  obtain ⟨L, hL, hF⟩ := D.logBranch
  have hΥ := upsilonExists p hp
  obtain ⟨hΩ, hρd⟩ := phaseMapHolomorphic p hp φ W _ ρ hW hΥ (periodicImage_upsilon hp hI) hρ
  exact amplitudeRepresentation hp hφ.1.1.1.1 hB hρB
    (amplitudeIdentity hp (hφ.extremalValue_pos hp) (ellP_pos hp) hW hΥ hL hF (upsilonEqOn p)
      logSinPi_spec hρ hΩ hρd (fun _ hz ↦ im_cauchyG_pos hp hφ hz) (periodicHImPos p hp)) hR

/-- The data of §§6–7 for an extremal function: a phase map with a Laplace kernel `B` (entire of
exponential type in the resonant case `2/p ∈ ℕ`) and the amplitude representation (7.4). -/
theorem amplitudeData {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hRB : PhaseRealBoundaryStatement p) (hU : UniqueExtremal p)
    {φ : ℂ → ℂ}
    (hφ : IsExtremal p φ) :
    ∃ (a : ℝ) (ρ B : ℂ → ℂ), IsLaplaceKernel a B ∧
      (∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) ∧ AmplitudeRepresentationStatement p φ ρ ∧
      ((∃ N : ℕ, 2 / p = N) → ∃ c : ℝ, HasExpTypeLE B c) := by
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hcorr := correctionLimit_of_inputs hp hI hφ
  have hΥ := upsilonExists p hp
  have hImg := periodicImage_upsilon hp hI
  have hT := tipPreimage_of_inputs hp hI
  have hQ : PhaseDomainQuadrantStatement p := phaseDomainQuadrant p
  have hSplit := phaseSplitting_of_inputs hp hI hS hRB
  obtain ⟨a₀, ha₀, htip⟩ := hT hp φ W hφ hev hW hCI
  have hR : ∃ R : ℝ, {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ phaseDomain p W :=
    ⟨a₀, fun z hz ↦ hQ hp φ W a₀ hφ hev hW hCI hax ha₀ htip
      ⟨by linarith [hz.1], hz.2, by linarith [hz.1, Complex.re_le_norm z]⟩⟩
  by_cases hN : ∃ N : ℕ, 2 / p = N
  · obtain ⟨a, ha, ρ, hρ, B, hBd, hev', hconj, hb, hρB⟩ :=
      laplaceRepresentationResonant_of_splitting hSplit hT hQ (phaseAxisResonant p) hp hN φ W _
        hφ hev hW hcorr hCI hax hΥ hImg
    have hB : IsLaplaceKernel a B := isLaplaceKernel_of_entire ha.le hBd hev' hconj hb
    exact ⟨a, ρ, B, hB, hρB, amplitudeRepresentation_of_phaseMap hp hI hφ hW hρ hB hρB hR,
      fun _ ↦ ⟨a, hBd, hb⟩⟩
  · obtain ⟨a, -, ρ, hρ, hL⟩ :=
      laplaceRepresentation_of_splitting hSplit hT hp φ W _ hφ hev hW hcorr hCI hax hΥ hImg
    obtain ⟨B, hB, hρB⟩ := hL.exists_isLaplaceKernel
    exact ⟨a, ρ, B, hB, hρB, amplitudeRepresentation_of_phaseMap hp hI hφ hW hρ hB hρB hR,
      fun h ↦ absurd h hN⟩

/-- Theorem 1.3 for one extremal function. -/
theorem analyticity_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hRB : PhaseRealBoundaryStatement p) (hU : UniqueExtremal p)
    {φ : ℂ → ℂ} (hφ : IsExtremal p φ) : AnalyticityStatement p φ := by
  obtain ⟨a, ρ, B, hB, hρB, hA, hint⟩ := amplitudeData hp hI hS hRB hU hφ
  refine analyticity hp hφ (hU.even hφ) (hφ.extremalValue_pos hp) (ellP_pos hp) hB hρB hA
    fun hN ↦ ?_
  obtain ⟨c, hc⟩ := hint hN
  exact ⟨B, c, hc, fun _ _ ↦ rfl⟩

/-- The envelope `sup x² |φ_p(x)|^p < ∞` from the real amplitude formula of §7.1. -/
theorem envelopeBound_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hRB : PhaseRealBoundaryStatement p) (hU : UniqueExtremal p)
    {φ : ℂ → ℂ} (hφ : IsExtremal p φ) : EnvelopeBound p φ := by
  obtain ⟨a, ρ, B, hB, hρB, hA, -⟩ := amplitudeData hp hI hS hRB hU hφ
  exact envelopeBound_of_realAmplitude hp (hφ.norm_le_one hp) (hU.even hφ)
    (realAmplitude hp hB hρB hA)

/-! ### Section 9 -/

/-- Theorem 1.4 for one exponent: the phase statement is used only for `2/p ∉ ℕ`, the
integer-case statements only for `2/p ∈ ℕ`. -/
theorem zeroExpansion_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hSt : StieltjesInversionInput) (hU : UniqueExtremal p)
    (hRB : (∀ N : ℕ, 2 / p ≠ N) → PhaseRealBoundaryStatement p)
    (hIC : (∃ N : ℕ, 2 / p = N) → IntegerCaseHerglotzStatement p)
    (hEI : (∃ N : ℕ, 2 / p = N) → EndpointIntegrabilityStatement p) :
    ZeroExpansionStatement p := by
  have hEI' : EndpointIntegrabilityStatement p := fun φ τ m hp' hN ↦ hEI hN φ τ m hp' hN
  have hΥ := upsilonExists p hp
  have hImg := periodicImage_upsilon hp hI
  refine zeroExpansion_of_data hp hEI' (fun hN φ τ hφ hτ ↦ ?_) (fun hN φ τ hφ hτ ↦ ?_)
  · obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
    have hCI := conformalImage_of_inputs hp hI hφ hW
    obtain ⟨N, hN'⟩ := hN
    have hN0 : 0 < N := by
      have h2p : (0 : ℝ) < 2 / p := by positivity
      rw [hN'] at h2p
      exact_mod_cast h2p
    exact hIC ⟨N, hN'⟩ φ W _ τ hp ⟨N, hN'⟩ hφ hU hτ hW hCI hΥ hImg
      ((periodicDomain_subset_imageDomain_iff hp).2 ⟨N, hN0, hN'⟩)
      (shiftedMapBoundaryCorrespondence p φ W hp hφ hW hCI)
      (PeriodicBoundaryAux.hasBoundaryCorrespondence_upsilon hp hΥ) (periodicBoundaryArc p)
      hI.herglotz hS hSt
  · obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
    have hev : ∀ z, φ (-z) = φ z := hU.even hφ
    have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
    have hCI := conformalImage_of_inputs hp hI hφ hW
    have hPC : PhaseContinuationStatement p :=
      phaseContinuation_of_splitting (phaseSplitting_of_inputs hp hI hS (hRB hN))
        (tipPreimage_of_inputs hp hI) (phaseDomainQuadrant p) (hRB hN)
    obtain ⟨a, -, ρ, hρ, hquad, hL, -, hInt⟩ :=
      hPC hp φ W _ τ hφ hev hτ hW (correctionLimit_of_inputs hp hI hφ) hCI hax hΥ hImg
    exact ⟨a, ρ, hL, hInt,
      phaseNotAnalytic p φ W _ ρ (phaseDomain p W) a hp hN hφ hW hCI hax hΥ hImg hρ hquad hL⟩

/-! ### Section 5: the boundary function `g = G_p(· + i0)` -/

/-- If `F(z)` has a limit as `z → x` in `ℍ`, it is the boundary value `F(x + i0)`. -/
theorem tendsto_boundaryValue {F : ℂ → ℂ} {x : ℝ}
    (h : ∃ c : ℂ, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)) :
    Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue F x)) := by
  obtain ⟨c, hc⟩ := h
  rwa [boundaryValue_eq_of_tendsto hc]

/-- A function on `ℍ` with a limit at every real point has a continuous boundary function. -/
theorem continuous_boundaryValue {F : ℂ → ℂ}
    (h : ∀ x : ℝ, ∃ c : ℂ, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)) :
    Continuous (boundaryValue F) := by
  have hsub : range ((↑) : ℝ → ℂ) ⊆ closure upperHalfPlane := by
    rintro _ ⟨x, rfl⟩
    exact mem_closure_iff_nhdsWithin_neBot.2 (nhdsWithin_upperHalfPlane_neBot x)
  have hc : ContinuousOn (extendFrom upperHalfPlane F) (range ((↑) : ℝ → ℂ)) :=
    continuousOn_extendFrom hsub (by rintro _ ⟨x, rfl⟩; exact h x)
  have heq : boundaryValue F = extendFrom upperHalfPlane F ∘ ((↑) : ℝ → ℂ) := by
    funext x
    obtain ⟨c, hc'⟩ := h x
    have := nhdsWithin_upperHalfPlane_neBot x
    rw [boundaryValue_eq_of_tendsto hc']
    exact tendsto_nhds_unique hc' (tendsto_extendFrom ⟨c, hc'⟩)
  rw [heq]
  exact hc.comp_continuous continuous_ofReal fun x ↦ mem_range_self x

/-- `Im G_p(x + i0) = π x² |φ_p(x)|^p` at every real `x`: by the continuation of `G_p` off the
zeros, and since `G_p(x + i0) = 0` at the zeros (Lemma 3.2). -/
theorem im_boundaryValue_cauchyG {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hO : OrthogonalityInput p φ)
    (hc : CauchyContinuationStatement p φ) (x : ℝ) :
    (boundaryValue (cauchyG p φ) x).im = Real.pi * x ^ 2 * ‖φ (x : ℂ)‖ ^ p := by
  by_cases h0 : φ x = 0
  · have hl := localZeroLimit hp hφ hreal hZ hO h0
    have hsh : Tendsto (fun z : ℂ ↦ z - x) (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝[upperHalfPlane] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun z : ℂ ↦ z - x) (𝓝 (x : ℂ)) (𝓝 ((x : ℂ) - x)) :=
          tendsto_id.sub tendsto_const_nhds
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : 0 < z.im := hz
        change 0 < (z - x).im
        simpa using hz'
    have h2 : Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 0) :=
      (hl.comp hsh).congr fun z ↦ by simp
    rw [boundaryValue_eq_of_tendsto h2, h0]
    simp [Real.zero_rpow hp.ne']
  · obtain ⟨r, hr, g, hg, heq, him⟩ := hc x h0
    have hb : Metric.ball (x : ℂ) r ∈ 𝓝 (x : ℂ) := Metric.ball_mem_nhds _ hr
    have h2 : Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (g x)) := by
      refine ((hg.continuousOn.continuousAt hb).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with z hz hz'
      exact heq ⟨hz', hz⟩
    rw [boundaryValue_eq_of_tendsto h2]
    exact him x (Metric.mem_ball_self hr)

/-- `-Im (M / g) = M Im g / |g|²` for real `M`. -/
theorem neg_im_ofReal_div (M : ℝ) (g : ℂ) : -((M : ℂ) / g).im = M * g.im / ‖g‖ ^ 2 := by
  rw [Complex.div_im, Complex.sq_norm]
  simp only [ofReal_im, zero_mul, zero_div, ofReal_re, zero_sub, neg_neg]

/-- The boundary behaviour of `G_p` used in §5.3 (`BoundaryArgumentData`), for
`g = G_p(· + i0)`: continuity, `Im g = π x² |φ_p|^p`, `θ' = 𝓜_p Im g / |g|²` (from (3.15)) and
the limits of Lemma 3.5. -/
theorem boundaryArgumentData {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ W : ℂ → ℂ}
    {τ : ℕ → ℝ} (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hτ : ZeroEnumeration φ τ) : BoundaryArgumentData p φ τ (boundaryValue (cauchyG p φ)) := by
  have D := sectionThree hp hI hφ hW
  have hO := hI.orthogonality φ hφ
  refine ⟨continuous_boundaryValue (cauchyBoundaryContinuity hp hφ D.real D.simpleZeros hO),
    im_boundaryValue_cauchyG hp hφ D.real D.simpleZeros hO D.continuation, fun n _ x hx ↦ ?_,
    fun n hn ↦ (D.zeroArg (τ n) (hτ.isZero n hn)).1,
    fun n _ ↦ (D.zeroArg (τ (n + 1)) (hτ.isZero (n + 1) (by omega))).2⟩
  obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
  have h := (D.relation x hx0.ne' hφx).2.2.2.2.2.2
  rw [neg_im_ofReal_div] at h
  exact h

/-- The boundary values of `Ψ_p` on `(τ_n, τ_{n+1})` in the form `ArcBoundaryValues`, from the
boundary relations (3.15) and `V_p + θ_p = -πpn`. -/
theorem arcBoundaryValues {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {φ W : ℂ → ℂ}
    {τ : ℕ → ℝ} (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hτ : ZeroEnumeration φ τ) : ArcBoundaryValues p W τ (boundaryValue (cauchyG p φ)) := by
  have D := sectionThree hp hI hφ hW
  intro n _ x hx
  obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
  obtain ⟨hlim, hθ0, hθπ, hexp, -, -, -⟩ := D.relation x hx0.ne' hφx
  have hpos := D.positive τ hτ n x hx
  have hsin : 0 < Real.sin (boundaryArg p φ x) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hMπ : 0 < extremalValue p / Real.pi := div_pos (hφ.extremalValue_pos hp) Real.pi_pos
  have hre : (boundaryValue W x).re =
      Real.log (extremalValue p / Real.pi) + Real.log (Real.sin (boundaryArg p φ x)) := by
    rw [← Real.log_mul hMπ.ne' hsin.ne', ← hexp, Real.log_exp]
  have e : boundaryValue W x - (Real.log (extremalValue p / Real.pi) : ℂ) =
      (Real.log (Real.sin (arg (boundaryValue (cauchyG p φ) x))) : ℂ) +
        ((-(Real.pi * p * n) - arg (boundaryValue (cauchyG p φ) x) : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp [hre, boundaryArg]
    · simp [hpos, boundaryArg]
  rw [← e]
  exact hlim.sub_const _

/-- The first part of Lemma 3.4 in the form `AnalyticContinuationAcross`. -/
theorem analyticContinuationAcross {p : ℝ} {φ : ℂ → ℂ} (hc : CauchyContinuationStatement p φ) :
    AnalyticContinuationAcross p φ := by
  intro x _ hφx
  obtain ⟨r, hr, g, hg, heq, -⟩ := hc x hφx
  exact ⟨r, hr, g, hg, fun z hz hzim ↦ heq ⟨hz, hzim⟩⟩

/-- The boundary values of `Q = π⁻¹ arg Ψ_p⁻¹` (`ArgBoundaryValues`), from the boundary arcs,
the corners for `p < 1` and the boundary correspondence of `Ψ_p`. -/
theorem argBoundaryValues_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    {φ W : ℂ → ℂ} {τ σ : ℕ → ℝ} (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ) :
    ArgBoundaryValues p W := by
  have D := sectionThree hp hI hφ hW
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hC : p < 1 → ZeroCornerLimitStatement p W τ σ := fun hp1 ↦
    zeroCornerLimit hp hp1 hφ hτ hσ
      (zeroLimitExists hp hp1 hφ D.simpleZeros hW fun _ ht ↦
        localExpansionSmall hp hp1 hφ D.real D.simpleZeros (hI.orthogonality φ hφ) ht)
      D.relation (zeroImWLimit hτ hσ (D.positive τ hτ) (D.negative σ hσ) D.zeroArg) D.zeroArg
  exact argBoundaryValues p φ W τ σ hp hφ hW hCI hτ hσ
    (shiftedMapBoundaryCorrespondence p φ W hp hφ hW hCI) (boundaryArc_of_inputs hp hI hφ hW) hC
    (frontierImageDomain p)

/-- The hypothesis `hchain` of `monotonicity_of_chain` for one extremal function, from the open
targets `RegularizedIdentityStatement`, `CorrectionInHardyStatement` and
`KeyInequalityStatement` (and, through the envelope, `PhaseRealBoundaryStatement`). -/
theorem monotonicityChain {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hHP : HardyPoissonInput) (hBIP : BoundedImaginaryPartInput)
    (hHopf : HopfLemmaInput) (hEMP : ExtendedMinimumPrincipleInput) (hU : UniqueExtremal p)
    (hRB : PhaseRealBoundaryStatement p)
    (hRI : RegularizedIdentityStatement p) (hCH : CorrectionInHardyStatement p)
    (hKI : KeyInequalityStatement p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    CorrectionLimit p φ ∧ LogAxisGrowth φ ∧
      ∃ (τ : ℕ → ℝ) (g : ℝ → ℂ), ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop ∧
        RegularizedIdentity p φ τ g ∧ BoundaryArgumentData p φ τ g ∧ KeyInequality τ g := by
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have D := sectionThree hp hI hφ hW
  obtain ⟨L, hL, -⟩ := D.logBranch
  have hle := hφ.norm_le_one hp
  have hO := hI.orthogonality φ hφ
  obtain ⟨τ, hτ, htend⟩ := zeroEnumerationExists hp hI φ hφ
  obtain ⟨σ, hσ, -⟩ := (zeroEnumerationExists hp hI).reflect hφ
  have hcont := cauchyBoundaryContinuity hp hφ D.real D.simpleZeros hO
  have hVB : IsVerticalBoundaryValue (cauchyG p φ) (boundaryValue (cauchyG p φ)) := fun x ↦
    tendsto_vertical_of_tendsto_nhdsWithin (tendsto_boundaryValue (hcont x))
  have hgc : Continuous (boundaryValue (cauchyG p φ)) := continuous_boundaryValue hcont
  have hEnv := envelopeBound_of_inputs hp hI hS hRB hU hφ
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hBAD := boundaryArgumentData hp hI hφ hW hτ
  refine ⟨correctionLimit hI.herglotz p hp φ L hφ D.real hle hL D.ode,
    (imaginaryAxisLog hI.herglotz p hp φ L hφ D.real hle hL).1, τ, _, hτ, htend,
    hRI φ L τ _ hp hφ hU hτ htend D.simpleZeros hL hVB hgc hEnv
      (hCH φ L _ hp hφ hU D.simpleZeros hL hVB hgc hEnv hBIP) hHP, hBAD,
    hKI φ W τ _ hp hφ hU hτ htend D.simpleZeros hW D.powerIdentity hCI hVB hBAD
      (analyticContinuationAcross D.continuation) (arcBoundaryValues hp hI hφ hW hτ)
      (argBoundaryValues_of_inputs hp hI hφ hW hτ hσ)
      (shiftedMapBoundaryCorrespondence p φ W hp hφ hW hCI) hHopf hEMP⟩

end MainAssemblyAux

open MainAssemblyAux

/-- **Theorem 1.3** (`thm:analyticity`): cosine representation and analytic continuation of
`φ̂_p`, for every `p > 0` and every extremal function.

Literature inputs (sources in their docstrings and in `theorem11_of_literature`):
`ExtremalExistenceInput` (`p > 0`), `UniquenessOneLeInput` (`p ≥ 1`),
`ConformalEquivalenceInput`, `MultiplicityBoundInput` (`p > 0`), `OrthogonalityInput` (`p > 0`),
`CartwrightLevinsonInput`, `ReproducingInput`, `BernsteinInput`, `HadamardPartialFractionInput`,
`RiemannMappingInput`, `UnimodularParsevalInput`, `AreaInequalityInput` (as for Theorem 1.1, the
two `p`-indexed ones now for every `p > 0`), `HerglotzRepresentationInput` (Teschl, §3.4,
Thm. 3.20; Lemma 5.2) and `SchwarzReflectionInput` (Ahlfors, §4.6.5; the representation (6.5)).

**Open formalization target** (a statement of the paper not yet proved in the project):

* `PhaseRealBoundaryStatement p` for `p > 0` (the real boundary values of `ϱ_p` on `(a_p, ∞)` and
  `ϱ_p(τ_n) = n`, tex line 993).

Lemma 6.3 (`PhaseDomainQuadrantStatement`) is proved (`phaseDomainQuadrant`). -/
theorem theorem13_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    -- open formalization target
    (hRB : ∀ p : ℝ, 0 < p → PhaseRealBoundaryStatement p) :
    Theorem13 := by
  intro p hp φ hφ
  have hU := theorem11_of_literature hex hge hE (fun p hp _ ↦ hM p hp) (fun p hp _ ↦ hO p hp)
    hCL hR hB hhad hRM hUP hAI p hp
  exact analyticity_of_inputs hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS
    (hRB p hp) hU hφ

/-- **Theorem 1.4** (`thm:radius`): the odd zero expansion (1.8) and its domain of convergence,
for every `p > 0`.

Literature inputs: those of `theorem13_of_literature` and `StieltjesInversionInput` (Teschl,
§3.4), the latter only through `IntegerCaseHerglotzStatement`.

**Open formalization targets**, each assumed only in the case where it is used:

* if `2/p ∉ ℕ`: `PhaseRealBoundaryStatement p` (real boundary values of `ϱ_p` on `(a_p, ∞)` and
  `ϱ_p(τ_n) = n`);
* if `2/p ∈ ℕ`: `IntegerCaseHerglotzStatement p` (the Herglotz representation of the zeros through
  `μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)`; a gap of the source whose hypothesis list is still open) and
  `EndpointIntegrabilityStatement p` (convergence on the closed disc; a gap of the source).

Lemma 6.3 (`phaseDomainQuadrant`) and the boundary correspondences of `Ψ_p` and `Υ_p`
(`shiftedMapBoundaryCorrespondence`, `hasBoundaryCorrespondence_upsilon`) are proved. -/
theorem theorem14_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    (hSt : StieltjesInversionInput)
    -- open formalization targets
    (hRB : ∀ p : ℝ, 0 < p → (∀ N : ℕ, 2 / p ≠ N) → PhaseRealBoundaryStatement p)
    (hIC : ∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → IntegerCaseHerglotzStatement p)
    (hEI : ∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → EndpointIntegrabilityStatement p) :
    Theorem14 := by
  intro p hp
  have hU := theorem11_of_literature hex hge hE (fun p hp _ ↦ hM p hp) (fun p hp _ ↦ hO p hp)
    hCL hR hB hhad hRM hUP hAI p hp
  exact zeroExpansion_of_inputs hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS hSt
    hU (hRB p hp) (hIC p hp) (hEI p hp)

/-- **Theorem 1.2** (`thm:monotonicity`): `p ↦ 𝓜_p` is `C¹`, (1.6) holds with a negative
right-hand side, and `p ↦ p 𝓜_p` is strictly increasing.

Literature inputs: those of `theorem13_of_literature`, and `MontelInput` (Montel's theorem;
Lemma 5.1), `HardyPoissonInput` (Garnett, Ch. II; the Poisson representation (5.4)),
`BoundedImaginaryPartInput` (a corollary of M. Riesz's theorem, Garnett, Ch. III; replaces the BMO
step of §5.2), `HopfLemmaInput` (Harnack/Hopf, Ransford §1.3, Gilbarg–Trudinger Lemma 3.4) and
`ExtendedMinimumPrincipleInput` (Ransford, Thm 3.6.9); the last four enter only through the open
targets below.

**Open formalization targets:**

* `PhaseRealBoundaryStatement p` (`p > 0`): with Lemma 6.3 (proved, `phaseDomainQuadrant`) it
  gives Lemma 6.5 and the real amplitude formula of §7.1, whose only use here is the envelope
  `sup x² |φ_p(x)|^p < ∞` (`EnvelopeBound`), a hypothesis of the next two;
* `RegularizedIdentityStatement p` (the corrected (5.5));
* `CorrectionInHardyStatement p` (`G_p log φ_p / z² ∈ H²`, §5.2; a gap of the source whose
  hypothesis list is not known to be sufficient);
* `KeyInequalityStatement p` (Lemma 5.3, (5.7)).

The boundary correspondence of `Ψ_p` used by Lemma 5.3 is proved
(`shiftedMapBoundaryCorrespondence`). -/
theorem theorem12_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    (hMon : MontelInput) (hHP : HardyPoissonInput) (hBIP : BoundedImaginaryPartInput)
    (hHopf : HopfLemmaInput) (hEMP : ExtendedMinimumPrincipleInput)
    -- open formalization targets
    (hRB : ∀ p : ℝ, 0 < p → PhaseRealBoundaryStatement p)
    (hRI : ∀ p : ℝ, 0 < p → RegularizedIdentityStatement p)
    (hCH : ∀ p : ℝ, 0 < p → CorrectionInHardyStatement p)
    (hKI : ∀ p : ℝ, 0 < p → KeyInequalityStatement p) :
    Theorem12 := by
  have hU := theorem11_of_literature hex hge hE (fun p hp _ ↦ hM p hp) (fun p hp _ ↦ hO p hp)
    hCL hR hB hhad hRM hUP hAI
  exact monotonicity_of_chain hMon upperGrowth (tailEstimateUniform hB) hU fun p hp φ hφ ↦
    monotonicityChain hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS hHP hBIP
      hHopf hEMP (hU p hp) (hRB p hp) (hRI p hp) (hCH p hp) (hKI p hp) hφ

end PWExtremals
