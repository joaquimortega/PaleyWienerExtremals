/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.IntegerCaseHerglotzBoundary

/-!
# The Herglotz representation of the zeros in the integer case (Section 9)

Proof of `IntegerCaseHerglotzStatement` (tex 1321–1329; notebook NB-088, NB-089): for
`2/p = N ∈ ℕ` the zeros `τ_n` of the extremal function satisfy
`τ_n = s_n + π⁻¹ ∫_{-c}^{c} m(x)/(x - s_n) dx`, `s_n = n + c`, `c = 1/p - 1/2`, with
`m = Im μ_p(· + i0)` continuous on `[-c, c]`, even and positive inside, where
`μ_p = Ψ_p⁻¹ ∘ Υ_p(· - c)`.

The statement lists `Ψ_p(ℍ) = Δ_p`, `Υ_p(ℍ) = Σ_p ⊆ Δ_p`, both boundary correspondences and the
three classical inputs (Herglotz, Schwarz, Stieltjes), but not the boundary values of `Ψ_p` on
the real axis (§3: (3.15), (3.17)–(3.18), Lemma 3.5). These are available only from the
literature inputs of §§2–6, so the theorem takes the bundle `MainAssemblyAux.LiteratureInputs p`
as an extra hypothesis (as `correctionInHardy` does).

* `IntegerCaseHerglotzAux.setup_of_inputs`: the data of §3 in the form
  `IntegerCaseHerglotzAux.Setup`.
* `IntegerCaseHerglotzAux.Setup.tendsto_zero_sub_referenceZero`: `τ_n - s_n → 0`, from the Laplace
  representation of the phase map (Lemma 6.5, valid for every `p`) and `laplaceExpansion`. This
  normalizes the Herglotz representation (`b = 1`, vanishing constant), in place of the
  source's "since `μ_p(z) → z` when `z → ∞`" (tex 1325), which is not sufficient (notebook
  NB-087).
* `integerCaseHerglotz`: `IntegerCaseHerglotzStatement p`, from the boundary behaviour of `μ_p`
  (`Setup.boundaryData`, `Setup.tendsto_muMap_referenceZero`) and the measure-theoretic step
  (`herglotzZeroData_of_boundaryData`).
* `theorem14_of_integerCaseHerglotz`: Theorem 1.4 with `EndpointIntegrabilityStatement` as the
  only open target.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics MainAssemblyAux

namespace IntegerCaseHerglotzAux

/-- The standing data `Setup` of the integer case from the hypotheses of
`IntegerCaseHerglotzStatement` and the literature inputs of §§2–6 (which give the boundary data
of §3 for `Ψ_p`, `MainAssemblyAux.sectionThree`). -/
theorem setup_of_inputs {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p) {N : ℕ}
    (hN : 2 / p = N) {φ W Υ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal p φ) (hU : UniqueExtremal p)
    (hτ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W)
    (hΥ : IsPeriodicPrimitive p Υ) (hImg : PeriodicImage p Υ)
    (hsub : periodicDomain p ⊆ imageDomain p) : Setup p N φ W Υ τ := by
  have D := sectionThree hp hI hφ hW
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hσ : ZeroEnumeration (fun z ↦ φ (-z)) τ := by
    have h : (fun z ↦ φ (-z)) = φ := funext hev
    rw [h]
    exact hτ
  exact
    { pos := hp
      resonance := by
        rw [← hN]
        field_simp
      extremal := hφ
      even := hev
      zeros := hτ
      primitive := hW
      conformal := hconf
      periodic := hΥ
      image := hImg
      subset := hsub
      relation := D.relation
      positive := D.positive τ hτ
      curve := D.curve τ τ hτ hσ
      zeroArg := D.zeroArg }

/-- `τ_n - s_n → 0` for the zeros of the extremal function: the first term of the expansion
(1.8), which exists by the Laplace representation of the phase map (Lemma 6.5, valid for every
`p > 0`) and `laplaceExpansion`. The given maps `Ψ_p`, `Υ_p` are used, so the inputs of Lemma 3.7
(`riemannMapping`, `parseval`, `area`) are not needed here. -/
theorem Setup.tendsto_zero_sub_referenceZero {p : ℝ} {N : ℕ} {φ W Υ : ℂ → ℂ} {τ : ℕ → ℝ}
    (S : Setup p N φ W Υ τ) (hI : LiteratureInputs p) (hS : SchwarzReflectionInput) :
    Tendsto (fun n : ℕ ↦ τ n - referenceZero p n) atTop (𝓝 0) := by
  have hp := S.pos
  have hφ := S.extremal
  have hτ := S.zeros
  have hax : ImagAxisPhaseStatement p W :=
    imagAxisPhase_of_even S.primitive fun x ↦ by rw [S.even]
  have hRB := phaseRealBoundary_of_inputs hp hI
  have hPC : PhaseContinuationStatement p :=
    phaseContinuation_of_splitting (phaseSplitting_of_inputs hp hI hS hRB)
      (tipPreimage_of_inputs hp hI) (phaseDomainQuadrant p) hRB
  obtain ⟨a, -, ρ, -, -, hL, -, hInt⟩ :=
    hPC hp φ W Υ τ hφ S.even hτ S.primitive (correctionLimit_of_inputs hp hI hφ) S.conformal hax
      S.periodic S.image
  have htend : Tendsto τ atTop atTop :=
    hτ.tendsto_atTop hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero)
  obtain ⟨c, hc⟩ := laplaceExpansion p a ρ τ hp hL hInt htend
  have h0 : Tendsto (fun n : ℕ ↦ τ n - oddExpansionPartial c 0 (referenceZero p n)) atTop
      (𝓝 0) := by
    refine (hc 0).trans_tendsto ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (2 * 0 + 3)
  have h1 : Tendsto (fun n : ℕ ↦ c 0 * (referenceZero p n)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (ZeroExpansionAux.tendsto_referenceZero p)).const_mul
      (c 0)
  have h2 := h0.sub h1
  rw [sub_zero] at h2
  refine h2.congr fun n ↦ ?_
  simp only [oddExpansionPartial, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
    pow_one]
  ring

end IntegerCaseHerglotzAux

open IntegerCaseHerglotzAux

/-- **The Herglotz representation of the zeros in the integer case** (§9, tex 1321–1329):
`IntegerCaseHerglotzStatement p`, given the literature inputs of §§2–6 at `p`
(`MainAssemblyAux.LiteratureInputs p`), which supply the boundary values of `Ψ_p` on the real
axis; the statement itself does not provide them. The density is `m = Im μ_p(· + i0)` for
`μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` (`IntegerCaseHerglotzAux.muMap`).

Of the hypotheses of the statement, the two boundary correspondences and
`PeriodicBoundaryArcStatement` are not used as such (they are proved results:
`shiftedMapBoundaryCorrespondence`, `hasBoundaryCorrespondence_upsilon`, `periodicBoundaryArc`);
`SchwarzReflectionInput` enters only through Lemma 6.5 (`τ_n - s_n → 0`). -/
theorem integerCaseHerglotz {p : ℝ} (hI : MainAssemblyAux.LiteratureInputs p) :
    IntegerCaseHerglotzStatement p := by
  rintro φ W Υ τ hp ⟨N, hN⟩ hφ hU hτ hW hconf hΥ hImg hsub - - - hH hS hSt
  have S := setup_of_inputs hp hI hN hφ hU hτ hW hconf hΥ hImg hsub
  have hc : 0 ≤ herglotzHalfWidth p := by
    have h1 := S.two_mul_halfWidth
    have h2 : (1 : ℝ) ≤ N := by exact_mod_cast S.one_le
    linarith
  exact ⟨_, herglotzZeroData_of_boundaryData hH hSt hc S.boundaryData
    (fun _ hn ↦ S.tendsto_muMap_referenceZero hn) (S.tendsto_zero_sub_referenceZero hI hS)⟩

/-- **Theorem 1.4** (`thm:radius`) with a single open formalization target: the hypotheses of
`theorem14_of_literature'` without `IntegerCaseHerglotzStatement`, which is now proved
(`integerCaseHerglotz`). The remaining open target is `EndpointIntegrabilityStatement`
(convergence on the boundary circle, a gap of the source), assumed only for `2/p ∈ ℕ`. -/
theorem theorem14_of_integerCaseHerglotz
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
    -- open formalization target
    (hEI : ∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → EndpointIntegrabilityStatement p) :
    Theorem14 :=
  theorem14_of_literature' hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS hSt
    (fun p hp _ ↦ integerCaseHerglotz ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩)
    hEI

end PWExtremals
