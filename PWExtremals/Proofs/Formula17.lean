/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.ContourKernel

/-!
# Formula (1.7) from literature inputs

Formula (1.7) of the introduction and §8: for `p > 2`,
`φ̂_p(ξ) = 2 ∫₀^∞ K_p(y) cosh(ξy) dy` with `K_p > 0` continuous on `(0, ∞)` and
`K_p(y) ≤ C y^{-2/p} e^{-πy}`; hence `φ̂_p` is absolutely monotone on `[0, π)`.

`positiveIntegral` (`Proofs.Positivity`) proves `PositiveIntegralStatement` from the contour
kernel `J_p`. Its two former open targets, `ContourKernelStatement` and
`PhaseQuadrantAsymptoticStatement`, are now proved from the literature inputs
(`contourKernel_of_inputs`, `phaseQuadrantAsymptotic_of_inputs`), so (1.7) is conditional only
on literature inputs.

## Main results

* `positiveIntegral_of_inputs`: (1.7) for one exponent `p > 2`, from the bundle
  `MainAssemblyAux.LiteratureInputs p`, uniqueness for `p ≥ 1` and the Schwarz reflection
  principle.
* `positiveIntegral_of_literature`: (1.7) for every `p > 2`, from literature inputs.
* `absolutelyMonotone_of_literature`: the Fourier transform of `φ_p` (the density of the cosine
  representation of Theorem 1.3) is absolutely monotone on `[0, π)`, for every `p > 2`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- **Formula (1.7)** for one exponent `p > 2` and an extremal function `φ`, from the
literature inputs of §§2–6 at `p` (`MainAssemblyAux.LiteratureInputs p`), the uniqueness of the
extremal function for `p ≥ 1` [Levin–Lubinsky] and the Schwarz reflection principle. The data
of `positiveIntegral` are supplied by Theorem 1.1 (evenness and reality of `φ`), §§3–6 (`W_p`,
Theorem 3.6, Lemma 5.2, `Υ_p`), `contourKernel_of_inputs` (the phase map, the amplitude identity
and the contour kernel) and Theorem 1.3 (`analyticity_of_inputs`). -/
theorem positiveIntegral_of_inputs {p : ℝ} (hp : 2 < p) (hge : UniquenessOneLeInput p)
    (hI : MainAssemblyAux.LiteratureInputs p) (hS : SchwarzReflectionInput) {φ : ℂ → ℂ}
    (hφ : IsExtremal p φ) : PositiveIntegralStatement p φ := by
  have hp0 : 0 < p := by linarith
  have hU : UniqueExtremal p := ⟨φ, hφ, fun ψ hψ ↦ hge ψ φ hψ hφ⟩
  obtain ⟨W, hW⟩ := MainAssemblyAux.exists_normalizedPrimitive hp0 hφ
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
  have hCI := MainAssemblyAux.conformalImage_of_inputs hp0 hI hφ hW
  have hcorr := MainAssemblyAux.correctionLimit_of_inputs hp0 hI hφ
  have hΥ := upsilonExists p hp0
  have hImg := MainAssemblyAux.periodicImage_upsilon hp0 hI
  obtain ⟨ρ, hρ, hA, hJ⟩ :=
    contourKernel_of_inputs hI hS hp φ W _ hφ hev hW hcorr hCI hax hΥ hImg
  have hreal : ∀ z, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := fun z ↦ by
    have h := hU.conj_conj hφ (starRingEnd ℂ z)
    rw [Complex.conj_conj] at h
    exact h.symm
  exact positiveIntegral hp hφ hev hreal (realSimpleZeros hp0 hI.multiplicity hφ) (ellP_pos hp0)
    hΥ hax (upsilonImAxis p) (upsilonImHalfLine p) (periodicHImPos p hp0) hρ
    (fun y hy ↦ phaseDomainThreeHalves p (by linarith) φ W hφ hev hW hCI hax
      ⟨by simp, by simpa using hy⟩) hA hJ
    (MainAssemblyAux.analyticity_of_inputs hp0 hI hS (phaseRealBoundary_of_inputs hp0 hI) hU hφ)

/-- **Formula (1.7)** (`eq:positive-integral`) for every `p > 2`, conditional only on literature
inputs: uniqueness for `p ≥ 1` [Levin–Lubinsky], the [BCOS] first-variation results
(`MultiplicityBoundInput`, `OrthogonalityInput`), Cartwright–Levinson, the reproducing formula,
Bernstein, Hadamard, the Riemann mapping theorem, Parseval for unimodular boundary values, the
area formula, the Herglotz–Nevanlinna representation and the Schwarz reflection principle
(the inputs of `theorem13_of_literature'` except existence and `Aut ℍ`, which are not needed for
a given extremal function with `p > 2`). -/
theorem positiveIntegral_of_literature
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput) :
    ∀ p : ℝ, 2 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → PositiveIntegralStatement p φ :=
  fun p hp _ hφ ↦
    have hp0 : 0 < p := by linarith
    positiveIntegral_of_inputs hp (hge p (by linarith))
      ⟨hM p hp0, hO p hp0, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS hφ

/-- **Absolute monotonicity of `φ̂_p` for `p > 2`** (introduction, after (1.7); §8), conditional
only on the literature inputs of `positiveIntegral_of_literature`: there is `K_p` such that
`ξ ↦ 2 ∫₀^∞ K_p(y) cosh(ξy) dy` is the density of the cosine representation of `φ_p` (its Fourier
transform) and is absolutely monotone: smooth on `(-π, π)`, with all derivatives nonnegative on
`[0, π)` and positive on `(0, π)`. -/
theorem absolutelyMonotone_of_literature
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput) :
    ∀ p : ℝ, 2 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
      ∃ K : ℝ → ℝ, CosineRepresentation φ (fun ξ ↦ (coshTransform K ξ : ℂ)) ∧
        AbsolutelyMonotoneStatement (coshTransform K) := by
  intro p hp φ hφ
  obtain ⟨K, hKc, hKpos, hKb, -, hrep⟩ :=
    positiveIntegral_of_literature hge hM hO hCL hR hB hhad hRM hUP hAI hH hS p hp φ hφ
  exact ⟨K, hrep, absolutelyMonotone hp hKc hKpos hKb⟩

end PWExtremals
