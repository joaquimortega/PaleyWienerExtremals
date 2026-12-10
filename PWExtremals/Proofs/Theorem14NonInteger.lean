/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary

/-!
# Theorem 1.4 for `2/p ∉ ℕ` from the literature inputs alone

`theorem14_of_literature'` proves `Theorem14` for all `p > 0` at once, so it assumes the open
targets of the integer case (`IntegerCaseHerglotzStatement`, `EndpointIntegrabilityStatement`,
for `2/p ∈ ℕ`); were one of them false for some integer `2/p`, it would be vacuous for every
`p`. Here the non-integer case is proved separately, with literature inputs only.

For `2/p ∉ ℕ` the integer-case clauses of `ZeroExpansionStatement p` have the false premise
`2/p = N`, and `zeroExpansion_of_data` needs the integer-case data only under the premise
`∃ N, 2/p = N`; the non-integer case uses the Laplace representation of `ϱ_p` (Lemma 6.5, from
`PhaseRealBoundaryStatement`, now proved by `phaseRealBoundary_of_inputs`), `ϱ_p(τ_n) = n` and
`phaseNotAnalytic`. `StieltjesInversionInput` enters only the integer case and is dropped.

## Main results

* `Theorem14NonIntegerAux.zeroExpansion_of_inputs_nonInteger`: one exponent `p` with
  `2/p ∉ ℕ`, from the literature inputs at `p` and the uniqueness of the extremal.
* `theorem14_nonInteger_of_literature`: Theorem 1.4 for every `p > 0` with `2/p ∉ ℕ`, from the
  inputs of `theorem13_of_literature'`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology MainAssemblyAux

namespace Theorem14NonIntegerAux

/-- `EndpointIntegrabilityStatement p` holds vacuously when `2/p` is not a natural number: its
premise `∃ N, 2/p = N` fails. -/
theorem endpointIntegrability_of_nonInteger {p : ℝ} (hne : ∀ N : ℕ, 2 / p ≠ N) :
    EndpointIntegrabilityStatement p := by
  rintro - - - - ⟨N, hN⟩
  exact absurd hN (hne N)

/-- Theorem 1.4 for one exponent `p > 0` with `2/p ∉ ℕ`: the non-integer branch of
`MainAssemblyAux.zeroExpansion_of_inputs`, with `PhaseRealBoundaryStatement p` supplied by
`phaseRealBoundary_of_inputs`; the integer-case data are not needed. -/
theorem zeroExpansion_of_inputs_nonInteger {p : ℝ} (hp : 0 < p) (hne : ∀ N : ℕ, 2 / p ≠ N)
    (hI : LiteratureInputs p) (hS : SchwarzReflectionInput) (hU : UniqueExtremal p) :
    ZeroExpansionStatement p := by
  have hRB : PhaseRealBoundaryStatement p := phaseRealBoundary_of_inputs hp hI
  have hΥ := upsilonExists p hp
  have hImg := periodicImage_upsilon hp hI
  refine zeroExpansion_of_data hp (endpointIntegrability_of_nonInteger hne)
    (fun ⟨N, hN⟩ ↦ absurd hN (hne N)) fun hN φ τ hφ hτ ↦ ?_
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hPC : PhaseContinuationStatement p :=
    phaseContinuation_of_splitting (phaseSplitting_of_inputs hp hI hS hRB)
      (tipPreimage_of_inputs hp hI) (phaseDomainQuadrant p) hRB
  obtain ⟨a, -, ρ, hρ, hquad, hL, -, hInt⟩ :=
    hPC hp φ W _ τ hφ hev hτ hW (correctionLimit_of_inputs hp hI hφ) hCI hax hΥ hImg
  exact ⟨a, ρ, hL, hInt,
    phaseNotAnalytic p φ W _ ρ (phaseDomain p W) a hp hN hφ hW hCI hax hΥ hImg hρ hquad hL⟩

end Theorem14NonIntegerAux

open Theorem14NonIntegerAux

/-- **Theorem 1.4** (`thm:radius`) **for `2/p ∉ ℕ`**, from the literature inputs alone: for every
`p > 0` such that `2/p` is not a natural number, the zeros of the extremal function have the odd
expansion (1.8) with unique real coefficients, and the series `∑ a_j w^{2j+1}` has radius of
convergence `0` (the integer-case clauses of `ZeroExpansionStatement p` hold vacuously).

Literature inputs: those of `theorem13_of_literature'` (`StieltjesInversionInput`, used by
`theorem14_of_literature'` only in the integer case, is not needed). No open target is assumed:
`PhaseRealBoundaryStatement` is proved (`phaseRealBoundary_of_inputs`), and the integer-case
targets `IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement` are not used. -/
theorem theorem14_nonInteger_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput) :
    ∀ p : ℝ, 0 < p → (∀ N : ℕ, 2 / p ≠ N) → ZeroExpansionStatement p := by
  intro p hp hne
  have hU := theorem11_of_literature hex hge hE (fun p hp _ ↦ hM p hp) (fun p hp _ ↦ hO p hp)
    hCL hR hB hhad hRM hUP hAI p hp
  exact zeroExpansion_of_inputs_nonInteger hp hne
    ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS hU

end PWExtremals
