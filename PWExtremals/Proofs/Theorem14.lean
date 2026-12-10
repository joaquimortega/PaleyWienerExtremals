/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.IntegerCaseHerglotz
public import PWExtremals.Proofs.EndpointIntegrability

/-!
# Theorem 1.4 from literature inputs

`theorem14_of_integerCaseHerglotz` reduces Theorem 1.4 to the literature inputs and the endpoint
integrability of the Herglotz density in the integer case. That statement is proved by
`endpointIntegrability_of_literature`, so Theorem 1.4 holds conditional only on literature inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals

/-- Theorem 1.4 (`thm:radius`), conditional only on literature inputs: the inputs of Theorem 1.3
(existence and `p ≥ 1` uniqueness [LevinLubinsky], `Aut ℍ`, the [BCOS] first-variation results,
Cartwright–Levinson, the reproducing formula, Bernstein, Hadamard, Riemann mapping, unimodular
Parseval, the area formula, Herglotz–Nevanlinna, Schwarz reflection) and Stieltjes inversion. -/
theorem theorem14_of_literature_only
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    (hSt : StieltjesInversionInput) :
    Theorem14 :=
  theorem14_of_integerCaseHerglotz hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS hSt
    (fun p _ _ ↦ endpointIntegrability_of_literature hex hge hE hM hO hCL hR hB hhad hRM hUP hAI
      hH hS p)

end PWExtremals
