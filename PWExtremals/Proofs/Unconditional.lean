/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.FinalTheorems
public import PWExtremals.Literature.ExtremalExistence
public import PWExtremals.Literature.UniquenessOneLe
public import PWExtremals.Literature.MultiplicityBound
public import PWExtremals.Literature.Orthogonality
public import PWExtremals.Literature.BoundedImaginaryPart
public import PWExtremals.Literature.ExtendedMinimumPrinciple

/-!
# The main theorems without hypotheses

The four results specific to the problem that `theorem11_final`, `theorem13_final`,
`theorem14_final` and `positiveIntegral_final` still assumed are now proved:
existence of extremals (`extremalExistenceInput_holds`), uniqueness for `p ≥ 1`
(`uniquenessOneLeInput_holds`), the multiplicity bound (`multiplicityBoundInput_holds`) and the
orthogonality relation (1.2) (`orthogonalityInput_holds`). The theorems below have no hypotheses.
Theorem 1.2 is stated with the one remaining hypothesis of its chain, the Poisson formula for `H²`
of the half-plane.
-/

@[expose] public noncomputable section

namespace PWExtremals

/-- **Theorem 1.1**: for every `p > 0` the extremal function is unique. -/
theorem theorem11 : Theorem11 :=
  theorem11_final extremalExistenceInput_holds uniquenessOneLeInput_holds
    (fun p hp _ ↦ multiplicityBoundInput_holds p hp) (fun p hp _ ↦ orthogonalityInput_holds p hp)

/-- **Theorem 1.3**: the cosine representation of `φ_p` and the analytic continuation of
`(π² - ξ²)^{1-2/p} φ̂_p`. -/
theorem theorem13 : Theorem13 :=
  theorem13_final extremalExistenceInput_holds uniquenessOneLeInput_holds
    multiplicityBoundInput_holds orthogonalityInput_holds

/-- **Theorem 1.4**: the odd zero expansion and its domain of convergence. -/
theorem theorem14 : Theorem14 :=
  theorem14_final extremalExistenceInput_holds uniquenessOneLeInput_holds
    multiplicityBoundInput_holds orthogonalityInput_holds

/-- **Formula (1.7)** for `p > 2`. -/
theorem formula17 :
    ∀ p : ℝ, 2 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → PositiveIntegralStatement p φ :=
  positiveIntegral_final uniquenessOneLeInput_holds multiplicityBoundInput_holds
    orthogonalityInput_holds

/-- **Theorem 1.2**, conditional only on the Poisson formula for `H²` of the half-plane. -/
theorem theorem12_of_hardyPoisson (hHP : HardyPoissonInput) : Theorem12 :=
  theorem12_final extremalExistenceInput_holds uniquenessOneLeInput_holds
    multiplicityBoundInput_holds orthogonalityInput_holds hHP boundedImaginaryPartInput_holds
    extendedMinimumPrincipleInput_holds

end PWExtremals
