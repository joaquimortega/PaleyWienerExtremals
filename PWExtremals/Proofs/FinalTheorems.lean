/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.Theorem12
public import PWExtremals.Proofs.Theorem14
public import PWExtremals.Proofs.Formula17
public import PWExtremals.Literature.SchwarzReflection
public import PWExtremals.Literature.RiemannMapping
public import PWExtremals.Literature.Montel
public import PWExtremals.Literature.HopfLemma
public import PWExtremals.Literature.ConformalEquivalence
public import PWExtremals.Literature.HadamardPartialFraction
public import PWExtremals.Literature.Herglotz
public import PWExtremals.Literature.StieltjesInversion

/-!
# The main theorems with the classical inputs proved

The theorems `theorem11_of_literature`, `theorem12_of_literature_only`,
`theorem13_of_literature'`, `theorem14_of_literature_only` and `positiveIntegral_of_literature`
take literature inputs as hypotheses. Nine of them are proved in `PWExtremals/Literature/` from the
Tau Ceti library (release v4.36.0): Schwarz reflection, the Riemann mapping theorem, Montel's
theorem, Harnack's inequality (`HopfLemmaInput`), the automorphisms of the half-plane
(`ConformalEquivalenceInput`), the Hadamard partial-fraction expansion, the Herglotz–Nevanlinna
representation and Stieltjes inversion (and the even Hadamard product, not used here). The
theorems below are the main results with those inputs discharged; their hypotheses are the
remaining literature inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals

/-- **Theorem 1.1**, conditional only on the remaining literature inputs: existence and `p ≥ 1`
uniqueness [LevinLubinsky], the corrected [BCOS] Lemmas 3.2 and 3.3(a) for `p < 1`,
Cartwright–Levinson, the reproducing formula, Bernstein's inequality, Parseval for bounded analytic
functions with unimodular boundary values, and the area inequality. -/
theorem theorem11_final
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → p < 1 → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → p < 1 → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) : Theorem11 :=
  theorem11_of_literature hex hge conformalEquivalenceInput_holds hM hO hCL hR hB
    hadamardPartialFractionInput_holds riemannMappingInput_holds hUP hAI

/-- **Theorem 1.3**, conditional only on the remaining literature inputs (those of
`theorem11_final`, with the [BCOS] inputs for every `p > 0`). -/
theorem theorem13_final
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) : Theorem13 :=
  theorem13_of_literature' hex hge conformalEquivalenceInput_holds hM hO hCL hR hB
    hadamardPartialFractionInput_holds riemannMappingInput_holds hUP hAI
    herglotzRepresentationInput_holds schwarzReflectionInput_holds

/-- **Theorem 1.4**, conditional only on the remaining literature inputs (those of
`theorem13_final`; Stieltjes inversion is proved). -/
theorem theorem14_final
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) : Theorem14 :=
  theorem14_of_literature_only hex hge conformalEquivalenceInput_holds hM hO hCL hR hB
    hadamardPartialFractionInput_holds riemannMappingInput_holds hUP hAI
    herglotzRepresentationInput_holds schwarzReflectionInput_holds stieltjesInversionInput_holds

/-- **Theorem 1.2**, conditional only on the remaining literature inputs: those of
`theorem13_final`, the Poisson formula for `H²` of the half-plane, the bounded-imaginary-part
corollary of M. Riesz's theorem and the extended minimum principle (Montel's theorem and Harnack's
inequality are proved). -/
theorem theorem12_final
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hHP : HardyPoissonInput) (hBIP : BoundedImaginaryPartInput)
    (hEMP : ExtendedMinimumPrincipleInput) : Theorem12 :=
  theorem12_of_literature_only hex hge conformalEquivalenceInput_holds hM hO hCL hR hB
    hadamardPartialFractionInput_holds riemannMappingInput_holds hUP hAI
    herglotzRepresentationInput_holds schwarzReflectionInput_holds montelInput_holds hHP hBIP
    hopfLemmaInput_holds hEMP

/-- **Formula (1.7)** for `p > 2`, conditional only on the remaining literature inputs: `p ≥ 1`
uniqueness, the [BCOS] inputs, Cartwright–Levinson, the reproducing formula, Bernstein's
inequality, Parseval for unimodular boundary values and the area inequality. -/
theorem positiveIntegral_final
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) :
    ∀ p : ℝ, 2 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → PositiveIntegralStatement p φ :=
  positiveIntegral_of_literature hge hM hO hCL hR hB hadamardPartialFractionInput_holds
    riemannMappingInput_holds hUP hAI herglotzRepresentationInput_holds
    schwarzReflectionInput_holds

end PWExtremals
