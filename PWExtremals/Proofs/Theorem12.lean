/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary
public import PWExtremals.Proofs.RegularizedIdentity
public import PWExtremals.Proofs.CorrectionInHardy
public import PWExtremals.Proofs.KeyInequality

/-!
# Theorem 1.2 from literature inputs

`theorem12_of_literature'` reduces Theorem 1.2 to the literature inputs and three statements of
§5.2–5.3: the corrected identity (5.5) (`regularizedIdentity`), the membership of
`F = G_p log φ_p / z²` in `H²` (`correctionInHardy`) and Lemma 5.3 (`keyInequality`). All three are
now proved, so Theorem 1.2 holds conditional only on literature inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals

/-- Theorem 1.2 (`thm:monotonicity`), conditional only on literature inputs: the inputs of
Theorem 1.3 (existence and `p ≥ 1` uniqueness [LevinLubinsky], `Aut ℍ`, the [BCOS] first-variation
results, Cartwright–Levinson, the reproducing formula, Bernstein, Hadamard, Riemann mapping,
unimodular Parseval, the area formula, Herglotz–Nevanlinna, Schwarz reflection) together with
Montel's theorem, the Poisson formula for `H²` of the half-plane, the bounded-imaginary-part
corollary of M. Riesz's theorem, the Hopf–Harnack lemma and the extended minimum principle. -/
theorem theorem12_of_literature_only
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
    (hHopf : HopfLemmaInput) (hEMP : ExtendedMinimumPrincipleInput) :
    Theorem12 :=
  theorem12_of_literature' hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS hMon hHP hBIP hHopf
    hEMP (fun p _ ↦ regularizedIdentity p)
    (fun p hp ↦ correctionInHardy hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS)
    (fun p _ ↦ keyInequality p)

end PWExtremals
