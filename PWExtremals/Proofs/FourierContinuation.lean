/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.Amplitudes
public import PWExtremals.Proofs.FourierReflection
public import PWExtremals.Proofs.FourierContinuationContour

/-!
# Proofs for the Fourier transform of the extremal function

Proofs of the planned statements of `PWExtremals.FourierContinuation` (§7.2–§7.3 of the paper):
`ampT_eqOn`, the reflection identity (7.14), Lemma 7.2 and Theorem 1.3. The work is done in the
helper files `PWExtremals.Proofs.FourierReflection` (reflection identity and the assembly of
Theorem 1.3) and `PWExtremals.Proofs.FourierContinuationContour` (Laplace injectivity, contour
shift and Phragmén–Lindelöf for Lemma 7.2).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- `T_±` only depends on the values of the kernel on the strip `|Im ξ| < 2π`. -/
theorem ampT_eqOn {p : ℝ} {B B' : ℂ → ℂ} (s : ℂ)
    (h : EqOn B' B (horizontalStrip (2 * Real.pi))) :
    EqOn (ampT p s B') (ampT p s B) (horizontalStrip (2 * Real.pi)) :=
  FourierReflection.ampT_eqOn' s h

/-- The reflection identity (7.14) from the vanishing of the remainder kernel. -/
theorem reflection {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hF : RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B)) :
    ReflectionStatement p (ampT p 1 B) :=
  FourierReflection.reflection_of hB.even (ampTRegular hp hB 1 (Or.inl rfl)).1 hF

/-- Injectivity of the Laplace transform for continuous functions of exponential growth on
`[0, ∞)` (used for `F ≡ 0` in §7.3). -/
theorem laplace_eq_zero {F : ℝ → ℂ} {c : ℝ} (hF : ContinuousOn F (Ici 0))
    (hb : ∃ C, ∀ t, 0 ≤ t → ‖F t‖ ≤ C * Real.exp (c * t))
    (h : ∀ z : ℂ, c < z.re → ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * F t = 0) :
    ∀ t, 0 < t → F t = 0 :=
  FourierContour.laplace_eq_zero' hF hb h

/-- Lemma 7.2, the exact cosine representation (7.12): `φ_p = E` on `ℂ`. -/
theorem exactCosine {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) :
    ExactCosineStatement p φ (ampT p 1 B) :=
  FourierContour.exactCosine_of hp hφ heven hB hρ hA (amplitudeLaplace hp hB) (ampTRegular hp hB)

/-- The remainder kernel `F` of (7.11) vanishes on `(0, ∞)` (first display of §7.3). -/
theorem remainderVanishes {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) :
    RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B) :=
  FourierContour.remainderVanishes_of hp hφ heven hM hℓ hB hρ hA (amplitudeLaplace hp hB)
    (ampTRegular hp hB)

/-- Theorem 1.3 (`thm:analyticity`) for the extremal function with Laplace kernel `B`. -/
theorem analyticity {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ)
    (hint : (∃ N : ℕ, 2 / p = N) → ∃ B' : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE B' c ∧
      EqOn B' B (horizontalStrip (2 * Real.pi))) :
    AnalyticityStatement p φ := by
  refine FourierReflection.analyticity_of hp (FourierReflection.alphaP_pos hp hM hℓ)
    (ampTRegular hp hB 1 (Or.inl rfl)).1 (ampT_imaginaryAxis_im hB.even hB.conj_apply)
    (ampT_zero p 1 B) (exactCosine hp hφ heven hB hρ hA)
    (reflection hp hB (remainderVanishes hp hφ heven hM hℓ hB hρ hA)) fun hN ↦ ?_
  obtain ⟨B', c, hB', hEq⟩ := hint hN
  obtain ⟨c', hc'⟩ := ampTEntire hp ⟨c, hB'⟩ 1 (Or.inl rfl)
  exact ⟨ampT p 1 B', c', hc', ampT_eqOn 1 hEq⟩

end PWExtremals
