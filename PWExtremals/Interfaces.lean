/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Objects

/-!
# Interfaces between the modules

Each proposition below is a result of the paper that one group of modules establishes
(possibly under named external inputs) and another group uses. Fixing them here lets the
modules be developed in parallel. The supplying module is given in each docstring.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Lemma 2.1 (supplied by `TailEstimate`): `∫_{|x|>R} |φ|^p ≤ C / (1 + R)`. -/
def TailBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ (x : ℂ)‖ ^ p ≤ C / (1 + R)

/-- Estimate (2.4) (supplied by `LocalMaximal`): `|φ(x)|^p + |φ'(x)|^p ≤ C / (1 + |x|)`. -/
def LocalBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, ‖φ (x : ℂ)‖ ^ p + ‖deriv φ (x : ℂ)‖ ^ p ≤ C / (1 + |x|)

/-- Lemma 2.3 (supplied by `SimpleZeros`): all zeros are real and simple. -/
def RealSimpleZeros (φ : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, φ z = 0 → z.im = 0) ∧ ∀ z : ℂ, φ z = 0 → deriv φ z ≠ 0

/-- `L` is the branch of `log φ` on the upper half-plane with `L z → 0` as `z → 0`. -/
structure IsLogBranch (φ : ℂ → ℂ) (L : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ L upperHalfPlane
  exp_eq : ∀ z ∈ upperHalfPlane, Complex.exp (L z) = φ z
  tendsto_zero : Tendsto L (𝓝[upperHalfPlane] 0) (𝓝 0)

/-- Identity (3.8) of Lemma 3.4 (supplied by `PowerIdentity`):
`φ(z)^p = G_p(z) e^{W_p(z)} / (𝓜_p z²)` on the upper half-plane, where `φ^p = exp (p L)`. -/
def PowerIdentity (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, IsLogBranch φ L ∧ ∀ z ∈ upperHalfPlane,
    Complex.exp (p * L z) =
      cauchyG p φ z / ((extremalValue p : ℂ) * z ^ 2) * Complex.exp (W z)

/-- Theorem 3.7 (supplied by `ConformalImage`): `Ψ_p` maps `ℍ` conformally onto `Δ_p`. -/
def ConformalImage (p : ℝ) (W : ℂ → ℂ) : Prop :=
  InjOn (shiftedMap p W) upperHalfPlane ∧ shiftedMap p W '' upperHalfPlane = imageDomain p

/-- Theorem 1.1 (supplied by `Uniqueness`): the extremal function is unique. -/
def UniqueExtremal (p : ℝ) : Prop :=
  ∃! φ : ℂ → ℂ, IsExtremal p φ

/-- The periodic analogue of Theorem 3.7 (supplied by `PeriodicMap`):
`Υ_p` maps `ℍ` conformally onto `Σ_p`. -/
def PeriodicImage (p : ℝ) (Υ : ℂ → ℂ) : Prop :=
  InjOn Υ upperHalfPlane ∧ Υ '' upperHalfPlane = periodicDomain p

/-- Lemma 5.2 (supplied by `CorrectionLimit`): `Im G_p(iy) → 𝓜_p / (p π)` as `y → ∞`. -/
def CorrectionLimit (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  Tendsto (fun y : ℝ ↦ (cauchyG p φ (y * I)).im) atTop
    (𝓝 (extremalValue p / (p * Real.pi)))

/-- `ρ` is the phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p` on the set `Ω` (supplied by `PhaseMap`). -/
structure IsPhaseMap (p : ℝ) (W Υ ρ : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  subset : Ω ⊆ upperHalfPlane
  mapsTo : MapsTo ρ Ω upperHalfPlane
  comp_eq : ∀ z ∈ Ω, Υ (ρ z) = shiftedMap p W z

/-- Lemma 6.5 (supplied by `PhaseMap`): for some even `B`, holomorphic in the strip
`|Im ξ| < 2π` with exponential bounds `|B ξ| ≤ C_ε e^{(a + ε)|ξ|}` on closed substrips,
`ϱ_p(z) = z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ` for `Re z > a`. -/
def LaplaceRepresentation (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi} ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
      ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

end PWExtremals
