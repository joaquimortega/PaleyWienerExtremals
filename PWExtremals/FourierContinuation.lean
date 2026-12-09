/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes

/-!
# The Fourier transform of the extremal function

This file formalizes §7.2–§7.3 of the paper: Lemma 7.2 (the exact cosine representation
(7.12)), the Fourier formula (7.13), the vanishing of the remainder kernel `F` of (7.11) and the
reflection identity (7.14), and Theorem 1.3 (`thm:analyticity`). Equation numbers are those of
the compiled source.

Since `φ_p ∉ L¹(ℝ)` for `p ≥ 2`, the Fourier transform `φ̂_p` is encoded, as in §7.2 of the
paper, by the density `g` of the cosine representation
`φ_p(z) = π⁻¹ ∫₀^π g(ξ) cos(ξz) dξ` (`CosineRepresentation`). Such a `g` is unique almost
everywhere on `[0, π]`.

* `cosineIntegral p T z = α_p/Γ(2/p) ∫₀^π s^{2/p-1} T(is) cos((π - s)z) ds`, the function `E`.
* `remainderKernel p T₊ T₋ t`, the function `F` of (7.11).
* `fourierDensity p T ξ = α_p π/Γ(2/p) (π - |ξ|)^{2/p-1} T(i(π - |ξ|))`, the right side of (7.13)
  extended evenly.

Proved here: `fourierFormula_of_exactCosine` ((7.12) ⇒ (7.13)). The statements
`ExactCosineStatement`, `RemainderVanishesStatement`, `ReflectionStatement` and
`AnalyticityStatement` are proved in the implementation phase; see
`blueprint/modules/FourierContinuation.md`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology ComplexConjugate

/-- `φ(z) = π⁻¹ ∫₀^π g(ξ) cos(ξz) dξ` for all complex `z`: the density `g` (extended evenly to
`[-π, π]`) is the Fourier transform of `φ` in the normalization `f̂(ξ) = ∫ f(x) e^{-ixξ} dx`. -/
def CosineRepresentation (φ : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ z : ℂ, φ z = (Real.pi : ℂ)⁻¹ * ∫ ξ in (0 : ℝ)..Real.pi, g ξ * Complex.cos (ξ * z)

/-- The function `E(z) = α_p/Γ(2/p) ∫₀^π s^{2/p-1} T(is) cos((π - s)z) ds` of §7.2. -/
def cosineIntegral (p : ℝ) (T : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((alphaP p / Real.Gamma (2 / p) : ℝ) : ℂ) *
    ∫ s in (0 : ℝ)..Real.pi,
      ((s ^ (2 / p - 1) : ℝ) : ℂ) * T (I * s) * Complex.cos ((Real.pi - s) * z)

/-- The kernel `F(t) = e^{iπ(1/2-1/p)} (t+iπ)^{2/p-1} T₊(t+iπ)
- e^{-iπ(1/2-1/p)} (t-iπ)^{2/p-1} T₋(t-iπ)` of (7.11), with principal powers. -/
def remainderKernel (p : ℝ) (Tp Tm : ℂ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * I * (1 / 2 - 1 / p)) * ((t : ℂ) + Real.pi * I) ^ ((2 / p : ℂ) - 1) *
      Tp (t + Real.pi * I) -
    Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) * ((t : ℂ) - Real.pi * I) ^ ((2 / p : ℂ) - 1) *
      Tm (t - Real.pi * I)

/-- The density of (7.13), extended evenly:
`φ̂_p(ξ) = α_p π/Γ(2/p) (π - |ξ|)^{2/p-1} T₊(i(π - |ξ|))`. -/
def fourierDensity (p : ℝ) (T : ℂ → ℂ) (ξ : ℝ) : ℂ :=
  ((alphaP p * Real.pi / Real.Gamma (2 / p) * (Real.pi - |ξ|) ^ (2 / p - 1) : ℝ) : ℂ) *
    T (I * (Real.pi - |ξ|))

/-! ### Statements -/

/-- Lemma 7.2, the exact cosine representation (7.12): `φ_p = E` on `ℂ`, where `T = T₊`. -/
def ExactCosineStatement (p : ℝ) (φ T : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, φ z = cosineIntegral p T z

/-- The Fourier formula (7.13): `φ̂_p(ξ) = α_p π/Γ(2/p) (π - ξ)^{2/p-1} T₊(i(π - ξ))` on `[0, π)`,
in the form of a cosine representation. -/
def FourierFormulaStatement (p : ℝ) (φ T : ℂ → ℂ) : Prop :=
  CosineRepresentation φ (fourierDensity p T)

/-- The remainder kernel vanishes: `F(t) = 0` for `t > 0` (first display of §7.3). -/
def RemainderVanishesStatement (p : ℝ) (Tp Tm : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → remainderKernel p Tp Tm t = 0

/-- The reflection identity (7.14): `h(s) = h(2π - s)` on `0 < Re s < 2π`, where
`h(s) = s^{2/p-1} T₊(is)` with the principal power. -/
def ReflectionStatement (p : ℝ) (T : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 2 * Real.pi →
    s ^ ((2 / p : ℂ) - 1) * T (I * s) =
      (2 * Real.pi - s) ^ ((2 / p : ℂ) - 1) * T (I * (2 * Real.pi - s))

/-- Theorem 1.3 (`thm:analyticity`). There is an even, real, integrable density `g` on
`[-π, π]` with `φ_p(z) = π⁻¹ ∫₀^π g(ξ) cos(ξz) dξ` for all complex `z`, such that
`(π² - ξ²)^{1-2/p} g(ξ)` on `(-π, π)` extends to a holomorphic function on the strip
`|Re ξ| < 3π` taking positive real values at `±π`; if `2/p` is an integer, `g` extends from
`(-π, π)` to an entire function of exponential type. -/
def AnalyticityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ ξ, g (-ξ) = g ξ) ∧ IntervalIntegrable g volume 0 Real.pi ∧
    CosineRepresentation φ (fun ξ ↦ (g ξ : ℂ)) ∧
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {ξ | |ξ.re| < 3 * Real.pi} ∧
      (∀ ξ : ℝ, ξ ∈ Ioo (-Real.pi) Real.pi →
        F ξ = (((Real.pi ^ 2 - ξ ^ 2) ^ (1 - 2 / p) * g ξ : ℝ) : ℂ)) ∧
      (∃ c : ℝ, 0 < c ∧ F Real.pi = c) ∧ (∃ c : ℝ, 0 < c ∧ F (-Real.pi) = c)) ∧
    ((∃ N : ℕ, 2 / p = N) → ∃ G : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE G c ∧
      ∀ ξ : ℝ, ξ ∈ Ioo (-Real.pi) Real.pi → G ξ = g ξ)

/-! ### Proved results -/

/-- The density (7.13) is even. -/
theorem fourierDensity_neg (p : ℝ) (T : ℂ → ℂ) (ξ : ℝ) :
    fourierDensity p T (-ξ) = fourierDensity p T ξ := by
  simp [fourierDensity, abs_neg]

/-- (7.12) implies (7.13): the substitution `ξ = π - s` in Lemma 7.2. -/
theorem fourierFormula_of_exactCosine {p : ℝ} {φ T : ℂ → ℂ} (h : ExactCosineStatement p φ T) :
    FourierFormulaStatement p φ T := by
  intro z
  rw [h z, cosineIntegral]
  have hsub : ∫ s in (0 : ℝ)..Real.pi,
      ((s ^ (2 / p - 1) : ℝ) : ℂ) * T (I * s) * Complex.cos ((Real.pi - s) * z) =
      ∫ ξ in (0 : ℝ)..Real.pi, (((Real.pi - ξ) ^ (2 / p - 1) : ℝ) : ℂ) *
        T (I * (Real.pi - ξ)) * Complex.cos (ξ * z) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun ξ : ℝ ↦ (((Real.pi - ξ) ^ (2 / p - 1) : ℝ) : ℂ) *
        T (I * (Real.pi - ξ)) * Complex.cos (ξ * z)) Real.pi
    simp only [sub_sub_cancel, sub_zero, sub_self] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    push_cast
    ring_nf
  have hcongr : ∫ ξ in (0 : ℝ)..Real.pi, fourierDensity p T ξ * Complex.cos (ξ * z) =
      ((alphaP p * Real.pi / Real.Gamma (2 / p) : ℝ) : ℂ) *
        ∫ ξ in (0 : ℝ)..Real.pi, (((Real.pi - ξ) ^ (2 / p - 1) : ℝ) : ℂ) *
          T (I * (Real.pi - ξ)) * Complex.cos (ξ * z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hξ
    simp only [fourierDensity, abs_of_nonneg hξ.1]
    push_cast
    ring
  rw [hsub, hcongr, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

end PWExtremals
