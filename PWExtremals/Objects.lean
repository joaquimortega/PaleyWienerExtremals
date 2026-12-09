/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# The analytic objects attached to an extremal function

These definitions are shared by every module of the formalization.

* `cauchyG p φ z = z ∫ x |φ(x)|^p / (x - z) dx`, the function `G_p` of the paper.
* `periodicH p z = z ∫ |sin πx|^p / (x (x - z)) dx`, the absolutely convergent form of `H_p`.
* `ellP p = π² ∫₀¹ sin^p(πt) dt`, the constant `ℓ_p` of Lemma 6.1.
* `IsNormalizedPrimitive p φ W`: `W' = 𝓜_p / G_p` on `ℍ` and `W z - log z → 0` as `z → 0`.
* `shiftedMap p W = W - log (𝓜_p / π)`, the conformal map `Ψ_p`, with the elementary facts
  `shiftedMap_im`, `injOn_shiftedMap` and `IsNormalizedPrimitive.differentiableOn_shiftedMap`.
* `boundaryValue F x = F(x + i0)` (limit from `ℍ`) and `boundaryArg p φ x = arg G_p(x + i0)`.
* `IsPeriodicPrimitive p Υ`: `Υ' = p ℓ_p / H_p` on `ℍ`, normalized on the line `re z = 1/2`.
* `pocketPlus p n`, `pocketMinus p n`: the sets `S_n^+`, `S_n^-` (with the corrected profile,
  see the notebook), `imageDomain p = Δ_p` and `periodicDomain p = Σ_p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The function `G_p(z) = z ∫_ℝ x |φ(x)|^p / (x - z) dx`. -/
def cauchyG (p : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ x : ℝ, ((x : ℂ) * ((‖φ (x : ℂ)‖ ^ p : ℝ) : ℂ)) / ((x : ℂ) - z)

/-- The periodic counterpart `H_p(z) = z ∫_ℝ |sin πx|^p / (x (x - z)) dx`. The integrand is
absolutely integrable for `p > 0` and `z ∉ ℝ`. -/
def periodicH (p : ℝ) (z : ℂ) : ℂ :=
  z * ∫ x : ℝ, ((|Real.sin (Real.pi * x)| ^ p : ℝ) : ℂ) / ((x : ℂ) * ((x : ℂ) - z))

/-- The constant `ℓ_p = π² ∫₀¹ sin^p(πt) dt`. -/
def ellP (p : ℝ) : ℝ := Real.pi ^ 2 * ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ p

/-- `W` is the primitive of `𝓜_p / G_p` on the upper half-plane normalized by
`W z = log z + o(1)` as `z → 0` in the upper half-plane. -/
structure IsNormalizedPrimitive (p : ℝ) (φ : ℂ → ℂ) (W : ℂ → ℂ) : Prop where
  hasDerivAt : ∀ z ∈ upperHalfPlane, HasDerivAt W (extremalValue p / cauchyG p φ z) z
  tendsto_sub_log :
    Tendsto (fun z ↦ W z - Complex.log z) (𝓝[upperHalfPlane] 0) (𝓝 0)

/-- The shifted map `Ψ_p = W_p - log (𝓜_p / π)`. -/
def shiftedMap (p : ℝ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  W z - (Real.log (extremalValue p / Real.pi) : ℂ)

/-- The imaginary part of `Ψ_p` is that of `W_p`. -/
@[simp] theorem shiftedMap_im (p : ℝ) (W : ℂ → ℂ) (z : ℂ) :
    (shiftedMap p W z).im = (W z).im := by
  simp [shiftedMap]

/-- `Ψ_p` is injective on `ℍ` when `W_p` is. -/
theorem injOn_shiftedMap {p : ℝ} {W : ℂ → ℂ} (hinj : InjOn W upperHalfPlane) :
    InjOn (shiftedMap p W) upperHalfPlane :=
  fun _ hz₁ _ hz₂ h ↦ hinj hz₁ hz₂ (sub_left_inj.1 h)

/-- `Ψ_p` is holomorphic on `ℍ`. -/
theorem IsNormalizedPrimitive.differentiableOn_shiftedMap {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) : DifferentiableOn ℂ (shiftedMap p W) upperHalfPlane :=
  fun z hz ↦ ((hW.hasDerivAt z hz).differentiableAt.sub_const _).differentiableWithinAt

/-- The boundary value `F(x + i0) = lim F(z)` as `z → x` in `ℍ` (junk if the limit does not
exist; every statement using it also asserts the existence of the limit). -/
def boundaryValue (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[upperHalfPlane] (x : ℂ)) F

/-- `θ_p(x) = arg G_p(x + i0)`, the boundary argument of `G_p`. -/
def boundaryArg (p : ℝ) (φ : ℂ → ℂ) (x : ℝ) : ℝ :=
  Complex.arg (boundaryValue (cauchyG p φ) x)

/-- If `F(z) → c` as `z → x` in `ℍ`, then `F(x + i0) = c`. -/
theorem boundaryValue_eq_of_tendsto {F : ℂ → ℂ} {x : ℝ} {c : ℂ}
    (h : Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)) : boundaryValue F x = c :=
  haveI := nhdsWithin_upperHalfPlane_neBot x
  h.limUnder_eq

/-- `Υ` is the primitive of `p ℓ_p / H_p` on the upper half-plane normalized by
`Υ(1/2 + i) = log π + p log cosh π - log H_p(1/2 + i)`, the value of
`log π + p log sin(πz) - log H_p(z)` at `z = 1/2 + i` (Lemma 6.2). -/
structure IsPeriodicPrimitive (p : ℝ) (Υ : ℂ → ℂ) : Prop where
  hasDerivAt : ∀ z ∈ upperHalfPlane, HasDerivAt Υ (p * ellP p / periodicH p z) z
  normalization :
    Υ (1 / 2 + I) = (Real.log Real.pi : ℂ) + p * (Real.log (Real.cosh Real.pi) : ℂ) -
      Complex.log (periodicH p (1 / 2 + I))

/-- The pocket `S_n^+ = {u + iv : -π(1 + pn) < v < -πpn, u ≤ log sin(v + π(1 + pn))}`.
The source prints `sin(π(1 + pn) - v)`; see the notebook. -/
def pocketPlus (p : ℝ) (n : ℤ) : Set ℂ :=
  {w | -(Real.pi * (1 + p * n)) < w.im ∧ w.im < -(Real.pi * p * n) ∧
    w.re ≤ Real.log (Real.sin (w.im + Real.pi * (1 + p * n)))}

/-- The pocket `S_n^- = {u + iv : π(1 + pn) < v < π(2 + pn), u ≤ log sin(v - π(1 + pn))}`,
the reflection of `S_n^+` in the line `v = π/2`. -/
def pocketMinus (p : ℝ) (n : ℤ) : Set ℂ :=
  {w | Real.pi * (1 + p * n) < w.im ∧ w.im < Real.pi * (2 + p * n) ∧
    w.re ≤ Real.log (Real.sin (w.im - Real.pi * (1 + p * n)))}

/-- The image domain `Δ_p = ℂ \ ⋃_{n ≥ 0} (S_n^+ ∪ S_n^-)` of `Ψ_p`. -/
def imageDomain (p : ℝ) : Set ℂ :=
  (⋃ n : ℕ, (pocketPlus p n ∪ pocketMinus p n))ᶜ

/-- The periodic image domain `Σ_p = ℂ \ ⋃_{n ∈ ℤ} S_n^+` of `Υ_p`. -/
def periodicDomain (p : ℝ) : Set ℂ :=
  (⋃ n : ℤ, pocketPlus p n)ᶜ

end PWExtremals
