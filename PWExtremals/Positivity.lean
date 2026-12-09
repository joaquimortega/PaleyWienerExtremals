/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes
public import PWExtremals.FourierContinuation
public import PWExtremals.PeriodicMap
public import PWExtremals.PhaseMap

/-!
# Absolute monotonicity of the Fourier transform for `p > 2`

This file formalizes §8 of the paper and formula (1.7) of the introduction: for `p > 2`,
`φ̂_p(ξ) = 2 ∫₀^∞ K_p(y) cosh(ξy) dy` with `K_p(y) = Re J_p(iy) > 0`, where
`J_p(z) = φ_p(z) e^{iπϱ_p(z)} / sin(πϱ_p(z))`, hence `φ̂_p` is absolutely monotonic on `[0, π)`.

* `jFun p ρ z = α_p z^{-2/p} ϱ'(z)^{-1/p} e^{iπϱ(z)}`; by the amplitude identity this is
  `φ_p(z) e^{iπϱ_p(z)} / sin(πϱ_p(z))`, without removable singularities at the `τ_n`.
* `IsContourKernel p φ J`: the properties of `J` used in the contour argument. The bound
  `‖J z‖ ≤ C ‖z‖^{-2/p} e^{-π Im z}` corrects the source, which claims that `J_p` is analytic in
  the closed right half-plane with `|J_p(z)| ≤ C e^{-π Im z}`: `J_p` is singular at `0`
  (`ϱ_p(0) = 0`; for `p = 2`, `J_2(z) = e^{iπz}/(πz)`).
* `ContourKernelStatement p`: **a gap in §8, not proved correctly in the source** (notebook
  entry E1): the continued phase map gives a kernel `jFun p ρ` with `IsContourKernel`. It is
  to be proved in the implementation phase along the plan in `blueprint/modules/Positivity.md`
  (§4.4), from the asymptotics of `PhaseMap` and the behaviour of `H_p` at `0`.
* `coshTransform K ξ = 2 ∫₀^∞ K(y) cosh(ξy) dy`.

Proved here: the identity (8.2) `Re(e^{iw}/sin w) = sin 2u / (cosh 2v - cos 2u)` and its
positivity for `0 < u < π/2`; the localization `0 < Re ϱ_p(iy) < 1/2` from (8.1), the value of
`Im Υ_p` on `Re w = 1/2` and (4.4) (by strict monotonicity of `Im Υ_p` in `Re w`); the
positivity of `φ_p(iy)`; and `Re J_p(iy) > 0`. The values (8.1) and `Im Υ_p(1/2 + iy) = -π/2`
are `UpsilonImAxisStatement` and `UpsilonImHalfLineStatement` of `PeriodicMap`. The statements
`ImagAxisPhaseStatement`, `ContourKernelStatement`, `ContourIdentityStatement`,
`PositiveIntegralStatement` and `AbsolutelyMonotoneStatement` are proved in the implementation
phase; see `blueprint/modules/Positivity.md`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology ComplexConjugate
open scoped ContDiff

/-! ### Definitions and statements -/

/-- The closed first quadrant `{z : Re z ≥ 0, Im z ≥ 0}`. -/
def closedQuadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}

/-- The function `J_p(z) = α_p z^{-2/p} ϱ'(z)^{-1/p} e^{iπϱ(z)}` of §8 (principal powers). By
`AmplitudeIdentityStatement` it equals `φ_p(z) e^{iπϱ_p(z)} / sin(πϱ_p(z))` where
`sin(πϱ_p(z)) ≠ 0`. -/
def jFun (p : ℝ) (ρ : ℂ → ℂ) (z : ℂ) : ℂ :=
  alphaP p * z ^ (-(2 / p : ℂ)) * deriv ρ z ^ (-(1 / p : ℂ)) *
    Complex.exp (Real.pi * I * ρ z)

/-- The cosh transform `2 ∫₀^∞ K(y) cosh(ξy) dy` of (1.7). -/
def coshTransform (K : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  2 * ∫ y in Ioi (0 : ℝ), K y * Real.cosh (ξ * y)

/-- The properties of `J` used to move the integral `∫₀^∞ φ(x) cos(ξx) dx` to the imaginary axis:
continuity on the closed quadrant minus the origin, holomorphy inside, `Im J = φ` on the
positive half-line, and `‖J z‖ ≤ C ‖z‖^{-2/p} e^{-π Im z}` (corrected form of the bound in §8;
that `J_p` has these properties is `ContourKernelStatement`, a gap in the source). -/
structure IsContourKernel (p : ℝ) (φ J : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn J (closedQuadrant \ {0})
  differentiableOn : DifferentiableOn ℂ J {z | 0 < z.re ∧ 0 < z.im}
  im_eq : ∀ x : ℝ, 0 < x → (J x).im = (φ x).re
  bound : ∃ C : ℝ, ∀ z ∈ closedQuadrant, z ≠ 0 →
    ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))

/-- Equation (4.4): `Im Ψ_p(iy) = π/2` for `y > 0` (for even `φ_p`). -/
def ImagAxisPhaseStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2

/-- **Gap in §8 (tex 1303–1311), not proved correctly in the source; notebook entry E1.** For
`p > 2`, the continued phase map `ρ` (a phase map on `Ω_p` satisfying the amplitude identity
there) yields a kernel `J_p = jFun p ρ` with the properties `IsContourKernel` needed to move
`∫₀^∞ φ_p(x) cos(ξx) dx` to the imaginary axis. The source asserts instead that `J_p` is
analytic in the closed right half-plane with `|J_p(z)| ≤ C e^{-π Im z}`, which is false at `0`
and insufficient at `∞`. `ρ` is existential because `jFun p ρ` must be continuous up to the
edges of the quadrant, where only the analytic continuation of `ϱ_p` is meaningful. Proof plan
in `blueprint/modules/Positivity.md`, §4.4: holomorphy across `(0, ∞)` by Schwarz reflection,
`Im J_p = φ_p` from the real amplitude identity, `|ϱ_p(z)| ≍ |z|^{1/(p-1)}` near `0` and
uniform asymptotics of `ϱ_p` from (6.5) near the imaginary axis. -/
def ContourKernelStatement (p : ℝ) : Prop :=
  2 < p → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W → IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      AmplitudeIdentityStatement p φ ρ (phaseDomain p W) ∧ IsContourKernel p φ (jFun p ρ)

/-- The localization used after (8.2): `πϱ_p(iy) = u + iv` with `0 < u < π/2` and `v > 0`. -/
def PhaseStripStatement (ρ : ℂ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → 0 < (ρ (y * I)).re ∧ (ρ (y * I)).re < 1 / 2 ∧ 0 < (ρ (y * I)).im

/-- The contour identity of §8: for `|ξ| < π`,
`2 ∫₀^R φ(x) cos(ξx) dx → 2 ∫₀^∞ Re J(iy) cosh(ξy) dy` as `R → ∞`. -/
def ContourIdentityStatement (φ J : ℂ → ℂ) : Prop :=
  ∀ ξ ∈ Ioo (-Real.pi) Real.pi,
    Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x)) atTop
      (𝓝 (coshTransform (fun y ↦ (J (y * I)).re) ξ))

/-- Formula (1.7): there is a positive continuous `K_p` on `(0, ∞)` with
`K_p(y) ≤ C y^{-2/p} e^{-πy}` such that `φ̂_p(ξ) = 2 ∫₀^∞ K_p(y) cosh(ξy) dy`, both as the
improper Fourier integral on `(-π, π)` and as the density of the cosine representation. -/
def PositiveIntegralStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ K : ℝ → ℝ, ContinuousOn K (Ioi 0) ∧ (∀ y, 0 < y → 0 < K y) ∧
    (∃ C : ℝ, ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y))) ∧
    (∀ ξ ∈ Ioo (-Real.pi) Real.pi,
      Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x)) atTop
        (𝓝 (coshTransform K ξ))) ∧
    CosineRepresentation φ (fun ξ ↦ (coshTransform K ξ : ℂ))

/-- `f` is smooth on `(-π, π)`, absolutely monotonic on `[0, π)`, and all its derivatives are
strictly positive on `(0, π)` (the consequence of (1.7) stated in the introduction). -/
def AbsolutelyMonotoneStatement (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioo (-Real.pi) Real.pi) ∧
    (∀ k : ℕ, ∀ ξ ∈ Ico 0 Real.pi, 0 ≤ iteratedDeriv k f ξ) ∧
    ∀ k : ℕ, ∀ ξ ∈ Ioo 0 Real.pi, 0 < iteratedDeriv k f ξ

/-! ### The kernel `Re(e^{iw}/sin w)` (8.2) -/

/-- Identity behind (8.2): `Re(e^{iw}/sin w) = sin 2u / (cosh 2v - cos 2u)` for `w = u + iv`
(both sides vanish when `sin w = 0`). -/
theorem re_exp_mul_I_div_sin (w : ℂ) :
    (Complex.exp (I * w) / Complex.sin w).re =
      Real.sin (2 * w.re) / (Real.cosh (2 * w.im) - Real.cos (2 * w.re)) := by
  have hs : Complex.sin w = (Real.sin w.re * Real.cosh w.im : ℝ) +
      (Real.cos w.re * Real.sinh w.im : ℝ) * I := by
    rw [Complex.sin_eq]; push_cast; ring
  have he : Complex.exp (I * w) = (Real.exp (-w.im) * Real.cos w.re : ℝ) +
      (Real.exp (-w.im) * Real.sin w.re : ℝ) * I := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos]
    simp only [mul_re, I_re, I_im, mul_im, zero_mul, one_mul, zero_sub, zero_add]
    push_cast; ring
  rw [he, hs, div_re]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, normSq_add_mul_I]
  have hexp : Real.exp (-w.im) * (Real.cosh w.im + Real.sinh w.im) = 1 := by
    rw [Real.cosh_add_sinh, ← Real.exp_add]; simp
  set N := (Real.sin w.re * Real.cosh w.im) ^ 2 + (Real.cos w.re * Real.sinh w.im) ^ 2 with hN
  have hden : Real.cosh (2 * w.im) - Real.cos (2 * w.re) = 2 * N := by
    rw [Real.cos_two_mul, Real.cosh_two_mul, hN]
    have hcs := Real.cosh_sq w.im
    have hsc := Real.sin_sq_add_cos_sq w.re
    nlinarith [hcs, hsc]
  rw [hden, Real.sin_two_mul, ← add_div, mul_assoc 2, mul_div_mul_left _ _ two_ne_zero]
  congr 1
  linear_combination (Real.sin w.re * Real.cos w.re) * hexp

/-- Positivity in (8.2): `Re(e^{iw}/sin w) > 0` when `0 < Re w < π/2`. -/
theorem re_exp_mul_I_div_sin_pos {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < Real.pi / 2) :
    0 < (Complex.exp (I * w) / Complex.sin w).re := by
  rw [re_exp_mul_I_div_sin]
  have hsin : 0 < Real.sin (2 * w.re) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos : Real.cos (2 * w.re) < 1 := by
    rw [Real.cos_two_mul]
    have hc0 : 0 < Real.cos w.re := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hc1 : Real.cos w.re < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl h1.le h0
      simpa using this
    nlinarith
  have hcosh : 1 ≤ Real.cosh (2 * w.im) := Real.one_le_cosh _
  exact div_pos hsin (by linarith)

/-! ### Localization of `ϱ_p(iy)` -/

/-- Strict monotonicity argument: if `Υ' = c/H` with `c > 0` and `Im H > 0` on `ℍ`, then
`Re w ↦ Im Υ(w)` is strictly decreasing on horizontal lines; with the values (8.1) on
`Re w = 0` and `-π/2` on `Re w = 1/2`, every `w ∈ ℍ` with `Im Υ(w) = π/2` satisfies
`0 < Re w < 1/2` when `p > 2`. -/
theorem re_mem_Ioo_of_im_strictAnti {p c : ℝ} (hp : 2 < p) (hc : 0 < c) {Υ H : ℂ → ℂ}
    (hderiv : ∀ w : ℂ, 0 < w.im → HasDerivAt Υ (c / H w) w)
    (hH : ∀ w : ℂ, 0 < w.im → 0 < (H w).im)
    (h0 : ∀ y : ℝ, 0 < y → (Υ (y * I)).im = (p - 1) * Real.pi / 2)
    (h12 : ∀ y : ℝ, 0 < y → (Υ (1 / 2 + y * I)).im = -(Real.pi / 2))
    {w : ℂ} (hw : 0 < w.im) (hΥw : (Υ w).im = Real.pi / 2) :
    0 < w.re ∧ w.re < 1 / 2 := by
  set η := w.im with hη
  let f : ℝ → ℝ := fun x ↦ (Υ (x + η * I)).im
  have hf : ∀ x : ℝ, HasDerivAt f (c / H (x + η * I)).im x := by
    intro x
    have hmem : 0 < ((x : ℂ) + η * I).im := by simpa using hw
    have h1 : HasDerivAt (fun y : ℝ ↦ Υ (y + η * I)) (c / H (x + η * I)) x := by
      have h2 : HasDerivAt (fun z : ℂ ↦ Υ (z + η * I)) (c / H (x + η * I)) x := by
        have := (hderiv _ hmem).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (η * I))
        simpa only [Function.comp_def, id, mul_one] using this
      exact h2.comp_ofReal
    exact (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x h1
  have hneg : ∀ x : ℝ, deriv f x < 0 := by
    intro x
    rw [(hf x).deriv]
    have hmem : 0 < ((x : ℂ) + η * I).im := by simpa using hw
    have hHx := hH _ hmem
    rw [div_im]
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
    have hns : 0 < normSq (H (x + η * I)) := by
      rw [normSq_pos]; intro h0; rw [h0] at hHx; simp at hHx
    have : 0 < c * (H (x + η * I)).im / normSq (H (x + η * I)) := by positivity
    linarith
  have hanti : StrictAnti f := strictAnti_of_deriv_neg hneg
  have hfw : f w.re = Real.pi / 2 := by
    simp only [f, hη]; rw [Complex.re_add_im]; exact hΥw
  have hf0 : f 0 = (p - 1) * Real.pi / 2 := by simpa [f] using h0 η hw
  have hf12 : f (1 / 2) = -(Real.pi / 2) := by
    have := h12 η hw
    simp only [f]; push_cast; exact this
  constructor
  · by_contra h
    push Not at h
    have := hanti.antitone h
    rw [hfw, hf0] at this
    nlinarith [Real.pi_pos]
  · by_contra h
    push Not at h
    have := hanti.antitone h
    rw [hfw, hf12] at this
    linarith [Real.pi_pos]

/-- The localization `0 < Re ϱ_p(iy) < 1/2`, `Im ϱ_p(iy) > 0` (used after (8.2)), from (4.4),
(8.1) (`UpsilonImAxisStatement`), `Im Υ_p(1/2 + iy) = -π/2` (`UpsilonImHalfLineStatement`),
`Im H_p > 0` on `ℍ` and `p ℓ_p > 0`, for `p > 2`. -/
theorem phaseStrip {p : ℝ} (hp : 2 < p) {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hℓ : 0 < p * ellP p)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hiy : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ Ω)
    (hΨ : ImagAxisPhaseStatement p W) (hax : UpsilonImAxisStatement p)
    (hhalf : UpsilonImHalfLineStatement p) :
    PhaseStripStatement ρ := by
  intro y hy
  have hz := hiy y hy
  have hw : 0 < (ρ (y * I)).im := hρ.mapsTo hz
  have hval : (Υ (ρ (y * I))).im = Real.pi / 2 := by rw [hρ.comp_eq _ hz]; exact hΨ y hy
  have hderiv : ∀ w : ℂ, 0 < w.im →
      HasDerivAt Υ (((p * ellP p : ℝ) : ℂ) / periodicH p w) w := by
    intro w hw'
    have := hΥ.hasDerivAt w hw'
    push_cast
    exact this
  obtain ⟨h1, h2⟩ := re_mem_Ioo_of_im_strictAnti hp hℓ hderiv (fun w hw' ↦ hH w hw')
    (hax (by linarith) Υ hΥ) (hhalf (by linarith) Υ hΥ) hw hval
  exact ⟨h1, h2, hw⟩

/-! ### Positivity of `K_p(y) = Re J_p(iy)` -/

/-- An even entire function, real on the real line, with only real zeros and `φ(0) = 1` is real
and positive on the imaginary axis (used for `φ_p(iy) > 0` in (8.2)). -/
theorem imaginaryAxis_real_pos {φ : ℂ → ℂ} (hφ : Continuous φ) (heven : ∀ z, φ (-z) = φ z)
    (hreal : ∀ z, φ (conj z) = conj (φ z)) (hzeros : ∀ z, φ z = 0 → z.im = 0)
    (h0 : φ 0 = 1) (y : ℝ) : (φ (y * I)).im = 0 ∧ 0 < (φ (y * I)).re := by
  have him : ∀ t : ℝ, (φ (t * I)).im = 0 := by
    intro t
    have h1 : conj (φ (t * I)) = φ (t * I) := by
      rw [← hreal, ← heven]; congr 1; simp
    exact Complex.conj_eq_iff_im.mp h1
  refine ⟨him y, ?_⟩
  by_contra hneg
  push Not at hneg
  set f : ℝ → ℝ := fun t ↦ (φ (t * I)).re
  have hfc : Continuous f := by fun_prop
  have hmem : (0 : ℝ) ∈ uIcc (f 0) (f y) := by
    have : f 0 = 1 := by simp [f, h0]
    rw [this]; exact mem_uIcc.mpr (Or.inr ⟨hneg, zero_le_one⟩)
  obtain ⟨t, -, hft⟩ := intermediate_value_uIcc hfc.continuousOn hmem
  have hzero : φ (t * I) = 0 := Complex.ext hft (him t)
  have := hzeros _ hzero
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
  rw [this] at hzero
  simp [h0] at hzero

/-- `Re J_p(iy) > 0` (end of §8): from the amplitude identity at `iy`, the localization
`0 < Re ϱ_p(iy) < 1/2` and `φ_p(iy) > 0`, via (8.2). -/
theorem re_jFun_pos {p : ℝ} {φ ρ : ℂ → ℂ} {Ω : Set ℂ} (hA : AmplitudeIdentityStatement p φ ρ Ω)
    {z : ℂ} (hz : z ∈ Ω) (hφim : (φ z).im = 0) (hφre : 0 < (φ z).re)
    (h0 : 0 < (ρ z).re) (h1 : (ρ z).re < 1 / 2) : 0 < (jFun p ρ z).re := by
  set w := (Real.pi : ℂ) * ρ z with hw
  have hwre : w.re = Real.pi * (ρ z).re := by simp [hw]
  have hw0 : 0 < w.re := by rw [hwre]; exact mul_pos Real.pi_pos h0
  have hw1 : w.re < Real.pi / 2 := by rw [hwre]; nlinarith [Real.pi_pos]
  have hsin : Complex.sin w ≠ 0 := by
    intro hs
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp hs
    have hre : w.re = k * Real.pi := by rw [hk]; simp
    have hk0 : (0 : ℝ) < k := by
      by_contra hk0; push Not at hk0; nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) < 1 / 2 := by
      by_contra hk1; push Not at hk1; nlinarith [Real.pi_pos]
    have h0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have h1' : k < 1 := by
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast this
    omega
  have hJ : jFun p ρ z = φ z * (Complex.exp (I * w) / Complex.sin w) := by
    have he : Complex.exp (Real.pi * I * ρ z) = Complex.exp (I * w) := by
      rw [hw]; ring_nf
    rw [hA z hz, jFun, ← hw, he]
    field_simp
  rw [hJ, mul_re, hφim, zero_mul, sub_zero]
  exact mul_pos hφre (re_exp_mul_I_div_sin_pos hw0 hw1)

end PWExtremals
