/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.CartwrightLevinsonCount
public import PWExtremals.Literature.HadamardPartialFraction
public import PWExtremals.Proofs.PowerIdentity

/-!
# Poisson sums over the zeros of a real function with real zeros

Second part of the proof of `CartwrightLevinsonInput`
(`PWExtremals.Literature.CartwrightLevinson`). Let `f` be entire of exponential type, real on
`ℝ`, with `f 0 = 1` and real simple zeros. Taking imaginary parts in Hadamard's partial
fractions (`hadamardPartialFractionInput_holds`) gives, on the upper half-plane,

`∑_t Im z / ((Re z - t)² + (Im z)²) = -Im (f'(z)/f(z))`

(`hasSum_poissonKernel`; the sum runs over the real zeros `t`). Integrating over a horizontal
segment gives the sum of the angles subtended by `[a, b]` at the points `t + iy`
(`hasSum_poissonAngle`), and with a branch `L` of `log f` on the upper half-plane
(`hasSum_poissonAngle_logBranch`)

`∑_t poissonAngle t a b y = Im L(a + iy) - Im L(b + iy)`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureCartwrightAux

/-- A function with real zeros does not vanish off the real axis. -/
theorem ne_zero_of_im_ne_zero {f : ℂ → ℂ} (hZ : RealSimpleZeros f) {z : ℂ} (hz : z.im ≠ 0) :
    f z ≠ 0 :=
  fun h ↦ hz (hZ.1 z h)

/-- The point `x + iy`, `y > 0`, lies in the upper half-plane. -/
theorem ofReal_add_mul_I_mem (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * I ∈ upperHalfPlane := by
  change 0 < ((x : ℂ) + y * I).im
  simpa using hy

/-- **Poisson sum over the zeros.** For `f` entire of exponential type at most `π`, real on
`ℝ`, with `f 0 = 1` and real simple zeros, the Poisson kernels of the zeros sum to
`-Im (f'/f)` on the upper half-plane. -/
theorem hasSum_poissonKernel {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hZ : RealSimpleZeros f) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun t : {t : ℝ // f t = 0} ↦ z.im / ((z.re - t) ^ 2 + z.im ^ 2))
      (-(deriv f z / f z).im) := by
  have h := hadamardPartialFractionInput_holds f hf h0 hZ z (ne_zero_of_im_ne_zero hZ hz.ne')
  have h2 := ((Complex.hasSum_iff _ _).1 h).2.neg
  have h3 : (deriv f z / f z - deriv f 0).im = (deriv f z / f z).im := by
    have h4 := PowerIdentityAux.im_deriv_eq_zero hf.1 hreal 0
    simp only [ofReal_zero] at h4
    rw [sub_im, h4, sub_zero]
  rw [h3] at h2
  convert h2 using 1
  funext t
  have h4 : (1 / ((t : ℝ) : ℂ)).im = 0 := by
    rw [one_div, ← ofReal_inv, ofReal_im]
  rw [add_im, h4, add_zero, one_div, inv_im, normSq_apply]
  simp only [sub_im, sub_re, ofReal_im, ofReal_re, sub_zero]
  rw [neg_div, neg_neg]
  congr 1
  ring

/-- The logarithmic derivative of a function with real zeros is continuous along a horizontal
line off the real axis. -/
theorem continuous_logDeriv_horizontal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hZ : RealSimpleZeros f) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ deriv f (x + y * I) / f (x + y * I) := by
  refine Continuous.div ((hf.contDiff.continuous_deriv le_rfl).comp (by fun_prop))
    (hf.continuous.comp (by fun_prop)) fun x ↦ ne_zero_of_im_ne_zero hZ ?_
  simpa using hy.ne'

/-- **Sum of the subtended angles.** Integrating the Poisson sum over `[a, b]` at height `y`:
the angles subtended by `[a, b]` at the points `t + iy`, `t` a zero, sum to
`∫_a^b -Im (f'/f)(x + iy) dx`. -/
theorem hasSum_poissonAngle {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hZ : RealSimpleZeros f) (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun t : {t : ℝ // f t = 0} ↦ poissonAngle t a b y)
      (∫ x in a..b, -(deriv f (x + y * I) / f (x + y * I)).im) := by
  have hpt : ∀ x : ℝ, HasSum (fun t : {t : ℝ // f t = 0} ↦ y / ((x - t) ^ 2 + y ^ 2))
      (-(deriv f (x + y * I) / f (x + y * I)).im) := by
    intro x
    have h := hasSum_poissonKernel hf h0 hreal hZ (z := x + y * I) (by simpa using hy)
    simpa using h
  have : Countable {t : ℝ // f t = 0} := by
    have hc := (hpt 0).summable.countable_support
    have hsupp : Function.support
        (fun t : {t : ℝ // f t = 0} ↦ y / ((0 - (t : ℝ)) ^ 2 + y ^ 2)) = Set.univ := by
      ext t
      simp only [Function.mem_support, mem_univ, iff_true]
      positivity
    rw [hsupp] at hc
    exact Set.countable_univ_iff.1 hc
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := a) (b := b)
    (F := fun (t : {t : ℝ // f t = 0}) (x : ℝ) ↦ y / ((x - t) ^ 2 + y ^ 2))
    (f := fun x : ℝ ↦ -(deriv f (x + y * I) / f (x + y * I)).im)
    (fun t x ↦ y / ((x - t) ^ 2 + y ^ 2))
    (fun t ↦ (continuous_poissonKernel t hy).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun x _ ↦ by rw [Real.norm_of_nonneg (by positivity)])
    (ae_of_all _ fun x _ ↦ (hpt x).summable) ?_ (ae_of_all _ fun x _ ↦ hpt x)
  · refine key.congr_fun ?_
    intro t
    rw [poissonAngle_eq_integral _ a b hy]
  · have heq : (fun x : ℝ ↦ ∑' t : {t : ℝ // f t = 0}, y / ((x - t) ^ 2 + y ^ 2)) =
        fun x : ℝ ↦ -(deriv f (x + y * I) / f (x + y * I)).im :=
      funext fun x ↦ (hpt x).tsum_eq
    rw [heq]
    exact (Complex.continuous_im.comp (continuous_logDeriv_horizontal hf.1 hZ hy)).neg
      |>.intervalIntegrable _ _

/-- **The sum of the subtended angles through a branch of `log f`.** With `L` a branch of
`log f` on the upper half-plane, the sum over the zeros `t` of the angles subtended by `[a, b]`
at `t + iy` is `Im L(a + iy) - Im L(b + iy)` (minus the variation of `arg f` along the horizontal
segment). -/
theorem hasSum_poissonAngle_logBranch {f L : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hZ : RealSimpleZeros f) (hL : IsLogBranch f L) (a b : ℝ)
    {y : ℝ} (hy : 0 < y) :
    HasSum (fun t : {t : ℝ // f t = 0} ↦ poissonAngle t a b y)
      ((L (a + y * I)).im - (L (b + y * I)).im) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (L (x + y * I)).im)
      (deriv f (x + y * I) / f (x + y * I)).im x := by
    intro x
    have h1 := PowerIdentityAux.hasDerivAt_logBranch hL hf.1 (ofReal_add_mul_I_mem x hy)
    have h2 : HasDerivAt (fun w : ℂ ↦ L (w + y * I)) (deriv f (x + y * I) / f (x + y * I))
        (x : ℂ) := h1.comp_add_const (x : ℂ) (y * I)
    exact PowerIdentityAux.hasDerivAt_im_comp_ofReal h2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ ↦ hd x)
    ((Complex.continuous_im.comp (continuous_logDeriv_horizontal hf.1 hZ hy)).intervalIntegrable
      _ _)
  have h := hasSum_poissonAngle hf h0 hreal hZ a b hy
  rw [intervalIntegral.integral_neg] at h
  rw [hint, neg_sub] at h
  exact h

end LiteratureCartwrightAux

end PWExtremals
