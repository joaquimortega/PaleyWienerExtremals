/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.LocalMaximal

/-!
# Gaussian regularisation and a contour shift for entire functions of exponential type

Auxiliary file for the proof of the reproducing formula (`ReproducingInput`, used in Lemma 2.2,
tex line 297). Let `f` be entire with `|f(x + iy)| ≤ C e^{a|x| + b|y|}`. For `γ > 0` and
`|ξ| ≥ b`, shifting the contour of `∫ f(x) e^{-γx²} e^{-iξx} dx` to the line
`Im z = ∓(|ξ| - b)/(2γ)` gives

`|∫ f(x) e^{-γx²} e^{-iξx} dx| ≤ 2 |C| √(π/γ) exp((a² - (|ξ| - b)²)/(4γ))`

(`norm_integral_gauss_mul_le`). So the Fourier transform of `f e^{-γx²}` is tiny outside
`|ξ| ≤ a + b` as `γ → 0`: the spectrum of `f` is contained in `[-(a + b), a + b]`.

The statements are ported from the formalization of the `L²` Paley–Wiener theorem in the
project `MR1923965` (`FourierFrames/Cited/PaleyWiener/Spectrum.lean`, by the same author); they
use Mathlib only.

## Main results

* `LiteratureReproducingAux.integral_line_shift`: the contour shift between two horizontal lines.
* `LiteratureReproducingAux.norm_integral_gauss_mul_le`: the Gaussian bound above.
* `LiteratureReproducingAux.fourier_mul_gauss_eq`: the Fourier transform of `f e^{-γx²}` in the
  form of the bound.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteratureReproducingAux

open MeasureTheory Complex Set Filter Topology
open scoped FourierTransform

/-! ### Contour shift for entire functions with Gaussian decay -/

/-- Contour shift between the real line and the line `Im z = y` for an entire function that is
integrable on both lines and whose integrals over the vertical sides `Re z = ±R` tend to `0`. -/
theorem integral_line_shift {H : ℂ → ℂ} (hH : Differentiable ℂ H) (y : ℝ)
    (hint0 : Integrable (fun x : ℝ ↦ H x))
    (hinty : Integrable (fun x : ℝ ↦ H (x + y * I)))
    (hR : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..y, ‖H (R + s * I)‖) atTop (𝓝 0))
    (hR' : Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..y, ‖H (-R + s * I)‖) atTop (𝓝 0)) :
    ∫ x : ℝ, H x = ∫ x : ℝ, H (x + y * I) := by
  have hrect : ∀ R : ℝ, (∫ x : ℝ in (-R)..R, H x) - (∫ x : ℝ in (-R)..R, H (x + y * I)) +
      I • (∫ s : ℝ in (0 : ℝ)..y, H (R + s * I)) -
      I • (∫ s : ℝ in (0 : ℝ)..y, H (-R + s * I)) = 0 := fun R ↦ by
    have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (-(R : ℂ)) (R + y * I)
      hH.differentiableOn
    simpa using this
  have hA : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, H x) atTop (𝓝 (∫ x : ℝ, H x)) :=
    intervalIntegral_tendsto_integral hint0 tendsto_neg_atTop_atBot tendsto_id
  have hB : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, H (x + y * I)) atTop
      (𝓝 (∫ x : ℝ, H (x + y * I))) :=
    intervalIntegral_tendsto_integral hinty tendsto_neg_atTop_atBot tendsto_id
  have key : ∀ {T : ℝ → ℝ → ℂ},
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..y, ‖T R s‖) atTop (𝓝 0) →
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..y, T R s) atTop (𝓝 0) := by
    intro T hT
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun R ↦ norm_nonneg _) (fun R ↦
      intervalIntegral.norm_integral_le_abs_integral_norm (a := 0) (b := y)
        (f := fun s ↦ T R s)) ?_
    simpa using hT.abs
  have hV := key (T := fun R s ↦ H (R + s * I)) hR
  have hV' := key (T := fun R s ↦ H (-R + s * I)) hR'
  have h1 : Tendsto (fun R : ℝ ↦ (∫ x : ℝ in (-R)..R, H x) - (∫ x : ℝ in (-R)..R, H (x + y * I)) +
      I • (∫ s : ℝ in (0 : ℝ)..y, H (R + s * I)) -
      I • (∫ s : ℝ in (0 : ℝ)..y, H (-R + s * I))) atTop
      (𝓝 ((∫ x : ℝ, H x) - (∫ x : ℝ, H (x + y * I)) + I • 0 - I • 0)) :=
    ((hA.sub hB).add (hV.const_smul I)).sub (hV'.const_smul I)
  simp only [hrect] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  exact sub_eq_zero.1 this

/-! ### Gaussian integrals -/

/-- Completing the square: `e^{bx - γx²} = e^{b²/(4γ)} e^{-γ(x - b/(2γ))²}`. -/
theorem exp_lin_sub_sq_eq (b : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    Real.exp (b * x - γ * x ^ 2) =
      Real.exp (b ^ 2 / (4 * γ)) * Real.exp (-γ * (x - b / (2 * γ)) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

/-- `x ↦ e^{bx - γx²}` is integrable for `γ > 0`. -/
theorem integrable_exp_lin_sub_sq (b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ Real.exp (b * x - γ * x ^ 2)) := by
  simp_rw [exp_lin_sub_sq_eq b hγ]
  exact ((integrable_exp_neg_mul_sq hγ).comp_sub_right (b / (2 * γ))).const_mul _

/-- `∫ e^{bx - γx²} dx = √(π/γ) e^{b²/(4γ)}`. -/
theorem integral_exp_lin_sub_sq (b : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, Real.exp (b * x - γ * x ^ 2) = Real.sqrt (Real.pi / γ) * Real.exp (b ^ 2 / (4 * γ)) :=
        by
  simp_rw [exp_lin_sub_sq_eq b hγ]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ Real.exp (-γ * x ^ 2))
    (b / (2 * γ))]
  have := integral_gaussian γ
  simp_rw [neg_mul] at this ⊢
  rw [this, mul_comm]

/-- `e^{a|x| - γx²} ≤ e^{ax - γx²} + e^{-ax - γx²}`. -/
theorem exp_abs_sub_sq_le (a : ℝ) {γ : ℝ} (x : ℝ) :
    Real.exp (a * |x| - γ * x ^ 2) ≤
      Real.exp (a * x - γ * x ^ 2) + Real.exp (-a * x - γ * x ^ 2) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]
    have : a * -x = -a * x := by ring
    rw [this]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- `x ↦ e^{a|x| - γx²}` is integrable for `γ > 0`. -/
theorem integrable_exp_abs_sub_sq {a : ℝ} {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * |x| - γ * x ^ 2)) := by
  refine Integrable.mono' ((integrable_exp_lin_sub_sq a hγ).add (integrable_exp_lin_sub_sq (-a) hγ))
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_abs_sub_sq_le a x

/-- `∫ e^{a|x| - γx²} dx ≤ 2 √(π/γ) e^{a²/(4γ)}`. -/
theorem integral_exp_abs_sub_sq_le {a : ℝ} {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : ℝ, Real.exp (a * |x| - γ * x ^ 2) ≤
      2 * Real.sqrt (Real.pi / γ) * Real.exp (a ^ 2 / (4 * γ)) := by
  calc ∫ x : ℝ, Real.exp (a * |x| - γ * x ^ 2)
      ≤ ∫ x : ℝ, (Real.exp (a * x - γ * x ^ 2) + Real.exp (-a * x - γ * x ^ 2)) :=
        integral_mono (integrable_exp_abs_sub_sq hγ)
          ((integrable_exp_lin_sub_sq a hγ).add (integrable_exp_lin_sub_sq (-a) hγ))
          fun x ↦ exp_abs_sub_sq_le a x
    _ = _ := by
        rw [integral_add (integrable_exp_lin_sub_sq a hγ) (integrable_exp_lin_sub_sq (-a) hγ),
          integral_exp_lin_sub_sq a hγ, integral_exp_lin_sub_sq (-a) hγ]
        ring_nf

/-! ### The pointwise bound on `∫ f(x) e^{-γx²} e^{-iξx} dx` -/

/-- The Gaussian-regularised, modulated integrand `f(z) e^{-γz²} e^{-iξz}`. -/
def gaussH (f : ℂ → ℂ) (γ ξ : ℝ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(γ : ℂ) * z ^ 2) * Complex.exp (-I * ξ * z)

/-- The integrand `gaussH f γ ξ` is entire when `f` is. -/
theorem differentiable_gaussH {f : ℂ → ℂ} (hd : Differentiable ℂ f) (γ ξ : ℝ) :
    Differentiable ℂ (gaussH f γ ξ) := by
  unfold gaussH
  fun_prop

/-- The size of `gaussH f γ ξ` at `x + is` when `|f(x + iy)| ≤ C e^{a|x| + b|y|}`. -/
theorem norm_gaussH_le {f : ℂ → ℂ} {C a b : ℝ}
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * |z.re| + b * |z.im|)) (γ ξ x s : ℝ) :
    ‖gaussH f γ ξ (x + s * I)‖ ≤
      |C| * Real.exp (a * |x| - γ * x ^ 2) * Real.exp (γ * s ^ 2 + b * |s| + ξ * s) := by
  unfold gaussH
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h1 := hC (x + s * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im] at h1
  have e1 : (-(γ : ℂ) * (x + s * I) ^ 2).re = -γ * (x ^ 2 - s ^ 2) := by
    simp [pow_two]
  have e2 : (-I * (ξ : ℂ) * (x + s * I)).re = ξ * s := by
    simp
  rw [e1, e2]
  have h2 : C * Real.exp (a * |x| + b * |s|) ≤ |C| * Real.exp (a * |x| + b * |s|) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  calc ‖f (x + s * I)‖ * Real.exp (-γ * (x ^ 2 - s ^ 2)) * Real.exp (ξ * s)
      ≤ (|C| * Real.exp (a * |x| + b * |s|)) * Real.exp (-γ * (x ^ 2 - s ^ 2)) * Real.exp (ξ * s) :=
          by
        gcongr
        exact h1.trans h2
    _ = _ := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- `e^{aR - γR²} → 0` as `R → ∞`, for `γ > 0`. -/
theorem tendsto_exp_gauss_zero (a : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun R : ℝ ↦ Real.exp (a * R - γ * R ^ 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ ↦ γ * R ^ 2 - a * R) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop ((a + 1) / γ), eventually_ge_atTop 0] with R hR hR0
    have : (a + 1) ≤ γ * R := by
      rwa [div_le_iff₀ hγ, mul_comm] at hR
    simp only [id]
    nlinarith [mul_nonneg hR0 (sub_nonneg.2 this)]
  have := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  refine this.congr fun R ↦ ?_
  simp only [Function.comp]
  congr 1; ring

/-- **The Gaussian bound.** If `f` is entire with `|f(x + iy)| ≤ C e^{a|x| + b|y|}`, `γ > 0` and
`b ≤ |ξ|`, then `|∫ f(x) e^{-γx²} e^{-iξx} dx| ≤ 2 |C| √(π/γ) exp((a² - (|ξ| - b)²)/(4γ))`. Proof:
shift the contour to the line `Im z = ∓(|ξ| - b)/(2γ)`. -/
theorem norm_integral_gauss_mul_le {f : ℂ → ℂ} (hd : Differentiable ℂ f) {C a b : ℝ}
    (hb : 0 ≤ b) (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * |z.re| + b * |z.im|))
    {γ : ℝ} (hγ : 0 < γ) {ξ : ℝ} (hξ : b ≤ |ξ|) :
    ‖∫ x : ℝ, f x * Complex.exp (-(γ : ℂ) * (x : ℂ) ^ 2) * Complex.exp (-I * ξ * x)‖ ≤
      2 * |C| * Real.sqrt (Real.pi / γ) * Real.exp ((a ^ 2 - (|ξ| - b) ^ 2) / (4 * γ)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = |ξ| - b := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = κ / (2 * γ) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, |y| = Y ∧ ξ * y = -(|ξ| * Y) := by
    rcases le_total 0 ξ with h | h
    · exact ⟨-Y, by simp [abs_of_nonneg hY0], by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨Y, abs_of_nonneg hY0, by rw [abs_of_nonpos h]; ring⟩
  have hHd := differentiable_gaussH hd γ ξ
  have hHc : Continuous (gaussH f γ ξ) := hHd.continuous
  have hbd := norm_gaussH_le hC γ ξ
  have hint : ∀ s : ℝ, Integrable (fun x : ℝ ↦ gaussH f γ ξ (x + s * I)) := by
    intro s
    refine Integrable.mono' ((integrable_exp_abs_sub_sq (a := a) hγ).const_mul
      (|C| * Real.exp (γ * s ^ 2 + b * |s| + ξ * s))) ?_ ?_
    · exact (hHc.comp (by fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      refine (hbd x s).trans (le_of_eq ?_)
      ring
  have hV : ∀ X : ℝ, ‖∫ s in (0 : ℝ)..y, ‖gaussH f γ ξ (X + s * I)‖‖ ≤
      (|C| * Real.exp (γ * Y ^ 2 + (b + |ξ|) * Y) * Real.exp (a * |X| - γ * X ^ 2)) * |y| := by
    intro X
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
      (f := fun s ↦ ‖gaussH f γ ξ (X + s * I)‖)
      (C := |C| * Real.exp (γ * Y ^ 2 + (b + |ξ|) * Y) * Real.exp (a * |X| - γ * X ^ 2))
      (fun s hs ↦ by
        have hs' : |s| ≤ Y := by
          rw [← hy1]
          rcases le_total 0 y with h | h
          · rw [Set.uIoc_of_le h] at hs
            rw [abs_of_nonneg h, abs_of_nonneg hs.1.le]; exact hs.2
          · rw [Set.uIoc_of_ge h] at hs
            rw [abs_of_nonpos h, abs_of_nonpos hs.2]; linarith [hs.1]
        rw [norm_norm]
        refine (hbd X s).trans ?_
        have h1 : γ * s ^ 2 + b * |s| + ξ * s ≤ γ * Y ^ 2 + (b + |ξ|) * Y := by
          have e1 : s ^ 2 ≤ Y ^ 2 := by
            rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg _) hs' 2
          have e2 : ξ * s ≤ |ξ| * Y := by
            calc ξ * s ≤ |ξ * s| := le_abs_self _
              _ = |ξ| * |s| := abs_mul _ _
              _ ≤ |ξ| * Y := mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hs' hb]
        calc |C| * Real.exp (a * |X| - γ * X ^ 2) * Real.exp (γ * s ^ 2 + b * |s| + ξ * s)
            ≤ |C| * Real.exp (a * |X| - γ * X ^ 2) * Real.exp (γ * Y ^ 2 + (b + |ξ|) * Y) := by
              gcongr
          _ = _ := by ring)
    simpa [Real.norm_eq_abs] using this
  have hgb : ∀ X : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → |X R| = R) →
      Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..y, ‖gaussH f γ ξ (X R + s * I)‖) atTop (𝓝 0) := by
    intro X hX
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun R : ℝ ↦ (|C| * Real.exp (γ * Y ^ 2 + (b + |ξ|) * Y) *
      Real.exp (a * R - γ * R ^ 2)) * |y|) (Eventually.of_forall fun R ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      have := hV (X R)
      rw [hX R hR, show γ * X R ^ 2 = γ * R ^ 2 by rw [← sq_abs (X R), hX R hR]] at this
      exact this
    · have := (((tendsto_exp_gauss_zero a hγ).const_mul
        (|C| * Real.exp (γ * Y ^ 2 + (b + |ξ|) * Y))).mul_const |y|)
      simpa [mul_assoc] using this
  have hR := hgb (fun R ↦ R) (fun R hR ↦ abs_of_nonneg hR)
  have hR' := hgb (fun R ↦ -R) (fun R hR ↦ by rw [abs_neg, abs_of_nonneg hR])
  simp only [Complex.ofReal_neg] at hR'
  have hshift := integral_line_shift hHd y (by simpa using hint 0) (hint y) hR hR'
  have hexp : γ * y ^ 2 + b * |y| + ξ * y = -(κ ^ 2 / (4 * γ)) := by
    have : y ^ 2 = Y ^ 2 := by rw [← sq_abs y, hy1]
    rw [this, hy1, hy2, hY]
    have hγ' : γ ≠ 0 := hγ.ne'
    have : b = |ξ| - κ := by linarith
    rw [this]
    field_simp
    ring
  have e : (∫ x : ℝ, f x * Complex.exp (-(γ : ℂ) * (x : ℂ) ^ 2) * Complex.exp (-I * ξ * x)) =
      ∫ x : ℝ, gaussH f γ ξ x := rfl
  rw [e, hshift, ← hκ]
  calc ‖∫ x : ℝ, gaussH f γ ξ (x + y * I)‖ ≤ ∫ x : ℝ, ‖gaussH f γ ξ (x + y * I)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, |C| * Real.exp (-(κ ^ 2 / (4 * γ))) * Real.exp (a * |x| - γ * x ^ 2) :=
        integral_mono (hint y).norm ((integrable_exp_abs_sub_sq hγ).const_mul _) fun x ↦
          (hbd x y).trans (le_of_eq (by rw [hexp]; ring))
    _ = |C| * Real.exp (-(κ ^ 2 / (4 * γ))) * ∫ x : ℝ, Real.exp (a * |x| - γ * x ^ 2) :=
        integral_const_mul _ _
    _ ≤ |C| * Real.exp (-(κ ^ 2 / (4 * γ))) *
          (2 * Real.sqrt (Real.pi / γ) * Real.exp (a ^ 2 / (4 * γ))) :=
        mul_le_mul_of_nonneg_left (integral_exp_abs_sub_sq_le hγ) (by positivity)
    _ = _ := by
        have : (a ^ 2 - κ ^ 2) / (4 * γ) = a ^ 2 / (4 * γ) + -(κ ^ 2 / (4 * γ)) := by ring
        rw [this, Real.exp_add]
        ring

/-- The Fourier transform of `f e^{-γ·²}` in the form of `norm_integral_gauss_mul_le`. -/
theorem fourier_mul_gauss_eq (f : ℂ → ℂ) (γ w : ℝ) :
    𝓕 (fun x : ℝ ↦ f x * ((Real.exp (-γ * x ^ 2) : ℝ) : ℂ)) w =
      ∫ x : ℝ, f x * Complex.exp (-(γ : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-I * ((2 * Real.pi * w : ℝ) : ℂ) * x) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, Complex.ofReal_exp]
  push_cast
  ring_nf


end PWExtremals.LiteratureReproducingAux
