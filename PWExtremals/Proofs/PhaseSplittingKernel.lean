/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseMap

/-!
# The correction term `K` of (6.5) as a Cauchy integral

Analytic properties of `phaseCorrectionK a ω`, the correction term
`K(z) = (1/π) ∫_{|t| > a} ω(t) / (z - it) dt` of (6.5) (Section 6.2 of the paper) for an even
density `ω`, written as `(2/π) ∫_{t > a} z ω(t) / (z² + t²) dt`: it is real on the real axis,
holomorphic in the right half-plane, bounded by `C (Re z)^{-1/2}` in the closed first quadrant,
and at a point `iy₀` of the imaginary axis where `ω` is Lipschitz it has a boundary value from
the right half-plane with real part `ω(y₀)` (Poisson kernel). The proofs use the splitting
`2z / (z² + t²) = 1 / (z - it) + 1 / (z + it)`. Helper lemmas carry the prefix `kernel`.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseSplittingAux

open MeasureTheory Complex Set Filter Topology

/-! ### Reality on the real axis -/

/-- K is real on the real axis. -/
theorem phaseCorrectionK_ofReal_im (a : ℝ) (ω : ℝ → ℝ) (x : ℝ) :
    (phaseCorrectionK a ω x).im = 0 := by
  have h : ∀ t : ℝ, (x : ℂ) * (ω t : ℂ) / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2) =
      ((x * ω t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) := fun t ↦ by push_cast; ring
  simp only [phaseCorrectionK, h]
  rw [integral_complex_ofReal, show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_mul, ofReal_im]

/-! ### Cauchy integrals away from their support -/

/-- If `r ≤ ‖z₀ - c‖` and `‖z - z₀‖ < r / 2`, then `r / 2 ≤ ‖z - c‖`. -/
theorem kernel_half_le_norm_sub {z₀ z c : ℂ} {r : ℝ} (hz : z ∈ Metric.ball z₀ (r / 2))
    (hc : r ≤ ‖z₀ - c‖) : r / 2 ≤ ‖z - c‖ := by
  have h1 : ‖z - z₀‖ < r / 2 := by simpa [dist_eq_norm] using hz
  have h2 : ‖z₀ - c‖ ≤ ‖z₀ - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub z₀ z c
  rw [norm_sub_rev z₀ z] at h2
  linarith

/-- A Cauchy-type integrand `g t (z - κ t)⁻¹` is integrable on `S` when `z` stays at distance
at least `r > 0` from `κ(S)`. -/
theorem kernel_integrableOn_mul_inv {S : Set ℝ} {g κ : ℝ → ℂ} (hg : IntegrableOn g S)
    (hκ : Continuous κ) {z : ℂ} {r : ℝ} (hr : 0 < r) (hdist : ∀ t ∈ S, r ≤ ‖z - κ t‖)
    (hS : MeasurableSet S) :
    IntegrableOn (fun t ↦ g t * (z - κ t)⁻¹) S := by
  refine (hg.norm.mul_const r⁻¹).mono' (hg.aestronglyMeasurable.mul
    (by fun_prop : Measurable fun t ↦ (z - κ t)⁻¹).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (hdist t ht)) (norm_nonneg _)

/-- A Cauchy-type integral `z ↦ ∫_S g(t) (z - κ(t))⁻¹ dt` is complex differentiable at every
point `z₀` at positive distance from `κ(S)`. -/
theorem kernel_differentiableAt_integral_mul_inv {S : Set ℝ} {g κ : ℝ → ℂ}
    (hg : IntegrableOn g S) (hκ : Continuous κ) (hS : MeasurableSet S) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hdist : ∀ t ∈ S, r ≤ ‖z₀ - κ t‖) :
    DifferentiableAt ℂ (fun z ↦ ∫ t in S, g t * (z - κ t)⁻¹) z₀ := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t ↦ g t * (z - κ t)⁻¹)
      (volume.restrict S) := fun z ↦
    hg.aestronglyMeasurable.mul (by fun_prop : Measurable fun t ↦ (z - κ t)⁻¹).aestronglyMeasurable
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t ↦ g t * (z - κ t)⁻¹) (F' := fun z t ↦ g t * (-1 / (z - κ t) ^ 2))
    (bound := fun t ↦ ‖g t‖ * (r / 2)⁻¹ ^ 2)
    (Metric.ball_mem_nhds z₀ hr2) (Eventually.of_forall hmeas)
    (kernel_integrableOn_mul_inv hg hκ hr hdist hS)
    (hg.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun t ↦ -1 / (z₀ - κ t) ^ 2).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hS] with t ht z hz
      have h1 := kernel_half_le_norm_sub hz (hdist t ht)
      rw [norm_mul, norm_div, norm_neg, norm_one, norm_pow, one_div, ← inv_pow]
      gcongr)
    (hg.norm.mul_const _)
    (by
      filter_upwards [ae_restrict_mem hS] with t ht z hz
      have hne : z - κ t ≠ 0 := by
        have h1 := kernel_half_le_norm_sub hz (hdist t ht)
        intro h
        rw [h, norm_zero] at h1
        linarith
      exact (((hasDerivAt_id' z).sub_const (κ t)).inv hne).const_mul (g t))
  exact hderiv.2.differentiableAt

/-! ### The splitting `2z / (z² + t²) = 1 / (z - it) + 1 / (z + it)` -/

/-- `Re z ≤ ‖z - tI‖`. -/
theorem kernel_re_le_norm_sub_mul_I (z : ℂ) (t : ℝ) : z.re ≤ ‖z - (t : ℂ) * I‖ := by
  refine (le_abs_self _).trans ((le_of_eq ?_).trans (abs_re_le_norm (z - (t : ℂ) * I)))
  simp

/-- `Re z ≤ ‖z + tI‖`, written as `‖z - (-(tI))‖`. -/
theorem kernel_re_le_norm_sub_neg_mul_I (z : ℂ) (t : ℝ) : z.re ≤ ‖z - -((t : ℂ) * I)‖ := by
  refine (le_abs_self _).trans ((le_of_eq ?_).trans (abs_re_le_norm (z - -((t : ℂ) * I))))
  simp

/-- The partial-fraction identity `z w / (z² + t²) = (w / (z - it) + w / (z + it)) / 2` for
`Re z > 0`. -/
theorem kernel_mul_div_eq {z : ℂ} (hz : 0 < z.re) (t : ℝ) (w : ℂ) :
    z * w / (z ^ 2 + (t : ℂ) ^ 2) =
      (w * (z - (t : ℂ) * I)⁻¹ + w * (z - -((t : ℂ) * I))⁻¹) / 2 := by
  have h1 : z - (t : ℂ) * I ≠ 0 := by
    intro h
    have := kernel_re_le_norm_sub_mul_I z t
    rw [h, norm_zero] at this
    linarith
  have h2 : z - -((t : ℂ) * I) ≠ 0 := by
    intro h
    have := kernel_re_le_norm_sub_neg_mul_I z t
    rw [h, norm_zero] at this
    linarith
  have hc : z ^ 2 + (t : ℂ) ^ 2 = (z - (t : ℂ) * I) * (z - -((t : ℂ) * I)) := by
    ring_nf
    rw [I_sq]
    ring
  rw [hc]
  field_simp
  ring

/-- The splitting `K = (1/π) (K₋ + K₊)` in the right half-plane, with
`K∓(z) = ∫_{t > a} ω(t) / (z ∓ it) dt`. -/
theorem kernel_phaseCorrectionK_eq {a : ℝ} {ω : ℝ → ℝ} (hint : IntegrableOn ω (Ioi a))
    {z : ℂ} (hz : 0 < z.re) :
    phaseCorrectionK a ω z = 1 / Real.pi *
      ((∫ t in Ioi a, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹) +
        ∫ t in Ioi a, (ω t : ℂ) * (z - -((t : ℂ) * I))⁻¹) := by
  have hg : IntegrableOn (fun t ↦ (ω t : ℂ)) (Ioi a) := hint.ofReal
  have h1 := kernel_integrableOn_mul_inv hg (κ := fun t ↦ (t : ℂ) * I) (by fun_prop) hz
    (fun t _ ↦ kernel_re_le_norm_sub_mul_I z t) measurableSet_Ioi
  have h2 := kernel_integrableOn_mul_inv hg (κ := fun t ↦ -((t : ℂ) * I)) (by fun_prop) hz
    (fun t _ ↦ kernel_re_le_norm_sub_neg_mul_I z t) measurableSet_Ioi
  simp only [phaseCorrectionK, kernel_mul_div_eq hz]
  rw [integral_div, integral_add h1 h2]
  ring

/-! ### Holomorphy -/

/-- K is holomorphic in the right half-plane. -/
theorem differentiableOn_phaseCorrectionK {a : ℝ} {ω : ℝ → ℝ}
    (hint : IntegrableOn ω (Ioi a)) :
    DifferentiableOn ℂ (phaseCorrectionK a ω) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  have hg : IntegrableOn (fun t ↦ (ω t : ℂ)) (Ioi a) := hint.ofReal
  have h1 := kernel_differentiableAt_integral_mul_inv hg (κ := fun t ↦ (t : ℂ) * I)
    (by fun_prop) measurableSet_Ioi hz₀' (fun t _ ↦ kernel_re_le_norm_sub_mul_I z₀ t)
  have h2 := kernel_differentiableAt_integral_mul_inv hg (κ := fun t ↦ -((t : ℂ) * I))
    (by fun_prop) measurableSet_Ioi hz₀' (fun t _ ↦ kernel_re_le_norm_sub_neg_mul_I z₀ t)
  refine (((h1.add h2).const_mul (1 / Real.pi : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz₀] with z hz
  exact kernel_phaseCorrectionK_eq hint hz

/-! ### The bound `|K(z)| ≤ C (Re z)^{-1/2}` -/

/-- `‖z - tI‖⁻¹ ≤ (Re z)^{-1/2} |Im z - t|^{-1/2}` for `Re z > 0` and `t ≠ Im z` (AM–GM). -/
theorem kernel_inv_norm_sub_le {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : t ≠ z.im) :
    ‖z - (t : ℂ) * I‖⁻¹ ≤ z.re ^ (-(1 / 2 : ℝ)) * |z.im - t| ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < |z.im - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))
  have hP : 0 < z.re * |z.im - t| := mul_pos hz hs
  rw [← Real.mul_rpow hz.le hs.le, Real.rpow_neg hP.le, ← Real.sqrt_eq_rpow]
  have hre : (z - (t : ℂ) * I).re = z.re := by simp
  have him : (z - (t : ℂ) * I).im = z.im - t := by simp
  have hsq : Real.sqrt (z.re * |z.im - t|) ≤ ‖z - (t : ℂ) * I‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), Complex.sq_norm, normSq_apply, hre, him]
    nlinarith [sq_nonneg (z.re - |z.im - t|), sq_abs (z.im - t)]
  exact inv_anti₀ (Real.sqrt_pos.2 hP) hsq

/-- Pointwise bound of the integrand of `K` in the closed first quadrant:
`|z w / (z² + t²)| ≤ |w| (Re z)^{-1/2} |Im z - t|^{-1/2}` for `t ≥ 0`, `t ≠ Im z`. -/
theorem kernel_norm_mul_div_le {z : ℂ} (hz : 0 < z.re) (hzi : 0 ≤ z.im) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≠ z.im) (w : ℂ) :
    ‖z * w / (z ^ 2 + (t : ℂ) ^ 2)‖ ≤
      ‖w‖ * (z.re ^ (-(1 / 2 : ℝ)) * |z.im - t| ^ (-(1 / 2 : ℝ))) := by
  have hc : z ^ 2 + (t : ℂ) ^ 2 = (z - (t : ℂ) * I) * (z + (t : ℂ) * I) := by
    ring_nf
    rw [I_sq]
    ring
  have hre : (z + (t : ℂ) * I).re = z.re := by simp
  have him : (z + (t : ℂ) * I).im = z.im + t := by simp
  have hp : 0 < ‖z + (t : ℂ) * I‖ := by
    have := abs_re_le_norm (z + (t : ℂ) * I)
    rw [hre] at this
    exact hz.trans_le ((le_abs_self _).trans this)
  have hle : ‖z‖ ≤ ‖z + (t : ℂ) * I‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply, hre, him]
    nlinarith
  rw [hc, norm_div, norm_mul, norm_mul]
  calc ‖z‖ * ‖w‖ / (‖z - (t : ℂ) * I‖ * ‖z + (t : ℂ) * I‖) =
      ‖w‖ * ‖z - (t : ℂ) * I‖⁻¹ * (‖z‖ / ‖z + (t : ℂ) * I‖) := by ring
    _ ≤ ‖w‖ * ‖z - (t : ℂ) * I‖⁻¹ * 1 := by
        gcongr
        exact div_le_one_of_le₀ hle hp.le
    _ ≤ ‖w‖ * (z.re ^ (-(1 / 2 : ℝ)) * |z.im - t| ^ (-(1 / 2 : ℝ))) := by
        rw [mul_one]
        gcongr
        exact kernel_inv_norm_sub_le hz ht

/-- `u ↦ |u|^{-1/2}` is integrable on `(-1, 1]`. -/
theorem kernel_integrableOn_abs_rpow :
    IntegrableOn (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) (Ioc (-1) 1) := by
  have hpos : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num))).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioc
    simp only [abs_of_pos hu.1]
  have hneg : IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-(1 / 2 : ℝ))) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [neg_neg, neg_zero, abs_neg] using hpos.symm
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 (hneg.trans hpos)

/-- Pointwise bound `|K(z)| ≤ C (Re z)^{-1/2}` in the closed first quadrant. -/
theorem exists_norm_phaseCorrectionK_le {a B : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn ω (Ioi a)) (hB : ∀ t > a, |ω t| ≤ B) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.re → 0 ≤ z.im →
      ‖phaseCorrectionK a ω z‖ ≤ C * z.re ^ (-(1 / 2 : ℝ)) := by
  set h : ℝ → ℝ := (Ioc (-1) 1).indicator (fun u ↦ |u| ^ (-(1 / 2 : ℝ))) with hh_def
  have hh : Integrable h := kernel_integrableOn_abs_rpow.integrable_indicator measurableSet_Ioc
  have hh0 : ∀ u, 0 ≤ h u :=
    fun u ↦ Set.indicator_nonneg (fun u _ ↦ Real.rpow_nonneg (abs_nonneg u) _) u
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (a + 1) (by linarith))
  refine ⟨2 / Real.pi * (B * (∫ u, h u) + ∫ t in Ioi a, |ω t|), fun z hz hzi ↦ ?_⟩
  set G : ℝ → ℝ := fun t ↦ z.re ^ (-(1 / 2 : ℝ)) * (B * h (z.im - t) + |ω t|) with hG
  have hsh : IntegrableOn (fun t ↦ B * h (z.im - t)) (Ioi a) :=
    (hh.comp_sub_left z.im).integrableOn.const_mul B
  have hGint : IntegrableOn G (Ioi a) := (hsh.add hint.abs).const_mul _
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi a)),
      ‖z * (ω t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)‖ ≤ G t := by
    have hne : ∀ᵐ t ∂(volume.restrict (Ioi a)), t ≠ z.im :=
      ae_restrict_of_ae (by simpa using (Set.countable_singleton z.im).ae_notMem volume)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht hty
    have ht0 : 0 ≤ t := ha.trans (le_of_lt ht)
    refine (kernel_norm_mul_div_le hz hzi ht0 hty _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, hG]
    have hx : 0 ≤ z.re ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hz.le _
    have hs0 : 0 ≤ |z.im - t| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    have hs : |ω t| * |z.im - t| ^ (-(1 / 2 : ℝ)) ≤ B * h (z.im - t) + |ω t| := by
      by_cases hin : z.im - t ∈ Ioc (-1) 1
      · rw [hh_def, Set.indicator_of_mem hin]
        have := hB t ht
        nlinarith [abs_nonneg (ω t)]
      · rw [hh_def, Set.indicator_of_notMem hin, mul_zero, zero_add]
        have h1 : 1 ≤ |z.im - t| := by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at hin
          rcases hin with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        nlinarith [abs_nonneg (ω t)]
    calc |ω t| * (z.re ^ (-(1 / 2 : ℝ)) * |z.im - t| ^ (-(1 / 2 : ℝ))) =
        z.re ^ (-(1 / 2 : ℝ)) * (|ω t| * |z.im - t| ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ z.re ^ (-(1 / 2 : ℝ)) * (B * h (z.im - t) + |ω t|) :=
        mul_le_mul_of_nonneg_left hs hx
  have hnorm := norm_integral_le_of_norm_le hGint hpt
  have hGle : ∫ t in Ioi a, G t ≤
      z.re ^ (-(1 / 2 : ℝ)) * (B * (∫ u, h u) + ∫ t in Ioi a, |ω t|) := by
    have hx : 0 ≤ z.re ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hz.le _
    rw [hG, integral_const_mul, integral_add hsh hint.abs, integral_const_mul]
    have hJ : ∫ t in Ioi a, h (z.im - t) ≤ ∫ u, h u :=
      (setIntegral_le_integral (hh.comp_sub_left z.im)
        (Eventually.of_forall fun t ↦ hh0 (z.im - t))).trans_eq
        (integral_sub_left_eq_self h volume z.im)
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hJ hB0) le_rfl) hx
  have h2 : ‖(2 / Real.pi : ℂ)‖ = 2 / Real.pi := by
    rw [show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [phaseCorrectionK, norm_mul, h2]
  calc 2 / Real.pi * ‖∫ t in Ioi a, z * (ω t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)‖ ≤
      2 / Real.pi * (z.re ^ (-(1 / 2 : ℝ)) * (B * (∫ u, h u) + ∫ t in Ioi a, |ω t|)) := by
        gcongr
        exact hnorm.trans hGle
    _ = 2 / Real.pi * (B * (∫ u, h u) + ∫ t in Ioi a, |ω t|) * z.re ^ (-(1 / 2 : ℝ)) := by ring

/-! ### Boundary values on the imaginary axis -/

/-- An integral of `u(t) / v(t)` with `u` real and `v` purely imaginary is purely imaginary. -/
theorem kernel_re_integral_mul_inv {μ : Measure ℝ} (u : ℝ → ℝ) {v : ℝ → ℂ}
    (hv : ∀ t, (v t).re = 0) :
    (∫ t, (u t : ℂ) * (v t)⁻¹ ∂μ).re = 0 := by
  have h : ∀ t, (u t : ℂ) * (v t)⁻¹ = ((-(u t / (v t).im) : ℝ) : ℂ) * I := by
    intro t
    have hv' : v t = ((v t).im : ℂ) * I := by apply Complex.ext <;> simp [hv]
    conv_lhs => rw [hv']
    rw [mul_inv, inv_I]
    push_cast
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_complex_ofReal]
  simp

/-- A Cauchy-type integral `∫_S u(t) (z - κ(t))⁻¹ dt` with `u` real and `κ(S)` on the imaginary
axis, at positive distance from a point `z₀` of the imaginary axis, has a purely imaginary limit
at `z₀`. -/
theorem kernel_exists_tendsto_integral {S : Set ℝ} {u : ℝ → ℝ} {κ : ℝ → ℂ}
    (hu : IntegrableOn u S) (hκ : Continuous κ) (hκre : ∀ t, (κ t).re = 0)
    (hS : MeasurableSet S) {z₀ : ℂ} (hz₀ : z₀.re = 0) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ t ∈ S, r ≤ ‖z₀ - κ t‖) :
    ∃ w : ℂ, Tendsto (fun z ↦ ∫ t in S, (u t : ℂ) * (z - κ t)⁻¹) (𝓝 z₀) (𝓝 w) ∧ w.re = 0 :=
  ⟨_, (kernel_differentiableAt_integral_mul_inv hu.ofReal hκ hS hr hdist).continuousAt.tendsto,
    kernel_re_integral_mul_inv u (fun t ↦ by simp [hz₀, hκre])⟩

/-- `∫_c^d dt / (z - it) = i (log(z - id) - log(z - ic))` for `Re z > 0`. -/
theorem kernel_integral_Ioc_inv_eq {z : ℂ} (hz : 0 < z.re) {c d : ℝ} (hcd : c ≤ d) :
    ∫ t in Ioc c d, (z - (t : ℂ) * I)⁻¹ =
      I * (log (z - (d : ℂ) * I) - log (z - (c : ℂ) * I)) := by
  rw [← intervalIntegral.integral_of_le hcd]
  have hslit : ∀ t : ℝ, z - (t : ℂ) * I ∈ slitPlane := fun t ↦
    mem_slitPlane_iff.2 (Or.inl (by simpa using hz))
  have hne : ∀ t : ℝ, z - (t : ℂ) * I ≠ 0 := fun t ↦ slitPlane_ne_zero (hslit t)
  have hderiv : ∀ t ∈ uIcc c d, HasDerivAt (fun s : ℝ ↦ I * log (z - (s : ℂ) * I))
      ((z - (t : ℂ) * I)⁻¹) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ) * I) (-(1 * I)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const I).const_sub z
    convert (h1.clog_real (hslit t)).const_mul I using 1
    field_simp [hne t]
    rw [I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((by fun_prop : Continuous fun t : ℝ ↦ z - (t : ℂ) * I).inv₀ hne).intervalIntegrable _ _)]
  ring

/-- The boundary value of `i (log(z - id) - log(z - ic))` at `z = iy₀`, `c < y₀ < d`, has real
part `π`. -/
theorem kernel_re_log_sub_log {y₀ c d : ℝ} (hc : c < y₀) (hd : y₀ < d) :
    (I * (log ((y₀ : ℂ) * I - (d : ℂ) * I) - log ((y₀ : ℂ) * I - (c : ℂ) * I))).re =
      Real.pi := by
  rw [show (y₀ : ℂ) * I - (d : ℂ) * I = ((d - y₀ : ℝ) : ℂ) * (-I) by push_cast; ring,
    show (y₀ : ℂ) * I - (c : ℂ) * I = ((y₀ - c : ℝ) : ℂ) * I by push_cast; ring,
    log_ofReal_mul (sub_pos.2 hd) (neg_ne_zero.2 I_ne_zero),
    log_ofReal_mul (sub_pos.2 hc) I_ne_zero, log_neg_I, log_I]
  simp

/-- `z ↦ i (log(z - id) - log(z - ic))` is continuous at `iy₀` for `c < y₀ < d`. -/
theorem kernel_continuousAt_log_sub_log {y₀ c d : ℝ} (hc : c < y₀) (hd : y₀ < d) :
    ContinuousAt (fun z ↦ I * (log (z - (d : ℂ) * I) - log (z - (c : ℂ) * I)))
      ((y₀ : ℂ) * I) := by
  have h1 : (y₀ : ℂ) * I - (d : ℂ) * I ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
  have h2 : (y₀ : ℂ) * I - (c : ℂ) * I ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (by simp; linarith))
  exact continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).clog h1).sub
    ((continuousAt_id.sub continuousAt_const).clog h2))

/-- The near part `D(z) = ∫_{y₀-δ'}^{y₀+δ'} (ω(t) - ω(Im z)) / (z - it) dt` has a purely
imaginary limit at `iy₀` when `ω` is Lipschitz on `(y₀ - δ, y₀ + δ)`, `0 < δ' < δ`: the
integrand is bounded by the Lipschitz constant (dominated convergence). -/
theorem kernel_exists_tendsto_integral_sub {ω : ℝ → ℝ} {y₀ δ δ' : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L ω (Ioo (y₀ - δ) (y₀ + δ))) (hδ' : 0 < δ') (hδ'δ : δ' < δ) :
    ∃ w : ℂ, Tendsto (fun z : ℂ ↦ ∫ t in Ioc (y₀ - δ') (y₀ + δ'),
        ((ω t : ℂ) - (ω z.im : ℂ)) * (z - (t : ℂ) * I)⁻¹) (𝓝 ((y₀ : ℂ) * I)) (𝓝 w) ∧
      w.re = 0 := by
  have hNU : Ioc (y₀ - δ') (y₀ + δ') ⊆ Ioo (y₀ - δ) (y₀ + δ) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU0 : Ioo (y₀ - δ) (y₀ + δ) ∈ 𝓝 y₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hωc : ContinuousAt ω y₀ := hL.continuousOn.continuousAt hU0
  have him : Tendsto (fun z : ℂ ↦ z.im) (𝓝 ((y₀ : ℂ) * I)) (𝓝 y₀) := by
    simpa using continuous_im.tendsto ((y₀ : ℂ) * I)
  have hωim : Tendsto (fun z : ℂ ↦ (ω z.im : ℂ)) (𝓝 ((y₀ : ℂ) * I)) (𝓝 (ω y₀ : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (hωc.tendsto.comp him)
  have hmeasω : AEStronglyMeasurable (fun t ↦ (ω t : ℂ))
      (volume.restrict (Ioc (y₀ - δ') (y₀ + δ'))) :=
    (continuous_ofReal.comp_continuousOn (hL.continuousOn.mono hNU)).aestronglyMeasurable
      measurableSet_Ioc
  refine ⟨∫ t in Ioc (y₀ - δ') (y₀ + δ'),
    ((ω t : ℂ) - (ω y₀ : ℂ)) * ((y₀ : ℂ) * I - (t : ℂ) * I)⁻¹, ?_, ?_⟩
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (L : ℝ)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z ↦ (hmeasω.sub aestronglyMeasurable_const).mul
        (by fun_prop : Measurable fun t : ℝ ↦ (z - (t : ℂ) * I)⁻¹).aestronglyMeasurable
    · filter_upwards [him hU0] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h2 : |t - z.im| ≤ ‖z - (t : ℂ) * I‖ := by
        have := abs_im_le_norm (z - (t : ℂ) * I)
        simpa [abs_sub_comm] using this
      have h1 : |ω t - ω z.im| ≤ L * ‖z - (t : ℂ) * I‖ := by
        have := hL.dist_le_mul t (hNU ht) z.im hz
        rw [Real.dist_eq, Real.dist_eq] at this
        exact this.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
      rw [norm_mul, norm_inv, ← ofReal_sub, norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
      exact div_le_of_le_mul₀ (norm_nonneg _) L.coe_nonneg h1
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · have hne : ∀ᵐ t ∂(volume.restrict (Ioc (y₀ - δ') (y₀ + δ'))), t ≠ y₀ :=
        ae_restrict_of_ae (by simpa using (Set.countable_singleton y₀).ae_notMem volume)
      filter_upwards [hne] with t ht
      have hz₀ : (y₀ : ℂ) * I - (t : ℂ) * I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
          add_zero, zero_im] at this
        exact ht (by linarith)
      exact (tendsto_const_nhds.sub hωim).mul ((tendsto_id.sub tendsto_const_nhds).inv₀ hz₀)
  · have h : ∀ t, ((ω t : ℂ) - (ω y₀ : ℂ)) = ((ω t - ω y₀ : ℝ) : ℂ) := fun t ↦ by push_cast; ring
    simp_rw [h]
    exact kernel_re_integral_mul_inv _ (fun t ↦ by simp)

/-- The decomposition of `K` used for its boundary values: for `Re z > 0` and `a ≤ c ≤ d`,
`π K(z) = ∫_{(a,∞) \ (c,d]} ω(t)/(z - it) dt + ∫_c^d (ω(t) - ω(Im z))/(z - it) dt
  + ω(Im z) i (log(z - id) - log(z - ic)) + ∫_{t > a} ω(t)/(z + it) dt`. -/
theorem kernel_phaseCorrectionK_eq_decomp {a c d : ℝ} {ω : ℝ → ℝ}
    (hint : IntegrableOn ω (Ioi a)) (hac : a ≤ c) (hcd : c ≤ d) {z : ℂ} (hz : 0 < z.re) :
    phaseCorrectionK a ω z = 1 / Real.pi *
      ((∫ t in Ioi a \ Ioc c d, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹) +
        ((∫ t in Ioc c d, ((ω t : ℂ) - (ω z.im : ℂ)) * (z - (t : ℂ) * I)⁻¹) +
          (ω z.im : ℂ) * (I * (log (z - (d : ℂ) * I) - log (z - (c : ℂ) * I)))) +
        ∫ t in Ioi a, (ω t : ℂ) * (z - -((t : ℂ) * I))⁻¹) := by
  rw [kernel_phaseCorrectionK_eq hint hz]
  have hN : Ioc c d ⊆ Ioi a := fun t ht ↦ lt_of_le_of_lt hac ht.1
  have hg : IntegrableOn (fun t ↦ (ω t : ℂ)) (Ioi a) := hint.ofReal
  have h1 := kernel_integrableOn_mul_inv hg (κ := fun t ↦ (t : ℂ) * I) (by fun_prop) hz
    (fun t _ ↦ kernel_re_le_norm_sub_mul_I z t) measurableSet_Ioi
  have hsplit : ∫ t in Ioi a, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹ =
      (∫ t in Ioi a \ Ioc c d, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹) +
        ∫ t in Ioc c d, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹ := by
    rw [← setIntegral_union disjoint_sdiff_left measurableSet_Ioc (h1.mono_set sdiff_subset)
      (h1.mono_set hN), sdiff_union_of_subset hN]
  have hD : IntegrableOn (fun t ↦ ((ω t : ℂ) - (ω z.im : ℂ)) * (z - (t : ℂ) * I)⁻¹)
      (Ioc c d) := kernel_integrableOn_mul_inv (g := fun t ↦ (ω t : ℂ) - (ω z.im : ℂ))
    ((hg.mono_set hN).sub (integrableOn_const measure_Ioc_lt_top.ne (C := (ω z.im : ℂ))))
    (κ := fun t ↦ (t : ℂ) * I) (by fun_prop) hz (fun t _ ↦ kernel_re_le_norm_sub_mul_I z t)
    measurableSet_Ioc
  have hc := kernel_integrableOn_mul_inv
    (integrableOn_const measure_Ioc_lt_top.ne (C := (ω z.im : ℂ)) (s := Ioc c d))
    (κ := fun t ↦ (t : ℂ) * I) (by fun_prop) hz (fun t _ ↦ kernel_re_le_norm_sub_mul_I z t)
    measurableSet_Ioc
  have hnear : ∫ t in Ioc c d, (ω t : ℂ) * (z - (t : ℂ) * I)⁻¹ =
      (∫ t in Ioc c d, ((ω t : ℂ) - (ω z.im : ℂ)) * (z - (t : ℂ) * I)⁻¹) +
        (ω z.im : ℂ) * (I * (log (z - (d : ℂ) * I) - log (z - (c : ℂ) * I))) := by
    rw [← kernel_integral_Ioc_inv_eq hz hcd, ← integral_const_mul, ← integral_add hD hc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only
    ring
  rw [hsplit, hnear]

/-- Boundary values on the imaginary axis: at `iy₀`, `y₀ > a`, where `ω` is Lipschitz, `K` has
a limit from the right half-plane, with real part `ω y₀` (Poisson kernel). -/
theorem exists_tendsto_phaseCorrectionK_mul_I {a : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a)
    (hint : IntegrableOn ω (Ioi a)) {y₀ : ℝ} (hy₀ : a < y₀)
    (hlip : ∃ δ > 0, ∃ L : NNReal, LipschitzOnWith L ω (Ioo (y₀ - δ) (y₀ + δ))) :
    ∃ w : ℂ, Tendsto (phaseCorrectionK a ω) (𝓝[{z : ℂ | 0 < z.re}] ((y₀ : ℂ) * I)) (𝓝 w) ∧
      w.re = ω y₀ := by
  obtain ⟨δ, hδ, L, hL⟩ := hlip
  set δ' := min (δ / 2) ((y₀ - a) / 2)
  have hδ' : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'δ : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδ'a : a < y₀ - δ' := by
    have : δ' ≤ (y₀ - a) / 2 := min_le_right _ _
    linarith
  have hy₀0 : 0 < y₀ := ha.trans_lt hy₀
  have hz₀re : ((y₀ : ℂ) * I).re = 0 := by simp
  -- the far part of `K₋`
  obtain ⟨wF, hwF, hwFre⟩ := kernel_exists_tendsto_integral (S := Ioi a \ Ioc (y₀ - δ') (y₀ + δ'))
    (hint.mono_set sdiff_subset) (κ := fun t ↦ (t : ℂ) * I) (by fun_prop) (fun t ↦ by simp)
    (measurableSet_Ioi.diff measurableSet_Ioc) hz₀re hδ' (by
      intro t ht
      have h1 := abs_im_le_norm ((y₀ : ℂ) * I - (t : ℂ) * I)
      have h2 : δ' ≤ |y₀ - t| := by
        have hnot : ¬ (y₀ - δ' < t ∧ t ≤ y₀ + δ') := ht.2
        rcases le_or_gt t (y₀ - δ') with h | h
        · rw [abs_of_pos (by linarith)]; linarith
        · have : y₀ + δ' < t := by
            by_contra h'
            exact hnot ⟨h, not_lt.1 h'⟩
          rw [abs_of_neg (by linarith)]; linarith
      have him : ((y₀ : ℂ) * I - (t : ℂ) * I).im = y₀ - t := by simp
      rw [him] at h1
      exact h2.trans h1)
  -- `K₊`
  obtain ⟨wP, hwP, hwPre⟩ := kernel_exists_tendsto_integral (S := Ioi a) hint
    (κ := fun t ↦ -((t : ℂ) * I)) (by fun_prop) (fun t ↦ by simp) measurableSet_Ioi hz₀re hy₀0
    (by
      intro t ht
      have h1 := abs_im_le_norm ((y₀ : ℂ) * I - -((t : ℂ) * I))
      have ht0 : 0 ≤ t := ha.trans (le_of_lt ht)
      have him : ((y₀ : ℂ) * I - -((t : ℂ) * I)).im = y₀ + t := by simp
      rw [him] at h1
      exact (le_add_of_nonneg_right ht0).trans ((le_abs_self _).trans h1))
  -- the near part
  obtain ⟨wD, hwD, hwDre⟩ := kernel_exists_tendsto_integral_sub hL hδ' hδ'δ
  have hωc : ContinuousAt ω y₀ :=
    hL.continuousOn.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  have him : Tendsto (fun z : ℂ ↦ z.im) (𝓝 ((y₀ : ℂ) * I)) (𝓝 y₀) := by
    simpa using continuous_im.tendsto ((y₀ : ℂ) * I)
  have hωim : Tendsto (fun z : ℂ ↦ (ω z.im : ℂ)) (𝓝 ((y₀ : ℂ) * I)) (𝓝 (ω y₀ : ℂ)) :=
    (continuous_ofReal.tendsto _).comp (hωc.tendsto.comp him)
  have hc : y₀ - δ' < y₀ := by linarith
  have hd : y₀ < y₀ + δ' := by linarith
  have hlog := (kernel_continuousAt_log_sub_log hc hd).tendsto
  refine ⟨1 / Real.pi * ((wF + (wD + (ω y₀ : ℂ) *
      (I * (log ((y₀ : ℂ) * I - ((y₀ + δ' : ℝ) : ℂ) * I) -
        log ((y₀ : ℂ) * I - ((y₀ - δ' : ℝ) : ℂ) * I))))) + wP), ?_, ?_⟩
  · have hlim := (((hwF.add (hwD.add (hωim.mul hlog))).add hwP).const_mul
      (1 / Real.pi : ℂ)).mono_left (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.re}))
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    exact (kernel_phaseCorrectionK_eq_decomp hint hδ'a.le (hc.trans hd).le hz).symm
  · rw [show (1 / Real.pi : ℂ) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul,
      add_re, add_re, add_re, re_ofReal_mul, hwFre, hwDre, hwPre, kernel_re_log_sub_log hc hd]
    field_simp
    ring

end PWExtremals.PhaseSplittingAux
