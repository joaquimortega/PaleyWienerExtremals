/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PeriodicBoundary

/-!
# The logarithmic singularity of `log sin (π w)` along horizontal lines

Helper results for `PWExtremals.Proofs.CorrectionInHardy` (§5.2 of the paper, the claim
`F = G_p log φ_p / z² ∈ H²`, tex lines 774–775). Near the real axis the branch `L = log φ_p`
has logarithmic singularities at the zeros of `φ_p`. In the quadrant where the amplitude
identity `φ_p = α_p z^{-2/p} ϱ_p'^{-1/p} sin(π ϱ_p)` holds, the singular part of `L` is
`log (1 - e^{2π i ϱ_p})`, and its square is integrable on horizontal unit intervals
**uniformly in the height**. This file contains the estimates that do not involve `φ_p`:

* `sinWeight t = |sin (π t)|^{-1/2}` with values in `[0, ∞]`, its integral over a unit interval
  (`lintegral_sinWeight_unit_lt_top`) and over a short interval (`lintegral_sinWeight_Icc_le`);
* the change of variables `u = Re ϱ_p(x + iy)` with `1/2 ≤ u' ≤ 2`
  (`lintegral_sinWeight_comp_le`);
* `log² t ≤ 16 |s|^{-1/2}` for `|s| ≤ t ≤ 2` (`ofReal_log_sq_le`) and
  `|sin (π Re w)| ≤ |1 - e^{2π i w}| ≤ 2` for `Im w ≥ 0`;
* the bounds `norm_logSinPi_le` and `abs_im_logSinPi_le` for the branch `logSinPi`.
-/

@[expose] public noncomputable section

namespace PWExtremals.CorrectionInHardyAux

open MeasureTheory Complex Set Filter Topology
open scoped ENNReal

/-! ### The weight `|sin (π t)|^{-1/2}` -/

/-- The weight `|sin (π t)|^{-1/2}`, with values in `[0, ∞]` (it is `∞` at the integers). -/
def sinWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal |Real.sin (Real.pi * t)| ^ (-(1 / 2) : ℝ)

/-- The weight is `1`-periodic. -/
theorem sinWeight_add_int (t : ℝ) (n : ℤ) : sinWeight (t + n) = sinWeight t := by
  unfold sinWeight
  rw [show Real.pi * (t + n) = Real.pi * t + n * Real.pi by ring, Real.sin_add_int_mul_pi,
    abs_mul, abs_neg_one_zpow, one_mul]

/-- On `(0, 1)` the weight is at most `t^{-1/2} + (1 - t)^{-1/2}` (Jordan's inequality). -/
theorem sinWeight_le_of_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sinWeight t ≤ ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) + (1 - t) ^ (-(1 / 2) : ℝ)) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have key : ∀ s : ℝ, 0 < s → s ≤ |Real.sin (Real.pi * t)| →
      sinWeight t ≤ ENNReal.ofReal (s ^ (-(1 / 2) : ℝ)) := by
    intro s hs hle
    have hpos : 0 < |Real.sin (Real.pi * t)| := lt_of_lt_of_le hs hle
    unfold sinWeight
    rw [ENNReal.ofReal_rpow_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hs hle (by norm_num))
  rcases le_total t (1 / 2) with h | h
  · have h2 := PeriodicBoundaryAux.two_mul_abs_le_abs_sin (s := t)
      (by rw [abs_of_pos ht.1]; exact h)
    rw [abs_of_pos ht.1] at h2
    refine (key t ht.1 (by linarith [ht.1])).trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.rpow_nonneg h1.le (-(1 / 2) : ℝ)
    linarith
  · have h2 := PeriodicBoundaryAux.two_mul_abs_le_abs_sin (s := t - 1)
      (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
    have h3 : |Real.sin (Real.pi * (t - 1))| = |Real.sin (Real.pi * t)| := by
      rw [show Real.pi * (t - 1) = Real.pi * t - Real.pi by ring, Real.sin_sub_pi, abs_neg]
    rw [h3, abs_of_nonpos (by linarith [ht.2])] at h2
    refine (key (1 - t) h1 (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.rpow_nonneg ht.1.le (-(1 / 2) : ℝ)
    linarith

/-- The weight is integrable over a period. -/
theorem lintegral_sinWeight_unit_lt_top : ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t < ⊤ := by
  have hr : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hI1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hr
  have hI2 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
    have h := (hr.comp_sub_left 1).symm
    simp only [sub_self, sub_zero] at h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h
  have hI := hI1.add hI2
  calc ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t = ∫⁻ t in Ioo (0 : ℝ) 1, sinWeight t :=
        setLIntegral_congr Ioo_ae_eq_Icc.symm
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) + (1 - t) ^ (-(1 / 2) : ℝ)) :=
        setLIntegral_mono' measurableSet_Ioo fun t ht ↦ sinWeight_le_of_mem ht
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) + (1 - t) ^ (-(1 / 2) : ℝ)) :=
        lintegral_mono_set Ioo_subset_Ioc_self
    _ < ⊤ := hI.lintegral_lt_top

/-- The integral of the weight over `[n, n + 1]`, `n ∈ ℤ`, is the integral over `[0, 1]`. -/
theorem lintegral_sinWeight_Icc_int (n : ℤ) :
    ∫⁻ t in Icc (n : ℝ) (n + 1), sinWeight t = ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t := by
  have h := (measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight (n : ℝ)) sinWeight (Icc (n : ℝ) (n + 1))
  rw [← h]
  simp only [sinWeight_add_int, preimage_add_const_Icc, sub_self, add_sub_cancel_left]

/-- The integral of the weight over an interval of length at most `2` is at most three times
the integral over a period. -/
theorem lintegral_sinWeight_Icc_le {a b : ℝ} (hb : b ≤ a + 2) :
    ∫⁻ t in Icc a b, sinWeight t ≤ 3 * ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t := by
  set n : ℤ := ⌊a⌋
  have hn1 : (n : ℝ) ≤ a := Int.floor_le a
  have hn2 : a < n + 1 := Int.lt_floor_add_one a
  have hsub : Icc a b ⊆ (Icc (n : ℝ) (n + 1) ∪ Icc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1)) ∪
      Icc ((n + 2 : ℤ) : ℝ) ((n + 2 : ℤ) + 1) := by
    intro t ht
    simp only [mem_union, mem_Icc]
    push_cast
    rcases le_total t (n + 1) with h | h
    · exact Or.inl (Or.inl ⟨hn1.trans ht.1, h⟩)
    · rcases le_total t (n + 2) with h' | h'
      · exact Or.inl (Or.inr ⟨h, by linarith⟩)
      · exact Or.inr ⟨h', by linarith [ht.2]⟩
  calc ∫⁻ t in Icc a b, sinWeight t
      ≤ ∫⁻ t in (Icc (n : ℝ) (n + 1) ∪ Icc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1)) ∪
          Icc ((n + 2 : ℤ) : ℝ) ((n + 2 : ℤ) + 1), sinWeight t := lintegral_mono_set hsub
    _ ≤ ((∫⁻ t in Icc (n : ℝ) (n + 1), sinWeight t) +
          ∫⁻ t in Icc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1), sinWeight t) +
          ∫⁻ t in Icc ((n + 2 : ℤ) : ℝ) ((n + 2 : ℤ) + 1), sinWeight t :=
        (lintegral_union_le sinWeight _ _).trans
          (add_le_add_left (lintegral_union_le sinWeight _ _) _)
    _ = 3 * ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t := by
        rw [lintegral_sinWeight_Icc_int n, lintegral_sinWeight_Icc_int (n + 1),
          lintegral_sinWeight_Icc_int (n + 2)]
        ring

/-- **Change of variables.** If `1/2 ≤ u' ≤ 2` on `[k, k + 1]`, the integral of
`|sin (π u(x))|^{-1/2}` over `[k, k + 1]` is at most six times the integral of the weight over
a period, whatever `u` is. -/
theorem lintegral_sinWeight_comp_le {u u' : ℝ → ℝ} {k : ℝ}
    (hu : ∀ x ∈ Icc k (k + 1), HasDerivAt u (u' x) x)
    (h1 : ∀ x ∈ Icc k (k + 1), 1 / 2 ≤ u' x) (h2 : ∀ x ∈ Icc k (k + 1), u' x ≤ 2) :
    ∫⁻ x in Icc k (k + 1), sinWeight (u x) ≤ 6 * ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t := by
  have hcont : ContinuousOn u (Icc k (k + 1)) := fun x hx ↦
    (hu x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn u (Icc k (k + 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(hu x hx').deriv]
    linarith [h1 x hx']
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
    (fun x hx ↦ (hu x hx).hasDerivWithinAt) hmono.injOn sinWeight
  have hk : k ≤ k + 1 := by linarith
  have himg : u '' Icc k (k + 1) ⊆ Icc (u k) (u (k + 1)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmono.monotoneOn (left_mem_Icc.2 hk) hx hx.1,
      hmono.monotoneOn hx (right_mem_Icc.2 hk) hx.2⟩
  have hlen : u (k + 1) ≤ u k + 2 := by
    have h := (convex_Icc k (k + 1)).image_sub_le_mul_sub_of_deriv_le hcont
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        exact (hu x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
      (C := 2) (fun x hx ↦ by
        rw [interior_Icc] at hx
        rw [(hu x (Ioo_subset_Icc_self hx)).deriv]
        exact h2 x (Ioo_subset_Icc_self hx))
      k (left_mem_Icc.2 hk) (k + 1) (right_mem_Icc.2 hk) hk
    linarith
  calc ∫⁻ x in Icc k (k + 1), sinWeight (u x)
      ≤ ∫⁻ x in Icc k (k + 1), 2 * (ENNReal.ofReal |u' x| * sinWeight (u x)) := by
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        have h := h1 x hx
        have hreal : (1 : ℝ) ≤ 2 * |u' x| := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hE : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal |u' x| := by
          calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
            _ ≤ ENNReal.ofReal (2 * |u' x|) := ENNReal.ofReal_le_ofReal hreal
            _ = 2 * ENNReal.ofReal |u' x| := by
                rw [ENNReal.ofReal_mul (by norm_num)]
                norm_num
        calc sinWeight (u x) = 1 * sinWeight (u x) := (one_mul _).symm
          _ ≤ (2 * ENNReal.ofReal |u' x|) * sinWeight (u x) := by gcongr
          _ = 2 * (ENNReal.ofReal |u' x| * sinWeight (u x)) := by ring
    _ = 2 * ∫⁻ x in Icc k (k + 1), ENNReal.ofReal |u' x| * sinWeight (u x) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ = 2 * ∫⁻ t in u '' Icc k (k + 1), sinWeight t := by rw [hcv]
    _ ≤ 2 * ∫⁻ t in Icc (u k) (u (k + 1)), sinWeight t :=
        mul_le_mul_right (lintegral_mono_set himg) 2
    _ ≤ 2 * (3 * ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t) := by
        gcongr
        exact lintegral_sinWeight_Icc_le hlen
    _ = 6 * ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t := by
        rw [← mul_assoc]
        norm_num

/-! ### Logarithms and negative powers -/

/-- `|log t| ≤ 4 t^{-1/4}` for `0 < t ≤ 2`. -/
theorem abs_log_le_rpow {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    |Real.log t| ≤ 4 * t ^ (-(1 / 4) : ℝ) := by
  rcases le_total t 1 with h | h
  · rw [abs_of_nonpos (Real.log_nonpos ht.le h)]
    have h1 := Real.log_le_rpow_div (x := t⁻¹) (inv_nonneg.2 ht.le) (ε := 1 / 4) (by norm_num)
    rw [Real.log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
    have h4 : t ^ (-(1 / 4) : ℝ) / (1 / 4) = 4 * t ^ (-(1 / 4) : ℝ) := by ring
    rw [h4] at h1
    exact h1
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have h1 : Real.log t ≤ 1 := by
      have := Real.log_le_sub_one_of_pos ht
      linarith
    have h2 : (1 / 2 : ℝ) ≤ t ^ (-(1 / 4) : ℝ) := by
      calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            norm_num
        _ ≤ 2 ^ (-(1 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ t ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos ht ht2 (by norm_num)
    linarith

/-- `log² t ≤ 16 t^{-1/2}` for `0 < t ≤ 2`. -/
theorem log_sq_le_rpow {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) :
    Real.log t ^ 2 ≤ 16 * t ^ (-(1 / 2) : ℝ) := by
  have h3 : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  calc Real.log t ^ 2 = |Real.log t| ^ 2 := (sq_abs _).symm
    _ ≤ (4 * t ^ (-(1 / 4) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_rpow ht ht2) 2
    _ = 16 * t ^ (-(1 / 2) : ℝ) := by
        rw [mul_pow, h3]
        norm_num

/-- `log² t ≤ 16 |s|^{-1/2}` in `[0, ∞]`, for `|s| ≤ t ≤ 2` (the right side is `∞` if
`s = 0`). -/
theorem ofReal_log_sq_le {t s : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (hs : |s| ≤ t) :
    ENNReal.ofReal (Real.log t ^ 2) ≤ 16 * ENNReal.ofReal |s| ^ (-(1 / 2) : ℝ) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num),
      ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hpos : 0 < |s| := abs_pos.2 hs0
    rw [ENNReal.ofReal_rpow_of_pos hpos]
    have h4 : t ^ (-(1 / 2) : ℝ) ≤ |s| ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hpos hs (by norm_num)
    calc ENNReal.ofReal (Real.log t ^ 2)
        ≤ ENNReal.ofReal (16 * |s| ^ (-(1 / 2) : ℝ)) :=
          ENNReal.ofReal_le_ofReal ((log_sq_le_rpow ht ht2).trans (by linarith))
      _ = 16 * ENNReal.ofReal (|s| ^ (-(1 / 2) : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num

/-! ### The function `1 - e^{2π i w}` on the closed upper half-plane -/

/-- `‖1 - e^{2π i w}‖ ≤ 2` for `Im w ≥ 0`. -/
theorem norm_one_sub_exp_le_two {w : ℂ} (hw : 0 ≤ w.im) :
    ‖1 - Complex.exp (2 * Real.pi * I * w)‖ ≤ 2 := by
  have h1 : ‖Complex.exp (2 * Real.pi * I * w)‖ ≤ 1 := by
    rw [PeriodicMapAux.norm_exp_two_pi_I_mul, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  calc ‖1 - Complex.exp (2 * Real.pi * I * w)‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (2 * Real.pi * I * w)‖ := norm_sub_le _ _
    _ ≤ 2 := by
        rw [norm_one]
        linarith

/-- `|sin (π Re w)| ≤ ‖1 - e^{2π i w}‖` for every `w`. -/
theorem abs_sin_le_norm_one_sub_exp (w : ℂ) :
    |Real.sin (Real.pi * w.re)| ≤ ‖1 - Complex.exp (2 * Real.pi * I * w)‖ := by
  set r := Real.exp (-(2 * Real.pi * w.im))
  have hr0 : 0 < r := Real.exp_pos _
  set c := Real.cos (2 * Real.pi * w.re) with hc
  set s := Real.sin (2 * Real.pi * w.re)
  have harg_re : (2 * Real.pi * I * w).re = -(2 * Real.pi * w.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have harg_im : (2 * Real.pi * I * w).im = 2 * Real.pi * w.re := by
    simp [Complex.mul_re, Complex.mul_im]
  have hre : (Complex.exp (2 * Real.pi * I * w)).re = r * c := by
    rw [Complex.exp_re, harg_re, harg_im]
  have him : (Complex.exp (2 * Real.pi * I * w)).im = r * s := by
    rw [Complex.exp_im, harg_re, harg_im]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hc2 : -1 ≤ c := Real.neg_one_le_cos _
  have hsin : Real.sin (Real.pi * w.re) ^ 2 = (1 - c) / 2 := by
    have h1 := Real.cos_sq' (Real.pi * w.re)
    have h2 := Real.cos_two_mul (Real.pi * w.re)
    rw [show 2 * (Real.pi * w.re) = 2 * Real.pi * w.re by ring] at h2
    rw [hc, h2]
    linarith
  have key : Real.sin (Real.pi * w.re) ^ 2 ≤ ‖1 - Complex.exp (2 * Real.pi * I * w)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hre, him, hsin]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) (sq_nonneg (1 - r)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (by nlinarith : (0 : ℝ) ≤ r ^ 2 + 2 * r)]
  exact abs_le_of_sq_le_sq key (norm_nonneg _)

/-! ### Bounds for the branch `logSinPi` -/

/-- `‖log ζ‖ ≤ |log ‖ζ‖| + π` for the principal logarithm. -/
theorem norm_log_le_abs_log_add_pi (ζ : ℂ) :
    ‖Complex.log ζ‖ ≤ |Real.log ‖ζ‖| + Real.pi := by
  have h : Complex.log ζ = (Real.log ‖ζ‖ : ℂ) + (Complex.arg ζ : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exact Complex.abs_arg_le_pi ζ

/-- `‖logSinPi w‖ ≤ 7 + π ‖w‖ + |log ‖1 - e^{2π i w}‖|`. -/
theorem norm_logSinPi_le (w : ℂ) :
    ‖logSinPi w‖ ≤ 7 + Real.pi * ‖w‖ +
      |Real.log ‖1 - Complex.exp (2 * Real.pi * I * w)‖| := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have h1 : ‖I * (Real.pi : ℂ) / 2‖ = Real.pi / 2 := by
    simp [abs_of_pos hπ]
  have h2 : ‖((Real.log 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h3 : ‖I * (Real.pi : ℂ) * w‖ = Real.pi * ‖w‖ := by
    simp [abs_of_pos hπ]
  have h4 := norm_log_le_abs_log_add_pi (1 - Complex.exp (2 * Real.pi * I * w))
  unfold logSinPi
  calc ‖I * (Real.pi : ℂ) / 2 - (Real.log 2 : ℝ) - I * Real.pi * w +
        Complex.log (1 - Complex.exp (2 * Real.pi * I * w))‖
      ≤ ‖I * (Real.pi : ℂ) / 2‖ + ‖((Real.log 2 : ℝ) : ℂ)‖ + ‖I * (Real.pi : ℂ) * w‖ +
          ‖Complex.log (1 - Complex.exp (2 * Real.pi * I * w))‖ :=
        (norm_add_le _ _).trans (add_le_add_left
          ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ 7 + Real.pi * ‖w‖ + |Real.log ‖1 - Complex.exp (2 * Real.pi * I * w)‖| := by
        rw [h1, h3]
        linarith

/-- `|Im logSinPi w| ≤ 7 + π |Re w|`. -/
theorem abs_im_logSinPi_le (w : ℂ) : |(logSinPi w).im| ≤ 7 + Real.pi * |w.re| := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have him : (logSinPi w).im = Real.pi / 2 - Real.pi * w.re +
      Complex.arg (1 - Complex.exp (2 * Real.pi * I * w)) := by
    simp [logSinPi, Complex.log_im, Complex.mul_im, Complex.mul_re]
  have harg := Complex.abs_arg_le_pi (1 - Complex.exp (2 * Real.pi * I * w))
  rw [him]
  calc |Real.pi / 2 - Real.pi * w.re + Complex.arg (1 - Complex.exp (2 * Real.pi * I * w))|
      ≤ |Real.pi / 2 - Real.pi * w.re| +
          |Complex.arg (1 - Complex.exp (2 * Real.pi * I * w))| := abs_add_le _ _
    _ ≤ (|Real.pi / 2| + |Real.pi * w.re|) + Real.pi := add_le_add (abs_sub _ _) harg
    _ = Real.pi / 2 + Real.pi * |w.re| + Real.pi := by
        rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), abs_mul, abs_of_pos hπ]
    _ ≤ 7 + Real.pi * |w.re| := by linarith

end PWExtremals.CorrectionInHardyAux
