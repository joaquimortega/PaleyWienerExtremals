/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.PeriodicMap
public import PWExtremals.CauchyTransform

/-!
# Analytic core of `PeriodicMap`: the function `H_p`

Helper results for Section 6.1 of the paper (tex lines 925–947): absolute convergence of the
integral defining `H_p` (`periodicH`), the formula for `Im H_p`, the reflection symmetry, the
periodization `H_p(z) = π ∫₀¹ sin^p(π t) cot(π(t - z)) dt`, the differential equation (6.1)
of Lemma 6.1 and the expansion of `H_p` at `i∞`.

The density is `periodicDensity p x = |sin π x|^p` and the integrand of `H_p` is
`periodicHIntegrand p z x = |sin π x|^p ((x - z)⁻¹ - x⁻¹)`. All declarations live in the namespace
`PWExtremals.PeriodicMapAux`, to avoid clashes with the helpers of other modules.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace PeriodicMapAux

/-! ### The density `|sin π x|^p` -/

/-- The density `|sin π x|^p` of `H_p`. -/
def periodicDensity (p x : ℝ) : ℝ := |Real.sin (Real.pi * x)| ^ p

/-- The density is nonnegative. -/
theorem periodicDensity_nonneg (p x : ℝ) : 0 ≤ periodicDensity p x :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- The density is at most `1` for `p ≥ 0`. -/
theorem periodicDensity_le_one {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : periodicDensity p x ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hp

/-- `|sin π x|^p ≤ π^p |x|^p` for `p ≥ 0`. -/
theorem periodicDensity_le_rpow {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    periodicDensity p x ≤ Real.pi ^ p * |x| ^ p := by
  rw [← Real.mul_rpow Real.pi_pos.le (abs_nonneg x)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
  calc |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
    _ = Real.pi * |x| := by rw [abs_mul, abs_of_pos Real.pi_pos]

/-- The density vanishes at `0` for `p ≠ 0`. -/
theorem periodicDensity_zero {p : ℝ} (hp : p ≠ 0) : periodicDensity p 0 = 0 := by
  simp [periodicDensity, Real.zero_rpow hp]

/-- The density is `1`-periodic. -/
theorem periodicDensity_add_int (p x : ℝ) (n : ℤ) :
    periodicDensity p (x + n) = periodicDensity p x := by
  unfold periodicDensity
  rw [show Real.pi * (x + n) = Real.pi * x + n * Real.pi by ring, Real.sin_add_int_mul_pi,
    abs_mul, abs_neg_one_zpow, one_mul]

/-- The density is even. -/
theorem periodicDensity_neg (p x : ℝ) : periodicDensity p (-x) = periodicDensity p x := by
  simp [periodicDensity, mul_neg, Real.sin_neg, abs_neg]

/-- The density is continuous for `p > 0`. -/
theorem continuous_periodicDensity {p : ℝ} (hp : 0 < p) : Continuous (periodicDensity p) :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.rpow_const
    fun _ ↦ Or.inr hp.le

/-- On `[0, 1]` the density is `sin^p (π t)`. -/
theorem periodicDensity_of_mem_Icc (p : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    periodicDensity p t = Real.sin (Real.pi * t) ^ p := by
  unfold periodicDensity
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht.1])
    (by nlinarith [Real.pi_pos, ht.2]))]

/-! ### The integrand of `H_p` -/

/-- The integrand `|sin π x|^p ((x - z)⁻¹ - x⁻¹)` of `H_p`. -/
def periodicHIntegrand (p : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (periodicDensity p x : ℂ) * (((x : ℂ) - z)⁻¹ - (x : ℂ)⁻¹)

/-- `H_p(z) = ∫ |sin π x|^p ((x - z)⁻¹ - x⁻¹) dx` for `z ∈ ℍ`. -/
theorem periodicH_eq_integral (p : ℝ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z = ∫ x : ℝ, periodicHIntegrand p z x := by
  unfold periodicH
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hxz := ofReal_sub_ne_zero hz x
  simp only [periodicHIntegrand, periodicDensity]
  field_simp
  ring

/-- The constant `K(z) = 1 + (1 + ‖z‖) / Im z` of the bound `1 + |s| ≤ K(z) ‖s - z‖`. -/
def periodicHConst (z : ℂ) : ℝ := 1 + (1 + ‖z‖) / z.im

/-- For `z ∈ ℍ` and real `s`, `1 + |s| ≤ ‖s - z‖ K(z)`. -/
theorem one_add_abs_le_norm_sub_mul {z : ℂ} (hz : z ∈ upperHalfPlane) (s : ℝ) :
    1 + |s| ≤ ‖(s : ℂ) - z‖ * periodicHConst z := by
  have hy : 0 < z.im := hz
  have h1 : z.im ≤ ‖(s : ℂ) - z‖ := im_le_norm_ofReal_sub s z
  have h2 : |s| ≤ ‖(s : ℂ) - z‖ + ‖z‖ := by
    have := norm_le_norm_sub_add ((s : ℂ)) z
    simpa [Complex.norm_real] using this
  have h3 : 1 + ‖z‖ ≤ ‖(s : ℂ) - z‖ * (1 + ‖z‖) / z.im := by
    rw [le_div_iff₀ hy]
    nlinarith [norm_nonneg z]
  unfold periodicHConst
  rw [mul_add, mul_one, ← mul_div_assoc]
  linarith

/-- `K(z) > 0` for `z ∈ ℍ`. -/
theorem periodicHConst_pos {z : ℂ} (hz : z ∈ upperHalfPlane) : 0 < periodicHConst z := by
  have hy : 0 < z.im := hz
  unfold periodicHConst
  positivity

/-- For `z ∈ ℍ` and real `s ≠ 0`, `‖(s - z)⁻¹ - s⁻¹‖ ≤ ‖z‖ K(z) / (|s| (1 + |s|))`. -/
theorem norm_inv_sub_inv_le {z : ℂ} (hz : z ∈ upperHalfPlane) {s : ℝ} (hs : s ≠ 0) :
    ‖((s : ℂ) - z)⁻¹ - (s : ℂ)⁻¹‖ ≤ ‖z‖ * periodicHConst z / (|s| * (1 + |s|)) := by
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsz := ofReal_sub_ne_zero hz s
  have hid : ((s : ℂ) - z)⁻¹ - (s : ℂ)⁻¹ = z / (((s : ℂ) - z) * s) := by
    field_simp
    ring
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := one_add_abs_le_norm_sub_mul hz s
  calc ‖z‖ * (|s| * (1 + |s|)) = ‖z‖ * |s| * (1 + |s|) := by ring
    _ ≤ ‖z‖ * |s| * (‖(s : ℂ) - z‖ * periodicHConst z) := by gcongr
    _ = ‖z‖ * periodicHConst z * (‖(s : ℂ) - z‖ * |s|) := by ring

/-- The `z`-independent dominating function `|sin π x|^p / (|x| (1 + |x|))`. -/
def periodicDominator (p x : ℝ) : ℝ := periodicDensity p x / (|x| * (1 + |x|))

/-- The integrand of `H_p` is dominated by `‖z‖ K(z)` times `periodicDominator`. -/
theorem norm_periodicHIntegrand_le {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (x : ℝ) : ‖periodicHIntegrand p z x‖ ≤ ‖z‖ * periodicHConst z * periodicDominator p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [periodicHIntegrand, periodicDominator, periodicDensity_zero hp.ne']
  unfold periodicHIntegrand periodicDominator
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (periodicDensity_nonneg p x),
    mul_div_assoc', mul_comm (‖z‖ * periodicHConst z), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inv_sub_inv_le hz hx) (periodicDensity_nonneg p x)

/-- `|x|^r` is integrable on `[-1, 1]` for `r > -1`. -/
theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume (-1) 1 := by
  have h01 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr ?_
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    simp [abs_of_pos hx.1]
  have h10 : IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ ↦ |x| ^ r)).1 h01
    simpa using this.symm
  exact h10.trans h01

/-- The dominating function is measurable. -/
theorem measurable_periodicDominator {p : ℝ} (hp : 0 < p) :
    Measurable (periodicDominator p) :=
  (continuous_periodicDensity hp).measurable.div
    (continuous_abs.mul (continuous_const.add continuous_abs)).measurable

/-- The dominating function is integrable on `ℝ` for `p > 0`. -/
theorem integrable_periodicDominator {p : ℝ} (hp : 0 < p) :
    Integrable (periodicDominator p) := by
  have hmeas : AEStronglyMeasurable (periodicDominator p) volume :=
    (measurable_periodicDominator hp).aestronglyMeasurable
  have hnn : ∀ x, 0 ≤ periodicDominator p x := fun x ↦
    div_nonneg (periodicDensity_nonneg p x) (by positivity)
  -- near the origin: `≤ π^p |x|^(p - 1)`
  have hin : IntegrableOn (periodicDominator p) (Icc (-1) 1) := by
    have hI : IntegrableOn (fun x : ℝ ↦ Real.pi ^ p * |x| ^ (p - 1)) (Icc (-1) 1) := by
      have := ((intervalIntegrable_abs_rpow (r := p - 1) (by linarith)).const_mul
        (Real.pi ^ p))
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 this
    refine hI.mono' hmeas.restrict (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hnn x)]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [show periodicDominator p 0 = 0 by simp [periodicDominator]]
      positivity
    have habs : 0 < |x| := abs_pos.2 hx
    unfold periodicDominator
    rw [Real.rpow_sub_one habs.ne', div_le_iff₀ (by positivity)]
    calc periodicDensity p x ≤ Real.pi ^ p * |x| ^ p := periodicDensity_le_rpow hp.le x
      _ ≤ Real.pi ^ p * (|x| ^ p / |x|) * (|x| * (1 + |x|)) := by
        rw [mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ habs.ne']
        have : 0 ≤ Real.pi ^ p * |x| ^ p := by positivity
        nlinarith [abs_nonneg x]
  -- away from the origin: `≤ 2 (1 + x²)⁻¹`
  have hout : IntegrableOn (periodicDominator p) (Icc (-1) 1)ᶜ := by
    refine (integrable_inv_one_add_sq.const_mul 2).integrableOn.mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Icc.compl).2 (ae_of_all _ fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (hnn x)]
    have hx1 : 1 < |x| := by
      by_contra h
      exact hx ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    unfold periodicDominator
    rw [div_le_iff₀ (by positivity)]
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have h1 : 0 < 1 + x ^ 2 := by positivity
    calc periodicDensity p x ≤ 1 := periodicDensity_le_one hp.le x
      _ ≤ 2 * (1 + x ^ 2)⁻¹ * (|x| * (1 + |x|)) := by
        rw [mul_comm 2, mul_assoc, inv_mul_eq_div, le_div_iff₀ h1, one_mul]
        nlinarith
  have := hin.union hout
  rw [union_compl_self, integrableOn_univ] at this
  exact this

/-- The integrand of `H_p` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_periodicHIntegrand {p : ℝ} (hp : 0 < p) (z : ℂ) :
    AEStronglyMeasurable (periodicHIntegrand p z) := by
  unfold periodicHIntegrand
  refine (Complex.continuous_ofReal.comp (continuous_periodicDensity hp)).aestronglyMeasurable.mul
    ?_
  exact ((Complex.measurable_ofReal.sub_const z).inv.sub
    Complex.measurable_ofReal.inv).aestronglyMeasurable

/-- The integrand of `H_p` is integrable on `ℝ` for `p > 0` and `z ∈ ℍ`. -/
theorem integrable_periodicHIntegrand {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Integrable (periodicHIntegrand p z) :=
  ((integrable_periodicDominator hp).const_mul (‖z‖ * periodicHConst z)).mono'
    (aestronglyMeasurable_periodicHIntegrand hp z)
    (ae_of_all _ fun x ↦ norm_periodicHIntegrand_le hp hz x)

/-! ### The imaginary part of `H_p` (P1) -/

/-- Pointwise imaginary part of the integrand: `|sin π x|^p Im z / ‖x - z‖²`. -/
theorem im_periodicHIntegrand (p : ℝ) (z : ℂ) (x : ℝ) :
    (periodicHIntegrand p z x).im = periodicDensity p x * (z.im / ‖(x : ℂ) - z‖ ^ 2) := by
  unfold periodicHIntegrand
  rw [Complex.im_ofReal_mul]
  congr 1
  rw [Complex.sub_im, Complex.inv_im, Complex.inv_im, ← Complex.normSq_eq_norm_sq]
  simp

/-- `Im H_p(z) = ∫ |sin π x|^p Im z / ‖x - z‖² dx` for `z ∈ ℍ`. -/
theorem im_periodicH {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (periodicH p z).im = ∫ x : ℝ, periodicDensity p x * (z.im / ‖(x : ℂ) - z‖ ^ 2) := by
  rw [periodicH_eq_integral p hz]
  have him := integral_im (integrable_periodicHIntegrand hp hz)
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  exact integral_congr_ae (ae_of_all _ fun x ↦ im_periodicHIntegrand p z x)

/-- **P1.** `Im H_p > 0` on `ℍ` for `p > 0`. -/
theorem im_periodicH_pos {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 < (periodicH p z).im := by
  have hy : 0 < z.im := hz
  rw [im_periodicH hp hz]
  set F : ℝ → ℝ := fun x ↦ periodicDensity p x * (z.im / ‖(x : ℂ) - z‖ ^ 2)
  have hFint : Integrable F := by
    refine (integrable_periodicHIntegrand hp hz).im.congr (ae_of_all _ fun x ↦ ?_)
    simp only [RCLike.im_to_complex]
    exact im_periodicHIntegrand p z x
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (periodicDensity_nonneg p x) (by positivity)
  have hFc : Continuous F := by
    refine (continuous_periodicDensity hp).mul (continuous_const.div ?_ fun x ↦ ?_)
    · exact ((continuous_ofReal.sub continuous_const).norm).pow 2
    · exact (pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hz x)) 2).ne'
  have hpos : 0 < ∫ x in (0 : ℝ)..1, F x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hFc.intervalIntegrable 0 1)
      (fun x hx ↦ ?_) zero_lt_one
    have hs : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hx.1])
        (by nlinarith [Real.pi_pos, hx.2])
    have hd : 0 < periodicDensity p x := Real.rpow_pos_of_pos (abs_pos.2 hs.ne') p
    have := pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hz x)) 2
    positivity
  rw [intervalIntegral.integral_of_le zero_le_one] at hpos
  exact hpos.trans_le (setIntegral_le_integral hFint (ae_of_all _ hF0))

/-! ### Reflection (P5) -/

/-- **P5.** `H_p(-conj z) = -conj H_p(z)` for every `z ∈ ℂ`. -/
theorem periodicH_neg_conj (p : ℝ) (z : ℂ) :
    periodicH p (-(starRingEnd ℂ z)) = -(starRingEnd ℂ (periodicH p z)) := by
  unfold periodicH
  have h : ∫ x : ℝ, ((|Real.sin (Real.pi * x)| ^ p : ℝ) : ℂ) /
        ((x : ℂ) * ((x : ℂ) - -(starRingEnd ℂ z))) =
      starRingEnd ℂ (∫ x : ℝ, ((|Real.sin (Real.pi * x)| ^ p : ℝ) : ℂ) /
        ((x : ℂ) * ((x : ℂ) - z))) := by
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.ofReal_neg, mul_neg,
      Real.sin_neg, abs_neg]
    congr 1
    ring
  rw [h, map_mul]
  ring

/-! ### Trigonometric helpers -/

/-- `sin (π w) ≠ 0` when `Im w ≠ 0`. -/
theorem sin_pi_mul_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.sin (Real.pi * w) ≠ 0 := by
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.intCast_im, Complex.intCast_re, mul_zero] at this
  exact hw ((mul_eq_zero.1 this).resolve_left Real.pi_ne_zero)

/-- For `z ∈ ℍ` and real `t`, `sin (π (t - z)) ≠ 0`. -/
theorem sin_pi_mul_sub_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    Complex.sin (Real.pi * ((t : ℂ) - z)) ≠ 0 := by
  have hy : 0 < z.im := hz
  refine sin_pi_mul_ne_zero ?_
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero]
  exact hy.ne'

/-- `t ↦ cot (π (t - z))` is continuous on `ℝ` for `z ∈ ℍ`. -/
theorem continuous_cot_pi_mul_sub {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous fun t : ℝ ↦ Complex.cot (Real.pi * ((t : ℂ) - z)) := by
  simp_rw [Complex.cot_eq_cos_div_sin]
  have hc : Continuous fun t : ℝ ↦ (Real.pi : ℂ) * ((t : ℂ) - z) :=
    continuous_const.mul (continuous_ofReal.sub continuous_const)
  exact (Complex.continuous_cos.comp hc).div (Complex.continuous_sin.comp hc)
    fun t ↦ sin_pi_mul_sub_ne_zero hz t

/-- `cot (w - π) = cot w`. -/
theorem cot_sub_pi (w : ℂ) : Complex.cot (w - Real.pi) = Complex.cot w := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_sub_pi,
    Complex.sin_sub_pi, neg_div_neg_eq]

/-! ### The function `sin^(p-1)(π t) cos(π t)` -/

/-- The function `c(t) = sin^(p-1)(π t) cos(π t)`, so that `(sin^p(π t))' = p π c(t)`. -/
def sinRpowCos (p t : ℝ) : ℝ := Real.sin (Real.pi * t) ^ (p - 1) * Real.cos (Real.pi * t)

/-- `0 < sin (π t)` on `(0, 1)`. -/
theorem sin_pi_mul_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])

/-- `t ↦ sin^p (π t)` is continuous for `p > 0`. -/
theorem continuous_sin_rpow {p : ℝ} (hp : 0 < p) :
    Continuous fun t : ℝ ↦ Real.sin (Real.pi * t) ^ p :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).rpow_const
    fun _ ↦ Or.inr hp.le

/-- On `(0, 1)`, `(sin^p (π t))' = p π c(t)`. -/
theorem hasDerivAt_sin_rpow (p : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) ^ p) (p * Real.pi * sinRpowCos p t) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t)) (Real.cos (Real.pi * t) * Real.pi)
      t := by
    have := (Real.hasDerivAt_sin (Real.pi * t)).comp t ((hasDerivAt_id' t).const_mul Real.pi)
    rw [mul_one] at this
    exact this
  have := h1.rpow_const (p := p) (Or.inl (sin_pi_mul_pos ht).ne')
  convert this using 1
  unfold sinRpowCos
  ring

/-- `c` is interval integrable on `[0, 1]` (its primitive is monotone on each half). -/
theorem intervalIntegrable_sinRpowCos {p : ℝ} (hp : 0 < p) :
    IntervalIntegrable (sinRpowCos p) volume 0 1 := by
  have hpπ : 0 < p * Real.pi := mul_pos hp Real.pi_pos
  have hcont := (continuous_sin_rpow hp).continuousOn (s := Icc (0 : ℝ) (1 / 2))
  have h1 : IntervalIntegrable (sinRpowCos p) volume 0 (1 / 2) := by
    have := intervalIntegral.integrableOn_deriv_of_nonneg hcont
      (fun t ht ↦ hasDerivAt_sin_rpow p ⟨ht.1, by linarith [ht.2]⟩) fun t ht ↦ by
        have hs := sin_pi_mul_pos (t := t) ⟨ht.1, by linarith [ht.2]⟩
        have hc : 0 ≤ Real.cos (Real.pi * t) := Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
        unfold sinRpowCos
        have := Real.rpow_nonneg hs.le (p - 1)
        positivity
    have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 this).const_mul
      (p * Real.pi)⁻¹
    refine h2.congr fun t _ ↦ ?_
    field_simp
  have h2 : IntervalIntegrable (sinRpowCos p) volume (1 / 2) 1 := by
    have hcont' := ((continuous_sin_rpow hp).neg).continuousOn (s := Icc (1 / 2 : ℝ) 1)
    have := intervalIntegral.integrableOn_deriv_of_nonneg hcont'
      (fun t ht ↦ (hasDerivAt_sin_rpow p ⟨by linarith [ht.1], ht.2⟩).neg) fun t ht ↦ by
        have hs := sin_pi_mul_pos (t := t) ⟨by linarith [ht.1], ht.2⟩
        have hc : Real.cos (Real.pi * t) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
          (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
        unfold sinRpowCos
        have h3 := Real.rpow_nonneg hs.le (p - 1)
        have : 0 ≤ p * Real.pi * (Real.sin (Real.pi * t) ^ (p - 1) * -Real.cos (Real.pi * t)) :=
          mul_nonneg (mul_nonneg hp.le Real.pi_pos.le) (mul_nonneg h3 (neg_nonneg.2 hc))
        linarith
    have h2 := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 this).const_mul
      (-(p * Real.pi)⁻¹)
    refine h2.congr fun t _ ↦ ?_
    field_simp
  exact h1.trans h2

/-- `∫₀¹ c(t) dt = 0`. -/
theorem integral_sinRpowCos {p : ℝ} (hp : 0 < p) : ∫ t in (0 : ℝ)..1, sinRpowCos p t = 0 := by
  have hpπ : p * Real.pi ≠ 0 := (mul_pos hp Real.pi_pos).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_sin_rpow hp).continuousOn (fun t ht ↦ hasDerivAt_sin_rpow p ht)
    ((intervalIntegrable_sinRpowCos hp).const_mul (p * Real.pi))
  simp only [mul_zero, Real.sin_zero, mul_one, Real.sin_pi, Real.zero_rpow hp.ne', sub_zero,
    intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hpπ

/-! ### Periodization (P3) -/

/-- Translating a set integral over `(n, n + 1]` to `(0, 1]`. -/
theorem setIntegral_Ioc_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E)
    (n : ℤ) : ∫ x in Ioc (n : ℝ) (n + 1), F x = ∫ t in Ioc (0 : ℝ) 1, F (t + n) := by
  rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le
    zero_le_one, intervalIntegral.integral_comp_add_right, zero_add, add_comm]

/-- Translating integrability on `(n, n + 1]` to `(0, 1]`. -/
theorem integrableOn_comp_add_int {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {n : ℤ}
    (hF : IntegrableOn F (Ioc (n : ℝ) (n + 1))) :
    IntegrableOn (fun t ↦ F (t + n)) (Ioc (0 : ℝ) 1) := by
  have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hF).comp_add_right
    (n : ℝ)
  rw [sub_self, add_sub_cancel_left] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h

/-- The pieces `∫_{(n, n+1]} H_p`-integrand sum to `H_p(z)`. -/
theorem hasSum_integral_periodicHIntegrand {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    HasSum (fun n : ℤ ↦ ∫ x in Ioc (n : ℝ) (n + 1), periodicHIntegrand p z x) (periodicH p z) := by
  have h := hasSum_integral_iUnion (s := fun n : ℤ ↦ Ioc (n : ℝ) (n + 1))
    (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_intCast ℝ)
    (by rw [iUnion_Ioc_intCast]; exact (integrable_periodicHIntegrand hp hz).integrableOn)
  rwa [iUnion_Ioc_intCast, Measure.restrict_univ, ← periodicH_eq_integral p hz] at h

/-- The norms of the pieces are summable. -/
theorem summable_integral_norm_periodicHIntegrand {p : ℝ} (hp : 0 < p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    Summable fun n : ℤ ↦ ∫ x in Ioc (n : ℝ) (n + 1), ‖periodicHIntegrand p z x‖ :=
  (hasSum_integral_iUnion (s := fun n : ℤ ↦ Ioc (n : ℝ) (n + 1))
    (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_intCast ℝ)
    (by rw [iUnion_Ioc_intCast]; exact (integrable_periodicHIntegrand hp hz).norm.integrableOn)
    ).summable

/-- For `t ∈ [0, 1]` and `n ∉ {0, -1}`, `|n| / 2 ≤ |t + n|`. -/
theorem abs_int_div_two_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {n : ℤ} (h0 : n ≠ 0)
    (h1 : n ≠ -1) : |(n : ℝ)| / 2 ≤ |t + n| := by
  rcases lt_or_gt_of_ne h0 with hn | hn
  · have hn2 : n ≤ -2 := by omega
    have hn2' : (n : ℝ) ≤ -2 := by exact_mod_cast hn2
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith [ht.2])]
    linarith [ht.2]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]

/-- Pointwise summability of `n ↦ (t + n - z)⁻¹ - (t + n)⁻¹` for `t ∈ (0, 1)`. -/
theorem summable_inv_sub_inv {z : ℂ} (hz : z ∈ upperHalfPlane) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Summable fun n : ℤ ↦ (((t + n : ℝ) : ℂ) - z)⁻¹ - ((t + n : ℝ) : ℂ)⁻¹ := by
  set C := ‖z‖ * periodicHConst z
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg z) (periodicHConst_pos hz).le
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ ↦ 4 * C * (1 / (n : ℝ) ^ 2))
    ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left (4 * C)) ?_
  rw [eventually_cofinite]
  refine (Set.toFinite ({0, -1} : Set ℤ)).subset fun n hn ↦ ?_
  by_contra hmem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
  apply hn
  have hle := abs_int_div_two_le (Ioo_subset_Icc_self ht) hmem.1 hmem.2
  have hn0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hmem.1)
  have hs : t + n ≠ 0 := fun h ↦ by rw [h, abs_zero] at hle; linarith
  have habs : 0 < |t + n| := abs_pos.2 hs
  refine (norm_inv_sub_inv_le hz hs).trans ?_
  rw [div_le_iff₀ (mul_pos habs (by positivity)), mul_one_div, div_mul_eq_mul_div,
    le_div_iff₀ (by rw [← sq_abs]; exact pow_pos hn0 2)]
  have h4 : (n : ℝ) ^ 2 ≤ 4 * (|t + n| * (1 + |t + n|)) := by
    rw [← sq_abs]
    nlinarith
  calc C * (n : ℝ) ^ 2 ≤ C * (4 * (|t + n| * (1 + |t + n|))) := by gcongr
    _ = 4 * C * (|t + n| * (1 + |t + n|)) := by ring

/-- `x ∈ ℂ_ℤ` when `x` is not an integer. -/
theorem mem_integerComplement_of {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : x ∈ Complex.integerComplement :=
  Complex.mem_integerComplement_iff.2 fun ⟨n, hn⟩ ↦ hx n hn.symm

/-- Mittag-Leffler for a difference: `Σ_{n ∈ ℤ} ((w + n)⁻¹ - (t + n)⁻¹) = π cot (π w) - π cot (π t)`
for `w, t ∈ ℂ_ℤ`, provided the series converges. -/
theorem hasSum_inv_add_sub_inv_add {w t : ℂ} (hw : w ∈ Complex.integerComplement)
    (ht : t ∈ Complex.integerComplement)
    (hs : Summable fun n : ℤ ↦ (w + n)⁻¹ - (t + n)⁻¹) :
    HasSum (fun n : ℤ ↦ (w + n)⁻¹ - (t + n)⁻¹)
      (Real.pi * Complex.cot (Real.pi * w) - Real.pi * Complex.cot (Real.pi * t)) := by
  set a : ℤ → ℂ := fun n ↦ (w + n)⁻¹ - (t + n)⁻¹ with ha
  have hcw : HasSum (fun n : ℕ ↦ cotTerm w n) (Real.pi * Complex.cot (Real.pi * w) - 1 / w) := by
    rw [cot_series_rep' hw]
    exact (summable_cotTerm hw).hasSum
  have hct : HasSum (fun n : ℕ ↦ cotTerm t n) (Real.pi * Complex.cot (Real.pi * t) - 1 / t) := by
    rw [cot_series_rep' ht]
    exact (summable_cotTerm ht).hasSum
  set C := (Real.pi * Complex.cot (Real.pi * w) - 1 / w) -
    (Real.pi * Complex.cot (Real.pi * t) - 1 / t)
  have h1 : HasSum (fun n : ℕ ↦ a (n + 1 : ℕ) + a (-(n + 1 : ℕ))) C := by
    refine (hcw.sub hct).congr_fun fun n ↦ ?_
    simp only [ha, cotTerm]
    push_cast
    ring
  have h2 : HasSum (fun n : ℕ ↦ a n + a (-n)) (C + (a 0 + a (-0))) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  have h3 := hs.hasSum.nat_add_neg
  have h4 := h2.unique h3
  have hS : ∑' n, a n = C + a 0 := by
    simp only [neg_zero] at h4
    linear_combination -h4
  have hval : C + a 0 = Real.pi * Complex.cot (Real.pi * w) -
      Real.pi * Complex.cot (Real.pi * t) := by
    simp only [ha, C, Int.cast_zero, add_zero, one_div]
    ring
  rw [← hval, ← hS]
  exact hs.hasSum

/-- Pointwise periodization: for `t ∈ (0, 1)`,
`Σ_n g(t + n) = |sin π t|^p (π cot (π (t - z)) - π cot (π t))`. -/
theorem hasSum_periodicHIntegrand_add_int {p : ℝ} {z : ℂ} (hz : z ∈ upperHalfPlane) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℤ ↦ periodicHIntegrand p z (t + n))
      ((periodicDensity p t : ℂ) * (Real.pi * Complex.cot (Real.pi * ((t : ℂ) - z)) -
        Real.pi * Complex.cot (Real.pi * t))) := by
  have hy : 0 < z.im := hz
  have hw : ((t : ℂ) - z) ∈ Complex.integerComplement := mem_integerComplement_of fun n h ↦ by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.intCast_im,
      neg_eq_zero] at this
    exact hy.ne' this
  have htc : (t : ℂ) ∈ Complex.integerComplement := mem_integerComplement_of fun n h ↦ by
    have h' : t = n := by exact_mod_cast h
    have h0 : (0 : ℝ) < n := h' ▸ ht.1
    have h1 : (n : ℝ) < 1 := h' ▸ ht.2
    have : (0 : ℤ) < n := by exact_mod_cast h0
    have : n < (1 : ℤ) := by exact_mod_cast h1
    omega
  have hs := summable_inv_sub_inv hz ht
  have hs' : Summable fun n : ℤ ↦ ((t : ℂ) - z + n)⁻¹ - ((t : ℂ) + n)⁻¹ := by
    refine hs.congr fun n ↦ ?_
    push_cast
    ring_nf
  have h := (hasSum_inv_add_sub_inv_add hw htc hs').mul_left (periodicDensity p t : ℂ)
  refine h.congr_fun fun n ↦ ?_
  simp only [periodicHIntegrand, periodicDensity_add_int]
  push_cast
  ring_nf

/-- `H_p(z) = ∫₀¹ |sin π t|^p (π cot (π (t - z)) - π cot (π t)) dt` for `z ∈ ℍ`. -/
theorem periodicH_eq_integral_Ioc {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z = ∫ t in Ioc (0 : ℝ) 1, (periodicDensity p t : ℂ) *
      (Real.pi * Complex.cot (Real.pi * ((t : ℂ) - z)) - Real.pi * Complex.cot (Real.pi * t)) := by
  have hint : ∀ n : ℤ, Integrable (fun t ↦ periodicHIntegrand p z (t + n))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun n ↦
    integrableOn_comp_add_int ((integrable_periodicHIntegrand hp hz).integrableOn)
  have hsum : Summable fun n : ℤ ↦ ∫ t, ‖periodicHIntegrand p z (t + n)‖
      ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (summable_integral_norm_periodicHIntegrand hp hz).congr fun n ↦ ?_
    exact setIntegral_Ioc_int (fun x ↦ ‖periodicHIntegrand p z x‖) n
  rw [← (hasSum_integral_periodicHIntegrand hp hz).tsum_eq]
  simp_rw [setIntegral_Ioc_int (periodicHIntegrand p z)]
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht1 ht
  exact (hasSum_periodicHIntegrand_add_int hz ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).tsum_eq

/-- **P3.** The periodization `H_p(z) = π ∫₀¹ sin^p (π t) cot (π (t - z)) dt` for `z ∈ ℍ`. -/
theorem periodicH_eq_periodization {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z = Real.pi * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * (t - z)) := by
  rw [periodicH_eq_integral_Ioc hp hz, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous fun t : ℝ ↦
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * (t - z)) :=
    (continuous_ofReal.comp (continuous_sin_rpow hp)).mul (continuous_cot_pi_mul_sub hz)
  have hc : IntervalIntegrable (fun t : ℝ ↦ ((Real.pi * sinRpowCos p t : ℝ) : ℂ)) volume 0 1 :=
    have h := (intervalIntegrable_sinRpowCos hp).const_mul Real.pi
    ⟨h.1.ofReal, h.2.ofReal⟩
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → (periodicDensity p t : ℂ) *
      (Real.pi * Complex.cot (Real.pi * ((t : ℂ) - z)) - Real.pi * Complex.cot (Real.pi * t)) =
      Real.pi * (((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * (t - z))) -
        ((Real.pi * sinRpowCos p t : ℝ) : ℂ) := by
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hs := sin_pi_mul_pos ht'
    rw [periodicDensity_of_mem_Icc p (Ioo_subset_Icc_self ht')]
    have hcot : Complex.cot (Real.pi * t) =
        ((Real.cos (Real.pi * t) / Real.sin (Real.pi * t) : ℝ) : ℂ) := by
      rw [Complex.cot_eq_cos_div_sin]
      push_cast
      ring_nf
    have hsc : Real.sin (Real.pi * t) ^ p * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) =
        sinRpowCos p t := by
      unfold sinRpowCos
      rw [Real.rpow_sub_one hs.ne']
      ring
    rw [hcot, ← hsc]
    push_cast
    ring
  rw [intervalIntegral.integral_congr_ae heq, intervalIntegral.integral_sub
    ((hcont.intervalIntegrable 0 1).const_mul _) hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, integral_sinRpowCos hp]
  simp

/-- **P4.** `H_p` is `1`-periodic on `ℍ`. -/
theorem periodicH_add_one {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p (z + 1) = periodicH p z := by
  have hz1 : z + 1 ∈ upperHalfPlane := by
    have hy : 0 < z.im := hz
    change 0 < (z + 1).im
    simpa using hy
  rw [periodicH_eq_periodization hp hz1, periodicH_eq_periodization hp hz]
  congr 2
  funext t
  rw [show (Real.pi : ℂ) * (t - (z + 1)) = Real.pi * (t - z) - Real.pi by ring, cot_sub_pi]

/-! ### The differential equation (6.1) (P6) -/

/-- `sinh (π Im w) ≤ ‖sin (π (t - w))‖` for real `t`. -/
theorem sinh_le_norm_sin_pi_mul_sub (t : ℝ) (w : ℂ) :
    Real.sinh (Real.pi * w.im) ≤ ‖Complex.sin (Real.pi * ((t : ℂ) - w))‖ := by
  set ζ : ℂ := Real.pi * ((t : ℂ) - w)
  have hζ : ζ.im = -(Real.pi * w.im) := by simp [ζ, Complex.mul_im]
  have h1 : ‖Complex.exp (ζ * I)‖ = Real.exp (Real.pi * w.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, hζ]
  have h2 : ‖Complex.exp (-ζ * I)‖ = Real.exp (-(Real.pi * w.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, hζ]
  have h3 := norm_sub_norm_le (Complex.exp (ζ * I)) (Complex.exp (-ζ * I))
  rw [norm_sub_rev, h1, h2] at h3
  rw [Complex.sin.eq_1, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
    Real.sinh_eq]
  linarith

/-- The derivative of `cot` where `sin ≠ 0`: `cot' = -1 / sin²`. -/
theorem hasDerivAt_cot' {ζ : ℂ} (h : Complex.sin ζ ≠ 0) :
    HasDerivAt Complex.cot (-1 / Complex.sin ζ ^ 2) ζ := by
  have h1 := (Complex.hasDerivAt_cos ζ).div (Complex.hasDerivAt_sin ζ) h
  have hfun : Complex.cot = fun x ↦ Complex.cos x / Complex.sin x :=
    funext Complex.cot_eq_cos_div_sin
  rw [hfun]
  convert h1 using 2
  linear_combination Complex.sin_sq_add_cos_sq ζ

/-- `w ↦ cot (π (t - w))` has derivative `π / sin² (π (t - w))` on `ℍ`. -/
theorem hasDerivAt_cot_pi_mul_sub {w : ℂ} (hw : w ∈ upperHalfPlane) (t : ℝ) :
    HasDerivAt (fun w : ℂ ↦ Complex.cot (Real.pi * ((t : ℂ) - w)))
      (Real.pi / Complex.sin (Real.pi * ((t : ℂ) - w)) ^ 2) w := by
  have hin : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * ((t : ℂ) - w)) (Real.pi * (-1)) w :=
    ((hasDerivAt_id w).const_sub (t : ℂ)).const_mul (Real.pi : ℂ)
  have := (hasDerivAt_cot' (sin_pi_mul_sub_ne_zero hw t)).comp w hin
  exact this.congr_deriv (by ring)

/-- `t ↦ cot (π (t - z))` has derivative `-π / sin² (π (t - z))` on `ℝ`, for `z ∈ ℍ`. -/
theorem hasDerivAt_cot_pi_mul_sub_real {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cot (Real.pi * ((t : ℂ) - z)))
      (-Real.pi / Complex.sin (Real.pi * ((t : ℂ) - z)) ^ 2) t := by
  have hin : HasDerivAt (fun ζ : ℂ ↦ (Real.pi : ℂ) * (ζ - z)) (Real.pi * 1) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).sub_const z).const_mul (Real.pi : ℂ)
  have := ((hasDerivAt_cot' (sin_pi_mul_sub_ne_zero hz t)).comp (t : ℂ) hin).comp_ofReal
  exact this.congr_deriv (by ring)

/-- `‖sin^p(π t)‖ ≤ 1` on `[0, 1]`. -/
theorem norm_sin_rpow_le_one {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, ← periodicDensity_of_mem_Icc p ht, Real.norm_of_nonneg
    (periodicDensity_nonneg p t)]
  exact periodicDensity_le_one hp.le t

/-- Differentiation under the integral sign in the periodization. -/
theorem hasDerivAt_periodization {p : ℝ} (hp : 0 < p) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlane) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1,
        ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * ((t : ℂ) - w)))
      (∫ t in (0 : ℝ)..1, ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
        (Real.pi / Complex.sin (Real.pi * ((t : ℂ) - z₀)) ^ 2)) z₀ := by
  have hy : 0 < z₀.im := hz₀
  set s : Set ℂ := {w | z₀.im / 2 < w.im}
  have hs : s ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (show z₀.im / 2 < z₀.im by linarith)
  set m := Real.sinh (Real.pi * (z₀.im / 2))
  have hu := continuous_ofReal.comp (continuous_sin_rpow hp)
  have hsin : Continuous fun t : ℝ ↦ Complex.sin (Real.pi * ((t : ℂ) - z₀)) ^ 2 :=
    (Complex.continuous_sin.comp (continuous_const.mul
      (continuous_ofReal.sub continuous_const))).pow 2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * ((t : ℂ) - w)))
    (F' := fun w t ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
      (Real.pi / Complex.sin (Real.pi * ((t : ℂ) - w)) ^ 2))
    (bound := fun _ ↦ Real.pi / m ^ 2) hs ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [isOpen_upperHalfPlane.mem_nhds hz₀] with w hw
    exact (hu.mul (continuous_cot_pi_mul_sub hw)).aestronglyMeasurable
  · exact (hu.mul (continuous_cot_pi_mul_sub hz₀)).intervalIntegrable 0 1
  · exact (hu.mul (continuous_const.div hsin fun t ↦
      pow_ne_zero 2 (sin_pi_mul_sub_ne_zero hz₀ t))).aestronglyMeasurable
  · filter_upwards with t ht w hw
    rw [uIoc_of_le zero_le_one] at ht
    have hw' : z₀.im / 2 < w.im := hw
    have hsn : m ≤ ‖Complex.sin (Real.pi * ((t : ℂ) - w))‖ :=
      (Real.sinh_le_sinh.2 (by nlinarith [Real.pi_pos])).trans
        (sinh_le_norm_sin_pi_mul_sub t w)
    have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
      rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, norm_div, norm_pow, hpi]
    calc ‖((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ)‖ *
          (Real.pi / ‖Complex.sin (Real.pi * ((t : ℂ) - w))‖ ^ 2) ≤ 1 * (Real.pi / m ^ 2) := by
          gcongr
          exact norm_sin_rpow_le_one hp (Ioc_subset_Icc_self ht)
      _ = Real.pi / m ^ 2 := one_mul _
  · exact intervalIntegrable_const
  · filter_upwards with t _ w hw
    have hw' : w ∈ upperHalfPlane := by
      have : z₀.im / 2 < w.im := hw
      change 0 < w.im
      linarith
    exact (hasDerivAt_cot_pi_mul_sub hw' t).const_mul _

/-- The trigonometric identity behind (6.1):
`cos a cot (a - s) = cot s sin a cot (a - s) - cot s cos a - sin a`. -/
theorem cos_mul_cot_sub {a s : ℂ} (hs : Complex.sin s ≠ 0) (has : Complex.sin (a - s) ≠ 0) :
    Complex.cos a * Complex.cot (a - s) = Complex.cot s * Complex.sin a * Complex.cot (a - s) -
      Complex.cot s * Complex.cos a - Complex.sin a := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin]
  field_simp
  rw [Complex.sin_sub, Complex.cos_sub]
  ring

/-- **P6.** The differential equation (6.1) in multiplied form:
`H_p'(z) = p π cot (π z) H_p(z) - p ℓ_p` on `ℍ`. -/
theorem hasDerivAt_periodicH {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt (periodicH p)
      (p * Real.pi * Complex.cot (Real.pi * z) * periodicH p z - p * ellP p) z := by
  set u : ℝ → ℂ := fun t ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ)
  set v : ℝ → ℂ := fun t ↦ Complex.cot (Real.pi * ((t : ℂ) - z))
  set u' : ℝ → ℂ := fun t ↦ ((p * Real.pi * sinRpowCos p t : ℝ) : ℂ)
  set v' : ℝ → ℂ := fun t ↦ -Real.pi / Complex.sin (Real.pi * ((t : ℂ) - z)) ^ 2
  have hev : periodicH p =ᶠ[𝓝 z] fun w ↦ (Real.pi : ℂ) * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * ((t : ℂ) - w)) :=
    Filter.eventually_of_mem (isOpen_upperHalfPlane.mem_nhds hz) fun w hw ↦
      periodicH_eq_periodization hp hw
  refine (((hasDerivAt_periodization hp hz).const_mul (Real.pi : ℂ)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  -- continuity and integrability facts
  have huc : Continuous u := continuous_ofReal.comp (continuous_sin_rpow hp)
  have hvc : Continuous v := continuous_cot_pi_mul_sub hz
  have hv'c : Continuous v' := continuous_const.div ((Complex.continuous_sin.comp
    (continuous_const.mul (continuous_ofReal.sub continuous_const))).pow 2) fun t ↦
      pow_ne_zero 2 (sin_pi_mul_sub_ne_zero hz t)
  have hcI : IntervalIntegrable (fun t ↦ ((sinRpowCos p t : ℝ) : ℂ)) volume 0 1 :=
    have h := intervalIntegrable_sinRpowCos hp
    ⟨h.1.ofReal, h.2.ofReal⟩
  have hu'I : IntervalIntegrable u' volume 0 1 := by
    have h := (intervalIntegrable_sinRpowCos hp).const_mul (p * Real.pi)
    exact ⟨h.1.ofReal, h.2.ofReal⟩
  -- integration by parts
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := u) (v := v) (u' := u') (v' := v') (a := 0) (b := 1) huc.continuousOn hvc.continuousOn
    (fun t ht ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact (hasDerivAt_sin_rpow p ht).ofReal_comp.hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_cot_pi_mul_sub_real hz t).hasDerivWithinAt) hu'I
    (hv'c.intervalIntegrable 0 1)
  have hu0 : u 0 = 0 := by simp [u, Real.zero_rpow hp.ne']
  have hu1 : u 1 = 0 := by simp [u, Real.zero_rpow hp.ne']
  rw [hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have h1 : (∫ t in (0 : ℝ)..1, ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
      (Real.pi / Complex.sin (Real.pi * ((t : ℂ) - z)) ^ 2)) = ∫ t in (0 : ℝ)..1, u' t * v t := by
    have : (∫ t in (0 : ℝ)..1, ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
        (Real.pi / Complex.sin (Real.pi * ((t : ℂ) - z)) ^ 2)) =
        -∫ t in (0 : ℝ)..1, u t * v' t := by
      rw [← intervalIntegral.integral_neg]
      congr 1
      funext t
      simp only [u, v']
      ring
    rw [this, hibp, neg_neg]
  -- the trigonometric identity under the integral
  have hπz : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero (ne_of_gt hz)
  have h2 : ∀ᵐ t : ℝ, t ∈ uIoc (0 : ℝ) 1 → u' t * v t = (p * Real.pi : ℂ) *
      (Complex.cot (Real.pi * z) * (u t * v t) - Complex.cot (Real.pi * z) *
        ((sinRpowCos p t : ℝ) : ℂ) - u t) := by
    filter_upwards [(countable_singleton (1 : ℝ)).ae_notMem volume] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have hs := sin_pi_mul_pos ht'
    have hsp : Real.sin (Real.pi * t) ^ p =
        Real.sin (Real.pi * t) ^ (p - 1) * Real.sin (Real.pi * t) := by
      rw [Real.rpow_sub_one hs.ne']
      field_simp
    have key := cos_mul_cot_sub (a := Real.pi * (t : ℂ)) hπz
      (by rw [← mul_sub]; exact sin_pi_mul_sub_ne_zero hz t)
    rw [← mul_sub] at key
    simp only [u, u', v, sinRpowCos, hsp]
    push_cast
    linear_combination (p * Real.pi * (Real.sin (Real.pi * t) ^ (p - 1) : ℝ) : ℂ) * key
  have hI1 : IntervalIntegrable (fun t ↦ Complex.cot (Real.pi * z) * (u t * v t)) volume 0 1 :=
    ((huc.mul hvc).intervalIntegrable 0 1).const_mul _
  have hI2 : IntervalIntegrable (fun t ↦ Complex.cot (Real.pi * z) * ((sinRpowCos p t : ℝ) : ℂ))
      volume 0 1 := hcI.const_mul _
  have hI3 : IntervalIntegrable u volume 0 1 := huc.intervalIntegrable 0 1
  rw [h1, intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_sinRpowCos hp, periodicH_eq_periodization hp hz]
  simp only [u, v, intervalIntegral.integral_ofReal, ellP]
  push_cast
  ring

/-! ### The expansion of `H_p` at `i∞` (P15, first part) -/

/-- `cot ζ - i = -2 i / (1 - e^{2 i ζ})` when the denominator is nonzero. -/
theorem cot_sub_I_eq {ζ : ℂ} (h : 1 - Complex.exp (ζ * I) ^ 2 ≠ 0) :
    Complex.cot ζ - I = -2 * I / (1 - Complex.exp (ζ * I) ^ 2) := by
  have hE : Complex.exp (-ζ * I) = (Complex.exp (ζ * I))⁻¹ := by
    rw [← Complex.exp_neg]
    ring_nf
  rw [Complex.cot_eq_cos_div_sin, Complex.sin.eq_1, Complex.cos.eq_1, hE]
  set E := Complex.exp (ζ * I)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `‖cot (π (t - z)) - i‖ ≤ 4 e^{-2π Im z}` for `Im z ≥ 1`. -/
theorem norm_cot_sub_I_le {z : ℂ} (hz : 1 ≤ z.im) (t : ℝ) :
    ‖Complex.cot (Real.pi * ((t : ℂ) - z)) - I‖ ≤ 4 * Real.exp (-2 * Real.pi * z.im) := by
  set ζ : ℂ := Real.pi * ((t : ℂ) - z)
  have hζ : ζ.im = -(Real.pi * z.im) := by simp [ζ, Complex.mul_im]
  set X := Real.exp (2 * Real.pi * z.im)
  have hX : ‖Complex.exp (ζ * I) ^ 2‖ = X := by
    rw [norm_pow, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp [Complex.mul_re, hζ]
    ring
  have hX2 : 2 ≤ X := by
    have := Real.add_one_le_exp (2 * Real.pi * z.im)
    nlinarith [Real.pi_gt_three]
  have hden : X / 2 ≤ ‖1 - Complex.exp (ζ * I) ^ 2‖ := by
    have := norm_sub_norm_le (Complex.exp (ζ * I) ^ 2) 1
    rw [norm_sub_rev, hX, norm_one] at this
    linarith
  have hne : 1 - Complex.exp (ζ * I) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hden
    linarith
  rw [cot_sub_I_eq hne, norm_div, norm_mul, norm_neg, Complex.norm_two, Complex.norm_I, mul_one]
  have hexp : Real.exp (-2 * Real.pi * z.im) = X⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hexp, div_le_iff₀ (by linarith)]
  calc (2 : ℝ) = 4 * X⁻¹ * (X / 2) := by field_simp; ring
    _ ≤ 4 * X⁻¹ * ‖1 - Complex.exp (ζ * I) ^ 2‖ := by gcongr

/-- **P15 (first part).** `‖H_p(z) - i ℓ_p/π‖ ≤ 4π e^{-2π Im z}` for `Im z ≥ 1`. -/
theorem norm_periodicH_sub_le {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : 1 ≤ z.im) :
    ‖periodicH p z - I * (ellP p / Real.pi : ℝ)‖ ≤
      4 * Real.pi * Real.exp (-2 * Real.pi * z.im) := by
  have hzH : z ∈ upperHalfPlane := by
    change 0 < z.im
    linarith
  have huc : Continuous fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_sin_rpow hp)
  have hcI : (I * (ellP p / Real.pi : ℝ) : ℂ) = Real.pi * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * I := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, ellP]
    push_cast
    field_simp
  have hdiff : periodicH p z - I * (ellP p / Real.pi : ℝ) = Real.pi * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * (Complex.cot (Real.pi * ((t : ℂ) - z)) - I) := by
    have hJ1 : IntervalIntegrable (fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
        Complex.cot (Real.pi * ((t : ℂ) - z))) volume 0 1 :=
      (huc.mul (continuous_cot_pi_mul_sub hzH)).intervalIntegrable 0 1
    have hJ2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * I)
        volume 0 1 := (huc.mul continuous_const).intervalIntegrable 0 1
    rw [periodicH_eq_periodization hp hzH, hcI, ← mul_sub, ← intervalIntegral.integral_sub
      hJ1 hJ2]
    congr 2
    funext t
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    show 4 * Real.pi * Real.exp (-2 * Real.pi * z.im) =
      Real.pi * (4 * Real.exp (-2 * Real.pi * z.im)) by ring]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := 4 * Real.exp (-2 * Real.pi * z.im))
    (f := fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
      (Complex.cot (Real.pi * ((t : ℂ) - z)) - I)) fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    calc ‖((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ)‖ * ‖Complex.cot (Real.pi * ((t : ℂ) - z)) - I‖
        ≤ 1 * (4 * Real.exp (-2 * Real.pi * z.im)) := by
          gcongr
          · exact norm_sin_rpow_le_one hp (Ioc_subset_Icc_self ht)
          · exact norm_cot_sub_I_le hz t
      _ = 4 * Real.exp (-2 * Real.pi * z.im) := one_mul _
  simpa using this

end PeriodicMapAux

end PWExtremals
