/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# Vanishing of Laurent coefficients from a one-sided bound on `Im R`

Step Q6(f) of `blueprint/modules/PhaseMap.md` (NB-071 of `blueprint/NOTEBOOK.md`). Let `R` be
holomorphic in `|z| > a`, with `R(conj z) = conj R(z)`, `R(-conj z) = -conj R(z)` and
`Im R(z) ≥ -Im z - C (Re z) ^ (-1/2)` in the open first quadrant outside the disc. Then the
Laurent coefficients `D_n = (2πi)⁻¹ ∮ R(z) z^(-(n+1)) dz` vanish for `n ≥ 2`
(`circleIntegral_inv_pow_mul_eq_zero_of_im_ge`).

Proof: the circle integrals do not depend on the radius `ρ > a`;
`ρ^n ∮ R z^(-(n+1)) - ρ^(-n) ∮ R z^(n-1) = 2 ∫₀^{2π} sin(nθ) R(ρe^{iθ}) dθ`, whose real part
vanishes by the reflection symmetry; `|sin nθ| ≤ n |sin θ|` and the symmetrized lower bound
`sin θ · Im R(ρe^{iθ}) ≥ -ρ - max C 0 · |cos θ| ^ (-1/2)` (for `ρ ≥ 1`, off the imaginary axis)
bound the imaginary part by `O(ρ)`, since `|cos θ| ^ (-1/2)` is integrable. Dividing by `ρ^n`,
`n ≥ 2`, and letting `ρ → ∞` gives `D_n = 0`. All helper names carry the prefix `fourier_`.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseSplittingAux

open MeasureTheory Complex Set Filter Topology


/-- The elementary bound `|sin (n θ)| ≤ n |sin θ|`. -/
theorem fourier_abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc |Real.sin ((k + 1 : ℕ) * θ)| = |Real.sin (k * θ + θ)| := by push_cast; ring_nf
      _ ≤ |Real.sin (k * θ)| + |Real.sin θ| := Real.abs_sin_add_le _ _
      _ ≤ k * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = (k + 1 : ℕ) * |Real.sin θ| := by push_cast; ring

/-- The function `x ↦ |x| ^ r` is interval integrable on every interval when `-1 < r`. -/
theorem fourier_intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ r) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c hc
    refine IntervalIntegrable.congr ?_ (intervalIntegral.intervalIntegrable_rpow' hr)
    intro x hx
    rw [uIoc_of_le hc] at hx
    simp [abs_of_pos hx.1]
  have hall : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · rw [IntervalIntegrable.iff_comp_neg]
      simpa using hpos (-c) (by linarith)
  exact (hall a).symm.trans (hall b)

/-- `|cos θ| ^ (-1/2) ≤ (2/π) ^ (-1/2) |θ - π/2| ^ (-1/2)` for `θ ∈ [0, π]`. -/
theorem fourier_abs_cos_rpow_le {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    |Real.cos θ| ^ (-(1 / 2 : ℝ)) ≤
      (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * |θ - Real.pi / 2| ^ (-(1 / 2 : ℝ)) := by
  have hrhs : 0 ≤ (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * |θ - Real.pi / 2| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · rw [hc, abs_zero, Real.zero_rpow (by norm_num)]
    exact hrhs
  have hθ : θ ≠ Real.pi / 2 := by
    rintro rfl
    exact hc Real.cos_pi_div_two
  have hlow : 2 / Real.pi * |θ - Real.pi / 2| ≤ |Real.cos θ| := by
    have h := Real.mul_abs_le_abs_sin (x := Real.pi / 2 - θ) (by
      rw [abs_le]; constructor <;> linarith)
    rwa [Real.sin_pi_div_two_sub, abs_sub_comm] at h
  have hpos : 0 < 2 / Real.pi * |θ - Real.pi / 2| :=
    mul_pos (by positivity) (abs_pos.2 (sub_ne_zero.2 hθ))
  calc |Real.cos θ| ^ (-(1 / 2 : ℝ)) ≤ (2 / Real.pi * |θ - Real.pi / 2|) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos hlow (by norm_num)
    _ = _ := Real.mul_rpow (by positivity) (abs_nonneg _)

/-- The function `θ ↦ |cos θ| ^ (-1/2)` is interval integrable on `[0, π]`. -/
theorem fourier_intervalIntegrable_abs_cos_rpow_zero_pi :
    IntervalIntegrable (fun θ : ℝ => |Real.cos θ| ^ (-(1 / 2 : ℝ))) volume 0 Real.pi := by
  have hpi := Real.pi_pos
  have hg : IntervalIntegrable
      (fun θ : ℝ => (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * |θ - Real.pi / 2| ^ (-(1 / 2 : ℝ)))
      volume 0 Real.pi := by
    refine IntervalIntegrable.const_mul ?_ _
    have h := (fourier_intervalIntegrable_abs_rpow (r := -(1 / 2 : ℝ)) (by norm_num)
      (-(Real.pi / 2)) (Real.pi / 2)).comp_sub_right (Real.pi / 2)
    convert h using 1 <;> ring
  refine hg.mono_fun ?_ ?_
  · exact ((continuous_abs.comp Real.continuous_cos).measurable.pow_const _).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ => ?_
    rw [uIoc_of_le hpi.le] at hθ
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
    exact fourier_abs_cos_rpow_le hθ.1.le hθ.2

/-- The function `θ ↦ |cos θ| ^ (-1/2)` is interval integrable on `[0, 2π]`. -/
theorem fourier_intervalIntegrable_abs_cos_rpow :
    IntervalIntegrable (fun θ : ℝ => |Real.cos θ| ^ (-(1 / 2 : ℝ))) volume 0 (2 * Real.pi) := by
  have h2 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ| ^ (-(1 / 2 : ℝ))) volume
      Real.pi (2 * Real.pi) := by
    have h := fourier_intervalIntegrable_abs_cos_rpow_zero_pi.comp_sub_right Real.pi
    simp only [Real.cos_sub_pi, abs_neg, zero_add] at h
    convert h using 1
    ring
  exact fourier_intervalIntegrable_abs_cos_rpow_zero_pi.trans h2


/-- Upper half-plane case of the symmetrized lower bound. -/
theorem fourier_im_ge_of_im_pos {a C : ℝ} {R : ℂ → ℂ}
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - C * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im)
    {z : ℂ} (hz : a < ‖z‖) (hre : z.re ≠ 0) (him : 0 < z.im) :
    -z.im - C * |z.re| ^ (-(1 / 2 : ℝ)) ≤ (R z).im := by
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · have hw : a < ‖-starRingEnd ℂ z‖ := by rwa [norm_neg, Complex.norm_conj]
    have h := hlow _ hw (by simp only [neg_re, conj_re]; linarith)
      (by simp only [neg_im, conj_im, neg_neg]; exact him)
    rw [h2 z hz] at h
    simpa [abs_of_neg hneg] using h
  · simpa [abs_of_pos hpos] using hlow z hz hpos him

/-- Symmetrized lower bound off the axes:
`z.im * Im R(z) ≥ -(z.im)² - max C 0 * |z.im| * |z.re| ^ (-1/2)`. -/
theorem fourier_im_mul_im_ge {a C : ℝ} {R : ℂ → ℂ}
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z))
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - C * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im)
    {z : ℂ} (hz : a < ‖z‖) (hre : z.re ≠ 0) (him : z.im ≠ 0) :
    -z.im ^ 2 - max C 0 * |z.im| * |z.re| ^ (-(1 / 2 : ℝ)) ≤ z.im * (R z).im := by
  have key : ∀ w : ℂ, a < ‖w‖ → w.re ≠ 0 → 0 < w.im →
      -w.im ^ 2 - max C 0 * |w.im| * |w.re| ^ (-(1 / 2 : ℝ)) ≤ w.im * (R w).im := by
    intro w hw hwre hwim
    have h := fourier_im_ge_of_im_pos h2 hlow hw hwre hwim
    have ht : 0 ≤ |w.re| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
    have hC : C ≤ max C 0 := le_max_left _ _
    rw [abs_of_pos hwim]
    nlinarith [mul_le_mul_of_nonneg_left h hwim.le,
      mul_le_mul_of_nonneg_right hC (mul_nonneg hwim.le ht)]
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have hw : a < ‖starRingEnd ℂ z‖ := by rwa [Complex.norm_conj]
    have h := key _ hw (by simpa using hre) (by simp only [conj_im]; linarith)
    rw [h1 z hz] at h
    simpa only [conj_im, conj_re, neg_sq, abs_neg, neg_mul_neg] using h
  · exact key z hz hre hpos

/-- Circle integrals of a function holomorphic outside a closed disc do not depend on the
radius. -/
theorem fourier_circleIntegral_eq_of_radius {a : ℝ} (ha : 0 ≤ a) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖}) {r₁ r₂ : ℝ} (h₁ : a < r₁) (h₂ : a < r₂) :
    (∮ z in C(0, r₁), f z) = ∮ z in C(0, r₂), f z := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have key : ∀ s t : ℝ, a < s → s ≤ t → (∮ z in C(0, t), f z) = ∮ z in C(0, s), f z := by
    intro s t hs hst
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable (by linarith) hst
      Set.countable_empty ?_ ?_
    · refine hf.continuousOn.mono fun z hz => ?_
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_lt] at hz
      exact lt_of_lt_of_le hs hz.2
    · intro z hz
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_le,
        mem_empty_iff_false, not_false_eq_true, and_true] at hz
      exact hf.differentiableAt (hopen.mem_nhds (lt_trans hs hz.2))
  rcases le_total r₁ r₂ with h | h
  · exact (key r₁ r₂ h₁ h).symm
  · exact key r₂ r₁ h₂ h

/-- `θ ↦ R (ρ e^{iθ})` is continuous when `R` is continuous outside the disc of radius `a < ρ`. -/
theorem fourier_continuous_comp_circleMap {a : ℝ} (ha : 0 ≤ a) {R : ℂ → ℂ}
    (hR : ContinuousOn R {z : ℂ | a < ‖z‖}) {ρ : ℝ} (hρ : a < ρ) :
    Continuous fun θ : ℝ => R (circleMap 0 ρ θ) :=
  hR.comp_continuous (continuous_circleMap 0 ρ) fun θ => by
    simpa only [mem_ofPred_eq, norm_circleMap_zero, abs_of_pos (ha.trans_lt hρ)] using hρ

/-- The algebraic identity behind the sine coefficients on the circle `|z| = ρ`. -/
theorem fourier_sine_kernel {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) (k : ℕ) :
    (ρ : ℂ) ^ (k + 1) * (circleMap 0 ρ θ * I * (circleMap 0 ρ θ ^ (k + 1 + 1))⁻¹) -
        ((ρ : ℂ) ^ (k + 1))⁻¹ * (circleMap 0 ρ θ * I * circleMap 0 ρ θ ^ k) =
      2 * (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) := by
  have hE : exp (θ * I) ≠ 0 := exp_ne_zero _
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ
  have hsin : ((Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) =
      ((exp (θ * I) ^ (k + 1))⁻¹ - exp (θ * I) ^ (k + 1)) * I / 2 := by
    have h : exp ((((k + 1 : ℕ) : ℝ) * θ : ℝ) * I) = exp (θ * I) ^ (k + 1) := by
      rw [← exp_nat_mul]; push_cast; ring_nf
    rw [ofReal_sin, Complex.sin, neg_mul, exp_neg, h]
  rw [circleMap_zero, hsin]
  field_simp
  ring

/-- Real part of `ρ e^{iθ}`. -/
theorem fourier_circleMap_re (ρ θ : ℝ) : (circleMap 0 ρ θ).re = ρ * Real.cos θ := by
  simp [circleMap]

/-- Imaginary part of `ρ e^{iθ}`. -/
theorem fourier_circleMap_im (ρ θ : ℝ) : (circleMap 0 ρ θ).im = ρ * Real.sin θ := by
  simp [circleMap]

/-- On the circle `|z| = ρ`, the sine coefficient identity
`ρ^(k+1) ∮ R z / z^(k+2) dz - ρ^(-(k+1)) ∮ z^k R z dz = 2 ∫₀^{2π} sin((k+1)θ) R(ρe^{iθ}) dθ`. -/
theorem fourier_sine_identity {a : ℝ} (ha : 0 ≤ a) {R : ℂ → ℂ}
    (hR : ContinuousOn R {z : ℂ | a < ‖z‖}) {ρ : ℝ} (hρ : a < ρ) (k : ℕ) :
    (ρ : ℂ) ^ (k + 1) * (∮ z in C(0, ρ), (z ^ (k + 1 + 1))⁻¹ * R z) -
        ((ρ : ℂ) ^ (k + 1))⁻¹ * (∮ z in C(0, ρ), z ^ k * R z) =
      2 * ∫ θ in 0..2 * Real.pi,
        (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) * R (circleMap 0 ρ θ) := by
  have hρ0 : 0 < ρ := ha.trans_lt hρ
  have hc := fourier_continuous_comp_circleMap ha hR hρ
  have hcm : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
  have hne : ∀ θ : ℝ, circleMap 0 ρ θ ^ (k + 1 + 1) ≠ 0 :=
    fun θ => pow_ne_zero _ (circleMap_ne_center hρ0.ne')
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    have h := fourier_sine_kernel hρ0.ne' θ k
    linear_combination R (circleMap 0 ρ θ) * h
  · exact (continuous_const.mul ((hcm.mul continuous_const).mul
      (((hcm.pow _).inv₀ hne).mul hc))).intervalIntegrable _ _
  · exact (continuous_const.mul ((hcm.mul continuous_const).mul
      ((hcm.pow _).mul hc))).intervalIntegrable _ _

/-- Reality of the sine coefficients: `∫₀^{2π} sin(mθ) Re R(ρe^{iθ}) dθ = 0`, from
`R(conj z) = conj R(z)`. -/
theorem fourier_integral_sin_mul_re_eq_zero {a : ℝ} (ha : 0 ≤ a) {R : ℂ → ℂ}
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z)) {ρ : ℝ} (hρ : a < ρ)
    (m : ℕ) :
    ∫ θ in 0..2 * Real.pi, Real.sin (m * θ) * (R (circleMap 0 ρ θ)).re = 0 := by
  have hρ0 : 0 < ρ := ha.trans_lt hρ
  have hconj : ∀ θ : ℝ, circleMap 0 ρ (2 * Real.pi - θ) = starRingEnd ℂ (circleMap 0 ρ θ) := by
    intro θ
    rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 ρ (-θ)]
    apply Complex.ext
    · rw [conj_re, fourier_circleMap_re, fourier_circleMap_re, Real.cos_neg]
    · rw [conj_im, fourier_circleMap_im, fourier_circleMap_im, Real.sin_neg, mul_neg]
  have hsymm : ∀ θ : ℝ, Real.sin (m * (2 * Real.pi - θ)) *
      (R (circleMap 0 ρ (2 * Real.pi - θ))).re =
        -(Real.sin (m * θ) * (R (circleMap 0 ρ θ)).re) := by
    intro θ
    have hn : a < ‖circleMap 0 ρ θ‖ := by rw [norm_circleMap_zero, abs_of_pos hρ0]; exact hρ
    rw [hconj, h1 _ hn, conj_re, show (m : ℝ) * (2 * Real.pi - θ) = m * (2 * Real.pi) - m * θ by
      ring, Real.sin_nat_mul_two_pi_sub]
    ring
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
    (fun θ => Real.sin (m * θ) * (R (circleMap 0 ρ θ)).re) (2 * Real.pi)
  simp only [sub_zero, sub_self, hsymm, intervalIntegral.integral_neg] at h
  linarith

/-- Real part of a sine-weighted integral of a continuous function. -/
theorem fourier_re_integral_sin_mul {g : ℝ → ℂ} (hg : Continuous g) (s : ℝ) :
    (∫ θ in 0..2 * Real.pi, (Real.sin (s * θ) : ℂ) * g θ).re =
      ∫ θ in 0..2 * Real.pi, Real.sin (s * θ) * (g θ).re := by
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin (s * θ) : ℂ) * g θ) volume 0
      (2 * Real.pi) :=
    ((continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      hg).intervalIntegrable _ _
  have h := intervalIntegral.intervalIntegral_re hint
  simp only [RCLike.re_to_complex, re_ofReal_mul] at h
  exact h.symm

/-- Imaginary part of a sine-weighted integral of a continuous function. -/
theorem fourier_im_integral_sin_mul {g : ℝ → ℂ} (hg : Continuous g) (s : ℝ) :
    (∫ θ in 0..2 * Real.pi, (Real.sin (s * θ) : ℂ) * g θ).im =
      ∫ θ in 0..2 * Real.pi, Real.sin (s * θ) * (g θ).im := by
  have hint : IntervalIntegrable (fun θ : ℝ => (Real.sin (s * θ) : ℂ) * g θ) volume 0
      (2 * Real.pi) :=
    ((continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      hg).intervalIntegrable _ _
  have h := intervalIntegral.intervalIntegral_im hint
  simp only [RCLike.im_to_complex, im_ofReal_mul] at h
  exact h.symm

/-- Pointwise bound on the circle `|z| = ρ ≥ 1`, off the imaginary axis:
`|sin θ · Im R| ≤ sin θ · Im R + 2 (ρ + max C 0 · |cos θ| ^ (-1/2))`. -/
theorem fourier_abs_sin_mul_im_le {a C : ℝ} (ha : 0 ≤ a) {R : ℂ → ℂ}
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z))
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - C * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im)
    {ρ : ℝ} (hρ : a < ρ) (hρ1 : 1 ≤ ρ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    |Real.sin θ * (R (circleMap 0 ρ θ)).im| ≤ Real.sin θ * (R (circleMap 0 ρ θ)).im +
      (2 * ρ + 2 * max C 0 * |Real.cos θ| ^ (-(1 / 2 : ℝ))) := by
  have hρ0 : 0 < ρ := ha.trans_lt hρ
  set v := (R (circleMap 0 ρ θ)).im
  set t := |Real.cos θ| ^ (-(1 / 2 : ℝ))
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hB : 0 ≤ ρ + max C 0 * t := by positivity
  suffices hge : -(ρ + max C 0 * t) ≤ Real.sin θ * v by
    rw [abs_le]; constructor <;> linarith
  rcases eq_or_ne (Real.sin θ) 0 with hs | hs
  · rw [hs, zero_mul]; linarith
  have hn : a < ‖circleMap 0 ρ θ‖ := by rw [norm_circleMap_zero, abs_of_pos hρ0]; exact hρ
  have hre := fourier_circleMap_re ρ θ
  have him := fourier_circleMap_im ρ θ
  have h := fourier_im_mul_im_ge h1 h2 hlow hn (by rw [hre]; exact mul_ne_zero hρ0.ne' hcos)
    (by rw [him]; exact mul_ne_zero hρ0.ne' hs)
  rw [hre, him] at h
  simp only [abs_mul, abs_of_pos hρ0] at h
  have hu0 : 0 ≤ (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hρ0.le (abs_nonneg _)) _
  have hut : (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ)) ≤ t := by
    refine Real.rpow_le_rpow_of_nonpos (abs_pos.2 hcos) ?_ (by norm_num)
    nlinarith [abs_nonneg (Real.cos θ)]
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hs2 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have e1 : (ρ * Real.sin θ) ^ 2 ≤ ρ ^ 2 := by nlinarith
  have e2 : max C 0 * (ρ * |Real.sin θ|) * (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ)) ≤
      max C 0 * ρ * t := by
    have h3 : |Real.sin θ| * (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ)) ≤ 1 * t :=
      mul_le_mul hs1 hut hu0 zero_le_one
    calc max C 0 * (ρ * |Real.sin θ|) * (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ))
        = (max C 0 * ρ) * (|Real.sin θ| * (ρ * |Real.cos θ|) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (max C 0 * ρ) * (1 * t) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hρ0.le)
      _ = max C 0 * ρ * t := by ring
  have key : 0 ≤ ρ * (Real.sin θ * v + (ρ + max C 0 * t)) := by nlinarith
  have := nonneg_of_mul_nonneg_right key hρ0
  linarith

/-- The set of zeros of `cos` is countable. -/
theorem fourier_countable_cos_eq_zero : {θ : ℝ | Real.cos θ = 0}.Countable :=
  (countable_range fun k : ℤ => (2 * k + 1) * Real.pi / 2).mono fun θ hθ => by
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hθ
    exact ⟨k, hk.symm⟩

/-- Integrated form of the lower bound on the circle `|z| = ρ ≥ 1`:
`|∫ sin(nθ) Im R| ≤ n (∫ sin θ Im R + 4πρ + 2 max C 0 ∫ |cos θ| ^ (-1/2))`. -/
theorem fourier_abs_integral_sin_mul_im_le {a C : ℝ} (ha : 0 ≤ a) {R : ℂ → ℂ}
    (hR : ContinuousOn R {z : ℂ | a < ‖z‖})
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z))
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - C * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im)
    {ρ : ℝ} (hρ : a < ρ) (hρ1 : 1 ≤ ρ) (n : ℕ) :
    |∫ θ in 0..2 * Real.pi, Real.sin (n * θ) * (R (circleMap 0 ρ θ)).im| ≤
      n * ((∫ θ in 0..2 * Real.pi, Real.sin θ * (R (circleMap 0 ρ θ)).im) +
        4 * Real.pi * ρ + 2 * max C 0 * ∫ θ in 0..2 * Real.pi, |Real.cos θ| ^ (-(1 / 2 : ℝ))) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hv : Continuous fun θ => (R (circleMap 0 ρ θ)).im :=
    continuous_im.comp (fourier_continuous_comp_circleMap ha hR hρ)
  have hK := fourier_intervalIntegrable_abs_cos_rpow
  have hsv : Continuous fun θ => Real.sin θ * (R (circleMap 0 ρ θ)).im :=
    Real.continuous_sin.mul hv
  have hsnv : Continuous fun θ => Real.sin (n * θ) * (R (circleMap 0 ρ θ)).im :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hv
  have hg : IntervalIntegrable (fun θ => Real.sin θ * (R (circleMap 0 ρ θ)).im +
      (2 * ρ + 2 * max C 0 * |Real.cos θ| ^ (-(1 / 2 : ℝ)))) volume 0 (2 * Real.pi) :=
    (hsv.intervalIntegrable _ _).add (intervalIntegrable_const.add (hK.const_mul _))
  have s1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := 0)
    (b := 2 * Real.pi) (f := fun θ => Real.sin (n * θ) * (R (circleMap 0 ρ θ)).im) h2pi
  have s2 : ∫ θ in 0..2 * Real.pi, |Real.sin (n * θ) * (R (circleMap 0 ρ θ)).im| ≤
      ∫ θ in 0..2 * Real.pi, (n : ℝ) * |Real.sin θ * (R (circleMap 0 ρ θ)).im| := by
    refine intervalIntegral.integral_mono_on h2pi (hsnv.abs.intervalIntegrable _ _)
      ((continuous_const.mul hsv.abs).intervalIntegrable _ _) fun θ _ => ?_
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fourier_abs_sin_nat_mul_le n θ) (abs_nonneg _)
  have s3 : ∫ θ in 0..2 * Real.pi, |Real.sin θ * (R (circleMap 0 ρ θ)).im| ≤
      ∫ θ in 0..2 * Real.pi, (Real.sin θ * (R (circleMap 0 ρ θ)).im +
        (2 * ρ + 2 * max C 0 * |Real.cos θ| ^ (-(1 / 2 : ℝ)))) := by
    refine intervalIntegral.integral_mono_ae_restrict h2pi (hsv.abs.intervalIntegrable _ _) hg ?_
    refine ae_restrict_of_ae ((fourier_countable_cos_eq_zero.ae_notMem volume).mono ?_)
    intro θ hθ
    exact fourier_abs_sin_mul_im_le ha h1 h2 hlow hρ hρ1 hθ
  have s4 : ∫ θ in 0..2 * Real.pi, (Real.sin θ * (R (circleMap 0 ρ θ)).im +
        (2 * ρ + 2 * max C 0 * |Real.cos θ| ^ (-(1 / 2 : ℝ)))) =
      (∫ θ in 0..2 * Real.pi, Real.sin θ * (R (circleMap 0 ρ θ)).im) + 4 * Real.pi * ρ +
        2 * max C 0 * ∫ θ in 0..2 * Real.pi, |Real.cos θ| ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_add (hsv.intervalIntegrable _ _)
      (intervalIntegrable_const.add (hK.const_mul _)),
      intervalIntegral.integral_add intervalIntegrable_const (hK.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_const_mul] at s2
  calc _ ≤ _ := s1
    _ ≤ _ := s2
    _ ≤ _ := mul_le_mul_of_nonneg_left (s3.trans s4.le) (Nat.cast_nonneg n)

/-- If `0 ≤ x` and `ρ ^ 2 * x ≤ ρ * M` for every `ρ ≥ max ρ₀ 1`, then `x = 0`. -/
theorem fourier_eq_zero_of_sq_mul_le {x M ρ₀ : ℝ} (hx : 0 ≤ x)
    (h : ∀ ρ : ℝ, ρ₀ ≤ ρ → 1 ≤ ρ → ρ ^ 2 * x ≤ ρ * M) : x = 0 := by
  by_contra hne
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  set ρ := max (max ρ₀ 1) ((|M| + 1) / x)
  have hρ1 : 1 ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρ0 : ρ₀ ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hρM : (|M| + 1) / x ≤ ρ := le_max_right _ _
  have hρpos : 0 < ρ := by linarith
  have h1 := h ρ hρ0 hρ1
  have h2 : ρ * x ≤ M := by
    have h3 : ρ * (ρ * x) ≤ ρ * M := by nlinarith
    exact le_of_mul_le_mul_left h3 hρpos
  have h3 : |M| + 1 ≤ ρ * x := by rwa [div_le_iff₀ hxpos] at hρM
  linarith [le_abs_self M]

/-- Vanishing of the Laurent coefficients `D_n`, `n ≥ 2`, of a phase-type map. Let `R` be
holomorphic in `|z| > a`, with `R(conj z) = conj R(z)`, `R(-conj z) = -conj R(z)` and
`Im R(z) ≥ -Im z - C (Re z) ^ (-1/2)` in the open first quadrant outside the disc. Then
`∮_{|z| = r} R(z) / z^(n+1) dz = 0` for every `r > a` and `n ≥ 2`.

The proof compares `ρ^n D_n - ρ^(-n) D_(-n)`, which is (a multiple of)
`∫₀^{2π} sin(nθ) R(ρe^{iθ}) dθ`, with `n ∫ |sin θ| |Im R(ρe^{iθ})| dθ = O(ρ)`, using
`|sin nθ| ≤ n |sin θ|` and the one-sided bound on `Im R`, then lets `ρ → ∞`. -/
theorem circleIntegral_inv_pow_mul_eq_zero_of_im_ge {a C : ℝ} {R : ℂ → ℂ} (ha : 0 < a)
    (hR : DifferentiableOn ℂ R {z : ℂ | a < ‖z‖})
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z))
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - C * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im)
    {r : ℝ} (hr : a < r) {n : ℕ} (hn : 2 ≤ n) :
    ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * R z = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ha0 : 0 ≤ a := ha.le
  have hRc : ContinuousOn R {z : ℂ | a < ‖z‖} := hR.continuousOn
  have hdinv : ∀ j : ℕ, DifferentiableOn ℂ (fun z : ℂ => (z ^ j)⁻¹ * R z)
      {z : ℂ | a < ‖z‖} := fun j =>
    ((differentiableOn_pow j).inv fun z hz => pow_ne_zero _ (norm_pos_iff.1 (ha.trans hz))).mul hR
  have hdpow : ∀ j : ℕ, DifferentiableOn ℂ (fun z : ℂ => z ^ j * R z) {z : ℂ | a < ‖z‖} :=
    fun j => (differentiableOn_pow j).mul hR
  set K := ∫ θ in 0..2 * Real.pi, |Real.cos θ| ^ (-(1 / 2 : ℝ))
  have hK0 : 0 ≤ K := intervalIntegral.integral_nonneg (by positivity)
    fun θ _ => Real.rpow_nonneg (abs_nonneg _) _
  set F := ∮ z in C(0, r), (z ^ (k + 1 + 1))⁻¹ * R z
  set G := ∮ z in C(0, r), z ^ k * R z
  set F1 := ∮ z in C(0, r), (z ^ (0 + 1 + 1))⁻¹ * R z
  set G0 := ∮ z in C(0, r), z ^ 0 * R z
  set C' := max C 0
  set M := ‖G‖ + ((k + 1 : ℕ) : ℝ) * (‖F1‖ + ‖G0‖ + 8 * Real.pi + 4 * C' * K) with hM
  suffices hFn : ‖F‖ = 0 from norm_eq_zero.1 hFn
  refine fourier_eq_zero_of_sq_mul_le (ρ₀ := r) (M := M) (norm_nonneg _) fun ρ hρr hρ1 => ?_
  have hρ : a < ρ := hr.trans_le hρr
  have hρ0 : 0 < ρ := ha.trans hρ
  have eF : (∮ z in C(0, ρ), (z ^ (k + 1 + 1))⁻¹ * R z) = F :=
    fourier_circleIntegral_eq_of_radius ha0 (hdinv _) hρ hr
  have eG : (∮ z in C(0, ρ), z ^ k * R z) = G :=
    fourier_circleIntegral_eq_of_radius ha0 (hdpow _) hρ hr
  have eF1 : (∮ z in C(0, ρ), (z ^ (0 + 1 + 1))⁻¹ * R z) = F1 :=
    fourier_circleIntegral_eq_of_radius ha0 (hdinv _) hρ hr
  have eG0 : (∮ z in C(0, ρ), z ^ 0 * R z) = G0 :=
    fourier_circleIntegral_eq_of_radius ha0 (hdpow _) hρ hr
  have hid := fourier_sine_identity ha0 hRc hρ k
  have hid1 := fourier_sine_identity ha0 hRc hρ 0
  rw [eF, eG] at hid
  rw [eF1, eG0] at hid1
  have hc := fourier_continuous_comp_circleMap ha0 hRc hρ
  set W := ∫ θ in 0..2 * Real.pi,
    (Real.sin (((k + 1 : ℕ) : ℝ) * θ) : ℂ) * R (circleMap 0 ρ θ)
  set W1 := ∫ θ in 0..2 * Real.pi,
    (Real.sin (((0 + 1 : ℕ) : ℝ) * θ) : ℂ) * R (circleMap 0 ρ θ) with hW1
  set S1 := ∫ θ in 0..2 * Real.pi, Real.sin θ * (R (circleMap 0 ρ θ)).im with hS1
  have hWre : W.re = 0 :=
    (fourier_re_integral_sin_mul hc _).trans (fourier_integral_sin_mul_re_eq_zero ha0 h1 hρ _)
  have hWim : W.im = ∫ θ in 0..2 * Real.pi,
      Real.sin (((k + 1 : ℕ) : ℝ) * θ) * (R (circleMap 0 ρ θ)).im :=
    fourier_im_integral_sin_mul hc _
  have hW1im : W1.im = S1 := by
    rw [hW1, fourier_im_integral_sin_mul hc]
    simp [hS1]
  have hbound := fourier_abs_integral_sin_mul_im_le ha0 hRc h1 h2 hlow hρ hρ1 (k + 1)
  have hWn : ‖W‖ ≤ ((k + 1 : ℕ) : ℝ) * (S1 + 4 * Real.pi * ρ + 2 * C' * K) :=
    calc ‖W‖ ≤ |W.re| + |W.im| := Complex.norm_le_abs_re_add_abs_im W
      _ = |W.im| := by rw [hWre, abs_zero, zero_add]
      _ ≤ _ := by rw [hWim]; exact hbound
  have hρinv : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
  have hS1le : S1 ≤ (ρ * ‖F1‖ + ‖G0‖) / 2 := by
    have hW1e : W1 = ((ρ : ℂ) ^ (0 + 1) * F1 - ((ρ : ℂ) ^ (0 + 1))⁻¹ * G0) / 2 := by
      rw [hid1]; ring
    have hnorm : ‖(ρ : ℂ) ^ (0 + 1) * F1 - ((ρ : ℂ) ^ (0 + 1))⁻¹ * G0‖ ≤
        ρ * ‖F1‖ + ‖G0‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_inv, zero_add, pow_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]
      nlinarith [norm_nonneg G0]
    calc S1 = W1.im := hW1im.symm
      _ ≤ ‖W1‖ := Complex.im_le_norm W1
      _ = ‖(ρ : ℂ) ^ (0 + 1) * F1 - ((ρ : ℂ) ^ (0 + 1))⁻¹ * G0‖ / 2 := by
        rw [hW1e, norm_div]; norm_num
      _ ≤ _ := by linarith
  have hFW : ρ ^ (k + 1) * ‖F‖ ≤ 2 * ‖W‖ + ‖G‖ := by
    have e : (ρ : ℂ) ^ (k + 1) * F = 2 * W + ((ρ : ℂ) ^ (k + 1))⁻¹ * G := by
      rw [← hid]; ring
    have hn1 : ‖(ρ : ℂ) ^ (k + 1) * F‖ = ρ ^ (k + 1) * ‖F‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
    have hn2 : ‖((ρ : ℂ) ^ (k + 1))⁻¹ * G‖ ≤ ‖G‖ := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
      have : (ρ ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ1)
      nlinarith [norm_nonneg G]
    calc ρ ^ (k + 1) * ‖F‖ = ‖2 * W + ((ρ : ℂ) ^ (k + 1))⁻¹ * G‖ := by rw [← hn1, e]
      _ ≤ ‖2 * W‖ + ‖((ρ : ℂ) ^ (k + 1))⁻¹ * G‖ := norm_add_le _ _
      _ ≤ 2 * ‖W‖ + ‖G‖ := by
        have h2W : ‖(2 : ℂ) * W‖ = 2 * ‖W‖ := by rw [norm_mul]; norm_num
        rw [h2W]; linarith
  have hρ2 : ρ ^ 2 ≤ ρ ^ (k + 1) := pow_le_pow_right₀ hρ1 (by omega)
  have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have a1 : ‖G0‖ ≤ ρ * ‖G0‖ := le_mul_of_one_le_left (norm_nonneg _) hρ1
  have a2 : 4 * C' * K ≤ ρ * (4 * C' * K) := le_mul_of_one_le_left (by positivity) hρ1
  have a3 : ‖G‖ ≤ ρ * ‖G‖ := le_mul_of_one_le_left (norm_nonneg _) hρ1
  have a4 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hk1
  have a5 := mul_le_mul_of_nonneg_left (hS1le) hk1
  calc ρ ^ 2 * ‖F‖ ≤ ρ ^ (k + 1) * ‖F‖ := mul_le_mul_of_nonneg_right hρ2 (norm_nonneg _)
    _ ≤ 2 * ‖W‖ + ‖G‖ := hFW
    _ ≤ ρ * M := by rw [hM]; nlinarith

end PWExtremals.PhaseSplittingAux
