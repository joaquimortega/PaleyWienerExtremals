/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PeriodicMap
public import PWExtremals.Proofs.LocalCauchy
public import PWExtremals.Proofs.ImageDomain
public import PWExtremals.Proofs.BoundarySurjectivity

/-!
# Boundary values of `Υ_p` (Lemma 6.2, (6.4); plans P16–P19 of `PeriodicMap`)

Proofs of `PeriodicBoundaryArcStatement` (P16), `PeriodicBoundaryFrontierStatement` (P17),
`PeriodicMapsToStatement` (P18), `PeriodicBoundaryCorrespondenceStatement` (P20) and, given
Lemma 3.7, `PeriodicImageStatement`.

* **Boundary values of `H_p`.** By periodicity, for `z = u + iy ∈ ℍ`,
  `H_p(z) = iπ f(u) + π ∫_{-1/2}^{1/2} (f(u + s) - f(u)) cot(π(s - iy)) ds` with
  `f = |sin π ·|^p` (`periodicH_eq_boundaryForm`). The right side (`boundaryForm`) is continuous
  on all of `ℂ` by dominated convergence (`f` is Hölder of order `min(p,1)` and
  `|cot(π(s - iy))| ≤ 1/(2|s|)` uniformly in `y`), so `H_p` extends continuously to the real
  axis, with `Im H_p(x + i0) = π f(x)`.
* **The arcs (6.4).** On `(n, n + 1)` the limit of `Υ_p` is `log sin θ + i(-pnπ - θ)` with
  `θ = arg H_p(x + i0)`; `θ` is strictly increasing (mean value theorem on horizontal lines,
  with uniform bounds from compactness).
* **Endpoints.** `θ(0⁺) = π/2 (1 - min(1,p))` from the local expansions of `H_p` at `0`
  (the analogue of Lemma 3.2, through the window decomposition of `LocalCauchy`); the other
  endpoints follow by periodicity and the reflection `H_p(-x + i0) = -conj H_p(x + i0)`.
* **`Υ_p(ℍ) ⊆ Σ_p`.** No boundary value of `Υ_p` at a real point is a value of `Υ_p` on `ℍ`
  (open mapping theorem and injectivity); the frontier of `Σ_p` lies in the closure of the arcs.
* **Boundary correspondence.** `Im Υ_p(z) + pπ Re z` is bounded and `Re Υ_p → +∞` at `i∞`, so
  `Υ_p(z_k) → w` forces `z_k` bounded; limit points in `ℍ` are excluded as above, and real limit
  points `a ≠ x` by the monotonicity of `Im Υ_p` on horizontal lines and of `θ_p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace PeriodicBoundaryAux

open PeriodicMapAux

/-! ### Elementary estimates -/

/-- Hölder bound for `t ↦ t^p` on `[0, 1]`: `|a^p - b^p| ≤ max(p,1) |a - b|^{min(p,1)}`. -/
theorem abs_rpow_sub_rpow_le {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) : |a ^ p - b ^ p| ≤ max p 1 * |a - b| ^ min p 1 := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb hb1 ha ha1 (le_of_not_ge hba)
  have hmono : b ^ p ≤ a ^ p := Real.rpow_le_rpow hb hba hp.le
  rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hba)]
  rcases le_total p 1 with hp1 | hp1
  · rw [min_eq_left hp1, max_eq_right hp1, one_mul]
    have h := Real.rpow_add_le_add_rpow hb (sub_nonneg.2 hba) hp.le hp1
    rw [add_sub_cancel] at h
    linarith
  · rw [min_eq_right hp1, max_eq_left hp1, Real.rpow_one]
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have : b = 0 := le_antisymm hba hb
      subst this
      simp
    · have hs : -1 ≤ b / a - 1 := by
        have : 0 ≤ b / a := div_nonneg hb ha0.le
        linarith
      have hB := one_add_mul_self_le_rpow_one_add hs hp1
      rw [add_sub_cancel, Real.div_rpow hb ha0.le] at hB
      have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha0 p
      have hale : a ^ p ≤ a := by
        calc a ^ p ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hp1
          _ = a := Real.rpow_one a
      rw [le_div_iff₀ hap] at hB
      have h1 : 0 ≤ 1 - b / a := by
        rw [sub_nonneg, div_le_one ha0]; exact hba
      have key : a ^ p - b ^ p ≤ p * (1 - b / a) * a ^ p := by nlinarith
      calc a ^ p - b ^ p ≤ p * (1 - b / a) * a ^ p := key
        _ ≤ p * (1 - b / a) * a := by gcongr
        _ = p * (a - b) := by field_simp

/-- `‖sin (ξ + iη)‖² = sin² ξ + sinh² η`. -/
theorem norm_sin_sq (ξ η : ℝ) :
    ‖Complex.sin ((ξ : ℂ) + η * I)‖ ^ 2 = Real.sin ξ ^ 2 + Real.sinh η ^ 2 := by
  have hs : Complex.sin ((ξ : ℂ) + η * I) =
      ((Real.sin ξ * Real.cosh η : ℝ) : ℂ) + ((Real.cos ξ * Real.sinh η : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [hs, Complex.sq_norm, Complex.normSq_add_mul_I]
  have := Real.cosh_sq η
  have := Real.sin_sq_add_cos_sq ξ
  nlinarith

/-- `‖cos (ξ + iη)‖² = cos² ξ + sinh² η`. -/
theorem norm_cos_sq (ξ η : ℝ) :
    ‖Complex.cos ((ξ : ℂ) + η * I)‖ ^ 2 = Real.cos ξ ^ 2 + Real.sinh η ^ 2 := by
  have hc : Complex.cos ((ξ : ℂ) + η * I) =
      ((Real.cos ξ * Real.cosh η : ℝ) : ℂ) + ((-(Real.sin ξ * Real.sinh η) : ℝ) : ℂ) * I := by
    rw [Complex.cos_add_mul_I]; push_cast; ring
  rw [hc, Complex.sq_norm, Complex.normSq_add_mul_I]
  have := Real.cosh_sq η
  have := Real.sin_sq_add_cos_sq ξ
  nlinarith

/-- `‖cot (ξ + iη)‖ ≤ 1 / |sin ξ|`, uniformly in `η`. -/
theorem norm_cot_le {ξ η : ℝ} (h : Real.sin ξ ≠ 0) :
    ‖Complex.cot ((ξ : ℂ) + η * I)‖ ≤ 1 / |Real.sin ξ| := by
  have hns := norm_sin_sq ξ η
  have hnc := norm_cos_sq ξ η
  have hpos : 0 < |Real.sin ξ| := abs_pos.2 h
  have hsn : 0 < ‖Complex.sin ((ξ : ℂ) + η * I)‖ := by
    have : 0 < ‖Complex.sin ((ξ : ℂ) + η * I)‖ ^ 2 := by
      rw [hns]; positivity
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using this)
  rw [Complex.cot_eq_cos_div_sin, norm_div, div_le_div_iff₀ hsn hpos, one_mul]
  have key : (‖Complex.cos ((ξ : ℂ) + η * I)‖ * |Real.sin ξ|) ^ 2 ≤
      ‖Complex.sin ((ξ : ℂ) + η * I)‖ ^ 2 := by
    rw [mul_pow, hnc, hns, sq_abs]
    have h1 := Real.sin_sq_add_cos_sq ξ
    have h2 : Real.sin ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos ξ)]
    nlinarith [h2, sq_nonneg (Real.sinh η), sq_nonneg (Real.cos ξ), sq_nonneg (Real.sin ξ)]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 key

/-- Jordan's inequality in the form `2 |s| ≤ |sin (π s)|` for `|s| ≤ 1/2`. -/
theorem two_mul_abs_le_abs_sin {s : ℝ} (hs : |s| ≤ 1 / 2) :
    2 * |s| ≤ |Real.sin (Real.pi * s)| := by
  have hπ := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi * |s|) (by positivity) (by nlinarith [abs_nonneg s])
  have he : |Real.sin (Real.pi * s)| = |Real.sin (Real.pi * |s|)| := by
    rcases abs_choice s with h | h <;> rw [h]
    simp [Real.sin_neg, abs_neg]
  rw [he, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [abs_nonneg s]))]
  calc 2 * |s| = 2 / Real.pi * (Real.pi * |s|) := by field_simp
    _ ≤ _ := h

/-- `π (s - iy) = πs + (-πy) i`. -/
theorem pi_mul_kernel_eq (s y : ℝ) :
    (Real.pi : ℂ) * ((s : ℂ) - y * I) = ((Real.pi * s : ℝ) : ℂ) + ((-(Real.pi * y)) : ℝ) * I := by
  push_cast; ring

/-- The kernel bound `‖cot (π (s - i y))‖ ≤ 1 / (2 |s|)` for `0 < |s| ≤ 1/2`. -/
theorem norm_cot_kernel_le {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 2) (y : ℝ) :
    ‖Complex.cot (Real.pi * ((s : ℂ) - y * I))‖ ≤ 1 / (2 * |s|) := by
  have h2 := two_mul_abs_le_abs_sin hs
  have hpos : 0 < 2 * |s| := by positivity
  have hsin : Real.sin (Real.pi * s) ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at h2; linarith
  rw [pi_mul_kernel_eq]
  exact (norm_cot_le hsin).trans (one_div_le_one_div_of_le hpos h2)

/-- `sin (π (s - i y)) ≠ 0` for `0 < |s| ≤ 1/2`. -/
theorem sin_kernel_ne_zero {s : ℝ} (hs0 : s ≠ 0) (hs : |s| ≤ 1 / 2) (y : ℝ) :
    Complex.sin (Real.pi * ((s : ℂ) - y * I)) ≠ 0 := by
  have h2 := two_mul_abs_le_abs_sin hs
  have hsin : Real.sin (Real.pi * s) ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at h2
    have : 0 < |s| := abs_pos.2 hs0
    linarith
  rw [pi_mul_kernel_eq]
  intro h
  have := norm_sin_sq (Real.pi * s) (-(Real.pi * y))
  rw [h, norm_zero] at this
  have : 0 < Real.sin (Real.pi * s) ^ 2 := by positivity
  nlinarith [sq_nonneg (Real.sinh (-(Real.pi * y)))]

/-- Hölder bound for the density `f = |sin π ·|^p`. -/
theorem abs_periodicDensity_sub_le {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    |periodicDensity p a - periodicDensity p b| ≤
      max p 1 * Real.pi ^ min p 1 * |a - b| ^ min p 1 := by
  have hm : 0 < min p 1 := lt_min hp one_pos
  have h1 := abs_rpow_sub_rpow_le hp (abs_nonneg (Real.sin (Real.pi * a)))
    (Real.abs_sin_le_one _) (abs_nonneg (Real.sin (Real.pi * b))) (Real.abs_sin_le_one _)
  have h2 : |(|Real.sin (Real.pi * a)| - |Real.sin (Real.pi * b)|)| ≤ Real.pi * |a - b| := by
    calc _ ≤ |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ |Real.pi * a - Real.pi * b| := Real.abs_sin_sub_sin_le _ _
      _ = Real.pi * |a - b| := by rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have h3 : |(|Real.sin (Real.pi * a)| - |Real.sin (Real.pi * b)|)| ^ min p 1 ≤
      Real.pi ^ min p 1 * |a - b| ^ min p 1 := by
    rw [← Real.mul_rpow Real.pi_pos.le (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) h2 hm.le
  unfold periodicDensity
  calc _ ≤ max p 1 * |(|Real.sin (Real.pi * a)| - |Real.sin (Real.pi * b)|)| ^ min p 1 := h1
    _ ≤ max p 1 * (Real.pi ^ min p 1 * |a - b| ^ min p 1) := by gcongr
    _ = _ := by ring

/-! ### The centred form of `H_p` and its continuity -/

/-- The integrand `(f(u + s) - f(u)) cot(π(s - iy))` of the centred form, `z = u + iy`. -/
def centredIntegrand (p : ℝ) (z : ℂ) (s : ℝ) : ℂ :=
  ((periodicDensity p (z.re + s) - periodicDensity p z.re : ℝ) : ℂ) *
    Complex.cot (Real.pi * ((s : ℂ) - z.im * I))

/-- The centred form
`K_p(z) = iπ f(u) + π ∫_{-1/2}^{1/2} (f(u + s) - f(u)) cot(π(s - iy)) ds`, `z = u + iy`. It
equals `H_p` on `ℍ` and is continuous on `ℂ`; on `ℝ` it gives the boundary values of `H_p`. -/
def boundaryForm (p : ℝ) (z : ℂ) : ℂ :=
  I * Real.pi * (periodicDensity p z.re : ℂ) +
    Real.pi * ∫ s in (-(1 / 2) : ℝ)..(1 / 2), centredIntegrand p z s

/-- `cot (w + π) = cot w`. -/
theorem cot_add_pi (w : ℂ) : Complex.cot (w + Real.pi) = Complex.cot w := by
  rw [← cot_sub_pi (w + Real.pi), add_sub_cancel_right]

/-- The uncentred periodic integrand `(f(t) - f(u)) cot(π(t - z))`, `u = Re z`. -/
def shiftIntegrand (p : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((periodicDensity p t - periodicDensity p z.re : ℝ) : ℂ) *
    Complex.cot (Real.pi * ((t : ℂ) - z))

/-- The uncentred integrand is `1`-periodic. -/
theorem shiftIntegrand_periodic (p : ℝ) (z : ℂ) : Function.Periodic (shiftIntegrand p z) 1 := by
  intro t
  have h1 : periodicDensity p (t + 1) = periodicDensity p t := by
    simpa using periodicDensity_add_int p t 1
  have h2 : (Real.pi : ℂ) * (((t + 1 : ℝ) : ℂ) - z) = Real.pi * ((t : ℂ) - z) + Real.pi := by
    push_cast; ring
  unfold shiftIntegrand
  rw [h1, h2, cot_add_pi]

/-- Recentring: `shiftIntegrand p z (u + s) = centredIntegrand p z s`. -/
theorem shiftIntegrand_add (p : ℝ) (z : ℂ) (s : ℝ) :
    shiftIntegrand p z (z.re + s) = centredIntegrand p z s := by
  have h : (((z.re + s : ℝ) : ℂ) - z) = (s : ℂ) - z.im * I := by
    apply Complex.ext <;> simp
  unfold shiftIntegrand centredIntegrand
  rw [h]

/-- `H_p = K_p` on `ℍ` (periodization, `∫₀¹ cot(π(t - z)) dt = i`, recentring). -/
theorem periodicH_eq_boundaryForm {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z = boundaryForm p z := by
  have hc := continuous_cot_pi_mul_sub hz
  have hsin := continuous_ofReal.comp (continuous_sin_rpow hp)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
      Complex.cot (Real.pi * ((t : ℂ) - z))) volume 0 1 := (hsin.mul hc).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (periodicDensity p z.re : ℂ) *
      Complex.cot (Real.pi * ((t : ℂ) - z))) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable 0 1
  have hcongr : (∫ t in (0 : ℝ)..1, shiftIntegrand p z t) = ∫ t in (0 : ℝ)..1,
      (((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * ((t : ℂ) - z)) -
        (periodicDensity p z.re : ℂ) * Complex.cot (Real.pi * ((t : ℂ) - z))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [shiftIntegrand]
    rw [periodicDensity_of_mem_Icc p ht]
    push_cast
    ring
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_cot_pi_mul_sub hz] at hcongr
  have hshift : (∫ t in (0 : ℝ)..1, shiftIntegrand p z t) =
      ∫ s in (-(1 / 2) : ℝ)..(1 / 2), centredIntegrand p z s := by
    simp_rw [← shiftIntegrand_add]
    rw [intervalIntegral.integral_comp_add_left]
    have := (shiftIntegrand_periodic p z).intervalIntegral_add_eq 0 (z.re + -(1 / 2))
    rw [zero_add] at this
    rw [this]
    congr 1
    ring
  rw [periodicH_eq_periodization hp hz, boundaryForm, ← hshift, hcongr]
  ring

/-- Domination of the centred integrand by `C |s|^{min(p,1) - 1}`, uniformly in `z`. -/
theorem norm_centredIntegrand_le {p : ℝ} (hp : 0 < p) (z : ℂ) {s : ℝ} (hs0 : s ≠ 0)
    (hs : |s| ≤ 1 / 2) :
    ‖centredIntegrand p z s‖ ≤ max p 1 * Real.pi ^ min p 1 / 2 * |s| ^ (min p 1 - 1) := by
  have hpos : 0 < |s| := abs_pos.2 hs0
  have hd := abs_periodicDensity_sub_le hp (z.re + s) z.re
  rw [add_sub_cancel_left] at hd
  have hk := norm_cot_kernel_le hs0 hs z.im
  unfold centredIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_sub_one hpos.ne']
  calc _ ≤ max p 1 * Real.pi ^ min p 1 * |s| ^ min p 1 * (1 / (2 * |s|)) := by
        gcongr
    _ = _ := by field_simp

/-- The centred integrand is measurable in `s`. -/
theorem aestronglyMeasurable_centredIntegrand {p : ℝ} (hp : 0 < p) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (centredIntegrand p z) μ := by
  have hf := continuous_periodicDensity hp
  unfold centredIntegrand
  simp_rw [Complex.cot_eq_cos_div_sin]
  refine Measurable.aestronglyMeasurable ?_
  refine (continuous_ofReal.comp ((hf.comp (continuous_const.add continuous_id)).sub
    continuous_const)).measurable.mul ?_
  have hc : Continuous fun s : ℝ ↦ (Real.pi : ℂ) * ((s : ℂ) - z.im * I) := by fun_prop
  exact (Complex.continuous_cos.comp hc).measurable.div (Complex.continuous_sin.comp hc).measurable

/-- For fixed `0 < |s| ≤ 1/2` the centred integrand is continuous in `z ∈ ℂ`. -/
theorem continuous_centredIntegrand {p : ℝ} (hp : 0 < p) {s : ℝ} (hs0 : s ≠ 0)
    (hs : |s| ≤ 1 / 2) : Continuous fun z : ℂ ↦ centredIntegrand p z s := by
  have hf := continuous_periodicDensity hp
  unfold centredIntegrand
  simp_rw [Complex.cot_eq_cos_div_sin]
  have hc : Continuous fun z : ℂ ↦ (Real.pi : ℂ) * ((s : ℂ) - z.im * I) := by fun_prop
  refine (continuous_ofReal.comp ((hf.comp (continuous_re.add continuous_const)).sub
    (hf.comp continuous_re))).mul ?_
  exact (Complex.continuous_cos.comp hc).div (Complex.continuous_sin.comp hc)
    fun z ↦ sin_kernel_ne_zero hs0 hs z.im

/-- The integral of the centred form is continuous on `ℂ` (dominated convergence). -/
theorem continuous_integral_centredIntegrand {p : ℝ} (hp : 0 < p) :
    Continuous fun z : ℂ ↦ ∫ s in (-(1 / 2) : ℝ)..(1 / 2), centredIntegrand p z s := by
  have hm : 0 < min p 1 := lt_min hp one_pos
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun s ↦ max p 1 * Real.pi ^ min p 1 / 2 * |s| ^ (min p 1 - 1))
    (fun z ↦ aestronglyMeasurable_centredIntegrand hp z _) (fun z ↦ ?_) ?_ ?_
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
    rw [uIoc_of_le (by norm_num)] at hs
    exact norm_centredIntegrand_le hp z hs0 (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
  · exact (intervalIntegrable_abs_rpow_of_neg_one_lt (by linarith) _ _).const_mul _
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
    rw [uIoc_of_le (by norm_num)] at hs
    exact continuous_centredIntegrand hp hs0 (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)

/-- `K_p` is continuous on `ℂ`. -/
theorem continuous_boundaryForm {p : ℝ} (hp : 0 < p) : Continuous (boundaryForm p) := by
  unfold boundaryForm
  have hf := continuous_periodicDensity hp
  exact (continuous_const.mul (continuous_ofReal.comp (hf.comp continuous_re))).add
    (continuous_const.mul (continuous_integral_centredIntegrand hp))

/-- `H_p(z) → K_p(x)` as `z → x` in `ℍ`, for every real `x`. -/
theorem tendsto_periodicH {p : ℝ} (hp : 0 < p) (x : ℝ) :
    Tendsto (periodicH p) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryForm p x)) := by
  refine ((continuous_boundaryForm hp).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (periodicH_eq_boundaryForm hp hz).symm

/-! ### The boundary function on `ℝ` -/

/-- The real part of `K_p` on `ℝ`: `R(x) = ∫_{-1/2}^{1/2} (f(x + s) - f(x)) cot(π s) ds`. -/
def boundaryRe (p x : ℝ) : ℝ :=
  ∫ s in (-(1 / 2) : ℝ)..(1 / 2),
    (periodicDensity p (x + s) - periodicDensity p x) * Real.cot (Real.pi * s)

/-- On `ℝ`, `K_p(x) = π R(x) + i π f(x)`. -/
theorem boundaryForm_ofReal (p x : ℝ) :
    boundaryForm p x = ((Real.pi * boundaryRe p x : ℝ) : ℂ) +
      ((Real.pi * periodicDensity p x : ℝ) : ℂ) * I := by
  have h : ∀ s : ℝ, centredIntegrand p x s = (((periodicDensity p (x + s) -
      periodicDensity p x) * Real.cot (Real.pi * s) : ℝ) : ℂ) := by
    intro s
    simp only [centredIntegrand, ofReal_re, ofReal_im, ofReal_zero, zero_mul, sub_zero]
    push_cast
    rfl
  unfold boundaryForm
  simp_rw [h]
  rw [intervalIntegral.integral_ofReal, ofReal_re]
  unfold boundaryRe
  push_cast
  ring

/-- `Re K_p(x) = π R(x)` on `ℝ`. -/
theorem re_boundaryForm_ofReal (p x : ℝ) : (boundaryForm p x).re = Real.pi * boundaryRe p x := by
  rw [boundaryForm_ofReal]; simp

/-- `Im K_p(x) = π |sin π x|^p` on `ℝ` (the boundary values `Im H_p(x + i0) = π f(x)`). -/
theorem im_boundaryForm_ofReal (p x : ℝ) :
    (boundaryForm p x).im = Real.pi * periodicDensity p x := by
  rw [boundaryForm_ofReal]; simp

/-- `R` is `1`-periodic in the integer translates. -/
theorem boundaryRe_add_int (p x : ℝ) (n : ℤ) : boundaryRe p (x + n) = boundaryRe p x := by
  unfold boundaryRe
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show x + n + s = x + s + n by ring, periodicDensity_add_int, periodicDensity_add_int]

/-- `R` is odd. -/
theorem boundaryRe_neg (p x : ℝ) : boundaryRe p (-x) = -boundaryRe p x := by
  unfold boundaryRe
  rw [← intervalIntegral.integral_neg]
  have h := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    (fun s ↦ (periodicDensity p (-x + s) - periodicDensity p (-x)) * Real.cot (Real.pi * s))
  simp only [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show -x + -s = -(x + s) by ring, periodicDensity_neg, periodicDensity_neg, mul_neg,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
  ring

/-- `K_p` is `1`-periodic on `ℝ`. -/
theorem boundaryForm_add_int (p x : ℝ) (n : ℤ) :
    boundaryForm p ((x + n : ℝ) : ℂ) = boundaryForm p x := by
  rw [boundaryForm_ofReal, boundaryForm_ofReal, boundaryRe_add_int, periodicDensity_add_int]

/-- Reflection on `ℝ`: `K_p(-x) = -conj K_p(x)`. -/
theorem boundaryForm_neg (p x : ℝ) :
    boundaryForm p ((-x : ℝ) : ℂ) = -(starRingEnd ℂ (boundaryForm p x)) := by
  rw [boundaryForm_ofReal, boundaryForm_ofReal, boundaryRe_neg, periodicDensity_neg]
  apply Complex.ext <;> simp

/-- `K_p(0) = 0` (the boundary value of `H_p` at the integers vanishes). -/
theorem boundaryForm_zero {p : ℝ} (hp : 0 < p) : boundaryForm p 0 = 0 := by
  have h := boundaryRe_neg p 0
  rw [neg_zero] at h
  have h0 : boundaryRe p 0 = 0 := by linarith
  have := boundaryForm_ofReal p 0
  rw [h0, periodicDensity_zero hp.ne'] at this
  simpa using this

/-- For non-integer `x`, `sin (π x) ≠ 0`. -/
theorem sin_pi_ne_zero_of_not_int {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) : Real.sin (Real.pi * x) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  exact hx n (by
    have := Real.pi_pos
    field_simp at hn
    linarith)

/-- For non-integer `x`, `Im K_p(x) > 0`. -/
theorem im_boundaryForm_pos {p : ℝ} {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    0 < (boundaryForm p x).im := by
  rw [im_boundaryForm_ofReal]
  exact mul_pos Real.pi_pos (Real.rpow_pos_of_pos (abs_pos.2 (sin_pi_ne_zero_of_not_int hx)) p)

/-! ### The branch `logSinPi` on the real axis -/

/-- `logSinPi (z + n) = logSinPi z - n π i` for every integer `n`. -/
theorem logSinPi_add_int (z : ℂ) (n : ℤ) : logSinPi (z + n) = logSinPi z - n * Real.pi * I := by
  have h : Complex.exp (2 * Real.pi * I * (z + n)) = Complex.exp (2 * Real.pi * I * z) := by
    rw [show 2 * Real.pi * I * (z + n) = 2 * Real.pi * I * z + n * (2 * Real.pi * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [logSinPi, h]
  ring

/-- A real number in `(n, n + 1)` is not an integer. -/
theorem ne_int_of_mem_Ioo {n : ℤ} {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) (m : ℤ) :
    x ≠ m := by
  rintro rfl
  have h1 : n < m := by exact_mod_cast hx.1
  have h2 : m < n + 1 := by exact_mod_cast hx.2
  omega

/-- For non-integer real `x`, `Re (1 - e^{2π i x}) > 0`. -/
theorem re_one_sub_exp_ofReal_pos {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    0 < (1 - Complex.exp (2 * Real.pi * I * x)).re := by
  have h : (Complex.exp (2 * Real.pi * I * x)).re = Real.cos (2 * Real.pi * x) := by
    rw [show (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  rw [sub_re, one_re, h, sub_pos]
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
  have h2 : ((n : ℝ) - x) * (2 * Real.pi) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hx n (by linarith)
  · linarith [Real.pi_pos]

/-- `exp (logSinPi z) = sin (π z)` whenever `1 - e^{2π i z} ≠ 0`. -/
theorem exp_logSinPi_of_ne {z : ℂ} (hne : 1 - Complex.exp (2 * Real.pi * I * z) ≠ 0) :
    Complex.exp (logSinPi z) = Complex.sin (Real.pi * z) := by
  set A := Complex.exp (I * Real.pi * z) with hA
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (Real.log 2) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log two_pos]
    norm_num
  have hI : Complex.exp (I * Real.pi / 2) = I := by
    rw [show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  have hq : Complex.exp (2 * Real.pi * I * z) = A ^ 2 := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hm : Complex.exp (-(Real.pi * z) * I) = A⁻¹ := by
    rw [hA, ← Complex.exp_neg]
    congr 1
    ring
  have hp : Complex.exp (Real.pi * z * I) = A := by
    rw [hA]
    congr 1
    ring
  unfold logSinPi
  rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_sub, Complex.exp_sub, h2, hI, ← hA, hq,
    Complex.sin.eq_1, hm, hp]
  field_simp

/-- `logSinPi` is continuous at every non-integer real point. -/
theorem continuousAt_logSinPi {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) : ContinuousAt logSinPi (x : ℂ) := by
  have hslit : 1 - Complex.exp (2 * Real.pi * I * x) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inl (re_one_sub_exp_ofReal_pos hx))
  have hc : ContinuousAt (fun z : ℂ ↦ 1 - Complex.exp (2 * Real.pi * I * z)) (x : ℂ) := by
    fun_prop
  have hl : ContinuousAt (fun z : ℂ ↦ I * Real.pi / 2 - Real.log 2 - I * Real.pi * z) (x : ℂ) := by
    fun_prop
  exact hl.add (hc.clog hslit)

/-- On `(0, 1)`, `logSinPi x = log sin (π x)` (a real number). -/
theorem logSinPi_ofReal_of_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logSinPi x = (Real.log (Real.sin (Real.pi * x)) : ℂ) := by
  have hnot : ∀ m : ℤ, x ≠ m := ne_int_of_mem_Ioo (n := 0) (by simpa using hx)
  have hre := re_one_sub_exp_ofReal_pos hnot
  have hne : 1 - Complex.exp (2 * Real.pi * I * x) ≠ 0 :=
    slitPlane_ne_zero (mem_slitPlane_iff.2 (Or.inl hre))
  have harg := (Complex.abs_arg_lt_pi_div_two_iff
    (z := 1 - Complex.exp (2 * Real.pi * I * x))).2 (Or.inl hre)
  rw [abs_lt] at harg
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_mul_pos hx
  have him : (logSinPi x).im =
      Real.pi / 2 - Real.pi * x + Complex.arg (1 - Complex.exp (2 * Real.pi * I * x)) := by
    simp only [logSinPi, add_im, sub_im, Complex.log_im, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, div_ofNat_im]
    simp
  rw [← Complex.log_exp (x := logSinPi x)
    (by rw [him]; nlinarith [hx.2, Real.pi_pos]) (by rw [him]; nlinarith [hx.1, Real.pi_pos]),
    exp_logSinPi_of_ne hne, ← ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_log hsin.le]

/-- On `(n, n + 1)`, `logSinPi x = log |sin (π x)| - n π i`. -/
theorem logSinPi_ofReal {n : ℤ} {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) :
    logSinPi x = (Real.log |Real.sin (Real.pi * x)| : ℂ) - n * Real.pi * I := by
  have hx' : x - n ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := logSinPi_add_int ((x - n : ℝ) : ℂ) n
  rw [show ((x - n : ℝ) : ℂ) + n = x by push_cast; ring, logSinPi_ofReal_of_mem hx'] at h
  rw [h]
  have habs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * (x - n)) := by
    rw [show Real.pi * x = Real.pi * (x - n) + n * Real.pi by ring, Real.sin_add_int_mul_pi,
      abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos (sin_pi_mul_pos hx')]
  rw [habs]

/-! ### The limit of `Υ_p` on `ℝ \ ℤ` -/

/-- The boundary argument `θ_p(x) = arg H_p(x + i0) = arg K_p(x)`. -/
def boundaryArgP (p x : ℝ) : ℝ := Complex.arg (boundaryForm p x)

/-- `K_p(x)` lies in the slit plane for non-integer `x`. -/
theorem boundaryForm_mem_slitPlane {p : ℝ} {x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    boundaryForm p x ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (im_boundaryForm_pos hx).ne')

/-- The limit of `Υ_p` at a non-integer real point:
`Υ_p(z) → log π + p logSinPi x - log K_p(x)`. -/
theorem tendsto_upsilon {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {x : ℝ}
    (hx : ∀ n : ℤ, x ≠ n) :
    Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 ((Real.log Real.pi : ℂ) + p * logSinPi x - Complex.log (boundaryForm p x))) := by
  have h1 : Tendsto (fun z ↦ Complex.log (periodicH p z)) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (Complex.log (boundaryForm p x))) :=
    ((continuousAt_clog (boundaryForm_mem_slitPlane hx)).tendsto).comp (tendsto_periodicH hp x)
  have h2 : Tendsto logSinPi (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (logSinPi x)) :=
    (continuousAt_logSinPi hx).tendsto.mono_left nhdsWithin_le_nhds
  have h3 := (tendsto_const_nhds (x := (Real.log Real.pi : ℂ))).add (h2.const_mul (p : ℂ))
  refine (h3.sub h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [upsilonEqOn p hp Υ hΥ hz]
  rfl

/-- The value of the limit on `(n, n + 1)`: `log sin θ + i(-pnπ - θ)` with `θ = θ_p(x)`. -/
theorem limit_eq_arc {p : ℝ} {n : ℤ} {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) :
    (Real.log Real.pi : ℂ) + p * logSinPi x - Complex.log (boundaryForm p x) =
      (Real.log (Real.sin (boundaryArgP p x)) : ℂ) +
        ((-(p * n * Real.pi) - boundaryArgP p x : ℝ) : ℂ) * I := by
  have hnot := ne_int_of_mem_Ioo hx
  set K := boundaryForm p x with hKdef
  have hKim : 0 < K.im := im_boundaryForm_pos hnot
  have hK0 : K ≠ 0 := fun h ↦ by rw [h, zero_im] at hKim; exact lt_irrefl _ hKim
  have hKn : 0 < ‖K‖ := norm_pos_iff.2 hK0
  have hsθ : Real.sin (boundaryArgP p x) = K.im / ‖K‖ := Complex.sin_arg K
  have hsθpos : 0 < Real.sin (boundaryArgP p x) := by rw [hsθ]; exact div_pos hKim hKn
  have hsin : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 (sin_pi_ne_zero_of_not_int hnot)
  have hKim' : K.im = Real.pi * |Real.sin (Real.pi * x)| ^ p := by
    rw [hKdef, im_boundaryForm_ofReal]; rfl
  have hnorm : ‖K‖ = Real.pi * |Real.sin (Real.pi * x)| ^ p / Real.sin (boundaryArgP p x) := by
    rw [hsθ, ← hKim']; field_simp
  have hlog : Real.log ‖K‖ = Real.log Real.pi + p * Real.log |Real.sin (Real.pi * x)| -
      Real.log (Real.sin (boundaryArgP p x)) := by
    rw [hnorm, Real.log_div (by positivity) hsθpos.ne', Real.log_mul Real.pi_pos.ne'
      (by positivity), Real.log_rpow hsin]
  rw [logSinPi_ofReal hx]
  apply Complex.ext
  · simp only [add_re, sub_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, Complex.log_re]
    rw [hlog]
    simp
  · simp only [add_im, sub_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im,
      Complex.log_im, intCast_re, intCast_im]
    simp only [boundaryArgP, ← hKdef]
    ring

/-! ### Strict monotonicity of `θ_p` -/

/-- `x + iy → x` in `ℍ` as `y → 0⁺`. -/
theorem tendsto_vertical (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[upperHalfPlane] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun y : ℝ ↦ (x : ℂ) + y * I := by fun_prop
    simpa using this.tendsto 0
  · change 0 < ((x : ℂ) + y * I).im
    simpa using (show (0 : ℝ) < y from hy)

/-- `Im K_p > 0` on `ℍ ∪ (ℝ \ ℤ)`. -/
theorem im_boundaryForm_pos' {p : ℝ} (hp : 0 < p) {x y : ℝ} (hy : 0 ≤ y)
    (hx : ∀ n : ℤ, x ≠ n) : 0 < (boundaryForm p ((x : ℂ) + y * I)).im := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    simpa using im_boundaryForm_pos (p := p) hx
  · have hz : (x : ℂ) + y * I ∈ upperHalfPlane := by
      change 0 < ((x : ℂ) + y * I).im
      simpa using h0
    rw [← periodicH_eq_boundaryForm hp hz]
    exact im_periodicH_pos hp hz

/-- Uniform bounds `m ≤ Im K_p ≤ ‖K_p‖ ≤ M` on a compact rectangle `[a, b] × [0, 1]` avoiding the
integers (compactness and continuity of `K_p`). -/
theorem exists_bounds_rect {p : ℝ} (hp : 0 < p) {a b : ℝ} (hab : a ≤ b)
    (hint : ∀ x ∈ Icc a b, ∀ n : ℤ, x ≠ n) :
    ∃ m > 0, ∃ M > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc (0 : ℝ) 1,
      m ≤ (boundaryForm p ((x : ℂ) + y * I)).im ∧ ‖boundaryForm p ((x : ℂ) + y * I)‖ ≤ M := by
  have hS : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc a b ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(a, 0), ⟨left_mem_Icc.2 hab, left_mem_Icc.2 zero_le_one⟩⟩
  have hg : Continuous fun q : ℝ × ℝ ↦ boundaryForm p ((q.1 : ℂ) + q.2 * I) :=
    (continuous_boundaryForm hp).comp (by fun_prop)
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hne (continuous_im.comp hg).continuousOn
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have hm : 0 < (boundaryForm p ((q₀.1 : ℂ) + q₀.2 * I)).im :=
    im_boundaryForm_pos' hp hq₀.2.1 (hint _ hq₀.1)
  refine ⟨_, hm, max M 1, by positivity, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · exact isMinOn_iff.1 hmin (x, y) ⟨hx, hy⟩
  · exact (hM (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)

/-- The derivative of `x ↦ Im Υ_p(x + iy)` is `Im (p ℓ_p / H_p(x + iy))`. -/
theorem hasDerivAt_im_upsilon {p : ℝ} {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {y : ℝ}
    (hy : 0 < y) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Υ (x + y * I)).im)
      ((p : ℂ) * ellP p / periodicH p (x + y * I)).im x := by
  have hmem : (x + y * I : ℂ) ∈ upperHalfPlane := by
    change 0 < ((x : ℂ) + y * I).im
    simpa using hy
  have h1 : HasDerivAt (fun w : ℂ ↦ -I * Υ (w + y * I))
      (-I * (p * ellP p / periodicH p (x + y * I))) (x : ℂ) := by
    have := (hΥ.hasDerivAt _ hmem).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const ((y : ℂ) * I))
    simpa using this.const_mul (-I)
  have h2 := h1.real_of_complex
  convert h2 using 1
  · ext x
    simp
  · simp

/-- `θ_p = arg H_p(· + i0)` is strictly increasing on `(n, n + 1)`. -/
theorem boundaryArgP_strictMonoOn {p : ℝ} (hp : 0 < p) (n : ℤ) :
    StrictMonoOn (boundaryArgP p) (Ioo (n : ℝ) (n + 1)) := by
  intro a ha b hb hab
  have hΥ := upsilonExists p hp
  have hint : ∀ x ∈ Icc a b, ∀ m : ℤ, x ≠ m := fun x hx ↦
    ne_int_of_mem_Ioo ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  obtain ⟨m, hm, M, hM, hb'⟩ := exists_bounds_rect hp hab.le hint
  set c : ℝ := p * ellP p * m / M ^ 2 with hc
  have hcpos : 0 < c := by have := ellP_pos hp; positivity
  -- the derivative bound on `[a, b] × (0, 1]`
  have hder : ∀ x ∈ Icc a b, ∀ y ∈ Ioc (0 : ℝ) 1,
      ((p : ℂ) * ellP p / periodicH p (x + y * I)).im ≤ -c := by
    intro x hx y hy
    have hz : (x + y * I : ℂ) ∈ upperHalfPlane := by
      change 0 < ((x : ℂ) + y * I).im
      simpa using hy.1
    obtain ⟨h1, h2⟩ := hb' x hx y ⟨hy.1.le, hy.2⟩
    rw [← periodicH_eq_boundaryForm hp hz] at h1 h2
    set w := periodicH p (x + y * I)
    have hw : 0 < w.im := im_periodicH_pos hp hz
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.2 fun h ↦ by simp [h] at hw
    have hnorm : Complex.normSq w ≤ M ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hℓ : 0 < p * ellP p := mul_pos hp (ellP_pos hp)
    have heq : ((p : ℂ) * ellP p / w).im = -(p * ellP p * w.im / Complex.normSq w) := by
      rw [show ((p : ℂ) * ellP p) = ((p * ellP p : ℝ) : ℂ) by push_cast; ring, Complex.div_im]
      simp only [ofReal_im, zero_mul, zero_div, ofReal_re, zero_sub]
    rw [heq, neg_le_neg_iff, hc]
    calc p * ellP p * m / M ^ 2 ≤ p * ellP p * w.im / M ^ 2 := by gcongr
      _ ≤ p * ellP p * w.im / Complex.normSq w := by
          gcongr
  -- the mean value theorem on each horizontal segment
  have hseg : ∀ y ∈ Ioc (0 : ℝ) 1, (periodicUpsilon p (b + y * I)).im -
      (periodicUpsilon p (a + y * I)).im ≤ -c * (b - a) := by
    intro y hy
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope
      (fun x : ℝ ↦ (periodicUpsilon p (x + y * I)).im)
      (fun x : ℝ ↦ ((p : ℂ) * ellP p / periodicH p (x + y * I)).im) hab
      (fun x _ ↦ (hasDerivAt_im_upsilon hΥ hy.1 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hasDerivAt_im_upsilon hΥ hy.1 x)
    have hle := hder ξ ⟨hξ.1.le, hξ.2.le⟩ y hy
    rw [hξeq, div_le_iff₀ (sub_pos.2 hab)] at hle
    linarith
  -- pass to the limit `y → 0⁺`
  have hlim : ∀ x ∈ Ioo (n : ℝ) (n + 1), Tendsto (fun y : ℝ ↦ (periodicUpsilon p (x + y * I)).im)
      (𝓝[>] 0) (𝓝 (-(p * n * Real.pi) - boundaryArgP p x)) := by
    intro x hx
    have h := (continuous_im.tendsto _).comp ((tendsto_upsilon hp hΥ (ne_int_of_mem_Ioo hx)).comp
      (tendsto_vertical x))
    rw [limit_eq_arc hx, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h
    exact h
  have hev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (periodicUpsilon p ((b : ℂ) + (y : ℂ) * I)).im -
      (periodicUpsilon p ((a : ℂ) + (y : ℂ) * I)).im ≤ -c * (b - a) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    exact hseg y hy
  have hfin := le_of_tendsto ((hlim b hb).sub (hlim a ha)) hev
  nlinarith

/-! ### The local factor of `|sin π t|^p` at `0` -/

/-- `ψ = dslope (z ↦ sin (π z)) 0`, i.e. `ψ(z) = sin (π z) / z` and `ψ(0) = π`. -/
def sinSlope : ℂ → ℂ := dslope (fun z : ℂ ↦ Complex.sin (Real.pi * z)) 0

/-- `ψ` is entire. -/
theorem differentiable_sinSlope : Differentiable ℂ sinSlope := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ Complex.sin (Real.pi * z)) := by fun_prop
  exact differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hd.differentiableOn)

/-- The real function `t ↦ sin (π t) / t`, with value `π` at `0`. -/
def realSinSlope (t : ℝ) : ℝ := if t = 0 then Real.pi else Real.sin (Real.pi * t) / t

/-- `ψ` is real on `ℝ`. -/
theorem sinSlope_ofReal (t : ℝ) : sinSlope t = realSinSlope t := by
  unfold sinSlope realSinSlope
  split_ifs with ht
  · subst ht
    rw [ofReal_zero, dslope_same]
    have h : HasDerivAt (fun z : ℂ ↦ Complex.sin (Real.pi * z)) (Real.pi) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)).csin
      simpa using h1
    rw [h.deriv]
  · rw [dslope_of_ne _ (by exact_mod_cast ht : (t : ℂ) ≠ 0), slope_def_field]
    push_cast
    simp

/-- `|sin (π t)| = |t| |ψ(t)|`. -/
theorem abs_sin_eq_mul (t : ℝ) : |Real.sin (Real.pi * t)| = |t| * |realSinSlope t| := by
  unfold realSinSlope
  split_ifs with ht
  · subst ht
    simp
  · rw [abs_div, mul_div_cancel₀ _ (abs_pos.2 ht).ne']

/-- The holomorphic local factor at `0`: `|sin π t|^p = |t|^p c(t)` for real `t`, with `c`
holomorphic near `0` and `c(0) = π^p` (explicitly `c(z) = (ψ(z)²)^{p/2}`). -/
theorem exists_sin_factor (p : ℝ) : ∃ ρ > 0, ∃ c : ℂ → ℂ, DifferentiableOn ℂ c (Metric.ball 0 ρ) ∧
    (∀ t : ℝ, ((periodicDensity p t : ℝ) : ℂ) = ((|t| ^ p : ℝ) : ℂ) * c t) ∧
    c 0 = ((Real.pi ^ p : ℝ) : ℂ) := by
  have hψ0 : sinSlope 0 = Real.pi := by simpa [realSinSlope] using sinSlope_ofReal 0
  have hslit0 : sinSlope 0 ^ 2 ∈ slitPlane := by
    rw [hψ0, ← ofReal_pow, mem_slitPlane_iff, ofReal_re]
    left
    positivity
  have hcont : Continuous fun z : ℂ ↦ sinSlope z ^ 2 := differentiable_sinSlope.continuous.pow 2
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit0))
  refine ⟨ρ, hρ, fun z ↦ (sinSlope z ^ 2) ^ ((p : ℂ) / 2), ?_, ?_, ?_⟩
  · intro z hz
    exact (((differentiable_sinSlope z).pow 2).cpow_const (hball hz)).differentiableWithinAt
  · intro t
    beta_reduce
    rw [sinSlope_ofReal, ofReal_sq_cpow_half, periodicDensity, abs_sin_eq_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    push_cast
    ring
  · beta_reduce
    rw [hψ0, ofReal_sq_cpow_half, abs_of_pos Real.pi_pos]

/-! ### The window decomposition of `H_p` at `0` -/

/-- `|sin π x| ≤ 2π |x| / (1 + |x|)`. -/
theorem abs_sin_le_div (x : ℝ) :
    |Real.sin (Real.pi * x)| ≤ 2 * Real.pi * |x| / (1 + |x|) := by
  have hπ := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  have h1 : |Real.sin (Real.pi * x)| ≤ Real.pi * |x| := by
    calc _ ≤ |Real.pi * x| := Real.abs_sin_le_abs
      _ = Real.pi * |x| := by rw [abs_mul, abs_of_pos hπ]
  have h2 := Real.abs_sin_le_one (Real.pi * x)
  have h3 : 0 ≤ |Real.sin (Real.pi * x)| := abs_nonneg _
  rcases le_total |x| 1 with hx | hx
  · nlinarith [abs_nonneg x]
  · nlinarith [abs_nonneg x, Real.pi_gt_three]

/-- `‖G(x)/x‖ ≤ 3 dom(x)` for `G(x) = f(x)/(x - i)`. -/
theorem norm_div_sub_I_div_le {p : ℝ} (x : ℝ) :
    ‖(periodicDensity p x : ℂ) / ((x : ℂ) - I) / ((x : ℂ) - ((0 : ℝ) : ℂ))‖ ≤
      3 * periodicDominator p x := by
  have hI : I ∈ upperHalfPlane := show 0 < I.im by simp
  have hK : periodicHConst I = 3 := by
    simp [periodicHConst]
    norm_num
  have h1 := one_add_abs_le_norm_sub_mul hI x
  rw [hK] at h1
  rcases eq_or_ne x 0 with rfl | hx
  · simp [periodicDominator]
  rw [ofReal_zero, sub_zero, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (periodicDensity_nonneg p x), Real.norm_eq_abs, periodicDominator]
  rw [div_div]
  calc periodicDensity p x / (‖(x : ℂ) - I‖ * |x|) ≤
      periodicDensity p x / ((1 + |x|) / 3 * |x|) := by
        apply div_le_div_of_nonneg_left (periodicDensity_nonneg p x) (by positivity)
        gcongr
        linarith
    _ = 3 * (periodicDensity p x / (|x| * (1 + |x|))) := by field_simp

/-- `H_p(η) = H_p(i) + (η - i) ∫ G(x)/(x - η) dx` with `G(x) = f(x)/(x - i)`. -/
theorem periodicH_eq_sub_I {p : ℝ} (hp : 0 < p) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    periodicH p η = periodicH p I + (η - I) *
      ∫ x : ℝ, (periodicDensity p x : ℂ) / ((x : ℂ) - I) / ((x : ℂ) - η) := by
  have hI : I ∈ upperHalfPlane := show 0 < I.im by simp
  rw [periodicH_eq_integral p hη, periodicH_eq_integral p hI, ← integral_const_mul,
    ← sub_eq_iff_eq_add', ← integral_sub (integrable_periodicHIntegrand hp hη)
      (integrable_periodicHIntegrand hp hI)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h1 := ofReal_sub_ne_zero hη x
  have h2 := ofReal_sub_ne_zero hI x
  simp only [periodicHIntegrand]
  field_simp
  ring

/-- For `‖η‖ < 1/2`, `‖η - i‖ ≥ 1/2`. -/
theorem norm_sub_I_ge {η : ℂ} (hη : ‖η‖ < 1 / 2) : 1 / 2 ≤ ‖η - I‖ := by
  have := norm_sub_norm_le I η
  rw [norm_I, norm_sub_rev] at this
  linarith

/-- For `η ∈ ℍ` and real `x`, `‖x / (x - η)‖ ≤ 1 + ‖η‖ / Im η`. -/
theorem norm_ofReal_div_sub_le {η : ℂ} (hη : η ∈ upperHalfPlane) (x : ℝ) :
    ‖(x : ℂ) / ((x : ℂ) - η)‖ ≤ 1 + ‖η‖ / η.im := by
  have hy : 0 < η.im := hη
  have h1 : η.im ≤ ‖(x : ℂ) - η‖ := im_le_norm_ofReal_sub x η
  have hpos : 0 < ‖(x : ℂ) - η‖ := lt_of_lt_of_le hy h1
  have h2 : ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - η‖ + ‖η‖ := norm_le_norm_sub_add _ _
  rw [norm_div, div_le_iff₀ hpos]
  calc ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - η‖ + ‖η‖ := h2
    _ ≤ ‖(x : ℂ) - η‖ + ‖η‖ / η.im * ‖(x : ℂ) - η‖ := by
        gcongr
        rw [div_mul_eq_mul_div, le_div_iff₀ hy]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg η)
    _ = (1 + ‖η‖ / η.im) * ‖(x : ℂ) - η‖ := by ring

/-- The window decomposition of `H_p` at `0`: on `ℍ ∩ B(0, δ)`,
`H_p(η) = (η - i)(c(η) J_p(η) + R(η))` with `c` holomorphic at `0`, `-i c(0) = π^p` and `R`
Lipschitz (from `window_decomposition` applied to `G(x) = |sin π x|^p / (x - i)`). -/
theorem local_decomposition {p : ℝ} (hp : 0 < p) :
    ∃ r > 0, ∃ δ > 0, ∃ c : ℂ → ℂ, DifferentiableAt ℂ c 0 ∧ -I * c 0 = ((Real.pi ^ p : ℝ) : ℂ) ∧
      ∃ L : ℝ, ∃ R : ℂ → ℂ,
        (∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
          periodicH p η = (-I + η) * (c η * localJ p r η + R η)) ∧
        ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
          ∀ η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖R η' - R η‖ ≤ L * ‖η' - η‖ := by
  have hI : I ∈ upperHalfPlane := show 0 < I.im by simp
  obtain ⟨ρ, hρ, c, hc, hcid, hc0⟩ := exists_sin_factor p
  have hρ₁ : 0 < min ρ (1 / 2) := lt_min hρ (by norm_num)
  have hρ₁2 : min ρ (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hzI : ∀ z ∈ Metric.ball (0 : ℂ) (min ρ (1 / 2)), z - I ≠ 0 := by
    intro z hz h
    rw [sub_eq_zero] at h
    rw [Metric.mem_ball, dist_zero_right, h, norm_I] at hz
    linarith
  have hc' : DifferentiableOn ℂ (fun z ↦ c z / (z - I)) (Metric.ball 0 (min ρ (1 / 2))) :=
    (hc.mono (Metric.ball_subset_ball (min_le_left _ _))).div
      (differentiableOn_id.sub_const I) hzI
  have hGc : Continuous fun x : ℝ ↦ (periodicDensity p x : ℂ) / ((x : ℂ) - I) :=
    (continuous_ofReal.comp (continuous_periodicDensity hp)).div
      (continuous_ofReal.sub continuous_const) (ofReal_sub_ne_zero hI)
  have hG1 : Integrable fun x : ℝ ↦
      (periodicDensity p x : ℂ) / ((x : ℂ) - I) / ((x : ℂ) - ((0 : ℝ) : ℂ)) :=
    ((integrable_periodicDominator hp).const_mul 3).mono'
      (hGc.aestronglyMeasurable.div₀ (by fun_prop))
      (ae_of_all _ fun x ↦ norm_div_sub_I_div_le x)
  have hG2 : ∀ η ∈ upperHalfPlane, Integrable fun x : ℝ ↦
      (periodicDensity p x : ℂ) / ((x : ℂ) - I) / ((x : ℂ) - (((0 : ℝ) : ℂ) + η)) := by
    intro η hη
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) / ((x : ℂ) - η)) volume :=
      (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) / ((x : ℂ) - η)).aestronglyMeasurable
    refine (hG1.mul_bdd hm (ae_of_all _ fun x ↦ norm_ofReal_div_sub_le hη x)).congr
      (ae_of_all _ fun x ↦ ?_)
    have h1 := ofReal_sub_ne_zero hη x
    have h2 := ofReal_sub_ne_zero hI x
    simp only [ofReal_zero, sub_zero, zero_add]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [periodicDensity_zero hp.ne']
    · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      field_simp
  obtain ⟨δ, hδ, L, H₁, hid, hLip⟩ := window_decomposition (q := p) (r := min ρ (1 / 2) / 2)
    (ρ := min ρ (1 / 2)) (τ := 0) (F := fun x : ℝ ↦ (periodicDensity p x : ℂ) / ((x : ℂ) - I))
    (f := fun z ↦ c z / (z - I)) (by linarith) (half_pos hρ₁) (by linarith) hc'
    hGc.aestronglyMeasurable (fun t _ ↦ by rw [zero_add, hcid t]; ring) hG1 hG2
  refine ⟨min ρ (1 / 2) / 2, half_pos hρ₁, min δ (1 / 2), lt_min hδ (by norm_num),
    fun z ↦ c z / (z - I), (hc'.differentiableAt (Metric.ball_mem_nhds 0 hρ₁)), ?_,
    L + 4 * ‖periodicH p I‖, fun η ↦ H₁ η + periodicH p I / (η - I), ?_, ?_⟩
  · beta_reduce
    rw [hc0, zero_sub]
    field_simp
  · intro η hη
    have hηn : ‖η‖ < 1 / 2 := by
      have := hη.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.trans_le (min_le_right _ _)
    have hηI : η - I ≠ 0 := fun h ↦ by
      have := norm_sub_I_ge hηn
      rw [h, norm_zero] at this
      norm_num at this
    have h := hid η hη.1
    rw [ofReal_zero, zero_add] at h
    rw [periodicH_eq_sub_I hp hη.1, h]
    field_simp
    ring
  · intro η hη η' hη'
    have hn : ∀ ζ ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (min δ (1 / 2)), ‖ζ‖ < 1 / 2 := by
      intro ζ hζ
      have := hζ.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.trans_le (min_le_right _ _)
    have hsub : ∀ ζ ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (min δ (1 / 2)),
        ζ ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ := fun ζ hζ ↦
      ⟨hζ.1, Metric.ball_subset_ball (min_le_left _ _) hζ.2⟩
    have h1 := hLip η (hsub η hη) η' (hsub η' hη')
    have hg1 := norm_sub_I_ge (hn η hη)
    have hg2 := norm_sub_I_ge (hn η' hη')
    have hne1 : η - I ≠ 0 := norm_pos_iff.1 (by linarith)
    have hne2 : η' - I ≠ 0 := norm_pos_iff.1 (by linarith)
    have h2 : ‖periodicH p I / (η' - I) - periodicH p I / (η - I)‖ ≤
        4 * ‖periodicH p I‖ * ‖η' - η‖ := by
      have heq : periodicH p I / (η' - I) - periodicH p I / (η - I) =
          periodicH p I * (η - η') / ((η' - I) * (η - I)) := by
        field_simp
        ring
      rw [heq, norm_div, norm_mul, norm_mul, norm_sub_rev η η', div_le_iff₀ (by positivity)]
      have : 1 / 4 ≤ ‖η' - I‖ * ‖η - I‖ := by nlinarith
      calc ‖periodicH p I‖ * ‖η' - η‖ = 4 * ‖periodicH p I‖ * ‖η' - η‖ * (1 / 4) := by ring
        _ ≤ _ := by gcongr
    calc ‖H₁ η' + periodicH p I / (η' - I) - (H₁ η + periodicH p I / (η - I))‖
        = ‖(H₁ η' - H₁ η) + (periodicH p I / (η' - I) - periodicH p I / (η - I))‖ := by
          ring_nf
      _ ≤ ‖H₁ η' - H₁ η‖ + ‖periodicH p I / (η' - I) - periodicH p I / (η - I)‖ :=
          norm_add_le _ _
      _ ≤ L * ‖η' - η‖ + 4 * ‖periodicH p I‖ * ‖η' - η‖ := add_le_add h1 h2
      _ = (L + 4 * ‖periodicH p I‖) * ‖η' - η‖ := by ring

/-- `H_p(η) → 0` as `η → 0` in `ℍ` (`K_p(0) = 0`). -/
theorem tendsto_periodicH_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (periodicH p) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have h := tendsto_periodicH hp 0
  rw [ofReal_zero, boundaryForm_zero hp] at h
  exact h

/-- The local expansion of `H_p` at `0` from an expansion of the model integral `J_p`: if
`J_p → 0` and `J_p - M = O(η)` (for every window radius), then `H_p - π^p M = O(η)`. -/
theorem isBigO_periodicH_sub {p : ℝ} (hp : 0 < p) {Model : ℂ → ℂ}
    (hJ : ∀ r > 0, Tendsto (localJ p r) (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hJM : ∀ r > 0, (fun η ↦ localJ p r η - Model η) =O[𝓝[upperHalfPlane] 0] fun η ↦ η) :
    (fun η ↦ periodicH p η - ((Real.pi ^ p : ℝ) : ℂ) * Model η)
      =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
  obtain ⟨r, hr, δ, hδ, c, hc, hc0, L, R, hdec, hLip⟩ := local_decomposition hp
  have hU : upperHalfPlane ∩ Metric.ball (0 : ℂ) (min δ (1 / 2)) ∈ 𝓝[upperHalfPlane] 0 :=
    inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hδ (by norm_num))))
  have hsub : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (min δ (1 / 2)),
      η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ := fun η hη ↦
    ⟨hη.1, Metric.ball_subset_ball (min_le_left _ _) hη.2⟩
  -- `R → 0`
  have hR : Tendsto R (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℂ ↦ -I + η) (𝓝[upperHalfPlane] 0) (𝓝 (-I)) := by
      have : Continuous fun η : ℂ ↦ -I + η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 := ((tendsto_periodicH_zero hp).div h1 (neg_ne_zero.2 I_ne_zero)).sub
      ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (hJ r hr))
    rw [zero_div, mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hU] with η hη
    have hηn : ‖η‖ < 1 / 2 := by
      have := hη.2
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.trans_le (min_le_right _ _)
    have hne : -I + η ≠ 0 := by
      have := norm_sub_I_ge hηn
      intro h
      rw [show η - I = -I + η by ring, h, norm_zero] at this
      norm_num at this
    change periodicH p η / (-I + η) - c η * localJ p r η = R η
    rw [hdec η (hsub η hη)]
    field_simp
    ring
  have hRv : Tendsto (fun y : ℝ ↦ R (y * I)) (𝓝[>] 0) (𝓝 0) :=
    hR.comp tendsto_ofReal_mul_I_nhdsWithin
  have hRb : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖R η‖ ≤ L * ‖η‖ := fun η hη ↦ by
    simpa using norm_sub_le_of_lipschitz_of_tendsto hLip hRv hη
  have h := isBigO_of_decomposition (G := fun η ↦ (-I + η) * (c η * localJ p r η + R η))
    (τ := -I) hδ (fun _ _ ↦ rfl) hRb hc (hJ r hr) (hJM r hr)
  have hU' : upperHalfPlane ∩ Metric.ball (0 : ℂ) δ ∈ 𝓝[upperHalfPlane] 0 :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [hU'] with η hη
  rw [hdec η hη, hc0]

/-- (The analogue of (3.6) for `H_p`, `0 < p < 1`.)
`H_p(η) = π^p A i^{1-p} η^p + O(η)` as `η → 0` in `ℍ`. -/
theorem isBigO_periodicH_small {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (fun η ↦ periodicH p η - ((Real.pi ^ p : ℝ) : ℂ) *
      (localConstantA p * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))) =O[𝓝[upperHalfPlane] 0] fun η ↦ η :=
  isBigO_periodicH_sub hp (fun _ hr ↦ tendsto_localJ_small hp hp1 hr)
    (fun _ hr ↦ localJSmall (by linarith) hp1 hr)

/-- (The analogue of (3.7) for `H_1`.) `H_1(η) = 2π η log(1/η) + O(η)` as `η → 0` in `ℍ`. -/
theorem isBigO_periodicH_one :
    (fun η ↦ periodicH 1 η - ((Real.pi ^ (1 : ℝ) : ℝ) : ℂ) * (2 * η * Complex.log (1 / η)))
      =O[𝓝[upperHalfPlane] 0] fun η ↦ η :=
  isBigO_periodicH_sub one_pos (fun _ hr ↦ tendsto_localJ_one hr) (fun _ hr ↦ localJOne hr)

/-! ### From expansions in `ℍ` to the boundary argument -/

/-- Passage to the boundary: if `‖H_p(η) - M(η)‖ ≤ C ‖η‖` on `ℍ ∩ B(0, δ)` and `M` is continuous
at `x ∈ (0, δ)`, then `‖K_p(x) - M(x)‖ ≤ C x`. -/
theorem norm_boundaryForm_sub_le {p : ℝ} (hp : 0 < p) {M : ℂ → ℂ} {C δ x : ℝ}
    (hb : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖periodicH p η - M η‖ ≤ C * ‖η‖)
    (hx0 : 0 < x) (hxδ : x < δ) (hM : ContinuousAt M x) :
    ‖boundaryForm p x - M x‖ ≤ C * x := by
  have := nhdsWithin_upperHalfPlane_neBot x
  have h1 : Tendsto (fun η ↦ ‖periodicH p η - M η‖) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 ‖boundaryForm p x - M x‖) :=
    ((tendsto_periodicH hp x).sub (hM.tendsto.mono_left nhdsWithin_le_nhds)).norm
  have h2 : Tendsto (fun η : ℂ ↦ C * ‖η‖) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (C * x)) := by
    have hc : Continuous fun η : ℂ ↦ C * ‖η‖ := continuous_const.mul continuous_norm
    have := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
    simpa [Complex.norm_real, abs_of_pos hx0] using this
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  have hball : Metric.ball (0 : ℂ) δ ∈ 𝓝 (x : ℂ) :=
    Metric.isOpen_ball.mem_nhds (by simpa [abs_of_pos hx0] using hxδ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with η h1 h2
  exact hb η ⟨h1, h2⟩

/-- A bound `O(η)` near `0` in `ℍ` gives an explicit constant on some `ℍ ∩ B(0, δ)`. -/
theorem exists_bound_of_isBigO {F : ℂ → ℂ}
    (h : F =O[𝓝[upperHalfPlane] 0] fun η ↦ η) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖F η‖ ≤ C * ‖η‖ := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hC
  exact ⟨C, δ, hδ, fun η hη ↦ hsub ⟨hη.2, hη.1⟩⟩

/-- `arg` along a ratio: if `k(x) / (r(x) e^{iL}) → 1` with `r > 0` eventually and
`|L| < π/2`, then `arg k(x) → L`. -/
theorem tendsto_arg_of_ratio {k : ℝ → ℂ} {r : ℝ → ℝ} {L : ℝ} {l : Filter ℝ}
    (hL : |L| < Real.pi / 2) (hr : ∀ᶠ x in l, 0 < r x)
    (h : Tendsto (fun x ↦ k x / ((r x : ℂ) * Complex.exp (L * I))) l (𝓝 1)) :
    Tendsto (fun x ↦ Complex.arg (k x)) l (𝓝 L) := by
  have he0 : Complex.exp (L * I) ≠ 0 := Complex.exp_ne_zero _
  have hslit : Complex.exp (L * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hL).1], (abs_lt.1 hL).2⟩
  have harg : Complex.arg (Complex.exp (L * I)) = L := by
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [(abs_lt.1 hL).1,
      Real.pi_pos], by linarith [(abs_lt.1 hL).2, Real.pi_pos]⟩]
  have h1 : Tendsto (fun x ↦ Complex.exp (L * I) * (k x / ((r x : ℂ) * Complex.exp (L * I)))) l
      (𝓝 (Complex.exp (L * I))) := by
    simpa using h.const_mul (Complex.exp (L * I))
  have h2 := ((continuousAt_arg hslit).tendsto).comp h1
  rw [harg] at h2
  refine h2.congr' ?_
  filter_upwards [hr] with x hx
  have hr0 : (r x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have : k x = (r x : ℂ) * (Complex.exp (L * I) * (k x / ((r x : ℂ) * Complex.exp (L * I)))) := by
    field_simp
  simp only [Function.comp]
  rw [this, Complex.arg_real_mul _ hx]
  congr 2
  field_simp

/-- The ratio bound: if `‖k - r e^{iL}‖ ≤ B` with `r > 0`, then `‖k / (r e^{iL}) - 1‖ ≤ B / r`. -/
theorem norm_div_sub_one_le {k : ℂ} {r L B : ℝ} (hr : 0 < r)
    (h : ‖k - (r : ℂ) * Complex.exp (L * I)‖ ≤ B) :
    ‖k / ((r : ℂ) * Complex.exp (L * I)) - 1‖ ≤ B / r := by
  have hne : (r : ℂ) * Complex.exp (L * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
  have hn : ‖(r : ℂ) * Complex.exp (L * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  rw [div_sub_one hne, norm_div, hn]
  exact div_le_div_of_nonneg_right h hr.le

/-- The endpoint limit for `0 < p < 1`: `θ_p(0⁺) = π (1 - p) / 2`. -/
theorem tendsto_boundaryArgP_zero_small {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Tendsto (boundaryArgP p) (𝓝[>] 0) (𝓝 (Real.pi / 2 * (1 - p))) := by
  obtain ⟨C, δ, hδ, hb⟩ := exists_bound_of_isBigO (isBigO_periodicH_small hp hp1)
  have hA : 0 < localConstantA p := localConstantA_pos (by linarith) hp1
  have hπ := Real.pi_pos
  have hL : |Real.pi / 2 * (1 - p)| < Real.pi / 2 := by
    rw [abs_of_pos (by nlinarith)]
    nlinarith
  have hI : I ^ (1 - (p : ℂ)) = Complex.exp (((Real.pi / 2 * (1 - p) : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
    congr 1
    push_cast
    ring
  have hM : ∀ x : ℝ, 0 < x → ((Real.pi ^ p : ℝ) : ℂ) *
      (localConstantA p * I ^ (1 - (p : ℂ)) * (x : ℂ) ^ (p : ℂ)) =
      ((Real.pi ^ p * localConstantA p * x ^ p : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 2 * (1 - p) : ℝ) : ℂ) * I) := by
    intro x hx
    rw [hI, ← Complex.ofReal_cpow hx.le]
    push_cast
    ring
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt (fun η : ℂ ↦ ((Real.pi ^ p : ℝ) : ℂ) *
      (localConstantA p * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))) x := fun x hx ↦
    continuousAt_const.mul (continuousAt_const.mul
      (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hx)))
  refine tendsto_arg_of_ratio hL (r := fun x ↦ Real.pi ^ p * localConstantA p * x ^ p)
    (eventually_nhdsWithin_of_forall fun x hx ↦ by
      have : (0 : ℝ) < x := hx
      positivity) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ ↦ C / (Real.pi ^ p * localConstantA p) * x ^ (1 - p))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h
    simpa using (h.mono_left nhdsWithin_le_nhds).const_mul (C / (Real.pi ^ p * localConstantA p))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  have hr : 0 < Real.pi ^ p * localConstantA p * x ^ p := by
    have := hx.1
    positivity
  have h1 := norm_boundaryForm_sub_le hp hb hx.1 hx.2 (hcont x hx.1)
  rw [hM x hx.1] at h1
  refine (norm_div_sub_one_le hr h1).trans (le_of_eq ?_)
  rw [Real.rpow_sub hx.1, Real.rpow_one]
  field_simp

/-- The endpoint limit for `p = 1`: `θ_1(0⁺) = 0`. -/
theorem tendsto_boundaryArgP_zero_one : Tendsto (boundaryArgP 1) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, δ, hδ, hb⟩ := exists_bound_of_isBigO isBigO_periodicH_one
  have hπ := Real.pi_pos
  have hM : ∀ x : ℝ, 0 < x → ((Real.pi ^ (1 : ℝ) : ℝ) : ℂ) *
      (2 * (x : ℂ) * Complex.log (1 / (x : ℂ))) =
      ((2 * Real.pi * (x * Real.log (1 / x)) : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * I) := by
    intro x hx
    rw [ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity), Real.rpow_one]
    push_cast
    ring
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt (fun η : ℂ ↦ ((Real.pi ^ (1 : ℝ) : ℝ) : ℂ) *
      (2 * η * Complex.log (1 / η))) x := by
    intro x hx
    have h1 : ContinuousAt (fun η : ℂ ↦ 1 / η) (x : ℂ) :=
      continuousAt_const.div continuousAt_id (by exact_mod_cast hx.ne')
    have h2 : (1 / (x : ℂ)) ∈ slitPlane := by
      rw [show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.2 (by positivity)
    exact continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).mul (h1.clog h2))
  have hlog : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < Real.log (1 / x) := fun x hx ↦
    Real.log_pos (by rw [lt_one_div (by norm_num) hx.1]; simpa using hx.2)
  refine tendsto_arg_of_ratio (L := 0) (by simp [hπ])
    (r := fun x ↦ 2 * Real.pi * (x * Real.log (1 / x))) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
    have := hlog x hx
    have := hx.1
    positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ ↦ C / (2 * Real.pi) * (Real.log (1 / x))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 / x)) (𝓝[>] 0) atTop := by
      have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      refine this.congr fun x ↦ ?_
      simp [Real.log_inv]
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (C / (2 * Real.pi))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (zero_lt_one' ℝ))] with x hx
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hl := hlog x hx1
  have hr : 0 < 2 * Real.pi * (x * Real.log (1 / x)) := by
    have := hx.1
    positivity
  have h1 := norm_boundaryForm_sub_le one_pos hb hx.1 (hx.2.trans_le (min_le_left _ _))
    (hcont x hx.1)
  rw [hM x hx.1] at h1
  refine (norm_div_sub_one_le hr h1).trans (le_of_eq ?_)
  have := hx.1
  field_simp

/-! ### The case `p > 1` -/

/-- `f_p(x) / x² ≤ 2π dom_{p-1}(x)` for `p > 1`. -/
theorem abs_density_div_sq_le {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |periodicDensity p x / x / x| ≤ 2 * Real.pi * periodicDominator (p - 1) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [periodicDominator]
  have hsplit : periodicDensity p x = periodicDensity (p - 1) x * |Real.sin (Real.pi * x)| := by
    unfold periodicDensity
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
  have hxx : x * x = |x| * |x| := (abs_mul_abs_self x).symm
  have hs := abs_sin_le_div x
  have hf := periodicDensity_nonneg (p - 1) x
  rw [div_div, hxx, hsplit, periodicDominator, abs_of_nonneg (by positivity)]
  calc periodicDensity (p - 1) x * |Real.sin (Real.pi * x)| / (|x| * |x|) ≤
      periodicDensity (p - 1) x * (2 * Real.pi * |x| / (1 + |x|)) / (|x| * |x|) := by gcongr
    _ = 2 * Real.pi * (periodicDensity (p - 1) x / (|x| * (1 + |x|))) := by
        field_simp

/-- `H_p(η) = η Q(η)` with `Q(η) = ∫ (f(x)/x) / (x - η) dx` (the definition of `H_p`). -/
theorem periodicH_eq_mul_Q (p : ℝ) (η : ℂ) :
    periodicH p η = η *
      ∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - (((0 : ℝ) : ℂ) + η)) := by
  unfold periodicH
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [ofReal_zero, zero_add, periodicDensity, div_div]

/-- For `p > 1`, `Q(η) → Q₀ = ∫ f(x)/x² dx` as `η → 0` in `ℍ` (the analogue of (3.8),
through the window decomposition with exponent `p - 2`). -/
theorem tendsto_Q_large {p : ℝ} (hp : 1 < p) :
    Tendsto (fun η : ℂ ↦
        ∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - (((0 : ℝ) : ℂ) + η)))
      (𝓝[upperHalfPlane] 0)
      (𝓝 (∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - ((0 : ℝ) : ℂ)))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨ρ, hρ, c, hc, hcid, -⟩ := exists_sin_factor p
  have hFm : AEStronglyMeasurable (fun x : ℝ ↦ (periodicDensity p x : ℂ) / x) volume :=
    ((continuous_ofReal.comp (continuous_periodicDensity hp0)).measurable.div
      Complex.measurable_ofReal).aestronglyMeasurable
  have hF1 : Integrable fun x : ℝ ↦ (periodicDensity p x : ℂ) / x / ((x : ℂ) - ((0 : ℝ) : ℂ)) := by
    refine ((integrable_periodicDominator (by linarith : 0 < p - 1)).const_mul
      (2 * Real.pi)).mono' (hFm.div₀ (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [ofReal_zero, sub_zero, show ((periodicDensity p x : ℂ) / x / x) =
      ((periodicDensity p x / x / x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_density_div_sq_le hp x
  have hF2 : ∀ η ∈ upperHalfPlane, Integrable fun x : ℝ ↦
      (periodicDensity p x : ℂ) / x / ((x : ℂ) - (((0 : ℝ) : ℂ) + η)) := by
    intro η hη
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) / ((x : ℂ) - η)) volume :=
      (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) / ((x : ℂ) - η)).aestronglyMeasurable
    refine (hF1.mul_bdd hm (ae_of_all _ fun x ↦ norm_ofReal_div_sub_le hη x)).congr
      (ae_of_all _ fun x ↦ ?_)
    have h1 := ofReal_sub_ne_zero hη x
    simp only [ofReal_zero, sub_zero, zero_add]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      field_simp
  have hFloc : ∀ t : ℝ, |t| ≤ ρ / 2 →
      (periodicDensity p ((0 : ℝ) + t) : ℂ) / (((0 : ℝ) + t : ℝ) : ℂ) =
        ((|t| ^ (p - 2) : ℝ) : ℂ) * ((t : ℂ) * c t) := by
    intro t _
    rw [zero_add, hcid t]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
      have habs : |t| ^ p = |t| ^ (p - 2) * t ^ 2 := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.2 ht)]
        norm_num
      rw [habs]
      push_cast
      field_simp
  obtain ⟨δ, hδ, L, H, hid, hLip⟩ := window_decomposition (q := p - 2) (r := ρ / 2) (ρ := ρ)
    (τ := 0) (F := fun x : ℝ ↦ (periodicDensity p x : ℂ) / x) (f := fun z ↦ z * c z)
    (by linarith) (half_pos hρ) (by linarith) (differentiableOn_id.mul hc) hFm hFloc hF1 hF2
  have hQv := tendsto_integral_div_vertical hFm hF1
  have hI := tendsto_ofReal_mul_I_nhdsWithin
  have hcc : ContinuousAt c 0 := (hc.differentiableAt (Metric.ball_mem_nhds 0 hρ)).continuousAt
  have hcJ : Tendsto (fun η ↦ η * c η * localJ (p - 2) (ρ / 2) η) (𝓝[upperHalfPlane] 0)
      (𝓝 0) := by
    have h := (hcc.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_mul_localJ (q := p - 2) (by linarith) (half_pos hρ))
    rw [mul_zero] at h
    refine h.congr fun η ↦ ?_
    ring
  have hHv : Tendsto (fun y : ℝ ↦ H (y * I)) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - ((0 : ℝ) : ℂ)))) := by
    have h := hQv.sub (hcJ.comp hI)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hmem := ofReal_mul_I_mem_upperHalfPlane (show 0 < y from hy)
    simp only [Function.comp, hid _ hmem]
    ring
  have hH : Tendsto H (𝓝[upperHalfPlane] 0)
      (𝓝 (∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - ((0 : ℝ) : ℂ)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hU : upperHalfPlane ∩ Metric.ball (0 : ℂ) δ ∈ 𝓝[upperHalfPlane] 0 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
    have hb : Tendsto (fun η : ℂ ↦ L * ‖η‖) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero.mono_left nhdsWithin_le_nhds).const_mul L
    refine squeeze_zero' (Eventually.of_forall fun η ↦ norm_nonneg _) ?_ hb
    filter_upwards [hU] with η hη
    exact norm_sub_le_of_lipschitz_of_tendsto hLip hHv hη
  have h := hcJ.add hH
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [hid η hη]

/-- `Q₀ = ∫ f(x)/x² dx > 0` for `p > 1`. -/
theorem integral_density_div_sq_pos {p : ℝ} (hp : 1 < p) :
    0 < ∫ x : ℝ, periodicDensity p x / x / x := by
  have hp0 : 0 < p := by linarith
  have hfc := continuous_periodicDensity hp0
  have hint : Integrable fun x : ℝ ↦ periodicDensity p x / x / x :=
    ((integrable_periodicDominator (by linarith : 0 < p - 1)).const_mul (2 * Real.pi)).mono'
      ((hfc.measurable.div measurable_id).div measurable_id).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_density_div_sq_le hp x)
  have hnn : ∀ x, 0 ≤ periodicDensity p x / x / x := fun x ↦ by
    rw [div_div]
    exact div_nonneg (periodicDensity_nonneg p x) (mul_self_nonneg x)
  have hcont : ContinuousOn (fun x : ℝ ↦ periodicDensity p x / x / x) (uIcc (1 / 2) 1) := by
    rw [uIcc_of_le (by norm_num)]
    refine (hfc.continuousOn.div continuousOn_id fun x hx ↦ ?_).div continuousOn_id
      fun x hx ↦ ?_
    · exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
    · exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
  have hpos : 0 < ∫ x in (1 / 2 : ℝ)..1, periodicDensity p x / x / x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
      (fun x hx ↦ ?_) (by norm_num)
    have hx0 : 0 < x := by linarith [hx.1]
    have hs := sin_pi_mul_pos ⟨hx0, hx.2⟩
    have : 0 < periodicDensity p x := Real.rpow_pos_of_pos (abs_pos.2 hs.ne') p
    positivity
  rw [intervalIntegral.integral_of_le (by norm_num)] at hpos
  exact hpos.trans_le (setIntegral_le_integral hint (ae_of_all _ hnn))

/-- The endpoint limit for `p > 1`: `θ_p(0⁺) = 0`. -/
theorem tendsto_boundaryArgP_zero_large {p : ℝ} (hp : 1 < p) :
    Tendsto (boundaryArgP p) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hq₀ := integral_density_div_sq_pos hp
  have hQ₀ : (∫ x : ℝ, (periodicDensity p x : ℂ) / x / ((x : ℂ) - ((0 : ℝ) : ℂ))) =
      ((∫ x : ℝ, periodicDensity p x / x / x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    push_cast
    simp
  have hQ := tendsto_Q_large hp
  rw [hQ₀] at hQ
  set q₀ := ∫ x : ℝ, periodicDensity p x / x / x
  refine tendsto_arg_of_ratio (L := 0) (by simp [Real.pi_pos]) (r := fun x ↦ q₀ * x)
    (eventually_nhdsWithin_of_forall fun x hx ↦ mul_pos hq₀ hx) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := (Metric.tendsto_nhds.1 hQ) (ε * q₀ / 2) (by positivity)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hb : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
      ‖periodicH p η - (q₀ : ℂ) * η‖ ≤ ε * q₀ / 2 * ‖η‖ := by
    intro η hη
    have h1 := hsub ⟨hη.2, hη.1⟩
    simp only [mem_ofPred_eq, dist_eq_norm] at h1
    rw [periodicH_eq_mul_Q, show ∀ a b : ℂ, η * a - b * η = η * (a - b) from fun a b ↦ by ring,
      norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
  have h1 := norm_boundaryForm_sub_le hp0 hb hx.1 hx.2 (continuousAt_const.mul continuousAt_id)
  have h2 : ‖boundaryForm p x - ((q₀ * x : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * I)‖ ≤
      ε * q₀ / 2 * x := by
    simpa using h1
  have h3 := norm_div_sub_one_le (mul_pos hq₀ hx.1) h2
  rw [dist_eq_norm]
  calc _ ≤ ε * q₀ / 2 * x / (q₀ * x) := h3
    _ = ε / 2 := by have := hx.1; field_simp
    _ < ε := by linarith

/-- The endpoint limit `θ_p(0⁺) = π/2 (1 - min(1, p))`. -/
theorem tendsto_boundaryArgP_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (boundaryArgP p) (𝓝[>] 0) (𝓝 (Real.pi / 2 * (1 - min 1 p))) := by
  rcases lt_trichotomy p 1 with hp1 | rfl | hp1
  · rw [min_eq_right hp1.le]
    exact tendsto_boundaryArgP_zero_small hp hp1
  · simpa using tendsto_boundaryArgP_zero_one
  · rw [min_eq_left hp1.le, sub_self, mul_zero]
    exact tendsto_boundaryArgP_zero_large hp1

/-! ### All endpoints, by periodicity and reflection -/

/-- `θ_p` is `1`-periodic. -/
theorem boundaryArgP_add_int (p x : ℝ) (n : ℤ) : boundaryArgP p (x + n) = boundaryArgP p x := by
  unfold boundaryArgP
  rw [boundaryForm_add_int]

/-- Reflection: `θ_p(-x) = π - θ_p(x)` for non-integer `x`. -/
theorem boundaryArgP_neg {p x : ℝ} (hx : ∀ n : ℤ, x ≠ n) :
    boundaryArgP p (-x) = Real.pi - boundaryArgP p x := by
  unfold boundaryArgP
  rw [boundaryForm_neg]
  have him := im_boundaryForm_pos (p := p) hx
  have harg_ne : Complex.arg (boundaryForm p x) ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.2]
  have hconj_im : (starRingEnd ℂ (boundaryForm p x)).im < 0 := by
    rw [Complex.conj_im]
    linarith
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hconj_im, Complex.arg_conj]
  simp only [harg_ne, ↓reduceIte]
  ring

/-- The left endpoint limits `θ_p(n⁺) = π/2 (1 - min(1, p))`. -/
theorem tendsto_boundaryArgP_left {p : ℝ} (hp : 0 < p) (n : ℤ) :
    Tendsto (boundaryArgP p) (𝓝[>] (n : ℝ)) (𝓝 (Real.pi / 2 * (1 - min 1 p))) := by
  have hmap : Tendsto (fun x : ℝ ↦ x - n) (𝓝[>] (n : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun x : ℝ ↦ x - n := by fun_prop
      simpa using this.tendsto (n : ℝ)
    · exact sub_pos.2 hx
  refine ((tendsto_boundaryArgP_zero hp).comp hmap).congr fun x ↦ ?_
  simp only [Function.comp]
  rw [← boundaryArgP_add_int p (x - n) n, sub_add_cancel]

/-- The right endpoint limits `θ_p((n + 1)⁻) = π/2 (1 + min(1, p))`. -/
theorem tendsto_boundaryArgP_right {p : ℝ} (hp : 0 < p) (n : ℤ) :
    Tendsto (boundaryArgP p) (𝓝[<] ((n : ℝ) + 1)) (𝓝 (Real.pi / 2 * (1 + min 1 p))) := by
  have hmap : Tendsto (fun x : ℝ ↦ (n : ℝ) + 1 - x) (𝓝[<] ((n : ℝ) + 1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun x : ℝ ↦ (n : ℝ) + 1 - x := by fun_prop
      simpa using this.tendsto ((n : ℝ) + 1)
    · exact sub_pos.2 hx
  have h := ((tendsto_boundaryArgP_zero hp).comp hmap).const_sub Real.pi
  rw [show Real.pi - Real.pi / 2 * (1 - min 1 p) = Real.pi / 2 * (1 + min 1 p) by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (n : ℝ) < n + 1 by linarith)] with x hx
  simp only [Function.comp]
  have ht : ∀ m : ℤ, (n : ℝ) + 1 - x ≠ m :=
    ne_int_of_mem_Ioo (n := 0) ⟨by simp only [Int.cast_zero]; linarith [hx.2],
      by simp only [Int.cast_zero]; linarith [hx.1]⟩
  rw [← boundaryArgP_neg ht, show -((n : ℝ) + 1 - x) = x + ((-(n + 1) : ℤ) : ℝ) by push_cast; ring,
    boundaryArgP_add_int]

/-- The boundary limit on the arc: for `x ∈ (n, n + 1)`, `Υ_p(z) → arcPoint p n θ_p(x)`. -/
theorem tendsto_upsilon_arcPoint {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {n : ℤ} {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) :
    Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n (boundaryArgP p x))) := by
  have h := tendsto_upsilon hp hΥ (ne_int_of_mem_Ioo hx)
  rw [limit_eq_arc hx] at h
  convert h using 2
  unfold arcPoint
  congr 3
  ring

/-! ### `Υ_p(ℍ) ⊆ Σ_p` -/

/-- `Υ_p` is holomorphic on `ℍ`. -/
theorem differentiableOn_upsilon {p : ℝ} {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    DifferentiableOn ℂ Υ upperHalfPlane := fun z hz ↦
  (hΥ.hasDerivAt z hz).differentiableAt.differentiableWithinAt

/-- Open mapping: `Υ_p` maps every neighbourhood of `z₀ ∈ ℍ` onto a neighbourhood of `Υ_p(z₀)`
(it is holomorphic and injective, hence not locally constant). -/
theorem image_mem_nhds_upsilon {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlane) {s : Set ℂ} (hs : s ∈ 𝓝 z₀) :
    Υ '' s ∈ 𝓝 (Υ z₀) := by
  have hinj := injOn_of_isPeriodicPrimitive hp hΥ
  have han : AnalyticAt ℂ Υ z₀ :=
    (differentiableOn_upsilon hΥ).analyticAt (isOpen_upperHalfPlane.mem_nhds hz₀)
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    have hev : ∀ᶠ z in 𝓝[≠] z₀, Υ z = Υ z₀ ∧ z ∈ upperHalfPlane :=
      (hconst.and (isOpen_upperHalfPlane.mem_nhds hz₀)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (hev.and self_mem_nhdsWithin).exists
    exact hz3 (hinj hz2 hz₀ hz1)
  · exact hopen (image_mem_map hs)

/-- No boundary value of `Υ_p` at a real point is a value of `Υ_p` on `ℍ`. -/
theorem notMem_image_of_tendsto {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {x : ℝ} {w : ℂ} (hlim : Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)) :
    w ∉ Υ '' upperHalfPlane := by
  rintro ⟨z₀, hz₀, rfl⟩
  have hinj := injOn_of_isPeriodicPrimitive hp hΥ
  have hy : 0 < z₀.im := hz₀
  have himg := image_mem_nhds_upsilon hp hΥ hz₀ (Metric.ball_mem_nhds z₀ (half_pos hy))
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), Υ z ∈ Υ '' Metric.ball z₀ (z₀.im / 2) :=
    hlim himg
  have hev2 : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ Metric.ball (x : ℂ) (z₀.im / 2) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hy))
  have := nhdsWithin_upperHalfPlane_neBot x
  obtain ⟨z, ⟨⟨z', hz', hzz'⟩, hzb⟩, hzH⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have him1 : z.im < z₀.im / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have := (abs_im_le_norm (z - x)).trans_lt hzb
    simp only [sub_im, ofReal_im, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have him2 : z₀.im / 2 < z'.im := by
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    have := (abs_im_le_norm (z' - z₀)).trans_lt hz'
    rw [sub_im, abs_lt] at this
    linarith [this.1]
  have hz'H : z' ∈ upperHalfPlane := show 0 < z'.im by linarith
  have := hinj hz'H hzH hzz'
  rw [this] at him2
  linarith

/-- `θ_p` is continuous on `(n, n + 1)`. -/
theorem continuousOn_boundaryArgP {p : ℝ} (hp : 0 < p) (n : ℤ) :
    ContinuousOn (boundaryArgP p) (Ioo (n : ℝ) (n + 1)) := fun x hx ↦ by
  have hc : ContinuousAt (fun y : ℝ ↦ boundaryForm p y) x :=
    ((continuous_boundaryForm hp).comp continuous_ofReal).continuousAt
  exact (ContinuousAt.comp (f := fun y : ℝ ↦ boundaryForm p y) (x := x)
    (continuousAt_arg (boundaryForm_mem_slitPlane (ne_int_of_mem_Ioo hx))) hc).continuousWithinAt

/-- `θ_p` maps `(n, n + 1)` onto the arc range `(π/2 (1 - min(1,p)), π/2 (1 + min(1,p)))`. -/
theorem exists_boundaryArgP_eq {p : ℝ} (hp : 0 < p) (n : ℤ) {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) : ∃ x ∈ Ioo (n : ℝ) (n + 1), boundaryArgP p x = θ := by
  obtain ⟨h1, h2⟩ := hθ
  have hev1 : ∀ᶠ x in 𝓝[>] (n : ℝ), boundaryArgP p x < θ ∧ x < n + 1 :=
    ((tendsto_boundaryArgP_left hp n).eventually (gt_mem_nhds h1)).and
      (Ioo_mem_nhdsGT (show (n : ℝ) < n + 1 by linarith) |> fun h ↦ by
        filter_upwards [h] with x hx using hx.2)
  have hev2 : ∀ᶠ x in 𝓝[<] ((n : ℝ) + 1), θ < boundaryArgP p x ∧ (n : ℝ) < x :=
    ((tendsto_boundaryArgP_right hp n).eventually (lt_mem_nhds h2)).and
      (Ioo_mem_nhdsLT (show (n : ℝ) < n + 1 by linarith) |> fun h ↦ by
        filter_upwards [h] with x hx using hx.1)
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := (hev1.and self_mem_nhdsWithin).exists
  obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := (hev2.and self_mem_nhdsWithin).exists
  have ha3' : (n : ℝ) < a := ha3
  have hb3' : b < (n : ℝ) + 1 := hb3
  have hab : a ≤ b := by
    by_contra hba
    push Not at hba
    have := (boundaryArgP_strictMonoOn hp n) ⟨hb2, hb3'⟩ ⟨ha3', ha2⟩ hba
    linarith
  have hsub : Icc a b ⊆ Ioo (n : ℝ) (n + 1) := fun x hx ↦ ⟨ha3'.trans_le hx.1, hx.2.trans_lt hb3'⟩
  obtain ⟨x, hx, hxθ⟩ := intermediate_value_Icc hab ((continuousOn_boundaryArgP hp n).mono hsub)
    ⟨ha1.le, hb1.le⟩
  exact ⟨x, hsub hx, hxθ⟩

/-- A point of the closure of `Σ_p` in the strip of `S_m^+` is not strictly left of its profile. -/
theorem sin_le_exp_of_mem_closure_periodicDomain {p : ℝ} {m : ℤ} {w : ℂ}
    (hw : w ∈ closure (periodicDomain p)) (h1 : -(Real.pi * (1 + p * m)) < w.im)
    (h2 : w.im < -(Real.pi * p * m)) :
    Real.sin (w.im + Real.pi * (1 + p * m)) ≤ Real.exp w.re := by
  by_contra h
  push Not at h
  obtain ⟨z, hzi, hzD⟩ := mem_closure_iff.1 hw _ isOpen_interior (mem_interior_pocketPlus h1 h2 h)
  exact (mem_periodicDomain.1 hzD) m (interior_subset hzi)

/-- Every frontier point of `Σ_p` is an arc point `arcPoint p n θ` with `θ` in the closed arc
range (the periodic analogue of `FrontierImageDomainStatement`). -/
theorem exists_arcPoint_of_mem_frontier {p : ℝ} (hp : 0 < p) {w : ℂ}
    (hw : w ∈ frontier (periodicDomain p)) :
    ∃ n : ℤ, ∃ θ ∈ Icc (Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p)) ∩
      Ioo 0 Real.pi, w = arcPoint p n θ := by
  have hπ := Real.pi_pos
  rw [(isOpen_periodicDomain hp).frontier_eq] at hw
  obtain ⟨hcl, hnot⟩ := hw
  have hex : ∃ n : ℤ, w ∈ pocketPlus p n := by
    by_contra h
    push Not at h
    exact hnot (mem_periodicDomain.2 h)
  obtain ⟨n, hn⟩ := hex
  rw [mem_pocketPlus_iff_exp] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  set θ := -(Real.pi * p * n) - w.im with hθ
  have hθ0 : 0 < θ := by linarith
  have hθπ : θ < Real.pi := by linarith
  have hsθ : Real.sin (w.im + Real.pi * (1 + p * n)) = Real.sin θ := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hsin : Real.exp w.re = Real.sin θ :=
    le_antisymm (hsθ ▸ h3) (hsθ ▸ sin_le_exp_of_mem_closure_periodicDomain hcl h1 h2)
  have hwarc : w = arcPoint p n θ := by
    apply Complex.ext
    · rw [arcPoint_re, ← hsin, Real.log_exp]
    · rw [arcPoint_im, hθ]; ring
  refine ⟨n, θ, ⟨⟨?_, ?_⟩, hθ0, hθπ⟩, hwarc⟩
  · -- lower end: otherwise `w` is interior to `S_{n-1}^+`
    by_contra hlo
    push Not at hlo
    have hm : min 1 p = p := by
      rcases min_choice 1 p with h | h
      · rw [h] at hlo; linarith
      · exact h
    rw [hm] at hlo
    set θ' := θ + Real.pi * p with hθ'
    have hθ'0 : 0 < θ' := by positivity
    have hθ'π : θ' < Real.pi := by nlinarith
    have hfar : |θ' - Real.pi / 2| < |θ - Real.pi / 2| := by
      rw [abs_lt, abs_of_neg (by nlinarith)]
      constructor <;> nlinarith
    have hlt := sin_lt_sin_of_abs_lt hθ'0.le hθ'π.le hθ0.le hθπ.le hfar
    have hs' : Real.sin (w.im + Real.pi * (1 + p * ((n - 1 : ℤ) : ℝ))) = Real.sin θ' := by
      rw [← Real.sin_pi_sub]; congr 1; rw [hθ', hθ]; push_cast; ring
    have := sin_le_exp_of_mem_closure_periodicDomain (m := n - 1) hcl (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    linarith
  · -- upper end: otherwise `w` is interior to `S_{n+1}^+`
    by_contra hhi
    push Not at hhi
    have hm : min 1 p = p := by
      rcases min_choice 1 p with h | h
      · rw [h] at hhi; linarith
      · exact h
    rw [hm] at hhi
    set θ' := θ - Real.pi * p with hθ'
    have hθ'0 : 0 < θ' := by nlinarith
    have hθ'π : θ' < Real.pi := by nlinarith
    have hfar : |θ' - Real.pi / 2| < |θ - Real.pi / 2| := by
      rw [abs_lt, abs_of_pos (by nlinarith)]
      constructor <;> nlinarith
    have hlt := sin_lt_sin_of_abs_lt hθ'0.le hθ'π.le hθ0.le hθπ.le hfar
    have hs' : Real.sin (w.im + Real.pi * (1 + p * ((n + 1 : ℤ) : ℝ))) = Real.sin θ' := by
      rw [← Real.sin_pi_sub]; congr 1; rw [hθ', hθ]; push_cast; ring
    have := sin_le_exp_of_mem_closure_periodicDomain (m := n + 1) hcl (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    linarith

/-- A preconnected set meeting an open set `S` without being contained in it meets `∂S`. -/
theorem inter_frontier_nonempty {U S : Set ℂ} (hU : IsPreconnected U) (hS : IsOpen S)
    (h1 : (U ∩ S).Nonempty) (h2 : ¬ U ⊆ S) : (U ∩ frontier S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  obtain ⟨u, hu, huS⟩ := not_subset.1 h2
  have hcov : U ⊆ S ∪ (closure S)ᶜ := by
    intro v hv
    by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · right
      intro hvc
      have hmem : v ∈ U ∩ frontier S := ⟨hv, by rw [hS.frontier_eq]; exact ⟨hvc, hvS⟩⟩
      rw [h] at hmem
      exact hmem
  have hu' : (U ∩ (closure S)ᶜ).Nonempty := ⟨u, hu, (hcov hu).resolve_left huS⟩
  obtain ⟨v, -, hvS, hvc⟩ := hU S (closure S)ᶜ hS isClosed_closure.isOpen_compl hcov h1 hu'
  exact hvc (subset_closure hvS)

/-- `Υ_p` takes a value with positive real part (at `1/2 + iy`, `y` large, by the expansion at
`i∞`), hence a value in `Σ_p`. -/
theorem exists_re_pos {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    ∃ z ∈ upperHalfPlane, 0 < (Υ z).re := by
  obtain ⟨C, Y, hCY⟩ := upsilonAsymptotic p hp Υ hΥ
  have hπ := Real.pi_pos
  set κ := upsilonConst p
  set y : ℝ := max (max Y 1) ((|C| + |κ| + 1) / (p * Real.pi))
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hyY : Y ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy2 : (|C| + |κ| + 1) / (p * Real.pi) ≤ y := le_max_right _ _
  have hzim : ((1 / 2 : ℂ) + y * I).im = y := by simp
  have hz : (1 / 2 : ℂ) + y * I ∈ upperHalfPlane := show 0 < ((1 / 2 : ℂ) + y * I).im by
    rw [hzim]; linarith
  refine ⟨_, hz, ?_⟩
  have h := hCY ((1 / 2 : ℂ) + y * I) (by rw [hzim]; exact hyY)
  have hre : ((κ : ℂ) + (p - 1) * Real.pi / 2 * I -
      p * Real.pi * I * ((1 / 2 : ℂ) + y * I)).re = κ + p * Real.pi * y := by
    simp
  have hexp : Real.exp (-2 * Real.pi * ((1 / 2 : ℂ) + y * I).im) ≤ 1 :=
    Real.exp_le_one_iff.2 (by rw [hzim]; nlinarith)
  have h2 := (abs_re_le_norm _).trans h
  rw [sub_re, hre] at h2
  have hC : C * Real.exp (-2 * Real.pi * ((1 / 2 : ℂ) + y * I).im) ≤ |C| := by
    calc _ ≤ |C| * Real.exp (-2 * Real.pi * ((1 / 2 : ℂ) + y * I).im) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have hpy : |C| + |κ| + 1 ≤ p * Real.pi * y := by
    rw [div_le_iff₀ (by positivity)] at hy2
    linarith
  have h3 := neg_abs_le κ
  have h4 := (abs_le.1 (h2.trans hC)).1
  linarith

/-- **P18.** `Υ_p(ℍ) ⊆ Σ_p`: `Υ_p(ℍ)` is open and connected and meets `Σ_p`; if it left `Σ_p` it
would meet `∂Σ_p`, hence (being open) contain an arc point, which is a boundary value of
`Υ_p` at a real point — impossible by `notMem_image_of_tendsto`. -/
theorem mapsTo_periodicDomain {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    MapsTo Υ upperHalfPlane (periodicDomain p) := by
  have hU : IsPreconnected (Υ '' upperHalfPlane) :=
    isPreconnected_upperHalfPlane.image Υ (differentiableOn_upsilon hΥ).continuousOn
  have hUopen : IsOpen (Υ '' upperHalfPlane) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    exact image_mem_nhds_upsilon hp hΥ hz (isOpen_upperHalfPlane.mem_nhds hz)
  obtain ⟨z₁, hz₁, hre⟩ := exists_re_pos hp hΥ
  have h1 : (Υ '' upperHalfPlane ∩ periodicDomain p).Nonempty :=
    ⟨Υ z₁, ⟨z₁, hz₁, rfl⟩, mem_periodicDomain_of_re_pos hre⟩
  intro z hz
  by_contra hzS
  have h2 : ¬ Υ '' upperHalfPlane ⊆ periodicDomain p := fun h ↦ hzS (h ⟨z, hz, rfl⟩)
  obtain ⟨w, hwU, hwF⟩ := inter_frontier_nonempty hU (isOpen_periodicDomain hp) h1 h2
  obtain ⟨n, θ₀, ⟨hθ₀I, hθ₀0, hθ₀π⟩, rfl⟩ := exists_arcPoint_of_mem_frontier hp hwF
  have hs : Real.sin θ₀ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ₀0 hθ₀π).ne'
  have hcont : ContinuousAt (fun θ ↦ arcPoint p n θ) θ₀ := by
    unfold arcPoint
    have : ContinuousAt (fun θ ↦ Real.log (Real.sin θ)) θ₀ :=
      (Real.continuousAt_log hs).comp Real.continuous_sin.continuousAt
    exact ((continuous_ofReal.continuousAt.comp this).add
      ((continuous_ofReal.comp (by fun_prop)).continuousAt.mul continuousAt_const))
  have hev : {θ | arcPoint p n θ ∈ Υ '' upperHalfPlane} ∈ 𝓝 θ₀ :=
    hcont (hUopen.mem_nhds hwU)
  have hm : 0 < min 1 p := lt_min one_pos hp
  have hθcl : θ₀ ∈ closure (periodicArcRange p) := by
    rw [periodicArcRange, closure_Ioo (by nlinarith [Real.pi_pos])]
    exact hθ₀I
  obtain ⟨θ, hθU, hθR⟩ := mem_closure_iff_nhds.1 hθcl _ hev
  obtain ⟨x, hx, hxθ⟩ := exists_boundaryArgP_eq hp n hθR
  have hlim := tendsto_upsilon_arcPoint hp hΥ hx
  rw [hxθ] at hlim
  exact notMem_image_of_tendsto hp hΥ hlim hθU

/-! ### Boundary correspondence (P20) -/

/-- `|Im Υ_p(z) + pπ Re z| ≤ pπ + π` on `ℍ`. -/
theorem abs_im_upsilon_add_le {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    |(Υ z).im + p * Real.pi * z.re| ≤ p * Real.pi + Real.pi := by
  have hπ := Real.pi_pos
  rw [upsilonEqOn p hp Υ hΥ hz]
  have h1 : (periodicUpsilon p z).im =
      p * (logSinPi z).im - Complex.arg (periodicH p z) := by
    simp [periodicUpsilon, Complex.log_im]
  have h2 : (logSinPi z).im = Real.pi / 2 - Real.pi * z.re +
      Complex.arg (1 - Complex.exp (2 * Real.pi * I * z)) := by
    simp only [logSinPi, add_im, sub_im, Complex.log_im, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, div_ofNat_im]
    simp
  have harg := (Complex.abs_arg_lt_pi_div_two_iff
    (z := 1 - Complex.exp (2 * Real.pi * I * z))).2 (Or.inl (re_one_sub_exp_pos hz))
  rw [abs_lt] at harg
  have hH0 : 0 ≤ Complex.arg (periodicH p z) :=
    Complex.arg_nonneg_iff.2 (im_periodicH_pos hp hz).le
  have hHπ : Complex.arg (periodicH p z) ≤ Real.pi := Complex.arg_le_pi _
  rw [h1, h2, abs_le]
  constructor <;> nlinarith [harg.1, harg.2]

/-- `Re Υ_p(z) ≥ κ_p + pπ Im z - C` for `Im z ≥ Y` (from `UpsilonAsymptoticStatement`). -/
theorem exists_re_upsilon_ge {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ z.im → 0 ≤ z.im →
      upsilonConst p + p * Real.pi * z.im - C ≤ (Υ z).re := by
  obtain ⟨C, Y, hCY⟩ := upsilonAsymptotic p hp Υ hΥ
  refine ⟨|C|, Y, fun z hY h0 ↦ ?_⟩
  have h := (abs_re_le_norm _).trans (hCY z hY)
  have hre : ((upsilonConst p : ℂ) + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * z).re =
      upsilonConst p + p * Real.pi * z.im := by
    simp
  rw [sub_re, hre] at h
  have hexp : Real.exp (-2 * Real.pi * z.im) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hC : C * Real.exp (-2 * Real.pi * z.im) ≤ |C| := by
    calc _ ≤ |C| * Real.exp (-2 * Real.pi * z.im) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have := (abs_le.1 (h.trans hC)).1
  linarith

/-- If `Υ_p(z_k)` converges, then `z_k` is eventually bounded. -/
theorem exists_eventually_norm_le {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) {z : ℕ → ℂ} (hz : ∀ k, z k ∈ upperHalfPlane) {w : ℂ}
    (hzw : Tendsto (fun k ↦ Υ (z k)) atTop (𝓝 w)) : ∃ R, ∀ᶠ k in atTop, ‖z k‖ ≤ R := by
  obtain ⟨C, Y, hCY⟩ := exists_re_upsilon_ge hp hΥ
  have hev : ∀ᶠ k in atTop, ‖Υ (z k) - w‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hzw).eventually (gt_mem_nhds one_pos)
  refine ⟨(|w.im| + 1 + p * Real.pi + Real.pi) / (p * Real.pi) +
    max Y ((w.re + 1 - upsilonConst p + C) / (p * Real.pi)), ?_⟩
  filter_upwards [hev] with k hk
  have hzk : 0 < (z k).im := hz k
  have hre_close : |(Υ (z k)).re - w.re| < 1 := by
    have := (abs_re_le_norm (Υ (z k) - w)).trans_lt hk
    rwa [sub_re] at this
  have him_close : |(Υ (z k)).im - w.im| < 1 := by
    have := (abs_im_le_norm (Υ (z k) - w)).trans_lt hk
    rwa [sub_im] at this
  have h1 := abs_im_upsilon_add_le hp hΥ (hz k)
  have hRe : |(z k).re| ≤ (|w.im| + 1 + p * Real.pi + Real.pi) / (p * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : |p * Real.pi * (z k).re| ≤ |(Υ (z k)).im + p * Real.pi * (z k).re| +
        |(Υ (z k)).im| := by
      have := abs_sub ((Υ (z k)).im + p * Real.pi * (z k).re) ((Υ (z k)).im)
      rwa [add_sub_cancel_left] at this
    have h3 : |(Υ (z k)).im| ≤ |w.im| + 1 := by
      have := abs_sub_abs_le_abs_sub ((Υ (z k)).im) w.im
      linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < p * Real.pi)] at h2
    linarith
  have hIm : (z k).im ≤ max Y ((w.re + 1 - upsilonConst p + C) / (p * Real.pi)) := by
    by_contra h
    push Not at h
    have hY : Y ≤ (z k).im := le_trans (le_max_left _ _) h.le
    have h2 := hCY (z k) hY hzk.le
    have h3 : (w.re + 1 - upsilonConst p + C) / (p * Real.pi) < (z k).im :=
      lt_of_le_of_lt (le_max_right _ _) h
    rw [div_lt_iff₀ (by positivity)] at h3
    have := (abs_lt.1 hre_close).2
    nlinarith [Real.pi_pos]
  calc ‖z k‖ ≤ |(z k).re| + |(z k).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := add_le_add hRe (by rw [abs_of_pos hzk]; exact hIm)

/-- No boundary value of `Υ_p` along a path tending to a real point within `ℍ` is a value of
`Υ_p` on `ℍ` (filter version of `notMem_image_of_tendsto`). -/
theorem notMem_image_of_tendsto' {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) {α : Type*} {l : Filter α} [l.NeBot] {g : α → ℂ} {x : ℝ}
    {w : ℂ} (hg : Tendsto g l (𝓝[upperHalfPlane] (x : ℂ)))
    (hlim : Tendsto (fun t ↦ Υ (g t)) l (𝓝 w)) : w ∉ Υ '' upperHalfPlane := by
  rintro ⟨z₀, hz₀, rfl⟩
  have hinj := injOn_of_isPeriodicPrimitive hp hΥ
  have hy : 0 < z₀.im := hz₀
  have himg := image_mem_nhds_upsilon hp hΥ hz₀ (Metric.ball_mem_nhds z₀ (half_pos hy))
  have hev : ∀ᶠ t in l, Υ (g t) ∈ Υ '' Metric.ball z₀ (z₀.im / 2) := hlim himg
  have hev2 : ∀ᶠ t in l, g t ∈ Metric.ball (x : ℂ) (z₀.im / 2) :=
    hg (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hy)))
  have hev3 : ∀ᶠ t in l, g t ∈ upperHalfPlane := hg self_mem_nhdsWithin
  obtain ⟨t, ⟨⟨z', hz', hzz'⟩, hzb⟩, hzH⟩ := ((hev.and hev2).and hev3).exists
  have him1 : (g t).im < z₀.im / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have := (abs_im_le_norm (g t - x)).trans_lt hzb
    simp only [sub_im, ofReal_im, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have him2 : z₀.im / 2 < z'.im := by
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    have := (abs_im_le_norm (z' - z₀)).trans_lt hz'
    rw [sub_im, abs_lt] at this
    linarith [this.1]
  have hz'H : z' ∈ upperHalfPlane := show 0 < z'.im by linarith
  have := hinj hz'H hzH hzz'
  rw [this] at him2
  linarith

/-- The real case of the boundary correspondence: if `Υ_p(x + iy) → w` as `y → 0⁺` and
`Υ_p(ζ_k) → w` with `ζ_k → a ∈ ℝ`, then `a = x` (strict monotonicity of `Im Υ_p` on horizontal
lines and of `θ_p`, compared at two points `b < c` between `x` and `a`). -/
theorem eq_of_tendsto_real {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {x a : ℝ} {w : ℂ} (hvert : Tendsto (fun y : ℝ ↦ Υ (x + y * I)) (𝓝[>] 0) (𝓝 w))
    {ζ : ℕ → ℂ} (hζ : ∀ k, ζ k ∈ upperHalfPlane) (hζa : Tendsto ζ atTop (𝓝 (a : ℂ)))
    (hζw : Tendsto (fun k ↦ Υ (ζ k)) atTop (𝓝 w)) : a = x := by
  by_contra hax
  have hanti := (upsilonMonotone p hp Υ hΥ).1
  have hlohi : min x a < max x a := min_lt_max.2 (Ne.symm hax)
  have hlou : min x a < min (max x a) (⌊min x a⌋ + 1) :=
    lt_min hlohi (Int.lt_floor_add_one _)
  have hu1 : min (max x a) ((⌊min x a⌋ : ℝ) + 1) ≤ max x a := min_le_left _ _
  have hu2 : min (max x a) ((⌊min x a⌋ : ℝ) + 1) ≤ ⌊min x a⌋ + 1 := min_le_right _ _
  have hfl : (⌊min x a⌋ : ℝ) ≤ min x a := Int.floor_le _
  set n : ℤ := ⌊min x a⌋
  set lo := min x a
  set u := min (max x a) ((n : ℝ) + 1)
  set b := lo + (u - lo) / 3
  set c := lo + 2 * (u - lo) / 3
  have hbc : b < c := by simp only [b, c]; linarith
  have hb : b ∈ Ioo (n : ℝ) (n + 1) := ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩
  have hc : c ∈ Ioo (n : ℝ) (n + 1) := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have hlob : lo < b := by simp only [b]; linarith
  have hchi : c < max x a := by simp only [c]; linarith
  have hIm_vert : Tendsto (fun y : ℝ ↦ (Υ (x + y * I)).im) (𝓝[>] 0) (𝓝 w.im) :=
    (continuous_im.tendsto w).comp hvert
  have hvert_t : ∀ t ∈ Ioo (n : ℝ) (n + 1), Tendsto (fun y : ℝ ↦ (Υ (t + y * I)).im) (𝓝[>] 0)
      (𝓝 (-(Real.pi * p * n) - boundaryArgP p t)) := by
    intro t ht
    have h := (continuous_im.tendsto _).comp
      ((tendsto_upsilon_arcPoint hp hΥ ht).comp (tendsto_vertical t))
    rwa [arcPoint_im] at h
  have hImζ : Tendsto (fun k ↦ (ζ k).im) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have h := (continuous_im.tendsto (a : ℂ)).comp hζa
      rw [ofReal_im] at h
      exact h, Eventually.of_forall fun k ↦ hζ k⟩
  have hhor_t : ∀ t ∈ Ioo (n : ℝ) (n + 1), Tendsto (fun k ↦ (Υ (t + (ζ k).im * I)).im) atTop
      (𝓝 (-(Real.pi * p * n) - boundaryArgP p t)) := fun t ht ↦ (hvert_t t ht).comp hImζ
  have hImw : Tendsto (fun k ↦ (Υ (ζ k)).im) atTop (𝓝 w.im) :=
    (continuous_im.tendsto w).comp hζw
  have hReζ : Tendsto (fun k ↦ (ζ k).re) atTop (𝓝 a) := by
    have h := (continuous_re.tendsto (a : ℂ)).comp hζa
    rw [ofReal_re] at h
    exact h
  have hζeq : ∀ k, Υ (ζ k) = Υ ((ζ k).re + (ζ k).im * I) := fun k ↦ by rw [Complex.re_add_im]
  have hmono := boundaryArgP_strictMonoOn hp n hb hc hbc
  rcases lt_or_gt_of_ne hax with hxa | hxa
  · have hlo : lo = a := min_eq_right hxa.le
    have hhi : max x a = x := max_eq_left hxa.le
    have h1 : w.im ≤ -(Real.pi * p * n) - boundaryArgP p c := by
      refine le_of_tendsto_of_tendsto hIm_vert (hvert_t c hc) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hanti y hy (show c < x by rw [← hhi]; exact hchi)).le
    have h2 : -(Real.pi * p * n) - boundaryArgP p b ≤ w.im := by
      refine le_of_tendsto_of_tendsto (hhor_t b hb) hImw ?_
      filter_upwards [hReζ.eventually (gt_mem_nhds (show a < b by rw [← hlo]; exact hlob))]
        with k hk
      rw [hζeq k]
      exact (hanti (ζ k).im (hζ k) hk).le
    linarith
  · have hlo : lo = x := min_eq_left hxa.le
    have hhi : max x a = a := max_eq_right hxa.le
    have h1 : -(Real.pi * p * n) - boundaryArgP p b ≤ w.im := by
      refine le_of_tendsto_of_tendsto (hvert_t b hb) hIm_vert ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hanti y hy (show x < b by rw [← hlo]; exact hlob)).le
    have h2 : w.im ≤ -(Real.pi * p * n) - boundaryArgP p c := by
      refine le_of_tendsto_of_tendsto hImw (hhor_t c hc) ?_
      filter_upwards [hReζ.eventually (lt_mem_nhds (show c < a by rw [← hhi]; exact hchi))]
        with k hk
      rw [hζeq k]
      exact (hanti (ζ k).im (hζ k) hk).le
    linarith

/-- **P20.** Boundary correspondence for `Υ_p`: if `Υ_p(x + iy) → w` as `y → 0⁺` and
`Υ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. The sequence `z_k` is bounded; a limit point
`a ≠ x` in `ℍ` would make `w` a value of `Υ_p`, and a real limit point `a ≠ x` is excluded by
`eq_of_tendsto_real`. -/
theorem hasBoundaryCorrespondence_upsilon {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) : HasBoundaryCorrespondence Υ := by
  intro x w hvert z hz hzw
  by_contra hnot
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨R, hR⟩ := exists_eventually_norm_le hp hΥ hz hzw
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ (Metric.ball (x : ℂ) ε)ᶜ ∩
      {ζ : ℂ | 0 ≤ ζ.im}) :=
    ((isCompact_closedBall 0 R).inter_right Metric.isOpen_ball.isClosed_compl).inter_right
      (isClosed_le continuous_const continuous_im)
  have hfK : ∃ᶠ k in atTop, z k ∈ Metric.closedBall (0 : ℂ) R ∩ (Metric.ball (x : ℂ) ε)ᶜ ∩
      {ζ : ℂ | 0 ≤ ζ.im} :=
    (hfreq.and_eventually hR).mono fun k hk ↦
      ⟨⟨mem_closedBall_zero_iff.2 hk.2, fun h ↦ hk.1 (hball h)⟩,
        (show 0 < (z k).im from hz k).le⟩
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq' hfK
  have hzw' : Tendsto (fun k ↦ Υ (z (φ k))) atTop (𝓝 w) := hzw.comp hφ.tendsto_atTop
  have haim : 0 ≤ a.im := haK.2
  rcases haim.eq_or_lt with ha0 | ha0
  · have ha : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [← ha0])
    rw [ha] at hlim haK
    have hax := eq_of_tendsto_real hp hΥ hvert (fun k ↦ hz (φ k)) hlim hzw'
    rw [hax] at haK
    exact haK.1.2 (Metric.mem_ball_self hε)
  · have haH : a ∈ upperHalfPlane := ha0
    have hcont : Tendsto (fun k ↦ Υ (z (φ k))) atTop (𝓝 (Υ a)) :=
      (((differentiableOn_upsilon hΥ).continuousOn.continuousAt
        (isOpen_upperHalfPlane.mem_nhds haH)).tendsto).comp hlim
    have hwa : w = Υ a := tendsto_nhds_unique hzw' hcont
    exact notMem_image_of_tendsto' hp hΥ (tendsto_vertical x) hvert ⟨a, haH, hwa.symm⟩

end PeriodicBoundaryAux

/-! ### The planned statements -/

open PeriodicBoundaryAux

/-- **P16.** Lemma 6.2, (6.4) and the image of `(n, n + 1)`: `Υ_p` extends continuously to every
`x ∈ (n, n + 1)` with boundary value `log sin θ + i(-pnπ - θ)`, `θ = θ_p(x) = arg H_p(x + i0)`
strictly increasing from `π/2 (1 - min(1,p))` to `π/2 (1 + min(1,p))`. -/
theorem periodicBoundaryArc (p : ℝ) : PeriodicBoundaryArcStatement p := fun hp Υ hΥ n ↦
  ⟨boundaryArgP p, boundaryArgP_strictMonoOn hp n, tendsto_boundaryArgP_left hp n,
    tendsto_boundaryArgP_right hp n, fun x hx ↦ by
      have h := tendsto_upsilon hp hΥ (ne_int_of_mem_Ioo hx)
      rwa [limit_eq_arc hx] at h⟩

/-- **P17.** The boundary values of `Υ_p` at non-integer real points lie on `∂Σ_p`. -/
theorem periodicBoundaryFrontier (p : ℝ) : PeriodicBoundaryFrontierStatement p :=
  PeriodicMapAux.periodicBoundaryFrontier_of_arc (periodicBoundaryArc p)

/-- **P18.** `Υ_p(ℍ) ⊆ Σ_p`. -/
theorem periodicMapsTo (p : ℝ) : PeriodicMapsToStatement p := fun hp _ hΥ ↦
  mapsTo_periodicDomain hp hΥ

/-- **P19.** The periodic analogue of Theorem 3.6, `Υ_p(ℍ) = Σ_p`, given Lemma 3.7. -/
theorem periodicImage (p : ℝ) (hBS : BoundarySurjectivityStatement) : PeriodicImageStatement p :=
  PeriodicMapAux.periodicImageStatement_of_arc (periodicBoundaryArc p) (periodicMapsTo p) hBS

/-- **P20.** Boundary correspondence for `Υ_p` (the hypothesis `PeriodicImage p Υ` of the
statement is not needed). -/
theorem periodicBoundaryCorrespondence (p : ℝ) : PeriodicBoundaryCorrespondenceStatement p :=
  fun hp _ hΥ _ ↦ hasBoundaryCorrespondence_upsilon hp hΥ

namespace PeriodicBoundaryAux

/-- `Υ_p(ℍ) = Σ_p` from the three external inputs of Lemma 3.7 (`boundarySurjectivity`). -/
theorem periodicImage_of_inputs (p : ℝ) (hR : RiemannMappingInput)
    (hP : UnimodularParsevalInput) (hA : AreaInequalityInput) : PeriodicImageStatement p :=
  periodicImage p (boundarySurjectivity hR hP hA)

end PeriodicBoundaryAux

end PWExtremals
