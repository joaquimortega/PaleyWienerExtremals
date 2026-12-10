/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.CorrectionLimit
public import PWExtremals.Proofs.CauchyTransform

/-!
# Proofs for `CorrectionLimit` (Lemma 5.2)

Proofs of the planned statements of `PWExtremals.CorrectionLimit`.

* `upperGrowth`: the Phragmén–Lindelöf bound `|f(z)| ≤ e^{π |Im z|}` for an entire function of
  exponential type `≤ π` bounded by `1` on `ℝ`.
* `imaginaryAxisLog`: `log |φ(iy)|/y → π`, `L(iy)/y → π`, `φ'(iy)/φ(iy) → -iπ`, from the
  Herglotz representation of `π z - i L(z)` (rewritten through the finite weight `1/(1 + t²)`)
  and the scaling competitor (`eq_zero_of_norm_le_exp`), which kills the linear coefficient.
* `correctionLimitComplex`, `correctionLimit`: Lemma 5.2. Comparing the ODE with (3.3) gives
  `p G_p φ'/φ = z² ∫ |φ|^p/(x - z)²`, which tends to `𝓜_p` on the imaginary axis
  (`tendsto_cauchyG_of_tendsto_logDeriv`); no evenness or tail bound is used.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace CorrectionLimitAux

/-- Phragmén–Lindelöf in the closed upper half-plane, with a loss `ε`: if `f` has exponential
type `≤ π` and `|f| ≤ 1` on `ℝ`, then `|f(z)| ≤ e^{(π + ε) Im z}` for `Im z ≥ 0`. -/
theorem norm_le_exp_add_mul_im {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi)
    (h1 : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ Real.exp ((Real.pi + ε) * z.im) := by
  set g : ℂ → ℂ := fun u ↦ f (I * u) * Complex.exp (-((Real.pi + ε : ℝ) : ℂ) * u) with hg
  have hgd : Differentiable ℂ g :=
    (hf.1.comp (differentiable_id.const_mul I)).mul
      ((differentiable_id.const_mul _).cexp)
  have hnexp : ∀ u : ℂ, ‖Complex.exp (-((Real.pi + ε : ℝ) : ℂ) * u)‖ =
      Real.exp (-(Real.pi + ε) * u.re) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp
  obtain ⟨C₁, hC₁⟩ := hf.2 1 one_pos
  obtain ⟨C₂, hC₂⟩ := hf.2 (ε / 2) (half_pos hε)
  have hC₂0 : 0 ≤ C₂ := HasExpTypeLE.const_nonneg hC₂
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g) (C := 1)
    (z := -I * z) hgd.diffContOnCl ?_ ?_ ?_ ?_
  · have hgz : g (-I * z) = f z * Complex.exp (-((Real.pi + ε : ℝ) : ℂ) * (-I * z)) := by
      simp only [hg]
      congr 1
      ring_nf
      simp
    have hre : (-I * z).re = z.im := by simp
    rw [hgz, norm_mul, hnexp, hre] at key
    calc ‖f z‖ = ‖f z‖ * Real.exp (-(Real.pi + ε) * z.im) * Real.exp ((Real.pi + ε) * z.im) := by
          rw [mul_assoc, ← Real.exp_add,
            show -(Real.pi + ε) * z.im + (Real.pi + ε) * z.im = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp ((Real.pi + ε) * z.im) := by gcongr
      _ = _ := one_mul _
  · refine ⟨1, one_lt_two, (Real.pi + 1) + (Real.pi + ε), ?_⟩
    refine IsBigO.of_bound C₁ (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    simp only [hg, norm_mul, hnexp]
    have h1 := hC₁ (I * u)
    rw [norm_mul, norm_I, one_mul] at h1
    have h2 : -(Real.pi + ε) * u.re ≤ (Real.pi + ε) * ‖u‖ := by
      have := neg_abs_le u.re
      have := abs_re_le_norm u
      nlinarith [Real.pi_pos]
    have hC₁0 : 0 ≤ C₁ := HasExpTypeLE.const_nonneg hC₁
    calc ‖f (I * u)‖ * Real.exp (-(Real.pi + ε) * u.re)
        ≤ C₁ * Real.exp ((Real.pi + 1) * ‖u‖) * Real.exp ((Real.pi + ε) * ‖u‖) := by
          gcongr
      _ = C₁ * Real.exp ((Real.pi + 1 + (Real.pi + ε)) * ‖u‖) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  · refine isBoundedUnder_of_eventually_le (a := C₂) ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp only [hg, norm_mul, hnexp, ofReal_re]
    have h1 := hC₂ (I * x)
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hx] at h1
    calc ‖f (I * x)‖ * Real.exp (-(Real.pi + ε) * x)
        ≤ C₂ * Real.exp ((Real.pi + ε / 2) * x) * Real.exp (-(Real.pi + ε) * x) := by gcongr
      _ = C₂ * Real.exp (-(ε / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ C₂ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = C₂ := mul_one _
  · intro x
    simp only [hg, norm_mul, hnexp]
    have hx : I * (x * I) = ((-x : ℝ) : ℂ) := by
      push_cast
      ring_nf
      simp
    rw [hx]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      mul_zero, Real.exp_zero, mul_one]
    exact h1 _
  · simpa using hz

/-- Phragmén–Lindelöf in the closed upper half-plane: `|f(z)| ≤ e^{π Im z}` for `Im z ≥ 0`. -/
theorem norm_le_exp_mul_im {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi)
    (h1 : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖f z‖ ≤ Real.exp (Real.pi * z.im) := by
  have hlim : Tendsto (fun ε : ℝ ↦ Real.exp ((Real.pi + ε) * z.im)) (𝓝[>] 0)
      (𝓝 (Real.exp (Real.pi * z.im))) := by
    have hc : Continuous fun ε : ℝ ↦ Real.exp ((Real.pi + ε) * z.im) := by fun_prop
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦
    norm_le_exp_add_mul_im hf h1 hε hz)

/-- For `y > 0` and real `x`, `y ≤ |x - iy|`. -/
theorem le_norm_ofReal_sub_mul_I (x : ℝ) {y : ℝ} : y ≤ ‖(x : ℂ) - y * I‖ := by
  simpa using im_le_norm_ofReal_sub x (y * I)

/-- `iy / (x - iy) → -1` as `y → ∞`. -/
theorem tendsto_mul_I_div_ofReal_sub (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * I / ((x : ℂ) - y * I)) atTop (𝓝 (-1)) := by
  have h0 : Tendsto (fun y : ℝ ↦ (x : ℂ) / ((x : ℂ) - y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ |x|) atTop (𝓝 |x|)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [norm_div, norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hy (le_norm_ofReal_sub_mul_I x)
  have h1 := h0.const_add (-1 : ℂ)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hne : (x : ℂ) - y * I ≠ 0 := ofReal_sub_ne_zero (ofReal_mul_I_mem_upperHalfPlane hy) x
  field_simp
  ring

/-- `z² ∫ |φ|^p / (x - z)² dx → ∫ |φ|^p` along the imaginary axis `z = iy`, `y → ∞`
(dominated convergence with majorant `|φ|^p`, since `|iy / (x - iy)| ≤ 1`). -/
theorem tendsto_sq_mul_integral {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * I) ^ 2 *
      ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - y * I) ^ 2) atTop
      (𝓝 ((lpMass p φ : ℝ) : ℂ)) := by
  have hφm : Measurable fun x : ℝ ↦ φ x := (hφ.1.1.continuous.comp continuous_ofReal).measurable
  have hWm : Measurable fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hφm.norm.pow_const p)
  have heq : ∀ y : ℝ, ((y : ℂ) * I) ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - y * I) ^ 2 =
      ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) * ((y : ℂ) * I / ((x : ℂ) - y * I)) ^ 2 := by
    intro y
    rw [← integral_const_mul]
    congr 1
    ext x
    rw [div_pow]
    ring
  simp_rw [heq]
  have hlimit : ((lpMass p φ : ℝ) : ℂ) = ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    rfl
  rw [hlimit]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖φ x‖ ^ p) ?_ ?_ hφ.2 ?_
  · exact Eventually.of_forall fun y ↦ (hWm.mul ((measurable_const.div
      (Complex.measurable_ofReal.sub_const _)).pow_const 2)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with y hy
    refine ae_of_all _ fun x ↦ ?_
    have hn : ‖(y : ℂ) * I / ((x : ℂ) - y * I)‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.le]
      exact div_le_one_of_le₀ (le_norm_ofReal_sub_mul_I x) (norm_nonneg _)
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖φ x‖ ^ p * ‖(y : ℂ) * I / ((x : ℂ) - y * I)‖ ^ 2 ≤ ‖φ x‖ ^ p * 1 ^ 2 := by
          gcongr
      _ = ‖φ x‖ ^ p := by ring
  · refine ae_of_all _ fun x ↦ ?_
    have := ((tendsto_mul_I_div_ofReal_sub x).pow 2).const_mul ((‖φ x‖ ^ p : ℝ) : ℂ)
    simpa using this

/-- Lemma 5.2 in complex form from the differential equation and the limit
`φ'(iy)/φ(iy) → -iπ`: comparing the ODE with the derivative formula (3.3) gives
`p G_p(z) φ'(z)/φ(z) = z² ∫ |φ|^p/(x - z)²`, whose right-hand side tends to `𝓜_p` on the
imaginary axis. -/
theorem tendsto_cauchyG_of_tendsto_logDeriv {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p)
    (hφ : IsExtremal p φ) (hODE : DifferentialEquationStatement p φ)
    (hψ : Tendsto (fun y : ℝ ↦ deriv φ (y * I) / φ (y * I)) atTop (𝓝 (-(Real.pi * I)))) :
    Tendsto (fun y : ℝ ↦ cauchyG p φ (y * I)) atTop
      (𝓝 (I * (extremalValue p / (p * Real.pi) : ℝ))) := by
  set ψ : ℝ → ℂ := fun y ↦ deriv φ (y * I) / φ (y * I) with hψdef
  have key : ∀ y : ℝ, 0 < y → (p : ℂ) * cauchyG p φ (y * I) * ψ y =
      ((y : ℂ) * I) ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - y * I) ^ 2 := by
    intro y hy
    have hz := ofReal_mul_I_mem_upperHalfPlane hy
    have h := (hODE _ hz).unique (hasDerivAt_cauchyG hφ _ hz)
    simp only [hψdef]
    linear_combination h
  have hlim1 : Tendsto (fun y : ℝ ↦ (p : ℂ) * cauchyG p φ (y * I) * ψ y) atTop
      (𝓝 ((extremalValue p : ℝ) : ℂ)) := by
    rw [← hφ.lpMass_eq]
    refine (tendsto_sq_mul_integral hφ.1.1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact (key y hy).symm
  have hlim2 : Tendsto (fun y : ℝ ↦ (p : ℂ) * ψ y) atTop (𝓝 ((p : ℂ) * (-(Real.pi * I)))) :=
    hψ.const_mul _
  have hden : (p : ℂ) * (-(Real.pi * I)) ≠ 0 := by
    have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp [hp', hπ, I_ne_zero]
  have hlim := hlim1.div hlim2 hden
  have hval : ((extremalValue p : ℝ) : ℂ) / ((p : ℂ) * (-(Real.pi * I))) =
      I * ((extremalValue p / (p * Real.pi) : ℝ) : ℂ) := by
    have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hψ.eventually_ne (show (-(Real.pi * I) : ℂ) ≠ 0 by simp [I_ne_zero])]
    with y hy
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  change (p : ℂ) * cauchyG p φ (y * I) * ψ y / ((p : ℂ) * ψ y) = cauchyG p φ (y * I)
  field_simp

/-- The imaginary part of the complex form gives `CorrectionLimit`. -/
theorem correctionLimit_of_tendsto {p : ℝ} {φ : ℂ → ℂ}
    (h : Tendsto (fun y : ℝ ↦ cauchyG p φ (y * I)) atTop
      (𝓝 (I * (extremalValue p / (p * Real.pi) : ℝ)))) : CorrectionLimit p φ := by
  have := (Complex.continuous_im.tendsto _).comp h
  have hv : (I * ((extremalValue p / (p * Real.pi) : ℝ) : ℂ)).im =
      extremalValue p / (p * Real.pi) := by
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
  rw [hv] at this
  exact this

/-! ### The Herglotz representation of `π z - i L(z)` -/

/-- An entire function real on `ℝ` satisfies `f(conj z) = conj (f z)` (identity theorem applied to
`z ↦ conj (f (conj z))`). -/
theorem apply_conj_of_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hreal : ∀ x : ℝ, (f x).im = 0) (z : ℂ) :
    f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  set g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)) with hgdef
  have hg : Differentiable ℂ g := fun w ↦ by
    have h := (hf (starRingEnd ℂ w)).conj_conj
    simpa [Function.comp_def] using h
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_ofReal.tendsto 0)
    · exact ofReal_ne_zero.2 hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := by
    refine ht.frequently (Frequently.of_forall fun x ↦ ?_)
    simp only [hgdef, conj_ofReal]
    exact (Complex.conj_eq_iff_im.2 (hreal x)).symm
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ ↦ hf.analyticAt w) (fun w _ ↦ hg.analyticAt w) isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ (starRingEnd ℂ z))
  simpa [hgdef] using heq

/-- Dominated convergence against a finite weight: if `f ∈ L¹(μ)` and `h_y → g` pointwise with
`|h_y| ≤ K` eventually, then `∫ f h_y dμ → ∫ f g dμ`. -/
theorem tendsto_integral_mul_of_bdd {μ : Measure ℝ} {f : ℝ → ℂ} (hf : Integrable f μ)
    {h : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {K : ℝ} (hmeas : ∀ y, AEStronglyMeasurable (h y) μ)
    (hb : ∀ᶠ y in atTop, ∀ t, ‖h y t‖ ≤ K)
    (hlim : ∀ t, Tendsto (fun y ↦ h y t) atTop (𝓝 (g t))) :
    Tendsto (fun y ↦ ∫ t, f t * h y t ∂μ) atTop (𝓝 (∫ t, f t * g t ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖ * K)
    (Eventually.of_forall fun y ↦ hf.aestronglyMeasurable.mul (hmeas y)) ?_
    (hf.norm.mul_const K) (ae_of_all _ fun t ↦ (hlim t).const_mul (f t))
  filter_upwards [hb] with y hy
  exact ae_of_all _ fun t ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _)

/-- `1 + t² ≠ 0` in `ℂ` for real `t`. -/
theorem one_add_ofReal_sq_ne_zero (t : ℝ) : 1 + (t : ℂ) ^ 2 ≠ 0 := by
  have h : 1 + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ofReal_ne_zero]
  positivity

/-- The Herglotz kernel through the finite weight `1/(1 + t²)`:
`1/(t - z) - t/(1 + t²) = (1/(1 + t²)) z + (1 + z²) (1/(1 + t²)) / (t - z)`. -/
theorem herglotzKernel_eq {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2) =
      1 / (1 + (t : ℂ) ^ 2) * z + (1 + z ^ 2) * (1 / (1 + (t : ℂ) ^ 2) / ((t : ℂ) - z)) := by
  have h1 := ofReal_sub_ne_zero hz t
  have h2 := one_add_ofReal_sq_ne_zero t
  field_simp
  ring

/-- The Herglotz kernel has nonnegative imaginary part on `ℍ`. -/
theorem im_herglotzKernel_nonneg {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    0 ≤ (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)).im := by
  have h : (t : ℂ) / (1 + (t : ℂ) ^ 2) = ((t / (1 + t ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [h, sub_im, ofReal_im, sub_zero, one_div, inv_im]
  simp only [sub_im, ofReal_im, zero_sub, neg_neg]
  exact div_nonneg (le_of_lt hz) (normSq_nonneg _)

/-- `|1/(x - iy)| ≤ 1/y` for `y > 0`. -/
theorem norm_one_div_ofReal_sub_mul_I_le (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖1 / ((x : ℂ) - y * I)‖ ≤ 1 / y := by
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le hy (le_norm_ofReal_sub_mul_I x)

/-- `|iy/(x - iy)| ≤ 1` for `y ≥ 0`. -/
theorem norm_mul_I_div_ofReal_sub_le_one (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖(y : ℂ) * I / ((x : ℂ) - y * I)‖ ≤ 1 := by
  rw [norm_div, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy]
  exact div_le_one_of_le₀ (le_norm_ofReal_sub_mul_I x) (norm_nonneg _)

/-- `1/(x - iy) → 0` as `y → ∞`. -/
theorem tendsto_one_div_ofReal_sub_mul_I (x : ℝ) :
    Tendsto (fun y : ℝ ↦ 1 / ((x : ℂ) - y * I)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact norm_one_div_ofReal_sub_mul_I_le x hy

/-- `1/(iy) → 0` as `y → ∞`. -/
theorem tendsto_one_div_mul_I :
    Tendsto (fun y : ℝ ↦ 1 / ((y : ℂ) * I)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [norm_div, norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hy.le]
  rfl

/-- The scaling competitor (step C7): if an extremal function, real and bounded by `1` on `ℝ`,
satisfies `|φ(z)| ≤ e^{(π - b) Im z}` on `ℍ` with `b ≥ 0`, then `b = 0`. Otherwise, by
reflection, `φ` has exponential type `σ = max (π - b) (π/2) < π`, and `φ(π z/σ)` would be an
admissible function of smaller mass. -/
theorem eq_zero_of_norm_le_exp {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hup : ∀ z : ℂ, 0 < z.im → ‖φ z‖ ≤ Real.exp ((Real.pi - b) * z.im)) : b = 0 := by
  by_contra hbne
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbne)
  set σ := max (Real.pi - b) (Real.pi / 2)
  have hσpos : 0 < σ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hσπ : σ < Real.pi := max_lt (by linarith) (by linarith [Real.pi_pos])
  have habs : ∀ z : ℂ, ‖φ z‖ ≤ Real.exp (σ * |z.im|) := by
    intro z
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc : 0 < (starRingEnd ℂ z).im := by simpa using h
      have h1 := hup _ hc
      have h2 : φ z = starRingEnd ℂ (φ (starRingEnd ℂ z)) := by
        rw [apply_conj_of_real hφ.1.1.1.1 hreal, Complex.conj_conj]
      rw [h2, Complex.norm_conj]
      refine h1.trans (Real.exp_le_exp.2 ?_)
      rw [abs_of_neg h, conj_im]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hz]
      exact (hle _).trans (Real.one_le_exp (by positivity))
    · refine (hup z h).trans (Real.exp_le_exp.2 ?_)
      rw [abs_of_pos h]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) h.le
  have hσ : HasExpTypeLE φ σ := by
    refine ⟨hφ.1.1.1.1, fun ε hε ↦ ⟨1, fun z ↦ (habs z).trans ?_⟩⟩
    rw [one_mul, Real.exp_le_exp]
    have h1 := abs_im_le_norm z
    have h2 := abs_nonneg z.im
    nlinarith
  set c := Real.pi / σ with hcdef
  have hc : 1 < c := (one_lt_div hσpos).2 hσπ
  have hc0 : 0 < c := zero_lt_one.trans hc
  refine IsExtremal.comp_mul_not_mem_PW hp hφ hc ⟨?_, ?_⟩
  · have h := hσ.comp_mul (c : ℂ)
    rw [norm_real, Real.norm_of_nonneg hc0.le, hcdef, div_mul_cancel₀ _ hσpos.ne'] at h
    exact h
  · have h := hφ.1.1.2.comp_mul_left' hc0.ne'
    simpa [ofReal_mul] using h

end CorrectionLimitAux

open CorrectionLimitAux

/-- The Phragmén–Lindelöf bound `UpperGrowthStatement`: an entire function of exponential type
at most `π` bounded by `1` on `ℝ` satisfies `|f(z)| ≤ e^{π |Im z|}` on `ℂ`. -/
theorem upperGrowth : UpperGrowthStatement := by
  intro f hf h1 z
  rcases le_total 0 z.im with hz | hz
  · rw [abs_of_nonneg hz]
    exact norm_le_exp_mul_im hf h1 hz
  · have hf' : HasExpTypeLE (fun w ↦ f (-w)) Real.pi := hf.comp_neg
    have h1' : ∀ x : ℝ, ‖f (-(x : ℂ))‖ ≤ 1 := fun x ↦ by
      simpa using h1 (-x)
    have := norm_le_exp_mul_im hf' h1' (z := -z) (by simpa using hz)
    rw [abs_of_nonpos hz]
    simpa using this


/-- The imaginary-axis behaviour of an extremal function (steps C3–C8 of the guide): with
`F = π z - i L(z)`, a Pick function by Phragmén–Lindelöf, the Herglotz representation
`F = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ` is rewritten through the finite weight
`f(t) = 1/(1 + t²)` as `F(z) = a + b z + z ∫ f dμ + (1 + z²) ∫ f/(t - z) dμ`; the scaling
competitor gives `b = 0`, and dominated convergence on the imaginary axis gives the limits. -/
theorem imaginaryAxisLog (hH : HerglotzRepresentationInput) (p : ℝ) :
    ImaginaryAxisLogStatement p := by
  intro hp φ L hφ hreal hle hL
  -- C3: `φ = exp L` on `ℍ`
  have hφne : ∀ z ∈ upperHalfPlane, φ z ≠ 0 := fun z hz ↦ by
    rw [← hL.exp_eq z hz]
    exact Complex.exp_ne_zero _
  have hre : ∀ z ∈ upperHalfPlane, (L z).re = Real.log ‖φ z‖ := fun z hz ↦ by
    rw [← hL.exp_eq z hz, Complex.norm_exp, Real.log_exp]
  -- C5: the Pick function and its representation
  set F : ℂ → ℂ := fun z ↦ Real.pi * z - I * L z with hFdef
  have hFd : DifferentiableOn ℂ F upperHalfPlane :=
    (differentiableOn_id.const_mul _).sub (hL.differentiableOn.const_mul I)
  have hFim : ∀ z ∈ upperHalfPlane, (F z).im = Real.pi * z.im - Real.log ‖φ z‖ := by
    intro z hz
    simp [hFdef, hre z hz]
  have hFnn : ∀ z ∈ upperHalfPlane, 0 ≤ (F z).im := by
    intro z hz
    rw [hFim z hz, sub_nonneg, Real.log_le_iff_le_exp (norm_pos_iff.2 (hφne z hz))]
    exact norm_le_exp_mul_im hφ.1.1.1 hle (le_of_lt hz)
  obtain ⟨a, b, μ, hb, hfint, hrep⟩ := hH F hFd hFnn
  set f : ℝ → ℂ := fun t ↦ 1 / (1 + (t : ℂ) ^ 2) with hfdef
  have hfi : Integrable f μ := by
    refine (hfint.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun t ↦ ?_)
    simp [hfdef]
  have hfC : ∀ z ∈ upperHalfPlane, Integrable (fun t : ℝ ↦ f t / ((t : ℂ) - z)) μ := by
    intro z hz
    have := hfi.mul_bdd (c := 1 / z.im) (continuous_inv_ofReal_sub hz).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_inv_ofReal_sub_le hz x)
    simpa [div_eq_mul_inv] using this
  set m : ℂ := ∫ t, f t ∂μ
  set C : ℂ → ℂ := fun z ↦ ∫ t, f t / ((t : ℂ) - z) ∂μ with hC
  set C' : ℂ → ℂ := fun z ↦ ∫ t, f t / ((t : ℂ) - z) ^ 2 ∂μ with hC'
  have hkint : ∀ z ∈ upperHalfPlane,
      Integrable (fun t : ℝ ↦ 1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) μ := by
    intro z hz
    exact ((hfi.mul_const z).add ((hfC z hz).const_mul (1 + z ^ 2))).congr
      (ae_of_all _ fun t ↦ (herglotzKernel_eq hz t).symm)
  set R : ℂ → ℂ := fun z ↦ a + b * z + (z * m + (1 + z ^ 2) * C z) with hR
  have hFR : ∀ z ∈ upperHalfPlane, F z = R z := by
    intro z hz
    rw [hrep z hz, hR]
    congr 1
    rw [integral_congr_ae (ae_of_all _ fun t ↦ herglotzKernel_eq hz t),
      integral_add (hfi.mul_const z) ((hfC z hz).const_mul _), integral_mul_const,
      integral_const_mul, mul_comm _ z]
  -- C6(a): `Im F ≥ b Im z`, hence `|φ(z)| ≤ e^{(π - b) Im z}`, and C7: `b = 0`
  have hFge : ∀ z ∈ upperHalfPlane, b * z.im ≤ (F z).im := by
    intro z hz
    have him := integral_im (hkint z hz)
    simp only [RCLike.im_to_complex] at him
    have h0 : 0 ≤ ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)).im ∂μ :=
      integral_nonneg fun t ↦ im_herglotzKernel_nonneg hz t
    rw [hrep z hz, add_im, ← him]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
    linarith
  have hup : ∀ z : ℂ, 0 < z.im → ‖φ z‖ ≤ Real.exp ((Real.pi - b) * z.im) := by
    intro z hz
    have h1 := hFge z hz
    rw [hFim z hz] at h1
    rw [← Real.exp_log (norm_pos_iff.2 (hφne z hz)), Real.exp_le_exp]
    linarith
  have hb0 : b = 0 := eq_zero_of_norm_le_exp hp hφ hreal hle hb hup
  -- C6(d): derivatives
  have hCd : ∀ z ∈ upperHalfPlane, HasDerivAt C (C' z) z := fun z hz ↦
    hasDerivAt_integral_div_sub hfi continuous_ofReal.aestronglyMeasurable hz
      (ae_of_all _ fun t ↦ im_le_norm_ofReal_sub t z)
  set R' : ℂ → ℂ := fun z ↦ b + (m + (2 * (z * C z) + (1 + z ^ 2) * C' z)) with hR'
  have hRd : ∀ z ∈ upperHalfPlane, HasDerivAt R (R' z) z := by
    intro z hz
    have h1 := ((hasDerivAt_id z).const_mul (b : ℂ)).const_add (a : ℂ)
    have h2 := (hasDerivAt_id z).mul_const m
    have h3 := ((hasDerivAt_pow 2 z).const_add 1).mul (hCd z hz)
    convert h1.add (h2.add h3) using 1
    · rw [hR]
      funext w
      simp only [Pi.add_apply, Pi.mul_apply, id]
    · simp only [hR']
      norm_num
      ring
  have hLR : ∀ w ∈ upperHalfPlane, L w = I * (R w - Real.pi * w) := by
    intro w hw
    have h := hFR w hw
    simp only [hFdef] at h
    linear_combination I * h + L w * I_sq
  have hLd : ∀ z ∈ upperHalfPlane, HasDerivAt L (I * (R' z - Real.pi)) z := by
    intro z hz
    have h := ((hRd z hz).sub ((hasDerivAt_id z).const_mul (Real.pi : ℂ))).const_mul I
    simp only [id, mul_one] at h
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_upperHalfPlane.mem_nhds hz) fun w hw ↦ hLR w hw)
  have hlogd : ∀ z ∈ upperHalfPlane, deriv φ z / φ z = I * (R' z - Real.pi) := by
    intro z hz
    have h := (hLd z hz).cexp
    have h2 : HasDerivAt φ (Complex.exp (L z) * (I * (R' z - Real.pi))) z :=
      h.congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_upperHalfPlane.mem_nhds hz) fun w hw ↦ (hL.exp_eq w hw).symm)
    rw [h2.deriv, hL.exp_eq z hz]
    field_simp [hφne z hz]
  -- the three dominated-convergence limits on the imaginary axis
  have hL1 : Tendsto (fun y : ℝ ↦ C (y * I)) atTop (𝓝 0) := by
    have h := tendsto_integral_mul_of_bdd hfi (h := fun y t ↦ 1 / ((t : ℂ) - y * I))
      (g := fun _ ↦ 0) (K := 1)
      (fun y ↦ (measurable_const.div (Complex.measurable_ofReal.sub_const _)).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop 1] with y hy t
        exact (norm_one_div_ofReal_sub_mul_I_le t (by linarith)).trans
          (by rw [div_le_one (by linarith)]; exact hy))
      (fun t ↦ tendsto_one_div_ofReal_sub_mul_I t)
    simp only [mul_zero, integral_zero] at h
    refine h.congr fun y ↦ ?_
    simp only [hC]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  have hL2 : Tendsto (fun y : ℝ ↦ (y : ℂ) * I * C (y * I)) atTop (𝓝 (-m)) := by
    have h := tendsto_integral_mul_of_bdd hfi (h := fun y t ↦ (y : ℂ) * I / ((t : ℂ) - y * I))
      (g := fun _ ↦ -1) (K := 1)
      (fun y ↦ (measurable_const.div (Complex.measurable_ofReal.sub_const _)).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop 0] with y hy t
        exact norm_mul_I_div_ofReal_sub_le_one t hy)
      (fun t ↦ tendsto_mul_I_div_ofReal_sub t)
    simp only [mul_neg, mul_one, integral_neg] at h
    refine h.congr fun y ↦ ?_
    simp only [hC]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by ring)
  have hL3 : Tendsto (fun y : ℝ ↦ (1 + ((y : ℂ) * I) ^ 2) * C' (y * I)) atTop (𝓝 m) := by
    have h := tendsto_integral_mul_of_bdd hfi
      (h := fun y t ↦ 1 / ((t : ℂ) - y * I) ^ 2 + ((y : ℂ) * I / ((t : ℂ) - y * I)) ^ 2)
      (g := fun _ ↦ 1) (K := 2)
      (fun y ↦ ((measurable_const.div ((Complex.measurable_ofReal.sub_const _).pow_const 2)).add
        ((measurable_const.div (Complex.measurable_ofReal.sub_const _)).pow_const 2)
        ).aestronglyMeasurable)
      (by
        filter_upwards [eventually_ge_atTop 1] with y hy t
        have h1 : ‖1 / ((t : ℂ) - y * I)‖ ≤ 1 :=
          (norm_one_div_ofReal_sub_mul_I_le t (by linarith)).trans
            (by rw [div_le_one (by linarith)]; exact hy)
        have h2 := norm_mul_I_div_ofReal_sub_le_one t (y := y) (by linarith)
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, ← one_div_pow, norm_pow]
        have h3 : ‖1 / ((t : ℂ) - y * I)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
        have h4 : ‖(y : ℂ) * I / ((t : ℂ) - y * I)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
        linarith)
      (fun t ↦ by
        have := ((tendsto_one_div_ofReal_sub_mul_I t).pow 2).add
          ((tendsto_mul_I_div_ofReal_sub t).pow 2)
        simp only [one_div_pow] at this
        simpa using this)
    simp only [mul_one] at h
    refine h.congr fun y ↦ ?_
    simp only [hC']
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [div_pow]
    ring
  have hinv := tendsto_one_div_mul_I
  -- C8
  have hRdiv : Tendsto (fun y : ℝ ↦ R (y * I) / (y * I)) atTop (𝓝 (b : ℂ)) := by
    have h := ((((tendsto_const_nhds (x := (b : ℂ) + m)).add (hinv.const_mul (a : ℂ))).add
      (hL1.mul hinv)).add hL2)
    simp only [mul_zero, add_zero] at h
    rw [show (b : ℂ) + m + -m = b by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hz0 : (y : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hy.ne') I_ne_zero
    simp only [hR]
    generalize (y : ℂ) * I = z at hz0 ⊢
    field_simp
    ring
  have hLdiv : Tendsto (fun y : ℝ ↦ L (y * I) / y) atTop (𝓝 (Real.pi : ℂ)) := by
    have h := (tendsto_const_nhds (x := (Real.pi : ℂ))).sub hRdiv
    rw [hb0, ofReal_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    rw [hLR _ (ofReal_mul_I_mem_upperHalfPlane hy)]
    field_simp
    linear_combination (-(R (y * I)) + Real.pi * y + Real.pi * y * (I - 1)) * I_sq
  refine ⟨?_, hLdiv, ?_⟩
  · have h := (Complex.continuous_re.tendsto _).comp hLdiv
    simp only [Function.comp_def, div_ofReal_re, ofReal_re] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hre _ (ofReal_mul_I_mem_upperHalfPlane hy)]
  · have h := ((tendsto_const_nhds (x := (b : ℂ) + m)).add
      ((hL2.const_mul 2).add hL3)).sub (tendsto_const_nhds (x := (Real.pi : ℂ)))
    have h' := h.const_mul I
    rw [show I * ((b : ℂ) + m + (2 * -m + m) - Real.pi) = -(Real.pi * I) by
      rw [hb0]; push_cast; ring] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [hlogd _ (ofReal_mul_I_mem_upperHalfPlane hy)]
    simp only [hR']
    ring

/-- Lemma 5.2 in the complex form `G_p(iy) → i 𝓜_p / (p π)`, from the differential equation
and `φ'(iy)/φ(iy) → -iπ` (`imaginaryAxisLog`). -/
theorem correctionLimitComplex (hH : HerglotzRepresentationInput) (p : ℝ) :
    CorrectionLimitComplexStatement p := by
  intro hp φ L hφ hreal hle hL hODE
  exact tendsto_cauchyG_of_tendsto_logDeriv hp hφ hODE
    (imaginaryAxisLog hH p hp φ L hφ hreal hle hL).2.2

/-- Lemma 5.2 (`e:lem:correction`): `Im G_p(iy) → 𝓜_p / (p π)`. -/
theorem correctionLimit (hH : HerglotzRepresentationInput) (p : ℝ) :
    CorrectionLimitStatement p := by
  intro hp φ L hφ hreal hle hL hODE
  exact correctionLimit_of_tendsto (correctionLimitComplex hH p hp φ L hφ hreal hle hL hODE)

end PWExtremals
