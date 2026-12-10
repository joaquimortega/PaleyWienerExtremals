/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes

/-!
# Laplace transforms for the amplitudes (§7.1)

Helper results for the planned statements of `PWExtremals.Amplitudes` (guide
`blueprint/modules/Amplitudes.md`, §4.2–§4.4):

* `hasDerivAt_laplace`, `differentiableOn_laplace`: holomorphy of `z ↦ ∫₀^∞ e^{-zt} f(t) dt` on
  `Re z > c₀` when `e^{-xt} ‖f(t)‖` is integrable on `(0, ∞)` for every `x > c₀`;
* `laplace_cpow_mul_exp'`: the Gamma integral `∫₀^∞ e^{-zξ} ξ^{r-1} dξ = Γ(r) z^{-r}` with a
  complex rate (the Gamma step of Lemma 7.1);
* `hasDerivAt_laplacePhase`: `ϱ' = 1 + 𝓛B₁` on `Re z > a`, with `B₁ = kernelOne B`, and the
  bound `‖𝓛B₁(z)‖ ≤ η` on a right half-plane (`exists_norm_laplace_kernelOne_le`);
* reality of `laplacePhase p B` and of `𝓛B₁` on the real axis;
* `amplitudeRepresentation'` ((7.4) on a right half-plane) and `realAmplitude'` (the real form
  of the amplitude identity), with exactly the planned signatures of `amplitudeRepresentation`
  and `realAmplitude`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology ComplexConjugate

namespace PWExtremals.AmplitudesLaplace

/-- `‖e^{-zt}‖ = e^{-(Re z) t}` for real `t`. -/
theorem norm_cexp_neg_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(z * t))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  simp

/-- `t ≤ (2/ε) e^{εt/2}` for `ε > 0`. -/
theorem le_mul_exp_half {ε t : ℝ} (hε : 0 < ε) : t ≤ 2 / ε * Real.exp (ε / 2 * t) := by
  have h := Real.add_one_le_exp (ε / 2 * t)
  have h2 : ε / 2 * t ≤ Real.exp (ε / 2 * t) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith [h2]

/-- `e^{-xt} t ≤ (2/ε) e^{-(c + ε/2) t}` for `t ≥ 0` and `x ≥ c + ε`, `ε > 0`. -/
theorem exp_mul_le {ε t x c : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hx : c + ε ≤ x) :
    Real.exp (-(x * t)) * t ≤ 2 / ε * Real.exp (-((c + ε / 2) * t)) := by
  have h1 : Real.exp (-(x * t)) ≤ Real.exp (-((c + ε) * t)) := by
    apply Real.exp_le_exp.2
    nlinarith
  have h2 := le_mul_exp_half (t := t) hε
  calc Real.exp (-(x * t)) * t ≤ Real.exp (-((c + ε) * t)) * (2 / ε * Real.exp (ε / 2 * t)) :=
        mul_le_mul h1 h2 ht (Real.exp_pos _).le
    _ = 2 / ε * Real.exp (-((c + ε / 2) * t)) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- Holomorphy of the Laplace transform: if `f` is measurable on `(0, ∞)` and `e^{-xt} ‖f(t)‖` is
integrable on `(0, ∞)` for every `x > c₀`, then `z ↦ ∫₀^∞ e^{-zt} f(t) dt` has the derivative
`∫₀^∞ e^{-zt} (-t f(t)) dt` at every `z` with `Re z > c₀`. The hypothesis allows integrable
singularities at `0`, such as `f(t) = t^{r-1}`, `r > 0`. -/
theorem hasDerivAt_laplace {f : ℝ → ℂ} {c₀ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hint : ∀ x : ℝ, c₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖f t‖) (Ioi 0))
    {z : ℂ} (hz : c₀ < z.re) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(w * t)) * f t)
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * (-(t * f t))) z := by
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℝ, 0 < ε ∧ c₀ + 2 * ε = z.re :=
    ⟨(z.re - c₀) / 2, by linarith, by ring⟩
  have hcont : ∀ w : ℂ, Continuous fun t : ℝ ↦ Complex.exp (-(w * t)) := fun w ↦ by fun_prop
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-(w * t)) * f t)
      (volume.restrict (Ioi 0)) := fun w ↦ (hcont w).aestronglyMeasurable.mul hf
  have hint' : ∀ w : ℂ, c₀ < w.re →
      Integrable (fun t : ℝ ↦ Complex.exp (-(w * t)) * f t) (volume.restrict (Ioi 0)) := by
    intro w hw
    refine (hint w.re hw).mono' (hmeas w) ?_
    filter_upwards with t
    rw [norm_mul, norm_cexp_neg_mul_ofReal]
  have hmeas' : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-(z * t)) * (-(t * f t)))
      (volume.restrict (Ioi 0)) :=
    (hcont z).aestronglyMeasurable.mul (continuous_ofReal.aestronglyMeasurable.mul hf).neg
  have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball z ε,
      ‖Complex.exp (-(w * t)) * (-(t * f t))‖ ≤
        2 / ε * (Real.exp (-((c₀ + ε / 2) * t)) * ‖f t‖) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht w hw
    have ht0 : 0 < t := ht
    have hwre : c₀ + ε ≤ w.re := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h2 : |(w - z).re| < ε := lt_of_le_of_lt (Complex.abs_re_le_norm _) hw
      rw [sub_re] at h2
      linarith [abs_lt.1 h2]
    rw [norm_mul, norm_cexp_neg_mul_ofReal, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht0.le, ← mul_assoc]
    calc Real.exp (-(w.re * t)) * t * ‖f t‖
        ≤ (2 / ε * Real.exp (-((c₀ + ε / 2) * t))) * ‖f t‖ :=
          mul_le_mul_of_nonneg_right (exp_mul_le hε ht0.le hwre) (norm_nonneg _)
      _ = 2 / ε * (Real.exp (-((c₀ + ε / 2) * t)) * ‖f t‖) := by ring
  have hderiv : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun w : ℂ ↦ Complex.exp (-(w * t)) * f t)
        (Complex.exp (-(w * t)) * (-(t * f t))) w := by
    filter_upwards with t w _
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w * t)) (-t) w := by
      simpa using ((hasDerivAt_id w).mul_const (t : ℂ)).fun_neg
    convert h1.cexp.mul_const (f t) using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (w : ℂ) (t : ℝ) ↦ Complex.exp (-(w * t)) * f t)
    (F' := fun (w : ℂ) (t : ℝ) ↦ Complex.exp (-(w * t)) * (-(t * f t)))
    (Metric.ball_mem_nhds z hε)
    (Eventually.of_forall hmeas) (hint' z (by linarith)) hmeas' hbound
    ((hint (c₀ + ε / 2) (by linarith)).const_mul _) hderiv).2

/-- The Laplace transform is holomorphic on `Re z > c₀` under the hypotheses of
`hasDerivAt_laplace`. -/
theorem differentiableOn_laplace {f : ℝ → ℂ} {c₀ : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hint : ∀ x : ℝ, c₀ < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖f t‖) (Ioi 0)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-(w * t)) * f t)
      {z | c₀ < z.re} := fun _ hz ↦
  (hasDerivAt_laplace hf hint hz).differentiableAt.differentiableWithinAt

/-- `e^{-xt} t^{r-1}` is integrable on `(0, ∞)` for `r, x > 0`. -/
theorem integrableOn_exp_mul_rpow {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖((t ^ (r - 1) : ℝ) : ℂ)‖) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := r - 1) (b := x)
    (by linarith) one_pos hx
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
  ring_nf

/-- The Gamma integral with a positive real rate:
`∫₀^∞ e^{-xξ} ξ^{r-1} dξ = Γ(r) x^{-r}` for `r, x > 0`. -/
theorem laplace_rpow_ofReal {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((x : ℂ) * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * (x : ℂ) ^ (-(r : ℂ)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hr hx
  have hl : ∫ ξ in Ioi (0 : ℝ), Complex.exp (-((x : ℂ) * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      ((∫ ξ in Ioi (0 : ℝ), ξ ^ (r - 1) * Real.exp (-(x * ξ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun ξ _ ↦ ?_)
    push_cast
    ring
  rw [hl, h, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Complex.ofReal_mul,
    Complex.ofReal_cpow hx.le]
  push_cast
  ring

/-- The Gamma step of Lemma 7.1 (planned theorem `laplace_cpow_mul_exp`):
`∫₀^∞ e^{-zξ} ξ^{r-1} dξ = Γ(r) z^{-r}` for `r > 0` and `Re z > 0` (principal power). Both sides
are holomorphic on the right half-plane and agree on `(0, ∞)`. -/
theorem laplace_cpow_mul_exp' {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * z ^ (-(r : ℂ)) := by
  set U : Set ℂ := {w | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hf : AnalyticOnNhd ℂ (fun w : ℂ ↦
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(w * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ)) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUo
    have hm : AEStronglyMeasurable (fun t : ℝ ↦ ((t ^ (r - 1) : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := by
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine continuous_ofReal.comp_continuousOn ?_
      exact fun t ht ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))).continuousWithinAt
    exact (hasDerivAt_laplace (c₀ := 0) hm (fun x hx ↦ integrableOn_exp_mul_rpow hr hx)
      hw).differentiableAt.differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun w : ℂ ↦ (Real.Gamma r : ℂ) * w ^ (-(r : ℂ))) U := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hUo
    have hw' : w ∈ slitPlane := Or.inl hw
    exact ((differentiableAt_id.cpow_const hw').const_mul _).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), (∫ ξ in Ioi (0 : ℝ),
      Complex.exp (-(w * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ)) = (Real.Gamma r : ℂ) * w ^ (-(r : ℂ)) := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_ofReal.tendsto 1)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)] with x hx
    exact laplace_rpow_ofReal hr hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [hU]) hfreq hz

/-- A Laplace kernel is continuous on the real line. -/
theorem kernel_continuous {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    Continuous fun t : ℝ ↦ B t :=
  hB.differentiableOn.continuousOn.comp_continuous continuous_ofReal
    (fun t ↦ by simp [horizontalStrip, Real.pi_pos])

/-- The exponential bound of a Laplace kernel on the real line. -/
theorem kernel_bound {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∀ t : ℝ, ‖B t‖ ≤ C * Real.exp ((a + ε) * |t|) := by
  obtain ⟨C, hC⟩ := hB.bound ε hε Real.pi Real.pi_pos (by linarith [Real.pi_pos])
  exact ⟨C, fun t ↦ by simpa using hC t (by simp [Real.pi_pos.le])⟩

/-- `e^{-xt} ‖B(t)‖` is integrable on `(0, ∞)` for `x > a`. -/
theorem kernel_integrableOn {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) {x : ℝ}
    (hx : a < x) : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * ‖B t‖) (Ioi 0) := by
  obtain ⟨C, hC⟩ := kernel_bound hB (ε := (x - a) / 2) (by linarith)
  have hi : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-((x - a) / 2) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul C
  refine hi.mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(x * t))).mul
      (kernel_continuous hB).norm).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
    calc Real.exp (-(x * t)) * ‖B t‖
        ≤ Real.exp (-(x * t)) * (C * Real.exp ((a + (x - a) / 2) * |t|)) :=
          mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le
      _ = C * Real.exp (-((x - a) / 2) * t) := by
          rw [abs_of_pos ht0, mul_left_comm, ← Real.exp_add]; ring_nf

/-- The derivative of the phase `laplacePhase p B` on `Re z > a`: `1 + 𝓛B₁(z)`, where
`B₁ = kernelOne B`. -/
theorem hasDerivAt_laplacePhase {p a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) {z : ℂ}
    (hz : a < z.re) :
    HasDerivAt (laplacePhase p B)
      (1 + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ) z := by
  have hL := hasDerivAt_laplace (f := fun t : ℝ ↦ B t) (c₀ := a)
    (kernel_continuous hB).aestronglyMeasurable (fun x hx ↦ kernel_integrableOn hB hx) hz
  have hfun : laplacePhase p B = fun w : ℂ ↦
      w + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(w * ξ)) * B ξ := by
    funext w
    simp [laplacePhase, neg_mul]
  rw [hfun]
  exact (((hasDerivAt_id z).add_const _).sub_const _).add hL

/-- The bound `‖𝓛B₁(z)‖ ≤ C/(Re z - a - ε)²` for `B₁ = kernelOne B`. -/
theorem norm_laplace_kernelOne_le {a : ℝ} {B : ℂ → ℂ} {ε C : ℝ}
    (hC : ∀ t : ℝ, ‖B t‖ ≤ C * Real.exp ((a + ε) * |t|)) {z : ℂ} (hz : a + ε < z.re) :
    ‖∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ‖ ≤
      C / (z.re - a - ε) ^ 2 := by
  set y := z.re - a - ε with hy
  have hy0 : 0 < y := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ C * (t ^ ((2 : ℝ) - 1) * Real.exp (-(y * t))))
      (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (2 : ℝ) - 1) (b := y)
      (by norm_num) one_pos hy0
    refine IntegrableOn.congr_fun (Integrable.const_mul this C) (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    ring_nf
  have hval : ∫ t in Ioi (0 : ℝ), C * (t ^ ((2 : ℝ) - 1) * Real.exp (-(y * t))) =
      C / y ^ 2 := by
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hy0, Real.Gamma_two,
      one_div, Real.inv_rpow hy0.le, Real.rpow_two]
    field_simp
  rw [← hval]
  refine norm_integral_le_of_norm_le hint ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 : 0 < t := ht
  rw [norm_mul, norm_cexp_neg_mul_ofReal, kernelOne, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht0.le]
  have hBt := hC t
  rw [abs_of_pos ht0] at hBt
  have he : Real.exp (-(y * t)) = Real.exp (-(z.re * t)) * Real.exp ((a + ε) * t) := by
    rw [← Real.exp_add, hy]
    ring_nf
  calc Real.exp (-(z.re * t)) * (t * ‖B t‖)
      ≤ Real.exp (-(z.re * t)) * (t * (C * Real.exp ((a + ε) * t))) := by gcongr
    _ = C * (t ^ ((2 : ℝ) - 1) * Real.exp (-(y * t))) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, he]
        ring

/-- For every `η > 0`, `‖𝓛B₁(z)‖ ≤ η` on a right half-plane. -/
theorem exists_norm_laplace_kernelOne_le {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    {η : ℝ} (hη : 0 < η) : ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      ‖∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ‖ ≤ η := by
  obtain ⟨C, hC⟩ := kernel_bound hB one_pos
  set M := max 1 (C / η)
  refine ⟨a + 1 + M, fun z hz ↦ ?_⟩
  have h1 : 1 ≤ M := le_max_left _ _
  have h2 : C ≤ η * M := by
    have := le_max_right 1 (C / η)
    rw [div_le_iff₀ hη] at this
    linarith
  have hy : M < z.re - a - 1 := by linarith
  refine (norm_laplace_kernelOne_le hC (by linarith)).trans ?_
  rw [div_le_iff₀ (by nlinarith [hy])]
  have hyy : z.re - a - 1 ≤ (z.re - a - 1) ^ 2 := by nlinarith [hy]
  nlinarith [hy, hyy, h1, h2]

/-- The Laplace transform at a real point of a function real on the real line is real. -/
theorem laplace_im_eq_zero {g : ℂ → ℂ} (hg : ∀ ξ, g (conj ξ) = conj (g ξ)) (x : ℝ) :
    (∫ ξ in Ioi (0 : ℝ), Complex.exp (-((x : ℂ) * ξ)) * g ξ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun ξ _ ↦ ?_)
  rw [map_mul, ← Complex.exp_conj, ← Complex.conj_ofReal ξ, ← hg]
  simp

/-- `laplacePhase p B` is real on the real line. -/
theorem laplacePhase_im_eq_zero {p a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) (x : ℝ) :
    (laplacePhase p B x).im = 0 := by
  have h := laplace_im_eq_zero hB.conj_apply x
  simp only [laplacePhase, neg_mul] at h ⊢
  simp [h]

/-- The algebra behind (7.4): `α/(2i) z^{-2/p} (e^{iπz} A_+(z) - e^{-iπz} A_-(z))
= α z^{-2/p} ρ'(z)^{-1/p} sin(πρ(z))`. -/
theorem amplitude_combination (p : ℝ) (ρ : ℂ → ℂ) (z : ℂ) :
    alphaP p / (2 * I) * z ^ (-(2 / p : ℂ)) *
        (Complex.exp (Real.pi * I * z) * amplitude p ρ 1 z -
          Complex.exp (-(Real.pi * I * z)) * amplitude p ρ (-1) z) =
      alphaP p * z ^ (-(2 / p : ℂ)) * deriv ρ z ^ (-(1 / p : ℂ)) *
        Complex.sin (Real.pi * ρ z) := by
  have e1 : Complex.exp (Real.pi * I * z) * Complex.exp (1 * Real.pi * I * (ρ z - z)) =
      Complex.exp (Real.pi * ρ z * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(Real.pi * I * z)) * Complex.exp (-1 * Real.pi * I * (ρ z - z)) =
      Complex.exp (-(Real.pi * ρ z) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [amplitude]
  rw [show Complex.exp (Real.pi * I * z) * (deriv ρ z ^ (-(1 / p : ℂ)) *
      Complex.exp (1 * Real.pi * I * (ρ z - z))) -
      Complex.exp (-(Real.pi * I * z)) * (deriv ρ z ^ (-(1 / p : ℂ)) *
      Complex.exp (-1 * Real.pi * I * (ρ z - z))) =
      deriv ρ z ^ (-(1 / p : ℂ)) * (Complex.exp (Real.pi * I * z) *
        Complex.exp (1 * Real.pi * I * (ρ z - z)) - Complex.exp (-(Real.pi * I * z)) *
        Complex.exp (-1 * Real.pi * I * (ρ z - z))) by ring, e1, e2, Complex.sin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The right half-plane `{z : a < Re z}` is open. -/
theorem isOpen_re_gt (a : ℝ) : IsOpen {z : ℂ | a < z.re} :=
  isOpen_lt continuous_const continuous_re

/-- `ρ` agrees with `laplacePhase p B` near every point of `Re z > a`. -/
theorem eventuallyEq_laplacePhase {p a : ℝ} {ρ B : ℂ → ℂ}
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) {z : ℂ} (hz : a < z.re) :
    ρ =ᶠ[𝓝 z] laplacePhase p B :=
  Filter.eventually_of_mem ((isOpen_re_gt a).mem_nhds hz) fun w hw ↦ hρ w hw

/-- A phase with a Laplace representation is holomorphic on `Re z > a`. -/
theorem differentiableOn_of_laplace {p a : ℝ} {ρ B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) :
    DifferentiableOn ℂ ρ {z | a < z.re} := fun _ hz ↦
  ((hasDerivAt_laplacePhase hB hz).differentiableAt.congr_of_eventuallyEq
    (eventuallyEq_laplacePhase hρ hz)).differentiableWithinAt

/-- `ρ'(z) = 1 + 𝓛B₁(z)` on `Re z > a` for a phase with a Laplace representation. -/
theorem deriv_eq_of_laplace {p a : ℝ} {ρ B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) {z : ℂ} (hz : a < z.re) :
    deriv ρ z = 1 + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ := by
  rw [(eventuallyEq_laplacePhase hρ hz).deriv_eq, (hasDerivAt_laplacePhase hB hz).deriv]

/-- If `‖w‖ ≤ η < 1`, then `1 - η ≤ Re (1 + w)`. -/
theorem sub_le_re_one_add {w : ℂ} {η : ℝ} (hw : ‖w‖ ≤ η) : 1 - η ≤ (1 + w).re := by
  rw [add_re, one_re]
  have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1
  linarith

/-- The half-plane form (7.4) of the amplitude identity (planned theorem
`amplitudeRepresentation`): on `Re z > σ` both `φ` and `α_p z^{-2/p} ρ'^{-1/p} sin(πρ)` are
holomorphic (there `ρ' = 1 + 𝓛B₁` lies in the disc `|w - 1| ≤ 1/2`), and they agree on the
quadrant `{Re z > R, Im z > 0} ⊆ Ω`. The hypothesis `0 < p` is not needed. -/
theorem amplitudeRepresentation' {p a : ℝ} (_hp : 0 < p) {φ ρ B : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : Differentiable ℂ φ) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeIdentityStatement p φ ρ Ω)
    (hΩ : ∃ R : ℝ, {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ Ω) :
    AmplitudeRepresentationStatement p φ ρ := by
  obtain ⟨R, hR⟩ := hΩ
  obtain ⟨σ₁, hσ₁⟩ := exists_norm_laplace_kernelOne_le hB (η := 1 / 2) (by norm_num)
  set σ := max (max R a) (max σ₁ 0)
  have hRσ : R ≤ σ := le_trans (le_max_left _ _) (le_max_left _ _)
  have haσ : a ≤ σ := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1σ : σ₁ ≤ σ := le_trans (le_max_left _ _) (le_max_right _ _)
  have h0σ : 0 ≤ σ := le_trans (le_max_right _ _) (le_max_right _ _)
  set g : ℂ → ℂ := fun w ↦ alphaP p * w ^ (-(2 / p : ℂ)) * deriv ρ w ^ (-(1 / p : ℂ)) *
    Complex.sin (Real.pi * ρ w)
  have hρd := differentiableOn_of_laplace hB hρ
  have hρ'd : DifferentiableOn ℂ (deriv ρ) {w | a < w.re} := hρd.deriv (isOpen_re_gt a)
  have hgd : DifferentiableOn ℂ g {w | σ < w.re} := by
    intro w hw
    have hw' : σ < w.re := hw
    have hwa : a < w.re := by linarith
    have hslit1 : w ∈ slitPlane := Or.inl (by linarith)
    have hslit2 : deriv ρ w ∈ slitPlane := by
      refine Or.inl ?_
      rw [deriv_eq_of_laplace hB hρ hwa]
      linarith [sub_le_re_one_add (hσ₁ w (by linarith))]
    have hρw : DifferentiableAt ℂ ρ w := (hρd w hwa).differentiableAt
      ((isOpen_re_gt a).mem_nhds hwa)
    have hρ'w : DifferentiableAt ℂ (deriv ρ) w := (hρ'd w hwa).differentiableAt
      ((isOpen_re_gt a).mem_nhds hwa)
    exact ((((differentiableAt_id.cpow_const hslit1).const_mul _).mul
      (hρ'w.cpow_const hslit2)).mul ((hρw.const_mul _).csin)).differentiableWithinAt
  have hV : IsOpen {z : ℂ | R < z.re ∧ 0 < z.im} :=
    (isOpen_re_gt R).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im)
  have heq : EqOn φ g {w | σ < w.re} := by
    refine (hφ.differentiableOn.analyticOnNhd (isOpen_re_gt σ)).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd (isOpen_re_gt σ)) (convex_halfSpace_re_gt σ).isPreconnected
      (z₀ := ((σ + 1 : ℝ) : ℂ) + I) (by simp) ?_
    filter_upwards [hV.mem_nhds (show ((σ + 1 : ℝ) : ℂ) + I ∈ {z : ℂ | R < z.re ∧ 0 < z.im} by
      simp only [mem_ofPred_eq, add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im,
        zero_add, zero_lt_one, and_true]
      linarith)] with w hw
    exact hA w (hR hw)
  refine ⟨σ, fun z hz ↦ ?_⟩
  rw [amplitude_combination]
  exact heq hz

/-- The real form of the amplitude identity with the sign claim (planned theorem
`realAmplitude`): for large real `x`, `ρ(x)` and `ρ'(x) = 1 + 𝓛B₁(x)` are real,
`ρ'(x) ≥ 3/4 > 1/2`, and (7.4) reduces to `φ(x) = α_p x^{-2/p} ρ'(x)^{-1/p} sin(πρ(x))`.
The hypothesis `0 < p` is not needed. -/
theorem realAmplitude' {p a : ℝ} (_hp : 0 < p) {φ ρ B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) : RealAmplitudeStatement p φ ρ := by
  obtain ⟨σ₀, hσ₀⟩ := hA
  obtain ⟨σ₁, hσ₁⟩ := exists_norm_laplace_kernelOne_le hB (η := 1 / 4) (by norm_num)
  refine ⟨max (max σ₀ a) (max σ₁ 0), fun x hx ↦ ?_⟩
  have h0 : σ₀ < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have ha : a < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1 : σ₁ < x := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxre : a < (x : ℂ).re := by simpa using ha
  have hd := deriv_eq_of_laplace hB hρ hxre
  have him1 : (ρ x).im = 0 := by rw [hρ x hxre]; exact laplacePhase_im_eq_zero hB x
  have him2 : (deriv ρ x).im = 0 := by
    rw [hd, add_im, one_im, laplace_im_eq_zero (kernelOne_conj hB.conj_apply) x, add_zero]
  have hre : 1 / 2 < (deriv ρ x).re := by
    rw [hd]
    linarith [sub_le_re_one_add (hσ₁ x (by simpa using h1))]
  refine ⟨him1, him2, hre, ?_⟩
  rw [hσ₀ x (by simpa using h0), amplitude_combination]
  set u := (ρ x).re
  set d := (deriv ρ x).re
  have e1 : ρ x = (u : ℂ) := Complex.ext (by simp [u]) (by simp [him1])
  have e2 : deriv ρ x = (d : ℂ) := Complex.ext (by simp [d]) (by simp [him2])
  have hd0 : 0 ≤ d := by linarith
  rw [e1, e2, show (-(2 / p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) by push_cast; ring,
    show (-(1 / p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_cpow hd0]
  push_cast
  ring

end PWExtremals.AmplitudesLaplace
