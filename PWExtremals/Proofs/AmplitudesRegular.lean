/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes

/-!
# Regularity of the functions `T_±` of Lemma 7.1

Helper results for the proofs of `AmpTRegularStatement` and `AmpTEntireStatement` (Lemma 7.1 and
§7.3 of the paper, guide `blueprint/modules/Amplitudes.md`, §4.4 steps 1–4 and 9).

* Holomorphy: on an open set `U` that is star-shaped with respect to `0` (`IsSegmentStar`), the
  segment convolutions, the iterated convolutions `convPow`, the series `expSeries`, `binomSeries`,
  the kernels `ampKernel` and the functions `ampT` are holomorphic whenever `B` is. The parametric
  integrals over `[0, 1]` are handled by `differentiableOn_intervalIntegral` (Cauchy estimates for
  the derivative of the integrand), the series by the Weierstrass M-test on small balls.
* Growth: on a star-shaped set `S` with a nonnegative weight `w` satisfying
  `w(tξ) + w((1-t)ξ) ≤ w(ξ)`, a bound `‖B ξ‖ ≤ C e^{w(ξ)}` gives
  `‖ampT p s B ξ‖ ≤ K e^{c‖ξ‖ + w(ξ)}` (`exists_norm_ampT_le`).
* The two instances: the strip `|Im ξ| < 2π` with `w = (max a 0 + 1)|Re ξ|` (`ampTRegular'`) and
  `ℂ` with `w = c'‖ξ‖` (`ampTEntire'`).
-/

@[expose] public noncomputable section

namespace PWExtremals.AmplitudesRegular

open MeasureTheory Complex Set Filter Topology Metric

/-! ### Binomial coefficients -/

/-- The `ℤ`-polynomial `descPochhammer` evaluated in `ℂ`. -/
theorem descPochhammer_eval_eq (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval a = (descPochhammer ℂ n).eval a := by
  rw [← Polynomial.aeval_eq_smeval, ← descPochhammer_map (algebraMap ℤ ℂ), Polynomial.eval_map,
    Polynomial.aeval_def]

/-- `‖a (a - 1) ⋯ (a - n + 1)‖ ≤ n! (1 + ‖a‖)^n`. -/
theorem norm_descPochhammer_eval_le (a : ℂ) (n : ℕ) :
    ‖(descPochhammer ℂ n).eval a‖ ≤ n.factorial * (1 + ‖a‖) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, norm_mul, Nat.factorial_succ, pow_succ]
    have h1 : ‖a - n‖ ≤ (n + 1) * (1 + ‖a‖) := by
      calc ‖a - n‖ ≤ ‖a‖ + ‖(n : ℂ)‖ := norm_sub_le _ _
        _ = ‖a‖ + n := by simp
        _ ≤ (n + 1) * (1 + ‖a‖) := by nlinarith [norm_nonneg a]
    calc ‖(descPochhammer ℂ n).eval a‖ * ‖a - n‖
        ≤ (n.factorial * (1 + ‖a‖) ^ n) * ((n + 1) * (1 + ‖a‖)) :=
          mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; ring

/-- `‖binom(a, n)‖ ≤ (1 + ‖a‖)^n` for complex `a`. -/
theorem norm_choose_le (a : ℂ) (n : ℕ) : ‖Ring.choose a n‖ ≤ (1 + ‖a‖) ^ n := by
  rw [Ring.choose_eq_smul, descPochhammer_eval_eq, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [inv_mul_le_iff₀ hf]
  exact norm_descPochhammer_eval_le a n

/-! ### Parametric integrals over `[0, 1]` -/

/-- Holomorphy of the weighted parametric integral `ξ ↦ ∫₀¹ w(t) H(ξ, t) dt` on an open set `U`,
for an integrable weight `w` and `H` jointly continuous on `U × [0, 1]` and holomorphic in `ξ`. -/
theorem differentiableOn_intervalIntegral {U : Set ℂ} (hU : IsOpen U) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume 0 1) {H : ℂ → ℝ → ℂ}
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun ξ ↦ H ξ t) U)
    (hc : ContinuousOn (fun q : ℂ × ℝ ↦ H q.1 q.2) (U ×ˢ Icc 0 1)) :
    DifferentiableOn ℂ (fun ξ ↦ ∫ t in (0 : ℝ)..1, (w t : ℂ) * H ξ t) U := by
  intro ξ₀ hξ₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
  set r := ε / 3 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall ξ₀ (2 * r) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hbU : ball ξ₀ r ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans hcb
  obtain ⟨M, hM⟩ := ((isCompact_closedBall ξ₀ (2 * r)).prod
    isCompact_Icc).exists_bound_of_continuousOn (hc.mono (prod_mono hcb subset_rfl))
  have hIoc : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hcont : ∀ ξ ∈ U, ContinuousOn (fun t ↦ H ξ t) (Icc 0 1) := fun ξ hξ ↦
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht ↦ ⟨hξ, ht⟩)
  have hmeasH : ∀ ξ ∈ U,
      AEStronglyMeasurable (fun t ↦ H ξ t) (volume.restrict (uIoc 0 1)) := fun ξ hξ ↦ by
    rw [hIoc]
    exact ((hcont ξ hξ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hwm : AEStronglyMeasurable (fun t ↦ (w t : ℂ)) (volume.restrict (uIoc 0 1)) := by
    rw [hIoc]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable hw.1.aestronglyMeasurable
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ ball ξ₀ r,
      ‖deriv (fun ζ ↦ H ζ t) ξ‖ ≤ M / r := by
    intro t ht ξ hξ
    have hsub : closedBall ξ r ⊆ closedBall ξ₀ (2 * r) := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      rw [mem_ball] at hξ
      linarith [dist_triangle z ξ ξ₀]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball ξ hr.ne']
      exact (hH t ht).mono (hsub.trans hcb)
    · intro z hz
      exact hM (z, t) ⟨hsub (sphere_subset_closedBall hz), ht⟩
  have hmeasD : AEStronglyMeasurable (fun t ↦ deriv (fun ζ ↦ H ζ t) ξ₀)
      (volume.restrict (uIoc 0 1)) := by
    set h : ℕ → ℂ := fun n ↦ ((r / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hh_def
    have hpos : ∀ n : ℕ, 0 < r / 2 * (1 / ((n : ℝ) + 1)) := fun n ↦ by positivity
    have hle : ∀ n : ℕ, r / 2 * (1 / ((n : ℝ) + 1)) ≤ r / 2 := fun n ↦ by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      nlinarith
    have hh : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2))
        rw [mul_zero] at this
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        rw [Complex.ofReal_zero] at h2
        exact h2
      · simp only [mem_compl_iff, mem_singleton_iff, hh_def, Complex.ofReal_eq_zero]
        exact (hpos n).ne'
    have hmem : ∀ n, ξ₀ + h n ∈ U := fun n ↦ hbU (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hh_def, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      linarith [hle n])
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t ↦ (h n)⁻¹ • (H (ξ₀ + h n) t - H ξ₀ t)) (fun n ↦ ?_) ?_
    · exact ((hmeasH _ (hmem n)).sub (hmeasH _ hξ₀)).const_smul (h n)⁻¹
    · rw [hIoc]
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
      have hd : HasDerivAt (fun ζ ↦ H ζ t) (deriv (fun ζ ↦ H ζ t) ξ₀) ξ₀ :=
        ((hH t (Ioc_subset_Icc_self ht)).differentiableAt (hU.mem_nhds hξ₀)).hasDerivAt
      exact hd.tendsto_slope_zero.comp hh
  have hwi : IntervalIntegrable (fun t ↦ (w t : ℂ)) volume 0 1 :=
    ⟨hw.1.ofReal, hw.2.ofReal⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun ξ t ↦ (w t : ℂ) * H ξ t)
    (F' := fun ξ t ↦ (w t : ℂ) * deriv (fun ζ ↦ H ζ t) ξ)
    (bound := fun t ↦ |w t| * (M / r)) (x₀ := ξ₀) (s := ball ξ₀ r) (μ := volume)
    (a := 0) (b := 1) (ball_mem_nhds ξ₀ hr)
    (Filter.mem_of_superset (hU.mem_nhds hξ₀) fun ξ hξ ↦ hwm.mul (hmeasH ξ hξ))
    (hwi.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hcont ξ₀ hξ₀))
    (hwm.mul hmeasD)
    (Eventually.of_forall fun t ht ξ hξ ↦ by
      rw [hIoc] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hderiv t (Ioc_subset_Icc_self ht) ξ hξ) (abs_nonneg _))
    (hw.abs.mul_const _)
    (Eventually.of_forall fun t ht ξ hξ ↦ by
      rw [hIoc] at ht
      exact (((hH t (Ioc_subset_Icc_self ht)).differentiableAt
        (hU.mem_nhds (hbU hξ))).hasDerivAt.const_mul _))
  exact key.2.differentiableAt.differentiableWithinAt

/-! ### Star-shaped sets and holomorphy of the convolutions -/

/-- The point `(1 - t) ξ` lies in a segment-star set with `ξ`. -/
theorem one_sub_mul_mem_of_isSegmentStar {S : Set ℂ} (hS : IsSegmentStar S) {ξ : ℂ} (hξ : ξ ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - (t : ℂ)) * ξ ∈ S := by
  have := hS ξ hξ (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
  simpa using this

/-- The open strip `|Im ξ| < c` is open. -/
theorem isOpen_horizontalStrip (c : ℝ) : IsOpen (horizontalStrip c) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- The open strip `|Im ξ| < c` is star-shaped with respect to `0`. -/
theorem isSegmentStar_horizontalStrip (c : ℝ) : IsSegmentStar (horizontalStrip c) := by
  intro ξ hξ t ht0 ht1
  change |ξ.im| < c at hξ
  change |((t : ℂ) * ξ).im| < c
  rw [im_ofReal_mul, abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg ξ.im]

/-- The closed strip `|Im ξ| ≤ δ` is star-shaped with respect to `0`. -/
theorem isSegmentStar_closedStrip (δ : ℝ) : IsSegmentStar {ξ : ℂ | |ξ.im| ≤ δ} := by
  intro ξ hξ t ht0 ht1
  change |ξ.im| ≤ δ at hξ
  change |((t : ℂ) * ξ).im| ≤ δ
  rw [im_ofReal_mul, abs_mul, abs_of_nonneg ht0]
  nlinarith [abs_nonneg ξ.im]

/-- `ℂ` is star-shaped with respect to `0`. -/
theorem isSegmentStar_univ : IsSegmentStar (univ : Set ℂ) := fun _ _ _ _ _ ↦ mem_univ _

/-- Joint continuity of `(ξ, t) ↦ f(tξ)` on `U × [0, 1]`. -/
theorem continuousOn_comp_mul {U : Set ℂ} (hS : IsSegmentStar U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) :
    ContinuousOn (fun q : ℂ × ℝ ↦ f (q.2 * q.1)) (U ×ˢ Icc 0 1) :=
  hf.comp (by fun_prop) fun q hq ↦ hS q.1 hq.1 q.2 hq.2.1 hq.2.2

/-- Joint continuity of `(ξ, t) ↦ f((1-t)ξ)` on `U × [0, 1]`. -/
theorem continuousOn_comp_one_sub_mul {U : Set ℂ} (hS : IsSegmentStar U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) :
    ContinuousOn (fun q : ℂ × ℝ ↦ f ((1 - q.2) * q.1)) (U ×ˢ Icc 0 1) :=
  hf.comp (by fun_prop) fun q hq ↦ one_sub_mul_mem_of_isSegmentStar hS hq.1 hq.2

/-- Segment convolutions of holomorphic functions on an open star-shaped set are holomorphic. -/
theorem differentiableOn_segConv {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (segConv f g) U := by
  have h := differentiableOn_intervalIntegral hU (w := fun _ ↦ 1) intervalIntegrable_const
    (H := fun ξ t ↦ f (t * ξ) * g ((1 - t) * ξ))
    (fun t ht ↦ (hf.comp (by fun_prop) fun ξ hξ ↦ hS ξ hξ t ht.1 ht.2).mul
      (hg.comp (by fun_prop) fun ξ hξ ↦ one_sub_mul_mem_of_isSegmentStar hS hξ ht))
    ((continuousOn_comp_mul hS hf.continuousOn).mul
      (continuousOn_comp_one_sub_mul hS hg.continuousOn))
  have : segConv f g = fun ξ ↦ ξ * ∫ t in (0 : ℝ)..1,
      ((1 : ℝ) : ℂ) * (f (t * ξ) * g ((1 - t) * ξ)) := by
    funext ξ; simp [segConv]
  rw [this]
  exact differentiableOn_id.mul h

/-- Iterated convolutions of a holomorphic function on an open star-shaped set are
holomorphic. -/
theorem differentiableOn_convPow {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (convPow f n) U := by
  induction n with
  | zero => exact hf
  | succ n ih => exact differentiableOn_segConv hU hS ih hf

/-- Near each point of an open star-shaped set, the iterated convolutions of a continuous
function satisfy `‖f^{*(n+1)}(ξ)‖ ≤ C^{n+1} R^n / n!`. -/
theorem exists_norm_convPow_le_local {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {f : ℂ → ℂ} (hf : ContinuousOn f U) {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ U) :
    ∃ r > 0, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ball ξ₀ r ⊆ U ∧
      ∀ n : ℕ, ∀ ξ ∈ ball ξ₀ r, ‖convPow f n ξ‖ ≤ C ^ (n + 1) * R ^ n / n.factorial := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ξ₀ hξ₀
  set r := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall ξ₀ r ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  set K := (fun q : ℝ × ℂ ↦ (q.1 : ℂ) * q.2) '' (Icc 0 1 ×ˢ closedBall ξ₀ r)
  have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact hS q.2 (hcb hq.2) q.1 hq.1.1 hq.1.2
  have hKS : IsSegmentStar K := by
    rintro _ ⟨q, hq, rfl⟩ t ht0 ht1
    refine ⟨(t * q.1, q.2), ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.1, hq.1.2]⟩, hq.2⟩, ?_⟩
    simp only [ofReal_mul]
    ring
  have hbK : ball ξ₀ r ⊆ K := fun ξ hξ ↦ ⟨(1, ξ), ⟨⟨zero_le_one, le_rfl⟩,
    ball_subset_closedBall hξ⟩, by simp⟩
  obtain ⟨C₀, hC₀⟩ := hKc.exists_bound_of_continuousOn (hf.mono hKU)
  set C := max C₀ 0
  refine ⟨r, hr, C, ‖ξ₀‖ + r, le_max_right _ _, by positivity,
    ball_subset_closedBall.trans hcb, fun n ξ hξ ↦ ?_⟩
  have hfK : ∀ ξ ∈ K, ‖f ξ‖ ≤ C * Real.exp ((fun _ : ℂ ↦ (0 : ℝ)) ξ) := fun ξ hξ ↦ by
    simp only [Real.exp_zero, mul_one]
    exact (hC₀ ξ hξ).trans (le_max_left _ _)
  have h := norm_convPow_le hKS (fun _ _ _ _ _ ↦ by simp) (le_max_right C₀ 0) hfK n ξ (hbK hξ)
  simp only [Real.exp_zero, mul_one] at h
  refine h.trans ?_
  have hξn : ‖ξ‖ ≤ ‖ξ₀‖ + r := by
    have := norm_le_norm_add_norm_sub' ξ ξ₀
    rw [mem_ball, dist_eq_norm] at hξ
    linarith
  gcongr

/-- Weierstrass M-test for convolution series: if `‖c n‖ ≤ A q^n`, then
`ξ ↦ ∑ c n f^{*(n+1)}(ξ)` is holomorphic on an open star-shaped set where `f` is. -/
theorem differentiableOn_tsum_convPow {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℕ → ℂ} {A q : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ A * q ^ n) :
    DifferentiableOn ℂ (fun ξ ↦ ∑' n, c n * convPow f n ξ) U := by
  intro ξ₀ hξ₀
  obtain ⟨r, hr, C, R, -, -, hbU, hb⟩ := exists_norm_convPow_le_local hU hS hf.continuousOn hξ₀
  have hsum : Summable fun n : ℕ ↦ A * q ^ n * (C ^ (n + 1) * R ^ n / n.factorial) := by
    have := (Real.summable_pow_div_factorial (q * C * R)).mul_left (A * C)
    refine this.congr fun n ↦ ?_
    rw [mul_pow, mul_pow, pow_succ]
    ring
  have hd : DifferentiableOn ℂ (fun ξ ↦ ∑' n, c n * convPow f n ξ) (ball ξ₀ r) :=
    differentiableOn_tsum_of_summable_norm hsum
      (fun n ↦ (differentiableOn_const _ |>.mul (differentiableOn_convPow hU hS hf n)).mono hbU)
      isOpen_ball fun n ξ hξ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hc n) (hb n ξ hξ) (norm_nonneg _) ((norm_nonneg _).trans (hc n))
  exact (hd.differentiableAt (ball_mem_nhds ξ₀ hr)).differentiableWithinAt

/-! ### Coefficient bounds -/

/-- Coefficient bound for `e_±`: `‖(sπi)^{n+1}/(n+1)!‖ ≤ (‖s‖π) (‖s‖π)^n`. -/
theorem norm_expCoeff_le (s : ℂ) (n : ℕ) :
    ‖(s * Real.pi * I) ^ (n + 1) / (n + 1).factorial‖ ≤
      (‖s‖ * Real.pi) * (‖s‖ * Real.pi) ^ n := by
  rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, ← pow_succ']
  have h1 : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  exact div_le_self (by positivity) h1

/-- Coefficient bound for `d`: `‖binom(-1/p, n+1)‖ ≤ (1 + ‖1/p‖) (1 + ‖1/p‖)^n`. -/
theorem norm_binomCoeff_le (p : ℝ) (n : ℕ) :
    ‖Ring.choose (-(1 / p) : ℂ) (n + 1)‖ ≤
      (1 + ‖(-(1 / p) : ℂ)‖) * (1 + ‖(-(1 / p) : ℂ)‖) ^ n := by
  rw [← pow_succ']
  exact norm_choose_le _ _

/-! ### Holomorphy of the series and of `T_±` -/

/-- `e_±` is holomorphic on an open star-shaped set where `B` is. -/
theorem differentiableOn_expSeries {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U) (s : ℂ) :
    DifferentiableOn ℂ (expSeries s B) U :=
  differentiableOn_tsum_convPow hU hS hB (norm_expCoeff_le s)

/-- `B₁ = kernelOne B` is holomorphic where `B` is. -/
theorem differentiableOn_kernelOne {U : Set ℂ} {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (kernelOne B) U :=
  (differentiableOn_id.mul hB).neg

/-- `d` is holomorphic on an open star-shaped set where `B` is. -/
theorem differentiableOn_binomSeries {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U) (p : ℝ) :
    DifferentiableOn ℂ (binomSeries p B) U :=
  differentiableOn_tsum_convPow hU hS (differentiableOn_kernelOne hB) (norm_binomCoeff_le p)

/-- `a_± = d + e_± + d ⋆ e_±` is holomorphic on an open star-shaped set where `B` is. -/
theorem differentiableOn_ampKernel {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U) (p : ℝ) (s : ℂ) :
    DifferentiableOn ℂ (ampKernel p s B) U :=
  ((differentiableOn_binomSeries hU hS hB p).add (differentiableOn_expSeries hU hS hB s)).add
    (differentiableOn_segConv hU hS (differentiableOn_binomSeries hU hS hB p)
      (differentiableOn_expSeries hU hS hB s))

/-- The weight `(1 - t)^{2/p - 1}` is integrable on `[0, 1]` for `p > 0`. -/
theorem intervalIntegrable_weight {p : ℝ} (hp : 0 < p) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (2 / p - 1)) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0) (r := 2 / p - 1)
    (by have : 0 < 2 / p := by positivity
        linarith)
  simpa using h.comp_sub_left 1

/-- `T_±` is holomorphic on an open star-shaped set where `B` is (`p > 0`). -/
theorem differentiableOn_ampT {U : Set ℂ} (hU : IsOpen U) (hS : IsSegmentStar U)
    {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B U) {p : ℝ} (hp : 0 < p) (s : ℂ) :
    DifferentiableOn ℂ (ampT p s B) U := by
  have hA := differentiableOn_ampKernel hU hS hB p s
  have h := differentiableOn_intervalIntegral hU (intervalIntegrable_weight hp)
    (H := fun ξ t ↦ ampKernel p s B (t * ξ))
    (fun t ht ↦ hA.comp (by fun_prop) fun ξ hξ ↦ hS ξ hξ t ht.1 ht.2)
    (continuousOn_comp_mul hS hA.continuousOn)
  exact (differentiableOn_const _).add (differentiableOn_id.mul h)

/-! ### Growth bounds -/

/-- `‖t ξ‖ = t ‖ξ‖` for `t ≥ 0`. -/
theorem norm_ofReal_mul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (ξ : ℂ) : ‖(t : ℂ) * ξ‖ = t * ‖ξ‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]

/-- `‖(1 - t) ξ‖ = (1 - t) ‖ξ‖` for `t ≤ 1`. -/
theorem norm_one_sub_ofReal_mul {t : ℝ} (ht : t ≤ 1) (ξ : ℂ) :
    ‖(1 - (t : ℂ)) * ξ‖ = (1 - t) * ‖ξ‖ := by
  have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_ofReal_mul_of_nonneg (by linarith)]

/-- The exponential series: `∑ x^n / n! = e^x`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- Growth of convolution series: if `‖f‖ ≤ C e^{w}` on a star-shaped set with a subadditive
weight and `‖c n‖ ≤ A q^n`, then `‖∑ c n f^{*(n+1)}(ξ)‖ ≤ A C e^{qC‖ξ‖ + w(ξ)}`. -/
theorem norm_tsum_convPow_le {S : Set ℂ} (hS : IsSegmentStar S) {w : ℂ → ℝ}
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    {C : ℝ} (hC : 0 ≤ C) {f : ℂ → ℂ} (hf : ∀ ξ ∈ S, ‖f ξ‖ ≤ C * Real.exp (w ξ))
    {c : ℕ → ℂ} {A q : ℝ} (hc : ∀ n, ‖c n‖ ≤ A * q ^ n) :
    ∀ ξ ∈ S, ‖∑' n, c n * convPow f n ξ‖ ≤ A * C * Real.exp (q * C * ‖ξ‖ + w ξ) := by
  intro ξ hξ
  have hs := (hasSum_pow_div_factorial_exp (q * C * ‖ξ‖)).mul_left (A * C * Real.exp (w ξ))
  refine (tsum_of_norm_bounded hs fun n ↦ ?_).trans_eq ?_
  · rw [norm_mul]
    calc ‖c n‖ * ‖convPow f n ξ‖
        ≤ (A * q ^ n) * (C ^ (n + 1) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial) :=
          mul_le_mul (hc n) (norm_convPow_le hS hw hC hf n ξ hξ) (norm_nonneg _)
            ((norm_nonneg _).trans (hc n))
      _ = A * C * Real.exp (w ξ) * ((q * C * ‖ξ‖) ^ n / n.factorial) := by
          rw [mul_pow, mul_pow, pow_succ]; ring
  · rw [Real.exp_add]; ring

/-- Growth of segment convolutions: bounds `K_i e^{c_i‖ξ‖ + w(ξ)}` for `f` and `g` give
`‖f ⋆ g (ξ)‖ ≤ K₁ K₂ e^{(c₁ + c₂ + 1)‖ξ‖ + w(ξ)}`. -/
theorem norm_segConv_le {S : Set ℂ} (hS : IsSegmentStar S) {w : ℂ → ℝ}
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    {f g : ℂ → ℂ} {K₁ K₂ c₁ c₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hf : ∀ ξ ∈ S, ‖f ξ‖ ≤ K₁ * Real.exp (c₁ * ‖ξ‖ + w ξ))
    (hg : ∀ ξ ∈ S, ‖g ξ‖ ≤ K₂ * Real.exp (c₂ * ‖ξ‖ + w ξ)) :
    ∀ ξ ∈ S, ‖segConv f g ξ‖ ≤ K₁ * K₂ * Real.exp ((c₁ + c₂ + 1) * ‖ξ‖ + w ξ) := by
  intro ξ hξ
  have key : ∀ t ∈ uIoc (0 : ℝ) 1, ‖f (t * ξ) * g ((1 - t) * ξ)‖ ≤
      K₁ * K₂ * Real.exp ((c₁ + c₂) * ‖ξ‖ + w ξ) := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have h1 := hf _ (hS ξ hξ t ht'.1 ht'.2)
    have h2 := hg _ (one_sub_mul_mem_of_isSegmentStar hS hξ ht')
    have hwt := hw ξ hξ t ht'.1 ht'.2
    rw [norm_ofReal_mul_of_nonneg ht'.1] at h1
    rw [norm_one_sub_ofReal_mul ht'.2] at h2
    rw [norm_mul]
    calc ‖f (t * ξ)‖ * ‖g ((1 - t) * ξ)‖
        ≤ (K₁ * Real.exp (c₁ * (t * ‖ξ‖) + w (t * ξ))) *
            (K₂ * Real.exp (c₂ * ((1 - t) * ‖ξ‖) + w ((1 - t) * ξ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K₁ * K₂ * Real.exp (c₁ * (t * ‖ξ‖) + c₂ * ((1 - t) * ‖ξ‖) +
            (w (t * ξ) + w ((1 - t) * ξ))) := by
          rw [show c₁ * (t * ‖ξ‖) + c₂ * ((1 - t) * ‖ξ‖) + (w (t * ξ) + w ((1 - t) * ξ)) =
            (c₁ * (t * ‖ξ‖) + w (t * ξ)) + (c₂ * ((1 - t) * ‖ξ‖) + w ((1 - t) * ξ)) by ring,
            Real.exp_add (c₁ * (t * ‖ξ‖) + w (t * ξ))]
          ring
      _ ≤ K₁ * K₂ * Real.exp ((c₁ + c₂) * ‖ξ‖ + w ξ) := by
          gcongr
          have e1 : c₁ * (t * ‖ξ‖) ≤ c₁ * ‖ξ‖ := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) ht'.2) hc₁
          have e2 : c₂ * ((1 - t) * ‖ξ‖) ≤ c₂ * ‖ξ‖ := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht'.1])) hc₂
          linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_zero, abs_one, mul_one] at hint
  simp only [segConv, norm_mul]
  calc ‖ξ‖ * ‖∫ t in (0 : ℝ)..1, f (t * ξ) * g ((1 - t) * ξ)‖
      ≤ Real.exp ‖ξ‖ * (K₁ * K₂ * Real.exp ((c₁ + c₂) * ‖ξ‖ + w ξ)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp ‖ξ‖]) hint (norm_nonneg _) (by positivity)
    _ = K₁ * K₂ * Real.exp ((c₁ + c₂ + 1) * ‖ξ‖ + w ξ) := by
        rw [show (c₁ + c₂ + 1) * ‖ξ‖ + w ξ = ‖ξ‖ + ((c₁ + c₂) * ‖ξ‖ + w ξ) by ring,
          Real.exp_add ‖ξ‖]
        ring

/-- Growth of `a_±`: a bound `‖B‖ ≤ C e^{w}` on a star-shaped set with a subadditive weight
gives `‖a_±(ξ)‖ ≤ K e^{c‖ξ‖ + w(ξ)}` there. -/
theorem exists_norm_ampKernel_le {S : Set ℂ} (hS : IsSegmentStar S) {w : ℂ → ℝ}
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    {C : ℝ} (hC : 0 ≤ C) {B : ℂ → ℂ} (hB : ∀ ξ ∈ S, ‖B ξ‖ ≤ C * Real.exp (w ξ))
    (p : ℝ) (s : ℂ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ ∀ ξ ∈ S, ‖ampKernel p s B ξ‖ ≤ K * Real.exp (c * ‖ξ‖ + w ξ) := by
  set A := 1 + ‖(-(1 / p) : ℂ)‖
  have hAC : 0 ≤ A * C := mul_nonneg (by positivity) hC
  set E := ‖s‖ * Real.pi with hE_def
  have hEC : 0 ≤ E * C := mul_nonneg (by positivity) hC
  -- the kernel `B₁` and its weight `‖ξ‖ + w(ξ)`
  have hw₁ : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (‖(t : ℂ) * ξ‖ + w (t * ξ)) + (‖(1 - (t : ℂ)) * ξ‖ + w ((1 - t) * ξ)) ≤ ‖ξ‖ + w ξ := by
    intro ξ hξ t ht0 ht1
    rw [norm_ofReal_mul_of_nonneg ht0, norm_one_sub_ofReal_mul ht1]
    linarith [hw ξ hξ t ht0 ht1]
  have hB₁ : ∀ ξ ∈ S, ‖kernelOne B ξ‖ ≤ C * Real.exp (‖ξ‖ + w ξ) := by
    intro ξ hξ
    rw [kernelOne, norm_neg, norm_mul, Real.exp_add]
    calc ‖ξ‖ * ‖B ξ‖ ≤ Real.exp ‖ξ‖ * (C * Real.exp (w ξ)) :=
          mul_le_mul (by linarith [Real.add_one_le_exp ‖ξ‖]) (hB ξ hξ) (norm_nonneg _)
            (by positivity)
      _ = C * (Real.exp ‖ξ‖ * Real.exp (w ξ)) := by ring
  have hd : ∀ ξ ∈ S, ‖binomSeries p B ξ‖ ≤ (A * C) * Real.exp ((A * C + 1) * ‖ξ‖ + w ξ) := by
    intro ξ hξ
    have h := norm_tsum_convPow_le hS (w := fun ξ ↦ ‖ξ‖ + w ξ) hw₁ hC hB₁
      (norm_binomCoeff_le p) ξ hξ
    refine h.trans_eq ?_
    rw [show (A * C + 1) * ‖ξ‖ + w ξ = A * C * ‖ξ‖ + (‖ξ‖ + w ξ) by ring]
  have he : ∀ ξ ∈ S, ‖expSeries s B ξ‖ ≤ (E * C) * Real.exp ((E * C) * ‖ξ‖ + w ξ) := by
    intro ξ hξ
    have h := norm_tsum_convPow_le hS hw hC hB (norm_expCoeff_le s) ξ hξ
    refine h.trans_eq ?_
    simp only [hE_def]
  have hde := norm_segConv_le hS hw hAC hEC (by linarith) hEC hd he
  refine ⟨A * C + E * C + (A * C) * (E * C), (A * C + 1) + E * C + 1, by positivity,
    by positivity, fun ξ hξ ↦ ?_⟩
  have m1 : Real.exp ((A * C + 1) * ‖ξ‖ + w ξ) ≤
      Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) := by gcongr; nlinarith
  have m2 : Real.exp ((E * C) * ‖ξ‖ + w ξ) ≤
      Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) := by gcongr; nlinarith
  simp only [ampKernel]
  calc ‖binomSeries p B ξ + expSeries s B ξ + segConv (binomSeries p B) (expSeries s B) ξ‖
      ≤ ‖binomSeries p B ξ‖ + ‖expSeries s B ξ‖ +
          ‖segConv (binomSeries p B) (expSeries s B) ξ‖ := norm_add₃_le
    _ ≤ (A * C) * Real.exp ((A * C + 1) * ‖ξ‖ + w ξ) +
          (E * C) * Real.exp ((E * C) * ‖ξ‖ + w ξ) +
          (A * C) * (E * C) * Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) := by
        gcongr
        · exact hd ξ hξ
        · exact he ξ hξ
        · exact hde ξ hξ
    _ ≤ (A * C) * Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) +
          (E * C) * Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) +
          (A * C) * (E * C) * Real.exp (((A * C + 1) + E * C + 1) * ‖ξ‖ + w ξ) := by
        gcongr
    _ = _ := by ring

/-- Growth of `T_±`: a bound `‖B‖ ≤ C e^{w}` on a star-shaped set with a nonnegative
subadditive weight gives `‖T_±(ξ)‖ ≤ K e^{c‖ξ‖ + w(ξ)}` there (`p > 0`). -/
theorem exists_norm_ampT_le {S : Set ℂ} (hS : IsSegmentStar S) {w : ℂ → ℝ}
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    (hw0 : ∀ ξ ∈ S, 0 ≤ w ξ) {C : ℝ} (hC : 0 ≤ C) {B : ℂ → ℂ}
    (hB : ∀ ξ ∈ S, ‖B ξ‖ ≤ C * Real.exp (w ξ)) {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 ≤ c ∧ ∀ ξ ∈ S, ‖ampT p s B ξ‖ ≤ K * Real.exp (c * ‖ξ‖ + w ξ) := by
  obtain ⟨K, c, hK, hc, ha⟩ := exists_norm_ampKernel_le hS hw hC hB p s
  set I := ∫ t in (0 : ℝ)..1, (1 - t) ^ (2 / p - 1)
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
    Real.rpow_nonneg (by linarith [ht.2]) _
  refine ⟨1 + I * K, c + 1, by positivity, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ0 := norm_nonneg ξ
  have hwξ := hw0 ξ hξ
  have hb : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 →
      ‖(((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (t * ξ)‖ ≤
        (1 - t) ^ (2 / p - 1) * (K * Real.exp (c * ‖ξ‖ + w ξ)) := by
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have hpos : 0 ≤ (1 - t) ^ (2 / p - 1) := Real.rpow_nonneg (by linarith [ht'.2]) _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    refine mul_le_mul_of_nonneg_left ((ha _ (hS ξ hξ t ht'.1 ht'.2)).trans ?_) hpos
    have h1 := hw ξ hξ t ht'.1 ht'.2
    have h2 := hw0 _ (one_sub_mul_mem_of_isSegmentStar hS hξ ht')
    rw [norm_ofReal_mul_of_nonneg ht'.1]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have : c * (t * ‖ξ‖) ≤ c * ‖ξ‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hξ0 ht'.2) hc
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb
    ((intervalIntegrable_weight hp).mul_const _)
  rw [intervalIntegral.integral_mul_const] at hint
  have hexp1 : 1 ≤ Real.exp ((c + 1) * ‖ξ‖ + w ξ) := Real.one_le_exp (by positivity)
  have hexp2 : ‖ξ‖ * Real.exp (c * ‖ξ‖ + w ξ) ≤ Real.exp ((c + 1) * ‖ξ‖ + w ξ) := by
    rw [show (c + 1) * ‖ξ‖ + w ξ = ‖ξ‖ + (c * ‖ξ‖ + w ξ) by ring, Real.exp_add ‖ξ‖]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ‖ξ‖]) (by positivity)
  simp only [ampT]
  calc ‖1 + ξ * ∫ t in (0 : ℝ)..1,
        (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (t * ξ)‖
      ≤ 1 + ‖ξ‖ * (I * (K * Real.exp (c * ‖ξ‖ + w ξ))) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul]
        gcongr
    _ = 1 + I * K * (‖ξ‖ * Real.exp (c * ‖ξ‖ + w ξ)) := by ring
    _ ≤ 1 * Real.exp ((c + 1) * ‖ξ‖ + w ξ) + I * K * Real.exp ((c + 1) * ‖ξ‖ + w ξ) := by
        rw [one_mul]
        gcongr
    _ = (1 + I * K) * Real.exp ((c + 1) * ‖ξ‖ + w ξ) := by ring

/-! ### The statements of Lemma 7.1 and §7.3 -/

/-- Lemma 7.1, regularity (`AmpTRegularStatement`): for a Laplace kernel `B`, `T_±` is
holomorphic in the strip `|Im ξ| < 2π` and of exponential growth on every closed substrip. -/
theorem ampTRegular' {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    AmpTRegularStatement p B := by
  intro s _
  refine ⟨differentiableOn_ampT (isOpen_horizontalStrip _) (isSegmentStar_horizontalStrip _)
    hB.differentiableOn hp s, fun δ hδ hδ' ↦ ?_⟩
  obtain ⟨C, hC⟩ := hB.bound 1 one_pos δ hδ hδ'
  have hC0 : 0 ≤ C := by
    have h := hC 0 (by simp [hδ.le])
    simp only [Complex.zero_re, abs_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set a' := max a 0
  set w : ℂ → ℝ := fun ξ ↦ (a' + 1) * |ξ.re| with hw_def
  have hw : ∀ ξ ∈ {ξ : ℂ | |ξ.im| ≤ δ}, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ := by
    intro ξ _ t ht0 ht1
    have h2 : ((1 - (t : ℂ)) * ξ).re = (1 - t) * ξ.re := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
    simp only [hw_def, re_ofReal_mul, h2, abs_mul, abs_of_nonneg ht0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    nlinarith [abs_nonneg ξ.re]
  have hw0 : ∀ ξ ∈ {ξ : ℂ | |ξ.im| ≤ δ}, 0 ≤ w ξ := fun ξ _ ↦ by positivity
  have hBS : ∀ ξ ∈ {ξ : ℂ | |ξ.im| ≤ δ}, ‖B ξ‖ ≤ C * Real.exp (w ξ) := fun ξ hξ ↦
    (hC ξ hξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left a 0]) (abs_nonneg _))) hC0)
  obtain ⟨K, c, hK, hc, hT⟩ := exists_norm_ampT_le (isSegmentStar_closedStrip δ) hw hw0 hC0
    hBS hp s
  refine ⟨K * Real.exp (c * δ), c + (a' + 1), fun ξ hξ ↦ (hT ξ hξ).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have h1 := Complex.norm_le_abs_re_add_abs_im ξ
  have h2 : c * ‖ξ‖ ≤ c * (|ξ.re| + δ) :=
    mul_le_mul_of_nonneg_left (h1.trans (by linarith [show |ξ.im| ≤ δ from hξ])) hc
  simp only [hw_def]
  nlinarith

/-- The integer case of §7.3 (`AmpTEntireStatement`): if `B` is entire of exponential type,
so are `T_±`. -/
theorem ampTEntire' {p : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : ∃ c, HasExpTypeLE B c) :
    AmpTEntireStatement p B := by
  intro s _
  obtain ⟨c₀, hdiff, hbound⟩ := hB
  obtain ⟨C, hC⟩ := hbound 1 one_pos
  have hC0 : 0 ≤ C := by
    have h := hC 0
    simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set c' := max (c₀ + 1) 0
  set w : ℂ → ℝ := fun ξ ↦ c' * ‖ξ‖ with hw_def
  have hw : ∀ ξ ∈ (univ : Set ℂ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ := by
    intro ξ _ t ht0 ht1
    simp only [hw_def, norm_ofReal_mul_of_nonneg ht0, norm_one_sub_ofReal_mul ht1]
    nlinarith [norm_nonneg ξ]
  have hw0 : ∀ ξ ∈ (univ : Set ℂ), 0 ≤ w ξ := fun ξ _ ↦ by positivity
  have hBS : ∀ ξ ∈ (univ : Set ℂ), ‖B ξ‖ ≤ C * Real.exp (w ξ) := fun ξ _ ↦
    (hC ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hC0)
  obtain ⟨K, c, hK, -, hT⟩ := exists_norm_ampT_le isSegmentStar_univ hw hw0 hC0 hBS hp s
  refine ⟨c + c', differentiableOn_univ.1 (differentiableOn_ampT isOpen_univ isSegmentStar_univ
    hdiff.differentiableOn hp s), fun ε hε ↦ ⟨K, fun z ↦ (hT z (mem_univ _)).trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  simp only [hw_def]
  nlinarith [norm_nonneg z]

end PWExtremals.AmplitudesRegular
