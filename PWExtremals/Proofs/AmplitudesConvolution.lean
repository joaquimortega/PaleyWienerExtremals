/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes

/-!
# The Laplace form of the amplitudes (Lemma 7.1, equation (7.5))

Helper results for the proof of `AmplitudeLaplaceStatement` (Lemma 7.1, (7.5)), all on the real
half-line `(0, ∞)`: the Laplace convolution theorem for the segment convolution `segConv`, the
Laplace transforms of the iterated convolutions `convPow`, of the series `e_± = expSeries`,
`d = binomSeries` and `a_± = ampKernel`, and the identity
`ξ^{2/p-1} T_±(ξ) = ξ^{2/p-1} + (a_± ⋆ ξ^{2/p-1})(ξ)`. The Gamma integral with complex rate and
the derivative of `laplacePhase` enter as hypotheses (`amplitudeLaplace_of`).
See `blueprint/modules/Amplitudes.md`, §4.4.
-/

@[expose] public noncomputable section

namespace PWExtremals.AmplitudesConvolution

open MeasureTheory Complex Set Filter Topology

/-! ### General lemmas -/

/-- The recursion `binom(r, n+1) (n+1) = binom(r, n) (r - n)` for generalized binomial
coefficients. -/
theorem choose_succ_mul (r : ℂ) (n : ℕ) :
    Ring.choose r (n + 1) * (n + 1) = Ring.choose r n * (r - n) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, h2] at h1
  simp only [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul, npow_one, npow_zero] at h1
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ hf
  push_cast at h1
  linear_combination -h1

/-- `‖binom(-1/p, n)‖ ≤ (1 + 1/p)^n` (step 2 of the guide, §4.4). -/
theorem norm_choose_le {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ‖Ring.choose (-(1 / p) : ℂ) n‖ ≤ (1 + 1 / p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have heq : Ring.choose (-(1 / p) : ℂ) (n + 1) =
        Ring.choose (-(1 / p) : ℂ) n * (-(1 / p) - n) / (n + 1) := by
      rw [eq_div_iff hn, choose_succ_mul]
    have h1 : ‖(-(1 / p : ℂ) - n)‖ = 1 / p + n := by
      rw [show (-(1 / p : ℂ) - n) = ((-(1 / p + n) : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have h2 : ‖((n : ℂ) + 1)‖ = n + 1 := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [heq, norm_div, norm_mul, h1, h2, pow_succ, mul_div_assoc]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : 1 / p ≤ (n + 1) * (1 / p) := le_mul_of_one_le_left (by positivity) (by linarith)
    nlinarith

/-- `∫₀^∞ tⁿ e^{-yt} dt = n!/y^{n+1}` for `y > 0`. -/
theorem integral_pow_mul_exp_neg {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(y * t)) = n.factorial / y ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := y) (by positivity) hy
  rw [Real.Gamma_nat_eq_factorial] at h
  have : ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(y * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((n : ℝ) + 1 - 1) * Real.exp (-(y * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [add_sub_cancel_right, Real.rpow_natCast]
  rw [this, h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    div_pow, one_pow]
  field_simp

/-- `tⁿ e^{-yt}` is integrable on `(0, ∞)` for `y > 0`. -/
theorem integrableOn_pow_mul_exp_neg {y : ℝ} (hy : 0 < y) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(y * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp_neg hy n]
  positivity

/-- A series of integrable functions whose `L¹` norms are summable has an integrable sum. -/
theorem integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℂ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  have hlin : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i ↦
    (ofReal_integral_norm_eq_lintegral_eNorm (hF_int i)).symm
  have hfin : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i ↦ (hF_int i).1.eNorm)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun a ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ a ∂μ, ∑' i, ‖F i a‖ₑ < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun i ↦ (hF_int i).1.eNorm) hfin
  have hsum : ∀ᵐ a ∂μ, Summable fun i ↦ F i a := by
    filter_upwards [hae] with a ha
    refine Summable.of_norm ?_
    have : ∑' i, ((‖F i a‖₊ : NNReal) : ENNReal) ≠ ⊤ := ha.ne
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 this)
  have hmeas : AEStronglyMeasurable (fun a ↦ ∑' i, F i a) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a ↦ ∑ i ∈ Finset.range n, F i a) (fun n ↦ ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF_int i).1
    · filter_upwards [hsum] with a ha
      exact ha.hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  exact lt_of_le_of_lt (lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm) hfin.lt_top

/-! ### The Laplace convolution theorem -/

/-- For real `ξ > 0`, the segment convolution is the ordinary convolution integral. -/
theorem segConv_ofReal_eq {f g : ℂ → ℂ} {ξ : ℝ} (hξ : 0 < ξ) :
    segConv f g ξ = ∫ t in Ioo 0 ξ, f t * g ((ξ - t : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.le]
  have h := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ ↦ f t * g ((ξ - t : ℝ) : ℂ)) (a := 0) (b := 1) hξ.ne'
  simp only [zero_mul, one_mul] at h
  rw [segConv]
  have h2 : ∫ t in (0:ℝ)..1, f (↑t * ↑ξ) * g ((1 - ↑t) * ↑ξ) =
      ∫ t in (0:ℝ)..1, f ((t * ξ : ℝ) : ℂ) * g ((ξ - t * ξ : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 2 <;> push_cast <;> ring
  rw [h2, h, Complex.real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hξ.ne'),
    one_mul]

/-- The Laplace convolution theorem on `(0, ∞)` for the segment convolution: if `e^{-zt} f(t)` and
`e^{-zt} g(t)` are integrable on `(0, ∞)`, so is `e^{-zt} (f ⋆ g)(t)`, and
`𝓛(f ⋆ g)(z) = 𝓛f(z) 𝓛g(z)`. -/
theorem laplace_segConv {f g : ℂ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * g t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * segConv f g t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), Complex.exp (-(z * t)) * segConv f g t =
      (∫ t in Ioi (0:ℝ), Complex.exp (-(z * t)) * f t) *
        ∫ t in Ioi (0:ℝ), Complex.exp (-(z * t)) * g t := by
  set F := (Ioi (0:ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-(z * t)) * f t) with hFdef
  set G := (Ioi (0:ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-(z * t)) * g t) with hGdef
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioi).2 hf
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).2 hg
  have key : (Ioi (0:ℝ)).indicator (fun t : ℝ ↦ Complex.exp (-(z * t)) * segConv f g t) =
      convolution F G (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext ξ
    simp only [convolution, ContinuousLinearMap.mul_apply']
    have hpt : ∀ t : ℝ, F t * G (ξ - t) = (Ioo 0 ξ).indicator
        (fun t ↦ Complex.exp (-(z * ξ)) * (f t * g ((ξ - t : ℝ) : ℂ))) t := by
      intro t
      by_cases ht : t ∈ Ioo 0 ξ
      · have h1 : t ∈ Ioi (0:ℝ) := ht.1
        have h2 : ξ - t ∈ Ioi (0:ℝ) := sub_pos.2 ht.2
        rw [indicator_of_mem ht, hFdef, hGdef, indicator_of_mem h1, indicator_of_mem h2]
        have : Complex.exp (-(z * ξ)) =
            Complex.exp (-(z * t)) * Complex.exp (-(z * ((ξ - t : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; ring
      · rw [indicator_of_notMem ht]
        simp only [mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with ht | ht
        · rw [hFdef, indicator_of_notMem (by simpa using ht), zero_mul]
        · rw [hGdef, indicator_of_notMem (by simpa using ht), mul_zero]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    by_cases hξ : 0 < ξ
    · rw [indicator_of_mem (show ξ ∈ Ioi (0:ℝ) from hξ), segConv_ofReal_eq hξ]
    · rw [indicator_of_notMem (by simpa using hξ), Ioo_eq_empty (by simpa using hξ)]
      simp
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).1
    (key ▸ hF.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG), ?_⟩
  rw [← integral_indicator measurableSet_Ioi, key, integral_convolution _ hF hG, hFdef, hGdef,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi]
  rfl

/-! ### Iterated convolutions and series on the real half-line -/

/-- Laplace transforms of iterated convolutions: `𝓛(f^{*(n+1)}) = (𝓛f)^{n+1}`. -/
theorem laplace_convPow {f : ℂ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * f t) (Ioi 0)) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * convPow f n t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * convPow f n t =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * f t) ^ (n + 1) := by
  induction n with
  | zero => simpa [convPow] using hf
  | succ n ih =>
    obtain ⟨h1, h2⟩ := laplace_segConv ih.1 hf
    refine ⟨h1, ?_⟩
    simp only [convPow]
    rw [h2, ih.2, ← pow_succ]

/-- `‖e^{-zt}‖ = e^{-(Re z) t}`. -/
theorem norm_exp_neg_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-(z * t))‖ = Real.exp (-(z.re * t)) := by
  rw [Complex.norm_exp]
  simp

/-- `∫₀^∞ ‖e^{-zt} f(t)‖ dt ≤ M n!/(Re z - κ)^{n+1}` when `‖f(t)‖ ≤ M e^{κt} tⁿ` on `(0, ∞)`. -/
theorem integral_norm_exp_mul_le {f : ℝ → ℂ} {z : ℂ} {κ M : ℝ} (n : ℕ) (hz : κ < z.re)
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ M * Real.exp (κ * t) * t ^ n) :
    ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(z * t)) * f t‖ ≤
      M * (n.factorial / (z.re - κ) ^ (n + 1)) := by
  have hy : 0 < z.re - κ := sub_pos.2 hz
  rw [← integral_pow_mul_exp_neg hy n, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ norm_nonneg _)
    ((integrableOn_pow_mul_exp_neg hy n).const_mul M) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  simp only
  rw [norm_mul, norm_exp_neg_mul_ofReal]
  calc Real.exp (-(z.re * t)) * ‖f t‖ ≤ Real.exp (-(z.re * t)) * (M * Real.exp (κ * t) * t ^ n) :=
        mul_le_mul_of_nonneg_left (hf t ht) (Real.exp_pos _).le
    _ = M * (t ^ n * Real.exp (-((z.re - κ) * t))) := by
        rw [show -((z.re - κ) * t) = -(z.re * t) + κ * t by ring, Real.exp_add]; ring

/-- `e^{-zt} f(t)` is integrable on `(0, ∞)` when `f` is measurable and
`‖f(t)‖ ≤ M e^{κt} tⁿ`, `Re z > κ`. -/
theorem integrableOn_exp_mul_of_le {f : ℝ → ℂ} {z : ℂ} {κ M : ℝ} (n : ℕ) (hz : κ < z.re)
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ M * Real.exp (κ * t) * t ^ n) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * f t) (Ioi 0) := by
  have hy : 0 < z.re - κ := sub_pos.2 hz
  refine Integrable.mono' ((integrableOn_pow_mul_exp_neg hy n).const_mul M) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hm
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    rw [norm_mul, norm_exp_neg_mul_ofReal]
    calc Real.exp (-(z.re * t)) * ‖f t‖ ≤ Real.exp (-(z.re * t)) * (M * Real.exp (κ * t) * t ^ n) :=
          mul_le_mul_of_nonneg_left (hf t ht) (Real.exp_pos _).le
      _ = M * (t ^ n * Real.exp (-((z.re - κ) * t))) := by
          rw [show -((z.re - κ) * t) = -(z.re * t) + κ * t by ring, Real.exp_add]; ring

/-- A Laplace kernel is bounded by `C e^{κ|ξ|}` on the real axis for some `κ > a`, `κ ≥ 0`,
`C ≥ 0`. -/
theorem exists_real_bound_of_isLaplaceKernel {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    ∃ κ C : ℝ, a < κ ∧ 0 ≤ κ ∧ 0 ≤ C ∧
      ∀ ξ : ℂ, ξ.im = 0 → ‖B ξ‖ ≤ C * Real.exp (κ * |ξ.re|) := by
  obtain ⟨C, hC⟩ := hB.bound 1 one_pos 1 one_pos (by linarith [Real.pi_gt_three])
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0 (by simp))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  refine ⟨max (a + 1) 0, C, by linarith [le_max_left (a + 1) 0], le_max_right _ _, hC0,
    fun ξ hξ ↦ (hC ξ (by simp [hξ])).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- A Laplace kernel is continuous on the real line. -/
theorem continuous_ofReal_of_isLaplaceKernel {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    Continuous fun t : ℝ ↦ B t := by
  have hopen : IsOpen (horizontalStrip (2 * Real.pi)) :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have hmem : (t : ℂ) ∈ horizontalStrip (2 * Real.pi) := by
    simp [horizontalStrip, Real.pi_pos]
  exact ((hB.differentiableOn.continuousOn.continuousAt (hopen.mem_nhds hmem))).comp
    Complex.continuous_ofReal.continuousAt

/-- The first bound of (7.8) on the real half-line:
`‖B^{*(n+1)}(t)‖ ≤ C^{n+1}/n! e^{κt} tⁿ` for `t ≥ 0`. -/
theorem norm_convPow_ofReal_le {B : ℂ → ℂ} {κ C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ ξ : ℂ, ξ.im = 0 → ‖B ξ‖ ≤ C * Real.exp (κ * |ξ.re|)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖convPow B n t‖ ≤ C ^ (n + 1) / n.factorial * Real.exp (κ * t) * t ^ n := by
  have hS : IsSegmentStar {ζ : ℂ | ζ.im = 0} := fun ξ hξ s _ _ ↦ by
    simp_all [Complex.mul_im]
  have hw : ∀ ξ ∈ {ζ : ℂ | ζ.im = 0}, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      κ * |((s : ℂ) * ξ).re| + κ * |((1 - (s : ℂ)) * ξ).re| ≤ κ * |ξ.re| := by
    intro ξ hξ' s hs0 hs1
    have hξ : ξ.im = 0 := hξ'
    simp only [Complex.mul_re, ofReal_re, ofReal_im, hξ, mul_zero, sub_zero, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, abs_mul, abs_of_nonneg hs0,
      abs_of_nonneg (sub_nonneg.2 hs1)]
    nlinarith [abs_nonneg ξ.re]
  have h := norm_convPow_le (w := fun ζ ↦ κ * |ζ.re|) hS hw hC hB n (t : ℂ) (by simp)
  simp only [ofReal_re, abs_of_nonneg ht, Complex.norm_real, Real.norm_of_nonneg ht] at h
  exact h.trans_eq (by ring)

/-- The second bound of (7.8) on the real half-line:
`‖B₁^{*(n+1)}(t)‖ ≤ C^{n+1}/(2n+1)! e^{κt} t^{2n+1}` for `t ≥ 0`. -/
theorem norm_convPow_kernelOne_ofReal_le {B : ℂ → ℂ} {κ C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ ξ : ℂ, ξ.im = 0 → ‖B ξ‖ ≤ C * Real.exp (κ * |ξ.re|)) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖convPow (kernelOne B) n t‖ ≤
      C ^ (n + 1) / (2 * n + 1).factorial * Real.exp (κ * t) * t ^ (2 * n + 1) := by
  have hS : IsSegmentStar {ζ : ℂ | ζ.im = 0} := fun ξ hξ s _ _ ↦ by
    simp_all [Complex.mul_im]
  have hw : ∀ ξ ∈ {ζ : ℂ | ζ.im = 0}, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      κ * |((s : ℂ) * ξ).re| + κ * |((1 - (s : ℂ)) * ξ).re| ≤ κ * |ξ.re| := by
    intro ξ hξ' s hs0 hs1
    have hξ : ξ.im = 0 := hξ'
    simp only [Complex.mul_re, ofReal_re, ofReal_im, hξ, mul_zero, sub_zero, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, abs_mul, abs_of_nonneg hs0,
      abs_of_nonneg (sub_nonneg.2 hs1)]
    nlinarith [abs_nonneg ξ.re]
  have hB1 : ∀ ξ ∈ {ζ : ℂ | ζ.im = 0}, ‖kernelOne B ξ‖ ≤ C * ‖ξ‖ * Real.exp (κ * |ξ.re|) := by
    intro ξ hξ
    rw [kernelOne, norm_neg, norm_mul]
    calc ‖ξ‖ * ‖B ξ‖ ≤ ‖ξ‖ * (C * Real.exp (κ * |ξ.re|)) :=
          mul_le_mul_of_nonneg_left (hB ξ hξ) (norm_nonneg _)
      _ = C * ‖ξ‖ * Real.exp (κ * |ξ.re|) := by ring
  have h := norm_convPow_le_of_linear (w := fun ζ ↦ κ * |ζ.re|) hS hw hC hB1 n (t : ℂ) (by simp)
  simp only [ofReal_re, abs_of_nonneg ht, Complex.norm_real, Real.norm_of_nonneg ht] at h
  exact h.trans_eq (by ring)

/-- Laplace transform of `e_± = expSeries s B`: `𝓛e_±(z) = exp(± iπ 𝓛B(z)) - 1`, for `‖s‖ = 1`
and `Re z > κ`. -/
theorem laplace_expSeries {B : ℂ → ℂ} {z : ℂ} {κ C : ℝ} {s : ℂ} (hs : ‖s‖ = 1)
    (hz : κ < z.re)
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * B t) (Ioi 0))
    (hbd : ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ‖convPow B n t‖ ≤ C ^ (n + 1) / n.factorial * Real.exp (κ * t) * t ^ n) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * expSeries s B t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * expSeries s B t =
      Complex.exp (s * Real.pi * I * ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * B t) - 1 := by
  set L := ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * B t
  set c : ℕ → ℂ := fun n ↦ (s * Real.pi * I) ^ (n + 1) / (n + 1).factorial with hcdef
  set F : ℕ → ℝ → ℂ := fun n t ↦ c n * (Complex.exp (-(z * t)) * convPow B n t) with hFdef
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    (laplace_convPow hint n).1.const_mul (c n)
  have hc : ∀ n, ‖c n‖ = Real.pi ^ (n + 1) / (n + 1).factorial := by
    intro n
    simp only [hcdef, norm_div, norm_pow, norm_mul, hs, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, one_mul, mul_one, Complex.norm_natCast]
  have hy : 0 < z.re - κ := sub_pos.2 hz
  have hF_le : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤
      (Real.pi * C / (z.re - κ)) ^ (n + 1) / (n + 1).factorial := by
    intro n
    have h := integral_norm_exp_mul_le (f := fun t : ℝ ↦ convPow B n t) n hz (hbd n)
    simp only [hFdef, norm_mul (c _), integral_const_mul, hc]
    calc Real.pi ^ (n + 1) / (n + 1).factorial *
          ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(z * t)) * convPow B n t‖
        ≤ Real.pi ^ (n + 1) / (n + 1).factorial *
          (C ^ (n + 1) / n.factorial * (n.factorial / (z.re - κ) ^ (n + 1))) := by gcongr
      _ = (Real.pi * C / (z.re - κ)) ^ (n + 1) / (n + 1).factorial := by
          have := hy.ne'
          rw [div_pow, mul_pow]
          field_simp
  have hF_sum : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) hF_le ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial _)
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum : ∀ t : ℝ, ∑' n, F n t = Complex.exp (-(z * t)) * expSeries s B t := by
    intro t
    simp only [hFdef, expSeries]
    rw [← tsum_mul_left]
    congr 1
    funext n
    ring
  have hval : ∀ n, ∫ t in Ioi (0 : ℝ), F n t =
      (s * Real.pi * I * L) ^ (n + 1) / (n + 1).factorial := by
    intro n
    simp only [hFdef]
    rw [integral_const_mul, (laplace_convPow hint n).2, hcdef]
    ring
  have hexp : HasSum (fun n : ℕ ↦ (s * Real.pi * I * L) ^ (n + 1) / (n + 1).factorial)
      (Complex.exp (s * Real.pi * I * L) - 1) := by
    have := NormedSpace.expSeries_div_hasSum_exp (s * Real.pi * I * L)
    rw [← Complex.exp_eq_exp_ℂ] at this
    have h2 := (hasSum_nat_add_iff' 1).2 this
    simpa using h2
  simp only [htsum, hval] at hsum
  refine ⟨?_, hsum.unique hexp⟩
  have := integrable_tsum_of_summable_integral_norm hF_int hF_sum
  simp only [htsum] at this
  exact this

/-- The binomial series without its constant term:
`∑_{n ≥ 0} binom(a, n+1) L^{n+1} = (1 + L)^a - 1` for `‖L‖ < 1`. -/
theorem hasSum_choose_succ_mul_pow {L : ℂ} (a : ℂ) (h : ‖L‖ < 1) :
    HasSum (fun n : ℕ ↦ Ring.choose a (n + 1) * L ^ (n + 1)) ((1 + L) ^ a - 1) := by
  have hmem : L ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ENNReal.ofReal_lt_one.2 h
  have hb := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum hmem
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at hb
  have h2 := (hasSum_nat_add_iff' 1).2 hb
  simpa using h2

/-- Laplace transform of `d = binomSeries p B`: if `(1 + 1/p) C < (Re z - κ)²`, then
`‖𝓛B₁(z)‖ < 1` and `𝓛d(z) = (1 + 𝓛B₁(z))^{-1/p} - 1`. -/
theorem laplace_binomSeries {p : ℝ} (hp : 0 < p) {B : ℂ → ℂ} {z : ℂ} {κ C : ℝ} (hC : 0 ≤ C)
    (hz : κ < z.re) (hq : (1 + 1 / p) * C < (z.re - κ) ^ 2)
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * kernelOne B t) (Ioi 0))
    (hbd : ∀ n : ℕ, ∀ t : ℝ, 0 < t → ‖convPow (kernelOne B) n t‖ ≤
      C ^ (n + 1) / (2 * n + 1).factorial * Real.exp (κ * t) * t ^ (2 * n + 1)) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * kernelOne B t‖ < 1 ∧
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * binomSeries p B t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * binomSeries p B t =
      (1 + ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * kernelOne B t) ^ (-(1 / p : ℂ)) - 1 := by
  set L := ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * kernelOne B t
  have hy : 0 < z.re - κ := sub_pos.2 hz
  have hy2 : 0 < (z.re - κ) ^ 2 := by positivity
  set q := (1 + 1 / p) * C / (z.re - κ) ^ 2 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hy2).2 hq
  set b : ℕ → ℂ := fun n ↦ Ring.choose (-(1 / p) : ℂ) (n + 1)
  set F : ℕ → ℝ → ℂ := fun n t ↦
    b n * (Complex.exp (-(z * t)) * convPow (kernelOne B) n t) with hFdef
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    (laplace_convPow hint n).1.const_mul (b n)
  have hI : ∀ n, ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(z * t)) * convPow (kernelOne B) n t‖ ≤
      C ^ (n + 1) / ((z.re - κ) ^ 2) ^ (n + 1) := by
    intro n
    have h := integral_norm_exp_mul_le (f := fun t : ℝ ↦ convPow (kernelOne B) n t)
      (2 * n + 1) hz (hbd n)
    refine h.trans_eq ?_
    have := hy.ne'
    rw [← pow_mul, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    field_simp
  have hF_le : ∀ n, ∫ t in Ioi (0 : ℝ), ‖F n t‖ ≤ q ^ (n + 1) := by
    intro n
    simp only [hFdef, norm_mul (b _), integral_const_mul]
    calc ‖b n‖ * ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(z * t)) * convPow (kernelOne B) n t‖
        ≤ (1 + 1 / p) ^ (n + 1) * (C ^ (n + 1) / ((z.re - κ) ^ 2) ^ (n + 1)) :=
          mul_le_mul (norm_choose_le hp _) (hI n) (integral_nonneg fun _ ↦ norm_nonneg _)
            (by positivity)
      _ = q ^ (n + 1) := by rw [hqdef, div_pow, mul_pow]; ring
  have hF_sum : Summable fun n ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun t ↦ norm_nonneg _) hF_le ?_
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)
  have hL : ‖L‖ < 1 := by
    have h0 := hI 0
    simp only [zero_add, pow_one] at h0
    calc ‖L‖ ≤ ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(z * t)) * kernelOne B t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ C / (z.re - κ) ^ 2 := h0
      _ ≤ q := by
          rw [hqdef]
          have h1p : (1 : ℝ) ≤ 1 + 1 / p := by
            have : 0 ≤ 1 / p := by positivity
            linarith
          gcongr
          exact le_mul_of_one_le_left hC h1p
      _ < 1 := hq1
  have hsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum : ∀ t : ℝ, ∑' n, F n t = Complex.exp (-(z * t)) * binomSeries p B t := by
    intro t
    simp only [hFdef, binomSeries]
    rw [← tsum_mul_left]
    congr 1
    funext n
    ring
  have hval : ∀ n, ∫ t in Ioi (0 : ℝ), F n t =
      Ring.choose (-(1 / p) : ℂ) (n + 1) * L ^ (n + 1) := by
    intro n
    simp only [hFdef]
    rw [integral_const_mul, (laplace_convPow hint n).2]
  simp only [htsum, hval] at hsum
  refine ⟨hL, ?_, hsum.unique (hasSum_choose_succ_mul_pow _ hL)⟩
  have := integrable_tsum_of_summable_integral_norm hF_int hF_sum
  simp only [htsum] at this
  exact this

/-! ### The kernel `ξ^{2/p-1}` and the functions `T_±` -/

/-- The kernel `ξ ↦ (Re ξ)^{r-1}`; on `(0, ∞)` it is `ξ^{r-1}`. -/
def powKernel (r : ℝ) (ζ : ℂ) : ℂ := ((ζ.re ^ (r - 1) : ℝ) : ℂ)

/-- Laplace transform of the power kernel: `𝓛[ξ^{r-1}](z) = Γ(r) z^{-r}` (the Gamma step, taken as
the hypothesis `hΓ`), together with the integrability of `e^{-zξ} ξ^{r-1}` on `(0, ∞)`. -/
theorem laplace_powKernel {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re)
    (hΓ : ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * z ^ (-(r : ℂ))) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * powKernel r t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * powKernel r t =
      (Real.Gamma r : ℂ) * z ^ (-(r : ℂ)) := by
  simp only [powKernel, ofReal_re]
  refine ⟨?_, hΓ⟩
  have hreal : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(z.re * t))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hr hz]
    exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos hr)).ne'
  refine Integrable.mono' hreal ?_ ?_
  · refine (Measurable.aestronglyMeasurable ?_)
    fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    rw [norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _), mul_comm]

/-- `ξ^{r-1} T(ξ) = ξ^{r-1} + (a ⋆ ξ^{r-1})(ξ)` for real `ξ > 0`. -/
theorem rpow_mul_ampT {p : ℝ} {s : ℂ} {B : ℂ → ℂ} {t : ℝ} (ht : 0 < t) :
    ((t ^ (2 / p - 1) : ℝ) : ℂ) * ampT p s B t =
      ((t ^ (2 / p - 1) : ℝ) : ℂ) + segConv (ampKernel p s B) (powKernel (2 / p)) t := by
  have h : ∫ u in (0 : ℝ)..1, ampKernel p s B (u * t) * powKernel (2 / p) ((1 - u) * t) =
      ((t ^ (2 / p - 1) : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..1, (((1 - u) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (u * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hre : ((1 - (u : ℂ)) * (t : ℂ)).re = (1 - u) * t := by simp
    simp only [powKernel, hre, Real.mul_rpow (sub_nonneg.2 hu.2) ht.le, ofReal_mul]
    ring
  rw [ampT, segConv, h]
  ring

/-! ### Lemma 7.1, equation (7.5) -/

/-- Lemma 7.1, Laplace form (7.5), from the Gamma integral with complex rate (`hΓ`, the planned
`laplace_cpow_mul_exp`) and the derivative of `laplacePhase` (`hd`):
`z^{-2/p} A_±(z) = e^{± iπ(1/2 - 1/p)}/Γ(2/p) ∫₀^∞ e^{-zξ} ξ^{2/p-1} T_±(ξ) dξ` for
`Re z > σ = κ + (1 + 1/p) C + 1`, where `‖B(t)‖ ≤ C e^{κ|t|}` on the real line. -/
theorem amplitudeLaplace_of {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hΓ : ∀ r : ℝ, 0 < r → ∀ z : ℂ, 0 < z.re →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
        (Real.Gamma r : ℂ) * z ^ (-(r : ℂ)))
    (hd : ∀ z : ℂ, a < z.re → HasDerivAt (laplacePhase p B)
      (1 + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ) z) :
    AmplitudeLaplaceStatement p B := by
  obtain ⟨κ, C, haκ, hκ0, hC0, hbdB⟩ := exists_real_bound_of_isLaplaceKernel hB
  have hpC : 0 ≤ (1 + 1 / p) * C := by positivity
  refine ⟨κ + (1 + 1 / p) * C + 1, fun s hs z hz ↦ ?_⟩
  have hzκ : κ < z.re := by linarith
  have hz0 : 0 < z.re := lt_of_le_of_lt hκ0 hzκ
  have hza : a < z.re := haκ.trans hzκ
  have hq : (1 + 1 / p) * C < (z.re - κ) ^ 2 := by nlinarith
  have hsn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hr : 0 < 2 / p := by positivity
  -- integrability of the basic kernels
  have hBc := continuous_ofReal_of_isLaplaceKernel hB
  have hintB : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * B t) (Ioi 0) :=
    integrableOn_exp_mul_of_le (M := C) 0 hzκ hBc.aestronglyMeasurable fun t ht ↦ by
      simpa [abs_of_pos ht] using hbdB t (by simp)
  have hintB1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * kernelOne B t) (Ioi 0) :=
    integrableOn_exp_mul_of_le (M := C) 1 hzκ
      ((Complex.continuous_ofReal.mul hBc).neg.aestronglyMeasurable) fun t ht ↦ by
        simpa [convPow] using norm_convPow_kernelOne_ofReal_le hC0 hbdB 0 ht.le
  -- the series `e_±`, `d`, the convolution `d ⋆ e_±` and `a_±`
  obtain ⟨heI, heL⟩ := laplace_expSeries hsn hzκ hintB
    fun n t ht ↦ norm_convPow_ofReal_le hC0 hbdB n ht.le
  obtain ⟨-, hdI, hdL⟩ := laplace_binomSeries hp hC0 hzκ hq hintB1
    fun n t ht ↦ norm_convPow_kernelOne_ofReal_le hC0 hbdB n ht.le
  obtain ⟨hdeI, hdeL⟩ := laplace_segConv hdI heI
  have haI : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * ampKernel p s B t) (Ioi 0) := by
    refine ((hdI.add heI).add hdeI).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [ampKernel, Pi.add_apply]
    ring
  have haL : ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * ampKernel p s B t =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * binomSeries p B t) +
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * expSeries s B t) +
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(z * t)) * segConv (binomSeries p B) (expSeries s B) t := by
    have hsum2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * binomSeries p B t +
        Complex.exp (-(z * t)) * expSeries s B t) (Ioi 0) := hdI.add heI
    rw [← integral_add hdI heI, ← integral_add hsum2 hdeI]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [ampKernel]
    ring
  -- the kernel `ξ^{r-1}` and `a ⋆ ξ^{r-1}`
  obtain ⟨hkI, hkL⟩ := laplace_powKernel hr hz0 (hΓ _ hr z hz0)
  obtain ⟨hakI, hakL⟩ := laplace_segConv haI hkI
  have hT : ∫ ξ in Ioi (0 : ℝ),
      Complex.exp (-(z * ξ)) * ((ξ ^ (2 / p - 1) : ℝ) : ℂ) * ampT p s B ξ =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * powKernel (2 / p) t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) *
          segConv (ampKernel p s B) (powKernel (2 / p)) t := by
    rw [← integral_add hkI hakI]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [mul_assoc, rpow_mul_ampT ht]
    simp only [powKernel, ofReal_re]
    ring
  -- the left side
  have hderiv : deriv (laplacePhase p B) z =
      1 + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * kernelOne B ξ := (hd z hza).deriv
  have hphase : laplacePhase p B z - z =
      1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * B ξ := by
    simp only [laplacePhase, neg_mul]
    ring
  rw [hT, hakL, hkL, haL, hdeL, hdL, heL, amplitude, hderiv, hphase]
  have hG : (Real.Gamma (2 / p) : ℂ) ≠ 0 := by exact_mod_cast (Real.Gamma_pos_of_pos hr).ne'
  have hpow : z ^ (-(2 / p : ℂ)) = z ^ (-((2 / p : ℝ) : ℂ)) := by push_cast; ring_nf
  rw [hpow, mul_add (s * Real.pi * I), Complex.exp_add]
  field_simp
  ring

end PWExtremals.AmplitudesConvolution
