/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.FourierContinuation

/-!
# Lemma 7.2: contour shift, Phragmén–Lindelöf and Laplace injectivity

Helper results for `PWExtremals.Proofs.FourierContinuation` (§7.2 of the paper, Lemma 7.2,
equations (7.11)–(7.12), and the first display of §7.3):

* `laplace_eq_zero'`: injectivity of the Laplace transform for continuous functions of
  exponential growth (via Fourier inversion);
* `exactCosine_of`: Lemma 7.2 (7.12) from the Laplace form (7.5) of the amplitudes
  (`AmplitudeLaplaceStatement`) and the regularity of `T_±` (`AmpTRegularStatement`);
* `remainderVanishes_of`: the remainder kernel `F` of (7.11) vanishes.
-/

@[expose] public noncomputable section

namespace PWExtremals.FourierContour

open MeasureTheory Complex Set Filter Topology FourierTransform

/-- Injectivity of the Laplace transform: a function continuous on `[0, ∞)` of exponential
growth whose Laplace transform vanishes on a right half-plane vanishes on `(0, ∞)`. -/
theorem laplace_eq_zero' {F : ℝ → ℂ} {c : ℝ} (hF : ContinuousOn F (Ici 0))
    (hb : ∃ C, ∀ t, 0 ≤ t → ‖F t‖ ≤ C * Real.exp (c * t))
    (h : ∀ z : ℂ, c < z.re → ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * F t = 0) :
    ∀ t, 0 < t → F t = 0 := by
  obtain ⟨C, hC⟩ := hb
  set x₀ : ℝ := c + 1
  set G : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun t ↦ Complex.exp (-(x₀ * t)) * F t) with hGdef
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(x₀ * t)) * F t) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (hF.mono Ioi_subset_Ici_self)
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ‖Complex.exp (-(x₀ * t)) * F t‖ ≤ C * Real.exp (-1 * t) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have : (-((x₀ : ℂ) * t)).re = -(x₀ * t) := by simp
    rw [this]
    calc Real.exp (-(x₀ * t)) * ‖F t‖ ≤ Real.exp (-(x₀ * t)) * (C * Real.exp (c * t)) :=
          mul_le_mul_of_nonneg_left (hC t (le_of_lt ht)) (Real.exp_pos _).le
      _ = C * Real.exp (-1 * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; simp only [x₀]; ring
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(x₀ * t)) * F t) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul C)
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    simpa using hbound t ht
  have hGint : Integrable G := (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hFG : 𝓕 G = 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [Pi.zero_apply]
    have := h (x₀ + 2 * Real.pi * w * I) (by simp [x₀])
    rw [← this, hGdef]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    funext t
    simp only [indicator, mem_Ioi, smul_eq_mul]
    split_ifs
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp
  intro t ht
  have hGc : ContinuousAt G t := by
    have : G =ᶠ[𝓝 t] fun t ↦ Complex.exp (-(x₀ * t)) * F t :=
      eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (mem_Ioi.2 ht)) fun s hs ↦ by
        simp [hGdef, mem_Ioi.1 hs]
    refine ContinuousAt.congr ?_ this.symm
    exact hcont.continuousAt (isOpen_Ioi.mem_nhds (mem_Ioi.2 ht))
  have hinv := hGint.fourierInv_fourier_eq (by rw [hFG]; exact integrable_zero _ _ _) hGc
  rw [hFG] at hinv
  have h0 : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by simp [Real.fourierInv_eq]
  rw [h0] at hinv
  have hGt : G t = Complex.exp (-(x₀ * t)) * F t := by simp [hGdef, ht]
  rw [hGt] at hinv
  exact (mul_eq_zero.1 hinv.symm).resolve_left (Complex.exp_ne_zero _)

/-- The horizontal strip `|Im ξ| < c` is open. -/
theorem isOpen_horizontalStrip (c : ℝ) : IsOpen (horizontalStrip c) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- The integrand `e^{-zζ} ζ^q T(ζ)` of the contour shift (principal power). -/
def shiftIntegrand (z : ℂ) (q : ℝ) (T : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  Complex.exp (-(z * ζ)) * ζ ^ (q : ℂ) * T ζ

/-- The integrand of the contour shift is holomorphic at points of the slit plane inside the
strip `|Im ζ| < 2π`. -/
theorem differentiableAt_shiftIntegrand {z : ℂ} {q : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) {ζ : ℂ} (hζ : ζ ∈ slitPlane)
    (him : |ζ.im| < 2 * Real.pi) : DifferentiableAt ℂ (shiftIntegrand z q T) ζ := by
  have hT' : DifferentiableAt ℂ T ζ :=
    hT.differentiableAt ((isOpen_horizontalStrip _).mem_nhds him)
  unfold shiftIntegrand
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ ↦ Complex.exp (-(z * ζ))) ζ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ ζ ^ (q : ℂ)) ζ :=
    differentiableAt_id.cpow_const hζ
  exact (h1.mul h2).mul hT'

/-- `x^q ≤ m^q + e^{|q| x}` for `0 < m ≤ x`. -/
theorem rpow_le_add_exp {x m q : ℝ} (hm : 0 < m) (hmx : m ≤ x) :
    x ^ q ≤ m ^ q + Real.exp (|q| * x) := by
  have hx : 0 < x := hm.trans_le hmx
  rcases le_or_gt q 0 with hq | hq
  · have := Real.rpow_le_rpow_of_nonpos hm hmx hq
    linarith [Real.exp_pos (|q| * x)]
  · have h1 : x ^ q ≤ Real.exp (|q| * x) := by
      rw [Real.rpow_def_of_pos hx, abs_of_pos hq]
      refine Real.exp_le_exp.2 ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.log_le_self hx.le) hq.le
    linarith [Real.rpow_pos_of_pos hm q]

/-- Pointwise bound for the integrand of the contour shift on the half-strip
`Re ζ ≥ 0`, `|Im ζ| ≤ H`. -/
theorem norm_shiftIntegrand_le {z : ℂ} {q c C H : ℝ} {T : ℂ → ℂ}
    (hC : ∀ ζ : ℂ, |ζ.im| ≤ H → ‖T ζ‖ ≤ C * Real.exp (c * |ζ.re|)) {ζ : ℂ}
    (hre : 0 ≤ ζ.re) (him : |ζ.im| ≤ H) {m : ℝ} (hm : 0 < m) (hmζ : m ≤ ‖ζ‖) :
    ‖shiftIntegrand z q T ζ‖ ≤
      C * Real.exp (|z.im| * H) * m ^ q * Real.exp ((c - z.re) * ζ.re) +
        C * Real.exp (|z.im| * H) * Real.exp (|q| * H) *
          Real.exp ((c + |q| - z.re) * ζ.re) := by
  have hTζ := hC ζ him
  rw [abs_of_nonneg hre] at hTζ
  have hexp : ‖Complex.exp (-(z * ζ))‖ ≤ Real.exp (|z.im| * H) * Real.exp (-(z.re * ζ.re)) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (-(z * ζ)).re = -(z.re * ζ.re) + z.im * ζ.im := by simp [mul_re]; ring
    rw [this]
    have : z.im * ζ.im ≤ |z.im| * H :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left him (abs_nonneg _))
    linarith
  have hnorm : ‖ζ‖ ≤ ζ.re + H := by
    have := Complex.norm_le_abs_re_add_abs_im ζ
    rw [abs_of_nonneg hre] at this
    linarith
  have hpow : ‖ζ ^ (q : ℂ)‖ ≤ m ^ q + Real.exp (|q| * H) * Real.exp (|q| * ζ.re) := by
    rw [Complex.norm_cpow_real, ← Real.exp_add]
    refine (rpow_le_add_exp hm hmζ).trans ?_
    gcongr
    nlinarith [abs_nonneg q]
  unfold shiftIntegrand
  rw [norm_mul, norm_mul]
  calc ‖Complex.exp (-(z * ζ))‖ * ‖ζ ^ (q : ℂ)‖ * ‖T ζ‖
      ≤ (Real.exp (|z.im| * H) * Real.exp (-(z.re * ζ.re))) *
          (m ^ q + Real.exp (|q| * H) * Real.exp (|q| * ζ.re)) * (C * Real.exp (c * ζ.re)) := by
        gcongr
    _ = _ := by
        have e1 : Real.exp ((c - z.re) * ζ.re) =
            Real.exp (-(z.re * ζ.re)) * Real.exp (c * ζ.re) := by
          rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp ((c + |q| - z.re) * ζ.re) =
            Real.exp (-(z.re * ζ.re)) * Real.exp (|q| * ζ.re) * Real.exp (c * ζ.re) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e1, e2]
        ring

/-- A point of `uIcc 0 h` has absolute value at most `|h|`. -/
theorem abs_le_of_mem_uIcc_zero {y h : ℝ} (hy : y ∈ uIcc 0 h) : |y| ≤ |h| := by
  rcases le_total 0 h with h0 | h0
  · rw [uIcc_of_le h0] at hy
    rw [abs_of_nonneg hy.1, abs_of_nonneg h0]; exact hy.2
  · rw [uIcc_of_ge h0] at hy
    rw [abs_of_nonpos hy.2, abs_of_nonpos h0]; linarith [hy.1]

/-- `|y|^q` is interval integrable on `[0, h]` for `q > -1`. -/
theorem intervalIntegrable_abs_rpow {q : ℝ} (hq : -1 < q) (h : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ |y| ^ q) volume 0 h := by
  rcases le_total 0 h with h0 | h0
  · refine (intervalIntegral.intervalIntegrable_rpow' hq (a := 0) (b := h)).congr ?_
    intro y hy
    rw [uIoc_of_le h0] at hy
    simp [abs_of_pos hy.1]
  · have h1 : IntervalIntegrable (fun y : ℝ ↦ (-y) ^ q) volume 0 h := by
      have := (IntervalIntegrable.iff_comp_neg (f := fun y : ℝ ↦ y ^ q) (a := 0) (b := -h)).1
        (intervalIntegral.intervalIntegrable_rpow' hq)
      simpa using this
    refine h1.congr ?_
    intro y hy
    rw [uIoc_of_ge h0] at hy
    simp [abs_of_nonpos hy.2]

/-- `∫_{(δ, ∞)} f → ∫_{(0, ∞)} f` as `δ → 0⁺`. -/
theorem tendsto_setIntegral_Ioi {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun δ : ℝ ↦ ∫ t in Ioi δ, f t) (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, f t)) := by
  have heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ t in Ioi δ, f t = ∫ t in Ioi 0, (Ioi δ).indicator f t := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 1
    rw [inter_eq_right.2 (Ioi_subset_Ioi (le_of_lt hδ))]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Eventually.of_forall fun δ ↦ hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun δ ↦ Eventually.of_forall fun t ↦ norm_indicator_le_norm_self _ _)
    hf.norm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < t :=
    nhdsWithin_le_nhds (Iio_mem_nhds (mem_Ioi.1 ht))
  filter_upwards [this] with δ hδ
  simp [indicator, hδ]


/-- Bound for the integrand of the contour shift on the line `Im ζ = h`. -/
theorem norm_shiftIntegrand_add_le {z : ℂ} {q c C h : ℝ} {T : ℂ → ℂ}
    (hC : ∀ ζ : ℂ, |ζ.im| ≤ |h| → ‖T ζ‖ ≤ C * Real.exp (c * |ζ.re|)) (hh0 : h ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖shiftIntegrand z q T (t + h * I)‖ ≤
      C * Real.exp (|z.im| * |h|) * |h| ^ q * Real.exp (-(z.re - c) * t) +
        C * Real.exp (|z.im| * |h|) * Real.exp (|q| * |h|) *
          Real.exp (-(z.re - c - |q|) * t) := by
  have := norm_shiftIntegrand_le (z := z) (q := q) hC (ζ := t + h * I) (by simpa using ht)
    (by simp) (abs_pos.2 hh0) (by simpa using Complex.abs_im_le_norm ((t : ℂ) + h * I))
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
    add_zero] at this
  convert this using 3 <;> ring_nf

/-- The integrand of the contour shift is continuous on the line `Im ζ = h`, `0 < |h| < 2π`. -/
theorem continuous_shiftIntegrand_add {z : ℂ} {q h : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) (hh0 : h ≠ 0)
    (hh : |h| < 2 * Real.pi) : Continuous fun t : ℝ ↦ shiftIntegrand z q T (t + h * I) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  exact (differentiableAt_shiftIntegrand hT (Or.inr (by simpa using hh0))
    (by simpa using hh)).continuousAt.comp (by fun_prop)

/-- The integrand of the contour shift is integrable on the line `Im ζ = h`. -/
theorem integrableOn_shiftIntegrand_add {z : ℂ} {q c C h : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi)))
    (hC : ∀ ζ : ℂ, |ζ.im| ≤ |h| → ‖T ζ‖ ≤ C * Real.exp (c * |ζ.re|))
    (hh0 : h ≠ 0) (hh : |h| < 2 * Real.pi) (hz : c + |q| < z.re) :
    IntegrableOn (fun t : ℝ ↦ shiftIntegrand z q T (t + h * I)) (Ioi 0) := by
  have hb1 : 0 < z.re - c := by linarith [abs_nonneg q]
  have hb2 : 0 < z.re - c - |q| := by linarith
  have hg : IntegrableOn (fun t : ℝ ↦
      C * Real.exp (|z.im| * |h|) * |h| ^ q * Real.exp (-(z.re - c) * t) +
        C * Real.exp (|z.im| * |h|) * Real.exp (|q| * |h|) *
          Real.exp (-(z.re - c - |q|) * t)) (Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hb1).const_mul _).add
      ((exp_neg_integrableOn_Ioi 0 hb2).const_mul _)
  refine Integrable.mono' hg
    ((continuous_shiftIntegrand_add hT hh0 hh).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
  exact norm_shiftIntegrand_add_le hC hh0 (le_of_lt ht)

/-- The contour shift: for `0 < |h| < 2π` and `Re z > c + |q|`,
`∫₀^∞ e^{-zt} t^q T(t) dt = ∫₀^∞ e^{-z(t+ih)} (t+ih)^q T(t+ih) dt
+ i ∫₀^h e^{-z(iy)} (iy)^q T(iy) dy`,
by Cauchy's theorem on the rectangles `[δ, R] × [0, h]` and the limits `R → ∞`, `δ → 0⁺`. -/
theorem contour_shift {z : ℂ} {q c C h : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi)))
    (hC : ∀ ζ : ℂ, |ζ.im| ≤ |h| → ‖T ζ‖ ≤ C * Real.exp (c * |ζ.re|))
    (hh0 : h ≠ 0) (hh : |h| < 2 * Real.pi) (hq : -1 < q) (hz : c + |q| < z.re) :
    ∫ t in Ioi (0 : ℝ), shiftIntegrand z q T t =
      (∫ t in Ioi (0 : ℝ), shiftIntegrand z q T (t + h * I)) +
        I * ∫ y in (0 : ℝ)..h, shiftIntegrand z q T (y * I) := by
  set f := shiftIntegrand z q T with hfdef
  have hqa : 0 ≤ |q| := abs_nonneg q
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 (by simp))
    simpa using this
  have hdiff : ∀ ζ : ℂ, ζ ∈ slitPlane → |ζ.im| ≤ |h| → DifferentiableAt ℂ f ζ :=
    fun ζ hζ him ↦ differentiableAt_shiftIntegrand hT hζ (him.trans_lt hh)
  -- the rectangle identity
  have key_rect : ∀ δ R : ℝ, 0 < δ → δ ≤ R →
      (∫ x in δ..R, f x) - (∫ x in δ..R, f (x + h * I)) + I * (∫ y in (0 : ℝ)..h, f (R + y * I)) -
        I * (∫ y in (0 : ℝ)..h, f (δ + y * I)) = 0 := by
    intro δ R hδ hδR
    have := integral_boundary_rect_eq_zero_of_differentiableOn f (δ : ℂ) ((R : ℂ) + h * I) ?_
    · simpa using this
    intro ζ hζ
    rw [mem_reProdIm] at hζ
    simp only [ofReal_re, add_re, ofReal_im, mul_re, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hζ
    have hre : 0 < ζ.re := by
      have := hζ.1.1
      rw [min_eq_left hδR] at this
      linarith
    refine (hdiff ζ (Or.inl hre) ?_).differentiableWithinAt
    exact abs_le_of_mem_uIcc_zero hζ.2
  -- integrability on the real axis
  have hcont_real : ContinuousOn (fun t : ℝ ↦ f t) (Ioi 0) := fun t ht ↦
    (hdiff t (Or.inl (by simpa using ht)) (by simp)).continuousAt.comp_continuousWithinAt
      continuous_ofReal.continuousWithinAt
  have int1 : IntegrableOn (fun t : ℝ ↦ f t) (Ioi 0) := by
    have hb : 0 < z.re - c := by linarith
    have hg : IntegrableOn (fun t : ℝ ↦ C * (t ^ q * Real.exp (-(z.re - c) * t ^ (1 : ℝ))))
        (Ioi 0) := (integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hb).const_mul C
    refine Integrable.mono' hg (hcont_real.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
    have ht : 0 < t := ht
    rw [Real.rpow_one]
    simp only [hfdef, shiftIntegrand, norm_mul, Complex.norm_exp, Complex.norm_cpow_real,
      Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hT := hC t (by simp)
    simp only [ofReal_re, abs_of_pos ht] at hT
    have : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
    rw [this]
    calc Real.exp (-(z.re * t)) * t ^ q * ‖T t‖
        ≤ Real.exp (-(z.re * t)) * t ^ q * (C * Real.exp (c * t)) := by
          gcongr
      _ = C * (t ^ q * Real.exp (-(z.re - c) * t)) := by
          rw [show -(z.re - c) * t = -(z.re * t) + c * t by ring, Real.exp_add]; ring
  -- integrability on the shifted line
  have hb1 : 0 < z.re - c := by linarith
  have hb2 : 0 < z.re - c - |q| := by linarith
  set K := C * Real.exp (|z.im| * |h|)
  have int2 : IntegrableOn (fun t : ℝ ↦ f (t + h * I)) (Ioi 0) :=
    integrableOn_shiftIntegrand_add hT hC hh0 hh hz
  -- the right edge vanishes in the limit
  have right_edge : Tendsto (fun R : ℝ ↦ ∫ y in (0 : ℝ)..h, f (R + y * I)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ ↦ (K * 1 ^ q * Real.exp (-(z.re - c) * R) +
        K * Real.exp (|q| * |h|) * Real.exp (-(z.re - c - |q|) * R)) * |h - 0|) atTop
        (𝓝 ((K * 1 ^ q * 0 + K * Real.exp (|q| * |h|) * 0) * |h - 0|)) := by
      have e1 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hb1))
      have e2 := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hb2))
      exact ((e1.const_mul _).add (e2.const_mul _)).mul_const _
    simp only [mul_zero, add_zero, zero_mul] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hy' : |y| ≤ |h| := abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
    have := norm_shiftIntegrand_le (z := z) (q := q) hC (ζ := R + y * I)
      (by simp; linarith) (by simpa using hy') one_pos
      (by
        have := Complex.abs_re_le_norm ((R : ℂ) + y * I)
        simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
          sub_self, add_zero] at this
        linarith [le_abs_self R])
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero] at this
    convert this using 3 <;> ring_nf
  -- first limit: `R → ∞`
  have step1 : ∀ δ : ℝ, 0 < δ →
      (∫ t in Ioi δ, f t) - (∫ t in Ioi δ, f (t + h * I)) -
        I * (∫ y in (0 : ℝ)..h, f (δ + y * I)) = 0 := by
    intro δ hδ
    have hA := intervalIntegral_tendsto_integral_Ioi δ (int1.mono_set (Ioi_subset_Ioi hδ.le))
      tendsto_id
    have hB := intervalIntegral_tendsto_integral_Ioi δ (int2.mono_set (Ioi_subset_Ioi hδ.le))
      tendsto_id
    have hlim := ((hA.sub hB).add (right_edge.const_mul I)).sub_const
      (I * ∫ y in (0 : ℝ)..h, f (δ + y * I))
    have h0 : Tendsto (fun R : ℝ ↦ (∫ x in δ..id R, f x) - (∫ x in δ..id R, f (x + h * I)) +
        I * (∫ y in (0 : ℝ)..h, f (R + y * I)) - I * (∫ y in (0 : ℝ)..h, f (δ + y * I)))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop δ] with R hR
      exact (key_rect δ R hδ hR).symm
    have := tendsto_nhds_unique hlim h0
    rw [mul_zero, add_zero] at this
    exact this
  -- second limit: `δ → 0⁺`
  have lim_c : Tendsto (fun δ : ℝ ↦ ∫ y in (0 : ℝ)..h, f (δ + y * I)) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..h, f (y * I))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ K * |y| ^ q + K * Real.exp (|q| * |h|)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_uIoc
      have hy' : |y| ≤ |h| := abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
      exact (hdiff _ (Or.inl (by simpa using hδ)) (by simpa using hy')).continuousAt
        |>.comp_continuousWithinAt (by fun_prop)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      filter_upwards [Measure.ae_ne volume 0] with y hy0 hy
      have hy' : |y| ≤ |h| := abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
      have := norm_shiftIntegrand_le (z := z) (q := q) hC (ζ := δ + y * I)
        (by simpa using hδ.1.le) (by simpa using hy') (abs_pos.2 hy0)
        (by simpa using Complex.abs_im_le_norm ((δ : ℂ) + y * I))
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
        add_zero] at this
      refine this.trans ?_
      have e1 : Real.exp ((c - z.re) * δ) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.1.le)
      have e2 : Real.exp ((c + |q| - z.re) * δ) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.1.le)
      have : 0 ≤ K * |y| ^ q := by positivity
      have : 0 ≤ K * Real.exp (|q| * |h|) := by positivity
      calc K * |y| ^ q * Real.exp ((c - z.re) * δ) +
            K * Real.exp (|q| * |h|) * Real.exp ((c + |q| - z.re) * δ)
          ≤ K * |y| ^ q * 1 + K * Real.exp (|q| * |h|) * 1 := by gcongr
        _ = _ := by ring
    · exact ((intervalIntegrable_abs_rpow hq h).const_mul K).add intervalIntegrable_const
    · filter_upwards [Measure.ae_ne volume 0] with y hy0 hy
      have hy' : |y| ≤ |h| := abs_le_of_mem_uIcc_zero (uIoc_subset_uIcc hy)
      have hc : ContinuousAt f (y * I) :=
        (hdiff _ (Or.inr (by simpa using hy0)) (by simpa using hy')).continuousAt
      have hg : Tendsto (fun δ : ℝ ↦ (δ : ℂ) + y * I) (𝓝 0) (𝓝 (y * I)) := by
        have : Continuous fun δ : ℝ ↦ (δ : ℂ) + y * I := by fun_prop
        simpa using this.tendsto 0
      exact (hc.tendsto.comp hg).mono_left nhdsWithin_le_nhds
  have hlim := ((tendsto_setIntegral_Ioi int1).sub (tendsto_setIntegral_Ioi int2)).sub
    (lim_c.const_mul I)
  have h0 : Tendsto (fun δ : ℝ ↦ (∫ t in Ioi δ, f t) - (∫ t in Ioi δ, f (t + h * I)) -
      I * (∫ y in (0 : ℝ)..h, f (δ + y * I))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (step1 δ hδ).symm
  have := tendsto_nhds_unique hlim h0
  linear_combination this

/-- `(iy)^q = y^q e^{iπq/2}` for `y > 0` (principal power). -/
theorem ofReal_mul_I_cpow {y : ℝ} (hy : 0 < y) (q : ℝ) :
    ((y : ℂ) * I) ^ (q : ℂ) = ((y ^ q : ℝ) : ℂ) * Complex.exp (Real.pi / 2 * I * q) := by
  rw [cpow_def_of_ne_zero (by simp [hy.ne']), log_ofReal_mul hy I_ne_zero, log_I,
    Real.rpow_def_of_pos hy, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `(-iy)^q = y^q e^{-iπq/2}` for `y > 0` (principal power). -/
theorem neg_ofReal_mul_I_cpow {y : ℝ} (hy : 0 < y) (q : ℝ) :
    (((-y : ℝ) : ℂ) * I) ^ (q : ℂ) =
      ((y ^ q : ℝ) : ℂ) * Complex.exp (-(Real.pi / 2 * I * q)) := by
  have e : ((-y : ℝ) : ℂ) * I = (y : ℂ) * (-I) := by push_cast; ring
  rw [e, cpow_def_of_ne_zero (by simp [hy.ne']), log_ofReal_mul hy (neg_ne_zero.2 I_ne_zero),
    log_neg_I, Real.rpow_def_of_pos hy, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The remainder kernel `F` in terms of the integrands of the contour shift with `z = 0`. -/
theorem remainderKernel_eq (p : ℝ) (Tp Tm : ℂ → ℂ) (t : ℝ) :
    remainderKernel p Tp Tm t =
      Complex.exp (Real.pi * I * (1 / 2 - 1 / p)) *
          shiftIntegrand 0 (2 / p - 1) Tp (t + Real.pi * I) -
        Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) *
          shiftIntegrand 0 (2 / p - 1) Tm (t + ((-Real.pi : ℝ) : ℂ) * I) := by
  simp only [remainderKernel, shiftIntegrand, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  push_cast
  ring_nf

/-- `‖e^{±iπx}‖ = 1` for real `x`. -/
theorem norm_exp_pi_mul_I_mul (x : ℂ) (hx : x.im = 0) :
    ‖Complex.exp (Real.pi * I * x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [mul_re, hx]

/-- Continuity and exponential bound of the remainder kernel `F` of (7.11). -/
theorem remainderKernel_continuous_bound {p c C : ℝ} {Tp Tm : ℂ → ℂ}
    (hTp : DifferentiableOn ℂ Tp (horizontalStrip (2 * Real.pi)))
    (hTm : DifferentiableOn ℂ Tm (horizontalStrip (2 * Real.pi)))
    (hCp : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖Tp ζ‖ ≤ C * Real.exp (c * |ζ.re|))
    (hCm : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖Tm ζ‖ ≤ C * Real.exp (c * |ζ.re|)) :
    Continuous (remainderKernel p Tp Tm) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      ‖remainderKernel p Tp Tm t‖ ≤ K * Real.exp ((c + |2 / p - 1|) * t) := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hpi' : |Real.pi| < 2 * Real.pi := by
    rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  have hmpi : (-Real.pi : ℝ) ≠ 0 := neg_ne_zero.2 hpi
  have hmpi' : |-Real.pi| < 2 * Real.pi := by rwa [abs_neg]
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hCp 0 (by simp [Real.pi_pos.le]))
    simpa using this
  refine ⟨?_, ?_⟩
  · have := ((continuous_shiftIntegrand_add (z := 0) (q := 2 / p - 1) hTp hpi hpi').const_mul
      (Complex.exp (Real.pi * I * (1 / 2 - 1 / p)))).sub
      ((continuous_shiftIntegrand_add (z := 0) (q := 2 / p - 1) hTm hmpi hmpi').const_mul
      (Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p)))))
    convert this using 1
    funext t
    exact remainderKernel_eq p Tp Tm t
  · set q := 2 / p - 1
    refine ⟨2 * (C * Real.pi ^ q + C * Real.exp (|q| * Real.pi)), by positivity, fun t ht ↦ ?_⟩
    have hCp' : ∀ ζ : ℂ, |ζ.im| ≤ |Real.pi| → ‖Tp ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
      rw [abs_of_pos Real.pi_pos]; exact hCp
    have hCm' : ∀ ζ : ℂ, |ζ.im| ≤ |-Real.pi| → ‖Tm ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
      rw [abs_neg, abs_of_pos Real.pi_pos]; exact hCm
    have b1 := norm_shiftIntegrand_add_le (z := 0) (q := q) hCp' hpi ht
    have b2 := norm_shiftIntegrand_add_le (z := 0) (q := q) hCm' hmpi ht
    simp only [zero_im, abs_zero, zero_mul, Real.exp_zero, mul_one, zero_re, abs_neg,
      abs_of_pos Real.pi_pos] at b1 b2
    have hx : ((1 / 2 - 1 / (p : ℂ))).im = 0 := by simp
    have hx' : (-(1 / 2 - 1 / (p : ℂ))).im = 0 := by simp
    have he1 : Real.exp (-(0 - c) * t) ≤ Real.exp ((c + |q|) * t) :=
      Real.exp_le_exp.2 (by nlinarith [abs_nonneg q])
    have he2 : Real.exp (-(0 - c - |q|) * t) = Real.exp ((c + |q|) * t) := by ring_nf
    rw [remainderKernel_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_exp_pi_mul_I_mul _ hx,
      show -(↑Real.pi * I * (1 / 2 - 1 / (p : ℂ))) = ↑Real.pi * I * (-(1 / 2 - 1 / (p : ℂ)))
        by ring, norm_exp_pi_mul_I_mul _ hx', one_mul, one_mul]
    rw [he2] at b1 b2
    have : 0 ≤ C * Real.pi ^ q := by positivity
    calc _ ≤ (C * Real.pi ^ q * Real.exp (-(0 - c) * t) +
            C * Real.exp (|q| * Real.pi) * Real.exp ((c + |q|) * t)) +
          (C * Real.pi ^ q * Real.exp (-(0 - c) * t) +
            C * Real.exp (|q| * Real.pi) * Real.exp ((c + |q|) * t)) := add_le_add b1 b2
      _ ≤ (C * Real.pi ^ q * Real.exp ((c + |q|) * t) +
            C * Real.exp (|q| * Real.pi) * Real.exp ((c + |q|) * t)) +
          (C * Real.pi ^ q * Real.exp ((c + |q|) * t) +
            C * Real.exp (|q| * Real.pi) * Real.exp ((c + |q|) * t)) := by gcongr
      _ = _ := by ring

/-- Laplace transform of a continuous function of exponential growth: integrability and the
bound `‖𝓛F(z)‖ ≤ K / (Re z - c)`. -/
theorem laplace_integrable_norm_le {F : ℝ → ℂ} (hF : Continuous F) {K c : ℝ}
    (hb : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ K * Real.exp (c * t)) {z : ℂ} (hz : c < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z * t)) * F t) (Ioi 0) ∧
      ‖∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * F t‖ ≤ K / (z.re - c) := by
  have hb' : 0 < z.re - c := by linarith
  have hpt : ∀ t : ℝ, 0 ≤ t →
      ‖Complex.exp (-(z * t)) * F t‖ ≤ K * Real.exp (-(z.re - c) * t) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
    rw [this]
    calc Real.exp (-(z.re * t)) * ‖F t‖ ≤ Real.exp (-(z.re * t)) * (K * Real.exp (c * t)) :=
          mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
      _ = K * Real.exp (-(z.re - c) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hg : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-(z.re - c) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb').const_mul K
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Complex.exp (-(z * t)) * F t‖ ≤ K * Real.exp (-(z.re - c) * t) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ hpt t (le_of_lt ht))
  refine ⟨Integrable.mono' hg (by fun_prop) hae, ?_⟩
  refine (norm_integral_le_of_norm_le hg hae).trans (le_of_eq ?_)
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -(z.re - c)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at this
  rw [this]
  field_simp

/-- `t ↦ t^q` (cast to `ℂ`) is interval integrable for `q > -1`. -/
theorem intervalIntegrable_ofReal_rpow {q : ℝ} (hq : -1 < q) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ((s ^ q : ℝ) : ℂ)) volume a b := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := a) (b := b) hq
  exact ⟨h.1.ofReal, h.2.ofReal⟩

/-- `s ↦ T(is)` is continuous on `[0, π]` when `T` is holomorphic in the strip `|Im| < 2π`. -/
theorem continuousOn_comp_I_mul {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) :
    ContinuousOn (fun s : ℝ ↦ T (I * s)) (uIcc 0 Real.pi) := by
  intro s hs
  have hs' : |s| ≤ |Real.pi| := abs_le_of_mem_uIcc_zero hs
  rw [abs_of_pos Real.pi_pos] at hs'
  have hmem : I * (s : ℂ) ∈ horizontalStrip (2 * Real.pi) := by
    change |(I * (s : ℂ)).im| < 2 * Real.pi
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    linarith [Real.pi_pos]
  exact ((hT.differentiableAt ((isOpen_horizontalStrip _).mem_nhds hmem)).continuousAt.comp
    (f := fun s : ℝ ↦ I * (s : ℂ)) (by fun_prop)).continuousWithinAt

/-- Pointwise form of the upper segment term: for `y > 0`,
`e^{iπz} e^{iπ(1/2-1/p)} e^{-z(iy)} (iy)^{2/p-1} T(iy) = y^{2/p-1} T(iy) e^{i(π-y)z}`. -/
theorem segment_pointwise_plus {p : ℝ} {z : ℂ} {Tp : ℂ → ℂ} {y : ℝ} (hy0 : 0 < y) :
    Complex.exp (Real.pi * I * z) * Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) *
      shiftIntegrand z (2 / p - 1) Tp (y * I) =
      ((y ^ (2 / p - 1) : ℝ) : ℂ) * (Tp (I * y) * Complex.exp ((Real.pi - y) * z * I)) := by
  simp only [shiftIntegrand]
  rw [ofReal_mul_I_cpow hy0, show (y : ℂ) * I = I * y by ring]
  have e : Complex.exp (Real.pi * I * z) * Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) *
      Complex.exp (-(z * (I * y))) * Complex.exp (Real.pi / 2 * I * ((2 / p - 1 : ℝ) : ℂ)) =
      Complex.exp ((Real.pi - y) * z * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (((y ^ (2 / p - 1) : ℝ) : ℂ) * Tp (I * y)) * e

/-- Pointwise form of the lower segment term: for `s > 0`,
`e^{-iπz} e^{-iπ(1/2-1/p)} e^{-z(-is)} (-is)^{2/p-1} T₋(-is) = s^{2/p-1} T₊(is) e^{-i(π-s)z}`. -/
theorem segment_pointwise_minus {p : ℝ} {z : ℂ} {Tp Tm : ℂ → ℂ} (hneg : ∀ ξ, Tp (-ξ) = Tm ξ)
    {s : ℝ} (hs0 : 0 < s) :
    Complex.exp (-(Real.pi * I * z)) * Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) *
      shiftIntegrand z (2 / p - 1) Tm (((-s : ℝ) : ℂ) * I) =
      ((s ^ (2 / p - 1) : ℝ) : ℂ) * (Tp (I * s) * Complex.exp (-((Real.pi - s) * z) * I)) := by
  simp only [shiftIntegrand]
  rw [neg_ofReal_mul_I_cpow hs0, ← hneg, show -(((-s : ℝ) : ℂ) * I) = I * s by push_cast; ring]
  have e : Complex.exp (-(Real.pi * I * z)) *
      Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) *
      Complex.exp (-(z * (((-s : ℝ) : ℂ) * I))) *
      Complex.exp (-(Real.pi / 2 * I * ((2 / p - 1 : ℝ) : ℂ))) =
      Complex.exp (-((Real.pi - s) * z) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (((s ^ (2 / p - 1) : ℝ) : ℂ) * Tp (I * s)) * e

/-- The segment terms of the two contour shifts combine into the cosine integral `E`. -/
theorem segment_combination {p : ℝ} {z : ℂ} {Tp Tm : ℂ → ℂ}
    (hTp : DifferentiableOn ℂ Tp (horizontalStrip (2 * Real.pi)))
    (hneg : ∀ ξ, Tp (-ξ) = Tm ξ) (hq : -1 < 2 / p - 1) :
    Complex.exp (Real.pi * I * z) * (Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) *
        (I * ∫ y in (0 : ℝ)..Real.pi, shiftIntegrand z (2 / p - 1) Tp (y * I))) -
      Complex.exp (-(Real.pi * I * z)) * (Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) *
        (I * ∫ y in (0 : ℝ)..(-Real.pi), shiftIntegrand z (2 / p - 1) Tm (y * I))) =
      2 * I * ∫ s in (0 : ℝ)..Real.pi,
        ((s ^ (2 / p - 1) : ℝ) : ℂ) * Tp (I * s) * Complex.cos ((Real.pi - s) * z) := by
  have hS : ∫ y in (0 : ℝ)..(-Real.pi), shiftIntegrand z (2 / p - 1) Tm (y * I) =
      -∫ s in (0 : ℝ)..Real.pi, shiftIntegrand z (2 / p - 1) Tm (((-s : ℝ) : ℂ) * I) := by
    rw [intervalIntegral.integral_comp_neg
      (fun y : ℝ ↦ shiftIntegrand z (2 / p - 1) Tm (y * I)), neg_zero,
      intervalIntegral.integral_symm]
  have h1 : Complex.exp (Real.pi * I * z) * (Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) *
      (I * ∫ y in (0 : ℝ)..Real.pi, shiftIntegrand z (2 / p - 1) Tp (y * I))) =
      I * ∫ s in (0 : ℝ)..Real.pi, ((s ^ (2 / p - 1) : ℝ) : ℂ) *
        (Tp (I * s) * Complex.exp ((Real.pi - s) * z * I)) := by
    have : ∀ X : ℂ, Complex.exp (Real.pi * I * z) *
        (Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) * (I * X)) =
        I * (Complex.exp (Real.pi * I * z) *
          Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) * X) := fun X ↦ by ring
    rw [this, ← intervalIntegral.integral_const_mul]
    refine congrArg (fun X ↦ I * X) ?_
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hy
    exact segment_pointwise_plus hy.1
  have h2 : Complex.exp (-(Real.pi * I * z)) *
      (Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) *
        (I * ∫ y in (0 : ℝ)..(-Real.pi), shiftIntegrand z (2 / p - 1) Tm (y * I))) =
      -(I * ∫ s in (0 : ℝ)..Real.pi, ((s ^ (2 / p - 1) : ℝ) : ℂ) *
        (Tp (I * s) * Complex.exp (-((Real.pi - s) * z) * I))) := by
    have : ∀ X : ℂ, Complex.exp (-(Real.pi * I * z)) *
        (Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) * (I * -X)) =
        -(I * (Complex.exp (-(Real.pi * I * z)) *
          Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) * X)) := fun X ↦ by ring
    rw [hS, this, ← intervalIntegral.integral_const_mul]
    refine congrArg (fun X ↦ -(I * X)) ?_
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le Real.pi_pos.le] at hs
    exact segment_pointwise_minus hneg hs.1
  have hcont : ∀ w : ℝ → ℂ, Continuous w → IntervalIntegrable
      (fun s : ℝ ↦ ((s ^ (2 / p - 1) : ℝ) : ℂ) * (Tp (I * s) * w s)) volume 0 Real.pi :=
    fun w hw ↦ (intervalIntegrable_ofReal_rpow hq 0 Real.pi).mul_continuousOn
      ((continuousOn_comp_I_mul hTp).mul hw.continuousOn)
  rw [h1, h2, sub_neg_eq_add, ← mul_add, ← intervalIntegral.integral_add
    (hcont _ (by fun_prop)) (hcont _ (by fun_prop))]
  have hC : ∫ s in (0 : ℝ)..Real.pi,
      (((s ^ (2 / p - 1) : ℝ) : ℂ) * (Tp (I * s) * Complex.exp ((Real.pi - s) * z * I)) +
        ((s ^ (2 / p - 1) : ℝ) : ℂ) * (Tp (I * s) * Complex.exp (-((Real.pi - s) * z) * I))) =
      2 * ∫ s in (0 : ℝ)..Real.pi,
        ((s ^ (2 / p - 1) : ℝ) : ℂ) * Tp (I * s) * Complex.cos ((Real.pi - s) * z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have := Complex.two_cos ((Real.pi - s) * z)
    linear_combination (-(((s ^ (2 / p - 1) : ℝ) : ℂ) * Tp (I * s))) * this
  rw [hC]
  ring

/-- The shifted-line terms of the two contour shifts combine into the Laplace transform of the
remainder kernel `F` of (7.11). -/
theorem remainder_combination {p c C : ℝ} {z : ℂ} {Tp Tm : ℂ → ℂ}
    (hTp : DifferentiableOn ℂ Tp (horizontalStrip (2 * Real.pi)))
    (hTm : DifferentiableOn ℂ Tm (horizontalStrip (2 * Real.pi)))
    (hCp : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖Tp ζ‖ ≤ C * Real.exp (c * |ζ.re|))
    (hCm : ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖Tm ζ‖ ≤ C * Real.exp (c * |ζ.re|))
    (hz : c + |2 / p - 1| < z.re) :
    Complex.exp (Real.pi * I * z) * (Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p)) *
        ∫ t in Ioi (0 : ℝ), shiftIntegrand z (2 / p - 1) Tp (t + Real.pi * I)) -
      Complex.exp (-(Real.pi * I * z)) * (Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) *
        ∫ t in Ioi (0 : ℝ), shiftIntegrand z (2 / p - 1) Tm (t + ((-Real.pi : ℝ) : ℂ) * I)) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * remainderKernel p Tp Tm t := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hpi' : |Real.pi| < 2 * Real.pi := by
    rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  have hmpi : (-Real.pi : ℝ) ≠ 0 := neg_ne_zero.2 hpi
  have hmpi' : |-Real.pi| < 2 * Real.pi := by rwa [abs_neg]
  have hCp' : ∀ ζ : ℂ, |ζ.im| ≤ |Real.pi| → ‖Tp ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
    rw [abs_of_pos Real.pi_pos]; exact hCp
  have hCm' : ∀ ζ : ℂ, |ζ.im| ≤ |-Real.pi| → ‖Tm ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
    rw [abs_neg, abs_of_pos Real.pi_pos]; exact hCm
  have ip := integrableOn_shiftIntegrand_add hTp hCp' hpi hpi' hz
  have im := integrableOn_shiftIntegrand_add hTm hCm' hmpi hmpi' hz
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((ip.const_mul _).const_mul _) ((im.const_mul _).const_mul _)]
  congr 1
  funext t
  rw [remainderKernel_eq]
  simp only [shiftIntegrand, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  have e1 : Complex.exp (Real.pi * I * z) * Complex.exp (-(z * (t + Real.pi * I))) =
      Complex.exp (-(z * t)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(Real.pi * I * z)) *
      Complex.exp (-(z * (t + ((-Real.pi : ℝ) : ℂ) * I))) = Complex.exp (-(z * t)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p)) =
      Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) := by congr 1; ring
  rw [e3]
  linear_combination
    (Complex.exp (Real.pi * I * (1 / 2 - 1 / p)) * ((t : ℂ) + Real.pi * I) ^ ((2 / p - 1 : ℝ) : ℂ) *
      Tp (t + Real.pi * I)) * e1 -
    (Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) *
      ((t : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) ^ ((2 / p - 1 : ℝ) : ℂ) *
      Tm (t + ((-Real.pi : ℝ) : ℂ) * I)) * e2

/-- The amplitudes only depend on the phase near the point: if `ρ = ρ'` on `Re z > a`, then
`A_±` built from `ρ` and from `ρ'` agree there. -/
theorem amplitude_eq_of_eqOn {p a : ℝ} {ρ ρ' : ℂ → ℂ} (h : ∀ z : ℂ, a < z.re → ρ z = ρ' z)
    (s : ℂ) {z : ℂ} (hz : a < z.re) : amplitude p ρ s z = amplitude p ρ' s z := by
  have hev : ρ =ᶠ[𝓝 z] ρ' :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hz) fun w hw ↦ h w hw
  simp only [amplitude, hev.deriv_eq, h z hz]

/-- Holomorphy of `T_±` in the strip `|Im| < 2π` and a common exponential bound on the closed
strip `|Im| ≤ π`, from `AmpTRegularStatement`. -/
theorem ampT_strip_data {p : ℝ} {B : ℂ → ℂ} (hR : AmpTRegularStatement p B) :
    ∃ C c : ℝ, ∀ s : ℂ, (s = 1 ∨ s = -1) →
      DifferentiableOn ℂ (ampT p s B) (horizontalStrip (2 * Real.pi)) ∧
      ∀ ζ : ℂ, |ζ.im| ≤ Real.pi → ‖ampT p s B ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hπ2 : Real.pi < 2 * Real.pi := by linarith
  obtain ⟨d1, b1⟩ := hR 1 (Or.inl rfl)
  obtain ⟨d2, b2⟩ := hR (-1) (Or.inr rfl)
  obtain ⟨C₁, c₁, h₁⟩ := b1 Real.pi hπ hπ2
  obtain ⟨C₂, c₂, h₂⟩ := b2 Real.pi hπ hπ2
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (h₁ 0 (by simp [hπ.le])); simpa using this
  have hC₂ : 0 ≤ C₂ := by
    have := (norm_nonneg _).trans (h₂ 0 (by simp [hπ.le])); simpa using this
  have key : ∀ C' c' : ℝ, 0 ≤ C' → C' ≤ max C₁ C₂ → c' ≤ max c₁ c₂ → ∀ ζ : ℂ,
      C' * Real.exp (c' * |ζ.re|) ≤ max C₁ C₂ * Real.exp (max c₁ c₂ * |ζ.re|) :=
    fun C' c' h0 hC hc ζ ↦ mul_le_mul hC
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (Real.exp_pos _).le
      (h0.trans hC)
  refine ⟨max C₁ C₂, max c₁ c₂, fun s hs ↦ ?_⟩
  rcases hs with rfl | rfl
  · exact ⟨d1, fun ζ hζ ↦ (h₁ ζ hζ).trans
      (key C₁ c₁ hC₁ (le_max_left _ _) (le_max_left _ _) ζ)⟩
  · exact ⟨d2, fun ζ hζ ↦ (h₂ ζ hζ).trans
      (key C₂ c₂ hC₂ (le_max_right _ _) (le_max_right _ _) ζ)⟩

/-- Identity (7.11): for `Re z` large, `φ(z) - E(z) = α_p/(2iΓ(2/p)) ∫₀^∞ e^{-zt} F(t) dt`,
where `E = cosineIntegral p T₊` and `F = remainderKernel p T₊ T₋`. -/
theorem laplace_remainder_identity {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ}
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) (hL : AmplitudeLaplaceStatement p B)
    (hR : AmpTRegularStatement p B) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      φ z - cosineIntegral p (ampT p 1 B) z =
        alphaP p / (2 * I * Real.Gamma (2 / p)) *
          ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) *
            remainderKernel p (ampT p 1 B) (ampT p (-1) B) t := by
  obtain ⟨σA, hσA⟩ := hA
  obtain ⟨σL, hσL⟩ := hL
  obtain ⟨C, c, hT⟩ := ampT_strip_data hR
  obtain ⟨dP, bP⟩ := hT 1 (Or.inl rfl)
  obtain ⟨dM, bM⟩ := hT (-1) (Or.inr rfl)
  have hq : -1 < 2 / p - 1 := by linarith [show 0 < 2 / p by positivity]
  have hπ0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hπ' : |Real.pi| < 2 * Real.pi := by
    rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]
  have hmπ0 : (-Real.pi : ℝ) ≠ 0 := neg_ne_zero.2 hπ0
  have hmπ' : |-Real.pi| < 2 * Real.pi := by rwa [abs_neg]
  have bP' : ∀ ζ : ℂ, |ζ.im| ≤ |Real.pi| → ‖ampT p 1 B ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
    rw [abs_of_pos Real.pi_pos]; exact bP
  have bM' : ∀ ζ : ℂ, |ζ.im| ≤ |-Real.pi| → ‖ampT p (-1) B ζ‖ ≤ C * Real.exp (c * |ζ.re|) := by
    rw [abs_neg, abs_of_pos Real.pi_pos]; exact bM
  refine ⟨max (max σA σL) (max a (c + |2 / p - 1|)), fun z hz ↦ ?_⟩
  have hzA : σA < z.re := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) hz
  have hzL : σL < z.re := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) hz
  have hza : a < z.re := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_right _ _)) hz
  have hzc : c + |2 / p - 1| < z.re :=
    lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hz
  have hφ := hσA z hzA
  rw [amplitude_eq_of_eqOn hρ 1 hza, amplitude_eq_of_eqOn hρ (-1) hza] at hφ
  have hLP := hσL 1 (Or.inl rfl) z hzL
  have hLM := hσL (-1) (Or.inr rfl) z hzL
  have hcongr : ∀ T : ℂ → ℂ, ∫ ξ in Ioi (0 : ℝ),
      Complex.exp (-(z * ξ)) * ((ξ ^ (2 / p - 1) : ℝ) : ℂ) * T ξ =
      ∫ t in Ioi (0 : ℝ), shiftIntegrand z (2 / p - 1) T t := fun T ↦
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      simp only [shiftIntegrand, ofReal_cpow (le_of_lt (mem_Ioi.1 ht))]
  rw [hcongr] at hLP hLM
  have kP := contour_shift dP bP' hπ0 hπ' hq hzc
  have kM := contour_shift dM bM' hmπ0 hmπ' hq hzc
  have seg := segment_combination (z := z) dP (ampT_neg hB.even) hq
  have rem := remainder_combination (z := z) dP dM bP bM hzc
  have hE : cosineIntegral p (ampT p 1 B) z =
      (alphaP p : ℂ) / (Real.Gamma (2 / p) : ℂ) * ∫ s in (0 : ℝ)..Real.pi,
        ((s ^ (2 / p - 1) : ℝ) : ℂ) * ampT p 1 B (I * s) *
          Complex.cos ((Real.pi - s) * z) := by
    rw [cosineIntegral, Complex.ofReal_div]
  have hII : I * I⁻¹ = 1 := mul_inv_cancel₀ I_ne_zero
  rw [hφ, hE]
  linear_combination
    (alphaP p / (2 * I) * Complex.exp (Real.pi * I * z)) * hLP -
    (alphaP p / (2 * I) * Complex.exp (-(Real.pi * I * z))) * hLM +
    (alphaP p / (2 * I * Real.Gamma (2 / p)) * Complex.exp (Real.pi * I * z) *
      Complex.exp (1 * Real.pi * I * (1 / 2 - 1 / p))) * kP -
    (alphaP p / (2 * I * Real.Gamma (2 / p)) * Complex.exp (-(Real.pi * I * z)) *
      Complex.exp (-1 * Real.pi * I * (1 / 2 - 1 / p))) * kM +
    (alphaP p / (2 * I * Real.Gamma (2 / p))) * seg +
    (alphaP p / (2 * I * Real.Gamma (2 / p))) * rem +
    ((alphaP p : ℂ) / (Real.Gamma (2 / p) : ℂ) * ∫ s in (0 : ℝ)..Real.pi,
        ((s ^ (2 / p - 1) : ℝ) : ℂ) * ampT p 1 B (I * s) *
          Complex.cos ((Real.pi - s) * z)) * hII

/-- `‖e^{±iw}‖ ≤ e^{‖w‖}`. -/
theorem norm_exp_mul_I_le (w : ℂ) : ‖Complex.exp (w * I)‖ ≤ Real.exp ‖w‖ ∧
    ‖Complex.exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp, Complex.norm_exp]
  have h1 := Complex.abs_im_le_norm w
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> simp <;>
    linarith [neg_abs_le w.im, le_abs_self w.im]

/-- `‖cos w‖ ≤ e^{‖w‖}`. -/
theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have h := Complex.two_cos w
  have h2 : ‖2 * Complex.cos w‖ ≤ 2 * Real.exp ‖w‖ := by
    rw [h]
    refine (norm_add_le _ _).trans ?_
    linarith [(norm_exp_mul_I_le w).1, (norm_exp_mul_I_le w).2]
  rw [norm_mul, Complex.norm_two] at h2
  linarith

/-- `‖sin w‖ ≤ e^{‖w‖}`. -/
theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  have h := Complex.two_sin w
  have h2 : ‖2 * Complex.sin w‖ ≤ 2 * Real.exp ‖w‖ := by
    rw [h, norm_mul, Complex.norm_I, mul_one]
    refine (norm_sub_le _ _).trans ?_
    linarith [(norm_exp_mul_I_le w).1, (norm_exp_mul_I_le w).2]
  rw [norm_mul, Complex.norm_two] at h2
  linarith

/-- The cosine integral `E` of §7.2 is entire, even, and `‖E z‖ ≤ K e^{π‖z‖}`. -/
theorem cosineIntegral_props {p : ℝ} (hp : 0 < p) {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) :
    Differentiable ℂ (cosineIntegral p T) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖cosineIntegral p T z‖ ≤ K * Real.exp (Real.pi * ‖z‖)) ∧
      ∀ z, cosineIntegral p T (-z) = cosineIntegral p T z := by
  have hq : -1 < 2 / p - 1 := by linarith [show 0 < 2 / p by positivity]
  set g : ℝ → ℂ := fun s ↦ ((s ^ (2 / p - 1) : ℝ) : ℂ) * T (I * s)
  have hg : IntervalIntegrable g volume 0 Real.pi :=
    (intervalIntegrable_ofReal_rpow hq 0 Real.pi).mul_continuousOn (continuousOn_comp_I_mul hT)
  have hint : ∀ z : ℂ, IntervalIntegrable (fun s : ℝ ↦ g s * Complex.cos ((Real.pi - s) * z))
      volume 0 Real.pi := fun z ↦ hg.mul_continuousOn (by fun_prop)
  have hEq : ∀ z, cosineIntegral p T z = ((alphaP p / Real.Gamma (2 / p) : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..Real.pi, g s * Complex.cos ((Real.pi - s) * z) := fun z ↦ rfl
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro z₀
    have hderiv : HasDerivAt (fun z ↦ ∫ s in (0 : ℝ)..Real.pi,
        g s * Complex.cos ((Real.pi - s) * z))
        (∫ s in (0 : ℝ)..Real.pi, g s * (-Complex.sin ((Real.pi - s) * z₀) *
          ((Real.pi - s) * 1))) z₀ := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (𝕜 := ℂ) (s := Metric.ball z₀ 1)
        (bound := fun s ↦ ‖g s‖ * (Real.exp (Real.pi * (‖z₀‖ + 1)) * Real.pi))
        (F' := fun z s ↦ g s * (-Complex.sin ((Real.pi - s) * z) * ((Real.pi - s) * 1)))
        (Metric.ball_mem_nhds z₀ one_pos)
        (Eventually.of_forall fun z ↦ (hint z).def'.aestronglyMeasurable) (hint z₀)
        (hg.mul_continuousOn (by fun_prop)).def'.aestronglyMeasurable ?_
        (hg.norm.mul_const _) ?_).2
      · refine Eventually.of_forall fun s hs z hz ↦ ?_
        rw [uIoc_of_le hpi.le] at hs
        have hs1 : ‖((Real.pi : ℂ) - s)‖ ≤ Real.pi := by
          rw [show ((Real.pi : ℂ) - s) = ((Real.pi - s : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
          linarith [hs.1]
        have hz1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have := norm_le_norm_add_norm_sub' z z₀
          rw [Metric.mem_ball, dist_eq_norm] at hz
          linarith
        have hsin : ‖Complex.sin ((Real.pi - s) * z)‖ ≤ Real.exp (Real.pi * (‖z₀‖ + 1)) := by
          refine (norm_sin_le_exp _).trans (Real.exp_le_exp.2 ?_)
          rw [norm_mul]
          exact mul_le_mul hs1 hz1 (norm_nonneg _) hpi.le
        have hX : ‖-Complex.sin ((Real.pi - s) * z) * ((Real.pi - s) * 1)‖ ≤
            Real.exp (Real.pi * (‖z₀‖ + 1)) * Real.pi := by
          rw [norm_mul, norm_neg, mul_one]
          exact mul_le_mul hsin hs1 (norm_nonneg _) (Real.exp_pos _).le
        exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
      · refine Eventually.of_forall fun s _ z _ ↦ ?_
        exact (((hasDerivAt_id z).const_mul ((Real.pi : ℂ) - s)).ccos).const_mul (g s)
    have := hderiv.differentiableAt.const_mul ((alphaP p / Real.Gamma (2 / p) : ℝ) : ℂ)
    exact (funext hEq ▸ this)
  · refine ⟨‖((alphaP p / Real.Gamma (2 / p) : ℝ) : ℂ)‖ * ∫ s in (0 : ℝ)..Real.pi, ‖g s‖,
      mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hpi.le fun _ _ ↦
        norm_nonneg _), fun z ↦ ?_⟩
    rw [hEq, norm_mul, mul_assoc]
    gcongr
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le hpi.le
      (Eventually.of_forall fun s hs ↦ ?_) (hg.norm.mul_const _)
    rw [norm_mul]
    gcongr
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    have hs1 : ‖((Real.pi : ℂ) - s)‖ ≤ Real.pi := by
      rw [show ((Real.pi : ℂ) - s) = ((Real.pi - s : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]
    exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
  · intro z
    simp only [cosineIntegral, mul_neg, Complex.cos_neg]

/-- Phragmén–Lindelöf and Liouville: an even entire function of exponential type with
`‖D z‖ ≤ K / (Re z - c)` on the half-plane `Re z > c` vanishes identically. -/
theorem eq_zero_of_laplace_bound {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (heven : ∀ z, D (-z) = D z) {A K₁ : ℝ} (hA : 0 ≤ A)
    (hgrowth : ∀ z, ‖D z‖ ≤ K₁ * Real.exp (A * ‖z‖)) {c K : ℝ}
    (hright : ∀ z : ℂ, c < z.re → ‖D z‖ ≤ K / (z.re - c)) : ∀ z, D z = 0 := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hright ((c + 1 : ℝ) : ℂ) (by simp))
    simpa using this
  have hK₁ : 0 ≤ K₁ := by
    have := (norm_nonneg _).trans (hgrowth 0)
    simpa using this
  set X₀ := max (c + 1) 1
  have hX₀pos : 0 < X₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbR : ∀ z : ℂ, X₀ ≤ z.re → ‖D z‖ ≤ K := by
    intro z hz
    have h1 : c + 1 ≤ z.re := (le_max_left _ _).trans hz
    exact (hright z (by linarith)).trans (div_le_self hK (by linarith))
  have hbL : ∀ z : ℂ, z.re ≤ -X₀ → ‖D z‖ ≤ K := by
    intro z hz
    rw [← heven]
    exact hbR _ (by simp; linarith)
  have hstrip : ∀ z : ℂ, -X₀ ≤ z.re → z.re ≤ X₀ → ‖D z‖ ≤ K := by
    intro z h1 h2
    set c₀ := Real.pi / (4 * X₀) with hc₀
    have hc₀pos : 0 < c₀ := by positivity
    refine PhragmenLindelof.vertical_strip (a := -X₀) (b := X₀) hD.diffContOnCl
      ⟨c₀, ?_, A / c₀, ?_⟩ (fun z hz ↦ hbL z hz.le) (fun z hz ↦ hbR z hz.ge) h1 h2
    · rw [hc₀, show X₀ - -X₀ = 2 * X₀ by ring]
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
    · refine Asymptotics.IsBigO.of_bound (K₁ * Real.exp (A * X₀)) ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ ?_)
      have hz' : -X₀ < z.re ∧ z.re < X₀ := hz
      have hnorm : ‖z‖ ≤ X₀ + |z.im| := by
        have := Complex.norm_le_abs_re_add_abs_im z
        have : |z.re| ≤ X₀ := abs_le.2 ⟨hz'.1.le, hz'.2.le⟩
        linarith
      have hlin : A * |z.im| ≤ A / c₀ * Real.exp (c₀ * |z.im|) := by
        have h1 : c₀ * |z.im| ≤ Real.exp (c₀ * |z.im|) := by
          linarith [Real.add_one_le_exp (c₀ * |z.im|)]
        calc A * |z.im| = A / c₀ * (c₀ * |z.im|) := by field_simp
          _ ≤ A / c₀ * Real.exp (c₀ * |z.im|) := by gcongr
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖D z‖ ≤ K₁ * Real.exp (A * ‖z‖) := hgrowth z
        _ ≤ K₁ * Real.exp (A * (X₀ + |z.im|)) := by gcongr
        _ = K₁ * Real.exp (A * X₀) * Real.exp (A * |z.im|) := by
          rw [mul_add, Real.exp_add]; ring
        _ ≤ K₁ * Real.exp (A * X₀) * Real.exp (A / c₀ * Real.exp (c₀ * |z.im|)) := by gcongr
  have hbd : ∀ z, ‖D z‖ ≤ K := by
    intro z
    rcases le_or_gt X₀ z.re with h | h
    · exact hbR z h
    rcases le_or_gt z.re (-X₀) with h' | h'
    · exact hbL z h'
    · exact hstrip z h'.le h.le
  have hconst : ∀ z w, D z = D w := hD.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨K, by rintro _ ⟨z, rfl⟩; exact hbd z⟩)
  intro z
  have hlim : Tendsto (fun x : ℝ ↦ K / (x - c)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
  have hle : ‖D z‖ ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop c] with x hx
    rw [hconst z x]
    simpa using hright x (by simpa using hx)
  exact norm_le_zero_iff.1 hle


/-- Lemma 7.2, the exact cosine representation (7.12), from the Laplace form (7.5) of the
amplitudes and the regularity of `T_±` (Lemma 7.1). -/
theorem exactCosine_of {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) (hL : AmplitudeLaplaceStatement p B)
    (hR : AmpTRegularStatement p B) : ExactCosineStatement p φ (ampT p 1 B) := by
  obtain ⟨σ, hσ⟩ := laplace_remainder_identity hp hB hρ hA hL hR
  obtain ⟨C, c, hT⟩ := ampT_strip_data hR
  obtain ⟨dP, bP⟩ := hT 1 (Or.inl rfl)
  obtain ⟨dM, bM⟩ := hT (-1) (Or.inr rfl)
  obtain ⟨hFc, KF, hKF, hFb⟩ := remainderKernel_continuous_bound (p := p) dP dM bP bM
  obtain ⟨hEd, ⟨KE, hKE, hEb⟩, hEe⟩ := cosineIntegral_props hp dP
  have hφexp : HasExpTypeLE φ Real.pi := hφ.1.1.1
  obtain ⟨Cφ, hCφ⟩ := hφexp.2 1 one_pos
  set cF := c + |2 / p - 1|
  set α' : ℂ := (alphaP p : ℂ) / (2 * I * (Real.Gamma (2 / p) : ℂ))
  have hD0 := eq_zero_of_laplace_bound (D := fun z ↦ φ z - cosineIntegral p (ampT p 1 B) z)
    (hφexp.1.sub hEd) (fun z ↦ by simp only [heven, hEe]) (A := Real.pi + 1)
    (K₁ := Cφ + KE) (by positivity) ?_ (c := max σ cF) (K := ‖α'‖ * KF) ?_
  · intro z
    exact sub_eq_zero.1 (hD0 z)
  · intro z
    have h1 : KE * Real.exp (Real.pi * ‖z‖) ≤ KE * Real.exp ((Real.pi + 1) * ‖z‖) := by
      gcongr; linarith
    calc ‖φ z - cosineIntegral p (ampT p 1 B) z‖
        ≤ ‖φ z‖ + ‖cosineIntegral p (ampT p 1 B) z‖ := norm_sub_le _ _
      _ ≤ Cφ * Real.exp ((Real.pi + 1) * ‖z‖) + KE * Real.exp ((Real.pi + 1) * ‖z‖) :=
          add_le_add (hCφ z) ((hEb z).trans h1)
      _ = (Cφ + KE) * Real.exp ((Real.pi + 1) * ‖z‖) := by ring
  · intro z hz
    have hzσ : σ < z.re := lt_of_le_of_lt (le_max_left _ _) hz
    have hzF : cF < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have hF := (laplace_integrable_norm_le hFc hFb hzF).2
    rw [hσ z hzσ, norm_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (hF.trans ?_) (norm_nonneg _)
    exact div_le_div_of_nonneg_left hKF (by linarith) (by linarith [le_max_right σ cF])

/-- The remainder kernel `F` of (7.11) vanishes on `(0, ∞)` (first display of §7.3), from the
Laplace form (7.5) of the amplitudes and the regularity of `T_±` (Lemma 7.1). -/
theorem remainderVanishes_of {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) (hL : AmplitudeLaplaceStatement p B)
    (hR : AmpTRegularStatement p B) :
    RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B) := by
  obtain ⟨σ, hσ⟩ := laplace_remainder_identity hp hB hρ hA hL hR
  have hE := exactCosine_of hp hφ heven hB hρ hA hL hR
  obtain ⟨C, c, hT⟩ := ampT_strip_data hR
  obtain ⟨dP, bP⟩ := hT 1 (Or.inl rfl)
  obtain ⟨dM, bM⟩ := hT (-1) (Or.inr rfl)
  obtain ⟨hFc, KF, hKF, hFb⟩ := remainderKernel_continuous_bound (p := p) dP dM bP bM
  set cF := c + |2 / p - 1|
  have hα : alphaP p ≠ 0 := (Real.rpow_pos_of_pos (div_pos hM (mul_pos hp hℓ)) _).ne'
  have hΓ : Real.Gamma (2 / p) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcoef : (alphaP p : ℂ) / (2 * I * (Real.Gamma (2 / p) : ℂ)) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 hα)
      (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.2 hΓ))
  have hlap : ∀ z : ℂ, max σ cF < z.re → ∫ t in Ioi (0 : ℝ),
      Complex.exp (-(z * t)) * remainderKernel p (ampT p 1 B) (ampT p (-1) B) t = 0 := by
    intro z hz
    have h1 := hσ z (lt_of_le_of_lt (le_max_left _ _) hz)
    rw [hE z, sub_self] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hcoef
  refine laplace_eq_zero' hFc.continuousOn ⟨KF, fun t ht ↦ (hFb t ht).trans ?_⟩ hlap
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)) hKF

end PWExtremals.FourierContour
