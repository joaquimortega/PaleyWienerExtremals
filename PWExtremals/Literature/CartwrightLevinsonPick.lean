/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.CartwrightLevinsonPoisson
public import PWExtremals.Literature.Herglotz
public import PWExtremals.Proofs.CorrectionLimit

/-!
# The Cartwright–Levinson theorem for functions bounded on the real line

Third part of the proof of `CartwrightLevinsonInput`
(`PWExtremals.Literature.CartwrightLevinson`). Let `f ∈ PW^p` be real on `ℝ`, with `f 0 = 1`,
real simple zeros and exact type `π`, and assume `|f| ≤ M` on `ℝ`. With `L` a branch of `log f`
on the upper half-plane, the function

`N(z) = π z - i L(z) + i log M`

has `Im N = π Im z - log |f| + log M ≥ 0` by Phragmén–Lindelöf (`upperGrowth`), so it has a
Herglotz representation `a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ(t)`; the exact type forces
`b = 0` (`exists_pick_representation`). For two points at the same height `y` with
`|x₁|, |x₂| ≤ c y` this gives

`|N(x₂ + iy) - N(x₁ + iy)| ≤ |x₂ - x₁| (2c² + 2) ∫ dμ(t)/(t² + y²) = o(y)`

(`norm_herglotz_sub_le`, `tendsto_integral_inv_sq_add`). Since
`∑_t poissonAngle t a b y = Im L(a + iy) - Im L(b + iy) = π (b - a) - Re (N(b + iy) - N(a + iy))`,
the zero set satisfies `PoissonAsymptotics` (`poissonAsymptotics_of_bounded`), and the Tauberian
step `PoissonAsymptotics.tendsto_ncard_div` gives `n_±(R)/R → 1`
(`cartwrightLevinson_of_bounded`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureCartwrightAux

/-- Phragmén–Lindelöf with a constant: an entire function of exponential type at most `π`
bounded by `M` on `ℝ` satisfies `|f(z)| ≤ M e^{π |Im z|}`. -/
theorem norm_le_mul_exp {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) : ‖f z‖ ≤ M * Real.exp (Real.pi * |z.im|) := by
  have hg : HasExpTypeLE (fun z ↦ ((1 / M : ℝ) : ℂ) * f z) Real.pi := hf.const_mul _
  have hg1 : ∀ x : ℝ, ‖((1 / M : ℝ) : ℂ) * f x‖ ≤ 1 := fun x ↦ by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div,
      inv_mul_le_iff₀ hM0, mul_one]
    exact hM x
  have h := upperGrowth _ hg hg1 z
  rwa [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_le_iff₀ hM0] at h

/-- The exact type kills the linear coefficient: if `f ∈ PW^p` is real and bounded by `M` on
`ℝ`, no dilation `f(c ·)`, `c > 1`, lies in `PW^p`, and `|f(z)| ≤ M e^{(π - b) Im z}` on the
upper half-plane with `b ≥ 0`, then `b = 0`. -/
theorem eq_zero_of_norm_le_mul_exp {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hc : ∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) {b : ℝ} (hb : 0 ≤ b)
    (hup : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M * Real.exp ((Real.pi - b) * z.im)) : b = 0 := by
  by_contra hbne
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbne)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set σ := max (Real.pi - b) (Real.pi / 2)
  have hσpos : 0 < σ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hσπ : σ < Real.pi := max_lt (by linarith) (by linarith [Real.pi_pos])
  have habs : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (σ * |z.im|) := by
    intro z
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc' : 0 < (starRingEnd ℂ z).im := by simpa using h
      have h1 := hup _ hc'
      have h2 : f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by
        rw [CorrectionLimitAux.apply_conj_of_real hf.1.1 hreal, Complex.conj_conj]
      rw [h2, Complex.norm_conj]
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0)
      rw [abs_of_neg h, conj_im]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
      rw [hz]
      exact (hM _).trans (le_mul_of_one_le_right hM0
        (Real.one_le_exp (mul_nonneg hσpos.le (abs_nonneg _))))
    · refine (hup z h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0)
      rw [abs_of_pos h]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) h.le
  have hσ : HasExpTypeLE f σ := by
    refine ⟨hf.1.1, fun ε hε ↦ ⟨M, fun z ↦ (habs z).trans ?_⟩⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM0
    have h1 := abs_im_le_norm z
    have h2 := abs_nonneg z.im
    nlinarith
  set c := Real.pi / σ with hcdef
  have hc1 : 1 < c := (one_lt_div hσpos).2 hσπ
  have hc0 : 0 < c := zero_lt_one.trans hc1
  refine hc c hc1 ⟨?_, ?_⟩
  · have h := hσ.comp_mul (c : ℂ)
    rw [norm_real, Real.norm_of_nonneg hc0.le, hcdef, div_mul_cancel₀ _ hσpos.ne'] at h
    exact h
  · have h := hf.2.comp_mul_left' hc0.ne'
    simpa [ofReal_mul] using h

/-- **The Pick function of a bounded function of exact type.** For `f ∈ PW^p` real on `ℝ` with
`f 0 = 1`, exact type `π` and `|f| ≤ M` on `ℝ`, and `L` a branch of `log f` on the upper
half-plane, the function `π z - i L(z) + i log M` has a Herglotz representation without linear
term. -/
theorem exists_pick_representation {p : ℝ} {f L : ℂ → ℂ} (hf : f ∈ PW p) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hc : ∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p)
    {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (hL : IsLogBranch f L) :
    ∃ (a : ℝ) (μ : Measure ℝ), Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ ∧
      ∀ z ∈ upperHalfPlane, Real.pi * z - I * L z + I * Real.log M =
        a + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ := by
  have hM1 : 1 ≤ M := by
    have h := hM 0
    rwa [ofReal_zero, h0, norm_one] at h
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hfne : ∀ z ∈ upperHalfPlane, f z ≠ 0 := fun z hz ↦ by
    rw [← hL.exp_eq z hz]
    exact Complex.exp_ne_zero _
  have hre : ∀ z ∈ upperHalfPlane, (L z).re = Real.log ‖f z‖ := fun z hz ↦ by
    rw [← hL.exp_eq z hz, Complex.norm_exp, Real.log_exp]
  set N : ℂ → ℂ := fun z ↦ Real.pi * z - I * L z + I * Real.log M with hNdef
  have hNd : DifferentiableOn ℂ N upperHalfPlane :=
    ((differentiableOn_id.const_mul _).sub (hL.differentiableOn.const_mul I)).add_const _
  have hNim : ∀ z ∈ upperHalfPlane,
      (N z).im = Real.pi * z.im - Real.log ‖f z‖ + Real.log M := by
    intro z hz
    simp [hNdef, hre z hz]
  have hlog : ∀ z ∈ upperHalfPlane, Real.log ‖f z‖ ≤ Real.log M + Real.pi * z.im := by
    intro z hz
    have h1 := norm_le_mul_exp hf.1 hM0 hM z
    rw [abs_of_pos (show 0 < z.im from hz)] at h1
    have h2 := Real.log_le_log (norm_pos_iff.2 (hfne z hz)) h1
    rwa [Real.log_mul hM0.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have hNnn : ∀ z ∈ upperHalfPlane, 0 ≤ (N z).im := by
    intro z hz
    rw [hNim z hz]
    linarith [hlog z hz]
  obtain ⟨a, b, μ, hb, hfint, hrep⟩ := herglotzRepresentationInput_holds N hNd hNnn
  have hNge : ∀ z ∈ upperHalfPlane, b * z.im ≤ (N z).im := by
    intro z hz
    have hkint : Integrable
        (fun t : ℝ ↦ 1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) μ :=
      LiteratureHerglotzAux.integrable_herglotzIntegrand hfint hz
    have him := integral_im hkint
    simp only [RCLike.im_to_complex] at him
    have h0' : 0 ≤ ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)).im ∂μ :=
      integral_nonneg fun t ↦ CorrectionLimitAux.im_herglotzKernel_nonneg hz t
    rw [hrep z hz, add_im, ← him]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
    linarith
  have hup : ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ M * Real.exp ((Real.pi - b) * z.im) := by
    intro z hz
    have h1 := hNge z hz
    rw [hNim z hz] at h1
    calc ‖f z‖ = Real.exp (Real.log ‖f z‖) := (Real.exp_log (norm_pos_iff.2 (hfne z hz))).symm
      _ ≤ Real.exp (Real.log M + (Real.pi - b) * z.im) := Real.exp_le_exp.2 (by linarith)
      _ = M * Real.exp ((Real.pi - b) * z.im) := by rw [Real.exp_add, Real.exp_log hM0]
  have hb0 : b = 0 := eq_zero_of_norm_le_mul_exp hf hreal hc hM hb hup
  refine ⟨a, μ, hfint, fun z hz ↦ ?_⟩
  have h := hrep z hz
  rw [hb0, ofReal_zero, zero_mul, add_zero] at h
  exact h

/-- For `|x| ≤ c y`, the distance from a real `t` to `x + iy` is comparable to the distance
to `iy`: `t² + y² ≤ (2c² + 2) |t - (x + iy)|²`. -/
theorem sq_add_sq_le_mul_norm_sq {c x y : ℝ} (t : ℝ) (hx : |x| ≤ c * y) :
    t ^ 2 + y ^ 2 ≤ (2 * c ^ 2 + 2) * ‖(t : ℂ) - (x + y * I)‖ ^ 2 := by
  have h1 : ‖(t : ℂ) - (x + y * I)‖ ^ 2 = (t - x) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  have h2 : x ^ 2 ≤ c ^ 2 * y ^ 2 := by
    have h3 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    rwa [mul_pow] at h3
  rw [h1]
  nlinarith [sq_nonneg (t - 2 * x), mul_nonneg (sq_nonneg c) (sq_nonneg (t - x)), sq_nonneg y]

/-- `1/(t² + y²)` is integrable against a measure with `∫ dμ/(1 + t²) < ∞`. -/
theorem integrable_inv_sq_add {μ : Measure ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦ 1 / (t ^ 2 + y ^ 2)) μ := by
  refine (hμ.const_mul (1 + 1 / y ^ 2)).mono'
    (continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have e : (1 + 1 / y ^ 2) * (1 / (1 + t ^ 2)) * (t ^ 2 + y ^ 2) =
      (y ^ 2 + 1) * (t ^ 2 + y ^ 2) / (y ^ 2 * (1 + t ^ 2)) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg t, sq_nonneg y, mul_nonneg (sq_nonneg t) (sq_nonneg y), sq_nonneg (y ^ 2)]

/-- `∫ dμ(t)/(t² + y²) → 0` as `y → ∞` for a measure with `∫ dμ/(1 + t²) < ∞` (dominated
convergence). -/
theorem tendsto_integral_inv_sq_add {μ : Measure ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) :
    Tendsto (fun y : ℝ ↦ ∫ t, 1 / (t ^ 2 + y ^ 2) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
    (F := fun (y : ℝ) (t : ℝ) ↦ 1 / (t ^ 2 + y ^ 2)) (f := fun _ ↦ 0)
    (fun t ↦ 1 / (1 + t ^ 2)) ?_ ?_ hμ ?_
  · simpa using h
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact (continuous_const.div (by fun_prop) fun t ↦ by positivity).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with y hy
    refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  · refine ae_of_all _ fun t ↦ ?_
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))

/-- **Horizontal variation of a Herglotz integral.** For two points `x₁ + iy`, `x₂ + iy` at the
same height with `|x₁|, |x₂| ≤ c y`, the Herglotz integrals differ by at most
`|x₂ - x₁| (2c² + 2) ∫ dμ(t)/(t² + y²)`. -/
theorem norm_herglotz_sub_le {μ : Measure ℝ} (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ)
    {c x₁ x₂ y : ℝ} (hy : 0 < y) (h1 : |x₁| ≤ c * y) (h2 : |x₂| ≤ c * y) :
    ‖(∫ t, (1 / ((t : ℂ) - (x₂ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ) -
        ∫ t, (1 / ((t : ℂ) - (x₁ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ‖ ≤
      |x₂ - x₁| * (2 * c ^ 2 + 2) * ∫ t, 1 / (t ^ 2 + y ^ 2) ∂μ := by
  have hz := ofReal_add_mul_I_mem x₁ hy
  have hw := ofReal_add_mul_I_mem x₂ hy
  have hKz : Integrable
      (fun t : ℝ ↦ 1 / ((t : ℂ) - (x₁ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) μ :=
    LiteratureHerglotzAux.integrable_herglotzIntegrand hμ hz
  have hKw : Integrable
      (fun t : ℝ ↦ 1 / ((t : ℂ) - (x₂ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) μ :=
    LiteratureHerglotzAux.integrable_herglotzIntegrand hμ hw
  rw [← integral_sub hKw hKz, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_inv_sq_add hμ hy).const_mul _)
    (ae_of_all _ fun t ↦ ?_)
  have hz0 := LiteratureHerglotzAux.ofReal_sub_ne_zero hz t
  have hw0 := LiteratureHerglotzAux.ofReal_sub_ne_zero hw t
  have h3 := LiteratureHerglotzAux.one_add_sq_ne_zero t
  have e : 1 / ((t : ℂ) - (x₂ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2) -
      (1 / ((t : ℂ) - (x₁ + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) =
      ((x₂ - x₁ : ℝ) : ℂ) / (((t : ℂ) - (x₁ + y * I)) * ((t : ℂ) - (x₂ + y * I))) := by
    push_cast
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_real, Real.norm_eq_abs]
  have hA : 0 < t ^ 2 + y ^ 2 := by positivity
  have hκ : 0 < 2 * c ^ 2 + 2 := by positivity
  have h4 := sq_add_sq_le_mul_norm_sq t h1
  have h5 := sq_add_sq_le_mul_norm_sq t h2
  have h6 : (t ^ 2 + y ^ 2) / (2 * c ^ 2 + 2) ≤
      ‖(t : ℂ) - (x₁ + y * I)‖ * ‖(t : ℂ) - (x₂ + y * I)‖ := by
    rw [div_le_iff₀ hκ]
    refine (pow_le_pow_iff_left₀ hA.le (by positivity) two_ne_zero).1 ?_
    calc (t ^ 2 + y ^ 2) ^ 2 = (t ^ 2 + y ^ 2) * (t ^ 2 + y ^ 2) := sq _
      _ ≤ (2 * c ^ 2 + 2) * ‖(t : ℂ) - (x₁ + y * I)‖ ^ 2 *
          ((2 * c ^ 2 + 2) * ‖(t : ℂ) - (x₂ + y * I)‖ ^ 2) :=
        mul_le_mul h4 h5 hA.le (by positivity)
      _ = _ := by ring
  calc |x₂ - x₁| / (‖(t : ℂ) - (x₁ + y * I)‖ * ‖(t : ℂ) - (x₂ + y * I)‖)
      ≤ |x₂ - x₁| / ((t ^ 2 + y ^ 2) / (2 * c ^ 2 + 2)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h6
    _ = |x₂ - x₁| * (2 * c ^ 2 + 2) * (1 / (t ^ 2 + y ^ 2)) := by
        field_simp

/-- **Poisson asymptotics of the zero set.** For `f ∈ PW^p` real on `ℝ`, bounded on `ℝ`, with
`f 0 = 1`, real simple zeros and exact type `π`, the Poisson sums of the zero set over
intervals are `π (b - a) + o(y)`, uniformly for `|a|, |b| ≤ c y`. -/
theorem poissonAsymptotics_of_bounded {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hZ : RealSimpleZeros f)
    (hc : ∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    PoissonAsymptotics {t : ℝ | f t = 0} := by
  obtain ⟨L, hL⟩ := logBranchExists hf h0 hZ
  obtain ⟨a₀, μ, hμ, hrep⟩ := exists_pick_representation hf h0 hreal hc hM hL
  have hsum := fun (a b : ℝ) {y : ℝ} (hy : 0 < y) ↦
    hasSum_poissonAngle_logBranch hf.1 h0 hreal hZ hL a b hy
  refine ⟨fun a b y hy _ ↦ (hsum a b hy).summable, fun c ε hc0 hε ↦ ?_⟩
  have hE := tendsto_integral_inv_sq_add hμ
  have hκ : 0 < 2 * c * (2 * c ^ 2 + 2) := by positivity
  have himL : ∀ z ∈ upperHalfPlane, (L z).im = a₀ +
      (∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).re - Real.pi * z.re := by
    intro z hz
    have h := congrArg Complex.re (hrep z hz)
    simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_mul, sub_zero,
      one_mul, zero_sub, mul_zero, add_zero] at h
    linarith
  filter_upwards [hE.eventually (gt_mem_nhds (div_pos hε hκ)), eventually_gt_atTop 0]
    with y hEy hy a b _ ha hb
  have hT : ∑' t : {t : ℝ | f t = 0}, poissonAngle t a b y =
      (L (a + y * I)).im - (L (b + y * I)).im := (hsum a b hy).tsum_eq
  rw [hT, himL _ (ofReal_add_mul_I_mem a hy), himL _ (ofReal_add_mul_I_mem b hy)]
  have hbound := norm_herglotz_sub_le hμ hy ha hb
  have hre := abs_re_le_norm
    ((∫ t, (1 / ((t : ℂ) - (b + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ) -
      ∫ t, (1 / ((t : ℂ) - (a + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ)
  rw [sub_re] at hre
  have hE0 : 0 ≤ ∫ t, 1 / (t ^ 2 + y ^ 2) ∂μ := integral_nonneg fun t ↦ by positivity
  have hba : |b - a| ≤ 2 * c * y := by
    have := abs_sub b a
    linarith
  have hlt : |b - a| * (2 * c ^ 2 + 2) * ∫ t, 1 / (t ^ 2 + y ^ 2) ∂μ ≤ ε * y := by
    have h1 : |b - a| * (2 * c ^ 2 + 2) * ∫ t, 1 / (t ^ 2 + y ^ 2) ∂μ ≤
        2 * c * y * (2 * c ^ 2 + 2) * (ε / (2 * c * (2 * c ^ 2 + 2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hba (by positivity)) hEy.le hE0 (by positivity)
    have h2 : 2 * c * y * (2 * c ^ 2 + 2) * (ε / (2 * c * (2 * c ^ 2 + 2))) = ε * y := by
      field_simp
    linarith
  have e : a₀ + (∫ t, (1 / ((t : ℂ) - (a + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).re -
      Real.pi * ((a : ℂ) + y * I).re - (a₀ +
      (∫ t, (1 / ((t : ℂ) - (b + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).re -
      Real.pi * ((b : ℂ) + y * I).re) - Real.pi * (b - a) =
      -((∫ t, (1 / ((t : ℂ) - (b + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).re -
        (∫ t, (1 / ((t : ℂ) - (a + y * I)) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).re) := by
    simp
    ring
  rw [e, abs_neg]
  exact hre.trans (hbound.trans hlt)

/-- **Cartwright–Levinson for functions bounded on `ℝ`.** Let `f ∈ PW^p` (any real `p`) be
real on `ℝ` and bounded on `ℝ`, with `f 0 = 1`, real simple zeros and exact type `π`. Then
`n_±(R) / R → 1`. (For `p > 0` boundedness on `ℝ` is the Plancherel–Pólya theorem; for an
extremal function it is `IsExtremal.norm_le_one`.) -/
theorem cartwrightLevinson_of_bounded {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) (h0 : f 0 = 1)
    (hreal : ∀ x : ℝ, (f x).im = 0) (hZ : RealSimpleZeros f)
    (hc : ∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p) {M : ℝ} (hM : ∀ x : ℝ, ‖f x‖ ≤ M) :
    Tendsto (fun R : ℝ ↦ (zeroCountPos f R : ℝ) / R) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ (zeroCountNeg f R : ℝ) / R) atTop (𝓝 1) := by
  have h := poissonAsymptotics_of_bounded hf h0 hreal hZ hc hM
  have hpos := h.tendsto_ncard_div (s := 0) (t := 1) zero_lt_one
  have hneg := h.tendsto_ncard_div (s := -1) (t := 0) (by norm_num)
  have hne : ∀ x : ℝ, f x = 0 → x ≠ 0 := by
    rintro x hx rfl
    rw [ofReal_zero, h0] at hx
    exact one_ne_zero hx
  constructor
  · rw [sub_zero] at hpos
    refine hpos.congr fun R ↦ ?_
    rw [zeroCountPos]
    congr 3
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, zero_mul, one_mul]
    exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (hne x hx).symm, h2, hx⟩,
      fun ⟨h1, h2, hx⟩ ↦ ⟨hx, h1.le, h2⟩⟩
  · rw [sub_neg_eq_add, zero_add] at hneg
    refine hneg.congr fun R ↦ ?_
    rw [zeroCountNeg]
    congr 3
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, zero_mul, neg_mul, one_mul]
    exact ⟨fun ⟨hx, h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (hne x hx), hx⟩,
      fun ⟨h1, h2, hx⟩ ↦ ⟨hx, h1, h2.le⟩⟩

end LiteratureCartwrightAux

end PWExtremals
