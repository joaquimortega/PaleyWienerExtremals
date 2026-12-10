/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Uniqueness
public import PWExtremals.Proofs.CauchyTransform
public import PWExtremals.Proofs.PowerIdentity
public import PWExtremals.Proofs.Monotonicity

/-!
# The corrected equation (5.5) (§5.2)

Proof of `RegularizedIdentityStatement` (`PWExtremals.Monotonicity`): for `F = G_p L / z²`,
`L = log φ_p`, in the Hardy space `H²` of `ℍ`, and `g = G_p(· + i0)`,
`2 ∫_0^∞ n_+(x) Re g(x)/x² · R²/(x² + R²) dx`
`= ∫ |φ_p|^p log |φ_p| · R²/(x² + R²) dx + Im G_p(iR) log |φ_p(iR)| / R`.

Steps (helpers in the namespace `PWExtremals.RegularizedIdentityAux`):

* `im_verticalBoundaryValue_cauchyG`: `Im g(x) = π x² |φ_p(x)|^p` off the zeros, from the
  continuation of `G_p` (`cauchyContinuation`). It is not a hypothesis of the statement.
* `verticalBoundaryValue_neg`: `g(-x) = -conj g(x)`, from (4.2).
* `im_boundaryValue_logBranch_of_pos`, `im_boundaryValue_logBranch_of_neg`:
  `Im L(x + i0) = -π n_+(x)` for `x > 0` and `π n_+(-x)` for `x < 0`, off the zeros
  (from `PowerIdentityAux.im_boundaryValue_logBranch_pos`, `_neg`).
* `im_boundaryF`: `Im F(x + i0) = π |φ_p(x)|^p log |φ_p(x)| - π n_+(|x|) Re g(|x|)/|x|²`.
* `aestronglyMeasurable_and_integrable_sq_of_inHardyTwo`: the boundary function of a function of
  `H²` is square integrable (Fatou's lemma).
* `im_correctionF_mul_I`: `F(iR) = -G_p(iR) L(iR)/R²` and `Re G_p(iR) = 0` give
  `Im F(iR) = -Im G_p(iR) log |φ_p(iR)| / R²`.
* `regularizedIdentity`: the Poisson formula (5.4) at `z = iR` (`HardyPoissonInput`),
  imaginary parts, and the folding of `ℝ` onto `(0, ∞)` (`integral_comp_abs`).

The hypotheses `Continuous g` and `EnvelopeBound p φ` of the statement are not used.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace RegularizedIdentityAux

open PowerIdentityAux

/-! ### The boundary values of `G_p` -/

/-- `Im G_p(x + i0) = π x² |φ_p(x)|^p` at the real non-zeros of `φ_p`, for the vertical boundary
function. -/
theorem im_verticalBoundaryValue_cauchyG {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ}
    (hφ : IsExtremal p φ) {g : ℝ → ℂ} (hg : IsVerticalBoundaryValue (cauchyG p φ) g) {x : ℝ}
    (hφx : φ x ≠ 0) : (g x).im = Real.pi * x ^ 2 * ‖φ x‖ ^ p := by
  obtain ⟨r, hr, G₀, hG₀, heq, him⟩ := cauchyContinuation hφ (hφ.im_eq_zero hp) x hφx
  have h1 : Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (G₀ x)) :=
    tendsto_of_eqOn_ball hG₀.continuousOn heq (Metric.mem_ball_self hr)
  rw [tendsto_nhds_unique (hg x) (tendsto_vertical_of_tendsto_nhdsWithin h1)]
  exact him x (Metric.mem_ball_self hr)

/-- `G_p(-x + i0) = -conj G_p(x + i0)` when `|φ|` is even on `ℝ`. -/
theorem verticalBoundaryValue_neg {p : ℝ} {φ : ℂ → ℂ}
    (hev : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {g : ℝ → ℂ}
    (hg : IsVerticalBoundaryValue (cauchyG p φ) g) (x : ℝ) :
    g (-x) = -(starRingEnd ℂ) (g x) := by
  have h1 : Tendsto (fun y : ℝ ↦ -(starRingEnd ℂ) (cauchyG p φ (x + y * I))) (𝓝[>] 0)
      (𝓝 (-(starRingEnd ℂ) (g x))) :=
    ((continuous_conj.tendsto _).comp (hg x)).neg
  refine tendsto_nhds_unique (hg (-x)) (h1.congr fun y ↦ ?_)
  rw [← cauchyG_neg_conj hev]
  congr 1
  simp only [map_add, map_mul, conj_ofReal, conj_I, ofReal_neg]
  ring

/-! ### The boundary values of the logarithm branch -/

/-- A positive real number that is not a zero lies strictly between two consecutive terms of the
zero enumeration. -/
theorem exists_mem_Ioo {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : ZeroEnumeration φ τ)
    (htend : Tendsto τ atTop atTop) {x : ℝ} (hx : 0 < x) (hφx : φ x ≠ 0) :
    ∃ n : ℕ, x ∈ Ioo (τ n) (τ (n + 1)) := by
  have hex : ∃ m : ℕ, x < τ m := (htend.eventually_gt_atTop x).exists
  have hm0 : Nat.find hex ≠ 0 := fun h0 ↦ by
    have h := Nat.find_spec hex
    rw [h0, hτ.zero_eq] at h
    exact lt_asymm hx h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have h1 : τ n ≤ x := not_lt.1 (Nat.find_min hex (by omega))
  have h2 : x < τ (n + 1) := by
    have h := Nat.find_spec hex
    rwa [hn] at h
  refine ⟨n, lt_of_le_of_ne h1 fun h ↦ ?_, h2⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [h0, hτ.zero_eq] at h
    exact hx.ne h
  · exact hφx (h ▸ hτ.isZero n h0)

/-- For an even function, a zero enumeration also enumerates the zeros of `z ↦ φ (-z)`. -/
theorem zeroEnumeration_reflect {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : ZeroEnumeration φ τ)
    (hev : ∀ z : ℂ, φ (-z) = φ z) : ZeroEnumeration (fun z ↦ φ (-z)) τ :=
  ⟨hτ.zero_eq, hτ.strictMono, fun n hn ↦ by simpa only [hev] using hτ.isZero n hn,
    fun t ht h ↦ hτ.surj t ht (by simpa only [hev] using h)⟩

/-- The logarithm branch has vertical boundary values at the real non-zeros of `φ`. -/
theorem tendsto_vertical_logBranch {φ L : ℂ → ℂ} (hL : IsLogBranch φ L)
    (hdφ : Differentiable ℂ φ) {x : ℝ} (hφx : φ x ≠ 0) :
    Tendsto (fun y : ℝ ↦ L (x + y * I)) (𝓝[>] 0) (𝓝 (boundaryValue L x)) :=
  tendsto_vertical_of_tendsto_nhdsWithin (tendsto_boundaryValue_logBranch hL hdφ hφx)

/-- `Re L(x + i0) = log |φ(x)|` at the real non-zeros of `φ`. -/
theorem re_boundaryValue_logBranch {φ L : ℂ → ℂ} (hL : IsLogBranch φ L)
    (hdφ : Differentiable ℂ φ) {x : ℝ} (hφx : φ x ≠ 0) :
    (boundaryValue L x).re = Real.log ‖φ x‖ := by
  rw [← exp_boundaryValue_logBranch hL hdφ hφx, Complex.norm_exp, Real.log_exp]

/-- `Im L(x + i0) = -π n_+(x)` for `x > 0` not a zero. -/
theorem im_boundaryValue_logBranch_of_pos {p : ℝ} {φ L : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : φ ∈ PW p)
    (hφ0 : φ 0 = 1) (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ)
    (hτ : ZeroEnumeration φ τ) (htend : Tendsto τ atTop atTop) (hL : IsLogBranch φ L) {x : ℝ}
    (hx : 0 < x) (hφx : φ x ≠ 0) :
    (boundaryValue L x).im = -((zeroCount τ x : ℝ) * Real.pi) := by
  obtain ⟨n, hn⟩ := exists_mem_Ioo hτ htend hx hφx
  rw [im_boundaryValue_logBranch_pos hφ hφ0 hreal hZ hτ hL n x hn,
    MonotonicityAux.zeroCount_eq hτ.strictMono hn.1.le hn.2]

/-- `Im L(x + i0) = π n_+(-x)` for `x < 0` not a zero, `φ` even. -/
theorem im_boundaryValue_logBranch_of_neg {p : ℝ} {φ L : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : φ ∈ PW p)
    (hφ0 : φ 0 = 1) (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ)
    (hev : ∀ z : ℂ, φ (-z) = φ z) (hτ : ZeroEnumeration φ τ) (htend : Tendsto τ atTop atTop)
    (hL : IsLogBranch φ L) {x : ℝ} (hx : x < 0) (hφx : φ x ≠ 0) :
    (boundaryValue L x).im = (zeroCount τ (-x) : ℝ) * Real.pi := by
  have hφx' : φ ((-x : ℝ) : ℂ) ≠ 0 := by rwa [ofReal_neg, hev]
  obtain ⟨n, hn⟩ := exists_mem_Ioo hτ htend (neg_pos.2 hx) hφx'
  rw [im_boundaryValue_logBranch_neg hφ hφ0 hreal hZ (zeroEnumeration_reflect hτ hev) hL n x
    ⟨by linarith [hn.2], by linarith [hn.1]⟩,
    MonotonicityAux.zeroCount_eq hτ.strictMono hn.1.le hn.2]

/-! ### The boundary function of `F = G_p L / z²` -/

/-- The boundary function `F(x + i0) = G_p(x + i0) L(x + i0) / x²` of `F = G_p L / z²`. -/
def boundaryF (L : ℂ → ℂ) (g : ℝ → ℂ) (x : ℝ) : ℂ := g x * boundaryValue L x / (x : ℂ) ^ 2

/-- `F(x + iy) → F(x + i0)` as `y → 0⁺`, at the real non-zeros `x ≠ 0` of `φ`. -/
theorem tendsto_correctionF {p : ℝ} {φ L : ℂ → ℂ} {g : ℝ → ℂ} (hL : IsLogBranch φ L)
    (hdφ : Differentiable ℂ φ) (hg : IsVerticalBoundaryValue (cauchyG p φ) g) {x : ℝ}
    (hx : x ≠ 0) (hφx : φ x ≠ 0) :
    Tendsto (fun y : ℝ ↦ correctionF p φ L (x + y * I)) (𝓝[>] 0) (𝓝 (boundaryF L g x)) := by
  have h1 : Tendsto (fun y : ℝ ↦ ((x : ℂ) + y * I) ^ 2) (𝓝[>] 0) (𝓝 ((x : ℂ) ^ 2)) := by
    have hc : Continuous fun y : ℝ ↦ ((x : ℂ) + y * I) ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ((hg x).mul (tendsto_vertical_logBranch hL hdφ hφx)).div h1
    (pow_ne_zero 2 (ofReal_ne_zero.2 hx))

/-- `Im F(x + i0) = π |φ(x)|^p log |φ(x)| - π n_+(|x|) Re g(|x|) / |x|²` off `0` and the zeros:
for `x > 0`, `L(x + i0) = log |φ(x)| - iπ n_+(x)` and `Im g(x) = π x² |φ(x)|^p`; for `x < 0`,
`L(x + i0) = log |φ(x)| + iπ n_+(-x)` and `Re g(x) = -Re g(-x)`. -/
theorem im_boundaryF {p : ℝ} (hp : 0 < p) {φ L : ℂ → ℂ} {τ : ℕ → ℝ} {g : ℝ → ℂ}
    (hφ : IsExtremal p φ) (hev : ∀ z : ℂ, φ (-z) = φ z) (hZ : RealSimpleZeros φ)
    (hτ : ZeroEnumeration φ τ) (htend : Tendsto τ atTop atTop) (hL : IsLogBranch φ L)
    (hg : IsVerticalBoundaryValue (cauchyG p φ) g) {x : ℝ} (hx : x ≠ 0) (hφx : φ x ≠ 0) :
    (boundaryF L g x).im = Real.pi * (‖φ x‖ ^ p * Real.log ‖φ x‖) -
      Real.pi * ((zeroCount τ |x| : ℝ) * ((g |x|).re / |x| ^ 2)) := by
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hreal := hφ.im_eq_zero hp
  have him : (boundaryF L g x).im =
      ((g x).re * (boundaryValue L x).im + (g x).im * (boundaryValue L x).re) / x ^ 2 := by
    unfold boundaryF
    rw [← ofReal_pow, div_ofReal_im, mul_im]
  rw [him, im_verticalBoundaryValue_cauchyG hp hφ hg hφx, re_boundaryValue_logBranch hL hdφ hφx]
  rcases hx.lt_or_gt with hneg | hpos
  · rw [im_boundaryValue_logBranch_of_neg hφ.1.1 hφ.1.2 hreal hZ hev hτ htend hL hneg hφx,
      abs_of_neg hneg]
    have hre : (g x).re = -(g (-x)).re := by
      have h := verticalBoundaryValue_neg (fun t ↦ by rw [hev]) hg (-x)
      rw [neg_neg] at h
      rw [h, neg_re, conj_re]
    rw [hre, neg_sq]
    field_simp
    ring
  · rw [im_boundaryValue_logBranch_of_pos hφ.1.1 hφ.1.2 hreal hZ hτ htend hL hpos hφx,
      abs_of_pos hpos]
    field_simp
    ring

/-! ### Square integrability of the boundary function (Fatou) -/

/-- The a.e. vertical boundary function of a function of `H²` is a.e. strongly measurable and
square integrable, by Fatou's lemma along `y = 1/(n + 1)`. -/
theorem aestronglyMeasurable_and_integrable_sq_of_inHardyTwo {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hF : InHardyTwo F)
    (hf : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    AEStronglyMeasurable f ∧ Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) := by
  obtain ⟨hFd, C, hC⟩ := hF
  set y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy0 : ∀ n, 0 < y n := fun n ↦ by positivity
  have hylim : Tendsto y atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hy0⟩
  have hcont : ∀ n, Continuous fun x : ℝ ↦ F (x + y n * I) := fun n ↦
    hFd.continuousOn.comp_continuous (by fun_prop) fun x ↦ by
      change 0 < ((x : ℂ) + y n * I).im
      simpa using hy0 n
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun n ↦ F (x + y n * I)) atTop (𝓝 (f x)) :=
    hf.mono fun x hx ↦ hx.comp hylim
  have hmeas : AEStronglyMeasurable f :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hcont n).aestronglyMeasurable) hlim
  refine ⟨hmeas, (hmeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg _)).2 ?_⟩
  have h1 : ∀ᵐ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) =
      liminf (fun n ↦ ENNReal.ofReal (‖F (x + y n * I)‖ ^ 2)) atTop := by
    filter_upwards [hlim] with x hx
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_norm.tendsto _).comp hx).pow 2)).liminf_eq.symm
  calc ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2)
      = ∫⁻ x : ℝ, liminf (fun n ↦ ENNReal.ofReal (‖F (x + y n * I)‖ ^ 2)) atTop :=
        lintegral_congr_ae h1
    _ ≤ liminf (fun n ↦ ∫⁻ x : ℝ, ENNReal.ofReal (‖F (x + y n * I)‖ ^ 2)) atTop :=
        lintegral_liminf_le fun n ↦ ((hcont n).norm.pow 2).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hC _ (hy0 n)).1
          (Eventually.of_forall fun x ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hC _ (hy0 n)).2)
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The weight `R²/(x² + R²)` is integrable. -/
theorem integrable_poissonWeight {R : ℝ} (hR : 0 < R) : Integrable (poissonWeight R) := by
  refine (integrable_inv_one_add_sq.comp_div hR.ne').congr (Eventually.of_forall fun x ↦ ?_)
  have h : x ^ 2 + R ^ 2 ≠ 0 := by positivity
  change (1 + (x / R) ^ 2)⁻¹ = R ^ 2 / (x ^ 2 + R ^ 2)
  field_simp
  ring

/-- A square integrable function is integrable against the weight `R²/(x² + R²)`. -/
theorem integrable_mul_poissonWeight {f : ℝ → ℂ} (hm : AEStronglyMeasurable f)
    (hsq : Integrable fun x : ℝ ↦ ‖f x‖ ^ 2) {R : ℝ} (hR : 0 < R) :
    Integrable fun x : ℝ ↦ f x * (poissonWeight R x : ℂ) := by
  have hw := integrable_poissonWeight hR
  refine Integrable.mono' ((hsq.add hw).div_const 2) (hm.mul hw.ofReal.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨h0, h1⟩ := Monotonicity.poissonWeight_mem hR x
  rw [norm_mul, norm_real, Real.norm_of_nonneg h0]
  change ‖f x‖ * poissonWeight R x ≤ (‖f x‖ ^ 2 + poissonWeight R x) / 2
  nlinarith [sq_nonneg (‖f x‖ - poissonWeight R x), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `|φ|^p log |φ| · R²/(x² + R²)` is integrable when `|φ| ≤ 1` on `ℝ`. -/
theorem integrable_rpow_mul_log_mul_poissonWeight {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ}
    (hc : Continuous φ) (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) {R : ℝ} (hR : 0 < R) :
    Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖ * poissonWeight R x := by
  have hw := integrable_poissonWeight hR
  have hn : Measurable fun x : ℝ ↦ ‖φ x‖ := (hc.comp continuous_ofReal).norm.measurable
  refine Integrable.mono' (hw.const_mul (1 / p))
    (((hn.pow_const p).mul hn.log).aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  obtain ⟨h0, -⟩ := Monotonicity.poissonWeight_mem hR x
  rw [norm_mul, Real.norm_of_nonneg h0]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rcases (norm_nonneg (φ x)).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hp.ne', zero_mul, norm_zero]
    positivity
  · rw [Real.norm_eq_abs, mul_comm]
    exact (Real.abs_log_mul_self_rpow_lt _ p h (hle x) hp).le

/-! ### The value at `iR` -/

/-- `|iR - t|² = t² + R²`. -/
theorem norm_mul_I_sub_sq (R t : ℝ) : ‖(R : ℂ) * I - t‖ ^ 2 = t ^ 2 + R ^ 2 := by
  have hre : ((R : ℂ) * I - t).re = -t := by simp
  have him : ((R : ℂ) * I - t).im = R := by simp
  rw [Complex.sq_norm, normSq_apply, hre, him]
  ring

/-- `Re G_p(iR) = 0` when `|φ|` is even on `ℝ`. -/
theorem re_cauchyG_mul_I {p : ℝ} {φ : ℂ → ℂ} (hev : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖)
    (R : ℝ) : (cauchyG p φ (R * I)).re = 0 := by
  have h := cauchyG_neg_conj (p := p) hev (R * I)
  have hR : -(starRingEnd ℂ) ((R : ℂ) * I) = (R : ℂ) * I := by simp
  rw [hR] at h
  have h2 := congrArg Complex.re h
  rw [neg_re, conj_re] at h2
  linarith

/-- `Im F(iR) = -Im G_p(iR) log |φ(iR)| / R²`, since `F(iR) = -G_p(iR) L(iR)/R²`,
`Re G_p(iR) = 0` and `Re L = log |φ|`. -/
theorem im_correctionF_mul_I {p : ℝ} {φ L : ℂ → ℂ}
    (hev : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) (hL : IsLogBranch φ L) {R : ℝ} (hR : 0 < R) :
    (correctionF p φ L (R * I)).im =
      -((cauchyG p φ (R * I)).im * Real.log ‖φ (R * I)‖ / R ^ 2) := by
  have hre : (L (R * I)).re = Real.log ‖φ (R * I)‖ := by
    rw [← hL.exp_eq _ (ofReal_mul_I_mem_upperHalfPlane hR), Complex.norm_exp, Real.log_exp]
  have hz : ((R : ℂ) * I) ^ 2 = ((-(R ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]
    push_cast
    ring
  unfold correctionF
  rw [hz, div_ofReal_im, mul_im, re_cauchyG_mul_I hev, hre]
  ring

end RegularizedIdentityAux

open RegularizedIdentityAux

/-- **The corrected equation (5.5)** (`e:eq:regularized`, §5.2) for the extremal function, given
`F = G_p log φ_p / z² ∈ H²` and the Poisson formula for `H²` (`HardyPoissonInput`).

The Poisson formula (5.4) at `z = iR` reads `π R F(iR) = ∫ F(t + i0) R²/(t² + R²) dt`; the
boundary function is square integrable by Fatou, so the integral converges absolutely. Off the
countable set `{0} ∪ {±τ_n}`, `Im F(t + i0) = π |φ|^p log |φ| - π n_+(|t|) Re g(|t|)/|t|²`
(`im_boundaryF`); taking imaginary parts and folding `ℝ` onto `(0, ∞)` gives the identity, with
`-R Im F(iR) = Im G_p(iR) log |φ(iR)| / R` (`im_correctionF_mul_I`).

The relation `Im g(x) = π x² |φ(x)|^p` is derived from the hypotheses
(`im_verticalBoundaryValue_cauchyG`). The hypotheses `Continuous g` and `EnvelopeBound p φ` are
not used. -/
theorem regularizedIdentity (p : ℝ) : RegularizedIdentityStatement p := by
  intro φ L τ g hp hφ hU hτ htend hZ hL hg _ _ hH hHP R hR
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hev : ∀ z : ℂ, φ (-z) = φ z := hU.even hφ
  have hevn : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖ := fun x ↦ by rw [hev]
  have hπ := Real.pi_pos
  -- the exceptional set `{0} ∪ {±τ_n}` is countable
  have hcount : {x : ℝ | x = 0 ∨ φ x = 0}.Countable := by
    refine ((countable_singleton (0 : ℝ)).union
      ((countable_range τ).union (countable_range fun n ↦ -τ n))).mono ?_
    rintro x (rfl | hx0)
    · exact Or.inl rfl
    · rcases lt_trichotomy x 0 with h | h | h
      · obtain ⟨n, -, hn⟩ := hτ.surj (-x) (neg_pos.2 h) (by rwa [ofReal_neg, hev])
        exact Or.inr (Or.inr ⟨n, by simp [hn]⟩)
      · exact Or.inl h
      · obtain ⟨n, -, hn⟩ := hτ.surj x h hx0
        exact Or.inr (Or.inl ⟨n, hn⟩)
  have hae : ∀ᵐ x : ℝ, x ≠ 0 ∧ φ x ≠ 0 := by
    filter_upwards [hcount.ae_notMem volume] with x hx
    exact ⟨fun h ↦ hx (Or.inl h), fun h ↦ hx (Or.inr h)⟩
  -- the boundary function of `F` and its integrability against the weight
  have hflim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ correctionF p φ L (x + y * I)) (𝓝[>] 0)
      (𝓝 (boundaryF L g x)) :=
    hae.mono fun x hx ↦ tendsto_correctionF hL hdφ hg hx.1 hx.2
  obtain ⟨hfm, hfsq⟩ := aestronglyMeasurable_and_integrable_sq_of_inHardyTwo hH hflim
  have hfw : Integrable fun x : ℝ ↦ boundaryF L g x * (poissonWeight R x : ℂ) :=
    integrable_mul_poissonWeight hfm hfsq hR
  -- the Poisson formula (5.4) at `iR`
  have hP := hHP _ _ hH hflim _ (ofReal_mul_I_mem_upperHalfPlane hR)
  have hker : ∀ t : ℝ, boundaryF L g t / ((‖(R : ℂ) * I - t‖ ^ 2 : ℝ) : ℂ) =
      ((R ^ 2 : ℝ) : ℂ)⁻¹ * (boundaryF L g t * (poissonWeight R t : ℂ)) := fun t ↦ by
    have h1 : ((t ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h2 : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [norm_mul_I_sub_sq, poissonWeight, ofReal_div]
    field_simp
  have hPint : (∫ t : ℝ, boundaryF L g t * (poissonWeight R t : ℂ)) =
      ((Real.pi * R : ℝ) : ℂ) * correctionF p φ L (R * I) := by
    rw [hP]
    simp_rw [hker]
    rw [integral_const_mul]
    have hRc : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    have hπc : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    push_cast
    field_simp
  have him : (∫ t : ℝ, (boundaryF L g t).im * poissonWeight R t) =
      Real.pi * R * (correctionF p φ L (R * I)).im := by
    have h := integral_im hfw
    simp only [RCLike.im_to_complex, im_mul_ofReal] at h
    rw [h, hPint, im_ofReal_mul]
  -- the pointwise identity for the imaginary part
  have hA := integrable_rpow_mul_log_mul_poissonWeight hp hdφ.continuous (hφ.norm_le_one hp) hR
  have hfim : Integrable fun t : ℝ ↦ (boundaryF L g t).im * poissonWeight R t := by
    refine hfw.im.congr (Eventually.of_forall fun t ↦ ?_)
    simp only [RCLike.im_to_complex, im_mul_ofReal]
  set k : ℝ → ℝ := fun x ↦ (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x
  have hkeq : (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖ * poissonWeight R x -
      (boundaryF L g x).im * poissonWeight R x / Real.pi) =ᵐ[volume] fun x ↦ k |x| := by
    filter_upwards [hae] with x hx
    have hw : poissonWeight R |x| = poissonWeight R x := by
      unfold poissonWeight
      rw [sq_abs]
    change _ = (zeroCount τ |x| : ℝ) * ((g |x|).re / |x| ^ 2) * poissonWeight R |x|
    rw [im_boundaryF hp hφ hev hZ hτ htend hL hg hx.1 hx.2, hw]
    field_simp
    ring
  have hkabs : Integrable fun x : ℝ ↦ k |x| := (hA.sub (hfim.div_const Real.pi)).congr hkeq
  refine ⟨(hkabs.integrableOn (s := Ioi 0)).congr_fun
    (fun x hx ↦ by simp only [abs_of_pos (mem_Ioi.1 hx)]) measurableSet_Ioi, ?_⟩
  rw [← integral_comp_abs (f := k), ← integral_congr_ae hkeq,
    integral_sub hA (hfim.div_const Real.pi), integral_div, him,
    im_correctionF_mul_I hevn hL hR]
  field_simp
  ring

end PWExtremals
