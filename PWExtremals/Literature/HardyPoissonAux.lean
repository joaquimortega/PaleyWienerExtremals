/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Literature.PlancherelPolyaAux

/-!
# Bounded holomorphic functions on a closed half-plane are Poisson integrals

Auxiliary file for `PWExtremals.Literature.HardyPoisson` (the input `HardyPoissonInput` of
§5.2).

* `norm_sq_le_of_slice_bound`: the **point bound** of the Hardy space `H²` of `ℍ`: if `F` is
  holomorphic on `ℍ` and `∫ |F(x + iy)|² dx ≤ C` for every `y > 0`, then
  `|F(w)|² ≤ 2C/(π r)` for `0 < r < Im w`. The sub-mean-value inequality for `|F|²` on the disc
  `D(w, r)` (from `PlancherelPolyaAux`) and Tonelli on the strip `|Im ζ - Im w| ≤ r`.
* `integral_inv_sq_add_sq`: `∫ dt/((t - a)² + c²) = π/c`.
* `eq_poisson_of_bounded`: a function holomorphic on `{Im w > -ε}` and bounded on the closed
  half-plane `{Im w ≥ 0}` is the Poisson integral of its values on `ℝ`. Cauchy's theorem on the
  rectangles `[-R, R] × [0, T]` for `H(w) = (G(w) - G(z))/((w - z)(w - z̄))`, which is
  holomorphic (`dslope`) and `O(|w - z|⁻²)` on `{Im w ≥ 0}`: the vertical sides vanish as
  `R → ∞`, the top side as `T → ∞`, so `∫_ℝ (G(t) - G(z))/|t - z|² dt = 0`.

## Provenance

The point bound follows `TauCeti.MemUpperHalfPlaneHardy.rpow_norm_le` of Tau Ceti
(https://github.com/TauCetiProject/TauCeti, `HEAD` commit `ba0390d8fd9facf55f1932147519a0b3d99fe411`
of 10 December 2026, file `TauCeti/Analysis/Complex/UpperHalfPlane/Hardy/Basic.lean`), and
`setLIntegral_reProdIm_le` is copied from `TauCeti.setLIntegral_reProdIm_le`
(`TauCeti/MeasureTheory/Integral/Lebesgue/ReProdIm.lean`, same commit); Copyright (c) 2026 The
Tau Ceti contributors, released under the Apache 2.0 license. Tau Ceti obtains the Poisson
representation of bounded holomorphic functions from a representation with an abstract bounded
density (`TauCeti.exists_eq_upperHalfPlanePoissonIntegralFun_of_norm_le`) and Fatou's theorem;
the rectangle argument here is new and uses only holomorphy across `ℝ`.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteratureHardyAux

open MeasureTheory Complex Set Filter Topology Metric
open scoped ENNReal ComplexConjugate

/-! ### The point bound -/

/-- Tonelli on a product set `s ×ℂ t`: if every horizontal slice integral over `s` at a height
in `t` is at most `C`, then the integral over `s ×ℂ t` is at most `|t| C`. Copied from Tau Ceti
(`TauCeti.setLIntegral_reProdIm_le`, commit `ba0390d8`, Apache 2.0). -/
theorem setLIntegral_reProdIm_le {f : ℂ → ℝ≥0∞} {s t : Set ℝ} {C : ℝ≥0∞}
    (hC : ∀ y ∈ t, ∫⁻ x in s, f (x + y * I) ≤ C) :
    ∫⁻ z in s ×ℂ t, f z ≤ volume t * C := by
  have h : ∫⁻ z in s ×ℂ t, f z = ∫⁻ p in s ×ˢ t, f (measurableEquivRealProd.symm p) :=
    (volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding f (s ×ℂ t)).symm
  rw [h, Measure.volume_eq_prod, ← Measure.prod_restrict, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  simp only [Prod.swap_prod_mk, measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  calc ∫⁻ y in t, ∫⁻ x in s, f (x + y * I) ≤ ∫⁻ _ in t, C :=
        setLIntegral_mono_ae aemeasurable_const (.of_forall hC)
    _ = volume t * C := by rw [setLIntegral_const, mul_comm]

/-- The lower integral of `‖g‖ₑ²` is the real integral of `‖g‖²` when the latter is
integrable. -/
theorem lintegral_eNorm_sq_eq {g : ℝ → ℂ} (hg : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2)) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ ↦ by positivity)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **The point bound in `H²(ℍ)`** (after Tau Ceti's `MemUpperHalfPlaneHardy.rpow_norm_le`).
If `F` is holomorphic on `ℍ` and `∫ |F(x + iy)|² dx ≤ C` for every `y > 0`, then
`|F(w)|² ≤ 2C/(π r)` whenever `0 < r < Im w`. -/
theorem norm_sq_le_of_slice_bound {F : ℂ → ℂ} {C : ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hC : ∀ y : ℝ, 0 < y → Integrable (fun x : ℝ ↦ ‖F (x + y * I)‖ ^ 2) ∧
      ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 ≤ C)
    {w : ℂ} {r : ℝ} (hr : 0 < r) (hrw : r < w.im) :
    ‖F w‖ ^ 2 ≤ 2 * C / (Real.pi * r) := by
  have hball : closedBall w r ⊆ upperHalfPlane := fun ζ hζ ↦ by
    have : |ζ.im - w.im| ≤ r :=
      (abs_im_le_norm (ζ - w)).trans (by simpa [dist_eq_norm] using hζ)
    change 0 < ζ.im
    linarith [abs_le.1 this]
  have hstrip : closedBall w r ⊆ univ ×ℂ Icc (w.im - r) (w.im + r) := fun ζ hζ ↦ by
    have : |ζ.im - w.im| ≤ r :=
      (abs_im_le_norm (ζ - w)).trans (by simpa [dist_eq_norm] using hζ)
    exact ⟨trivial, by linarith [abs_le.1 this], by linarith [abs_le.1 this]⟩
  have han : AnalyticOnNhd ℂ F (closedBall w r) := fun ζ hζ ↦
    hF.analyticAt (isOpen_upperHalfPlane.mem_nhds (hball hζ))
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ by positivity).trans (hC 1 one_pos).2
  -- The sub-mean-value inequality on the disc.
  have hsub := LiteraturePlancherelPolyaAux.norm_rpow_mul_le_setIntegral_closedBall han hr.le
    two_pos
  simp only [Real.rpow_two] at hsub
  -- Tonelli on the strip.
  have hl : ∫⁻ ζ in closedBall w r, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * r * C) := calc
    _ ≤ ∫⁻ ζ in univ ×ℂ Icc (w.im - r) (w.im + r), ‖F ζ‖ₑ ^ 2 := lintegral_mono_set hstrip
    _ ≤ volume (Icc (w.im - r) (w.im + r)) * ENNReal.ofReal C := by
      refine setLIntegral_reProdIm_le fun y hy ↦ ?_
      have hy0 : 0 < y := by linarith [hy.1]
      rw [Measure.restrict_univ, lintegral_eNorm_sq_eq (hC y hy0).1]
      exact ENNReal.ofReal_le_ofReal (hC y hy0).2
    _ = ENNReal.ofReal (2 * r * C) := by
      rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
      ring_nf
  have hm : AEStronglyMeasurable (fun ζ ↦ ‖F ζ‖ ^ 2) (volume.restrict (closedBall w r)) :=
    (han.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_closedBall
  have hint : ∫ ζ in closedBall w r, ‖F ζ‖ ^ 2 ≤ 2 * r * C := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity) hm]
    have he : ∫⁻ ζ in closedBall w r, ENNReal.ofReal (‖F ζ‖ ^ 2) =
        ∫⁻ ζ in closedBall w r, ‖F ζ‖ₑ ^ 2 :=
      lintegral_congr fun ζ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl
  have hpr : 0 < Real.pi * r := mul_pos Real.pi_pos hr
  rw [le_div_iff₀ hpr]
  nlinarith [hsub, hint]

/-! ### The Poisson kernel -/

/-- `‖z - t‖² = (t - Re z)² + (Im z)²` for real `t`. -/
theorem norm_sub_ofReal_sq (z : ℂ) (t : ℝ) : ‖z - t‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  ring

/-- The function `t ↦ ((t - a)² + c²)⁻¹`, `c > 0`, is integrable on `ℝ`. -/
theorem integrable_inv_sq_add_sq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ ((t - a) ^ 2 + c ^ 2)⁻¹) := by
  have h := ((integrable_inv_one_add_sq.comp_div hc.ne').comp_sub_right a).const_mul (c ^ 2)⁻¹
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp only
  field_simp
  ring

/-- The Poisson kernel has mass one: `∫ dt/((t - a)² + c²) = π/c` for `c > 0`. -/
theorem integral_inv_sq_add_sq (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, ((t - a) ^ 2 + c ^ 2)⁻¹ = Real.pi / c := by
  have h1 : (fun t : ℝ ↦ ((t - a) ^ 2 + c ^ 2)⁻¹) =
      fun t ↦ (c ^ 2)⁻¹ * (1 + ((t - a) / c) ^ 2)⁻¹ := by
    funext t
    field_simp
    ring
  rw [h1, integral_const_mul,
    integral_sub_right_eq_self (fun t : ℝ ↦ (1 + (t / c) ^ 2)⁻¹) a,
    Measure.integral_comp_div (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) c, integral_univ_inv_one_add_sq,
    abs_of_pos hc, smul_eq_mul]
  field_simp

/-! ### Cauchy's theorem on rectangles and the Poisson formula -/

/-- For `w` in the closed upper half-plane and `z ∈ ℍ`, `w` is at least as close to `z` as to
`z̄`. -/
theorem norm_sub_le_norm_sub_conj {w z : ℂ} (hw : 0 ≤ w.im) (hz : 0 < z.im) :
    ‖w - z‖ ≤ ‖w - conj z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]
  nlinarith

/-- The `dslope` quotient `H(w) = (G(w) - G(z))/((w - z)(w - z̄))` is `O(|w - z|⁻²)` on the
closed upper half-plane, if `‖G‖ ≤ M` there. -/
theorem norm_dslope_div_le {G : ℂ → ℂ} {M : ℝ} (hM : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ M)
    {z : ℂ} (hz : 0 < z.im) {w : ℂ} (hw : 0 ≤ w.im) (hwz : w ≠ z) :
    ‖dslope G z w / (w - conj z)‖ ≤ (M + ‖G z‖) / ‖w - z‖ ^ 2 := by
  have h0 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
  have hle := norm_sub_le_norm_sub_conj hw hz
  rw [dslope_of_ne _ hwz, slope_def_field, norm_div, norm_div]
  have hnum : ‖G w - G z‖ ≤ M + ‖G z‖ := (norm_sub_le _ _).trans (by linarith [hM w hw])
  rw [div_div, pow_two]
  gcongr
  linarith [norm_nonneg (G z), hM z hz.le]

/-- Cauchy's theorem on the rectangles `[-R, R] × [0, T]` and the decay of the vertical sides:
for `H` holomorphic on `{Im w > -δ}` and `O(|w - z|⁻²)` on the closed upper half-plane, the
integrals of `H` over the real line and over the line `Im w = T` agree. -/
theorem integral_eq_integral_add_mul_I {H : ℂ → ℂ} {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A)
    (hH : DifferentiableOn ℂ H {w : ℂ | -δ < w.im}) {z : ℂ}
    (hHb : ∀ w : ℂ, 0 ≤ w.im → w ≠ z → ‖H w‖ ≤ A / ‖w - z‖ ^ 2)
    (h0 : Integrable (fun t : ℝ ↦ H t)) {T : ℝ} (hT : 0 ≤ T)
    (hTi : Integrable (fun t : ℝ ↦ H (t + T * I))) :
    ∫ t : ℝ, H t = ∫ t : ℝ, H (t + T * I) := by
  set x := z.re
  -- Cauchy's theorem on each rectangle.
  have hrect : ∀ R : ℝ, ((∫ t in -R..R, H t) - ∫ t in -R..R, H (t + T * I)) =
      -(I • ∫ u in (0 : ℝ)..T, H (R + u * I)) + I • ∫ u in (0 : ℝ)..T, H (-R + u * I) := by
    intro R
    have hsub : uIcc (((-R : ℝ) : ℂ)).re (((R : ℂ) + T * I)).re ×ℂ
        uIcc (((-R : ℝ) : ℂ)).im (((R : ℂ) + T * I)).im ⊆ {w : ℂ | -δ < w.im} := by
      intro w hw
      have h := hw.2
      simp only [ofReal_im, add_im, ofReal_re, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero, uIcc_of_le hT, mem_preimage, mem_Icc] at h
      change -δ < w.im
      linarith [h.1]
    have h := integral_boundary_rect_eq_zero_of_differentiableOn H _ _ (hH.mono hsub)
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_add, add_zero, ofReal_zero, zero_mul, ofReal_neg, neg_re, neg_im,
      neg_zero] at h
    linear_combination h
  -- The vertical sides are `O(T / R²)`.
  have hside : ∀ R : ℝ, |x| + 1 ≤ R → ∀ σ : ℝ, σ = R ∨ σ = -R →
      ‖∫ u in (0 : ℝ)..T, H (σ + u * I)‖ ≤ A / (R - |x|) ^ 2 * T := by
    intro R hR σ hσ
    have hRx : 0 < R - |x| := by linarith
    have hσx : R - |x| ≤ |σ - x| := by
      rcases hσ with h | h <;> rw [h]
      · rw [abs_of_pos (show (0 : ℝ) < R - x by linarith [le_abs_self x])]
        linarith [le_abs_self x]
      · rw [abs_of_neg (show -R - x < 0 by linarith [neg_abs_le x])]
        linarith [neg_abs_le x]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := A / (R - |x|) ^ 2) (f := fun u : ℝ ↦ H (σ + u * I)) fun u hu ↦ by
        rw [uIoc_of_le hT] at hu
        have hre : (σ + u * I - z).re = σ - x := by simp [x]
        have hne : (σ : ℂ) + u * I ≠ z := fun h ↦ by
          have := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          rw [this, sub_self, abs_zero] at hσx
          linarith
        refine (hHb _ (by simpa using hu.1.le) hne).trans ?_
        gcongr
        calc R - |x| ≤ |σ - x| := hσx
          _ = |(σ + u * I - z).re| := by rw [hre]
          _ ≤ ‖σ + u * I - z‖ := abs_re_le_norm _
    rwa [sub_zero, abs_of_nonneg hT] at hb
  -- Let `R → ∞`.
  have hlim1 : Tendsto (fun R : ℝ ↦ (∫ t in -R..R, H t) - ∫ t in -R..R, H (t + T * I))
      atTop (𝓝 ((∫ t : ℝ, H t) - ∫ t : ℝ, H (t + T * I))) :=
    (intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hTi tendsto_neg_atTop_atBot tendsto_id)
  have hlim2 : Tendsto (fun R : ℝ ↦ (∫ t in -R..R, H t) - ∫ t in -R..R, H (t + T * I))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun R : ℝ ↦ 2 * (A / (R - |x|) ^ 2 * T)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ (R - |x|) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
      have h2 := ((tendsto_const_nhds (x := A)).div_atTop h1).mul_const T
      simpa using h2.const_mul 2
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop (|x| + 1)] with R hR
    rw [hrect R]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, norm_smul, norm_I, one_mul, one_mul, two_mul]
    have h2 := hside R hR (-R) (Or.inr rfl)
    push_cast at h2
    exact add_le_add (hside R hR R (Or.inl rfl)) h2
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)

/-- **Poisson formula for bounded holomorphic functions.** If `G` is holomorphic on
`{Im w > -ε}` and `‖G‖ ≤ M` on the closed upper half-plane, then for `z ∈ ℍ` the function
`t ↦ G(t)/|z - t|²` is integrable and `G(z) = (Im z/π) ∫ G(t)/|z - t|² dt`. -/
theorem eq_poisson_of_bounded {G : ℂ → ℂ} {ε M : ℝ} (hε : 0 < ε)
    (hG : DifferentiableOn ℂ G {w : ℂ | -ε < w.im}) (hM : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ M)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ G t / ((‖z - t‖ ^ 2 : ℝ) : ℂ)) ∧
      G z = ((z.im / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, G t / ((‖z - t‖ ^ 2 : ℝ) : ℂ) := by
  set y := z.im
  set x := z.re
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz.le)
  set A := M + ‖G z‖
  have hA : 0 ≤ A := add_nonneg hM0 (norm_nonneg _)
  set δ := min ε y
  have hδ : 0 < δ := lt_min hε hz
  set H : ℂ → ℂ := fun w ↦ dslope G z w / (w - conj z) with hH_def
  -- `H` is holomorphic on `{Im w > -δ}`.
  have hopen : IsOpen {w : ℂ | -ε < w.im} := isOpen_lt continuous_const continuous_im
  have hzmem : z ∈ {w : ℂ | -ε < w.im} := by
    change -ε < y
    linarith
  have hdsl : DifferentiableOn ℂ (dslope G z) {w : ℂ | -ε < w.im} :=
    (differentiableOn_dslope (hopen.mem_nhds hzmem)).2 hG
  have hden : ∀ w ∈ {w : ℂ | -δ < w.im}, w - conj z ≠ 0 := by
    intro w hw h
    have h1 := congrArg Complex.im h
    simp only [sub_im, conj_im, zero_im] at h1
    have h2 : -δ < w.im := hw
    have h3 : δ ≤ y := min_le_right _ _
    linarith
  have hsubset : {w : ℂ | -δ < w.im} ⊆ {w : ℂ | -ε < w.im} := fun w hw ↦ by
    have h2 : -δ < w.im := hw
    have h3 : δ ≤ ε := min_le_left _ _
    change -ε < w.im
    linarith
  have hHd : DifferentiableOn ℂ H {w : ℂ | -δ < w.im} :=
    (hdsl.mono hsubset).div (differentiableOn_id.sub_const _) hden
  have hHc : ContinuousOn H {w : ℂ | -δ < w.im} := hHd.continuousOn
  have hHb : ∀ w : ℂ, 0 ≤ w.im → w ≠ z → ‖H w‖ ≤ A / ‖w - z‖ ^ 2 :=
    fun w hw hwz ↦ norm_dslope_div_le hM hz hw hwz
  -- `H` on the real line.
  have hreal : ∀ t : ℝ, (t : ℂ) ≠ z := fun t h ↦ by
    have h1 := congrArg Complex.im h
    simp only [ofReal_im] at h1
    linarith
  have hHt : ∀ t : ℝ, H t = (G t - G z) / ((‖z - t‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    have h1 : ((t : ℂ) - z) * ((t : ℂ) - conj z) = ((‖z - t‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : (t : ℂ) - conj z = conj ((t : ℂ) - z) := by simp [map_sub, conj_ofReal]
      rw [h2, mul_conj, ← Complex.sq_norm, norm_sub_rev]
    simp only [hH_def, dslope_of_ne _ (hreal t), slope_def_field]
    rw [div_div, h1]
  have hbound0 : ∀ t : ℝ, ‖H t‖ ≤ A * ((t - x) ^ 2 + y ^ 2)⁻¹ := by
    intro t
    have h1 := hHb t (by simp) (hreal t)
    rwa [norm_sub_rev, norm_sub_ofReal_sq, div_eq_mul_inv] at h1
  have hline : ∀ T : ℝ, 0 ≤ T → Continuous (fun t : ℝ ↦ H (t + T * I)) := fun T hT ↦
    hHc.comp_continuous (by fun_prop) fun t ↦ by
      change -δ < ((t : ℂ) + T * I).im
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith
  have hint0 : Integrable (fun t : ℝ ↦ H t) := by
    refine ((integrable_inv_sq_add_sq x hz).const_mul A).mono' ?_ (ae_of_all _ hbound0)
    have hc := hline 0 le_rfl
    simp only [ofReal_zero, zero_mul, add_zero] at hc
    exact hc.aestronglyMeasurable
  -- `H` on the line `Im w = T`, `T > y`.
  have hboundT : ∀ T : ℝ, y < T → ∀ t : ℝ,
      ‖H (t + T * I)‖ ≤ A * ((t - x) ^ 2 + (T - y) ^ 2)⁻¹ := by
    intro T hT t
    have hne : (t : ℂ) + T * I ≠ z := fun h ↦ by
      have h1 := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at h1
      linarith
    have h1 := hHb _ (by simp; linarith) hne
    have hn : ‖(t : ℂ) + T * I - z‖ ^ 2 = (t - x) ^ 2 + (T - y) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, sub_im, add_im, mul_im, zero_add]
      ring
    rwa [hn, div_eq_mul_inv] at h1
  have hintT : ∀ T : ℝ, y < T → Integrable (fun t : ℝ ↦ H (t + T * I)) := fun T hT ↦
    ((integrable_inv_sq_add_sq x (sub_pos.2 hT)).const_mul A).mono'
      (hline T (by linarith)).aestronglyMeasurable (ae_of_all _ (hboundT T hT))
  have hnormT : ∀ T : ℝ, y < T → ‖∫ t : ℝ, H t‖ ≤ A * (Real.pi / (T - y)) := by
    intro T hT
    rw [integral_eq_integral_add_mul_I hδ hA hHd hHb hint0 (by linarith) (hintT T hT)]
    refine (norm_integral_le_of_norm_le
      ((integrable_inv_sq_add_sq x (sub_pos.2 hT)).const_mul A)
      (ae_of_all _ (hboundT T hT))).trans_eq ?_
    rw [integral_const_mul, integral_inv_sq_add_sq x (sub_pos.2 hT)]
  have hzero : ∫ t : ℝ, H t = 0 := by
    have hlim : Tendsto (fun T : ℝ ↦ A * (Real.pi / (T - y))) atTop (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := Real.pi)).div_atTop
        (tendsto_atTop_add_const_right _ (-y) tendsto_id)).const_mul A
      simpa [sub_eq_add_neg] using h1
    exact norm_le_zero_iff.1
      (ge_of_tendsto hlim ((eventually_gt_atTop y).mono fun T hT ↦ hnormT T hT))
  -- The Poisson integral.
  have hGc : Continuous (fun t : ℝ ↦ G t) :=
    hG.continuousOn.comp_continuous continuous_ofReal fun t ↦ by
      change -ε < (t : ℂ).im
      simp only [ofReal_im]
      linarith
  have hkc : Continuous (fun t : ℝ ↦ ((‖z - t‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hk : Integrable (fun t : ℝ ↦ (((‖z - t‖ ^ 2)⁻¹ : ℝ) : ℂ)) := by
    refine (integrable_inv_sq_add_sq x hz).ofReal.congr (ae_of_all _ fun t ↦ ?_)
    simp only [norm_sub_ofReal_sq]
    rfl
  have hGk : Integrable (fun t : ℝ ↦ G t / ((‖z - t‖ ^ 2 : ℝ) : ℂ)) := by
    refine ((integrable_inv_sq_add_sq x hz).const_mul M).mono'
      (hGc.measurable.div hkc.measurable).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_ofReal_sq,
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hM t (by simp)) (by positivity)
  refine ⟨hGk, ?_⟩
  have hsplit : ∫ t : ℝ, H t =
      (∫ t : ℝ, G t / ((‖z - t‖ ^ 2 : ℝ) : ℂ)) - G z * ((Real.pi / y : ℝ) : ℂ) := by
    have e1 : (fun t : ℝ ↦ H t) = fun t : ℝ ↦
        G t / ((‖z - t‖ ^ 2 : ℝ) : ℂ) - G z * (((‖z - t‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      funext t
      rw [hHt, sub_div, ofReal_inv, div_eq_mul_inv (G z)]
    rw [e1, integral_sub hGk (hk.const_mul _), integral_const_mul, integral_complex_ofReal]
    simp_rw [norm_sub_ofReal_sq]
    rw [integral_inv_sq_add_sq x hz]
  rw [hsplit, sub_eq_zero] at hzero
  rw [hzero]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  push_cast
  field_simp

end PWExtremals.LiteratureHardyAux
