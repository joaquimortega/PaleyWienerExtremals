/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Literature.StieltjesInversion

/-!
# Holomorphic functions on `ℍ` with bounded imaginary part

Proof of the external input `BoundedImaginaryPartInput` (module `Monotonicity`, §5.2): if `G` is
holomorphic on `ℍ` and `0 ≤ Im G ≤ M`, then `∫ |G(x + iy)|² dx/(1 + x²)` is bounded uniformly in
`0 < y ≤ 1`.

The input is presented as a corollary of M. Riesz's theorem on conjugate functions. The proof
here does not use that theorem: the positive harmonic majorant of `|G|²` is explicit.

1. `F = i (G² + 2 M²)` is holomorphic on `ℍ` and
   `Im F = (Re G)² - (Im G)² + 2 M² ≥ (Re G)² + (Im G)² = |G|²`, since `(Im G)² ≤ M²`. So `F`
   is a Pick function and `Im F` is a positive harmonic majorant of `|G|²`.
2. For a Pick function `F` and `y > 0`,
   `∫ Im F(x + iy) dx/(1 + x²) ≤ π Im F(i + iy)` (`integral_im_shift_le`). Indeed
   `F_y = F(· + iy)` is a Pick function with the continuous boundary values `Im F(x + iy)`, so
   the measure of its Herglotz representation (`herglotzRepresentationInput_holds`) is
   `π⁻¹ Im F(x + iy) dx` by the Stieltjes inversion formula (`stieltjesInversionInput_holds`),
   and the imaginary part of the representation at `z = i` is
   `Im F_y(i) = b + π⁻¹ ∫ Im F(x + iy) dx/(1 + x²)` with `b ≥ 0`.
3. `y ↦ Im F(i + iy)` is continuous on the compact interval `[0, 1]`, hence bounded.

## Main results

* `LiteratureRieszAux.integral_im_shift_le`: the Poisson inequality of step 2.
* `boundedImaginaryPartInput_holds`: `BoundedImaginaryPartInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureRieszAux

open LiteratureStieltjesAux

/-- A vertical translation by `iy`, `y ≥ 0`, maps `ℍ` into `ℍ`. -/
theorem add_mul_I_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) {y : ℝ} (hy : 0 ≤ y) :
    z + y * I ∈ upperHalfPlane := by
  have h : (z + y * I).im = z.im + y := by simp
  have hz' : 0 < z.im := hz
  change 0 < (z + y * I).im
  rw [h]
  linarith

/-- The point `x + iy`, `y > 0`, belongs to `ℍ`. -/
theorem ofReal_add_mul_I_mem_upperHalfPlane (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * I ∈ upperHalfPlane := by
  change 0 < ((x : ℂ) + y * I).im
  simpa using hy

/-- The intervals `(-n, n)` cover the real line. -/
theorem iUnion_Ioo_neg_natCast : ⋃ n : ℕ, Ioo (-(n : ℝ)) n = univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, abs_lt.1 hn⟩

/-- **The measure of a Pick function that is continuous up to the real line.** If `F` has the
Herglotz representation with measure `μ` and `Im F(z) → m x` as `z → x` inside `ℍ` for every
real `x`, with `m` continuous, then `μ = π⁻¹ m dx`. This is the Stieltjes inversion formula
`stieltjesInversionInput_holds` on the intervals `(-n, n)`. -/
theorem eq_withDensity_of_hasHerglotzRep {μ : Measure ℝ} {a b : ℝ} {F : ℂ → ℂ} {m : ℝ → ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    (hm : Continuous m)
    (hlim : ∀ x : ℝ, Tendsto (fun z ↦ (F z).im) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (m x))) :
    μ = volume.withDensity fun x ↦ ENNReal.ofReal (m x / Real.pi) := by
  refine Measure.ext_of_iUnion_eq_univ iUnion_Ioo_neg_natCast fun n ↦ ?_
  rw [restrict_withDensity measurableSet_Ioo]
  exact stieltjesInversionInput_holds a b μ F _ _ m hμ hrep hm.continuousOn fun x _ ↦ hlim x

/-- **Poisson inequality on horizontal lines.** If `F` is holomorphic on `ℍ` with `Im F ≥ 0`,
then for every `y > 0` the function `x ↦ Im F(x + iy)/(1 + x²)` is integrable and
`∫ Im F(x + iy) dx/(1 + x²) ≤ π Im F(i + iy)`: the positive harmonic function `Im F(· + iy)`
dominates the Poisson integral of its boundary values. -/
theorem integral_im_shift_le {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (him : ∀ z ∈ upperHalfPlane, 0 ≤ (F z).im) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ (F (x + y * I)).im / (1 + x ^ 2)) ∧
      ∫ x : ℝ, (F (x + y * I)).im / (1 + x ^ 2) ≤ Real.pi * (F (I + y * I)).im := by
  have hshift : MapsTo (fun z : ℂ ↦ z + y * I) upperHalfPlane upperHalfPlane :=
    fun z hz ↦ add_mul_I_mem_upperHalfPlane hz hy.le
  have hFy : DifferentiableOn ℂ (fun z : ℂ ↦ F (z + y * I)) upperHalfPlane :=
    hF.comp (by fun_prop) hshift
  obtain ⟨a, b, μ, hb, hμ, hrep⟩ := herglotzRepresentationInput_holds _ hFy
    fun z hz ↦ him _ (hshift hz)
  -- the boundary values of `Im F(· + iy)`
  have hmem : ∀ x : ℝ, (x : ℂ) + y * I ∈ upperHalfPlane := fun x ↦
    ofReal_add_mul_I_mem_upperHalfPlane x hy
  have hcont : ∀ x : ℝ, ContinuousAt (fun z : ℂ ↦ (F (z + y * I)).im) (x : ℂ) := fun x ↦
    Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (f := fun z : ℂ ↦ z + y * I)
        (hF.continuousOn.continuousAt (isOpen_upperHalfPlane.mem_nhds (hmem x)))
        (by fun_prop))
  have hm : Continuous fun x : ℝ ↦ (F (x + y * I)).im :=
    Complex.continuous_im.comp
      (hF.continuousOn.comp_continuous (by fun_prop) hmem)
  have hm0 : ∀ x : ℝ, 0 ≤ (F (x + y * I)).im / Real.pi := fun x ↦
    div_nonneg (him _ (hmem x)) Real.pi_pos.le
  have hμeq := eq_withDensity_of_hasHerglotzRep hμ hrep hm fun x ↦
    (hcont x).tendsto.mono_left nhdsWithin_le_nhds
  -- the representation at `z = i`
  have hI : I ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hrepI := im_eq_add_integral hμ hrep hI
  have hker : ∀ t : ℝ, I.im / ((t - I.re) ^ 2 + I.im ^ 2) = 1 / (1 + t ^ 2) := fun t ↦ by
    simp [add_comm]
  simp only [hker] at hrepI
  rw [I_im, mul_one] at hrepI
  -- change the measure
  have hdens : Measurable fun x : ℝ ↦ ENNReal.ofReal ((F (x + y * I)).im / Real.pi) :=
    (hm.measurable.div_const _).ennreal_ofReal
  have hlt : ∀ᵐ x : ℝ, ENNReal.ofReal ((F (x + y * I)).im / Real.pi) < ⊤ :=
    .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul : ∀ x : ℝ, (ENNReal.ofReal ((F (x + y * I)).im / Real.pi)).toReal •
      (1 / (1 + x ^ 2)) = Real.pi⁻¹ * ((F (x + y * I)).im / (1 + x ^ 2)) := fun x ↦ by
    rw [ENNReal.toReal_ofReal (hm0 x), smul_eq_mul]
    ring
  have hint : Integrable
      (fun x : ℝ ↦ Real.pi⁻¹ * ((F (x + y * I)).im / (1 + x ^ 2))) := by
    have h := hμ
    rw [hμeq, integrable_withDensity_iff_integrable_smul' hdens hlt] at h
    exact h.congr (.of_forall hsmul)
  have hint' : Integrable (fun x : ℝ ↦ (F (x + y * I)).im / (1 + x ^ 2)) := by
    refine (hint.const_mul Real.pi).congr (.of_forall fun x ↦ ?_)
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  refine ⟨hint', ?_⟩
  have hval : ∫ t, 1 / (1 + t ^ 2) ∂μ =
      Real.pi⁻¹ * ∫ x : ℝ, (F (x + y * I)).im / (1 + x ^ 2) := by
    rw [← integral_const_mul]
    conv_lhs => rw [hμeq]
    rw [integral_withDensity_eq_integral_toReal_smul hdens hlt]
    exact integral_congr_ae (.of_forall hsmul)
  rw [hval] at hrepI
  have hle : Real.pi⁻¹ * ∫ x : ℝ, (F (x + y * I)).im / (1 + x ^ 2) ≤ (F (I + y * I)).im := by
    rw [hrepI]
    linarith
  calc ∫ x : ℝ, (F (x + y * I)).im / (1 + x ^ 2)
      = Real.pi * (Real.pi⁻¹ * ∫ x : ℝ, (F (x + y * I)).im / (1 + x ^ 2)) := by
        rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    _ ≤ Real.pi * (F (I + y * I)).im := mul_le_mul_of_nonneg_left hle Real.pi_pos.le

/-- **The harmonic majorant.** If `0 ≤ Im w ≤ M`, then
`|w|² ≤ Im (i (w² + 2 M²)) = (Re w)² - (Im w)² + 2 M²`. -/
theorem normSq_le_im_majorant {w : ℂ} {M : ℝ} (h0 : 0 ≤ w.im) (hM : w.im ≤ M) :
    ‖w‖ ^ 2 ≤ (I * (w ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ))).im := by
  have h1 : (I * (w ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ))).im = w.re ^ 2 - w.im ^ 2 + 2 * M ^ 2 := by
    rw [I_mul_im, add_re, ofReal_re, sq, mul_re]
    ring
  rw [h1, Complex.sq_norm, normSq_apply]
  nlinarith

end LiteratureRieszAux

open LiteratureRieszAux in
/-- The input `BoundedImaginaryPartInput` holds unconditionally. Proof: `F = i (G² + 2 M²)` is
holomorphic on `ℍ` with `Im F ≥ |G|² ≥ 0` (`normSq_le_im_majorant`), so
`∫ |G(x + iy)|² dx/(1 + x²) ≤ ∫ Im F(x + iy) dx/(1 + x²) ≤ π Im F(i + iy)`
(`integral_im_shift_le`), and `y ↦ Im F(i + iy)` is bounded on the compact interval `[0, 1]`. -/
theorem boundedImaginaryPartInput_holds : BoundedImaginaryPartInput := by
  intro G M hG hGim
  have hFd : DifferentiableOn ℂ (fun z ↦ I * (G z ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ)))
      upperHalfPlane := ((hG.pow 2).add_const _).const_mul I
  have hmaj : ∀ z ∈ upperHalfPlane,
      ‖G z‖ ^ 2 ≤ (I * (G z ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ))).im := fun z hz ↦
    normSq_le_im_majorant (hGim z hz).1 (hGim z hz).2
  have hI : I ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  -- the majorant is bounded on the segment `[i, 2i]`
  have hcont : ContinuousOn
      (fun y : ℝ ↦ (I * (G (I + y * I) ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ))).im) (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn hFd.continuousOn).comp
      (f := fun y : ℝ ↦ I + y * I) (by fun_prop)
      fun y hy ↦ add_mul_I_mem_upperHalfPlane hI hy.1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨Real.pi * B, fun y hy ↦ ?_⟩
  obtain ⟨hint, hle⟩ := integral_im_shift_le hFd
    (fun z hz ↦ (sq_nonneg ‖G z‖).trans (hmaj z hz)) hy.1
  have hmem : ∀ x : ℝ, (x : ℂ) + y * I ∈ upperHalfPlane := fun x ↦
    ofReal_add_mul_I_mem_upperHalfPlane x hy.1
  have hpt : ∀ x : ℝ, ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2) ≤
      (I * (G (x + y * I) ^ 2 + ((2 * M ^ 2 : ℝ) : ℂ))).im / (1 + x ^ 2) := fun x ↦
    div_le_div_of_nonneg_right (hmaj _ (hmem x)) (by positivity)
  have hGc : Continuous fun x : ℝ ↦ ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2) :=
    Continuous.div ((hG.continuousOn.comp_continuous (by fun_prop) hmem).norm.pow 2)
      (by fun_prop) fun x ↦ by positivity
  have hintG : Integrable fun x : ℝ ↦ ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2) :=
    hint.mono' hGc.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hpt x)
  refine ⟨hintG, (integral_mono hintG hint hpt).trans (hle.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ ⟨hy.1.le, hy.2⟩)) Real.pi_pos.le

end PWExtremals
