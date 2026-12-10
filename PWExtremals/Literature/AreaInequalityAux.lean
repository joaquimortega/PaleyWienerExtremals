/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# Polar coordinates and Parseval on circles (auxiliary results for the area inequality)

The area integral of a power series `g w = ∑ b n * w ^ n` on the unit disc is computed in
coefficients:
`∫_{𝔻} |g|² dA = π ∑ |b n|² / (n + 1)` (`lintegral_ball_enorm_sq`).
This is the coefficient half of the area formula `area f(𝔻) = π ∑ n |a_n|²` used for
`AreaInequalityInput` in `PWExtremals.Literature.AreaInequality`.

The measures, the polar-coordinate formula and Parseval's identity on circles are ported from
the sibling project `RudinDiag` (formalization of *Contractivity of Rudin's diagonal restriction
operator*, Lean v4.33): the definitions `circleMeasure` and `diskMeasure` from
`RudinDiag/Basic/Defs.lean`, and the proved files `RudinDiag/Basic/Measures (2).lean`
(`ae_circleMeasure_norm_eq_one`, `setLIntegral_Ioc_circleMap`,
`integral_circleMeasure`, `lintegral_circleMeasure`, `lintegral_diskMeasure_polar`) and
`RudinDiag/RudinPolydisc (2).lean` (`intervalIntegral_conj_pow_mul_pow`,
`integral_circleMeasure_conj_pow_mul_pow`, `hasSum_integral_circleMeasure`,
`lintegral_circleMeasure_enorm_sq`), flattened in `standalone/RudinDiagSolution.lean` of that
project. The radial moment and the final assembly (the case `k = 2` of the private
`bergmanNormPow_two_eq_tsum` there, without the weighted measures) are new.

## Main results

* `lintegral_diskMeasure_polar`: polar coordinates for the normalized area measure.
* `lintegral_circleMeasure_enorm_sq`: Parseval on the unit circle for a power series of radius
  `> 1`.
* `lintegral_ball_enorm_sq`: `∫_{𝔻} |g|² = π ∑ |b n|² / (n + 1)`.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteratureAreaAux

open MeasureTheory Complex Metric Set Filter Topology
open scoped ENNReal NNReal Real ComplexConjugate

/-! ### The measures -/

/-- The normalized Lebesgue measure `m` on the unit circle `𝕋`, as a measure on `ℂ`. -/
def circleMeasure : Measure ℂ :=
  (ENNReal.ofReal (2 * π))⁻¹ • (volume.restrict (Ioc (0 : ℝ) (2 * π))).map (circleMap 0 1)

/-- The normalized area measure `μ` on the unit disc, as a measure on `ℂ`. -/
def diskMeasure : Measure ℂ :=
  (ENNReal.ofReal π)⁻¹ • volume.restrict (ball (0 : ℂ) 1)

/-- The normalized circle measure `m` is a probability measure. -/
instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  constructor
  rw [circleMeasure, smul_apply, Measure.map_apply (continuous_circleMap 0 1).measurable
    MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

/-- `m` is concentrated on the unit circle. -/
theorem ae_circleMeasure_norm_eq_one : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  rw [circleMeasure]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (continuous_circleMap 0 1).aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact Eventually.of_forall fun θ => by simp

/-- Base-point independence of the circle parametrization. -/
theorem setLIntegral_Ioc_circleMap (F : ℂ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ θ in Ioc t (t + 2 * π), F (circleMap 0 1 θ) =
      ∫⁻ θ in Ioc 0 (2 * π), F (circleMap 0 1 θ) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ => F (circleMap 0 1 θ)) (2 * π) :=
    fun θ => by simp [periodic_circleMap 0 1 θ]
  have h1 := AddCircle.lintegral_preimage (2 * π) t hper.lift
  have h2 := AddCircle.lintegral_preimage (2 * π) 0 hper.lift
  simp only [zero_add] at h2
  simp only [Function.Periodic.lift_coe] at h1 h2
  rw [h1, h2]

/-- Integrals against `m` are Mathlib circle averages. -/
theorem integral_circleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → E} (hf : AEStronglyMeasurable f circleMeasure) :
    ∫ ζ, f ζ ∂circleMeasure = Real.circleAverage f 0 1 := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  have hf' := hf.mono_ac (Measure.absolutelyContinuous_smul hc)
  rw [integral_smul_measure, integral_map (continuous_circleMap 0 1).aemeasurable hf',
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]

/-- Lower integrals against `m` as integrals over a period of the parametrization. -/
theorem lintegral_circleMeasure {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f circleMeasure) :
    ∫⁻ ζ, f ζ ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * π), f (circleMap 0 1 θ) := by
  have hc : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  rw [circleMeasure] at hf ⊢
  rw [lintegral_smul_measure, lintegral_map' ((aemeasurable_smul_measure_iff hc).1 hf)
    (continuous_circleMap 0 1).aemeasurable, smul_eq_mul]

/-! ### Polar coordinates -/

/-- Mathlib's inverse polar coordinates in terms of `circleMap`. -/
theorem polarCoord_symm_eq_mul_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = p.1 * circleMap 0 1 p.2 := by
  simp [circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Polar coordinates for `μ`: `∫_𝔻 f dμ = ∫₀¹ 2r ∫_𝕋 f(rζ) dm(ζ) dr`. -/
theorem lintegral_diskMeasure_polar {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂diskMeasure =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ∫⁻ ζ, f (r * ζ) ∂circleMeasure := by
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator f
    (Complex.polarCoord.symm p)
  have hsymm : ⇑Complex.polarCoord.symm = fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2 :=
    funext polarCoord_symm_eq_mul_circleMap
  have hH : Measurable H := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).smul ?_
    refine (hf.indicator measurableSet_ball).comp ?_
    rw [hsymm]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * circleMap 0 1 p.2).measurable
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun x hx hx' => lt_irrefl _ (hx.2.trans_le hx')
  have hnorm : ∀ p : ℝ × ℝ, ‖Complex.polarCoord.symm p‖ = |p.1| := fun p => by
    rw [polarCoord_symm_eq_mul_circleMap]; simp
  have hzero : ∫⁻ x in Ici (1 : ℝ), ∫⁻ y in Ioo (-π) π, H (x, y) = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_).trans lintegral_zero
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    have : Complex.polarCoord.symm (x, y) ∉ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm, not_lt]
      exact hx.trans (le_abs_self x)
    simp only [H]
    rw [Set.indicator_of_notMem this, smul_zero]
  have hc : (ENNReal.ofReal π)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp [Real.pi_pos])
  rw [diskMeasure, lintegral_smul_measure, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hH.aemeasurable,
    ← Set.Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici hdisj, hzero,
    add_zero, smul_eq_mul, ← lintegral_const_mul' _ _ hc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have hmeas : Measurable fun ζ : ℂ => f (r * ζ) := hf.comp (measurable_const_mul _)
  have h1 : ∫⁻ y in Ioo (-π) π, H (r, y) =
      ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    have : Complex.polarCoord.symm (r, y) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hnorm, abs_of_pos hr.1]; exact hr.2
    simp only [H]
    rw [Set.indicator_of_mem this, polarCoord_symm_eq_mul_circleMap, smul_eq_mul]
  have h2 : ∫⁻ ζ, f (r * ζ) ∂circleMeasure =
      (ENNReal.ofReal (2 * π))⁻¹ * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ) := by
    have hcirc := setLIntegral_Ioc_circleMap (fun z => f (r * z)) (-π)
    rw [show -π + 2 * π = π by ring] at hcirc
    rw [lintegral_circleMeasure hmeas.aemeasurable, ← hcirc, setLIntegral_congr Ioo_ae_eq_Ioc]
  rw [h1, h2, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top)]
  have h22 : ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp) ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal π)⁻¹ * (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))
      = (ENNReal.ofReal 2 * (ENNReal.ofReal 2)⁻¹) * ((ENNReal.ofReal π)⁻¹ *
          (ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (r * circleMap 0 1 θ))) := by
        rw [h22, one_mul]
    _ = _ := by ring

/-! ### Orthogonality and Parseval on the circle -/

/-- `∫₀^{2π} e^{-imθ} e^{inθ} dθ = 2π δ_{mn}`. -/
theorem intervalIntegral_conj_pow_mul_pow (m n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * π, conj (circleMap 0 1 θ) ^ m * circleMap 0 1 θ ^ n =
      if m = n then (2 * π : ℂ) else 0 := by
  have e : ∀ θ : ℝ, conj (circleMap 0 1 θ) ^ m * circleMap 0 1 θ ^ n =
      exp (((n : ℂ) - m) * I * θ) := fun θ => by
    rw [circleMap, zero_add, ofReal_one, one_mul, ← exp_conj, map_mul, conj_ofReal, conj_I,
      ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  simp_rw [e]
  split_ifs with h
  · subst h
    simp
  · have hc : ((n : ℂ) - m) * I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast Ne.symm h)) I_ne_zero
    have h1 : exp (((n : ℂ) - m) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I ((n : ℤ) - m)]
      congr 1
      push_cast
      ring
    rw [integral_exp_mul_complex hc, h1]
    simp

/-- Orthogonality of the monomials in `L²(m)`. -/
theorem integral_circleMeasure_conj_pow_mul_pow (m n : ℕ) :
    ∫ x, conj x ^ m * x ^ n ∂circleMeasure = if m = n then 1 else 0 := by
  have hc : Continuous fun x : ℂ => conj x ^ m * x ^ n :=
    (continuous_conj.pow m).mul (continuous_pow n)
  rw [integral_circleMeasure hc.aestronglyMeasurable, Real.circleAverage_def,
    intervalIntegral_conj_pow_mul_pow]
  split_ifs
  · rw [Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat]
    field_simp
  · simp

/-- `m` is concentrated on the closed unit disc. -/
theorem ae_circleMeasure_mem_closedBall_one :
    ∀ᵐ x ∂circleMeasure, x ∈ closedBall (0 : ℂ) 1 :=
  ae_circleMeasure_norm_eq_one.mono fun x hx => by simp [hx]

/-- Functions continuous on the closed disc are `m`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_circleMeasure {E : Type*} [NormedAddCommGroup E] {F : ℂ → E}
    (hF : ContinuousOn F (closedBall 0 1)) :
    AEStronglyMeasurable F circleMeasure := by
  have h := hF.aestronglyMeasurable (μ := circleMeasure) measurableSet_closedBall
  rwa [Measure.restrict_eq_self_of_ae_mem ae_circleMeasure_mem_closedBall_one] at h

/-- Termwise integration over the circle under a uniform summable bound. -/
theorem hasSum_integral_circleMeasure {F : ℕ → ℂ → ℂ} {S : ℂ → ℂ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hF : ∀ n, ContinuousOn (F n) (closedBall 0 1)) (hb : ∀ n x, ‖x‖ = 1 → ‖F n x‖ ≤ u n)
    (hS : ∀ x, ‖x‖ = 1 → HasSum (fun n => F n x) (S x)) :
    HasSum (fun n => ∫ x, F n x ∂circleMeasure) (∫ x, S x ∂circleMeasure) := by
  refine hasSum_integral_of_dominated_convergence (fun n _ => u n)
    (fun n => aestronglyMeasurable_circleMeasure (hF n))
    (fun n => ae_circleMeasure_norm_eq_one.mono fun x hx => hb n x hx)
    (Eventually.of_forall fun _ => hu) (integrable_const _)
    (ae_circleMeasure_norm_eq_one.mono fun x hx => hS x hx)

/-- **Parseval** on the circle for a power series converging on a disc of radius `R > 1`. -/
theorem lintegral_circleMeasure_enorm_sq {g : ℂ → ℂ} {b : ℕ → ℂ} {R : ℝ} (hR : 1 < R)
    (hg : ∀ x : ℂ, ‖x‖ < R → HasSum (fun n => b n * x ^ n) (g x)) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂circleMeasure = ∑' n, ‖b n‖ₑ ^ 2 := by
  -- absolute summability of the coefficients
  have hb : Summable fun n => ‖b n‖ := by
    set x₀ : ℝ := (1 + R) / 2
    have hx₀ : 1 < x₀ := by simp only [x₀]; linarith
    have hx₀R : x₀ < R := by simp only [x₀]; linarith
    have hs := (hg x₀ (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
    have ht := hs.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    have hev : ∀ᶠ n in atTop, ‖b n * (x₀ : ℂ) ^ n‖ ≤ 1 :=
      ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    refine Summable.of_norm_bounded_eventually (g := fun n => x₀⁻¹ ^ n)
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx₀)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hev] with n hn
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hn
    rw [norm_norm, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact hn
  set B := ∑' n, ‖b n‖
  set G : ℂ → ℂ := fun x => ∑' n, b n * x ^ n
  have hterm : ∀ n x, ‖x‖ ≤ 1 → ‖b n * x ^ n‖ ≤ ‖b n‖ := fun n x hx => by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hGs : ∀ x, ‖x‖ ≤ 1 → HasSum (fun n => b n * x ^ n) (G x) := fun x hx =>
    (Summable.of_norm_bounded hb fun n => hterm n x hx).hasSum
  have hGc : ContinuousOn G (closedBall 0 1) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hb
      fun n x hx => hterm n x (by simpa using hx)
  have hGB : ∀ x, ‖x‖ ≤ 1 → ‖G x‖ ≤ B := fun x hx =>
    (hGs x hx).norm_le_of_bounded hb.hasSum fun n => hterm n x hx
  have hgG : ∀ᵐ x ∂circleMeasure, g x = G x :=
    ae_circleMeasure_norm_eq_one.mono fun x hx => (hg x (by linarith)).unique (hGs x hx.le)
  -- `∫ x̄^m G = b m`
  have h1 : ∀ m, ∫ x, conj x ^ m * G x ∂circleMeasure = b m := by
    intro m
    have hs := hasSum_integral_circleMeasure (F := fun n x => conj x ^ m * (b n * x ^ n))
      (S := fun x => conj x ^ m * G x) hb
      (fun n =>
        ((continuous_conj.pow m).mul (continuous_const.mul (continuous_pow n))).continuousOn)
      (fun n x hx => by
        rw [norm_mul, norm_pow, Complex.norm_conj, hx, one_pow, one_mul]
        exact hterm n x hx.le)
      (fun x hx => (hGs x hx.le).mul_left _)
    have e : ∀ n, ∫ x, conj x ^ m * (b n * x ^ n) ∂circleMeasure = if n = m then b m else 0 := by
      intro n
      simp_rw [mul_left_comm (conj _ ^ m)]
      rw [integral_const_mul, integral_circleMeasure_conj_pow_mul_pow]
      by_cases h : n = m
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [e] at hs
    exact hs.unique (hasSum_ite_eq m (b m))
  -- `∫ |G|² = ∑ |b m|²`
  have h2 : HasSum (fun m => conj (b m) * b m) (∫ x, conj (G x) * G x ∂circleMeasure) := by
    have hs := hasSum_integral_circleMeasure (F := fun m x => conj (b m) * (conj x ^ m * G x))
      (S := fun x => conj (G x) * G x) (u := fun m => ‖b m‖ * B) (hb.mul_right B)
      (fun m => continuousOn_const.mul (((continuous_conj.pow m).continuousOn).mul hGc))
      (fun m x hx => by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj, hx, one_pow,
          one_mul]
        exact mul_le_mul_of_nonneg_left (hGB x hx.le) (norm_nonneg _))
      (fun x hx => by
        have := (Complex.hasSum_conj'.2 (hGs x hx.le)).mul_right (G x)
        refine this.congr_fun fun m => ?_
        simp only [map_mul, map_pow]
        ring)
    refine hs.congr_fun fun m => ?_
    rw [integral_const_mul, h1]
  have hsq : Summable fun n => ‖b n‖ ^ 2 :=
    (hb.mul_left B).of_nonneg_of_le (fun n => sq_nonneg _) fun n => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb.le_tsum n fun j _ => norm_nonneg _) (norm_nonneg _)
  have h3 : ∫ x, ‖G x‖ ^ 2 ∂circleMeasure = ∑' n, ‖b n‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ofReal_tsum]
    simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']
    exact h2.tsum_eq.symm
  have hint : Integrable (fun x => ‖G x‖ ^ 2) circleMeasure := by
    refine Integrable.of_bound (aestronglyMeasurable_circleMeasure (hGc.norm.pow 2)) (B ^ 2)
      (ae_circleMeasure_norm_eq_one.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGB x hx.le) 2
  calc ∫⁻ x, ‖g x‖ₑ ^ 2 ∂circleMeasure = ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂circleMeasure := by
        refine lintegral_congr_ae (hgG.mono fun x hx => ?_)
        dsimp only
        rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∑' n, ‖b n‖ ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => sq_nonneg _), h3]
    _ = ∑' n, ‖b n‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsq]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The area integral of a power series -/

/-- The radial moments: `∫₀¹ 2t |t|^{2n} dt = 1 / (n + 1)`. -/
theorem lintegral_Ioo_ofReal_two_mul_enorm_pow_sq (n : ℕ) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t) * ‖(t : ℂ) ^ n‖ₑ ^ 2 =
      ENNReal.ofReal (1 / (n + 1)) := by
  have e : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t) * ‖(t : ℂ) ^ n‖ₑ ^ 2 =
      ENNReal.ofReal (2 * t ^ (2 * n + 1)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    rw [← ofReal_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (2 * n + 1)) (Ioo 0 1) :=
    (continuous_const.mul (continuous_pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t : ℝ => 2 * t ^ (2 * n + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have := ht.1.le
    positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo e, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  push_cast
  field_simp
  ring

/-- Polar coordinates and Parseval on circles: if `g w = ∑ b n * w ^ n` on the unit disc, then
`∫ |g|² dμ = ∑ |b n|² / (n + 1)` for the normalized area measure `μ`. -/
theorem lintegral_diskMeasure_enorm_sq {g : ℂ → ℂ} (hg : Measurable g) {b : ℕ → ℂ}
    (hs : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n => b n * w ^ n) (g w)) :
    ∫⁻ w, ‖g w‖ₑ ^ 2 ∂diskMeasure = ∑' n, ‖b n‖ₑ ^ 2 * ENNReal.ofReal (1 / (n + 1)) := by
  have hm : ∀ n, Measurable fun t : ℝ => ENNReal.ofReal (2 * t) * ‖b n * (t : ℂ) ^ n‖ₑ ^ 2 :=
    fun n => by fun_prop
  rw [lintegral_diskMeasure_polar (hg.eNorm.pow_const 2)]
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t) * ∫⁻ ζ, ‖g (t * ζ)‖ₑ ^ 2 ∂circleMeasure
      = ∫⁻ t in Ioo (0 : ℝ) 1, ∑' n, ENNReal.ofReal (2 * t) * ‖b n * (t : ℂ) ^ n‖ₑ ^ 2 := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        refine lintegral_circleMeasure_enorm_sq (R := t⁻¹) ((one_lt_inv₀ ht.1).2 ht.2)
          fun x hx => ?_
        have htx : (t : ℂ) * x ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          calc t * ‖x‖ < t * t⁻¹ := by gcongr; exact ht.1
            _ = 1 := mul_inv_cancel₀ ht.1.ne'
        exact (hs _ htx).congr_fun fun n => by ring
    _ = ∑' n, ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * t) * ‖b n * (t : ℂ) ^ n‖ₑ ^ 2 :=
        lintegral_tsum fun n => (hm n).aemeasurable
    _ = _ := by
        refine tsum_congr fun n => ?_
        simp_rw [eNorm_mul, mul_pow, mul_left_comm (ENNReal.ofReal _)]
        rw [lintegral_const_mul' _ _ (by simp), lintegral_Ioo_ofReal_two_mul_enorm_pow_sq]

/-- **The area integral of a power series.** If `g w = ∑ b n * w ^ n` on the unit disc and `g`
is measurable, then `∫_{𝔻} |g|² dA = π ∑ |b n|² / (n + 1)`. -/
theorem lintegral_ball_enorm_sq {g : ℂ → ℂ} (hg : Measurable g) {b : ℕ → ℂ}
    (hs : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n => b n * w ^ n) (g w)) :
    ∫⁻ w in ball (0 : ℂ) 1, ‖g w‖ₑ ^ 2 =
      ENNReal.ofReal π * ∑' n, ‖b n‖ₑ ^ 2 * ENNReal.ofReal (1 / (n + 1)) := by
  rw [← lintegral_diskMeasure_enorm_sq hg hs, diskMeasure, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top, one_mul]

end PWExtremals.LiteratureAreaAux
