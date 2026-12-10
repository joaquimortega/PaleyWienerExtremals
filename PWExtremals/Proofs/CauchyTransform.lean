/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.CauchyTransform

/-!
# Proofs for `CauchyTransform`

Proofs of the planned statements of `PWExtremals.CauchyTransform` (Section 3 of the paper,
tex lines 377–532): the derivative formula (3.3) `eq:Hder`, the growth bound (3.10)
`u:eq:H-growth` of Lemma 3.3, the Plemelj continuation of Cauchy integrals with holomorphic
density across a real segment, the continuation of `G_p` across non-zeros of `φ` with
`Im G_p(x + i0) = π x² |φ(x)|^p` (Lemma 3.3 and the proof of Lemma 3.4), and the absolute
convergence of the orthogonality integral (1.2) `eq:ortho1`.

The basic tool is `hasDerivAt_integral_div_sub`: a Cauchy-type integral
`z ↦ ∫ f(t) / (γ(t) - z) dμ(t)` is complex differentiable at every point at positive distance
from the "path" `γ`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

/-! ### Differentiation of Cauchy-type integrals -/

/-- Differentiation under the integral sign for Cauchy-type integrals: if `f` is integrable and
`γ(t)` stays at distance `≥ δ > 0` from `z₀`, then `z ↦ ∫ f(t) / (γ(t) - z) dμ(t)` has derivative
`∫ f(t) / (γ(t) - z₀)² dμ(t)` at `z₀`. -/
theorem hasDerivAt_integral_div_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f γ : X → ℂ} (hf : Integrable f μ) (hγ : AEStronglyMeasurable γ μ) {z₀ : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hdist : ∀ᵐ t ∂μ, δ ≤ ‖γ t - z₀‖) :
    HasDerivAt (fun z ↦ ∫ t, f t / (γ t - z) ∂μ) (∫ t, f t / (γ t - z₀) ^ 2 ∂μ) z₀ := by
  have key : ∀ t, δ ≤ ‖γ t - z₀‖ → ∀ z ∈ Metric.ball z₀ (δ / 2), δ / 2 ≤ ‖γ t - z‖ := by
    intro t ht z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have : ‖γ t - z₀‖ ≤ ‖γ t - z‖ + ‖z - z₀‖ := by
      calc ‖γ t - z₀‖ = ‖(γ t - z) + (z - z₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hmeas : ∀ z, AEStronglyMeasurable (fun t ↦ f t / (γ t - z)) μ := fun z ↦
    hf.aestronglyMeasurable.div₀ (hγ.sub aestronglyMeasurable_const)
  have hmeas' : AEStronglyMeasurable (fun t ↦ f t / (γ t - z₀) ^ 2) μ :=
    hf.aestronglyMeasurable.div₀ ((hγ.sub aestronglyMeasurable_const).pow 2)
  have hint : Integrable (fun t ↦ f t / (γ t - z₀)) μ := by
    refine (hf.norm.div_const δ).mono' (hmeas z₀) (hdist.mono fun t ht ↦ ?_)
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ ht
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun t ↦ ‖f t‖ / (δ / 2) ^ 2)
    (F := fun z t ↦ f t / (γ t - z)) (F' := fun z t ↦ f t / (γ t - z) ^ 2)
    (Metric.ball_mem_nhds z₀ hδ2) (Eventually.of_forall hmeas) hint hmeas'
    (hdist.mono fun t ht z hz ↦ ?_) (hf.norm.div_const _) (hdist.mono fun t ht z hz ↦ ?_)).2
  · rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hδ2 2)
      (pow_le_pow_left₀ hδ2.le (key t ht z hz) 2)
  · have hne : γ t - z ≠ 0 := norm_pos_iff.1 (hδ2.trans_le (key t ht z hz))
    have h1 : HasDerivAt (fun z ↦ γ t - z) (-1) z := (hasDerivAt_id z).const_sub (γ t)
    have h2 := (h1.inv hne).const_mul (f t)
    convert h2 using 1
    · ext z
      simp [div_eq_mul_inv]
    · field_simp

/-! ### Holomorphy and the derivative formula (3.3) -/

/-- The Cauchy transform `massCauchy p φ` of the density `|φ|^p` is holomorphic on `ℍ`, with
derivative `∫ |φ(x)|^p / (x - z)² dx`. -/
theorem hasDerivAt_massCauchy {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    HasDerivAt (massCauchy p φ) (∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2) z :=
  hasDerivAt_integral_div_sub hφ.2.ofReal continuous_ofReal.aestronglyMeasurable hz
    (ae_of_all _ fun x ↦ im_le_norm_ofReal_sub x z)

/-- Holomorphy of `G_p` on `ℍ` and the derivative formula (3.3) `eq:Hder`. -/
theorem hasDerivAt_cauchyG {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    CauchyDerivStatement p φ := by
  intro z hz
  have hz0 : z ≠ 0 := fun h ↦ by
    have : (0 : ℝ) < z.im := hz
    simp [h] at this
  set F' : ℂ := ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2
  have hF := hasDerivAt_massCauchy hφ.1.1 hz
  have hG : HasDerivAt (fun ζ ↦ (extremalValue p : ℂ) * ζ + ζ ^ 2 * massCauchy p φ ζ)
      ((extremalValue p : ℂ) * 1 + ((2 : ℕ) * z ^ (2 - 1) * massCauchy p φ z + z ^ 2 * F')) z :=
    ((hasDerivAt_id z).const_mul _).add ((hasDerivAt_pow 2 z).mul hF)
  have heq : cauchyG p φ =ᶠ[𝓝 z]
      fun ζ ↦ (extremalValue p : ℂ) * ζ + ζ ^ 2 * massCauchy p φ ζ :=
    Filter.eventually_of_mem (isOpen_upperHalfPlane.mem_nhds hz)
      fun ζ hζ ↦ cauchyG_eq_mass_add hφ hζ
  refine (hG.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [cauchyG_eq_mass_add hφ hz]
  field_simp
  push_cast
  ring

/-! ### The growth bound (3.10) -/

/-- Pointwise bound behind Lemma 3.3: for `Im z ≥ ε > 0`, real `x` and `w ≥ 0`,
`w / |x - z| ≤ (2/|z|) w + (1/ε) 1_{|x| > |z|/2} w`. -/
theorem norm_div_ofReal_sub_le_growth {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : ε ≤ z.im) (x : ℝ)
    {w : ℝ} (hw : 0 ≤ w) :
    ‖(w : ℂ) / ((x : ℂ) - z)‖ ≤
      2 / ‖z‖ * w + 1 / ε * {x : ℝ | ‖z‖ / 2 < |x|}.indicator (fun _ ↦ w) x := by
  have hzim : 0 < z.im := hε.trans_le hz
  have hz0 : 0 < ‖z‖ := hzim.trans_le (abs_im_le_norm z |>.trans' (le_abs_self _))
  have hxz : 0 < ‖(x : ℂ) - z‖ := hzim.trans_le (im_le_norm_ofReal_sub x z)
  rw [norm_div, norm_real, Real.norm_of_nonneg hw]
  by_cases hA : ‖z‖ / 2 ≤ ‖(x : ℂ) - z‖
  · have h1 : w / ‖(x : ℂ) - z‖ ≤ 2 / ‖z‖ * w := by
      rw [div_le_iff₀ hxz]
      calc w = 2 / ‖z‖ * w * (‖z‖ / 2) := by field_simp
        _ ≤ 2 / ‖z‖ * w * ‖(x : ℂ) - z‖ := by gcongr
    have h2 : 0 ≤ 1 / ε * {x : ℝ | ‖z‖ / 2 < |x|}.indicator (fun _ ↦ w) x :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ hw) _)
    linarith
  · push Not at hA
    have hx : ‖z‖ / 2 < |x| := by
      have h := norm_sub_norm_le z ((z : ℂ) - x)
      have hxx : ‖(x : ℂ)‖ = |x| := norm_real x
      rw [sub_sub_cancel, hxx, norm_sub_rev] at h
      linarith
    rw [Set.indicator_of_mem (show x ∈ {x : ℝ | ‖z‖ / 2 < |x|} from hx)]
    have h1 : w / ‖(x : ℂ) - z‖ ≤ 1 / ε * w := by
      rw [div_le_iff₀ hxz]
      calc w = 1 / ε * w * ε := by field_simp
        _ ≤ 1 / ε * w * ‖(x : ℂ) - z‖ := by
          gcongr
          exact hz.trans (im_le_norm_ofReal_sub x z)
    have h2 : 0 ≤ 2 / ‖z‖ * w := by positivity
    linarith

/-- Lemma 3.3, growth bound with the explicit constant `3 𝓜_p + 2C/ε`. -/
theorem cauchyGrowthExplicit {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    CauchyGrowthExplicitStatement p φ := by
  intro C hC ε hε z hz
  have hzH : z ∈ upperHalfPlane := hε.trans_le hz
  set w : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hw : Integrable w := hφ.1.1.2
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hM : ∫ x, w x = extremalValue p := hφ.lpMass_eq
  have hM0 : 0 ≤ extremalValue p := hM ▸ integral_nonneg hw0
  have hC0 : 0 ≤ C := by
    have h := hC 0 le_rfl
    simp only [add_zero, div_one] at h
    exact (setIntegral_nonneg_of_ae (ae_of_all _ fun x ↦ hw0 x)).trans h
  have hzim : 0 < z.im := hzH
  have hz0 : 0 < ‖z‖ := hzim.trans_le (abs_im_le_norm z |>.trans' (le_abs_self _))
  set S : Set ℝ := {x : ℝ | ‖z‖ / 2 < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  have hSint : ∫ x in S, w x ≤ C / (1 + ‖z‖ / 2) := hC _ (by positivity)
  have hbound : Integrable fun x ↦ 2 / ‖z‖ * w x + 1 / ε * S.indicator w x :=
    (hw.const_mul _).add ((hw.indicator hS).const_mul _)
  have hF : ‖massCauchy p φ z‖ ≤ 2 / ‖z‖ * extremalValue p + 1 / ε * (C / (1 + ‖z‖ / 2)) := by
    calc ‖massCauchy p φ z‖
        ≤ ∫ x : ℝ, ‖((w x : ℝ) : ℂ) / ((x : ℂ) - z)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (2 / ‖z‖ * w x + 1 / ε * S.indicator w x) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ norm_nonneg _) hbound
            (ae_of_all _ fun x ↦ ?_)
          exact norm_div_ofReal_sub_le_growth hε hz x (hw0 x)
      _ = 2 / ‖z‖ * extremalValue p + 1 / ε * ∫ x in S, w x := by
          rw [integral_add (hw.const_mul _) ((hw.indicator hS).const_mul _), integral_const_mul,
            integral_const_mul, integral_indicator hS, hM]
      _ ≤ 2 / ‖z‖ * extremalValue p + 1 / ε * (C / (1 + ‖z‖ / 2)) := by gcongr
  have hkey : ‖z‖ ^ 2 * (1 / ε * (C / (1 + ‖z‖ / 2))) ≤ 2 * C / ε * ‖z‖ := by
    have h1 : 0 < 1 + ‖z‖ / 2 := by positivity
    rw [show ‖z‖ ^ 2 * (1 / ε * (C / (1 + ‖z‖ / 2))) = C / ε * (‖z‖ ^ 2 / (1 + ‖z‖ / 2)) by
      field_simp]
    rw [show 2 * C / ε * ‖z‖ = C / ε * (2 * ‖z‖) by ring]
    gcongr
    rw [div_le_iff₀ h1]
    nlinarith
  rw [cauchyG_eq_mass_add hφ hzH]
  calc ‖(extremalValue p : ℂ) * z + z ^ 2 * massCauchy p φ z‖
      ≤ extremalValue p * ‖z‖ + ‖z‖ ^ 2 * ‖massCauchy p φ z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hM0]
    _ ≤ extremalValue p * ‖z‖ + ‖z‖ ^ 2 *
        (2 / ‖z‖ * extremalValue p + 1 / ε * (C / (1 + ‖z‖ / 2))) := by gcongr
    _ = 3 * extremalValue p * ‖z‖ + ‖z‖ ^ 2 * (1 / ε * (C / (1 + ‖z‖ / 2))) := by
        field_simp
        ring
    _ ≤ 3 * extremalValue p * ‖z‖ + 2 * C / ε * ‖z‖ := by gcongr
    _ = (3 * extremalValue p + 2 * C / ε) * ‖z‖ := by ring

/-- Lemma 3.3, growth bound (3.10) `u:eq:H-growth`, from the tail bound of Lemma 2.1. -/
theorem cauchyGrowth {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) (hT : TailBound p φ) :
    CauchyGrowthStatement p φ := by
  obtain ⟨C, hC⟩ := hT
  exact fun ε hε ↦ ⟨_, cauchyGrowthExplicit hφ C hC ε hε⟩

/-! ### Absolute convergence of the orthogonality integral (1.2) -/

/-- `|x - t|^r` is integrable on `[t - 1, t + 1]` for `r > -1`. -/
theorem integrableOn_abs_sub_rpow {r : ℝ} (hr : -1 < r) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |x - t| ^ r) (Icc (t - 1) (t + 1)) := by
  have h0 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr
  have hR : IntegrableOn (fun x : ℝ ↦ |x - t| ^ r) (Icc t (t + 1)) := by
    have h1 := h0.comp_sub_right t
    rw [zero_add, add_comm 1 t,
      intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h1
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    simp only
    rw [abs_of_nonneg (by linarith [hx.1])]
  have hL : IntegrableOn (fun x : ℝ ↦ |x - t| ^ r) (Icc (t - 1) t) := by
    have h1 := (h0.comp_sub_left t).symm
    rw [sub_zero, intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h1
    refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
    simp only
    rw [abs_of_nonpos (by linarith [hx.2]), neg_sub]
  have := hL.union hR
  rwa [Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this

/-- The orthogonality integral (1.2) converges absolutely at every real zero `t`: near `t`,
`|x |φ(x)|^p / (x - t)| ≤ (|t| + 1) K^p |x - t|^{p - 1}` with `K = max |dslope φ t|`, and off
`[t - 1, t + 1]`, `|x / (x - t)| ≤ 1 + |t|`. -/
theorem orthogonalityIntegrable {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : φ ∈ PW p) :
    OrthogonalityIntegrableStatement p φ := by
  intro t ht
  set w : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hw : Integrable w := hφ.2
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hwm : Measurable w :=
    ((hφ.1.1.continuous.comp continuous_ofReal).norm.measurable.pow_const p)
  set d : ℂ → ℂ := dslope φ (t : ℂ)
  have hd : Continuous d :=
    (differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2
      hφ.1.1.differentiableOn)).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hd.comp continuous_ofReal).continuousOn (s := Icc (t - 1) (t + 1)))
  have hφx : ∀ x : ℝ, ‖φ x‖ = |x - t| * ‖d x‖ := by
    intro x
    have h := sub_smul_dslope φ (t : ℂ) (x : ℂ)
    rw [ht, sub_zero, smul_eq_mul] at h
    rw [← h, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]
  set g : ℝ → ℝ := fun x ↦ (1 + |t|) * w x +
    (Icc (t - 1) (t + 1)).indicator (fun x ↦ (|t| + 1) * (K ^ p * |x - t| ^ (p - 1))) x
  have hg : Integrable g :=
    (hw.const_mul _).add (IntegrableOn.integrable_indicator
      (((integrableOn_abs_sub_rpow (by linarith) t).const_mul (K ^ p)).const_mul (|t| + 1))
      measurableSet_Icc)
  refine hg.mono' ((measurable_id.mul hwm).div (measurable_id.sub_const t)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t ⟨by linarith, by linarith⟩)
  have hfirst : 0 ≤ (1 + |t|) * w x := mul_nonneg (by positivity) (hw0 x)
  by_cases hx : x ∈ Icc (t - 1) (t + 1)
  · simp only [g, Set.indicator_of_mem hx]
    by_cases hxt : x = t
    · subst hxt
      simp only [sub_self, div_zero, norm_zero]
      positivity
    have hne : |x - t| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hxt)
    have hxabs : |x| ≤ |t| + 1 := by
      have h1 : |x - t| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc |x| = |t + (x - t)| := by ring_nf
        _ ≤ |t| + |x - t| := abs_add_le _ _
        _ ≤ |t| + 1 := by linarith
    have hdK : ‖d x‖ ^ p ≤ K ^ p := Real.rpow_le_rpow (norm_nonneg _) (hK x hx) hp.le
    calc ‖id x * w x / (x - t)‖ = |x| * (‖d x‖ ^ p * |x - t| ^ (p - 1)) := by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw0 x)]
          simp only [w, id, hφx]
          rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Real.rpow_sub_one hne]
          field_simp
      _ ≤ (|t| + 1) * (K ^ p * |x - t| ^ (p - 1)) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hfirst
  · simp only [g, Set.indicator_of_notMem hx, add_zero]
    have hxt : 1 < |x - t| := by
      by_contra hcon
      push Not at hcon
      exact hx ⟨by linarith [(abs_le.1 hcon).1], by linarith [(abs_le.1 hcon).2]⟩
    have hpos : 0 < |x - t| := by linarith
    have hxabs : |x| ≤ (1 + |t|) * |x - t| := by
      calc |x| = |(x - t) + t| := by ring_nf
        _ ≤ |x - t| + |t| := abs_add_le _ _
        _ ≤ (1 + |t|) * |x - t| := by nlinarith [abs_nonneg t]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw0 x), div_le_iff₀ hpos]
    calc |id x| * w x ≤ (1 + |t|) * |x - t| * w x := mul_le_mul_of_nonneg_right hxabs (hw0 x)
      _ = (1 + |t|) * w x * |x - t| := by ring

/-! ### Cauchy integrals along a segment: the Plemelj continuation -/

/-- A Cauchy-type interval integral `z ↦ ∫_u^v f(t) / (γ(t) - z) dt` with continuous data is
complex differentiable at every point at positive distance from the path `γ([u, v])`. -/
theorem differentiableAt_intervalIntegral_div_sub {u v : ℝ} (huv : u ≤ v) {f γ : ℝ → ℂ}
    (hf : ContinuousOn f (Icc u v)) (hγ : Continuous γ) {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ t ∈ Icc u v, δ ≤ ‖γ t - z₀‖) :
    DifferentiableAt ℂ (fun z ↦ ∫ t in u..v, f t / (γ t - z)) z₀ := by
  have heq : (fun z ↦ ∫ t in u..v, f t / (γ t - z)) =
      fun z ↦ ∫ t in Ioc u v, f t / (γ t - z) :=
    funext fun z ↦ intervalIntegral.integral_of_le huv
  rw [heq]
  exact (hasDerivAt_integral_div_sub (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hγ.aestronglyMeasurable hδ ((ae_restrict_iff' measurableSet_Ioc).2
      (ae_of_all _ fun t ht ↦ hdist t (Ioc_subset_Icc_self ht)))).differentiableAt

/-- The integral of `f` along the three lower sides of the rectangle `[α, β] × [-h, 0]`, from
`α` down to `α - ih`, across to `β - ih` and up to `β`. -/
def lowerContour (f : ℂ → ℂ) (α β h : ℝ) : ℂ :=
  (∫ x : ℝ in α..β, f (x + ((-h : ℝ) : ℂ) * I)) + I * (∫ y : ℝ in (-h)..0, f (β + y * I)) -
    I * ∫ y : ℝ in (-h)..0, f (α + y * I)

/-- Cauchy's theorem on the rectangle `[α, β] × [-h, 0]`: for `f` holomorphic on the closed
rectangle, the integral along the three lower sides equals the integral along `[α, β]`. -/
theorem lowerContour_eq_integral {f : ℂ → ℂ} {α β h : ℝ} (hαβ : α ≤ β) (hh : 0 ≤ h)
    (hf : DifferentiableOn ℂ f (Icc α β ×ℂ Icc (-h) 0)) :
    lowerContour f α β h = ∫ x : ℝ in α..β, f x := by
  have H : DifferentiableOn ℂ f (uIcc α β ×ℂ uIcc (-h) 0) := by
    rwa [uIcc_of_le hαβ, uIcc_of_le (by linarith)]
  have h0 := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨α, -h⟩ ⟨β, 0⟩ H
  change (((∫ x : ℝ in α..β, f (x + ((-h : ℝ) : ℂ) * I)) -
      ∫ x : ℝ in α..β, f (x + ((0 : ℝ) : ℂ) * I)) +
      I • ∫ y : ℝ in (-h)..0, f (β + y * I)) - I • ∫ y : ℝ in (-h)..0, f (α + y * I) = 0 at h0
  simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h0
  unfold lowerContour
  linear_combination h0

/-- The Cauchy integral along the lower sides is holomorphic inside the open rectangle. -/
theorem differentiableAt_lowerContour {a : ℂ → ℂ} {α β h : ℝ} (hαβ : α ≤ β) (hh : 0 ≤ h)
    (ha : ContinuousOn a (Icc α β ×ℂ Icc (-h) h)) {z : ℂ} (hz : z ∈ Ioo α β ×ℂ Ioo (-h) h) :
    DifferentiableAt ℂ (fun z ↦ lowerContour (fun ζ ↦ a ζ / (ζ - z)) α β h) z := by
  rw [mem_reProdIm] at hz
  obtain ⟨⟨hzα, hzβ⟩, ⟨hzh, -⟩⟩ := hz
  have hb : ∀ t ∈ Icc α β, (t : ℂ) + ((-h : ℝ) : ℂ) * I ∈ Icc α β ×ℂ Icc (-h) h := by
    intro t ht
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, zero_add, mul_im, add_zero]
    exact ⟨by simpa using ht, ⟨le_rfl, by linarith⟩⟩
  have hs : ∀ c ∈ Icc α β, ∀ y ∈ Icc (-h) 0, (c : ℂ) + (y : ℂ) * I ∈ Icc α β ×ℂ Icc (-h) h := by
    intro c hc y hy
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, zero_add, mul_im, add_zero]
    exact ⟨by simpa using hc, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hαI : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβI : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have h1 : DifferentiableAt ℂ (fun z ↦ ∫ x : ℝ in α..β,
      a (x + ((-h : ℝ) : ℂ) * I) / ((x + ((-h : ℝ) : ℂ) * I) - z)) z := by
    refine differentiableAt_intervalIntegral_div_sub hαβ
      (ha.comp (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + ((-h : ℝ) : ℂ) * I).continuousOn
        hb) (by fun_prop) (δ := z.im + h) (by linarith) fun t _ ↦ ?_
    refine le_trans ?_ (abs_im_le_norm _)
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    rw [abs_of_neg (by linarith)]
    linarith
  have h2 : ∀ c ∈ Icc α β, 0 < |c - z.re| → DifferentiableAt ℂ (fun z ↦ ∫ y : ℝ in (-h)..0,
      a (c + y * I) / ((c + y * I) - z)) z := by
    intro c hc hcz
    refine differentiableAt_intervalIntegral_div_sub (by linarith)
      (ha.comp (by fun_prop : Continuous fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I).continuousOn
        (fun y hy ↦ hs c hc y hy)) (by fun_prop) hcz fun y _ ↦ ?_
    refine le_trans ?_ (abs_re_le_norm _)
    simp
  have h2β := h2 β hβI (abs_pos.2 (by linarith))
  have h2α := h2 α hαI (abs_pos.2 (by linarith))
  unfold lowerContour
  exact (h1.add (h2β.const_mul I)).sub (h2α.const_mul I)

/-- Along a path avoiding `x₀`, `a(ζ)/(ζ - x₀) = dslope a x₀ ζ + a(x₀)/(ζ - x₀)` splits the
Cauchy integral into a regular part and a multiple of `∫ dζ/(ζ - x₀)`. -/
theorem intervalIntegral_div_sub_split {a : ℂ → ℂ} {x₀ : ℂ} {γ : ℝ → ℂ} {u v : ℝ}
    (hd : ContinuousOn (fun t ↦ dslope a x₀ (γ t)) (uIcc u v))
    (hk : ContinuousOn (fun t ↦ (γ t - x₀)⁻¹) (uIcc u v)) (hne : ∀ t ∈ uIcc u v, γ t ≠ x₀) :
    ∫ t in u..v, a (γ t) / (γ t - x₀) =
      (∫ t in u..v, dslope a x₀ (γ t)) + a x₀ * ∫ t in u..v, (γ t - x₀)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hd.intervalIntegrable (hk.intervalIntegrable.const_mul _)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [dslope_of_ne _ (hne t ht), slope_def_field]
  have : γ t - x₀ ≠ 0 := sub_ne_zero.2 (hne t ht)
  field_simp
  ring

/-- Fundamental theorem of calculus along an affine path `γ` with `γ' = c`: if `L' = k` on the
path, then `(∫_u^v k(γ(t)) dt) c = L(γ(v)) - L(γ(u))`. -/
theorem intervalIntegral_comp_mul_eq_sub {L k : ℂ → ℂ} {γ : ℝ → ℂ} {c : ℂ} {u v : ℝ}
    (hγ : ∀ t, HasDerivAt γ c t) (hL : ∀ t ∈ uIcc u v, HasDerivAt L (k (γ t)) (γ t))
    (hk : ContinuousOn (fun t ↦ k (γ t)) (uIcc u v)) :
    (∫ t in u..v, k (γ t)) * c = L (γ v) - L (γ u) := by
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hL t ht).comp t (hγ t))
    (hk.mul continuousOn_const).intervalIntegrable

/-- The branch `ζ ↦ log(i (ζ - x₀))` is a primitive of `1/(ζ - x₀)` wherever `i (ζ - x₀)` lies in
the slit plane (in particular on the closed lower half-plane minus `x₀`). -/
theorem hasDerivAt_log_I_mul_sub {x₀ ζ : ℂ} (hζ : I * (ζ - x₀) ∈ slitPlane) :
    HasDerivAt (fun ζ ↦ log (I * (ζ - x₀))) (ζ - x₀)⁻¹ ζ := by
  have h0 : ζ - x₀ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hζ
    exact slitPlane_ne_zero hζ rfl
  have := (((hasDerivAt_id ζ).sub_const x₀).const_mul I).clog hζ
  simp only [id] at this
  convert this using 1
  field_simp

/-- The imaginary part of the lower-contour Cauchy integral at a real point `x₀ ∈ (α, β)`, for a
density `a` holomorphic on the closed rectangle and real on `[α, β]`, is `π a(x₀)`
(the Plemelj–Sokhotski jump, computed exactly). -/
theorem im_lowerContour_ofReal {a : ℂ → ℂ} {α β h x₀ : ℝ} (hh : 0 < h) (hx₀ : x₀ ∈ Ioo α β)
    (ha : DifferentiableOn ℂ a (Icc α β ×ℂ Icc (-h) h))
    (hreal : ∀ x : ℝ, x ∈ Icc α β → (a x).im = 0) :
    (lowerContour (fun ζ ↦ a ζ / (ζ - x₀)) α β h).im = Real.pi * (a x₀).re := by
  set R : Set ℂ := Icc α β ×ℂ Icc (-h) h
  have hαβ : α < β := hx₀.1.trans hx₀.2
  have hRn : R ∈ 𝓝 (x₀ : ℂ) := by
    refine mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo :
      IsOpen (Ioo α β ×ℂ Ioo (-h) h)).mem_nhds ?_) fun z hz ↦ ?_
    · rw [mem_reProdIm]
      simp only [ofReal_re, ofReal_im]
      exact ⟨hx₀, ⟨by linarith, hh⟩⟩
    · rw [mem_reProdIm] at hz ⊢
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  set d : ℂ → ℂ := dslope a (x₀ : ℂ)
  have hdR : DifferentiableOn ℂ d R := (differentiableOn_dslope hRn).2 ha
  have hdc : ContinuousOn d R := hdR.continuousOn
  -- the three sides lie in `R` and avoid `x₀`
  have hb : ∀ t ∈ uIcc α β, (t : ℂ) + ((-h : ℝ) : ℂ) * I ∈ R := by
    intro t ht
    rw [uIcc_of_le hαβ.le] at ht
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, zero_add, mul_im, add_zero]
    exact ⟨by simpa using ht, ⟨le_rfl, by linarith⟩⟩
  have hs : ∀ c ∈ Icc α β, ∀ y ∈ uIcc (-h) 0, (c : ℂ) + (y : ℂ) * I ∈ R := by
    intro c hc y hy
    rw [uIcc_of_le (by linarith)] at hy
    rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_im, zero_add, mul_im, add_zero]
    exact ⟨by simpa using hc, ⟨hy.1, by linarith [hy.2]⟩⟩
  have hαI : α ∈ Icc α β := ⟨le_rfl, hαβ.le⟩
  have hβI : β ∈ Icc α β := ⟨hαβ.le, le_rfl⟩
  have hbne : ∀ t : ℝ, (t : ℂ) + ((-h : ℝ) : ℂ) * I ≠ x₀ := by
    intro t ht
    have := congrArg Complex.im ht
    simp at this
    linarith
  have hsne : ∀ c : ℝ, c ≠ x₀ → ∀ y : ℝ, (c : ℂ) + (y : ℂ) * I ≠ x₀ := by
    intro c hc y hcy
    have := congrArg Complex.re hcy
    exact hc (by simpa using this)
  have hβx : β ≠ x₀ := (hx₀.2).ne'
  have hαx : α ≠ x₀ := (hx₀.1).ne
  -- continuity of the pieces along the sides
  have cb : Continuous fun t : ℝ ↦ (t : ℂ) + ((-h : ℝ) : ℂ) * I := by fun_prop
  have cs : ∀ c : ℝ, Continuous fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I := fun c ↦ by fun_prop
  have hdb : ContinuousOn (fun t : ℝ ↦ d ((t : ℂ) + ((-h : ℝ) : ℂ) * I)) (uIcc α β) :=
    hdc.comp cb.continuousOn hb
  have hds : ∀ c ∈ Icc α β,
      ContinuousOn (fun y : ℝ ↦ d ((c : ℂ) + (y : ℂ) * I)) (uIcc (-h) 0) :=
    fun c hc ↦ hdc.comp (cs c).continuousOn (hs c hc)
  have hkb : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) + ((-h : ℝ) : ℂ) * I - x₀)⁻¹) (uIcc α β) :=
    ((cb.sub continuous_const).continuousOn).inv₀ fun t _ ↦ sub_ne_zero.2 (hbne t)
  have hks : ∀ c : ℝ, c ≠ x₀ →
      ContinuousOn (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * I - x₀)⁻¹) (uIcc (-h) 0) :=
    fun c hc ↦ (((cs c).sub continuous_const).continuousOn).inv₀
      fun y _ ↦ sub_ne_zero.2 (hsne c hc y)
  -- Step 1: splitting off the singular part
  have hsplit : lowerContour (fun ζ ↦ a ζ / (ζ - x₀)) α β h =
      lowerContour d α β h + a x₀ * lowerContour (fun ζ ↦ (ζ - x₀)⁻¹) α β h := by
    simp only [lowerContour]
    rw [intervalIntegral_div_sub_split hdb hkb fun t _ ↦ hbne t,
      intervalIntegral_div_sub_split (hds β hβI) (hks β hβx) fun y _ ↦ hsne β hβx y,
      intervalIntegral_div_sub_split (hds α hαI) (hks α hαx) fun y _ ↦ hsne α hαx y]
    ring
  -- Step 2: the regular part, by Cauchy's theorem
  have hrect : lowerContour d α β h = ∫ x : ℝ in α..β, d x := by
    refine lowerContour_eq_integral hαβ.le hh.le (hdR.mono fun z hz ↦ ?_)
    rw [mem_reProdIm] at hz ⊢
    exact ⟨hz.1, ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  -- Step 3: the singular part, by the primitive `log (i (ζ - x₀))`
  set L : ℂ → ℂ := fun ζ ↦ log (I * (ζ - x₀))
  have hLb : ∀ t ∈ uIcc α β, HasDerivAt L
      ((fun ζ ↦ (ζ - (x₀ : ℂ))⁻¹) ((t : ℂ) + ((-h : ℝ) : ℂ) * I))
      ((t : ℂ) + ((-h : ℝ) : ℂ) * I) := by
    intro t _
    refine hasDerivAt_log_I_mul_sub (mem_slitPlane_iff.2 (Or.inl ?_))
    simp [hh]
  have hLs : ∀ c : ℝ, c ≠ x₀ → ∀ y ∈ uIcc (-h) 0, HasDerivAt L
      ((fun ζ ↦ (ζ - (x₀ : ℂ))⁻¹) ((c : ℂ) + (y : ℂ) * I)) ((c : ℂ) + (y : ℂ) * I) := by
    intro c hc y _
    refine hasDerivAt_log_I_mul_sub (mem_slitPlane_iff.2 (Or.inr ?_))
    simp [sub_ne_zero.2 hc]
  have hγb : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) + ((-h : ℝ) : ℂ) * I) 1 t := fun t ↦ by
    simpa using ((hasDerivAt_id t).ofReal_comp).add_const (((-h : ℝ) : ℂ) * I)
  have hγs : ∀ c t : ℝ, HasDerivAt (fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I) I t := fun c t ↦ by
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).const_add (c : ℂ)
  have hsing : lowerContour (fun ζ ↦ (ζ - x₀)⁻¹) α β h = L β - L α := by
    have h1 := intervalIntegral_comp_mul_eq_sub (k := fun ζ ↦ (ζ - (x₀ : ℂ))⁻¹) hγb hLb hkb
    have h2 := intervalIntegral_comp_mul_eq_sub (k := fun ζ ↦ (ζ - (x₀ : ℂ))⁻¹) (hγs β)
      (hLs β hβx) (hks β hβx)
    have h3 := intervalIntegral_comp_mul_eq_sub (k := fun ζ ↦ (ζ - (x₀ : ℂ))⁻¹) (hγs α)
      (hLs α hαx) (hks α hαx)
    simp only [ofReal_zero, zero_mul, add_zero, mul_one] at h1 h2 h3
    simp only [lowerContour]
    linear_combination h1 + h2 - h3
  -- Step 4: imaginary parts
  have hdim : (∫ x : ℝ in α..β, d x).im = 0 := by
    have hcomm := (imCLM.intervalIntegral_comp_comm
      ((hdc.comp continuous_ofReal.continuousOn fun x hx ↦ ?_).intervalIntegrable
        (μ := volume) (a := α) (b := β)))
    · simp only [imCLM_apply, Function.comp_apply] at hcomm
      rw [← hcomm]
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ x₀ := by
        rw [ae_iff]
        simp
      rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_]
      · simp
      refine hae.mono fun x hx hxI ↦ ?_
      have hxI' : x ∈ Icc α β := by
        rw [uIoc_of_le hαβ.le] at hxI
        exact Ioc_subset_Icc_self hxI
      have hax : a x = ((a x).re : ℂ) := Complex.ext rfl (by simpa using hreal x hxI')
      have hax₀ : a x₀ = ((a x₀).re : ℂ) :=
        Complex.ext rfl (by simpa using hreal x₀ (Ioo_subset_Icc_self hx₀))
      simp only [d]
      rw [dslope_of_ne _ (by exact_mod_cast hx), slope_def_field, hax, hax₀]
      rw [← ofReal_sub, ← ofReal_sub, ← ofReal_div, ofReal_im]
    · rw [uIcc_of_le hαβ.le] at hx
      have := hb x (by rwa [uIcc_of_le hαβ.le])
      rw [mem_reProdIm] at this ⊢
      simp only [ofReal_re, ofReal_im]
      exact ⟨hx, ⟨by linarith, hh.le⟩⟩
  have hax₀ : (a x₀).im = 0 := hreal x₀ (Ioo_subset_Icc_self hx₀)
  have hLim : (L β - L α).im = Real.pi := by
    simp only [L, sub_im, log_im]
    have e1 : I * ((β : ℂ) - x₀) = ((β - x₀ : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : I * ((α : ℂ) - x₀) = ((x₀ - α : ℝ) : ℂ) * (-I) := by push_cast; ring
    rw [e1, e2, arg_real_mul _ (by linarith [hx₀.2]), arg_real_mul _ (by linarith [hx₀.1]),
      arg_I, arg_neg_I]
    ring
  rw [hsplit, hrect, hsing, add_im, hdim, mul_im, hLim, hax₀]
  ring

/-- The abstract Plemelj–Sokhotski continuation of a Cauchy integral with holomorphic density
across a real segment. The continuation is the Cauchy integral along the three lower sides of
`[α, β] × [-h, 0]`. -/
theorem segmentContinuation : SegmentContinuationStatement := by
  intro a α β h hαβ hh ha
  refine ⟨fun z ↦ lowerContour (fun ζ ↦ a ζ / (ζ - z)) α β h, fun z hz ↦
    (differentiableAt_lowerContour hαβ.le hh.le ha.continuousOn hz).differentiableWithinAt,
    fun z _ hzim ↦ ?_, fun hreal x hx ↦ im_lowerContour_ofReal hh hx ha hreal⟩
  refine lowerContour_eq_integral hαβ.le hh.le (DifferentiableOn.div (ha.mono fun ζ hζ ↦ ?_)
    (differentiableOn_id.sub_const z) fun ζ hζ ↦ ?_)
  · rw [mem_reProdIm] at hζ ⊢
    exact ⟨hζ.1, ⟨hζ.2.1, by linarith [hζ.2.2]⟩⟩
  · intro h0
    have := congrArg Complex.im h0
    rw [mem_reProdIm] at hζ
    simp only [sub_im, zero_im] at this
    linarith [hζ.2.2]

/-! ### Continuation of `G_p` across the real axis -/

/-- Local continuation of `massCauchy p φ` across a real point `x₀` with `φ(x₀) ≠ 0`, for `φ`
real on `ℝ`: there is a holomorphic `F` on a disc around `x₀` that agrees with `massCauchy p φ` on
its upper half and has `Im F(x) = π |φ(x)|^p` at real points. Near `x₀` the density is
`|φ|^p = exp((p/2) log φ²)`, holomorphic on a small square, and `segmentContinuation` applies;
the rest of the line contributes a function holomorphic near `x₀` and real on `ℝ`. -/
theorem exists_massCauchy_continuation {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p)
    (hreal : ∀ x : ℝ, (φ x).im = 0) {x₀ : ℝ} (hx₀ : φ x₀ ≠ 0) :
    ∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) r) ∧
      EqOn F (massCauchy p φ) (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) ∧
      ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r → (F x).im = Real.pi * ‖φ x‖ ^ p := by
  set w : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hw : Integrable w := hφ.2
  have hφc : Continuous φ := hφ.1.1.continuous
  -- a disc around `x₀` on which `Re φ² > 0`
  have hpos0 : 0 < (φ x₀ ^ 2).re := by
    have hφx₀ : φ x₀ = ((φ x₀).re : ℂ) := Complex.ext rfl (by simpa using hreal x₀)
    have hne : (φ x₀).re ≠ 0 := fun h ↦ hx₀ (by rw [hφx₀, h, ofReal_zero])
    rw [hφx₀, ← ofReal_pow, ofReal_re]
    positivity
  have hopen : IsOpen {ζ : ℂ | 0 < (φ ζ ^ 2).re} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (x₀ : ℂ) hpos0
  set ρ : ℝ := ε / 3 with hρε
  have hρ : 0 < ρ := by positivity
  set α : ℝ := x₀ - ρ
  set β : ℝ := x₀ + ρ
  have hQ : ∀ ζ ∈ Icc α β ×ℂ Icc (-ρ) ρ, 0 < (φ ζ ^ 2).re := by
    intro ζ hζ
    rw [mem_reProdIm] at hζ
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : |(ζ - x₀).re| ≤ ρ := by
      rw [sub_re, ofReal_re, abs_le]
      exact ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩
    have h2 : |(ζ - x₀).im| ≤ ρ := by
      rw [sub_im, ofReal_im, sub_zero, abs_le]
      exact ⟨hζ.2.1, hζ.2.2⟩
    calc ‖ζ - x₀‖ ≤ |(ζ - x₀).re| + |(ζ - x₀).im| := norm_le_abs_re_add_abs_im _
      _ ≤ ρ + ρ := add_le_add h1 h2
      _ < ε := by rw [hρε]; linarith
  -- the holomorphic density near `x₀`
  set b : ℂ → ℂ := fun ζ ↦ exp (((p / 2 : ℝ) : ℂ) * log (φ ζ ^ 2))
  have hbd : DifferentiableOn ℂ b (Icc α β ×ℂ Icc (-ρ) ρ) := by
    intro ζ hζ
    have hs : φ ζ ^ 2 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (hQ ζ hζ))
    exact ((((hφ.1.1 ζ).pow 2).clog hs).const_mul _).cexp.differentiableWithinAt
  have hbx : ∀ x : ℝ, x ∈ Icc α β → b x = ((w x : ℝ) : ℂ) := by
    intro x hx
    have hxQ : (x : ℂ) ∈ Icc α β ×ℂ Icc (-ρ) ρ := by
      rw [mem_reProdIm, ofReal_re, ofReal_im]
      exact ⟨hx, ⟨by linarith, hρ.le⟩⟩
    have hpos := hQ _ hxQ
    set r := (φ x).re
    have hφx : φ x = (r : ℂ) := Complex.ext rfl (by simpa using hreal x)
    have hr : r ≠ 0 := fun h0 ↦ by
      rw [hφx, h0, ofReal_zero] at hpos
      simp at hpos
    simp only [b, w]
    rw [hφx, norm_real, Real.norm_eq_abs, ← ofReal_pow, ← ofReal_log (sq_nonneg r),
      ← ofReal_mul, ← ofReal_exp, Real.rpow_def_of_pos (abs_pos.2 hr), Real.log_abs,
      Real.log_pow]
    congr 2
    push_cast
    ring
  obtain ⟨g₀, hg₀d, hg₀eq, hg₀im⟩ := segmentContinuation b α β ρ (by linarith) hρ hbd
  -- the contribution of the rest of the line
  set S : Set ℝ := (Ioc α β)ᶜ
  set E : ℂ → ℂ := fun z ↦ ∫ x in S, ((w x : ℝ) : ℂ) / ((x : ℂ) - z)
  have hU : ∀ z ∈ Metric.ball (x₀ : ℂ) (ρ / 2), z ∈ Ioo α β ×ℂ Ioo (-ρ) ρ := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1' : |z.re - x₀| ≤ ‖z - x₀‖ := by simpa using abs_re_le_norm (z - x₀)
    have h2' : |z.im| ≤ ‖z - x₀‖ := by simpa using abs_im_le_norm (z - x₀)
    have h1 := h1'.trans_lt hz
    have h2 := h2'.trans_lt hz
    rw [mem_reProdIm]
    rw [abs_lt] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hUopen : IsOpen (Ioo α β ×ℂ Ioo (-ρ) ρ) := isOpen_Ioo.reProdIm isOpen_Ioo
  refine ⟨ρ / 2, by positivity, fun z ↦ g₀ z + E z, fun z hz ↦ ?_, fun z hz ↦ ?_,
    fun x hx ↦ ?_⟩
  · have hg : DifferentiableAt ℂ g₀ z := hg₀d.differentiableAt (hUopen.mem_nhds (hU z hz))
    have hz' : ‖z - x₀‖ < ρ / 2 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hE : DifferentiableAt ℂ E z := by
      refine (hasDerivAt_integral_div_sub (μ := volume.restrict S) hw.ofReal.restrict
        continuous_ofReal.aestronglyMeasurable (δ := ρ - ‖z - x₀‖) (by linarith)
        ((ae_restrict_iff' measurableSet_Ioc.compl).2 (ae_of_all _ fun t ht ↦ ?_))).differentiableAt
      have ht' : ρ ≤ |t - x₀| := by
        simp only [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_pos (by linarith)]
          linarith
      have h1 : ‖(t : ℂ) - x₀‖ = |t - x₀| := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
      have h2 := norm_sub_norm_le ((t : ℂ) - x₀) (z - x₀)
      rw [sub_sub_sub_cancel_right, h1] at h2
      linarith
    exact (hg.add hE).differentiableWithinAt
  · obtain ⟨hzb, hzH⟩ := hz
    have hzim : 0 < z.im := hzH
    change g₀ z + E z = massCauchy p φ z
    rw [hg₀eq z (hU z hzb) hzim]
    unfold massCauchy
    rw [← integral_add_compl measurableSet_Ioc (integrable_massCauchy_integrand hφ hzH),
      ← intervalIntegral.integral_of_le (show α ≤ β by linarith)]
    congr 1
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hbx x hx, w]
  · have hxU := hU x hx
    rw [mem_reProdIm, ofReal_re] at hxU
    have hEx : E x = ((∫ t in S, w t / (t - x) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only
      push_cast
      ring
    change (g₀ x + E x).im = Real.pi * w x
    rw [add_im, hg₀im (fun y hy ↦ by rw [hbx y hy, ofReal_im]) x hxU.1,
      hbx x (Ioo_subset_Icc_self hxU.1), ofReal_re, hEx, ofReal_im, add_zero]

/-- `G_p` continues analytically across every real non-zero of `φ`, with
`Im G_p(x + i0) = π x² |φ(x)|^p` (proof of Lemma 3.4). -/
theorem cauchyContinuation {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) : CauchyContinuationStatement p φ := by
  -- `hp` is not needed: realness on `ℝ` is the hypothesis `hreal`.
  have _ := hp
  intro x₀ hx₀
  obtain ⟨r, hr, F, hFd, hFeq, hFim⟩ := exists_massCauchy_continuation hφ.1.1 hreal hx₀
  refine ⟨r, hr, fun z ↦ (extremalValue p : ℂ) * z + z ^ 2 * F z,
    (differentiableOn_id.const_mul _).add ((differentiableOn_id.pow 2).mul hFd),
    fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · change (extremalValue p : ℂ) * z + z ^ 2 * F z = cauchyG p φ z
    rw [cauchyG_eq_mass_add hφ hz.2, hFeq hz]
  · change ((extremalValue p : ℂ) * x + (x : ℂ) ^ 2 * F x).im = _
    rw [add_im, ← ofReal_mul, ofReal_im, zero_add, ← ofReal_pow, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero, hFim x hx]
    ring

/-- Lemma 3.3, first assertion: `G_p` continues analytically across a segment around the origin,
with `G_p(z) = 𝓜_p z + O(z²)`. -/
theorem cauchyNearZero {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) : CauchyNearZeroStatement p φ := by
  -- `hp` is not needed: realness on `ℝ` is the hypothesis `hreal`.
  have _ := hp
  have h0 : φ ((0 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_zero, hφ.1.2]
    exact one_ne_zero
  obtain ⟨r, hr, F, hFd, hFeq, -⟩ := exists_massCauchy_continuation hφ.1.1 hreal h0
  rw [ofReal_zero] at hFd hFeq
  refine ⟨r, hr, fun z ↦ (extremalValue p : ℂ) * z + z ^ 2 * F z,
    (differentiableOn_id.const_mul _).add ((differentiableOn_id.pow 2).mul hFd),
    fun z hz ↦ ?_, ?_⟩
  · change (extremalValue p : ℂ) * z + z ^ 2 * F z = cauchyG p φ z
    rw [cauchyG_eq_mass_add hφ hz.2, hFeq hz]
  · have hFc : ContinuousAt F 0 :=
      (hFd.differentiableAt (Metric.ball_mem_nhds 0 hr)).continuousAt
    have h1 : F =O[𝓝 0] fun _ ↦ (1 : ℂ) := hFc.tendsto.isBigO_one ℂ
    have h2 := (isBigO_refl (fun z : ℂ ↦ z ^ 2) (𝓝 0)).mul h1
    simp only [mul_one] at h2
    refine h2.congr_left fun z ↦ ?_
    ring

end PWExtremals
