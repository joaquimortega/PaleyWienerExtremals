/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# Exterior Laurent expansions with vanishing high coefficients

A function `R` holomorphic in the exterior `{z : ℂ | a < ‖z‖}` of a disc whose Laurent
coefficients `(2πi)⁻¹ ∮_{|ζ| = r} ζ^{-(n+1)} R ζ dζ` vanish for every `n ≥ 2` is affine up to a
bounded error at infinity: `R z = d₀ + d₁ z + O(1)` (in fact `O(1/|z|)`).

* `circleIntegral_eq_of_differentiableOn_exterior`: circle integrals of a function holomorphic in
  the exterior do not depend on the radius.
* `circleIntegral_sub_circleIntegral_eq`: the Cauchy formula in an annulus.
* `cauchyPowerSeries_apply_eq`: the terms of `cauchyPowerSeries R 0 r` are the Laurent
  coefficients `laurentCoeff R r n` times `w ^ n`.
* `exists_norm_sub_affine_le_of_circleIntegral`: the main statement.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseSplittingAux

open MeasureTheory Complex Set Filter Topology

/-- The exterior `{z : ℂ | a < ‖z‖}` of a disc is open. -/
theorem isOpen_setOf_lt_norm (a : ℝ) : IsOpen {z : ℂ | a < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

/-- Circle integrals centred at `0` of a function holomorphic in `{z | a < ‖z‖}` do not depend
on the radius `r > a`. -/
theorem circleIntegral_eq_of_differentiableOn_exterior {a : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖}) {r R : ℝ} (h0 : 0 < r) (hr : a < r)
    (hrR : r ≤ R) : (∮ z in C(0, R), f z) = ∮ z in C(0, r), f z := by
  have hsub : Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r ⊆ {z : ℂ | a < ‖z‖} := by
    intro z hz
    have hz' : r ≤ ‖z‖ := by simpa using hz.2
    exact lt_of_lt_of_le hr hz'
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable h0 hrR countable_empty
    (hf.continuousOn.mono hsub) fun z hz => ?_
  have hz' : r < ‖z‖ := by simpa using hz.1.2
  exact hf.differentiableAt ((isOpen_setOf_lt_norm a).mem_nhds (show a < ‖z‖ by linarith))

/-- The circle integral of `(ζ - z)⁻¹` over a circle centred at `0` whose closed disc does not
contain `z` vanishes. -/
theorem circleIntegral_sub_inv_eq_zero {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (hz : r < ‖z‖) :
    (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
  have hne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, ζ - z ≠ 0 := by
    intro ζ hζ h
    rw [sub_eq_zero] at h
    subst h
    have : ‖ζ‖ ≤ r := by simpa using hζ
    linarith
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable h0 countable_empty
    ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun ζ hζ => ?_
  exact (differentiableAt_id.sub (differentiableAt_const z)).inv
    (hne ζ (Metric.ball_subset_closedBall hζ.1))

/-- The Cauchy formula in an annulus: for `R` holomorphic in `{ζ | a < ‖ζ‖}` and
`a < r₁ < ‖z‖ < r₂`, `∮_{r₂} (ζ - z)⁻¹ R ζ - ∮_{r₁} (ζ - z)⁻¹ R ζ = 2πi R z`. -/
theorem circleIntegral_sub_circleIntegral_eq {a : ℝ} {R : ℂ → ℂ}
    (hR : DifferentiableOn ℂ R {z : ℂ | a < ‖z‖}) {r₁ r₂ : ℝ} {z : ℂ} (h0 : 0 < r₁)
    (ha : a < r₁) (h1 : r₁ < ‖z‖) (h2 : ‖z‖ < r₂) :
    (∮ ζ in C(0, r₂), (ζ - z)⁻¹ * R ζ) - (∮ ζ in C(0, r₁), (ζ - z)⁻¹ * R ζ) =
      2 * Real.pi * I * R z := by
  have hU : IsOpen {z : ℂ | a < ‖z‖} := isOpen_setOf_lt_norm a
  have hzU : z ∈ {z : ℂ | a < ‖z‖} := by
    change a < ‖z‖
    linarith
  have hg : DifferentiableOn ℂ (dslope R z) {z : ℂ | a < ‖z‖} :=
    (differentiableOn_dslope (hU.mem_nhds hzU)).2 hR
  have heq := circleIntegral_eq_of_differentiableOn_exterior hg h0 ha (by linarith : r₁ ≤ r₂)
  have key : ∀ r : ℝ, a < r → r ≠ ‖z‖ → 0 < r →
      (∮ ζ in C(0, r), dslope R z ζ) =
        (∮ ζ in C(0, r), (ζ - z)⁻¹ * R ζ) - (∮ ζ in C(0, r), (ζ - z)⁻¹) * R z := by
    intro r har hrz hr0
    have hne : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ζ ≠ z := by
      intro ζ hζ h
      subst h
      exact hrz (mem_sphere_zero_iff_norm.1 hζ).symm
    have hcont : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Metric.sphere 0 r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)
    have hsphere : Metric.sphere (0 : ℂ) r ⊆ {z : ℂ | a < ‖z‖} := fun ζ hζ => by
      change a < ‖ζ‖
      rw [mem_sphere_zero_iff_norm.1 hζ]
      exact har
    have hint1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ * R ζ) 0 r :=
      (hcont.mul (hR.continuousOn.mono hsphere)).circleIntegrable hr0.le
    have hint2 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ * R z) 0 r :=
      (hcont.mul continuousOn_const).circleIntegrable hr0.le
    have hsm := circleIntegral.integral_smul_const (fun ζ : ℂ => (ζ - z)⁻¹) (R z) 0 r
    simp only [smul_eq_mul] at hsm
    rw [← hsm, ← circleIntegral.integral_sub hint1 hint2]
    refine circleIntegral.integral_congr hr0.le fun ζ hζ => ?_
    simp only [dslope_of_ne _ (hne ζ hζ), slope_def_field]
    ring
  rw [key r₂ (by linarith) (by linarith) (by linarith), key r₁ ha (by linarith) h0,
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h2),
    circleIntegral_sub_inv_eq_zero h0.le h1] at heq
  linear_combination heq

/-- The `n`-th Laurent coefficient `(2πi)⁻¹ ∮_{|ζ| = r} (ζ ^ (n + 1))⁻¹ R ζ dζ` of `R` at
radius `r`. -/
def laurentCoeff (R : ℂ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, r), (ζ ^ (n + 1))⁻¹ * R ζ

/-- The `n`-th term of the Cauchy power series of `R` on the circle `C(0, r)`, evaluated at
`w`, is `laurentCoeff R r n * w ^ n`. -/
theorem cauchyPowerSeries_apply_eq (R : ℂ → ℂ) (r : ℝ) (n : ℕ) (w : ℂ) :
    (cauchyPowerSeries R 0 r n fun _ => w) = laurentCoeff R r n * w ^ n := by
  have hsm := circleIntegral.integral_smul_const (fun ζ : ℂ => (ζ ^ (n + 1))⁻¹ * R ζ)
    (w ^ n) 0 r
  simp only [smul_eq_mul] at hsm
  rw [cauchyPowerSeries_apply, laurentCoeff, smul_eq_mul, mul_assoc (2 * Real.pi * I : ℂ)⁻¹,
    ← hsm]
  congr 2
  funext ζ
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The Laurent coefficients of a function holomorphic in `{z | a < ‖z‖}` do not depend on the
radius `r > a`. -/
theorem laurentCoeff_eq_of_differentiableOn {a : ℝ} {R : ℂ → ℂ} (ha : 0 ≤ a)
    (hR : DifferentiableOn ℂ R {z : ℂ | a < ‖z‖}) {r r' : ℝ} (h0 : 0 < r) (hr : a < r)
    (hrr' : r ≤ r') (n : ℕ) : laurentCoeff R r' n = laurentCoeff R r n := by
  have hp : DifferentiableOn ℂ (fun ζ : ℂ => (ζ ^ (n + 1))⁻¹) {z : ℂ | a < ‖z‖} := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      intro h
      subst h
      have : a < 0 := by simpa using hζ
      linarith
    exact ((differentiableAt_id.pow (n + 1)).inv (pow_ne_zero _ hζ0)).differentiableWithinAt
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => (ζ ^ (n + 1))⁻¹ * R ζ) {z : ℂ | a < ‖z‖} :=
    hp.mul hR
  unfold laurentCoeff
  rw [circleIntegral_eq_of_differentiableOn_exterior hd h0 hr hrr']

/-- A function holomorphic in `{z | a < ‖z‖}` whose Laurent coefficients of index `n ≥ 2`
vanish is affine up to a bounded error at infinity: there are `d₀, d₁ ∈ ℂ`, `M` and `r₀ > a`
with `‖R z - d₀ - d₁ z‖ ≤ M` for `‖z‖ ≥ r₀`. -/
theorem exists_norm_sub_affine_le_of_circleIntegral {a : ℝ} {R : ℂ → ℂ} (ha : 0 < a)
    (hR : DifferentiableOn ℂ R {z : ℂ | a < ‖z‖})
    (hcoef : ∀ r > a, ∀ n : ℕ, 2 ≤ n → ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * R z = 0) :
    ∃ (d₀ d₁ : ℂ) (M r₀ : ℝ), a < r₀ ∧ ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖R z - d₀ - d₁ * z‖ ≤ M := by
  set r₁ : ℝ := a + 1
  have hr₁0 : 0 < r₁ := by linarith
  have hr₁a : a < r₁ := by linarith
  have hsph : Metric.sphere (0 : ℂ) r₁ ⊆ {z : ℂ | a < ‖z‖} := fun ζ hζ => by
    change a < ‖ζ‖
    rw [mem_sphere_zero_iff_norm.1 hζ]
    exact hr₁a
  obtain ⟨M₁, hM₁⟩ :=
    (isCompact_sphere (0 : ℂ) r₁).exists_bound_of_continuousOn (hR.continuousOn.mono hsph)
  refine ⟨laurentCoeff R r₁ 0, laurentCoeff R r₁ 1,
    ‖(2 * Real.pi * I)⁻¹‖ * (2 * Real.pi * r₁ * (M₁ / r₁)), 2 * r₁, by linarith, fun z hz => ?_⟩
  have hz1 : r₁ < ‖z‖ := by linarith
  set r₂ : ℝ := ‖z‖ + 1
  have hr₂ : ‖z‖ < r₂ := by linarith
  have hr₂0 : 0 < r₂ := by positivity
  have hC := circleIntegral_sub_circleIntegral_eq hR hr₁0 hr₁a hz1 hr₂
  -- the outer integral is the affine part
  have hsph₂ : Metric.sphere (0 : ℂ) r₂ ⊆ {z : ℂ | a < ‖z‖} := fun ζ hζ => by
    change a < ‖ζ‖
    rw [mem_sphere_zero_iff_norm.1 hζ]
    linarith
  have hint : CircleIntegrable R 0 r₂ :=
    (hR.continuousOn.mono hsph₂).circleIntegrable hr₂0.le
  have hps := hasFPowerSeriesOn_cauchy_integral (f := R) (c := 0) (R := ⟨r₂, hr₂0.le⟩) hint
    (by exact_mod_cast hr₂0)
  have hsum : HasSum (fun n => cauchyPowerSeries R 0 r₂ n fun _ => z)
      ((2 * Real.pi * I)⁻¹ • ∮ ζ in C(0, r₂), (ζ - (0 + z))⁻¹ • R ζ) := hps.hasSum (y := z) (by
    rw [Metric.mem_eball, edist_zero_right]
    have h : ‖z‖₊ < (⟨r₂, hr₂0.le⟩ : NNReal) := NNReal.coe_lt_coe.1 hr₂
    exact ENNReal.coe_lt_coe.2 h)
  have hfin : HasSum (fun n => cauchyPowerSeries R 0 r₂ n fun _ => z)
      (∑ n ∈ Finset.range 2, cauchyPowerSeries R 0 r₂ n fun _ => z) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn
      exact hn
    rw [cauchyPowerSeries_apply_eq, laurentCoeff, hcoef r₂ (by linarith) n hn2, mul_zero,
      zero_mul]
  have hA := hsum.unique hfin
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cauchyPowerSeries_apply_eq,
    zero_add, pow_zero, pow_one, mul_one, smul_eq_mul] at hA
  rw [laurentCoeff_eq_of_differentiableOn ha.le hR hr₁0 hr₁a (by linarith) 0,
    laurentCoeff_eq_of_differentiableOn ha.le hR hr₁0 hr₁a (by linarith) 1] at hA
  -- the inner integral is bounded
  have hS : ‖∮ ζ in C(0, r₁), (ζ - z)⁻¹ * R ζ‖ ≤ 2 * Real.pi * r₁ * (M₁ / r₁) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr₁0.le fun ζ hζ => ?_
    have hζn : ‖ζ‖ = r₁ := mem_sphere_zero_iff_norm.1 hζ
    have hdist : r₁ ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le z ζ
      rw [norm_sub_rev] at this
      linarith
    have hM : ‖R ζ‖ ≤ M₁ := hM₁ ζ hζ
    rw [norm_mul, norm_inv, inv_mul_eq_div]
    calc ‖R ζ‖ / ‖ζ - z‖ ≤ M₁ / ‖ζ - z‖ := by gcongr
      _ ≤ M₁ / r₁ := by
        have hM0 : 0 ≤ M₁ := (norm_nonneg _).trans hM
        gcongr
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hinv : (2 * Real.pi * I : ℂ)⁻¹ * (2 * Real.pi * I) = 1 := inv_mul_cancel₀ h2pi
  have hfinal : R z - laurentCoeff R r₁ 0 - laurentCoeff R r₁ 1 * z =
      -((2 * Real.pi * I)⁻¹ * ∮ ζ in C(0, r₁), (ζ - z)⁻¹ * R ζ) := by
    linear_combination (-(2 * Real.pi * I : ℂ)⁻¹) * hC + hA - R z * hinv
  rw [hfinal, norm_neg, norm_mul]
  gcongr

end PWExtremals.PhaseSplittingAux
