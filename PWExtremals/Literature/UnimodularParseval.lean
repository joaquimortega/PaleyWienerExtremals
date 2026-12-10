/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.BoundarySurjectivity

/-!
# Parseval identity for unimodular radial limits

Proof of the external input `UnimodularParsevalInput` (used for Lemma 3.7 in
`BoundarySurjectivity`): if `f` is holomorphic on the unit disc `𝔻`, maps `𝔻` into itself and
`|f(r e^{iθ})| → 1` as `r → 1⁻` for almost every `θ`, then `Σ |a_n|² = 1` for its Taylor
coefficients `a_n = f^{(n)}(0) / n!`.

The proof has three steps.

1. *Parseval on the circle of radius `r < 1`.* The Taylor series `f(z) = Σ a_n z^n` converges
   absolutely on `|z| = r`. Multiplying its conjugate by `f(r e^{it})`, integrating termwise
   (dominated convergence, `|f| ≤ 1`) and computing each term with the Cauchy formula
   `(2π)⁻¹ ∫₀^{2π} f(r e^{it}) e^{-int} dt = a_n r^n` gives
   `Σ |a_n|² r^{2n} = (2π)⁻¹ ∫₀^{2π} |f(r e^{it})|² dt`.
2. *Radial limit.* By dominated convergence (bound `1`) the right-hand side tends to `1` as
   `r → 1⁻`.
3. *Monotone limit.* Every partial sum of `Σ |a_n|² r^{2n}` is at most `1`, so letting `r → 1⁻`
   the series `Σ |a_n|²` converges with sum at most `1`; it is at least each
   `Σ |a_n|² r^{2n}`, whose limit is `1`.

## Sources

The Cauchy-formula computation `LiteratureParsevalAux.circleCoeff_eq_taylorCoeff` and the
continuity lemma are ported from the weighted `ℓ¹` Dirichlet formalization (same Lean and
Mathlib versions; `WeightedL1/Herglotz/Circle.lean`, `circleCoeff_eq_taylorCoeff`). The
termwise integration follows the argument of the private lemma
`lintegral_circleMeasure_enorm_sq` of the Rudin diagonal formalization
(`standalone/RudinDiagSolution.lean`), rewritten for interval integrals over `[0, 2π]`.
Mathlib's `AddCircle` Parseval theorem and Tau Ceti's Hardy space material are not needed.

## Main results

* `LiteratureParsevalAux.hasSum_norm_sq_mul_pow`: Parseval on the circle of radius `r < 1`.
* `unimodularParsevalInput_holds`: `UnimodularParsevalInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric Real
open scoped ComplexConjugate

namespace LiteratureParsevalAux

/-- The point `r e^{it}` lies in the unit disc when `0 ≤ r < 1`. -/
theorem mem_ball_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (r : ℂ) * exp ((t : ℂ) * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- For `H` holomorphic on `𝔻` and `0 ≤ r < 1`, the function `t ↦ H(r e^{it})` is continuous
(ported from the weighted `ℓ¹` Dirichlet formalization). -/
theorem continuous_comp_circle {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun t : ℝ ↦ H ((r : ℂ) * exp ((t : ℂ) * I)) :=
  hH.continuousOn.comp_continuous (by fun_prop) (mem_ball_circle hr0 hr1)

/-- The Cauchy formula for the Taylor coefficients on the circle of radius `r < 1`:
`(2π)⁻¹ ∫₀^{2π} H(r e^{it}) e^{-ikt} dt = H^{(k)}(0)/k! · r^k` (ported from the weighted `ℓ¹`
Dirichlet formalization, `WeightedL1/Herglotz/Circle.lean`). -/
theorem circleCoeff_eq_taylorCoeff {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (2 * π : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I)) =
      taylorCoeff H k * ↑r ^ k := by
  have hcl : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have h := circleIntegral_one_div_sub_pow_smul_of_differentiable_on_off_countable (s := ∅)
    (c := 0) (w := 0) (R := r) (f := H) k Set.countable_empty (mem_ball_self hr0)
    (hH.continuousOn.mono hcl) (fun z hz ↦ (hH.differentiableAt
      (isOpen_ball.mem_nhds (hcl (ball_subset_closedBall hz.1)))))
  simp only [circleIntegral, deriv_circleMap, circleMap_zero, sub_zero, smul_eq_mul] at h
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have key : ∀ t : ℝ, ↑r * exp (↑t * I) * I * (1 / (↑r * exp (↑t * I)) ^ (k + 1) *
      H (↑r * exp (↑t * I))) =
        (I / ↑r ^ k) * (H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I))) := by
    intro t
    have he : exp (↑t * I) ≠ 0 := Complex.exp_ne_zero _
    have : exp (-(↑k * ↑t * I)) = (exp (↑t * I) ^ k)⁻¹ := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; ring_nf
    rw [this]
    field_simp
    ring
  simp_rw [key] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold taylorCoeff
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hrk : (r : ℂ) ^ k ≠ 0 := pow_ne_zero _ hr'
  set J := ∫ t in (0 : ℝ)..2 * π, H (↑r * exp (↑t * I)) * exp (-(↑k * ↑t * I))
  have : J = 2 * π * (↑r ^ k) * (iteratedDeriv k H 0 / ↑k.factorial) := by
    have e : I / ↑r ^ k * J = 2 * ↑π * I / ↑k.factorial * iteratedDeriv k H 0 := h
    field_simp at e ⊢
    linear_combination e
  rw [this]
  field_simp

/-- The Taylor expansion `f(z) = Σ a_n z^n` on the unit disc, with `a_n = taylorCoeff f n`. -/
theorem hasSum_taylorCoeff_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : HasSum (fun n ↦ taylorCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun fun n ↦ ?_
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- `conj(e^{it})^n = e^{-int}`. -/
theorem conj_exp_pow (t : ℝ) (n : ℕ) :
    conj (exp ((t : ℂ) * I)) ^ n = exp (-((n : ℂ) * t * I)) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  ring

/-- **Parseval on the circle of radius `r < 1`**: for `f` holomorphic on `𝔻` with `|f| ≤ 1`,
`Σ |a_n|² r^{2n} = (2π)⁻¹ ∫₀^{2π} |f(r e^{it})|² dt`. -/
theorem hasSum_norm_sq_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n ↦ ‖taylorCoeff f n‖ ^ 2 * r ^ (2 * n))
      ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖f (↑r * exp (↑t * I))‖ ^ 2) := by
  set a := taylorCoeff f
  set g : ℝ → ℂ := fun t ↦ f (↑r * exp (↑t * I))
  have hmem := mem_ball_circle hr0.le hr1
  have hgc : Continuous g := continuous_comp_circle hf hr0.le hr1
  -- absolute convergence of the Taylor series on the circle of radius `r`
  have hsumm : Summable fun n ↦ ‖a n‖ * r ^ n := by
    have hs := summable_norm_iff.2
      (hasSum_taylorCoeff_mul_pow hf (z := (r : ℂ)) (by simpa using hmem 0)).summable
    refine hs.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  -- the expansion of `conj (g t) * g t`
  have hser : ∀ t : ℝ, HasSum (fun n ↦ conj (a n) * ↑r ^ n * (g t * exp (-(↑n * ↑t * I))))
      (conj (g t) * g t) := by
    intro t
    refine ((Complex.hasSum_conj'.2 (hasSum_taylorCoeff_mul_pow hf (hmem t))).mul_right
      (g t)).congr_fun fun n ↦ ?_
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    rw [mul_pow, conj_exp_pow]
    ring
  have hbound : ∀ n (t : ℝ),
      ‖conj (a n) * ↑r ^ n * (g t * exp (-(↑n * ↑t * I)))‖ ≤ ‖a n‖ * r ^ n := by
    intro n t
    have he : ‖exp (-((n : ℂ) * t * I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, norm_mul, norm_mul, he, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0, mul_one]
    exact mul_le_of_le_one_right (by positivity) (hb _ (hmem t))
  -- termwise integration
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * π) (F := fun n t ↦ conj (a n) * ↑r ^ n * (g t * exp (-(↑n * ↑t * I))))
    (f := fun t ↦ conj (g t) * g t) (fun n _ ↦ ‖a n‖ * r ^ n)
    (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
      conj (a n) * ↑r ^ n * (g t * exp (-(↑n * ↑t * I)))).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun t _ ↦ hbound n t)
    (Eventually.of_forall fun _ _ ↦ hsumm) intervalIntegrable_const
    (Eventually.of_forall fun t _ ↦ hser t)
  -- each term is computed by the Cauchy formula
  have hterm : ∀ n, ∫ t in (0 : ℝ)..2 * π, conj (a n) * ↑r ^ n * (g t * exp (-(↑n * ↑t * I))) =
      ((2 * π * (‖a n‖ ^ 2 * r ^ (2 * n)) : ℝ) : ℂ) := by
    intro n
    have hc := circleCoeff_eq_taylorCoeff hf hr0 hr1 n
    have hpi : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [intervalIntegral.integral_const_mul]
    have hJ : ∫ t in (0 : ℝ)..2 * π, g t * exp (-(↑n * ↑t * I)) = 2 * π * (a n * ↑r ^ n) := by
      rw [← hc, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    rw [hJ]
    push_cast
    rw [pow_mul, ← Complex.conj_mul' (a n)]
    ring
  have hlhs : ∫ t in (0 : ℝ)..2 * π, conj (g t) * g t =
      ((∫ t in (0 : ℝ)..2 * π, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp_rw [hterm, hlhs] at hint
  have hreal := (Complex.hasSum_ofReal.1 hint).mul_left (2 * π)⁻¹
  refine hreal.congr_fun fun n ↦ ?_
  field_simp

end LiteratureParsevalAux

open LiteratureParsevalAux in
/-- The Parseval identity for unimodular radial limits, `UnimodularParsevalInput`, holds
unconditionally. Proof: Parseval on the circles of radius `r < 1`
(`LiteratureParsevalAux.hasSum_norm_sq_mul_pow`, built on the Cauchy formula ported from the
weighted `ℓ¹` Dirichlet formalization and the termwise integration of the Rudin diagonal
formalization), dominated convergence as `r → 1⁻` (bound `|f| ≤ 1`, radial limits of modulus
one almost everywhere) and monotone convergence of `Σ |a_n|² r^{2n}`. -/
theorem unimodularParsevalInput_holds : UnimodularParsevalInput := by
  intro f hf hmaps hlim
  set a := taylorCoeff f
  have hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := fun z hz ↦ (mem_ball_zero_iff.1 (hmaps hz)).le
  set J : ℝ → ℝ := fun r ↦ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖f (↑r * exp (↑t * I))‖ ^ 2
    with hJ
  have hpars : ∀ r, 0 < r → r < 1 → HasSum (fun n ↦ ‖a n‖ ^ 2 * r ^ (2 * n)) (J r) :=
    fun r hr0 hr1 ↦ hasSum_norm_sq_mul_pow hf hb hr0 hr1
  have hpi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  -- `J r ≤ 1` for `0 < r < 1`
  have hJ1 : ∀ r, 0 < r → r < 1 → J r ≤ 1 := by
    intro r hr0 hr1
    have hc := (continuous_comp_circle hf hr0.le hr1).norm.pow 2
    have hle : ∫ t in (0 : ℝ)..2 * π, ‖f (↑r * exp (↑t * I))‖ ^ 2 ≤
        ∫ _ in (0 : ℝ)..2 * π, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hpi.le (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun t _ ↦ ?_
      exact pow_le_one₀ (norm_nonneg _) (hb _ (mem_ball_circle hr0.le hr1 t))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    simp only [hJ]
    rw [inv_mul_le_iff₀ hpi, mul_one]
    exact hle
  -- `J r → 1` as `r → 1⁻`, by dominated convergence
  have hJlim : Tendsto J (𝓝[<] 1) (𝓝 1) := by
    have hT := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := 2 * π) (l := 𝓝[<] (1 : ℝ))
      (F := fun r t ↦ ‖f (↑r * exp (↑t * I))‖ ^ 2) (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
      (hev.mono fun r hr ↦
        ((continuous_comp_circle hf hr.1.le hr.2).norm.pow 2).aestronglyMeasurable)
      (hev.mono fun r hr ↦ Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (norm_nonneg _) (hb _ (mem_ball_circle hr.1.le hr.2 t)))
      intervalIntegrable_const
      (hlim.mono fun t ht _ ↦ by simpa using ht.pow 2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hT
    have := hT.const_mul (2 * π)⁻¹
    rwa [inv_mul_cancel₀ hpi.ne'] at this
  -- the partial sums of `Σ |a_n|²` are at most `1`
  have hpart : ∀ N, ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 ≤ 1 := by
    intro N
    have hT : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n)) (𝓝[<] 1)
        (𝓝 (∑ n ∈ Finset.range N, ‖a n‖ ^ 2)) := by
      have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * r ^ (2 * n) := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT (hev.mono fun r hr ↦ ?_)
    exact (sum_le_hasSum (Finset.range N)
      (fun n _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
      (hpars r hr.1 hr.2)).trans (hJ1 r hr.1 hr.2)
  have hsum : Summable fun n ↦ ‖a n‖ ^ 2 := summable_of_sum_range_le (fun n ↦ sq_nonneg _) hpart
  have hle : ∑' n, ‖a n‖ ^ 2 ≤ 1 := Real.tsum_le_of_sum_range_le (fun n ↦ sq_nonneg _) hpart
  -- the sum is at least each `J r`, hence at least `1`
  have hge : 1 ≤ ∑' n, ‖a n‖ ^ 2 := by
    refine le_of_tendsto hJlim (hev.mono fun r hr ↦ ?_)
    refine hasSum_le (fun n ↦ ?_) (hpars r hr.1 hr.2) hsum.hasSum
    have : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    exact mul_le_of_le_one_right (sq_nonneg _) this
  exact hsum.hasSum_iff.2 (le_antisymm hle hge)

end PWExtremals
