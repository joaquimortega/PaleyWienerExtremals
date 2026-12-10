/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.BoundarySurjectivity
public import PWExtremals.Literature.AreaInequalityAux
public import TauCeti.Analysis.Complex.Conformal.Area

/-!
# The area inequality for univalent self-maps of the disc

Proof of the external input `AreaInequalityInput` (used in Lemma 3.7, `BoundarySurjectivity`):
if `f` is holomorphic and injective on the unit disc `𝔻` and maps it into itself, then
`∑ n |a_n|² ≤ 1` for its Taylor coefficients `a_n`, the series being convergent.

The proof is the classical one [Duren, *Univalent functions*, Ch. 2]:

* the area formula `area f(𝔻) = ∫_{𝔻} |f'|²` for an injective holomorphic map, Tau Ceti's
  `TauCeti.volume_image_eq_lintegral_enorm_deriv_sq`
  (`TauCeti/Analysis/Complex/Conformal/Area.lean`), together with `f(𝔻) ⊆ 𝔻`, gives
  `∫_{𝔻} |f'|² ≤ π`;
* the Taylor coefficients of `f'` are `(n + 1) a_{n+1}` (`Complex.hasSum_taylorSeries_on_ball`
  applied to `f'`, and `iteratedDeriv_succ'`);
* polar coordinates and Parseval on circles give `∫_{𝔻} |f'|² = π ∑ (n + 1)² |a_{n+1}|² / (n + 1)`
  (`PWExtremals.LiteratureAreaAux.lintegral_ball_enorm_sq`, ported from the `RudinDiag`
  project, see `PWExtremals.Literature.AreaInequalityAux`).

## Main results

* `areaInequalityInput_holds`: `AreaInequalityInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric
open scoped ENNReal Real

namespace LiteratureAreaAux

/-- The Taylor series of the derivative: if `f` is holomorphic on the unit disc, then
`f' w = ∑ (n + 1) a_{n+1} wⁿ` there, with `a_n = taylorCoeff f n`. -/
theorem hasSum_deriv_taylorCoeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * taylorCoeff f (n + 1) * w ^ n) (deriv f w) := by
  convert Complex.hasSum_taylorSeries_on_ball (hf.deriv isOpen_ball) hw using 1
  funext n
  rw [← iteratedDeriv_succ']
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [taylorCoeff, sub_zero, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

end LiteratureAreaAux

/-- The area inequality for univalent self-maps of the disc, `AreaInequalityInput`, holds
unconditionally. Proof: Tau Ceti's area formula `TauCeti.volume_image_eq_lintegral_enorm_deriv_sq`
gives `∫_{𝔻} |f'|² = area f(𝔻) ≤ π`, and the coefficient computation
`PWExtremals.LiteratureAreaAux.lintegral_ball_enorm_sq` (polar coordinates and Parseval on
circles, ported from the `RudinDiag` project: `lintegral_diskMeasure_polar`,
`lintegral_circleMeasure_enorm_sq` and the case `k = 2` of `bergmanNormPow_two_eq_tsum` in
`standalone/RudinDiagSolution.lean`) gives `∫_{𝔻} |f'|² = π ∑ n |a_n|²`. -/
theorem areaInequalityInput_holds : AreaInequalityInput := by
  intro f hf hinj hmaps
  set a := taylorCoeff f
  set v : ℕ → ℝ := fun n ↦ (n : ℝ) * ‖a n‖ ^ 2 with hv
  -- the area bound `∫_{𝔻} |f'|² ≤ π`
  have hdiff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f z :=
    fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds hz)
  have harea : ∫⁻ z in ball (0 : ℂ) 1, ‖deriv f z‖ₑ ^ 2 ≤ ENNReal.ofReal π := by
    rw [← TauCeti.volume_image_eq_lintegral_enorm_deriv_sq hdiff
      measurableSet_ball.nullMeasurableSet hinj]
    calc volume (f '' ball 0 1) ≤ volume (ball (0 : ℂ) 1) := measure_mono hmaps.image_subset
      _ = ENNReal.ofReal π := by
        rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
          ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  -- the coefficient form of the area integral
  rw [LiteratureAreaAux.lintegral_ball_enorm_sq (measurable_deriv f)
    fun w hw ↦ LiteratureAreaAux.hasSum_deriv_taylorCoeff hf hw] at harea
  have hterm : ∀ n : ℕ, ‖((n : ℂ) + 1) * a (n + 1)‖ₑ ^ 2 * ENNReal.ofReal (1 / ((n : ℝ) + 1)) =
      ENNReal.ofReal (v (n + 1)) := by
    intro n
    have hnorm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      push_cast
      ring
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hv, norm_mul, hnorm]
    push_cast
    field_simp
  rw [tsum_congr hterm] at harea
  have hle : ∑' n : ℕ, ENNReal.ofReal (v (n + 1)) ≤ 1 := by
    rw [← ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal π) (by simp [Real.pi_pos])
      ENNReal.ofReal_ne_top, mul_one]
    exact harea
  -- back to real series
  have hnn : ∀ n, 0 ≤ v (n + 1) := fun n ↦ by simp only [hv]; positivity
  have hpart : ∀ N, ∑ i ∈ Finset.range N, v (i + 1) ≤ 1 := by
    intro N
    rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i]
    exact (sum_le_tsum _).trans hle
  have hv0 : v 0 = 0 := by simp [hv]
  refine ⟨v 0 + ∑' n, v (n + 1), ?_, (summable_of_sum_range_le hnn hpart).hasSum.zero_add⟩
  rw [hv0, zero_add]
  exact Real.tsum_le_of_sum_range_le hnn hpart

end PWExtremals
