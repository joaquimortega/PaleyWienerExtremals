/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# The Hopf-type lower bound from Harnack's inequality (Tau Ceti)

Proof of the external input `HopfLemmaInput` (used for the key inequality of §5 in
`Monotonicity`), which is really Harnack's inequality in a disc, from Tau Ceti's centered
Harnack inequality `InnerProductSpace.HarmonicOnNhd.harnack_inequality_center`.

For `J` harmonic and positive on `B(c, r)`, `w₀ ∈ ∂B(c, r)` and `t ∈ (0, 1]`, the point
`z = w₀ + t (c - w₀)` satisfies `‖z - c‖ = (1 - t) r < r`, and Harnack gives
`J z ≥ (r - (1 - t) r) / (r + (1 - t) r) · J c = t / (2 - t) · J c ≥ (J c / 2) · t`.
So `κ = J c / 2` works. The continuity of `J` on the closed disc is not needed.

## Main results

* `hopfLemmaInput_holds`: `HopfLemmaInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The lower bound `HopfLemmaInput` holds unconditionally, with `κ = J c / 2`. Proof: Tau
Ceti's centered Harnack inequality `InnerProductSpace.HarmonicOnNhd.harnack_inequality_center`
at the point `w₀ + t (c - w₀)`, at distance `(1 - t) r` from the centre, and
`t / (2 - t) ≥ t / 2`. -/
theorem hopfLemmaInput_holds : HopfLemmaInput := by
  rintro J c w₀ r hr hJ - hpos hw₀
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hJc : 0 < J c := hpos c hc
  refine ⟨J c / 2, half_pos hJc, fun t ht ↦ ?_⟩
  obtain ⟨ht0, ht1⟩ := ht
  set z : ℂ := w₀ + (t : ℂ) * (c - w₀) with hz
  have hw₀c : ‖w₀ - c‖ = r := by simpa [dist_eq_norm] using hw₀
  have hzc : ‖z - c‖ = (1 - t) * r := by
    have : z - c = ((1 - t : ℝ) : ℂ) * (w₀ - c) := by
      rw [hz]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      hw₀c]
  have hzball : z ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, hzc]
    nlinarith
  have hH := (hJ.harnack_inequality_center (fun w hw ↦ (hpos w hw).le) hzball).1
  rw [hzc] at hH
  have hfac : t / 2 ≤ (r - (1 - t) * r) / (r + (1 - t) * r) := by
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]
    nlinarith [mul_pos (mul_pos ht0 ht0) hr]
  calc J c / 2 * t = t / 2 * J c := by ring
    _ ≤ (r - (1 - t) * r) / (r + (1 - t) * r) * J c := by gcongr
    _ ≤ J z := hH

end PWExtremals
