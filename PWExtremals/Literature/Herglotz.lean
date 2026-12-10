/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Inputs
public import TauCeti.Analysis.Complex.Pick.Nevanlinna

/-!
# The Herglotz representation from Tau Ceti

Proof of the external input `HerglotzRepresentationInput` (Herglotz–Nevanlinna representation of
Pick functions, used in `CorrectionLimit` for Lemma 5.2 and in `ZeroExpansion` for §9) from the
Tau Ceti theorem `TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add`. Tau Ceti writes a Pick
function as `b z + ∫ (1 + t z) / (t - z) dρ(t) + Re F(i)` with a finite measure `ρ` and `b ≥ 0`
(`TauCeti.nevanlinnaKernel z t = (1 + t z) / (t - z)`). The input uses the classical form
`a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ(t)` with `∫ dμ/(1 + t²) < ∞`; the bridge is
`dμ = (1 + t²) dρ` and the identity `(1 + t²) (1/(t - z) - t/(1 + t²)) = (1 + t z)/(t - z)`.

## Main results

* `LiteratureHerglotzAux.smul_herglotzIntegrand`: the kernel identity above.
* `LiteratureHerglotzAux.integrable_herglotzIntegrand`: the classical integrand is integrable
  against every measure with `∫ dμ/(1 + t²) < ∞` (used also for the Stieltjes inversion).
* `herglotzRepresentationInput_holds`: `HerglotzRepresentationInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureHerglotzAux

/-- The weight `1 + t²` relating the finite Nevanlinna measure of Tau Ceti to the classical
Herglotz measure, as a nonnegative real number. -/
def weight (t : ℝ) : NNReal := Real.toNNReal (1 + t ^ 2)

/-- The weight `1 + t²` is measurable. -/
theorem measurable_weight : Measurable weight :=
  Measurable.real_toNNReal (by fun_prop)

/-- The weight is the real number `1 + t²`. -/
theorem coe_weight (t : ℝ) : (weight t : ℝ) = 1 + t ^ 2 :=
  Real.coe_toNNReal _ (by positivity)

/-- The classical Herglotz integrand `1/(t - z) - t/(1 + t²)`. -/
def herglotzIntegrand (z : ℂ) (t : ℝ) : ℂ :=
  1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)

/-- `1 + t²` does not vanish as a complex number. -/
theorem one_add_sq_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
  have h : (1 : ℂ) + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, ofReal_ne_zero]
  positivity

/-- A real number differs from a point of the upper half-plane. -/
theorem ofReal_sub_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at him
  exact (ne_of_gt (show 0 < z.im from hz)) him

/-- **Kernel identity.** On the upper half-plane, `(1 + t²) (1/(t - z) - t/(1 + t²))` is the
Nevanlinna kernel `TauCeti.nevanlinnaKernel z t = (1 + t z)/(t - z)`. -/
theorem smul_herglotzIntegrand {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    (1 + t ^ 2 : ℝ) • herglotzIntegrand z t = TauCeti.nevanlinnaKernel z t := by
  have h1 := ofReal_sub_ne_zero hz t
  have h2 := one_add_sq_ne_zero t
  rw [herglotzIntegrand, TauCeti.nevanlinnaKernel_def, real_smul]
  push_cast
  field_simp
  ring

/-- The classical integrand is the Nevanlinna kernel divided by `1 + t²`. -/
theorem herglotzIntegrand_eq {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    herglotzIntegrand z t = (1 / (1 + t ^ 2) : ℝ) • TauCeti.nevanlinnaKernel z t := by
  rw [← smul_herglotzIntegrand hz t, smul_smul]
  have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ h, one_smul]

/-- On the upper half-plane the classical integrand is bounded by `C_z / (1 + t²)`, with the
Tau Ceti bound `TauCeti.norm_nevanlinnaKernel_le` for the Nevanlinna kernel. -/
theorem norm_herglotzIntegrand_le {z : ℂ} (hz : z ∈ upperHalfPlane) (t : ℝ) :
    ‖herglotzIntegrand z t‖ ≤
      (‖z + I‖ + ‖z - I‖) / (‖z + I‖ - ‖z - I‖) * (1 / (1 + t ^ 2)) := by
  rw [herglotzIntegrand_eq hz, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (TauCeti.norm_nevanlinnaKernel_le hz t) (by positivity)

/-- The classical integrand is continuous in `t` at a point of the upper half-plane. -/
theorem continuous_herglotzIntegrand {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous (herglotzIntegrand z) := by
  unfold herglotzIntegrand
  refine Continuous.sub ?_ ?_
  · exact continuous_const.div (by fun_prop) (ofReal_sub_ne_zero hz)
  · exact Continuous.div (by fun_prop) (by fun_prop) one_add_sq_ne_zero

/-- The classical integrand is integrable against every measure with `∫ dμ/(1 + t²) < ∞`. -/
theorem integrable_herglotzIntegrand {μ : Measure ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Integrable (herglotzIntegrand z) μ :=
  (hμ.const_mul ((‖z + I‖ + ‖z - I‖) / (‖z + I‖ - ‖z - I‖))).mono'
    (continuous_herglotzIntegrand hz).aestronglyMeasurable
    (.of_forall (norm_herglotzIntegrand_le hz))

end LiteratureHerglotzAux

open LiteratureHerglotzAux in
/-- The Herglotz representation `HerglotzRepresentationInput` holds unconditionally. Proof: Tau
Ceti's `TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add` gives a finite measure `ρ` and
`b ≥ 0` with `F z = b z + ∫ TauCeti.nevanlinnaKernel z t dρ(t) + Re F(i)`; the classical measure
is `dμ = (1 + t²) dρ`, so that `∫ dμ/(1 + t²) = ρ(ℝ) < ∞`, and `a = Re F(i)`. -/
theorem herglotzRepresentationInput_holds : HerglotzRepresentationInput := by
  intro F hF him
  obtain ⟨ρ, b, hρ, hb, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hF him
  refine ⟨(F I).re, b, ρ.withDensity fun t ↦ (weight t : ENNReal), hb, ?_, fun z hz ↦ ?_⟩
  · rw [integrable_withDensity_iff_integrable_smul measurable_weight]
    refine (integrable_const (1 : ℝ)).congr (.of_forall fun t ↦ ?_)
    have h : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp only
    rw [NNReal.smul_def, coe_weight, smul_eq_mul, mul_one_div_cancel h]
  · rw [hrep z hz, integral_withDensity_eq_integral_smul measurable_weight]
    have hint : ∫ t, TauCeti.nevanlinnaKernel z t ∂ρ =
        ∫ t, weight t • herglotzIntegrand z t ∂ρ := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [NNReal.smul_def, coe_weight, smul_herglotzIntegrand hz t]
    rw [hint]
    simp only [herglotzIntegrand]
    ring

end PWExtremals
