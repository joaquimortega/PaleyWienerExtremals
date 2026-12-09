/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# The correction limit `Im G_p(iy) → 𝓜_p / (p π)`

Lemma 5.2 (`e:lem:correction`, tex lines 794–814) and the two facts about `φ_p` on the
imaginary axis used in its proof and in §5.2:

* `log |φ_p(iy)| / y → π` (the indicator of `φ_p` in the direction `π/2` is `π`), stated
  without proof in the paper ("since `log φ(iR)/R → π`") and needed by `Monotonicity`;
* `φ_p'(iy) / φ_p(iy) → -iπ`, i.e. `(d/dy) log φ_p(iy) → π`.

The proof planned in the module guide uses the Herglotz–Nevanlinna representation of the
Pick function `π z - i log φ_p(z)` (external input `HerglotzRepresentationInput`), the
differential equation of Lemma 3.1 (Group B, here the hypothesis `CauchyGODEStatement`) and
the extremality of `φ_p` (to show that the linear coefficient of the representation vanishes).
Neither evenness of `φ_p` nor the tail bound of Lemma 2.1 is needed.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- External input: the Herglotz (Nevanlinna) representation of Pick functions
[Teschl, *Mathematical Methods in Quantum Mechanics*, Thm. 3.20]. Every holomorphic
`F : ℍ → ℂ` with `Im F ≥ 0` has the form
`F(z) = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ(t)` with `a ∈ ℝ`, `b ≥ 0` and a positive Borel
measure `μ` on `ℝ` with `∫ dμ(t)/(1 + t²) < ∞`. -/
def HerglotzRepresentationInput : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlane → (∀ z ∈ upperHalfPlane, 0 ≤ (F z).im) →
    ∃ (a b : ℝ) (μ : Measure ℝ), 0 ≤ b ∧ Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ ∧
      ∀ z ∈ upperHalfPlane,
        F z = a + b * z + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ

/-- Local restatement of Lemma 3.1 (`u:lem:Cauchy-ode`), with the same body as Group B's
`DifferentialEquationStatement`: `G_p' = G_p (p φ'/φ + 2/z) - 𝓜_p` on `ℍ`. -/
def CauchyGODEStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, HasDerivAt (cauchyG p φ)
    (cauchyG p φ z * (p * (deriv φ z / φ z) + 2 / z) - extremalValue p) z

/-- Phragmén–Lindelöf bound in the upper half-plane: `|φ(z)| ≤ e^{π Im z}` on `ℍ` for every
`φ ∈ PW^p` with `|φ| ≤ 1` on `ℝ`. This makes `π Im z - log |φ(z)|` nonnegative on `ℍ`. -/
def UpperGrowthStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, φ ∈ PW p → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    ∀ z ∈ upperHalfPlane, ‖φ z‖ ≤ Real.exp (Real.pi * z.im)

/-- The behaviour of an extremal function on the imaginary axis (proof of Lemma 5.2 and
§5.2): `log |φ(iy)| / y → π`, `L(iy) / y → π` and `φ'(iy)/φ(iy) → -iπ` as `y → ∞`. The
hypotheses `φ` real on `ℝ` and `|φ| ≤ 1` on `ℝ` (§2, `Competitors`) and the holomorphic branch
`L` of `log φ` on `ℍ` (`PowerIdentity`) come from other modules. -/
def ImaginaryAxisLogStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L →
    Tendsto (fun y : ℝ ↦ Real.log ‖φ (y * I)‖ / y) atTop (𝓝 Real.pi) ∧
      Tendsto (fun y : ℝ ↦ L (y * I) / y) atTop (𝓝 Real.pi) ∧
      Tendsto (fun y : ℝ ↦ deriv φ (y * I) / φ (y * I)) atTop (𝓝 (-(Real.pi * I)))

/-- Lemma 5.2 in the stronger complex form `G_p(iy) → i 𝓜_p / (p π)` as `y → ∞`. -/
def CorrectionLimitComplexStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → CauchyGODEStatement p φ →
    Tendsto (fun y : ℝ ↦ cauchyG p φ (y * I)) atTop
      (𝓝 (I * (extremalValue p / (p * Real.pi) : ℝ)))

/-- Lemma 5.2 (`e:lem:correction`): `Im G_p(iy) → 𝓜_p / (p π)` as `y → ∞`
(the interface `CorrectionLimit`). -/
def CorrectionLimitStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → CauchyGODEStatement p φ → CorrectionLimit p φ

end PWExtremals
