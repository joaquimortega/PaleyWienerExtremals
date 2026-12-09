/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.DifferentialEquation

/-!
# The correction limit `Im G_p(iy) → 𝓜_p / (p π)`

Lemma 5.2 (`e:lem:correction`, tex lines 794–814) and the two facts about `φ_p` on the
imaginary axis used in its proof and in §5.2:

* `log |φ_p(iy)| / y → π` (the indicator of `φ_p` in the direction `π/2` is `π`, the
  interface `LogAxisGrowth`), stated without proof in the paper ("since `log φ(iR)/R → π`")
  and needed by `Monotonicity`;
* `φ_p'(iy) / φ_p(iy) → -iπ`, i.e. `(d/dy) log φ_p(iy) → π`.

The proof planned in the module guide uses the Herglotz–Nevanlinna representation of the
Pick function `π z - i log φ_p(z)` (external input `HerglotzRepresentationInput`, shared in
`PWExtremals.Inputs`), the differential equation of Lemma 3.1 (`DifferentialEquationStatement`
of `DifferentialEquation`, a hypothesis here) and the extremality of `φ_p` (to show that the
linear coefficient of the representation vanishes).
Neither evenness of `φ_p` nor the tail bound of Lemma 2.1 is needed.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Phragmén–Lindelöf bound: an entire function of exponential type at most `π` bounded by `1`
on `ℝ` satisfies `|f(z)| ≤ e^{π |Im z|}` on `ℂ` ([B. Ya. Levin, *Lectures on entire functions*,
Lecture 6]; R. P. Boas, *Entire functions*, Thm 6.2.4; references to be checked). For
`φ ∈ PW^p` with `|φ| ≤ 1` on `ℝ` it makes `π Im z - log |φ(z)|` nonnegative on `ℍ` (here) and
gives the normal-family bound in the proof of Lemma 5.1 (`MassDerivative`). Neither
integrability nor `0 < p` is involved. To be proved from
`PhragmenLindelof.right_half_plane_of_bounded_on_real` applied to `f(± iu) e^{-(π + ε)u}`
(it replaces the former external input `ExpTypeBoundInput` of `MassDerivative`). -/
def UpperGrowthStatement : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → (∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) →
    ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)

/-- The behaviour of an extremal function on the imaginary axis (proof of Lemma 5.2 and
§5.2): `log |φ(iy)| / y → π` (the interface `LogAxisGrowth`), `L(iy) / y → π` and
`φ'(iy)/φ(iy) → -iπ` as `y → ∞`. The hypotheses `φ` real on `ℝ` and `|φ| ≤ 1` on `ℝ`
(§2, `Competitors`) and the holomorphic branch `L` of `log φ` on `ℍ` (`PowerIdentity`) come
from other modules. -/
def ImaginaryAxisLogStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L →
    LogAxisGrowth φ ∧
      Tendsto (fun y : ℝ ↦ L (y * I) / y) atTop (𝓝 Real.pi) ∧
      Tendsto (fun y : ℝ ↦ deriv φ (y * I) / φ (y * I)) atTop (𝓝 (-(Real.pi * I)))

/-- Lemma 5.2 in the stronger complex form `G_p(iy) → i 𝓜_p / (p π)` as `y → ∞`. -/
def CorrectionLimitComplexStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → DifferentialEquationStatement p φ →
    Tendsto (fun y : ℝ ↦ cauchyG p φ (y * I)) atTop
      (𝓝 (I * (extremalValue p / (p * Real.pi) : ℝ)))

/-- Lemma 5.2 (`e:lem:correction`): `Im G_p(iy) → 𝓜_p / (p π)` as `y → ∞`
(the interface `CorrectionLimit`). -/
def CorrectionLimitStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → DifferentialEquationStatement p φ → CorrectionLimit p φ

end PWExtremals
