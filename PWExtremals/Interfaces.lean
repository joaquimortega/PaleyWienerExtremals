/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Objects
public import PWExtremals.Inputs

/-!
# Interfaces between the modules

Each proposition below is a result of the paper that one group of modules establishes
(possibly under named external inputs) and another group uses. Fixing them here lets the
modules be developed in parallel. The supplying module is given in each docstring. Equation
and theorem numbers are those of the compiled source, with the tex label. Shared external
inputs are in `PWExtremals.Inputs`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Lemma 2.1 (`u:lem:tail`, equation (2.1); supplied by `TailEstimate`):
`∫_{|x|>R} |φ|^p ≤ C / (1 + R)`. -/
def TailBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ (x : ℂ)‖ ^ p ≤ C / (1 + R)

/-- Estimate (2.5) (`u:eq:local`, a consequence of Lemma 2.2 and Lemma 2.1; supplied by
`LocalMaximal`): `|φ(x)|^p + |φ'(x)|^p ≤ C / (1 + |x|)`. -/
def LocalBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, ‖φ (x : ℂ)‖ ^ p + ‖deriv φ (x : ℂ)‖ ^ p ≤ C / (1 + |x|)

/-- Lemma 2.3 (`u:lem:zeros`, first part; supplied by `SimpleZeros`): all zeros are real and
simple. -/
def RealSimpleZeros (φ : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, φ z = 0 → z.im = 0) ∧ ∀ z : ℂ, φ z = 0 → deriv φ z ≠ 0

/-- `L` is the branch of `log φ` on the upper half-plane with `L z → 0` as `z → 0`. -/
structure IsLogBranch (φ : ℂ → ℂ) (L : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ L upperHalfPlane
  exp_eq : ∀ z ∈ upperHalfPlane, Complex.exp (L z) = φ z
  tendsto_zero : Tendsto L (𝓝[upperHalfPlane] 0) (𝓝 0)

/-- Identity (3.14) (`u:eq:power-identity`) of Lemma 3.4 (supplied by `PowerIdentity`):
`φ(z)^p = G_p(z) e^{W_p(z)} / (𝓜_p z²)` on the upper half-plane, where `φ^p = exp (p L)`. -/
def PowerIdentity (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, IsLogBranch φ L ∧ ∀ z ∈ upperHalfPlane,
    Complex.exp (p * L z) =
      cauchyG p φ z / ((extremalValue p : ℂ) * z ^ 2) * Complex.exp (W z)

/-- Theorem 3.6 (`e:cf:onto`; supplied by `ConformalImage`): `Ψ_p` maps `ℍ` conformally
onto `Δ_p`. -/
def ConformalImage (p : ℝ) (W : ℂ → ℂ) : Prop :=
  InjOn (shiftedMap p W) upperHalfPlane ∧ shiftedMap p W '' upperHalfPlane = imageDomain p

/-- Theorem 1.1 (`thm:uniqueness`; supplied by `Uniqueness`): the extremal function is
unique. -/
def UniqueExtremal (p : ℝ) : Prop :=
  ∃! φ : ℂ → ℂ, IsExtremal p φ

/-- The periodic analogue of Theorem 3.6 (tex line 977; supplied by `PeriodicMap`):
`Υ_p` maps `ℍ` conformally onto `Σ_p`. -/
def PeriodicImage (p : ℝ) (Υ : ℂ → ℂ) : Prop :=
  InjOn Υ upperHalfPlane ∧ Υ '' upperHalfPlane = periodicDomain p

/-- Lemma 5.2 (`e:lem:correction`; supplied by `CorrectionLimit`):
`Im G_p(iy) → 𝓜_p / (p π)` as `y → ∞`. -/
def CorrectionLimit (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  Tendsto (fun y : ℝ ↦ (cauchyG p φ (y * I)).im) atTop
    (𝓝 (extremalValue p / (p * Real.pi)))

/-- `ρ` is the phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p` of §6.2 on the set `Ω` (supplied by
`PhaseMap`). -/
structure IsPhaseMap (p : ℝ) (W Υ ρ : ℂ → ℂ) (Ω : Set ℂ) : Prop where
  subset : Ω ⊆ upperHalfPlane
  mapsTo : MapsTo ρ Ω upperHalfPlane
  comp_eq : ∀ z ∈ Ω, Υ (ρ z) = shiftedMap p W z

/-- Lemma 6.5 (`lem:Laplace`, equation (6.7); supplied by `PhaseMap`): for some even `B`,
real on the real axis (`B(conj ξ) = conj B(ξ)`, used in the proof of Lemma 7.1), holomorphic
in the strip `|Im ξ| < 2π` with exponential bounds `|B ξ| ≤ C_ε e^{(a + ε)|ξ|}` on closed
substrips, `ϱ_p(z) = z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ` for `Re z > a`. -/
def LaplaceRepresentation (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi} ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ)) ∧
    (∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
      ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- `log |φ(iy)| / y → π` as `y → ∞`: the indicator of `φ_p` in the direction `π/2` is `π`
(stated in §5.2, tex line 793, and established inside the proof of Lemma 5.2). Supplied by
`CorrectionLimit` (first conjunct of `ImaginaryAxisLogStatement`); used by `Monotonicity`. -/
def LogAxisGrowth (φ : ℂ → ℂ) : Prop :=
  Tendsto (fun y : ℝ ↦ Real.log ‖φ ((y : ℂ) * I)‖ / y) atTop (𝓝 Real.pi)

/-- The envelope `sup_x x² |φ(x)|^p < ∞`, i.e. `Im G_p(x + i0) = π x² |φ_p(x)|^p` is bounded
(used in §5.2, tex lines 774–775). The source attributes it to Theorem 1.4; it follows from the
real amplitude formula of §7.1 (`φ_p(x) = α_p x^{-2/p} ϱ_p'(x)^{-1/p} sin(πϱ_p(x))`) for large
`|x|`. Supplied by `envelopeBound_of_realAmplitude` (module `Amplitudes`, from
`RealAmplitudeStatement`, `IsExtremal.norm_le_one` and `UniqueExtremal.even`); used by
`Monotonicity`. -/
def EnvelopeBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ C

/-- Equation (4.4) (`eq:L-axis`): `Im Ψ_p(iy) = π/2` for `y > 0`. Supplied by
`imagAxisPhase_of_even` (module `Uniqueness`, from the symmetry (4.2) of `Ψ_p` when `|φ_p|` is
even on `ℝ`); used by `PhaseMap`, `Positivity` and `ZeroExpansion`. -/
def ImagAxisPhaseStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2

/-- Boundary correspondence for a map `F` on `ℍ` (Carathéodory-type): if `F(x + iy) → w` as
`y → 0⁺` and `F(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. For `F = Ψ_p` it complements
Theorem 3.6 and the boundary curves (Groups B–C); for `F = Υ_p` it is the periodic analogue.
Supplied for `Ψ_p` by `ShiftedMapBoundaryCorrespondenceStatement` (module `ConformalImage`) and
for `Υ_p` by `PeriodicBoundaryCorrespondenceStatement` (module `PeriodicMap`); used by
`Monotonicity` and `ZeroExpansion`. -/
def HasBoundaryCorrespondence (F : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (w : ℂ), Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 w) →
    ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
      Tendsto (fun k ↦ F (z k)) atTop (𝓝 w) → Tendsto z atTop (𝓝 (x : ℂ))

end PWExtremals
