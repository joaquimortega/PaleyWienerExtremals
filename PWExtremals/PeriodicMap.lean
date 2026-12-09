/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.BoundarySurjectivity
public import PWExtremals.ImageDomain

/-!
# The periodic comparison map `Υ_p`

Section 6.1 of the paper (tex lines 925–978): the periodic counterpart `H_p` of `G_p`,
Lemma 6.1 (`lem:diffper`, the differential equation (6.1)), the map `Υ_p` of (6.2),
Lemma 6.2 (`lem:mapper`: univalence, identity (6.3) and the boundary formulas (6.4)), the
image of the intervals `(n, n + 1)` and the image `Υ_p(ℍ) = Σ_p` (the interface
`PeriodicImage`).

We fix an explicit branch `logSinPi` of `log sin (π z)` on `ℍ` and the explicit candidate
`periodicUpsilon p = log π + p · logSinPi - log H_p` for `Υ_p`. Every normalized primitive
in the sense of `IsPeriodicPrimitive` agrees with it on `ℍ`
(`IsPeriodicPrimitive.eqOn`, proved here). Further facts recorded as statements, used by
`PhaseMap`, `Positivity` and `ZeroExpansion`:

* the quasi-periodicity `Υ_p(z + 1) = Υ_p(z) - i p π`;
* the values `Im Υ_p(1/2 + iy) = -π/2` and `Im Υ_p(iy) = (p - 1) π / 2` (eq. (8.1));
* the monotonicity of `Im Υ_p` along horizontal lines and of `Re Υ_p` along vertical lines;
* the asymptotic expansion `Υ_p(z) = κ_p + i (p - 1) π / 2 - i p π z + O(e^{-2π Im z})`
  with `κ_p = log (π² / (2^p ℓ_p))` (the paper omits `κ_p`; see the module guide);
* the boundary correspondence of `Υ_p` (`PeriodicBoundaryCorrespondenceStatement`, supplier of
  the interface `HasBoundaryCorrespondence` for `Υ_p`).

Also proved here: `periodicImage_of_boundary`, the image `Υ_p(ℍ) = Σ_p` from univalence,
`Υ_p(ℍ) ⊆ Σ_p`, the boundary values on `∂Σ_p` and Lemma 3.7, using that `Σ_p` is open, simply
connected and proper (`isOpen_periodicDomain`, `isSimplyConnected_periodicDomain`,
`periodicDomain_ne_univ` of `ImageDomain`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### Definitions -/

/-- The branch of `log sin (π z)` on the upper half-plane:
`logSinPi z = iπ/2 - log 2 - iπ z + log (1 - e^{2π i z})`. On `ℍ` the number
`1 - e^{2π i z}` has positive real part, so the principal logarithm is holomorphic there,
`exp (logSinPi z) = sin (π z)` and `logSinPi (1/2 + iy) = log cosh (π y)`. -/
def logSinPi (z : ℂ) : ℂ :=
  I * Real.pi / 2 - Real.log 2 - I * Real.pi * z +
    Complex.log (1 - Complex.exp (2 * Real.pi * I * z))

/-- The explicit periodic comparison map `Υ_p(z) = log π + p log sin(π z) - log H_p(z)` of
(6.2), with the branch `logSinPi` and the principal logarithm of `H_p(z) ∈ ℍ`. -/
def periodicUpsilon (p : ℝ) (z : ℂ) : ℂ :=
  Real.log Real.pi + p * logSinPi z - Complex.log (periodicH p z)

/-- The real constant `κ_p = log (π² / (2^p ℓ_p))` in the asymptotic expansion of `Υ_p`
at `i∞` (absent from the paper's version of the expansion in Lemma 6.4). -/
def upsilonConst (p : ℝ) : ℝ := Real.log (Real.pi ^ 2 / (2 ^ p * ellP p))

/-! ### The function `H_p` (Lemma 6.1) -/

/-- `ℓ_p > 0` for `p > 0`. -/
theorem ellP_pos {p : ℝ} (hp : 0 < p) : 0 < ellP p := by
  unfold ellP
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ zero_lt_one
  · refine ContinuousOn.intervalIntegrable ?_
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr hp.le)
  · intro t ht
    have : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])
    positivity

/-- Periodization of `H_p` (first display of the proof of Lemma 6.1):
`H_p(z) = π ∫₀¹ sin^p(π t) cot(π(t - z)) dt` for `z ∈ ℍ`. -/
def PeriodizationStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane,
    periodicH p z = Real.pi * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * (t - z))

/-- `H_p` is holomorphic on the upper half-plane. -/
def PeriodicHDifferentiableStatement (p : ℝ) : Prop :=
  0 < p → DifferentiableOn ℂ (periodicH p) upperHalfPlane

/-- `H_p` maps the upper half-plane into itself:
`Im H_p(x + iy) = ∫ |sin π t|^p y / ((t - x)² + y²) dt > 0`. -/
def PeriodicHImPosStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane, 0 < (periodicH p z).im

/-- `H_p` is `1`-periodic on the upper half-plane. -/
def PeriodicHPeriodicStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane, periodicH p (z + 1) = periodicH p z

/-- The reflection symmetry `H_p(-conj z) = -conj H_p(z)` (from the evenness of
`|sin π x|^p`). Together with periodicity it gives `H_p(iy), H_p(1/2 + iy) ∈ iℝ`. -/
def PeriodicHReflectStatement (p : ℝ) : Prop :=
  ∀ z : ℂ, periodicH p (-(starRingEnd ℂ z)) = -(starRingEnd ℂ (periodicH p z))

/-- Lemma 6.1, equation (6.1), in multiplied form:
`H_p'(z) = p π cot(π z) H_p(z) - p ℓ_p` for `z ∈ ℍ`. -/
def PeriodicODEStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane,
    HasDerivAt (periodicH p)
      (p * Real.pi * Complex.cot (Real.pi * z) * periodicH p z - p * ellP p) z

/-- The uniform expansion `H_p(z) = i ℓ_p / π + O(e^{-2π Im z})` for `Im z ≥ 1`
(from `cot(π(t - z)) = i + O(e^{-2π Im z})`). -/
def PeriodicHAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    ‖periodicH p z - I * (ellP p / Real.pi : ℝ)‖ ≤ C * Real.exp (-2 * Real.pi * z.im)

/-! ### The branch `logSinPi` -/

/-- `logSinPi` is a holomorphic branch of `log sin (π z)` on `ℍ` with derivative
`π cot (π z)`. -/
def LogSinPiStatement : Prop :=
  ∀ z ∈ upperHalfPlane,
    Complex.exp (logSinPi z) = Complex.sin (Real.pi * z) ∧
      HasDerivAt logSinPi (Real.pi * Complex.cot (Real.pi * z)) z

/-- `logSinPi` shifts by `-iπ` under `z ↦ z + 1`. -/
theorem logSinPi_add_one (z : ℂ) : logSinPi (z + 1) = logSinPi z - Real.pi * I := by
  have h : Complex.exp (2 * Real.pi * I * (z + 1)) = Complex.exp (2 * Real.pi * I * z) := by
    rw [show 2 * Real.pi * I * (z + 1) = 2 * Real.pi * I * z + 2 * Real.pi * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [logSinPi, h]
  ring

/-! ### The map `Υ_p` (Lemma 6.2) -/

/-- Two normalized primitives in the sense of `IsPeriodicPrimitive` agree on `ℍ`
(uniqueness of `Υ_p`). -/
theorem IsPeriodicPrimitive.eqOn {p : ℝ} {Υ₁ Υ₂ : ℂ → ℂ} (h₁ : IsPeriodicPrimitive p Υ₁)
    (h₂ : IsPeriodicPrimitive p Υ₂) : EqOn Υ₁ Υ₂ upperHalfPlane := by
  have hmem : (1 / 2 + I : ℂ) ∈ upperHalfPlane := by
    change 0 < (1 / 2 + I : ℂ).im
    simp
  refine isOpen_upperHalfPlane.eqOn_of_deriv_eq isPreconnected_upperHalfPlane
    (fun z hz ↦ (h₁.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (h₂.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) hmem ?_
  · rw [(h₁.hasDerivAt z hz).deriv, (h₂.hasDerivAt z hz).deriv]
  · rw [h₁.normalization, h₂.normalization]

/-- Existence of `Υ_p`: the explicit `periodicUpsilon p` is a normalized primitive of
`p ℓ_p / H_p` (consequence of the ODE (6.1)). -/
def UpsilonExistsStatement (p : ℝ) : Prop :=
  0 < p → IsPeriodicPrimitive p (periodicUpsilon p)

/-- Every normalized primitive equals the explicit map: `Υ = log π + p · logSinPi - log H_p`
on `ℍ` (the exact form (6.2), with the branch `logSinPi`). Immediate from
`UpsilonExistsStatement` and `IsPeriodicPrimitive.eqOn`. -/
def UpsilonEqOnStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → EqOn Υ (periodicUpsilon p) upperHalfPlane

/-- Identity (6.3): `sin^p(π z) = (H_p(z)/π) e^{Υ_p(z)}` on `ℍ`, where
`sin^p(π z) = exp (p · logSinPi z)`. -/
def PeriodicPowerIdentityStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ z ∈ upperHalfPlane,
    Complex.exp (p * logSinPi z) = periodicH p z / Real.pi * Complex.exp (Υ z)

/-- Univalence part of Lemma 6.2: `Υ_p` is injective on `ℍ` (because `Im Υ_p' < 0`). -/
def UpsilonInjOnStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → InjOn Υ upperHalfPlane

/-- Quasi-periodicity `Υ_p(z + 1) = Υ_p(z) - i p π` on `ℍ`. -/
def UpsilonQuasiPeriodicStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ z ∈ upperHalfPlane,
    Υ (z + 1) = Υ z - p * Real.pi * I

/-- `Im Υ_p(1/2 + iy) = -π/2` for `y > 0` (used in §8). -/
def UpsilonImHalfLineStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ y : ℝ, 0 < y →
    (Υ (1 / 2 + y * I)).im = -(Real.pi / 2)

/-- Equation (8.1): `Im Υ_p(iy) = (p - 1) π / 2` for `y > 0`. -/
def UpsilonImAxisStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ y : ℝ, 0 < y →
    (Υ (y * I)).im = (p - 1) * Real.pi / 2

/-- `Im Υ_p` is strictly decreasing along every horizontal line in `ℍ` and `Re Υ_p` is
strictly increasing along every vertical half-line in `ℍ` (since `Im (p ℓ_p / H_p) < 0`). -/
def UpsilonMonotoneStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ →
    (∀ y : ℝ, 0 < y → StrictAnti fun x : ℝ ↦ (Υ (x + y * I)).im) ∧
      ∀ x : ℝ, StrictMonoOn (fun y : ℝ ↦ (Υ (x + y * I)).re) (Ioi 0)

/-- The asymptotic expansion of `Υ_p` at `i∞`, uniform in `Re z`:
`Υ_p(z) = κ_p + i (p - 1) π / 2 - i p π z + O(e^{-2π Im z})` for `Im z ≥ Y`, i.e.
`Υ_p(x + iy) = κ_p + p π y + i (π/2)(p (1 - 2x) - 1) + O(e^{-2π y})`. -/
def UpsilonAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ z.im →
    ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * z)‖ ≤
      C * Real.exp (-2 * Real.pi * z.im)

/-! ### Boundary values and the image `Υ_p(ℍ) = Σ_p` -/

/-- Lemma 6.2, (6.4), and the image of `(n, n + 1)` (tex lines 974–976): `Υ_p` extends
continuously from `ℍ` to each point `x ∈ (n, n + 1)`, with boundary value `w x` satisfying
`Re w = log sin θ`, `Im w = -p n π - θ`, where `θ = θ(x) = arg H_p(x + i0)` increases strictly
from `π/2 (1 - min(1,p))` to `π/2 (1 + min(1,p))` on `(n, n + 1)`. -/
def PeriodicBoundaryArcStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ n : ℤ, ∃ θ : ℝ → ℝ,
    StrictMonoOn θ (Ioo (n : ℝ) (n + 1)) ∧
    Tendsto θ (𝓝[>] (n : ℝ)) (𝓝 (Real.pi / 2 * (1 - min 1 p))) ∧
    Tendsto θ (𝓝[<] ((n : ℝ) + 1)) (𝓝 (Real.pi / 2 * (1 + min 1 p))) ∧
    ∀ x ∈ Ioo (n : ℝ) (n + 1),
      Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝 ((Real.log (Real.sin (θ x)) : ℂ) + (-(p * n * Real.pi) - θ x : ℝ) * I))

/-- The boundary values of `Υ_p` at non-integer real points lie on the frontier of `Σ_p`
(the input of the boundary surjectivity argument). -/
def PeriodicBoundaryFrontierStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ x : ℝ, (∀ n : ℤ, x ≠ n) →
    ∃ w ∈ frontier (periodicDomain p), Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

/-- `Υ_p(ℍ) ⊆ Σ_p`. Used without proof in the paper (the analogue of "the preceding
discussion shows that `Ψ_p` maps `ℍ` into `Δ_p`"); see the module guide. -/
def PeriodicMapsToStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → MapsTo Υ upperHalfPlane (periodicDomain p)

/-- The periodic analogue of Theorem 3.6 (`e:cf:onto`): `Υ_p` maps `ℍ` conformally onto `Σ_p`
(tex line 977). Proved by `periodicImageStatement_of` from `UpsilonInjOnStatement`,
`PeriodicMapsToStatement`, `PeriodicBoundaryFrontierStatement` and Lemma 3.7
(`BoundarySurjectivityStatement` of `BoundarySurjectivity`) applied to `D = Σ_p`. -/
def PeriodicImageStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → PeriodicImage p Υ

/-- Boundary correspondence of `Υ_p` (supplier of the interface `HasBoundaryCorrespondence` for
`Υ_p`, used by `ZeroExpansion`; the periodic analogue of
`ShiftedMapBoundaryCorrespondenceStatement` of `ConformalImage`): if `Υ_p(x + iy) → w` as
`y → 0⁺` and `Υ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. The finite points of `∂Σ_p` are arc
points and (for `p < 1`) corners, each the boundary value at a single real point. Planned; a
Carathéodory-type statement (see the module guide). -/
def PeriodicBoundaryCorrespondenceStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → PeriodicImage p Υ → HasBoundaryCorrespondence Υ

/-- `Υ_p(ℍ) = Σ_p` from univalence, `Υ_p(ℍ) ⊆ Σ_p`, boundary values on `∂Σ_p` at every
non-integer real point, and Lemma 3.7 applied to `D = Σ_p`. The integers form a null set. -/
theorem periodicImage_of_boundary {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hinj : InjOn Υ upperHalfPlane)
    (hmaps : MapsTo Υ upperHalfPlane (periodicDomain p))
    (hfr : ∀ x : ℝ, (∀ n : ℤ, x ≠ n) →
      ∃ w ∈ frontier (periodicDomain p), Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w))
    (hBS : BoundarySurjectivityStatement) : PeriodicImage p Υ := by
  have hd : DifferentiableOn ℂ Υ upperHalfPlane := fun z hz ↦
    (hΥ.hasDerivAt z hz).differentiableAt.differentiableWithinAt
  have hnull : volume (range ((↑) : ℤ → ℝ)) = 0 := (countable_range _).measure_zero _
  have hae : ∀ᵐ x : ℝ, ∃ w ∈ frontier (periodicDomain p),
      Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    exact hfr x fun n hn ↦ hx ⟨n, hn.symm⟩
  exact ⟨hinj, hBS _ _ (isOpen_periodicDomain hp) (isSimplyConnected_periodicDomain p)
    (periodicDomain_ne_univ p) hd hinj hmaps hae⟩

/-- The periodic analogue of Theorem 3.6 from the statements of this module and Lemma 3.7. -/
theorem periodicImageStatement_of {p : ℝ} (hinj : UpsilonInjOnStatement p)
    (hmaps : PeriodicMapsToStatement p) (hfr : PeriodicBoundaryFrontierStatement p)
    (hBS : BoundarySurjectivityStatement) : PeriodicImageStatement p := fun hp Υ hΥ ↦
  periodicImage_of_boundary hp hΥ (hinj hp Υ hΥ) (hmaps hp Υ hΥ) (hfr hp Υ hΥ) hBS

end PWExtremals
