/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.CauchyTransform

/-!
# Local Cauchy formulas at the zeros of `φ`

Lemma 3.2 (`e:cf:local`, tex lines 420–465): at a zero `τ` of `φ`, `G_p(τ + i0) = 0`, and as
`η → 0` in `ℍ`
* (3.6) `eq:smallp`: `G_p(τ + η) = C₁ i^{1-p} η^p + O(|η|)` for `0 < p < 1`;
* (3.7) `eq:pone`: `G_p(τ + η) = C₂ η log(1/η) + O(|η|)` for `p = 1`;
* (3.8) `eq:largep`: `G_p(τ + η) = C₃ η + o(|η|)` for `p > 1`.

The constants are made explicit: `C₁ = A τ² |φ'(τ)|^p` with `A = π / cos(πp/2)`,
`C₂ = 2 τ² |φ'(τ)|` and `C₃ = ∫ t² |φ(t)|^p / (t - τ)² dt`. They are positive for every real zero
`τ` (positive or negative). Powers and logarithms are principal branches; on `ℍ` this is the
branch `0 < arg η < π` of the paper.

The model integrals `J_p(η) = ∫_{-r}^r |t|^p / (t - η) dt` are treated separately
(`LocalJSmallStatement`, `LocalJOneStatement`, `LocalJDivisionStatement`); they involve no
extremal function. The elementary integral `A = 2 ∫₀^∞ v^p / (1 + v²) dv` is
`LocalIntegralAStatement`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

/-! ### The constants -/

/-- The constant `A = π / cos(πp/2)` of the proof of Lemma 3.2 (junk value `0` when
`cos(πp/2) = 0`; used only for `-1 < p < 1`). -/
def localConstantA (p : ℝ) : ℝ := Real.pi / Real.cos (Real.pi * p / 2)

/-- `C₁ = A τ² |φ'(τ)|^p`, the constant of (3.6) (`0 < p < 1`). -/
def localConstSmall (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : ℝ :=
  localConstantA p * τ ^ 2 * ‖deriv φ τ‖ ^ p

/-- `C₂ = 2 τ² |φ'(τ)|`, the constant of (3.7) (`p = 1`). -/
def localConstOne (φ : ℂ → ℂ) (τ : ℝ) : ℝ := 2 * τ ^ 2 * ‖deriv φ τ‖

/-- `C₃ = ∫ t² |φ(t)|^p / (t - τ)² dt`, the constant of (3.8) (`p > 1`). -/
def localConstLarge (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : ℝ :=
  ∫ t : ℝ, t ^ 2 * ‖φ t‖ ^ p / (t - τ) ^ 2

/-- `A > 0` for `-1 < p < 1`. -/
theorem localConstantA_pos {p : ℝ} (hp : -1 < p) (hp1 : p < 1) : 0 < localConstantA p := by
  unfold localConstantA
  refine div_pos Real.pi_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- `C₁ > 0` at a simple zero `τ ≠ 0`. -/
theorem localConstSmall_pos {p : ℝ} {φ : ℂ → ℂ} {τ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hτ : τ ≠ 0) (hd : deriv φ τ ≠ 0) : 0 < localConstSmall p φ τ := by
  unfold localConstSmall
  have h1 := localConstantA_pos (by linarith) hp1
  have h2 : 0 < τ ^ 2 := by positivity
  have h3 : 0 < ‖deriv φ τ‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hd) p
  exact mul_pos (mul_pos h1 h2) h3

/-- `C₂ > 0` at a simple zero `τ ≠ 0`. -/
theorem localConstOne_pos {φ : ℂ → ℂ} {τ : ℝ} (hτ : τ ≠ 0) (hd : deriv φ τ ≠ 0) :
    0 < localConstOne φ τ := by
  unfold localConstOne
  have h2 : 0 < τ ^ 2 := by positivity
  exact mul_pos (mul_pos two_pos h2) (norm_pos_iff.2 hd)

/-- `C₃ > 0` (and in particular the integral converges) at a zero `τ` when `p > 1`. -/
def LocalConstLargePosStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  0 < localConstLarge p φ τ

/-! ### The model integrals `J_p` -/

/-- The model integral `J_p(η) = ∫_{-r}^r |t|^p / (t - η) dt`. -/
def localJ (p r : ℝ) (η : ℂ) : ℂ :=
  ∫ t in (-r)..r, ((|t| ^ p : ℝ) : ℂ) / ((t : ℂ) - η)

/-- The elementary integral `A = 2 ∫₀^∞ v^p / (1 + v²) dv = π / cos(πp/2)`, valid for
`-1 < p < 1` (substitute `u = v²` to get a Beta integral, then use the reflection formula). -/
def LocalIntegralAStatement (p : ℝ) : Prop :=
  2 * ∫ v in Ioi (0 : ℝ), v ^ p / (1 + v ^ 2) = localConstantA p

/-- `J_p(η) = A i^{1-p} η^p + O(|η|)` as `η → 0` in `ℍ`, for `-1 < p < 1` and `r > 0` (the case
`0 < p < 1` of the proof of Lemma 3.2; the cases `-1 < p ≤ 0` are needed for `p > 1`). -/
def LocalJSmallStatement (p r : ℝ) : Prop :=
  (fun η : ℂ ↦ localJ p r η - localConstantA p * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

/-- `J_1(η) = 2 η log(1/η) + O(|η|)` as `η → 0` in `ℍ` (the "direct computation" for `p = 1`;
in fact `J_1(η) = η (log(r² - η²) - log(-η²))`). -/
def LocalJOneStatement (r : ℝ) : Prop :=
  (fun η : ℂ ↦ localJ 1 r η - 2 * η * Complex.log (1 / η)) =O[𝓝[upperHalfPlane] 0] fun η ↦ η

/-- The polynomial division step for `p > 1`: with `q = p - 2k > -1`,
`J_p(η) = P(η) + η^{2k} J_q(η)` where `P(η) = ∑_{j < 2k} η^j ∫_{-r}^r |t|^q t^{2k-1-j} dt`. -/
def LocalJDivisionStatement (p r : ℝ) (k : ℕ) : Prop :=
  ∀ η ∈ upperHalfPlane, localJ p r η =
    (∑ j ∈ Finset.range (2 * k),
      η ^ j * ∫ t in (-r)..r, ((|t| ^ (p - 2 * k) : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j)) +
    η ^ (2 * k) * localJ (p - 2 * k) r η

/-! ### Lemma 3.2 -/

/-- (3.9) `eq:vert`: `G_p(τ + iy) → 0` as `y → 0⁺` at a real zero `τ`. The proof uses the
orthogonality relation (1.2) at `τ` (implicit in the paper). -/
def VerticalLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (fun y : ℝ ↦ cauchyG p φ (τ + y * I)) (𝓝[>] 0) (𝓝 0)

/-- `G_p(τ + η) → 0` as `η → 0` in `ℍ` (unrestricted approach), at a real zero `τ`. -/
def LocalZeroLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (fun η : ℂ ↦ cauchyG p φ (τ + η)) (𝓝[upperHalfPlane] 0) (𝓝 0)

/-- (3.6) `eq:smallp`, `0 < p < 1`: `G_p(τ + η) = C₁ i^{1-p} η^p + O(|η|)` as `η → 0` in `ℍ`. -/
def LocalExpansionSmallStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG p φ (τ + η) - localConstSmall p φ τ * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

/-- (3.7) `eq:pone`, `p = 1`: `G_1(τ + η) = C₂ η log(1/η) + O(|η|)` as `η → 0` in `ℍ`. -/
def LocalExpansionOneStatement (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG 1 φ (τ + η) - localConstOne φ τ * η * Complex.log (1 / η))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

/-- (3.8) `eq:largep`, `p > 1`: `G_p(τ + η) = C₃ η + o(|η|)` as `η → 0` in `ℍ`. -/
def LocalExpansionLargeStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG p φ (τ + η) - localConstLarge p φ τ * η)
    =o[𝓝[upperHalfPlane] 0] fun η ↦ η

/-- `G_p` extends continuously to the closed upper half-plane: at non-zeros of `φ` by
`CauchyContinuationStatement`, at the zeros by `LocalZeroLimitStatement`. -/
def CauchyBoundaryContinuityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, ∃ c : ℂ, Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)

end PWExtremals
