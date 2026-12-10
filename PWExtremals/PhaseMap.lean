/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.PeriodicMap
public import PWExtremals.ImageDomain

/-!
# The phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p`

Section 6.2 of the paper (tex lines 980–1038): the phase map `ϱ_p` on its domain
`Ω_p = {z ∈ ℍ : Ψ_p(z) ∈ Σ_p}` (the source writes `Δ_p` here, which would give all of `ℍ`),
Lemma 6.3 (the quadrant outside the disc of radius `a_p` lies in `Ω_p`), Lemma 6.4
(`lem:distort`, the distortion of the identity along the imaginary axis), the representation
(6.5) `ϱ_p = z + 1/2 - 1/p + K + R` with the odd Laurent series (6.6), and Lemma 6.5
(`lem:Laplace`, the interface `LaplaceRepresentation`).

Proved here: `isPhaseMap_phaseMap` (the phase map exists as soon as `Υ_p(ℍ) = Σ_p`),
`isOpen_phaseDomain`, `LaplaceRepresentation.phaseRealOnRay` (a real kernel makes `ϱ_p` real on
`(a, ∞)`) and `LaplaceEntire.laplaceRepresentation`; that the right half-plane lies in `Σ_p` is
`mem_periodicDomain_of_re_pos` in `ImageDomain`. The analytic continuation steps (Schwarz
reflection, `SchwarzReflectionInput` in `PWExtremals.Inputs`, and the boundary correspondence)
are recorded as statements; the passage from (6.5)–(6.6) to Lemma 6.5
(`LaplaceFromSplittingStatement`) and its three ingredients are self-contained and formalizable
with current Mathlib. Equation (4.4) enters as the interface `ImagAxisPhaseStatement`
(supplied by `imagAxisPhase_of_even` of `Uniqueness`).

Two statements are additions of the formalization: `TipPreimageStatement` (existence of the
point `a_p` of Lemma 6.3) and `PhaseQuadrantAsymptoticStatement`, uniform asymptotics of `ϱ_p`
up to the imaginary axis, which §8 uses without proof (a gap of the source).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### The phase map and its domain -/

/-- The domain `Ω_p = {z ∈ ℍ : Ψ_p(z) ∈ Σ_p}` of the phase map. -/
def phaseDomain (p : ℝ) (W : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ upperHalfPlane ∧ shiftedMap p W z ∈ periodicDomain p}

/-- The phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p`, with the inverse of `Υ_p` taken on `ℍ`. Its values are
meaningful on `phaseDomain p W`. -/
def phaseMap (p : ℝ) (W Υ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Function.invFunOn Υ upperHalfPlane (shiftedMap p W z)

/-- If `Υ_p(ℍ) = Σ_p`, then `phaseMap p W Υ` is a phase map on `phaseDomain p W`. -/
theorem isPhaseMap_phaseMap {p : ℝ} {W Υ : ℂ → ℂ} (h : PeriodicImage p Υ) :
    IsPhaseMap p W Υ (phaseMap p W Υ) (phaseDomain p W) := by
  have hex : ∀ z ∈ phaseDomain p W, ∃ w ∈ upperHalfPlane, Υ w = shiftedMap p W z := by
    intro z hz
    have hz' : shiftedMap p W z ∈ Υ '' upperHalfPlane := by
      rw [h.2]
      exact hz.2
    obtain ⟨w, hw, hwz⟩ := hz'
    exact ⟨w, hw, hwz⟩
  exact
    { subset := fun z hz ↦ hz.1
      mapsTo := fun z hz ↦ Function.invFunOn_mem (hex z hz)
      comp_eq := fun z hz ↦ Function.invFunOn_eq (hex z hz) }

/-- `Ω_p` is open: `Ψ_p` is continuous on the open set `ℍ` and `Σ_p` is open. -/
theorem isOpen_phaseDomain {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) : IsOpen (phaseDomain p W) :=
  hW.differentiableOn_shiftedMap.continuousOn.isOpen_inter_preimage isOpen_upperHalfPlane
    (isOpen_periodicDomain hp)

/-- `Ω_p` is open and the phase map is holomorphic on it (inverse function theorem for the
univalent `Υ_p`, `Υ_p' = pℓ_p/H_p ≠ 0`, together with the open mapping theorem). Openness is
`isOpen_phaseDomain`. Used by the amplitude identity of §7.1 (`Amplitudes`). -/
def PhaseMapHolomorphicStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsNormalizedPrimitive p φ W → IsPeriodicPrimitive p Υ →
    PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    IsOpen (phaseDomain p W) ∧ DifferentiableOn ℂ ρ (phaseDomain p W)

/-! ### Lemma 6.3 and the case `p ≥ 3/2` -/

/-- The remark before Lemma 6.3: for `p ≥ 3/2` the first quadrant together with the positive
imaginary axis, `{Re z ≥ 0, Im z > 0}`, lies in `Ω_p`. Uses `Im Ψ_p(iy) = π/2` (eq. (4.4),
supplied by `Uniqueness`) and `Ψ_p(ℍ) = Δ_p` (Theorem 3.6). -/
def PhaseDomainThreeHalvesStatement (p : ℝ) : Prop :=
  3 / 2 ≤ p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W

/-- Existence of `a_p`: the boundary point of `(0, τ_1)` where `θ_p = π/2`, i.e.
`Ψ_p(a_p + i0) = -iπ/2` (from Lemma 3.5 / Group C's `BoundaryArcStatement` with `n = 0`,
`θ = π/2`, since `arcPoint p 0 (π/2) = -iπ/2`). The source writes `Ψ_p(a_p) = -iπ/2` for this
boundary value. -/
def TipPreimageStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ∃ a : ℝ, 0 < a ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I)))

/-- Lemma 6.3: if `a = a_p > 0` is the boundary point with `Ψ_p(a_p) = -iπ/2`, then
`{z : Re z ≥ 0, Im z > 0, |z| ≥ a_p} ⊆ Ω_p`. The source states `|z| > a_p`; the closed
version, which its proof gives (`Re Ψ_p(i a_p) > 0`), is needed for the bound on `ω` at
`t = a_p` (notebook). -/
def PhaseDomainQuadrantStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W : ℂ → ℂ) (a : ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W

/-! ### Lemma 6.4 -/

/-- Lemma 6.4 (`lem:distort`): along the imaginary axis,
`ϱ_p(iy) = 1/2 - 1/p + O(e^{-(2-ε)π y}) + i (y + o(y))` as `y → +∞`, the two error terms being
real. The points `iy` lie in `Ω_p` for large `y`. Uses Lemma 5.2 (`CorrectionLimit`) and
`Im Ψ_p(iy) = π/2` (eq. (4.4)). -/
def PhaseDistortionStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    (∀ᶠ y : ℝ in atTop, (y : ℂ) * I ∈ phaseDomain p W) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - (1 / 2 - 1 / p)| ≤ C * Real.exp (-((2 - ε) * Real.pi * y))) ∧
    Tendsto (fun y : ℝ ↦ (ρ (y * I)).im / y) atTop (𝓝 1)

/-! ### Schwarz reflection and the real-axis behaviour of `ϱ_p` -/

/-- The claim of tex line 993 and the abstract: at every `x > a_p` the phase map has a real
boundary value from `ℍ`, equal to `n` at the zero `x = τ_n` (`ϱ_p(τ_n) = n`), because
`(τ_n, τ_{n+1})` and `(n, n + 1)` are mapped by `Ψ_p` and `Υ_p` onto the same arc of `∂S_n^+`. -/
def PhaseRealBoundaryStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ ρ : ℂ → ℂ) (a : ℝ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto ρ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)) ∧
      ∀ n : ℕ, 1 ≤ n → τ n = x → r = n

/-! ### The representation (6.5)–(6.6) -/

/-- The correction term `K(z) = (1/π) ∫_{|t| > a} ω(t) / (z - it) dt` of (6.5) for an even
density `ω`, written as `(2/π) ∫_{t > a} z ω(t) / (z² + t²) dt`. -/
def phaseCorrectionK (a : ℝ) (ω : ℝ → ℝ) (z : ℂ) : ℂ :=
  2 / Real.pi * ∫ t in Ioi a, z * (ω t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)

/-- The cosine transform `(2/π) ∫_{t > a} ω(t) cos(t ξ) dt`, the Laplace density of
`phaseCorrectionK a ω`. -/
def phaseCosineTransform (a : ℝ) (ω : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  2 / Real.pi * ∫ t in Ioi a, (ω t : ℂ) * Complex.cos (t * ξ)

/-- The Borel transform `Σ_k c_k ξ^{2k} / (2k)!` of the odd Laurent series
`Σ_k c_k z^{-2k-1}`; its Laplace transform is that series. -/
def oddBorel (c : ℕ → ℝ) (ξ : ℂ) : ℂ :=
  ∑' k : ℕ, (c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)

/-- The representation (6.5)–(6.6) on `{Re z > a, Im z > 0}`:
`ϱ(z) = z + 1/2 - 1/p + K(z) + Σ_k c_k z^{-2k-1}`, where `ω(t) = Re ϱ(it) - 1/2 + 1/p` decays
like `e^{-(2π - ε) t}` and the odd Laurent series converges absolutely for `|z| > a`. -/
def PhaseSplitting (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ (ω : ℝ → ℝ) (c : ℕ → ℝ),
    ContinuousOn ω (Ioi a) ∧
    (∀ t > a, ω t = (ρ (t * I)).re - (1 / 2 - 1 / p)) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t))) ∧
    (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) ∧
    ∀ z : ℂ, 0 < z.im → a < z.re →
      ρ z = z + 1 / 2 - 1 / p + phaseCorrectionK a ω z + ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- Equations (6.5)–(6.6): the phase map has the representation `PhaseSplitting p a ρ` with
`a = a_p` the point of Lemma 6.3. -/
def PhaseSplittingStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ ρ : ℂ → ℂ) (a : ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    PhaseSplitting p a ρ

/-- **Gap of the source (used in §8, tex 1303–1311; stated nowhere in §6).** Uniform asymptotics
of the phase map up to the imaginary axis: `ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)` and
`ϱ_p'(z) = 1 + O(1/|z|)` on `{Re z ≥ 0, Im z > 0, |z| ≥ R}`, which lies in `Ω_p` for large `R`
(Lemma 6.3); in particular `Im ϱ_p(iy) = y + O(1/y)`. Lemma 6.4 gives only
`Im ϱ_p(iy) = y + o(y)`, and `PhaseSplitting` covers only `Re z > a`. Expected proof: (6.5)–(6.6)
on `{Re z ≥ 0, |z| > a_p}`, where the odd Laurent series is `O(1/|z|)` and `K` is the Cauchy
integral of the real-analytic, exponentially decaying density `ω`. Needed for the bound
`|J_p(z)| ≤ C |z|^{-2/p} e^{-π Im z}` in `ContourKernelStatement` (`Positivity`). The values of
`ρ` and `deriv ρ` there are determined by `IsPhaseMap`, since `Ω_p` is open and `Υ_p` is
injective. -/
def PhaseQuadrantAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W → IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    IsPhaseMap p W Υ ρ (phaseDomain p W) →
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → R ≤ ‖z‖ →
      z ∈ phaseDomain p W ∧ ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ C / ‖z‖ ∧
        ‖deriv ρ z - 1‖ ≤ C / ‖z‖

/-! ### Self-contained ingredients of Lemma 6.5 -/

/-- The Laplace transform of the cosine: `∫₀^∞ e^{-zξ} cos(tξ) dξ = z / (z² + t²)` for
`Re z > 0`. -/
def LaplaceCosineStatement : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ t : ℝ,
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * Complex.cos (t * ξ) = z / (z ^ 2 + (t : ℂ) ^ 2)

/-- Proof of `LaplaceCosineStatement`: split `cos` into exponentials and use
`integral_exp_mul_complex_Ioi`. -/
theorem laplaceCosineStatement : LaplaceCosineStatement := by
  intro z hz t
  have h1 : (-z + t * I).re < 0 := by simp only [add_re, neg_re, mul_re, ofReal_re, I_re,
    mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith
  have h2 : (-z - t * I).re < 0 := by simp only [sub_re, neg_re, mul_re, ofReal_re, I_re,
    mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero]; linarith
  have e : ∀ ξ : ℝ, Complex.exp (-z * ξ) * Complex.cos (t * ξ) =
      (Complex.exp ((-z + t * I) * ξ) + Complex.exp ((-z - t * I) * ξ)) / 2 := by
    intro ξ
    rw [Complex.cos, show (-z + t * I) * ξ = -z * ξ + t * ξ * I by ring,
      show (-z - t * I) * ξ = -z * ξ + -(t * ξ) * I by ring, Complex.exp_add, Complex.exp_add]
    ring_nf
  simp_rw [e]
  rw [integral_div, integral_add (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have ha : -z + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [zero_re] at this; linarith
  have hb : -z - t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [zero_re] at this; linarith
  have hc : z ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    have : z ^ 2 + (t : ℂ) ^ 2 = (-z + t * I) * (-z - t * I) := by
      ring_nf; simp [Complex.I_sq]
    rw [this]; exact mul_ne_zero ha hb
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- The Borel–Laplace identity `∫₀^∞ ξ^n / n! e^{-zξ} dξ = z^{-n-1}` for `Re z > 0`. -/
def BorelLaplaceStatement : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ n : ℕ,
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * ((ξ : ℂ) ^ n / (n.factorial : ℂ)) =
      1 / z ^ (n + 1)

/-- Odd Laurent series (6.6): a function holomorphic on `{|z| > a}`, of size `o(|z|)` at
infinity, real on the real axis and purely imaginary on the imaginary axis (in the reflected
forms below) is an odd Laurent series `Σ_k c_k z^{-2k-1}` with real coefficients. -/
def OddLaurentStatement : Prop :=
  ∀ (a : ℝ) (R : ℂ → ℂ), 0 < a → DifferentiableOn ℂ R {z | a < ‖z‖} →
    R =o[Bornology.cobounded ℂ] (fun z ↦ z) →
    (∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z)) →
    (∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z)) →
    ∃ c : ℕ → ℝ, (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) ∧
      ∀ z : ℂ, a < ‖z‖ → R z = ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- The Borel transform of an odd Laurent series converging for `|z| > a` is an even entire
function of exponential type at most `a` whose Laplace transform is the series. -/
def OddBorelStatement : Prop :=
  ∀ (a : ℝ) (c : ℕ → ℝ), 0 ≤ a → (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) →
    Differentiable ℂ (oddBorel c) ∧ (∀ ξ, oddBorel c (-ξ) = oddBorel c ξ) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖oddBorel c ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) ∧
    ∀ z : ℂ, a < z.re →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * oddBorel c ξ =
        ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- The cosine transform of a density decaying like `e^{-(2π - ε) t}` is even, holomorphic
and bounded on closed substrips of `|Im ξ| < 2π`, and its Laplace transform is the
correction term `K`. -/
def CosineTransformStatement : Prop :=
  ∀ (a : ℝ) (ω : ℝ → ℝ), 0 ≤ a → ContinuousOn ω (Ioi a) →
    (∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t))) →
    DifferentiableOn ℂ (phaseCosineTransform a ω) {ξ | |ξ.im| < 2 * Real.pi} ∧
    (∀ ξ, phaseCosineTransform a ω (-ξ) = phaseCosineTransform a ω ξ) ∧
    (∀ δ, δ < 2 * Real.pi → ∃ C : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖phaseCosineTransform a ω ξ‖ ≤ C) ∧
    ∀ z : ℂ, 0 < z.re →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * phaseCosineTransform a ω ξ =
        phaseCorrectionK a ω z

/-- From (6.5)–(6.6) to (6.7): a map with the representation `PhaseSplitting p a ρ` agrees on
`{Re z > a, Im z > 0}` with a map having the Laplace representation of Lemma 6.5 (with real
kernel). -/
def LaplaceFromSplittingStatement (p : ℝ) : Prop :=
  ∀ (a : ℝ) (ρ : ℂ → ℂ), 0 ≤ a → PhaseSplitting p a ρ →
    ∃ ρ' : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → a < z.re → ρ' z = ρ z) ∧
      LaplaceRepresentation p a ρ'

/-! ### Lemma 6.5 -/

/-- Lemma 6.5 (`lem:Laplace`): there are `a > 0` and a map `ρ` which is a phase map on `Ω_p`
and has the Laplace representation (6.7), with a kernel real on the real axis, on
`{Re z > a}` (there `ρ` is the analytic continuation of `ϱ_p`); this is the interface
`LaplaceRepresentation`. -/
def LaplaceRepresentationStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧ LaplaceRepresentation p a ρ

/-- `ϱ_p` is real on the ray `(a, ∞)` (§6: "`ϱ_p` is real on the real line"); a property of
the continued phase map, since `IsPhaseMap` only covers points of `ℍ`. -/
def PhaseRealOnRay (ρ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ x : ℝ, a < x → (ρ (x : ℂ)).im = 0

/-- A Laplace representation with a real kernel forces `ϱ` to be real on `(a, ∞)`. -/
theorem LaplaceRepresentation.phaseRealOnRay {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) : PhaseRealOnRay ρ a := by
  obtain ⟨B, -, -, hconj, -, hρ⟩ := h
  intro x hx
  have hx' : a < (x : ℂ).re := by simpa using hx
  rw [hρ x hx']
  have hreal : ∀ ξ : ℝ, starRingEnd ℂ (Complex.exp (-(x : ℂ) * ξ) * B ξ) =
      Complex.exp (-(x : ℂ) * ξ) * B ξ := by
    intro ξ
    rw [map_mul, ← hconj, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hint : starRingEnd ℂ (∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ) =
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ := by
    rw [← integral_conj]
    simp_rw [hreal]
  have him := Complex.conj_eq_iff_im.mp hint
  rw [add_im, him]
  simp

/-- `ϱ_p(τ_n) = n` for all large `n` (abstract of the paper, §6): `(τ_n, τ_{n+1})` and
`(n, n + 1)` have the same image arc under `Ψ_p` and `Υ_p`. A property of the continued phase
map, since `IsPhaseMap` only covers points of `ℍ`. -/
def PhaseInterpolation (ρ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ρ (τ n : ℂ) = n

/-- The package used by §§7–9: the continued phase map `ρ` is a phase map on `Ω_p ⊇`
`{Re z ≥ 0, Im z > 0, |z| > a}` (Lemma 6.3), has the Laplace representation of Lemma 6.5,
is real on `(a, ∞)` (`PhaseRealOnRay`) and interpolates the zeros, `ϱ_p(τ_n) = n` for large
`n` (`PhaseInterpolation`). -/
def PhaseContinuationStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ phaseDomain p W ∧
      LaplaceRepresentation p a ρ ∧ PhaseRealOnRay ρ a ∧ PhaseInterpolation ρ τ

/-! ### The resonant case `2/p ∈ ℤ` -/

/-- The claim "when `2/p` is an integer, `K ≡ 0`" after (6.5): then `Re ϱ_p(iy) = 1/2 - 1/p`
exactly at every point `iy` of `Ω_p`, because `Υ_p` maps the line `Re w = 1/2 - 1/p ∈ ½ℤ`
into the line `Im w = π/2`, which contains `Ψ_p(iℝ₊)`. -/
def PhaseAxisResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ W Υ ρ : ℂ → ℂ,
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ phaseDomain p W → (ρ (y * I)).re = 1 / 2 - 1 / p

/-- Laplace representation with an entire, even density of exponential type at most `a`, real
on the real axis: the form of Lemma 6.5 when `K ≡ 0` (used for the last assertion of
Theorem 1.3). -/
def LaplaceEntire (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ)) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- An entire Laplace density gives the interface `LaplaceRepresentation`, with the same
kernel. -/
theorem LaplaceEntire.laplaceRepresentation {p a : ℝ} {ρ : ℂ → ℂ} (ha : 0 ≤ a)
    (h : LaplaceEntire p a ρ) : LaplaceRepresentation p a ρ := by
  obtain ⟨B, hd, hev, hconj, hb, hρ⟩ := h
  refine ⟨B, hd.differentiableOn, hev, hconj, fun ε hε δ _ _ ↦ ?_, hρ⟩
  obtain ⟨C, hC⟩ := hb ε hε
  refine ⟨max C 0 * Real.exp ((a + ε) * δ), fun ξ hξ ↦ ?_⟩
  have hn : ‖ξ‖ ≤ |ξ.re| + δ := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
  have _hae : 0 ≤ a + ε := by linarith
  calc ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖) := hC ξ
    _ ≤ max C 0 * Real.exp ((a + ε) * (|ξ.re| + δ)) := by
        gcongr
        · exact le_max_left _ _
    _ = max C 0 * Real.exp ((a + ε) * δ) * Real.exp ((a + ε) * |ξ.re|) := by
        rw [mul_add, Real.exp_add]; ring

/-- Lemma 6.5 in the resonant case `2/p ∈ ℤ`: the density `B` can be taken entire of
exponential type at most `a` (and then `LaplaceEntire.laplaceRepresentation` gives the interface
`LaplaceRepresentation` with the same kernel). -/
def LaplaceRepresentationResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧ LaplaceEntire p a ρ

end PWExtremals
