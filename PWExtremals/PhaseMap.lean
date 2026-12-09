/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.PeriodicMap

/-!
# The phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p`

Section 6.2 of the paper (tex lines 980–1038): the phase map `ϱ_p` on its domain
`Ω_p = {z ∈ ℍ : Ψ_p(z) ∈ Σ_p}` (the source writes `Δ_p` here, which would give all of `ℍ`),
Lemma 6.3 (the quadrant outside the disc of radius `a_p` lies in `Ω_p`), Lemma 6.4
(`lem:distort`, the distortion of the identity along the imaginary axis), the representation
(6.5) `ϱ_p = z + 1/2 - 1/p + K + R` with the odd Laurent series (6.6), and Lemma 6.5
(`lem:Laplace`, the interface `LaplaceRepresentation`).

Proved here: `isPhaseMap_phaseMap` (the phase map exists as soon as `Υ_p(ℍ) = Σ_p`) and
`mem_periodicDomain_of_zero_lt_re` (the right half-plane lies in `Σ_p`). The analytic
continuation steps (Schwarz reflection, boundary correspondence) are recorded as statements;
the passage from (6.5)–(6.6) to Lemma 6.5 (`LaplaceFromSplittingStatement`) and its three
ingredients are self-contained and formalizable with current Mathlib.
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

/-- Every point of the open right half-plane lies in `Σ_p`: the pockets `S_n^+` lie in
`{Re w ≤ 0}`. -/
theorem mem_periodicDomain_of_zero_lt_re (p : ℝ) {w : ℂ} (hw : 0 < w.re) :
    w ∈ periodicDomain p := by
  simp only [periodicDomain, pocketPlus, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
  rintro n ⟨h1, h2, h3⟩
  have hexp : Real.pi * (1 + p * n) = Real.pi + Real.pi * p * n := by ring
  have hpos : 0 < Real.sin (w.im + Real.pi * (1 + p * n)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hexp]) (by linarith [hexp])
  have hlog : Real.log (Real.sin (w.im + Real.pi * (1 + p * n))) ≤ 0 :=
    Real.log_nonpos hpos.le (Real.sin_le_one _)
  linarith

/-! ### Lemma 6.3 and the case `p ≥ 3/2` -/

/-- The remark before Lemma 6.3: for `p ≥ 3/2` the closed first quadrant (minus `0`) lies in
`Ω_p`. Uses `Im Ψ_p(iy) = π/2` (eq. (4.4), supplied by `Uniqueness`) and
`Ψ_p(ℍ) = Δ_p` (Theorem 3.6). -/
def PhaseDomainThreeHalvesStatement (p : ℝ) : Prop :=
  3 / 2 ≤ p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W

/-- Lemma 6.3: if `a = a_p > 0` is the boundary point with `Ψ_p(a_p) = -iπ/2`, then
`{z : Re z ≥ 0, Im z > 0, |z| > a_p} ⊆ Ω_p`. -/
def PhaseDomainQuadrantStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W : ℂ → ℂ) (a : ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ phaseDomain p W

/-! ### Lemma 6.4 -/

/-- Lemma 6.4 (`lem:distort`): along the imaginary axis,
`ϱ_p(iy) = 1/2 - 1/p + O(e^{-(2-ε)π y}) + i (y + o(y))` as `y → +∞`, the two error terms being
real. The points `iy` lie in `Ω_p` for large `y`. Uses Lemma 5.2 (`CorrectionLimit`) and
`Im Ψ_p(iy) = π/2` (eq. (4.4)). -/
def PhaseDistortionStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    (∀ᶠ y : ℝ in atTop, (y : ℂ) * I ∈ phaseDomain p W) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - (1 / 2 - 1 / p)| ≤ C * Real.exp (-((2 - ε) * Real.pi * y))) ∧
    Tendsto (fun y : ℝ ↦ (ρ (y * I)).im / y) atTop (𝓝 1)

/-! ### Schwarz reflection and the real-axis behaviour of `ϱ_p` -/

/-- External input: the Schwarz reflection principle [Ahlfors, *Complex Analysis*, §4.6.5].
If `U` is open and symmetric about `ℝ`, `f` is holomorphic on `U ∩ ℍ`, continuous on
`U ∩ {Im z ≥ 0}` and real on `U ∩ ℝ`, then `f` extended by `z ↦ \overline{f(z̄)}` is holomorphic
on `U`. (Provable from Mathlib's Morera theorem on discs; the reflection in `iℝ` is the
rotated case.) -/
def SchwarzReflectionInput : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → (∀ z ∈ U, starRingEnd ℂ z ∈ U) →
    DifferentiableOn ℂ f (U ∩ upperHalfPlane) → ContinuousOn f (U ∩ {z | 0 ≤ z.im}) →
    (∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0) →
    DifferentiableOn ℂ (fun z ↦ if 0 ≤ z.im then f z else starRingEnd ℂ (f (starRingEnd ℂ z))) U

/-- The claim of tex line 993 and the abstract: at every `x > a_p` the phase map has a real
boundary value from `ℍ`, equal to `n` at the zero `x = τ_n` (`ϱ_p(τ_n) = n`), because
`(τ_n, τ_{n+1})` and `(n, n + 1)` are mapped by `Ψ_p` and `Υ_p` onto the same arc of `∂S_n^+`. -/
def PhaseRealBoundaryStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ ρ : ℂ → ℂ) (a : ℝ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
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
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    PhaseSplitting p a ρ

/-! ### Lemma 6.5 with a real kernel -/

/-- The Laplace representation of Lemma 6.5 with, in addition, a kernel `B` that is real on
the real axis (`B(ξ̄) = \overline{B(ξ)}`), as used in the proof of Lemma 7.1 ("since both `B`
and `B₁` are real"). The interface `LaplaceRepresentation` omits the reality condition. -/
def LaplaceRepresentationReal (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi} ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ)) ∧
    (∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
      ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- A real Laplace representation is a Laplace representation. -/
theorem LaplaceRepresentationReal.laplaceRepresentation {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentationReal p a ρ) : LaplaceRepresentation p a ρ := by
  obtain ⟨B, hB, heven, -, hbound, hρ⟩ := h
  exact ⟨B, hB, heven, hbound, hρ⟩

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
`{Re z > a, Im z > 0}` with a map having the (real) Laplace representation of Lemma 6.5. -/
def LaplaceFromSplittingStatement (p : ℝ) : Prop :=
  ∀ (a : ℝ) (ρ : ℂ → ℂ), 0 ≤ a → PhaseSplitting p a ρ →
    ∃ ρ' : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → a < z.re → ρ' z = ρ z) ∧
      LaplaceRepresentationReal p a ρ'

/-! ### Lemma 6.5 -/

/-- Lemma 6.5 (`lem:Laplace`): there are `a > 0` and a map `ρ` which is a phase map on `Ω_p`
and has the (real) Laplace representation (6.7) on `{Re z > a}` (there `ρ` is the analytic
continuation of `ϱ_p`). The interface form follows by
`LaplaceRepresentationReal.laplaceRepresentation`. -/
def LaplaceRepresentationStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧ LaplaceRepresentationReal p a ρ

/-- The package used by §§7–9: the continued phase map `ρ` is a phase map on `Ω_p ⊇`
`{Re z ≥ 0, Im z > 0, |z| > a}` (Lemma 6.3), has the real Laplace representation of Lemma 6.5,
is real on `(a, ∞)` and interpolates the zeros, `ϱ_p(τ_n) = n` for large `n` (abstract;
`(τ_n, τ_{n+1})` and `(n, n + 1)` have the same image arc). -/
def PhaseContinuationStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ phaseDomain p W ∧
      LaplaceRepresentationReal p a ρ ∧ (∀ x : ℝ, a < x → (ρ x).im = 0) ∧
      ∀ᶠ n : ℕ in atTop, ρ (τ n) = n

/-! ### The resonant case `2/p ∈ ℤ` -/

/-- The claim "when `2/p` is an integer, `K ≡ 0`" after (6.5): then `Re ϱ_p(iy) = 1/2 - 1/p`
exactly at every point `iy` of `Ω_p`, because `Υ_p` maps the line `Re w = 1/2 - 1/p ∈ ½ℤ`
into the line `Im w = π/2`, which contains `Ψ_p(iℝ₊)`. -/
def PhaseAxisResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ W Υ ρ : ℂ → ℂ,
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ phaseDomain p W → (ρ (y * I)).re = 1 / 2 - 1 / p

/-- Laplace representation with an entire density of exponential type at most `a`: the form
of Lemma 6.5 when `K ≡ 0` (used for the last assertion of Theorem 1.3). -/
def LaplaceEntire (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- Lemma 6.5 in the resonant case `2/p ∈ ℤ`: the density `B` can be taken entire of
exponential type at most `a`. -/
def LaplaceRepresentationResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      LaplaceRepresentationReal p a ρ ∧ LaplaceEntire p a ρ

end PWExtremals
