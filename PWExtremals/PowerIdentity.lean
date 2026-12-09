/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.CauchyTransform
public import PWExtremals.DifferentialEquation
public import PWExtremals.LocalCauchy
public import PWExtremals.Univalence

/-!
# The map `W_p`, the power identity and the boundary values

Section 3.3 of the paper (tex lines 492–563): the primitive `W_p` of `𝓜_p / G_p`, Lemma 3.4
(`u:lem:W-identity`), the boundary relations (3.16)–(3.18) and Lemma 3.5 (`lem:thetaV`).

* `UpperHalfPlanePrimitiveStatement`, `NormalizedPrimitiveExistsStatement`: existence of `W_p`
  (`IsNormalizedPrimitive` in `Objects`); `IsNormalizedPrimitive.eqOn`: its uniqueness.
* `LogFormulaStatement`: `W_p = p log φ + 2 log z - log G_p + log 𝓜_p` on `ℍ` (the shifted form of
  (4.3) `eq:L-formula`), and `powerIdentity_of_logFormula`: it implies (3.14)
  `u:eq:power-identity` (the interface `PowerIdentity`).
* `PrimitiveContinuationStatement`, `BoundaryRelationStatement`: continuation of `W_p` across
  intervals avoiding `0` and the zeros, and (3.15) `u:eq:boundary-mod`:
  `e^{U_p} = (𝓜_p/π) sin θ_p`, `V_p' = -θ_p' < 0`.
* `AroundZeroStatement`: (3.16) `eq:aroundzero` (corrected: `θ⁻(0) = V⁻(0) = π`).
* `PositiveIntervalStatement`, `NegativeIntervalStatement`: `V_p + θ_p = -πpn` on
  `(τ_n, τ_{n+1})` and `V_p + θ_p = π(2 + pn)` on `(τ_{-n-1}, τ_{-n})`.
* `ZeroArgLimitStatement`, `ZeroImWLimitStatement`: Lemma 3.5, with the reflection relation
  `V^±(τ_{-n}) = π - V^∓(τ_n)`.
* `ZeroLimitExistsStatement`, `ZeroCornerLimitStatement`: for `0 < p < 1`, `W_p` has a limit
  at every real zero as `z → τ` in `ℍ`, and the zeros are mapped to the corners (consequence of
  Lemma 3.2, (3.6), and Lemma 3.5; implicit in the source).
* `BoundaryCurveStatement`: the boundary curves (3.17) `eq:boundary1`, (3.18) `eq:boundary2` and
  their reflections.

The univalence of `W_p` is `IsNormalizedPrimitive.injOn` in `Univalence`. The negative zeros are
enumerated as the positive zeros `σ` of `z ↦ φ(-z)`, so `τ_{-n} = -σ_n`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics
open scoped ComplexConjugate

/-! ### Existence and uniqueness of `W_p` -/

/-- Every holomorphic function on `ℍ` has a primitive (`ℍ` is the increasing union of the discs
`ball (R I) R`, on each of which `DifferentiableOn.isExactOn_ball` applies). -/
def UpperHalfPlanePrimitiveStatement : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlane →
    ∃ F : ℂ → ℂ, ∀ z ∈ upperHalfPlane, HasDerivAt F (f z) z

/-- Existence of the normalized primitive `W_p` of `𝓜_p / G_p` (definition (3.13) `u:eq:W`). -/
def NormalizedPrimitiveExistsStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W

/-- The normalization (3.13) `u:eq:W` in the paper's form `W_p(z) = log z + O(z)` as `z → 0`
in `ℍ`. -/
def NormalizedPrimitiveBigOStatement (W : ℂ → ℂ) : Prop :=
  (fun z ↦ W z - Complex.log z) =O[𝓝[upperHalfPlane] 0] fun z ↦ z

/-- **Uniqueness of `W_p`**: two normalized primitives of `𝓜_p / G_p` agree on `ℍ`. -/
theorem IsNormalizedPrimitive.eqOn {p : ℝ} {φ W₁ W₂ : ℂ → ℂ}
    (h₁ : IsNormalizedPrimitive p φ W₁) (h₂ : IsNormalizedPrimitive p φ W₂) :
    EqOn W₁ W₂ upperHalfPlane := by
  have hd₁ : DifferentiableOn ℂ W₁ upperHalfPlane := fun z hz ↦
    (h₁.hasDerivAt z hz).differentiableAt.differentiableWithinAt
  have hd₂ : DifferentiableOn ℂ W₂ upperHalfPlane := fun z hz ↦
    (h₂.hasDerivAt z hz).differentiableAt.differentiableWithinAt
  have hderiv : EqOn (deriv W₁) (deriv W₂) upperHalfPlane := fun z hz ↦ by
    rw [(h₁.hasDerivAt z hz).deriv, (h₂.hasDerivAt z hz).deriv]
  obtain ⟨a, ha⟩ := isOpen_upperHalfPlane.exists_eq_add_of_deriv_eq
    convex_upperHalfPlane.isPreconnected hd₁ hd₂ hderiv
  have hlim : Tendsto (fun z ↦ (W₁ z - Complex.log z) - (W₂ z - Complex.log z))
      (𝓝[upperHalfPlane] 0) (𝓝 (0 - 0)) := h₁.tendsto_sub_log.sub h₂.tendsto_sub_log
  have hconst : Tendsto (fun z ↦ (W₁ z - Complex.log z) - (W₂ z - Complex.log z))
      (𝓝[upperHalfPlane] 0) (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [ha hz]
    ring
  have : (𝓝[upperHalfPlane] (0 : ℂ)).NeBot := by
    simpa using nhdsWithin_upperHalfPlane_neBot 0
  have ha0 : a = 0 := by simpa using tendsto_nhds_unique hconst hlim
  intro z hz
  simp [ha hz, ha0]

/-! ### The power identity -/

/-- Existence of the branch `L = log φ` on `ℍ` with `L(z) → 0` as `z → 0` (requires `φ ≠ 0` on
`ℍ`, i.e. real zeros, and `φ(0) = 1`). -/
def LogBranchExistsStatement (φ : ℂ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, IsLogBranch φ L

/-- The logarithmic form of (3.14) `u:eq:power-identity`, equivalently (4.3) `eq:L-formula`
shifted by `log(𝓜_p/π)`: `W_p = p L + 2 log z - log G_p + log 𝓜_p` on `ℍ`, with principal
logarithms of `z` and `G_p` (both in `ℍ`). -/
def LogFormulaStatement (p : ℝ) (φ W L : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, W z =
    p * L z + 2 * Complex.log z - Complex.log (cauchyG p φ z) + (Real.log (extremalValue p) : ℂ)

/-- The logarithmic form implies the power identity (3.14) `u:eq:power-identity`. -/
theorem powerIdentity_of_logFormula {p : ℝ} {φ W L : ℂ → ℂ} (hL : IsLogBranch φ L)
    (hF : LogFormulaStatement p φ W L) (hM : 0 < extremalValue p)
    (hG : ∀ z ∈ upperHalfPlane, cauchyG p φ z ≠ 0) : PowerIdentity p φ W := by
  refine ⟨L, hL, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := fun h ↦ by simp [h, upperHalfPlane] at hz
  have hpL : (p : ℂ) * L z = W z - 2 * Complex.log z + Complex.log (cauchyG p φ z) -
      (Real.log (extremalValue p) : ℂ) := by
    rw [hF z hz]
    ring
  have h2 : Complex.exp (2 * Complex.log z) = z ^ 2 := by
    rw [show (2 : ℂ) * Complex.log z = ((2 : ℕ) : ℂ) * Complex.log z by norm_num,
      Complex.exp_nat_mul, Complex.exp_log hz0]
  have hMexp : Complex.exp (Real.log (extremalValue p) : ℂ) = (extremalValue p : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hM]
  rw [hpL, Complex.exp_sub, Complex.exp_add, Complex.exp_sub, h2, Complex.exp_log (hG z hz),
    hMexp]
  have hM' : (extremalValue p : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

/-! ### Boundary values of `W_p` -/

/-- Lemma 3.4: `W_p` continues analytically across every real point that is neither `0` nor a
zero of `φ`. -/
def PrimitiveContinuationStatement (φ W : ℂ → ℂ) : Prop :=
  ∀ x₀ : ℝ, x₀ ≠ 0 → φ x₀ ≠ 0 → ∃ r > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
    EqOn g W (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane)

/-- Lemma 3.4, boundary relations (3.15) `u:eq:boundary-mod` at a real point `x` that is
neither `0` nor a zero of `φ`: the boundary values `W_p(x + i0) = U_p(x) + i V_p(x)` exist,
`0 < θ_p(x) < π`, `e^{U_p(x)} = (𝓜_p/π) sin θ_p(x)`, and
`V_p'(x) = Im(𝓜_p / G_p(x + i0)) = -θ_p'(x) < 0`. -/
def BoundaryRelationStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 →
    Tendsto W (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue W x)) ∧
    0 < boundaryArg p φ x ∧ boundaryArg p φ x < Real.pi ∧
    Real.exp (boundaryValue W x).re = extremalValue p / Real.pi * Real.sin (boundaryArg p φ x) ∧
    ((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im < 0 ∧
    HasDerivAt (fun s : ℝ ↦ (boundaryValue W s).im)
      ((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im x ∧
    HasDerivAt (boundaryArg p φ)
      (-((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im) x

/-- (3.16) `eq:aroundzero`, corrected: `θ⁺(0) = V⁺(0) = 0` and `θ⁻(0) = V⁻(0) = π` (the source
prints `V⁺(0)` twice). -/
def AroundZeroStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  Tendsto (boundaryArg p φ) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (boundaryArg p φ) (𝓝[<] 0) (𝓝 Real.pi) ∧
  Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] 0) (𝓝 Real.pi)

/-- `V_p(x) + θ_p(x) = -π p n` on `(τ_n, τ_{n+1})`, `n ≥ 0` (`τ 0 = 0`), where `τ` enumerates the
positive zeros (`ZeroEnumeration φ τ`). This is the content of (3.17)–(3.18) and Lemma 3.5. -/
def PositiveIntervalStatement (p : ℝ) (φ W : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    (boundaryValue W x).im = -(Real.pi * p * n) - boundaryArg p φ x

/-- `V_p(x) + θ_p(x) = π (2 + p n)` on `(τ_{-n-1}, τ_{-n}) = (-σ_{n+1}, -σ_n)`, `n ≥ 0`, where `σ`
enumerates the positive zeros of `z ↦ φ(-z)` (`ZeroEnumeration (fun z ↦ φ (-z)) σ`). -/
def NegativeIntervalStatement (p : ℝ) (φ W : ℂ → ℂ) (σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (-σ (n + 1)) (-σ n),
    (boundaryValue W x).im = Real.pi * (2 + p * n) - boundaryArg p φ x

/-- Lemma 3.5, first assertion, at any real zero `τ` (of either sign):
`θ⁺(τ) = (π/2)(1 - min(1, p))` and `θ⁻(τ) = (π/2)(1 + min(1, p))`. -/
def ZeroArgLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (boundaryArg p φ) (𝓝[>] τ) (𝓝 (Real.pi / 2 * (1 - min 1 p))) ∧
  Tendsto (boundaryArg p φ) (𝓝[<] τ) (𝓝 (Real.pi / 2 * (1 + min 1 p)))

/-- The value `V⁺(τ_n) = -π n p - (π/2)(1 - min(1, p))` of Lemma 3.5. -/
def vPlus (p : ℝ) (n : ℕ) : ℝ := -(Real.pi * n * p) - Real.pi / 2 * (1 - min 1 p)

/-- The value `V⁻(τ_n) = -π (n - 1) p - (π/2)(1 + min(1, p))`, `n ≥ 1`. -/
def vMinus (p : ℝ) (n : ℕ) : ℝ := -(Real.pi * (n - 1) * p) - Real.pi / 2 * (1 + min 1 p)

/-- Lemma 3.5, second assertion, with the values `V⁻(τ_n)` and the reflection relation
`V^±(τ_{-n}) = π - V^∓(τ_n)` stated before it, for `n ≥ 1`. -/
def ZeroImWLimitStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] (τ n)) (𝓝 (vPlus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] (τ n)) (𝓝 (vMinus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] (-σ n)) (𝓝 (Real.pi - vMinus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] (-σ n)) (𝓝 (Real.pi - vPlus p n))

/-! ### The corners: limits at the zeros for `0 < p < 1` -/

/-- For `0 < p < 1`, `W_p` has a limit at every real zero `t` of `φ` as `z → t` in `ℍ`:
by (3.6) `|G_p(t + η)| ≥ (C₁/2) |η|^p` near `0`, so `|W_p'(t + η)| ≤ C |η|^{-p}` is integrable
and `W_p` is uniformly continuous on `ℍ ∩ ball t r`. This is what `BoundaryExtensionStatement`
(`Uniqueness`) needs at the zeros (`boundaryExtension_of_boundaryArc`). It fails for `p ≥ 1`,
where the zeros are mapped to `Re w = -∞`. -/
def ZeroLimitExistsStatement (φ W : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → ∃ w : ℂ, Tendsto W (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w)

/-- For `0 < p < 1`, the zeros are mapped to the corners of the image domain:
`W_p(z) → log(𝓜_p/π) + log cos(πp/2) + i V⁺(τ_n)` as `z → τ_n` in `ℍ`, and
`W_p(z) → log(𝓜_p/π) + log cos(πp/2) + i (π - V⁺(τ_n))` as `z → τ_{-n} = -σ_n`
(`sin θ^±(τ) = cos(πp/2)`, and `V⁺ = V⁻` at the zeros when `p < 1`). In the coordinates of
`ImageDomain` these are the corners `arcPoint p n (π(1 - p)/2)` and their reflections
(`arcPoint_corner_eq` in `ConformalImage`). -/
def ZeroCornerLimitStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Tendsto W (𝓝[upperHalfPlane] (τ n : ℂ))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + (vPlus p n : ℂ) * I)) ∧
    Tendsto W (𝓝[upperHalfPlane] (-(σ n : ℂ)))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + ((Real.pi - vPlus p n : ℝ) : ℂ) * I))

/-! ### The boundary curves -/

/-- The lower end of the range of `θ_p` on `(τ_n, τ_{n+1})`: `0` for `n = 0`, else `θ⁺(τ_n)`. -/
def arcStart (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p)

/-- The image curve of `(τ_n, τ_{n+1})` under `W_p` ((3.17) for `n = 0`, (3.18) for `n ≥ 1`):
`u = log(𝓜_p/π) + log sin θ`, `v = -π p n - θ`, `arcStart p n < θ < (π/2)(1 + min(1, p))`. -/
def boundaryArc (p : ℝ) (n : ℕ) : Set ℂ :=
  {w | ∃ θ ∈ Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)),
    w = ((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
      ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I}

/-- (3.17)–(3.18) and the reflection statement after them: `W_p` maps `(τ_n, τ_{n+1})` onto
`boundaryArc p n`, and `(τ_{-n-1}, τ_{-n})` onto the reflection of `boundaryArc p n` in the line
`v = π/2` (no evenness of `φ` is used). -/
def BoundaryCurveStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, boundaryValue W '' Ioo (τ n) (τ (n + 1)) = boundaryArc p n) ∧
  ∀ n : ℕ, boundaryValue W '' Ioo (-σ (n + 1)) (-σ n) =
    (fun w ↦ conj w + (Real.pi : ℂ) * I) '' boundaryArc p n

end PWExtremals
