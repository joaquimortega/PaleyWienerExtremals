/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.CauchyTransform
public import PWExtremals.SimpleZeros

/-!
# The differential equation for `G_p`

Lemma 3.1 (`u:lem:Cauchy-ode`, tex lines 383–418), equation (1.4)/(3.2) `eq:diffeq2`:
`G_p'/G_p = p φ'/φ + 2/z - 𝓜_p/G_p` on `ℍ`, written here without division as
`G_p' = G_p (p φ'/φ + 2/z) - 𝓜_p`.

The proof combines
* the derivative formula (3.3) `eq:Hder` (`CauchyDerivStatement`, from `CauchyTransform`);
* the integration by parts (3.4) `eq:intp` (`IntegrationByPartsStatement`);
* the partial-fraction expansion (3.5) `eq:sump` of `φ'/φ` (`HadamardPartialFractionInput`, the
  Hadamard factorization of a function of exponential type, not in Mathlib);
* the zero counting `n_±(R) = O(R)` of Lemma 2.3 (`LinearZeroCountStatement`, which follows
  from the density (2.7) of `SimpleZeros` by `LinearZeroCountOfDensityStatement`);
* the absolute convergence of the double sum/integral (`PartialFractionSummabilityStatement`);
* the orthogonality relation (1.2), used through `ZeroTermIdentityStatement`.

The elementary algebraic identities of the proof are proved here.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### Inputs -/

/-- Zero counting, consequence of (2.7) `eq:LC` of Lemma 2.3 (Cartwright–Levinson,
[Levin, p. 129] = *Lectures on entire functions*, Lecture 17; supplied by `SimpleZeros`, or by
Jensen's formula): the number of zeros of `φ` in `[-R, R]` is `O(1 + R)`. -/
def LinearZeroCountStatement (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℕ, ∀ R : ℕ, {t : ℝ | φ t = 0 ∧ |t| ≤ R}.encard ≤ ((C * (R + 1) : ℕ) : ℕ∞)

/-- Bridge from Lemma 2.3 to `LinearZeroCountStatement`: the density limits (2.7) `eq:LC`
(`ZeroDensityStatement`, supplied by `SimpleZeros`) and the finiteness of the real zero set on
bounded intervals give the linear zero count. Finiteness is a separate hypothesis because
`zeroCountPos`/`zeroCountNeg` are `Set.ncard`s, which vanish on infinite sets; for an extremal
function it follows from the identity theorem (`φ(0) = 1`, so the zeros are isolated). -/
def LinearZeroCountOfDensityStatement (p : ℝ) : Prop :=
  ZeroDensityStatement p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
    (∀ R : ℝ, {t : ℝ | φ t = 0 ∧ |t| ≤ R}.Finite) → LinearZeroCountStatement φ

/-- External input: the partial-fraction expansion (3.5) `eq:sump` of the logarithmic derivative,
a consequence of the Hadamard factorization `f(z) = e^{az} ∏ (1 - z/t) e^{z/t}` of an entire
function of exponential type with `f(0) = 1` (the Hadamard factorization theorem; the paper's
[Levin, Ch. I, §10], or Boas, *Entire functions*, Ch. 2; both references to be checked). With
real simple zeros the sum runs over the real zero set and converges absolutely (`∑ 1/t² < ∞`
because `n(r) = O(r)`); the constant is `a = f'(0)`. With no zeros the sum is empty and
`f = e^{az}`. -/
def HadamardPartialFractionInput : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → f 0 = 1 → RealSimpleZeros f →
    ∀ z : ℂ, f z ≠ 0 →
      HasSum (fun t : {t : ℝ // f t = 0} ↦ 1 / (z - ((t : ℝ) : ℂ)) + 1 / ((t : ℝ) : ℂ))
        (deriv f z / f z - deriv f 0)

/-! ### Intermediate statements -/

/-- The integration by parts (3.4) `eq:intp`:
`∫ |φ|^p / (x - z)² dx = p ∫ |φ|^p (φ'/φ)(x) / (x - z) dx`, together with the absolute
convergence of the right-hand side. For `p ≤ 1` the density `|φ|^p` is not differentiable at the
zeros; it is locally absolutely continuous (its derivative is `O(|x - t|^{p-1})` near a zero `t`),
so the formula holds by `integral_eq_of_hasDerivAt_off_countable` on `[-R, R]` and `R → ∞`. -/
def IntegrationByPartsStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z)) ∧
    ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2 =
      p * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z)

/-- The bound displayed after (3.5):
`∑_t ∫ |φ(x)|^p |x / (t (x - t) (x - z))| dx ≤ ∑_t C log(|t| + 2) / t² < ∞`; it justifies
inserting (3.5) into (3.4) and interchanging sum and integral. -/
def PartialFractionSummabilityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    (∀ t : {t : ℝ // φ t = 0},
      Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖) ∧
    Summable fun t : {t : ℝ // φ t = 0} ↦
      ∫ x : ℝ, ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖

/-- The contribution of one zero `t` (the two uses of (1.2) in the proof of Lemma 3.1):
`z² ∫ |φ(x)|^p / (x - z) · x / (t (x - t)) dx = G_p(z) (1/(z - t) + 1/t)`. -/
def ZeroTermIdentityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, ∀ t : ℝ, φ t = 0 →
    z ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t)))
      = cauchyG p φ z * (1 / (z - t) + 1 / t)

/-! ### Lemma 3.1 -/

/-- Lemma 3.1, (1.4)/(3.2) `eq:diffeq2`, in the form `G_p' = G_p (p φ'/φ + 2/z) - 𝓜_p` on `ℍ`
(equivalent to the paper's form since `G_p ≠ 0` and `φ ≠ 0` on `ℍ`; see
`deriv_div_eq_of_differentialEquation`). -/
def DifferentialEquationStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, HasDerivAt (cauchyG p φ)
    (cauchyG p φ z * (p * (deriv φ z / φ z) + 2 / z) - extremalValue p) z

/-- The paper's form of (3.2): `G_p'/G_p = p φ'/φ + 2/z - 𝓜_p/G_p` at points of `ℍ` where
`G_p ≠ 0`. -/
theorem deriv_div_eq_of_differentialEquation {p : ℝ} {φ : ℂ → ℂ}
    (h : DifferentialEquationStatement p φ) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hG : cauchyG p φ z ≠ 0) :
    deriv (cauchyG p φ) z / cauchyG p φ z =
      p * (deriv φ z / φ z) + 2 / z - extremalValue p / cauchyG p φ z := by
  rw [(h z hz).deriv]
  field_simp

/-! ### Algebraic identities used in the proof -/

/-- The partial-fraction identity of the proof of Lemma 3.1:
`1/((x - t)(x - z)) = (1/(z - t)) (1/(x - z) - 1/(x - t))`. -/
theorem one_div_mul_sub_eq {x t z : ℂ} (hxt : x - t ≠ 0) (hxz : x - z ≠ 0) (hzt : z - t ≠ 0) :
    1 / ((x - t) * (x - z)) = 1 / (z - t) * (1 / (x - z) - 1 / (x - t)) := by
  field_simp
  ring

/-- `1/(x - t) + 1/t = x / (t (x - t))`, the summand of (3.5) evaluated at `x`. -/
theorem one_div_sub_add_one_div {x t : ℂ} (ht : t ≠ 0) (hxt : x - t ≠ 0) :
    1 / (x - t) + 1 / t = x / (t * (x - t)) := by
  field_simp
  ring

/-- The identity behind "By (1.2)" in the proof of Lemma 3.1:
`z x² / ((x - z) t (x - t)) - z² x / ((x - z) t (x - t)) = z x / (t (x - t))`. The integral of
the right-hand side against `|φ|^p` vanishes by (1.2). -/
theorem orthogonality_shift_identity {x t z : ℂ} (hxz : x - z ≠ 0) :
    z * x ^ 2 / ((x - z) * t * (x - t)) - z ^ 2 * x / ((x - z) * t * (x - t)) =
      z * x / (t * (x - t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne (x - t) 0 with hxt | hxt
  · simp [hxt]
  field_simp

/-- `x / (x - z) = 1 + z / (x - z)`, the second use of the regularization in Lemma 3.1. -/
theorem div_sub_eq_one_add {x z : ℂ} (hxz : x - z ≠ 0) : x / (x - z) = 1 + z / (x - z) := by
  field_simp
  ring

end PWExtremals
