/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# The integral `I(m, p)` of Lemma 2.3

In the proof of Lemma 2.3 (tex lines 363–374) the paper introduces
`I(m, p) = ∫_ℝ (|v² - 1|^p - |v|^{2p}) |v|^{(m-2)p} dv` for an integer `m ≥ 2` with `m p < 1`
(hence `0 < p < 1/2`), and uses

* `I(m, p) ≤ 2^{-(m-2)p/2} I(2, p)` (the integrand changes sign at `|v| = 2^{-1/2}` and the
  weight `|v|^{(m-2)p}` is increasing in `|v|`),
* `I(2, p) = B(1/2, 1+p) - p/(p + 1/2) B(1/2 - p, p) = B(1/2, 1+p) (1 - sec πp) < 0`.

Neither `|v² - 1|^p |v|^{(m-2)p}` nor `|v|^{mp}` is integrable at infinity; only their difference
is (it decays like `-p |v|^{mp-2}`). Every manipulation must therefore split the domain, never
the integrand.

The sign `I(2, p) < 0` has a route avoiding the reflection formula:
`I(2, p) = p/(p + 1/2) (B(1/2, p) - B(1/2 - p, p))` and `a ↦ B(a, b)` is strictly decreasing
(`BetaTwoDiffStatement`, `RealBetaStrictAntiStatement`, combined in `betaI_neg_of`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The integrand of `I(m, p)`. -/
def betaIntegrand (m : ℕ) (p v : ℝ) : ℝ :=
  (|v ^ 2 - 1| ^ p - |v| ^ (2 * p)) * |v| ^ (((m : ℝ) - 2) * p)

/-- `I(m, p) = ∫_ℝ (|v² - 1|^p - |v|^{2p}) |v|^{(m-2)p} dv` (tex line 365). -/
def betaI (m : ℕ) (p : ℝ) : ℝ := ∫ v : ℝ, betaIntegrand m p v

/-- The real Beta integral `B(a, b) = ∫₀¹ s^{a-1} (1 - s)^{b-1} ds` (convergent for `a, b > 0`). -/
def realBeta (a b : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, s ^ (a - 1) * (1 - s) ^ (b - 1)

/-- Convergence of `I(m, p)`: the integrand is integrable for `m ≥ 2`, `0 < p`, `m p < 1`
(near `0` the weight is bounded, near `|v| = 1` the singularity `|v² - 1|^p` is bounded, and at
infinity the integrand is `O(|v|^{mp-2})`). -/
def BetaIntegrableStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 → Integrable (betaIntegrand m p)

/-- The comparison `I(m, p) ≤ 2^{-(m-2)p/2} I(2, p)` (tex lines 366–369). -/
def BetaComparisonStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 →
    betaI m p ≤ (2 : ℝ) ^ (-(((m : ℝ) - 2) * p / 2)) * betaI 2 p

/-- The first closed form of `I(2, p)` (tex line 372):
`I(2, p) = B(1/2, 1+p) - p/(p + 1/2) B(1/2 - p, p)` for `0 < p < 1/2`. -/
def BetaTwoFormulaStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = realBeta (1 / 2) (1 + p) - p / (p + 1 / 2) * realBeta (1 / 2 - p) p

/-- The equivalent form `I(2, p) = p/(p + 1/2) (B(1/2, p) - B(1/2 - p, p))`, using
`B(1/2, 1+p) = p/(p + 1/2) B(1/2, p)`. -/
def BetaTwoDiffStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = p / (p + 1 / 2) * (realBeta (1 / 2) p - realBeta (1 / 2 - p) p)

/-- `a ↦ B(a, b)` is strictly decreasing on `(0, ∞)` (since `s^{a-1}` decreases in `a` on
`(0, 1)`). -/
def RealBetaStrictAntiStatement : Prop :=
  ∀ a a' b : ℝ, 0 < a → a < a' → 0 < b → realBeta a' b < realBeta a b

/-- Euler's formula `B(a, b) = Γ(a) Γ(b) / Γ(a + b)` for `a, b > 0` (from Mathlib's
`Complex.Gamma_mul_Gamma_eq_betaIntegral`). -/
def RealBetaGammaStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → realBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)

/-- The second closed form (tex line 373): `I(2, p) = B(1/2, 1+p) (1 - sec πp)` for
`0 < p < 1/2`, from the reflection formula `Γ(1/2 + p) Γ(1/2 - p) = π / cos πp`. -/
def BetaTwoSecStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = realBeta (1 / 2) (1 + p) * (1 - 1 / Real.cos (Real.pi * p))

/-- The sign used in Lemma 2.3: `I(m, p) < 0` for `m ≥ 2`, `0 < p`, `m p < 1`. -/
def BetaNegStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 → betaI m p < 0

/-- `m ≥ 2` and `m p < 1` force `p < 1/2`. -/
theorem lt_half_of_mul_lt_one {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hmp : (m : ℝ) * p < 1) : p < 1 / 2 := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]

/-- The sign of `I(m, p)` from the comparison, the difference formula and the monotonicity of
the Beta integral (no reflection formula needed). -/
theorem betaI_neg_of (hC : BetaComparisonStatement) (hD : BetaTwoDiffStatement)
    (hA : RealBetaStrictAntiStatement) : BetaNegStatement := by
  intro m p hm hp hmp
  have hp2 : p < 1 / 2 := lt_half_of_mul_lt_one hm hp hmp
  have h2 : betaI 2 p < 0 := by
    rw [hD p hp hp2]
    have hB := hA (1 / 2 - p) (1 / 2) p (by linarith) (by linarith) hp
    have hc : 0 < p / (p + 1 / 2) := div_pos hp (by linarith)
    nlinarith
  calc betaI m p ≤ (2 : ℝ) ^ (-(((m : ℝ) - 2) * p / 2)) * betaI 2 p := hC m p hm hp hmp
    _ < 0 := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos two_pos _) h2

end PWExtremals
