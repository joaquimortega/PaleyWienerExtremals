# Module `BetaIntegral` (group A)

File: `PWExtremals/BetaIntegral.lean`. Imports `Interfaces` only. Compiles with
`lake build PWExtremals.BetaIntegral`. All targets are **fully provable** (no input).

## 1. Source

Proof of Lemma 2.3, case `m p < 1` (tex 363–374):
`I(m,p) := ∫_ℝ (|v²-1|^p - |v|^{2p}) |v|^{(m-2)p} dv` (tex 365), "the function inside the latter
integral changes sign at `|v| = 2^{-1/2}`. Thus `I(m,p) ≤ 2^{-(m-2)p/2} I(2,p)`" (tex 367–369),
and "since `0 < p < 1/2`, the beta integral and the reflection formula give
`I(2,p) = B(1/2,1+p) - p/(p+1/2) B(1/2-p,p) = B(1/2,1+p)(1 - sec πp) < 0`" (tex 370–373).

## 2. Statements

```lean
def betaIntegrand (m : ℕ) (p v : ℝ) : ℝ :=
  (|v ^ 2 - 1| ^ p - |v| ^ (2 * p)) * |v| ^ (((m : ℝ) - 2) * p)
def betaI (m : ℕ) (p : ℝ) : ℝ := ∫ v : ℝ, betaIntegrand m p v
def realBeta (a b : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) 1, s ^ (a - 1) * (1 - s) ^ (b - 1)

def BetaIntegrableStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 → Integrable (betaIntegrand m p)
def BetaComparisonStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 →
    betaI m p ≤ (2 : ℝ) ^ (-(((m : ℝ) - 2) * p / 2)) * betaI 2 p
def BetaTwoFormulaStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = realBeta (1 / 2) (1 + p) - p / (p + 1 / 2) * realBeta (1 / 2 - p) p
def BetaTwoDiffStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = p / (p + 1 / 2) * (realBeta (1 / 2) p - realBeta (1 / 2 - p) p)
def RealBetaStrictAntiStatement : Prop :=
  ∀ a a' b : ℝ, 0 < a → a < a' → 0 < b → realBeta a' b < realBeta a b
def RealBetaGammaStatement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → realBeta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)
def BetaTwoSecStatement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 / 2 →
    betaI 2 p = realBeta (1 / 2) (1 + p) * (1 - 1 / Real.cos (Real.pi * p))
def BetaNegStatement : Prop :=
  ∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → (m : ℝ) * p < 1 → betaI m p < 0
```

The exponent is `((m : ℝ) - 2) * p` (real subtraction, not ℕ subtraction). Note that `m ≥ 2`,
`m p < 1` force `p < 1/2`.

**Proved.**

```lean
theorem lt_half_of_mul_lt_one {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hmp : (m : ℝ) * p < 1) : p < 1 / 2
theorem betaI_neg_of (hC : BetaComparisonStatement) (hD : BetaTwoDiffStatement)
    (hA : RealBetaStrictAntiStatement) : BetaNegStatement
```

**Planned** (all unconditional):

```lean
theorem betaIntegrable : BetaIntegrableStatement
theorem betaComparison : BetaComparisonStatement
theorem realBetaStrictAnti : RealBetaStrictAntiStatement
theorem betaTwoFormula : BetaTwoFormulaStatement
theorem realBetaGamma : RealBetaGammaStatement
theorem betaTwoDiff : BetaTwoDiffStatement      -- from betaTwoFormula + realBetaGamma
theorem betaNeg : BetaNegStatement              -- betaI_neg_of
theorem betaTwoSec : BetaTwoSecStatement        -- secondary target
```

Numerical check (python/scipy, scratch): for `p ∈ {0.05, 0.1, 0.2, 0.3, 0.4, 0.45, 0.49}` the
quadrature of `I(2,p)`, `B(1/2,1+p) - p/(p+1/2) B(1/2-p,p)`, `B(1/2,1+p)(1 - sec πp)` and
`p/(p+1/2)(B(1/2,p) - B(1/2-p,p))` agree to `10⁻⁸` (e.g. `I(2, 0.2) = -0.42281`), and
`I(m,p) ≤ 2^{-(m-2)p/2} I(2,p)` holds for `m = 3, 4, 5` whenever `mp < 1`.

## 3. Dependencies

No input. Mathlib: `Real.Gamma`, `Complex.betaIntegral`, `Complex.Gamma_mul_Gamma_eq_betaIntegral`,
`Complex.Gamma_ofReal`, `Real.Gamma_mul_Gamma_one_sub`, `Real.Gamma_one_half_eq`,
`Real.Gamma_add_one`, `integral_comp_abs`, `integral_comp_rpow_Ioi`, `integral_rpow`,
`integrableOn_Ioi_rpow_of_lt`, `setIntegral_pos_iff_support_of_nonneg_ae`,
`Real.rpow_lt_rpow_of_exponent_gt`, `lintegral_lintegral_swap` / `integral_integral_swap`.
Downstream: `SimpleZeros` (`BetaNegStatement`; the limit integral in the `mp < 1` case is
`betaI m p`).

## 4. Detailed proof

Throughout `F_m(v) = betaIntegrand m p v`, `0 < p`, `m ≥ 2`, `mp < 1`.

**A. Integrability** (*formalizable now*).
1. `F_m` is continuous on `ℝ`: `|v²-1|^p`, `|v|^{2p}` are rpow's of continuous nonnegative
   functions with positive exponent, and `|v|^{(m-2)p}` has exponent `≥ 0` (for `m = 2` it is
   `|v|^0 = 1`, including at `v = 0` since `0^0 = 1` in Mathlib) — `Real.continuous_rpow_const`,
   `Continuous.rpow_const`. Hence integrable on `Icc (-2) 2` (`Continuous.integrableOn_Icc`).
2. For `|v| ≥ 2`, with `u = v⁻² ∈ (0, 1/4]`: `|v²-1|^p - |v|^{2p} = |v|^{2p}((1-u)^p - 1)` and
   `0 ≤ 1 - (1-u)^p ≤ u` (`(1-u)^p ≥ 1-u` for `p ≤ 1`; for `p ≥ 1` use `≤ p u`; since `p < 1/2`
   only the first is needed). So `|F_m(v)| ≤ |v|^{mp-2}`, integrable on `|v| ≥ 2` because
   `mp - 2 < -1` (`integrableOn_Ioi_rpow_of_lt`, and its reflection for `Iio (-2)`).
3. Glue with `IntegrableOn.union` (or `integrableOn_univ` from the three pieces).

Do **not** split `F_m` into its two terms: neither is integrable at infinity.

**B. Comparison** (*formalizable now*). Put `w(v) = |v|^{(m-2)p}`, `w₀ = 2^{-(m-2)p/2}`
(`= (2^{-1/2})^{(m-2)p}`, `Real.rpow_mul`, `Real.rpow_neg`). Pointwise
`F_2(v) w(v) ≤ F_2(v) w₀`:
- if `v² ≤ 1/2`: `|v²-1| = 1 - v² ≥ v²`, so `F_2(v) ≥ 0` (`Real.rpow_le_rpow`, and
  `|v|^{2p} = (v²)^p`), and `w(v) ≤ w₀` (`|v| ≤ 2^{-1/2}`, exponent `≥ 0`);
- if `v² ≥ 1/2`: `|v²-1| ≤ v²` (two cases `v² ≤ 1`, `v² > 1`), so `F_2(v) ≤ 0`, and `w(v) ≥ w₀`.
Then `integral_mono` (both sides integrable by A) and `integral_const_mul`.

**C. Strict monotonicity of `B(·, b)`** (*formalizable now*). For `s ∈ (0,1)`:
`s^{a'-1}(1-s)^{b-1} < s^{a-1}(1-s)^{b-1}` (`Real.rpow_lt_rpow_of_exponent_gt`). Both integrable on
`Ioo 0 1` (split at `1/2`: `s^{a-1}` integrable near `0` iff `a > 0`, `(1-s)^{b-1}` near `1` iff
`b > 0`; `intervalIntegral.intervalIntegrable_rpow'`, or transfer `Complex.betaIntegral_convergent`).
The difference is positive on `Ioo 0 1`, which has positive measure:
`setIntegral_pos_iff_support_of_nonneg_ae`, then `integral_sub`.

**D. First closed form** (*formalizable now*; the main work).
1. Evenness: `F_2(v) = G(|v|)` with `G(s) = |s²-1|^p - s^{2p}`, so `I(2,p) = 2 ∫_{Ioi 0} G`
   (`integral_comp_abs`).
2. Substitution `s = x^{1/2}` (`integral_comp_rpow_Ioi` with exponent `1/2`):
   `2 ∫_{Ioi 0} G = ∫_{Ioi 0} x^{-1/2} (|x-1|^p - x^p) dx`.
3. Split at `x = 1` (both pieces integrable). On `(0,1)` the two terms *are* separately
   integrable: `∫₀¹ x^{-1/2}(1-x)^p = B(1/2, 1+p)` and `∫₀¹ x^{p-1/2} = 1/(p+1/2)` (`integral_rpow`).
4. On `(1, ∞)`: substitute `x = 1/s` (`integral_comp_rpow_Ioi` with exponent `-1`, applied to the
   indicator of `Ioi 1`): `∫₁^∞ x^{-1/2}((x-1)^p - x^p) dx = ∫₀¹ s^{-p-3/2} ((1-s)^p - 1) ds =: K`.
5. `K` by Tonelli (all signs fixed): `1 - (1-s)^p = p ∫₀^s (1-u)^{p-1} du` (FTC,
   `intervalIntegral.integral_comp_sub_left`, `integral_rpow`), so
   `-K = p ∫₀¹ (1-u)^{p-1} (∫_u^1 s^{-p-3/2} ds) du = p ∫₀¹ (1-u)^{p-1} (u^{-p-1/2} - 1)/(p+1/2) du`
   `= p/(p+1/2) (B(1/2-p, p) - 1/p)`. The swap is `lintegral_lintegral_swap` on the triangle
   `{0 < u < s < 1}` after `integral_eq_lintegral_of_nonneg_ae` (or `integral_integral_swap`
   with integrability of the nonnegative product integrand).
6. Sum: `I(2,p) = B(1/2,1+p) - 1/(p+1/2) + 1/(p+1/2) - p/(p+1/2) B(1/2-p,p)`.

Alternative to 4–5 (same cost): integrate by parts on `[δ, 1]` and let `δ → 0`, using
`((1-s)^p - 1) s^{-p-1/2} → 0` (needs `p < 1/2`).

**E. Euler's formula** (*formalizable now*). For real `a, b > 0`:
`Complex.betaIntegral a b = ∫ x in 0..1, (x:ℂ)^(a-1) (1-x)^(b-1)`; on `(0,1)` rewrite the cpow's as
`ofReal` of rpow's (`Complex.ofReal_cpow`), use `intervalIntegral.integral_ofReal`,
`intervalIntegral.integral_of_le`, `integral_Ioc_eq_integral_Ioo`; then
`Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Complex.Gamma_ofReal`, `Real.Gamma_pos_of_pos`.

**F. `BetaTwoDiff`, `BetaNeg`, `BetaTwoSec`.** `B(1/2, 1+p) = p/(p+1/2) B(1/2, p)` from E and
`Real.Gamma_add_one`; then D gives `BetaTwoDiff`. `BetaNeg` = `betaI_neg_of` (proved) with B, C.
For `BetaTwoSec`: by E, `B(1/2-p, p) = Γ(1/2-p)Γ(p)/Γ(1/2)` and `B(1/2, p) = Γ(1/2)Γ(p)/Γ(1/2+p)`,
so `B(1/2-p,p)/B(1/2,p) = Γ(1/2-p)Γ(1/2+p)/Γ(1/2)²`; `Γ(1/2+p)Γ(1/2-p) = π/sin(π(1/2+p)) = π/cos(πp)`
(`Real.Gamma_mul_Gamma_one_sub` at `s = 1/2 + p`, `Real.sin_add_pi_div_two`) and `Γ(1/2)² = π`
(`Real.Gamma_one_half_eq`, `Real.sq_sqrt`). Hence `I(2,p) = p/(p+1/2) B(1/2,p) (1 - sec πp)
= B(1/2,1+p)(1 - sec πp)`.

## 5. Implementation plan

| Theorem | Difficulty |
| --- | --- |
| `betaI_neg_of`, `lt_half_of_mul_lt_one` | proved |
| `betaIntegrable` | medium (continuity + tail bound) |
| `betaComparison` | easy given `betaIntegrable` |
| `realBetaStrictAnti` | easy–medium (integrability of Beta integrands) |
| `betaTwoFormula` | hard (two substitutions + Tonelli on a triangle) |
| `realBetaGamma`, `betaTwoDiff` | medium (cpow ↔ rpow bookkeeping) |
| `betaNeg` | one line once the above are done |
| `betaTwoSec` | medium, secondary (only the sign is used by `SimpleZeros`) |

Priority: `betaNeg` (needed by `SimpleZeros`). The reflection formula is not needed for it.

## 6. Source issues

- **NB (simplification), tex 370–373.** The sign `I(2,p) < 0` does not need the reflection formula:
  with `B(1/2, 1+p) = p/(p+1/2) B(1/2, p)` the first closed form reads
  `I(2,p) = p/(p+1/2) (B(1/2, p) - B(1/2-p, p))`, and `B(a, p)` is strictly decreasing in `a`. The
  closed form with `sec πp` can be kept as a remark.
- **NB (clarification), tex 365–369.** It may be worth saying that `I(m,p)` converges because the
  integrand is `O(|v|^{mp-2})` at infinity (only the difference is integrable, each term separately
  diverges), and that it is the sign of the first factor `|v²-1|^p - |v|^{2p}` that changes at
  `|v| = 2^{-1/2}` while the weight `|v|^{(m-2)p}` increases in `|v|`.
- Checked (numerically and analytically): both closed forms of `I(2,p)` and the comparison are
  correct.
