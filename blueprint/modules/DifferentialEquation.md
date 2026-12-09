# Module `DifferentialEquation` (group B)

File: `PWExtremals/DifferentialEquation.lean`. Imports `CauchyTransform` and `SimpleZeros`
(group A, for the bridge `LinearZeroCountOfDensityStatement`).

## 1. Source

Lemma 3.1 (`u:lem:Cauchy-ode`, tex lines 383–418), equation (3.2) `eq:diffeq2` (= (1.4)
`eq:diffeq`, tex 134):

`G_p'(z)/G_p(z) = p φ_p'(z)/φ_p(z) + 2/z - 𝓜_p/G_p(z)` for `z ∈ ℍ`.

The proof uses (3.3) `eq:Hder`, the integration by parts (3.4) `eq:intp`, the partial-fraction
expansion (3.5) `eq:sump`, the local bound (2.5) `u:eq:local`, the zero counting of Lemma 2.3 and
the orthogonality relation (1.2).

## 2. Statements

**Main statement.** It is stated without division,
`G_p'(z) = G_p(z)(p φ'(z)/φ(z) + 2/z) - 𝓜_p`; the paper's form follows because `G_p ≠ 0` on `ℍ`:

```lean
def DifferentialEquationStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, HasDerivAt (cauchyG p φ)
    (cauchyG p φ z * (p * (deriv φ z / φ z) + 2 / z) - extremalValue p) z

theorem deriv_div_eq_of_differentialEquation {p : ℝ} {φ : ℂ → ℂ}
    (h : DifferentialEquationStatement p φ) {z : ℂ} (hz : z ∈ upperHalfPlane)
    (hG : cauchyG p φ z ≠ 0) :
    deriv (cauchyG p φ) z / cauchyG p φ z =
      p * (deriv φ z / φ z) + 2 / z - extremalValue p / cauchyG p φ z      -- proved
```

**Inputs.**

```lean
def LinearZeroCountStatement (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℕ, ∀ R : ℕ, {t : ℝ | φ t = 0 ∧ |t| ≤ R}.encard ≤ ((C * (R + 1) : ℕ) : ℕ∞)

def LinearZeroCountOfDensityStatement (p : ℝ) : Prop :=
  ZeroDensityStatement p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
    (∀ R : ℝ, {t : ℝ | φ t = 0 ∧ |t| ≤ R}.Finite) → LinearZeroCountStatement φ

def HadamardPartialFractionInput : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → f 0 = 1 → RealSimpleZeros f →
    ∀ z : ℂ, f z ≠ 0 →
      HasSum (fun t : {t : ℝ // f t = 0} ↦ 1 / (z - ((t : ℝ) : ℂ)) + 1 / ((t : ℝ) : ℂ))
        (deriv f z / f z - deriv f 0)
```

`HadamardPartialFractionInput` is a classical theorem about all functions of exponential type
(Hadamard: `f = e^{az} ∏ (1 - z/t) e^{z/t}` with `∑ 1/t² < ∞`, `a = f'(0)`), stated uniformly so
that it is visibly true; it is not in Mathlib. `LinearZeroCountStatement` is a cross-group result
(consequence of (2.7) `eq:LC`, Lemma 2.3): the bridge `LinearZeroCountOfDensityStatement` derives
it from `SimpleZeros`' `ZeroDensityStatement p` and the finiteness of the real zeros on bounded
intervals (plan below).

**Intermediate statements.**

```lean
def IntegrationByPartsStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z)) ∧
    ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2 =
      p * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z)

def PartialFractionSummabilityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    (∀ t : {t : ℝ // φ t = 0},
      Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖) ∧
    Summable fun t : {t : ℝ // φ t = 0} ↦
      ∫ x : ℝ, ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖

def ZeroTermIdentityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, ∀ t : ℝ, φ t = 0 →
    z ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t)))
      = cauchyG p φ z * (1 / (z - t) + 1 / t)
```

**Algebraic identities (proved).**

```lean
theorem one_div_mul_sub_eq {x t z : ℂ} (hxt : x - t ≠ 0) (hxz : x - z ≠ 0) (hzt : z - t ≠ 0) :
    1 / ((x - t) * (x - z)) = 1 / (z - t) * (1 / (x - z) - 1 / (x - t))
theorem one_div_sub_add_one_div {x t : ℂ} (ht : t ≠ 0) (hxt : x - t ≠ 0) :
    1 / (x - t) + 1 / t = x / (t * (x - t))
theorem orthogonality_shift_identity {x t z : ℂ} (hxz : x - z ≠ 0) :
    z * x ^ 2 / ((x - z) * t * (x - t)) - z ^ 2 * x / ((x - z) * t * (x - t)) =
      z * x / (t * (x - t))
theorem div_sub_eq_one_add {x z : ℂ} (hxz : x - z ≠ 0) : x / (x - z) = 1 + z / (x - z)
```

Sanity check `p = 2`: `G_2' = e^{2πiz}`, and `G_2(2φ'/φ + 2/z) - 1 = G_2 · 2π cot πz - 1 = e^{2πiz}`.
`ZeroTermIdentityStatement` was also checked numerically at `z = 0.3 + 0.7i`, `t = 1, -2, 3`
(agreement to `10⁻⁹`).

## 3. Dependencies

| Used | Kind | Supplier |
| --- | --- | --- |
| `CauchyDerivStatement`, `cauchyG_eq_mass_add`, integrability lemmas | same group | `CauchyTransform` |
| `OrthogonalityInput` | external input [BCOS, Lemma 3.3(a)] (via the first variation, [BCOS, Lemma 3.1]) | `CauchyTransform` (stated) |
| `OrthogonalityIntegrableStatement` | same group | `CauchyTransform` |
| `LocalBound p φ` (2.5) | interface | `LocalMaximal` |
| `RealSimpleZeros φ` | interface | `SimpleZeros` |
| `LinearZeroCountStatement φ` | local statement | from `SimpleZeros`' `ZeroDensityStatement p` (2.7) by `LinearZeroCountOfDensityStatement` (this module), or Jensen's formula (`MeromorphicOn.circleAverage_log_norm`) |
| `ZeroDensityStatement p` | cross-group (imported) | `SimpleZeros` (`zeroDensity_of`, from `CartwrightLevinsonInput`) |
| `HadamardPartialFractionInput` | external input: the Hadamard factorization theorem ([Levin, Ch. I, §10] or Boas, *Entire functions*, Ch. 2; both locators unverified) | — |
| `deriv φ 0 = 0`, `(φ x).im = 0` | cross-group facts | `Competitors` (`IsExtremal.deriv_zero`, `IsExtremal.im_eq_zero`) |

Planned theorem signatures:

```lean
-- context: variable {p r : ℝ} {k : ℕ} {τ₀ : ℝ} {φ W L : ℂ → ℂ} {τ σ : ℕ → ℝ}
-- (typechecked with `:= sorry` in a scratch file against the compiled modules)
theorem partialFractionSummability (hp : 0 < p) (hφ : IsExtremal p φ) (hZ : RealSimpleZeros φ)
    (hloc : LocalBound p φ) (hcount : LinearZeroCountStatement φ) :
    PartialFractionSummabilityStatement p φ
theorem integrationByParts (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hφ0 : deriv φ 0 = 0) (hZ : RealSimpleZeros φ) (hloc : LocalBound p φ)
    (hcount : LinearZeroCountStatement φ) (hhad : HadamardPartialFractionInput) :
    IntegrationByPartsStatement p φ
theorem zeroTermIdentity (hp : 0 < p) (hφ : IsExtremal p φ) (hortho : OrthogonalityInput p φ) :
    ZeroTermIdentityStatement p φ
theorem differentialEquation (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hφ0 : deriv φ 0 = 0) (hZ : RealSimpleZeros φ) (hloc : LocalBound p φ)
    (hcount : LinearZeroCountStatement φ) (hortho : OrthogonalityInput p φ)
    (hhad : HadamardPartialFractionInput) : DifferentialEquationStatement p φ
```

(`hreal` can be dropped: `d/dx |φ|^p = p|φ|^p Re(φ'/φ)` in general, and `φ'/φ` is real on `ℝ` by the
Hadamard expansion with `φ'(0) = 0`. It is kept because `Competitors` supplies it for free.)

## 4. Detailed proof

Fix `z ∈ ℍ`. Write `w = |φ|^p` and `Z = {t ∈ ℝ : φ(t) = 0}`. Zeros satisfy `|t| ≥ t₀ > 0`
because `φ(0) = 1`.

1. *(3.3).* `CauchyDerivStatement`: `G' = 2G/z - 𝓜 + z² ∫ w/(x - z)²`. (`CauchyTransform`.)
2. *Local bound near zeros* — formalizable now. From `LocalBound`,
   `|φ(s)|, |φ'(s)| ≤ C₁(1 + |s|)^{-1/p}`. For `t ∈ Z` and `|x - t| ≤ 1`, the mean value
   inequality on `[x, t]` gives `|φ(x)| ≤ C₂ |x - t| (1 + |x|)^{-1/p}`, so
   `w(x) ≤ C₃ min(1, |x - t|^p)/(1 + |x|)` (the paper's display after (3.5), with the distance to
   the given zero). Lemma: `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`.
3. *Tonelli bound = `PartialFractionSummabilityStatement`* — formalizable now (moderate).
   `|x - z| ≥ c_z (1 + |x|)` with `c_z > 0`, so the integrand is at most
   `c_z⁻¹ w(x)/(|t||x - t|)`. Splitting at `|x - t| = 1` and using step 2,
   `∫ ≤ C (1/(|t|(1 + |t|)) + log(2 + |t|)/(|t|(1 + |t|))) ≤ C' log(2 + |t|)/t²`.
   For the far part, `∫_{|x-t|>1} dx/((1 + |x|)|x - t|) ≤ C log(2 + |t|)/(1 + |t|)`; any bound
   `O((1 + |t|)^{-1+δ})` would also do. Summability over `Z` follows from
   `LinearZeroCountStatement` by dyadic blocks `2^k ≤ |t| < 2^{k+1}`, which contain
   `O(2^k)` zeros each contributing `O(k/4^k)` (`Summable.of_nonneg_of_le`, or `summable_of_sum_le`
   over the finite sets `{t ∈ Z : |t| ≤ R}`).
4. *(3.5) on `ℝ` and on `ℍ`* — from the input. Apply `hhad` with `f = φ`. The hypotheses are
   `hφ.1.1.1` (exponential type), `hφ.1.2` (`φ(0) = 1`) and `hZ`. With `φ'(0) = 0`:
   `φ'(ζ)/φ(ζ) = ∑_{t ∈ Z} (1/(ζ - t) + 1/t)` for every `ζ ∉ Z` (in particular `ζ = z ∈ ℍ` and
   `ζ = x ∈ ℝ \ Z`). For real `x`, `φ'(x)/φ(x)` is real, and its `t`-th term equals
   `x/(t(x - t))` (`one_div_sub_add_one_div`).
5. *Integration by parts = `IntegrationByPartsStatement`* — formalizable now. On `[-R, R]` put
   `f(x) = w(x)/(x - z)`. `Z ∩ [-R, R]` is finite. Off `Z`,
   `w = (φ²)^{p/2}` is differentiable with `w' = p w φ'/φ` (real `φ`), so
   `f' = p w (φ'/φ)/(x - z) - w/(x - z)²`. `f` is continuous on `[-R, R]`.
   `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le` gives
   `∫_{-R}^{R} f' = f(R) - f(-R)`. Its integrability hypothesis is the global one: by step 4,
   `|w φ'/φ/(x - z)| ≤ ∑_t w |x/(t(x - t))|/|x - z|`, integrable by step 3
   (`integral_tsum_of_summable_integral_norm`, `Integrable.mono'`). As `R → ∞`, `f(±R) → 0`
   (`w ≤ C/(1 + |x|)` by `LocalBound`), and `intervalIntegral_tendsto_integral` applies to both
   integrable functions. (For `p ≤ 1`, `w` is not differentiable at `Z`; it is locally absolutely
   continuous with `w' = O(|x - t|^{p-1})`, which is what the off-countable FTC handles.)
6. *Interchange* — formalizable now:
   `∫ w (φ'/φ)/(x - z) = ∑_t ∫ w/(x - z) · x/(t(x - t))`, by
   `integral_tsum_of_summable_integral_norm` and step 3. (The norms of the summands are exactly
   the integrands of `PartialFractionSummabilityStatement`.)
7. *`ZeroTermIdentityStatement`* — formalizable now (uses (1.2) twice). By
   `orthogonality_shift_identity`,
   `z² ∫ w x/((x - z)t(x - t)) = z ∫ x² w/((x - z)t(x - t)) - z ∫ x w/(t(x - t))`.
   The last integral is `t⁻¹ ∫ x w/(x - t) = 0` by `OrthogonalityInput`
   (`integral_complex_ofReal`). Next,
   `x²/((x - z)t(x - t)) = (x/(x - z))(1/(x - t) + 1/t)`. By `one_div_mul_sub_eq`,
   `∫ (x w/(x - z))/(x - t) = (z - t)⁻¹(∫ x w/(x - z) - ∫ x w/(x - t)) = (z - t)⁻¹ G(z)/z`,
   again by (1.2). Hence `z ∫ ... = G(z)(1/(z - t) + 1/t)`. Every piece is integrable by
   `integrable_cauchyG_integrand` and `OrthogonalityIntegrableStatement`.
8. *Summation.* Steps 5–7 and 4 (at `ζ = z`) give
   `z² ∫ w/(x - z)² = p z² ∑_t ∫ ... = p ∑_t G(z)(1/(z - t) + 1/t) = p G(z) φ'(z)/φ(z)`
   (`HasSum.tsum_eq`, `tsum_mul_left`).
9. *Conclusion.* By step 1, `G' = 2G/z - 𝓜 + pGφ'/φ = G(pφ'/φ + 2/z) - 𝓜`.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| algebraic identities, `deriv_div_eq_of_differentialEquation` | proved | — |
| `zeroTermIdentity` | formalizable now | moderate |
| `partialFractionSummability` | formalizable now | moderate–hard (dyadic summation) |
| `integrationByParts` | formalizable now (given the input) | moderate–hard |
| `differentialEquation` | assembly | moderate |
| `linearZeroCountOfDensity : LinearZeroCountOfDensityStatement p` | formalizable now | easy |

**Plan for the bridge `LinearZeroCountOfDensityStatement`.** Let `Z_R = {t : φ t = 0, |t| ≤ R}`.
1. `φ 0 = 1`, so `Z_R = {0 < t ≤ R} ∪ {-R ≤ t < 0}` (zeros), and by the finiteness hypothesis
   `Z_R.encard = zeroCountPos φ R + zeroCountNeg φ R` (`Set.encard_union_eq` for disjoint
   sets, `Set.Finite.cast_ncard_eq`).
2. From `ZeroDensityStatement p φ hφ`, `n_±(R)/R → 1`, so there is `R₀ ≥ 1` with
   `n_±(R) ≤ 2R` for `R ≥ R₀` (`Filter.Tendsto.eventually_le_const`, `eventually_atTop`).
3. For `R < R₀`, `n_±(R) ≤ n_±(R₀)` by monotonicity of `ncard` on finite sets
   (`Set.ncard_le_ncard`). Take `C = 4 + 2 (n_+(R₀) + n_-(R₀))`, a natural number: then
   `Z_R.encard ≤ C (R + 1)` for every natural `R`.
4. The finiteness hypothesis holds for an extremal function by the identity theorem: the zeros
   of the entire `φ ≢ 0` are isolated (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`
   contrapositive, `IsCompact.finite` of a discrete closed subset of `[-R, R]`).

The result stays conditional on `HadamardPartialFractionInput` and `OrthogonalityInput`, and on
the cross-group `LocalBound`, `RealSimpleZeros`, `LinearZeroCountStatement` and `Competitors` facts.

## 6. Source issues

- **The display "By (1.2), we may write this as" (tex 411).** The left-hand side lacks `z²`. It
  should read `z² ∫ |φ|^p/(x - z)² = p z ∑_t ∫ (x|φ|^p/(x - z))(1/(x - t) + 1/t) dx`. The step uses
  `z x² - z² x = z x (x - z)` and `∫ x|φ|^p/(t(x - t)) = 0`, which is (1.2).
- **The last display (tex 416).** `H(z)` should be `G_p(z)`.
- **Integration by parts (3.4).** For `p ≤ 1`, `|φ|^p` is not differentiable at the zeros. The
  formula holds because `|φ|^p` is locally absolutely continuous (`(|φ|^p)' = O(|x - t|^{p-1})`)
  and the boundary terms vanish. The absolute convergence of the right-hand side is only known
  after the bound that follows (3.5), so that bound should come first.
- **(3.5).** It is the Hadamard expansion `φ'/φ = φ'(0) + ∑(1/(z - t) + 1/t)` with `φ'(0) = 0`. It
  is used at `z ∈ ℍ` in the last step, so state it for complex `z`, not only real `x`. The
  constant in the Tonelli bound depends on `z`.
