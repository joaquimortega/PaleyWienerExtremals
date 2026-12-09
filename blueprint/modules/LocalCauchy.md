# Module `LocalCauchy` (group B)

File: `PWExtremals/LocalCauchy.lean`. Imports `CauchyTransform`.

## 1. Source

Lemma 3.2 (`e:cf:local`, tex lines 420–465). Let `τ` be a positive zero of `φ_p`. Then
`G_p(τ + i0) = 0` ((3.9) `eq:vert`), and as `η → 0` in `ℍ`:
- (3.6) `eq:smallp`: `G_p(τ + η) = C₁ i^{1-p} η^p + O(|η|)` for `0 < p < 1`;
- (3.7) `eq:pone`: `G_p(τ + η) = C₂ η log(1/η) + O(|η|)` for `p = 1`;
- (3.8) `eq:largep`: `G_p(τ + η) = C₃ η + o(|η|)` for `p > 1`, with
  `C₃ = ∫ t² |φ_p(t)|^p/(t - τ)² dt`.

The proof works with the model integral `J_p(η) = ∫_{-r}^r |t|^p/(t - η) dt` and the constant
`A = 2∫₀^∞ v^p/(1 + v²) dv`.

## 2. Statements

All powers and logarithms are principal (`Complex.cpow`, `Complex.log`). On `ℍ` this is the
paper's branch `0 < arg η < π`. Check at `η = iy`: `i^{1-p}(iy)^p = i y^p`, matching
`J_p(iy) ≈ i A y^p`.

**Constants (positivity proved).** They are explicit: `C₁ = A τ²|φ'(τ)|^p`, `C₂ = 2τ²|φ'(τ)|`,
`C₃` as in the paper. `localConstantA` takes the junk value `0` when `cos(πp/2) = 0` (e.g.
`p = 1`); it is used only for `-1 < p < 1`.

```lean
def localConstantA (p : ℝ) : ℝ := Real.pi / Real.cos (Real.pi * p / 2)
def localConstSmall (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : ℝ :=
  localConstantA p * τ ^ 2 * ‖deriv φ τ‖ ^ p
def localConstOne (φ : ℂ → ℂ) (τ : ℝ) : ℝ := 2 * τ ^ 2 * ‖deriv φ τ‖
def localConstLarge (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : ℝ :=
  ∫ t : ℝ, t ^ 2 * ‖φ t‖ ^ p / (t - τ) ^ 2

theorem localConstantA_pos {p : ℝ} (hp : -1 < p) (hp1 : p < 1) : 0 < localConstantA p
theorem localConstSmall_pos {p : ℝ} {φ : ℂ → ℂ} {τ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hτ : τ ≠ 0) (hd : deriv φ τ ≠ 0) : 0 < localConstSmall p φ τ
theorem localConstOne_pos {φ : ℂ → ℂ} {τ : ℝ} (hτ : τ ≠ 0) (hd : deriv φ τ ≠ 0) :
    0 < localConstOne φ τ
def LocalConstLargePosStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  0 < localConstLarge p φ τ
```

**Model integrals** (statements; no extremal function involved).

```lean
def localJ (p r : ℝ) (η : ℂ) : ℂ :=
  ∫ t in (-r)..r, ((|t| ^ p : ℝ) : ℂ) / ((t : ℂ) - η)

def LocalIntegralAStatement (p : ℝ) : Prop :=
  2 * ∫ v in Ioi (0 : ℝ), v ^ p / (1 + v ^ 2) = localConstantA p

def LocalJSmallStatement (p r : ℝ) : Prop :=
  (fun η : ℂ ↦ localJ p r η - localConstantA p * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

def LocalJOneStatement (r : ℝ) : Prop :=
  (fun η : ℂ ↦ localJ 1 r η - 2 * η * Complex.log (1 / η)) =O[𝓝[upperHalfPlane] 0] fun η ↦ η

def LocalJDivisionStatement (p r : ℝ) (k : ℕ) : Prop :=
  ∀ η ∈ upperHalfPlane, localJ p r η =
    (∑ j ∈ Finset.range (2 * k),
      η ^ j * ∫ t in (-r)..r, ((|t| ^ (p - 2 * k) : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j)) +
    η ^ (2 * k) * localJ (p - 2 * k) r η
```

**Lemma 3.2** (statements). `τ` is any real zero: the lemma holds at negative zeros with the same
constants, which the negative half of Lemma 3.5 needs.

```lean
def VerticalLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (fun y : ℝ ↦ cauchyG p φ (τ + y * I)) (𝓝[>] 0) (𝓝 0)

def LocalZeroLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (fun η : ℂ ↦ cauchyG p φ (τ + η)) (𝓝[upperHalfPlane] 0) (𝓝 0)

def LocalExpansionSmallStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG p φ (τ + η) - localConstSmall p φ τ * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

def LocalExpansionOneStatement (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG 1 φ (τ + η) - localConstOne φ τ * η * Complex.log (1 / η))
    =O[𝓝[upperHalfPlane] 0] fun η ↦ η

def LocalExpansionLargeStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  (fun η : ℂ ↦ cauchyG p φ (τ + η) - localConstLarge p φ τ * η)
    =o[𝓝[upperHalfPlane] 0] fun η ↦ η

def CauchyBoundaryContinuityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, ∃ c : ℂ, Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)
```

Sanity checks:
- `p = 2`: `G_2(n + η) = (i/2π)(1 - e^{2πiη}) = η + O(η²)` and `C₃ = π⁻² ∫ sin²(πt)/(t - n)² dt = 1`.
- `A = π/cos(πp/2)` was checked numerically for `p = -0.7, …, 0.9`.
- `|J_p(η) - A i^{1-p} η^p|/|η|` stays bounded (`≈ 2/(1 - p)`) for `p = 0.3, 0.7, -0.5`, also for
  nearly tangential `η = 10⁻³ e^{0.05i}`, `10⁻³ e^{3.0i}`.
- `|J_1(η) - 2η log(1/η)|/|η| ≈ π`.

## 3. Dependencies

- `CauchyTransform`: integrability lemmas, `OrthogonalityInput` (external, [BCOS, Lemma 3.3(a)]),
  `OrthogonalityIntegrableStatement`, `SegmentContinuationStatement`,
  `CauchyContinuationStatement` (for `CauchyBoundaryContinuityStatement`).
- `RealSimpleZeros φ` (interface, `SimpleZeros`): `φ'(τ) ≠ 0`, needed for the constants
  (`a(0) > 0`).
- Realness of `φ` on `ℝ` (`Competitors.IsExtremal.im_eq_zero`).

Planned theorem signatures:

```lean
-- context: variable {p r : ℝ} {k : ℕ} {τ₀ : ℝ} {φ W L : ℂ → ℂ} {τ σ : ℕ → ℝ}
-- (typechecked with `:= sorry` in a scratch file against the compiled modules)
theorem localIntegralA (hp : -1 < p) (hp1 : p < 1) : LocalIntegralAStatement p
theorem localJSmall (hp : -1 < p) (hp1 : p < 1) (hr : 0 < r) : LocalJSmallStatement p r
theorem localJOne (hr : 0 < r) : LocalJOneStatement r
theorem localJDivision (hr : 0 < r) (hk : -1 < p - 2 * k) : LocalJDivisionStatement p r k
theorem verticalLimit (hp : 0 < p) (hφ : IsExtremal p φ) (hortho : OrthogonalityInput p φ)
    (hτ : φ τ₀ = 0) : VerticalLimitStatement p φ τ₀
theorem localExpansionSmall (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ)
    (hτ : φ τ₀ = 0) : LocalExpansionSmallStatement p φ τ₀
theorem localExpansionOne (hφ : IsExtremal 1 φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput 1 φ) (hτ : φ τ₀ = 0) :
    LocalExpansionOneStatement φ τ₀
theorem localExpansionLarge (hp : 1 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ) (hτ : φ τ₀ = 0) :
    LocalExpansionLargeStatement p φ τ₀
theorem localConstLarge_pos (hp : 1 < p) (hφ : IsExtremal p φ) (hτ : φ τ₀ = 0) :
    LocalConstLargePosStatement p φ τ₀
theorem localZeroLimit (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ) (hτ : φ τ₀ = 0) :
    LocalZeroLimitStatement p φ τ₀
theorem cauchyBoundaryContinuity (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ) :
    CauchyBoundaryContinuityStatement p φ
```

## 4. Detailed proof

**A. `A = π/cos(πp/2)`, `-1 < p < 1`** — formalizable now (moderate). Substituting `u = v²`
(`integral_comp_rpow_Ioi`) gives `∫₀^∞ v^p/(1 + v²) dv = ½ ∫₀^∞ u^{s-1}/(1 + u) du` with
`s = (p + 1)/2 ∈ (0, 1)`. Then `t = u/(1 + u)` turns this into the Beta integral
`∫₀¹ t^{s-1}(1 - t)^{-s} dt = B(s, 1 - s) = Γ(s)Γ(1 - s) = π/sin(πs) = π/cos(πp/2)`
(`Complex.betaIntegral`, `Complex.Gamma_mul_Gamma_eq_betaIntegral`,
`Complex.Gamma_mul_Gamma_one_sub`). Mathlib lacks the ready-made Mellin transform
`∫₀^∞ u^{s-1}/(1 + u) du = π/sin πs`; the change of variables on `(0, 1) ↔ (0, ∞)` must be done by
hand (`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`).

**B. `LocalJSmallStatement`, `-1 < q < 1`** — formalizable now. Prefer homogeneity to the
paper's series argument.
- `0 < q < 1`: since `∫_{-r}^r |t|^q/t dt = 0` (odd, absolutely convergent),
  `J_q(η) = K(η) - η ∫_{|t|>r} |t|^q/(t(t - η)) dt`, where
  `K(η) = η ∫_ℝ |t|^q/(t(t - η)) dt`. The subtracted term is `η` times a function holomorphic for
  `|η| < r`, hence `O(|η|)`.
- `-1 < q < 0`: `K(η) = ∫_ℝ |t|^q/(t - η) dt` converges absolutely, and
  `J_q = K - ∫_{|t|>r} |t|^q/(t - η) dt`. The second term is holomorphic for `|η| < r`, with value
  `0` at `η = 0` by oddness, hence `O(|η|)`.
- In both cases `K` is holomorphic on `ℍ` and `K(λη) = λ^q K(η)` for `λ > 0`. So
  `f(η) = K(η)/η^q` satisfies `η f'(η) = 0` (differentiate `f(λη) = f(η)` at `λ = 1`), and `f` is
  constant (`IsOpen.is_const_of_deriv_eq_zero`). Since `K(i) = i ∫ |t|^q/(1 + t²) dt = iA`,
  `K(η) = A i^{1-q} η^q`.
- `q = 0` needs no separate argument: the formula of the first case gives
  `A_0 = 2∫₀^∞ dv/(1 + v²) = π`, and the homogeneity argument works verbatim. Alternatively,
  `J_0(η) = log(r - η) - log(-r - η) = iπ + O(η)`, since `t ↦ log(t - η)` is a primitive
  (`t - η` stays in the lower half-plane); this agrees with `A i η⁰ = iπ`.

The paper's route also works. Compute `J_p(iy) = i^{1-p}(iy)^p (A - 2∫_{r/y}^∞ ...)`. Expand
`y^p ∫_{r/y}^∞ v^p/(1 + v²) dv = ∑_{k≥0} (-1)^k r^{p-1-2k} y^{2k+1}/(2k + 1 - p)` for `y < r`
(this needs `p < 1`). Then use the identity theorem from agreement on the segment
`{iy : 0 < y < r}`, which has an accumulation point (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).
This route is correct (its remainder `-2i·S(-iη)`, with `S` the odd series, is holomorphic in
`|η| < r`); homogeneity is a simplification, not a correction.

**C. `LocalJOneStatement`** — formalizable now. Since `t ↦ t² - η²` stays in the slit plane for
`t ∈ [0, r]`, `J_1(η) = ∫₀^r 2tη/(t² - η²) dt = η(log(r² - η²) - log(-η²))`. Moreover
`log(-η²) = 2 log η - iπ` for `0 < arg η < π`. Hence
`J_1(η) = 2η log(1/η) + η(log(r² - η²) + iπ)`.

**D. `LocalJDivisionStatement`** — formalizable now (easy). Use
`t^{2k} = (t - η) ∑_{j<2k} t^{2k-1-j} η^j + η^{2k}` (`Commute.geom_sum₂_mul`) and `t^{2k} = |t|^{2k}`,
then integrate (all integrable since `p - 2k > -1`).

**E. Local decomposition of `G` at `τ`** — formalizable from `SegmentContinuationStatement`-type
arguments. Choose `r < |τ|/2` with `φ ≠ 0` on `0 < |x - τ| ≤ 2r`. Put
`ψ = dslope φ τ` (so `φ(ζ) = (ζ - τ)ψ(ζ)`, `ψ(τ) = φ'(τ) ≠ 0` real), and on a small closed square
around `τ` let `c(ζ) = ζ exp((p/2) log ψ(ζ)²)`. Then `c` is holomorphic, real on `ℝ`, with
`x w(x) = |x - τ|^p c(x)` and `c(τ) = τ |φ'(τ)|^p`. For `η ∈ ℍ`, `|η| < r`:
`G(τ + η) = (τ + η)[c(τ + η) J_p(η) + h₁(η) + E(η)]`, where
- `h₁(η) = ∫_{-r}^r |t|^p (c(τ + t) - c(τ + η))/(t - η) dt` is holomorphic: the difference
  quotient is jointly continuous and holomorphic in `η`;
- `E(η) = ∫_{|x-τ|>r} x w/(x - τ - η) dx` is holomorphic for `|η| < r`.

So `G(τ + η) = a(η) J_p(η) + h(η)` with `a(η) = (τ + η)c(τ + η)`, `a(0) = τ²|φ'(τ)|^p > 0` for
either sign of `τ`, and `h` holomorphic near `0`.

**F. (3.9) `VerticalLimitStatement`** — formalizable now. Write
`G(τ + iy) = (τ + iy)[∫ x w (x - τ)/((x - τ)² + y²) + iy ∫ x w/((x - τ)² + y²)]`. Both integrands
are dominated by `|x w(x)/(x - τ)|`, which is integrable (`OrthogonalityIntegrableStatement`),
because `|s/(s² + y²)| ≤ 1/|s|` and `y|s|/(s² + y²) ≤ ½`. By dominated convergence
(`tendsto_integral_filter_of_dominated_convergence`) the first tends to `∫ x w/(x - τ) = 0`
(`OrthogonalityInput`) and the second to `0`.

**G. `h(0) = 0`.** `J_p(iy) → 0` as `y ↓ 0`:
- `p < 1`: `O(y^p)`.
- `p = 1`: `O(y log 1/y)`.
- `p > 1`: by D, `J_p = P + η^{2k} J_q`, where `P(0) = ∫ |t|^q t^{2k-1} = 0` by oddness and
  `η^{2k} J_q = O(|η|^p log)`.

With F, this gives `h(0) = lim h(iy) = 0`; `h` is holomorphic, so `h(η) = O(|η|)`.

**H. The three expansions.**
- `0 < p < 1`: `a(η)J_p(η) = a(0) A i^{1-p} η^p + O(|η|)`, because `a(η) - a(0) = O(|η|)`,
  `J_p = O(|η|^p)`, and B. So `C₁ = A τ²|φ'(τ)|^p`.
- `p = 1`: likewise with C, `C₂ = 2 τ²|φ'(τ)|`.
- `p > 1`: let `2k` be the even integer with `-1 < q = p - 2k ≤ 1`, so `k ≥ 1`. By D and B/C,
  `J_p = P + o(|η|^{2k-1})`, since `η^{2k} J_q = O(|η|^{2k + min(q,0)} log)`. Hence
  `G(τ + η) = h̃(η) + o(|η|)` with `h̃ = aP + h` holomorphic and `h̃(0) = 0`, so
  `G(τ + η) = h̃'(0) η + o(|η|)`. To identify `h̃'(0) = C₃` along `η = iy`, use (1.2):
  `G(τ + iy)/(iy) = (τ + iy) ∫ x w/((x - τ - iy)(x - τ)) dx → τ ∫ x w/(x - τ)² dx`. Dominated
  convergence applies with dominant `|x| w/(x - τ)²`, integrable iff `p > 1`. By (1.2) again,
  `τ ∫ x w/(x - τ)² = ∫ x² w/(x - τ)² = C₃`. `C₃ > 0` and finite (integrand `≥ 0`,
  `O(|x - τ|^{p-2})` near `τ`).

**I.** `LocalZeroLimitStatement` follows from each expansion. `CauchyBoundaryContinuityStatement`
follows from `LocalZeroLimitStatement` at zeros and `CauchyContinuationStatement` elsewhere.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| positivity of `A`, `C₁`, `C₂` | proved | — |
| `localJDivision` | formalizable now | easy |
| `localJOne` | formalizable now | moderate |
| `localJSmall` (homogeneity, all `-1 < q < 1` including `q = 0`) | formalizable now | moderate–hard |
| `localIntegralA` | formalizable now; Mathlib has Beta/Gamma but not this Mellin transform | moderate |
| `verticalLimit`, `localConstLarge_pos` | formalizable now | moderate |
| `localExpansion*` | from E–H | hard (bookkeeping of holomorphic remainders) |

Conditional only on `OrthogonalityInput` (external) and the cross-group facts listed in §3.

## 6. Source issues

- **(3.9) `eq:vert`.** "We see that" hides the use of (1.2) at `τ` together with dominated
  convergence (step F).
- **The decomposition `G_p(τ + η) = ∫ |t|^p a(t)/(t - η) dt + R(η)`.** It silently absorbs the
  factor `τ + η`. With `a` the holomorphic extension of `(τ + t)²|φ(τ + t)/t|^p`,
  `C₁ = A τ²|φ_p'(τ)|^p`, `C₂ = 2τ²|φ_p'(τ)|`. `a(0) > 0` needs a simple zero (Lemma 2.3). Since
  `τ² > 0`, the lemma holds at negative zeros too; the reflection statement after (3.18) needs
  this.
- **The odd series.** `y^p ∫_{r/y}^∞ v^p/(1 + v²) dv = ∑_k (-1)^k r^{p-1-2k} y^{2k+1}/(2k + 1 - p)`
  (correct for `0 < p < 1`, `y < r`). The identity theorem is then applied from agreement on a
  segment; a homogeneity argument is simpler.
- **`p > 1`.** `q = p - 2k ∈ (-1, 1]`, so "as in one of the first two cases" does not cover
  `q ∈ (-1, 0]`. The first case works verbatim for `-1 < q < 1` (`A_q = π/cos(πq/2)` is finite),
  and `q = 0` is the elementary logarithm. The conclusion `J_p = P + o(|η|^{2k-1})` is correct.
- **`C₃`.** `C₃` arises as `τ ∫ t|φ|^p/(t - τ)² dt`. It equals the stated `∫ t²|φ|^p/(t - τ)²` by
  (1.2), and positivity is then trivial.
