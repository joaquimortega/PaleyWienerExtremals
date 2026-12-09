/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.MassDerivative
public import PWExtremals.ConformalImage

/-!
# Strict monotonicity of `p 𝓜_p` (§5.2–5.3, Lemma 5.3, Theorem 1.2)

Theorem 1.2 (`thm:monotonicity`, equation (1.6) `eq:monotonicity`):
`d/dp (1/(p 𝓜_p)) = -∫ |φ_p|^p (1 + p log |φ_p|) / (p² 𝓜_p²) < 0` and `p ↦ p 𝓜_p` is strictly
increasing on `(0, ∞)`.

The chain, with the sign corrections found while preparing this file (see the guide):

* `RegularizedIdentity` is the corrected equation (5.5) (`e:eq:regularized`): the source has
  `|φ_p|²` instead of `|φ_p|^p` and `+ R Im F(iR)` instead of `- R Im F(iR)`. Checked
  numerically at `p = 2`.
* `BridgeLimit` is equation (5.6) (`e:eq:bridge`), correct as printed; it follows from (5.5),
  Lemma 5.2 (`CorrectionLimit`) and `log φ_p(iy)/y → π` (the interface `LogAxisGrowth`)
  (`Monotonicity.bridgeLimit_of_regularizedIdentity`, proved here).
* `KeyInequality` is Lemma 5.3 (inequality (5.7) `eq:keyin`). It makes every interval
  `(τ_n, τ_{n+1})` contribute positively to the left side of (5.6) (`IntervalPositivity`), so
  that limit is **positive** (the source says "negative"), which is exactly
  `EntropyPositivityStatement`.
* `Monotonicity.monotonicity_of_massDerivative` (proved here): Lemma 5.1 and the positivity
  give Theorem 1.2.

The boundary values of `Q = π⁻¹ arg Ψ_p⁻¹` used in Lemma 5.3 (`ArgBoundaryValues`) are supplied by
`ArgBoundaryValuesStatement`, from the boundary curves of `ConformalImage` and `PowerIdentity`
and the boundary correspondence of `Ψ_p` (the interface `HasBoundaryCorrespondence`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The numerator `∫ |f|^p (1 + p log |f|)` of equation (1.6). -/
def entropyIntegral (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ x : ℝ, ‖f x‖ ^ p * (1 + p * Real.log ‖f x‖)

/-- Theorem 1.2 (`thm:monotonicity`): for every family `φ` of extremal functions,
`p ↦ 𝓜_p` is `C¹` on `(0, ∞)`, equation (1.6) holds with a negative right-hand side, and
`p ↦ p 𝓜_p` is strictly increasing on `(0, ∞)`. -/
def MonotonicityStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    (∀ p : ℝ, 0 < p →
      HasDerivAt (fun q ↦ 1 / (q * extremalValue q))
        (-entropyIntegral p (φ p) / (p ^ 2 * extremalValue p ^ 2)) p ∧
      -entropyIntegral p (φ p) / (p ^ 2 * extremalValue p ^ 2) < 0) ∧
    StrictMonoOn (fun p ↦ p * extremalValue p) (Ioi 0)

/-- The inequality in (1.6), in the form of the right-hand side of (5.6):
`∫ |φ_p|^p log |φ_p| + 𝓜_p / p > 0`, together with the integrability of `|φ_p|^p log |φ_p|`
(so that the junk value of a non-integrable `logMoment` cannot make it trivial). -/
def EntropyPositivityStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖) ∧ 0 < logMoment p φ + extremalValue p / p

/-! ### The Poisson integral (§5.2) -/

/-- `g` is the vertical boundary value of `F` on `ℝ`: `F(x + iy) → g(x)` as `y → 0⁺`. For
`F = G_p` the limit exists at every real `x` (Lemma 3.2 at the zeros, `G_p(0) = 0`). -/
def IsVerticalBoundaryValue (F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (g x))

/-- The counting function `n_+(x) = #{n ≥ 1 : τ_n ≤ x}` of the positive zeros. -/
def zeroCount (τ : ℕ → ℝ) (x : ℝ) : ℕ := Nat.card {n : ℕ // 1 ≤ n ∧ τ n ≤ x}

/-- The weight `R²/(x² + R²) = R · Im (1/(x - iR))`, i.e. `π R` times the Poisson kernel of `ℍ`
at `iR`. -/
def poissonWeight (R x : ℝ) : ℝ := R ^ 2 / (x ^ 2 + R ^ 2)

/-- `F` belongs to the Hardy space `H²` of the upper half-plane. -/
def InHardyTwo (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upperHalfPlane ∧ ∃ C : ℝ, ∀ y : ℝ, 0 < y →
    Integrable (fun x : ℝ ↦ ‖F (x + y * I)‖ ^ 2) ∧ ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 ≤ C

/-- External input [Garnett, Ch. II]: a function in the Hardy space `H²` of the upper
half-plane is the Poisson integral of its (a.e. vertical) boundary values. -/
def HardyPoissonInput : Prop :=
  ∀ (F : ℂ → ℂ) (f : ℝ → ℂ), InHardyTwo F →
    (∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) →
    ∀ z ∈ upperHalfPlane,
      F z = ((z.im / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, f t / ((‖z - t‖ ^ 2 : ℝ) : ℂ)

/-- External input, a corollary of M. Riesz's theorem on conjugate functions (Zygmund)
[J. B. Garnett, *Bounded Analytic Functions*, Ch. III] that is not stated in this form in the
literature: a holomorphic function on `ℍ` with bounded nonnegative imaginary part is uniformly
in `L²(dx/(1 + x²))` on the lines `Im z = y`, `0 < y ≤ 1`. Replaces the BMO step of §5.2.
Derivation: the Herglotz representation with `0 ≤ Im G ≤ M` has `b = 0` and an absolutely
continuous measure with density `≤ M/π`; transported to the disc, `G` has bounded imaginary
part, so `|G|²` has a positive harmonic majorant `U = c Im z + P[ν]` with `∫ dν/(1 + t²) < ∞`
(M. Riesz, Zygmund); and `∫ P_y(x - t)/(1 + x²) dx = π P_{1+y}(t) ≤ 2/(1 + t²)` for `y ≤ 1`
gives the uniform bound. -/
def BoundedImaginaryPartInput : Prop :=
  ∀ (G : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ G upperHalfPlane →
    (∀ z ∈ upperHalfPlane, 0 ≤ (G z).im ∧ (G z).im ≤ M) →
    ∃ C : ℝ, ∀ y ∈ Ioc (0 : ℝ) 1,
      Integrable (fun x : ℝ ↦ ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2)) ∧
        ∫ x : ℝ, ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2) ≤ C

/-- The function `F = G_p L / z²` of §5.2, `L` a branch of `log φ_p` on `ℍ`. -/
def correctionF (p : ℝ) (φ L : ℂ → ℂ) (z : ℂ) : ℂ := cauchyG p φ z * L z / z ^ 2

/-- Corrected equation (5.5) (`e:eq:regularized`): with `g = G_p(· + i0)`, for every `R > 0`,
`2 ∫_0^∞ n_+(x) Re g(x)/x² · R²/(x² + R²) dx`
`= ∫ |φ|^p log |φ| · R²/(x² + R²) dx - R Im F(iR)`, where `F = G_p log φ_p / z²` and
`-R Im F(iR) = Im G_p(iR) log φ_p(iR) / R`. The left integrand is integrable. -/
def RegularizedIdentity (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R →
    IntegrableOn (fun x : ℝ ↦ (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x)
      (Ioi 0) ∧
    2 * ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x =
      (∫ x : ℝ, ‖φ x‖ ^ p * Real.log ‖φ x‖ * poissonWeight R x) +
        (cauchyG p φ (R * I)).im * Real.log ‖φ (R * I)‖ / R

/-- Equation (5.5), corrected, for the extremal function. Proof: (5.4) for `F = G_p L / z²`
(from `HardyPoissonInput`, given `F ∈ H²`) at `z = iR`, imaginary parts, with
`L(x + i0) = log |φ_p(x)| - iπ n_+(x)` for `x > 0` and the evenness of `Im F(· + i0)`; the
boundary function is in `L²` by Fatou. `EnvelopeBound` gives the integrability of
`|φ|^p log |φ|`. The membership `F ∈ H²` is the separate gap `CorrectionInHardyStatement`. -/
def RegularizedIdentityStatement (p : ℝ) : Prop :=
  ∀ (φ L : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    ZeroEnumeration φ τ → Tendsto τ atTop atTop → RealSimpleZeros φ → IsLogBranch φ L →
    IsVerticalBoundaryValue (cauchyG p φ) g → Continuous g → EnvelopeBound p φ →
    InHardyTwo (correctionF p φ L) → HardyPoissonInput → RegularizedIdentity p φ τ g

/-- The claim of §5.2 (tex lines 774–775) that `F = G_p log φ_p / z²` lies in `H²`. The
source's argument (`|Im G_p(x + i0)| ≤ C`, hence `G_p ∈ BMO`, and `|log φ_p(z)| ≤ C|z|` away
from the zeros) is a sketch. The hypotheses below are those of the route in the guide (§4.2),
but the list is not known to be sufficient: uniform control of `G_p log φ_p` near the zeros
may require further local bounds. -/
def CorrectionInHardyStatement (p : ℝ) : Prop :=
  ∀ (φ L : ℂ → ℂ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    RealSimpleZeros φ → IsLogBranch φ L → IsVerticalBoundaryValue (cauchyG p φ) g →
    Continuous g → EnvelopeBound p φ → BoundedImaginaryPartInput →
    InHardyTwo (correctionF p φ L)

/-- Equation (5.6) (`e:eq:bridge`):
`lim_{R → ∞} 2 ∫_0^∞ n_+(x) Re g(x)/x² · R²/(x² + R²) dx = ∫ |φ|^p log |φ| + 𝓜_p / p`. -/
def BridgeLimit (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦
      2 * ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x)
    atTop (𝓝 (logMoment p φ + extremalValue p / p))

/-! ### The reflection argument (§5.3) -/

/-- Boundary behaviour of `G_p` on `(τ_n, τ_{n+1})` (Lemmas 3.4–3.5, Group B): with
`θ = arg g`, `Im g(x) = π x² |φ(x)|^p`, `g` is continuous, `θ' = 𝓜_p Im g / |g|² > 0`
(equation (3.15) `u:eq:boundary-mod`: `θ' = -V_p' = -Im (𝓜_p / g)`), and `θ` runs from
`π/2 (1 - min(1, p))` to `π/2 (1 + min(1, p))`. -/
structure BoundaryArgumentData (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop where
  continuous : Continuous g
  im_eq : ∀ x : ℝ, (g x).im = Real.pi * x ^ 2 * ‖φ (x : ℂ)‖ ^ p
  hasDerivAt_arg : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    HasDerivAt (fun t ↦ arg (g t)) (extremalValue p * (g x).im / ‖g x‖ ^ 2) x
  tendsto_left : ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun t ↦ arg (g t)) (𝓝[>] (τ n)) (𝓝 (Real.pi / 2 * (1 - min 1 p)))
  tendsto_right : ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun t ↦ arg (g t)) (𝓝[<] (τ (n + 1))) (𝓝 (Real.pi / 2 * (1 + min 1 p)))

/-- Lemma 5.3 ((5.7) `eq:keyin`), stated without the inverse functions `x_n(θ)`: if
`τ_n < x < x' < τ_{n+1}` and `arg g(x) + arg g(x') = π` (i.e. `θ = π/2 ∓ ξ`), then
`|g(x)|/x > |g(x')|/x'`. -/
def KeyInequality (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x x' : ℝ, τ n < x → x < x' → x' < τ (n + 1) →
    arg (g x) + arg (g x') = Real.pi → ‖g x'‖ / x' < ‖g x‖ / x

/-- External input (the lower Harnack inequality in a disc, in the form used for Hopf's
boundary point lemma): a function harmonic on the open disc `B(c, r)`, continuous on the closed
disc and positive in the open disc satisfies `J(z) ≥ (r - |z - c|)/(r + |z - c|) J(c)`, hence
grows at least linearly along every inward radius. [T. Ransford, *Potential Theory in the
Complex Plane*, §1.3, Harnack's inequality] (reference to be checked); for the boundary point
lemma itself [D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Lemma 3.4]. Provable from Mathlib's
`InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul` (Poisson formula) and the
kernel bound `poissonKernel c w ≥ (r - ‖w - c‖)/(r + ‖w - c‖)` on the circle. -/
def HopfLemmaInput : Prop :=
  ∀ (J : ℂ → ℝ) (c w₀ : ℂ) (r : ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd J (Metric.ball c r) →
    ContinuousOn J (Metric.closedBall c r) → (∀ w ∈ Metric.ball c r, 0 < J w) →
    w₀ ∈ Metric.sphere c r →
      ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, κ * t ≤ J (w₀ + (t : ℂ) * (c - w₀))

/-- External input (extended maximum principle, [T. Ransford, *Potential Theory in the Complex
Plane*, Thm 3.6.9] (theorem number to be checked)): a bounded harmonic function on an open set
whose complement has nonempty interior, with nonnegative lower boundary limits at all but
finitely many boundary points, is nonnegative. Ransford assumes the boundary non-polar; here
`(interior Ωᶜ).Nonempty` implies it, since the orthogonal projection of the frontier of each
component of `Ω` onto a suitable line contains an interval, while `∞` and the finite set `E`
are polar. -/
def ExtendedMinimumPrincipleInput : Prop :=
  ∀ (J : ℂ → ℝ) (Ω : Set ℂ) (E : Finset ℂ), IsOpen Ω → (interior Ωᶜ).Nonempty →
    InnerProductSpace.HarmonicOnNhd J Ω → (∃ C : ℝ, ∀ w ∈ Ω, |J w| ≤ C) →
    (∀ w ∈ frontier Ω, w ∉ E → ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Ω, ‖z - w‖ < δ → -ε ≤ J z) →
    ∀ z ∈ Ω, 0 ≤ J z

/-- Lemma 3.4, first part (Group B): `G_p` continues analytically across every real point
that is neither `0` nor a zero of `φ_p`. -/
def AnalyticContinuationAcross (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (Metric.ball (x : ℂ) r) ∧
    ∀ z ∈ Metric.ball (x : ℂ) r, 0 < z.im → H z = cauchyG p φ z

/-- (3.18) with Lemma 3.5 for `Ψ_p` (Group B `BoundaryCurveStatement`, Group C
`BoundaryArcStatement`): on `(τ_n, τ_{n+1})`, `n ≥ 1`,
`Ψ_p(z) → log sin θ(x) + i(-πpn - θ(x))` as `z → x` in `ℍ`, where `θ = arg g`. -/
def ArcBoundaryValues (p : ℝ) (W : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 ((Real.log (Real.sin (arg (g x))) : ℂ) +
        ((-(Real.pi * p * n) - arg (g x) : ℝ) : ℂ) * I))

/-- Boundary values of `Q = π⁻¹ arg Ψ_p⁻¹` (from Theorem 3.6, the boundary curves and Group C's
`FrontierImageDomainStatement`): if `z_k ∈ ℍ` and `Ψ_p(z_k)` tends to a finite frontier point
`w` of `Δ_p`, then `arg z_k → 0` if `Im w < 0` and `arg z_k → π` if `Im w > π`. -/
def ArgBoundaryValues (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ w ∈ frontier (imageDomain p), ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
    Tendsto (fun k ↦ shiftedMap p W (z k)) atTop (𝓝 w) →
      (w.im < 0 → Tendsto (fun k ↦ arg (z k)) atTop (𝓝 0)) ∧
      (Real.pi < w.im → Tendsto (fun k ↦ arg (z k)) atTop (𝓝 Real.pi))

/-- Supplier for the hypothesis `ArgBoundaryValues` of `KeyInequalityStatement`, from the frontier
characterization of `Δ_p` (`FrontierImageDomainStatement`), the boundary arcs
(`BoundaryArcStatement`), the corners for `p < 1` (`ZeroCornerLimitStatement`, in the
coordinates of `ImageDomain` by `ZeroCornerLimitStatement.tendsto_shiftedMap`) and the boundary
correspondence of `Ψ_p`. A frontier point with `Im w < 0` is an arc point or a corner
`arcPoint p n θ` over some `x > 0`, one with `Im w > π` a reflected one over some `x < 0`; the
boundary correspondence forces `z_k → x`. Here `τ` and `σ` coincide with the enumerations of
`BoundaryArcStatement` (a zero enumeration is unique). -/
def ArgBoundaryValuesStatement (p : ℝ) : Prop :=
  ∀ (φ W : ℂ → ℂ) (τ σ : ℕ → ℝ), 0 < p → IsExtremal p φ → IsNormalizedPrimitive p φ W →
    ConformalImage p W → ZeroEnumeration φ τ → ZeroEnumeration (fun z ↦ φ (-z)) σ →
    HasBoundaryCorrespondence (shiftedMap p W) → BoundaryArcStatement p φ W →
    (p < 1 → ZeroCornerLimitStatement p W τ σ) → FrontierImageDomainStatement p →
    ArgBoundaryValues p W

/-- Lemma 5.3 for the extremal function. Proof (§5.3): with `Q = π⁻¹ arg Ψ_p⁻¹` (the source
writes `π⁻¹ Im Ψ_p⁻¹`), `J = Q ∘ R_n - Q ≥ 0` on `Ω_n = Δ_p ∩ R_n Δ_p ∩ {v < χ_n}`
(`ExtendedMinimumPrincipleInput`), `J > 0` inside, and Hopf's lemma at the lower half of the
arc `∂S_n^+` gives (5.8), equivalent to (5.7) by `(log Ψ_p⁻¹)' = G_p(Ψ_p⁻¹)/(𝓜_p Ψ_p⁻¹)`.
The boundary regularity of `Ψ_p⁻¹` on the arcs comes from `AnalyticContinuationAcross`,
`ArcBoundaryValues`, `HasBoundaryCorrespondence` and the inverse function theorem; the
boundary values of `Q` from `ArgBoundaryValues` (supplied by `ArgBoundaryValuesStatement`). -/
def KeyInequalityStatement (p : ℝ) : Prop :=
  ∀ (φ W : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    ZeroEnumeration φ τ → Tendsto τ atTop atTop → RealSimpleZeros φ →
    IsNormalizedPrimitive p φ W → PowerIdentity p φ W → ConformalImage p W →
    IsVerticalBoundaryValue (cauchyG p φ) g → BoundaryArgumentData p φ τ g →
    AnalyticContinuationAcross p φ → ArcBoundaryValues p W τ g → ArgBoundaryValues p W →
    HasBoundaryCorrespondence (shiftedMap p W) →
    HopfLemmaInput → ExtendedMinimumPrincipleInput → KeyInequality τ g

/-- Every interval `(τ_n, τ_{n+1})` contributes positively to the left side of (5.6), for
every positive nonincreasing weight (in (5.6): `R²/(x² + R²)` and, after `R → ∞`, `1`). -/
def IntervalPositivity (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ → ℝ, AntitoneOn w (Ioi 0) → (∀ x : ℝ, 0 < x → 0 < w x) →
    IntegrableOn (fun x ↦ (g x).re / x ^ 2 * w x) (Ioo (τ n) (τ (n + 1))) ∧
    0 < ∫ x in Ioo (τ n) (τ (n + 1)), (g x).re / x ^ 2 * w x

/-- §5.3: `KeyInequality` gives `IntervalPositivity` by the substitution `θ = arg g(x)` on
`(τ_n, τ_{n+1})`, `Re g/x² dx = cot θ |g|²/(𝓜_p x²) dθ`, and pairing `θ = π/2 ∓ ξ`. -/
def IntervalPositivityStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → 0 < extremalValue p →
    ZeroEnumeration φ τ → BoundaryArgumentData p φ τ g → KeyInequality τ g →
    IntervalPositivity τ g

/-- The left side of (5.6) is positive: splitting `(0, ∞)` at the zeros,
`2 ∫ n_+ Re g/x² w_R = 2 ∑_n n ∫_{τ_n}^{τ_{n+1}} Re g/x² w_R ≥ 2 ∫_{τ_1}^{τ_2} Re g/x² w_R`,
whose limit as `R → ∞` is positive. Hence `EntropyPositivityStatement`. -/
def BridgePositivityStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → ZeroEnumeration φ τ →
    Tendsto τ atTop atTop → RegularizedIdentity p φ τ g → IntervalPositivity τ g →
    BridgeLimit p φ τ g → 0 < logMoment p φ + extremalValue p / p

namespace Monotonicity

/-- `R²/(x² + R²) → 1` as `R → ∞`. -/
theorem tendsto_poissonWeight (x : ℝ) : Tendsto (fun R ↦ poissonWeight R x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ ↦ x ^ 2 + R ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun R : ℝ ↦ 1 - x ^ 2 / (x ^ 2 + R ^ 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h1)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have : x ^ 2 + R ^ 2 ≠ 0 := by positivity
  unfold poissonWeight
  field_simp
  ring

/-- `0 ≤ R²/(x² + R²) ≤ 1` for `R > 0`. -/
theorem poissonWeight_mem {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ poissonWeight R x ∧ poissonWeight R x ≤ 1 := by
  unfold poissonWeight
  have h : 0 < x ^ 2 + R ^ 2 := by positivity
  exact ⟨by positivity, (div_le_one h).2 (by nlinarith [sq_nonneg x])⟩

/-- Equation (5.6) from the corrected (5.5), Lemma 5.2 and `log φ_p(iy)/y → π`, by dominated
convergence. -/
theorem bridgeLimit_of_regularizedIdentity {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} {τ : ℕ → ℝ}
    {g : ℝ → ℂ} (hid : RegularizedIdentity p φ τ g) (hcorr : CorrectionLimit p φ)
    (hlog : LogAxisGrowth φ) (hint : Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖)) :
    BridgeLimit p φ τ g := by
  have h1 : Tendsto (fun R : ℝ ↦ ∫ x : ℝ, ‖φ x‖ ^ p * Real.log ‖φ x‖ * poissonWeight R x)
      atTop (𝓝 (logMoment p φ)) := by
    unfold logMoment
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖‖φ x‖ ^ p * Real.log ‖φ x‖‖) ?_ ?_ hint.norm ?_
    · refine Eventually.of_forall fun R ↦ hint.aestronglyMeasurable.mul ?_
      exact (Measurable.aestronglyMeasurable (by unfold poissonWeight; fun_prop))
    · filter_upwards [eventually_gt_atTop 0] with R hR
      refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨h0, h1⟩ := poissonWeight_mem hR x
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · refine Eventually.of_forall fun x ↦ ?_
      simpa using (tendsto_poissonWeight x).const_mul (‖φ x‖ ^ p * Real.log ‖φ x‖)
  have h2 : Tendsto (fun R : ℝ ↦ (cauchyG p φ (R * I)).im * Real.log ‖φ (R * I)‖ / R) atTop
      (𝓝 (extremalValue p / p)) := by
    have h := hcorr.mul hlog
    have e : extremalValue p / (p * Real.pi) * Real.pi = extremalValue p / p := by
      field_simp
    rw [e] at h
    refine h.congr fun R ↦ ?_
    ring
  refine (h1.add h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact ((hid R hR).2).symm

/-- Derivative of `1/(q M(q))` (the calculus step of (1.6)). -/
theorem hasDerivAt_one_div_mul {M : ℝ → ℝ} {D p : ℝ} (hp : 0 < p) (hM : HasDerivAt M D p)
    (hMp : 0 < M p) :
    HasDerivAt (fun q ↦ 1 / (q * M q)) (-(M p + p * D) / (p ^ 2 * M p ^ 2)) p := by
  have h1 : HasDerivAt (fun q ↦ q * M q) (1 * M p + p * D) p := (hasDerivAt_id' p).mul hM
  have h2 := h1.inv (by positivity : p * M p ≠ 0)
  simp only [one_div]
  convert h2 using 1
  ring

/-- `d/dp (p M(p)) > 0` on `(0, ∞)` gives strict monotonicity of `p M(p)`. -/
theorem strictMonoOn_mul {M D : ℝ → ℝ} (hM : ∀ p : ℝ, 0 < p → HasDerivAt M (D p) p)
    (hpos : ∀ p : ℝ, 0 < p → 0 < M p + p * D p) :
    StrictMonoOn (fun p ↦ p * M p) (Ioi 0) := by
  have hd : ∀ p : ℝ, 0 < p → HasDerivAt (fun q ↦ q * M q) (M p + p * D p) p := by
    intro p hp
    have h : HasDerivAt (fun q ↦ q * M q) (1 * M p + p * D p) p := (hasDerivAt_id' p).mul (hM p hp)
    rwa [one_mul] at h
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun p hp ↦ (hd p hp).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioi] at hp
    rw [(hd p hp).deriv]
    exact hpos p hp

/-- Theorem 1.2 from Lemma 5.1 and the inequality `∫ |φ_p|^p log |φ_p| + 𝓜_p/p > 0` for every
`p > 0` (`𝓜_p > 0` follows from the existence of the extremal family). -/
theorem monotonicity_of_massDerivative (hmass : MassDerivativeStatement)
    (hent : ∀ p : ℝ, 0 < p → EntropyPositivityStatement p) : MonotonicityStatement := by
  intro φ hext
  have hMpos : ∀ p : ℝ, 0 < p → 0 < extremalValue p :=
    fun p hp ↦ (hext p hp).extremalValue_pos hp
  obtain ⟨hC1, hder⟩ := hmass φ hext
  -- `∫ |φ_p|^p (1 + p log |φ_p|) = 𝓜_p + p ∫ |φ_p|^p log |φ_p|`
  have hE : ∀ p : ℝ, 0 < p →
      entropyIntegral p (φ p) = extremalValue p + p * logMoment p (φ p) := by
    intro p hp
    have hi1 : Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ p) := (hext p hp).1.1.2
    have hi2 := ((hder p hp).1).const_mul p
    unfold entropyIntegral logMoment
    rw [← (hext p hp).lpMass_eq, lpMass, ← integral_const_mul,
      ← integral_add hi1 hi2]
    congr 1
    funext x
    ring
  have hpos : ∀ p : ℝ, 0 < p → 0 < extremalValue p + p * logMoment p (φ p) := by
    intro p hp
    have h := (hent p hp hp (φ p) (hext p hp)).2
    have : extremalValue p + p * logMoment p (φ p) =
        p * (logMoment p (φ p) + extremalValue p / p) := by
      field_simp
      ring
    rw [this]
    exact mul_pos hp h
  refine ⟨hC1, fun p hp ↦ ⟨?_, ?_⟩, strictMonoOn_mul (fun p hp ↦ (hder p hp).2) hpos⟩
  · rw [hE p hp]
    exact hasDerivAt_one_div_mul hp (hder p hp).2 (hMpos p hp)
  · rw [hE p hp]
    have := hMpos p hp
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hpos p hp)) (by positivity)

end Monotonicity

end PWExtremals
