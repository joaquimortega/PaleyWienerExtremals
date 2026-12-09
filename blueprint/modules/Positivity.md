# Module `Positivity` (group E)

File: `PWExtremals/Positivity.lean`. Imports `Amplitudes` (for `alphaP`,
`AmplitudeIdentityStatement`), `FourierContinuation` (for `CosineRepresentation`), `PeriodicMap` (for
`UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`) and `PhaseMap` (for `phaseDomain` in
`ContourKernelStatement`). Downstream: `MainTheorems`.

Compiled equation numbers: (1.7) `eq:positive-integral` ((1.5) is `eq:fueq`), (4.4) `eq:L-axis`,
(8.1) `eq:imL`, (8.2) `eq:pos`.

## 1. Source

- Introduction, tex 181–186: `K_p` positive, continuous on `(0,∞)`, `K_p(y) ≤ C y^{-2/p} e^{-πy}`,
  formula (1.7) `φ̂_p(ξ) = 2∫₀^∞ K_p(y) cosh(ξy) dy`, absolute monotonicity on `[0, π)`, strict
  positivity of all derivatives on `(0, π)`; tex 212 (monotonicity for `p > 2`).
- §8 (title tex 1195; active text tex 1300–1317; tex 1198–1298 is commented out): `J_p`
  (tex 1302–1304), (8.1) (tex 1305), `φ_p = Im J_p`, the contour move and its justification
  (tex 1306–1311), (8.2) (tex 1313), the localization `0 < u < π/2` (tex 1314–1316).
- Inputs: (4.4) `eq:L-axis` (tex 722–725), Lemma 6.2 / (6.2), Lemma 6.5, the amplitude identity of §7.1.

## 2. Statements

(`ImagAxisPhaseStatement`, (4.4), is now defined in `Interfaces`; it was moved there from this
module after review E, RC6. It is listed below for reference.)

```lean
def closedQuadrant : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im}
def jFun (p : ℝ) (ρ : ℂ → ℂ) (z : ℂ) : ℂ :=
  alphaP p * z ^ (-(2 / p : ℂ)) * deriv ρ z ^ (-(1 / p : ℂ)) *
    Complex.exp (Real.pi * I * ρ z)
def coshTransform (K : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  2 * ∫ y in Ioi (0 : ℝ), K y * Real.cosh (ξ * y)
structure IsContourKernel (p : ℝ) (φ J : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn J (closedQuadrant \ {0})
  differentiableOn : DifferentiableOn ℂ J {z | 0 < z.re ∧ 0 < z.im}
  im_eq : ∀ x : ℝ, 0 < x → (J x).im = (φ x).re
  bound : ∃ C : ℝ, ∀ z ∈ closedQuadrant, z ≠ 0 →
    ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))

def ImagAxisPhaseStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2
def ContourKernelStatement (p : ℝ) : Prop :=
  2 < p → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W → IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      AmplitudeIdentityStatement p φ ρ (phaseDomain p W) ∧ IsContourKernel p φ (jFun p ρ)
def PhaseStripStatement (ρ : ℂ → ℂ) : Prop :=
  ∀ y : ℝ, 0 < y → 0 < (ρ (y * I)).re ∧ (ρ (y * I)).re < 1 / 2 ∧ 0 < (ρ (y * I)).im
def ContourIdentityStatement (φ J : ℂ → ℂ) : Prop :=
  ∀ ξ ∈ Ioo (-Real.pi) Real.pi,
    Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x)) atTop
      (𝓝 (coshTransform (fun y ↦ (J (y * I)).re) ξ))
def PositiveIntegralStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ K : ℝ → ℝ, ContinuousOn K (Ioi 0) ∧ (∀ y, 0 < y → 0 < K y) ∧
    (∃ C : ℝ, ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y))) ∧
    (∀ ξ ∈ Ioo (-Real.pi) Real.pi,
      Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x)) atTop
        (𝓝 (coshTransform K ξ))) ∧
    CosineRepresentation φ (fun ξ ↦ (coshTransform K ξ : ℂ))
def AbsolutelyMonotoneStatement (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioo (-Real.pi) Real.pi) ∧
    (∀ k : ℕ, ∀ ξ ∈ Ico 0 Real.pi, 0 ≤ iteratedDeriv k f ξ) ∧
    ∀ k : ℕ, ∀ ξ ∈ Ioo 0 Real.pi, 0 < iteratedDeriv k f ξ
```

Remarks.
- `jFun` is `J_p` written through the amplitude identity: where `sin(πϱ_p) ≠ 0`,
  `J_p = φ_p e^{iπϱ_p}/sin(πϱ_p) = α_p z^{-2/p} ϱ_p'^{-1/p} e^{iπϱ_p}`. In this form `J_p` has no
  removable singularities at the `τ_n` and is holomorphic wherever `ϱ_p` is, with `ϱ_p' ∉ (-∞,0]`.
- `IsContourKernel` is the corrected form of the source's "`J_p` is analytic in the closure of the
  right half-plane and `|J_p(z)| ≤ C e^{-π Im z}`" (false near `0`, see §6).
- **`ContourKernelStatement` is a gap of the source (notebook entry E1): §8 does not prove it
  correctly.** It asserts that the continued phase map `ρ` gives a kernel `jFun p ρ` with
  `IsContourKernel`; its proof plan is §4.4 below. `ρ` is existential (as in `PhaseMap`'s
  `LaplaceRepresentationStatement`) because `jFun p ρ` must be continuous on the edges of the
  quadrant, where only the analytic continuation of `ϱ_p` is meaningful.
- The values (8.1) and `Im Υ_p(1/2 + iy) = -π/2` used by `phaseStrip` are
  `UpsilonImAxisStatement p` and `UpsilonImHalfLineStatement p` of `PeriodicMap`; the former
  local predicate `PeriodicVerticalLinesStatement` was removed at the consolidation.
- (1.7) is stated twice: as the improper Fourier integral (what §8 proves) and in the
  cosine-representation form of Theorem 1.3 (what "`φ̂_p = 2∫K_p cosh`" means for the `L¹`
  density). For `p > 2` the improper integral converges but `φ_p ∉ L¹`.
- `p = 2` is excluded: `J_2(z) = e^{iπz}/(πz)` has a pole at `0`, `Re J_2(iy) = 0`, and the residue
  at `0` produces `φ̂_2 = 1`. The hypotheses of the planned theorems (`2 < p`, extremal `φ`, phase
  map data) are satisfiable by the existence results of the paper.

**Proved in the scaffold.**

```lean
theorem re_exp_mul_I_div_sin (w : ℂ) :
    (Complex.exp (I * w) / Complex.sin w).re =
      Real.sin (2 * w.re) / (Real.cosh (2 * w.im) - Real.cos (2 * w.re))
theorem re_exp_mul_I_div_sin_pos {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < Real.pi / 2) :
    0 < (Complex.exp (I * w) / Complex.sin w).re
theorem re_mem_Ioo_of_im_strictAnti {p c : ℝ} (hp : 2 < p) (hc : 0 < c) {Υ H : ℂ → ℂ}
    (hderiv : ∀ w : ℂ, 0 < w.im → HasDerivAt Υ (c / H w) w)
    (hH : ∀ w : ℂ, 0 < w.im → 0 < (H w).im)
    (h0 : ∀ y : ℝ, 0 < y → (Υ (y * I)).im = (p - 1) * Real.pi / 2)
    (h12 : ∀ y : ℝ, 0 < y → (Υ (1 / 2 + y * I)).im = -(Real.pi / 2))
    {w : ℂ} (hw : 0 < w.im) (hΥw : (Υ w).im = Real.pi / 2) :
    0 < w.re ∧ w.re < 1 / 2
theorem phaseStrip {p : ℝ} (hp : 2 < p) {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hℓ : 0 < p * ellP p)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hiy : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ Ω)
    (hΨ : ImagAxisPhaseStatement p W) (hax : UpsilonImAxisStatement p)
    (hhalf : UpsilonImHalfLineStatement p) :
    PhaseStripStatement ρ
theorem imaginaryAxis_real_pos {φ : ℂ → ℂ} (hφ : Continuous φ) (heven : ∀ z, φ (-z) = φ z)
    (hreal : ∀ z, φ (conj z) = conj (φ z)) (hzeros : ∀ z, φ z = 0 → z.im = 0)
    (h0 : φ 0 = 1) (y : ℝ) : (φ (y * I)).im = 0 ∧ 0 < (φ (y * I)).re
theorem re_jFun_pos {p : ℝ} {φ ρ : ℂ → ℂ} {Ω : Set ℂ} (hA : AmplitudeIdentityStatement p φ ρ Ω)
    {z : ℂ} (hz : z ∈ Ω) (hφim : (φ z).im = 0) (hφre : 0 < (φ z).re)
    (h0 : 0 < (ρ z).re) (h1 : (ρ z).re < 1 / 2) : 0 < (jFun p ρ z).re
```

**Planned theorems** (signatures type-checked in a scratch file):

```lean
theorem contourIdentity {p : ℝ} (hp : 2 < p) {φ J : ℂ → ℂ} (hJ : IsContourKernel p φ J) :
    ContourIdentityStatement φ J
theorem absolutelyMonotone {p : ℝ} (hp : 2 < p) {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0))
    (hpos : ∀ y, 0 < y → 0 < K y)
    (hbound : ∃ C : ℝ, ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y))) :
    AbsolutelyMonotoneStatement (coshTransform K)
theorem positiveIntegral {p : ℝ} (hp : 2 < p) {φ W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : IsExtremal p φ) (heven : ∀ z, φ (-z) = φ z) (hreal : ∀ z, φ (conj z) = conj (φ z))
    (hzeros : RealSimpleZeros φ) (hℓ : 0 < ellP p)
    (hΥ : IsPeriodicPrimitive p Υ)
    (hΨ : ImagAxisPhaseStatement p W) (hax : UpsilonImAxisStatement p)
    (hhalf : UpsilonImHalfLineStatement p)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hiy : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ Ω)
    (hA : AmplitudeIdentityStatement p φ ρ Ω) (hJ : IsContourKernel p φ (jFun p ρ))
    (hT : AnalyticityStatement p φ) :
    PositiveIntegralStatement p φ
```

`hΨ`, `hax` and `hhalf` are supplied by groups C and D (§3); `positiveIntegral` does not re-prove
them. `hJ` is supplied by `ContourKernelStatement` (gap in §8, §4.4). Its planned proof
`contourKernel` takes as hypotheses the uniform asymptotics `PhaseQuadrantAsymptoticStatement p`
(`PhaseMap`, also a gap of the source), `SchwarzReflectionInput`, the phase-map package
(`PhaseContinuationStatement p`, `PhaseMapHolomorphicStatement p`, `PhaseRealBoundaryStatement p`)
and the hypotheses of `amplitudeIdentity` (`Amplitudes`); its exact signature will be fixed
together with the local analysis of `H_p` at `0` (§4.4, step 3).

## 3. Dependencies

| Item | Source |
| --- | --- |
| `ImagAxisPhaseStatement p W` (4.4) | the interface in `Interfaces`, supplied by `Uniqueness.imagAxisPhase_of_even` (group C, proved from `hW` and `‖φ(-x)‖ = ‖φ(x)‖`) |
| `UpsilonImAxisStatement p` (8.1), `UpsilonImHalfLineStatement p` | `PeriodicMap` (group D, imported) |
| `0 < Im H_p` on `ℍ`, `0 < ℓ_p` | `PeriodicMap.PeriodicHImPosStatement`, `PeriodicMap.ellP_pos` (group D) |
| `IsPhaseMap p W Υ ρ Ω`, `iℝ₊ ⊆ Ω` (`p ≥ 3/2`) | PhaseMap (`isPhaseMap_phaseMap`, `PhaseDomainThreeHalvesStatement`) |
| `AmplitudeIdentityStatement p φ ρ Ω` | `Amplitudes.amplitudeIdentity` |
| `IsContourKernel p φ (jFun p ρ)` | `ContourKernelStatement` (this module): **gap in §8**, see §4.4 and §6 |
| uniform asymptotics of `ϱ_p` up to the imaginary axis (for `ContourKernelStatement`) | `PhaseMap.PhaseQuadrantAsymptoticStatement` (group D): also a gap of the source (review E, RC8) |
| holomorphy of `ϱ_p` on `Ω_p` | `PhaseMap.PhaseMapHolomorphicStatement` (group D) |
| `phaseDomain` | `PhaseMap` (group D, imported) |
| `AnalyticityStatement p φ` | `FourierContinuation.analyticity` (only for the cosine-representation clause) |
| evenness, reality, real zeros of `φ`, `φ(0) = 1` | `Competitors` (`UniqueExtremal.even`, `UniqueExtremal.conj_conj`), `RealSimpleZeros` (SimpleZeros), `hφ.1.2` |

## 4. Detailed proof

### 4.1 Positivity of `K_p(y) = Re J_p(iy)` (proved pieces, then assembly)

1. (8.2): `re_exp_mul_I_div_sin` (proved): with `w = u + iv`,
   `e^{iw} = e^{-v}(cos u + i sin u)`, `sin w = sin u cosh v + i cos u sinh v`, and
   `Re(a/b) = (Re a Re b + Im a Im b)/|b|²` gives `sin u cos u / (sin²u + sinh²v)`, which equals
   `sin 2u / (cosh 2v - cos 2u)`. Positivity for `0 < u < π/2` (proved):
   `sin 2u > 0` and `cos 2u < 1 ≤ cosh 2v`.
2. Localization (`phaseStrip`, proved): `x ↦ Im Υ_p(x + iη)` has derivative
   `Im(pℓ_p/H_p) = -pℓ_p Im H_p/|H_p|² < 0`, hence is strictly decreasing
   (`strictAnti_of_deriv_neg`). With (8.1), the companion value `-π/2` on `Re w = 1/2`, and
   `Im Υ_p(ϱ_p(iy)) = Im Ψ_p(iy) = π/2` ((4.4) and `IsPhaseMap.comp_eq`), the inequalities
   `-π/2 < π/2 < (p-1)π/2` (this is where `p > 2` enters) give `0 < Re ϱ_p(iy) < 1/2`;
   `Im ϱ_p(iy) > 0` from `IsPhaseMap.mapsTo`. No maximum principle or boundary correspondence is
   needed.
3. `φ_p(iy) > 0` (`imaginaryAxis_real_pos`, proved): `φ_p(iy)` is real by evenness and reality;
   `y ↦ φ_p(iy)` is continuous, equals `1` at `0`, and has no zero (zeros are real), so it is
   positive by the intermediate value theorem (`intermediate_value_uIcc`). This avoids the product
   (4.1).
4. `re_jFun_pos` (proved): at `z = iy ∈ Ω`, `sin(πϱ_p(z)) ≠ 0` (`Complex.sin_eq_zero_iff`, as
   `0 < Re πϱ_p < π/2`), so `jFun p ρ z = φ_p(z) e^{iw}/sin w` with `w = πϱ_p(z)` by the amplitude
   identity; then `Re(φ_p(z)·X) = φ_p(z) Re X > 0`.

### 4.2 The contour identity (`contourIdentity`), formalizable now

Fix `|ξ| < π`, `β = 2/p < 1`, and the bound `‖J z‖ ≤ C‖z‖^{-β} e^{-π Im z}` of `IsContourKernel`.
Work with rectangles (Mathlib has Cauchy's theorem for rectangles, not for sectors):

1. For `0 < ε < 1 < R < T`, apply
   `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` (empty exceptional
   set) to `f(z) = J(z) cos(ξz)` on the rectangle with corners `ε` and `R + iT`: continuity on the
   closed rectangle (`IsContourKernel.continuousOn`, the rectangle avoids `0`), holomorphy inside.
2. `T → ∞`: the top edge is `≤ R · C ε^{-β} e^{-(π-|ξ|)T} → 0`; the vertical edges converge
   absolutely (`|cos(ξ(x+iy))| ≤ cosh(ξy) ≤ e^{|ξ|y}`, so the integrand is
   `≤ C y^{-β} e^{-(π-|ξ|)y}` resp. `≤ C R^{-β} e^{-(π-|ξ|)y}`), using
   `intervalIntegral_tendsto_integral_Ioi`.
3. `ε → 0`: the bottom edge `∫_ε^R J(x)cos(ξx) dx → ∫_0^R` (integrable singularity `x^{-β}`), the
   left edge `i∫₀^∞ J(ε+iy) cos(ξ(ε+iy)) dy → i∫₀^∞ J(iy) cosh(ξy) dy` by dominated convergence
   (bound `C y^{-β} e^{-(π-|ξ|)y}` since `‖ε + iy‖ ≥ y`; `Complex.cos_mul_I` gives
   `cos(iξy) = cosh(ξy)`).
4. Take imaginary parts: `Im J(x) = φ(x)` (`im_eq`) and `cos(ξx)` real, so
   `∫₀^R φ(x)cos(ξx) dx = Re∫₀^∞ J(iy)cosh(ξy) dy - Re(∫₀^∞ J(R+iy) cos(ξ(R+iy)) dy)`; the last
   term is `≤ C R^{-β}/(π - |ξ|) → 0` as `R → ∞`. Multiply by `2`.

The small edge near `0` needs `β < 1`, i.e. `p > 2`; the right edge needs the factor `R^{-β}`
(with only `e^{-π Im z}` the large-arc/right-edge contribution is `O(1)`, not `o(1)`).

### 4.3 Absolute monotonicity (`absolutelyMonotone`), formalizable now

1. For `k ∈ ℕ` let `f_k(ξ) = 2∫₀^∞ K(y) y^k c_k(ξy) dy`, `c_k = cosh` (`k` even), `sinh` (`k` odd).
   On `|ξ| ≤ π - δ`, `|K(y) y^k c_k(ξy)| ≤ C y^{k-β} e^{-δy}`, integrable on `(0,∞)` since
   `β < 1` (`integrableOn_rpow_mul_exp_neg_mul_rpow` or split at `1`). By
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `HasDerivAt f_k (f_{k+1} ξ) ξ` for
   `|ξ| < π`.
2. By induction, `iteratedDeriv k (coshTransform K) = f_k` on `Ioo (-π) π`
   (`iteratedDeriv_succ`, `Filter.EventuallyEq.deriv_eq` on the open interval).
   `ContDiffOn ℝ ∞` follows from `contDiffOn_infty_iff_deriv_of_isOpen`.
3. Positivity: for `ξ ∈ (0, π)` the integrand of `f_k` is continuous and positive on `(0,∞)`, so
   `f_k(ξ) > 0` (`MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae`); at `ξ = 0`, `f_k(0) ≥ 0`
   (`= 0` for odd `k`).

### 4.4 The kernel bounds: `ContourKernelStatement` (gap in §8)

**This is not proved in the source** (notebook entry E1); `ContourKernelStatement` is the
corrected replacement of tex 1311, and this section is its proof plan. What is needed and why
it holds:

1. *Holomorphy and continuity.* `jFun p ρ` is holomorphic where `ϱ_p` is holomorphic with
   `ϱ_p' ∉ (-∞, 0]`: on the open quadrant (`Ω_p ⊇ Q` for `p ≥ 3/2`; `ϱ_p'(Ω_p) ∩ (-∞,0] = ∅` by
   Amplitudes §4.1), and across `(0,∞)` by Schwarz reflection (`ϱ_p` real and increasing on
   `(0,∞)`, `ϱ_p(τ_n) = n`, from the boundary correspondence of Theorem 3.6 and Lemma 6.2) — a
   PhaseMap fact.
2. *`Im J_p = φ_p` on `(0,∞)`*: the amplitude identity on the real axis (Amplitudes, real form).
3. *Bound at `0`.* `ϱ_p(0) = 0` and, from `Ψ_p(z) = log z + O(1)` (normalization of `W_p`) and
   `Υ_p(w) = (p-1) log w + O(1)` as `w → 0` (`H_p(w) ∼ H_p'(0) w`, `H_p'(0) = ∫|sin πx|^p x^{-2} dx`,
   for `p > 1`), `|ϱ_p(z)| ≍ |z|^{1/(p-1)}` and `|J_p(z)| ≍ |z|^{-1/(p-1)}` near `0`. Since
   `1/(p-1) < 2/p` for `p > 2`, this gives the bound with exponent `-2/p` near `0`.
4. *Bound at `∞`.* `|J_p| = α_p |z|^{-2/p} |ϱ_p'|^{-1/p} e^{-π Im ϱ_p}`; it suffices that
   `|ϱ_p'| ≥ c > 0` and `Im ϱ_p(z) ≥ Im z - C` on `{z ∈ Q̄ : |z| ≥ R}`. On `Re z > a_p` this follows
   from Lemma 6.5. Lemma 6.4 does not suffice on the strip `0 ≤ Re z ≤ a_p`: it gives only
   `Im ϱ_p(iy) = y + o(y)`, and `e^{-π(y + o(y))}` is not `O(e^{-πy})`. The missing input is
   **`PhaseQuadrantAsymptoticStatement`** (`PhaseMap`, group D, a gap of the source):
   `ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)` and `ϱ_p'(z) = 1 + O(1/|z|)` uniformly on
   `{Re z ≥ 0, Im z > 0, |z| ≥ R}`, in particular `Im ϱ_p(iy) = y + O(1/y)`. It follows from
   (6.5)–(6.6) on `{Re z ≥ 0, |z| > a_p}`, where `R` is analytic and `K` is the Cauchy integral
   of the real-analytic density `ω`, which decays like `e^{-(2-ε)πt}` (plan: `PhaseMap.md`, Q10).
   On the positive real axis the bound follows by continuity from the quadrant.

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `re_exp_mul_I_div_sin(_pos)`, `re_mem_Ioo_of_im_strictAnti`, `phaseStrip`, `imaginaryAxis_real_pos`, `re_jFun_pos` | **proved** | — |
| `absolutelyMonotone` | formalizable now | medium |
| `contourIdentity` | formalizable now | medium–hard (three limits) |
| cosine-representation clause of (1.7) from the improper integral and Theorem 1.3 (Dirichlet kernel: `2∫₀^R φ cos(ξx) dx = π⁻¹∫₀^π g(η)[D_R(η-ξ) + D_R(η+ξ)] dη → g(ξ)` for `g` real-analytic on `(-π,π)`; Riemann–Lebesgue `tendsto_integral_exp_inner_smul_cocompact`) | formalizable now | medium |
| `positiveIntegral` | conditional on `IsContourKernel p φ (jFun p ρ)` and the cross-group data of §3 | medium |
| `ContourKernelStatement` (**gap in §8**, plan §4.4) | conditional on `PhaseQuadrantAsymptoticStatement` (also a gap), the local behaviour of `H_p` at `0` and `SchwarzReflectionInput`; kept in this module | hard |

## 6. Source issues

1. **`J_p` is singular at `0`** (tex 1303–1304). `0` lies in the closed right half-plane and
   `ϱ_p(0) = 0`, so `sin(πϱ_p(0)) = 0` while `φ_p(0) = 1`. For `p = 2`, `J_2(z) = e^{iπz}/(πz)`
   (a pole whose residue produces `φ̂_2 = 1`). For `p > 2`, `|J_p(z)| ≍ |z|^{-1/(p-1)}` near `0`:
   integrable, and the small arc around `0` contributes nothing in the limit. "Analytic in the
   closure of the right half-plane" should be "analytic in the closed right half-plane minus `0`,
   with `|J_p(z)| = O(|z|^{-1/(p-1)})` at `0`". This, not the `τ_n`, is where `p > 2` is used (with
   (8.1)).
2. **Zeros of `sin(πϱ_p)`** (tex 1304–1305): in the closed right half-plane they are `0` and the
   `τ_n`; (8.1) alone does not exclude zeros on the imaginary axis. The monotonicity of `Im Υ_p` in
   `Re w` together with (8.1) and `Im Υ_p(1/2 + iy) = -π/2` gives `0 < Re ϱ_p(iy) < 1/2`, which
   does.
3. **Justification of the contour move** (tex 1311). The bound `|J_p(z)| ≤ C e^{-π Im z}` is
   (a) false near `0` (item 1); (b) insufficient at infinity: with it, the integral over the large
   arc (or the right edge of a rectangle) is `O(1)`, not `o(1)`; (c) not supplied by Lemma 6.5,
   which covers only `Re z > a_p`. Correct bound: `|J_p(z)| ≤ C|z|^{-2/p} e^{-π Im z}` on the
   closed quadrant minus `0`; it follows from `J_p = α_p z^{-2/p} ϱ_p'^{-1/p} e^{iπϱ_p}` (amplitude
   identity), the local behaviour of `ϱ_p` at `0`, and uniform asymptotics of `ϱ_p` (from (6.5))
   near the imaginary axis, `Im ϱ_p(iy) = y + O(1/y)` (`PhaseQuadrantAsymptoticStatement`), which
   the source states nowhere.
4. **Simplification: `J_p = α_p z^{-2/p} ϱ_p'^{-1/p} e^{iπϱ_p}`.** By the amplitude identity,
   this formula holds on `Ω_p` and makes the analyticity of `J_p` at the `τ_n` and elsewhere
   immediate.
5. **The bound for `K_p` in the introduction** (tex 181–182): "bounded by a constant times
   `y^{-2/p} e^{-πy}`" is true but not proved in §8; the factor `y^{-2/p}` matters at both ends
   (`K_p(y) ≍ y^{-1/(p-1)} → ∞` as `y → 0⁺`). It follows from the corrected bound in item 3.
6. **`0 < u < π/2`** (tex 1314–1316): needs the strict monotonicity of `x ↦ Im Υ_p(x + iη)`
   (from `Im(pℓ_p/H_p) < 0`), not only the values on the two vertical lines; and `p > 2` for
   `(p-1)π/2 > π/2`.
7. **Typos**: section title "Absolute monotonicty" (tex 1195); "absolutely mononotonic" (tex 185);
   "`\sin(\pi \varrho_p z))`" (tex 1304, unbalanced parenthesis).
8. **Numbering**: formula `eq:positive-integral` is (1.7) in the compiled source, not (1.5) (the
   README used (1.5) before the consolidation; corrected).
