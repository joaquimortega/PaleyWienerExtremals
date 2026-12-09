# Module `Amplitudes` (group E)

File: `PWExtremals/Amplitudes.lean`. Imports `Interfaces` only. Downstream: `FourierContinuation`,
`Positivity`.

Equation numbers below are those of the **compiled** source (checked against the `.aux` file):
(7.1) `eq:diffrho`, (7.2) `eq:identity`, (7.3) `a:eq:A`, (7.4) `a:eq:amplitude`,
(7.5) `a:eq:amplitude-Laplace`, (7.6) `a:eq:T-symmetry`, (7.7) `eq:Apm`,
(7.8) `a:eq:convolution-bounds`, (7.9) `eq:Tpm`, (7.10) `eq:remarkable`. (The task description
used other numbers for some of these.)

## 1. Source

- §7.1 (tex 1043–1105). (7.1) and (7.2) (tex 1045, 1047); the real amplitude formula
  `φ_p(x) = α_p x^{-2/p} ϱ_p'(x)^{-1/p} sin(πϱ_p(x))`, `α_p = (𝓜_p/(pℓ_p))^{1/p}` and the sign
  claim (tex 1048–1050); `A_±` (7.3) and the complex representation (7.4) on `Ω_p` (tex 1051–1059).
- Lemma 7.1 (`a:lem:amplitudes`, tex 1062–1101): (7.5), (7.6), the expansion (7.7), the segment
  convolution, `B₁`, `e_±`, `d`, `a_±` (tex 1077–1083), the bounds (7.8), the formula
  `A_± = e^{±iπ(1/2-1/p)}(1 + 𝓛a_±)` and the Gamma step (tex 1088–1094), `T_±` (7.9), and the
  symmetry argument (tex 1097–1100).
- (7.10) (`eq:remarkable`, `p = 1`) is a remark and is not formalized.
- Inputs from elsewhere: Lemma 6.5 (`lem:Laplace`, eq. (6.7)); (4.3) `eq:L-formula`; (6.2)
  `p:eq:periodic` / (6.3) `eq:peridentity`; the definition of `ϱ_p = Υ_p⁻¹ ∘ Ψ_p` (tex 981).

## 2. Statements

Sign convention: `s = 1` is `+`, `s = -1` is `-`.

**Objects.**

```lean
def alphaP (p : ℝ) : ℝ := (extremalValue p / (p * ellP p)) ^ (1 / p)
def horizontalStrip (c : ℝ) : Set ℂ := {ξ | |ξ.im| < c}
structure IsLaplaceKernel (a : ℝ) (B : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ B (horizontalStrip (2 * Real.pi))
  even : ∀ ξ, B (-ξ) = B ξ
  conj_apply : ∀ ξ, B (conj ξ) = conj (B ξ)
  bound : ∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
    ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|)
def laplacePhase (p : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ
def segConv (f g : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ξ * ∫ t in (0 : ℝ)..1, f (t * ξ) * g ((1 - t) * ξ)
def convPow (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n + 1 => segConv (convPow f n) f
def expSeries (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, (s * Real.pi * I) ^ (n + 1) / (n + 1).factorial * convPow B n ξ
def kernelOne (B : ℂ → ℂ) (ξ : ℂ) : ℂ := -(ξ * B ξ)
def binomSeries (p : ℝ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, Ring.choose (-(1 / p) : ℂ) (n + 1) * convPow (kernelOne B) n ξ
def ampKernel (p : ℝ) (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  binomSeries p B ξ + expSeries s B ξ + segConv (binomSeries p B) (expSeries s B) ξ
def ampT (p : ℝ) (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  1 + ξ * ∫ t in (0 : ℝ)..1, (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (t * ξ)
def amplitude (p : ℝ) (ρ : ℂ → ℂ) (s z : ℂ) : ℂ :=
  deriv ρ z ^ (-(1 / p : ℂ)) * Complex.exp (s * Real.pi * I * (ρ z - z))
```

`convPow f n = f^{*(n+1)}`. The parametrized segment convolution `ξ∫₀¹ f(tξ)g((1-t)ξ)dt` is the
paper's `∫₀^ξ f(t)g(ξ-t)dt` along `[0, ξ]`, for real and complex `ξ` alike. `IsLaplaceKernel a B`
together with `∀ z, a < re z → ρ z = laplacePhase p B z` is exactly the interface
`LaplaceRepresentation p a ρ` unpacked (which includes the reality of `B` since the
consolidation; both directions are proved: `laplaceRepresentation_of_isLaplaceKernel` and
`LaplaceRepresentation.exists_isLaplaceKernel`).

**Cross-group facts** (see §3). The exact logarithmic forms used to derive the amplitude
identity are stated in their canonical modules: (4.3) is `LogFormulaStatement p φ W L`
(`PowerIdentity`, group B, the shifted form `W_p = p L + 2 log z - log G_p + log 𝓜_p`; it gives
the paper's `Ψ_p = log π + 2 log z + p L - log G_p` when `𝓜_p > 0`), and (6.2) is
`UpsilonEqOnStatement p` together with `LogSinPiStatement` (`PeriodicMap`, group D, with the
branch `logSinPi` of `log sin(πz)`). The former local restatements `LogIdentityStatement` and
`PeriodicLogIdentityStatement` were removed at the consolidation.

**Amplitude identities.** The display after (7.2), continued to `Ω`; (7.4) on a right half-plane;
the real form with the sign claim. After review E (RC1) the real form records `ϱ_p'(x) > 1/2`
(not only `> 0`), which the proof in §4.3 gives and which yields the envelope `EnvelopeBound`.

```lean
def AmplitudeIdentityStatement (p : ℝ) (φ ρ : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, φ z = alphaP p * z ^ (-(2 / p : ℂ)) * deriv ρ z ^ (-(1 / p : ℂ)) *
    Complex.sin (Real.pi * ρ z)
def AmplitudeRepresentationStatement (p : ℝ) (φ ρ : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
    φ z = alphaP p / (2 * I) * z ^ (-(2 / p : ℂ)) *
      (Complex.exp (Real.pi * I * z) * amplitude p ρ 1 z -
        Complex.exp (-(Real.pi * I * z)) * amplitude p ρ (-1) z)
def RealAmplitudeStatement (p : ℝ) (φ ρ : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ x : ℝ, σ < x → (ρ x).im = 0 ∧ (deriv ρ x).im = 0 ∧ 1 / 2 < (deriv ρ x).re ∧
    φ x = ((alphaP p * x ^ (-(2 / p)) * (deriv ρ x).re ^ (-(1 / p)) *
      Real.sin (Real.pi * (ρ x).re) : ℝ) : ℂ)
```

**The envelope** (supplier of the interface `EnvelopeBound`, used in §5.2 by `Monotonicity`;
proved): for `x > max σ 1`, `x² |φ_p(x)|^p = |α_p|^p |sin πϱ_p(x)|^p / ϱ_p'(x) ≤ 2 |α_p|^p`;
on `[-max σ 1, max σ 1]`, `|φ_p| ≤ 1` (`IsExtremal.norm_le_one`); for `x < 0`, evenness
(`UniqueExtremal.even`). No circularity: §§6–7 use only Lemma 5.2 from §5 (`CorrectionLimit`).

```lean
/-- The envelope `sup_x x² |φ_p(x)|^p < ∞` (interface `EnvelopeBound`, used in §5.2) from the real
amplitude formula: `x² |φ_p(x)|^p = |α_p|^p |sin πϱ_p(x)|^p / ϱ_p'(x) ≤ 2 |α_p|^p` for large `x`,
`|φ_p| ≤ 1` on bounded sets, and evenness. -/
theorem envelopeBound_of_realAmplitude {p : ℝ} (hp : 0 < p) {φ ρ : ℂ → ℂ}
    (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) (heven : ∀ z, φ (-z) = φ z)
    (hA : RealAmplitudeStatement p φ ρ) : EnvelopeBound p φ := by
  ...
```

**Lemma 7.1.**

```lean
def AmplitudeLaplaceStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ s : ℂ, (s = 1 ∨ s = -1) → ∀ z : ℂ, σ < z.re →
    z ^ (-(2 / p : ℂ)) * amplitude p (laplacePhase p B) s z =
      Complex.exp (s * Real.pi * I * (1 / 2 - 1 / p)) / (Real.Gamma (2 / p) : ℂ) *
        ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (2 / p - 1) : ℝ) : ℂ) * ampT p s B ξ
def AmpTRegularStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (s = 1 ∨ s = -1) →
    DifferentiableOn ℂ (ampT p s B) (horizontalStrip (2 * Real.pi)) ∧
    ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C c : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ δ →
      ‖ampT p s B ξ‖ ≤ C * Real.exp (c * |ξ.re|)
def AmpTEntireStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (s = 1 ∨ s = -1) → ∃ c : ℝ, HasExpTypeLE (ampT p s B) c
```

**Proved in the scaffold** (symmetry (7.6) and bounds (7.8)):

```lean
theorem laplaceRepresentation_of_isLaplaceKernel {p a : ℝ} {B ρ : ℂ → ℂ}
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) :
    LaplaceRepresentation p a ρ
theorem LaplaceRepresentation.exists_isLaplaceKernel {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) :
    ∃ B : ℂ → ℂ, IsLaplaceKernel a B ∧ ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z
theorem segConv_neg {f g f' g' : ℂ → ℂ} {c₁ c₂ : ℂ} (hf : ∀ ζ, f (-ζ) = c₁ * f' ζ)
    (hg : ∀ ζ, g (-ζ) = c₂ * g' ζ) (ξ : ℂ) :
    segConv f g (-ξ) = -(c₁ * c₂) * segConv f' g' ξ
theorem convPow_neg_of_even {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (n : ℕ) (ξ : ℂ) :
    convPow B n (-ξ) = (-1) ^ n * convPow B n ξ
theorem convPow_kernelOne_neg {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (n : ℕ) (ξ : ℂ) :
    convPow (kernelOne B) n (-ξ) = -1 * convPow (kernelOne B) n ξ
theorem expSeries_neg {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    expSeries 1 B (-ξ) = -1 * expSeries (-1) B ξ
theorem binomSeries_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    binomSeries p B (-ξ) = -1 * binomSeries p B ξ
theorem ampKernel_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    ampKernel p 1 B (-ξ) = -1 * ampKernel p (-1) B ξ
theorem ampT_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    ampT p 1 B (-ξ) = ampT p (-1) B ξ
theorem ampT_zero (p : ℝ) (s : ℂ) (B : ℂ → ℂ) : ampT p s B 0 = 1
theorem segConv_conj {f g f' g' : ℂ → ℂ} (hf : ∀ ζ, f (conj ζ) = conj (f' ζ))
    (hg : ∀ ζ, g (conj ζ) = conj (g' ζ)) (ξ : ℂ) :
    segConv f g (conj ξ) = conj (segConv f' g' ξ)
theorem ampT_conj {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    ampT p (-1) B ξ = conj (ampT p 1 B (conj ξ))
theorem ampT_imaginaryAxis_im {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (-ζ) = B ζ)
    (hB' : ∀ ζ, B (conj ζ) = conj (B ζ)) (s : ℝ) : (ampT p 1 B (I * s)).im = 0
def IsSegmentStar (S : Set ℂ) : Prop := ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * ξ ∈ S
theorem norm_convPow_le {B : ℂ → ℂ} {S : Set ℂ} {w : ℂ → ℝ} {C : ℝ} (hS : IsSegmentStar S)
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    (hC : 0 ≤ C) (hB : ∀ ξ ∈ S, ‖B ξ‖ ≤ C * Real.exp (w ξ)) (n : ℕ) :
    ∀ ξ ∈ S, ‖convPow B n ξ‖ ≤ C ^ (n + 1) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial
theorem norm_convPow_le_of_linear {B₁ : ℂ → ℂ} {S : Set ℂ} {w : ℂ → ℝ} {C : ℝ}
    (hS : IsSegmentStar S)
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    (hC : 0 ≤ C) (hB : ∀ ξ ∈ S, ‖B₁ ξ‖ ≤ C * ‖ξ‖ * Real.exp (w ξ)) (n : ℕ) :
    ∀ ξ ∈ S, ‖convPow B₁ n ξ‖ ≤
      C ^ (n + 1) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 1) / (2 * n + 1).factorial
```

(Also proved: `kernelOne_neg`, `convPow_conj`, `kernelOne_conj`, `expSeries_conj`,
`binomSeries_conj`, `ampKernel_conj`, `conj_intervalIntegral_zero_one`.) The bounds are used with
`S = {|Im ξ| ≤ δ}` and `w = (a+ε)|Re ξ|` (strip case; here `w(tξ) + w((1-t)ξ) = w(ξ)` exactly), and
with `S = ℂ`, `w = c‖ξ‖` (entire case). The parity lemmas need no summability: `tsum_neg` and
`conj_tsum` hold unconditionally.

**Planned theorems** (signatures type-checked against the scaffold in a scratch file):

```lean
theorem amplitudeIdentity {p : ℝ} (hp : 0 < p) {φ W Υ ρ L : ℂ → ℂ} {Ω : Set ℂ}
    (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hW : IsNormalizedPrimitive p φ W) (hΥ : IsPeriodicPrimitive p Υ)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hU : UpsilonEqOnStatement p) (hS : LogSinPiStatement)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hΩ : IsOpen Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im) :
    AmplitudeIdentityStatement p φ ρ Ω
theorem amplitudeRepresentation {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : Differentiable ℂ φ) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeIdentityStatement p φ ρ Ω)
    (hΩ : ∃ R : ℝ, {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ Ω) :
    AmplitudeRepresentationStatement p φ ρ
theorem realAmplitude {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) : RealAmplitudeStatement p φ ρ
theorem laplace_cpow_mul_exp {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * z ^ (-(r : ℂ))
theorem amplitudeLaplace {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    AmplitudeLaplaceStatement p B
theorem ampTRegular {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    AmpTRegularStatement p B
theorem ampTEntire {p : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : ∃ c, HasExpTypeLE B c) :
    AmpTEntireStatement p B
```

Sanity check `p = 2`: `𝓜_2 = 1`, `ℓ_2 = π²/2`, so `α_2 = (1/π²)^{1/2} = 1/π`; `ϱ_2 = id`, `B = 0`,
`A_± = 1`, `T_± = 1`, and (7.4) reads `sinc(πz) = (1/π)(e^{iπz} - e^{-iπz})/(2iz)`; (7.5) reads
`z^{-1} = Γ(1)⁻¹ ∫₀^∞ e^{-zξ} dξ`. All hypotheses above are satisfiable (`B = 0` is a Laplace
kernel of every exponent `a`).

## 3. Dependencies

| Used by | Item | Source |
| --- | --- | --- |
| `amplitudeIdentity` | `IsNormalizedPrimitive`, `IsPeriodicPrimitive`, `IsPhaseMap` | Objects/Interfaces |
| | (4.3): `IsLogBranch φ L`, `LogFormulaStatement p φ W L` | `PowerIdentity` (group B); the implementation imports it |
| | (6.2): `UpsilonEqOnStatement p`, `LogSinPiStatement` | `PeriodicMap` (group D), `Ls = logSinPi`; the implementation imports it |
| | `0 < (cauchyG p φ z).im` | `CauchyTransform.im_cauchyG_pos` (group B) |
| | `0 < (periodicH p w).im` | `PeriodicMap.PeriodicHImPosStatement` (group D) |
| | `0 < extremalValue p`, `0 < ellP p` | `Competitors.IsExtremal.extremalValue_pos`, `PeriodicMap.ellP_pos` |
| | `IsOpen Ω`, `ρ` holomorphic on `Ω` (for `Ω = phaseDomain p W`) | `PhaseMap.PhaseMapHolomorphicStatement` (group D; openness is the proved `isOpen_phaseDomain`) |
| `amplitudeRepresentation` | `IsLaplaceKernel a B` + representation | the interface `LaplaceRepresentation` (supplied by `PhaseMap.LaplaceRepresentationStatement`, group D) |
| | `Ω ⊇ {Re z > R, Im z > 0}` | Lemma 6.3 (`PhaseMap.PhaseDomainQuadrantStatement`) |
| `amplitudeLaplace`, `ampTRegular`, `ampTEntire`, `laplace_cpow_mul_exp` | none (pure analysis) | — |
| `envelopeBound_of_realAmplitude` (proved) | `RealAmplitudeStatement`, `\|φ\| ≤ 1` on `ℝ`, evenness | `realAmplitude`; `Competitors.IsExtremal.norm_le_one`, `UniqueExtremal.even` |

No `...Input` is needed: every step is either formalizable now or a cross-group result.

## 4. Detailed proof

### 4.1 The amplitude identity on `Ω` (`amplitudeIdentity`), formalizable now from the inputs

This replaces the boundary-value derivation of the paper (via (7.1)–(7.2) on the real axis) by an
interior one with exact logarithms; no root of unity has to be determined.

1. For `z ∈ Ω ⊆ ℍ` put `w = ρ z ∈ ℍ` (`hρ.subset`, `hρ.mapsTo`). Differentiate `Υ ∘ ρ = Ψ_p` on the
   open set `Ω` (`hρ.comp_eq`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp`):
   `pℓ_p ρ'(z)/H_p(w) = 𝓜_p/G_p(z)` (`hΥ.hasDerivAt`, `hW.hasDerivAt`; `shiftedMap` has the
   derivative of `W`). Hence `ρ'(z) = (𝓜_p/(pℓ_p)) H_p(w)/G_p(z)`; `G_p(z), H_p(w) ≠ 0` by `hG`,
   `hH`.
2. `Complex.log (ρ' z) = Real.log (𝓜_p/(pℓ_p)) + log H_p(w) - log G_p(z)`: the right side `R`
   satisfies `exp R = ρ' z` (`Complex.exp_add`, `Complex.exp_log`) and `Im R ∈ (-π, π)` because
   `arg H_p(w), arg G_p(z) ∈ (0, π)` (`Complex.arg_lt_pi_iff`, positivity of `Im`); conclude with
   `Complex.log_exp`. In particular `ρ'(z) ∉ (-∞, 0]` on `Ω`, so principal powers of `ρ'` are
   harmless there.
3. From `hF` at `z` (i.e. `Ψ_p(z) = W(z) - log(𝓜_p/π) = log π + 2 log z + p L(z) - log G_p(z)`,
   using `Real.log_div` and `𝓜_p > 0`) and from `hU hp Υ hΥ` at `w` with `Ls = logSinPi`
   (`exp (logSinPi w) = sin (π w)` by `hS`), and `Υ(w) = Ψ_p(z)`:
   `p L(z) = p Ls(w) - log H_p(w) + log G_p(z) - 2 log z = p Ls(w) - log ρ'(z) + log(𝓜_p/(pℓ_p))
   - 2 log z`.
4. Divide by `p ≠ 0` and exponentiate: `φ z = exp (L z)` (`IsLogBranch.exp_eq`),
   `exp (Ls w) = sin (π w)`, `exp (-(1/p) log ρ') = ρ'^{-1/p}` and `exp (-(2/p) log z) = z^{-2/p}`
   (`Complex.cpow_def_of_ne_zero`), `exp ((1/p) log(𝓜_p/(pℓ_p))) = α_p`
   (`Real.rpow_def_of_pos`, `Complex.ofReal_exp`). This is `AmplitudeIdentityStatement`.

### 4.2 The half-plane form (7.4) (`amplitudeRepresentation`), formalizable now

1. `laplacePhase p B` is holomorphic on `{Re z > a}` with derivative
   `1 + ∫₀^∞ e^{-zξ}(-ξ B(ξ)) dξ = 1 + 𝓛B₁(z)`: differentiation under the integral
   (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`, dominating function
   `C ξ e^{-(x₀ - a - 2ε)ξ}` on a ball around `z₀`). Since `ρ = laplacePhase p B` on the open
   half-plane, `deriv ρ = deriv (laplacePhase p B)` there (`Filter.EventuallyEq.deriv_eq`).
2. `‖𝓛B₁(z)‖ ≤ C/(Re z - a - ε)²`; fix `σ ≥ R` with `‖𝓛B₁‖ ≤ 1/2` on `Re z > σ`. There
   `ρ' ∈ ball 1 (1/2)` (slit plane), so `z ↦ ρ'(z)^{-1/p}` and `z ↦ z^{-2/p}` are holomorphic
   (`DifferentiableAt.cpow`, `Complex.slitPlane`).
3. Algebra: `e^{iπz}A_+ - e^{-iπz}A_- = ρ'^{-1/p}(e^{iπρ} - e^{-iπρ}) = 2i ρ'^{-1/p} sin(πρ)`
   (`Complex.sin`, `Complex.exp_add`). So the right side of (7.4) is
   `α_p z^{-2/p} ρ'^{-1/p} sin(πρ)`, holomorphic on `U = {Re z > σ}`.
4. Both sides are holomorphic on the convex `U` and agree on the open nonempty
   `U ∩ ℍ ⊆ Ω` by 4.1; conclude with `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`
   (`DifferentiableOn.analyticOnNhd`, `Convex.isPreconnected`).

### 4.3 The real form and the sign claim (`realAmplitude`), formalizable now

`B` real on `ℝ` (`conj_apply`) gives `laplacePhase p B x` and `𝓛B₁(x)` real for real `x > a`
(`integral_conj`). With `σ` as in 4.2, `ρ'(x) = 1 + 𝓛B₁(x) ∈ (1/2, 3/2)`; the lower bound
`ρ'(x) > 1/2` is the clause of `RealAmplitudeStatement` used by
`envelopeBound_of_realAmplitude`. For real `x > 0`,
`(x : ℂ)^{-2/p} = ((x^{-2/p} : ℝ) : ℂ)` and `(ρ' x)^{-1/p}` real (`Complex.ofReal_cpow`), and
`sin(π ρ(x))` is real. The positive factor `α_p x^{-2/p} ρ'(x)^{-1/p}` gives the sign claim.

### 4.4 Lemma 7.1 (`amplitudeLaplace`, `ampTRegular`, `ampTEntire`)

Notation: `𝓛f(z) = ∫₀^∞ e^{-zξ} f(ξ) dξ`, `b = ρ - z = 1/2 - 1/p + 𝓛B`, `r = 2/p > 0`.

1. **Convolution bounds** (done: `norm_convPow_le`, `norm_convPow_le_of_linear`). On
   `S_δ = {|Im ξ| ≤ δ}` with `w = (a+ε)|Re ξ|` and `C = C_{ε,δ}`; for `B₁` use
   `‖B₁ ξ‖ ≤ C ‖ξ‖ e^{w(ξ)}`. The paper's factor `π^{n-1}` is not needed.
2. **Binomial coefficients.** `‖Ring.choose (-(1/p)) n‖ ≤ (1 + 1/p)^n` (induction with
   `Ring.choose_succ_succ` or `Ring.choose_eq_smul` / `descPochhammer`; each factor
   `|-(1/p) - k|/(k+1) ≤ 1 + 1/p`). Formalizable now, short.
3. **Growth of the series.** On `S_δ`, using `‖ξ‖ ≤ |Re ξ| + δ`:
   `‖e_±(ξ)‖ ≤ Σ π^{n+1} C^{n+1} ‖ξ‖^n / ((n+1)! n!) e^{w}` (sub-exponential) and
   `‖d(ξ)‖ ≤ Σ (1+1/p)^{n+1} C^{n+1} ‖ξ‖^{2n+1}/(2n+1)! e^{w} ≤ √c sinh(√c ‖ξ‖) e^{w}`,
   `c = (1+1/p)C`. So `d`, `e_±`, `a_±` and `T_±` are `O(e^{(a+ε+√c)|Re ξ|})` on `S_δ`. The
   exponent `a_p + π` of the source is not obtained this way (see §6); any finite exponent
   suffices. Mathlib: `Summable.of_norm_bounded`, `Real.summable_pow_div_factorial`,
   `Real.hasSum_sinh`, `Real.sinh_eq_tsum`, `Summable.tsum_le_tsum`.
4. **Holomorphy** (for `AmpTRegularStatement`). Each `convPow B n` is holomorphic on the open
   strip, by induction: `segConv f g ξ = ξ ∫₀¹ f(tξ) g((1-t)ξ) dt` is a parametric integral over
   the compact `[0,1]` of a function holomorphic in `ξ` (the strip is star-shaped with respect to
   `0`). Use `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, bounding the
   `ξ`-derivative of the integrand on a small closed ball by Cauchy estimates
   (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) for `f` and `g` on a slightly larger
   substrip. The series converge locally uniformly by 3 (Weierstrass M-test), hence are
   holomorphic (`differentiableOn_tsum_of_summable_norm`, or
   `TendstoLocallyUniformlyOn.differentiableOn`). `T_±` is again a parametric integral with the
   integrable weight `(1-t)^{r-1}`, `r > 0`.
5. **Laplace transform of the convolution.** For `f, g` continuous on `[0,∞)` with
   `‖f(t)‖, ‖g(t)‖ ≤ C e^{ct}` and `Re z > c`: `𝓛(f ⋆ g)(z) = 𝓛f(z) 𝓛g(z)`. Proof: write
   `segConv f g ξ = ∫₀^ξ f(t) g(ξ-t) dt` for real `ξ ≥ 0` (substitution
   `intervalIntegral.integral_comp_mul_left`), then Fubini on `{0 ≤ t ≤ ξ}`
   (`MeasureTheory.integral_prod`, `integral_integral_swap`) and the shift `ξ = t + u`. Hence
   `(𝓛B)^n = 𝓛(B^{*n})` and `(𝓛B₁)^n = 𝓛(B₁^{*n})`.
6. **Series inside the integral.** For `Re z > σ₁ := a + ε + √c + 1` the dominated series
   `Σ_n ∫ e^{-xξ}|term_n|` converge (by 3), so `integral_tsum` / `hasSum_integral_of_dominated_convergence`
   give `𝓛e_± = Σ (±iπ)^n (𝓛B)^n/n! = e^{±iπ𝓛B} - 1` (`Complex.exp_eq_exp_ℂ`,
   `NormedSpace.exp_eq_tsum`) and `𝓛d = Σ binom(-1/p,n)(𝓛B₁)^n = (1 + 𝓛B₁)^{-1/p} - 1`
   for `‖𝓛B₁(z)‖ < 1` (`Complex.one_add_cpow_hasFPowerSeriesOnBall_zero`,
   `HasFPowerSeriesOnBall.hasSum`, `binomialSeries_apply`). With 5:
   `A_± = e^{±iπ(1/2-1/p)} (1 + 𝓛d)(1 + 𝓛e_±) = e^{±iπ(1/2-1/p)} (1 + 𝓛a_±)`.
7. **Gamma step** (`laplace_cpow_mul_exp`). `𝓛[ξ^{r-1}](z) = Γ(r) z^{-r}` for `Re z > 0`. Mathlib
   has only the real-rate case `Complex.integral_cpow_mul_exp_neg_mul_Ioi` (rate `r : ℝ`). Extend
   by the identity theorem: both sides holomorphic on `{Re z > 0}` (differentiation under the
   integral as in 4.2.1; `DifferentiableAt.cpow` on the slit plane) and equal on `(0,∞)`.
8. **Assembling (7.5).** `z^{-r}(1 + 𝓛a(z)) = Γ(r)⁻¹ 𝓛[ξ^{r-1} + (ξ^{r-1} ⋆ a)](z)` by 5 and 7, and
   `ξ^{r-1} + ∫₀^ξ (ξ-t)^{r-1} a(t) dt = ξ^{r-1} T(ξ)` for real `ξ > 0` (substitution `t = ξu`).
   Take `σ = max(σ₁, σ₂)` where `σ₂` makes `‖𝓛B₁‖ < 1`. The principal powers agree with the
   binomial series by step 6.
9. **Entire case** (`ampTEntire`). `HasExpTypeLE B c` gives `‖B ξ‖ ≤ C_ε e^{(c+ε)‖ξ‖}` on `S = ℂ`;
   apply the bounds of step 1 with `w = (c+ε)‖ξ‖` (equality `w(tξ) + w((1-t)ξ) = w(ξ)`), then 3–4
   on all of `ℂ`: `T_±` entire with `‖T_±(ξ)‖ ≤ C' e^{c'‖ξ‖}`. `HasExpTypeLE` asks for every
   `ε`-bound; a single exponential bound with rate `c'` gives `HasExpTypeLE (ampT p s B) c'`.

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| symmetry lemmas, `ampT_zero`, `ampT_imaginaryAxis_im`, (7.8) bounds, `LaplaceRepresentation.exists_isLaplaceKernel`, `envelopeBound_of_realAmplitude` | **proved** | — |
| `‖Ring.choose (-(1/p)) n‖ ≤ (1+1/p)^n` | formalizable now | easy |
| `laplace_cpow_mul_exp` (Gamma step, complex rate) | formalizable now | medium |
| Laplace convolution theorem on `[0,∞)` | formalizable now | medium |
| holomorphy of `laplacePhase`, of `convPow`, of the series, `AmpTRegularStatement` | formalizable now | medium–hard |
| `amplitudeLaplace` (7.5) | formalizable now | hard (bookkeeping of series/integrals) |
| `ampTEntire` | formalizable now | medium (reuse) |
| `amplitudeIdentity` | conditional on the cross-group facts of §3 | medium |
| `amplitudeRepresentation`, `realAmplitude` | conditional on `amplitudeIdentity` and Lemma 6.3/6.5 data | medium |

## 6. Source issues

1. **`B₁` has a spurious `1/π`** (tex 1080). From (6.7), `b'(z) = ∫₀^∞ e^{-zξ}(-ξB(ξ)) dξ`, so
   `B₁(t) = -tB(t)`, not `-tB(t)/π`.
2. **Typos in (7.7)** (tex 1075). `e^{i±π(1/2-1/p)}` should be `e^{±iπ(1/2-1/p)}` and the inner
   factor `(-iπ)^m` should be `(±iπ)^m`. The factor `e^{±iπ(1/2-1/p)}` comes from
   `b = (1/2 - 1/p) + 𝓛B` (6.7), and `b - 1/2 + 1/p = 𝓛B`.
3. **Abscissa `a_p + π` and the growth of `a_±`, `d`** (tex 1066, 1087). Summing (7.8) gives
   `e_± = O(e^{(a+ε)|ξ|+O(√|ξ|)})` but only `d = O(e^{(a+ε+√c)|ξ|})` with
   `c = (1+1/p)C_ε`, where `C_ε` is the constant in the bound for `B`. The bound
   `e^{(a_p+π+ε)|ξ|}` and the abscissa `Re z > a_p + π` are not justified. Nothing downstream
   uses the value: state Lemma 7.1 for `Re z > σ_p` with some `σ_p`.
4. **(7.8) first bound**: the factor `|πξ|^{n-1}` can be `|ξ|^{n-1}` (proved in this form).
5. **Gamma step** (tex 1093): "Laplace transform of `ξ^{r-1}` is `Γ(α) z^{-r}`" should read
   `Γ(r) z^{-r}`.
6. **Typos in §7.1**: "Noe writing" (tex 1051) → "Now writing"; "`sin(ϱ_p(x))` and `φ_p(x)` have
   the same sign" (tex 1048) → `sin(πϱ_p(x))`.
7. **Reality of `B`** (tex 1100, "since both `B` and `B₁` are real"). Lemma 6.5 as stated does
   not record that `B` is real on `ℝ`; it follows from the construction (`ω` and `c_k` real) and is
   needed for `T_- = \overline{T_+(\bar ξ)}`. Add "real on the real axis" to Lemma 6.5. (Done in
   the formalization: the interface `LaplaceRepresentation` requires `B(conj ξ) = conj B(ξ)`.)
8. **Simplification: interior derivation of the amplitude formula.** Instead of eliminating
   `G_p/H_p(ϱ_p)` between (7.1) and (7.2) on the real line (boundary values, branch bookkeeping
   for `φ_p^p` and `sin^p`), combine the exact logarithmic identities (4.3) and (6.2) with
   `Υ_p∘ϱ_p = Ψ_p` and the derivative relation inside `ℍ` (§4.1). This gives
   `φ_p = α_p z^{-2/p} ϱ_p'^{-1/p} sin(πϱ_p)` on all of `Ω_p` with principal branches, shows
   `ϱ_p'(Ω_p) ∩ (-∞,0] = ∅`, and yields the sign claim and `ϱ_p' > 0` on the real axis as
   corollaries.
9. **Definition of `Ω_p`** (tex 981): "those `z ∈ ℍ` such that `Ψ_p(z)` is in `Δ_p`" is vacuous
   (`Ψ_p(ℍ) = Δ_p`); it should be `Σ_p`, the image of `Υ_p`, so that `Υ_p⁻¹` is defined.
