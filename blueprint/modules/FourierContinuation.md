# Module `FourierContinuation` (group E)

File: `PWExtremals/FourierContinuation.lean`. Imports `Amplitudes`. Downstream: `Positivity`,
`MainTheorems` (Theorem 1.3).

Compiled equation numbers: (7.11) `a:eq:R-Laplace`, (7.12) `a:eq:exact-cosine` (Lemma 7.2),
(7.13) `eq:Fourier`, (7.14) `a:eq:reflection-h`; Theorem 1.3 is `thm:analyticity`.

## 1. Source

- Theorem 1.3 (`thm:analyticity`, tex 174–180) and the sentence before it (tex 171–173: the
  Fourier normalization `f̂(ξ) = ∫ f(x) e^{-ixξ} dx`, "`φ̂_p` is a bona fide `L¹` function").
- §7.2 (tex 1106–1137): the contour-shift heuristic and the integrals over `[0, ±iπ]`
  (tex 1109–1112), `E` (tex 1113–1116), (7.11) and `F` (tex 1117–1124), the Phragmén–Lindelöf
  argument (tex 1125–1126), Lemma 7.2 (`a:lem:remainder`, tex 1128–1131), (7.13) (tex 1135–1137).
- §7.3 (tex 1139–1159): `F ≡ 0`, the two displays leading to (7.14), the evenness remark, the
  formula for `(π² - ξ²)^{1-2/p} φ̂_p`, the continuation to `|Re ξ| < 3π`, positivity at `π`,
  and the integer case.

## 2. Statements

`φ̂_p` is encoded, as in the first sentence of §7.2, by the density of a cosine representation:
for `p ≥ 2` the function `φ_p ∼ x^{-2/p}` is not in `L¹(ℝ)`, so Mathlib's `𝓕` cannot be used
directly. Such a density is unique a.e. on `[0, π]`.

```lean
def CosineRepresentation (φ : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ z : ℂ, φ z = (Real.pi : ℂ)⁻¹ * ∫ ξ in (0 : ℝ)..Real.pi, g ξ * Complex.cos (ξ * z)
def cosineIntegral (p : ℝ) (T : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((alphaP p / Real.Gamma (2 / p) : ℝ) : ℂ) *
    ∫ s in (0 : ℝ)..Real.pi,
      ((s ^ (2 / p - 1) : ℝ) : ℂ) * T (I * s) * Complex.cos ((Real.pi - s) * z)
def remainderKernel (p : ℝ) (Tp Tm : ℂ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Real.pi * I * (1 / 2 - 1 / p)) * ((t : ℂ) + Real.pi * I) ^ ((2 / p : ℂ) - 1) *
      Tp (t + Real.pi * I) -
    Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) * ((t : ℂ) - Real.pi * I) ^ ((2 / p : ℂ) - 1) *
      Tm (t - Real.pi * I)
def fourierDensity (p : ℝ) (T : ℂ → ℂ) (ξ : ℝ) : ℂ :=
  ((alphaP p * Real.pi / Real.Gamma (2 / p) * (Real.pi - |ξ|) ^ (2 / p - 1) : ℝ) : ℂ) *
    T (I * (Real.pi - |ξ|))

def ExactCosineStatement (p : ℝ) (φ T : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, φ z = cosineIntegral p T z
def FourierFormulaStatement (p : ℝ) (φ T : ℂ → ℂ) : Prop :=
  CosineRepresentation φ (fourierDensity p T)
def RemainderVanishesStatement (p : ℝ) (Tp Tm : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → remainderKernel p Tp Tm t = 0
def ReflectionStatement (p : ℝ) (T : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 2 * Real.pi →
    s ^ ((2 / p : ℂ) - 1) * T (I * s) =
      (2 * Real.pi - s) ^ ((2 / p : ℂ) - 1) * T (I * (2 * Real.pi - s))
def AnalyticityStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ ξ, g (-ξ) = g ξ) ∧ IntervalIntegrable g volume 0 Real.pi ∧
    CosineRepresentation φ (fun ξ ↦ (g ξ : ℂ)) ∧
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {ξ | |ξ.re| < 3 * Real.pi} ∧
      (∀ ξ : ℝ, ξ ∈ Ioo (-Real.pi) Real.pi →
        F ξ = (((Real.pi ^ 2 - ξ ^ 2) ^ (1 - 2 / p) * g ξ : ℝ) : ℂ)) ∧
      (∃ c : ℝ, 0 < c ∧ F Real.pi = c) ∧ (∃ c : ℝ, 0 < c ∧ F (-Real.pi) = c)) ∧
    ((∃ N : ℕ, 2 / p = N) → ∃ G : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE G c ∧
      ∀ ξ : ℝ, ξ ∈ Ioo (-Real.pi) Real.pi → G ξ = g ξ)
```

`AnalyticityStatement p φ` is Theorem 1.3 for the given `φ`: "strip `|ξ| < 3π`" is read as
`|Re ξ| < 3π`; "positive at `±π`" as a positive real value; `(π² - ξ²)^{1-2/p}` is the real power
on `(-π, π)` (no complex branch); "`2/p` is an integer" is `2/p ∈ ℕ` (`p > 0`).
Sanity check `p = 2`: `g ≡ 1`, `F ≡ G ≡ 1`, and `π⁻¹ ∫₀^π cos(ξz) dξ = sinc(πz)`.

**Proved in the scaffold.**

```lean
theorem fourierDensity_neg (p : ℝ) (T : ℂ → ℂ) (ξ : ℝ) :
    fourierDensity p T (-ξ) = fourierDensity p T ξ
theorem fourierFormula_of_exactCosine {p : ℝ} {φ T : ℂ → ℂ} (h : ExactCosineStatement p φ T) :
    FourierFormulaStatement p φ T
```

**Planned theorems** (signatures type-checked in a scratch file):

```lean
theorem laplace_eq_zero {F : ℝ → ℂ} {c : ℝ} (hF : ContinuousOn F (Ici 0))
    (hb : ∃ C, ∀ t, 0 ≤ t → ‖F t‖ ≤ C * Real.exp (c * t))
    (h : ∀ z : ℂ, c < z.re → ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * t)) * F t = 0) :
    ∀ t, 0 < t → F t = 0
theorem exactCosine {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) :
    ExactCosineStatement p φ (ampT p 1 B)
theorem remainderVanishes {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) :
    RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B)
theorem reflection {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hF : RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B)) :
    ReflectionStatement p (ampT p 1 B)
theorem analyticity {p a : ℝ} (hp : 0 < p) {φ ρ B : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ z, φ (-z) = φ z) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ)
    (hint : (∃ N : ℕ, 2 / p = N) → ∃ B' : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE B' c ∧
      EqOn B' B (horizontalStrip (2 * Real.pi))) :
    AnalyticityStatement p φ
theorem ampT_eqOn {p : ℝ} {B B' : ℂ → ℂ} (s : ℂ)
    (h : EqOn B' B (horizontalStrip (2 * Real.pi))) :
    EqOn (ampT p s B') (ampT p s B) (horizontalStrip (2 * Real.pi))
```

`remainderVanishes` divides by `α_p/(2iΓ(r))`, so it needs `α_p ≠ 0`, i.e. `hM` and `hℓ`
(`FourierContinuation` imports neither `Competitors` nor `PeriodicMap`; review E, RC4).
The hypothesis `hint` of `analyticity` asks for *some* entire kernel of exponential type that
agrees with `B` on the strip (review E, RC3): `IsLaplaceKernel a B` does not constrain `B` off
the strip, so "`B` itself entire" cannot be derived for an arbitrary kernel. `ampT_eqOn` (the
segments `[0, ξ]` stay in the strip; induction on `convPow`) transfers the integer case from
`B'` to `B`.

## 3. Dependencies

| Item | Source |
| --- | --- |
| `AmplitudeRepresentationStatement p φ ρ` (7.4) | `Amplitudes.amplitudeRepresentation` (from `amplitudeIdentity`, cross-group data) |
| `AmplitudeLaplaceStatement`, `AmpTRegularStatement`, `AmpTEntireStatement`, `ampT_neg`, `ampT_conj`, `ampT_zero`, `ampT_imaginaryAxis_im` | `Amplitudes` |
| `IsLaplaceKernel a B` + `ρ = laplacePhase p B` on `Re z > a` | the interface `LaplaceRepresentation` (with real kernel), supplied by `PhaseMap.LaplaceRepresentationStatement` (group D) |
| `hint` (an entire kernel agreeing with `B` on the strip when `2/p ∈ ℕ`) | `PhaseMap.LaplaceRepresentationResonantStatement` (group D) gives `ρ` with `LaplaceEntire p a ρ`, whose kernel `B'` is entire, even and real on `ℝ`; the proof of `PhaseMap.LaplaceEntire.laplaceRepresentation` shows that `B'` itself satisfies the bounds of `IsLaplaceKernel` (the theorem only states the existential interface), so the caller may take `B = B'` (then `hint` holds with `EqOn` by `rfl`). Otherwise `B'` and `B` agree on the strip by `laplace_eq_zero` on `(0, ∞)` and the identity theorem |
| `heven` | `Competitors.UniqueExtremal.even` with `UniqueExtremal p` (interface) |
| `0 < extremalValue p`, `0 < ellP p` | `Competitors.IsExtremal.extremalValue_pos`, `PeriodicMap.ellP_pos` |
| exponential type of `φ` | `hφ.1.1.1 : HasExpTypeLE φ π` (definition of `PW`) |

No `...Input`: Laplace injectivity is obtained from Mathlib's Fourier inversion.

## 4. Detailed proof

Notation: `r = 2/p > 0`, `T_± = ampT p (±1) B`, `𝓛f(z) = ∫₀^∞ e^{-zt} f(t) dt`.

### 4.1 Laplace injectivity (`laplace_eq_zero`), formalizable now

Fix `x₀ > c + 1` and `G(t) = e^{-x₀ t} F(t)` for `t > 0`, `G = 0` for `t ≤ 0`. Then `G ∈ L¹(ℝ)`
and `𝓕G(w) = ∫ e^{-2πitw} G(t) dt = 𝓛F(x₀ + 2πiw) = 0` (Mathlib's `𝓕` on `ℝ`, `Real.fourierIntegral`
convention `e^{-2πi⟨v,w⟩}`). So `𝓕G = 0` is integrable, `G` is continuous at every `t > 0`, and
`MeasureTheory.Integrable.fourierInv_fourier_eq` gives `G(t) = 𝓕⁻(0)(t) = 0`.

### 4.2 Lemma 7.2 (`exactCosine`, `remainderVanishes`), formalizable now from Amplitudes

1. **Laplace form of `φ`.** From `hA` and `amplitudeLaplace` (`amplitude p ρ = amplitude p
   (laplacePhase p B)` on `{Re z > a}` by `Filter.EventuallyEq.deriv_eq`): for `Re z > σ`,
   `φ(z) = α/(2iΓ(r)) [e^{iπz} e^{iπ(1/2-1/p)} I₊(z) - e^{-iπz} e^{-iπ(1/2-1/p)} I₋(z)]`,
   `I_±(z) = ∫₀^∞ e^{-zξ} ξ^{r-1} T_±(ξ) dξ`. Take `σ` larger than the growth rate `c` of
   `T_±` on `|Im ξ| ≤ 3π/2` (`AmpTRegularStatement`).
2. **Contour shift.** For `f₊(ξ) = e^{-zξ} ξ^{r-1} T₊(ξ)` (principal power, holomorphic on a
   neighbourhood of `[δ, R] × [0, π]` for `δ > 0`), `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
   on the rectangle with corners `δ` and `R + iπ`. Limits: `R → ∞` (right edge `≤ π e^{-xR + π|y|}
   R^{|r-1|}C e^{cR} → 0`; horizontal edges converge, `intervalIntegral_tendsto_integral_Ioi`),
   then `δ → 0` (left edge `δ + i[0, π] → i[0, π]` by dominated convergence, bound
   `C s^{r-1}` or `C`). On `(0,∞)`, `(ξ : ℂ)^{r-1} = ((ξ^{r-1} : ℝ) : ℂ)` (`Complex.ofReal_cpow`); on
   the segment `ξ = is`, `(is)^{r-1} · i = e^{iπr/2} s^{r-1}` (`Complex.log_mul_ofReal`,
   `Complex.log_I`, `Complex.cpow_def_of_ne_zero`). Result:
   `I₊(z) = e^{iπr/2} ∫₀^π e^{-izs} s^{r-1} T₊(is) ds + e^{-iπz} ∫₀^∞ e^{-zt} (t+iπ)^{r-1} T₊(t+iπ) dt`,
   and symmetrically for `I₋` with the rectangle `[δ, R] × [-π, 0]` (`Complex.log_neg_I`).
3. **Algebra.** `e^{iπ(1/2-1/p)} e^{iπr/2} = i` and `e^{-iπ(1/2-1/p)} e^{-iπr/2} = -i`; with
   `T₋(-is) = T₊(is)` (`ampT_neg`) the two segment terms add up to
   `2i ∫₀^π s^{r-1} T₊(is) cos((π - s)z) ds`. Hence (7.11):
   `φ(z) - E(z) = α/(2iΓ(r)) 𝓛F(z)` for `Re z > σ`, with `E = cosineIntegral p T₊` and
   `F = remainderKernel p T₊ T₋`.
4. **`D = φ - E` is a bounded entire function.** `E` is entire (parametric integral over `[0,π]`,
   `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`; `s^{r-1}T₊(is)` is
   integrable), even, and `‖E z‖ ≤ C e^{π|Im z|}`; `φ` is entire with
   `‖φ z‖ ≤ C e^{(π+1)‖z‖}` (`hφ.1.1.1` with `ε = 1`). On `Re z ≥ X₀ := σ + 1`,
   `‖D z‖ ≤ α/(2Γ(r)) ∫₀^∞ e^{-X₀ t}‖F t‖ dt`; on `Re z ≤ -X₀` the same by evenness. On the
   strip `-X₀ ≤ Re z ≤ X₀` apply `PhragmenLindelof.vertical_strip` with `c = π/(4X₀)`: the growth
   hypothesis holds since `e^{A|Im z|} ≤ exp((A/c) exp(c|Im z|))`. So `D` is bounded, hence
   constant (`Differentiable.apply_eq_apply_of_bounded`), and `D(x) → 0` as `x → +∞` (dominated
   convergence in `𝓛F`), so `D ≡ 0`. This is `ExactCosineStatement`.
5. **`F ≡ 0`.** From 3 and 4, `𝓛F(z) = 0` for `Re z > σ`; `F` is continuous on `[0,∞)` (the bases
   `t ± iπ` avoid `(-∞, 0]`) with `‖F t‖ ≤ C e^{ct}(1+t)^{|r-1|}`; apply 4.1.

The source states the Phragmén–Lindelöf step via rays `0 < |θ| < π/2`; this works with sectors of
opening `π/2` between the rays `±π/4`, `±3π/4` (evenness gives the left rays) and
`PhragmenLindelof.quadrant_I` on `z ↦ D(e^{iπ/4} z)`, but the vertical-strip argument above needs
only one application and no information on the imaginary axis.

### 4.3 The reflection identity (`reflection`), formalizable now

Let `h(s) = s^{r-1} T₊(is)` on `0 < Re s < 2π` (holomorphic: principal power on `Re s > 0`, and
`|Im(is)| = |Re s| < 2π`). For `t > 0`:
- `t + iπ = i(π - it)` with `arg(π - it) ∈ (-π/2, 0)`, so `(t+iπ)^{r-1} = e^{iπ(r-1)/2}(π-it)^{r-1}`
  (`Complex.log_mul_eq_add_log_iff`, `Complex.log_I`), and `e^{iπ(1/2-1/p)} e^{iπ(r-1)/2} = 1`.
  So the first term of `F(t)` is `h(π - it)`.
- `t - iπ = -i(π + it)` and `T₋(t - iπ) = T₊(iπ - t) = T₊(i(π + it))` (`ampT_neg`), so the
  second term is `h(π + it) = h(2π - (π - it))`.
Hence `F ≡ 0` gives `h(s) = h(2π - s)` on `{π - it : t > 0}`, which accumulates at `π - i`;
`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` on the convex strip gives (7.14).

### 4.4 Theorem 1.3 (`analyticity`)

1. `g ξ := (fourierDensity p T₊ ξ).re`. `T₊(i(π - |ξ|))` is real (`ampT_imaginaryAxis_im`), so
   `(g ξ : ℂ) = fourierDensity p T₊ ξ`. Evenness: `fourierDensity_neg`. Integrability:
   `‖g ξ‖ ≤ C (π - ξ)^{r-1}` on `[0, π)` (continuity of `s ↦ T₊(is)` on `[0, π]`), and
   `(π - ξ)^{r-1}` is integrable since `r - 1 > -1` (`intervalIntegral.intervalIntegrable_rpow'`
   after `intervalIntegral.integral_comp_sub_left`).
2. Cosine representation: `fourierFormula_of_exactCosine (exactCosine …)` (proved step).
3. Continuation: `Φ₀(ξ) = απ/Γ(r) (π + ξ)^{1-r} T₊(i(π - ξ))` is holomorphic on
   `-π < Re ξ < 3π`. On `|Re ξ| < π`, `Φ₀(ξ) = απ/Γ(r) (π+ξ)^{1-r}(π-ξ)^{1-r} h(π - ξ)` and
   `Φ₀(-ξ) = απ/Γ(r) (π-ξ)^{1-r}(π+ξ)^{1-r} h(π + ξ)`, equal by (7.14). Put `F(ξ) = Φ₀(ξ)` if
   `Re ξ ≥ 0`, `Φ₀(-ξ)` otherwise; then `F = Φ₀` on `{-π < Re ξ < 3π}` and `F = Φ₀(-·)` on
   `{-3π < Re ξ < π}`, so `F` is holomorphic on `|Re ξ| < 3π` (`DifferentiableAt.congr_of_eventuallyEq`).
4. On real `ξ ∈ [0, π)`: `(π² - ξ²)^{1-r} = (π - ξ)^{1-r}(π + ξ)^{1-r}` (`Real.mul_rpow`) and
   `(π-ξ)^{1-r}(π-ξ)^{r-1} = 1` (`Real.rpow_add`), so `F ξ = ((π² - ξ²)^{1-r} g ξ : ℝ)`; on
   `(-π, 0)` by evenness of both sides.
5. `F(±π) = Φ₀(π) = απ/Γ(r) (2π)^{1-r} T₊(0) = απ/Γ(r) (2π)^{1-r} > 0` (`ampT_zero`;
   `α_p > 0` from `hM`, `hℓ`, `hp`; `Real.Gamma_pos_of_pos`).
6. Integer case `r = N ∈ ℕ` (`N ≥ 1`): `hint` gives `B'` entire, agreeing with `B` on the
   strip; `ampTEntire` gives `ampT p 1 B'` entire of exponential type `c`, and `ampT_eqOn`
   identifies it with `T₊` on the strip, in particular on `i[0, 2π)`.
   `G(ξ) = απ/Γ(r) (π - ξ)^{N-1} ampT p 1 B' (i(π - ξ))` (natural power) is entire with
   `HasExpTypeLE G (max c 0)` (polynomial factor absorbed in `e^{ε‖ξ‖}`). On `[0, π)`,
   `G ξ = g ξ` (`Real.rpow_natCast`); on `(-π, 0)`, `g ξ = g(-ξ) = απ/Γ(r) h(π + ξ) =
   απ/Γ(r) h(π - ξ) = G ξ` by (7.14).

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `fourierFormula_of_exactCosine`, `fourierDensity_neg` | **proved** | — |
| `laplace_eq_zero` | formalizable now | medium |
| `ampT_eqOn` | formalizable now | easy (induction on `convPow`) |
| contour shift over rectangles (two half-strips) | formalizable now | medium–hard |
| `exactCosine` (PL + Liouville) | formalizable now, given Amplitudes | hard |
| `remainderVanishes`, `reflection` | formalizable now | medium |
| `analyticity` | formalizable now, given the above and the group D kernel data | medium |

## 6. Source issues

1. **Theorem 1.3, "strip `|ξ| < 3π`"** (tex 177): should be `|Re ξ| < 3π`.
2. **Constant `c_p`** (tex 1130, 1136): (7.12) and (7.13) use `c_p`, which is never defined; it is
   `α_p` (as in the definition of `E`, tex 1114). The definition of `E` writes `s^{α-1}`, where
   `α` is undefined and clashes with `α_p`: it should be `s^{2/p-1}`.
3. **Phragmén–Lindelöf step** (tex 1125–1126). "`φ_p - E → 0` along rays `0 < |θ| < π/2` ⇒
   bounded" needs a word: the representation (7.11) gives `φ_p - E → 0` uniformly on
   `Re z ≥ X₀` (not only along rays), evenness gives the same on `Re z ≤ -X₀`, and
   Phragmén–Lindelöf in the strip `|Re z| ≤ X₀` (where `φ_p - E` has exponential type) gives
   boundedness. Equivalently, apply PL in the sectors of opening `π/2` between the rays
   `±π/4, ±3π/4`.
4. **`F ≡ 0`** (tex 1140): "The proof of Lemma 7.2 shows that `F ≡ 0`" uses the injectivity of
   the Laplace transform (`𝓛F = 0` on a half-plane, `F` continuous); say so.
5. **Typo in the second display of §7.3** (tex 1145–1146): the right side
   `(2π - i(π - it))^{2/p-1} T_-(i(2π - i(π - it)))` should be
   `(2π - (π - it))^{2/p-1} T_+(i(2π - (π - it)))`, i.e. `(π + it)^{2/p-1} T_+(i(π + it))`
   (this uses `T_-(t - iπ) = T_+(iπ - t)` and `e^{-iπ(1/2-1/p)}(t-iπ)^{2/p-1} = (π+it)^{2/p-1}`).
6. **Subsection title** (tex 1139): `(1 - x²/π²)^{1-2/p} φ̂_p(ξ)` mixes `x` and `ξ`; the text
   uses `(π² - ξ²)^{1-2/p}` (a harmless constant factor apart).
7. **Integer case** (tex 1158): "`T` is an entire function of exponential type because `K`
   vanishes" — `K ≡ 0` makes `B` entire of exponential type (from (6.6)); then `T_±` is entire by
   the bounds (7.8) on all of `ℂ`, and the entire extension of `φ̂_p` from `(-π, π)` is
   `απ/Γ(N) (π - ξ)^{N-1} T_+(i(π - ξ))`, which agrees with `φ̂_p` on `(-π, 0)` by (7.14).
8. **Positivity at `±π`** (tex 1157) uses `α_p > 0`, i.e. `𝓜_p > 0` and `ℓ_p > 0`; the value is
   `α_p π (2π)^{1-2/p}/Γ(2/p)`.
