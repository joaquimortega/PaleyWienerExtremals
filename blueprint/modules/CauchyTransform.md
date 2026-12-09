# Module `CauchyTransform` (group B)

File: `PWExtremals/CauchyTransform.lean`. Imports `Interfaces` and `Competitors`.

## 1. Source

- Definition (3.1) `eq:Hdef` of `G_p` (tex line 381; also intro, line 122).
- The derivative formula (3.3) `eq:Hder` (tex 391), proof of Lemma 3.1.
- Lemma 3.3 (`u:lem:H`, tex 467–490): continuation across a segment around `0` with
  `G_p = 𝓜_p z + O(z²)`, the representation (3.11) `eq:Hrep`, the growth bound (3.10)
  `u:eq:H-growth` with `C_ε = 3𝓜_p + 4C/ε`.
- `Im G_p(x + iy) = ∫ t² y |φ(t)|^p / |t - z|² dt > 0` (tex 503).
- Proof of Lemma 3.4 (tex 531–532): "`x|φ_p(x)|^p` is real analytic on each interval on which it
  does not vanish. Hence `G_p` continues analytically ..., with `Im G_p(x + i0) = π x²|φ_p(x)|^p`".
- The orthogonality relation (1.2) `eq:ortho1` (tex 110–113), cited by the paper as
  [BCOS, Lemma 3.1]; in the revised BCOS manuscript it is [BCOS, Lemma 3.3(a)], derived from the
  first-variation Lemma 3.1 with `r(z) = z/(z - τ)` (to be checked against the published
  J. Anal. Math. 153 (2024) version).

## 2. Statements

Throughout, `w(x) = |φ(x)|^p` and `G = cauchyG p φ`. "Proved" = theorem in the file.

**Elementary facts (proved).** Continuity on `ℝ` of `φ` and of `|φ|^p`.

```lean
theorem continuous_comp_ofReal_of_mem_PW {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) :
    Continuous fun x : ℝ ↦ φ x
theorem continuous_norm_rpow_of_mem_PW {p : ℝ} {φ : ℂ → ℂ} (hp : 0 ≤ p) (hφ : φ ∈ PW p) :
    Continuous fun x : ℝ ↦ ‖φ x‖ ^ p
```

Moved at consolidation: `‖φ‖_p^p = 𝓜_p > 0` is `IsExtremal.lpMass_eq` and
`IsExtremal.extremalValue_pos` (`Competitors`; the former local copies
`lpMass_eq_extremalValue_of_isExtremal`, `extremalValue_pos_of_isExtremal` were removed);
`isOpen_upperHalfPlane` and `nhdsWithin_upperHalfPlane_neBot` are in `Basic`; `boundaryValue`,
`boundaryArg` and `boundaryValue_eq_of_tendsto` are in `Objects`.
`boundaryValue F x` is `F(x + i0)` (unrestricted approach in `ℍ`); `boundaryArg p φ` is the
paper's `θ_p`. `cauchyG` itself must never be evaluated at real points (the Bochner integral is
junk there).

**Absolute convergence and (3.11) (proved).**

```lean
theorem ofReal_sub_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) (x : ℝ) : (x : ℂ) - z ≠ 0
theorem im_le_norm_ofReal_sub (x : ℝ) (z : ℂ) : z.im ≤ ‖(x : ℂ) - z‖
theorem norm_inv_ofReal_sub_le {z : ℂ} (hz : z ∈ upperHalfPlane) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ 1 / z.im
theorem continuous_inv_ofReal_sub {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous fun x : ℝ ↦ ((x : ℂ) - z)⁻¹

def massCauchy (p : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z)

theorem integrable_massCauchy_integrand {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    Integrable fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z)
theorem integrable_cauchyG_integrand {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    Integrable fun x : ℝ ↦ (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z)
theorem cauchyG_eq_mass_add {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    cauchyG p φ z = extremalValue p * z + z ^ 2 * massCauchy p φ z
```

**Imaginary part (proved).**

```lean
theorem im_mul_cauchyG_integrand {z : ℂ} (hz : z ∈ upperHalfPlane) (t w : ℝ) :
    (z * ((t : ℂ) * (w : ℂ) / ((t : ℂ) - z))).im = t ^ 2 * z.im * w / ‖(t : ℂ) - z‖ ^ 2
theorem im_cauchyG {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (cauchyG p φ z).im = ∫ t : ℝ, t ^ 2 * z.im * ‖φ t‖ ^ p / ‖(t : ℂ) - z‖ ^ 2
theorem im_cauchyG_pos {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : 0 < (cauchyG p φ z).im
```

**Holomorphy and (3.3)** (statement):

```lean
def CauchyDerivStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, HasDerivAt (cauchyG p φ)
    (2 * cauchyG p φ z / z - extremalValue p +
      z ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2) z
```

**Lemma 3.3, growth** (statements):

```lean
def CauchyGrowthStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ε ≤ z.im → ‖cauchyG p φ z‖ ≤ C * ‖z‖

def CauchyGrowthExplicitStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, (∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ C / (1 + R)) →
    ∀ ε > 0, ∀ z : ℂ, ε ≤ z.im → ‖cauchyG p φ z‖ ≤ (3 * extremalValue p + 2 * C / ε) * ‖z‖
```

**Lemma 3.3, continuation at 0** (statement):

```lean
def CauchyNearZeroStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
    EqOn g (cauchyG p φ) (Metric.ball 0 r ∩ upperHalfPlane) ∧
    (fun z ↦ g z - extremalValue p * z) =O[𝓝 0] fun z ↦ z ^ 2
```

**Continuation across the real axis** (statements). The abstract Plemelj–Sokhotski lemma, then
its application to `G_p` at every non-zero of `φ` (including `0`):

```lean
def SegmentContinuationStatement : Prop :=
  ∀ (a : ℂ → ℂ) (α β h : ℝ), α < β → 0 < h →
    DifferentiableOn ℂ a (Icc α β ×ℂ Icc (-h) h) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Ioo α β ×ℂ Ioo (-h) h) ∧
      (∀ z ∈ Ioo α β ×ℂ Ioo (-h) h, 0 < z.im → g z = ∫ x in α..β, a x / ((x : ℂ) - z)) ∧
      ((∀ x : ℝ, x ∈ Icc α β → (a x).im = 0) →
        ∀ x : ℝ, x ∈ Ioo α β → (g x).im = Real.pi * (a x).re)

def CauchyContinuationStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x₀ : ℝ, φ x₀ ≠ 0 → ∃ r > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
    EqOn g (cauchyG p φ) (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) ∧
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r → (g x).im = Real.pi * x ^ 2 * ‖φ x‖ ^ p
```

**Orthogonality** (input and statement):

```lean
def OrthogonalityInput (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → ∫ x : ℝ, x * ‖φ x‖ ^ p / (x - t) = 0

def OrthogonalityIntegrableStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → Integrable fun x : ℝ ↦ x * ‖φ x‖ ^ p / (x - t)
```

Sanity check `p = 2`, `φ = sinc(πz)`: `G_2(z) = (i/2π)(1 - e^{2πiz}) = π⁻¹ sin(πz) e^{iπz}`,
`𝓜_2 = 1`, `Im G_2 = (1 - e^{-2πy} cos 2πx)/(2π) > 0`, `|G_2| ≤ 1/π` on `Im z ≥ ε`,
`G_2(z) = z + iπz² + O(z³)`, `Im G_2(x + i0) = sin²(πx)/π = π x² sinc²(πx)`. All statements hold.

## 3. Dependencies

- `TailBound p φ` (Lemma 2.1, `TailEstimate`): only for the growth bound.
- `OrthogonalityInput p φ`: external input [BCOS, Lemma 3.3(a)] (via the first variation
  [BCOS, Lemma 3.1]); true at every real zero of any multiplicity for `0 < p < ∞`. Used in
  `DifferentialEquation` and `LocalCauchy` (placed here because both import this module).
- Realness `∀ x : ℝ, (φ x).im = 0` (`Competitors.IsExtremal.im_eq_zero`): only to simplify the
  continuation statements (see step 8).
- Imports: `Interfaces` (with `Basic`, `Objects`, `Inputs`) and `Competitors` (group A:
  `IsExtremal.lpMass_eq`, `IsExtremal.extremalValue_pos`). No same-group dependencies.

Planned theorem signatures (implementation phase):

```lean
-- context: variable {p r : ℝ} {k : ℕ} {τ₀ : ℝ} {φ W L : ℂ → ℂ} {τ σ : ℕ → ℝ}
-- (typechecked with `:= sorry` in a scratch file against the compiled modules)
theorem hasDerivAt_cauchyG (hφ : IsExtremal p φ) : CauchyDerivStatement p φ
theorem cauchyGrowthExplicit (hφ : IsExtremal p φ) : CauchyGrowthExplicitStatement p φ
theorem cauchyGrowth (hφ : IsExtremal p φ) (hT : TailBound p φ) : CauchyGrowthStatement p φ
theorem segmentContinuation : SegmentContinuationStatement
theorem cauchyContinuation (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) : CauchyContinuationStatement p φ
theorem cauchyNearZero (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) : CauchyNearZeroStatement p φ
theorem orthogonalityIntegrable (hp : 0 < p) (hφ : φ ∈ PW p) :
    OrthogonalityIntegrableStatement p φ
```

## 4. Detailed proof

1. *`lpMass = 𝓜`, `𝓜 > 0`* (done, now in `Competitors`). `IsLeast.csInf_eq`; positivity by
   `integral_pos_iff_support_of_nonneg` and `Continuous.isOpen_support`, `IsOpen.measure_pos`
   (the support contains `0` since `φ(0) = 1`).
2. *Integrability* (done). `‖(x - z)⁻¹‖ ≤ 1/Im z` and `x/(x - z) = 1 + z/(x - z)`, so
   `‖x/(x - z)‖ ≤ 1 + |z|/Im z`; `Integrable.mul_bdd`, `Integrable.bdd_mul`, `Integrable.ofReal`.
3. *(3.11)* (done). `x w/(x - z) = w + z · w/(x - z)`; `integral_add`, `integral_const_mul`,
   `integral_complex_ofReal`, step 1.
4. *`Im G` and its positivity* (done). Pointwise `Im(z x (x - z̄)) = x² Im z`; `integral_im`.
   Positivity: the integrand is continuous, `≥ 0`, and `> 0` at small `t ≠ 0` (`φ(t) ≠ 0` near `0`),
   so its support is a non-empty open set.
5. *`CauchyDerivStatement`* — formalizable now. Put `F = massCauchy p φ`. On `ball z (Im z/2)` every
   `ξ` has `|x - ξ| ≥ Im z/2`, so `|w/(x - ξ)²| ≤ 4w/(Im z)²`;
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives `F' = ∫ w/(x - z)²`. Then
   `G = 𝓜 z + z² F` near `z` (step 3 and `isOpen_upperHalfPlane.mem_nhds`,
   `HasDerivAt.congr_of_eventuallyEq`), so `G' = 𝓜 + 2zF + z²F'`, and `2zF = 2(G - 𝓜 z)/z`.
6. *Growth* — formalizable now. Let `A = {x : |x - z| < |z|/2}` (open, measurable). By (3.11),
   `|G| ≤ 𝓜|z| + |z|² (∫_{Aᶜ} w/|x - z| + ∫_A w/|x - z|)`.
   On `Aᶜ`, `|x - z| ≥ |z|/2`, giving `≤ 2𝓜/|z|`. On `A`, `|x - z| ≥ Im z ≥ ε`, and
   `|x| ≥ |z| - |x - z| > |z|/2` (reverse triangle inequality in `ℂ`, valid for non-real `z`), so
   `A ⊆ {|x| > |z|/2}` and `∫_A w ≤ C/(1 + |z|/2)` by `TailBound` with `R = |z|/2`.
   Since `|z|²/(1 + |z|/2) ≤ 2|z|`, `|G(z)| ≤ (3𝓜 + 2C/ε)|z|` (`C ≥ 0` from `R = 0`).
   Lemmas: `integral_add_compl`, `norm_integral_le_integral_norm`, `setIntegral_mono_set`,
   `setIntegral_mono_on`. `CauchyGrowthStatement` follows from `TailBound` by unpacking `C`.
7. *`SegmentContinuationStatement`* — formalizable now (moderate–hard, the main analytic lemma of
   the group). Let `γ` be the three lower sides of `[α, β] × [-h, 0]` (from `α` down to `α - ih`,
   across to `β - ih`, up to `β`), and
   `g(z) = ∫_γ a(ζ)/(ζ - z) dζ`, written as three interval integrals.
   (a) `g` is holomorphic on the open rectangle (its points are at positive distance from `γ`):
   `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on each side.
   (b) For `Im z > 0`, `ζ ↦ a(ζ)/(ζ - z)` is holomorphic on the closed lower rectangle, and
   `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` turns `∫_γ` into
   `∫_α^β a(x)/(x - z) dx`.
   (c) If `a` is real on `[α, β]`: for `x ∈ (α, β)`,
   `Im ∫_α^β a(t)/(t - x - iy) dt = ∫_α^β a(t) y/((t - x)² + y²) dt → π a(x)` as `y ↓ 0`
   (Poisson approximate identity on a finite interval: split `|t - x| ≤ δ`, where
   `∫ y/(s² + y²) ds = 2 arctan(δ/y) → π` (`integral_one_div_one_add_sq`, `arctan`), and
   `|t - x| > δ`, where the kernel is `O(y)`). By continuity of `g` at `x`, `Im g(x) = π a(x)`.
   Mathlib's `Poisson.lean` is for discs only.
8. *`CauchyContinuationStatement`* — formalizable from 7. Fix `x₀` with `φ(x₀) ≠ 0`. With `φ`
   real, `φ(x₀)² > 0`, and on a small closed square `Q` around `x₀` the values `φ(ζ)²` stay in the
   right half-plane. Put `a(ζ) = ζ exp((p/2) log φ(ζ)²)`, holomorphic on `Q`, with
   `a(x) = x |φ(x)|^p` for real `x ∈ Q` (`Real.rpow_def_of_pos`, `Complex.ofReal_log`).
   Write `G(z) = z (∫_{[α,β]} a(x)/(x - z) dx + E(z))`, where
   `E(z) = ∫_{ℝ \ [α,β]} x w/(x - z) dx` is holomorphic on `ball x₀ r` for `r < dist(x₀, {α, β})`
   (step 5's domination argument) and real on the real segment. Step 7 then gives `g`, with
   `Im g(x) = x · π a(x) = π x² w(x)`. Without realness use `a(ζ) = ζ exp((p/2) log(φ φ*)(ζ))`,
   `φ*(ζ) = conj φ(conj ζ)`; realness is available (`Competitors`).
   Alternatively, `Im G(x + iy) = π ∫ t² w(t) P_y(t - x) dt → π x² w(x)`, using
   `∫ t² w/(1 + t²) < ∞`.
9. *`CauchyNearZeroStatement`* — formalizable from 7 and 8. Apply 7 with `a = b`,
   `b(ζ) = exp((p/2) log φ(ζ)²)` (`φ(0) = 1`), to continue `F = massCauchy` to `F̃` on `ball 0 r`.
   Then `g(z) = 𝓜 z + z² F̃(z)` is holomorphic, equals `G` on `ball 0 r ∩ ℍ` by (3.11), and
   `g(z) - 𝓜 z = z² F̃(z) = O(z²)` (`F̃` is bounded near `0`).
10. *`OrthogonalityIntegrableStatement`* — formalizable now. Near `t`, `|φ(x)| ≤ K|x - t|` with
    `K = max_{[t-1,t+1]} |φ'|` (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`), so
    `|x w/(x - t)| ≤ (|t| + 1) K^p |x - t|^{p-1}`, integrable on `[t - 1, t + 1]`
    (`intervalIntegral.integrableOn_Ioo_rpow_iff`, `p - 1 > -1`). Off `[t - 1, t + 1]`,
    `|x/(x - t)| ≤ 1 + |t|`.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| steps 1–4 | proved | — |
| `hasDerivAt_cauchyG` | formalizable now | easy–moderate |
| `cauchyGrowthExplicit`, `cauchyGrowth` | formalizable now | moderate |
| `orthogonalityIntegrable` | formalizable now | moderate |
| `segmentContinuation` | formalizable now | hard (≈300 lines) |
| `cauchyContinuation`, `cauchyNearZero` | from `segmentContinuation` | moderate |

Nothing in this module needs an external input except `OrthogonalityInput`, which is only stated
here.

## 6. Source issues

- **Lemma 3.3, constant.** The splitting is correct also for non-real `z`: `|x - z| ≤ |z|/2`
  implies `|x| ≥ |z|/2` by the reverse triangle inequality. The paper writes `≤` in both places;
  with the tail bound stated for `|x| > R`, use `|x - z| < |z|/2`, which gives `|x| > |z|/2`.
  The bound gives `C_ε = 3𝓜_p + 2C/ε`; the paper's `4C/ε` is valid but slack.
- **Lemma 3.3, proof.** "Since `φ_p^p` has an analytic continuation" should read `|φ_p|^p`: near
  `0` this equals `φ_p^p = exp(p log φ_p)`. The continuation of the Cauchy integral is the
  Plemelj–Sokhotski argument of step 7, which the paper does not spell out.
- **Proof of Lemma 3.4.** "`G_p` continues analytically by Lemma 3.2" refers to the
  decomposition inside the proof of Lemma 3.2, not to its statement. `G_p` continues across
  every interval free of zeros of `φ`, `0` included; only `W_p` must avoid `0`.
  `Im G_p(x + i0) = π x² |φ_p(x)|^p` is the Plemelj formula, or the Poisson limit of the
  formula for `Im G_p`.
- **Intro, tex line 128.** `𝓗_p` should be `H_p`.
