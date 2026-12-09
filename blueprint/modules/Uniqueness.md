# Module `Uniqueness` (group C)

File: `PWExtremals/Uniqueness.lean`. Imports `ConformalImage` (which imports `PowerIdentity`,
hence `SimpleZeros`) and `Competitors` (group A).
**Theorem 1.1 is proved from named inputs; the symmetries (4.2), (4.4) and the first-quadrant
statement are proved.** Open: (4.1) needs the Hadamard input (plumbing proved), (4.2, first
identity) needs Lemma 3.3-type analytic continuation.

## 1. Source

§4 `sec:uniqueness` (tex lines 693–727): proof of Theorem 1.1 (`thm:uniqueness`, tex 147–149)
for `0 < p < 1` (tex 696–702); (4.1) `eq:paired-product` (tex 707–709); (4.2)
`eq:origin-symmetry` (tex 711–715); (4.3) `eq:L-formula` (tex 717–719); (4.4) `eq:L-axis`
(tex 722–724); the first-quadrant sentence (tex 725–726). Evenness: tex 151.

## 2. Statements

### Inputs and hypotheses

```lean
def mobius (a b c d : ℝ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

def ConformalEquivalenceInput : Prop :=
  ∀ F F' : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlane → InjOn F upperHalfPlane →
    DifferentiableOn ℂ F' upperHalfPlane → InjOn F' upperHalfPlane →
    F '' upperHalfPlane = F' '' upperHalfPlane →
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ upperHalfPlane, F' z = F (mobius a b c d z)

def BoundaryExtensionStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → ∃ w : ℂ, Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

def ExtremalExistenceInput (p : ℝ) : Prop := ∃ φ : ℂ → ℂ, IsExtremal p φ

def UniquenessOneLeInput (p : ℝ) : Prop :=
  ∀ φ ψ : ℂ → ℂ, IsExtremal p φ → IsExtremal p ψ → φ = ψ

def ConformalDataStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧
    PowerIdentity p φ W ∧ ConformalImage p W ∧ BoundaryExtensionStatement p W
```

`BoundaryExtensionStatement` holds for `0 < p < 1` (zeros go to corners) and fails for `p ≥ 1`
(zeros go to `Re w = -∞`); this is why the conformal argument is restricted to `p < 1`. It is
supplied by the bridge below from `BoundaryArcStatement` (`ConformalImage`) and
`ZeroLimitExistsStatement` (`PowerIdentity`, planned from Lemma 3.2, (3.6)); so
`ConformalDataStatement p` for `0 < p < 1` is assembled from Group B's statements,
`conformalImage_of_boundary` and `boundaryExtension_of_boundaryArc`.

Citations: `ConformalEquivalenceInput` also uses that the inverse of an injective holomorphic map
is holomorphic (Rudin, *RCA*, Thm 10.33, numbering to be checked; Rudin Thm 12.6 is the
automorphism group of the disc). [Levin–Lubinsky] is E. Levin, D. S. Lubinsky, *`L_p`
Christoffel functions, `L_p` universality, and Paley–Wiener spaces*, J. Anal. Math. 125 (2015),
243–283; the paper (tex 107) attributes to it existence for all `p` and uniqueness for `p ≥ 1`,
including `p = 1` (locators to be checked). The former attribution of `p = 1` to
Hörmander–Bernhardsson in the docstring was dropped: the paper does not make it.

### The boundary extension (proved bridge)

```lean
theorem boundaryExtension_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ0 : φ 0 = 1) (h : BoundaryArcStatement p φ W) (hc : ZeroLimitExistsStatement φ W) :
    BoundaryExtensionStatement p W
```

Review C asked for this bridge with a hypothesis `CornerLimitStatement p φ W` (the limits of
`Ψ_p` at the nonzero real zeros). The unified design uses `ZeroLimitExistsStatement φ W` of
`PowerIdentity` instead: the same proposition for `W` rather than `Ψ_p = W - log(𝓜_p/π)` (the
proof converts with `Tendsto.sub_const`), and `t = 0` is not a zero since `φ 0 = 1`.

### The uniqueness argument (proved)

```lean
theorem mobius_im (a b c d : ℝ) (z : ℂ) :
    (mobius a b c d z).im = (a * d - b * c) * z.im / normSq (c * z + d)
theorem mobius_mem {a b c d : ℝ} (h : 0 < a * d - b * c) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    mobius a b c d z ∈ upperHalfPlane
theorem mobius_mobius_inv {a b c d : ℝ} (h : 0 < a * d - b * c) {ζ : ℂ}
    (hζ : ζ ∈ upperHalfPlane) : mobius a b c d (mobius d (-b) (-c) a ζ) = ζ
theorem mobius_inv_near {a b c d : ℝ} (h : 0 < a * d - b * c) (hc : c ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ R : ℝ, ∀ ζ ∈ upperHalfPlane, R < ‖ζ‖ →
      ‖mobius d (-b) (-c) a ζ - ((-d / c : ℝ) : ℂ)‖ < δ
theorem exists_eventually_le_im {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hB : BoundaryExtensionStatement p W) (x : ℝ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), B ≤ (shiftedMap p W z).im
theorem exists_norm_gt_im_lt {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hB : BoundaryExtensionStatement p W) (hC : ConformalImage p W) (B R : ℝ) :
    ∃ ζ ∈ upperHalfPlane, R < ‖ζ‖ ∧ (shiftedMap p W ζ).im < B
theorem tendsto_re_shiftedMap_I_mul {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W) :
    Tendsto (fun ε : ℝ ↦ (shiftedMap p W ((ε : ℂ) * I)).re) (𝓝[>] 0) atBot

theorem eqOn_of_conformalImage {p : ℝ} {φ ψ W V : ℂ → ℂ} (hE : ConformalEquivalenceInput)
    (hW : IsNormalizedPrimitive p φ W) (hV : IsNormalizedPrimitive p ψ V)
    (hCW : ConformalImage p W) (hCV : ConformalImage p V)
    (hBW : BoundaryExtensionStatement p W) (hBV : BoundaryExtensionStatement p V) :
    EqOn W V upperHalfPlane

theorem eq_of_eqOn_normalizedPrimitive {p : ℝ} (hp : p ≠ 0) (hM : extremalValue p ≠ 0)
    {φ ψ W V : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ)
    (hW : IsNormalizedPrimitive p φ W) (hV : IsNormalizedPrimitive p ψ V)
    (hPW : PowerIdentity p φ W) (hPV : PowerIdentity p ψ V) (h : EqOn W V upperHalfPlane) :
    φ = ψ
```

### Theorem 1.1 and evenness (proved)

```lean
theorem uniqueExtremal_of_inputs {p : ℝ} (hp : 0 < p)
    (hex : ExtremalExistenceInput p) (hge : 1 ≤ p → UniquenessOneLeInput p)
    (hlt : p < 1 → ConformalDataStatement p) (hE : ConformalEquivalenceInput) :
    UniqueExtremal p
```

Evenness from uniqueness is `UniqueExtremal.even` (with the reflection `IsExtremal.reflect`) in
`Competitors`; the identical local copies `IsExtremal.comp_neg` and `even_of_uniqueExtremal`
were removed at the consolidation.

### Symmetries (4.2), (4.4) and the first quadrant (proved)

```lean
theorem cauchyG_neg_conj {p : ℝ} {φ : ℂ → ℂ} (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖)
    (z : ℂ) : cauchyG p φ (-(starRingEnd ℂ) z) = -(starRingEnd ℂ) (cauchyG p φ z)
theorem conj_log_neg_conj {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (starRingEnd ℂ) (Complex.log (-(starRingEnd ℂ) z)) = Complex.log z - Real.pi * I
theorem normalizedPrimitive_neg_conj {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    W (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (W z) + Real.pi * I
theorem shiftedMap_neg_conj {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    shiftedMap p W (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (shiftedMap p W z) + Real.pi * I
theorem im_shiftedMap_I_mul {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {y : ℝ} (hy : 0 < y) :
    (shiftedMap p W ((y : ℂ) * I)).im = Real.pi / 2
theorem imagAxisPhase_of_even {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) : ImagAxisPhaseStatement p W

def FirstQuadrantStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  shiftedMap p W '' {z : ℂ | 0 < z.re ∧ 0 < z.im} = imageDomain p ∩ {w | w.im < Real.pi / 2}
theorem firstQuadrant_of_conformalImage {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖)
    (hC : ConformalImage p W) : FirstQuadrantStatement p W
```

### (4.1) and the expansion in (4.2)

```lean
def HadamardEvenInput : Prop :=
  ∀ (f : ℂ → ℂ) (σ : ℝ) (τ : ℕ → ℝ), HasExpTypeLE f σ → (∀ z, f (-z) = f z) → f 0 = 1 →
    RealSimpleZeros f → ZeroEnumeration f τ →
    ∀ z, HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((τ (n + 1) : ℝ) : ℂ) ^ 2) (f z)
def PairedProductStatement (φ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ z, HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((τ (n + 1) : ℝ) : ℂ) ^ 2) (φ z)
theorem pairedProduct_of_hadamard {p : ℝ} {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hH : HadamardEvenInput)
    (hφ : IsExtremal p φ) (heven : ∀ z, φ (-z) = φ z) (hz : RealSimpleZeros φ)
    (hτ : ZeroEnumeration φ τ) : PairedProductStatement φ τ
def CauchyGExpansionStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ z ∈ upperHalfPlane, ‖z‖ < δ →
    ‖cauchyG p φ z - ((extremalValue p : ℂ) * z + Real.pi * I * z ^ 2)‖ ≤ C * ‖z‖ ^ 3
```

(4.3) is Group B's `LogFormulaStatement p φ W L` (`PowerIdentity`), not restated here. (4.4) is
the interface `ImagAxisPhaseStatement` (moved to `Interfaces` from `Positivity` after review E),
supplied by `imagAxisPhase_of_even`. `CauchyGExpansionStatement` quantifies over an arbitrary
`φ`; it is to be proved for `0 < p`, `φ` extremal and even.

`uniqueExtremal_of_inputs` no longer takes `hM : 0 < extremalValue p` (review C, R4): it follows
from `hex` by `IsExtremal.extremalValue_pos`.

Sanity check `p = 2`: `φ = sinc(πz)`, `τ_n = n`, `∏(1 - z²/n²) = sinc(πz)` (4.1);
`G_2 = π⁻¹ sin(πz) e^{iπz} = z + iπz² + O(z³)` with `𝓜_2 = 1` (4.2, first identity);
`Ψ_2(z) = log sin(πz) - iπz`, so `Ψ_2(iy) = log sinh(πy) + πy + iπ/2` and `Im = π/2` (4.4).
The case `p = 2` checks the chain behind Theorem 3.6 but **not** the uniqueness chain:
`BoundaryExtensionStatement` is false at integer `p`, where the zeros go to `Re w = -∞`, and the
hypotheses of `eqOn_of_conformalImage` (branch `p < 1`) are jointly satisfiable only through §3
for `0 < p < 1`; there is no explicit model.

## 3. Dependencies

| Used | Kind | Source / supplier |
| --- | --- | --- |
| `ConformalEquivalenceInput` | external input | Aut(`ℍ`) = PSL₂(ℝ): Ahlfors, *Complex Analysis*, Ch. 4 §3 / Ch. 6; Rudin, *RCA*, Thm 12.6 + Cayley; plus holomorphy of the inverse of a univalent map (Rudin, *RCA*, Thm 10.33, numbering to be checked) |
| `ExtremalExistenceInput` | external input | [Levin–Lubinsky] = J. Anal. Math. 125 (2015), 243–283 (tex 107; locator to be checked), [BCOS, §2] |
| `UniquenessOneLeInput` | external input | [Levin–Lubinsky] (tex 107 attributes all `p ≥ 1` to it; strict convexity for `p > 1`; locator to be checked) |
| `HadamardEvenInput` | external input | Levin, *Lectures on entire functions*, Lecture 4; Boas, *Entire functions*, 2.10 |
| `0 < extremalValue p`, `UniqueExtremal.even`, `IsExtremal.reflect` | cross-group (imported) | `Competitors` |
| `ConformalDataStatement p` (`p < 1`) | cross-group | `PowerIdentity` (`NormalizedPrimitiveExistsStatement`, `powerIdentity_of_logFormula`), `Univalence`, `ConformalImage.conformalImage_of_boundary`, and `boundaryExtension_of_boundaryArc` (this module) applied to `BoundaryArcStatement` and `ZeroLimitExistsStatement` (`PowerIdentity`, planned `zeroLimitExists` from Lemma 3.2 (3.6)) |
| `BoundaryArcStatement` | cross-group | `ConformalImage` |
| `ZeroLimitExistsStatement` | cross-group | `PowerIdentity` (imported through `ConformalImage`) |
| `ZeroEnumeration.tendsto_atTop`, `ZeroEnumeration.exists_mem_Ioo` | group A (proved) | `SimpleZeros` |
| `ImagAxisPhaseStatement` | interface (statement) | `Interfaces`; supplied here by `imagAxisPhase_of_even` |
| `ConformalImage`, `PowerIdentity`, `UniqueExtremal` | interfaces | `ConformalImage`, `PowerIdentity`, this module |
| `mem_imageDomain_of_re_pos` | same group | `ImageDomain` |
| `IsNormalizedPrimitive.differentiableOn_shiftedMap`, `shiftedMap_im` | shared | `Objects` |
| `isOpen_upperHalfPlane`, `isPreconnected_upperHalfPlane`, `ofReal_mul_I_mem_upperHalfPlane`, `nhdsWithin_upperHalfPlane_zero_neBot`, `tendsto_ofReal_mul_I_nhdsWithin` | shared (moved from this module and `ConformalImage` at the consolidation) | `Basic` |

## 4. Detailed proof

**`eqOn_of_conformalImage`** (proved). `Ψ = shiftedMap p W`, `Φ = shiftedMap p V` are univalent
with the same image `Δ_p`, so `Φ = Ψ ∘ T` on `ℍ`, `T = mobius a b c d`, `ad - bc > 0`
(`ConformalEquivalenceInput`).
1. *`c = 0` (`T` fixes `∞`).* Suppose `c ≠ 0`, `x* = -d/c`. `Im Φ ≥ B` on `ℍ ∩ ball x* δ`
   (`exists_eventually_le_im`: at `x* ≠ 0` by `BoundaryExtensionStatement`, at `x* = 0` because
   `Im W(z) = Im(W z - log z) + arg z ≥ -1` near `0`, `arg_nonneg_iff`). `T⁻¹ = mobius d (-b) (-c) a`
   maps `{‖ζ‖ > R} ∩ ℍ` into that ball (`mobius_inv_near`: `T⁻¹ζ - x* = (ad-bc)/(c(a - cζ))`).
   But `Im Ψ` is unbounded below on `{‖ζ‖ > R} ∩ ℍ` (`exists_norm_gt_im_lt`: `Δ_p ∋ 1 + mi` for
   every `m`, and `Im Ψ` is bounded below on `ℍ ∩ closedBall 0 R` by compactness
   (`IsCompact.induction_on`) using continuity inside `ℍ` and `exists_eventually_le_im` on `ℝ`).
   Since `Φ(T⁻¹ζ) = Ψ(ζ)` (`mobius_mobius_inv`), contradiction.
2. *`b = 0` (`T` fixes `0`).* Now `T z = αz + β`, `α = a/d > 0`. If `β ≠ 0`, then
   `Φ(iε) = Ψ(αiε + β)` converges (boundary extension of `Ψ` at `β`), while
   `Re Φ(iε) → -∞` (`tendsto_re_shiftedMap_I_mul`: `Re log(iε) = log ε`,
   `Real.tendsto_log_nhdsGT_zero`). `not_tendsto_nhds_of_tendsto_atBot`.
3. *`α = 1`.* `V(z) = W(αz)`; subtracting the normalizations, the constant
   `log(αz) - log z = log α` (`Complex.log_ofReal_mul`) tends to `0` along `𝓝[ℍ] 0`
   (`nhdsWithin_upperHalfPlane_zero_neBot`), so `α = 1` (`Real.log_eq_zero`).

**`eq_of_eqOn_normalizedPrimitive`** (proved). Equal primitives have equal derivatives on the
open set `ℍ` (`Filter.EventuallyEq.deriv_eq`), so `𝓜/G_φ = 𝓜/G_ψ`, and `G_φ = G_ψ`
(`mul_left_cancel₀`, `inv_injective`; needs only `𝓜 ≠ 0`). By `PowerIdentity`,
`e^{pL} = e^{pK}` on `ℍ`. `g = pL - pK` has `e^{g} = 1`, so `g' e^{g} = 0`, `g' = 0`
(`HasDerivAt.cexp`), `g` is constant (`IsOpen.is_const_of_deriv_eq_zero`) and tends to `0` at
`0`, so `g = 0`, `L = K` (`p ≠ 0`), `φ = e^L = e^K = ψ` on `ℍ`, and everywhere by the identity
theorem (`AnalyticOnNhd.eq_of_eventuallyEq`, `Differentiable.analyticAt`).

**`uniqueExtremal_of_inputs`** (proved): existence from the input; `p ≥ 1` from the input;
`p < 1`: the two previous theorems applied to the data of `ConformalDataStatement`
(`𝓜_p ≠ 0` from `IsExtremal.extremalValue_pos`).

**`boundaryExtension_of_boundaryArc`** (proved). Let `x ≠ 0`. If `φ(x) = 0`, take the limit of
`W` from `ZeroLimitExistsStatement` and subtract `log(𝓜_p/π)`. Otherwise, for `x > 0`,
`τ_n → ∞` (`ZeroEnumeration.tendsto_atTop`, from `φ` entire and `φ(0) = 1`), so
`x ∈ (τ_n, τ_{n+1})` for some `n` (`ZeroEnumeration.exists_mem_Ioo`, with `Nat.find`), and the
first arc clause of `BoundaryArcStatement` gives the limit. For `x < 0` the same with the
enumeration `σ` of the zeros of `φ(-z)` and the third clause at `-x`.

**Evenness** (proved in `Competitors` as `IsExtremal.reflect`, `UniqueExtremal.even`):
`integral_neg_eq_self`, `Integrable.comp_neg`; uniqueness applied to `φ` and `φ(-·)`.

**`cauchyG_neg_conj`** (proved, for every `z`, no integrability needed): substitute `x ↦ -x`
(`integral_neg_eq_self`) and conjugate (`integral_conj`); the integrands agree pointwise
(`neg_div_neg_eq`).

**`normalizedPrimitive_neg_conj`** (proved). `V(z) = conj W(-z̄) + iπ` has derivative
`conj(-𝓜/G(-z̄)) = 𝓜/G(z)` (`HasDerivAt.comp`, `hasDerivAt_neg`, `HasDerivAt.conj_conj`,
`cauchyG_neg_conj`), so `V - W` is constant on `ℍ`; by `conj_log_neg_conj`
(`log_conj`, `arg_neg_eq_arg_sub_pi_of_im_pos`), `V(z) - W(z) = conj(W(-z̄) - log(-z̄)) -
(W(z) - log z) → 0`. Hence `V = W`. (4.4) is the case `z = iy` (`-z̄ = z`).

**`firstQuadrant_of_conformalImage`** (proved). Off the imaginary axis `Im Ψ ≠ π/2` (symmetry +
injectivity); `Im Ψ(ε(1+i)) → arg(1+i) < π/2` (`arg_lt_pi_div_two_iff`); IVT on the convex first
quadrant (`IsPreconnected.intermediate_value`) gives `Im Ψ < π/2` there; for the converse use the
reflection `z ↦ -z̄` and (4.4).

**`CauchyGExpansionStatement`** (to do; needs Lemma 3.3-type input). Write
`G(z) = 𝓜 z + z² I(z)`, `I(z) = ∫ |φ|^p/(x - z)`, valid since `∫ |φ|^p = 𝓜` (extremality) and
`x/(x-z) = 1 + z/(x-z)`. By Lemma 3.3 (`CauchyTransform`: `I` continues analytically across a
segment around `0`) `I(z) = I(0⁺) + O(z)`, and `I(0⁺) = iπ|φ(0)|^p + PV∫|φ|^p/x = iπ`
(Sokhotski–Plemelj; the principal value vanishes because `|φ|^p` is even). Needs: the continuation
statement of `CauchyTransform` with the value at `0`, and evenness.
Difficulty: medium, conditional on `CauchyTransform`.

**`pairedProduct_of_hadamard`** (proved, plumbing): `HadamardEvenInput` with `σ = π`.

## 5. Implementation plan

- Proved: everything except `CauchyGExpansionStatement` (and the inputs), including the bridges
  `boundaryExtension_of_boundaryArc` and `imagAxisPhase_of_even` added after review.
- Optional: prove `UniquenessOneLeInput` for `p > 1` by strict convexity (`(φ+ψ)/2` is admissible
  with smaller mass unless `φ = ψ` a.e.; continuity gives `φ = ψ` on `ℝ`, then everywhere);
  `p = 1` remains an input.
- Optional: derive `ConformalEquivalenceInput` from a Schwarz-lemma classification of Aut(`𝔻`)
  (Mathlib's Schwarz lemma: `Mathlib/Analysis/Complex/Schwarz.lean`) and the inverse
  function theorem; ≈300 lines, probably more: it also needs "injective holomorphic ⇒ `f' ≠ 0`",
  which a grep did not find in Mathlib (only the non-public
  `exists_mapsTo_unitBall_injOn_deriv_ne_zero` in `RiemannMapping.lean`), and Mathlib has no
  `Aut ℍ`.

## 6. Source issues

- **Gap** (tex 701): "T fixes `∞` because `W_p(x) → ∞` when `x → ∞`" is not a proof, and the
  normalization at `0` cannot replace it: `T(z) = z/(1 + κz)` (`κ ∈ ℝ`) fixes `0`, has `T'(0) = 1`
  and preserves `W(z) = log z + O(z)`. Fix (for `0 < p < 1`): `Ψ_p` extends continuously to
  `ℝ \ {0}` (zeros go to corners), so `Im Ψ̃_p` is bounded below near every real point, while
  `Im Ψ_p` is unbounded below near `∞` (because `Ψ_p(ℍ) = Δ_p` contains the right half-plane and
  `Im Ψ_p` is bounded below on bounded parts of `ℍ`). If `T(x*) = ∞` for a real `x*` this is
  contradictory. Then `T(z) = az + b`; `b = 0` because `Re Ψ̃_p(iε) → -∞` while `Ψ_p` is bounded
  near `b ≠ 0`; `a = 1` from the normalization. The classification Aut(`ℍ`) = PSL₂(ℝ) is used
  implicitly.
- **Clarification** (tex 698–699): "`W_p = W̃_p` ⇒ `G_p = G̃_p` by construction, and so
  `φ_p = φ̃_p` by (3.14)": uses `𝓜_p ≠ 0`; (3.14) gives `e^{pL} = e^{pL̃}`, and `L = L̃` because
  `p(L - L̃)` is continuous with values in `2πiℤ` and tends to `0` at `0`; then the identity
  theorem.
- **Typo** (tex 697): "its associated Hilbert transform `G̃_p`" — `G̃_p` is a (regularized) Cauchy
  transform.
- **Clarification** (tex 711–712): the coefficient `iπ` in `G_p(z) = 𝓜_p z + iπz² + O(z³)` is
  `iπ|φ_p(0)|^p + PV∫|φ_p|^p/x`; the principal value vanishes by evenness, not by `φ_p(0) = 1`
  alone; the `O(z³)` needs the continuation of Lemma 3.3.
- **Simplification** (tex 721–724): (4.4) `Im Ψ_p(iy) = π/2` follows at once from the third
  identity of (4.2) at `z = iy` (where `-z̄ = z`); the paired product (4.1) and the positivity of
  `log φ_p` on `iℝ_+` are not needed. Likewise the third identity of (4.2) needs no use of (4.3):
  `conj Ψ_p(-z̄) + iπ` is a primitive of `𝓜_p/G_p` with the same normalization at `0`.
- **Clarification** (tex 725–726): "Thus `Ψ_p` maps the first quadrant onto
  `Δ_p ∩ {v < π/2}`" also uses that `Ψ_p(z)` has `v = π/2` only on the imaginary axis (from (4.2)
  and injectivity) and a point of the quadrant with `v < π/2` (near `0`).
