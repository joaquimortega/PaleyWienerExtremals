# Review of group B (§3.1–3.3): CauchyTransform, DifferentialEquation, LocalCauchy, Univalence, PowerIdentity

Reviewer: independent agent (did not write the material). Date: 2026-12-09.
Sources: `fixed/PW_extremals_unifiedv2_original.tex` lines 377–563 (line numbers of the reading copy
and the original agree), the five Lean files, their guides, `Basic/Objects/Inputs/Interfaces`,
and the downstream users `ConformalImage`, `Uniqueness`, `Monotonicity`, `CorrectionLimit`.
Step 1 (independent review) was done before reading `blueprint/staging/B.md`.

## Summary

- **Truth and faithfulness.** No statement in the five modules is false as written. Each
  `...Statement` was checked by hand, including Lean junk values, coercions, branches and
  operator precedence. The `∫ x, … = …` forms parse as `(∫ x, …) = …`, since the body is parsed
  at precedence 60. Each statement matches the paper or a clearly justified correction. The
  `p = 2` sanity checks in the guides are correct; I re-derived them, and checked the numerical
  ones independently (see "Numerical evidence").
- **Inputs.** Both group-B inputs are true classical results in exactly the stated form:
  - `OrthogonalityInput`;
  - `HadamardPartialFractionInput`.

  Two citations need fixing (minor).
- **Proved theorems.** All 27 proved declarations are present, with no `sorry`/`axiom`, and
  their `.olean` files exist; I did not rebuild them. `Univalence` is complete.
- **Interfaces.** One gap matters downstream. For `0 < p < 1`, **no group-B statement gives the
  full `𝓝[ℍ]` limit of `W_p` (or `Ψ_p`) at a real zero of `φ`**, i.e. the corner limit. Two
  places need it:
  - `ConformalImage.BoundaryArcStatement`, last conjunct;
  - `Uniqueness.BoundaryExtensionStatement`, at the zeros.

  In addition, no module states the existence of the zero enumerations `τ`, `σ`, which
  `BoundaryArcStatement` quantifies existentially. Both are specified below with Lean text. It
  compiles as a `module` file with the project header, under
  `-DwarningAsError=true -Dweak.linter.mathlibStandardSet=true`.
- **Counts.** 0 blockers, 2 majors (missing statements, R1–R2), 5 minors (R3–R7), plus 2
  optional suggestions.

## Numerical evidence (scratch: `/tmp/claude-1000/s/435926756752/scratchpad/reviewB/`)

| Check | Script | Result |
| --- | --- | --- |
| `G_2(z) = e^{iπz} sin(πz)/π` against the defining integral | `num1.py` | agrees to the truncation error `≈ 10⁻⁵` |
| `A = 2∫₀^∞ v^p/(1+v²) = π/cos(πp/2)`, `p = -0.3, 0.2, 0.5` | `num1.py` | agrees to `10⁻²⁰` (`p = 0.9, -0.7`: slow quadrature, within error) |
| `C₁ = A τ² \|φ'(τ)\|^p` in (3.6). Non-extremal surrogate `φ = sinc(πx)e^{-x²}`, `p = 1/2`, `τ = 1`, with the vertical limit `γ = τ∫ x w/(x - τ)` subtracted (for an extremal `γ = 0` by (1.2)). | `num2.py`, `num2b.py` | `\|G(τ+η) - γ - C₁ i^{1-p} η^p\|/\|η\| → 3.45` for `arg η = 0.05, π/2, 3.0`, `\|η\| = 10⁻³ … 10⁻⁵` (refined quadrature) |
| `C₂ = 2τ²\|φ'(τ)\|` in (3.7), same surrogate, `p = 1` | `num5.py` | ratio `→ 1.298`, uniform in `arg η` |
| `IntegrationByPartsStatement`, `p = 0.3, 0.5, 2`, surrogate `φ` | `num3.py` | both sides agree to `10⁻¹²` |
| `LocalJSmallStatement` (`q = -0.5, 0, 0.3, 0.7`) and `LocalJOneStatement` | `num3.py`, `num3b.py` | ratio `→ 2/(1-q)`, resp. `π`, also for `η` at angle `10⁻²` from `ℝ` |
| `ZeroTermIdentityStatement`, `p = 2`, `z = 0.3 + 0.7i`, `t = 1, -2, 3` | `num4.py` | agrees to `10⁻⁸` (truncation) |
| `C₃ = 1` for `p = 2`, `τ = 1` | `num4.py` | `1.0000009` (truncation) |
| The odd series of B8 | `num4.py` | agrees to `10⁻²⁰` (`q = -0.5, 0.3`) and `10⁻⁹` (`q = 0.7`, slow tail) |

Lean probes:
- `checks.lean`: `#check` of 53 Mathlib names cited in the guides. All exist.
  `IsExactOn.with_val_at` is `Complex.IsExactOn.with_val_at`, which resolves under the modules'
  `open Complex`.
- `probe2m.lean`: the proposed new statements and the bridge lemmas of R1 and R5, as a `module`
  file with the project header. Built with
  `lake env lean -DwarningAsError=true -Dweak.linter.mathlibStandardSet=true`; no output.
- `probe3.lean`: the planned signatures of R1, typechecked with `sorry`.
- `probe4.lean`: the R2 statement and signature, typechecked with `sorry`, plus `#check`s of the
  lemmas named in the R1 and R2 plans.
  - Exist: `cauchy_map_iff_exists_tendsto`,
    `image_norm_le_of_norm_deriv_right_le_deriv_boundary`,
    `intervalIntegral.norm_integral_le_of_norm_le`,
    `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `integral_rpow`, `IsClosed.csInf_mem`.
  - Absent: `Real.sInf_mem`, so it is not used.

## Per-module tables

### CauchyTransform

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `continuous_comp_ofReal_of_mem_PW`, `continuous_norm_rpow_of_mem_PW` | OK | — | proved |
| `ofReal_sub_ne_zero`, `im_le_norm_ofReal_sub`, `norm_inv_ofReal_sub_le`, `continuous_inv_ofReal_sub` | OK | — | proved |
| `massCauchy` | OK | — | only evaluated on `ℍ` |
| `integrable_massCauchy_integrand`, `integrable_cauchyG_integrand` | OK | — | proved; `‖x/(x - z)‖ ≤ 1 + ‖z‖/Im z` |
| `cauchyG_eq_mass_add` | OK | — | proved; needs `lpMass = 𝓜_p`, hence `IsExtremal` |
| `im_mul_cauchyG_integrand`, `im_cauchyG`, `im_cauchyG_pos` | OK | — | proved |
| `CauchyDerivStatement` | OK | — | `G = 𝓜z + z²F` gives `G' = 2G/z - 𝓜 + z²F'`. True for extremal `φ` (it uses `extremalValue`, so it is false for a general `φ ∈ PW^p`; harmless, since the planned theorem assumes `IsExtremal`). Optional: replace `extremalValue p` by `lpMass p φ` to make it true on all of `PW^p`. |
| `CauchyGrowthStatement` | OK | — | |
| `CauchyGrowthExplicitStatement` | OK | — | constant `3𝓜 + 2C/ε` re-derived: `\|z\|²/(ε(1 + \|z\|/2)) · C ≤ 2C\|z\|/ε`. `C ≥ 0` is forced by `R = 0` (set integrals of nonnegative functions are `≥ 0`, junk included). |
| `CauchyNearZeroStatement` | OK | — | `g = 𝓜z + z²F̃` |
| `SegmentContinuationStatement` | OK | — | True as stated. The continuation is `∫_γ a(ζ)/(ζ - z) dζ` over the three lower sides of the rectangle (bottom side at `Im = -h`), equal to `∫_α^β` for `Im z > 0` by Cauchy's theorem. `DifferentiableOn` on the closed rectangle gives the continuity Cauchy needs. Plemelj: `Im g(x) = π a(x)` for real `a`. |
| `CauchyContinuationStatement` | OK | — | includes `x₀ = 0` (stronger than the paper, and true); `Im G(x+i0) = π x²\|φ(x)\|^p` |
| `OrthogonalityInput` | OK (true) | minor (citation) | See "Inputs". The docstring's `[BCOS, Lemma 3.1]` is the general first-variation lemma; the relation itself is `[BCOS, Lemma 3.3(a)]` in the BCOS revision. |
| `OrthogonalityIntegrableStatement` | OK | — | `\|x w/(x - t)\| ≤ C\|x - t\|^{p-1}` near `t` (any multiplicity, `p > 0`) |

### DifferentialEquation

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `LinearZeroCountStatement` | OK | — | |
| `LinearZeroCountOfDensityStatement` | OK | — | true bridge (eventually `n_± ≤ 2R`, monotone below `R₀`) |
| `HadamardPartialFractionInput` | OK (true) | minor (citation) | See "Inputs". |
| `IntegrationByPartsStatement` | OK | — | Sign checked (`∫ w/(x-z)² = -[w/(x-z)] + ∫ w'/(x-z)`), and verified numerically for `p < 1`. The junk `φ'/φ = 0` at zeros is on a null set. |
| `PartialFractionSummabilityStatement` | OK | — | per-zero bound `≍ log(2+\|t\|)/t²`, constant depending on `z` |
| `ZeroTermIdentityStatement` | OK | — | re-derived (two uses of (1.2)), and verified numerically at `p = 2` |
| `DifferentialEquationStatement` | OK | — | `p = 2` gives `G_2' = e^{2πiz}` ✓ |
| `deriv_div_eq_of_differentialEquation` | OK | — | proved |
| `one_div_mul_sub_eq`, `one_div_sub_add_one_div`, `orthogonality_shift_identity`, `div_sub_eq_one_add` | OK | — | proved |

### LocalCauchy

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `localConstantA` | OK | minor (doc) | junk (`π/0 = 0`) when `cos(πp/2) = 0`, e.g. `p = 1`; only used for `-1 < p < 1`; worth one docstring word |
| `localConstSmall`, `localConstOne` | OK | — | constants confirmed numerically (surrogate) |
| `localConstLarge` | OK | — | junk `0` for `p ≤ 1` (non-integrable); only used for `p > 1` |
| `localConstantA_pos`, `localConstSmall_pos`, `localConstOne_pos` | OK | — | proved |
| `LocalConstLargePosStatement` | OK | — | positivity also forces integrability (a Bochner junk value would be `0`) |
| `localJ` | OK | — | |
| `LocalIntegralAStatement` | OK | — | Beta/reflection; checked numerically |
| `LocalJSmallStatement` | OK | — | True for `-1 < q < 1`, uniformly as `η → 0` in `ℍ` (the remainder is holomorphic in `\|η\| < r`). At `q = 0` it reads `J_0 - iπ = O(η)` (`η^0 = 1` in `cpow`), which is true. |
| `LocalJOneStatement` | OK | — | `J_1 = 2η log(1/η) + η(log(r²-η²) + iπ)` |
| `LocalJDivisionStatement` | OK | — | ℕ-subtraction `2k-1-j ≥ 0` for `j < 2k`; `k = 0` trivial |
| `VerticalLimitStatement` | OK | — | needs (1.2) at `τ` (planned hypothesis present) |
| `LocalZeroLimitStatement` | OK | — | |
| `LocalExpansionSmallStatement` | OK | — | `C₁ = Aτ²\|φ'(τ)\|^p` confirmed; principal branch gives `θ^± = π(1∓p)/2` ✓ |
| `LocalExpansionOneStatement` | OK | — | `C₂ = 2τ²\|φ'(τ)\|` confirmed |
| `LocalExpansionLargeStatement` | OK | — | `C₃ = τ∫x w/(x-τ)² = ∫x² w/(x-τ)²` by (1.2); `= 1` for `p = 2` |
| `CauchyBoundaryContinuityStatement` | OK | — | |

### Univalence (fully proved)

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `injOn_of_re_mul_deriv_pos` | OK | — | proved by the MVT; no continuity of `f'` needed |
| `injOn_of_im_deriv_neg`, `im_ofReal_div_neg` | OK | — | proved |
| `IsNormalizedPrimitive.injOn`, `IsPeriodicPrimitive.injOn` | OK | — | proved; hypotheses supplied by `im_cauchyG_pos`, `IsExtremal.extremalValue_pos`, and `PeriodicMap` |

### PowerIdentity

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `UpperHalfPlanePrimitiveStatement` | OK | — | exhaustion by `ball (nI) n` is correct (`\|z\|² < 2n Im z`) |
| `NormalizedPrimitiveExistsStatement`, `NormalizedPrimitiveBigOStatement` | OK | — | `W' - 1/z` bounded near `0` |
| `IsNormalizedPrimitive.eqOn` | OK | — | proved |
| `LogBranchExistsStatement` | OK | — | |
| `LogFormulaStatement` | OK | — | derivative `0` by the ODE; constant `0` since `arg G - arg z → 0` (both in `(0, π)`); `p = 2` ✓ |
| `powerIdentity_of_logFormula` | OK | — | proved |
| `PrimitiveContinuationStatement` | OK | — | |
| `BoundaryRelationStatement` | OK | — | `e^U = 𝓜 x²\|φ\|^p/\|G\| = (𝓜/π) sin θ`; `θ' = Im(G'/G) = -Im(𝓜/G)` since `φ'/φ` and `2/x` are real |
| `AroundZeroStatement` | OK | — | corrected (3.16) |
| `PositiveIntervalStatement` | OK | — | Re-derived: crossing a simple zero leftwards changes `V` by `π(p - min(1,p))` and `θ` by `π min(1,p)`, so `V + θ` drops by `πp` per zero going right. Valid for all `p > 0`. |
| `NegativeIntervalStatement` | OK | — | `V + θ → 2π` at `0⁻`, `+πp` per zero going left |
| `ZeroArgLimitStatement` | OK | — | all three regimes checked (for `p = 1`, `arg(-s log(1/s) + iπs·…) → π`) |
| `vPlus`, `vMinus` | OK | — | `vPlus = vMinus` exactly when `p ≤ 1`; `V` is continuous at the zeros only for `p < 1` |
| `ZeroImWLimitStatement` | OK | — | the reflection `V^±(τ_{-n}) = π - V^∓(τ_n)` re-derived |
| `arcStart`, `boundaryArc` | OK | minor | They duplicate `ImageDomain.arcRange` / `arcPoint` (shifted by `log(𝓜/π)`); a bridge lemma is missing (R5). |
| `BoundaryCurveStatement` | OK | — | `θ` strictly increasing (`θ' > 0`) between the one-sided limits; the reflection `conj w + iπ` with parameter `π - θ` checked for `n = 0` and `n ≥ 1` |
| *(missing)* corner limit for `p < 1` | ISSUE | **major** | see R1 |
| *(missing)* existence of `ZeroEnumeration` | ISSUE | **major** | see R2 (cross-group; natural home `SimpleZeros`) |

## Inputs

**`OrthogonalityInput p φ`** (`∀ t : ℝ, φ t = 0 → ∫ x * ‖φ x‖^p / (x - t) = 0`).
- *Truth.* It is true for every extremal `φ` and every `0 < p < ∞`, at every real zero of any
  multiplicity `n ≥ 1`:
  - Near `t` the integrand is `≍ |x - t|^{pn - 1}`, which is integrable since `pn > 0`.
  - At infinity it is `≍ |φ|^p`, which is integrable.
  - So the Bochner integral is the genuine integral; the junk value at `x = t` sits on a null
    set.
- *Source.* The first-variation lemma of BCOS applies with `r(z) = z/(z - t)`:
  - `r(0) = 0`;
  - `deg r₁ ≤ deg r₂`;
  - `φ r` is entire;
  - `|φ|^p r` is integrable.
- *Hypotheses.* Neither realness of the zeros nor simplicity is needed, since the input
  quantifies only over real zeros.
- *Citation.* In the BCOS revision available in the workspace (`pwpeval_revision_corr2.tex`,
  §3), the environments sharing the counter are:
  - `lem:variational` = Lemma 3.1;
  - `lem:zeros` = Lemma 3.2;
  - `lem:orthogonality` = Lemma 3.3.

  So (1.2) is **[BCOS, Lemma 3.3(a)]**, derived from Lemma 3.1. Check this against the published
  version (J. Anal. Math. 153 (2024)).
- *Non-vacuity.* At `p = 2` with `sinc`, (1.2) is (1.3), which holds.

**`HadamardPartialFractionInput`**. It is true. The edge cases:
- *Hadamard.* `HasExpTypeLE f π` gives order `≤ 1`, so Hadamard gives
  `f = e^{az + b} ∏ E₁(z/t)`. This form persists when `∑ 1/|t| < ∞`: absorb `-z∑1/t` into `a`.
- *Convergence.* `n(r) = O(r)` (Jensen) gives `∑ 1/t² < ∞`. Hence
  `∑ |1/(z - t) + 1/t| = ∑ |z|/|t||z - t| < ∞`, so `HasSum` (unconditional, which in `ℂ` means
  absolute) holds.
- *Constants.* `f(0) = 1` forces `b = 0`, and `a = f'(0)`.
- *No zeros.* The sum is over an empty type, so it is `0`, and `f = e^{az}`, so
  `f'/f - f'(0) = 0`. Consistent.
- *Zeros.* `RealSimpleZeros` makes "each zero once" correct, and `t ≠ 0` follows from
  `f 0 = 1`.
- *Mathlib.* Mathlib v4.36 has no Hadamard factorization (searched), so this is a legitimate
  input.
- *Citation.* "[Levin, Ch. I, §10]" could not be verified (there is no copy in the workspace).
  Check it, or cite the Hadamard factorization theorem from a book at hand (e.g. Boas,
  *Entire Functions*, Ch. 2; Levin, *Lectures on Entire Functions*, the lecture on Hadamard's
  theorem).

## What group C (and `Uniqueness`) need from group B

**Already available:**
- `BoundaryRelationStatement` gives `Tendsto W (𝓝[ℍ] x) (𝓝 (boundaryValue W x))` at every
  `x ≠ 0` with `φ x ≠ 0`.
- `BoundaryCurveStatement` gives the image of each interval (the "∃ θ" and "onto" clauses of
  `BoundaryArcStatement`, after the bridge R5).
- `ZeroImWLimitStatement` gives the one-sided limits of `V` along `ℝ`.

**Missing:**
1. *Full `𝓝[ℍ]` limit at a real zero, `0 < p < 1`.*
   - `BoundaryArcStatement` (last conjunct) needs the valued form at `τ n` and `-σ n`.
   - `BoundaryExtensionStatement` (`Uniqueness`, `∀ x ≠ 0, ∃ w, Tendsto Ψ_p (𝓝[ℍ] x) (𝓝 w)`)
     needs at least the existence form at every real zero.

   One-sided limits of `V(x + i0)` along `ℝ` are not enough. (Without the corner limit, group C
   could weaken its corner clause to "cluster value", but `Uniqueness` cannot.)
2. *Existence of the enumerations* `τ` of the positive zeros of `φ` and `σ` of `φ(-·)`. No module
   states it, and `BoundaryArcStatement` begins with `∃ τ σ`.
3. No 𝓝[ℍ] limit is needed at `0` (`W → ∞` there, and `BoundaryExtensionStatement` excludes
   `x = 0`), nor at the zeros for `p ≥ 1` (they go to `Re w = -∞`).

## Proof plans in the guides (task item (f))

- **CauchyTransform.** Sound.
  - Steps 5–6 (derivative, growth) are standard dominated-convergence and splitting arguments;
    "easy–moderate" is plausible.
  - Step 7 (`SegmentContinuationStatement`) is correct: contour along the three lower sides,
    Cauchy on the lower rectangle (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
    or its `continuousOn_of_differentiableOn` variant), and a Poisson limit on a finite
    interval. "Hard, about 300 lines" is realistic. Mathlib has no Plemelj–Sokhotski or
    half-line Poisson kernel.
  - Steps 8–9 are correct reductions to step 7 via `a(ζ) = ζ exp((p/2) log φ(ζ)²)`; they need
    realness of `φ`, which `Competitors` supplies.
  - Step 10 is correct.
- **DifferentialEquation.** Sound.
  - Step 2 gives the bound `w ≤ C min(1, |x - t|^p)/(1 + |x|)` from `LocalBound` and the mean
    value inequality.
  - In step 3, the far-part bound `∫_{|x-t|>1} dx/((1+|x|)|x-t|) = O(log(2+|t|)/(1+|t|))` holds,
    and the dyadic summation is the main effort ("moderate–hard" is fair).
  - Step 5 (the off-countable FTC on `[-R, R]`, then `R → ∞`) is correct. Its integrability
    hypothesis comes from steps 3–4.
  - Steps 6–9 check out algebraically. The `ZeroTermIdentityStatement` route was verified
    numerically.
  - The bridge plan is correct.
- **LocalCauchy.** Sound.
  - A: the Beta substitution `u = v²`, `t = u/(1+u)` gives `π/sin(π(p+1)/2) = π/cos(πp/2)`.
  - B: homogeneity `K(λη) = λ^q K(η)` is checked, with `K(i) = iA` (the odd part vanishes).
  - C–D are correct.
  - E: the decomposition `G = a J_p + h` with `a(0) = τ²|φ'(τ)|^p` is correct.
  - F: dominated convergence with dominants `|x|w/|s|` and `|x|w/(2|s|)`.
  - G–H are correct for `p < 1`, `p = 1` and `p > 1`. For `p > 1`, `P(0) = 0` by oddness, and
    `η^{2k}J_q = o(η)` since `2k + min(q, 0) > 1`.
  - "Hard" for `localExpansion*` is realistic, given the bookkeeping of holomorphic remainders.
  - R7 is the only remark.
- **Univalence.** Done; the MVT proof is correct.
- **PowerIdentity.** Sound.
  - Step 1 (exhaustion by `ball (nI) n`) and step 2 (bounded `W' - 1/z`, hence Lipschitz and
    Cauchy) are correct.
  - Step 5's branch argument is correct.
  - Step 8 (`θ' = -V'` through `V + θ = p Im L + 2 arg z`) avoids extending the ODE to the
    boundary. This is a good choice.
  - Step 10 (`Im L(x+i0) = -nπ`, a jump of `-π` at each simple zero, by induction over the
    enumeration) is the hardest step; "hard" is fair.
  - Steps 12–14 are correct. Uniformity of the `O(η)` remainders on `ℍ ∩ ball` lets them pass
    to boundary values.
  - What is missing is R1's corner limits.
- **Lemma names.** All 53 names spot-checked in `checks.lean` exist.

## REQUIRED CHANGES

**R1 (major) — `PowerIdentity.lean`: add the corner limits.** Insert after `ZeroImWLimitStatement`:

```lean
/-- For `0 < p < 1`, `W_p` has a limit at every real zero `t` of `φ` as `z → t` in `ℍ`:
by (3.6) `|G_p(t + η)| ≥ (C₁/2) |η|^p` near `0`, so `|W_p'(t + η)| ≤ C |η|^{-p}` is integrable
and `W_p` is uniformly continuous on `ℍ ∩ ball t r`. This is what `BoundaryExtensionStatement`
(`Uniqueness`) needs at the zeros. -/
def ZeroLimitExistsStatement (φ W : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → ∃ w : ℂ, Tendsto W (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w)

/-- For `0 < p < 1`, the zeros are mapped to the corners of the image domain:
`W_p(z) → log(𝓜_p/π) + log cos(πp/2) + i V⁺(τ_n)` as `z → τ_n` in `ℍ`, and
`W_p(z) → log(𝓜_p/π) + log cos(πp/2) + i (π - V⁺(τ_n))` as `z → τ_{-n} = -σ_n`
(`sin θ^±(τ) = cos(πp/2)`, and `V⁺ = V⁻` at the zeros when `p < 1`). -/
def ZeroCornerLimitStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Tendsto W (𝓝[upperHalfPlane] (τ n : ℂ))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + (vPlus p n : ℂ) * I)) ∧
    Tendsto W (𝓝[upperHalfPlane] (-(σ n : ℂ)))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + ((Real.pi - vPlus p n : ℝ) : ℂ) * I))
```

Planned theorems (typechecked with `sorry` in `probe3.lean`):

```lean
theorem zeroLimitExists (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hZ : RealSimpleZeros φ) (hW : IsNormalizedPrimitive p φ W)
    (hexp : ∀ t : ℝ, φ t = 0 → LocalExpansionSmallStatement p φ t) :
    ZeroLimitExistsStatement φ W
theorem zeroCornerLimit (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hlim : ZeroLimitExistsStatement φ W) (hrel : BoundaryRelationStatement p φ W)
    (hV : ZeroImWLimitStatement p W τ σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    ZeroCornerLimitStatement p W τ σ
```

Proof plan for the guide.

`zeroLimitExists` (formalizable now, moderate):
1. `C₁ > 0`, by `localConstSmall_pos`, since `t ≠ 0` and `φ'(t) ≠ 0`.
2. The `O(η)` remainder gives `|G(t+η)| ≥ (C₁/2)|η|^p` on `ℍ ∩ ball 0 ρ`, with
   `ρ ≤ (C₁/2K)^{1/(1-p)}`. Hence `‖W'(t+η)‖ ≤ (2𝓜/C₁)|η|^{-p}`.
3. Join `ζ ∈ ℍ ∩ ball t ρ` to `t + i|ζ - t|` by the chord. Its points stay at distance
   `≥ |ζ - t|/√2` from `t`. Then `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` gives
   `|W(ζ) - W(t + i|ζ - t|)| ≤ C'|ζ - t|^{1-p}`.
4. Along the imaginary segment, `|W(t+is) - W(t+is')| ≤ (2𝓜/C₁)|s^{1-p} - s'^{1-p}|/(1-p)`.
   The sup-bound mean value inequality does not give this, because `sup u^{-p}` blows up as
   `s' → 0`. Use instead either:
   - the FTC along the segment (`intervalIntegral.integral_eq_sub_of_hasDerivAt`),
     `intervalIntegral.norm_integral_le_of_norm_le` and `integral_rpow`
     (`∫_{s'}^{s} u^{-p} du = (s^{1-p} - s'^{1-p})/(1-p)`, `-p > -1`); or
   - `image_norm_le_of_norm_deriv_right_le_deriv_boundary` with majorant
     `B(s) = C s^{1-p}/(1-p)`.
5. Hence `W` is Cauchy along `𝓝[ℍ] t`, and has a limit by completeness
   (`cauchy_map_iff_exists_tendsto`; `𝓝[ℍ] t ≠ ⊥` by `nhdsWithin_upperHalfPlane_neBot`).

`zeroCornerLimit`:
1. If `W → w` at `τ_n` in `𝓝[ℍ]`, then `boundaryValue W x → w` as `x → τ_n⁺`. This is a
   diagonal argument: for each `x`, pick `z_x ∈ ℍ` with `|z_x - x| < x - τ_n` and
   `|W z_x - bv W x| < x - τ_n`.
2. `Im w = vPlus p n` (`ZeroImWLimitStatement`).
3. `e^{Re w} = (𝓜/π) sin θ⁺(τ_n) = (𝓜/π) cos(πp/2)` (`BoundaryRelationStatement`,
   `ZeroArgLimitStatement`; `cos(πp/2) > 0`).
4. At `-σ_n`, use the right-hand limit `π - vMinus p n` and `vMinus p n = vPlus p n` for `p < 1`
   (`simp only [vMinus, vPlus, min_eq_right hp1.le]; ring`, checked).

Consequences for group C (no change needed in group B for these):
- `BoundaryArcStatement`'s corner clause follows from `ZeroCornerLimitStatement`, `shiftedMap`
  and the bridge `arcPoint_corner_eq` of R5.
- `BoundaryExtensionStatement` follows from `BoundaryRelationStatement` (non-zeros) and
  `ZeroLimitExistsStatement` (zeros).

Update `PowerIdentity.md` (statements, dependencies on `LocalExpansionSmallStatement`, plan) and,
via the lead, the `STATUS.md` row of `BoundaryArcStatement` ("corner limits … not yet stated
anywhere").

**R2 (major, cross-group; natural home `SimpleZeros`, else `PowerIdentity`) — existence of the
zero enumeration.**

```lean
/-- The positive zeros of an extremal function can be listed increasingly: they are isolated
(`φ 0 = 1`, identity theorem) and infinitely many (Lemma 2.3, (2.7)). Applied to
`fun z ↦ φ (-z)` (extremal by reflection, `Competitors`) it gives the negative zeros. -/
def ZeroEnumerationExistsStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ τ : ℕ → ℝ, ZeroEnumeration φ τ
```

Planned theorem (typechecked with `sorry` in `probe4.lean`):

```lean
theorem zeroEnumerationExists {p : ℝ} (hp : 0 < p) (hD : ZeroDensityStatement p) :
    ZeroEnumerationExistsStatement p
```

Planned proof (formalizable now, moderate). Let `Z⁺ = {t > 0 : φ t = 0}`.
1. `Z⁺` is closed in `(0, ∞)` (continuity) and locally finite. The zeros of the entire `φ ≢ 0`
   are isolated (`φ 0 = 1`; `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`),
   so each `[a, R]` meets only finitely many zeros (`IsCompact.finite`), and `inf Z⁺ > 0`.
2. `Z⁺` is unbounded: otherwise it is finite by step 1, and `n_+(R)/R → 0`, contradicting
   `ZeroDensityStatement`.
3. Define `τ 0 = 0` and `τ (n+1) = sInf {t | τ n < t ∧ φ t = 0}` by recursion.
   - The set is non-empty by step 2 and bounded below.
   - Its infimum is attained (`IsClosed.csInf_mem`, applied to the closed set
     `{t | τ n + δ ≤ t ∧ φ t = 0}` for a `δ > 0` given by local finiteness), so
     `τ n < τ (n+1)`.
   - No zero lies in `(τ n, τ (n+1))`, by minimality.
4. Surjectivity: a zero `t > 0` has only finitely many zeros below it, so it is some `τ n`, by
   induction on that number.

(`Nat.nth` and `Nat.Subtype.orderIsoOfNat` enumerate subsets of `ℕ`, not of `ℝ`, so they do not
apply directly.)

**R3 (minor) — `CauchyTransform.lean`, docstring of `OrthogonalityInput`.** Replace with:

```lean
/-- External input: the orthogonality relation (1.2) `eq:ortho1`,
`∫ x |φ(x)|^p / (x - τ) dx = 0` at every real zero `τ` (of any multiplicity) of an extremal
function, `0 < p < ∞` [BCOS, Lemma 3.3(a)]; it follows from the first-variation lemma
[BCOS, Lemma 3.1] with `r(z) = z / (z - τ)`. (Numbering of the revised BCOS manuscript; the
paper cites "[BCOS, Lemma 3.1]".) -/
```

The same change applies to the `STATUS.md` input row (lead).

**R4 (minor) — `DifferentialEquation.lean`, docstring of `HadamardPartialFractionInput`.** Verify
"[Levin, Ch. I, §10]" against the book, or replace it with a checked reference to the Hadamard
factorization theorem (see "Inputs"). Optionally add "`∑ 1/t² < ∞` because `n(r) = O(r)`; with
no zeros the sum is empty and `f = e^{az}`".

**R5 (minor) — bridge between group B's arcs and group C's coordinates.** The lemmas below
compile as a module file under the strict flags (`probe2m.lean`). They need `PowerIdentity` and `ImageDomain`
together. Either:
- add `public import PWExtremals.ImageDomain` to `PowerIdentity` (acyclic: `ImageDomain`
  imports only `Interfaces`), or
- put them in `ConformalImage` after importing `PowerIdentity`, which `ConformalImage` must do
  anyway to consume group B.

Better still, define `boundaryArc` through `arcPoint`/`arcRange` and delete `arcStart`.

```lean
/-- Group B's `boundaryArc` is Group C's arc `arcPoint p n '' arcRange p n` shifted by
`log(𝓜_p/π)`. -/
theorem boundaryArc_eq (p : ℝ) (n : ℕ) :
    boundaryArc p n = (fun w ↦ w + (Real.log (extremalValue p / Real.pi) : ℂ)) ''
      (arcPoint p n '' arcRange p n) := by
  ext w
  simp only [boundaryArc, arcRange, arcStart, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨arcPoint p n θ, ⟨θ, hθ, rfl⟩, ?_⟩
    apply Complex.ext
    · simp [arcPoint, add_comm]
    · simp [arcPoint]
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    apply Complex.ext
    · simp [arcPoint, add_comm]
    · simp [arcPoint]

/-- For `p < 1` the corner `arcPoint p n (π(1 - p)/2)` is `log cos(πp/2) + i V⁺(τ_n)`. -/
theorem arcPoint_corner_eq {p : ℝ} (hp1 : p < 1) (n : ℕ) :
    arcPoint p n (Real.pi / 2 * (1 - p)) =
      (Real.log (Real.cos (Real.pi * p / 2)) : ℂ) + (vPlus p n : ℂ) * I := by
  have hm : min 1 p = p := min_eq_right hp1.le
  have hs : Real.sin (Real.pi / 2 * (1 - p)) = Real.cos (Real.pi * p / 2) := by
    rw [show Real.pi / 2 * (1 - p) = Real.pi / 2 - Real.pi * p / 2 by ring,
      Real.sin_pi_div_two_sub]
  apply Complex.ext
  · simp [arcPoint, hs]
  · simp [arcPoint, vPlus, hm]
    ring
```

**R6 (minor) — `LocalCauchy.lean`, docstring of `localConstantA`.** Append: "(junk value `0` when
`cos(πp/2) = 0`; used only for `-1 < p < 1`)."

**R7 (minor, guide) — `LocalCauchy.md` §4B/§6.** `q = 0` needs no separate logarithm argument:
the first-case formula gives `A_0 = 2∫₀^∞ dv/(1+v²) = π`, and the homogeneity argument works
verbatim. Keep the logarithm only as an alternative. Also, the paper's identity-theorem route is
correct. Its remainder `-2i·S(-iη)`, with `S` the odd series, is holomorphic in `|η| < r`. So
"homogeneity is simpler" is a simplification, not a correction.

**Optional (not required).**
- `Monotonicity` restates group B results instead of importing them:
  - `AnalyticContinuationAcross` is `CauchyContinuationStatement` restricted to `x ≠ 0`;
  - `ArcBoundaryValues` is `BoundaryRelationStatement` + `PositiveIntervalStatement` +
    `BoundaryCurveStatement`.

  Bridge theorems will be needed when the chain is assembled.
- `CauchyDerivStatement` and `CauchyGrowthExplicitStatement` would hold on all of `PW^p` with
  `lpMass p φ` in place of `extremalValue p`.

## NB verdicts (`blueprint/staging/B.md`)

| Entry | Verdict | Justification |
| --- | --- | --- |
| B1 | **CONFIRMED** | Tex 409–412: the display before reads `z²∫… = p z² ∑∫ w x/((x-z)(x-t)t)`. The next display drops `z²` on the left. With `z x² - z² x = z x(x - z)` and `∫ x w/(t(x-t)) = 0` (1.2), the right side `p z ∑∫ x w/(x-z)(1/(x-t) + 1/t)` is correct. Checked numerically via `ZeroTermIdentityStatement` at `p = 2`. |
| B2 | **CONFIRMED** | Tex 416 prints `H(z)`; the computation gives `G_p(z)` (`H_p` is the periodic function). |
| B3 | **CONFIRMED** | Tex 543: `θ⁻(0) = V⁺(0) = π`. Since `W = log z + o(1)`, `V(x+i0) → π` only for `x → 0⁻`, so it must be `V⁻(0)`. |
| B4 | **CONFIRMED** (nuance) | For `p ≤ 1`, `\|φ\|^p` is only locally absolutely continuous at the zeros (derivative `O(\|x-t\|^{p-1})`), and the off-countable FTC plus vanishing boundary terms give (3.4). Checked numerically for `p = 0.3, 0.5`. Integrability of the right side is not justified where (3.4) is written. "Needs the Tonelli bound" is one route; a direct estimate from (2.5) and the zero count also works. The constant in that bound depends on `z`. |
| B5 | **CONFIRMED** | Tex 398 writes (3.5) for real `x`, but the last display uses `φ'(z)/φ(z)` at `z ∈ ℍ`. Hadamard gives `φ'/φ = φ'(0) + ∑(1/(z-t) + 1/t)`, with `φ'(0) = 0` (maximum of `φ` at `0`, since `\|φ\| ≤ 1`). |
| B6 | **CONFIRMED** | `G(τ+iy) = (τ+iy)[∫ x w s/(s²+y²) + iy∫ x w/(s²+y²)]`, `s = x - τ`. The dominants are `\|x\|w/\|s\|` and `\|x\|w/(2\|s\|)`. The first limit is `∫ x w/(x - τ)`, which is `0` only by (1.2); the paper's "we see" hides this. |
| B7 | **CONFIRMED** | The paper's decomposition is legitimate, since `(τ+η)/(t-η) = (τ+t)/(t-η) - 1`; the constant goes into `R`. Its `a(t)` must therefore be `(τ+t)²\|φ(τ+t)/t\|^p`, which gives `C₁ = Aτ²\|φ'(τ)\|^p` and `C₂ = 2τ²\|φ'(τ)\|`; both are confirmed numerically with a surrogate density (`num2b.py`, `num5.py`). `a(0) > 0` needs a simple zero. `τ² > 0` makes the lemma valid at negative zeros. `C₃ = τ∫x w/(x-τ)²` equals `∫x² w/(x-τ)²` by (1.2), and is `1` at `p = 2`. |
| B8 | **CONFIRMED** (nuance) | The gap is real: `q = p - 2k ∈ (-1, 1]` and "one of the first two cases" (`0 < p < 1`, `p = 1`) does not cover `q ∈ (-1, 0]`. The first-case computation works verbatim for `-1 < q < 1`, `q = 0` included (`A_0 = π`), so the separate logarithm is optional. The odd series `∑(-1)^k r^{q-1-2k}y^{2k+1}/(2k+1-q)` is correct, numerically to `10⁻²⁰`. The identity-theorem argument is correct; homogeneity is only a simplification. |
| B9 | **CONFIRMED** | The one-line proof omits the argument bookkeeping. Re-derivation: across a simple zero, `p arg φ` jumps by `pπ` and `arg G` by `π min(1,p)`. So `V^- - V^+ = π(p - min(1,p))`, and `V + θ = -πnp` on `(τ_n, τ_{n+1})` for all `p > 0`. This gives `V⁺(τ_n) = -πnp - (π/2)(1 - min(1,p))`, as stated, and (3.17)–(3.18). |
| B10 | **CONFIRMED** | Evenness is unavailable before §4 for `p < 1`. The computation on `x < 0` gives `V + θ = π(2 + pn)` on `(τ_{-n-1}, τ_{-n})`. From this, `V^±(τ_{-n}) = π - V^∓(τ_n)` (checked for `n ≥ 0`) and the reflection in `v = π/2` (parameter `π - θ`). |
| B11 | **CONFIRMED** (as clarification) | All four points are correct. "`φ_p^p` → `\|φ_p\|^p`" (tex 483) is cosmetic: `φ_p > 0` near `0`, so the two coincide on a real neighbourhood of `0`. "By Lemma 3.2" (tex 531–532) means the decomposition in its proof. `G_p` continues across `0` (Lemma 3.3), so only `W_p` must avoid `0` (tex 516). |
| B12 | **CONFIRMED** (simplification) | The split is valid for every `z`, and `3𝓜_p + 2C/ε` suffices, since `\|z\|²C/(ε(1+\|z\|/2)) ≤ 2C\|z\|/ε`; the paper's `4C/ε` is valid but slack. The strict `\|x-z\| < \|z\|/2` is a convenience for Lean only: on paper, `{\|x\| = R}` is null, so `≤` and `<` give the same integrals. |
| B13 | **CONFIRMED** | `log G - log z = log(G/z) → log 𝓜` needs `arg G, arg z ∈ (0, π)` (the principal difference stays in `(-π, π)`). Existence of `W_p` with the stated normalization needs `W' - 1/z` bounded, i.e. `G = 𝓜z + O(z²)` inside `ℍ`. |
| B14 | **CONFIRMED** (split it) | Tex 128 prints `\mathcal H_p` for `H_p`. Separately, Lemma 6.2's "as in the proof of Lemma 3.4" needs `Im H_p > 0` and `pℓ_p > 0` (tex 965). These are two unrelated items (a §1 typo and a §6 clarification) and should be two entries. |
| Shared: numbering | CONFIRMED, already applied | `Interfaces` now cites (3.14) for `PowerIdentity`, (2.5) for `LocalBound`, Thm 3.6 `e:cf:onto`, Lemma 3.7. |
| Shared: move generic ℍ facts, `boundaryValue`; remove duplicates | CONFIRMED, already applied | Now in `Basic`/`Objects`; the local copies of `lpMass_eq`/`extremalValue_pos` are gone. |
| Shared: statement style A vs B | not an NB (process) | Both styles comply with CONVENTIONS. B's (conclusion predicate plus hypotheses on the theorem) matches "takes them as hypotheses, so its dependencies are visible in its type". |
| Shared: README deps incomplete | not an NB (process) | The README column lists imports; the guides' dependency tables are complete. |
| Shared: Mathlib gaps list stale | CONFIRMED, already applied | README line 26 now cites `BranchLogRoot`, Jensen, and partial Riemann mapping. |
| Shared: `lake env lean` ignores lakefile options | CONFIRMED | Observed: the same probe gives warnings without, and errors with, `-DwarningAsError=true -Dweak.linter.mathlibStandardSet=true` (e.g. `linter.hashCommand` fires only with the flag). |

Counts: 14 entries CONFIRMED (4 with nuances), 0 REFUTED, 0 UNCLEAR. Shared proposals: 4
confirmed (3 already applied), 2 process items.

## New NB candidates

```
NB-candidate: Orthogonality citation
Location: §1, tex 113 (and the uses of (1.2) throughout §3)
Kind: clarification
Text: (1.2) is [BCOS, Lemma 3.3(a)] (a consequence of the first-variation Lemma 3.1 with
r(z) = z/(z - τ)), in the numbering of the revised BCOS manuscript; "Lemma 3.1" names the general
variational lemma. Check against the published J. Anal. Math. version and write "[BCOS, Lemma 3.3]"
(or "Lemmas 3.1 and 3.3").
```

```
NB-candidate: Branch of φ_p^p in Lemma 3.4
Location: Lemma 3.4, (3.14), tex 512–515
Kind: clarification
Text: (3.14) prints \varphi(z)^p (subscript missing) and does not fix the branch inside the lemma.
Write φ_p(z)^p := exp(p log φ_p(z)), with log φ_p holomorphic on ℍ and log φ_p(z) → 0 as z → 0,
as in the introduction (tex 141) and (4.3).
```

```
NB-candidate: For p < 1 the zeros are mapped to the corners
Location: after Lemma 3.5 / (3.18), tex 563–566
Kind: gap
Text: The text describes W_p only on the open intervals between zeros. For 0 < p < 1, add: "By
(3.6), |W_p'(τ_n + η)| ≍ |η|^{-p} is integrable near 0, so W_p extends continuously to τ_n, with
W_p(τ_n) = log(𝓜_p/π) + log cos(πp/2) + i V^+(τ_n) (V^+(τ_n) = V^-(τ_n) when p < 1); the zeros are
mapped to the corners of Δ_p." This is used implicitly when the corners are counted among the
boundary values (Theorem 3.6) and for the boundary behaviour of T in §4.
```

```
NB-candidate: Typos in the proof of Lemma 6.2
Location: §6.1, proof of Lemma 6.2, tex 967 (outside group B; reported for completeness)
Kind: typo
Text: "\im H_px+i0)" → "\im H_p(x+i0)"; "p\mathscr  \ell_p/H_p(z)" → "p\ell_p/H_p(z)".
```
