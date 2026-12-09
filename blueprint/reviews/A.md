# Review of group A (§2): `Competitors`, `TailEstimate`, `LocalMaximal`, `BetaIntegral`, `SimpleZeros`

Reviewer: independent (did not write the material). Date: 9 December 2026.
Scope: `PWExtremals/<M>.lean` and `blueprint/modules/<M>.md` for the five modules; tex lines
254–376 of `fixed/paper_reading_copy.tex` (numbering read off a fresh `pdflatex` build of
`fixed/PW_extremals_unifiedv2_original.tex`, scratch).

## Summary

**0 blockers, 1 major, 8 minors.**

- Each of the five `...Input`s (`BernsteinInput`, `ReproducingInput`, `PlancherelPolyaInput`,
  `MultiplicityBoundInput`, `CartwrightLevinsonInput`) is a **true** classical or literature
  result in exactly the stated form, including the edge cases: `p ≤ 0` (guarded, or trivially
  true), `φ ≡ 0` (excluded by `f 0 = 1`), non-real `f` (excluded where necessary). Citations: one locator is wrong (the
  Cartwright–Levinson input names the wrong Levin book, RC4) and two could not be verified
  (Boas, Thm 11.1.2; Levin, Lecture 20; RC8). The rest are confirmed (Sources at the end).
- Every `...Statement` is true as written on the parameter range the planned theorems use.
  Three definitions fail outside that range because they carry no guard: `PeetreStatement`
  (`N < 0` or `p < 0`), `PeetreBoundedStatement` (`N < 0`) and `ZeroSplitAdmissibleStatement`
  (`p < 0`). I give explicit counterexamples below. No conditional theorem becomes vacuous
  through them, because every planned theorem carries `0 < p` (and `0 < N`). They need docstring
  fixes.
- **Major (interface gap).** Six downstream modules assume `ZeroEnumeration φ τ`: `PowerIdentity`,
  `ConformalImage`, `Monotonicity`, `PhaseMap`, `ZeroExpansion` and `Uniqueness`. No module
  states that such a `τ` exists for an extremal `φ`. Its natural home is `SimpleZeros`, as a
  consequence of (2.7). Exact Lean text is below; it compiles.
- **Non-vacuity.** I checked it at `p = 2`, `φ = sinc(πz)`: every hypothesis can be satisfied,
  and `ZeroSplitDecreaseStatement 2` is vacuously true because a multiple zero with `mp ≤ 1`
  needs `p ≤ 1/2`. I also checked it at `p < 1/2`:
  `sinc²(πx/8) sinc⁴(3πx/16)` (`m = 2`, `t = 8`) and `sinc³(πx/8) sinc²(5πx/16)` (`m = 3`,
  `t = 8`) are in `PW^p` and have multiple zeros with `mp < 1`.
- **Verification.**
  - `lake build` of the five modules is clean, and they contain no forbidden constructs.
  - `#print axioms` on the main theorems shows only `propext`, `Classical.choice` and
    `Quot.sound`.
  - All 56 Mathlib names checked from the guides exist (`#check`).
  - All Beta formulas agree to 13 digits for `p ∈ {0.05, …, 0.49}`; near `p = 1/2` I used an
    exact series for the tail.
  - An independent quadrature of `Δ(ε) = ‖φ_{p,ε}‖_p^p - ‖φ‖_p^p` confirms the asymptotics of
    Lemma 2.3 in the cases `mp = 0.6`, `mp = 0.75` and `mp = 1`.

  Scratch files are in `/tmp/claude-1000/s/435926756752/scratchpad/reviewA/` (`Names.lean`,
  `Axioms.lean`, `Proposals.lean`, `Docstrings.lean`, `beta2.py`, `beta3.py`, `split.py`).
- **How to read the tables.** Rows marked ISSUE carry a change to Lean text (RC1–RC4). The
  other minors (RC5–RC9) are ledger, guide, locator or optional items; they are attached, by
  RC number, to rows whose Lean statement is OK.
- **Staging NBs.** A1–A10 are all **CONFIRMED**, with the sub-claim notes below. Four new NB
  candidates (N1–N4) are at the end.

### A fact used throughout: `IsExtremal p φ` is unsatisfiable for `p ≤ 0`

- `p = 0`: `‖f x‖ ^ 0 = 1`, which is not integrable on `ℝ`, so `PW 0 = ∅`.
- `p < 0`: `f_n(z) = (1 + n z²) cosh(πz)` is admissible (type `π`, `f_n 0 = 1`,
  `‖f_n x‖^p ≤ cosh(πx)^p`, which is integrable), and `lpMass p f_n → 0` by dominated
  convergence. Mass `0` is not attained: it would force `‖φ x‖^p = 0` a.e., hence `φ = 0` a.e.
  on `ℝ` (Mathlib's `0^p = 0`), hence `φ 0 = 0`.

So every statement of the shape `∀ φ, IsExtremal p φ → …` is vacuously true for `p ≤ 0`.
Statements quantified over `PW p` or `Admissible p` are judged separately below.

## Per-module review

### `Competitors` (43 declarations, all proved)

| Declaration | Verdict | Sev. | Explanation |
| --- | --- | --- | --- |
| `HasExpTypeLE.const_nonneg`, `.mono`, `.const`, `.id`, `.mul`, `.add`, `.const_mul`, `.comp_mul`, `.comp_add`, `.comp_neg`, `.conj_conj`, `.dslope` | OK | — | Proved. These are the standard closure properties of "type ≤ σ". `HasExpTypeLE` is the standard definition (`∀ ε > 0, \|f z\| ≤ C e^{(σ+ε)\|z\|}`). `dslope` correctly needs `0 ≤ a`. |
| `norm_sin_le_exp_norm`, `hasExpTypeLE_sin`, `csinc`, `hasExpTypeLE_csinc`, `csinc_ofReal`, `norm_csinc_ofReal_le_one`, `norm_csinc_ofReal_le_inv` | OK | — | `csinc = dslope sin 0` is the paper's `sinc` (value `1` at `0`); its type is `1`. |
| `lpMass_nonneg`, `continuous_norm_rpow`, `eq_zero_of_integral_eq_zero`, `lpMass_comp_mul`, `lpMass_comp_mul_mul`, `mem_PW_comp_mul_mul`, `mem_PW_translate` | OK | — | Proved. In `mem_PW_translate`, `f w = 0` gives the zero function, which is in `PW p` for `p ≠ 0`; for `p = 0` the hypothesis is empty. |
| `IsExtremal.lpMass_eq`, `.lpMass_pos`, `.extremalValue_pos` | OK | — | Proved (`IsLeast.csInf_eq`). |
| `IsExtremal.norm_le_one` | OK | — | tex 256 ("trivial fact"); proved by comparison with the translate. |
| `IsExtremal.reflect`, `IsExtremal.conj_conj`, `UniqueExtremal.even`, `UniqueExtremal.conj_conj` | OK | — | tex 151. No duplicates remain elsewhere (grep). |
| `IsExtremal.im_eq_zero` | OK | — | This is [BCOS, Lemma 2.3] (`lem:real`; the numbering is checked in `pwpeval_revision_corr2.tex`, §2). |
| `IsExtremal.deriv_zero` | OK | — | Uses realness, as it must (A3). |
| `IsExtremal.comp_mul_not_mem_PW` | OK | — | Exact type `π`. `f(c·) ∈ PW^p ⇔ c·type(f) ≤ π`, so the conclusion is equivalent to type `= π`. This is exactly what `CartwrightLevinsonInput` needs. |
| `sincCompetitor`, `selfCompetitor`, `sincCompetitor_mem_admissible`, `selfCompetitor_mem_admissible`, `lpMass_sincCompetitor`, `lpMass_selfCompetitor` | OK | — | They match tex 269 and 277–279, including the factor `(1-ε)⁻¹` and the multiplier evaluated at `εy/(1-ε)`. |

### `TailEstimate` (21 declarations)

| Declaration | Verdict | Sev. | Explanation |
| --- | --- | --- | --- |
| `BernsteinInput` | OK | — | True: Bernstein's inequality for an entire `f` of type `≤ π` with `\|f\| ≤ M` on `ℝ`. For `M < 0` the hypothesis is empty. The type is fixed at `π`, so the false `σ < 0` variant is avoided. Locators: Levin, *Lectures*, Lecture 28 is confirmed (AMS table of contents); Boas, Thm 11.1.2 is **unverified** (RC8). |
| `localMassConst`, `tailThreshold`, `tailConst` | OK | — | I re-derived `c(p) = 2^{-p-1/p}/(2π)`. At `p = 2`: `c = 0.0281349`, `A = 608.28`, `C = 1216.55`. The guide's "≈ 609 / ≈ 1218" is a nit (RC9). |
| `LocalMassStatement` | OK | — | True for `p > 0` (proved from `BernsteinInput`); vacuous for `p ≤ 0`. |
| `ThresholdStatement` | OK | — | This is the "`≥ 1/2`" version, which avoids the paper's unstated IVT step (A1). |
| `TailEstimateStatement` | OK | — | Faithful to (2.1). The constant `tailConst p 𝓜_p` depends only on `(p, 𝓜_p)`, as the paper says. |
| `TailEstimateUniformStatement` | OK | — | Its body is exactly the hypothesis of `MassDerivative.ExponentRegularityStatement`. |
| `extremalValue_le_sincCompetitor`, `extremalValue_le_selfCompetitor`, `tail_le_of_threshold`, `two_le_tailThreshold`, `tailEstimate_of_threshold`, `tailBound_of_tailEstimate`, `localMassConst_pos`, `localMassConst_le_one`, `threshold`, `localMass`, `tailEstimate`, `tailBound`, `tailEstimateUniform` | OK | — | Proved; only the standard axioms. |

### `LocalMaximal` (15 declarations)

| Declaration | Verdict | Sev. | Explanation |
| --- | --- | --- | --- |
| `ReproducingInput` | OK | — | **True** for every `p > 0`, with a single `η` serving all `p`. By Plancherel–Pólya `f` is bounded on `ℝ`. Phragmén–Lindelöf then gives `\|f(z)\| ≤ M e^{π\|Im z\|}`, so `f̂ ∈ S'` with support in `[-π, π]` (Paley–Wiener–Schwartz). `1 - η̂` vanishes to infinite order on `[-π, π]`, including at the endpoints by one-sided limits, so `(1 - η̂) f̂ = 0` (a distribution of finite order supported on `K` annihilates test functions vanishing to that order on `K`; e.g. Hörmander, *ALPDO I*, §2.3, locator unverified). The integrals converge (`η` Schwartz, `f` bounded). The `0 < p` guard is necessary: `cosh(πz) ∈ PW p` for `p < 0`. Since `η` is only claimed to exist, the Fourier normalization does not matter. |
| `PlancherelPolyaInput` | OK | — | True for all `p > 0`. Citation: Plancherel–Pólya, Comment. Math. Helv. **10** (1937) 110–163 is confirmed; Part I is vol. 9, 224–248. The Levin "Lecture 20" locator is **unverified** (RC8). |
| `peetreIntegral` | OK | — | Junk `0` for non-integrable integrands (`N < 0`); see the next two rows. |
| `PeetreStatement` | ISSUE | minor | True for `p, N > 0`, and also for `N = 0`. **False for `N < 0`:** with `f = sinc(πz)`, `p = 2`, `N = -2`, `x = 0`, the integrand `sinc²(πt)(1+\|t\|)²` is not integrable, the Bochner integral is `0`, and the left side is `1`. **False for `p < 0`:** `(1 + n z²) cosh(πz)` has left side `1^p + 0^p = 1` at `x = 0`, while the right side tends to `0`. The planned `peetre` carries `hp`, `hN`, and `peetre_of_bounded` carries `hp`, so only the docstring needs fixing (RC3). |
| `PeetreBoundedStatement` | ISSUE | minor | False for `N < 0`, `p > 0` (same example; `sinc` is bounded). For `p < 0` it is true, because the only bounded `f ∈ PW p` is `f ≡ 0`. Docstring fix (RC3). |
| `PeetreBootstrapStatement` | OK | — | Proved. |
| `PeetreHolderStatement` | OK | — | True. Apply Jensen with the probability weight `(1+\|s\|)^{-2}/2`; this gives `h^p ≤ 2^{p-1}K^p ∫ g^p w^{-N-2} ≤ (2K)^p ∫ g^p w^{-N}`. By Hölder, the hypothesis integral is finite whenever the right side is, so no junk value can enter. |
| `LocalBoundStatement` | OK | — | Faithful to (2.5). The ledger's "S, one line" understates the cost: it also needs `peetreBounded` (M, conditional on `ReproducingInput`), and `LocalMaximal` does not import `TailEstimate` (RC5). |
| `LocalHolderStatement` | OK | — | True for all real `x` (A5). However, (2.6) is referenced **nowhere** in the paper (grep of `eq:local-holder`: tex 319 and 322 only) and has no consumer in Lean; it may be implicitly needed for boundary continuity of `G_p` at the zeros (RC6; N2). |
| `peetre_of_bounded`, `IsExtremal.exists_bound`, `peetreIntegral_two_le`, `localBound_of`, `bootstrap_key`, `peetreBootstrap` | OK | — | Proved. |

### `BetaIntegral` (13 declarations)

| Declaration | Verdict | Sev. | Explanation |
| --- | --- | --- | --- |
| `betaIntegrand` | OK | — | The exponent uses real subtraction. At `v = 0`, `m = 2` the value is `1` (`0^0`); this is a single point and harmless. |
| `betaI`, `realBeta` | OK | — | Junk values occur only outside the guarded ranges of the statements. |
| `BetaIntegrableStatement` | OK | — | True: the integrand is `-p\|v\|^{mp-2}(1 + o(1))` at infinity and bounded near `0` and `±1`. |
| `BetaComparisonStatement` | OK | — | True. The first factor is positive iff `\|v\| < 2^{-1/2}`, and the weight increases in `\|v\|`. Checked numerically for `m = 3, 4, 5, 6, 9` and all `mp < 1` tested (e.g. `I(4, 0.24) = -12.04 ≤ -0.553`). |
| `BetaTwoFormulaStatement`, `BetaTwoDiffStatement`, `BetaTwoSecStatement` | OK | — | All three closed forms equal the quadrature to 13 digits, e.g. `I(2, 0.2) = -0.422808075614`, `I(2, 0.49) = -48.6256104202`. Algebra: `B(1/2,1+p) = p/(p+1/2) B(1/2,p)`, and `Γ(1/2-p)Γ(1/2+p) = π sec πp`. |
| `RealBetaStrictAntiStatement`, `RealBetaGammaStatement` | OK | — | Classical, with the correct ranges. |
| `BetaNegStatement` | OK | — | True; it follows from the three statements via `betaI_neg_of`. |
| `lt_half_of_mul_lt_one`, `betaI_neg_of` | OK | — | Proved. |

### `SimpleZeros` (20 declarations)

| Declaration | Verdict | Sev. | Explanation |
| --- | --- | --- | --- |
| `HasZeroOfOrder` | OK | — | Standard. |
| `zeroSplit` | OK | — | It equals the paper's `φ_{p,ε}` off `z = t` (`zeroSplit_eq`), and it is entire; the literal quotient would be junk at `t`. |
| `MultiplicityBoundInput` | OK | — | **True for every real `p`** (trivially so for `p ≤ 0`). For `mp > 1`, take `r = z²/(z-t)² ≥ 0` and `δ = -s < 0`. Where `sr ≤ 1`, `(1 - sr)^p ≤ 1 - psr + C(sr)²` (the quadratic term is needed only for `p > 1`). The region `sr > 1` (`\|x - t\| ≲ √s`) contributes `O(s^{(mp+1)/2}) = o(s)`. Hence `F(-s) - F(0) ≤ -ps ∫\|φ\|^p r (1 + o(1)) < 0`. For `0 < p < 1/2` this is exactly the corrected [BCOS, Lemma 3.2] ("multiplicity at most `1/p`", red text in `pwpeval_revision_corr2.tex`). For `p ≥ 1/2` it is weaker than BCOS, which is safe. Optional simplification: RC7. |
| `zeroCountPos`, `zeroCountNeg` | OK | — | `ncard`; the set is finite for an extremal `φ`. Counting without multiplicity agrees with the paper once zeros are simple. |
| `CartwrightLevinsonInput` | ISSUE | minor | **True.** `f` is in the Cartwright class (bounded on `ℝ`). Reality gives `h(π/2) = h(-π/2)`, and "`f(c·) ∉ PW p` for `c > 1`" is equivalent to type `π`, so both values equal `π` and the density is `(h(π/2)+h(-π/2))/(2π) = 1`. The realness hypothesis is necessary: `e^{iπz/2} sinc(πz/2)` (type `π`, real simple zeros `2ℤ∖{0}`, `f(0) = 1`) has density `1/2`, but the docstring gives only the exact-type example. **Citation error:** the paper's `[Levin, p. 129]` is *Lectures on Entire Functions* (bibitem `Levin`, AMS 1996), not *Distribution of zeros*. Lecture 17, "Zeros of functions of class C", is confirmed (RC4). |
| `RealZerosStatement` | OK | — | True for `p > 0`. The planned proof's `δ = b²/(2(a²+b²))` checks out (discriminant). Ledger label wrong (RC5). |
| `ZeroOrderStatement` | OK | — | Proved. |
| `ZeroSplitAdmissibleStatement` | ISSUE | minor | (i) **Interface:** it assumes `φ ∈ Admissible p`, but the planned `zeroSplitDecrease` must prove `zeroSplit φ t ε ∈ PW p` for `φ ∈ PW p` with arbitrary `φ 0`, so it cannot be used as stated. (ii) **False for `p < 0`:** take `p = -3/10`, `φ = (1 - z/4)²(1 - z/5)³ cosh(πz)`, `t = 4`, `ε = 1`. Then `φ` is admissible, but `zeroSplit = (1 - z/3)(1 - z/5)^4 cosh(πz)` and `\|x-5\|^{-1.2}` is not integrable. The docstring says "for `0 < p`", but the definition has no guard. See RC2. |
| `ZeroSplitDecreaseStatement` | OK | — | **True for every `p > 0` and every `φ ∈ PW^p`**, not only extremals. I re-derived the asymptotics: `c^p ε^{mp+1} I(m,p) + O(ε²)` for `mp < 1`, and `-2pc^p ε² log(1/ε) + O(ε²)` for `mp = 1`. Quadrature gives `Δ(ε) < 0` throughout. The ratio `Δ`/(leading term) is `0.60, 0.75, 0.84` (`m=2, p=0.3`), `0.44, 0.59, 0.69` (`m=3, p=0.25`) and `1.36, 1.24, 1.18` (`m=2, p=1/2`) for `ε = 0.1, 0.03, 0.01`, consistent with the rates `ε^{1-mp}` and `1/log(1/ε)`. Membership in `PW p` sits in the conclusion, so the statement is not vacuous. |
| `SimpleZerosStatement`, `ZeroDensityStatement` | OK | — | Faithful to Lemma 2.3 and (2.7). They feed `RealSimpleZeros` (used by `Monotonicity`, `DifferentialEquation`, `Uniqueness`) and `LinearZeroCountOfDensityStatement`; the types match. |
| *(missing)* `ZeroEnumerationExistsStatement` | ISSUE | **major** | See RC1. |
| `dslope_dslope_of_ne`, `differentiable_zeroSplit`, `zeroSplit_eq`, `zeroSplit_zero`, `zeroSplit_ofReal_add`, `simpleZeros_of`, `zeroDensity_of`, `zeroOrder` | OK | — | Proved. `zeroSplit_ofReal_add` is (2.9). |

### Interfaces (e)

| Interface / result | Consumers | Verdict |
| --- | --- | --- |
| `TailBound` | `CauchyTransform` (`CauchyGrowthExplicitStatement` takes the same body explicitly) | OK |
| `LocalBound` | planned theorems in `DifferentialEquation.md` (`hloc : LocalBound p φ`) | OK |
| `RealSimpleZeros` | `Monotonicity`, `DifferentialEquation`, `Uniqueness` | OK |
| `ZeroDensityStatement`, `zeroCountPos/Neg` | `DifferentialEquation.LinearZeroCountOfDensityStatement` | OK |
| `TailEstimateUniformStatement`, `BernsteinInput` | `MassDerivative` | OK |
| `IsExtremal.lpMass_eq`, `extremalValue_pos`, `UniqueExtremal.even` | `CauchyTransform`, `MassDerivative`, `Monotonicity`, `Univalence`, `Uniqueness` | OK |
| existence of `ZeroEnumeration φ τ` (and `σ` for `φ(-z)`) | hypothesis in `PowerIdentity`, `PhaseMap`, `Monotonicity`, `ZeroExpansion`, `Uniqueness`; `∃ τ σ` inside `ConformalImage.BoundaryArcStatement` | **missing (major, RC1)**; I checked that `PowerIdentity.md` does not plan it under another name |

### Guides (f)

- **Mathlib names.** All 56 names checked (cited for the planned proofs) exist in v4.36.0. Among them:
  `SchwartzMap.one_add_le_sup_seminorm_apply`, `SchwartzMap.derivCLM_apply`,
  `integrable_one_add_norm`, `integral_mul_le_Lp_mul_Lq_of_nonneg`,
  `Real.rpow_add_le_add_rpow`, `integral_comp_rpow_Ioi`, `integral_comp_abs`,
  `Complex.Gamma_mul_Gamma_eq_betaIntegral`, `Real.Gamma_mul_Gamma_one_sub`,
  `setIntegral_pos_iff_support_of_nonneg_ae`, `lintegral_lintegral_swap`,
  `analyticOrderAt_eq_top`, `tendsto_integral_filter_of_dominated_convergence`. Their signatures
  fit the uses described.
- **Proof plans.** They are sound.
  - `BetaIntegral` D: I checked both substitutions and the Tonelli computation
    `-K = p/(p+1/2)(B(1/2-p,p) - 1/p)`.
  - `SimpleZeros` A: `δ` choice. C: integrability. D: dominated-convergence bounds `2A` on
    `|v| ≤ 1` and `A|v|^{mp-2}` on `|v| ≥ 1`; `κ ≥ 1` with `J < 0`; the `mp = 1` divergence
    `≤ -2pc^p log L`.
  - `LocalMaximal` C, D, G: Jensen constant, `1+|x+s| ≥ (1+|x|)/2`, the case split
    `p ≤ 1` / `p > 1`.
  - `TailEstimate` (done).
- **Difficulty estimates.** They are plausible: `betaTwoFormula` L, `zeroSplitDecrease` L,
  `peetreBounded` M, `realZeros` M. The exception is `LocalBoundStatement` "S" (RC5).
- **Minor guide nits.**
  - `TailEstimate.md` sanity line: `A ≈ 608.3`, `C ≈ 1216.6` (RC9).
  - `SimpleZeros.md` §2/§3 repeat the `Distribution of zeros, p. 129` locator (RC4).

## Required changes

**RC1 (major) — existence of the zero enumeration.** Add to `PWExtremals/SimpleZeros.lean`
after `ZeroDensityStatement`. The text compiles in a scratch probe (`Proposals.lean`), lines are
≤ 100 characters, and every declaration has a docstring:

```lean
/-- The positive zeros of an extremal function can be listed as `τ_1 < τ_2 < ⋯` with
`τ_n → ∞` (tex line 192; assumed as `ZeroEnumeration φ τ` by `PowerIdentity`,
`ConformalImage`, `Monotonicity`, `PhaseMap`, `ZeroExpansion` and `Uniqueness`). It follows
from (2.7) (infinitely many positive zeros) and the finiteness of the zero set on bounded
intervals (`φ 0 = 1` and the identity theorem). -/
def ZeroEnumerationExistsStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ τ : ℕ → ℝ, ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop

/-- The negative zeros: apply `ZeroEnumerationExistsStatement` to the reflection
`z ↦ φ (-z)`, which is extremal (`IsExtremal.reflect`). -/
theorem ZeroEnumerationExistsStatement.reflect {p : ℝ} {φ : ℂ → ℂ}
    (hE : ZeroEnumerationExistsStatement p) (h : IsExtremal p φ) :
    ∃ σ : ℕ → ℝ, ZeroEnumeration (fun z ↦ φ (-z)) σ ∧ Tendsto σ atTop atTop :=
  hE _ h.reflect
```

Planned theorem (M, no input):

```lean
theorem zeroEnumerationExists_of {p : ℝ} (hp : 0 < p) (hD : ZeroDensityStatement p) :
    ZeroEnumerationExistsStatement p
```

Plan:

1. `Z₊ = {x > 0 | φ x = 0}` is infinite, because `n_+(R)/R → 1` forces `n_+(R) → ∞`.
2. `Z₊ ∩ (0, R]` is finite: `φ` is analytic and not identically `0`, so its zeros are isolated,
   and `[0, R]` is compact.
3. Enumerate `Z₊` with the counting map `x ↦ #(Z₊ ∩ (0, x])`, an order isomorphism onto
   `{n ≥ 1}`. Put `τ 0 = 0`.
4. `τ n → ∞` follows from strict monotonicity and step 2.

Add a ledger row in `STATUS.md` and a bullet in `SimpleZeros.md` §2/§5. Downstream statements
need no change.

**RC2 (minor) — `ZeroSplitAdmissibleStatement`.** Add the membership form used by
`zeroSplitDecrease`. Keep the admissible form as a corollary, and change the guide's planned
`zeroSplitAdmissible (hp)` into `zeroSplitMem (hp) : ZeroSplitMemStatement p`. Both pieces
compile:

```lean
/-- Membership of `φ_{p,ε}` in `PW^p` (tex line 341) for `φ ∈ PW^p` (not necessarily
normalized) with a double zero at a real `t ≠ 0` and `0 < ε < |t|`. This is the form used by
the proof of `ZeroSplitDecreaseStatement`. Only claimed for `0 < p`. -/
def ZeroSplitMemStatement (p : ℝ) : Prop :=
  ∀ φ ∈ PW p, ∀ t ε : ℝ, t ≠ 0 → φ t = 0 → deriv φ t = 0 → 0 < ε → ε < |t| →
    zeroSplit φ t ε ∈ PW p

/-- Admissibility of `φ_{p,ε}` follows from membership and `zeroSplit_zero`. -/
theorem zeroSplitAdmissible_of_mem {p : ℝ} (h : ZeroSplitMemStatement p) :
    ZeroSplitAdmissibleStatement p := fun φ hφ t ε ht h0 h1 hε0 hε1 ↦
  ⟨h φ hφ.1 t ε ht h0 h1 hε0 hε1, by rw [zeroSplit_zero ht h0 h1, hφ.2]⟩
```

Append to the docstring of `ZeroSplitAdmissibleStatement`: "Only claimed for `0 < p`; false
for `p = -3/10`, `φ = (1 - z/4)²(1 - z/5)³ cosh(πz)`, `t = 4`, `ε = 1`." In the docstring of
`ZeroSplitDecreaseStatement`, replace "for `0 < p`" with "only claimed for `0 < p`".

**RC3 (minor) — `PeetreStatement` / `PeetreBoundedStatement` docstrings.** The definitions are
unchanged, so no dependent changes. I checked definitional equality to the current definitions
with `Iff.rfl` in `Docstrings.lean`:

```lean
/-- Lemma 2.2 (`u:lem:local`, (2.2)): for fixed `p, N > 0` there is `C` such that
`|f(x)|^p + |f'(x)|^p ≤ C ∫ |f(t)|^p (1 + |x - t|)^{-N} dt` for all `f ∈ PW^p` and `x ∈ ℝ`.
Only claimed for `0 < p` and `0 < N` (the planned theorems carry both hypotheses): it fails for
`N < 0` (`f = sinc(πz)`, `p = 2`, `N = -2`, `x = 0`: the Bochner integral of the non-integrable
`sinc²(πt) (1 + |t|)²` is `0`) and for `p < 0` (`(1 + n z²) cosh(πz) ∈ PW^p` has value `1` at `0`
and mass `→ 0` as `n → ∞`). -/
```

```lean
/-- Lemma 2.2 restricted to functions bounded on `ℝ`; this version does not need the
Plancherel–Pólya theorem and suffices for extremal functions. Only claimed for `0 < p` and
`0 < N`; it fails for `N < 0` (same example as `PeetreStatement`, `sinc(πz)` is bounded). -/
```

**RC4 (minor) — `CartwrightLevinsonInput` docstring.** It compiles, and the definition is
unchanged:

```lean
/-- External input: the Cartwright–Levinson theorem (B. Ya. Levin, *Lectures on entire
functions*, AMS 1996, Lecture 17 "Zeros of functions of class C"; the paper's
[Levin, p. 129]), specialized: let `p > 0` and `f ∈ PW^p` (hence of Cartwright class) be real on
`ℝ`, with `f(0) = 1` and only real simple zeros, and of exact type `π`, expressed as
`f(c ·) ∉ PW^p` for every `c > 1`. Then `n_±(R) / R → 1`. Exact type and reality are both
needed: `sinc(πz/2)` (real, type `π/2`) and `e^{iπz/2} sinc(πz/2)` (type `π`, zeros `2ℤ \ {0}`
real and simple, not real on `ℝ`) lie in `PW²` and have zero density `1/2`. -/
```

Make the same locator fix in `SimpleZeros.md` §2/§3 and in `STATUS.md` (the input table row).

**RC5 (minor) — `STATUS.md` (lead).**

- `RealZerosStatement`, Paper column: "Lemma 3.2" → "Lemma 2.3 (first part); [BCOS, Lemma 3.2]".
  The paper's own Lemma 3.2 is `e:cf:local`.
- `LocalBoundStatement`: change the plan to "from `localBound_of`, `peetreBounded`
  (`ReproducingInput`) and `TailEstimate.tailBound` (`BernsteinInput`); needs an import of
  `TailEstimate` or a later home". The difficulty is S only after `peetreBounded`.
- `CartwrightLevinsonInput` source: as in RC4.

**RC6 (minor) — `LocalHolderStatement`.** Add to `LocalMaximal.md` §5 the note "(2.6) is not
referenced in the paper and has no consumer in Lean". Before lowering its priority, ask group B
whether the continuity of `G_p(x + i0)` at the zeros (`CauchyContinuationStatement`, the
`LocalExpansion…Statement`s of `PowerIdentity`; `Monotonicity.md` §4.2 asks for local Hölder
bounds) will use it. Decide together with NB N2.

**RC7 (minor, optional) — first variation.** `MultiplicityBoundInput` (this group) and
`OrthogonalityInput` (`CauchyTransform`) are two instances of the corrected [BCOS, Lemma 3.1]
(`r = z²/(z-t)²` and `r = z/(z-t)`). Two ways to shrink the trusted base:

- State one shared `FirstVariationInput` in `Inputs.lean`: for real rational `r` with
  `deg r₁ ≤ deg r₂`, `r(0) = 0`, `φ r` entire and `|φ|^p r ∈ L¹`, `∫ |φ|^p r = 0`. Derive both
  inputs from it.
- Or turn `MultiplicityBoundInput` into a planned statement, proved by the one-sided variation
  sketched in the table above (M–L).

**RC8 (minor) — unverified locators.** Mark Boas, *Entire functions*, Thm 11.1.2 and Levin,
*Lectures*, Lecture 20 (Plancherel–Pólya) as "locator unverified" in `TailEstimate.md`,
`LocalMaximal.md` and `STATUS.md`, or verify them against a copy of the books. Levin Lecture 28
(Bernstein), Levin Lecture 17 (class C) and Comment. Math. Helv. 10 (1937) 110–163 are
confirmed.

**RC9 (minor) — guide nit.** In the `TailEstimate.md` sanity line, replace "`A ≈ 609`,
`C ≈ 1218`" with "`A ≈ 608.3`, `C ≈ 1216.6`".

## Verdicts on `blueprint/staging/A.md`

**A1 — CONFIRMED (gap, minor).** Tex 265 runs the argument only at points with
`|φ_p(ξ)|^p = 1/2`, and concludes `|φ_p(t)|^p ≤ 1/2` for `|t| ≥ A`. Getting from one to the
other needs an unstated step: `|φ_p(x)| → 0` as `|x| → ∞`, which holds because `φ_p ∈ L^p` and
`|φ_p'| ≤ π`, followed by the intermediate value theorem. The proposed fix, running the
argument at any `ξ` with `|φ_p(ξ)|^p ≥ 1/2`, is valid. Step 1 needs only `|φ_p(ξ)| ≥ 2^{-1/p}`,
and the sinc step needs only `c ≤ c_ξ`. The fix is exactly what `ThresholdStatement`/`threshold`
formalize.

**A2 — CONFIRMED (clarification bundle; each sub-claim checked).**

- (a) The radius `2^{-1/p}/(2π)` gives `|φ_p| ≥ 2^{-1/p}/2` on the interval, hence
  `c = (2^{-1/p}/π)·2^{-1-p} = 2^{-p-1/p}/(2π)`. "Absolute constant … depending only on `p`" is
  contradictory, as the rendered PDF shows on p. 5.
- (b) "Exceeds" should read "is at least", since equality is not excluded.
- (c) `max(2𝓜_p/c, 1)·(2/c)^{1/p} = (2/c)^{1+1/p}𝓜_p` needs `c ≤ 2𝓜_p`. This holds: Step 1 at
  `ξ = 0` gives `c ≤ 𝓜_p`. The `max(·, 1)` comes from the requirement `ε < 1`.
- (d) `A = max(2, ·)` makes `A ≥ 2` explicit. It is in fact automatic, since
  `(2/c)^{1+1/p}𝓜_p ≥ 2(2/c)^{1/p} ≥ 2`.
- (e) `C = 2A𝓜_p` is continuous in `p` and increasing in `𝓜_p`. Lemma 5.1's limit (`eq:left`)
  needs tails uniform in `q`; that uniformity is formalized as `TailEstimateUniformStatement`.

**A3 — CONFIRMED (clarification, low priority).** `|φ| ≤ 1 = φ(0)` alone gives only
`Re φ'(0) = 0`, so realness is needed. The preceding sentence of tex 256 does recall that `φ_p`
is real, so a "hence" suffices. The added justification via [BCOS, Lemma 2.3] is accurate.

**A4 — CONFIRMED for the gap; the relabeling remark is cosmetic.** The absorption
`S ≤ C^p S^{1-p} I^p ⇒ S ≤ C I` needs `S(y) = sup_x |f(x)|^p(1+|x-y|)^{-N} < ∞` a priori. For a
general `f ∈ PW^p` this is Plancherel–Pólya, which is also what makes `f = η ∗ f` meaningful
for `p < 1`. The "x and y interchanged" point is not an error. As printed, the display after
"Taking the supremum" (sup over the dummy `y`, free `x` on the right) is a correct inequality
and exactly the form inserted into (2.4). It is only obtained from the preceding display by
renaming the variables. An optional wording fix.

**A5 — CONFIRMED (simplification).** For `|s| ≤ 1`, `1 + |x + s| ≥ max(1, |x|) ≥ (1 + |x|)/2`.
So (2.5) holds on the window, and the derivation of (2.6) works for every `x ∈ ℝ`, with the
constant doubled. See also the N2: (2.6) is never used.

**A6 — CONFIRMED (source typo, invisible in the PDF).** Tex 761 has
`Lemma~\ref{u:eq:peetre}`, an equation label. In the compiled PDF it prints "Lemma 2.2"
correctly, but only because equation (2.2) (`u:eq:peetre`) and Lemma 2.2 (`u:lem:local`)
happen to share the number (`.aux` checked). Fix the label in the source only.

**A7 — CONFIRMED (typos and clarifications; each sub-claim checked).**

- `\varphi-p` → `\varphi_p` (tex 355).
- `dx` → `dξ` (tex 349). Not wrong under `x = t + ξ`, but inconsistent.
- `c = |φ_p^{(m)}(t)|/m!`. The paper defines `c` only implicitly through the expansion.
- The remainders in (2.10) and (2.11) are `O(ε^{mp+2})`, which is `⊂ O(ε²)`. The expansion is
  correct because `ε² = o(ε^{mp+1})` for `mp < 1`.

My quadrature confirms the leading terms (see the `ZeroSplitDecreaseStatement` row). I suggest
also adding the missing final sentence of the proof: "Since `mp + 1 < 2` and `I(m,p) < 0`,
(2.8) holds for small `ε`."

**A8 — CONFIRMED (simplification).** The corrected [BCOS, Lemma 3.1] (with the hypothesis
`|φ|^p r ∈ L¹`) applies to `r = z²/(z-t)²` exactly when `mp > 1`: `deg r₁ = deg r₂`, `r(0) = 0`,
`φ r` is entire for `m ≥ 2`, and `r → 1` at infinity. It yields `∫|φ|^p x²/(x-t)² = 0`, a
contradiction. For `p > 1/2` this settles everything. The case `p = 1/2`, `m = 2` is the case
`mp = 1`, whose argument never uses `p < 1/2`. The case `mp < 1` forces `p < 1/2` by itself. So
the restriction "`0 < p < 1/2`" and the appeal to [BCOS, Theorem 1.4] can go. Related citation
issue: N1.

**A9 — CONFIRMED (gap).** For the Cartwright class the density is
`(h(π/2) + h(-π/2))/(2π)`. Density `1` therefore needs both indicator values equal to `π`.
Reality gives `h(π/2) = h(-π/2)` (realness is recalled at tex 256). Minimality gives exact type
`π`: if `φ_p(c·)` were in `PW^p` for some `c > 1`, it would be admissible with mass `𝓜_p/c`.
The proposed sentence is correct; better wording: "by minimality `φ_p(cz) ∉ PW^p` for `c > 1`,
so `φ_p` has exact type `π`".

**A10 — CONFIRMED (simplification).** `B(1/2, 1+p) = p/(p+1/2) B(1/2, p)`, so
`I(2,p) = p/(p+1/2)(B(1/2,p) - B(1/2-p,p))`. This is negative because `a ↦ B(a, p)` is
strictly decreasing (`s^{a-1}` decreases in `a` on `(0,1)`). Numerically identical to both
printed closed forms (13 digits).

**"Proved:" line — accurate.** I checked it by build and `#print axioms`.

**"Shared proposals" — all already applied or superseded.**

- The numbering (2.5) `u:eq:local`, (2.6) `eq:local-holder`, (2.7) `eq:LC`, (2.9) `eq:perturb`
  is confirmed against the `.aux`.
- The `LocalBound` docstring is already fixed.
- The canonical home of the extremal-function lemmas is `Competitors` (CONVENTIONS).
- The missing bridge now exists as `LinearZeroCountOfDensityStatement` in
  `DifferentialEquation`.
- The name clash is resolved (no duplicates found).

## New NB candidates

```
NB-candidate: (N1) Which [BCOS] result gives real zeros and which gives simple zeros
Location: tex 113, 192, 326, 334 (intro, Lemma 2.3)
Kind: clarification
Text: In the red-marked revision of [BCOS] (pwpeval_revision_corr2.tex), "and simple" is struck
out of Theorem 1.4. Theorem 1.4 now asserts only that the zeros are real, for every p. The
corrected Lemma 3.2 states "real and simple for p ≥ 1/2; multiplicity at most 1/p for
0 < p < 1/2". Its realness argument works for every p, but realness is not stated for
p < 1/2. The paper cites them the other way round: Theorem 1.4 for simplicity when p ≥ 1/2
(tex 192, 334) and Lemma 3.2 for realness (tex 113, 326). Proposed: "the zeros are real for all
p > 0 [BCOS, Theorem 1.4]; they are simple for p ≥ 1/2, and a zero of order m satisfies
mp ≤ 1 in general [BCOS, Lemma 3.2]". Combine with A8 (which removes the appeal to Theorem 1.4
at tex 334).
```

```
NB-candidate: (N2) Estimate (2.6) is never referenced
Location: §2, (2.6) eq:local-holder, tex 317–322
Kind: simplification
Text: \eqref{eq:local-holder} is not referenced anywhere in the paper (only tex 319 and 322
mention it). It may be meant implicitly for the continuity of G_p(x+i0) across the zeros of
φ_p, where the density x²|φ_p|^p is only Hölder of order min(p,1) (§3, tex 492–535). If so,
cite it there; otherwise delete the paragraph "A useful consequence of (2.5) … before invoking
(2.5)". If kept, drop "for |x| ≥ 2" (A5).
```

```
NB-candidate: (N3) Convergence of I(m,p) and the role of the weight
Location: Lemma 2.3, tex 365–369
Kind: clarification
Text: (From the BetaIntegral guide, not yet in staging.) I(m,p) converges only as the integral
of the difference: each of |v²-1|^p|v|^{(m-2)p} and |v|^{mp} diverges at infinity, and their
difference is O(|v|^{mp-2}), integrable because mp < 1. The inequality
I(m,p) ≤ 2^{-(m-2)p/2} I(2,p) uses that the first factor |v²-1|^p - |v|^{2p} is positive
exactly for |v| < 2^{-1/2} and that the weight |v|^{(m-2)p} increases in |v|. Suggested text:
"The first factor changes sign at |v| = 2^{-1/2}, while the weight |v|^{(m-2)p} increases in
|v|. Thus …".
```

```
NB-candidate: (N4) (1.2) is [BCOS, Lemma 3.3(a)], obtained from Lemma 3.1
Location: tex 113 (intro; outside §2, recorded because it fixes the citation of an input)
Kind: clarification
Text: The orthogonality relation (1.2) is [BCOS, Lemma 3.3(a)] (lem:orthogonality). Lemma 3.1
(lem:variational) is the first-variation lemma it is derived from, with r = z/(z-t), and in
the corrected form it carries the extra hypothesis |φ|^p r ∈ L¹. Proposed: "This was
established in [BCOS, Lemma 3.3] by a first variation argument ([BCOS, Lemma 3.1])". The same
locator fix applies to the docstring of CauchyTransform.OrthogonalityInput (group B).
```

## Sources (locator checks)

- Levin, *Lectures on Entire Functions*, table of contents (Lecture 17 "Zeros of functions of
  class C", Lecture 28 Bernstein's inequality): [AMS bookstore](https://bookstore.ams.org/MMONO/150),
  [AMS books](https://www.ams.org/books/mmono/150).
- Plancherel–Pólya, *Fonctions entières et intégrales de Fourier multiples*: Part II, Comment.
  Math. Helv. 10 (1937) 110–163 ([Springer DOI](https://doi.org/10.1007/BF01214286),
  [MathDoc](https://geodesic.mathdoc.fr/item/CMH_1937__10_138695)); Part I, vol. 9, 224–248
  ([MathDoc](https://geodesic.mathdoc.fr/item/CMH_1936__9_138682)).
- Boas, *Entire functions* (1954), Thm 11.1.2: not found online (unverified).
- [BCOS] numbering and the corrected statements: `04_RESEARCH/_workspace/pwpeval_revision_corr2.tex`
  (`lem:real` = Lemma 2.3, `lem:variational` = Lemma 3.1, `lem:zeros` = Lemma 3.2,
  `lem:orthogonality` = Lemma 3.3, `thm:zeroset` = Theorem 1.4; all theorem-like environments
  sharing the counter were counted).
- Paper numbering: `.aux` of a scratch build of `fixed/PW_extremals_unifiedv2_original.tex`.
