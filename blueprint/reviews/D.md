# Review of group D (Lemma 5.2 and §6): `PeriodicMap`, `CorrectionLimit`, `PhaseMap`

Independent reviewer. Scope: `PWExtremals/{PeriodicMap,CorrectionLimit,PhaseMap}.lean`, their
guides, the shared inputs `HerglotzRepresentationInput` and `SchwarzReflectionInput`
(`Inputs.lean`), and the interfaces `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`,
`LaplaceRepresentation` and `LogAxisGrowth` (`Interfaces.lean`). Step 1 below was done before
reading `blueprint/staging/D.md`.

Scratch work is in `/tmp/claude-1000/s/435926756752/scratchpad/reviewD/`:
`upsilon_check.py`, `direct_H.py`, `resonant.py`, `kcut.py` (mpmath), and the Lean probes
`Probe1.lean` to `Probe6.lean`, run with `lake env lean` from the project root.

"Compiled" below means: compiled in a scratch, non-`module` file importing `PWExtremals.PhaseMap`,
with `-DwarningAsError=true -Dweak.linter.mathlibStandardSet=true
-Dweak.linter.unusedVariables.analyzeTactics=true -DautoImplicit=false`. That is not a
`lake build` of the project file (the header linter and the module system were not exercised).

## Summary

**0 blockers, 0 majors, 12 minors.** Every `...Statement`, `...Input` and proved theorem in
scope is **true as written**. I found no junk-value trap, no false input and no vacuous
hypothesis set.

- **Inputs.** Both shared inputs are true classical theorems in exactly the stated form.
  - The Herglotz citation needs the edition. In Teschl's freely posted 1st edition
    (GSM 99, 2009), Thm. 3.20 is only the case `|F(z)| ≤ M/Im z`. The general form
    `a + bz + ∫(1/(t−z) − t/(1+t²)) dμ` is Thm. 3.20 of the 2nd edition (GSM 157, 2014),
    checked against the author's PDF.
  - Teschl assumes `F(ℍ) ⊆ ℍ`. The input's `Im F ≥ 0` adds only the real constants
    (`b = 0`, `μ = 0`).
- **Junk-value checks.**
  - `LaplaceRepresentation`: the Bochner integral is never junk. On `ℝ` the bound gives
    `‖B t‖ ≤ C_ε e^{(a+ε)|t|}` (any `δ ∈ (0, 2π)`), and `B` is continuous on `ℝ`, so
    `e^{-zξ}B(ξ)` is integrable on `(0, ∞)` for every `Re z > a`.
  - `PeriodicHReflectStatement` is stated for all `z ∈ ℂ`. It still holds at real `z`, where
    the integrals may be junk, because `integral_neg_eq_self` and `integral_conj` are
    unconditional.
  - `UpperGrowthStatement` has no `0 < p` and is still true for every `p`. The
    Phragmén–Lindelöf bound uses only the exponential type and `|φ| ≤ 1` on `ℝ`, never
    integrability. (`PW 0 = ∅`, and for `p < 0` `PW p` contains e.g. `cosh`.)
  - `phaseMap` uses `invFunOn`, but every statement takes `ρ` as a hypothesis or an
    existential, constrained by `IsPhaseMap` only on `Ω_p`. The statements read `ρ` only at
    points of `Ω_p`, using Lemma 6.3.
- **Non-vacuity at `p = 2`.** The hypothesis set of every conditional statement is satisfied
  by `φ = sinc(πz)`, `W` with `Ψ_2 = Υ_2`, `a = 1/2`, `ρ = id`, `τ_n = n`, `ω = 0`, `c = 0`
  and `B = 0`. I checked `Ψ_2 = Υ_2` directly: equal derivatives `π²/H_2`, and both are
  `log π + log z + o(1)` at `0`.
- **Numerics.**
  - **`κ_p = log(π²/(2^p ℓ_p))` is confirmed** for `p ∈ {0.2, 0.5, 1.3, 2, 3, 6}`.
    `|Υ_p(x+iy) − (κ_p + i(p−1)π/2 − ipπz)| / e^{−2πy}` stays between about 0.02 and 4.5,
    independent of `x` (I tested `x ∈ {0, 0.37, −2.6}`, `y ∈ {1, 2, 3}`). Without `κ_p` the
    error does not tend to 0.
  - `Im Υ_p(iy) = (p−1)π/2` and `Im Υ_p(1/2+iy) = −π/2` hold to `10⁻³⁰`.
  - The normalization, the ODE (6.1) and the quasi-periodicity hold to `10⁻³⁰`.
  - The periodization agrees with the defining integral of `periodicH` to about `10⁻⁵`, the
    truncation error.
  - The resonant identity `Im Υ_p((1−N)/2 + iη) = π/2` holds exactly for `2/p = N = 1…5`.
    It fails for `p = 0.7`, with deviation `≈ e^{−2πη}`.
- **Lemma names.** Every Mathlib lemma name cited in the three guides exists in v4.36
  (`Probe1.lean`). The signatures of the key ones (`PhragmenLindelof.right_half_plane_of_bounded_on_real`,
  `cot_series_rep`, `Complex.differentiableOn_update_limUnder_of_isLittleO`,
  `integral_Ioi_mul_deriv_eq_deriv_mul`, `Complex.norm_log_one_add_le`) fit the steps that
  use them.
- **Interfaces.**
  - `CorrectionLimit` and `LogAxisGrowth` match their use in
    `Monotonicity.bridgeLimit_of_regularizedIdentity`.
  - `LaplaceRepresentation` is exactly `IsLaplaceKernel` of `Amplitudes`.
  - `PhaseContinuationStatement` supplies every hypothesis of
    `ZeroExpansion.{LaplaceExpansion,LaplaceRadius,PhaseNotAnalytic}Statement`.
  - `PhaseDomainThreeHalvesStatement` supplies `hiy` of `Positivity.phaseStrip` (`p > 2`).

The 12 minors are:
- three citation, docstring or style fixes (Herglotz edition, the `ThreeHalves` docstring,
  `eqOn` restating `Basic`);
- three redundancies or simplifications, with compiled replacement code (`PhaseRealOnRay`,
  `LaplaceEntire`, `UpperGrowthStatement` vs `ExpTypeBoundInput`);
- one plan gap (the existence of `a_p` is missing from the planned signatures);
- five errors in the guides (`PeriodicMap.md` P3.4, P17 and line numbers; the monotonicity
  remark in `CorrectionLimit.md`; `PhaseMap.md` §6 item 9).

The NB verdicts are 14 CONFIRMED (D5 with one sub-claim that should be dropped, D12
reclassified) and 1 REFUTED (D8: its reason and its correction are wrong, see below), 0
UNCLEAR.

## Shared inputs and interfaces

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `HerglotzRepresentationInput` | OK (citation ISSUE) | minor | True. The kernel `1/(t−z) − t/(1+t²) = (1+tz)/((t−z)(1+t²))` is `O_z(1/(1+t²))`, so it is μ-integrable, and `a = Re F(i)` is real. The citation is correct only for Teschl's 2nd ed. (GSM 157, 2014), §3.4, Thm. 3.20 (requires `F : ℂ₊ → ℂ₊`). In the 1st ed. (GSM 99, 2009), Thm. 3.20 is the bounded case `\|F\| ≤ M/Im z` (the Borel transform of a finite measure). |
| `SchwarzReflectionInput` | OK | — | True. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 4, §6.5 (stated there for a symmetric region, i.e. connected, and only `Im f` continuous; the Lean form is weaker in both respects, and connectedness is irrelevant because the claim is local). It covers both reflections of §6.2 (across `(a, ∞)` with `U = {Re z > 0, \|z\| > a}`, and across `iℝ` through `g(w) = i R(−iw)`). |
| `PeriodicImage` | OK | — | Matches tex 977. |
| `CorrectionLimit` | OK | — | Lemma 5.2 verbatim. |
| `LogAxisGrowth` | OK | — | `log\|φ(iy)\|/y → π`; well-defined since `φ ≠ 0` on `ℍ` under `IsLogBranch`. |
| `IsPhaseMap` | OK | — | Constrains `ρ` only on `Ω`; correct, and used existentially. |
| `LaplaceRepresentation` | OK | — | Faithful to Lemma 6.5 with a free exponent `a` (any `a ≥ a_p` works) and the reality condition used in Lemma 7.1 ("since both `B` and `B₁` are real", tex 1099). `\|ξ\|` is replaced by `\|Re ξ\|`, which is equivalent on closed substrips. Integrability is automatic, so there is no junk. It implies `PhaseRealOnRay ρ a` (compiled proof below). |

## `PeriodicMap`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `logSinPi` | OK | — | `exp = (i/2)(e^{−iπz} − e^{iπz}) = sin πz`. On `(n, n+1)` (from `ℍ`) `Im logSinPi = −πn`, so this is the branch of (6.4) and tex 975. At `1/2 + iy` it equals `log cosh πy`. |
| `periodicUpsilon` | OK | — | (6.2) with the branch above and the principal `log H_p` (`H_p ∈ ℍ`). |
| `upsilonConst` | OK | — | `κ_p` numerically confirmed (6 exponents); `κ_2 = −log 2`. |
| `ellP_pos` | OK | — | Proved. |
| `PeriodizationStatement` | OK | — | True (Mittag-Leffler, plus `∫₀¹ sin^p(πt) cot(πt) dt = 0`); numerically confirmed. |
| `PeriodicHDifferentiableStatement` | OK | — | True. |
| `PeriodicHImPosStatement` | OK | — | True. |
| `PeriodicHPeriodicStatement` | OK | — | True; `∫ f/(x(x+1)) = 0` by telescoping, or from the periodization. |
| `PeriodicHReflectStatement` | OK | — | True for all `z ∈ ℂ` and all `p`, junk included (substitution and conjugation are pointwise identities of integrands). |
| `PeriodicODEStatement` | OK | — | Algebra rechecked (the identity `cos t cot(t−s) = cot s sin t cot(t−s) − cos(t−s)/sin s`); residual `10⁻³⁰`; `p = 2` exact. |
| `PeriodicHAsymptoticStatement` | OK | — | True (`cot w − i = 2iQ/(1−Q)`). |
| `LogSinPiStatement` | OK | — | True. |
| `logSinPi_add_one` | OK | — | Proved. |
| `IsPeriodicPrimitive.eqOn` | OK (style ISSUE) | minor | Correct, but it re-derives `IsOpen`/`Convex` of `ℍ` instead of using `isOpen_upperHalfPlane` and `isPreconnected_upperHalfPlane` from `Basic` (CONVENTIONS, canonical homes). Replacement R2 compiles. |
| `UpsilonExistsStatement` | OK | — | True; normalization exact. |
| `UpsilonEqOnStatement` | OK | — | True. |
| `PeriodicPowerIdentityStatement` | OK | — | (6.3). True. |
| `UpsilonInjOnStatement` | OK | — | True; `Univalence.IsPeriodicPrimitive.injOn` applies, and the import is acyclic (`Univalence` imports only `Interfaces`). |
| `UpsilonQuasiPeriodicStatement` | OK | — | True. |
| `UpsilonImHalfLineStatement` | OK | — | True (exact numerically). |
| `UpsilonImAxisStatement` | OK | — | (8.1). True (exact numerically). |
| `UpsilonMonotoneStatement` | OK | — | True (`Im(pℓ_p/H_p) < 0`). |
| `UpsilonAsymptoticStatement` | OK | — | True, uniformly in `Re z` (numerically independent of `x`). |
| `PeriodicBoundaryArcStatement` | OK | — | True. Endpoint values rechecked: for `p > 1`, `H_p(n) = 0` and `H_p'(n) = pℓ_p/(p−1) > 0`, so `θ → 0, π`. For `p < 1`, `H_p ≈ C(z−n)^p`, and the reflection gives `arg C = π/2(1−p)`. `θ` is pinned down by the imaginary part, so the `Real.log` junk for `sin θ ≤ 0` cannot occur. Optional: write the limit as `arcPoint p n (θ x)` (`ImageDomain`; same value). |
| `PeriodicBoundaryFrontierStatement` | OK | — | True. The arc point is in `S_n^+`, and not in `S_{n+k}^+` because `sin θ − sin(θ − kpπ) = 2 cos(θ − kpπ/2) sin(kpπ/2) > 0` in the arc range. |
| `PeriodicMapsToStatement` | OK | — | True (gap of the source, D3); the P18 argument is sound (a connected set missing `∂Σ_p` that meets `Σ_p` lies in `Σ_p`). |
| `PeriodicImageStatement` | OK | — | True. The plan needs `IsSimplyConnected (periodicDomain p)`, which group C has not stated yet (acknowledged in the guide). |

Guide issues (`PeriodicMap.md`):
- **minor:** P3.4 bounds the integrand by `sin^{p−1}(πt)|cos πt| ≤ (2 min(t, 1−t))^{p−1}`, which is
  false for `p > 1`. Use `max(1, (2 min(t,1−t))^{p−1})`.
- **minor:** P17 checks only `S_{n±1}^+`. For small `p`, further pockets reach the same heights.
  The general `k` follows from the identity in the table.
- **minor:** §6 item 5 says tex 968 for `\im H_px+i0)`; it is tex 967. Item 1 / D12 cite
  tex 929 for the `H_p` display; the display is tex 927–930 (the formula is on 928).

## `CorrectionLimit`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `UpperGrowthStatement` | OK (simplification) | minor | True for every `p`, since Phragmén–Lindelöf needs only the type and `\|φ\| ≤ 1` on `ℝ`. The C4 proof never uses `L^p`, so the statement can be generalized to `HasExpTypeLE f π` and `\|f\| ≤ e^{π\|Im z\|}`, which is exactly Group F's `ExpTypeBoundInput` (`MassDerivative`). That input is then provable from `PhragmenLindelof.right_half_plane_of_bounded_on_real` and should not be an input (R8). |
| `ImaginaryAxisLogStatement` | OK | — | True; the C3–C8 chain was rechecked. `\|k(t,iy)\|/y ≤ 2/(1+t²)` for `y ≥ 1`. `b = 0` follows from the scaling competitor `φ(πz/σ)` and the reflection `φ(z̄) = conj φ(z)`. `L(iy)/y = π − F(iy)/(iy)` and `L' = −i(π − F')`. `p = 2` holds by hand. |
| `CorrectionLimitComplexStatement` | OK | — | True. The ODE at `iy` gives `pGψ = G' − 2G/(iy) + 𝓜`; `G'(iy) → 0` and `G(iy)/(iy) → 0` by DCT, and `ψ → −iπ`. For `p = 2`, `G_2(iy) → i/(2π)`. |
| `CorrectionLimitStatement` | OK | — | Imaginary part of the above. |

Guide issue (`CorrectionLimit.md`, C2 and §6 item 2):
- **minor:** "`Im G(iy)` is **not** monotone in general, since the kernel `x²y/(x²+y²)` is not
  monotone in `y`" is a non sequitur, and it is false at `p = 2`, where
  `Im G_2(iy) = (1 − e^{−2πy})/(2π)` is increasing. For `w ≍ 1/t²` the leading part of
  `(d/dy) Im G(iy) = ∫ t²w(t²−y²)/(t²+y²)²` cancels exactly, so the sign is delicate.
- **Fix:** replace the remark by "monotonicity of `Im G_p(iy)` is neither evident nor needed".

## `PhaseMap`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `phaseDomain` | OK | — | Corrected `Ω_p` (`Σ_p`, D1). |
| `phaseMap` | OK | — | `invFunOn` junk outside `Ω_p` never matters (see the summary). |
| `isPhaseMap_phaseMap` | OK | — | Proved. |
| `PhaseDomainThreeHalvesStatement` | OK (docstring ISSUE) | minor | True: `Im Ψ ≤ π/2` on `Re z ≥ 0`, and `S_n^+` with `n<0` needs `v > π(p\|n\|−1) ≥ π/2`, with strict inequality, so the axis is fine at `p = 3/2`. The docstring says "the closed first quadrant (minus `0`)", but the set `{0 ≤ re, 0 < im}` excludes the positive real axis. |
| `PhaseDomainQuadrantStatement` | OK | — | True (modulo boundary correspondence, as the guide says). I rechecked the Q4 argument: `d\|γ\|²/dt = −(2/𝓜)(x Im G − y Re G) < 0` with `y Re G = x Im G − y\|z\|²∫t w/\|t−z\|²`. `L` is relatively clopen in `X`. `S_{−m}^+ ∩ {v < −π/2} ⊂ S_0^+`. The hypothesis on `a` determines `a = a_p` uniquely (only `n = 0`, `θ = π/2` reaches the tip). |
| `PhaseDistortionStatement` | OK | — | True. Note that `Im Ψ(iy) ≡ π/2` already forces `G(iy) ∈ iℝ`, so `(d/dy) Re Ψ(iy) = 𝓜/Im G(iy) → pπ`. `η → ∞` follows from periodicity and monotonicity of `Re Υ`. |
| `PhaseRealBoundaryStatement` | OK | — | True, including the zeros: the limit is a corner for `p < 1`, the end of a cusp for `p = 1`, and the end of a channel for `p > 1`. No pocket `S_m^+`, `m < 0`, of `Σ_p` enters the channel between `S_{n−1}^+` and `S_n^+`, which has `v < 0`. The proof needs Carathéodory-type continuity (acknowledged). |
| `phaseCorrectionK`, `phaseCosineTransform`, `oddBorel` | OK | — | `K` matches `(1/π)∫_{\|t\|>a} ω/(z−it)` for even `ω`. The cosine transform is even and conj-symmetric even where the integral is junk (identical integrands, `integral_conj`). |
| `PhaseSplitting` | OK | — | Satisfiable (`p = 2`). `ω` stays bounded as `t → a⁺` because `ia ∈ Ω_p` (`Re Ψ(ia) > 0`). |
| `PhaseSplittingStatement` | OK | — | True. I rechecked `Re K(x+iy) → ω(y)` for `\|y\| > a` and `→ 0` for `\|y\| < a`; the odd Laurent series (`d₀ = 0` from `Re R = 0` on `iℝ`); and Q6(f) (`\|d_n\| r^n ≤ C_n(r+1)` from `Im R ≥ −Im z − C` and `\|sin nθ\| ≤ n sin θ`). |
| `LaplaceCosineStatement` / `laplaceCosineStatement` | OK | — | Proved. |
| `BorelLaplaceStatement` | OK | — | True. |
| `OddLaurentStatement` | OK | — | True (Cauchy estimates; parities from the two reflections; `R(1/0) = R(0)` junk harmless in the removable-singularity step). |
| `OddBorelStatement` | OK | — | True (`\|c_k\| ≤ M r^{2k+1}`; Fubini needs `Re z > a`, as stated). |
| `CosineTransformStatement` | OK | — | True (`δ < 0` vacuous). |
| `LaplaceFromSplittingStatement` | OK | — | True with `B = phaseCosineTransform a ω + oddBorel c`. |
| `LaplaceRepresentationStatement` | OK | — | True; the existential `a` is weaker than `a = a_p`, which suffices downstream. |
| `PhaseRealOnRay` | OK (redundant) | minor | Implied by `LaplaceRepresentation p a ρ` (real kernel). R3 adds the compiled lemma. Keeping it in `PhaseContinuationStatement` is harmless. |
| `PhaseInterpolation` | OK | — | — |
| `PhaseContinuationStatement` | OK | — | True; matches `ZeroExpansion`'s hypotheses. |
| `PhaseAxisResonantStatement` | OK | — | True; the identity `Im Υ((1−N)/2 + iη) = π/2` was checked for `N = 1…5`. |
| `LaplaceEntire` | OK (simplification) | minor | Lacks `B(conj ξ) = conj B(ξ)`. Because of this, `LaplaceRepresentationResonantStatement` returns two unrelated kernels, and group E must reconcile them through a planned Laplace-injectivity lemma (`FourierContinuation.md`, `laplace_eq_zero`). With the conj condition, `LaplaceEntire → LaplaceRepresentation` holds with the same `B` (compiled, R5). |
| `LaplaceRepresentationResonantStatement` | OK | — | True. |

Guide issue (`PhaseMap.md` §5, planned signatures):
- **minor (plan gap):** `phaseSplitting` and `laplaceRepresentation` take only `hS`, `hQ`
  and `hB`. Neither `LaplaceRepresentationStatement` nor `PhaseContinuationStatement` can be
  proved without the existence of `a_p`. The guide's prose notes this ("together with the
  existence of `a_p`"), but the signatures omit it. Add `TipPreimageStatement` (R6). It follows
  from group C's `BoundaryArcStatement` with `n = 0`, `θ = π/2`, since `arcPoint p 0 (π/2) = −iπ/2`.
- **Also missing from the plan:** the boundary-limit lemma for the Poisson integral on a line
  (Q6(d)) and the Laurent/Fourier coefficient machinery (Q6(f)). Both are listed in §3 as
  "missing theory", so they are only to be noted.

Guide issue (`PhaseMap.md` §6 item 9, "`R ≡ 0` when `p ≥ 3/2`"):
- **minor (guide error).** Read literally, with the cutoff `|t| > a_p`, the claim is false
  for `p ≥ 3/2`, `p ≠ 2`. If `R ≡ 0`, then `Re ϱ_p(iy) = 1/2 − 1/p` on `(0, a_p)`, because
  `Re K(0⁺ + iy) = 0` there. But `ϱ_p(iy) → 0` as `y → 0⁺`.
- The guide's second reason ("even with cut-off `0`, `K` has a logarithmic singularity at `0`
  when `ω(0) ≠ 0`") is wrong.
  - Since `ϱ_p(iy) → 0` (near `0`, `Υ_p ≈ (p−1) log z`), the even extension of `ω` is
    continuous at `0`, with `ω(0) = 1/p − 1/2`. It is also Hölder there:
    `ω(t) − ω(0) = Re ϱ_p(it) = O(t^{1/(p−1)})`.
  - A Cauchy integral has logarithmic singularities only where its density jumps, which here
    is at `±i a_p`. The toy check `kcut.py` (`ω = 0.3 + |t|^{1/2}e^{−|t|}`) shows `K₀` bounded
    near `0` and `K_a` growing like `(ω(a)/π) log(1/|z − ia|)`.
- **Correct reading.** For `p ≥ 3/2` the quadrant minus `0` lies in `Ω_p`, so one may take the
  cutoff `0`. Then `R₀ = ϱ_p − z − 1/2 + 1/p − K₀` behaves as follows:
  - it is real on `(0, ∞)`, purely imaginary on `iℝ∖{0}` and bounded near `0`;
  - after the two reflections it is holomorphic on `ℂ∖{0}` with a removable singularity at `0`;
  - it is `o(|z|)` at `∞` (`K₀ − K = O(1/|z|)`).

  Hence `R₀` is constant, hence `0`, and `ϱ_p = z + 1/2 − 1/p + (1/π)∫_ℝ ω(t)/(z − it) dt` for
  `Re z > 0`. This is consistent at `0`: `K₀(0⁺) = ω(0)` gives `ϱ_p(0) = 0`.
- **Fix:** see R13.

## Required changes

**R1** (`Inputs.lean`, docstring of `HerglotzRepresentationInput`; also `STATUS.md` line 119).
Replace the citation by:
```
[Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, AMS 2014, §3.4,
Thm. 3.20] (in the 1st ed., GSM 99, Thm. 3.20 is only the case `|F z| ≤ M / Im z`). Teschl
assumes `F(ℍ) ⊆ ℍ`; if `Im F` vanishes somewhere, `F` is a real constant (take `b = 0`, `μ = 0`).
```

**R2** (`PeriodicMap.lean`, proof of `IsPeriodicPrimitive.eqOn`; compiled in `Probe4.lean`):
```lean
  have hmem : (1 / 2 + I : ℂ) ∈ upperHalfPlane := by
    change 0 < (1 / 2 + I : ℂ).im
    simp
  refine isOpen_upperHalfPlane.eqOn_of_deriv_eq isPreconnected_upperHalfPlane
    (fun z hz ↦ (h₁.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (h₂.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) hmem ?_
  · rw [(h₁.hasDerivAt z hz).deriv, (h₂.hasDerivAt z hz).deriv]
  · rw [h₁.normalization, h₂.normalization]
```

**R3** (`PhaseMap.lean`, after `PhaseRealOnRay`; compiled in `Probe4.lean`):
```lean
/-- A Laplace representation with a real kernel forces `ϱ` to be real on `(a, ∞)`. -/
theorem LaplaceRepresentation.phaseRealOnRay {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) : PhaseRealOnRay ρ a := by
  obtain ⟨B, -, -, hconj, -, hρ⟩ := h
  intro x hx
  have hx' : a < (x : ℂ).re := by simpa using hx
  rw [hρ x hx']
  have hreal : ∀ ξ : ℝ, starRingEnd ℂ (Complex.exp (-(x : ℂ) * ξ) * B ξ) =
      Complex.exp (-(x : ℂ) * ξ) * B ξ := by
    intro ξ
    rw [map_mul, ← hconj, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hint : starRingEnd ℂ (∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ) =
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ := by
    rw [← integral_conj]
    simp_rw [hreal]
  have him := Complex.conj_eq_iff_im.mp hint
  rw [add_im, him]
  simp
```

**R4** (`PhaseMap.lean`, docstring of `PhaseDomainThreeHalvesStatement`). Replace "the closed
first quadrant (minus `0`)" by "the first quadrant together with the positive imaginary axis,
`{Re z ≥ 0, Im z > 0}`".

**R5** (`PhaseMap.lean`, optional simplification; compiled in `Probe5.lean`). Add
`(∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ)) ∧` after the evenness clause of
`LaplaceEntire`, and add:
```lean
/-- An entire Laplace density gives the interface `LaplaceRepresentation`, with the same
kernel. -/
theorem LaplaceEntire.laplaceRepresentation {p a : ℝ} {ρ : ℂ → ℂ} (ha : 0 ≤ a)
    (h : LaplaceEntire p a ρ) : LaplaceRepresentation p a ρ := by
  obtain ⟨B, hd, hev, hconj, hb, hρ⟩ := h
  refine ⟨B, hd.differentiableOn, hev, hconj, fun ε hε δ _ _ ↦ ?_, hρ⟩
  obtain ⟨C, hC⟩ := hb ε hε
  refine ⟨max C 0 * Real.exp ((a + ε) * δ), fun ξ hξ ↦ ?_⟩
  have hn : ‖ξ‖ ≤ |ξ.re| + δ := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
  have _hae : 0 ≤ a + ε := by linarith
  calc ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖) := hC ξ
    _ ≤ max C 0 * Real.exp ((a + ε) * (|ξ.re| + δ)) := by
        gcongr
        · exact le_max_left _ _
    _ = max C 0 * Real.exp ((a + ε) * δ) * Real.exp ((a + ε) * |ξ.re|) := by
        rw [mul_add, Real.exp_add]; ring
```
Then `LaplaceRepresentationResonantStatement` can conclude `LaplaceEntire p a ρ` alone, and
`FourierContinuation` no longer needs `laplace_eq_zero` for the integer case.

**R6** (`PhaseMap.lean`, new local statement; compiled in `Probe6.lean`). Add it to the
hypotheses of the planned `laplaceRepresentation`, `PhaseContinuationStatement` and
resonant theorems in `PhaseMap.md` §5:
```lean
/-- Existence of `a_p`: the boundary point of `(0, τ_1)` where `θ_p = π/2`, i.e.
`Ψ_p(a_p + i0) = -iπ/2` (from Lemma 3.5 / Group C's `BoundaryArcStatement` with `n = 0`,
`θ = π/2`). -/
def TipPreimageStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ∃ a : ℝ, 0 < a ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I)))
```

**R7** (`CorrectionLimit.md`, C2 and §6 item 2; staging D5). Replace "Note that `Im G(iy)` is
**not** monotone in general, since the kernel `x²y/(x²+y²)` is not monotone in `y`" by
"Monotonicity of `Im G(iy)` is neither evident nor needed (at `p = 2` it is increasing)".

**R8** (cross-group, optional, `CorrectionLimit.lean` and `MassDerivative.lean`). Generalize:
```lean
def UpperGrowthStatement : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → (∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) →
    ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)
```
This is verbatim `ExpTypeBoundInput`. Prove it once (C4 applied to `f(±iu)e^{−(π+ε)u}`), and
turn Group F's input into a theorem.

**R9** (`PeriodicMap.md` P3.4). Bound by `max(1, (2 min(t, 1−t))^{p−1})`.

**R10** (`PeriodicMap.md` P17). Treat `S_{n+k}^+` for every `k ≠ 0` with
`sin θ − sin(θ − kpπ) = 2 cos(θ − kpπ/2) sin(kpπ/2) > 0`.

**R11** (line numbers). In `PeriodicMap.md` §6 item 5 and staging D14, tex 968 should be
tex 967. In D12, tex 929 should be tex 927–930.

**R12** (group C, acknowledged in the guide). Add `isSimplyConnected_periodicDomain`, needed by
`PeriodicImageStatement`.

**R13** (`PhaseMap.md` §6 item 9, and staging D8). Replace the item by:
"Clarification (tex 1012). As written (`K` cut off at `|t| > a_p`), `R ≡ 0` fails for
`p ≥ 3/2`, `p ≠ 2`. The intended statement holds with cutoff `0`, which is allowed for
`p ≥ 3/2` because the whole quadrant lies in `Ω_p`. The even extension of `ω` is then
continuous and Hölder at `0` (`ϱ_p(iy) → 0`), so `K₀` is bounded near `0`. `R₀` is then entire,
`o(|z|)`, real on `ℝ` and imaginary on `iℝ`, hence `0`. Suggested text: 'when `p ≥ 3/2` we may
take `a_p = 0` in the definition of `ω` and `K`, and then `R ≡ 0`'. Not used later."
(The scaffold is unaffected: no Lean statement asserts `R ≡ 0`.)

## Verdicts on `blueprint/staging/D.md`

- **D1 CONFIRMED.** Theorem 3.6 gives `Ψ_p(ℍ) = Δ_p`, so `{z ∈ ℍ : Ψ_p(z) ∈ Δ_p} = ℍ`. The
  intended set is `Ψ_p⁻¹(Σ_p)` (tex 982), which is what `phaseDomain` encodes. Same as E10.
- **D2 CONFIRMED.**
  - I recomputed `Υ_p` from the Fourier series of `|sin πt|^p`
    (`f̂(k) = (−1)^k Γ(p+1)/(2^p Γ(p/2+k+1) Γ(p/2−k+1))`) and cross-checked it with the
    periodization and the defining integral.
  - The error `|Υ_p − (κ_p + i(p−1)π/2 − ipπz)|` behaves like `c_p e^{−2πy}` uniformly in `x`
    for `p ∈ {0.2, 0.5, 1.3, 2, 3, 6}`, and the constant term matches
    `κ_p = log(π²/(2^p ℓ_p))` to 10 digits.
  - Since `κ_p` is real, it shifts only `Re`. In Lemma 6.4 it shifts `η = Im ϱ_p(iy)` by
    `O(1)`, so `η = y + o(y)` and the `Re` estimate are unaffected.
- **D3 CONFIRMED.**
  - Tex 666 asserts "the preceding discussion shows that `Ψ_p` maps `ℍ` into `Δ_p`". That
    discussion (tex 539–560) only identifies the images of the boundary intervals.
  - §6.1 transfers this "completely analogously" to `Υ_p`.
  - Lemma 3.7 needs `F(ℍ) ⊆ D`; boundary data alone do not give it.
  - The proposed fix (P18) is sound: `Υ(ℍ)` is connected, misses `∂Σ_p` by injectivity plus
    the local continuation at arc points, and contains `Υ(1/2 + iy)` with `Re → +∞`.
- **D4 CONFIRMED.**
  - "`c > 0` ⇒ type `< π`" needs the lower half-plane bound, which comes from
    `φ_p(z̄) = conj φ_p(z)` (or evenness). The NB's `|φ_p(z)| ≤ e^{(π−c)|Im z|}` presupposes
    this; it should be said.
  - `c < π`: otherwise `φ_p` would be bounded, hence constant. So `φ_p(πz/(π−c))` is
    admissible, with mass `(1 − c/π)𝓜_p < 𝓜_p`.
- **D5 CONFIRMED, with one sub-claim to drop.**
  - Sign: `(d/dy) G(iy) = iG'(iy)` gives `(d/dy) Im G(iy) = Re G'(iy)`, so tex 800 has the
    wrong sign.
  - The DCT bounds are right: `|G'(iy)| ≤ ∫ x²w/(x²+y²)` and `|G(iy)/(iy)| ≤ ∫|x|w/√(x²+y²)`.
  - The closing claim "`Im G(iy)` is not monotone" is unsupported, and false at `p = 2` (see
    R7). Replace it by "monotonicity is neither evident nor needed".
- **D6 CONFIRMED.**
  - The replacement argument works. `Im R ≥ −Im z − sup|Im K|` on `{Im z > 0, |z| ≥ b > a}`,
    and `Im R(−z̄) = Im R(z)`.
  - Fourier coefficients of `Im R(re^{iθ}) + r sin θ + C ≥ 0` against `sin nθ`, with
    `|sin nθ| ≤ n sin θ`, give `|d_n r^n − d_{−n} r^{−n}| ≤ C_n (r + 1)`, hence `d_n = 0` for
    `n ≥ 2`. Lemma 6.4 gives `d_1 = 0`.
  - "Hurwitz" should be "Herglotz".
- **D7 CONFIRMED.** `R` is a Laurent series at `∞` (holomorphic in `|z| > a_p`, not entire).
  What is entire of type `≤ a_p` is `Σ c_k ξ^{2k}/(2k)!`, because
  `limsup |c_k|^{1/(2k+1)} ≤ a_p`.
- **D8 REFUTED as an entry: its reason and its correction are wrong, although the literal
  claim does fail.**
  - Literal reading (cutoff `a_p`): `R ≡ 0` would give `ϱ_p = z + 1/2 − 1/p + K` on the open
    quadrant (identity theorem; for `p ≥ 3/2` the quadrant lies in `Ω_p`).
  - Then `Re K(0⁺ + iy) = 0` for `0 < y < a_p` forces `Re ϱ_p(iy) = 1/2 − 1/p` there.
  - But `ϱ_p(iy) → 0` as `y → 0⁺`: `Ψ_p(iy) → ∞` in the channel of the integer `0`, where
    `Υ_p ≈ (p−1) log z`. So the literal claim fails for `p ≠ 2`.
  - The NB's reason ("log singularity at `0`" with cutoff `0`) is false. The even extension of
    `ω` is continuous and Hölder at `0`; log singularities sit only at the jumps `±i a_p`
    (toy check `kcut.py`).
  - With cutoff `0` the claim is true: `R₀` is entire, `o(|z|)`, real on `ℝ` and imaginary on
    `iℝ`, hence `0`.
  - So the right entry is a **clarification** ("for `p ≥ 3/2` take `a_p = 0` in `ω` and `K`;
    then `R ≡ 0`"), not "delete". See R13 and the replacement NB below.
  - "`K ≡ 0` when `2/p ∈ ℤ`" is true (new NB below).
- **D9 CONFIRMED.** With `ω = Re ϱ_p(it) − 1/2 + 1/p` and `Re K(0⁺ + iy) = ω(y)`, the function
  with vanishing real part on `iℝ` is `ϱ_p − z − 1/2 + 1/p − K`. The paragraph on tex 1010
  (just before the display (6.5) on tex 1011; the NB cites 1011) has the opposite signs on
  `1/2 − 1/p` and omits `−z`.
- **D10 CONFIRMED.** Three claims are asserted without argument: reality and continuity of
  `ϱ_p` up to `(a_p, ∞)` (tex 993), `ϱ_p(τ_n) = n`, and `γ(t) → a_p` (tex 987–992). They need
  boundary correspondence at arcs, corners, channels or cusps, depending on `p`.
- **D11 CONFIRMED.** `Re Υ_p` is 1-periodic in `x` and increasing in `y`, so it is bounded on
  `{0 < Im ≤ η₀}`. Since `Re Υ_p(ϱ_p(iy)) = Re Ψ_p(iy) → ∞`, we get `η → ∞`.
- **D12 CONFIRMED, but as a clarification, not an error.** `∫|sin πx|^p/(x−z)` is not
  absolutely convergent, but its symmetric limit `lim_R ∫_{−R}^{R}` exists. It equals the
  absolutely convergent form, because `∫_{−R}^{R} |sin πx|^p/x = 0`. The line is tex 928,
  not 929.
- **D13 CONFIRMED and already applied.** The interface `LaplaceRepresentation` carries
  `B(conj ξ) = conj B(ξ)`. It is true: `B_K` and `oddBorel c` are real on `ℝ`.
- **D14 CONFIRMED.** Each typo was checked against the original tex.
  - The missing `1/𝓜_p` (tex 987, since `(d/dt) Ψ_p⁻¹(it) = iG_p/𝓜_p`) and `z(iπ/2)` should
    be `z(π/2)` (tex 988).
  - The missing `π` (tex 999).
  - `ω(t)` is written with `iy` (tex 1008).
  - `ℍ` should be the right half-plane (tex 1010).
  - The Laurent expansion is "about `0`" instead of "about `∞`" (tex 1016).
  - The missing `2/π` (tex 1024–1027).
  - Corrections: the `\im H_px+i0)` typo is on tex 967, not 968; add the stray parenthesis
    `(i(y+o(|y|))` in tex 998 to the list.
- **D15 CONFIRMED.** Tex 790 has `|\varphi_p(x)|^2`. Tex 815 cites `\eqref{e:lem:correction}`,
  a lemma label, where `\eqref{e:eq:regularized}` is meant.
- **Shared proposals: all CONFIRMED and already applied.**
  - The `LaplaceRepresentation` conj clause.
  - The existential `ρ` (`∀ ρ, IsPhaseMap → LaplaceRepresentation` is false: take
    `ρ = invFunOn` with junk off `ℍ`).
  - The `CONVENTIONS` `p = 2` line, `G_2 = H_2/π²`.
  - The README numbering (Theorem 3.6 / Lemma 3.7).
  - Shared inputs in `Inputs.lean`.
  - No duplicate declarations remain (grep finds none of `mem_periodicDomain_of_zero_lt_re`,
    `SurjectivityFromBoundaryStatement`, `CauchyGODEStatement`,
    `PeriodicVerticalLinesStatement`, `PeriodicLogIdentityStatement`,
    `NevanlinnaRepresentationInput`).
  - `PeriodicMap` may import `Univalence`: yes, the graph stays acyclic.

Counts: 14 CONFIRMED (D5 with a sub-claim to drop, D12 reclassified as a clarification),
1 REFUTED (D8, replacement entry below), 0 UNCLEAR.

## New NB candidates

```
NB-candidate: "R ≡ 0 when p ≥ 3/2" holds only with cutoff 0 (replaces D8)
Location: §6.2, after (6.5), tex 1012
Kind: clarification
Text: With K cut off at |t| > a_p as written, R ≡ 0 fails for p ≥ 3/2, p ≠ 2: it would force
Re ϱ_p(iy) = 1/2 − 1/p on (0, a_p), whereas ϱ_p(iy) → 0 as y → 0⁺. For p ≥ 3/2 the whole
quadrant lies in Ω_p, so take the cutoff 0. The even extension of ω is continuous and Hölder
at 0 (ω(0) = 1/p − 1/2), so K is bounded near 0. R is then entire, o(|z|), real on ℝ and
imaginary on iℝ, hence R ≡ 0. Replace by: "when p ≥ 3/2 we may take a_p = 0 in the definition
of ω and K, and then R ≡ 0".
```

```
NB-candidate: Lemma 6.4 uses (4.4) and evenness without saying so
Location: proof of Lemma 6.4, tex 1002–1003
Kind: clarification
Text: "Ψ_p(iy) = iπ/2 + pπy + o(y), where o(y) is real" needs Im Ψ_p(iy) = π/2 exactly, i.e.
(4.4) (which rests on the evenness of φ_p), and then Re Ψ_p(iy)/y → pπ from Lemma 5.2 via
(d/dy) Re Ψ_p(iy) = 𝓜_p / Im G_p(iy). Add "by (4.4) and Lemma 5.2".
```

```
NB-candidate: K ≡ 0 for 2/p ∈ ℤ deserves its proof, which uses (8.1) before §8
Location: §6.2, tex 1012 (used for Theorem 1.3, tex 1160)
Kind: clarification
Text: If 2/p = N then 1/2 − 1/p = (1−N)/2, and by Im Υ_p(iy) = (p−1)π/2, Im Υ_p(1/2+iy) = −π/2
and Υ_p(z+1) = Υ_p(z) − ipπ, Υ_p maps the line Re z = (1−N)/2 into Im w = π/2. Since
x ↦ Im Υ_p(x+iy) is strictly decreasing and Im Ψ_p(iy) = π/2, Re ϱ_p(iy) = 1/2 − 1/p,
so ω ≡ 0 and K ≡ 0. State (8.1) and Im Υ_p(1/2+iy) = −π/2 in §6.1, where they are proved
(they are only displayed in §8).
```

```
NB-candidate: definition of a_p
Location: Lemma 6.3, tex 983–984
Kind: clarification
Text: Ψ_p is defined on ℍ only; "Ψ_p(a_p) = −iπ/2" means the boundary value (Lemma 3.4).
a_p is the unique point of (0, τ_1) with θ_p(a_p) = π/2 (θ_p increases from 0 to
π/2(1+min(1,p)) there, and no other boundary arc reaches the tip of S_0^+).
```

```
NB-candidate: wrong lemma cited for analytic continuation of H_p (and G_p)
Location: proof of Lemma 6.2, tex 967 (same in Lemma 3.4, tex 531)
Kind: error
Text: Lemma 3.2 (e:cf:local) is the local behaviour of G_p at a zero of φ_p; it does not give
continuation across intervals. Cite the standard continuation of a Cauchy integral with
real-analytic density across an interval (contour deformation) instead.
```

```
NB-candidate: ExpTypeBoundInput is provable in Mathlib
Location: formalization, MassDerivative.ExpTypeBoundInput / CorrectionLimit.UpperGrowthStatement
Kind: simplification
Text: The Phragmén–Lindelöf bound |f(z)| ≤ e^{π|Im z|} for f of exponential type ≤ π with
|f| ≤ 1 on ℝ follows from PhragmenLindelof.right_half_plane_of_bounded_on_real applied to
f(±iu)e^{−(π+ε)u}. Generalize UpperGrowthStatement to this form (it is then verbatim
ExpTypeBoundInput), prove it once, and remove the input.
```
