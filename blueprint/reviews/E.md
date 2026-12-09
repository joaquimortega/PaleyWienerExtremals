# Review of group E: `Amplitudes`, `FourierContinuation`, `Positivity`

Reviewer: independent agent (did not write the material). Date: 9 December 2026.
Scope: §§7–8 (tex 1040–1160, 1195–1318), Theorem 1.3 (tex 171–180) and (1.7) (tex 181–186).
Files: `PWExtremals/{Amplitudes,FourierContinuation,Positivity}.lean`,
`blueprint/modules/{Amplitudes,FourierContinuation,Positivity}.md`, `blueprint/staging/E.md`.

## Summary

- **Blockers: 0. Majors: 3. Minors: 6.**
- None of the three modules has an `...Input`, so no conditional theorem here rests on an
  assumed external result. The shared `SchwarzReflectionInput`, which the Positivity plan cites,
  is true as stated.
- Every `...Statement` I checked is **true as written**, given the paper's upstream results,
  with one carve-out. `ContourKernelStatement` (the §8 gap) is argued plausible, not verified:
  its bound depends on uniform asymptotics of `ϱ_p` up to the imaginary axis that no module
  states yet (M3, RC8). It is a planned statement, not an assumed input, so it cannot make
  anything vacuous. I found no junk-value trap. At every `cpow`, `rpow`, `deriv` or Bochner integral that matters,
  either the hypotheses keep it away from the junk, or the junk value makes the statement fail
  rather than hold trivially (for example, `deriv ρ = 0` forces `φ = 0` in
  `AmplitudeIdentityStatement`). The `p = 2` sanity data (`φ = sinc πz`, `α_2 = 1/π`, `ϱ_2 = id`,
  `B = 0`, `T_± ≡ 1`, `g ≡ 1`) satisfy every definition and statement where `p = 2` is allowed.
  `Positivity` excludes `p = 2` on purpose.
- **Theorem 1.3 (`AnalyticityStatement`) is faithful and true.** It reads the strip `|ξ| < 3π` as
  `|Re ξ| < 3π`, the right reading: the extension is holomorphic on the whole unbounded vertical
  strip, because `T_+` is holomorphic on the whole horizontal strip `|Im ζ| < 2π`. "Positive at
  `±π`" means positive real values, and the value is `α_p π (2π)^{1-2/p}/Γ(2/p)`. The integer case
  `∃ N : ℕ, 2/p = N` covers exactly `p = 2/N` with `N ≥ 1` (given `0 < p`). The statement is not
  trivially satisfiable: the cosine representation fixes `g` a.e., so `F|(-π,π)` and then `F` are
  unique.
- **Proved material.** All 29 proved theorems compile (`lake env lean` on the three files, clean).
  I re-derived by hand the signs of the symmetry bookkeeping (`T_+(-ξ) = T_-(ξ)`,
  `T_-(ξ) = conj T_+(conj ξ)`, `T_+(is) ∈ ℝ`) and the convolution bounds (7.8): they are correct.
  The sign convention (`s = 1` ↔ `A_+` ↔ `e_+` ↔ `T_+` ↔ the upward contour shift) is consistent
  across the three files.
- **Numerical checks** (scripts in `/tmp/claude-1000/s/435926756752/scratchpad/reviewE/`):
  - (7.5), with the Lean definitions of `segConv`, `convPow`, `expSeries`, `binomSeries`,
    `ampKernel` and `ampT`, holds for the nontrivial kernel `B ≡ 0.3` (`p = 3` and `p = 0.8`,
    `s = ±1`, `z = 6`) with defect `3·10⁻¹⁷`. The `ampT` quadrature agrees with its closed form.
    With the paper's `B₁ = -ξB/π` the defect is `6·10⁻⁴` (this confirms E4).
  - The principal-branch identities of §7.2–7.3 hold to working precision for
    `p ∈ {0.3, 0.8, 1.7, 3, 9}`: `e^{iπ(1/2-1/p)}(t+iπ)^{r-1} = (π-it)^{r-1}`,
    `e^{-iπ(1/2-1/p)}(t-iπ)^{r-1} = (π+it)^{r-1}`, and the two segment factors `±i`.
  - `J_2 = e^{iπz}/(πz)` holds exactly, with `|J_2| = π⁻¹|z|^{-1}e^{-π Im z}`.
  - For the model kernel `J = e^{iπz}`, which satisfies `|J| = e^{-π Im z}` exactly (not `J_p`),
    the quarter-arc integral of `J(z) cos(z)` stays `O(1)`: it oscillates between 0.11 and 0.35
    for `R` up to 160. With the extra factor `|z|^{-2/3}` it decays like `R^{-2/3}`.
- **The three majors are all missing suppliers, not false statements.**
  - (M1) Nothing supplies `EnvelopeBound`, and `RealAmplitudeStatement` as stated is too weak to
    imply it (it gives no lower bound on `ϱ'`). The fix is a one-word strengthening plus a theorem
    that I compiled with the project linter options.
  - (M2) The planned `amplitudeIdentity` needs `IsOpen Ω` and `DifferentiableOn ℂ ρ Ω` for
    `Ω = phaseDomain p W`. No module states either. The guide attributes them to `PhaseMap`, but
    `PhaseMap` has no such statement.
  - (M3) The proof plan of `ContourKernelStatement`, on the path to (1.7), needs
    `ϱ_p = z + 1/2 - 1/p + O(1/|z|)` and `ϱ_p' = 1 + O(1/|z|)` uniformly on
    `{Re z ≥ 0, |z| ≥ R}`. No module states this: `PhaseSplitting` covers only `Re z > a`, and
    Lemma 6.4 gives only `Im ϱ_p(iy) = y + o(y)`. The guide calls it "PhaseMap material".

## `Amplitudes`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `alphaP` | OK | — | `(𝓜_p/(pℓ_p))^{1/p}`. `alphaP 2 = 1/π`. |
| `horizontalStrip` | OK | — | Same set as in `LaplaceRepresentation` (definitional). |
| `IsLaplaceKernel` | OK | — | Exactly the body of `LaplaceRepresentation`. Global evenness and reality are suppliable: the `PhaseMap` kernel (cosine transform plus `oddBorel`) is even and conj-symmetric on all of `ℂ`, junk included (`integral_conj`, `conj_tsum`). The substrip bound holds for both parts. |
| `laplacePhase` | OK | — | (6.7). |
| `laplaceRepresentation_of_isLaplaceKernel` | OK | — | The converse (unpacking) is missing; see m5. |
| `segConv`, `convPow` | OK | — | `ξ∫₀¹ f(tξ)g((1-t)ξ)dt` is `∫₀^ξ f(s)g(ξ-s)ds`. `convPow f n = f^{*(n+1)}`. |
| `expSeries` | OK | — | `Σ_{m≥1}(±iπ)^m B^{*m}/m!`, so `𝓛e_± = e^{±iπ𝓛B} - 1`. Numerically confirmed. |
| `kernelOne` | OK | — | `B₁ = -ξB`. This corrects the source's `-ξB/π` (E4, numerically confirmed). |
| `binomSeries` | OK | — | `Σ_{m≥1} binom(-1/p,m) B₁^{*m}`. `BinomialRing ℂ` exists. |
| `ampKernel`, `ampT` | OK | — | `(1+𝓛d)(1+𝓛e) = 1+𝓛(d+e+d⋆e)`. (7.9) is the substitution `u = tξ` in `ξ^{r-1}+∫₀^ξ(ξ-u)^{r-1}a(u)du`. The weight `(1-t)^{r-1}` is integrable for every `p > 0`, and the junk value at `t = 1` is a null set. |
| `amplitude` | OK | — | `ϱ'^{-1/p}e^{±iπ(ϱ-z)} = A_±` (7.3), with the principal branch. |
| `AmplitudeIdentityStatement` | OK | — | True on `Ω_p`. I re-derived guide §4.1: the arguments of `G_p(z)` and `H_p(w)` lie in `(0,π)`, so `log ϱ' = log(𝓜/pℓ) + log H - log G` exactly. Exponentiating (4.3) and (6.2) then gives the identity with principal powers. |
| `AmplitudeRepresentationStatement` | OK | — | True on a whole right half-plane, including `Im z < 0`, by the identity theorem. The algebra `e^{iπz}A_+ - e^{-iπz}A_- = 2iϱ'^{-1/p}sin πϱ` checks. |
| `RealAmplitudeStatement` | ISSUE | major (M1) | True, but too weak to supply `EnvelopeBound`: `0 < ϱ'(x)` gives no bound on `x²|φ|^p = α^p|sin πϱ|^p/ϱ'`. The proof plan (§4.3) already yields `ϱ'(x) ∈ (1/2, 3/2)`. Strengthen to `1/2 < ϱ'(x)` (RC1). |
| `AmplitudeLaplaceStatement` | OK | — | (7.5) with `∃σ`, a justified correction (E5). Numerically confirmed for `B ≡ 0.3`. |
| `AmpTRegularStatement` | OK | — | True: segments `[0,ξ]` stay in the strip, and the series converge locally uniformly by (7.8) and `‖ξ‖ ≤ |Re ξ| + δ`. |
| `AmpTEntireStatement` | OK | — | True when `B` is entire of exponential type. The interface to `FourierContinuation` is a separate issue (m1). |
| `segConv_neg`, `convPow_neg_of_even`, `kernelOne_neg`, `convPow_kernelOne_neg`, `expSeries_neg`, `binomSeries_neg`, `ampKernel_neg`, `ampT_neg`, `ampT_zero` | OK | — | Proved. Signs re-derived by hand: `e_+(-ξ) = -e_-(ξ)`, `d` and all `B₁^{*m}` are odd, `(d⋆e_+)(-ξ) = -(d⋆e_-)(ξ)`, hence `T_+(-ξ) = T_-(ξ)`. |
| `conj_intervalIntegral_zero_one`, `segConv_conj`, `convPow_conj`, `kernelOne_conj`, `expSeries_conj`, `binomSeries_conj`, `ampKernel_conj`, `ampT_conj`, `ampT_imaginaryAxis_im` | OK | — | Proved and correct. `T_+(is) = T_-(-is) = conj T_+(is)`. |
| `IsSegmentStar`, `norm_convPow_le`, `norm_convPow_le_of_linear` | OK | — | Proved. Hypotheses are satisfiable: `S = {|Im| ≤ δ}` with `w = c|Re ξ|`, and `S = ℂ` with `w = c‖ξ‖`, give equality in `hw`. Take `C := max C 0`. |

Guide (`Amplitudes.md`): the plan is sound and all the cited Mathlib names exist (checked with
`#check`, 51 names across the three guides). Notes:
- `Complex.integral_cpow_mul_exp_neg_mul_Ioi` has a *real* rate, as the guide says; the
  identity-theorem extension is needed.
- `Complex.one_add_cpow_hasFPowerSeriesOnBall_zero` is exactly the binomial series used in
  step 6.
- The difficulty "L" for `amplitudeLaplace` is plausible, at its upper end.
- Dependency table: "`ρ` holomorphic on `Ω` — PhaseMap" points at a statement that does not
  exist (M2).

## `FourierContinuation`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `CosineRepresentation` | OK | — | `φ = π⁻¹∫₀^π g cos(ξz)` is the distributional Fourier transform `g = φ̂` (even `g`, normalization `∫f e^{-ixξ}`), unique a.e. A sound encoding for `p ≥ 2`, where `φ_p ∉ L¹`. |
| `cosineIntegral` | OK | — | `E` of §7.2 with `c_p = α_p` and `s^{2/p-1}`. For `p = 2`, `T = 1` gives `sinc(πz)`. |
| `remainderKernel` | OK | — | `F` of (7.11). The principal powers are the right ones: `arg(t ± iπ) ∈ (0, ±π/2)` lies inside the shifted strips. I re-derived (7.11): the segment terms combine to `2i∫ s^{r-1}T_+(is)cos((π-s)z)ds`. |
| `fourierDensity`, `fourierDensity_neg` | OK | — | (7.13), extended evenly. Junk at `|ξ| = π` is a null set. |
| `fourierFormula_of_exactCosine` | OK | — | Proved. |
| `ExactCosineStatement` | OK | — | Lemma 7.2. True for `T = T_+`. The PL plan works: `PhragmenLindelof.vertical_strip` checked, and growth `e^{(π+1)|Im z|} ≤ exp(B exp(c|Im z|))` is allowed. |
| `FourierFormulaStatement` | OK | — | Proved from `ExactCosineStatement`. |
| `RemainderVanishesStatement` | OK | — | True. The planned theorem lacks `α_p ≠ 0` (m2). |
| `ReflectionStatement` | OK | — | True. On `0 < Re s < 2π` both principal powers have bases in the right half-plane, and `T_+(is)`, `T_+(i(2π-s))` lie in the strip. The derivation from `F ≡ 0` is numerically confirmed (branch identities above). |
| `AnalyticityStatement` | OK | — | Theorem 1.3, faithful and true (see Summary). Gluing `F(ξ) = Φ₀(ξ)` for `Re ξ ≥ 0` and `Φ₀(-ξ)` otherwise is correct: (7.14) gives `Φ₀(ξ) = Φ₀(-ξ)` on `|Re ξ| < π`. |

Guide (`FourierContinuation.md`): the plans are sound.
- §4.1: `Integrable.fourierInv_fourier_eq` checked; it needs `ContinuousAt` at the point, which
  holds at every `t > 0`.
- §4.2: the right-edge estimate `e^{-xR+π|y|}` and the PL route are correct.
- §4.3: correct. Typo: "accumulates at `π - i`". The set `{π - it : t > 0}` accumulates at every
  `π - it₀`, `t₀ ≥ 0`, so this is harmless.
- Issues: the dependency claim for `hint` (§3, m1) and the missing `α_p ≠ 0` in
  `remainderVanishes` (m2).

## `Positivity`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `closedQuadrant`, `coshTransform` | OK | — | — |
| `jFun` | OK | — | Equals `φ e^{iπϱ}/sin πϱ` by the amplitude identity. `jFun 2 id = e^{iπz}/(πz)` (numerically exact). |
| `IsContourKernel` | OK | — | True for `jFun p ϱ_p` when `p > 2`. Near `0`: `ϱ ≈ Cz^{1/(p-1)}`, so `|J| ≍ |z|^{-1/(p-1)} ≤ C|z|^{-2/p}`, which needs `p ≥ 2`. At `∞` it needs `|ϱ'| ≥ c` and `Im ϱ(z) ≥ Im z - C` on the closed quadrant. The bound is sharp at both ends: equality at `p = 2`, and `K_p(y) ~ α_p sin(2π/p) y^{-2/p}e^{-πy}` as `y → ∞`. |
| `ImagAxisPhaseStatement` | OK | minor (m4) | (4.4), true. It duplicates the inline hypothesis repeated in 9 `PhaseMap` statements. Proposal: one predicate in `Interfaces`. |
| `ContourKernelStatement` | OK (gap statement) | major (M3) | Plausibly true (analysis above). The existential `ρ` is needed (reflection across `(0,∞)`), and the hypotheses match `positiveIntegral`. Its proof plan relies on unstated `PhaseMap` material: `PhaseSplitting` is stated only on `Re z > a`, and Lemma 6.4 (`PhaseDistortionStatement`) gives only `Im ϱ(iy)/y → 1`, while the bound needs `Im ϱ(iy) = y + O(1)` uniformly on `0 ≤ Re z ≤ a`. |
| `PhaseStripStatement`, `re_mem_Ioo_of_im_strictAnti`, `phaseStrip` | OK | — | Proved. The values (8.1) and `-π/2` check against `logSinPi`: `Im logSinPi(iy) = π/2`, `Im logSinPi(1/2+iy) = 0`, and `H_p(iy), H_p(1/2+iy) ∈ iℝ₊`. `p > 2` enters through `(p-1)π/2 > π/2`. |
| `ContourIdentityStatement` | OK | — | Orientation re-derived: `∫₀^R J cos = i∫₀^∞ J(iy)cosh(ξy)dy − (right edge)`, whose imaginary part is `Re∫J(iy)cosh`. The rectangle plan (guide §4.2) is sound: top edge `≤ Rε^{-β}e^{-(π-|ξ|)T}`, left edge dominated by `y^{-β}e^{-(π-|ξ|)y}`, right edge `O(R^{-β})`. |
| `PositiveIntegralStatement` | OK | — | (1.7) in both encodings. `coshTransform K π` is junk (the integrand `~ y^{-2/p}/2` is not integrable for `p > 2`) but only on a null set. |
| `AbsolutelyMonotoneStatement` | OK | — | `iteratedDeriv` at points of the open interval is local, so junk outside `(-π,π)` is harmless. `∞` means smooth (`ℕ∞`), not analytic. |
| `re_exp_mul_I_div_sin`, `re_exp_mul_I_div_sin_pos`, `imaginaryAxis_real_pos`, `re_jFun_pos` | OK | — | Proved and correct. (8.2) is verified. |

Guide (`Positivity.md`): the plans are sound, except that step 4 of §4.4 needs the statement
described in M3. The module docstring and guide §1 say `FourierContinuation` is imported "for
`alphaP`, `AmplitudeIdentityStatement`". Those live in `Amplitudes`; `FourierContinuation` is
imported for `CosineRepresentation` (m3).

## `EnvelopeBound`: who should supply it, and how

`EnvelopeBound p φ` (`sup_x x²|φ(x)|^p < ∞`) should be supplied by **`Amplitudes`**, from
**`RealAmplitudeStatement`** after the strengthening `0 < ϱ'(x)` → `1/2 < ϱ'(x)` (RC1):

- For `x > σ' := max σ 1`: `x²|φ(x)|^p = |α_p|^p |sin πϱ(x)|^p / ϱ'(x) ≤ 2|α_p|^p`.
- For `|x| ≤ σ'`: `|φ| ≤ 1` (`IsExtremal.norm_le_one`) gives `x²|φ|^p ≤ σ'²`.
- For `x < -σ'`: use evenness (`UniqueExtremal.even`).

The strengthened statement is still true. Guide §4.3 already proves `ϱ'(x) = 1 + 𝓛B₁(x) ∈
(1/2, 3/2)` for large `x`, and `σ` is existential. I applied RC1 to a copy of the real
`PWExtremals/Amplitudes.lean`, inserted the theorem below before the symmetry section, and
compiled that copy (a `module` file) with the project options (`autoImplicit=false`, the Mathlib standard linter set,
`warningAsError`). There is no circularity: §§6–7 use only Lemma 5.2 from §5
(`CorrectionLimit`), whose proof does not use the envelope. `Monotonicity` can import
`Amplitudes`, which imports only `Interfaces`, without creating a cycle.

## Required changes

**RC1 (M1). `Amplitudes.lean`: strengthen `RealAmplitudeStatement` and add the supplier of
`EnvelopeBound`.**

No other file uses `RealAmplitudeStatement` or `realAmplitude` (grep over `PWExtremals/` and
`blueprint/modules/`), so the strengthening breaks nothing. In the body, replace
`0 < (deriv ρ x).re ∧` with `1 / 2 < (deriv ρ x).re ∧`, and in the docstring
replace "`ϱ_p'(x) > 0`" with "`ϱ_p'(x) > 1/2`". Then add after it:

```lean
/-- The envelope `sup_x x² |φ_p(x)|^p < ∞` (interface `EnvelopeBound`, used in §5.2) from the real
amplitude formula: `x² |φ_p(x)|^p = |α_p|^p |sin πϱ_p(x)|^p / ϱ_p'(x) ≤ 2 |α_p|^p` for large `x`,
`|φ_p| ≤ 1` on bounded sets, and evenness. -/
theorem envelopeBound_of_realAmplitude {p : ℝ} (hp : 0 < p) {φ ρ : ℂ → ℂ}
    (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) (heven : ∀ z, φ (-z) = φ z)
    (hA : RealAmplitudeStatement p φ ρ) : EnvelopeBound p φ := by
  obtain ⟨σ, hσ⟩ := hA
  set σ' := max σ 1
  have key : ∀ x : ℝ, σ' < x → x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ 2 * |alphaP p| ^ p := by
    intro x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    obtain ⟨-, -, hd, hφx⟩ := hσ x (lt_of_le_of_lt (le_max_left _ _) hx)
    set d := (deriv ρ x).re
    have hd0 : 0 < d := by linarith
    rw [hφx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos (Real.rpow_pos_of_pos hd0 _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hd0.le]
    have e1 : -(2 / p) * p = -2 := by field_simp
    have e2 : -(1 / p) * p = -1 := by field_simp
    rw [e1, e2, Real.rpow_neg_one]
    have hs : |Real.sin (Real.pi * (ρ x).re)| ^ p ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hp.le
    have hx2 : x ^ 2 * x ^ (-2 : ℝ) = 1 := by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hdinv : d⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hd0 (by norm_num)]; linarith
    calc x ^ 2 * (|alphaP p| ^ p * x ^ (-2 : ℝ) * d⁻¹ * |Real.sin (Real.pi * (ρ x).re)| ^ p)
        = |alphaP p| ^ p * (x ^ 2 * x ^ (-2 : ℝ)) * d⁻¹ *
            |Real.sin (Real.pi * (ρ x).re)| ^ p := by ring
      _ ≤ |alphaP p| ^ p * 1 * 2 * 1 := by
          rw [hx2]
          gcongr
      _ = 2 * |alphaP p| ^ p := by ring
  refine ⟨max (2 * |alphaP p| ^ p) (σ' ^ 2), fun x ↦ ?_⟩
  rcases lt_or_ge σ' |x| with h | h
  · rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      exact (key x h).trans (le_max_left _ _)
    · rw [abs_of_neg hx] at h
      have := key (-x) h
      have hn : φ ((-x : ℝ) : ℂ) = φ (x : ℂ) := by push_cast; exact heven _
      rw [hn, neg_sq] at this
      exact this.trans (le_max_left _ _)
  · have h1 : ‖φ (x : ℂ)‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _) (hle x) hp.le
    have h2 : x ^ 2 ≤ σ' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ σ' ^ 2 * 1 := by
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _
```

Also update:
- `Amplitudes.md`: §2 statement text, §4.3 (record `ϱ' > 1/2`), §5 (the new theorem is proved).
- The `Interfaces.lean` docstring of `EnvelopeBound` (lead-owned; proposal): replace "No module
  states its proof yet" with "Supplied by `Amplitudes.envelopeBound_of_realAmplitude` (from
  `RealAmplitudeStatement`, `IsExtremal.norm_le_one`, `UniqueExtremal.even`)".
- `Monotonicity.md`, dependency row: the supplier of `EnvelopeBound` is now known.

**RC2 (M2). State the openness and holomorphy that `amplitudeIdentity` assumes.** Either add to
`PhaseMap` (group D):

```lean
/-- `Ω_p` is open and the phase map is holomorphic on it (inverse function theorem for the
univalent `Υ_p`, `Υ_p' = pℓ_p/H_p ≠ 0`, together with the open mapping theorem). -/
def PhaseMapHolomorphicStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsNormalizedPrimitive p φ W → IsPeriodicPrimitive p Υ →
    PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    IsOpen (phaseDomain p W) ∧ DifferentiableOn ℂ ρ (phaseDomain p W)
```

or add `DifferentiableOn ℂ ρ (phaseDomain p W)` to the conclusions of `PhaseContinuationStatement`
and `LaplaceRepresentationStatement`. Openness is easy: `isOpen_periodicDomain` together with
`ContinuousOn.isOpen_inter_preimage` for `shiftedMap` on `ℍ`. Then correct the `Amplitudes.md`
dependency row "`ρ` holomorphic on `Ω` — PhaseMap" to name the new statement.

**RC3 (m1). `FourierContinuation.md`, planned `analyticity`.** The hypothesis
`hint : (∃ N : ℕ, 2 / p = N) → ∃ c, HasExpTypeLE B c` asks that the *same* `B` as in
`IsLaplaceKernel a B` be entire. `IsLaplaceKernel` does not constrain `B` off the strip, and
`LaplaceEntire` (group D) supplies a possibly different kernel `B'` without the reality condition.
So the guide's sentence "its kernel coincides with the B above on the strip by `laplace_eq_zero`
and the identity theorem" does not yield `hint`. Replace `hint` by

```lean
    (hint : (∃ N : ℕ, 2 / p = N) → ∃ B' : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE B' c ∧
      EqOn B' B (horizontalStrip (2 * Real.pi)))
```

and add the lemma "`ampT p s B'` and `ampT p s B` agree on the strip if `B'` and `B` do" (the
segments `[0, ξ]` stay in the strip, so it is proved by induction on `convPow`). Alternatively,
add `∀ ξ, B (conj ξ) = conj (B ξ)` to `LaplaceEntire` and let the caller switch kernels.

**RC4 (m2). `FourierContinuation.md`, planned `remainderVanishes`.** Deducing `𝓛F = 0` from
`α_p/(2iΓ(r)) 𝓛F = 0` needs `α_p ≠ 0`. `FourierContinuation` imports neither `Competitors`
(`extremalValue_pos`) nor `PeriodicMap` (`ellP_pos`). Add
`(hM : 0 < extremalValue p) (hℓ : 0 < ellP p)` to the signature, as `analyticity` already has.

**RC5 (m3).** `Positivity.lean` module docstring and `Positivity.md` §1: "`FourierContinuation`
(for `alphaP`, `AmplitudeIdentityStatement` and `CosineRepresentation`)" → "`Amplitudes` (for
`alphaP`, `AmplitudeIdentityStatement`), `FourierContinuation` (for `CosineRepresentation`)".

**RC6 (m4, proposal for the lead).** Move `ImagAxisPhaseStatement` to `Interfaces` as a named
predicate, and use it in the 9 `PhaseMap` statements that spell
`(∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2)` inline.

**RC7 (m5).** Add the trivial converse bridge to `Amplitudes.lean`. Every downstream theorem
starts by unpacking `LaplaceRepresentation`:

```lean
/-- The interface `LaplaceRepresentation` gives a Laplace kernel representing `ρ`. -/
theorem LaplaceRepresentation.exists_isLaplaceKernel {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) :
    ∃ B : ℂ → ℂ, IsLaplaceKernel a B ∧ ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
  exact ⟨B, ⟨h1, h2, h3, h4⟩, h5⟩
```

**RC8 (M3). `Positivity.md` §4.4 step 4.** Name the missing input. `PhaseSplitting` covers only
`Re z > a`, and `PhaseDistortionStatement` gives only `Im ϱ(iy)/y → 1`. The bound needs
`ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)` and `ϱ_p'(z) = 1 + O(1/|z|)` uniformly on
`{Re z ≥ 0, |z| ≥ R}`, in particular `Im ϱ_p(iy) = y + O(1/y)`. This follows from (6.5)–(6.6) on
`{Re z ≥ 0, |z| > a}`: `R` is analytic there, and `K` is a Cauchy integral of a real-analytic
density decaying like `e^{-(2-ε)πt}`. Group D should state it, for example as
`PhaseSplittingQuadrantStatement`. Until then `ContourKernelStatement` has an unowned dependency.

**RC9 (m6). `staging/E.md` corrections** (folded into the verdicts below):
- In E12, the item "`|πξ|^{n−1}→|ξ|^{n−1}`" is not a typo. The printed bound is true, only not
  sharp. Reclassify it as a simplification.
- The shared-file proposal "LogIdentityStatement → Interfaces" is stale: it was removed, and
  (4.3) is `PowerIdentity.LogFormulaStatement`.
- I disagree with "IsContourKernel → PhaseMap": `Positivity` is its only consumer.

## Verdicts on `blueprint/staging/E.md`

- **E1 (J_p singular at 0; bound insufficient; corrected bound) — CONFIRMED.**
  - `J_2 = e^{iπz}/(πz)` holds exactly, and `|J_2| = π⁻¹|z|^{-1}e^{-π Im z}`, so the corrected
    bound is attained at `p = 2`.
  - For `p > 2`: `Ψ_p = log z + O(1)` and `Υ_p(w) = (p-1)log w + c` with real `c`
    (`H_p(w) ~ H_p'(0)w`, `H_p'(0) = ∫|sin πx|^p x^{-2} > 0` for `p > 1`, and `logSinPi w ≈ log π +
    log w`). So `ϱ_p ≈ Cz^{1/(p-1)}` and `|J_p| ≍ |z|^{-1/(p-1)} ≤ C|z|^{-2/p}` near 0, and
    `1/(p-1) < 2/p` exactly when `p > 2`.
  - Numerically, for the model kernel `J = e^{iπz}` (with `|J| = e^{-π Im z}`, not `J_p`), the
    quarter-arc term stays `O(1)` (between 0.11 and
    0.35 for `R ≤ 160`); with the factor `|z|^{-2/p}` it decays.
  - "Not given by Lemma 6.5 near `iℝ`" is right; see also RC8.
  - Nuance: `p > 2` is also used in E2's localization, `(p-1)π/2 > π/2`.
- **E2 (zero at 0; monotonicity needed for the localization) — CONFIRMED.**
  - The source at tex 1314–1316 does cite `Im Υ_p(1/2+iy) = -π/2` together with (8.1). The
    genuine gap is the strict monotonicity of `x ↦ Im Υ_p(x+iη)`, plus the zero of `sin πϱ_p` at
    `0`.
  - The proved `re_mem_Ioo_of_im_strictAnti` shows that these ingredients suffice.
- **E3 (`K_p ≤ Cy^{-2/p}e^{-πy}` not shown; `K_p ≍ y^{-1/(p-1)}` at 0) — CONFIRMED.**
  - At 0: `arg ϱ_p(iy) → π/(2(p-1)) < π/2`, so `K_p(y) = Re J_p(iy) ≍ |ϱ_p(iy)|^{-1} ≍
    y^{-1/(p-1)}`.
  - At `∞`: `K_p(y) ~ α_p sin(2π/p) y^{-2/p}e^{-πy}`, so the factor `y^{-2/p}` is sharp there.
- **E4 (`B₁ = -tB(t)`, not `-tB(t)/π`) — CONFIRMED.**
  - Analytically: `b'(z) = ∫(-ξ)e^{-zξ}B(ξ)dξ`.
  - Numerically: (7.5) for `B ≡ 0.3` holds with defect `3·10⁻¹⁷` using `-ξB`, and fails (defect
    `6·10⁻⁴`) using `-ξB/π`.
- **E5 (abscissa `a_p + π` unjustified) — CONFIRMED** as "unjustified", not shown false.
  - `e_±` grows only like `e^{(a+ε)|ξ|+O(√|ξ|)}`.
  - `d` is controlled only by `e^{(a+ε+√C_ε)|ξ|}`. Even with the sharp
    `|binom(-1/p,n)| = O(n^{1/p-1})`, the constant `C_ε` is not uniform in `ε`.
  - Nothing downstream uses the value.
- **E6 (Lemma 6.5: add "B real on ℝ") — CONFIRMED.**
  - The reality is needed for `T_- = conj T_+(conj ·)`.
  - Suggested minimal tex fix: one sentence. `B` is real because `ϱ_p` is real on `(a_p,∞)`,
    Laplace uniqueness makes `B` real on `(0,∞)`, and the identity theorem extends this to the
    strip. Alternatively, note that `ω` and `c_k` are real.
  - Already reflected in `LaplaceRepresentation`.
- **E7 (PL step) — CONFIRMED.** The ray statement in the source is correct, uniformly on
  `Re z ≥ X₀`. Boundedness needs either the vertical-strip PL or sectors of opening `π/2`.
  `PhragmenLindelof.vertical_strip` is checked.
- **E8 (`F ≡ 0` by Laplace injectivity) — CONFIRMED.**
- **E9 (interior derivation) — CONFIRMED.**
  - Branch bookkeeping re-derived: `arg G_p, arg H_p ∈ (0,π)` give
    `Im(log(𝓜/pℓ) + log H - log G) ∈ (-π,π)`. Exponentiating `p L = p logSinPi(ϱ) - log ϱ' +
    log(𝓜/pℓ) - 2 log z` yields the identity with principal powers on `Ω_p`.
  - It also shows `ϱ_p'(Ω_p) ∩ (-∞,0] = ∅`.
- **E10 (`Ψ_p(z) ∈ Δ_p` vacuous → `Σ_p`) — CONFIRMED.** This is §6.2 (`PhaseMap`); the
  formalization already uses `Σ_p`.
- **E11 (strip `|Re ξ|<3π`, `c_p = α_p`, `s^{α−1}`, positivity uses `α_p > 0`, integer-case
  extension) — CONFIRMED.**
  - Add tex 1060: "`z^{-α}`", where `α` is undefined, should be `z^{-2/p}` (see E16).
  - `s^{α-1}` occurs at tex 1115 and 1132.
- **E12 (typos) — CONFIRMED, with one correction.**
  - Re-checked against the tex: `sin(ϱ_p(x))` (1048), "Noe" (1051), `e^{i±π}` and `(-iπ)^m`
    (1075), `Γ(α)` (1093), the title (1139), and the second display of §7.3 (1145). For the
    last, `e^{-iπ(1/2-1/p)}(t-iπ)^{r-1}T_-(t-iπ) = (π+it)^{r-1}T_+(i(π+it))` is numerically
    confirmed.
  - Correction: the (7.8) item `|πξ|^{n−1}` is not a typo; the printed bound is valid but not
    sharp. Reclassify it as a simplification.
- **E13 (typos 185, 1195, 1304) — CONFIRMED.** Add "Theorrm" (tex 232, see E17).
- **Shared-file proposals:**
  - Reality of `B`: already done.
  - LogIdentityStatement: stale.
  - IsContourKernel → PhaseMap: I disagree (see RC9).
  - Numbering map: CONFIRMED against a fresh `pdflatex` `.aux` of the original source. (7.4)
    `a:eq:amplitude`, (7.7) `eq:Apm`, (7.8) `a:eq:convolution-bounds`, (7.13) `eq:Fourier`,
    (7.14) `a:eq:reflection-h`, (1.7) `eq:positive-integral`, (8.1) `eq:imL`, (8.2) `eq:pos`,
    Theorem 1.3 `thm:analyticity`, Lemma 7.1 `a:lem:amplitudes` and Lemma 7.2 `a:lem:remainder`
    all match the Lean docstrings.

Counts: 13 CONFIRMED (E12 with a correction), 0 REFUTED, 0 UNCLEAR.

## New NB candidates

```
NB-candidate: Envelope bound in §5.2 is a forward reference; its source is §7.1
Location: §5.2, tex 774 ("By Theorem 1.4, |Im G_p(x+i0)| ≤ C")
Kind: clarification
Text: Im G_p(x+i0) = π x²|φ_p(x)|^p, and the bound follows directly from the amplitude formula
of §7.1: x²|φ_p(x)|^p = α_p^p |sin πϱ_p(x)|^p / ϱ_p'(x) ≤ 2α_p^p for large x, since
ϱ_p'(x) = 1 + O(x^{-2}) by Lemma 6.5. Theorem 1.4 (zero locations) does not give it without
extra work. No circularity: §§6–7 use only Lemma 5.2 from §5. Replace "By Theorem 1.4" with
"By the representation of φ_p in §7.1 (and |φ_p| ≤ 1)".
```

```
NB-candidate: Empty citations
Location: Introduction, tex 185 and tex 212 ("forthcoming paper \cite{}", "the proof to be given in \cite{}")
Kind: typo
Text: Fill in the reference or write "a forthcoming paper".
```

```
NB-candidate: Undefined exponent α in (7.4)
Location: §7.1, tex 1060 ("the branch of z^{-α} is positive for real z > a_p")
Kind: typo
Text: z^{-α} → z^{-2/p} (α clashes with α_p).
```

```
NB-candidate: "Theorrm"
Location: Introduction (outline), tex 232
Kind: typo
Text: "Theorrm~\ref{thm:radius}" → "Theorem~\ref{thm:radius}".
```

```
NB-candidate: Contour move in §8 needs Im ϱ_p(iy) = y + O(1), which Lemma 6.4 does not give
Location: §8, tex 1311; Lemma 6.4 (lem:distort); (6.5)
Kind: gap
Text: The bound |J_p(z)| ≤ C|z|^{-2/p}e^{-π Im z} on the closed quadrant (E1) needs
Im ϱ_p(z) ≥ Im z − C and |ϱ_p'(z)| ≥ c up to the imaginary axis. Lemma 6.4 gives only
Im ϱ_p(iy) = y + o(y), and e^{-π(y+o(y))} is not O(e^{-πy}). Add: by (6.5)–(6.6) on
{Re z ≥ 0, |z| > a_p}, where R is analytic and K is the Cauchy integral of the real-analytic,
exponentially decaying ω, one has ϱ_p(z) = z + 1/2 − 1/p + O(1/|z|) and
ϱ_p'(z) = 1 + O(1/|z|) uniformly there; in particular Im ϱ_p(iy) = y + O(1/y).
```
