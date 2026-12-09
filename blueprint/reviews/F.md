# Review of group F: `ZeroExpansion`, `MassDerivative`, `Monotonicity` (§5, §9; Theorems 1.2, 1.4)

Independent reviewer, 9 December 2026. Step 1 (sections 1–4 below) was done before reading
`blueprint/staging/F.md`; step 2 (section 6) afterwards. Scratch files:
`/tmp/claude-1000/s/435926756752/scratchpad/reviewF/` (`p2_check.py`, `hp_local.py`,
`Names.lean`, `Names2.lean`, `ProbeMono.lean`, `ProbeRepl.lean`, `ProbeRepl2.lean`,
`ProbeRepl3.lean`). The probes compile against the built project with `lake env lean`, except
`Names.lean`, which is meant to fail on the three wrong guide names (§2–3).

## 1. Summary

- **Blockers: 0. Majors: 4 (M1–M4). Minors: 13 (RC5–RC17).**
- **Inputs (check (c)).** All seven `...Input`s used by the three modules are true in exactly
  the stated form: `MontelInput`, `ExpTypeBoundInput`, `HardyPoissonInput`,
  `BoundedImaginaryPartInput`, `HopfLemmaInput`, `ExtendedMinimumPrincipleInput`, and the
  shared `HerglotzRepresentationInput` (used in `IntegerCaseHerglotzStatement`). No
  conditional theorem in scope is vacuous because of a false input. Citations for
  `MontelInput` and `HopfLemmaInput` are supplied in RC7–RC8. `HopfLemmaInput` is really the
  lower Harnack inequality in a disc. Its hypothesis `J w₀ = 0` is never used, and it can be
  proved from Mathlib's Poisson formula (`HarmonicContOnCl.circleAverage_poissonKernel_smul`).
- **Truth and junk values (check (b)).** I found no statement that is false as written.
  - Division by zero at `p = 2`: `2p/(2-p)` is used only under `2 ≤ N`, i.e. `p ≤ 1`, and
    `p = 2` is a separate clause (`a = 0`).
  - Logarithms: `log ‖φ(iR)‖` with `φ(iR) > 1`; `0^p · log 0 = 0`.
  - Bochner junk: `MassDerivativeStatement` carries the integrability of `|φ_p|^p log |φ_p|`;
    `MonotonicityStatement` asserts `−entropyIntegral/… < 0`, which a junk `0` would make
    false, so the statement is at least as strong as intended.
  - `zeroCount` would be junk (`Nat.card` of an infinite set is `0`) without
    `Tendsto τ atTop atTop`, and that hypothesis is present wherever `zeroCount` is used.
  - The only junk weakness: `EntropyPositivityStatement` would become trivial if the log
    moment were not integrable (RC10, minor).
  - Statements without `0 < p` (`ZeroExpansionStatement`, `EntropyPositivityStatement`) are
    vacuous for `p ≤ 0`. For `p < 0`, `𝓜_p = 0` (test functions `1 + a z^{2k}` with
    `a → ∞`) and is not attained, so no extremal exists; for `p = 0` the admissible class is
    empty.
- **Faithfulness (check (a)).** Theorem 1.2 is faithful: `C¹`, the derivative of
  `1/(p𝓜_p)`, its strict negativity, and `StrictMonoOn (p ↦ p𝓜_p)`. Theorem 1.4 is faithful,
  with justified corrections:
  - unique coefficients;
  - `O(n^{-2N-3})`;
  - radius 0 written as "`∑ |a_j| r^{2j+1}` diverges for every `r > 0`";
  - `a_j > 0` and exact closed disc `|w| ≤ 2p/(2-p)` for `2/p = N ≥ 2`;
  - `a = 0` at `p = 2`.

  The closed-disc claim is true; my independent local analysis is in F11.
- **Sign chain (check (f)), re-derived independently.**
  - (5.5) must read `|φ_p|^p` and `− R Im F(iR)`; (5.6) is correct as printed.
  - The limit in (5.6) is **positive**, which is what (1.6) needs.
  - (5.7) has the printed direction, and so does (5.8).
  - The Hopf sentence (tex 920) is reversed.
  - The Lean statements `RegularizedIdentity`, `BridgeLimit`, `KeyInequality` and
    `IntervalPositivity` encode the correct versions.
  - Numerics at `p = 2` (§5): corrected (5.5) to about `10⁻¹¹`,
    `∫ sinc² log|sinc| = γ − 1`, and the limit of (5.6) equals `γ − ½ = 0.0772 > 0`.
- **Non-vacuity at `p = 2` (check (d)).** Every statement whose hypotheses do not exclude
  `p = 2` has satisfiable hypotheses there. I checked by hand:
  - `Ψ_2 = log sin πz − iπz`; `ArcBoundaryValues` holds with `θ = π(x − n)`;
  - `G_2(x+i0) = π⁻¹ sin(πx) e^{iπx}`; `BoundaryArgumentData` holds with `θ' = π`;
  - `KeyInequality` holds with `x' = 2n + 1 − x`;
  - `Υ_2 = Ψ_2` exactly, normalization included, so `μ_2 = id` and `HerglotzZeroData` holds
    with `c = 0`, `m = 0`;
  - `LaplaceRepresentation 2 a id` holds with `B = 0`.

  The statements whose hypotheses exclude `p = 2` are `PhaseNotAnalyticStatement` (it
  assumes `2/p ∉ ℕ`) and `LaplaceRadiusStatement` (it assumes `NotAnalyticAtInfinity`).
  They are non-vacuous for non-integer `2/p`, given the paper's results.

  `MassDerivativeStatement`, `MonotonicityStatement` and `ExponentRegularityStatement` assume
  an extremal for every `q > 0`, which `p = 2` alone cannot witness. That hypothesis rests on
  the existence theorem of [BCOS], recorded in the project as `ExtremalExistenceInput p`
  (`Uniqueness`), together with choice. The assembly of Theorem 1.2 should take
  `∀ p > 0, ExtremalExistenceInput p` to build the family.
- **Interfaces (check (e)).**
  - Three hypotheses of the Theorem 1.2 / 1.4 chains have no supplying module (majors M1–M3):
    - `HasBoundaryCorrespondence`, for `Ψ_p` and `Υ_p` (M1). Known to the authors (guides,
      staging "Shared proposals") but not ledgered as unsupplied in `STATUS.md`.
    - `ArgBoundaryValues` (M2). New: `STATUS.md` lists it only as a predicate.
    - `EnvelopeBound` (M3). Known: the docstring in `Interfaces` and the guide.
  - `IntegerCaseHerglotzStatement` (M4) cannot be proved from its own hypotheses. Known:
    `STATUS.md` says "hypothesis list open". The required change is to name what is missing.
  - Downstream: no module outside the three uses `MonotonicityStatement`,
    `MassDerivativeStatement`, `ZeroExpansionStatement`, `HasZeroExpansion`, `logMoment`,
    `HerglotzZeroData` or `EntropyPositivityStatement` (grep of `PWExtremals/*.lean`;
    `PWExtremals.lean` only imports), so there is no downstream mismatch.
  - Upstream:
    - The phase data match `PhaseContinuationStatement` (same `a`, same `Ω`).
    - `TailEstimateUniformStatement` and `CorrectionLimit` match.
    - Small glue lemmas are needed between the vertical boundary values `g` used here and
      Group B's `boundaryValue` and `boundaryArg` (RC13).

### Citation status of the inputs in scope

"Checked" means the theorem number was confirmed by a source I could read, possibly a
secondary one. "Unverified" means it is plausible but I could not confirm the number. In every
case the mathematical content of the Lean statement was checked by hand (sections 3–4).

| Input | Citation | Status |
| --- | --- | --- |
| `MontelInput` | none, proposed Conway, *Functions of One Complex Variable I*, Thm VII.2.9; Rudin, *RCA*, Thm 14.6 | Conway: checked via a secondary citation. Rudin: unverified. |
| `HopfLemmaInput` | none, proposed Ransford §1.3 (Harnack); Gilbarg–Trudinger, Lemma 3.4 (Hopf) | GT Lemma 3.4 = Hopf boundary point lemma: checked via several secondary citations. Ransford: the statement matches the LTCC notes that follow the book; theorem number unverified. |
| `ExpTypeBoundInput` | Levin, Lecture 6 | Unverified. Boas, *Entire Functions*, Thm 6.2.4 is a candidate: a secondary paper cites it for a related half-plane Phragmén–Lindelöf statement. |
| `HardyPoissonInput` | Garnett, Ch. II | Chapter-level reference, consistent (H^p of the half-plane); no theorem number given or checked. |
| `BoundedImaginaryPartInput` | Garnett, Ch. III | Not in the stated form in the literature; it is a corollary of M. Riesz/Zygmund. The docstring should give the derivation (RC17). |
| `ExtendedMinimumPrincipleInput` | Ransford, Thm 3.6.9 | Unverified number; content true (RC16). |
| `HerglotzRepresentationInput` (shared) | Teschl, Thm 3.20 | Unverified number (the paper cites Teschl §3.4); content true. |

## 2. Module `ZeroExpansion`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `oddExpansionPartial`, `HasZeroExpansion` | OK | – | (1.8) for every `N`. Junk `s⁻¹` at `s = 0` is irrelevant (`atTop`). |
| `ZeroExpansionStatement` | OK | – | Faithful with the justified corrections: `a_j > 0` for `N ≥ 2`, `a = 0` at `p = 2`, `2p/(2-p)` only for `p ≤ 1`. Radius 0 is correctly "no `r > 0` with `∑ |a_j| r^{2j+1} < ∞`". Closed disc: true (F11). No `0 < p`, but vacuous for `p ≤ 0` (no extremals). |
| `herglotzHalfWidth`, `herglotzCoeff` | OK | – | `a_j = π⁻¹ ∫_{-c}^{c} x^{2j} m`, which matches `τ_n = s_n + π⁻¹ ∫ m/(x − s_n)` (sign checked: `τ_n < s_n`). `1/c = 2p/(2−p)` for `p = 2/N`. |
| `HerglotzZeroData` | OK | – | The full-interval Herglotz form (correct). `m` is uniquely determined by `eq`: the Cauchy transform is analytic at `∞` and is known at `s_n → ∞`. |
| `HasBoundaryCorrespondence` | ISSUE | major (M1) | True for `Ψ_p` and `Υ_p` (finite boundary points are arc points or corners; tips and channel ends are at `u = −∞`). No module supplies it, and it lives in `ZeroExpansion`, so `Monotonicity` imports `ZeroExpansion` just for it. RC1. |
| `IntegerCaseHerglotzStatement` | ISSUE | major (M4) | True. Not provable from its hypotheses: Schwarz reflection, Stieltjes inversion, the boundary arcs of `Υ_p` (now `PeriodicBoundaryArcStatement` in `PeriodicMap`), `μ_p(s_n) = τ_n`, and the vanishing of the constant term (`μ_p(z) − z → 0` or oddness) are all missing. RC4. |
| `EndpointIntegrabilityStatement` | OK (gap statement) | – | True (F11): `m(c − t) ≍ t^{1−p}` for `p < 1`, `≍ log⁻²(1/t)` for `p = 1`. Vacuous at `p = 2` (`Ioo 0 0 = ∅`). |
| `HerglotzExpansionStatement` | OK | – | True. For `n ≥ 1`, `s_n ≥ 1 + c > c`; the remainder is `O(s^{-2N-3})`. |
| `HerglotzRadiusStatement` | OK | – | True. On the circle, `∑ a_j c^{-2j-1} = π⁻¹ ∫ m c/(c² − x²) = π⁻¹ ∫ m/(c − x)` by evenness. Measurability on `Ioo` comes from continuity. |
| `NotAnalyticAtInfinity` | OK | – | The `tsum` is genuinely convergent for `x > R`. |
| `LaplaceExpansionStatement` | OK | minor (RC14) | True (Watson, then reversion; the inverse of an odd series is odd). `PhaseRealOnRay` is redundant: the `conj` clause of `LaplaceRepresentation` makes `B` real on `ℝ`, hence `ρ` real on `(a, ∞)`. |
| `LaplaceRadiusStatement` | OK | – | True. Proof plan re-derived: a positive radius gives convergence of the reverted series, so `B` is entire (identity theorem in the strip) and `ρ` is holomorphic at `∞`, contradicting the hypothesis. |
| `PhaseNotAnalyticStatement` | OK | – | True; plan re-derived (identity theorem on the quarter-plane minus a disc via `ρ = Υ⁻¹∘Ψ` on an open neighbourhood of `Ω`; then `Re ρ(iy) = ½ − 1/p`; reflection `h(z) = conj Υ(2x₀ − z̄) + iπ − Υ(z) ≡ 0`). Hypotheses match `PhaseContinuationStatement`. |
| `eventually_referenceZero_pos`, `inv_isBigO_inv_referenceZero`, `inv_pow_add_two_isLittleO`, `hasZeroExpansion_unique` | OK | – | Proved. |
| `herglotzCoeff_pos` | OK | – | Proved. |
| `neg_pi_div_two_mul_I_notMem_periodicDomain`, `exists_int_of_periodicDomain_symm` | OK | – | Proved. The tip `(0, −π/2)` lies in `S_0^+` because `≤` is used in `pocketPlus`. |

Guide (`blueprint/modules/ZeroExpansion.md`): sound. Two names do not exist. In §4.3,
`intervalIntegral.integral_finset_sum` should be `intervalIntegral.integral_finsetSum`. In
§4.5, `integral_rpow_mul_exp_neg_mul_Ioi` should be `Real.integral_rpow_mul_exp_neg_mul_Ioi`.
The other cited names all exist: `integral_comp_neg`, `norm_integral_le_of_norm_le_const`,
`summable_geometric_of_lt_one`, `lintegral_tsum`,
`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, `taylor_mean_remainder_bound`,
`FormalMultilinearSeries.radius_rightInv_pos_of_radius_pos`,
`AnalyticOnNhd.eqOn_of_preconnected_of_{eventuallyEq,frequently_eq}`,
`DifferentiableOn.analyticOnNhd`, `integral_tsum`, `hasSum_integral_of_dominated_convergence`,
`intervalIntegral.integral_pos`, `ContinuousOn.image_closure`, `Real.Gamma_nat_eq_factorial`.

The local analysis in §4.4 is confirmed. The geometry of `Υ_p(0)`:
- It is the corner of `Σ_p` between `∂S_{−1}^+` and `∂S_0^+`, at
  `(log cos(πp/2), −π(1−p)/2)`.
- It lies strictly outside `S_1^+`: there the `S_1^+` profile is `log cos(3πp/2)`, which is
  smaller than `log cos(πp/2)`.
- It lies far from `S_m^+` for `m ≤ −N`, whose heights satisfy `v > π`.

So `Υ_p(0)` is a smooth point of `∂Δ_p`. Numerically, `H_{2/3}(z)/(K i (−iz)^p) → 1` with
relative error `∝ |z|^{1−p}`, where `K = π^{p+1}/cos(πp/2)`.

## 3. Module `MassDerivative`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `logMoment` | OK | – | `log 0 = 0` gives `0 log 0 = 0`. |
| `MassDerivativeStatement` | OK | – | Faithful to Lemma 5.1, with integrability included. True. `γ − 1` at `p = 2` checked numerically. |
| `MontelInput` | OK (true) | minor (RC8) | True: Montel's theorem (a family bounded by a continuous function is locally bounded). No citation; supplied in RC8. Not in Mathlib (`Analysis/LocallyConvex/Montel.lean` concerns Montel spaces). |
| `ExpTypeBoundInput` | OK | – | True (Phragmén–Lindelöf). Citation numbers unverified; see the table in §1. |
| `ExtremalContinuityStatement` | ISSUE | minor (RC9) | A predicate on `(φ, p)`, not a statement. It is true for every extremal family once `UniqueExtremal p` holds. No Lean statement records that its proof needs `MontelInput`, `ExpTypeBoundInput` and `UniqueExtremal p`. |
| `LebesgueRangeStatement` | ISSUE | minor (RC9) | True for extremals (dyadic Hölder: exponent `1 − 2q/p < 0`). Same naming issue. |
| `ExponentRegularity`, `ExponentRegularityStatement` | OK | – | True: `(s, r) ↦ s^r log s` is jointly continuous on `[0, 1] × (0, ∞)`, and the tails are uniform by `TailEstimateUniformStatement` (which matches `TailEstimate`). |
| power bounds, `integrable_rpow_of_le`, `rpow_sub_rpow_eq_integral`, `sandwich`, `hasDerivAt_extremalValue_of_tendsto`, `contDiffOn_one_of_hasDerivAt`, `massDerivative_of_exponentRegularity` | OK | – | Proved. The sandwich bounds are valid for either sign of `q − p`. |

Guide (`blueprint/modules/MassDerivative.md`): sound. The analysis of the missing majorant
for (5.3) is correct: the pointwise bound `|φ_q|^q ≤ C/(1+|x|)` gives `(1+|x|)^{-p/q}`, which
is not integrable when `q ≥ p`. One name does not exist: in §4.3 step 3,
`TendstoLocallyUniformly.differentiable` should be `TendstoLocallyUniformlyOn.differentiableOn`
(with `s = univ`; `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`). The other names
exist: `integral_mul_le_Lp_mul_Lq_of_nonneg`, `integrableOn_iUnion_of_summable_integral_norm`,
`tendsto_integral_filter_of_dominated_convergence`, `lintegral_liminf_le`,
`Filter.tendsto_of_subseq_tendsto`, `tendstoLocallyUniformly_iff_forall_isCompact`,
`contDiffOn_succ_iff_deriv_of_isOpen`.

## 4. Module `Monotonicity`

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `entropyIntegral`, `MonotonicityStatement` | OK | – | Faithful to Theorem 1.2. A junk `0` would make the `< 0` clause false, so the statement is not weakened. |
| `EntropyPositivityStatement` | ISSUE | minor (RC10) | True. If the log moment were not integrable, junk `0` would make it trivially true. Harmless in the chain (integrability comes from `MassDerivativeStatement`). |
| `IsVerticalBoundaryValue`, `zeroCount`, `InHardyTwo`, `correctionF` | OK | – | |
| `poissonWeight` | ISSUE | minor (RC11) | The definition is right; the docstring formula has the wrong sign (`R Im(−1/(x − iR)) = −R²/(x²+R²)`). |
| `HardyPoissonInput` | OK | – | True: `H²(ℍ)` functions are Poisson integrals of their a.e. boundary values; `f ∈ L²` makes the integral absolutely convergent. |
| `BoundedImaginaryPartInput` | OK (true) | minor (RC17) | True. Herglotz with `b = 0`; Riesz/Zygmund on the disc gives a harmonic majorant `U` of `|G|²`; then `∫ U(x+iy)/(1+x²) dx ≤ C` for `y ≤ 1` via `P_y * P_1 = P_{1+y}`. A corollary, not a literature theorem in this form; the docstring should say so. |
| `RegularizedIdentity` | OK | – | Equals my independent derivation: `Im F(x+i0) = π|φ|^p log|φ| − π n_+ Re g/x²` for `x > 0`; `Im F(·+i0)` is even; `−R Im F(iR) = Im G(iR) log φ(iR)/R`. Numerically exact at `p = 2` (§5). |
| `RegularizedIdentityStatement`, `CorrectionInHardyStatement` | OK | – | True (their hypotheses describe the actual extremal). The `H²` claim is plausible: `G_p L` stays bounded near the zeros, with constants of order `log τ_n`. Hypothesis list acknowledged open. `InHardyTwo` holds at `p = 2`. |
| `BridgeLimit` | OK | – | (5.6) as printed. |
| `BoundaryArgumentData` | OK | – | `θ' = 𝓜 Im g/|g|² = −Im(𝓜/g)`, matching Group B's `BoundaryRelationStatement`; endpoint values match `ZeroArgLimitStatement` (after glue, RC13). The data force `g(τ_n) = 0` for `p ≥ 1`, which is consistent with Lemma 3.2. |
| `KeyInequality` | OK | – | Faithful to (5.7): `x = x_n(π/2 − ξ) < x' = x_n(π/2 + ξ)`, and `|g(x)|/x > |g(x')|/x'`. |
| `HopfLemmaInput` | OK (true) | minor (RC7) | True. It is the lower Harnack inequality `J(z) ≥ (r − ρ)/(r + ρ) J(c) ≥ (t/2) J(c)` along the radius, so `J w₀ = 0` is unused. No citation; supplied in RC7. Provable from Mathlib's Poisson formula. |
| `ExtendedMinimumPrincipleInput` | OK | – | True. Ransford's version is stated for domains with non-polar boundary, possibly unbounded. Here `int Ωᶜ ≠ ∅` makes the frontier of every component non-polar: projecting it onto a line covers an interval. `∞` and `E` are polar exceptional points, and `J` is bounded. I could not check the numbering "Thm 3.6.9" against the book. |
| `AnalyticContinuationAcross` | OK | minor (RC13) | True. No direct supplier: `LocalCauchy`'s docstring cites an undefined `CauchyContinuationStatement`. It can be derived from `PrimitiveContinuationStatement` (`G = 𝓜/W'`, with `W' ≠ 0` at non-zeros since `Im g > 0`). |
| `ArcBoundaryValues` | OK | – | Equals (4.3) on the boundary (checked: real part `log sin θ`, imaginary part `−πpn − θ`; exactly at `p = 2`). |
| `ArgBoundaryValues` | ISSUE | major (M2) | True (finite frontier points with `Im w < 0` are arc points or corners over `x > 0`; those with `Im w > π` are over `x < 0`). No module supplies it. RC2. |
| `KeyInequalityStatement` | OK | – | True; the proof plan is sound (§4.4 of the guide re-derived, including `R_n S_m^+ = S_{2n−m}^+` and coverage of `∂S_m^+`, `m > n`, by `S_n^+` above `χ_n`). Its hypotheses include M1 and M2. |
| `IntervalPositivity`, `IntervalPositivityStatement` | OK | – | True. Change of variables `Re g/x² dx = cot θ |g|²/(𝓜 x²) dθ`; pairing `π/2 ∓ ξ` with `KeyInequality` and antitone `w` gives a positive integrand. An antitone positive `w` is bounded and measurable on the compact interval. |
| `BridgePositivityStatement` | OK | – | True; the strictness argument (`n = 1` term with `w = 1`) is sound. `τ_1 > 0` follows from `ZeroEnumeration`. |
| `tendsto_poissonWeight`, `poissonWeight_mem`, `bridgeLimit_of_regularizedIdentity`, `hasDerivAt_one_div_mul`, `strictMonoOn_mul` | OK | – | Proved. |
| `monotonicity_of_massDerivative` | ISSUE | minor (RC6) | Proved and correct. Its hypothesis `hMpos` is redundant: it follows from the family `hext` inside `MonotonicityStatement` (`ProbeMono.lean` compiles). |
| (`EnvelopeBound`, interface) | ISSUE | major (M3) | True: `x²|φ_p|^p = α_p^p ϱ_p'^{-1} |sin πϱ_p|^p` (§7.1), with no circularity (§6–8 use only Lemma 5.2; grep of tex 923–1320). No module supplies it. RC3. |

Guide (`blueprint/modules/Monotonicity.md`): sound, and all cited names exist
(`strictMonoOn_of_deriv_pos`, `integral_image_eq_integral_abs_deriv_smul`, `integral_iUnion`,
`le_hasSum`, `HasStrictDerivAt.to_localInverse`, `AnalyticOnNhd.is_constant_or_isOpen`).
One small gap, in §4.4 step 4: `J ≢ 0` must hold on the component of `Ω_n` adjacent to `w_-`,
or the guide should show that `Ω_n` is connected (RC15).

## 5. Numerical checks (`p = 2`, script `p2_check.py`, mpmath 30 digits)

- `G_2` from the definition of `cauchyG` agrees with `(i/2π)(1 − e^{2πiz})` at
  `z = 0.5i, 0.3 + i, 3i`, to within the tail truncation (`≈ 10⁻⁶`).
- `logMoment 2 sinc = −0.4227843351 = γ − 1`.
- `lim LHS(5.6) = −2 ∑_k Ci(2πk) = 0.0772156649015 = γ − ½`. The right side of (5.6),
  `logMoment + 𝓜/p`, is `0.0772156648999`.
- Per-interval contributions: `0.0329, 0.0134, 0.0072, 0.0045, 0.0031` (all positive).

| `R` | LHS (5.5) | `∫ − R Im F(iR)` (corrected) | `∫ + R Im F(iR)` (printed) |
| --- | --- | --- | --- |
| 0.5 | 0.0085459349667 | 0.008545934967 | −0.22406728532 |
| 1 | 0.023698883417 | 0.023698883418 | −0.38991784488 |
| 3 | 0.053520748101 | 0.05352074811 | −0.63490804925 |

(At `p = 2` the check cannot distinguish `|φ|^2` from `|φ|^p`; that correction rests on the
derivation, since `Im G(x+i0) = π x²|φ|^p`.)

`hp_local.py` (`p = 2/3`): `H_p(re^{iα})/(K i(−i re^{iα})^p)` at `α = π/2, π/6, 5π/6` gives
`0.775, 0.788 ± 0.077i` (`r = 10⁻²`), `0.896, 0.902 ± 0.036i` (`10⁻³`) and
`0.952, 0.954 ± 0.017i` (`10⁻⁴`). The ratio tends to `1` like `r^{1/3}`.

## 6. Verdicts on the staging entries (`blueprint/staging/F.md`)

- **F1 — CONFIRMED.** Derivation: `L(x+i0) = log|φ| − iπ n_+(x)` for `x > 0`, because each
  factor `(τ_n − z)` with `z ∈ ℍ` has argument in `(−π, 0)`, tending to `−π` past `τ_n`. Hence
  `Im F(x+i0) = π|φ|^p log|φ| − π n_+ Re g/x²`. `Im F(·+i0)` is even
  (`F(−z̄) = −conj F(z)`), and `R Im F(iR) = π⁻¹ ∫ Im F(t+i0) R²/(t²+R²) dt`. So the left side
  equals `∫|φ|^p log|φ| w_R − R Im F(iR)`. My table (§5) independently matches the
  author's. The source's own sentence after (5.5) ("`R Im F(iR) → −𝓜_p/p`") is consistent
  with the corrected sign.
- **F2 — CONFIRMED.** `d/dp(1/(p𝓜)) = −p(𝓜' + 𝓜/p)/(p²𝓜²)`, so (1.6) needs
  `𝓜' + 𝓜/p > 0`. At `p = 2` the value is `γ − ½ > 0`, and the argument of §5.3 (positive
  interval contributions) proves positivity.
- **F3 — CONFIRMED.** `Im Ψ_p⁻¹ → 0` at every finite boundary point (all go to `ℝ`), so the
  printed `Q` could not equal `1` on the upper boundary, and it is unbounded. `Q = π⁻¹ arg Ψ_p⁻¹`
  has the stated boundary values. Hopf at `w_-` (lower half) gives `∂_ν J(w_-) > 0`. Since
  `R_n` maps the inward normal at `w_-` to the inward normal at `w_+`, this means
  `∂_ν Q(w_+) > ∂_ν Q(w_-)`, the reverse of the sentence at tex 920 and exactly (5.8).
  (`θ = π/2 − ξ ↦ v = χ_n + ξ`.)
- **F4 — CONFIRMED, with one refinement.** All listed typos check out, including the factor
  `π` (`Re g = Im g cot θ = πx²|φ|^p cot θ`). At tex 917–918 the minimal fix is more than
  `ξ_n → χ_n`. It should read "with `v ≥ 2χ_n`, then `R_n(w)` lies on `∂S_m^+`, `m ≤ n`, whose
  reflection `S_{2n−m}^+` is a pocket of `Δ_p`, so `w ∈ ∂Δ_p` and `J(w) = 0`" (the source says
  "`w` is in `Δ_p`"), and "`v < 2χ_n`". See NB-F16.
- **F5 — CONFIRMED.** For each `R` every interval contributes `> 0`, but `R → ∞` only gives
  `≥ 0`. The `n = 1` term has limit `2 ∫_{τ_1}^{τ_2} Re g/x² > 0` (by (5.7) with weight 1),
  which is a lower bound for every `R`.
- **F6 — CONFIRMED** (nuance). The bound used is `sup x²|φ_p|^p < ∞`. Theorem 1.4 gives it only
  through an extra product estimate. §7.1 gives it directly, without circularity (§6–8 use
  only Lemma 5.2 from §5). The "BMO ⟹ `F ∈ H²`" step does not control the log singularities
  uniformly in `n`.
- **F7 — CONFIRMED.** `u:eq:peetre` is (2.2), an equation label. The majorant argument is as
  in §3 above. Continuity of `p ↦ ∫|φ_p|^p log|φ_p|` (needed for `C¹`) is not addressed in the
  source.
- **F8 — CONFIRMED.** The power bounds are proved in Lean (`rpow_mul_log_le_rpow_sub_rpow`,
  `sandwich`). The range `p/2 < q < 2p` is right: (5.2) needs `φ_q ∈ L^p` and `φ_p ∈ L^q`.
- **F9 — CONFIRMED.** `1/(x−z) − 1/(x+z) = 2z/(x² − z²)`, so
  `π⁻¹ ∫_{−c}^{c} m/(x−z) = −(2/(πz)) ∫_0^c m/(1 − x²/z²)`.
- **F10 — CONFIRMED.** `μ_p(z) − z = −∑_j a_j z^{−2j−1}` with
  `a_j = (2/π) ∫_0^c x^{2j} Im μ_p > 0`, so the Laurent coefficients of `μ_p` are negative,
  while the `a_{p,j}` of (1.8) are positive. At `p = 2`, `μ_2 = id` (`Υ_2 = Ψ_2`, checked
  including the normalization) and `2p/(2−p)` is undefined.
- **F11 — CONFIRMED.**
  - Ingredients:
    - `H_p(z) = K i(−iz)^p + O(z)` near `0`, with `K = π^{p+1}/cos(πp/2)` (exact model
      integral; numerically confirmed for `p = 2/3`, §5).
    - Hence `Υ_p(z) − Υ_p(0) ≈ (pℓ_p/(K(1−p)))(−iz)^{1−p}`: a corner of opening `π(1−p)` at
      `Υ_p(0) = (log cos(πp/2), −π(1−p)/2)`.
    - That point is a smooth point of `∂S_0^+ ⊂ ∂Δ_p` (outside `S_1^+` and far from the other
      removed pockets). `Ψ_p⁻¹` is conformal there, since `Ψ_p' = 𝓜/g ≠ 0` on `(0, τ_1)`.
  - Conclusion: the ray toward `Υ_p(−t)` makes angle `π(1−p)` with `∂Δ_p`, so
    `Im μ_p(c − t) ≍ sin(π(1−p)) t^{1−p} ≍ t^{1−p}`.
  - At `p = 1`: `H_1(z) ≈ 2πz log(1/(−iz))` and `ℓ_1 = 2π`, so
    `Υ_1 ≈ −log log(1/(−iz)) + C`. Since `Ψ_1⁻¹(w) ≈ C e^w` in the channel,
    `μ_1(½ − t) ≈ K/(log(1/t) − iπ/2)` and `Im ≍ log^{−2}(1/t)`.
  - Both make `∫ m/(c − x)` finite. Divergence outside the disc follows from `m > 0` near `c`.
- **F12 — CONFIRMED.** "If the inverse map `g⁻¹` extends to be analytic at 0, then so does `g`"
  conflates `g` (analytic only in a sector) with its asymptotic series. The proposed route
  (Watson ⇒ coefficients `B^{(2j)}(0)`; positive radius ⇒ `B` entire ⇒ `ρ` holomorphic at
  `∞` ⇒ `Re ρ(iy) = ½ − 1/p` ⇒ `Σ_p` symmetric ⇒ `2/p ∈ ℤ`) is sound. I re-derived every
  step; the geometric core `exists_int_of_periodicDomain_symm` compiles.
- **F13 — CONFIRMED, with a correction.** `μ_p(s_n) = τ_n` and `ϱ_p(τ_n) = n` are boundary
  statements: corners for `p < 1`, prime ends at `u = −∞` for `p = 1`. They are proved
  neither in §6 nor in §9. The claim "killing the Herglotz constant term **needs**
  `μ_p(−z̄) = −conj μ_p(z)`" is too strong. Either the oddness or `μ_p(x) − x → 0` as
  `x → +∞` suffices. The latter follows from Lemma 6.5, since `ϱ_p(w) = w − c + O(1/w)` and
  `μ_p(z) = ϱ_p⁻¹(z − c)`. The text should say "`μ_p(z) − z → 0`".

Counts: CONFIRMED 13 (F4 and F13 with refinements), REFUTED 0, UNCLEAR 0. The "Numbering"
line of the staging file is correct: (1.6)–(1.8), (2.2), (2.5), Lemmas 5.1–5.3, (5.1)–(5.8),
(4.2), (4.4), checked against the theorem and equation counters of the tex.

## 7. Required changes

Majors:

- **RC1 (M1).** Move `HasBoundaryCorrespondence` (verbatim) from `ZeroExpansion` to
  `PWExtremals/Interfaces.lean` (lead), then drop `public import PWExtremals.ZeroExpansion`
  from `Monotonicity`. Add supplying statements:
  - in `ConformalImage`: `ShiftedMapBoundaryCorrespondenceStatement p : ∀ φ W, 0 < p →
    IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
    HasBoundaryCorrespondence (shiftedMap p W)`;
  - in `PeriodicMap`: the `Υ_p` analogue (`PeriodicImage p Υ → HasBoundaryCorrespondence Υ`).

  If no proof route is planned (prime ends), the lead should ledger it in `STATUS.md` as an
  unsupplied hypothesis, or as a Carathéodory-type input. Today `STATUS.md` lists it only as a
  predicate.
- **RC2 (M2).** Add a supplier for `ArgBoundaryValues` in `Monotonicity`, importing
  `PWExtremals.ConformalImage` (no cycle; checked in `ProbeRepl2.lean`):

  ```lean
  /-- Supplier for the hypothesis `ArgBoundaryValues` of `KeyInequalityStatement`: from the
  frontier characterization of `Δ_p`, the boundary arcs (with corners) and the boundary
  correspondence of `Ψ_p`. -/
  def ArgBoundaryValuesStatement (p : ℝ) : Prop :=
    ∀ φ W : ℂ → ℂ, 0 < p → IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
      HasBoundaryCorrespondence (shiftedMap p W) → BoundaryArcStatement p φ W →
      FrontierImageDomainStatement p → ArgBoundaryValues p W
  ```

  Proof idea: a frontier point with `Im w < 0` is `arcPoint p n θ`, `θ ∈ (0, π)`, an arc
  point or a corner over some `x > 0`; then use the boundary correspondence. (New: neither the
  guide nor `STATUS.md` has a supplier for it.)
- **RC3 (M3).** `Amplitudes` (Group E) should state
  `EnvelopeBoundStatement p : ∀ φ, 0 < p → IsExtremal p φ → UniqueExtremal p → … →
  EnvelopeBound p φ`, via the amplitude formula of §7.1.
- **RC4 (M4).** `STATUS.md` already says "hypothesis list open". Either complete the list, or
  have the lead strengthen that entry to say that the integer case of Theorem 1.4 is
  conditional on this derived statement, which is not a literature input. The minimal
  additions:
  - `SchwarzReflectionInput →` (exists in `Inputs`);
  - `PeriodicBoundaryArcStatement p →` (exists in `PeriodicMap`, already imported via
    `PhaseMap`);
  - the boundary identity `μ_p(s_n) = τ_n` (F13), or `PhaseInterpolation` data;
  - the Lemma 6.5 data (`LaplaceRepresentation p a ρ`, `IsPhaseMap …`) for `μ_p(z) − z → 0`;
  - a Stieltjes inversion input (lead, `Inputs`; compiles in `ProbeRepl2.lean`):

  ```lean
  /-- External input (Stieltjes inversion, [G. Teschl, *Mathematical Methods in Quantum
  Mechanics*, §3.4]): if `F = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ` on `ℍ` and `Im F` extends
  continuously to `[α, β]` with boundary values `m`, then `μ = π⁻¹ m dx` on `(α, β)`. -/
  def StieltjesInversionInput : Prop :=
    ∀ (a b : ℝ) (μ : Measure ℝ) (F : ℂ → ℂ) (α β : ℝ) (m : ℝ → ℝ),
      Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ →
      (∀ z ∈ upperHalfPlane,
        F z = a + b * z + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ) →
      ContinuousOn m (Icc α β) →
      (∀ x ∈ Icc α β, Tendsto (fun z ↦ (F z).im) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (m x))) →
      μ.restrict (Ioo α β) =
        (volume.restrict (Ioo α β)).withDensity (fun x ↦ ENNReal.ofReal (m x / Real.pi))
  ```

  (It is true: continuous boundary values of `Im F` on a compact interval converge uniformly,
  which rules out point masses and gives the density by the classical inversion formula.)

Minors:

- **RC5.** Guide name fixes:
  - `MassDerivative.md` §4.3: `TendstoLocallyUniformly.differentiable` →
    `TendstoLocallyUniformlyOn.differentiableOn`;
  - `ZeroExpansion.md` §4.3: `intervalIntegral.integral_finset_sum` →
    `intervalIntegral.integral_finsetSum`;
  - `ZeroExpansion.md` §4.5: `integral_rpow_mul_exp_neg_mul_Ioi` →
    `Real.integral_rpow_mul_exp_neg_mul_Ioi`.

  All three replacements were checked with `#check` (`Names2.lean`, no errors).
- **RC6.** Drop `hMpos` from `monotonicity_of_massDerivative`. Replacement, checked in
  `ProbeRepl.lean`: keep the current proof body, but after `intro φ hext` add (two lines, for
  the 100-column limit)
  `have hMpos : ∀ p : ℝ, 0 < p → 0 < extremalValue p :=`
  `  fun p hp ↦ (hext p hp).extremalValue_pos hp`.
  The new signature:

  ```lean
  theorem monotonicity_of_massDerivative (hmass : MassDerivativeStatement)
      (hent : ∀ p : ℝ, 0 < p → EntropyPositivityStatement p) : MonotonicityStatement := by
  ```

  (Update the guide's §2/§3 entries accordingly.)
- **RC7.** `HopfLemmaInput`: replace the docstring. Optionally drop the unused hypothesis
  `J w₀ = 0 →`; the input stays true. Checked in `ProbeRepl3.lean`, lines ≤ 100:

  ```lean
  /-- External input (the lower Harnack inequality in a disc, in the form used for Hopf's
  boundary point lemma): a function harmonic on the open disc `B(c, r)`, continuous on the closed
  disc and positive in the open disc satisfies `J(z) ≥ (r - |z - c|)/(r + |z - c|) J(c)`, hence
  grows at least linearly along every inward radius. [T. Ransford, *Potential Theory in the
  Complex Plane*, §1.3, Harnack's inequality]; for the boundary point lemma itself
  [D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 3.4]. Provable from Mathlib's
  `InnerProductSpace.HarmonicContOnCl.circleAverage_poissonKernel_smul` (Poisson formula) and the
  kernel bound `poissonKernel c w ≥ (r - ‖w - c‖)/(r + ‖w - c‖)` on the circle. -/
  ```

  (I could not check Ransford's theorem number. The statement is the one quoted in the LTCC
  notes that follow the book: "Thm 12 (Harnack's inequality), positive harmonic on
  `Δ(w, ρ)`". GT Lemma 3.4 is confirmed as the Hopf lemma by several secondary sources.)
- **RC8.** `MontelInput`: replace the docstring (checked in `ProbeRepl.lean`):

  ```lean
  /-- External input (Montel's theorem for entire functions; [J. B. Conway, *Functions of One
  Complex Variable I*, 2nd ed., Thm VII.2.9], [W. Rudin, *Real and Complex Analysis*, 3rd ed.,
  Thm 14.6]): a sequence of entire functions bounded by a fixed continuous function (hence
  locally uniformly bounded) has a locally uniformly convergent subsequence. Not in Mathlib
  (`Mathlib/Analysis/LocallyConvex/Montel.lean` is about Montel spaces). -/
  ```

  (Conway VII.2.9 is confirmed by a secondary citation; Rudin 14.6 is from memory.)
- **RC9.** Add statements that carry the inputs. The text below keeps the current names; if
  the lead prefers, rename the two predicates afterwards (`ExtremalContinuity`,
  `LebesgueRange`) and adjust. The `TailBound p (φ p)` hypothesis is needed because
  `limsup 𝓜_q ≤ 𝓜_p` uses the majorant `|φ_p|^{p₀}`, `p₀ < p` (guide §4.3 step 1). Checked in
  `ProbeRepl3.lean` (first) and `ProbeRepl.lean` (second):

  ```lean
  /-- The continuity step of Lemma 5.1 with its inputs visible in the type (the bound
  `limsup 𝓜_q ≤ 𝓜_p` uses `φ_p ∈ L^{p₀}`, `p₀ < p`, hence Lemma 2.1 for `φ_p`). -/
  def ExtremalContinuityOfInputsStatement : Prop :=
    MontelInput → ExpTypeBoundInput →
      ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
        ∀ p : ℝ, 0 < p → UniqueExtremal p → TailBound p (φ p) → ExtremalContinuityStatement φ p

  /-- "`φ_p ∈ L^q` for `q > p/2`" for an extremal function, from Lemma 2.1. -/
  def LebesgueRangeOfTailStatement : Prop :=
    ∀ (p : ℝ) (φ : ℂ → ℂ), 0 < p → IsExtremal p φ → TailBound p φ → LebesgueRangeStatement p φ
  ```

- **RC10 (optional).** Make `EntropyPositivityStatement` non-trivial under junk values
  (checked in `ProbeRepl.lean`):

  ```lean
  def EntropyPositivityStatement (p : ℝ) : Prop :=
    0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
      Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖) ∧ 0 < logMoment p φ + extremalValue p / p
  ```

  Then use `.2` in `monotonicity_of_massDerivative` and `BridgePositivityStatement`.
- **RC11.** `poissonWeight` docstring: replace
  "`R²/(x² + R²) = R · Im (-1/(x - iR)) · π / π`" with
  "`R²/(x² + R²) = R · Im (1/(x - iR))`, i.e. `π R` times the Poisson kernel of `ℍ` at `iR`".
- **RC12.** Add a supplier for `Tendsto τ atTop atTop`, which is a hypothesis of
  `RegularizedIdentityStatement`, `KeyInequalityStatement`, `BridgePositivityStatement`,
  `LaplaceExpansionStatement` and `LaplaceRadiusStatement`. Suggested lemma (in `Competitors`
  or `SimpleZeros`): `ZeroEnumeration φ τ → Differentiable ℂ φ → φ 0 = 1 →
  Tendsto τ atTop atTop` (a bounded strictly increasing sequence of zeros would accumulate;
  identity theorem).
- **RC13.** Glue between the vertical boundary values used here and Group B's formulation.
  Add a lemma "`Tendsto F (𝓝[ℍ] x) (𝓝 c)` implies `F(x + iy) → c` as `y → 0⁺`", so that
  `BoundaryArgumentData` and `ArcBoundaryValues` follow from `BoundaryRelationStatement`,
  `ZeroArgLimitStatement`, `PositiveIntervalStatement` and `BoundaryArcStatement`. Also derive
  `AnalyticContinuationAcross` from `PrimitiveContinuationStatement` (`G = 𝓜/W'`). Report
  to Group B that `LocalCauchy`'s docstring of `CauchyBoundaryContinuityStatement` cites a
  non-existent `CauchyContinuationStatement`.
- **RC14 (optional).** Drop `PhaseRealOnRay ρ a` from `LaplaceExpansionStatement`,
  `LaplaceRadiusStatement` and `PhaseNotAnalyticStatement`: it follows from the `conj` clause
  of `LaplaceRepresentation`. Alternatively, note the redundancy in the guide (§4.5 step 2 can
  use the `conj` clause).
- **RC15.** `Monotonicity.md` §4.4 step 4: state that `J ≢ 0` on the component of `Ω_n` whose
  closure contains `w_-`, or prove that `Ω_n` is connected.
- **RC16.** `ExtendedMinimumPrincipleInput` docstring: add one sentence explaining why
  `(interior Ωᶜ).Nonempty` replaces Ransford's "`∂D` non-polar". The orthogonal projection of
  the frontier of each component contains an interval, so the frontier is non-polar; `∞` and
  `E` are polar.
- **RC17.** `BoundedImaginaryPartInput` is not a literature statement in this form. Its
  docstring should say it is a corollary of M. Riesz/Zygmund and give the derivation:
  - Herglotz with `0 ≤ Im G ≤ M` forces `b = 0` and an absolutely continuous measure with
    density `≤ M/π`.
  - Transported to the disc, `G` has bounded imaginary part, so `|G|²` has a positive harmonic
    majorant `U = c Im z + P[ν]`, with `∫ dν/(1 + t²) < ∞` (M. Riesz/Zygmund, [Garnett,
    Ch. III]).
  - `∫ P_y(x − t)/(1 + x²) dx = π P_{1+y}(t) ≤ 2/(1 + t²)` for `y ≤ 1`, which gives the
    uniform bound.

## 8. New NB candidates

```
NB-candidate: Normal-family bound and dependence on Theorem 1.1 in Lemma 5.1
Location: §5.1, proof of Lemma 5.1, tex lines 759–761
Kind: clarification
Text: "|φ_q(z)| ≤ e^{π|Im z|}" uses |φ_q| ≤ 1 on ℝ and the Phragmén–Lindelöf bound for functions
of exponential type π bounded on ℝ (Boas, Entire Functions, §6.2; Levin, Lectures on Entire
Functions; check the theorem number); cite it. The
identification of the limit of a subsequence with φ_p uses Theorem 1.1 (uniqueness); say so.
```

```
NB-candidate: Boundary analysis of J in the proof of Lemma 5.3
Location: §5.3, proof of Lemma 5.3, tex lines 917–918
Kind: error
Text: "If w = u+iv is in ∂Ω_n with v ≥ 2ξ_n, then w is in Δ_p" should read "If w = u+iv ∈ ∂Ω_n ∩
∂(R_nΔ_p) with v ≥ 2χ_n, then R_n(w) lies on ∂S_m^+ for some m ≤ n, whose reflection S_{2n−m}^+ is
a pocket of Δ_p, so w ∈ ∂Δ_p and J(w) = 0"; and "v < 2ξ_n" → "v < 2χ_n" (then R_n(w) ∈ ∂S_m^-,
so Q(R_n(w)) = 1). Together with "G(w) = 0" → "Q(w) = 0" and "G(R_n(w)) = 1" → "Q(R_n(w)) = 1".
```

```
NB-candidate: Maximum principle and boundary regularity in Lemma 5.3
Location: §5.3, proof of Lemma 5.3, tex lines 836–841 and 917–920
Kind: clarification
Text: J ≥ 0 on ∂Ω_n gives J ≥ 0 in Ω_n only through a maximum principle for bounded harmonic
functions on an unbounded domain with corners (extended maximum principle, Ransford §3.6), and
J > 0 needs J ≢ 0 on the component adjacent to the arc. The equivalence (5.7) ⇔ (5.8) and Hopf's
lemma use that Ψ_p^{-1} extends analytically across the open arcs of ∂S_n^+ (Lemma 3.4 with the
boundary correspondence of Theorem 3.6) and that the arc is analytic (interior tangent disc).
Hopf's lemma is used only in the form of the Harnack inequality in that disc.
```

```
NB-candidate: Identification of the Herglotz measure of μ_p
Location: §9, tex lines 1323–1328
Kind: gap
Text: The density π^{-1} Im μ_p(x) dx on [−c, c] (and the absence of mass outside) follows from
the Stieltjes inversion formula once μ_p extends continuously to ℍ ∪ ℝ with real values off
[−c, c]; no point masses at ±c needs the continuity of μ_p at ±c. That continuity holds:
μ_p(c) = Ψ_p^{-1}(Υ_p(0)) ∈ (0, τ_1) for p < 1, where Υ_p(0) = log cos(πp/2) − iπ(1−p)/2 is a
smooth point of ∂S_0^+ ⊂ ∂Δ_p, and μ_1(±1/2) = 0 for p = 1. Add one sentence citing Stieltjes
inversion and this continuity.
```

```
NB-candidate: Normalization of the Herglotz representation of μ_p
Location: §9, tex line 1325
Kind: clarification
Text: "since μ_p(z) → z when z → ∞" should read "since μ_p(z) − z → 0 as z → ∞" (from Lemma 6.5:
ϱ_p(w) = w − c + O(1/w) and μ_p(z) = ϱ_p^{-1}(z − c), or from the oddness μ_p(−z̄) = −conj μ_p(z));
μ_p(z)/z → 1 alone does not remove the constant term. (Refines F13.)
```
