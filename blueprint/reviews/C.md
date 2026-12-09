# Review of group C (ImageDomain, BoundarySurjectivity, ConformalImage, Uniqueness)

Reviewer: independent agent, 2026-12-09. Scope: tex lines 539–727 (Lemma 3.5 to §4) and the files
`PWExtremals/{ImageDomain,BoundarySurjectivity,ConformalImage,Uniqueness}.lean` with their guides.
Scratch work (all compiled with `lake env lean` from the project root; `sc.lean`, `per.lean`
and `hm.lean` were rerun with the lakefile options passed as `-D` flags (`autoImplicit=false`,
`weak.linter.mathlibStandardSet=true`, `weak.linter.unusedVariables.analyzeTactics=true`,
`warningAsError=true`), with no output. I checked that these flags make the long-line and
unused-variable linters fire. Only `linter.style.header` was not applied):
`/tmp/claude-1000/s/435926756752/scratchpad/reviewC/` (`sc.lean`, `per.lean`, `bridge.lean`,
`hm.lean`, `checks.lean`, `pr.lean`, `p2.py`).

Disclosure: I read `staging/C.md` slightly earlier than planned. It came back in the same shell
call as a Mathlib grep. By then I had already read all four Lean files and the four guides and
checked the pocket profile. Every verdict below rests on my own computation.

## Summary

- **0 blockers, 2 majors, 10 minors.**
- No proof uses `sorry`. `#print axioms` on `eqOn_of_conformalImage`, `uniqueExtremal_of_inputs`,
  `conformalImage_of_boundary`, `isSimplyConnected_imageDomain`, `firstQuadrant_of_conformalImage`
  and `coeff_eq_zero_of_hasSum` gives only `propext`, `Classical.choice` and `Quot.sound`.
- **Every external input is true as stated.** This covers `RiemannMappingInput`,
  `UnimodularParsevalInput`, `AreaInequalityInput`, `ConformalEquivalenceInput`,
  `ExtremalExistenceInput` (for `p > 0`), `UniquenessOneLeInput` (for `p ≥ 1`, as asserted by
  the paper, tex 101) and `HadamardEvenInput`. No junk-value trap makes any of them false or
  vacuous: `mobius` denominators do not vanish on `ℍ` when `ad - bc > 0`, and `taylorCoeff`
  depends only on the germ at `0`. Some citations need fixing (minors m4–m6).
- **The corrected profile of `S_n^+` (`Objects.lean`) is right.** It holds for every `p`, and
  for `p = 2` it gives exactly the complement of `Ψ_2(ℍ)` (NB C1 below).
- **The "T fixes ∞" step and `ConformalEquivalenceInput` were checked line by line.** The
  input is the classification `Aut ℍ = PSL₂(ℝ)` combined with holomorphy of the inverse of a
  univalent map, and it is true in the stated form.
  - The Lean argument is sound. If `c ≠ 0`, `T⁻¹` sends a neighbourhood of `∞` in `ℍ` into a
    small half-disc at `x* = -d/c`. There `Im Ψ_V` is bounded below: at `x* ≠ 0` by the
    boundary extension, at `x* = 0` because `Im W = arg z + o(1)`. But `Im Ψ_W` is unbounded
    below near `∞`, since `Δ_p ∋ 1 + mi` for all `m` and `Im Ψ_W` is bounded below on bounded
    parts of `ℍ` by compactness.
  - It is strictly better than the paper's one-liner. The modulus information "`W_p(x) → ∞`"
    cannot exclude `T⁻¹(∞) = 0`, because `|W̃_p| → ∞` at `0` too (`Re → -∞`). The `Im`
    information is needed.
- **Majors.**
  - (M1) `ImageDomain` lacks the `Σ_p` geometry that `PeriodicMap` needs to apply Lemma 3.7:
    simple connectivity, `Σ_p ≠ ℂ`, and arcs on `∂Σ_p` for all `n ∈ ℤ`. Replacement text
    is below, compiled in scratch.
  - (M2) No module supplies `BoundaryExtensionStatement` or `ConformalDataStatement`.
    `BoundaryArcStatement` bundles a corner clause that nobody supplies. The Theorem 1.1 chain
    for `0 < p < 1` therefore ends in an open, unassigned hypothesis. A split and a bridge
    theorem are proposed below.
- **Non-vacuity.** `p = 2` exercises the chain behind Theorem 3.6: `Ψ_2 = log sin πz - iπz`,
  and `BoundaryLimitStatement`, `FrontierClusterStatement` and `BoundaryArcStatement` hold. It
  does **not** exercise the uniqueness chain, because `BoundaryExtensionStatement` is false at
  integer `p`, where zeros go to `Re w = -∞`. The hypotheses of `eqOn_of_conformalImage` and
  `uniqueExtremal_of_inputs` (branch `p < 1`) are jointly satisfiable only through the paper's
  §3 for `0 < p < 1`; there is no explicit model.

## ImageDomain

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `reflectHalf` and its simp/continuity lemmas | OK | — | The reflection in `v = π/2`. |
| `sin_pos_of_mem_strip`, `mem_pocketPlus_iff_exp`, `pocketPlus_eq_closed`, `isClosed_pocketPlus` | OK | — | Avoids the junk value of `Real.log` correctly; closedness is right because the profile vanishes at the strip ends. |
| `re_nonpos_of_mem_pocketPlus`, `mem_pocketPlus_of_add`, `mem_pocketPlus_succ_iff`, `mem_pocketPlus_reflect_center` | OK | — | The centre line is `χ_n = -π/2 - πpn`, and `w ↦ conj w - i(π + 2πpn)` is the reflection in it. |
| `mem_pocketMinus_iff`, `pocketMinus_eq_preimage`, `isClosed_pocketMinus`, `re_nonpos_of_mem_pocketMinus` | OK | — | `S_n^- = reflectHalf⁻¹ S_n^+`; checked by hand: the arguments of the two sines sum to `π`. |
| `pocketMinus_eq_pocketPlus` | OK | — | The resonance identity `S_n^- = S^+_{-n-N}` when `pN = 2`. |
| `mem_imageDomain`, `mem_periodicDomain`, `imageDomain_reflect`, `mem_*_of_re_pos`, `add_ofReal_mem_*`, `sub_period_mem_periodicDomain` | OK | — | |
| `strip_subset_imageDomain` | OK | — | For `p ≥ 0`. |
| `tip_mem_pocketMinus_zero`, `eq_pi_div_two_of_sin_eq_one`, `periodicDomain_subset_imageDomain_iff`, `imageDomain_two` | OK | — | Faithful to tex 978. The direction `⇒` uses the tip `3πi/2`. |
| `locallyFinite_pocketPlus`, `isClosed_iUnion_pocketPlus`, `isOpen_periodicDomain`, `isOpen_imageDomain`, `imageDomain_ne_univ` | OK | — | |
| `isSimplyConnected_imageDomain`, `isPathConnected_imageDomain` | OK | — | The contraction argument is correct for every `p`. |
| *(missing)* `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ`, arcs on `∂Σ_p` | ISSUE | **major** | Needed by `PeriodicMap` (guide P19 and `PeriodicBoundaryFrontierStatement`) to apply Lemma 3.7 to `Υ_p`. Not stated anywhere. `ZeroExpansion` has `neg_pi_div_two_mul_I_notMem_periodicDomain`, but `PeriodicMap` cannot import `ZeroExpansion`. This is required change R1. |
| `arcPoint` and its simp lemmas, `arcPoint_mem_pocketPlus`, `arcPoint_pi_div_two`, `tip_mem_pocketPlus` | OK | — | `arcPoint p n θ` is (3.17)–(3.18) shifted by `-log(𝓜_p/π)`, with Lemma 3.5 giving `v = -πpn - θ`; checked by hand. |
| `arcRange`, `arcRange_subset` | OK | — | Matches Lemma 3.5: `(θ^+(τ_n), θ^-(τ_{n+1}))` for `n ≥ 1` and `(0, θ^-(τ_1))` for `n = 0`. |
| `sin_le_sin_of_abs_le`, `arcPoint_add_mem_imageDomain`, `arcPoint_mem_frontier`, `reflectHalf_arcPoint_mem_frontier` | OK | — | |
| `arcPoint_corner`, `corner_mem_pocketPlus`, `pocketPlus_inter_succ_nonempty`, `corner_mem_frontier`, `pocketPlus_disjoint` | OK | — | |
| `FrontierImageDomainStatement` | ISSUE | minor | **False for `p = 0`** because the statement has no `0 < p`. Counterexample: at `p = 0` all `S_n^+` equal `S_0^+`. `arcRange 0 0 = (0, π/2)` and `arcRange 0 n = ∅` for `n ≥ 1` (`example : arcRange 0 1 = ∅`, checked in `bridge.lean`). Then `w = arcPoint 0 0 (3π/4)` lies in `∂Δ_0`, since `w ∉ Δ_0` and `w + ε ∈ Δ_0`. But `w` is not `arcPoint 0 n θ` with `θ ∈ [0, π/2]` (imaginary part `-θ ≠ -3π/4`), nor a reflected arc point (imaginary part `> π`). For `p > 0` the statement is true, and the guide's three-step plan is correct. Required change R3. |

## BoundarySurjectivity

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `coeff_eq_zero_of_hasSum`, `eq_mul_of_hasSum` | OK | — | Using `HasSum` rather than `tsum` correctly avoids the junk value for divergent `Σ n|a_n|²`. |
| `taylorCoeff` | OK | — | `iteratedDeriv n f 0` is local (`Filter.EventuallyEq.iteratedFDeriv`), so `DifferentiableOn ℂ f (ball 0 1)` suffices. |
| `RiemannMappingInput` | OK | — | True. Mathlib's `IsSimplyConnected s` is `SimplyConnectedSpace s`, which includes nonemptiness and path-connectedness. Mathlib v4.36's `Analysis/Complex/RiemannMapping.lean` has only partial results, and they are not public: the file is a `module` with no `public` declarations. |
| `UnimodularParsevalInput` | OK | minor (citation, m5) | True. The proof via `|f| < 1`, dominated convergence and `Σ|a_n|² r^{2n} = (2π)⁻¹∫|f(re^{iθ})|²` is correct. The citation "Duren, *Theory of H^p spaces*, §1.1 and §2.4" is vague; Garnett, *Bounded Analytic Functions* (already in the paper's bibliography), Ch. II, is an alternative. |
| `AreaInequalityInput` | OK | minor (citation, m4) | True: for univalent `f` with `f(𝔻) ⊆ 𝔻`, `area f(𝔻) = π Σ n|a_n|² ≤ π`. The docstring calls it the "area theorem", but Gronwall's area theorem concerns the class `Σ` (exterior maps). What is used is the **area formula** for univalent maps of `𝔻`; rename and cite accordingly. Injectivity is essential: `z²` gives `Σ n|a_n|² = 2`. |
| `BoundarySurjectivityStatement` | OK | — | Faithful to Lemma 3.7 and true. `MapsTo F ℍ D` is the paper's "`F : ℍ → D`". The proof uses simple connectivity of `D` through the Riemann map. |
| Guide, proof plan | OK | minor (m9) | Sound. Cited names exist: `Complex.hasSum_taylorSeries_on_ball`, `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`, `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`, `AnalyticOnNhd.is_constant_or_isOpen` and `tsum_sq_fourierCoeff` (an `Lp`-element version, awkward; the guide's direct orthogonality route is better). The estimate of about 300 lines looks optimistic: Cayley bijectivity, the properness of `R` and the null-set transfer each take 100 lines or more. Suggest 450–600. |

## ConformalImage

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `BoundaryLimitStatement` | OK | — | Lemma 3.7's hypothesis for `Ψ_p`. True for `p > 0`: the exceptional set `{0} ∪ zeros` is countable. |
| `FrontierClusterStatement` | OK | — | True for `p > 0`; it is the converse inclusion the paper omits (NB C2). |
| `BoundaryArcStatement` | OK / ISSUE | minor (m2) | **Content correct.** I recomputed the negative side from `V + θ = const` on each interval, Lemma 3.5 at negative zeros and continuity of `V` across zeros for `p < 1`. On `(τ_{-n-1}, τ_{-n})` this gives `V = π(2 + pn) - θ_p`, so the boundary value is `reflectHalf (arcPoint p n (π - θ_p))`, with `π - θ_p ∈ arcRange p n` (including `n = 0`). The corner values at `±τ_n` match `arcPoint_corner` and the right/left limits of Lemma 3.5. This agrees with Group B's `PositiveIntervalStatement`, `NegativeIntervalStatement` and `ZeroImWLimitStatement`. **Design issue:** clause 5 (corner limits, `p < 1`) is unsupplied, and Theorem 3.6 does not need it (see R2). |
| `IsNormalizedPrimitive.tendsto_im_I_mul` | OK | — | |
| `notMem_image_of_mapClusterPt` | OK | — | Uses the open mapping theorem and injectivity. |
| `mapsTo_imageDomain` | OK | — | Correct repair of the gap at tex 666 (NB C2). |
| `conformalImage_of_boundary` | OK | — | Hypotheses satisfiable at `p = 2`. Ψ_2 matches the corrected profile numerically (`p2.py`): normalization error about `3·10⁻⁶` at `|z| = 10⁻⁶`, derivative error `2·10⁻¹⁰`, and `u = log sin(v + π(1+pn))` to 6 digits on 8 test points, including the `S^-` side. |
| Planned `boundaryLimit_of_boundaryArc`, `frontierCluster_of_boundaryArc` | OK | — | The plans are sound. For corners, the parenthetical alternative in the guide (corners are limits of arc boundary values) is enough to make them cluster values. Prefer it, so that Theorem 3.6 avoids the corner clause. |

## Uniqueness

| Declaration | Verdict | Severity | Explanation |
| --- | --- | --- | --- |
| `mobius`, `mobius_im`, `mobius_denom_ne_zero`, `mobius_mem`, `mobius_mobius_inv`, `mobius_inv_near` | OK | — | `T⁻¹ζ - x* = (ad-bc)/(c(a - cζ))`, checked by hand. |
| `ConformalEquivalenceInput` | OK | minor (citation, m6) | **True** in exactly this form: no simple-connectivity hypothesis is needed, since `F⁻¹ ∘ F'` is a biholomorphism of `ℍ`, and there is no junk value. The docstring should also cite the holomorphy of the inverse of an injective holomorphic map (Rudin, *RCA*, Thm 10.33; check the numbering against the edition cited). Rudin Thm 12.6 is the automorphisms of the disc. A narrow grep found neither "injective holomorphic ⇒ `f' ≠ 0`" (only the non-public `exists_mapsTo_unitBall_injOn_deriv_ne_zero` in `RiemannMapping.lean`) nor `Aut ℍ` in Mathlib, so the guide's "optional, ≈300 lines" may be optimistic. |
| `BoundaryExtensionStatement` | OK / ISSUE | **major (M2)** | True for `0 < p < 1`: `LocalExpansionSmallStatement` gives `|G_p(τ+η)| ≥ c|η|^p` in `ℍ`, so `W_p' = O(|η|^{-p})` is integrable on radial segments and arcs, and `W_p` extends continuously. Nobody supplies it, and nobody states the needed continuity at the zeros (Group B's `BoundaryRelationStatement` excludes zeros). See R2. |
| `ExtremalExistenceInput` | OK | minor (citation, m6) | True for `p > 0`. Give the full reference: [LevinLubinsky] = E. Levin, D. S. Lubinsky, J. Anal. Math. 125 (2015), 243–283. |
| `UniquenessOneLeInput` | OK | minor (citation, m6) | True for `p > 1` by strict convexity; for `p = 1` the paper (tex 101) attributes it to [LevinLubinsky], whereas the docstring says Hörmander–Bernhardsson. Reconcile, citing the source that actually proves `p = 1`. For complex-valued competitors (as in `PW`), `p = 1` reduces to the real case: equality in `|φ + φ*| = |φ| + |φ*|` forces `φ` real on `ℝ`. |
| `ConformalDataStatement` | OK / ISSUE | major (M2) | True for `0 < p < 1` per §3. No supplier theorem exists. |
| `exists_eventually_le_im`, `exists_norm_gt_im_lt`, `tendsto_re_shiftedMap_I_mul` | OK | — | |
| `eqOn_of_conformalImage` | OK | — | The three steps (`c = 0`, `β = 0`, `α = 1`) are sound; see the summary. |
| `eq_of_eqOn_normalizedPrimitive` | OK | — | Uses `𝓜_p ≠ 0` and the branch argument (new NB N3). |
| `uniqueExtremal_of_inputs` | OK | minor (m3) | `hM : 0 < extremalValue p` is redundant: it follows from `hex` by `IsExtremal.extremalValue_pos hp`. Compiled without it (`hm.lean`). |
| `cauchyG_neg_conj`, `conj_log_neg_conj`, `normalizedPrimitive_neg_conj`, `shiftedMap_neg_conj`, `im_shiftedMap_I_mul` | OK | — | `cauchyG_neg_conj` is true for every `z` because both `integral_neg_eq_self` and `integral_conj` hold without integrability. The hypothesis `|φ|` even on `ℝ` is what `UniqueExtremal.even` supplies, and `PhaseMap` consumes exactly `∀ y > 0, Im Ψ(iy) = π/2`. |
| `HadamardEvenInput` | OK | — | True. Exponential type gives order ≤ 1. Hadamard factorization with evenness kills `e^{az}`. Zeros are `±τ_n`, simple, and `0` is not a zero; `Σ τ_n^{-2} < ∞` gives absolute convergence, so `HasProd` holds, also at the zeros (limit `0`). The hypothesis is vacuous when there are finitely many zeros, since `ZeroEnumeration` forces infinitely many. |
| `PairedProductStatement`, `pairedProduct_of_hadamard` | OK | — | |
| `CauchyGExpansionStatement` | OK | minor (m10) | True for an even extremal with `φ(0) = 1`; the coefficient `iπ` is confirmed by Plemelj and by `p = 2` (`G_2 = (e^{2πiz}-1)/(2πi) = z + iπz² + O(z³)`). As written it quantifies over an arbitrary `φ`; the docstring should say it is to be proved under `IsExtremal p φ` and evenness. |
| `FirstQuadrantStatement`, `firstQuadrant_of_conformalImage` | OK | — | |
| Guide | remark | — | "This is why the conformal argument is restricted to `p < 1`" (§2) is accurate for the Lean argument: `BoundaryExtensionStatement` feeds steps 1 and 2 through `exists_eventually_le_im` and `exists_norm_gt_im_lt`, and it fails for `p ≥ 1`. The paper itself restricts to `p < 1` because `p ≥ 1` is known [LevinLubinsky]. Heuristically, and not verified here, step 1 might survive for `p ≥ 1` with the weaker "`Im Ψ_p` bounded below near each real point"; no change requested. |

## Required changes

**R1 (major, `ImageDomain`): add the `Σ_p` geometry.** Replace the proof of
`isSimplyConnected_imageDomain` by a general lemma, and add the lemmas below. All of it compiled
against the current project (`sc.lean`, `per.lean`); in the project the section is already
`noncomputable`.

```lean
/-- A set `U ⊆ ℂ` that contains the open right half-plane and is stable under rightward
horizontal translation is contractible, hence simply connected. -/
theorem isSimplyConnected_of_add_ofReal_mem {U : Set ℂ}
    (hpos : ∀ w : ℂ, 0 < w.re → w ∈ U) (hadd : ∀ w ∈ U, ∀ t : ℝ, 0 ≤ t → w + t ∈ U) :
    IsSimplyConnected U := by
  have hpush : ∀ (w : U) (t : ℝ), 0 ≤ t → (w : ℂ) + t ∈ U :=
    fun w _ ht ↦ hadd _ w.2 _ ht
  let one : U := ⟨1, hpos 1 (by norm_num)⟩
  let f : C(U, U) :=
    ⟨fun w ↦ ⟨(w : ℂ) + (|(w : ℂ).re| + 1 : ℝ), hpush w _ (by positivity)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have H1 : (ContinuousMap.id U).Homotopic f := ⟨{
      toFun := fun x ↦ ⟨(x.2 : ℂ) + ((x.1 : ℝ) * (|(x.2 : ℂ).re| + 1) : ℝ),
        hpush x.2 _ (mul_nonneg x.1.2.1 (by positivity))⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun w ↦ by ext; simp
      map_one_left := fun w ↦ by ext; simp [f] }⟩
  have hre : ∀ (t : unitInterval) (w : U),
      0 < ((((1 - (t : ℝ) : ℝ) : ℂ) * (f w : ℂ) + (t : ℝ))).re := by
    intro t w
    have h1 : 1 ≤ (f w : ℂ).re := by
      simp only [f, ContinuousMap.coe_mk, add_re, ofReal_re]
      linarith [neg_abs_le (w : ℂ).re]
    have ht1 := t.2.2
    simp only [add_re, re_ofReal_mul, ofReal_re]
    nlinarith
  have H2 : f.Homotopic (ContinuousMap.const U one) := ⟨{
      toFun := fun x ↦ ⟨(((1 - (x.1 : ℝ) : ℝ) : ℂ) * (f x.2 : ℂ) + (x.1 : ℝ)),
        hpos _ (hre x.1 x.2)⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun w ↦ by ext; simp
      map_one_left := fun w ↦ by ext; simp [one] }⟩
  have : ContractibleSpace U :=
    (contractible_iff_id_nullhomotopic _).2 ⟨one, H1.trans H2⟩
  exact SimplyConnectedSpace.ofContractible _

/-- `Δ_p` is simply connected, for every `p`. -/
theorem isSimplyConnected_imageDomain (p : ℝ) : IsSimplyConnected (imageDomain p) :=
  isSimplyConnected_of_add_ofReal_mem (fun _ ↦ mem_imageDomain_of_re_pos)
    (fun _ hw _ ↦ add_ofReal_mem_imageDomain hw)

/-- `Σ_p` is simply connected, for every `p` (needed to apply Lemma 3.7 to `Υ_p`). -/
theorem isSimplyConnected_periodicDomain (p : ℝ) : IsSimplyConnected (periodicDomain p) :=
  isSimplyConnected_of_add_ofReal_mem (fun _ ↦ mem_periodicDomain_of_re_pos)
    (fun _ hw _ ↦ add_ofReal_mem_periodicDomain hw)

/-- `Σ_p` is a proper subset of `ℂ`: it misses the tip `-iπ/2` of `S_0^+`. -/
theorem periodicDomain_ne_univ (p : ℝ) : periodicDomain p ≠ univ := by
  intro h
  have h' : ((-(Real.pi * p * ((0 : ℤ) : ℝ)) - Real.pi / 2 : ℝ) : ℂ) * I ∈ periodicDomain p :=
    h ▸ mem_univ _
  exact (mem_periodicDomain.1 h') 0 (tip_mem_pocketPlus p 0)
```

`isSimplyConnected_of_add_ofReal_mem` and `isSimplyConnected_periodicDomain` must come after
`add_ofReal_mem_periodicDomain`. `periodicDomain_ne_univ` must come after `tip_mem_pocketPlus`,
in the arcs section. Add also the following, placed after `sin_le_sin_of_abs_le`:

```lean
/-- The parameter range `π/2 (1 - min(1,p)) < θ < π/2 (1 + min(1,p))` of the boundary arc of
`S_n^+` that lies on `∂Σ_p` (the image of `(n, n+1)` under `Υ_p`, tex line 975), for every
`n ∈ ℤ`. -/
def periodicArcRange (p : ℝ) : Set ℝ :=
  Ioo (Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p))
```

The two theorems `arcPoint_add_mem_periodicDomain` and `arcPoint_mem_frontier_periodicDomain`
follow; their full compiled text is in `per.lean` in the scratch directory, and I paste it here
so that it can be applied:

```lean
/-- Points just to the right of a periodic boundary arc lie in `Σ_p`. -/
theorem arcPoint_add_mem_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) {ε : ℝ} (hε : 0 < ε) :
    arcPoint p n θ + ε ∈ periodicDomain p := by
  obtain ⟨hlo, hhi⟩ := hθ
  have hminp : min 1 p ≤ p := min_le_right _ _
  have hmin1 : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  have hθ0 : 0 < θ := by
    have : 0 ≤ Real.pi / 2 * (1 - min 1 p) := by nlinarith
    linarith
  have hθπ : θ < Real.pi := by nlinarith
  rw [mem_periodicDomain]
  intro m hmem
  simp only [pocketPlus, mem_ofPred_eq, add_re, arcPoint_re, ofReal_re, add_im, arcPoint_im,
    ofReal_im, add_zero] at hmem
  obtain ⟨h1, h2, h3⟩ := hmem
  set θ' := θ + Real.pi * p * ((n : ℝ) - m) with hθ'
  have harg : -(Real.pi * p * n) - θ + Real.pi * (1 + p * m) = Real.pi - θ' := by
    rw [hθ']; ring
  rw [harg, Real.sin_pi_sub] at h3
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'π : θ' < Real.pi := by rw [hθ']; linarith
  have hfar : |θ - Real.pi / 2| ≤ |θ' - Real.pi / 2| := by
    rw [← sq_le_sq]
    have hk : (n : ℝ) - m ≥ 1 ∨ (n : ℝ) - m = 0 ∨ (n : ℝ) - m ≤ -1 := by
      rcases lt_trichotomy n m with h | h | h
      · right; right
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        linarith
      · right; left; rw [h]; ring
      · left
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith
    rcases hk with hk | hk | hk
    · have h2a : 0 ≤ 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) := by
        nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le,
          mul_nonneg (mul_pos hπ hp).le (sub_nonneg.2 hk)]
      have : 0 ≤ Real.pi * p * ((n : ℝ) - m) := by
        have := mul_pos hπ hp; nlinarith
      rw [hθ']; nlinarith
    · rw [hθ', hk]; simp
    · have hk' : 0 ≤ -1 - ((n : ℝ) - m) := by linarith
      have h2a : 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le, mul_nonneg (mul_pos hπ hp).le hk']
      have : Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
        have := mul_pos Real.pi_pos hp
        nlinarith
      rw [hθ']; nlinarith
  have hsin := sin_le_sin_of_abs_le hθ0.le hθπ.le hθ'0.le hθ'π.le hfar
  have hlog := Real.log_le_log (Real.sin_pos_of_pos_of_lt_pi hθ'0 hθ'π) hsin
  linarith

/-- The periodic boundary arcs (`n ∈ ℤ`, `θ ∈ periodicArcRange p`) lie on `∂Σ_p`. -/
theorem arcPoint_mem_frontier_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) : arcPoint p n θ ∈ frontier (periodicDomain p) := by
  have hmin1 : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  have hθ0 : 0 < θ := by
    have : 0 ≤ Real.pi / 2 * (1 - min 1 p) := by nlinarith
    linarith [hθ.1]
  have hθπ : θ < Real.pi := by nlinarith [hθ.2]
  rw [(isOpen_periodicDomain hp).frontier_eq]
  refine ⟨?_, fun h ↦ (mem_periodicDomain.1 h) n (arcPoint_mem_pocketPlus p n hθ0 hθπ)⟩
  refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ arcPoint p n θ + ε) (b := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall fun ε hε ↦ arcPoint_add_mem_periodicDomain hp hθ hε)
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous fun ε : ℝ ↦ arcPoint p n θ + ε := by fun_prop
  simpa using this.tendsto 0
```

Update the module docstring, the guide (§2 Topology and §4 step 6) and STATUS accordingly.
`PeriodicMap` then imports `ImageDomain` (acyclic). `ZeroExpansion`'s
`neg_pi_div_two_mul_I_notMem_periodicDomain` can be replaced by `periodicDomain_ne_univ`, since
`ImageDomain` is the canonical home of the pocket geometry.

**R2 (major, `ConformalImage` / `Uniqueness`): give `BoundaryExtensionStatement` a supplier.**

(a) Split clause 5 out of `BoundaryArcStatement`. Delete its last conjunct
`(p < 1 → ∀ n : ℕ, 1 ≤ n → … )` and add, in `ConformalImage.lean`:

```lean
/-- Continuity of `Ψ_p` at the nonzero real zeros of `φ` (for `0 < p < 1`; the zeros are
mapped to the corners of `∂Δ_p`). From Lemma 3.2, (3.6) (`LocalExpansionSmallStatement`
with `localConstSmall_pos`): `|G_p(τ + η)| ≥ c |η|^p` near `τ` in `ℍ`, so
`|W_p'| ≤ C |η|^{-p}` is integrable along radial segments and circular arcs. It fails for
`p ≥ 1`. -/
def CornerLimitStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, t ≠ 0 → φ t = 0 →
    ∃ w : ℂ, Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w)
```

`frontierCluster_of_boundaryArc` then handles corners without corner limits. Take arc parameters
`θ_k → θ*` (the corner parameter) in `arcRange p n`. The "onto" clause gives
`x_k ∈ Ioo (τ n) (τ (n+1))` with `Ψ_p → arcPoint p n θ_k` at `x_k`. Pass to a subsequence
`x_k → x* ∈ [τ n, τ (n+1)]`. Then the corner `arcPoint p n θ*` is a cluster value of `Ψ_p` in
`𝓝[ℍ] x*`: for neighbourhoods `U ∋ x*` and `V ∋ corner`, pick `k` with `x_k ∈ U` and
`arcPoint p n θ_k ∈ V`, then `z ∈ U ∩ ℍ` near `x_k` with `Ψ_p z ∈ V`. This suffices because
`FrontierClusterStatement` only asks for `∃ x`. Theorem 3.6 then no longer depends on the
corner limits.

(b) Add the planned bridge in `Uniqueness.lean`. The statement compiled (`bridge.lean`); the proof
is elementary, about 80 lines: `τ n → ∞` and `σ n → ∞` by the identity theorem, every
`x > 0` that is not a zero lies in some `Ioo (τ n) (τ (n+1))`, and likewise for `x < 0`.

```lean
theorem boundaryExtension_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ0 : φ 0 = 1) (h : BoundaryArcStatement p φ W) (hc : CornerLimitStatement p φ W) :
    BoundaryExtensionStatement p W
```

(c) Request from Group B (`PowerIdentity` or `LocalCauchy`): a theorem
`cornerLimit_of_localExpansion` deriving `CornerLimitStatement p φ W` for `0 < p < 1` from
`LocalExpansionSmallStatement p φ τ` at every nonzero real zero τ, of either sign, together with
`IsNormalizedPrimitive`. Lemma 3.2 is stated in the tex only for positive zeros; the Lean
statement already says "at a real zero". Record in STATUS that `ConformalDataStatement`
is then assembled from Group B's statements, `conformalImage_of_boundary`,
`boundaryExtension_of_boundaryArc` and `cornerLimit_of_localExpansion`.

**R3 (minor, `ImageDomain`): make `FrontierImageDomainStatement` true as written** (compiled in
`hm.lean`):

```lean
def FrontierImageDomainStatement (p : ℝ) : Prop :=
  0 < p → ∀ w ∈ frontier (imageDomain p), ∃ n : ℕ,
    ∃ θ ∈ closure (arcRange p n) ∩ Ioo 0 Real.pi,
      w = arcPoint p n θ ∨ w = reflectHalf (arcPoint p n θ)
```

**R4 (minor, `Uniqueness`): drop `hM` from `uniqueExtremal_of_inputs`.** Remove the binder
`(hM : 0 < extremalValue p)` and replace `hM.ne'` in the proof by
`(hφ.extremalValue_pos hp).ne'` (compiled in `hm.lean`).

**R5 (minor, docstrings and citations):**
- `AreaInequalityInput`: replace "area theorem" with "area formula for univalent maps of `𝔻`
  (`area f(𝔻) = π Σ n |a_n|²`)", and check the section numbers.
- `ConformalEquivalenceInput`: add "the inverse of an injective holomorphic map is holomorphic
  (Rudin, *RCA*, Thm 10.33, numbering to be checked)".
- `ExtremalExistenceInput`, `UniquenessOneLeInput`: give the full [LevinLubinsky] reference, and
  reconcile the attribution of `p = 1` with the paper.
- `UnimodularParsevalInput`: sharpen the reference (Garnett, Ch. II).
- `CauchyGExpansionStatement`: state the intended hypotheses (`IsExtremal p φ`, `φ` even).

**R6 (minor, guides):**
- `Uniqueness.md` §5: the optional proof of `ConformalEquivalenceInput` also needs
  "injective holomorphic ⇒ `f' ≠ 0`", which a grep did not find in Mathlib.
- `BoundarySurjectivity.md` §5: raise the estimate to 450–600 lines.
- `ConformalImage.md` and `Uniqueness.md`: say explicitly that `p = 2` checks the chain behind
  Theorem 3.6 but not the uniqueness chain.

## Verdicts on `staging/C.md`

- **C1 — CONFIRMED.** Put `s = v + π(1+pn) ∈ (0, π)` for `v` in the strip of `S_n^+`. The
  printed argument is `π(1+pn) - v = 2π(1+pn) - s`, so the printed profile is
  `sin(2πpn - s) = -sin(s - 2πpn)`. This is negative for `n = 0` at every `p`, so the printed
  `S_0^+` is empty. It agrees with the corrected `sin s` for all `s` only when
  `pn ∈ ℤ + 1/2`. The corrected profile matches (3.17)–(3.18) with Lemma 3.5 (`v = -πpn - θ`)
  and is the reflection of the printed (correct) `S_n^-`. For `p = 2` the complement of `Ψ_2(ℍ)` is exactly
  `⋃_k S_k^+` with profile `sin(v + π)`. With `e^w = ρe^{iv}`, `Ψ_2(ℍ) = {|1 - 2ie^w| > 1}
  = {e^u > -sin v}`. Numerically (`p2.py`), `Ψ_2(x + i0)` satisfies `u = log sin(v + π(1+2n))`
  to 6 digits, while the printed argument gives `sin < 0`.
- **C2 — CONFIRMED.** Lemma 3.7 assumes `F(ℍ) ⊆ D`, and the paper only describes boundary values.
  The proposed repair (boundary cluster values are not attained by an injective open map;
  connectedness; `Ψ_p(iε)` in the strip) is correct and is proved in Lean (`mapsTo_imageDomain`).
  It needs the converse boundary correspondence, that every point of `∂Δ_p` is a cluster value
  at a real point. Add that to the NB text.
- **C3 — CONFIRMED (gap in rigor, not an error).** The counterexample `T(z) = z/(1+κz)` is an
  automorphism of `ℍ` (`det = 1`) with `T(0) = 0`, `T'(0) = 1`, and `W∘T = log z + O(z)`. The
  proposed argument is the one proved in Lean. Add one point to the NB: the modulus statement
  "`W_p(x) → ∞`" does not exclude `T⁻¹(∞) = 0`, because `|W̃_p(z)| → ∞` as `z → 0` as well
  (`Re → -∞`). What separates `0` from `∞` is that `Im W̃_p = arg z + o(1)` stays bounded near
  `0`, whereas `Im W_p` is unbounded below near `∞`. The classification
  `Aut ℍ = PSL₂(ℝ)` and the step "`T` is a bijection of `ℍ`, not just a self-map" should also
  be mentioned.
- **C4 — CONFIRMED.** I recomputed the formula `V = π(2+pn) - θ_p` on `(τ_{-n-1}, τ_{-n})`, and
  it reproduces the paper's `V^±(τ_{-n}) = π - V^∓(τ_n)` for all `n ≥ 0`. Add to the NB that
  Lemma 3.2 (tex 423, "Let `τ` be a positive zero") must be stated for zeros of either sign;
  the proof is unchanged.
- **C5 — CONFIRMED (clarification).** By Plemelj, `∫|φ|^p/(x - z) → PV∫|φ|^p/x + iπ|φ(0)|^p` as
  `z → 0` in `ℍ`. Evenness, established two lines earlier at tex 705, kills the principal value.
  Check: `G_2 = z + iπz² + O(z³)`.
- **C6 — CONFIRMED.** Both simplifications are proved in Lean: `normalizedPrimitive_neg_conj`
  without (4.3), and `im_shiftedMap_I_mul` without (4.1). Note that the paper's own route to (4.4)
  through (4.3) also needs `arg G_p(iy) = π/2`, which comes from (4.2), so (4.2) is used anyway.
- **C7 — CONFIRMED,** with the terminology caveat of m4: the paper says "area formula",
  correctly; the Lean docstring says "area theorem". The argument of Lemma 3.7 is correct.
- **C8 — CONFIRMED, but as a clarification rather than a gap.** Openness and simple connectivity
  of `Δ_p` are easy and proved in Lean. Extend the NB to `Σ_p` (tex 977), where Lemma 3.7 is
  applied "completely analogously" (see N2).
- **C9 — CONFIRMED.** All four were located, at the same line numbers in the original: tex 543
  (`θ^-(0) = V^+(0) = π` should read `V^-(0)`), tex 638 (legend "complement of `D_p`"), tex 651
  ("conformal map `L`") and tex 697 ("Hilbert transform `G̃_p`").

Counts: 9 CONFIRMED, 0 REFUTED, 0 UNCLEAR. C3 and C8 are confirmed with changed kind or
emphasis, and C2, C3, C4 and C8 with additions to the NB text.

## New NB candidates

```
NB-candidate: Continuity of Ψ_p at the zeros is used in §4 and needs (3.6)
Location: §4, proof of Theorem 1.1, tex 701; Lemma 3.2 (3.6), tex 425
Kind: gap
Text: The argument that T fixes ∞ (and then b = 0) uses that Ψ̃_p has a finite limit at every
real x ≠ 0, including the zeros of φ̃_p, for unrestricted approach in ℍ. This is where p < 1
enters. Add after "T fixes ∞": "For 0 < p < 1, (3.6) gives |G_p(τ+η)| ≥ c|η|^p near every zero
τ (Lemma 3.2 holds for zeros of either sign, with the same proof), so W_p' = 𝓜_p/G_p = O(|η|^{-p})
is integrable and W_p extends continuously to τ; the zeros are mapped to the corners of ∂Δ_p."
```

```
NB-candidate: Hypotheses of Lemma 3.7 for Υ_p
Location: §6.1, tex 975–977 ("The remaining part of the analysis is completely analogous")
Kind: clarification
Text: To apply Lemma 3.7 to Υ_p one needs:
- Σ_p open (the pockets form a locally finite family);
- Σ_p simply connected (Σ_p + t ⊆ Σ_p for t ≥ 0, and Re w > 0 ⇒ w ∈ Σ_p, so Σ_p is
  contractible);
- Σ_p ≠ ℂ (−iπ/2 ∉ Σ_p);
- Υ_p(ℍ) ⊆ Σ_p, as in C2;
- the arcs u = log sin θ, v = −pnπ − θ, π/2(1 − min(1,p)) < θ < π/2(1 + min(1,p)), lie on ∂Σ_p
  for every n ∈ ℤ: at the same height, every other pocket has a parameter θ' = θ + πp(n − m)
  at least as far from π/2.
State these in one sentence. (This may duplicate a PeriodicMap NB.)
```

```
NB-candidate: From W_p = W̃_p to φ_p = φ̃_p
Location: §4, tex 698–699
Kind: clarification
Text: "G_p = G̃_p by construction, and so φ_p = φ̃_p by (3.14)" uses 𝓜_p ≠ 0 (to get G_p from
W_p' = 𝓜_p/G_p). It also uses that (3.14) determines φ_p only up to the branch of φ_p^p:
p(log φ_p − log φ̃_p) is continuous on ℍ with values in 2πiℤ and tends to 0 at 0, hence vanishes,
and φ_p = φ̃_p on ℍ, hence everywhere. (Recorded in the Uniqueness guide but missing from the
staging list.)
```
