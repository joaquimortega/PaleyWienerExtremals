/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary
public import PWExtremals.Proofs.EndpointIntegrabilityAux

/-!
# Convergence of the zero series on the boundary circle (Section 9, Theorem 1.4)

Proof of `EndpointIntegrabilityStatement` (notebook NB-090): for `2/p = N ∈ ℕ` and Herglotz data
`m` of the zeros of the extremal function (`HerglotzZeroData p τ m`),
`∫_{-c}^{c} m(x)/(c - x) dx < ∞`, `c = 1/p - 1/2`. By `herglotzRadius` this is the convergence
of the zero series of Theorem 1.4 on the circle `|w| = 2p/(2 - p)`, which the source asserts
without proof (tex lines 199, 1329–1330).

The argument is soft: no local analysis of `μ_p` at the endpoint `c` is needed. Write
`M(z) = z + π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx` (`herglotzMap c m`).

1. In the resonant case the phase map is an odd Laurent series,
   `ϱ_p(w) = w - c + ∑_k c_k w^{-2k-1}` on `{Re w > a_p, Im w > 0}` (equations (6.5)–(6.6) with
   `K ≡ 0`), and `ϱ_p(τ_n) = n` (`exists_resonant_laurent`).
2. Hence `M(s_n) + ℓ(1/M(s_n)) = s_n` for large `n`, with `ℓ(v) = ∑_k c_k v^{2k+1}`, and the
   identity theorem at `∞` gives `ϱ_p(M(z)) = z - c` for `Re z` large, i.e.
   `Ψ_p(M(z)) = Υ_p(z - c)`; by the identity theorem on `ℍ` this holds on all of `ℍ`
   (`shiftedMap_herglotzMap_eq`). So `M = μ_p`, from the values `M(s_n) = τ_n` alone.
3. `M` has no zero on `(c, c + 1)`: at a zero `x₀`, `Ψ_p(M(z)) = log M(z) + O(1) → ∞` as
   `z → x₀`, while `Υ_p(z - c)` has a finite limit, a point of the boundary arc of `S_0^+`
   (`herglotzMap_ne_zero`).
4. `M(c + 1) = τ_1 > 0`, so `M > 0` on `(c, c + 1)` by the intermediate value theorem, i.e.
   `π⁻¹ ∫ m(t)/(x - t) dt = x - M(x) < x` there, and the integrability follows by letting
   `x ↓ c` (`EndpointIntegrabilityAux.integrableOn_of_re_nonneg`).

The statement itself has no literature hypotheses, so it cannot be proved as it stands: nothing
is known about an extremal function without the inputs of §§2–6. `endpointIntegrability` takes
the literature inputs `LiteratureInputs p`, `SchwarzReflectionInput` and the uniqueness of the
extremal (Theorem 1.1, used for the evenness of `φ_p`), as `zeroExpansion_of_inputs` does;
`endpointIntegrability_of_literature` takes the literature inputs of `theorem13_of_literature'`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology MainAssemblyAux

namespace EndpointIntegrabilityAux

/-- The resonant case of (6.5)–(6.6) for the phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p`, `2/p ∈ ℕ`: with
`a = a_p` the point of Lemma 6.3, `ϱ_p(z) = z + 1/2 - 1/p + ∑_k c_k z^{-2k-1}` on
`{Re z > a, Im z > 0}` (the correction term `K` vanishes since `Re ϱ_p(it) = 1/2 - 1/p`), and
`τ_n + ∑_k c_k τ_n^{-2k-1} = s_n` at the zeros `τ_n > a + 1` (the boundary value `ϱ_p(τ_n) = n`
of `PhaseRealBoundaryStatement` and the continuity of the Laurent series). -/
theorem exists_resonant_laurent {p : ℝ} (hp : 0 < p) (hN : ∃ N : ℕ, 2 / p = N)
    (hI : LiteratureInputs p) (hS : SchwarzReflectionInput) {φ W : ℂ → ℂ} {τ : ℕ → ℝ}
    (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z) (hτ : ZeroEnumeration φ τ)
    (hW : IsNormalizedPrimitive p φ W) :
    ∃ (a : ℝ) (cf : ℕ → ℝ), 0 < a ∧
      (∀ r > a, Summable fun k : ℕ ↦ |cf k| / r ^ (2 * k + 1)) ∧
      {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W ∧
      (∀ z : ℂ, 0 < z.im → a < z.re →
        phaseMap p W (periodicUpsilon p) z = z + 1 / 2 - 1 / p + oddSeries cf z⁻¹) ∧
      ∀ n : ℕ, 1 ≤ n → a + 1 < τ n →
        (τ n : ℂ) + oddSeries cf (τ n : ℂ)⁻¹ = (referenceZero p n : ℝ) := by
  have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hcorr := correctionLimit_of_inputs hp hI hφ
  have hΥ := upsilonExists p hp
  have hImg := periodicImage_upsilon hp hI
  have hRB := phaseRealBoundary_of_inputs hp hI
  obtain ⟨a, ha, htip⟩ := tipPreimage_of_inputs hp hI hp φ W hφ hev hW hCI
  have hρ₀ := isPhaseMap_phaseMap (W := W) hImg
  obtain ⟨ω, cf, -, hωdef, -, hsum, hρ⟩ := phaseSplitting_of_inputs hp hI hS hRB hp φ W _
    (phaseMap p W (periodicUpsilon p)) a hφ hev hW hcorr hCI hax hΥ hImg hρ₀ ha htip
  have hquad := phaseDomainQuadrant p hp φ W a hφ hev hW hCI hax ha htip
  have hω0 : ∀ t > a, ω t = 0 := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have hmem : (t : ℂ) * I ∈ phaseDomain p W :=
      hquad ⟨by simp, by simpa using ht0, by simpa [abs_of_pos ht0] using ht.le⟩
    rw [hωdef t ht, phaseAxisResonant p hp hN W _ (phaseMap p W (periodicUpsilon p)) hax hΥ hρ₀
      t ht0 hmem, sub_self]
  have hK : ∀ z, phaseCorrectionK a ω z = 0 := by
    intro z
    rw [phaseCorrectionK, setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℂ))
      (fun t ht ↦ by simp [hω0 t ht]), integral_zero, mul_zero]
  have hform : ∀ z : ℂ, 0 < z.im → a < z.re →
      phaseMap p W (periodicUpsilon p) z = z + 1 / 2 - 1 / p + oddSeries cf z⁻¹ := by
    intro z hz hza
    rw [hρ z hz hza, hK, add_zero, oddSeries_inv]
  refine ⟨a, cf, ha, hsum, hquad, hform, fun n hn hτn ↦ ?_⟩
  have hr : 0 < a + 1 := by linarith
  have hτa : a < τ n := by linarith
  obtain ⟨r, hr', hrn⟩ := hRB hp φ W _ (phaseMap p W (periodicUpsilon p)) a τ hφ hev hτ hW
    hcorr hCI hax hΥ hImg hρ₀ ha htip (τ n) hτa
  rw [hrn n hn rfl] at hr'
  have hτ0 : (τ n : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have hball : (τ n : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) (a + 1)⁻¹ := by
    rw [mem_ball_zero_iff, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_strictAnti₀ hr hτn
  have hℓc : ContinuousAt (oddSeries cf) (τ n : ℂ)⁻¹ :=
    ((differentiableOn_oddSeries (hsum (a + 1) (by linarith))).differentiableAt
      (Metric.isOpen_ball.mem_nhds hball)).continuousAt
  have hgc : ContinuousAt (fun z : ℂ ↦ z + 1 / 2 - 1 / p + oddSeries cf z⁻¹) (τ n : ℂ) :=
    ((continuousAt_id.add continuousAt_const).sub continuousAt_const).add
      (ContinuousAt.comp hℓc (continuousAt_inv₀ hτ0))
  have hEv : (fun z : ℂ ↦ z + 1 / 2 - 1 / p + oddSeries cf z⁻¹)
      =ᶠ[𝓝[upperHalfPlane] (τ n : ℂ)] phaseMap p W (periodicUpsilon p) := by
    have hra : {z : ℂ | a < z.re} ∈ 𝓝 (τ n : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hτa)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hra] with z hz hz'
    exact (hform z hz hz').symm
  have := nhdsWithin_upperHalfPlane_neBot (τ n)
  have huniq := tendsto_nhds_unique ((hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' hEv) hr'
  simp only [referenceZero]
  push_cast at huniq ⊢
  linear_combination huniq

/-- **The Herglotz map is `μ_p`.** For `2/p ∈ ℕ` and Herglotz data `m` of the zeros
(`M(s_n) = τ_n` for `n ≥ 1`), the map `M = herglotzMap c m` satisfies
`Ψ_p(M(z)) = Υ_p(z - c)` on `ℍ`, `c = 1/p - 1/2`; that is, `M = Ψ_p⁻¹ ∘ Υ_p(· - c) = μ_p`.
Proof: `ϱ_p(M(z)) = z - c` near `∞` by the identity theorem at `∞`
(`exists_forall_eq_of_interpolation`), then the identity theorem on `ℍ`. -/
theorem shiftedMap_herglotzMap_eq {p : ℝ} (hp : 0 < p) (hN : ∃ N : ℕ, 2 / p = N)
    (hI : LiteratureInputs p) (hS : SchwarzReflectionInput) {φ W : ℂ → ℂ} {τ : ℕ → ℝ}
    {m : ℝ → ℝ} (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z) (hτ : ZeroEnumeration φ τ)
    (hW : IsNormalizedPrimitive p φ W) (hc : 0 < herglotzHalfWidth p)
    (hm : HerglotzZeroData p τ m) :
    ∀ z ∈ upperHalfPlane, shiftedMap p W (herglotzMap (herglotzHalfWidth p) m z) =
      periodicUpsilon p (z - (herglotzHalfWidth p : ℝ)) := by
  have hmc := hm.continuousOn
  have hnn := ZeroExpansionAux.nonneg_of_continuousOn hc hmc hm.pos
  obtain ⟨a, cf, ha, hsum, hquad, hform, hinterp⟩ :=
    exists_resonant_laurent hp hN hI hS hφ hev hτ hW
  have hΥ := upsilonExists p hp
  have hρ₀ := isPhaseMap_phaseMap (W := W) (periodicImage_upsilon hp hI)
  have hval : ∀ n : ℕ, 1 ≤ n →
      herglotzMap (herglotzHalfWidth p) m (referenceZero p n : ℝ) = (τ n : ℝ) := by
    intro n hn
    rw [herglotzMap_ofReal, ← hm.eq n hn]
  have htend : Tendsto τ atTop atTop :=
    hτ.tendsto_atTop hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero)
  have hint : ∀ᶠ n in atTop,
      oddSeries cf (herglotzMap (herglotzHalfWidth p) m (referenceZero p n : ℝ))⁻¹ =
        (referenceZero p n : ℝ) - herglotzMap (herglotzHalfWidth p) m (referenceZero p n : ℝ) := by
    filter_upwards [htend.eventually_gt_atTop (a + 1), eventually_ge_atTop 1] with n hn hn1
    rw [hval n hn1]
    linear_combination hinterp n hn1 hn
  have ha1 : 0 < a + 1 := by linarith
  obtain ⟨R, hR⟩ := exists_forall_eq_of_interpolation hc.le hmc (inv_pos.2 ha1)
    (differentiableOn_oddSeries (hsum (a + 1) (by linarith))) (oddSeries_zero cf)
    (ZeroExpansionAux.tendsto_referenceZero p) hint
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hmc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by linarith, hc.le⟩)
  have hK0 : 0 ≤ 2 * herglotzHalfWidth p * B / Real.pi := by positivity
  -- the identity on a quarter plane
  have hquarter : ∀ z : ℂ, 0 < z.im →
      max R (max (herglotzHalfWidth p + 1) (a + 2 * herglotzHalfWidth p * B / Real.pi)) < z.re →
      shiftedMap p W (herglotzMap (herglotzHalfWidth p) m z) =
        periodicUpsilon p (z - (herglotzHalfWidth p : ℝ)) := by
    intro z hzim hzre
    have hnorm : z.re ≤ ‖z‖ := (le_abs_self _).trans (abs_re_le_norm z)
    have h1 : R < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) (hzre.trans_le hnorm)
    have h2 : herglotzHalfWidth p + 1 < ‖z‖ :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hzre.trans_le hnorm)
    have h3 : a + 2 * herglotzHalfWidth p * B / Real.pi < z.re :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hzre
    have hD : ‖cauchyD (herglotzHalfWidth p) m z‖ ≤ 2 * herglotzHalfWidth p * B / Real.pi := by
      refine (norm_cauchyD_le hc.le hB (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hwim : 0 < (herglotzMap (herglotzHalfWidth p) m z).im :=
      herglotzMap_mem_upperHalfPlane hc.le hmc hnn hzim
    have hwre : a < (herglotzMap (herglotzHalfWidth p) m z).re := by
      have h4 : |(cauchyD (herglotzHalfWidth p) m z).re| ≤ ‖cauchyD (herglotzHalfWidth p) m z‖ :=
        abs_re_le_norm _
      rw [herglotzMap, add_re]
      linarith [neg_abs_le (cauchyD (herglotzHalfWidth p) m z).re]
    have hwΩ : herglotzMap (herglotzHalfWidth p) m z ∈ phaseDomain p W :=
      hquad ⟨by linarith, hwim, by
        linarith [(le_abs_self _).trans (abs_re_le_norm (herglotzMap (herglotzHalfWidth p) m z))]⟩
    have hρw : phaseMap p W (periodicUpsilon p) (herglotzMap (herglotzHalfWidth p) m z) =
        z - (herglotzHalfWidth p : ℝ) := by
      rw [hform _ hwim hwre, hR z h1, herglotzHalfWidth]
      push_cast
      ring
    rw [← hρ₀.comp_eq _ hwΩ, hρw]
  -- the identity theorem on `ℍ`
  have hf : DifferentiableOn ℂ
      (fun z ↦ shiftedMap p W (herglotzMap (herglotzHalfWidth p) m z)) upperHalfPlane := by
    intro z hz
    exact ((hW.differentiableOn_shiftedMap.differentiableAt (isOpen_upperHalfPlane.mem_nhds
      (herglotzMap_mem_upperHalfPlane hc.le hmc hnn hz))).comp z
      (differentiableAt_herglotzMap_of_im_pos hc.le hmc hz)).differentiableWithinAt
  have hg : DifferentiableOn ℂ
      (fun z ↦ periodicUpsilon p (z - (herglotzHalfWidth p : ℝ))) upperHalfPlane := by
    intro z hz
    have hz' : z - (herglotzHalfWidth p : ℝ) ∈ upperHalfPlane := by
      have hz0 : 0 < z.im := hz
      change 0 < (z - (herglotzHalfWidth p : ℝ)).im
      simpa using hz0
    exact ((hΥ.hasDerivAt _ hz').differentiableAt.comp z
      (differentiableAt_id.sub_const _)).differentiableWithinAt
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ,
      R' = max R (max (herglotzHalfWidth p + 1) (a + 2 * herglotzHalfWidth p * B / Real.pi)) :=
    ⟨_, rfl⟩
  rw [← hR'] at hquarter
  have hz₀mem : ((R' + 1 : ℝ) : ℂ) + I ∈ upperHalfPlane := by
    change 0 < (((R' + 1 : ℝ) : ℂ) + I).im
    simp
  have hopen : {z : ℂ | 0 < z.im ∧ R' < z.re} ∈ 𝓝 (((R' + 1 : ℝ) : ℂ) + I) := by
    refine ((isOpen_lt continuous_const continuous_im).inter
      (isOpen_lt continuous_const continuous_re)).mem_nhds ⟨?_, ?_⟩ <;> simp
  have hEq := (hf.analyticOnNhd isOpen_upperHalfPlane).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_upperHalfPlane) isPreconnected_upperHalfPlane hz₀mem
    (Filter.eventually_of_mem hopen fun z hz ↦ hquarter z hz.1 hz.2)
  exact fun z hz ↦ hEq hz

/-- If `Ψ_p(M(z)) = Υ_p(z - c)` on `ℍ`, then the Herglotz map `M` has no zero on `(c, c + 1)`.
At a zero `x₀`, `M(z) → 0` inside `ℍ` as `z → x₀`, so `W_p(M(z)) - log M(z) → 0` by the
normalization of `W_p`, while `Υ_p(z - c)` has a finite limit (a point of the boundary arc of
`S_0^+`, `periodicBoundaryArc`); then `log M(z)` converges and `M(z)` cannot tend to `0`. -/
theorem herglotzMap_ne_zero {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) {c : ℝ} {m : ℝ → ℝ} (hc : 0 ≤ c)
    (hm : ContinuousOn m (Icc (-c) c)) (hnn : ∀ x ∈ Icc (-c) c, 0 ≤ m x)
    (hEq : ∀ z ∈ upperHalfPlane,
      shiftedMap p W (herglotzMap c m z) = periodicUpsilon p (z - (c : ℝ))) :
    ∀ x ∈ Ioo c (c + 1), herglotzMap c m x ≠ 0 := by
  intro x hx h0
  have hxn : c < ‖(x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hx.1.trans_le (le_abs_self x)
  have hT0 : Tendsto (herglotzMap c m) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 0) := by
    have h := (differentiableAt_herglotzMap_of_lt_norm hc hm hxn).continuousAt.tendsto
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (herglotzMap c m) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝[upperHalfPlane] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hT0, eventually_nhdsWithin_of_forall fun z hz ↦
      herglotzMap_mem_upperHalfPlane hc hm hnn hz⟩
  have h1 := hW.tendsto_sub_log.comp hT
  -- the finite boundary value of `Υ_p` at `x - c ∈ (0, 1)`
  obtain ⟨θ, -, -, -, hθ⟩ := periodicBoundaryArc p hp _ (upsilonExists p hp) 0
  have hy : x - c ∈ Ioo (((0 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) + 1) := by
    rw [Int.cast_zero, zero_add]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hshift : Tendsto (fun z : ℂ ↦ z - (c : ℝ)) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝[upperHalfPlane] ((x - c : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
    · have hcont : Continuous fun z : ℂ ↦ z - (c : ℝ) := by fun_prop
      have h := hcont.tendsto (x : ℂ)
      rw [← ofReal_sub] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have hz0 : 0 < z.im := hz
      change 0 < (z - (c : ℝ)).im
      simpa using hz0
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℂ, Tendsto (fun z : ℂ ↦ periodicUpsilon p (z - (c : ℝ)))
      (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w₀) := ⟨_, (hθ (x - c) hy).comp hshift⟩
  have hlog : Tendsto (fun z ↦ Complex.log (herglotzMap c m z)) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (w₀ + (Real.log (extremalValue p / Real.pi) : ℂ) - 0)) := by
    refine ((hw₀.add_const ((Real.log (extremalValue p / Real.pi) : ℝ) : ℂ)).sub h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have e := hEq z hz
    rw [shiftedMap] at e
    simp only [Function.comp_apply]
    rw [← e]
    ring
  have hT' : Tendsto (herglotzMap c m) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (Complex.exp (w₀ + (Real.log (extremalValue p / Real.pi) : ℂ) - 0))) := by
    refine ((Complex.continuous_exp.tendsto _).comp hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : herglotzMap c m z ≠ 0 := fun h ↦ by
      have him : 0 < (herglotzMap c m z).im := herglotzMap_mem_upperHalfPlane hc hm hnn hz
      rw [h] at him
      simp at him
    simp only [Function.comp_apply]
    exact Complex.exp_log hne
  have := nhdsWithin_upperHalfPlane_neBot x
  exact Complex.exp_ne_zero _ (tendsto_nhds_unique hT' hT0)

end EndpointIntegrabilityAux

open EndpointIntegrabilityAux

/-- **Convergence on the boundary circle** (`EndpointIntegrabilityStatement`, the gap NB-090 of
Theorem 1.4): for `2/p ∈ ℕ` and Herglotz data `m` of the zeros of the extremal function,
`∫_{-c}^{c} m(x)/(c - x) dx < ∞`, `c = 1/p - 1/2`. The Herglotz map `M` of `m` is `μ_p`
(`shiftedMap_herglotzMap_eq`), it has no zero on `(c, c + 1)` (`herglotzMap_ne_zero`) and
`M(c + 1) = τ_1 > 0`, so `0 < M(x) = x - π⁻¹ ∫ m(t)/(x - t) dt` for `c < x < c + 1`
(`integrableOn_of_re_nonneg`). For `p = 2` the interval `(-c, c)` is empty.

Hypotheses beyond the statement: the literature inputs `LiteratureInputs p` of §§2–6, the
Schwarz reflection principle and the uniqueness of the extremal (Theorem 1.1, for the evenness
of `φ_p`), as in `MainAssemblyAux.zeroExpansion_of_inputs`. -/
theorem endpointIntegrability {p : ℝ} (hI : LiteratureInputs p) (hS : SchwarzReflectionInput)
    (hU : UniqueExtremal p) : EndpointIntegrabilityStatement p := by
  intro φ τ m hp hN hφ hτ hm
  rcases le_or_gt (herglotzHalfWidth p) 0 with hc | hc
  · rw [Ioo_eq_empty (by linarith)]
    exact integrableOn_empty
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have hmc := hm.continuousOn
  have hnn := ZeroExpansionAux.nonneg_of_continuousOn hc hmc hm.pos
  have hEq := shiftedMap_herglotzMap_eq hp hN hI hS hφ (hU.even hφ) hτ hW hc hm
  have hne := herglotzMap_ne_zero hp hW hc.le hmc hnn hEq
  have h1 : 0 < (herglotzMap (herglotzHalfWidth p) m ((herglotzHalfWidth p + 1 : ℝ) : ℂ)).re := by
    have e : referenceZero p 1 = herglotzHalfWidth p + 1 := by
      unfold referenceZero herglotzHalfWidth
      push_cast
      ring
    have hτ1 : τ 0 < τ 1 := hτ.strictMono one_pos
    rw [hτ.zero_eq] at hτ1
    rw [herglotzMap_ofReal, ofReal_re, ← e, ← hm.eq 1 le_rfl]
    exact hτ1
  exact integrableOn_of_re_nonneg hc hmc hnn (herglotzMap_re_nonneg hc.le hmc hne h1)

/-- `EndpointIntegrabilityStatement p` for every `p`, from the literature inputs of
`theorem13_of_literature'` alone (no open target): the uniqueness of the extremal is
`theorem11_of_literature`. This fills the hypothesis `hEI` of `theorem14_of_literature'`. -/
theorem endpointIntegrability_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput) :
    ∀ p : ℝ, EndpointIntegrabilityStatement p := by
  intro p φ τ m hp
  have hU := theorem11_of_literature hex hge hE (fun p hp _ ↦ hM p hp) (fun p hp _ ↦ hO p hp)
    hCL hR hB hhad hRM hUP hAI p hp
  exact endpointIntegrability ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩ hS hU
    φ τ m hp

end PWExtremals
