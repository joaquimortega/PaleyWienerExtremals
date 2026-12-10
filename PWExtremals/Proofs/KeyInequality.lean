/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.KeyInequalityAux

/-!
# Lemma 5.3: the key inequality (5.7) (§5.3)

Proof of `KeyInequalityStatement` (Lemma 5.3, inequality (5.7) `eq:keyin`, tex lines 832–921):
for `τ_n < x < x' < τ_{n+1}` with `arg G_p(x + i0) + arg G_p(x' + i0) = π`,
`|G_p(x' + i0)|/x' < |G_p(x + i0)|/x`.

With `θ = arg g(x)`, `θ' = arg g(x') = π - θ > π/2`, the boundary points
`w_+ = Ψ_p(x) = arcPoint p n θ` and `w_- = Ψ_p(x') = arcPoint p n θ'` of `S_n^+` are exchanged
by the reflection `R_n` in the line `v = χ_n`, and `w_-` lies below that line.

* `J = Q ∘ R_n - Q > 0` on `Ω_n` (`KeyInequalityAux.reflJ_nonneg`, from the extended minimum
  principle, and `KeyInequalityAux.reflJ_pos`).
* Near `w_-`, `J` is the imaginary part of the holomorphic function
  `F = π⁻¹ (-conj (log E_+ ∘ R_n) - log E_-)`, where `E_±` are the holomorphic extensions of
  `Ψ_p⁻¹` across the arc at `w_±` (`KeyInequalityAux.exists_local_inverse`). `Im F(w_-) = 0`
  and `F'(w_-) = π⁻¹ e^{iθ'} (|g(x)|/(𝓜_p x) - |g(x')|/(𝓜_p x'))`.
* The chart `ζ ↦ -log ζ - iπpn` (`KeyInequalityAux.arcChart`) maps a disc tangent from below
  to the line `Im ζ = 1` at `ζ_0 = cot θ' + i` into `Ω_n`. Hopf's lemma in that disc
  (`HopfLemmaInput`, the lower Harnack inequality) gives a positive lower bound `κ` for the
  derivative of `Im F ∘ arcChart` at `ζ_0` in the direction `-i r`, which equals
  `π⁻¹ r sin θ' (|g(x)|/(𝓜_p x) - |g(x')|/(𝓜_p x'))`.

## Main results

* `keyInequality`: `KeyInequalityStatement p` for every `p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace KeyInequalityAux

variable {p : ℝ} {φ : ℂ → ℂ} {τ : ℕ → ℝ} {g : ℝ → ℂ}

/-! ### The boundary argument on `(τ_n, τ_{n+1})` -/

/-- `Im G_p(x + i0) > 0` between consecutive positive zeros. -/
theorem im_pos_of_mem_Ioo (hZ : ZeroEnumeration φ τ) (hD : BoundaryArgumentData p φ τ g)
    {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (τ n) (τ (n + 1))) : 0 < (g x).im := by
  obtain ⟨hx0, hφx⟩ := hZ.pos_ne_zero_of_mem_Ioo hx
  rw [hD.im_eq]
  have : 0 < ‖φ x‖ := norm_pos_iff.2 hφx
  positivity

/-- `θ = arg G_p(· + i0)` is strictly increasing on `(τ_n, τ_{n+1})`, `n ≥ 1`. -/
theorem strictMonoOn_arg (hM : 0 < extremalValue p) (hZ : ZeroEnumeration φ τ)
    (hD : BoundaryArgumentData p φ τ g) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun t ↦ arg (g t)) (Ioo (τ n) (τ (n + 1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx ↦ (hD.hasDerivAt_arg n hn x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hD.hasDerivAt_arg n hn x hx).deriv]
  have him := im_pos_of_mem_Ioo hZ hD hx
  have hg : 0 < ‖g x‖ := norm_pos_iff.2 fun h ↦ by
    rw [h] at him
    simp at him
  positivity

/-- On `(τ_n, τ_{n+1})`, `n ≥ 1`, the boundary argument stays strictly inside the parameter
range of the arc of `∂S_n^+` on `∂Δ_p`. -/
theorem arg_mem_arcRange (hM : 0 < extremalValue p) (hZ : ZeroEnumeration φ τ)
    (hD : BoundaryArgumentData p φ τ g) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (τ n) (τ (n + 1))) : arg (g x) ∈ arcRange p n := by
  have hmono := strictMonoOn_arg hM hZ hD hn
  have hn0 : n ≠ 0 := by omega
  simp only [arcRange, hn0, ↓reduceIte, mem_Ioo]
  constructor
  · set t₀ := (τ n + x) / 2
    have ht₀ : t₀ ∈ Ioo (τ n) (τ (n + 1)) := ⟨by simp only [t₀]; linarith [hx.1],
      by simp only [t₀]; linarith [hx.1, hx.2]⟩
    have h1 : Real.pi / 2 * (1 - min 1 p) ≤ arg (g t₀) := by
      refine le_of_tendsto (hD.tendsto_left n hn) ?_
      filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
      exact (hmono ⟨ht.1, ht.2.trans ht₀.2⟩ ht₀ ht.2).le
    exact h1.trans_lt (hmono ht₀ hx (by simp only [t₀]; linarith [hx.1]))
  · set t₀ := (x + τ (n + 1)) / 2
    have ht₀ : t₀ ∈ Ioo (τ n) (τ (n + 1)) := ⟨by simp only [t₀]; linarith [hx.1, hx.2],
      by simp only [t₀]; linarith [hx.2]⟩
    have h1 : arg (g t₀) ≤ Real.pi / 2 * (1 + min 1 p) := by
      refine ge_of_tendsto (hD.tendsto_right n hn) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
      exact (hmono ht₀ ⟨ht₀.1.trans ht.1, ht.2⟩ ht.1).le
    exact (hmono hx ht₀ (by simp only [t₀]; linarith [hx.2])).trans_le h1

/-! ### Auxiliary calculus -/

/-- A function with `h(0) = 0` and `h(t) ≥ κ t` on `(0, 1]` has derivative at least `κ` at
`0`. -/
theorem le_deriv_of_linear_lower_bound {h : ℝ → ℝ} {h' κ : ℝ} (hd : HasDerivAt h h' 0)
    (h0 : h 0 = 0) (hκ : ∀ t ∈ Ioc (0 : ℝ) 1, κ * t ≤ h t) : κ ≤ h' := by
  have h1 : Tendsto (slope h 0) (𝓝[>] 0) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun t (ht : 0 < t) ↦ ht.ne')
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  rw [slope_def_field, h0, sub_zero, sub_zero, le_div_iff₀ ht.1]
  exact hκ t ht

/-- The chart is analytic on the slit plane. -/
theorem analyticAt_arcChart (p : ℝ) (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    AnalyticAt ℂ (arcChart p n) ζ :=
  DifferentiableOn.analyticAt (s := slitPlane)
    (fun _ hz ↦ (hasDerivAt_arcChart p n hz).differentiableAt.differentiableWithinAt)
    (isOpen_slitPlane.mem_nhds hζ)

/-- The value of the normal derivative in Hopf's lemma: with `θ + θ' = π`,
`g = |g| e^{iθ}`, `g' = |g'| e^{iθ'}` and `ζ_0⁻¹ = sin θ' e^{-iθ'}`,
`π⁻¹ (-conj (g/(Mx)) - g'/(Mx')) · (-ζ_0⁻¹) · (-ir) = i π⁻¹ r sin θ' (|g|/(Mx) - |g'|/(Mx'))`. -/
theorem normal_derivative_eq {gx gx' ζ₀ : ℂ} {M x x' r : ℝ} (hM : M ≠ 0) (hx : x ≠ 0)
    (hx' : x' ≠ 0) (hsum : arg gx + arg gx' = Real.pi)
    (hζ : ζ₀⁻¹ = (Real.sin (arg gx') : ℂ) * Complex.exp (-((arg gx' : ℂ) * I))) :
    (Real.pi : ℂ)⁻¹ * (-(starRingEnd ℂ) (gx / M / x) - gx' / M / x') * (-ζ₀⁻¹) *
        (-(r : ℂ) * I) =
      ((Real.pi⁻¹ * r * Real.sin (arg gx') * (‖gx‖ / (M * x) - ‖gx'‖ / (M * x')) : ℝ) : ℂ) *
        I := by
  set e : ℂ := Complex.exp ((arg gx' : ℂ) * I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have h1 : gx' = (‖gx'‖ : ℂ) * e := (Complex.norm_mul_exp_arg_mul_I gx').symm
  have h2 : (starRingEnd ℂ) gx = -((‖gx‖ : ℂ) * e) := by
    have hθ : (arg gx : ℂ) = Real.pi - arg gx' := by
      rw [← Complex.ofReal_sub]
      congr 1
      linarith
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I gx]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, hθ, he]
    have : ((Real.pi : ℂ) - arg gx') * -I = (arg gx' : ℂ) * I + -(Real.pi * I) := by ring
    rw [this, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hx'c : (x' : ℂ) ≠ 0 := by exact_mod_cast hx'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hζ, Complex.exp_neg, ← he, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
    h2]
  nth_rewrite 1 [h1]
  push_cast
  field_simp

end KeyInequalityAux

open KeyInequalityAux

/-- **Lemma 5.3** (`KeyInequalityStatement`, inequality (5.7)). The reflection argument of
§5.3: `J = Q ∘ R_n - Q` is positive on `Ω_n` (extended minimum principle, open mapping and
identity theorems), and Hopf's lemma at the boundary point `Ψ_p(x')` of the lower half of the
arc of `∂S_n^+`, in the chart that straightens the arc, compares the normal derivatives of
`Q` at `Ψ_p(x')` and at its reflection `Ψ_p(x)`. The hypotheses `UniqueExtremal p`,
`Tendsto τ atTop atTop`, `RealSimpleZeros φ` and `PowerIdentity p φ W` are not used. -/
theorem keyInequality (p : ℝ) : KeyInequalityStatement p := by
  intro φ W τ g hp hφ _ hZ _ _ hW _ hconf hvert hD hcont hArc hArg hBC hHopf hEMP n hn x x' hx
    hxx' hx' hsum
  set M := extremalValue p
  have hM : 0 < M := hφ.extremalValue_pos hp
  have hxI : x ∈ Ioo (τ n) (τ (n + 1)) := ⟨hx, hxx'.trans hx'⟩
  have hx'I : x' ∈ Ioo (τ n) (τ (n + 1)) := ⟨hx.trans hxx', hx'⟩
  have hx0 : 0 < x := (hZ.pos_ne_zero_of_mem_Ioo hxI).1
  have hx'0 : 0 < x' := hx0.trans hxx'
  set θ := arg (g x) with hθ
  set θ' := arg (g x') with hθ'
  have hθθ' : θ < θ' := strictMonoOn_arg hM hZ hD hn hxI hx'I hxx'
  have hθ'half : Real.pi / 2 < θ' := by linarith
  have hθR : θ ∈ arcRange p n := arg_mem_arcRange hM hZ hD hn hxI
  have hθ'R : θ' ∈ arcRange p n := arg_mem_arcRange hM hZ hD hn hx'I
  obtain ⟨hθ'0, hθ'π⟩ := arcRange_subset p n hθ'R
  have hθeq : Real.pi - θ' = θ := by linarith
  -- the holomorphic extensions of `Ψ_p⁻¹` at `w_+` and `w_-`
  obtain ⟨Ep, hEpa, hEpx, hEpd, hEpe⟩ :=
    exists_local_inverse hp hφ hZ hW hconf hvert hD hcont hArc hBC hn hxI
  obtain ⟨Em, hEma, hEmx, hEmd, hEme⟩ :=
    exists_local_inverse hp hφ hZ hW hconf hvert hD hcont hArc hBC hn hx'I
  rw [← hθ] at hEpa hEpx hEpd hEpe
  rw [← hθ'] at hEma hEmx hEmd hEme
  set wm := arcPoint p n θ'
  set wp := arcPoint p n θ
  have hR : reflectChi p n wm = wp := by
    simp only [wm, wp]
    rw [reflectChi_arcPoint, hθeq]
  set Fe := reflDiff p n Ep Em
  have hRt : Tendsto (reflectChi p n) (𝓝 wm) (𝓝 wp) := by
    have := (continuous_reflectChi p n).tendsto wm
    rwa [hR] at this
  have hxs : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx0
  have hx's : (x' : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx'0
  have hEps : ∀ᶠ w in 𝓝 wp, Ep w ∈ slitPlane :=
    hEpa.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds (by rwa [hEpx]))
  have hEms : ∀ᶠ w in 𝓝 wm, Em w ∈ slitPlane :=
    hEma.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds (by rwa [hEmx]))
  have hEpdiff : ∀ᶠ w in 𝓝 wp, DifferentiableAt ℂ Ep w :=
    analyticAt_iff_eventually_differentiableAt.1 hEpa
  have hEmdiff : ∀ᶠ w in 𝓝 wm, DifferentiableAt ℂ Em w :=
    analyticAt_iff_eventually_differentiableAt.1 hEma
  -- `F` is analytic near `w_-`
  have hFd : ∀ᶠ w in 𝓝 wm, DifferentiableAt ℂ Fe w := by
    filter_upwards [hRt.eventually hEps, hRt.eventually hEpdiff, hEms, hEmdiff]
      with w h1 h2 h3 h4
    exact (hasDerivAt_reflDiff h2.hasDerivAt h1 h4.hasDerivAt h3).differentiableAt
  have hFa : ∀ᶠ w in 𝓝 wm, AnalyticAt ℂ Fe w := by
    filter_upwards [hFd.eventually_nhds] with w hw
    exact analyticAt_iff_eventually_differentiableAt.2 hw
  -- near `w_-` and off `S_n^+`, we are in `Ω_n` and `Im F = J`
  have hloc : ∀ᶠ w in 𝓝 wm, w ∉ pocketPlus p n →
      w ∈ reflectionDomain p n ∧ (Fe w).im = reflJ p n W w := by
    have him : ∀ᶠ w in 𝓝 wm, w.im < chi p n :=
      (continuous_im.tendsto wm).eventually (gt_mem_nhds (arcPoint_im_lt_chi hθ'half))
    filter_upwards [eventually_mem_imageDomain hp hθ'R,
      hRt.eventually (eventually_mem_imageDomain hp hθR), hEme, hRt.eventually hEpe, him]
      with w h1 h2 h3 h4 h5 hw
    have hwD := h1 hw
    have hRD := h2 fun h ↦ hw (reflectChi_mem_pocketPlus_self_iff.1 h)
    refine ⟨⟨hwD, hRD, h5⟩, ?_⟩
    rw [reflJ, reflDiff_im, reflDiff_im, h3 hwD, h4 hRD]
  -- the chart
  set ζ₀ := arcChartBase θ'
  have hζ₀im : ζ₀.im = 1 := arcChartBase_im hθ'0 hθ'π
  have hζ₀s : ζ₀ ∈ slitPlane :=
    Complex.mem_slitPlane_iff.2 (Or.inr (by rw [hζ₀im]; exact one_ne_zero))
  have hchart : arcChart p n ζ₀ = wm := arcChart_arcChartBase p n hθ'0 hθ'π
  have hcd := hasDerivAt_arcChart p n hζ₀s
  have hct : Tendsto (arcChart p n) (𝓝 ζ₀) (𝓝 wm) := by
    have := hcd.continuousAt.tendsto
    rwa [hchart] at this
  have hev : ∀ᶠ ζ in 𝓝 ζ₀, (AnalyticAt ℂ Fe (arcChart p n ζ) ∧
      (arcChart p n ζ ∉ pocketPlus p n → arcChart p n ζ ∈ reflectionDomain p n ∧
        (Fe (arcChart p n ζ)).im = reflJ p n W (arcChart p n ζ))) ∧ 0 < ζ.im := by
    refine ((hct.eventually hFa).and (hct.eventually hloc)).and ?_
    exact (continuous_im.tendsto ζ₀).eventually (lt_mem_nhds (by rw [hζ₀im]; exact one_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- the disc tangent to the line `Im ζ = 1` at `ζ₀`
  set r := ε / 3 with hr
  have hr0 : 0 < r := by positivity
  set c : ℂ := ζ₀ - (r : ℂ) * I with hc
  have hnr : ‖(r : ℂ) * I‖ = r := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hcl : ∀ ζ ∈ Metric.closedBall c r, ζ ∈ Metric.ball ζ₀ ε := by
    intro ζ hζ
    rw [Metric.mem_closedBall] at hζ
    rw [Metric.mem_ball]
    have h1 : dist c ζ₀ = r := by
      rw [dist_eq_norm, hc, sub_sub_cancel_left, norm_neg, hnr]
    calc dist ζ ζ₀ ≤ dist ζ c + dist c ζ₀ := dist_triangle _ _ _
      _ ≤ r + r := by linarith
      _ < ε := by rw [hr]; linarith
  have hGa : ∀ ζ ∈ Metric.closedBall c r, AnalyticAt ℂ (Fe ∘ arcChart p n) ζ := by
    intro ζ hζ
    obtain ⟨⟨h1, -⟩, h3⟩ := hball ζ (hcl ζ hζ)
    exact h1.comp (analyticAt_arcChart p n (Complex.mem_slitPlane_iff.2 (Or.inr h3.ne')))
  set Jt : ℂ → ℝ := fun ζ ↦ (Fe (arcChart p n ζ)).im with hJt
  have hharm : InnerProductSpace.HarmonicOnNhd Jt (Metric.ball c r) := fun ζ hζ ↦
    (hGa ζ (Metric.ball_subset_closedBall hζ)).harmonicAt_im
  have hcont' : ContinuousOn Jt (Metric.closedBall c r) := fun ζ hζ ↦
    (Complex.continuous_im.continuousAt.comp (hGa ζ hζ).continuousAt).continuousWithinAt
  have hpos : ∀ ζ ∈ Metric.ball c r, 0 < Jt ζ := by
    intro ζ hζ
    obtain ⟨⟨-, h2⟩, h3⟩ := hball ζ (hcl ζ (Metric.ball_subset_closedBall hζ))
    have hlt : ζ.im < 1 := by
      have h4 : (ζ - c).im ≤ ‖ζ - c‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h5 : ‖ζ - c‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hζ
      have h6 : c.im = 1 - r := by simp [hc, hζ₀im]
      have h7 : ζ.im = c.im + (ζ - c).im := by simp
      linarith
    obtain ⟨hΩ, hJ⟩ := h2 (arcChart_notMem_pocketPlus p n h3 hlt)
    simp only [hJt]
    rw [hJ]
    exact reflJ_pos hp hφ hW hconf hArg n (reflJ_nonneg hp hφ hW hconf hArg hEMP n) _ hΩ
  have hsph : ζ₀ ∈ Metric.sphere c r := by
    rw [mem_sphere_iff_norm, hc, sub_sub_cancel, hnr]
  -- Hopf's lemma in the disc
  obtain ⟨κ, hκ, hκt⟩ := hHopf Jt c ζ₀ r hr0 hharm hcont' hpos hsph
  -- the derivative of `F ∘ arcChart` at `ζ₀` along the inward radius
  have hEp' : HasDerivAt Ep (g x / M) (reflectChi p n wm) := by rwa [hR]
  have hFder := hasDerivAt_reflDiff (p := p) (n := n) hEp' (by rw [hR, hEpx]; exact hxs) hEmd
    (by rw [hEmx]; exact hx's)
  rw [hR, hEpx, hEmx] at hFder
  set D₁ : ℂ := (Real.pi : ℂ)⁻¹ * (-(starRingEnd ℂ) (g x / M / x) - g x' / M / x') with hD₁
  have hFder' : HasDerivAt Fe D₁ (arcChart p n ζ₀) := by rwa [hchart]
  have hcomp : HasDerivAt (Fe ∘ arcChart p n) (D₁ * (-ζ₀⁻¹)) ζ₀ := hFder'.comp ζ₀ hcd
  have hline : HasDerivAt (fun t : ℂ ↦ ζ₀ + t * (c - ζ₀)) (c - ζ₀) ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (c - ζ₀)).const_add ζ₀
  have hcomp' : HasDerivAt (Fe ∘ arcChart p n) (D₁ * (-ζ₀⁻¹))
      (ζ₀ + ((0 : ℝ) : ℂ) * (c - ζ₀)) := by
    rwa [Complex.ofReal_zero, zero_mul, add_zero]
  have hcomp2 : HasDerivAt ((Fe ∘ arcChart p n) ∘ fun t : ℂ ↦ ζ₀ + t * (c - ζ₀))
      (D₁ * (-ζ₀⁻¹) * (c - ζ₀)) ((0 : ℝ) : ℂ) :=
    HasDerivAt.comp (h₂ := Fe ∘ arcChart p n) (h := fun t : ℂ ↦ ζ₀ + t * (c - ζ₀))
      ((0 : ℝ) : ℂ) hcomp' hline
  have him : HasDerivAt (fun t : ℝ ↦ Jt (ζ₀ + (t : ℂ) * (c - ζ₀)))
      (D₁ * (-ζ₀⁻¹) * (c - ζ₀)).im (0 : ℝ) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp2.comp_ofReal
  have hJ0 : Jt (ζ₀ + ((0 : ℝ) : ℂ) * (c - ζ₀)) = 0 := by
    simp only [hJt, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hchart, reflDiff_im, hR, hEpx, hEmx, Complex.arg_ofReal_of_nonneg hx0.le,
      Complex.arg_ofReal_of_nonneg hx'0.le, sub_self, zero_div]
  have hκle := le_deriv_of_linear_lower_bound him hJ0 hκt
  -- the value of the derivative
  have hval : D₁ * (-ζ₀⁻¹) * (c - ζ₀) =
      ((Real.pi⁻¹ * r * Real.sin θ' * (‖g x‖ / (M * x) - ‖g x'‖ / (M * x')) : ℝ) : ℂ) * I := by
    have hcz : c - ζ₀ = -(r : ℂ) * I := by
      rw [hc]
      ring
    rw [hcz, hD₁]
    exact normal_derivative_eq hM.ne' hx0.ne' hx'0.ne' hsum (inv_arcChartBase hθ'0 hθ'π)
  rw [hval, Complex.im_ofReal_mul, Complex.I_im, mul_one] at hκle
  have hs : 0 < Real.sin θ' := Real.sin_pos_of_pos_of_lt_pi hθ'0 hθ'π
  have hpos' : 0 < Real.pi⁻¹ * r * Real.sin θ' := by positivity
  have hdiff : 0 < ‖g x‖ / (M * x) - ‖g x'‖ / (M * x') :=
    (pos_iff_pos_of_mul_pos (hκ.trans_le hκle)).1 hpos'
  have e : ∀ a y : ℝ, a / (M * y) = a / y / M := fun a y ↦ by
    rw [mul_comm, div_mul_eq_div_div]
  rw [e, e, sub_pos, div_lt_div_iff_of_pos_right hM] at hdiff
  exact hdiff

end PWExtremals
