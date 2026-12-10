/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ZeroExpansion
public import PWExtremals.Proofs.CauchyTransform

/-!
# The Herglotz map of a density on `[-c, c]` (auxiliary results for Section 9)

For a continuous density `m ≥ 0` on `[-c, c]`, the map
`M(z) = z + π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx` (`herglotzMap c m`) is the candidate for
`μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` of §9 (tex lines 1321–1330). This file collects the facts
about `M` that do not involve the extremal function; they are used in
`PWExtremals.Proofs.EndpointIntegrability` to prove `EndpointIntegrabilityStatement`.

* `cauchyD c m`, `herglotzMap c m`: the Cauchy transform and the map `M`.
* `differentiableAt_cauchyD_of_im_pos`, `differentiableAt_cauchyD_of_lt_norm`: `M` is holomorphic
  off `[-c, c]`; `norm_cauchyD_le`: `|M(z) - z| ≤ C / (|z| - c)`; `herglotzMap_mem_upperHalfPlane`:
  `M(ℍ) ⊆ ℍ`; `herglotzMap_ofReal`: `M` is real on the real axis.
* `oddSeries cf`: the odd power series `∑ c_k v^{2k+1}`, holomorphic near `0`.
* `exists_forall_eq_of_interpolation`: the identity theorem at `∞`. If `ℓ` is holomorphic near
  `0`, `ℓ(0) = 0` and `M(s_n) + ℓ(1/M(s_n)) = s_n` along a real sequence `s_n → ∞`, then
  `M(z) + ℓ(1/M(z)) = z` for all large `|z|`.
* `herglotzMap_re_nonneg`: if `M` has no zero on `(c, c + 1)` and `M(c + 1) > 0`, then `M ≥ 0` on
  `(c, c + 1)` (intermediate value theorem).
* `integrableOn_of_re_nonneg`: if `M ≥ 0` on `(c, c + 1)`, then `∫_{-c}^{c} m(x)/(c - x) dx < ∞`,
  because `π⁻¹ ∫ m(t)/(x - t) dt = x - M(x) ≤ x` for `c < x < c + 1` and
  `1/(c - t) ≤ 2/((c + ε) - t)` for `t ≤ c - ε`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace EndpointIntegrabilityAux

variable {c : ℝ} {m : ℝ → ℝ}

/-! ### The Cauchy transform and the Herglotz map -/

/-- The Cauchy transform `π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx` of a density `m` on `[-c, c]`. -/
def cauchyD (c : ℝ) (m : ℝ → ℝ) (z : ℂ) : ℂ :=
  1 / Real.pi * ∫ x in (-c)..c, (m x : ℂ) / ((x : ℂ) - z)

/-- The Herglotz map `M(z) = z + π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx` of §9: with `m = Im μ_p(· + i0)`
and `c = 1/p - 1/2` it is `μ_p`. -/
def herglotzMap (c : ℝ) (m : ℝ → ℝ) (z : ℂ) : ℂ := z + cauchyD c m z

/-- A density continuous on `[-c, c]` is integrable on `(-c, c]`, as a complex function. -/
theorem integrable_ofReal_Ioc (hm : ContinuousOn m (Icc (-c) c)) :
    Integrable (fun t : ℝ ↦ (m t : ℂ)) (volume.restrict (Ioc (-c) c)) :=
  (hm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).ofReal

/-- For `x ∈ [-c, c]`, `|z| - c ≤ |x - z|`. -/
theorem sub_le_norm_ofReal_sub {x : ℝ} (hx : x ∈ Icc (-c) c) (z : ℂ) :
    ‖z‖ - c ≤ ‖(x : ℂ) - z‖ := by
  have h1 := norm_sub_norm_le z (x : ℂ)
  have h2 : ‖(x : ℂ)‖ ≤ c := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.2 hx
  rw [norm_sub_rev] at h1
  linarith

/-- The Cauchy transform is holomorphic at every point at positive distance from `[-c, c]`. -/
theorem differentiableAt_cauchyD (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c)) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ x ∈ Icc (-c) c, δ ≤ ‖(x : ℂ) - z‖) :
    DifferentiableAt ℂ (cauchyD c m) z := by
  have hd := hasDerivAt_integral_div_sub (μ := volume.restrict (Ioc (-c) c))
    (integrable_ofReal_Ioc hm) continuous_ofReal.aestronglyMeasurable hδ
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx ↦
      h x (Ioc_subset_Icc_self hx)))
  have he : cauchyD c m =
      fun w ↦ 1 / Real.pi * ∫ t in Ioc (-c) c, (m t : ℂ) / ((t : ℂ) - w) := by
    funext w
    rw [cauchyD, intervalIntegral.integral_of_le (by linarith)]
  rw [he]
  exact hd.differentiableAt.const_mul _

/-- The Cauchy transform is holomorphic on `ℍ`. -/
theorem differentiableAt_cauchyD_of_im_pos (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (cauchyD c m) z :=
  differentiableAt_cauchyD hc hm hz fun x _ ↦ im_le_norm_ofReal_sub x z

/-- The Cauchy transform is holomorphic on `|z| > c`. -/
theorem differentiableAt_cauchyD_of_lt_norm (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    {z : ℂ} (hz : c < ‖z‖) : DifferentiableAt ℂ (cauchyD c m) z :=
  differentiableAt_cauchyD hc hm (sub_pos.2 hz) fun _ hx ↦ sub_le_norm_ofReal_sub hx z

/-- The Herglotz map is holomorphic on `ℍ`. -/
theorem differentiableAt_herglotzMap_of_im_pos (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (herglotzMap c m) z :=
  differentiableAt_id.add (differentiableAt_cauchyD_of_im_pos hc hm hz)

/-- The Herglotz map is holomorphic on `|z| > c`. -/
theorem differentiableAt_herglotzMap_of_lt_norm (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    {z : ℂ} (hz : c < ‖z‖) : DifferentiableAt ℂ (herglotzMap c m) z :=
  differentiableAt_id.add (differentiableAt_cauchyD_of_lt_norm hc hm hz)

/-- The bound `|M(z) - z| ≤ (2cB/π) / (|z| - c)` for `|z| > c`, when `|m| ≤ B` on `[-c, c]`. -/
theorem norm_cauchyD_le (hc : 0 ≤ c) {B : ℝ} (hB : ∀ x ∈ Icc (-c) c, ‖m x‖ ≤ B) {z : ℂ}
    (hz : c < ‖z‖) : ‖cauchyD c m z‖ ≤ 2 * c * B / Real.pi / (‖z‖ - c) := by
  have hd : 0 < ‖z‖ - c := sub_pos.2 hz
  have hb : ∀ x ∈ uIoc (-c) c, ‖(m x : ℂ) / ((x : ℂ) - z)‖ ≤ B / (‖z‖ - c) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hx' := Ioc_subset_Icc_self hx
    rw [norm_div, Complex.norm_real]
    exact div_le_div₀ ((norm_nonneg _).trans (hB x hx')) (hB x hx') hd
      (sub_le_norm_ofReal_sub hx' z)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show |c - -c| = 2 * c by rw [abs_of_nonneg (by linarith)]; ring] at h1
  have hπ := Real.pi_pos
  rw [cauchyD, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hπ.le]
  calc 1 / Real.pi * ‖∫ x in (-c)..c, (m x : ℂ) / ((x : ℂ) - z)‖
      ≤ 1 / Real.pi * (B / (‖z‖ - c) * (2 * c)) := by gcongr
    _ = 2 * c * B / Real.pi / (‖z‖ - c) := by field_simp

/-- `Im (M(z) - z) ≥ 0` on `ℍ` when `m ≥ 0`. -/
theorem im_cauchyD_nonneg (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    (hnn : ∀ x ∈ Icc (-c) c, 0 ≤ m x) {z : ℂ} (hz : 0 < z.im) : 0 ≤ (cauchyD c m z).im := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (m t : ℂ) / ((t : ℂ) - z)) (Icc (-c) c) :=
    (continuous_ofReal.comp_continuousOn hm).div
      (continuous_ofReal.continuousOn.sub continuousOn_const) fun t _ ↦ ofReal_sub_ne_zero hz t
  have hint : Integrable (fun t : ℝ ↦ (m t : ℂ) / ((t : ℂ) - z))
      (volume.restrict (Ioc (-c) c)) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have him := integral_im hint
  simp only [RCLike.im_to_complex] at him
  rw [cauchyD, intervalIntegral.integral_of_le (by linarith),
    show (1 / Real.pi : ℂ) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
    ← him]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_)
  have key : ((m t : ℂ) / ((t : ℂ) - z)).im = m t * z.im / Complex.normSq ((t : ℂ) - z) := by
    simp only [Complex.div_im, ofReal_im, ofReal_re, sub_im, zero_mul, zero_div, zero_sub]
    ring
  rw [key]
  exact div_nonneg (mul_nonneg (hnn t (Ioc_subset_Icc_self ht)) hz.le) (Complex.normSq_nonneg _)

/-- The Herglotz map of a nonnegative density maps `ℍ` into `ℍ`. -/
theorem herglotzMap_mem_upperHalfPlane (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    (hnn : ∀ x ∈ Icc (-c) c, 0 ≤ m x) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    herglotzMap c m z ∈ upperHalfPlane := by
  have hz' : 0 < z.im := hz
  have h := im_cauchyD_nonneg hc hm hnn hz'
  change 0 < (z + cauchyD c m z).im
  rw [add_im]
  linarith

/-- The Cauchy transform is real on the real axis. -/
theorem cauchyD_ofReal (c : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    cauchyD c m x = ((1 / Real.pi * ∫ t in (-c)..c, m t / (t - x) : ℝ) : ℂ) := by
  rw [cauchyD, ofReal_mul, ← intervalIntegral.integral_ofReal]
  push_cast
  rfl

/-- The Herglotz map is real on the real axis, with the value
`x + π⁻¹ ∫_{-c}^{c} m(t)/(t - x) dt` of `HerglotzZeroData`. -/
theorem herglotzMap_ofReal (c : ℝ) (m : ℝ → ℝ) (x : ℝ) :
    herglotzMap c m x = ((x + 1 / Real.pi * ∫ t in (-c)..c, m t / (t - x) : ℝ) : ℂ) := by
  rw [herglotzMap, cauchyD_ofReal, ofReal_add]

/-- `M(z) - z → 0` as `z → ∞`. -/
theorem tendsto_cauchyD_cobounded (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c)) :
    Tendsto (cauchyD c m) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  have hlim : Tendsto (fun z : ℂ ↦ 2 * c * B / Real.pi / (‖z‖ - c)) (Bornology.cobounded ℂ)
      (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right _ (-c) (tendsto_norm_cobounded_atTop (E := ℂ))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop c] with z hz
  exact norm_cauchyD_le hc hB hz

/-- `M(z) → ∞` as `z → ∞`. -/
theorem tendsto_herglotzMap_cobounded (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c)) :
    Tendsto (herglotzMap c m) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h0 := (tendsto_cauchyD_cobounded hc hm).norm
  rw [norm_zero] at h0
  have h1 : ∀ᶠ z in Bornology.cobounded ℂ, ‖cauchyD c m z‖ < 1 :=
    h0.eventually (gt_mem_nhds one_pos)
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1) (tendsto_norm_cobounded_atTop (E := ℂ)))
  filter_upwards [h1] with z hz
  have h2 := norm_sub_norm_le z (-cauchyD c m z)
  rw [sub_neg_eq_add, norm_neg] at h2
  change ‖z‖ + -1 ≤ ‖z + cauchyD c m z‖
  linarith

/-! ### Odd power series -/

/-- The odd power series `ℓ(v) = ∑_k c_k v^{2k+1}`; `ℓ(1/z)` is the odd Laurent series
`∑_k c_k z^{-2k-1}` of (6.6). -/
def oddSeries (cf : ℕ → ℝ) (v : ℂ) : ℂ := ∑' k : ℕ, (cf k : ℂ) * v ^ (2 * k + 1)

/-- `ℓ(0) = 0`. -/
theorem oddSeries_zero (cf : ℕ → ℝ) : oddSeries cf 0 = 0 := by
  simp [oddSeries]

/-- `ℓ(1/z) = ∑_k c_k / z^{2k+1}`. -/
theorem oddSeries_inv (cf : ℕ → ℝ) (z : ℂ) :
    oddSeries cf z⁻¹ = ∑' k : ℕ, (cf k : ℂ) / z ^ (2 * k + 1) := by
  simp only [oddSeries, inv_pow, div_eq_mul_inv]

/-- If `∑ |c_k| / r^{2k+1} < ∞`, the odd power series is holomorphic on `|v| < 1/r`. -/
theorem differentiableOn_oddSeries {cf : ℕ → ℝ} {r : ℝ}
    (hsum : Summable fun k : ℕ ↦ |cf k| / r ^ (2 * k + 1)) :
    DifferentiableOn ℂ (oddSeries cf) (Metric.ball 0 r⁻¹) := by
  refine differentiableOn_tsum_of_summable_norm hsum (fun k ↦ ?_) Metric.isOpen_ball
    fun k w hw ↦ ?_
  · fun_prop
  · have hw' : ‖w‖ ≤ r⁻¹ := (mem_ball_zero_iff.1 hw).le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, ← inv_pow]
    gcongr

/-! ### The identity theorem at infinity -/

/-- The identity theorem at `∞` for the Herglotz map. If `ℓ` is holomorphic near `0` with
`ℓ(0) = 0` and `ℓ(1/M(s_n)) = s_n - M(s_n)` along a real sequence `s_n → ∞`, then
`ℓ(1/M(z)) = z - M(z)` for all large `|z|`: the function
`u ↦ (M(1/u) - 1/u) + ℓ(1/M(1/u))` has a removable singularity at `0` and vanishes at the
points `1/s_n → 0`. -/
theorem exists_forall_eq_of_interpolation (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    {ℓ : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε) (hℓ : DifferentiableOn ℂ ℓ (Metric.ball 0 ε))
    (hℓ0 : ℓ 0 = 0) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hint : ∀ᶠ n in atTop,
      ℓ (herglotzMap c m (s n))⁻¹ = s n - herglotzMap c m (s n)) :
    ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → ℓ (herglotzMap c m z)⁻¹ = z - herglotzMap c m z := by
  classical
  set kf : ℂ → ℂ := fun u ↦ cauchyD c m u⁻¹ + ℓ (herglotzMap c m u⁻¹)⁻¹ with hkf
  set k : ℂ → ℂ := Function.update kf 0 0 with hk
  have hinv : Tendsto (fun u : ℂ ↦ u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_inv₀_nhdsNE_zero
  have hD := tendsto_cauchyD_cobounded hc hm
  have hM := tendsto_herglotzMap_cobounded hc hm
  have hMinv : Tendsto (fun z ↦ (herglotzMap c m z)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp hM
  have hℓc : ContinuousAt ℓ 0 :=
    (hℓ.differentiableAt (Metric.ball_mem_nhds 0 hε)).continuousAt
  -- the limit at `0`
  have hlim : Tendsto kf (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℂ ↦ cauchyD c m u⁻¹) (𝓝[≠] 0) (𝓝 0) := hD.comp hinv
    have h2 : Tendsto (fun u : ℂ ↦ ℓ (herglotzMap c m u⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
      have h3 := hℓc.tendsto.comp (hMinv.comp hinv)
      rwa [hℓ0] at h3
    simpa using h1.add h2
  have hcont : ContinuousAt k 0 := continuousAt_update_same.2 hlim
  -- holomorphy on a punctured neighbourhood of `0`
  have hdiff : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ k u := by
    have hev : ∀ᶠ z in Bornology.cobounded ℂ, c < ‖z‖ ∧ herglotzMap c m z ≠ 0 ∧
        (herglotzMap c m z)⁻¹ ∈ Metric.ball (0 : ℂ) ε := by
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop c,
        hM.eventually_ne_cobounded 0, hMinv.eventually (Metric.ball_mem_nhds 0 hε)]
        with z h1 h2 h3 using ⟨h1, h2, h3⟩
    filter_upwards [hinv.eventually hev, self_mem_nhdsWithin] with u hu hu0
    obtain ⟨h1, h2, h3⟩ := hu
    have hu0' : u ≠ 0 := hu0
    have hi : DifferentiableAt ℂ (fun u : ℂ ↦ u⁻¹) u := differentiableAt_inv hu0'
    have hDd : DifferentiableAt ℂ (cauchyD c m) u⁻¹ :=
      differentiableAt_cauchyD_of_lt_norm hc hm h1
    have hMd : DifferentiableAt ℂ (herglotzMap c m) u⁻¹ :=
      differentiableAt_herglotzMap_of_lt_norm hc hm h1
    have hℓd : DifferentiableAt ℂ ℓ (herglotzMap c m u⁻¹)⁻¹ :=
      hℓ.differentiableAt (Metric.isOpen_ball.mem_nhds h3)
    have hkfd : DifferentiableAt ℂ kf u :=
      (hDd.comp u hi).add (hℓd.comp u ((hMd.comp u hi).inv h2))
    refine hkfd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hu0'] with v hv
    exact Function.update_of_ne hv _ _
  have han : AnalyticAt ℂ k 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont
  -- the zeros `1/s_n`
  have hscob : Tendsto (fun n : ℕ ↦ ((s n : ℝ) : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.comp hs).congr fun n ↦ ?_
    simp [Complex.norm_real]
  have hu : Tendsto (fun n : ℕ ↦ ((s n : ℝ) : ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded.comp hscob, ?_⟩
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (ofReal_ne_zero.2 hn.ne')
  have hzero : ∀ᶠ n in atTop, k ((s n : ℝ) : ℂ)⁻¹ = 0 := by
    filter_upwards [hint, hs.eventually_gt_atTop 0] with n hn hn0
    have hne : ((s n : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 hn0.ne')
    rw [hk, Function.update_of_ne hne, hkf]
    simp only [inv_inv]
    rw [hn, herglotzMap]
    ring
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨δ⁻¹, fun z hz ↦ ?_⟩
    have hz0 : 0 < ‖z‖ := (inv_pos.2 hδ).trans hz
    have hzne : z ≠ 0 := norm_pos_iff.1 hz0
    have hdist : dist z⁻¹ 0 < δ := by
      rw [dist_zero_right, norm_inv]
      exact inv_lt_of_inv_lt₀ hδ hz
    have h0 := hball hdist
    rw [hk, Function.update_of_ne (inv_ne_zero hzne), hkf] at h0
    simp only [inv_inv] at h0
    rw [herglotzMap] at h0 ⊢
    linear_combination h0
  · exact absurd ((hu.eventually h).and hzero).exists fun ⟨_, h1, h2⟩ ↦ h1 h2

/-! ### Positivity on `(c, c + 1)` and the endpoint integral -/

/-- If the Herglotz map has no zero on `(c, c + 1)` and is positive at `c + 1`, then it is
nonnegative on `(c, c + 1)` (intermediate value theorem; it is real and continuous there). -/
theorem herglotzMap_re_nonneg (hc : 0 ≤ c) (hm : ContinuousOn m (Icc (-c) c))
    (hne : ∀ x ∈ Ioo c (c + 1), herglotzMap c m x ≠ 0)
    (h1 : 0 < (herglotzMap c m ((c + 1 : ℝ) : ℂ)).re) :
    ∀ x ∈ Ioo c (c + 1), 0 ≤ (herglotzMap c m x).re := by
  intro x₁ hx₁
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn (fun x : ℝ ↦ (herglotzMap c m x).re) (Icc x₁ (c + 1)) := by
    intro y hy
    have hy' : c < ‖(y : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_lt_of_le (hx₁.1.trans_le hy.1) (le_abs_self y)
    have hd := differentiableAt_herglotzMap_of_lt_norm hc hm hy'
    exact (Complex.continuous_re.continuousAt.comp
      (hd.continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨x₀, hx₀, hx₀z⟩ := intermediate_value_Icc hx₁.2.le hcont ⟨hneg.le, h1.le⟩
  have hx₀z' : (herglotzMap c m x₀).re = 0 := hx₀z
  have hlt : x₀ < c + 1 := by
    refine lt_of_le_of_ne hx₀.2 fun h ↦ ?_
    rw [h] at hx₀z'
    linarith
  refine hne x₀ ⟨hx₁.1.trans_le hx₀.1, hlt⟩ ?_
  rw [herglotzMap_ofReal] at hx₀z' ⊢
  rw [ofReal_re] at hx₀z'
  rw [hx₀z', ofReal_zero]

/-- If the Herglotz map of a nonnegative density is nonnegative on `(c, c + 1)`, then
`∫_{-c}^{c} m(x)/(c - x) dx < ∞`: for `c < x < c + 1`,
`π⁻¹ ∫ m(t)/(x - t) dt = x - M(x) ≤ x`, and `1/(c - t) ≤ 2/((c + ε) - t)` for `t ≤ c - ε`. -/
theorem integrableOn_of_re_nonneg (hc : 0 < c) (hm : ContinuousOn m (Icc (-c) c))
    (hnn : ∀ x ∈ Icc (-c) c, 0 ≤ m x)
    (hpos : ∀ x ∈ Ioo c (c + 1), 0 ≤ (herglotzMap c m x).re) :
    IntegrableOn (fun x ↦ m x / (c - x)) (Ioo (-c) c) := by
  have hπ := Real.pi_pos
  -- the uniform bound of the integrals with the pole at `x ∈ (c, c + 1)`
  have hbound : ∀ x ∈ Ioo c (c + 1), ∫ t in (-c)..c, m t / (x - t) ≤ Real.pi * (c + 1) := by
    intro x hx
    have h := hpos x hx
    rw [herglotzMap_ofReal, ofReal_re] at h
    have e : ∫ t in (-c)..c, m t / (t - x) = -∫ t in (-c)..c, m t / (x - t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← neg_sub x t, div_neg]
    rw [e] at h
    have h2 : 1 / Real.pi * (∫ t in (-c)..c, m t / (x - t)) ≤ x := by linarith
    rw [one_div, inv_mul_le_iff₀ hπ] at h2
    nlinarith [hx.2]
  set ε : ℕ → ℝ := fun i ↦ 1 / 2 * (1 / ((i : ℝ) + 1)) with hεdef
  have hε0 : ∀ i, 0 < ε i := fun i ↦ by positivity
  have hε1 : ∀ i, ε i < 1 := fun i ↦ by
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    simp only [hεdef]
    linarith
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    rwa [mul_zero] at h
  refine (integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (a := fun _ ↦ -c)
    (b := fun i ↦ c - ε i) (I := 2 * (Real.pi * (c + 1))) (fun i ↦ ?_) tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := c)).sub hεlim)
    (Eventually.of_forall fun i ↦ ?_)).mono_set Ioo_subset_Ioc_self
  · refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    refine (hm.mono (Icc_subset_Icc le_rfl (by linarith [hε0 i]))).div
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
    have h0 : 0 < c - t := by linarith [ht.2, hε0 i]
    exact h0.ne'
  · set x := c + ε i with hxdef
    have hx : x ∈ Ioo c (c + 1) := ⟨by linarith [hε0 i], by linarith [hε1 i]⟩
    have hgcont : ContinuousOn (fun t ↦ 2 * (m t / (x - t))) (Icc (-c) c) := by
      refine continuousOn_const.mul (hm.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ ?_)
      have h0 : 0 < x - t := by linarith [ht.2, hx.1]
      exact h0.ne'
    have hgint : IntegrableOn (fun t ↦ 2 * (m t / (x - t))) (Ioc (-c) c) :=
      hgcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hgnn : ∀ t ∈ Ioc (-c) c, 0 ≤ 2 * (m t / (x - t)) := fun t ht ↦
      mul_nonneg zero_le_two
        (div_nonneg (hnn t (Ioc_subset_Icc_self ht)) (by linarith [ht.2, hx.1]))
    have hss : Ioc (-c) (c - ε i) ⊆ Ioc (-c) c :=
      Ioc_subset_Ioc le_rfl (by linarith [hε0 i])
    have hfint : IntegrableOn (fun t ↦ ‖m t / (c - t)‖) (Ioc (-c) (c - ε i)) := by
      refine ((ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self).norm
      refine (hm.mono (Icc_subset_Icc le_rfl (by linarith [hε0 i]))).div
        (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_
      have h0 : 0 < c - t := by linarith [ht.2, hε0 i]
      exact h0.ne'
    calc ∫ t in Ioc (-c) (c - ε i), ‖m t / (c - t)‖
        ≤ ∫ t in Ioc (-c) (c - ε i), 2 * (m t / (x - t)) := by
          refine setIntegral_mono_on hfint (hgint.mono_set hss) measurableSet_Ioc
            fun t ht ↦ ?_
          have hm0 := hnn t (Ioc_subset_Icc_self (hss ht))
          have h1 : 0 < c - t := by linarith [ht.2, hε0 i]
          have h2 : 0 < x - t := by linarith [hx.1]
          have h3 : x - t ≤ 2 * (c - t) := by linarith [ht.2, hxdef]
          rw [Real.norm_of_nonneg (div_nonneg hm0 h1.le), ← mul_div_assoc,
            div_le_div_iff₀ h1 h2]
          nlinarith
      _ ≤ ∫ t in Ioc (-c) c, 2 * (m t / (x - t)) :=
          setIntegral_mono_set hgint
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hgnn))
            (Eventually.of_forall hss)
      _ = 2 * ∫ t in (-c)..c, m t / (x - t) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
      _ ≤ 2 * (Real.pi * (c + 1)) := by
          gcongr
          exact hbound x hx

end EndpointIntegrabilityAux

end PWExtremals
