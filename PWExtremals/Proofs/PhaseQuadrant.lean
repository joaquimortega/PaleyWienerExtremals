/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseMap
public import PWExtremals.Proofs.ShiftedBoundary
public import PWExtremals.Proofs.ImageDomain

/-!
# Lemma 6.3: the quadrant outside the disc of radius `a_p` lies in `Ω_p`

Proof of `PhaseDomainQuadrantStatement` (Lemma 6.3, unlabelled in the tex, lines 983–992),
following step Q4 of the guide `blueprint/modules/PhaseMap.md`, with the boundary correspondence
of `Ψ_p` (`shiftedMapBoundaryCorrespondence`) for step Q4.3.

* `γ(t) = Ψ_p⁻¹(it)`, `-π/2 < t ≤ π/2`, is differentiable with `γ' = i G_p(γ)/𝓜_p`
  (inverse function theorem on `Δ_p`). Hence `Re γ` is strictly decreasing, and
  `d/dt |γ|² = -(2/𝓜_p) |γ|² Im (G_p(γ)/γ) < 0` while `Re γ > 0`: for `Re z > 0`, `Im z > 0` and
  `|φ_p|` even, `Im ∫ t |φ_p|^p/(t - z) dt = 2 Re z Im z ∫ t² |φ_p|^p/(|t - z|² |t + z|²) dt > 0`
  (`im_integral_pos`, symmetrizing `t ↦ -t`).
* `γ(t) → a_p` as `t → -π/2⁺` by the boundary correspondence, since `Ψ_p(a_p + i0) = -iπ/2`. So a
  point `z` with `Re z ≥ 0` and `Ψ_p(z) = it` has `|z| < a_p` (`norm_lt_of_eq_mul_I`).
* On the connected set `U = {Re z ≥ 0, Im z > 0, |z| ≥ a_p}`, `Ψ_p` therefore avoids the segment
  `{it : -π/2 < t ≤ π/2}` and the line `Im w = -π/2` inside `Re w ≤ 0` (which lies in `S_0^+`),
  while `Im Ψ_p ≤ π/2` there. The open sets `{Re Ψ < 0, Im Ψ > -π/2}` and
  `{Re Ψ > 0} ∪ {Im Ψ < -π/2}` split `U`; the point `i a_p` lies in the second (the preimage of
  `iπ/2` is `iy₀` with `y₀ < a_p`, and `Re Ψ_p(iy)` is increasing). Points of `Δ_p` with
  `Re w > 0` or `Im w < -π/2` lie in `Σ_p`.

## Main results

* `phaseDomainQuadrant`: `PhaseDomainQuadrantStatement p` for every `p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace PhaseQuadrantAux

/-! ### Geometry of the pockets -/

/-- The segment `{it : -π/2 < t ≤ π/2}` lies in `Δ_p`. -/
theorem mul_I_mem_imageDomain {p : ℝ} (hp : 0 ≤ p) {t : ℝ} (h1 : -(Real.pi / 2) < t)
    (h2 : t ≤ Real.pi / 2) : (t : ℂ) * I ∈ imageDomain p := by
  rcases le_or_gt 0 t with ht | ht
  · refine strip_subset_imageDomain hp ⟨by simpa using ht, ?_⟩
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith [Real.pi_pos]
  rw [mem_imageDomain]
  intro n
  have hpn : 0 ≤ Real.pi * p * ((n : ℤ) : ℝ) := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_pocketPlus_iff_exp] at h
    obtain ⟨h3, h4, h5⟩ := h
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, mul_re,
      sub_zero, Real.exp_zero] at h3 h4 h5
    have hs := le_antisymm (Real.sin_le_one _) h5
    have := eq_pi_div_two_of_sin_eq_one (by linarith) (by linarith) hs
    nlinarith
  · have h3 := h.1
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at h3
    nlinarith [Real.pi_pos]

/-- The part `{Re w ≤ 0, Im w = -π/2}` of the line through the tip lies in `S_0^+`. -/
theorem mem_pocketPlus_zero_of_im_eq {p : ℝ} {w : ℂ} (hre : w.re ≤ 0)
    (him : w.im = -(Real.pi / 2)) : w ∈ pocketPlus p 0 := by
  rw [mem_pocketPlus_iff_exp]
  simp only [Int.cast_zero, mul_zero, add_zero, mul_one, neg_zero, him]
  refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact Real.exp_le_one_iff.2 hre

/-- Below the line `Im w = -π/2`, the pockets `S_n^+` with `n < 0` lie inside `S_0^+`. -/
theorem mem_pocketPlus_zero_of_neg {p : ℝ} (hp : 0 < p) {n : ℤ} (hn : n < 0) {w : ℂ}
    (hw : w ∈ pocketPlus p n) (him : w.im < -(Real.pi / 2)) : w ∈ pocketPlus p 0 := by
  rw [mem_pocketPlus_iff_exp] at hw ⊢
  obtain ⟨h1, -, h3⟩ := hw
  have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
  have hpn : Real.pi * p * n < 0 := by
    have := mul_pos Real.pi_pos hp
    nlinarith
  simp only [Int.cast_zero, mul_zero, add_zero, mul_one, neg_zero]
  refine ⟨by nlinarith, by linarith [Real.pi_pos], h3.trans ?_⟩
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith [Real.pi_pos]

/-! ### The key positivity -/

/-- For `Re z > 0`, `Im z > 0` and `|φ|` even, `Im (G_p(z)/z) = Im ∫ t |φ|^p/(t - z) dt > 0`:
symmetrizing `t ↦ -t` gives the integrand `2 Re z Im z t² |φ|^p/(|t - z|² |t + z|²) ≥ 0`. -/
theorem im_integral_pos {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hev : ∀ z, φ (-z) = φ z) {z : ℂ} (hx : 0 < z.re) (hy : 0 < z.im) :
    0 < (∫ t : ℝ, (t : ℂ) * ((‖φ t‖ ^ p : ℝ) : ℂ) / ((t : ℂ) - z)).im := by
  have hz : z ∈ upperHalfPlane := hy
  set f : ℝ → ℂ := fun t ↦ (t : ℂ) * ((‖φ t‖ ^ p : ℝ) : ℂ) / ((t : ℂ) - z) with hf
  have hfi : Integrable f := integrable_cauchyG_integrand hφ.1.1 hz
  set F : ℝ → ℝ := fun t ↦ (f t).im with hF
  have hFi : Integrable F := hfi.im
  have hA : ∀ t : ℝ, Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 := fun t ↦ by
    rw [Complex.normSq_apply]; simp; ring
  have hB : ∀ t : ℝ, Complex.normSq (-(t : ℂ) - z) = (t + z.re) ^ 2 + z.im ^ 2 := fun t ↦ by
    rw [Complex.normSq_apply]; simp; ring
  have hFt : ∀ t : ℝ, F t = t * ‖φ t‖ ^ p * z.im / ((t - z.re) ^ 2 + z.im ^ 2) := fun t ↦ by
    simp only [hF, hf, Complex.div_im, ← ofReal_mul, ofReal_re, ofReal_im, sub_im, sub_re,
      zero_mul, zero_div, zero_sub, hA]
    ring
  have hFn : ∀ t : ℝ, F (-t) = -t * ‖φ t‖ ^ p * z.im / ((t + z.re) ^ 2 + z.im ^ 2) := fun t ↦ by
    have e : φ ((-t : ℝ) : ℂ) = φ t := by rw [ofReal_neg, hev]
    simp only [hF, hf, Complex.div_im, ← ofReal_mul, ofReal_re, ofReal_im, sub_im, sub_re,
      zero_mul, zero_div, zero_sub, e]
    rw [ofReal_neg, hB]
    ring
  set H : ℝ → ℝ := fun t ↦ 4 * z.re * z.im * t ^ 2 * ‖φ t‖ ^ p /
    (((t - z.re) ^ 2 + z.im ^ 2) * ((t + z.re) ^ 2 + z.im ^ 2)) with hH
  have hpos1 : ∀ t : ℝ, 0 < (t - z.re) ^ 2 + z.im ^ 2 := fun t ↦ by positivity
  have hpos2 : ∀ t : ℝ, 0 < (t + z.re) ^ 2 + z.im ^ 2 := fun t ↦ by positivity
  have hFH : ∀ t, F t + F (-t) = H t := fun t ↦ by
    rw [hFt, hFn, hH]
    have := hpos1 t
    have := hpos2 t
    field_simp
    ring
  have hHi : Integrable H := (hFi.add hFi.comp_neg).congr (ae_of_all _ hFH)
  have hint : ∫ t, F t = (1 / 2) * ∫ t, H t := by
    have h1 : ∫ t, F (-t) = ∫ t, F t := integral_neg_eq_self F volume
    have h2 : ∫ t, H t = ∫ t, (F t + F (-t)) :=
      integral_congr_ae (ae_of_all _ fun t ↦ (hFH t).symm)
    rw [h2, integral_add hFi hFi.comp_neg, h1]
    ring
  have him : (∫ t, f t).im = ∫ t, F t := (integral_im hfi).symm
  rw [him, hint]
  refine mul_pos (by norm_num) ?_
  have hH0 : 0 ≤ H := fun t ↦ by
    have := hpos1 t
    have := hpos2 t
    positivity
  have hHc : Continuous H := by
    refine Continuous.div ?_ ?_ fun t ↦ (mul_pos (hpos1 t) (hpos2 t)).ne'
    · exact (continuous_const.mul (continuous_pow 2)).mul
        (continuous_norm_rpow_of_mem_PW hp.le hφ.1.1)
    · fun_prop
  refine (integral_pos_iff_support_of_nonneg hH0 hHi).2 (hHc.isOpen_support.measure_pos _ ?_)
  have hev0 : ∀ᶠ t : ℝ in 𝓝 0, φ (t : ℂ) ≠ 0 :=
    (continuous_comp_ofReal_of_mem_PW hφ.1.1).continuousAt.eventually_ne (by simp [hφ.1.2])
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, htφ, ht0⟩ := ((hev0.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨t, (?_ : 0 < H t).ne'⟩
  have h1 : 0 < ‖φ t‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 htφ) p
  have h2 : 0 < t ^ 2 := pow_pos (abs_pos.2 ht0) 2 |>.trans_eq (sq_abs t)
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hx) hy) h2) h1)
    (mul_pos (hpos1 t) (hpos2 t))

/-- `Re (z J/𝓜 · i · conj z) = -(|z|² Im J/𝓜)`. -/
theorem re_mul_conj_aux (z J : ℂ) (M : ℝ) :
    (z * J / M * I * (starRingEnd ℂ) z).re = -(Complex.normSq z * J.im / M) := by
  have hc : ((Complex.normSq z : ℝ) : ℂ) = z * (starRingEnd ℂ) z := (Complex.mul_conj z).symm
  have e : z * J / M * I * (starRingEnd ℂ) z = ((Complex.normSq z / M : ℝ) : ℂ) * (J * I) := by
    rw [ofReal_div, hc]
    ring
  rw [e, re_ofReal_mul, mul_I_re]
  ring

/-! ### The inverse of `Ψ_p` -/

/-- `Ψ_p' = 𝓜_p / G_p` on `ℍ`. -/
theorem hasDerivAt_shiftedMap {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    HasDerivAt (shiftedMap p W) (extremalValue p / cauchyG p φ z) z :=
  (hW.hasDerivAt z hz).sub_const (Real.log (extremalValue p / Real.pi) : ℂ)

/-- Every point of `Δ_p` has a preimage under `Ψ_p` in `ℍ`. -/
theorem exists_preimage {p : ℝ} {W : ℂ → ℂ} (hconf : ConformalImage p W) {v : ℂ}
    (hv : v ∈ imageDomain p) : ∃ w ∈ upperHalfPlane, shiftedMap p W w = v := by
  rw [← hconf.2] at hv
  obtain ⟨w, hw, h⟩ := hv
  exact ⟨w, hw, h⟩

/-- The inverse of `Ψ_p` on `Δ_p` is holomorphic, with derivative `G_p(Ψ_p⁻¹ v)/𝓜_p`
(inverse function theorem and injectivity of `Ψ_p`). -/
theorem hasDerivAt_invFunOn {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W) {v : ℂ}
    (hv : v ∈ imageDomain p) :
    HasDerivAt (Function.invFunOn (shiftedMap p W) upperHalfPlane)
      (cauchyG p φ (Function.invFunOn (shiftedMap p W) upperHalfPlane v) / extremalValue p)
      v := by
  set Ψ := shiftedMap p W
  set w₀ := Function.invFunOn Ψ upperHalfPlane v
  have hw₀ : w₀ ∈ upperHalfPlane := Function.invFunOn_mem (exists_preimage hconf hv)
  have hΨw₀ : Ψ w₀ = v := Function.invFunOn_eq (exists_preimage hconf hv)
  have hM := hφ.extremalValue_pos hp
  have hG : cauchyG p φ w₀ ≠ 0 := PowerIdentityAux.cauchyG_ne_zero hp hφ hw₀
  have hd : DifferentiableOn ℂ Ψ upperHalfPlane := hW.differentiableOn_shiftedMap
  have hstrict : HasStrictDerivAt Ψ (extremalValue p / cauchyG p φ w₀) w₀ := by
    have := (hd.analyticAt (isOpen_upperHalfPlane.mem_nhds hw₀)).hasStrictDerivAt
    rwa [(hasDerivAt_shiftedMap hW hw₀).deriv] at this
  have hne : (extremalValue p : ℂ) / cauchyG p φ w₀ ≠ 0 :=
    div_ne_zero (by exact_mod_cast hM.ne') hG
  set g := hstrict.localInverse Ψ _ w₀ hne
  have hg : HasDerivAt g (extremalValue p / cauchyG p φ w₀)⁻¹ (Ψ w₀) :=
    (hstrict.to_localInverse hne).hasDerivAt
  have hgw : g (Ψ w₀) = w₀ := (hstrict.eventually_left_inverse hne).self_of_nhds
  have hgH : ∀ᶠ u in 𝓝 (Ψ w₀), g u ∈ upperHalfPlane := by
    refine hg.continuousAt.preimage_mem_nhds ?_
    rw [hgw]
    exact isOpen_upperHalfPlane.mem_nhds hw₀
  have hvΔ : Ψ w₀ ∈ imageDomain p := by rw [hΨw₀]; exact hv
  have hevq : Function.invFunOn Ψ upperHalfPlane =ᶠ[𝓝 (Ψ w₀)] g := by
    filter_upwards [hstrict.eventually_right_inverse hne, hgH,
      (isOpen_imageDomain hp).mem_nhds hvΔ] with u hu1 hu2 hu3
    exact hconf.1 (Function.invFunOn_mem (exists_preimage hconf hu3)) hu2
      ((Function.invFunOn_eq (exists_preimage hconf hu3)).trans hu1.symm)
  rw [inv_div] at hg
  rw [← hΨw₀]
  exact hg.congr_of_eventuallyEq hevq

/-! ### The curve `γ(t) = Ψ_p⁻¹(it)` -/

/-- A point `z` with `Re z ≥ 0` whose image is `it`, `-π/2 < t ≤ π/2`, lies in the disc of radius
`a_p` (steps Q4.2–Q4.4): along `γ(s) = Ψ_p⁻¹(is)`, `|γ|²` decreases from its limit `a_p²` at
`s = -π/2` (boundary correspondence). -/
theorem norm_lt_of_eq_mul_I {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hev : ∀ z, φ (-z) = φ z) (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W)
    {a : ℝ} (ha : 0 < a)
    (htip : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))))
    {z : ℂ} (hz : z ∈ upperHalfPlane) (hre : 0 ≤ z.re) {t₀ : ℝ} (ht1 : -(Real.pi / 2) < t₀)
    (ht2 : t₀ ≤ Real.pi / 2) (hzt : shiftedMap p W z = t₀ * I) : ‖z‖ < a := by
  set Ψ := shiftedMap p W
  set Ψi := Function.invFunOn Ψ upperHalfPlane
  set γ : ℝ → ℂ := fun s ↦ Ψi (s * I)
  set M := extremalValue p
  have hM : 0 < M := hφ.extremalValue_pos hp
  set D : Set ℝ := Ioc (-(Real.pi / 2)) (Real.pi / 2)
  have hmem : ∀ s ∈ D, (s : ℂ) * I ∈ imageDomain p := fun s hs ↦
    mul_I_mem_imageDomain hp.le hs.1 hs.2
  have hγH : ∀ s ∈ D, γ s ∈ upperHalfPlane := fun s hs ↦
    Function.invFunOn_mem (exists_preimage hconf (hmem s hs))
  have hΨγ : ∀ s ∈ D, Ψ (γ s) = s * I := fun s hs ↦
    Function.invFunOn_eq (exists_preimage hconf (hmem s hs))
  -- the derivative of `γ`, through a complex function of a complex variable
  have hγc : ∀ s ∈ D, HasDerivAt (fun w : ℂ ↦ Ψi (w * I)) (cauchyG p φ (γ s) / M * I) (s : ℂ) :=
    fun s hs ↦ by
      have h2 : HasDerivAt (fun w : ℂ ↦ w * I) I (s : ℂ) := by
        simpa using (hasDerivAt_id (s : ℂ)).mul_const I
      exact (hasDerivAt_invFunOn hp hφ hW hconf (hmem s hs)).comp (s : ℂ) h2
  have hγd : ∀ s ∈ D, HasDerivAt γ (cauchyG p φ (γ s) / M * I) s := fun s hs ↦
    (hγc s hs).comp_ofReal
  have ht₀ : t₀ ∈ D := ⟨ht1, ht2⟩
  have hz₀ : γ t₀ = z := hconf.1 (hγH t₀ ht₀) hz ((hΨγ t₀ ht₀).trans hzt.symm)
  -- `Re γ` is strictly decreasing on `D`
  have hreAnti : StrictAntiOn (fun s ↦ (γ s).re) D := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (hγc s hs).real_of_complex.continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hs
      have hs' : s ∈ D := Ioo_subset_Ioc_self hs
      rw [(hγc s hs').real_of_complex.deriv]
      have hG := im_cauchyG_pos hp hφ (hγH s hs')
      have e : (cauchyG p φ (γ s) / M * I).re = -((cauchyG p φ (γ s)).im / M) := by
        rw [mul_I_re, div_ofReal_im]
      rw [e]
      exact neg_neg_of_pos (div_pos hG hM)
  -- `|γ|²` is strictly decreasing on `(-π/2, t₀]`
  have hnormAnti : StrictAntiOn (fun s ↦ ‖γ s‖ ^ 2) (Ioc (-(Real.pi / 2)) t₀) := by
    have hsub : Ioc (-(Real.pi / 2)) t₀ ⊆ D := Ioc_subset_Ioc_right ht2
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · exact (hγd s (hsub hs)).norm_sq.continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hs
      have hs' : s ∈ D := hsub (Ioo_subset_Ioc_self hs)
      rw [(hγd s hs').norm_sq.deriv, Complex.inner]
      have hγre : 0 < (γ s).re := by
        have h := hreAnti hs' ht₀ hs.2
        have h' : z.re < (γ s).re := by simpa [hz₀] using h
        exact hre.trans_lt h'
      have hJ := im_integral_pos hp hφ hev hγre (hγH s hs')
      have e : cauchyG p φ (γ s) / M * I * (starRingEnd ℂ) (γ s) = γ s *
          (∫ t : ℝ, (t : ℂ) * ((‖φ t‖ ^ p : ℝ) : ℂ) / ((t : ℂ) - γ s)) / M * I *
            (starRingEnd ℂ) (γ s) := rfl
      rw [e, re_mul_conj_aux]
      have hn : 0 < Complex.normSq (γ s) :=
        Complex.normSq_pos.2 fun h ↦ by
          have h0 : 0 < (γ s).im := hγH s hs'
          rw [h, zero_im] at h0
          exact lt_irrefl _ h0
      have : 0 < Complex.normSq (γ s) *
          (∫ t : ℝ, (t : ℂ) * ((‖φ t‖ ^ p : ℝ) : ℂ) / ((t : ℂ) - γ s)).im / M := by
        positivity
      linarith
  -- the boundary correspondence along a sequence `s_k → -π/2⁺`
  set s₁ : ℝ := (-(Real.pi / 2) + t₀) / 2 with hs₁
  have hs₁1 : -(Real.pi / 2) < s₁ := by rw [hs₁]; linarith
  have hs₁2 : s₁ < t₀ := by rw [hs₁]; linarith
  obtain ⟨u, -, hu, hulim⟩ := exists_seq_strictAnti_tendsto' hs₁1
  have huD : ∀ k, u k ∈ D := fun k ↦ ⟨(hu k).1, ((hu k).2.trans hs₁2).le.trans ht2⟩
  have hbc := shiftedMapBoundaryCorrespondence p φ W hp hφ hW hconf a (-(Real.pi / 2 * I))
    (tendsto_vertical_of_tendsto_nhdsWithin htip) (fun k ↦ γ (u k)) (fun k ↦ hγH _ (huD k))
  have hlimΨ : Tendsto (fun k ↦ Ψ (γ (u k))) atTop (𝓝 (-(Real.pi / 2 * I))) := by
    have h1 : Tendsto (fun k ↦ ((u k : ℝ) : ℂ) * I) atTop (𝓝 (((-(Real.pi / 2) : ℝ) : ℂ) * I)) :=
      ((continuous_ofReal.tendsto _).comp hulim).mul_const I
    have e : ((-(Real.pi / 2) : ℝ) : ℂ) * I = -(Real.pi / 2 * I) := by push_cast; ring
    rw [e] at h1
    exact h1.congr fun k ↦ (hΨγ (u k) (huD k)).symm
  have hlim := hbc hlimΨ
  have hlim2 : Tendsto (fun k ↦ ‖γ (u k)‖ ^ 2) atTop (𝓝 (‖(a : ℂ)‖ ^ 2)) :=
    (hlim.norm).pow 2
  have hle : ‖γ s₁‖ ^ 2 ≤ ‖(a : ℂ)‖ ^ 2 := by
    refine ge_of_tendsto hlim2 (Eventually.of_forall fun k ↦ ?_)
    exact (hnormAnti ⟨(hu k).1, ((hu k).2.trans hs₁2).le⟩ ⟨hs₁1, hs₁2.le⟩ (hu k).2).le
  have hlt : ‖γ t₀‖ ^ 2 < ‖γ s₁‖ ^ 2 :=
    hnormAnti ⟨hs₁1, hs₁2.le⟩ ⟨ht1, le_rfl⟩ hs₁2
  rw [hz₀] at hlt
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at hle
  nlinarith [norm_nonneg z]

/-! ### Lemma 6.3 -/

/-- `Re Ψ_p(iy)` is strictly increasing in `y > 0` when `φ` is even. -/
theorem strictMonoOn_re_shiftedMap {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hev : ∀ z, φ (-z) = φ z) (hW : IsNormalizedPrimitive p φ W) :
    StrictMonoOn (fun y : ℝ ↦ (shiftedMap p W (y * I)).re) (Ioi 0) := by
  have hmem : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ upperHalfPlane := fun y hy ↦ by
    change 0 < ((y : ℂ) * I).im
    simpa using hy
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun y hy ↦ ?_) fun y hy ↦ ?_
  · exact (PhaseMapAux.hasDerivAt_re_shiftedMap_I_mul hev hW hy).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hy
    rw [(PhaseMapAux.hasDerivAt_re_shiftedMap_I_mul hev hW hy).deriv]
    exact div_pos (hφ.extremalValue_pos hp) (im_cauchyG_pos hp hφ (hmem y hy))

/-- The set `{Re z ≥ 0, Im z > 0, |z| ≥ a}` is preconnected: it is the image of the convex set
`{Re z ≥ 0, Im z > 0}` under `z ↦ max(1, a/|z|) z`. -/
theorem isPreconnected_quadrant (a : ℝ) :
    IsPreconnected {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} := by
  set Q : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 < z.im}
  set f : ℂ → ℂ := fun z ↦ ((max 1 (a / ‖z‖) : ℝ) : ℂ) * z
  have hQ : Convex ℝ Q := (convex_halfSpace_re_ge 0).inter (convex_halfSpace_im_gt 0)
  have hne : ∀ z ∈ Q, ‖z‖ ≠ 0 := fun z hz ↦ norm_ne_zero_iff.2 fun h ↦ by
    have := hz.2
    rw [h, zero_im] at this
    exact lt_irrefl _ this
  have hf : ContinuousOn f Q := by
    refine ((continuous_ofReal.comp_continuousOn ?_)).mul continuousOn_id
    exact ContinuousOn.sup continuousOn_const
      (continuousOn_const.div continuous_norm.continuousOn hne)
  have himg : f '' Q = {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hc : 1 ≤ max 1 (a / ‖z‖) := le_max_left _ _
      have hn : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (hne z hz).symm
      simp only [f, re_ofReal_mul, im_ofReal_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hc), mem_ofPred_eq]
      refine ⟨mul_nonneg (zero_le_one.trans hc) hz.1, mul_pos (zero_lt_one.trans_le hc) hz.2, ?_⟩
      calc a = a / ‖z‖ * ‖z‖ := by field_simp
        _ ≤ max 1 (a / ‖z‖) * ‖z‖ := by gcongr; exact le_max_right _ _
    · rintro ⟨h1, h2, h3⟩
      refine ⟨w, ⟨h1, h2⟩, ?_⟩
      have hn : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (hne w ⟨h1, h2⟩).symm
      have : a / ‖w‖ ≤ 1 := (div_le_one hn).2 h3
      simp only [f, max_eq_left this, ofReal_one, one_mul]
  rw [← himg]
  exact hQ.isPreconnected.image f hf

end PhaseQuadrantAux

open PhaseQuadrantAux in
/-- **Lemma 6.3** (tex 983–992, in the closed form of NB-063a): if `Ψ_p(a + i0) = -iπ/2` with
`a > 0`, then `{Re z ≥ 0, Im z > 0, |z| ≥ a} ⊆ Ω_p`. -/
theorem phaseDomainQuadrant (p : ℝ) : PhaseDomainQuadrantStatement p := by
  intro hp φ W a hφ hev hW hconf hax ha htip
  set Ψ := shiftedMap p W
  have hΔ : ∀ z ∈ upperHalfPlane, Ψ z ∈ imageDomain p := fun z hz ↦
    hconf.2 ▸ mem_image_of_mem _ hz
  -- `Im Ψ ≤ π/2` on the closed right half of `ℍ` (monotonicity and (4.4))
  have him_le : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → (Ψ z).im ≤ Real.pi / 2 := by
    intro z hre him
    have h1 := (PhaseMapAux.strictAnti_im_shiftedMap hp hφ hW him).antitone hre
    simp only [Complex.re_add_im, ofReal_zero, zero_add] at h1
    rw [← hax z.im him]
    exact h1
  set A : Set ℂ := upperHalfPlane ∩ Ψ ⁻¹' {w | w.re < 0 ∧ -(Real.pi / 2) < w.im}
  set B : Set ℂ := upperHalfPlane ∩ Ψ ⁻¹' {w | 0 < w.re ∨ w.im < -(Real.pi / 2)}
  have hc : ContinuousOn Ψ upperHalfPlane := hW.differentiableOn_shiftedMap.continuousOn
  have hAo : IsOpen A := hc.isOpen_inter_preimage isOpen_upperHalfPlane
    ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im))
  have hBo : IsOpen B := hc.isOpen_inter_preimage isOpen_upperHalfPlane
    ((isOpen_lt continuous_const continuous_re).union (isOpen_lt continuous_im continuous_const))
  have hBA : Disjoint B A := Set.disjoint_left.2 fun z hzB hzA ↦ by
    rcases hzB.2 with h | h
    · exact lt_asymm hzA.2.1 h
    · exact lt_asymm hzA.2.2 h
  set U : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖}
  have hUBA : U ⊆ B ∪ A := by
    intro z hz
    have hzH : z ∈ upperHalfPlane := hz.2.1
    have hle := him_le z hz.1 hz.2.1
    by_cases h1 : 0 < (Ψ z).re
    · exact Or.inl ⟨hzH, Or.inl h1⟩
    by_cases h2 : (Ψ z).im < -(Real.pi / 2)
    · exact Or.inl ⟨hzH, Or.inr h2⟩
    push Not at h1 h2
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · exact Or.inr ⟨hzH, h1, h2⟩
      · exfalso
        have hz' : Ψ z = ((Ψ z).im : ℂ) * I := by apply Complex.ext <;> simp [h1]
        have := norm_lt_of_eq_mul_I hp hφ hev hW hconf ha htip hzH hz.1 h2 hle hz'
        linarith [hz.2.2]
    · exfalso
      have h0 := (mem_imageDomain.1 (hΔ z hzH) 0).1
      exact h0 (by simpa using mem_pocketPlus_zero_of_im_eq (p := p) h1 h2.symm)
  -- the point `i a` lies in `B`
  have hUB : (U ∩ B).Nonempty := by
    have hw : ((Real.pi / 2 : ℝ) : ℂ) * I ∈ imageDomain p :=
      mul_I_mem_imageDomain hp.le (by linarith [Real.pi_pos]) le_rfl
    obtain ⟨z₀, hz₀, hΨz₀⟩ := exists_preimage hconf hw
    replace hΨz₀ : Ψ z₀ = ((Real.pi / 2 : ℝ) : ℂ) * I := hΨz₀
    have hy₀ : 0 < z₀.im := hz₀
    have hre₀ : z₀.re = 0 := by
      have hanti := PhaseMapAux.strictAnti_im_shiftedMap hp hφ hW hy₀
      have e1 : (Ψ (z₀.re + z₀.im * I)).im = (Ψ ((0 : ℝ) + z₀.im * I)).im := by
        rw [Complex.re_add_im, hΨz₀, ofReal_zero, zero_add, hax z₀.im hy₀]
        simp
      exact hanti.injective e1
    have hz₀eq : z₀ = (z₀.im : ℂ) * I := by apply Complex.ext <;> simp [hre₀]
    have hnorm := norm_lt_of_eq_mul_I hp hφ hev hW hconf ha htip hz₀ hre₀.ge
      (by linarith [Real.pi_pos]) le_rfl hΨz₀
    have hn₀ : ‖z₀‖ = z₀.im := by
      rw [hz₀eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hy₀.le]
      simp
    have hmono := strictMonoOn_re_shiftedMap hp hφ hev hW (mem_Ioi.2 hy₀) (mem_Ioi.2 ha)
      (hn₀ ▸ hnorm)
    have hre0 : (Ψ (z₀.im * I)).re = 0 := by
      rw [← hz₀eq, hΨz₀]
      simp
    refine ⟨(a : ℂ) * I, ⟨by simp, by simpa using ha, ?_⟩, ?_, Or.inl ?_⟩
    · rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg ha.le]
    · change 0 < ((a : ℂ) * I).im
      simpa using ha
    · exact hre0 ▸ hmono
  have hsub : U ⊆ B :=
    (isPreconnected_quadrant a).subset_left_of_subset_union hBo hAo hBA hUBA hUB
  intro z hz
  obtain ⟨hzH, hzB⟩ := hsub hz
  refine ⟨hzH, mem_periodicDomain.2 fun n hn ↦ ?_⟩
  rcases hzB with h | h
  · exact (re_nonpos_of_mem_pocketPlus hn).not_gt h
  · have hΔz := mem_imageDomain.1 (hΔ z hzH)
    rcases le_or_gt 0 n with h0 | h0
    · lift n to ℕ using h0
      exact (hΔz n).1 hn
    · exact (hΔz 0).1 (by simpa using mem_pocketPlus_zero_of_neg hp h0 hn h)

end PWExtremals
