/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# Univalence from a half-plane condition on the derivative

The univalence parts of Lemma 3.4 (`u:lem:W-identity`) and Lemma 6.2 (`lem:mapper`) of the paper.
Both rest on the Noshiro–Warschawski-type criterion: a holomorphic function on a convex set whose
derivative takes values in a fixed open half-plane is injective. The paper argues with
`(W(z₂) - W(z₁)) / (z₂ - z₁) = ∫₀¹ W'(z₁ + s (z₂ - z₁)) ds`; here the mean value theorem for the
real function `s ↦ re (c f(z₁ + s (z₂ - z₁)) / (z₂ - z₁))` is used instead, which needs no
continuity of the derivative.

* `injOn_of_re_mul_deriv_pos`: the abstract criterion, `0 < re (c f')` on a convex set.
* `injOn_of_im_deriv_neg`: the special case `im f' < 0` used in the paper.
* `IsNormalizedPrimitive.injOn`: `W_p` is univalent on `ℍ` (Lemma 3.4).
* `IsPeriodicPrimitive.injOn`: `Υ_p` is univalent on `ℍ` (Lemma 6.2).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- **Noshiro–Warschawski criterion.** If `f` has complex derivative `f' z` at every point of a
convex set `U` and `f'` takes values in the open half-plane `{w | 0 < re (c * w)}`, then `f` is
injective on `U`. -/
theorem injOn_of_re_mul_deriv_pos {U : Set ℂ} (hU : Convex ℝ U) {f f' : ℂ → ℂ} (c : ℂ)
    (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) (hpos : ∀ z ∈ U, 0 < (c * f' z).re) :
    InjOn f U := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  set d : ℂ := z₂ - z₁ with hd_def
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hmem : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → z₁ + (s : ℂ) * d ∈ U := by
    intro s hs
    have := hU.add_smul_sub_mem hz₁ hz₂ hs
    simpa [hd_def, Complex.real_smul] using this
  -- the auxiliary complex function `F w = c * f (z₁ + w d) / d`
  set F : ℂ → ℂ := fun w ↦ c * f (z₁ + w * d) / d with hF_def
  have hFderiv : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt F (c * f' (z₁ + (s : ℂ) * d)) (s : ℂ) := by
    intro s hs
    have hlin : HasDerivAt (fun w : ℂ ↦ z₁ + w * d) d (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const d).const_add z₁
    have hcomp := (hf _ (hmem s hs)).comp (s : ℂ) hlin
    have h2 := (hcomp.const_mul c).div_const d
    convert h2 using 1
    · rfl
    · field_simp
  set h : ℝ → ℝ := fun s ↦ (F s).re with hh_def
  have hhderiv : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt h (c * f' (z₁ + (s : ℂ) * d)).re s :=
    fun s hs ↦ (hFderiv s hs).real_of_complex
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope h
    (fun s ↦ (c * f' (z₁ + (s : ℂ) * d)).re) zero_lt_one
    (fun s hs ↦ (hhderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hhderiv s (Ioo_subset_Icc_self hs))
  have hh1 : h 1 = h 0 := by
    simp only [hh_def, hF_def, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
      add_zero, hd_def, add_sub_cancel, heq]
  rw [hh1, sub_self, zero_div] at hξeq
  have := hpos _ (hmem ξ (Ioo_subset_Icc_self hξ))
  linarith

/-- The case `im f' < 0` of `injOn_of_re_mul_deriv_pos` (take `c = I`). -/
theorem injOn_of_im_deriv_neg {U : Set ℂ} (hU : Convex ℝ U) {f f' : ℂ → ℂ}
    (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) (hneg : ∀ z ∈ U, (f' z).im < 0) : InjOn f U :=
  injOn_of_re_mul_deriv_pos hU I hf fun z hz ↦ by simpa using hneg z hz

/-- If `0 < a` and `0 < im w`, then `im (a / w) < 0`. -/
theorem im_ofReal_div_neg {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    ((a : ℂ) / w).im < 0 := by
  have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw
  rw [Complex.div_im]
  simp only [Complex.ofReal_im, zero_mul, zero_div, Complex.ofReal_re, zero_sub, neg_lt_zero]
  positivity

/-- The upper half-plane is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane :=
  convex_halfSpace_im_gt 0

/-- **Univalence of `W_p`** (first assertion of Lemma 3.4): a primitive of `𝓜_p / G_p` is injective
on `ℍ`, because `im (𝓜_p / G_p) < 0` there. The positivity of `im G_p` is proved in
`CauchyTransform`, and `0 < 𝓜_p` in `CauchyTransform` or `Competitors`. -/
theorem IsNormalizedPrimitive.injOn {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hM : 0 < extremalValue p) (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im) :
    InjOn W upperHalfPlane :=
  injOn_of_im_deriv_neg convex_upperHalfPlane hW.hasDerivAt fun z hz ↦
    im_ofReal_div_neg hM (hG z hz)

/-- **Univalence of `Υ_p`** (first assertion of Lemma 6.2): a primitive of `p ℓ_p / H_p` is
injective on `ℍ` when `0 < p ℓ_p` and `im H_p > 0` on `ℍ` (both supplied by `PeriodicMap`). -/
theorem IsPeriodicPrimitive.injOn {p : ℝ} {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    (hℓ : 0 < p * ellP p) (hH : ∀ z ∈ upperHalfPlane, 0 < (periodicH p z).im) :
    InjOn Υ upperHalfPlane :=
  injOn_of_im_deriv_neg convex_upperHalfPlane hΥ.hasDerivAt fun z hz ↦ by
    have := im_ofReal_div_neg hℓ (hH z hz)
    simpa using this

end PWExtremals
