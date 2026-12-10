/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Uniqueness
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Univalent maps of the upper half-plane with the same image

Proof of the external input `ConformalEquivalenceInput` (`Uniqueness`, used by
`eqOn_of_conformalImage` for Theorem 1.1): two injective holomorphic maps `F`, `F'` of
`ℍ = {Im z > 0}` with the same image `Ω` satisfy `F' = F ∘ T` on `ℍ` for a real Möbius map `T`
with positive determinant.

The proof uses the following Tau Ceti results.

* `TauCeti.isOpen_image_of_differentiableOn_of_injOn`: `Ω = F(ℍ)` is open.
* `DifferentiableOn.invFunOn` (Tau Ceti): the inverses `F⁻¹`, `F'⁻¹` are holomorphic on `Ω`.
* `TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet`, `TauCeti.differentiableOn_sub_I_div_add_I`,
  `TauCeti.add_I_ne_zero_of_im_nonneg`: the Cayley map `κ(z) = (z - i) / (z + i)` is a
  holomorphic bijection of `ℍ` onto the unit disc.
* `TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp` (uniqueness in the Riemann
  mapping theorem, proved from the classification of disc automorphisms
  `TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`): the two maps
  `κ ∘ F⁻¹` and `κ ∘ F'⁻¹` of `Ω` onto the disc differ by `w ↦ u (w - a) / (1 - ā w)`.

Writing `u = s²` with `|s| = 1`, the disc automorphism `w ↦ s² (w - a) / (1 - ā w)` is the
Cayley conjugate of the real Möbius map with coefficients
`(Re s - Re(sa), Im s + Im(sa), Im(sa) - Im s, Re s + Re(sa))`, whose determinant is
`1 - |a|² > 0` (`cayley_mobius_autCoeff`).

## Main results

* `conformalEquivalenceInput_holds`: `ConformalEquivalenceInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open Complex Set Function Metric

namespace LiteratureConformalAux

/-- The Cayley map `z ↦ (z - i) / (z + i)`, a bijection of `ℍ` onto the unit disc. -/
def cayley (z : ℂ) : ℂ := (z - I) / (z + I)

/-- The four real coefficients of the Möbius map of `ℍ` whose Cayley conjugate is the disc
automorphism `w ↦ s² (w - a) / (1 - ā w)`. -/
def autCoeff (s a : ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (s.re - (s * a).re, s.im + (s * a).im, (s * a).im - s.im, s.re + (s * a).re)

/-- The determinant of the real Möbius map with coefficients `autCoeff s a` is
`|s|² (1 - |a|²)`. -/
theorem autCoeff_det (s a : ℂ) :
    (autCoeff s a).1 * (autCoeff s a).2.2.2 - (autCoeff s a).2.1 * (autCoeff s a).2.2.1 =
      normSq s * (1 - normSq a) := by
  simp only [autCoeff, mul_re, mul_im, normSq_apply]
  ring

/-- **Cayley conjugation of a real Möbius map.** If `s * conj s = 1`, the real Möbius map with
coefficients `autCoeff s a` is conjugated by the Cayley map to `w ↦ s² (w - a) / (1 - ā w)`. -/
theorem cayley_mobius_autCoeff {s a z : ℂ} (hs : s * (starRingEnd ℂ) s = 1) (hz : z + I ≠ 0)
    (hden : ((autCoeff s a).2.2.1 : ℂ) * z + (autCoeff s a).2.2.2 ≠ 0)
    (hm : mobius (autCoeff s a).1 (autCoeff s a).2.1 (autCoeff s a).2.2.1
      (autCoeff s a).2.2.2 z + I ≠ 0)
    (hY : 1 - (starRingEnd ℂ) a * cayley z ≠ 0) :
    cayley (mobius (autCoeff s a).1 (autCoeff s a).2.1 (autCoeff s a).2.2.1
      (autCoeff s a).2.2.2 z) = s ^ 2 * ((cayley z - a) / (1 - (starRingEnd ℂ) a * cayley z)) := by
  set A := (autCoeff s a).1 with hAdef
  set B := (autCoeff s a).2.1 with hBdef
  set C := (autCoeff s a).2.2.1 with hCdef
  set D := (autCoeff s a).2.2.2 with hDdef
  have h1 : (A : ℂ) - I * C = s * (1 - a) := by
    apply Complex.ext <;> simp [hAdef, hCdef, autCoeff] <;> ring
  have h2 : (B : ℂ) - I * D = -I * s * (1 + a) := by
    apply Complex.ext <;> simp [hBdef, hDdef, autCoeff] <;> ring
  have h3 : (A : ℂ) + I * C = (starRingEnd ℂ) s * (1 - (starRingEnd ℂ) a) := by
    apply Complex.ext <;> simp [hAdef, hCdef, autCoeff] <;> ring
  have h4 : (B : ℂ) + I * D = I * (starRingEnd ℂ) s * (1 + (starRingEnd ℂ) a) := by
    apply Complex.ext <;> simp [hBdef, hDdef, autCoeff] <;> ring
  have hY' : z + I - (starRingEnd ℂ) a * (z - I) ≠ 0 := by
    intro h0
    apply hY
    rw [cayley, mul_div_assoc', one_sub_div hz, h0, zero_div]
  unfold cayley at hY ⊢
  unfold mobius at hm ⊢
  rw [div_add' _ _ _ hden] at hm
  have hnum : (A : ℂ) * z + B + I * (C * z + D) ≠ 0 := by
    intro h0
    apply hm
    rw [h0, zero_div]
  have hL : (((A : ℂ) * z + B) / (C * z + D) - I) / (((A : ℂ) * z + B) / (C * z + D) + I) =
      ((A : ℂ) * z + B - I * (C * z + D)) / ((A : ℂ) * z + B + I * (C * z + D)) := by
    rw [div_sub' hden, div_add' _ _ _ hden, div_div_div_cancel_right₀ hden]
    congr 1
    ring
  have hR : ((z - I) / (z + I) - a) / (1 - (starRingEnd ℂ) a * ((z - I) / (z + I))) =
      (z - I - a * (z + I)) / (z + I - (starRingEnd ℂ) a * (z - I)) := by
    rw [div_sub' hz, mul_div_assoc', one_sub_div hz, div_div_div_cancel_right₀ hz]
    congr 1
    ring
  rw [hL, hR, mul_div_assoc', div_eq_div_iff hnum hY']
  linear_combination (z + I - (starRingEnd ℂ) a * (z - I)) * (z * h1 + h2) -
    s ^ 2 * (z - I - a * (z + I)) * (z * h3 + h4) -
    s * (z - I - a * (z + I)) * (z + I - (starRingEnd ℂ) a * (z - I)) * hs

/-- The Cayley map is a bijection of `ℍ` onto the unit disc
(`TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet`). -/
theorem bijOn_cayley : BijOn cayley upperHalfPlane (ball 0 1) :=
  TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet

/-- The Cayley map is holomorphic on `ℍ` (`TauCeti.differentiableOn_sub_I_div_add_I`). -/
theorem differentiableOn_cayley : DifferentiableOn ℂ cayley upperHalfPlane :=
  TauCeti.differentiableOn_sub_I_div_add_I.mono fun _ hz =>
    TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)

/-- The inverse `F⁻¹ = invFunOn F ℍ` of an injective holomorphic map `F` of `ℍ`, followed by
the Cayley map, is an injective holomorphic map of `F(ℍ)` onto the unit disc. -/
theorem cayley_comp_invFunOn {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hFi : InjOn F upperHalfPlane) :
    DifferentiableOn ℂ (cayley ∘ invFunOn F upperHalfPlane) (F '' upperHalfPlane) ∧
      InjOn (cayley ∘ invFunOn F upperHalfPlane) (F '' upperHalfPlane) ∧
      (cayley ∘ invFunOn F upperHalfPlane) '' (F '' upperHalfPlane) = ball 0 1 := by
  have hmaps : MapsTo (invFunOn F upperHalfPlane) (F '' upperHalfPlane) upperHalfPlane :=
    (surjOn_image F upperHalfPlane).mapsTo_invFunOn
  have himg : invFunOn F upperHalfPlane '' (F '' upperHalfPlane) = upperHalfPlane := by
    refine Subset.antisymm hmaps.image_subset fun z hz => ⟨F z, mem_image_of_mem F hz, ?_⟩
    exact hFi.leftInvOn_invFunOn hz
  refine ⟨differentiableOn_cayley.comp (hF.invFunOn isOpen_upperHalfPlane hFi) hmaps,
    bijOn_cayley.injOn.comp
      (LeftInvOn.injOn (surjOn_image F upperHalfPlane).rightInvOn_invFunOn) hmaps, ?_⟩
  rw [image_comp, himg, bijOn_cayley.image_eq]

/-- `1 - ā κ(z) ≠ 0` for `a` in the unit disc and `z ∈ ℍ`, `κ` the Cayley map. -/
theorem one_sub_conj_mul_cayley_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ upperHalfPlane) :
    1 - (starRingEnd ℂ) a * cayley z ≠ 0 := by
  have hc : ‖cayley z‖ < 1 := mem_ball_zero_iff.mp (bijOn_cayley.mapsTo hz)
  intro h0
  have h1 : ‖(starRingEnd ℂ) a * cayley z‖ = 1 := by
    rw [← sub_eq_zero.mp h0, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have : ‖a‖ * ‖cayley z‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a) hc.le) ha
  linarith

end LiteratureConformalAux

open LiteratureConformalAux in
/-- **Univalent maps of `ℍ` with the same image differ by a real Möbius map.** The input
`ConformalEquivalenceInput` holds unconditionally. Proof: `Ω = F(ℍ) = F'(ℍ)` is open
(`TauCeti.isOpen_image_of_differentiableOn_of_injOn`); the inverses are holomorphic on `Ω`
(`DifferentiableOn.invFunOn`, Tau Ceti), so `κ ∘ F⁻¹` and `κ ∘ F'⁻¹`, with `κ` the Cayley map
(`TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet`), are two Riemann maps of `Ω` onto the disc.
By `TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp` (which rests on the
classification `TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`) they
differ by a disc automorphism `w ↦ u (w - a) / (1 - ā w)`, which is the Cayley conjugate of a
real Möbius map with determinant `1 - |a|² > 0` (`cayley_mobius_autCoeff`). -/
theorem conformalEquivalenceInput_holds : ConformalEquivalenceInput := by
  intro F F' hF hFi hF' hF'i himg
  have hΩ : IsOpen (F '' upperHalfPlane) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_upperHalfPlane hF hFi
  obtain ⟨hgd, hgi, hgimg⟩ := cayley_comp_invFunOn hF hFi
  obtain ⟨hfd, hfi, hfimg⟩ := cayley_comp_invFunOn hF' hF'i
  rw [← himg] at hfd hfi hfimg
  obtain ⟨u, a, hua⟩ :=
    TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp hΩ hfd hgd hfi hgi hfimg hgimg
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = (u : ℂ) := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hsn : normSq s = 1 := by
    have h := congrArg normSq hs
    rw [map_pow, Complex.normSq_eq_norm_sq (u : ℂ), Circle.norm_coe, one_pow] at h
    nlinarith [normSq_nonneg s]
  have hsc : s * (starRingEnd ℂ) s = 1 := by
    rw [Complex.mul_conj, hsn, ofReal_one]
  have ha : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
  have hdet : 0 < (autCoeff s a).1 * (autCoeff s a).2.2.2 -
      (autCoeff s a).2.1 * (autCoeff s a).2.2.1 := by
    rw [autCoeff_det, hsn, one_mul, sub_pos, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (a : ℂ)]
  refine ⟨_, _, _, _, hdet, fun z hz => ?_⟩
  have hw : F' z ∈ F '' upperHalfPlane := himg ▸ mem_image_of_mem F' hz
  have hz' : invFunOn F' upperHalfPlane (F' z) = z := hF'i.leftInvOn_invFunOn hz
  have hζ : invFunOn F upperHalfPlane (F' z) ∈ upperHalfPlane :=
    (surjOn_image F upperHalfPlane).mapsTo_invFunOn hw
  have hFζ : F (invFunOn F upperHalfPlane (F' z)) = F' z :=
    (surjOn_image F upperHalfPlane).rightInvOn_invFunOn hw
  have hcay := hua hw
  simp only [Function.comp_apply, hz'] at hcay
  have hmem := mobius_mem hdet hz
  have hkey := cayley_mobius_autCoeff (a := (a : ℂ)) hsc
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)) (mobius_denom_ne_zero hdet hz)
    (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hmem))
    (one_sub_conj_mul_cayley_ne_zero ha hz)
  rw [hs, ← hcay] at hkey
  rw [← hFζ, bijOn_cayley.injOn hmem hζ hkey]

end PWExtremals
