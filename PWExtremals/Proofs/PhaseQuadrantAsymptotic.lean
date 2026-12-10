/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary

/-!
# Uniform asymptotics of the phase map up to the imaginary axis

Proof of `PhaseQuadrantAsymptoticStatement` (`PhaseMap`; a gap of the source, used in §8):
`ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)` and `ϱ_p'(z) = 1 + O(1/|z|)` on
`{Re z ≥ 0, Im z > 0, |z| ≥ R}`.

The Cauchy integral `K` of (6.5) is not estimated near the imaginary axis (that would need the
regularity of the density `ω`). Instead the proof uses the function

`Λ(z) = i (Ψ_p(z) - κ_p) / (π p) - z + 1/(2p)`,

which is holomorphic on the whole upper half-plane and satisfies `Λ(-conj z) = -conj Λ(z)`
(the symmetry (4.2) of `Ψ_p`). On `Ω_p`, the expansion of `Υ_p` at `i∞` gives
`ϱ_p(z) - z - 1/2 + 1/p = Λ(z) + O(e^{-2π Im ϱ_p(z)})`.

* On the ray `arg z = π/4` the Laplace representation of Lemma 6.5 gives `Λ(z) = O(1/|z|)`; by
  the symmetry the same holds on the ray `arg z = 3π/4`.
* `z Λ(z)` tends to `0` at `0` and has polynomial growth in the sector `|Re z| ≤ Im z`
  (Harnack's inequality for `Im G_p`), so the Phragmén–Lindelöf principle gives
  `|Λ(z)| ≤ C / |z|` in the whole sector.
* Hence `Re Ψ_p > 0` far out in the sector, which therefore lies in `Ω_p`, and
  `ϱ_p(z) - z - 1/2 + 1/p = O(1/|z|)` there; Cauchy's estimate on discs inside the sector gives
  the derivative near the imaginary axis. Away from the imaginary axis both estimates follow
  from the Laplace representation.

## Main results

* `PhaseQuadrantAsymptoticAux.exists_asymptotic_of_laplace`: the estimates from Lemma 6.3 and a
  Laplace representation.
* `phaseQuadrantAsymptotic_of`: `PhaseQuadrantAsymptoticStatement p` from the Schwarz reflection
  principle, the tip `a_p`, the real boundary values of `ϱ_p` and a zero enumeration.
* `phaseQuadrantAsymptotic_of_inputs`: the same from the literature inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseQuadrantAsymptoticAux

open MeasureTheory Complex Set Filter Topology

/-! ### The function `Λ` -/

/-- The function `Λ(z) = i (Ψ_p(z) - κ_p) / (π p) - z + 1/(2p)`: the deviation of `Ψ_p` from its
expected behaviour `κ_p - i π p z + i π / 2` at `i∞`, normalized so that
`ϱ_p(z) - z - 1/2 + 1/p = Λ(z) + O(e^{-2π Im ϱ_p(z)})`. -/
def lam (p : ℝ) (W : ℂ → ℂ) (z : ℂ) : ℂ :=
  I / (Real.pi * p) * (shiftedMap p W z - upsilonConst p) - z + 1 / (2 * p)

/-- The symmetry `Λ(-conj z) = -conj Λ(z)` on `ℍ` (from (4.2)). -/
theorem lam_neg_conj {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hev : ∀ z, φ (-z) = φ z) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    lam p W (-starRingEnd ℂ z) = -starRingEnd ℂ (lam p W z) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [lam, shiftedMap_neg_conj hW (fun x ↦ by rw [hev]) hz, map_sub, map_add, map_mul,
    map_div₀, conj_I, conj_ofReal, map_one, map_ofNat]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `Re Ψ_p(z) = κ_p + π p (Im z + Im Λ(z))`. -/
theorem re_shiftedMap_eq {p : ℝ} (hp : 0 < p) (W : ℂ → ℂ) (z : ℂ) :
    (shiftedMap p W z).re = upsilonConst p + Real.pi * p * (z.im + (lam p W z).im) := by
  have h : shiftedMap p W z =
      upsilonConst p + -I * (Real.pi * p) * (lam p W z + z - 1 / (2 * p)) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [lam]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have h2 : ((1 : ℂ) / (2 * p)).im = 0 := by
    rw [show (1 : ℂ) / (2 * p) = ((1 / (2 * p) : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_im _
  rw [h]
  simp only [add_re, ofReal_re, mul_re, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im,
    mul_im, ofReal_im, mul_zero, add_zero, sub_zero, zero_sub, sub_re, sub_im, add_im, h2]
  ring

/-- On the domain of a phase map, `ϱ(z) - (z + 1/2 - 1/p) - Λ(z)` is the error term of the
expansion of `Υ_p` at `ϱ(z)`, divided by `π p`. -/
theorem norm_phase_sub_lam {p : ℝ} (hp : 0 < p) {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hρ : IsPhaseMap p W Υ ρ Ω) {z : ℂ} (hz : z ∈ Ω) :
    ‖ρ z - (z + 1 / 2 - 1 / p) - lam p W z‖ =
      ‖Υ (ρ z) - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * ρ z)‖ /
        (Real.pi * p) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : ρ z - (z + 1 / 2 - 1 / p) - lam p W z = -I / (Real.pi * p) *
      (Υ (ρ z) - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * ρ z)) := by
    simp only [lam, ← hρ.comp_eq z hz]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [e, norm_mul, norm_div, norm_neg, norm_I, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hp.le]
  ring

/-! ### The behaviour of `z Λ(z)` at `0` -/

/-- `z log z → 0` as `z → 0`. -/
theorem tendsto_mul_log_zero : Tendsto (fun z : ℂ ↦ z * Complex.log z) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ ↦ ‖z‖ * Real.log ‖z‖) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : ℂ)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun z : ℂ ↦ |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖) (𝓝 0) (𝓝 0) := by
    have := h1.abs.add ((continuous_norm.tendsto (0 : ℂ)).const_mul Real.pi)
    simpa using this
  refine squeeze_zero_norm (fun z ↦ ?_) h2
  rw [norm_mul]
  have hlog : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
    calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |Real.log ‖z‖| + Real.pi := by
          rw [Complex.log_re, Complex.log_im]
          gcongr
          exact Complex.abs_arg_le_pi z
  calc ‖z‖ * ‖Complex.log z‖ ≤ ‖z‖ * (|Real.log ‖z‖| + Real.pi) := by gcongr
    _ = |‖z‖ * Real.log ‖z‖| + Real.pi * ‖z‖ := by
        rw [abs_mul, abs_norm]
        ring

/-- `z Λ(z) → 0` as `z → 0` in `ℍ` (from the normalization `W_p(z) = log z + o(1)`). -/
theorem tendsto_mul_lam_zero {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W) :
    Tendsto (fun z ↦ z * lam p W z) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun z : ℂ ↦ z * Complex.log z) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    tendsto_mul_log_zero.mono_left nhdsWithin_le_nhds
  set c : ℂ := (Real.log (extremalValue p / Real.pi) : ℂ) + upsilonConst p with hc
  have h3 := (((((hid.mul hW.tendsto_sub_log).add hlog).sub (hid.mul_const c)).const_mul
    (I / (Real.pi * p))).sub (hid.mul hid)).add (hid.mul_const (1 / (2 * p) : ℂ))
  have h4 : Tendsto (fun z ↦ z * lam p W z) (𝓝[upperHalfPlane] 0)
      (𝓝 (I / (Real.pi * p) * (0 * 0 + 0 - 0 * c) - 0 * 0 + 0 * (1 / (2 * p) : ℂ))) :=
    h3.congr fun z ↦ by
      simp only [lam, shiftedMap, hc]
      ring
  simpa using h4

/-! ### Polynomial growth in the sector -/

/-- Harnack's inequality for `Im G_p`: `Im G_p(z) ≥ Im z / (2 (1 + |z|²)) · Im G_p(i)`. -/
theorem im_cauchyG_ge {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    z.im / (2 * (1 + ‖z‖ ^ 2)) * (cauchyG p φ I).im ≤ (cauchyG p φ z).im := by
  have hI : (I : ℂ) ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hy : 0 < z.im := hz
  have hint : ∀ w : ℂ, w ∈ upperHalfPlane →
      Integrable fun t : ℝ ↦ t ^ 2 * w.im * ‖φ t‖ ^ p / ‖(t : ℂ) - w‖ ^ 2 := fun w hw ↦ by
    refine ((integrable_cauchyG_integrand hφ hw).const_mul w).im.congr (ae_of_all _ fun t ↦ ?_)
    simp only [RCLike.im_to_complex]
    exact im_mul_cauchyG_integrand hw t _
  rw [im_cauchyG hφ hz, im_cauchyG hφ hI, ← integral_const_mul]
  refine integral_mono ((hint I hI).const_mul _) (hint z hz) fun t ↦ ?_
  have hw : 0 ≤ ‖φ t‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
  have hD : 0 < ‖(t : ℂ) - z‖ ^ 2 := pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hz t)) 2
  have hDI : ‖(t : ℂ) - I‖ ^ 2 = t ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hDz : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hN : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle : ‖(t : ℂ) - z‖ ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) * (t ^ 2 + 1) := by
    rw [hDz, hN]
    nlinarith [sq_nonneg (t + z.re), sq_nonneg (t * z.re), sq_nonneg (t * z.im),
      sq_nonneg z.re, sq_nonneg z.im, sq_nonneg t]
  simp only [I_im, mul_one, hDI]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hD]
  have h1 : 0 ≤ t ^ 2 * z.im * ‖φ t‖ ^ p := mul_nonneg (mul_nonneg (sq_nonneg t) hy.le) hw
  calc z.im * (t ^ 2 * ‖φ t‖ ^ p) * ‖(t : ℂ) - z‖ ^ 2
      = t ^ 2 * z.im * ‖φ t‖ ^ p * ‖(t : ℂ) - z‖ ^ 2 := by ring
    _ ≤ t ^ 2 * z.im * ‖φ t‖ ^ p * (2 * (1 + ‖z‖ ^ 2) * (t ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hle h1

/-- Polynomial growth of `Ψ_p` on `{|z| ≤ 2 Im z, |z| ≥ 1}`: `|Ψ_p(z) - Ψ_p(i)| ≤ A |z|³`
(mean value inequality on the segment `[i, z]`, with `|Ψ_p'| = 𝓜_p / |G_p|` and Harnack's
inequality). -/
theorem exists_norm_shiftedMap_sub_le {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, ‖z‖ ≤ 2 * z.im → 1 ≤ ‖z‖ →
      ‖shiftedMap p W z - shiftedMap p W I‖ ≤ A * ‖z‖ ^ 3 := by
  have hI : (I : ℂ) ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hM : 0 < extremalValue p := hφ.extremalValue_pos hp
  set g₁ := (cauchyG p φ I).im
  have hg : 0 < g₁ := im_cauchyG_pos hp hφ hI
  refine ⟨16 * extremalValue p / g₁, by positivity, fun z hz hz1 ↦ ?_⟩
  set N := ‖z‖
  have hseg : ∀ w ∈ segment ℝ I z, 1 / 2 ≤ w.im ∧ ‖w‖ ≤ N := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · simp only [add_im, real_smul, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_mul]
      nlinarith
    · calc ‖a • I + b • z‖ ≤ ‖a • I‖ + ‖b • z‖ := norm_add_le _ _
        _ = a + b * N := by
            rw [norm_smul, norm_smul, norm_I, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
              mul_one]
        _ ≤ N := by nlinarith
  have hbound : ∀ w ∈ segment ℝ I z,
      ‖(extremalValue p : ℂ) / cauchyG p φ w‖ ≤ 8 * extremalValue p / g₁ * N ^ 2 := by
    intro w hw
    obtain ⟨hwim, hwN⟩ := hseg w hw
    have hwH : w ∈ upperHalfPlane := lt_of_lt_of_le (by norm_num) hwim
    have h1 := im_cauchyG_ge hφ.1.1 hwH
    have h2 : (cauchyG p φ w).im ≤ ‖cauchyG p φ w‖ :=
      (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : 1 / (4 * (1 + N ^ 2)) * g₁ ≤ w.im / (2 * (1 + ‖w‖ ^ 2)) * g₁ := by
      refine mul_le_mul_of_nonneg_right ?_ hg.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖w‖ ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwN 2
      nlinarith
    have h4 : 0 < 1 / (4 * (1 + N ^ 2)) * g₁ := by positivity
    have h5 : 1 / (4 * (1 + N ^ 2)) * g₁ ≤ ‖cauchyG p φ w‖ := h3.trans (h1.trans h2)
    rw [norm_div, norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ (h4.trans_le h5)]
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hz1
    calc extremalValue p = 8 * extremalValue p / g₁ * (1 / 8 * g₁) := by
          field_simp
      _ ≤ 8 * extremalValue p / g₁ * N ^ 2 * (1 / (4 * (1 + N ^ 2)) * g₁) := by
          have e : 8 * extremalValue p / g₁ * N ^ 2 * (1 / (4 * (1 + N ^ 2)) * g₁) =
              8 * extremalValue p / g₁ * (N ^ 2 / (4 * (1 + N ^ 2)) * g₁) := by ring
          rw [e]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg.le) (by positivity)
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
      _ ≤ 8 * extremalValue p / g₁ * N ^ 2 * ‖cauchyG p φ w‖ :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := shiftedMap p W) (f' := fun w ↦ (extremalValue p : ℂ) / cauchyG p φ w)
    (s := segment ℝ I z) (x := I) (y := z)
    (fun w hw ↦ (PhaseQuadrantAux.hasDerivAt_shiftedMap hW
      (lt_of_lt_of_le (by norm_num) (hseg w hw).1)).hasDerivWithinAt)
    hbound (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have hzI : ‖z - I‖ ≤ 2 * N := by
    calc ‖z - I‖ ≤ ‖z‖ + ‖I‖ := norm_sub_le _ _
      _ ≤ 2 * N := by
          rw [norm_I]
          linarith
  calc ‖shiftedMap p W z - shiftedMap p W I‖ ≤ 8 * extremalValue p / g₁ * N ^ 2 * ‖z - I‖ := hmv
    _ ≤ 8 * extremalValue p / g₁ * N ^ 2 * (2 * N) :=
        mul_le_mul_of_nonneg_left hzI (by positivity)
    _ = 16 * extremalValue p / g₁ * N ^ 3 := by ring

/-- Polynomial growth of `Λ` on `{|z| ≤ 2 Im z, |z| ≥ 1}`. -/
theorem exists_norm_lam_le {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, ‖z‖ ≤ 2 * z.im → 1 ≤ ‖z‖ → ‖lam p W z‖ ≤ A * ‖z‖ ^ 3 := by
  obtain ⟨A, hA, hAb⟩ := exists_norm_shiftedMap_sub_le hp hφ hW
  set D := ‖shiftedMap p W I - upsilonConst p‖
  refine ⟨(A + D) / (Real.pi * p) + 1 + 1 / (2 * p), by positivity, fun z hz hz1 ↦ ?_⟩
  have h3 : 1 ≤ ‖z‖ ^ 3 := one_le_pow₀ hz1
  have h13 : ‖z‖ ≤ ‖z‖ ^ 3 := by
    calc ‖z‖ = ‖z‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖z‖ ^ 3 := pow_le_pow_right₀ hz1 (by norm_num)
  have hΨ : ‖shiftedMap p W z - upsilonConst p‖ ≤ (A + D) * ‖z‖ ^ 3 := by
    calc ‖shiftedMap p W z - upsilonConst p‖
        = ‖(shiftedMap p W z - shiftedMap p W I) + (shiftedMap p W I - upsilonConst p)‖ := by
          ring_nf
      _ ≤ ‖shiftedMap p W z - shiftedMap p W I‖ + D := norm_add_le _ _
      _ ≤ A * ‖z‖ ^ 3 + D * ‖z‖ ^ 3 := by
          have := hAb z hz hz1
          nlinarith [norm_nonneg (shiftedMap p W I - (upsilonConst p : ℂ))]
      _ = (A + D) * ‖z‖ ^ 3 := by ring
  have hc : ‖I / ((Real.pi : ℂ) * p)‖ = 1 / (Real.pi * p) := by
    rw [norm_div, norm_I, norm_mul, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg hp.le]
  have hc2 : ‖(1 : ℂ) / (2 * p)‖ = 1 / (2 * p) := by
    rw [norm_div, norm_one, norm_mul, norm_real, Real.norm_of_nonneg hp.le]
    simp
  calc ‖lam p W z‖ ≤ ‖I / ((Real.pi : ℂ) * p) * (shiftedMap p W z - upsilonConst p) - z‖ +
        ‖(1 : ℂ) / (2 * p)‖ := norm_add_le _ _
    _ ≤ ‖I / ((Real.pi : ℂ) * p) * (shiftedMap p W z - upsilonConst p)‖ + ‖z‖ +
        ‖(1 : ℂ) / (2 * p)‖ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ 1 / (Real.pi * p) * ((A + D) * ‖z‖ ^ 3) + ‖z‖ ^ 3 + 1 / (2 * p) * ‖z‖ ^ 3 := by
          rw [norm_mul, hc, hc2]
          have h0 : 0 ≤ 1 / (2 * p) := by positivity
          gcongr
          nlinarith
    _ = ((A + D) / (Real.pi * p) + 1 + 1 / (2 * p)) * ‖z‖ ^ 3 := by ring

/-! ### The Phragmén–Lindelöf step -/

/-- `‖1 + i‖ ≤ 2`. -/
theorem norm_one_add_I_le : ‖(1 + I : ℂ)‖ ≤ 2 := by
  calc ‖(1 + I : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖I‖ := norm_add_le _ _
    _ = 2 := by
        rw [norm_one, norm_I]
        norm_num

/-- `1 ≤ ‖1 + i‖`. -/
theorem one_le_norm_one_add_I : 1 ≤ ‖(1 + I : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (1 + I : ℂ)
  simpa using h

/-- `t⁴ ≤ 256 e^t` for `t ≥ 0`. -/
theorem pow_four_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 4 ≤ 256 * Real.exp t := by
  have h1 : t / 4 ≤ Real.exp (t / 4) := by
    have := Real.add_one_le_exp (t / 4)
    linarith
  have h2 : (t / 4) ^ 4 ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have h3 : Real.exp (t / 4) ^ 4 = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3] at h2
  nlinarith

/-- **Phragmén–Lindelöf step.** If `z Λ(z)` is bounded on the ray `arg z = π/4` far from `0`,
then it is bounded on the closed sector `|Re z| ≤ Im z`: it is bounded on the ray
`arg z = 3π/4` by the symmetry of `Λ`, tends to `0` at `0`, and has polynomial growth. -/
theorem exists_norm_mul_lam_le {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hev : ∀ z, φ (-z) = φ z) (hW : IsNormalizedPrimitive p φ W)
    (hray : ∃ C₀ R₀ : ℝ, ∀ t : ℝ, R₀ ≤ t →
      ‖(1 + I) * (t : ℂ) * lam p W ((1 + I) * t)‖ ≤ C₀) :
    ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ z.im → ‖z * lam p W z‖ ≤ C := by
  obtain ⟨C₀, R₀, hC₀⟩ := hray
  set g : ℂ → ℂ := fun z ↦ z * lam p W z with hg
  set f : ℂ → ℂ := fun ζ ↦ g ((1 + I) * ζ) with hf
  have hre : ∀ ζ : ℂ, ((1 + I) * ζ).re = ζ.re - ζ.im := fun ζ ↦ by simp
  have him : ∀ ζ : ℂ, ((1 + I) * ζ).im = ζ.re + ζ.im := fun ζ ↦ by
    simp
    ring
  have hmem : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → ζ ≠ 0 → (1 + I) * ζ ∈ upperHalfPlane := by
    intro ζ h1 h2 h0
    change 0 < ((1 + I) * ζ).im
    rw [him]
    rcases h1.lt_or_eq with h | h
    · linarith
    · rcases h2.lt_or_eq with h' | h'
      · linarith
      · exact absurd (Complex.ext h.symm h'.symm) h0
  have hgd : ∀ z ∈ upperHalfPlane, DifferentiableAt ℂ g z := by
    intro z hz
    have hΨ := hW.differentiableOn_shiftedMap.differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hz)
    have hl : DifferentiableAt ℂ (lam p W) z := by
      unfold lam
      exact (((hΨ.sub_const _).const_mul _).sub differentiableAt_id).add_const _
    exact differentiableAt_id.mul hl
  have hfd : ∀ ζ : ℂ, 0 ≤ ζ.re → 0 ≤ ζ.im → ζ ≠ 0 → DifferentiableAt ℂ f ζ := by
    intro ζ h1 h2 h0
    exact (hgd _ (hmem ζ h1 h2 h0)).comp ζ (differentiableAt_id.const_mul _)
  have hf0 : f 0 = 0 := by simp [hf, hg]
  have hcont : ContinuousOn f (Ici (0 : ℝ) ×ℂ Ici (0 : ℝ)) := by
    intro ζ hζ
    by_cases h0 : ζ = 0
    · subst h0
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ := (Metric.tendsto_nhdsWithin_nhds.1 (tendsto_mul_lam_zero hW)) ε hε
      refine ⟨δ / 2, by positivity, fun ξ hξ hdist ↦ ?_⟩
      rw [hf0]
      by_cases hξ0 : ξ = 0
      · rw [hξ0, hf0, dist_self]
        exact hε
      · refine hδ' (hmem ξ hξ.1 hξ.2 hξ0) ?_
        rw [dist_zero_right] at hdist ⊢
        calc ‖(1 + I) * ξ‖ = ‖(1 + I : ℂ)‖ * ‖ξ‖ := norm_mul _ _
          _ ≤ 2 * ‖ξ‖ := mul_le_mul_of_nonneg_right norm_one_add_I_le (norm_nonneg _)
          _ < δ := by linarith
    · exact (hfd ζ hζ.1 hζ.2 h0).continuousAt.continuousWithinAt
  have hd : DiffContOnCl ℂ f (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
    refine ⟨fun ζ hζ ↦ (hfd ζ (le_of_lt hζ.1) (le_of_lt hζ.2) fun h ↦ ?_).differentiableWithinAt,
      ?_⟩
    · have h1 : 0 < ζ.re := hζ.1
      rw [h, zero_re] at h1
      exact lt_irrefl _ h1
    · rw [closure_reProdIm, closure_Ioi]
      exact hcont
  obtain ⟨A, hA, hAb⟩ := exists_norm_lam_le hp hφ hW
  have hB : ∃ c < (2 : ℝ), ∃ B, f =O[Bornology.cobounded ℂ ⊓ 𝓟 (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ))]
      fun ζ ↦ Real.exp (B * ‖ζ‖ ^ c) := by
    refine ⟨1, by norm_num, 1, Asymptotics.IsBigO.of_bound (A * 4096) ?_⟩
    rw [eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with ζ hζ1 hζQ
    have hζre : 0 < ζ.re := hζQ.1
    have hζim : 0 < ζ.im := hζQ.2
    have hzn : ‖(1 + I) * ζ‖ = ‖(1 + I : ℂ)‖ * ‖ζ‖ := norm_mul _ _
    have hz1 : 1 ≤ ‖(1 + I) * ζ‖ := by
      rw [hzn]
      nlinarith [one_le_norm_one_add_I]
    have hz2 : ‖(1 + I) * ζ‖ ≤ 2 * ‖ζ‖ := by
      rw [hzn]
      exact mul_le_mul_of_nonneg_right norm_one_add_I_le (norm_nonneg _)
    have hzim : ‖(1 + I) * ζ‖ ≤ 2 * ((1 + I) * ζ).im := by
      have h := Complex.norm_le_abs_re_add_abs_im ((1 + I) * ζ)
      rw [hre, him] at h
      rw [him]
      have h1 : |ζ.re - ζ.im| ≤ ζ.re + ζ.im := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_of_pos (by linarith : 0 < ζ.re + ζ.im)] at h
      linarith
    have h4 := hAb _ hzim hz1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, Real.rpow_one]
    have h5 : ‖(1 + I) * ζ‖ ^ 4 ≤ (2 * ‖ζ‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hz2 4
    have h6 := pow_four_le_exp (norm_nonneg ζ)
    calc ‖f ζ‖ = ‖(1 + I) * ζ‖ * ‖lam p W ((1 + I) * ζ)‖ := norm_mul _ _
      _ ≤ ‖(1 + I) * ζ‖ * (A * ‖(1 + I) * ζ‖ ^ 3) :=
          mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = A * ‖(1 + I) * ζ‖ ^ 4 := by ring
      _ ≤ A * (2 * ‖ζ‖) ^ 4 := mul_le_mul_of_nonneg_left h5 hA
      _ = A * 16 * ‖ζ‖ ^ 4 := by ring
      _ ≤ A * 16 * (256 * Real.exp ‖ζ‖) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = A * 4096 * Real.exp ‖ζ‖ := by ring
  have hsym : ∀ z ∈ upperHalfPlane, ‖g (-starRingEnd ℂ z)‖ = ‖g z‖ := by
    intro z hz
    simp only [hg, lam_neg_conj hp hW hev hz]
    rw [neg_mul_neg, ← map_mul, Complex.norm_conj]
  have hfI : ∀ x : ℝ, 0 ≤ x → ‖f (x * I)‖ = ‖f x‖ := by
    intro x hx
    rcases hx.lt_or_eq with h | h
    · have hz := hmem (x : ℂ) (by simpa using hx) (by simp) (by exact_mod_cast h.ne')
      have e : (1 + I) * ((x : ℂ) * I) = -starRingEnd ℂ ((1 + I) * x) := by
        simp only [map_mul, map_add, map_one, conj_I, conj_ofReal]
        ring_nf
        rw [I_sq]
        ring
      simp only [hf]
      rw [e, hsym _ hz]
    · subst h
      simp
  set R₁ := max R₀ 0
  have hcontR : ContinuousOn (fun x : ℝ ↦ f x) (Icc 0 R₁) :=
    hcont.comp continuous_ofReal.continuousOn fun x hx ↦
      ⟨by simpa using hx.1, by simp⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontR
  have hreal : ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ max C₀ M := by
    intro x hx
    rcases le_or_gt R₁ x with h | h
    · exact (hC₀ x ((le_max_left _ _).trans h)).trans (le_max_left _ _)
    · exact (hM x ⟨hx, h.le⟩).trans (le_max_right _ _)
  refine ⟨max C₀ M, fun z hz ↦ ?_⟩
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hζre : 0 ≤ ((1 - I) / 2 * z).re := by
    simp
    linarith
  have hζim : 0 ≤ ((1 - I) / 2 * z).im := by
    simp
    linarith
  have hPL := PhragmenLindelof.quadrant_I (C := max C₀ M) (z := (1 - I) / 2 * z) hd hB hreal
    (fun x hx ↦ (hfI x hx).le.trans (hreal x hx)) hζre hζim
  have e : (1 + I) * ((1 - I) / 2 * z) = z := by
    ring_nf
    rw [I_sq]
    ring
  simpa only [hf, hg, e] using hPL

/-! ### The Laplace part -/

/-- `‖∫₀^∞ e^{-zξ} B(ξ) dξ‖ ≤ C / (Re z - a - 1)` for `Re z > a + 1`, when
`|B(t)| ≤ C e^{(a + 1)|t|}` on the real line. -/
theorem norm_laplace_le {a C : ℝ} {B : ℂ → ℂ}
    (hC : ∀ t : ℝ, ‖B t‖ ≤ C * Real.exp ((a + 1) * |t|)) {z : ℂ} (hz : a + 1 < z.re) :
    ‖∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ‖ ≤ C / (z.re - a - 1) := by
  set y := z.re - a - 1 with hy
  have hy0 : 0 < y := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-y * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hy0).const_mul C
  have hval : ∫ t in Ioi (0 : ℝ), C * Real.exp (-y * t) = C / y := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -y < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  rw [← hval]
  refine norm_integral_le_of_norm_le hint ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 : 0 < t := ht
  have hBt := hC t
  rw [abs_of_pos ht0] at hBt
  rw [norm_mul, neg_mul, AmplitudesLaplace.norm_cexp_neg_mul_ofReal]
  calc Real.exp (-(z.re * t)) * ‖B t‖
      ≤ Real.exp (-(z.re * t)) * (C * Real.exp ((a + 1) * t)) :=
        mul_le_mul_of_nonneg_left hBt (Real.exp_pos _).le
    _ = C * Real.exp (-y * t) := by
        rw [mul_left_comm, ← Real.exp_add, hy]
        ring_nf

/-- `Im (z + 1/2 - 1/p) = Im z`. -/
theorem im_add_const (z : ℂ) (p : ℝ) : (z + 1 / 2 - 1 / (p : ℂ)).im = z.im := by
  rw [show z + 1 / 2 - 1 / (p : ℂ) = z + ((1 / 2 - 1 / p : ℝ) : ℂ) by push_cast; ring]
  simp

/-- `Im w ≥ Im z - |w - (z + 1/2 - 1/p)|`. -/
theorem im_phase_ge (w z : ℂ) (p : ℝ) : z.im - ‖w - (z + 1 / 2 - 1 / p)‖ ≤ w.im := by
  have h := (abs_le.1 (Complex.abs_im_le_norm (w - (z + 1 / 2 - 1 / p)))).1
  rw [sub_im, im_add_const] at h
  linarith

/-- `e^{-π s} ≤ 1 / s` for `s > 0`. -/
theorem exp_neg_pi_mul_le {s : ℝ} (hs : 0 < s) : Real.exp (-(Real.pi * s)) ≤ 1 / s := by
  have h1 : s ≤ Real.exp (Real.pi * s) := by
    have h2 := Real.add_one_le_exp s
    have h3 : Real.exp s ≤ Real.exp (Real.pi * s) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hs h1

/-- On the ray `arg z = π/4`, `z Λ(z)` is bounded far from `0`: there `ϱ_p` has the Laplace
representation of Lemma 6.5, and the error term of the expansion of `Υ_p` is exponentially
small. -/
theorem exists_ray_bound {p a : ℝ} (hp : 0 < p) {W Υ ρ B : ℂ → ℂ}
    (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W))
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W)
    (hB : IsLaplaceKernel a B)
    (hρB : ∀ z : ℂ, 0 < z.im → a < z.re → ρ z = laplacePhase p B z) {C Y : ℝ}
    (hC : ∀ z : ℂ, Y ≤ z.im → ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I -
      p * Real.pi * I * z)‖ ≤ C * Real.exp (-2 * Real.pi * z.im)) :
    ∃ C₀ R₀ : ℝ, ∀ t : ℝ, R₀ ≤ t →
      ‖(1 + I) * (t : ℂ) * lam p W ((1 + I) * t)‖ ≤ C₀ := by
  obtain ⟨CB, hCB⟩ := AmplitudesLaplace.kernel_bound hB one_pos
  set CB' := max CB 0
  have hCB0 : 0 ≤ CB' := le_max_right _ _
  have hCBb : ∀ t : ℝ, ‖B t‖ ≤ CB' * Real.exp ((a + 1) * |t|) := fun t ↦
    (hCB t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hπp : 0 < Real.pi * p := by positivity
  refine ⟨4 * CB' + 2 * (|C| * Real.exp (2 * Real.pi * CB') / (Real.pi * p)),
    max (max (a + 2) (2 * (a + 1))) (max (Y + CB') 1), fun t ht ↦ ?_⟩
  have ht1 : a + 2 ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : 2 * (a + 1) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht3 : Y + CB' ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have ht4 : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  set z : ℂ := (1 + I) * t with hz
  have hzre : z.re = t := by simp [hz]
  have hzim : z.im = t := by simp [hz]
  have hzn : ‖z‖ ≤ 2 * t := by
    rw [hz, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right norm_one_add_I_le (by linarith)
  have hzΩ : z ∈ phaseDomain p W := by
    refine hquad ⟨by rw [hzre]; linarith, by rw [hzim]; linarith, ?_⟩
    have := Complex.abs_re_le_norm z
    rw [hzre, abs_of_pos (by linarith)] at this
    linarith
  have hL : ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ CB' / (t - a - 1) := by
    rw [hρB z (by rw [hzim]; linarith) (by rw [hzre]; linarith), laplacePhase,
      add_sub_cancel_left]
    have := norm_laplace_le hCBb (z := z) (by rw [hzre]; linarith)
    rwa [hzre] at this
  have hta : 0 < t - a - 1 := by linarith
  have hL1 : CB' / (t - a - 1) ≤ CB' := div_le_self hCB0 (by linarith)
  have hwim : t - CB' ≤ (ρ z).im := by
    have := im_phase_ge (ρ z) z p
    rw [hzim] at this
    linarith
  have hY : Y ≤ (ρ z).im := by linarith
  have hE : ‖ρ z - (z + 1 / 2 - 1 / p) - lam p W z‖ ≤
      |C| * Real.exp (2 * Real.pi * CB') / (Real.pi * p) * Real.exp (-(2 * Real.pi * t)) := by
    rw [norm_phase_sub_lam hp hρ hzΩ, div_le_iff₀ hπp]
    refine (hC _ hY).trans ?_
    have h1 : Real.exp (-2 * Real.pi * (ρ z).im) ≤
        Real.exp (2 * Real.pi * CB') * Real.exp (-(2 * Real.pi * t)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_pos]
    calc C * Real.exp (-2 * Real.pi * (ρ z).im)
        ≤ |C| * (Real.exp (2 * Real.pi * CB') * Real.exp (-(2 * Real.pi * t))) :=
          mul_le_mul (le_abs_self C) h1 (Real.exp_pos _).le (abs_nonneg C)
      _ = |C| * Real.exp (2 * Real.pi * CB') / (Real.pi * p) *
          Real.exp (-(2 * Real.pi * t)) * (Real.pi * p) := by
          field_simp
  have hlam : ‖lam p W z‖ ≤ CB' / (t - a - 1) +
      |C| * Real.exp (2 * Real.pi * CB') / (Real.pi * p) * Real.exp (-(2 * Real.pi * t)) := by
    have h := norm_sub_le (ρ z - (z + 1 / 2 - 1 / p))
      (ρ z - (z + 1 / 2 - 1 / p) - lam p W z)
    rw [sub_sub_cancel] at h
    linarith
  have hexp : t * Real.exp (-(2 * Real.pi * t)) ≤ 1 := by
    have h1 : t ≤ Real.exp (2 * Real.pi * t) := by
      have h2 := Real.add_one_le_exp t
      have h3 : Real.exp t ≤ Real.exp (2 * Real.pi * t) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact h1
  have hfrac : t * (CB' / (t - a - 1)) ≤ 2 * CB' := by
    rw [mul_div_assoc', div_le_iff₀ hta]
    nlinarith
  set K := |C| * Real.exp (2 * Real.pi * CB') / (Real.pi * p)
  have hK0 : 0 ≤ K := by positivity
  calc ‖z * lam p W z‖ = ‖z‖ * ‖lam p W z‖ := norm_mul _ _
    _ ≤ 2 * t * (CB' / (t - a - 1) + K * Real.exp (-(2 * Real.pi * t))) :=
        mul_le_mul hzn hlam (norm_nonneg _) (by linarith)
    _ = 2 * (t * (CB' / (t - a - 1))) + 2 * (K * (t * Real.exp (-(2 * Real.pi * t)))) := by
        ring
    _ ≤ 2 * (2 * CB') + 2 * (K * 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hfrac zero_le_two)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hK0) zero_le_two)
    _ = 4 * CB' + 2 * K := by ring

/-- In the sector `|Re z| ≤ Im z`, far from `0`: if `z Λ(z)` is bounded there, then the sector
lies in `Ω_p` (as `Re Ψ_p > 0`) and `ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)`. -/
theorem exists_sector_bound {p : ℝ} (hp : 0 < p) {W Υ ρ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W)) {C Y CΛ : ℝ}
    (hC : ∀ z : ℂ, Y ≤ z.im → ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I -
      p * Real.pi * I * z)‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    (hΛ : ∀ z : ℂ, |z.re| ≤ z.im → ‖z * lam p W z‖ ≤ CΛ) :
    ∃ C₁ R₁ : ℝ, 0 ≤ C₁ ∧ 1 ≤ R₁ ∧ ∀ z : ℂ, |z.re| ≤ z.im → R₁ ≤ ‖z‖ →
      z ∈ phaseDomain p W ∧ ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ C₁ / ‖z‖ := by
  have hπp : 0 < Real.pi * p := by positivity
  set κ := upsilonConst p with hκ
  set T := max Y 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  set D₂ := |CΛ| + |C| / (Real.pi * p) with hD₂
  set D := |CΛ| + T + (|C| + |κ|) / (Real.pi * p) + 1 with hD
  have hD0 : 1 ≤ D := by
    have : 0 ≤ (|C| + |κ|) / (Real.pi * p) := by positivity
    have := abs_nonneg CΛ
    linarith
  set K := |C| * Real.exp (2 * Real.pi * D₂) / (Real.pi * p) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨|CΛ| + K, 2 * D, add_nonneg (abs_nonneg _) hK0, by linarith, fun z hz hzR ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hzim : ‖z‖ ≤ 2 * z.im := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    have h0 : 0 ≤ z.im := (abs_nonneg _).trans hz
    rw [abs_of_nonneg h0] at h
    linarith
  have hlam : ‖lam p W z‖ ≤ |CΛ| / ‖z‖ := by
    rw [le_div_iff₀ hz0, mul_comm, ← norm_mul]
    exact (hΛ z hz).trans (le_abs_self _)
  have hlam1 : ‖lam p W z‖ ≤ |CΛ| := hlam.trans (div_le_self (abs_nonneg _) hz1)
  have hlamim : -|CΛ| ≤ (lam p W z).im :=
    (neg_le_neg hlam1).trans (abs_le.1 (Complex.abs_im_le_norm _)).1
  have hΨre : κ + Real.pi * p * (‖z‖ / 2 - |CΛ|) ≤ (shiftedMap p W z).re := by
    rw [re_shiftedMap_eq hp]
    have : ‖z‖ / 2 - |CΛ| ≤ z.im + (lam p W z).im := by linarith
    nlinarith
  have hgap : T + (|C| + |κ|) / (Real.pi * p) + 1 ≤ ‖z‖ / 2 - |CΛ| := by
    rw [hD] at hzR
    linarith
  have hmul : Real.pi * p * T + (|C| + |κ|) + Real.pi * p ≤
      Real.pi * p * (‖z‖ / 2 - |CΛ|) := by
    have := mul_le_mul_of_nonneg_left hgap hπp.le
    have e : Real.pi * p * (T + (|C| + |κ|) / (Real.pi * p) + 1) =
        Real.pi * p * T + (|C| + |κ|) + Real.pi * p := by
      field_simp
    linarith
  have hκabs := neg_abs_le κ
  have hΨpos : 0 < (shiftedMap p W z).re := by
    have : 0 ≤ Real.pi * p * T := by positivity
    have := abs_nonneg C
    linarith
  have hzH : 0 < z.im := by linarith
  have hzΩ : z ∈ phaseDomain p W := ⟨hzH, mem_periodicDomain_of_re_pos hΨpos⟩
  refine ⟨hzΩ, ?_⟩
  have hw : 0 < (ρ z).im := hρ.mapsTo hzΩ
  have hΥw : Υ (ρ z) = shiftedMap p W z := hρ.comp_eq z hzΩ
  have hTw : T < (ρ z).im := by
    by_contra hcon
    rw [not_lt] at hcon
    have h := PhaseMapAux.re_upsilon_le hp (upsilonMonotone p) hΥ hC le_rfl hw hcon
    rw [hΥw, ← hκ, ← hT] at h
    have := abs_nonneg κ
    linarith
  have hY : Y ≤ (ρ z).im := (le_max_left _ _).trans hTw.le
  have hre := (PhaseMapAux.abs_re_im_sub_le_of_norm_le (hC _ hY)).1
  have hCe : C * Real.exp (-2 * Real.pi * (ρ z).im) ≤ |C| := by
    have he : Real.exp (-2 * Real.pi * (ρ z).im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.pi_pos]
    calc C * Real.exp (-2 * Real.pi * (ρ z).im) ≤ |C| * Real.exp (-2 * Real.pi * (ρ z).im) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg C)
      _ = |C| := mul_one _
  have hwim : ‖z‖ / 2 - D₂ ≤ (ρ z).im := by
    rw [hΥw, ← hκ] at hre
    have h1 := (abs_le.1 (hre.trans hCe)).2
    have h2 : Real.pi * p * (‖z‖ / 2 - |CΛ|) - |C| ≤ Real.pi * p * (ρ z).im := by
      linarith
    have h3 : Real.pi * p * (‖z‖ / 2 - D₂) = Real.pi * p * (‖z‖ / 2 - |CΛ|) - |C| := by
      rw [hD₂]
      field_simp
      ring
    rw [← h3] at h2
    exact le_of_mul_le_mul_left h2 hπp
  have hE : ‖ρ z - (z + 1 / 2 - 1 / p) - lam p W z‖ ≤ K / ‖z‖ := by
    rw [norm_phase_sub_lam hp hρ hzΩ, div_le_iff₀ hπp]
    refine (hC _ hY).trans ?_
    have h1 : Real.exp (-2 * Real.pi * (ρ z).im) ≤
        Real.exp (2 * Real.pi * D₂) * Real.exp (-(Real.pi * ‖z‖)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [Real.pi_pos]
    have h2 := exp_neg_pi_mul_le hz0
    calc C * Real.exp (-2 * Real.pi * (ρ z).im)
        ≤ |C| * (Real.exp (2 * Real.pi * D₂) * (1 / ‖z‖)) :=
          mul_le_mul (le_abs_self C) (h1.trans (mul_le_mul_of_nonneg_left h2
            (Real.exp_pos _).le)) (Real.exp_pos _).le (abs_nonneg C)
      _ = K / ‖z‖ * (Real.pi * p) := by
          rw [hK]
          field_simp
  have h := norm_sub_le (lam p W z) (lam p W z - (ρ z - (z + 1 / 2 - 1 / p)))
  rw [sub_sub_cancel] at h
  have e : ‖lam p W z - (ρ z - (z + 1 / 2 - 1 / p))‖ =
      ‖ρ z - (z + 1 / 2 - 1 / p) - lam p W z‖ := norm_sub_rev _ _
  rw [e] at h
  calc ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ |CΛ| / ‖z‖ + K / ‖z‖ := by linarith
    _ = (|CΛ| + K) / ‖z‖ := by ring

/-! ### Assembly -/

/-- **Uniform asymptotics of the phase map**, from Lemma 6.3 (`hquad`) and a Laplace
representation of `ϱ_p` on `{Re z > a, Im z > 0}`. Near the imaginary axis
(`0 ≤ Re z ≤ Im z / 2`) the estimates come from the Phragmén–Lindelöf step and Cauchy's estimate
on the disc of radius `Im z / 4`; elsewhere from the Laplace representation. -/
theorem exists_asymptotic_of_laplace {p a : ℝ} (hp : 0 < p) {φ W Υ ρ B : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z) (hW : IsNormalizedPrimitive p φ W)
    (hΥ : IsPeriodicPrimitive p Υ) (hImg : PeriodicImage p Υ)
    (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W))
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W)
    (hB : IsLaplaceKernel a B)
    (hρB : ∀ z : ℂ, 0 < z.im → a < z.re → ρ z = laplacePhase p B z) :
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → R ≤ ‖z‖ →
      z ∈ phaseDomain p W ∧ ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ C / ‖z‖ ∧
        ‖deriv ρ z - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨C, Y, hC⟩ := upsilonAsymptotic p hp Υ hΥ
  obtain ⟨CΛ, hΛ⟩ := exists_norm_mul_lam_le hp hφ hev hW
    (exists_ray_bound hp hρ hquad hB hρB hC)
  obtain ⟨C₁, R₁, hC₁, hR₁, hsec⟩ := exists_sector_bound hp hΥ hρ hC hΛ
  obtain ⟨-, hρd⟩ := phaseMapHolomorphic p hp φ W Υ ρ hW hΥ hImg hρ
  obtain ⟨CB, hCB⟩ := AmplitudesLaplace.kernel_bound hB one_pos
  set CB' := max CB 0
  have hCB0 : 0 ≤ CB' := le_max_right _ _
  have hCBb : ∀ t : ℝ, ‖B t‖ ≤ CB' * Real.exp ((a + 1) * |t|) := fun t ↦
    (hCB t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨8 * C₁ + 36 * CB', max (2 * R₁) (6 * (|a| + 2)),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), fun z hzre hzim hzR ↦ ?_⟩
  have hzR1 : 2 * R₁ ≤ ‖z‖ := (le_max_left _ _).trans hzR
  have hzR2 : 6 * (|a| + 2) ≤ ‖z‖ := (le_max_right _ _).trans hzR
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have haa := le_abs_self a
  have ha0 := abs_nonneg a
  have hzΩ : z ∈ phaseDomain p W := hquad ⟨hzre, hzim, by linarith⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hzre, abs_of_pos hzim] at hnorm
  have hCC : C₁ ≤ 8 * C₁ + 36 * CB' := by linarith
  refine ⟨hzΩ, ?_⟩
  rcases le_or_gt z.re (z.im / 2) with hnear | hfar
  · -- near the imaginary axis
    have hsect : |z.re| ≤ z.im := by
      rw [abs_of_nonneg hzre]
      linarith
    have hzn : ‖z‖ ≤ 3 / 2 * z.im := by linarith
    have hzim' : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
    refine ⟨((hsec z hsect (by linarith)).2).trans
      (div_le_div_of_nonneg_right hCC hz0.le), ?_⟩
    have hr : 0 < z.im / 4 := by positivity
    have hball : ∀ w ∈ Metric.closedBall z (z.im / 4),
        |w.re| ≤ w.im ∧ R₁ ≤ ‖w‖ ∧ 3 / 4 * ‖z‖ ≤ ‖w‖ := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 := (Complex.abs_re_le_norm (w - z)).trans hw
      have h2 := (Complex.abs_im_le_norm (w - z)).trans hw
      rw [sub_re, abs_le] at h1
      rw [sub_im, abs_le] at h2
      have h3 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        calc ‖z‖ = ‖w - (w - z)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖w - z‖ := norm_sub_le _ _
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    set E : ℂ → ℂ := fun w ↦ ρ w - (w + 1 / 2 - 1 / p)
    have hEd : DifferentiableOn ℂ E (phaseDomain p W) :=
      hρd.sub ((differentiableOn_id.add_const _).sub_const _)
    have hsub : Metric.closedBall z (z.im / 4) ⊆ phaseDomain p W := fun w hw ↦
      (hsec w (hball w hw).1 (hball w hw).2.1).1
    have hdc : DiffContOnCl ℂ E (Metric.ball z (z.im / 4)) := hEd.diffContOnCl_ball hsub
    have hsph : ∀ w ∈ Metric.sphere z (z.im / 4), ‖E w‖ ≤ C₁ / (3 / 4 * ‖z‖) := by
      intro w hw
      obtain ⟨h1, h2, h3⟩ := hball w (Metric.sphere_subset_closedBall hw)
      exact ((hsec w h1 h2).2).trans (div_le_div_of_nonneg_left hC₁ (by positivity) h3)
    have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc hsph
    have hρz : DifferentiableAt ℂ ρ z :=
      (hρd z hzΩ).differentiableAt ((isOpen_phaseDomain hp hW).mem_nhds hzΩ)
    have hE' : deriv E z = deriv ρ z - 1 :=
      (hρz.hasDerivAt.sub (((hasDerivAt_id z).add_const _).sub_const _)).deriv
    rw [hE'] at hder
    refine hder.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) hz0]
    have hA : C₁ * ‖z‖ * 1 ≤ C₁ * ‖z‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_left hz1 (by positivity)
    have hB' : C₁ * ‖z‖ * ‖z‖ ≤ C₁ * ‖z‖ * (3 / 2 * z.im) :=
      mul_le_mul_of_nonneg_left hzn (by positivity)
    have hC' : 0 ≤ 36 * CB' * (3 / 4 * ‖z‖ * (z.im / 4)) := by positivity
    nlinarith
  · -- away from the imaginary axis
    have hre1 : a + 1 < z.re := by linarith
    have hgap : ‖z‖ / 6 ≤ z.re - a - 1 := by linarith
    have hgap0 : 0 < ‖z‖ / 6 := by positivity
    constructor
    · rw [hρB z hzim (by linarith), laplacePhase, add_sub_cancel_left]
      refine (norm_laplace_le hCBb hre1).trans ?_
      calc CB' / (z.re - a - 1) ≤ CB' / (‖z‖ / 6) :=
            div_le_div_of_nonneg_left hCB0 hgap0 hgap
        _ = 6 * CB' / ‖z‖ := by
            field_simp
        _ ≤ (8 * C₁ + 36 * CB') / ‖z‖ :=
            div_le_div_of_nonneg_right (by linarith) hz0.le
    · have hevρ : ρ =ᶠ[𝓝 z] laplacePhase p B := by
        filter_upwards [(isOpen_upperHalfPlane.inter (AmplitudesLaplace.isOpen_re_gt a)).mem_nhds
          ⟨hzim, (by linarith : a < z.re)⟩] with w hw using hρB w hw.1 hw.2
      rw [hevρ.deriv_eq, (AmplitudesLaplace.hasDerivAt_laplacePhase hB (by linarith)).deriv,
        add_sub_cancel_left]
      refine (AmplitudesLaplace.norm_laplace_kernelOne_le hCBb hre1).trans ?_
      have hsq : (‖z‖ / 6) ^ 2 ≤ (z.re - a - 1) ^ 2 := pow_le_pow_left₀ hgap0.le hgap 2
      calc CB' / (z.re - a - 1) ^ 2 ≤ CB' / (‖z‖ / 6) ^ 2 :=
            div_le_div_of_nonneg_left hCB0 (by positivity) hsq
        _ = 36 * CB' / ‖z‖ ^ 2 := by
            field_simp
            ring
        _ ≤ 36 * CB' / ‖z‖ := by
            refine div_le_div_of_nonneg_left (by positivity) hz0 ?_
            nlinarith
        _ ≤ (8 * C₁ + 36 * CB') / ‖z‖ :=
            div_le_div_of_nonneg_right (by linarith) hz0.le

end PWExtremals.PhaseQuadrantAsymptoticAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- **Uniform asymptotics of the phase map up to the imaginary axis**
(`PhaseQuadrantAsymptoticStatement`, a gap of the source used in §8), from the Schwarz
reflection principle, the tip `a_p` of Lemma 6.3, the real boundary values of `ϱ_p` on
`(a_p, ∞)` and a zero enumeration: these give (6.5)–(6.6) and the Laplace representation of
Lemma 6.5 for the given phase map, and
`PhaseQuadrantAsymptoticAux.exists_asymptotic_of_laplace` applies. -/
theorem phaseQuadrantAsymptotic_of (hS : SchwarzReflectionInput) {p : ℝ}
    (hT : TipPreimageStatement p) (hRB : PhaseRealBoundaryStatement p)
    (hE : ZeroEnumerationExistsStatement p) : PhaseQuadrantAsymptoticStatement p := by
  intro hp φ W Υ ρ hφ hev hW hcorr hconf hax hΥ hImg hρ
  obtain ⟨a, ha, htip⟩ := hT hp φ W hφ hev hW hconf
  have hquad := phaseDomainQuadrant p hp φ W a hφ hev hW hconf hax ha htip
  obtain ⟨τ, hτ, -⟩ := hE φ hφ
  have hsplit : PhaseSplitting p a ρ :=
    phaseSplitting_of_realBoundary hS hp hφ hev hW hcorr hax hΥ hImg hρ ha hquad fun x hx ↦ by
      obtain ⟨r, hr, -⟩ :=
        hRB hp φ W Υ ρ a τ hφ hev hτ hW hcorr hconf hax hΥ hImg hρ ha htip x hx
      exact ⟨r, hr⟩
  obtain ⟨ρ', hagree, hL⟩ := laplaceFromSplitting p a ρ ha.le hsplit
  obtain ⟨B, hB, hρ'B⟩ := hL.exists_isLaplaceKernel
  exact PhaseQuadrantAsymptoticAux.exists_asymptotic_of_laplace hp hφ hev hW hΥ hImg hρ hquad hB
    fun z hz hza ↦ by rw [← hagree z hz hza, hρ'B z hza]

/-- `PhaseQuadrantAsymptoticStatement p` from the literature inputs of §§2–6 at `p` and the
Schwarz reflection principle. -/
theorem phaseQuadrantAsymptotic_of_inputs {p : ℝ} (hI : MainAssemblyAux.LiteratureInputs p)
    (hS : SchwarzReflectionInput) : PhaseQuadrantAsymptoticStatement p := fun hp ↦
  phaseQuadrantAsymptotic_of hS (MainAssemblyAux.tipPreimage_of_inputs hp hI)
    (phaseRealBoundary_of_inputs hp hI) (MainAssemblyAux.zeroEnumerationExists hp hI) hp

end PWExtremals
