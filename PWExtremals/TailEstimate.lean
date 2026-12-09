/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.Competitors

/-!
# The tail estimate (Lemma 2.1)

Lemma 2.1 (`u:lem:tail`, tex lines 258–285): for an extremal function `φ` there is a constant
`C`, depending only on `p` and `𝓜_p`, with `∫_{|x|>R} |φ|^p ≤ C / (1 + R)` for `R ≥ 0`.

The proof has three steps.

1. (Bernstein) If `|φ(ξ)|^p ≥ 1/2` then `∫_{|x-ξ|≤1/2} |φ|^p ≥ c(p)` (`LocalMassStatement`).
   Bernstein's inequality for bounded functions of exponential type is not in Mathlib; it is
   the external input `BernsteinInput`.
2. (Sinc competitor) `|φ(t)|^p < 1/2` for `|t| ≥ A(p, 𝓜_p)` (`ThresholdStatement`).
3. (Self competitor) `∫_{|x|>R} |φ|^p ≤ 2 A 𝓜_p / (1 + R)` (`tail_le_of_threshold`, proved).

The constants are explicit (`localMassConst`, `tailThreshold`, `tailConst`) so that the
dependence on `(p, 𝓜_p)` only, which Lemma 5.1 needs for `φ_q` with `q` near `p`, is visible.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- External input: Bernstein's inequality for entire functions of exponential type at most `π`
bounded on the real line, `sup_ℝ |f'| ≤ π sup_ℝ |f|` (S. N. Bernstein; see B. Ya. Levin,
*Lectures on entire functions*, Lecture 28, or R. P. Boas, *Entire functions*, Theorem 11.1.2
(reference to be checked)).
Used in Lemma 2.1 (tex line 266) with `M = 1`. -/
def BernsteinInput : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → ∀ M : ℝ, (∀ x : ℝ, ‖f x‖ ≤ M) →
    ∀ x : ℝ, ‖deriv f x‖ ≤ Real.pi * M

/-- The constant `c(p) = 2^{-p-1/p} / (2π)` of the first step of Lemma 2.1: if `|φ(ξ)| ≥ 2^{-1/p}`
and `|φ'| ≤ π`, then `|φ| ≥ 2^{-1/p}/2` on `|x - ξ| ≤ 2^{-1/p}/(2π)`. -/
def localMassConst (p : ℝ) : ℝ := (2 : ℝ) ^ (-p - 1 / p) / (2 * Real.pi)

/-- The threshold `A(p, M) = max 2 (1/2 + (2/c)^{1/p} + (2/c)^{1+1/p} M)`, `c = c(p)`, beyond which
`|φ|^p < 1/2` (first half of the proof of Lemma 2.1). -/
def tailThreshold (p M : ℝ) : ℝ :=
  max 2 (1 / 2 + (2 / localMassConst p) ^ (1 / p) +
    (2 / localMassConst p) ^ (1 + 1 / p) * M)

/-- The constant `C(p, M) = 2 A(p, M) M` of Lemma 2.1. -/
def tailConst (p M : ℝ) : ℝ := 2 * tailThreshold p M * M

/-- Step 1 of Lemma 2.1 (tex lines 266–268), with explicit constant: if `|φ(ξ)|^p ≥ 1/2` then
`∫_{|x - ξ| ≤ 1/2} |φ|^p ≥ c(p)`. Proved from `BernsteinInput` for `0 < p` (`localMass`). -/
def LocalMassStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ ξ : ℝ, 1 / 2 ≤ ‖φ ξ‖ ^ p →
    localMassConst p ≤ ∫ x in Icc (ξ - 1 / 2) (ξ + 1 / 2), ‖φ x‖ ^ p

/-- Step 2 of Lemma 2.1 (tex lines 264–275), with explicit threshold:
`|φ(t)|^p < 1/2` for `|t| ≥ A(p, 𝓜_p)`. Proved from `LocalMassStatement` and the sinc
competitor for `0 < p` (`threshold`). -/
def ThresholdStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ t : ℝ, tailThreshold p (extremalValue p) ≤ |t| →
    ‖φ t‖ ^ p < 1 / 2

/-- Lemma 2.1 (`u:lem:tail`, equation (2.1)) with the explicit constant
`C = tailConst p 𝓜_p`, which depends only on `p` and `𝓜_p`. -/
def TailEstimateStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ R : ℝ, 0 ≤ R →
    ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ tailConst p (extremalValue p) / (1 + R)

variable {p : ℝ} {φ : ℂ → ℂ}

/-- The first competitor inequality of Lemma 2.1: for `0 < ε < 1`,
`𝓜_p ≤ (1 - ε)⁻¹ ∫ |φ(y)|^p |sinc(ε y / (1 - ε))|^p dy`. -/
theorem extremalValue_le_sincCompetitor (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    extremalValue p ≤
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p := by
  rw [← h.lpMass_eq, ← lpMass_sincCompetitor φ hε1]
  exact h.2 _ (sincCompetitor_mem_admissible hp h.1 hε0 hε1)

/-- The second competitor inequality of Lemma 2.1: for `0 < ε < 1` and `a = ε / (1 - ε)`,
`𝓜_p ≤ (1 - ε)⁻¹ ∫ |φ(y)|^p |φ(a y)|^p dy`. -/
theorem extremalValue_le_selfCompetitor (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    extremalValue p ≤
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖φ ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p := by
  rw [← h.lpMass_eq, ← lpMass_selfCompetitor φ hε1]
  exact h.2 _ (selfCompetitor_mem_admissible hp h hε0 hε1)

/-- Step 3 of Lemma 2.1 (tex lines 277–284): if `|φ(t)|^p ≤ 1/2` for `|t| ≥ A` with `A ≥ 1`, then
`∫_{|x|>R} |φ|^p ≤ 2 A 𝓜_p / (1 + R)`. The choice `ε = A / (A + R)` gives `a = A / R`. -/
theorem tail_le_of_threshold (hp : 0 < p) (h : IsExtremal p φ) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ t : ℝ, A ≤ |t| → ‖φ t‖ ^ p ≤ 1 / 2) (R : ℝ) (hR : 0 ≤ R) :
    ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ 2 * A * extremalValue p / (1 + R) := by
  set S : Set ℝ := {x : ℝ | R < |x|} with hSdef
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  set F : ℝ → ℝ := fun y ↦ ‖φ y‖ ^ p with hFdef
  have hF : Integrable F := h.1.1.2
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hM : lpMass p φ = extremalValue p := h.lpMass_eq
  have hMpos : 0 < extremalValue p := h.extremalValue_pos hp
  have hsplit : (∫ y in S, F y) + ∫ y in Sᶜ, F y = extremalValue p :=
    (integral_add_compl hS hF).trans hM
  change ∫ y in S, F y ≤ 2 * A * extremalValue p / (1 + R)
  have hSc0 : 0 ≤ ∫ y in Sᶜ, F y := setIntegral_nonneg hS.compl fun y _ ↦ hF0 y
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [add_zero, div_one]
    nlinarith
  set ε : ℝ := A / (A + R) with hεdef
  have hAR : 0 < A + R := by linarith
  have hε0 : 0 < ε := div_pos (by linarith) hAR
  have hε1 : ε < 1 := (div_lt_one hAR).2 (by linarith)
  have ha : ε / (1 - ε) = A / R := by
    have hAR0 : A + R ≠ 0 := hAR.ne'
    rw [hεdef, one_sub_div hAR0, div_div_div_cancel_right₀ hAR0, add_sub_cancel_left]
  have hcomp := extremalValue_le_selfCompetitor hp h hε0 hε1
  rw [ha] at hcomp
  set G : ℝ → ℝ := fun y ↦ ‖φ y‖ ^ p * ‖φ ((A / R * y : ℝ) : ℂ)‖ ^ p with hGdef
  have hle1 : ∀ y : ℝ, ‖φ ((A / R * y : ℝ) : ℂ)‖ ^ p ≤ 1 := fun y ↦
    Real.rpow_le_one (norm_nonneg _) (h.norm_le_one hp _) hp.le
  have hGF : ∀ y, G y ≤ F y := fun y ↦
    mul_le_of_le_one_right (hF0 y) (hle1 y)
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦
    mul_nonneg (hF0 y) (Real.rpow_nonneg (norm_nonneg _) p)
  have hGc : Continuous G :=
    (continuous_norm_rpow hp h.1.1.1.1.continuous).mul
      ((continuous_norm_rpow hp h.1.1.1.1.continuous).comp (continuous_const.mul continuous_id))
  have hG : Integrable G := hF.mono' hGc.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hG0 y)]; exact hGF y)
  have hGS : ∫ y in S, G y ≤ ∫ y in S, F y / 2 := by
    refine setIntegral_mono_on hG.integrableOn (hF.integrableOn.div_const 2) hS fun y hy ↦ ?_
    have hy' : A ≤ |A / R * y| := by
      rw [abs_mul, abs_of_pos (div_pos (by linarith) hRpos)]
      have : R < |y| := hy
      rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]
      nlinarith
    have := hA _ hy'
    simp only [hGdef, hFdef]
    nlinarith [hF0 y]
  have hGSc : ∫ y in Sᶜ, G y ≤ ∫ y in Sᶜ, F y :=
    setIntegral_mono_on hG.integrableOn hF.integrableOn hS.compl fun y _ ↦ hGF y
  have hGtot : ∫ y, G y ≤ extremalValue p - (∫ y in S, F y) / 2 := by
    rw [← integral_add_compl hS hG, integral_div] at *
    linarith
  have h1ε : 0 < 1 - ε := by linarith
  have key : (1 - ε) * extremalValue p ≤ extremalValue p - (∫ y in S, F y) / 2 := by
    have := mul_le_mul_of_nonneg_left hcomp h1ε.le
    rw [← mul_assoc, mul_inv_cancel₀ h1ε.ne', one_mul] at this
    exact this.trans hGtot
  have hT : ∫ y in S, F y ≤ 2 * ε * extremalValue p := by nlinarith
  calc ∫ y in S, F y ≤ 2 * ε * extremalValue p := hT
    _ = 2 * A * extremalValue p / (A + R) := by rw [hεdef]; ring
    _ ≤ 2 * A * extremalValue p / (1 + R) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- `tailThreshold p M ≥ 2`. -/
theorem two_le_tailThreshold (p M : ℝ) : 2 ≤ tailThreshold p M := le_max_left _ _

/-- Lemma 2.1 follows from its first two steps: `ThresholdStatement → TailEstimateStatement`. -/
theorem tailEstimate_of_threshold (hp : 0 < p) (hT : ThresholdStatement p) :
    TailEstimateStatement p := fun φ h R hR ↦
  tail_le_of_threshold hp h (by linarith [two_le_tailThreshold p (extremalValue p)])
    (fun t ht ↦ (hT φ h t ht).le) R hR

/-- Lemma 2.1 in the form of the interface `TailBound`. -/
theorem tailBound_of_tailEstimate (hT : TailEstimateStatement p) (h : IsExtremal p φ) :
    TailBound p φ :=
  ⟨tailConst p (extremalValue p), hT φ h⟩

/-- `c(p) > 0`. -/
theorem localMassConst_pos (p : ℝ) : 0 < localMassConst p :=
  div_pos (Real.rpow_pos_of_pos two_pos _) (by positivity)

/-- `c(p) ≤ 1`. -/
theorem localMassConst_le_one (hp : 0 < p) : localMassConst p ≤ 1 := by
  have h1 : (2 : ℝ) ^ (-p - 1 / p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (by have := one_div_pos.2 hp; linarith)
  rw [localMassConst, div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- Step 2 of Lemma 2.1: `|φ(t)|^p < 1/2` for `|t| ≥ A(p, 𝓜_p)`, by the sinc competitor with
`ε = (2/c)^{1/p} / (|t| - 1/2)`, applied at a point with `|φ(t)|^p ≥ 1/2` (no intermediate-value
argument needed). -/
theorem threshold (hp : 0 < p) (hL : LocalMassStatement p) : ThresholdStatement p := by
  intro φ h t ht
  by_contra hcon
  push Not at hcon
  set M := extremalValue p
  have hM : 0 < M := h.extremalValue_pos hp
  set c := localMassConst p
  have hc0 : 0 < c := localMassConst_pos p
  have hc1 : c ≤ 1 := localMassConst_le_one hp
  set K : ℝ := 2 / c with hKdef
  have hK0 : 0 < K := div_pos two_pos hc0
  set L : ℝ := |t| - 1 / 2 with hLdef
  have hA := le_max_right 2 (1 / 2 + K ^ (1 / p) + K ^ (1 + 1 / p) * M)
  have hKp0 : 0 < K ^ (1 / p) := Real.rpow_pos_of_pos hK0 _
  have hKp1 : 0 < K ^ (1 + 1 / p) * M := mul_pos (Real.rpow_pos_of_pos hK0 _) hM
  have hLbig : K ^ (1 / p) + K ^ (1 + 1 / p) * M ≤ L := by
    have : tailThreshold p M ≤ |t| := ht
    unfold tailThreshold at this
    rw [hLdef]; linarith
  have hL0 : 0 < L := by linarith
  set ε : ℝ := K ^ (1 / p) / L with hεdef
  have hε0 : 0 < ε := div_pos hKp0 hL0
  have hε1 : ε < 1 := (div_lt_one hL0).2 (by linarith)
  have hcomp := extremalValue_le_sincCompetitor hp h hε0 hε1
  set F : ℝ → ℝ := fun y ↦ ‖φ y‖ ^ p
  set G : ℝ → ℝ := fun y ↦ ‖φ y‖ ^ p * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p
  have hFi : Integrable F := h.1.1.2
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hs1 : ∀ y : ℝ, ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p ≤ 1 := fun y ↦
    Real.rpow_le_one (norm_nonneg _) (norm_csinc_ofReal_le_one _) hp.le
  have hGF : ∀ y, G y ≤ F y := fun y ↦ mul_le_of_le_one_right (hF0 y) (hs1 y)
  have hG0 : ∀ y, 0 ≤ G y := fun y ↦ mul_nonneg (hF0 y) (Real.rpow_nonneg (norm_nonneg _) p)
  have hGc : Continuous G :=
    (continuous_norm_rpow hp h.1.1.1.1.continuous).mul
      ((continuous_norm_rpow hp hasExpTypeLE_csinc.1.continuous).comp
        (continuous_const.mul continuous_id))
  have hGi : Integrable G := hFi.mono' hGc.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hG0 y)]; exact hGF y)
  set J : Set ℝ := Icc (t - 1 / 2) (t + 1 / 2)
  have hJ : MeasurableSet J := measurableSet_Icc
  -- on `J` the sinc factor is small
  have hsmall : ∀ y ∈ J, G y ≤ c / 2 * F y := fun y hy ↦ by
    have hyL : L ≤ |y| := by
      have h1 : |t - y| ≤ 1 / 2 := abs_sub_le_iff.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h2 := abs_sub_abs_le_abs_sub t y
      rw [hLdef]; linarith
    have hy0 : 0 < |y| := hL0.trans_le hyL
    have h1ε : 0 < 1 - ε := by linarith
    have hs0 : ε / (1 - ε) * y ≠ 0 :=
      mul_ne_zero (div_pos hε0 h1ε).ne' (abs_pos.1 hy0)
    have hbound : ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ≤ K ^ (-(1 / p)) := by
      calc ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ≤ |ε / (1 - ε) * y|⁻¹ :=
            norm_csinc_ofReal_le_inv hs0
        _ = (1 - ε) / (ε * |y|) := by
            rw [abs_mul, abs_of_pos (div_pos hε0 h1ε)]; field_simp
        _ ≤ 1 / (ε * L) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hεL : 0 < ε * L := mul_pos hε0 hL0
            calc (1 - ε) * (ε * L) ≤ ε * L := by nlinarith
              _ ≤ 1 * (ε * |y|) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hyL hε0.le
        _ = K ^ (-(1 / p)) := by
            rw [hεdef, Real.rpow_neg hK0.le]; field_simp
    have hpow : ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p ≤ c / 2 := by
      calc _ ≤ (K ^ (-(1 / p))) ^ p := Real.rpow_le_rpow (norm_nonneg _) hbound hp.le
        _ = c / 2 := by
            rw [← Real.rpow_mul hK0.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one,
              hKdef, inv_div]
    calc G y = F y * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p := rfl
      _ ≤ F y * (c / 2) := mul_le_mul_of_nonneg_left hpow (hF0 y)
      _ = c / 2 * F y := mul_comm _ _
  have hmJ : c ≤ ∫ y in J, F y := hL φ h t hcon
  have hsplitF : (∫ y in J, F y) + ∫ y in Jᶜ, F y = M := (integral_add_compl hJ hFi).trans
    h.lpMass_eq
  have hGJ : ∫ y in J, G y ≤ c / 2 * ∫ y in J, F y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hGi.integrableOn (hFi.integrableOn.const_mul _) hJ hsmall
  have hGJc : ∫ y in Jᶜ, G y ≤ ∫ y in Jᶜ, F y :=
    setIntegral_mono_on hGi.integrableOn hFi.integrableOn hJ.compl fun y _ ↦ hGF y
  have hGtot : ∫ y, G y ≤ M - c / 2 := by
    rw [← integral_add_compl hJ hGi]
    nlinarith
  have h1ε : 0 < 1 - ε := by linarith
  have key : (1 - ε) * M ≤ M - c / 2 := by
    have := mul_le_mul_of_nonneg_left hcomp h1ε.le
    rw [← mul_assoc, mul_inv_cancel₀ h1ε.ne', one_mul] at this
    exact this.trans hGtot
  have hεM : c / 2 ≤ ε * M := by linarith
  have hLle : L ≤ K ^ (1 + 1 / p) * M := by
    rw [hεdef, div_mul_eq_mul_div, le_div_iff₀ hL0] at hεM
    rw [Real.rpow_add hK0, Real.rpow_one]
    have : L * (c / 2) ≤ K ^ (1 / p) * M := by linarith
    have hKc : K * (c / 2) = 1 := by rw [hKdef]; field_simp
    nlinarith
  linarith

/-- Step 1 of Lemma 2.1 from Bernstein's inequality: `|φ'| ≤ π`, so `|φ| ≥ 2^{-1/p}/2` on
`|x - ξ| ≤ 2^{-1/p}/(2π)` when `|φ(ξ)|^p ≥ 1/2`. -/
theorem localMass (hp : 0 < p) (hB : BernsteinInput) : LocalMassStatement p := by
  intro φ h ξ hξ
  have hder : ∀ y : ℝ, ‖deriv φ y‖ ≤ Real.pi := fun y ↦ by
    simpa using hB φ h.1.1.1 1 (h.norm_le_one hp) y
  have hlip : ∀ x : ℝ, ‖φ x - φ ξ‖ ≤ Real.pi * |x - ξ| := fun x ↦ by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ ↦ φ y)
      (f' := fun y : ℝ ↦ deriv φ y) (s := univ) (x := ξ) (y := x) (C := Real.pi)
      (fun y _ ↦ ((h.1.1.1.1 y).hasDerivAt.comp_ofReal).hasDerivWithinAt)
      (fun y _ ↦ hder y) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  set θ : ℝ := (2 : ℝ) ^ (-(1 / p)) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (by have := one_div_pos.2 hp; linarith)
  have hθp : θ ^ p = 1 / 2 := by
    rw [hθ, ← Real.rpow_mul zero_le_two, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one,
      one_div]
  have hφξ : θ ≤ ‖φ ξ‖ := by
    rw [← Real.rpow_le_rpow_iff hθ0.le (norm_nonneg _) hp, hθp]; exact hξ
  set r : ℝ := θ / (2 * Real.pi) with hr
  have hr0 : 0 < r := div_pos hθ0 (by positivity)
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  set F : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hFi : Integrable F := h.1.1.2
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hlow : ∀ x ∈ Icc (ξ - r) (ξ + r), (1 / 2) * (2 : ℝ) ^ (-p) ≤ F x := fun x hx ↦ by
    have hxr : |x - ξ| ≤ r := abs_sub_le_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : θ / 2 ≤ ‖φ x‖ := by
      have h2 := norm_sub_norm_le (φ ξ) (φ x)
      have h3 : ‖φ ξ - φ x‖ ≤ Real.pi * r := by
        rw [norm_sub_rev]; exact (hlip x).trans (mul_le_mul_of_nonneg_left hxr Real.pi_pos.le)
      have h4 : Real.pi * r = θ / 2 := by rw [hr]; field_simp
      linarith
    calc (1 / 2) * (2 : ℝ) ^ (-p) = (θ / 2) ^ p := by
          rw [Real.div_rpow hθ0.le zero_le_two, hθp, Real.rpow_neg zero_le_two]; ring
      _ ≤ F x := Real.rpow_le_rpow (by positivity) h1 hp.le
  calc localMassConst p = ∫ _ in Icc (ξ - r) (ξ + r), (1 / 2) * (2 : ℝ) ^ (-p) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
          localMassConst, hr, hθ, show -p - 1 / p = -p + -(1 / p) by ring, Real.rpow_add two_pos]
        field_simp
        ring
    _ ≤ ∫ x in Icc (ξ - r) (ξ + r), F x :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne eNorm_ne_top) hFi.integrableOn
          measurableSet_Icc hlow
    _ ≤ ∫ x in Icc (ξ - 1 / 2) (ξ + 1 / 2), F x :=
        setIntegral_mono_set hFi.integrableOn (Eventually.of_forall fun x ↦ hF0 x)
          (Eventually.of_forall (Icc_subset_Icc (by linarith) (by linarith)))

/-- Lemma 2.1 (`u:lem:tail`, (2.1)), conditional only on Bernstein's inequality, with the
explicit constant `tailConst p 𝓜_p`. -/
theorem tailEstimate (hp : 0 < p) (hB : BernsteinInput) : TailEstimateStatement p :=
  tailEstimate_of_threshold hp (threshold hp (localMass hp hB))

/-- Lemma 2.1 in the form of the interface `TailBound`. -/
theorem tailBound (hp : 0 < p) (hB : BernsteinInput) (h : IsExtremal p φ) : TailBound p φ :=
  tailBound_of_tailEstimate (tailEstimate hp hB) h

/-- Lemma 2.1 uniformly in the exponent: for `0 < a`, `q ∈ [a, b]` and `𝓜_q ≤ M` the constant can be
chosen independently of `q`. This is the form used in Lemma 5.1 (tex 754–761), a hypothesis of
`ExponentRegularityStatement` in `MassDerivative`. -/
def TailEstimateUniformStatement : Prop :=
  ∀ a b M : ℝ, 0 < a → ∃ C : ℝ, ∀ q ∈ Icc a b, ∀ φ : ℂ → ℂ, IsExtremal q φ →
    extremalValue q ≤ M → ∀ R : ℝ, 0 ≤ R →
      ∫ x in {x : ℝ | R < |x|}, ‖φ (x : ℂ)‖ ^ q ≤ C / (1 + R)

/-- The uniform tail bound, from the explicit constant `tailConst` (conditional on Bernstein). -/
theorem tailEstimateUniform (hB : BernsteinInput) : TailEstimateUniformStatement := by
  intro a b M ha
  set cmin : ℝ := (2 : ℝ) ^ (-b - 1 / a) / (2 * Real.pi) with hcmin
  have hcmin0 : 0 < cmin := div_pos (Real.rpow_pos_of_pos two_pos _) (by positivity)
  set K : ℝ := 2 / cmin
  set M₀ : ℝ := max M 0
  set A₀ : ℝ := max 2 (1 / 2 + K ^ (1 / a) + K ^ (1 + 1 / a) * M₀)
  refine ⟨2 * A₀ * M₀, fun q hq φ h hM R hR ↦ ?_⟩
  have hq0 : 0 < q := ha.trans_le hq.1
  have hMq : 0 < extremalValue q := h.extremalValue_pos hq0
  have hc : cmin ≤ localMassConst q := by
    rw [hcmin, localMassConst]
    refine div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      (by positivity)
    have : 1 / q ≤ 1 / a := one_div_le_one_div_of_le ha hq.1
    linarith [hq.2]
  have hcq0 := localMassConst_pos q
  have hKq : 2 / localMassConst q ≤ K := div_le_div_of_nonneg_left zero_le_two hcmin0 hc
  have hKq1 : 1 ≤ 2 / localMassConst q := by
    rw [le_div_iff₀ hcq0]; linarith [localMassConst_le_one hq0]
  have hK1 : 1 ≤ K := hKq1.trans hKq
  have h1 : (2 / localMassConst q) ^ (1 / q) ≤ K ^ (1 / a) :=
    (Real.rpow_le_rpow (by linarith) hKq (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hK1 (one_div_le_one_div_of_le ha hq.1))
  have h2 : (2 / localMassConst q) ^ (1 + 1 / q) ≤ K ^ (1 + 1 / a) :=
    (Real.rpow_le_rpow (by linarith) hKq (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hK1 (by linarith [one_div_le_one_div_of_le ha hq.1]))
  have hMM : extremalValue q ≤ M₀ := hM.trans (le_max_left _ _)
  have hA : tailThreshold q (extremalValue q) ≤ A₀ := by
    unfold tailThreshold
    refine max_le_max le_rfl ?_
    have := mul_le_mul h2 hMM hMq.le (Real.rpow_nonneg (by linarith) _)
    linarith
  have hconst : tailConst q (extremalValue q) ≤ 2 * A₀ * M₀ := by
    unfold tailConst
    have hT0 : 0 ≤ tailThreshold q (extremalValue q) := by
      linarith [two_le_tailThreshold q (extremalValue q)]
    have := mul_le_mul hA hMM hMq.le (by linarith [two_le_tailThreshold q (extremalValue q)])
    nlinarith
  calc ∫ x in {x : ℝ | R < |x|}, ‖φ (x : ℂ)‖ ^ q
      ≤ tailConst q (extremalValue q) / (1 + R) := tailEstimate hq0 hB φ h R hR
    _ ≤ 2 * A₀ * M₀ / (1 + R) := div_le_div_of_nonneg_right hconst (by linarith)

end PWExtremals
