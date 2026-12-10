/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import PWExtremals.Proofs.SimpleZeros

/-!
# Uniqueness of the extremal function for `p ≥ 1`

Proof of the external input `UniquenessOneLeInput p` (`Uniqueness`; the paper, tex line 107,
cites [Levin–Lubinsky] for it) for every `p ≥ 1`, including the Hörmander–Bernhardsson case
`p = 1`, where `L¹` is not strictly convex. One argument covers the whole range; it uses neither
strict convexity nor the simplicity of the zeros, only that the zeros of an extremal function
are real (`realZeros`, [BCOS, Lemma 3.2]).

Let `φ`, `ψ` be extremal and `0 < t < 1`.

* By the convexity of `x ↦ x ^ p`, `χ_t = (1 - t) φ + t ψ` is admissible with
  `|χ_t|^p ≤ (1 - t) |φ|^p + t |ψ|^p` on `ℝ`. Both sides have the same integral `𝓜_p`, so
  `χ_t` is extremal and equality holds at every real point
  (`isExtremal_convexComb`, `norm_convexComb_rpow_eq`).
* A zero of `χ_t` is real, hence, by the pointwise equality, a common zero of `φ` and `ψ`
  (`eq_zero_of_convexComb_eq_zero`).
* Therefore `ψ / φ` takes no value in `(-∞, 0]` where `φ ψ ≠ 0`
  (`div_mem_slitPlane`): the value `-δ < 0` at `z` would make `z` a zero of `χ_t` with
  `t = 1 / (1 + δ)`.
* `K = (log (ψ / φ) + 2 π i)⁻¹` is then holomorphic and bounded by `1 / π` off the zeros of
  `φ ψ`, which are isolated. By Riemann's removable singularity theorem and Liouville's theorem
  it is constant (`eq_of_bounded_off_zeros`), so `ψ / φ = ψ(0) / φ(0) = 1` near `0`, and
  `φ = ψ` by the identity theorem.

## Main results

* `uniquenessOneLeInput_holds`: `UniquenessOneLeInput p` holds for every `p ≥ 1`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureUniquenessAux

variable {p t : ℝ} {φ ψ : ℂ → ℂ}

/-- Pointwise convexity: `‖(1 - t) u + t v‖ ^ p ≤ (1 - t) ‖u‖ ^ p + t ‖v‖ ^ p` for `p ≥ 1` and
`0 ≤ t ≤ 1`. -/
theorem norm_convexComb_rpow_le (hp : 1 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u v : ℂ) :
    ‖((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v‖ ^ p ≤ (1 - t) * ‖u‖ ^ p + t * ‖v‖ ^ p := by
  have h1 : ‖((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v‖ ≤ (1 - t) * ‖u‖ + t * ‖v‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (sub_nonneg.2 ht1)]
  have h2 := (convexOn_rpow hp).2 (norm_nonneg u) (norm_nonneg v) (sub_nonneg.2 ht1) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h2
  exact (Real.rpow_le_rpow (norm_nonneg _) h1 (zero_le_one.trans hp)).trans h2

/-- A convex combination of two admissible functions is admissible (`p ≥ 1`). -/
theorem convexComb_mem_admissible (hp : 1 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hφ : φ ∈ Admissible p) (hψ : ψ ∈ Admissible p) :
    (fun z ↦ ((1 - t : ℝ) : ℂ) * φ z + (t : ℂ) * ψ z) ∈ Admissible p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hexp := (hφ.1.1.const_mul ((1 - t : ℝ) : ℂ)).add (hψ.1.1.const_mul (t : ℂ))
  refine ⟨⟨hexp, ?_⟩, ?_⟩
  · refine ((hφ.1.2.const_mul (1 - t)).add (hψ.1.2.const_mul t)).mono'
      (continuous_norm_rpow hp0 hexp.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact norm_convexComb_rpow_le hp ht0 ht1 _ _
  · simp only [hφ.2, hψ.2, mul_one]
    push_cast
    ring

/-- For two extremal functions and `p ≥ 1`, the convexity inequality is an equality at every
real point: `‖(1 - t) φ x + t ψ x‖ ^ p = (1 - t) ‖φ x‖ ^ p + t ‖ψ x‖ ^ p`. Indeed the difference
is continuous, nonnegative and has integral `≤ 0`. -/
theorem norm_convexComb_rpow_eq (hp : 1 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) (x : ℝ) :
    ‖((1 - t : ℝ) : ℂ) * φ x + (t : ℂ) * ψ x‖ ^ p = (1 - t) * ‖φ x‖ ^ p + t * ‖ψ x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hadm := convexComb_mem_admissible hp ht0 ht1 hφ.1 hψ.1
  have hint : Integrable fun y : ℝ ↦ (1 - t) * ‖φ y‖ ^ p + t * ‖ψ y‖ ^ p :=
    (hφ.1.1.2.const_mul (1 - t)).add (hψ.1.1.2.const_mul t)
  have hmass : lpMass p ψ = lpMass p φ := le_antisymm (hψ.2 φ hφ.1) (hφ.2 ψ hψ.1)
  have hzero : ∫ y : ℝ, ((1 - t) * ‖φ y‖ ^ p + t * ‖ψ y‖ ^ p -
      ‖((1 - t : ℝ) : ℂ) * φ y + (t : ℂ) * ψ y‖ ^ p) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun y ↦ sub_nonneg.2
      (norm_convexComb_rpow_le hp ht0 ht1 _ _))
    have hle := hφ.2 _ hadm
    have hsum : ∫ y : ℝ, ((1 - t) * ‖φ y‖ ^ p + t * ‖ψ y‖ ^ p) =
        (1 - t) * lpMass p φ + t * lpMass p ψ := by
      rw [integral_add (hφ.1.1.2.const_mul (1 - t)) (hψ.1.1.2.const_mul t), integral_const_mul,
        integral_const_mul]
      rfl
    rw [integral_sub hint hadm.1.2, hsum, hmass]
    unfold lpMass at hle ⊢
    linarith
  have hcont : Continuous fun y : ℝ ↦ (1 - t) * ‖φ y‖ ^ p + t * ‖ψ y‖ ^ p -
      ‖((1 - t : ℝ) : ℂ) * φ y + (t : ℂ) * ψ y‖ ^ p :=
    (((continuous_norm_rpow hp0 hφ.1.1.1.1.continuous).const_mul (1 - t)).add
      ((continuous_norm_rpow hp0 hψ.1.1.1.1.continuous).const_mul t)).sub
      (continuous_norm_rpow hp0 hadm.1.1.1.continuous)
  have h := eq_zero_of_integral_eq_zero hcont
    (fun y ↦ sub_nonneg.2 (norm_convexComb_rpow_le hp ht0 ht1 _ _)) (hint.sub hadm.1.2) hzero x
  linarith

/-- A convex combination of two extremal functions is extremal (`p ≥ 1`). -/
theorem isExtremal_convexComb (hp : 1 ≤ p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) :
    IsExtremal p (fun z ↦ ((1 - t : ℝ) : ℂ) * φ z + (t : ℂ) * ψ z) := by
  have hadm := convexComb_mem_admissible hp ht0 ht1 hφ.1 hψ.1
  have hmass : lpMass p ψ = lpMass p φ := le_antisymm (hψ.2 φ hφ.1) (hφ.2 ψ hψ.1)
  have heq : lpMass p (fun z ↦ ((1 - t : ℝ) : ℂ) * φ z + (t : ℂ) * ψ z) = lpMass p φ := by
    have h1 : lpMass p (fun z ↦ ((1 - t : ℝ) : ℂ) * φ z + (t : ℂ) * ψ z) =
        ∫ y : ℝ, ((1 - t) * ‖φ y‖ ^ p + t * ‖ψ y‖ ^ p) :=
      integral_congr_ae (Eventually.of_forall fun y ↦
        norm_convexComb_rpow_eq hp ht0 ht1 hφ hψ y)
    rw [h1, integral_add (hφ.1.1.2.const_mul (1 - t)) (hψ.1.1.2.const_mul t),
      integral_const_mul, integral_const_mul]
    change (1 - t) * lpMass p φ + t * lpMass p ψ = lpMass p φ
    rw [hmass]
    ring
  exact ⟨hadm, fun f hf ↦ heq.trans_le (hφ.2 f hf)⟩

/-- A zero of a proper convex combination of two extremal functions (`p ≥ 1`) is a common zero:
it is real because the combination is extremal (`realZeros`), and at a real point the pointwise
equality `norm_convexComb_rpow_eq` forces both terms to vanish. -/
theorem eq_zero_of_convexComb_eq_zero (hp : 1 ≤ p) (ht0 : 0 < t) (ht1 : t < 1)
    (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) {z : ℂ}
    (hz : ((1 - t : ℝ) : ℂ) * φ z + (t : ℂ) * ψ z = 0) : φ z = 0 ∧ ψ z = 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have him : z.im = 0 :=
    realZeros hp0 _ (isExtremal_convexComb hp ht0.le ht1.le hφ hψ) z hz
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have h := norm_convexComb_rpow_eq hp ht0.le ht1.le hφ hψ z.re
  rw [← hzr, hz, norm_zero, Real.zero_rpow hp0.ne'] at h
  have ha : 0 ≤ ‖φ z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ ‖ψ z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have h3 : 0 ≤ (1 - t) * ‖φ z‖ ^ p := mul_nonneg h1t.le ha
  have h4 : 0 ≤ t * ‖ψ z‖ ^ p := mul_nonneg ht0.le hb
  have ha0 : ‖φ z‖ ^ p = 0 :=
    (mul_eq_zero.1 (le_antisymm (by linarith) h3)).resolve_left h1t.ne'
  have hb0 : ‖ψ z‖ ^ p = 0 :=
    (mul_eq_zero.1 (le_antisymm (by linarith) h4)).resolve_left ht0.ne'
  exact ⟨norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').1 ha0),
    norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp0.ne').1 hb0)⟩

/-- For two extremal functions (`p ≥ 1`) the quotient `ψ / φ` takes no value in `(-∞, 0]` at the
points where neither vanishes: a value `-δ < 0` at `z` makes `z` a zero of the convex combination
with `t = 1 / (1 + δ)`, which is then a zero of `φ`. -/
theorem div_mem_slitPlane (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) {z : ℂ}
    (h1 : φ z ≠ 0) (h2 : ψ z ≠ 0) : ψ z / φ z ∈ slitPlane := by
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  simp only [zero_re, zero_im] at hre him
  have hw : ψ z / φ z = ((ψ z / φ z).re : ℂ) := Complex.ext (by simp) (by simp [him])
  set δ : ℝ := -(ψ z / φ z).re with hδ
  have hδ0 : 0 < δ := by
    rcases hre.lt_or_eq with hlt | heq
    · rw [hδ]
      linarith
    · rw [heq, Complex.ofReal_zero] at hw
      exact absurd hw (div_ne_zero h2 h1)
  have hψz : ψ z = -(δ : ℂ) * φ z := by
    have h3 : ψ z = ψ z / φ z * φ z := by field_simp
    rw [h3, hw, hδ]
    push_cast
    ring
  have hδ1 : (1 + δ : ℝ) ≠ 0 := by positivity
  have hzero : ((1 - 1 / (1 + δ) : ℝ) : ℂ) * φ z + ((1 / (1 + δ) : ℝ) : ℂ) * ψ z = 0 := by
    have hδ1' : (1 + δ : ℂ) ≠ 0 := by exact_mod_cast hδ1
    rw [hψz]
    push_cast
    field_simp
    ring
  have ht1 : 1 / (1 + δ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact h1 (eq_zero_of_convexComb_eq_zero hp (by positivity) ht1 hφ hψ hzero).1

/-- Removable singularities and Liouville: a function that is holomorphic and bounded off the
zero set of an entire function `g ≢ 0` is constant there. -/
theorem eq_of_bounded_off_zeros {g K : ℂ → ℂ} (hg : Differentiable ℂ g) {z₀ : ℂ}
    (hg0 : g z₀ ≠ 0) (hK : ∀ z, g z ≠ 0 → DifferentiableAt ℂ K z) {C : ℝ}
    (hC : ∀ z, ‖K z‖ ≤ C) {z : ℂ} (hz : g z ≠ 0) : K z = K z₀ := by
  classical
  set H : ℂ → ℂ := fun w ↦ if g w = 0 then limUnder (𝓝[≠] w) K else K w with hH
  have hopen : IsOpen {w : ℂ | g w ≠ 0} := isOpen_ne_fun hg.continuous continuous_const
  have hHK : ∀ w, g w ≠ 0 → H w = K w := fun w hw ↦ by simp [hH, hw]
  -- the zeros of `g` are isolated
  have hiso : ∀ c, ∀ᶠ w in 𝓝[≠] c, g w ≠ 0 := fun c ↦ by
    rcases (hg.analyticAt c).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ ↦ hg.analyticAt w) isPreconnected_univ (mem_univ c) h (mem_univ z₀)) hg0
    · exact h
  have hHd : Differentiable ℂ H := fun c ↦ by
    by_cases hc : g c = 0
    · obtain ⟨s, hs, hso, hcs⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hiso c))
      have hsc : s ∈ 𝓝 c := hso.mem_nhds hcs
      have hd : DifferentiableOn ℂ K (s \ {c}) := fun w hw ↦
        (hK w (hs w hw.1 hw.2)).differentiableWithinAt
      have hb : BddAbove (norm ∘ K '' (s \ {c})) :=
        ⟨C, by rintro _ ⟨w, -, rfl⟩; exact hC w⟩
      have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove hsc hd hb
      refine (hupd.differentiableAt hsc).congr_of_eventuallyEq ?_
      filter_upwards [hsc] with w hw
      rcases eq_or_ne w c with rfl | hwc
      · simp [hH, hc]
      · rw [Function.update_of_ne hwc, hHK w (hs w hw hwc)]
    · refine (hK c hc).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hc] with w hw using hHK w hw
  have hHb : ∀ w, ‖H w‖ ≤ C := fun w ↦ by
    by_cases hw : g w = 0
    · have htend : Tendsto (fun v ↦ ‖H v‖) (𝓝[≠] w) (𝓝 ‖H w‖) :=
        ((hHd w).continuousAt.norm).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [hiso w] with v hv
      rw [hHK v hv]
      exact hC v
    · rw [hHK w hw]
      exact hC w
  have hbdd : Bornology.IsBounded (range H) :=
    isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨w, rfl⟩; exact hHb w⟩
  rw [← hHK z hz, ← hHK z₀ hg0]
  exact hHd.apply_eq_apply_of_bounded hbdd z z₀

/-- Two extremal functions coincide when `p ≥ 1`. -/
theorem eq_of_isExtremal (hp : 1 ≤ p) (hφ : IsExtremal p φ) (hψ : IsExtremal p ψ) : φ = ψ := by
  have hφd : Differentiable ℂ φ := hφ.1.1.1.1
  have hψd : Differentiable ℂ ψ := hψ.1.1.1.1
  set K : ℂ → ℂ := fun z ↦ (Complex.log (ψ z / φ z) + 2 * Real.pi * I)⁻¹ with hK
  have him : ∀ w : ℂ, Real.pi ≤ (Complex.log w + 2 * Real.pi * I).im := fun w ↦ by
    have h := Complex.neg_pi_lt_arg w
    simp only [add_im, Complex.log_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im,
      I_re, I_im]
    linarith
  have hne : ∀ w : ℂ, Complex.log w + 2 * Real.pi * I ≠ 0 := fun w h0 ↦ by
    have h := him w
    rw [h0, zero_im] at h
    exact absurd h (not_le.2 Real.pi_pos)
  have hbound : ∀ z, ‖K z‖ ≤ Real.pi⁻¹ := fun z ↦ by
    rw [hK, norm_inv]
    refine inv_anti₀ Real.pi_pos ((him (ψ z / φ z)).trans ?_)
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have hg0 : φ 0 * ψ 0 ≠ 0 := by simp [hφ.1.2, hψ.1.2]
  have hKd : ∀ z, φ z * ψ z ≠ 0 → DifferentiableAt ℂ K z := fun z hz ↦ by
    have h1 := left_ne_zero_of_mul hz
    have h2 := right_ne_zero_of_mul hz
    exact (((hψd z).div (hφd z) h1).clog (div_mem_slitPlane hp hφ hψ h1 h2)).add_const _ |>.inv
      (hne _)
  have hconst : ∀ z, φ z * ψ z ≠ 0 → φ z = ψ z := fun z hz ↦ by
    have h1 := left_ne_zero_of_mul hz
    have h2 := right_ne_zero_of_mul hz
    have hKz := eq_of_bounded_off_zeros (hφd.mul hψd) hg0 hKd hbound hz
    simp only [hK, hφ.1.2, hψ.1.2, div_one, Complex.log_one, zero_add] at hKz
    have hlog : Complex.log (ψ z / φ z) = 0 := by
      have := inv_injective hKz
      simpa using this
    have hexp := Complex.exp_log (div_ne_zero h2 h1)
    rw [hlog, Complex.exp_zero] at hexp
    exact ((div_eq_one_iff_eq h1).1 hexp.symm).symm
  have hopen : IsOpen {w : ℂ | φ w * ψ w ≠ 0} :=
    isOpen_ne_fun (hφd.mul hψd).continuous continuous_const
  have hev : φ =ᶠ[𝓝 0] ψ := by
    filter_upwards [hopen.mem_nhds hg0] with w hw using hconst w hw
  exact funext fun z ↦ AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w _ ↦ hφd.analyticAt w) (fun w _ ↦ hψd.analyticAt w) isPreconnected_univ (mem_univ 0)
    hev (mem_univ z)

end LiteratureUniquenessAux

/-- The external input `UniquenessOneLeInput p` holds for every `p ≥ 1`: the extremal function
of the point-evaluation problem in `PW^p` is unique. The case `p = 1` is included, and no
further input is needed. -/
theorem uniquenessOneLeInput_holds : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p :=
  fun _ hp _ _ hφ hψ ↦ LiteratureUniquenessAux.eq_of_isExtremal hp hφ hψ

end PWExtremals
