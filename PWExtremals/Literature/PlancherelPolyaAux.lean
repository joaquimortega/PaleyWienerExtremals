/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic
public import TauCeti.MeasureTheory.Integral.SubMeanValue
public import TauCeti.MeasureTheory.Integral.PolarCoord
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# Sub-mean-value inequalities and a Phragmén–Lindelöf step for window integrals

Auxiliary file for the proof of the Plancherel–Pólya theorem (`PlancherelPolyaInput`, used in
Lemma 2.2 for `0 < p < 1`). For `p > 0` the function `|h|^p`, `h` holomorphic, is subharmonic;
for `p < 1` there is no duality, and the classical proof of Plancherel and Pólya works with the
subharmonic *window integrals* `z ↦ ∫_{-A}^{A} |g(z + t)|^p dt`.

* `norm_rpow_le_circleAverage`, `norm_rpow_mul_le_setIntegral_closedBall`: the sub-mean-value
  inequality for `|h|^p` on circles (Jensen's formula, in the form
  `AnalyticOnNhd.le_circleAverage_log_norm` of Tau Ceti, and Jensen's inequality for `exp`) and
  on discs (polar coordinates).
* `le_of_boundary_of_decay`: the maximum principle on a closed unbounded set for a function
  with the local sub-mean-value property that decays at infinity (from Tau Ceti's
  `IsCompact.le_of_le_setAverage_ball_le_frontier`).
* `damped_window_mul_le`: the sub-mean-value inequality for
  `z ↦ |E(z)|^p ∫_{-A}^{A} |g(z + t)|^p dt`, `E` holomorphic (Fubini). The damping factor has to
  sit inside the modulus, because the window integral may grow exponentially.
* `window_le_of_damping`: the Phragmén–Lindelöf step, with the damping factors
  `E_ε = exp(-ε s^{3/4})` for an entire `s` with `Re s ≥ 0` on the closed set.

The window integrals and the two Phragmén–Lindelöf steps are the classical argument of
Plancherel and Pólya (Comment. Math. Helv. 10 (1937), 110–163); see also R. P. Boas, *Entire
functions*, Section 6.7 (section number to be checked). Only the maximum principle for
functions with the sub-mean-value property is used, not the Phragmén–Lindelöf theorem for
subharmonic functions.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteraturePlancherelPolyaAux

open MeasureTheory Complex Set Filter Topology Metric Real
open scoped Interval

/-- **Sub-mean-value inequality on circles.** For `h` analytic on a neighbourhood of the closed
disc of radius `s > 0` about `c` and `p > 0`, `|h(c)|^p` is at most the average of `|h|^p` over
the circle. -/
theorem norm_rpow_le_circleAverage {h : ℂ → ℂ} {c : ℂ} {s p : ℝ}
    (hh : AnalyticOnNhd ℂ h (closedBall c s)) (hs : 0 < s) (hp : 0 < p) :
    ‖h c‖ ^ p ≤ circleAverage (fun z ↦ ‖h z‖ ^ p) c s := by
  rcases eq_or_ne (h c) 0 with h0 | h0
  · rw [h0, norm_zero, Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hcs : c ∈ closedBall c s := mem_closedBall_self hs.le
  have habs : closedBall c |s| = closedBall c s := by rw [abs_of_pos hs]
  have hJ := (habs ▸ hh).le_circleAverage_log_norm hs.ne'
  rw [(hh c hcs).meromorphicTrailingCoeffAt_of_ne_zero h0] at hJ
  simp only [analyticOrderNatAt, (hh c hcs).analyticOrderAt_eq_zero.2 h0, ENat.toNat_zero,
    Nat.cast_zero, zero_mul, zero_add] at hJ
  -- integrability of `log ‖h‖` on the circle
  have hsph : sphere c |s| ⊆ closedBall c s := by
    rw [abs_of_pos hs]
    exact sphere_subset_closedBall
  have hci : CircleIntegrable (fun z ↦ Real.log ‖h z‖) c s :=
    (hh.mono hsph).meromorphicOn.circleIntegrable_log_norm
  have hcont : Continuous fun θ : ℝ ↦ ‖h (circleMap c s θ)‖ := by
    have h1 : ContinuousOn h (closedBall c s) := hh.continuousOn
    have h2 : ∀ θ : ℝ, circleMap c s θ ∈ closedBall c s := fun θ ↦
      sphere_subset_closedBall (circleMap_mem_sphere c hs.le θ)
    exact (h1.comp_continuous (continuous_circleMap c s) h2).norm
  -- Jensen's inequality for `exp` on the circle
  have hvol : volume (Ι (0 : ℝ) (2 * π)) = ENNReal.ofReal (2 * π) := by
    rw [uIoc_of_le two_pi_pos.le, Real.volume_Ioc, sub_zero]
  have hJen : Real.exp (circleAverage (fun z ↦ p * Real.log ‖h z‖) c s) ≤
      circleAverage (fun z ↦ Real.exp (p * Real.log ‖h z‖)) c s := by
    rw [circleAverage_eq_intervalAverage, circleAverage_eq_intervalAverage]
    refine convexOn_exp.map_set_average_le (f := fun θ ↦ p * Real.log ‖h (circleMap c s θ)‖)
      Real.continuous_exp.continuousOn isClosed_univ ?_ ?_ (Eventually.of_forall fun _ ↦ mem_univ _)
      ?_ ?_
    · rw [hvol]
      exact (ENNReal.ofReal_pos.2 two_pi_pos).ne'
    · rw [hvol]
      exact ENNReal.ofReal_ne_top
    · rw [uIoc_of_le two_pi_pos.le]
      exact (hci.const_mul p).1
    · obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
        hcont.continuousOn
      have hfin : volume (Ι (0 : ℝ) (2 * π)) ≠ ⊤ := by
        rw [hvol]
        exact ENNReal.ofReal_ne_top
      refine Measure.integrableOn_of_bounded (M := max 1 (B ^ p)) hfin ?_ ?_
      · exact (Real.measurable_exp.comp ((Real.measurable_log.comp
          hcont.measurable).const_mul p)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun θ hθ ↦ ?_)
        have hθ' : ‖h (circleMap c s θ)‖ ≤ B := by
          simpa using hB θ (uIoc_subset_uIcc hθ)
        simp only [Function.comp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases eq_or_ne (‖h (circleMap c s θ)‖) 0 with h1 | h1
        · rw [h1, Real.log_zero, mul_zero, Real.exp_zero]
          exact le_max_left _ _
        · have hpos : 0 < ‖h (circleMap c s θ)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
          rw [mul_comm, ← Real.rpow_def_of_pos hpos]
          exact (Real.rpow_le_rpow hpos.le hθ' hp.le).trans (le_max_right _ _)
  -- zeros on the circle are negligible
  have hcod : (fun z ↦ Real.exp (p * Real.log ‖h z‖)) =ᶠ[codiscreteWithin (sphere c |s|)]
      fun z ↦ ‖h z‖ ^ p := by
    have h1 : h ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall c s) :=
      hh.preimage_zero_mem_codiscreteWithin h0 hcs
        ((convex_closedBall c s).isConnected ⟨c, hcs⟩)
    filter_upwards [codiscreteWithin_mono hsph h1] with z hz
    have hz' : h z ≠ 0 := by simpa using hz
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hz'), mul_comm]
  calc ‖h c‖ ^ p = Real.exp (p * Real.log ‖h c‖) := by
        rw [Real.rpow_def_of_pos (norm_pos_iff.2 h0), mul_comm]
    _ ≤ Real.exp (p * circleAverage (fun z ↦ Real.log ‖h z‖) c s) := by
        gcongr
    _ = Real.exp (circleAverage (fun z ↦ p * Real.log ‖h z‖) c s) := by
        rw [← smul_eq_mul, ← circleAverage_fun_smul]
        simp only [smul_eq_mul]
    _ ≤ circleAverage (fun z ↦ Real.exp (p * Real.log ‖h z‖)) c s := hJen
    _ = circleAverage (fun z ↦ ‖h z‖ ^ p) c s := circleAverage_congr_codiscreteWithin hcod hs.ne'

/-- Polar coordinates on a closed disc: the integral of a continuous function is the radial
integral of its circle averages. -/
theorem setIntegral_closedBall_eq {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : ContinuousOn u (closedBall c r)) :
    ∫ z in closedBall c r, u z = ∫ s in (0 : ℝ)..r, s * (2 * π * circleAverage u c s) := by
  have hset : closedBall c r = {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r} := by
    ext z
    simp [dist_eq_norm]
  rw [hset, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr (hset ▸ hu)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have h1 := circleAverage_eq_integral_add (f := u) (c := c) (R := s) (-π)
  rw [intervalIntegral.integral_comp_add_right (fun θ ↦ u (circleMap c s θ))] at h1
  have h2 : (0 : ℝ) + -π = -π := by ring
  have h3 : 2 * π + -π = π := by ring
  rw [h2, h3] at h1
  simp only [h1, smul_eq_mul]
  field_simp

/-- **Sub-mean-value inequality on discs**, integral form. For `h` analytic on a neighbourhood
of the closed disc of radius `r` about `c` and `p > 0`,
`|h(c)|^p π r² ≤ ∫_{|z - c| ≤ r} |h|^p`. -/
theorem norm_rpow_mul_le_setIntegral_closedBall {h : ℂ → ℂ} {c : ℂ} {r p : ℝ}
    (hh : AnalyticOnNhd ℂ h (closedBall c r)) (hr : 0 ≤ r) (hp : 0 < p) :
    ‖h c‖ ^ p * (π * r ^ 2) ≤ ∫ z in closedBall c r, ‖h z‖ ^ p := by
  have hu : ContinuousOn (fun z ↦ ‖h z‖ ^ p) (closedBall c r) :=
    hh.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  rw [setIntegral_closedBall_eq hr hu]
  have hconst : ‖h c‖ ^ p * (π * r ^ 2) = ∫ s in (0 : ℝ)..r, s * (2 * π * ‖h c‖ ^ p) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [hconst]
  have hcav : ContinuousOn (circleAverage (fun z ↦ ‖h z‖ ^ p) c) (Icc 0 r) := by
    refine ContinuousOn.circleAverage (hu.mono fun z hz ↦ ?_) fun s hs ↦ hs.1
    simpa [dist_eq_norm] using hz.2
  refine intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _)
    ?_ fun s hs ↦ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr]
    exact continuousOn_id.mul (continuousOn_const.mul hcav)
  · rcases hs.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have := norm_rpow_le_circleAverage (hh.mono (closedBall_subset_closedBall hs.2)) h0 hp
      gcongr

/-- From the integral form of the sub-mean-value inequality on a closed disc to the average
form on the open disc. -/
theorem le_setAverage_ball_of_mul_le {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : u c * (π * r ^ 2) ≤ ∫ z in closedBall c r, u z) : u c ≤ ⨍ z in ball c r, u z := by
  have hae : (ball c r : Set ℂ) =ᵐ[volume] closedBall c r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume c r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hvol : volume.real (ball c r) = π * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball]
    simp [ENNReal.toReal_ofReal hr.le, mul_comm]
  rw [setAverage_eq, setIntegral_congr_set hae, hvol, smul_eq_mul,
    le_inv_mul_iff₀ (by positivity), mul_comm]
  exact h

/-- **Maximum principle with decay at infinity.** Let `F ⊆ ℂ` be closed and `u` continuous on
`F` with the local sub-mean-value property at the points of `F`. If `u ≤ B` at the points of `F`
that are not interior, and `u ≤ B + δ` far away in `F` for every `δ > 0`, then `u ≤ B` on `F`. -/
theorem le_of_boundary_of_decay {F : Set ℂ} (hF : IsClosed F) {u : ℂ → ℝ}
    (huc : ContinuousOn u F)
    (hsub : ∀ z ∈ F, ∃ᶠ r in 𝓝[>] 0, u z ≤ ⨍ y in ball z r, u y) {B : ℝ}
    (hB : ∀ z ∈ F, z ∉ interior F → u z ≤ B)
    (hdecay : ∀ δ > 0, ∃ R : ℝ, ∀ z ∈ F, R ≤ ‖z‖ → u z ≤ B + δ) : ∀ z ∈ F, u z ≤ B := by
  intro z hz
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨R, hR⟩ := hdecay δ hδ
  set R' : ℝ := max R (‖z‖ + 1)
  have hR'pos : 0 < R' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K : Set ℂ := F ∩ closedBall 0 R' with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 R').inter_left hF
  have hzK : z ∈ K := by
    refine ⟨hz, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (le_max_right _ _).trans' (by linarith)
  refine hKc.le_of_le_setAverage_ball_le_frontier (μ := volume) (huc.mono inter_subset_left)
    (fun x hx ↦ hsub x (interior_subset hx).1) (fun x hx ↦ ?_) hzK
  rw [hKc.isClosed.frontier_eq, hK, interior_inter, interior_closedBall _ hR'pos.ne'] at hx
  obtain ⟨⟨hxF, -⟩, hxint⟩ := hx
  by_cases hxi : x ∈ interior F
  · have hxb : x ∉ ball (0 : ℂ) R' := fun h ↦ hxint ⟨hxi, h⟩
    rw [mem_ball_zero_iff, not_lt] at hxb
    exact hR x hxF ((le_max_left _ _).trans hxb)
  · linarith [hB x hxF hxi]

/-- The window integral `∫_{-A}^{A} |g(z + t)|^p dt` of the proof of the Plancherel–Pólya
theorem. -/
def window (p A : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ := ∫ t in (-A)..A, ‖g (z + t)‖ ^ p

/-- The window integral is nonnegative. -/
theorem window_nonneg {p A : ℝ} (hA : 0 ≤ A) (g : ℂ → ℂ) (z : ℂ) : 0 ≤ window p A g z :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The window integral of an entire function is continuous. -/
theorem continuous_window {p A : ℝ} (hp : 0 < p) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Continuous (window p A g) := by
  have h : Continuous fun q : ℂ × ℝ ↦ ‖g (q.1 + q.2)‖ ^ p :=
    (hg.continuous.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp.le
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

/-- A damping factor moves inside the window integral. -/
theorem norm_rpow_mul_window {p A : ℝ} (g : ℂ → ℂ) (e z : ℂ) :
    ‖e‖ ^ p * window p A g z = ∫ t in (-A)..A, ‖e * g (z + t)‖ ^ p := by
  rw [window, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- **Sub-mean-value inequality for a damped window integral**, integral form: the function
`z ↦ |E(z)|^p ∫_{-A}^{A} |g(z + t)|^p dt = ∫_{-A}^{A} |E(z) g(z + t)|^p dt` is an integral of
functions `|h_t|^p` with `h_t` analytic. -/
theorem damped_window_mul_le {g E : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {r p A : ℝ}
    (hE : AnalyticOnNhd ℂ E (closedBall c r)) (hr : 0 ≤ r) (hp : 0 < p) (hA : 0 ≤ A) :
    ‖E c‖ ^ p * window p A g c * (π * r ^ 2) ≤
      ∫ z in closedBall c r, ‖E z‖ ^ p * window p A g z := by
  have hAA : -A ≤ A := by linarith
  set v : ℂ → ℝ → ℝ := fun z t ↦ ‖E z * g (z + t)‖ ^ p
  have hw : ∀ z, ‖E z‖ ^ p * window p A g z = ∫ t in Ioc (-A) A, v z t := fun z ↦ by
    rw [norm_rpow_mul_window, intervalIntegral.integral_of_le hAA]
  have hvc : ContinuousOn (Function.uncurry v) (closedBall c r ×ˢ Icc (-A) A) := by
    have h1 : ContinuousOn (fun q : ℂ × ℝ ↦ E q.1) (closedBall c r ×ˢ Icc (-A) A) :=
      hE.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1
    have h2 : Continuous fun q : ℂ × ℝ ↦ g (q.1 + q.2) := hg.continuous.comp (by fun_prop)
    exact (h1.mul h2.continuousOn).norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hvi : Integrable (Function.uncurry v)
      ((volume.restrict (closedBall c r)).prod (volume.restrict (Ioc (-A) A))) := by
    rw [Measure.prod_restrict]
    exact (hvc.integrableOn_compact ((isCompact_closedBall c r).prod isCompact_Icc)).mono_set
      (prod_mono subset_rfl Ioc_subset_Icc_self)
  have hpt : ∀ t : ℝ, v c t * (π * r ^ 2) ≤ ∫ z in closedBall c r, v z t := fun t ↦
    norm_rpow_mul_le_setIntegral_closedBall
      (hE.mul fun z _ ↦ (hg.comp (differentiable_id.add_const _)).analyticAt z) hr hp
  calc ‖E c‖ ^ p * window p A g c * (π * r ^ 2)
      = ∫ t in Ioc (-A) A, v c t * (π * r ^ 2) := by
        rw [hw, integral_mul_const]
    _ ≤ ∫ t in Ioc (-A) A, ∫ z in closedBall c r, v z t := by
        refine integral_mono ?_ hvi.integral_prod_right (fun t ↦ hpt t)
        have h3 : Continuous fun t : ℝ ↦ v c t * (π * r ^ 2) := by
          have h4 : Continuous fun t : ℝ ↦ g (c + t) := hg.continuous.comp (by fun_prop)
          exact ((continuous_const.mul h4).norm.rpow_const fun _ ↦ Or.inr hp.le).mul
            continuous_const
        exact h3.integrableOn_Ioc
    _ = ∫ z in closedBall c r, ∫ t in Ioc (-A) A, v z t := (integral_integral_swap hvi).symm
    _ = ∫ z in closedBall c r, ‖E z‖ ^ p * window p A g z := by
        simp only [hw]

/-- The damping factor `exp(-ε s(z)^{3/4})` of the Phragmén–Lindelöf argument. -/
def damp (s : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ := Complex.exp (-(ε : ℂ) * s z ^ ((3 / 4 : ℝ) : ℂ))

/-- The modulus of the damping factor. -/
theorem norm_damp (s : ℂ → ℂ) (ε : ℝ) (z : ℂ) :
    ‖damp s ε z‖ =
      Real.exp (-(ε * (‖s z‖ ^ (3 / 4 : ℝ) * Real.cos (arg (s z) * (3 / 4))))) := by
  rw [damp, Complex.norm_exp, neg_mul, neg_re, re_ofReal_mul, cpow_ofReal_re]

/-- If `Re w ≥ 0` then `cos (3/4 arg w) ≥ cos (3π/8)`. -/
theorem cos_le_cos_arg {w : ℂ} (hw : 0 ≤ w.re) :
    Real.cos (3 * π / 8) ≤ Real.cos (arg w * (3 / 4)) := by
  have h1 : |arg w| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 hw
  rw [← Real.cos_abs (arg w * (3 / 4))]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

/-- `cos (3π/8) > 0`. -/
theorem cos_three_pi_div_eight_pos : 0 < Real.cos (3 * π / 8) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- Where `Re s ≥ 0`, the damping factor is at most `exp(-ε cos(3π/8) |s|^{3/4})`. -/
theorem norm_damp_le {s : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 ≤ (s z).re) :
    ‖damp s ε z‖ ≤ Real.exp (-(ε * (Real.cos (3 * π / 8) * ‖s z‖ ^ (3 / 4 : ℝ)))) := by
  rw [norm_damp, Real.exp_le_exp, neg_le_neg_iff, mul_comm (Real.cos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cos_le_cos_arg hz) (Real.rpow_nonneg (norm_nonneg _) _)) hε

/-- Where `Re s ≥ 0`, the damping factor has modulus at most `1`. -/
theorem norm_damp_le_one {s : ℂ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : 0 ≤ (s z).re) :
    ‖damp s ε z‖ ≤ 1 := by
  refine (norm_damp_le hε hz).trans (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]
  exact mul_nonneg hε (mul_nonneg cos_three_pi_div_eight_pos.le
    (Real.rpow_nonneg (norm_nonneg _) _))

/-- The damping factor is holomorphic where `s` takes values in the slit plane. -/
theorem differentiableOn_damp {s : ℂ → ℂ} (hs : Differentiable ℂ s) (ε : ℝ) :
    DifferentiableOn ℂ (damp s ε) (s ⁻¹' slitPlane) := fun z hz ↦
  (((hs z).cpow (differentiableAt_const _) hz).const_mul _).cexp.differentiableWithinAt

/-- As `ε → 0`, the modulus of the damping factor tends to `1`. -/
theorem tendsto_norm_damp (s : ℂ → ℂ) (z : ℂ) :
    Tendsto (fun ε : ℝ ↦ ‖damp s ε z‖) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ ↦
      Real.exp (-(ε * (‖s z‖ ^ (3 / 4 : ℝ) * Real.cos (arg (s z) * (3 / 4))))) := by fun_prop
  have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_mul, neg_zero, Real.exp_zero] at h'
  exact h'.congr fun ε ↦ (norm_damp s ε z).symm

/-- **The Phragmén–Lindelöf step.** Let `F` be closed and `s` entire with `Re s ≥ 0`, `s ≠ 0` on
`F`. If the window integral is at most `B` at the non-interior points of `F` and its growth in
`F` is beaten by `exp(-ε |s|^{3/4})` for every `ε > 0`, then it is at most `B` on `F`. Proof:
maximum principle for the window integral damped by `exp(-ε s^{3/4})`, then `ε → 0`. -/
theorem window_le_of_damping {g : ℂ → ℂ} (hg : Differentiable ℂ g) {p A : ℝ} (hp : 0 < p)
    (hA : 0 ≤ A) {F : Set ℂ} (hF : IsClosed F) {s : ℂ → ℂ} (hs : Differentiable ℂ s)
    (hsF : ∀ z ∈ F, 0 ≤ (s z).re ∧ s z ≠ 0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ F, z ∉ interior F → window p A g z ≤ B)
    (hdecay : ∀ ε > 0, ∀ δ > 0, ∃ R : ℝ, ∀ z ∈ F, R ≤ ‖z‖ →
      window p A g z * Real.exp (-(ε * ‖s z‖ ^ (3 / 4 : ℝ))) ≤ δ) :
    ∀ z ∈ F, window p A g z ≤ B := by
  have hκ := cos_three_pi_div_eight_pos
  have hV : IsOpen (s ⁻¹' slitPlane) := isOpen_slitPlane.preimage hs.continuous
  have hFV : F ⊆ s ⁻¹' slitPlane := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hsF z hz
    rw [mem_preimage, mem_slitPlane_iff]
    by_contra! h3
    exact h2 (Complex.ext (le_antisymm h3.1 h1) h3.2)
  have hW := window_nonneg (p := p) hA g
  have key : ∀ ε > 0, ∀ z ∈ F, ‖damp s ε z‖ ^ p * window p A g z ≤ B := by
    intro ε hε
    have hEd := differentiableOn_damp hs ε
    refine le_of_boundary_of_decay hF ?_ (fun z hz ↦ ?_) (fun z hz hzi ↦ ?_) fun δ hδ ↦ ?_
    · exact ((hEd.continuousOn.mono hFV).norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
        (continuous_window hp hg).continuousOn
    · obtain ⟨r₀, hr₀, hr₀V⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds (hFV hz))
      refine Eventually.frequently ?_
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      refine le_setAverage_ball_of_mul_le (u := fun y ↦ ‖damp s ε y‖ ^ p * window p A g y) hr.1
        (damped_window_mul_le hg ?_ hr.1.le hp hA)
      exact (hEd.analyticOnNhd hV).mono ((closedBall_subset_closedBall hr.2.le).trans hr₀V)
    · calc ‖damp s ε z‖ ^ p * window p A g z ≤ 1 * window p A g z :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_one (norm_nonneg _)
              (norm_damp_le_one hε.le (hsF z hz).1) hp.le) (hW z)
        _ ≤ B := by
            rw [one_mul]
            exact hB z hz hzi
    · obtain ⟨R, hR⟩ := hdecay (ε * Real.cos (3 * π / 8) * p) (by positivity) δ hδ
      refine ⟨R, fun z hz hzR ↦ ?_⟩
      have h1 : ‖damp s ε z‖ ^ p ≤
          Real.exp (-(ε * Real.cos (3 * π / 8) * p * ‖s z‖ ^ (3 / 4 : ℝ))) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (norm_damp_le hε.le (hsF z hz).1)
          hp.le).trans (le_of_eq ?_)
        rw [← Real.exp_mul]
        congr 1
        ring
      calc ‖damp s ε z‖ ^ p * window p A g z
          ≤ Real.exp (-(ε * Real.cos (3 * π / 8) * p * ‖s z‖ ^ (3 / 4 : ℝ))) *
            window p A g z := mul_le_mul_of_nonneg_right h1 (hW z)
        _ = window p A g z *
            Real.exp (-(ε * Real.cos (3 * π / 8) * p * ‖s z‖ ^ (3 / 4 : ℝ))) := mul_comm _ _
        _ ≤ δ := hR z hz hzR
        _ ≤ B + δ := by linarith
  intro z hz
  have hlim : Tendsto (fun ε : ℝ ↦ ‖damp s ε z‖ ^ p * window p A g z) (𝓝[>] 0)
      (𝓝 (1 ^ p * window p A g z)) :=
    ((tendsto_norm_damp s z).rpow_const (Or.inr hp.le)).mul_const _
  rw [Real.one_rpow, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε z hz

/-- `x^{3/4} ≥ L √x` for `x ≥ L⁴`. -/
theorem mul_sqrt_le_rpow_three_quarters {x L : ℝ} (hL : 0 ≤ L) (hx : L ^ 4 ≤ x) :
    L * Real.sqrt x ≤ x ^ (3 / 4 : ℝ) := by
  have hx0 : 0 ≤ x := (pow_nonneg hL 4).trans hx
  rcases hx0.eq_or_lt with h0 | h0
  · have hL0 : L = 0 := by
      have h1 : L ^ 4 ≤ 0 := by rwa [← h0] at hx
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (le_antisymm h1 (pow_nonneg hL 4))
    rw [hL0, zero_mul]
    exact Real.rpow_nonneg hx0 _
  · have h1 : x ^ (3 / 4 : ℝ) = x ^ (((4 : ℕ) : ℝ)⁻¹) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add h0]
      norm_num
    have h2 : L ≤ x ^ (((4 : ℕ) : ℝ)⁻¹) := by
      have h3 := Real.rpow_le_rpow (pow_nonneg hL 4) hx
        (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast hL (by norm_num)] at h3
    rw [h1, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)

/-- Exponential growth `D e^{bρ}` is beaten by `exp(-ε x^{3/4})` when `√x ≥ ρ/2`. -/
theorem exists_forall_mul_exp_le {D b ε δ : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ ρ x : ℝ, 0 ≤ x → R ≤ ρ → ρ / 2 ≤ Real.sqrt x →
      D * Real.exp (b * ρ) * Real.exp (-(ε * x ^ (3 / 4 : ℝ))) ≤ δ := by
  set L : ℝ := 2 * (b + 1) / ε with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨max (2 * L ^ 2) (D / δ), fun ρ x hx hR hρx ↦ ?_⟩
  have hρ1 : 2 * L ^ 2 ≤ ρ := (le_max_left _ _).trans hR
  have hρ2 : D / δ ≤ ρ := (le_max_right _ _).trans hR
  have hρ0 : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ 2 * L ^ 2).trans hρ1
  have hsq : L ^ 2 ≤ Real.sqrt x := by linarith
  have hx4 : L ^ 4 ≤ x := by
    have h1 : (L ^ 2) ^ 2 ≤ Real.sqrt x ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
    rw [Real.sq_sqrt hx] at h1
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ x := h1
  have h34 := mul_sqrt_le_rpow_three_quarters hL0 hx4
  have h2 : (b + 1) * ρ ≤ ε * x ^ (3 / 4 : ℝ) := by
    have h3 : L * (ρ / 2) ≤ x ^ (3 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left hρx hL0).trans h34
    have h4 : ε * (L * (ρ / 2)) = (b + 1) * ρ := by
      rw [hL]
      field_simp
    rw [← h4]
    exact mul_le_mul_of_nonneg_left h3 hε.le
  have h5 : Real.exp (b * ρ) * Real.exp (-(ε * x ^ (3 / 4 : ℝ))) ≤ Real.exp (-ρ) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h6 : Real.exp (-ρ) ≤ (ρ + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ρ])
  have h7 : D ≤ δ * (ρ + 1) := by
    rw [div_le_iff₀ hδ] at hρ2
    nlinarith
  calc D * Real.exp (b * ρ) * Real.exp (-(ε * x ^ (3 / 4 : ℝ)))
      = D * (Real.exp (b * ρ) * Real.exp (-(ε * x ^ (3 / 4 : ℝ)))) := mul_assoc _ _ _
    _ ≤ D * (ρ + 1)⁻¹ := mul_le_mul_of_nonneg_left (h5.trans h6) hD
    _ ≤ δ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        exact h7

/-- A bounded quantity `D` is beaten by `exp(-ε x^{3/4})` when `x ≥ ρ/2`. -/
theorem exists_forall_mul_exp_le' {D ε δ : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ ρ x : ℝ, R ≤ ρ → ρ / 2 ≤ x → D * Real.exp (-(ε * x ^ (3 / 4 : ℝ))) ≤ δ := by
  obtain ⟨R, hR⟩ := exists_forall_mul_exp_le hD le_rfl hε hδ
  refine ⟨max R 0 ^ 2 / 2 + 1, fun ρ x hρ hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by nlinarith [sq_nonneg (max R 0)]
  have h1 : max R 0 ≤ 2 * Real.sqrt x := by
    have h3 : max R 0 / 2 ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (max R 0)]
    linarith
  have h2 := hR (2 * Real.sqrt x) x hx0 ((le_max_left _ _).trans h1) (by linarith)
  simpa using h2

end PWExtremals.LiteraturePlancherelPolyaAux
