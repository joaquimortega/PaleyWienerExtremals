/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.CartwrightLevinsonPick

/-!
# Functions of `PW^p` with real zeros are bounded on the real line

Fourth part of the proof of `CartwrightLevinsonInput`
(`PWExtremals.Literature.CartwrightLevinson`): the Plancherel–Pólya theorem for the functions of
the input. Let `p > 0` and `f ∈ PW^p` with `f 0 = 1` and real zeros; then `f` is bounded on `ℝ`
(`exists_bound_of_realZeros`).

The proof avoids subharmonic functions. Since `f` does not vanish on the upper half-plane `ℍ`,
it has a logarithm `L` there, and `Q = exp (p L)` is holomorphic on `ℍ` with `|Q| = |f|^p`; it
extends continuously to the closed half-plane (`exists_continuous_power`).

* The horizontal integrals `G_a(z) = ∫_{-a}^{a} Q(z + t) dt` are continuous on the closed
  half-plane, holomorphic on `ℍ` with `G_a'(z) = Q(z + a) - Q(z - a)`
  (`hasDerivAt_horizontalIntegral`), and bounded on `ℝ` by `‖f‖_p^p`. By Phragmén–Lindelöf,
  `|G_a(z)| ≤ ‖f‖_p^p e^{κ Im z}` with `κ = p (π + 1)` (`norm_horizontalIntegral_le`).
* The Cauchy estimate on a unit disc gives `|Q(c + a) - Q(c - a)| ≤ ‖f‖_p^p e^{3κ}` for
  `Im c = 2` (`norm_sub_le_of_im_eq_two`).
* Averaging `Q(w) = (Q(w) - Q(w - 3/2 + t)) + Q(w - 3/2 + t)` over `|t| ≤ 1/2` bounds `Q`, hence
  `f`, on the line `Im w = 2` (`norm_le_of_im_eq_two`), and Phragmén–Lindelöf for `f(· + 2i)`
  brings the bound back to `ℝ`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace LiteratureCartwrightAux

/-- On the upper half-plane `|exp (p L)| = |f|^p` for a branch `L` of `log f`. -/
theorem norm_exp_mul_logBranch {f L : ℂ → ℂ} (hL : IsLogBranch f L) (p : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : ‖Complex.exp (p * L z)‖ = ‖f z‖ ^ p := by
  have hne : f z ≠ 0 := by
    rw [← hL.exp_eq z hz]
    exact Complex.exp_ne_zero _
  have hre : (L z).re = Real.log ‖f z‖ := by
    rw [← hL.exp_eq z hz, Complex.norm_exp, Real.log_exp]
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hne)]
  congr 1
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre]
  ring

/-- **The power `f^p` on the closed upper half-plane.** For `p > 0`, an entire `f` and a branch
`L` of `log f` on the upper half-plane, there is a continuous `Q : ℂ → ℂ` equal to `exp (p L)`
on the upper half-plane and with `|Q| = |f|^p` on the closed upper half-plane. -/
theorem exists_continuous_power {p : ℝ} (hp : 0 < p) {f L : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hL : IsLogBranch f L) :
    ∃ Q : ℂ → ℂ, Continuous Q ∧ (∀ z ∈ upperHalfPlane, Q z = Complex.exp (p * L z)) ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖Q z‖ = ‖f z‖ ^ p := by
  set Q₀ : ℂ → ℂ := fun z ↦ Complex.exp (p * L z)
  have hQ₀d : DifferentiableOn ℂ Q₀ upperHalfPlane := (hL.differentiableOn.const_mul _).cexp
  have hnorm : ∀ z ∈ upperHalfPlane, ‖Q₀ z‖ = ‖f z‖ ^ p := fun z hz ↦
    norm_exp_mul_logBranch hL p hz
  have hcl : closure upperHalfPlane = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hfp : Continuous fun z : ℂ ↦ ‖f z‖ ^ p :=
    (continuous_norm.comp hf.continuous).rpow_const fun z ↦ Or.inr hp.le
  have hfpt : ∀ z : ℂ, Tendsto (fun w ↦ ‖Q₀ w‖) (𝓝[upperHalfPlane] z) (𝓝 (‖f z‖ ^ p)) :=
    fun z ↦ (hfp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hnorm w hw).symm)
  have hint : ∀ z ∈ upperHalfPlane, Tendsto Q₀ (𝓝[upperHalfPlane] z) (𝓝 (Q₀ z)) :=
    fun z hz ↦ (hQ₀d.continuousOn z hz).tendsto
  have hlim : ∀ z ∈ {z : ℂ | 0 ≤ z.im}, ∃ y, Tendsto Q₀ (𝓝[upperHalfPlane] z) (𝓝 y) := by
    intro z hz
    rcases (show 0 ≤ z.im from hz).lt_or_eq with hz' | hz'
    · exact ⟨Q₀ z, hint z hz'⟩
    · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← hz'])
      by_cases hfz : f z = 0
      · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
        have h1 := hfpt z
        rwa [hfz, norm_zero, Real.zero_rpow hp.ne'] at h1
      · rw [hzr] at hfz ⊢
        have h1 := PowerIdentityAux.tendsto_boundaryValue_logBranch hL hf hfz
        exact ⟨_, (Complex.continuous_exp.tendsto _).comp (h1.const_mul (p : ℂ))⟩
  set Q₁ := extendFrom upperHalfPlane Q₀
  have hQ₁c : ContinuousOn Q₁ {z : ℂ | 0 ≤ z.im} := continuousOn_extendFrom hcl.ge hlim
  have hQ₁norm : ∀ z : ℂ, 0 ≤ z.im → ‖Q₁ z‖ = ‖f z‖ ^ p := by
    intro z hz
    have hne : (𝓝[upperHalfPlane] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [hcl]; exact hz)
    exact tendsto_nhds_unique (tendsto_extendFrom (hlim z hz)).norm (hfpt z)
  have hQ₁eq : ∀ z ∈ upperHalfPlane, Q₁ z = Q₀ z := fun z hz ↦
    extendFrom_eq (subset_closure hz) (hint z hz)
  refine ⟨fun z ↦ Q₁ ((z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I), ?_, ?_, ?_⟩
  · refine hQ₁c.comp_continuous (by fun_prop) fun z ↦ ?_
    change 0 ≤ ((z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I).im
    simp
  · intro z hz
    have e : (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I = z := by
      rw [abs_of_pos (show 0 < z.im from hz), Complex.re_add_im]
    simp only [e]
    exact hQ₁eq z hz
  · intro z hz
    have e : (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * I = z := by
      rw [abs_of_nonneg hz, Complex.re_add_im]
    simp only [e]
    exact hQ₁norm z hz

/-- The horizontal integral `G_a(z) = ∫_{-a}^{a} Q(z + t) dt`. -/
def horizontalIntegral (Q : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := ∫ t in (-a)..a, Q (z + t)

/-- The horizontal integral of a continuous function is continuous. -/
theorem continuous_horizontalIntegral {Q : ℂ → ℂ} (hQ : Continuous Q) (a : ℝ) :
    Continuous (horizontalIntegral Q a) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : ℂ) (t : ℝ) ↦ Q (z + t)) (a₀ := -a) (hQ.comp (by fun_prop))
    (s := fun _ ↦ a) continuous_const

/-- On the upper half-plane the horizontal integral is a difference of values of a primitive. -/
theorem horizontalIntegral_eq {Q P : ℂ → ℂ} (hQ : Continuous Q)
    (hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z) (a : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : horizontalIntegral Q a z = P (z + a) - P (z - a) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ P (z + t)) (Q (z + t)) t := by
    intro t
    have hzt : z + (t : ℂ) ∈ upperHalfPlane := by
      change 0 < (z + (t : ℂ)).im
      simpa using (show 0 < z.im from hz)
    exact ((hP _ hzt).comp_const_add z (t : ℂ)).comp_ofReal
  rw [horizontalIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((hQ.comp (by fun_prop)).intervalIntegrable _ _)]
  simp [sub_eq_add_neg]

/-- On the upper half-plane the horizontal integral `G_a` of `Q` is holomorphic with
`G_a'(z) = Q(z + a) - Q(z - a)`. -/
theorem hasDerivAt_horizontalIntegral {Q P : ℂ → ℂ} (hQ : Continuous Q)
    (hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z) (a : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    HasDerivAt (horizontalIntegral Q a) (Q (z + a) - Q (z - a)) z := by
  have hza : z + (a : ℂ) ∈ upperHalfPlane := by
    change 0 < (z + (a : ℂ)).im
    simpa using (show 0 < z.im from hz)
  have hzs : z - (a : ℂ) ∈ upperHalfPlane := by
    change 0 < (z - (a : ℂ)).im
    simpa using (show 0 < z.im from hz)
  have h1 : HasDerivAt (fun w ↦ P (w + a) - P (w - a)) (Q (z + a) - Q (z - a)) z :=
    ((hP _ hza).comp_add_const z (a : ℂ)).sub ((hP _ hzs).comp_sub_const z (a : ℂ))
  exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_upperHalfPlane.mem_nhds hz)
    fun w hw ↦ horizontalIntegral_eq hQ hP a hw)

/-- The horizontal integral of `Q` is bounded by the horizontal integral of `|f|^p` on the
closed upper half-plane. -/
theorem norm_horizontalIntegral_le_integral {p : ℝ} {f Q : ℂ → ℂ}
    (hQn : ∀ z : ℂ, 0 ≤ z.im → ‖Q z‖ = ‖f z‖ ^ p) {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖horizontalIntegral Q a z‖ ≤ ∫ t in (-a)..a, ‖f (z + t)‖ ^ p := by
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact hQn _ (by simpa using hz)

/-- On the real axis the horizontal integrals of `|f|^p` are at most `‖f‖_p^p`. -/
theorem integral_norm_rpow_le_lpMass {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) {a : ℝ} (ha : 0 ≤ a)
    (x : ℝ) : ∫ t in (-a)..a, ‖f ((x : ℂ) + t)‖ ^ p ≤ lpMass p f := by
  have e : (fun t : ℝ ↦ ‖f ((x : ℂ) + t)‖ ^ p) =
      fun t : ℝ ↦ (fun s : ℝ ↦ ‖f (s : ℂ)‖ ^ p) (x + t) := by
    funext t
    simp only [ofReal_add]
  rw [e, intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ ‖f (s : ℂ)‖ ^ p) x,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral hf.2 (ae_of_all _ fun s ↦ by positivity)

/-- Growth of the horizontal integrals of `|f|^p` for `f` of exponential type:
`∫_{-a}^{a} |f(z + t)|^p dt ≤ 2a C^p e^{p (π + 1) (|z| + a)}`. -/
theorem integral_norm_rpow_le_exp {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((Real.pi + 1) * ‖z‖)) {a : ℝ} (ha : 0 ≤ a)
    (z : ℂ) : ∫ t in (-a)..a, ‖f (z + t)‖ ^ p ≤
      2 * a * C ^ p * Real.exp (p * (Real.pi + 1) * a) * Real.exp (p * (Real.pi + 1) * ‖z‖) := by
  have hC0 : 0 ≤ C := HasExpTypeLE.const_nonneg hC
  have hpt : ∀ t ∈ Icc (-a) a, ‖f (z + t)‖ ^ p ≤
      C ^ p * Real.exp (p * (Real.pi + 1) * a) * Real.exp (p * (Real.pi + 1) * ‖z‖) := by
    intro t ht
    have h1 : ‖z + (t : ℂ)‖ ≤ ‖z‖ + a := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs]
      linarith [abs_le.2 ht]
    have h2 : ‖f (z + t)‖ ≤ C * Real.exp ((Real.pi + 1) * (‖z‖ + a)) :=
      (hC _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left h1 (by positivity))) hC0)
    have h3 := Real.rpow_le_rpow (norm_nonneg _) h2 hp.le
    rw [Real.mul_rpow hC0 (Real.exp_pos _).le, ← Real.exp_mul] at h3
    refine h3.trans (le_of_eq ?_)
    have e : (Real.pi + 1) * (‖z‖ + a) * p =
        p * (Real.pi + 1) * a + p * (Real.pi + 1) * ‖z‖ := by ring
    rw [e, Real.exp_add]
    ring
  have hcont : Continuous fun t : ℝ ↦ ‖f (z + t)‖ ^ p :=
    (continuous_norm.comp (hf.continuous.comp (by fun_prop))).rpow_const fun t ↦ Or.inr hp.le
  have h := intervalIntegral.integral_mono_on (show -a ≤ a by linarith)
    (hcont.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **Phragmén–Lindelöf for the horizontal integrals.** For `f ∈ PW^p`, `p > 0`, and `Q`
continuous, holomorphic on the upper half-plane (with primitive `P`) and with `|Q| = |f|^p` on
the closed half-plane, `|G_a(z)| ≤ ‖f‖_p^p e^{p (π + 1) Im z}` for `Im z ≥ 0`. -/
theorem norm_horizontalIntegral_le {p : ℝ} (hp : 0 < p) {f Q P : ℂ → ℂ} (hf : f ∈ PW p)
    (hQ : Continuous Q) (hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z)
    (hQn : ∀ z : ℂ, 0 ≤ z.im → ‖Q z‖ = ‖f z‖ ^ p) {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : 0 ≤ z.im) :
    ‖horizontalIntegral Q a z‖ ≤ lpMass p f * Real.exp (p * (Real.pi + 1) * z.im) := by
  obtain ⟨C, hC⟩ := hf.1.2 1 one_pos
  set κ : ℝ := p * (Real.pi + 1)
  have hκ0 : 0 < κ := by positivity
  set C' : ℝ := 2 * a * C ^ p * Real.exp (κ * a)
  have hC0 : 0 ≤ C := HasExpTypeLE.const_nonneg hC
  set G := horizontalIntegral Q a
  have hGc : Continuous G := continuous_horizontalIntegral hQ a
  have hGb : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ C' * Real.exp (κ * ‖w‖) := fun w hw ↦
    (norm_horizontalIntegral_le_integral hQn ha hw).trans
      (integral_norm_rpow_le_exp hp hf.1.1 hC ha w)
  set g : ℂ → ℂ := fun u ↦ G (I * u) * Complex.exp (-(κ : ℂ) * u) with hg
  have hnexp : ∀ u : ℂ, ‖Complex.exp (-(κ : ℂ) * u)‖ = Real.exp (-κ * u.re) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp
  have hgb : ∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ C' * Real.exp (κ * ‖u‖) * Real.exp (-κ * u.re) := by
    intro u hu
    have h1 := hGb (I * u) (by simpa using hu)
    rw [norm_mul, norm_I, one_mul] at h1
    simp only [hg, norm_mul, hnexp]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have key := PhragmenLindelof.right_half_plane_of_bounded_on_real (f := g) (C := lpMass p f)
    (z := -I * z) ?_ ?_ ?_ ?_ ?_
  · have hgz : g (-I * z) = G z * Complex.exp (-(κ : ℂ) * (-I * z)) := by
      simp only [hg]
      congr 2
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    have hre : (-I * z).re = z.im := by simp
    rw [hgz, norm_mul, hnexp, hre] at key
    calc ‖G z‖ = ‖G z‖ * Real.exp (-κ * z.im) * Real.exp (κ * z.im) := by
          rw [mul_assoc, ← Real.exp_add, show -κ * z.im + κ * z.im = 0 by ring, Real.exp_zero,
            mul_one]
      _ ≤ lpMass p f * Real.exp (κ * z.im) := by gcongr
  · refine ⟨fun u hu ↦ ?_, (hGc.comp (by fun_prop)).mul (by fun_prop) |>.continuousOn⟩
    have hIu : I * u ∈ upperHalfPlane := by
      change 0 < (I * u).im
      simpa using hu
    have h1 : DifferentiableAt ℂ G (I * u) :=
      (hasDerivAt_horizontalIntegral hQ hP a hIu).differentiableAt
    have h2 : DifferentiableAt ℂ (fun u ↦ G (I * u)) u :=
      h1.comp u (differentiableAt_id.const_mul I)
    exact (h2.mul (by fun_prop)).differentiableWithinAt
  · refine ⟨1, one_lt_two, κ, IsBigO.of_bound C' ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun u hu ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    refine (hgb u (le_of_lt hu)).trans ?_
    have h1 : Real.exp (-κ * u.re) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [show 0 < u.re from hu])
    calc C' * Real.exp (κ * ‖u‖) * Real.exp (-κ * u.re) ≤ C' * Real.exp (κ * ‖u‖) * 1 := by
          gcongr
      _ = C' * Real.exp (κ * ‖u‖) := mul_one _
  · refine isBoundedUnder_of_eventually_le (a := C') ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    have h1 := hgb (x : ℂ) (by simpa using hx)
    rw [norm_real, Real.norm_of_nonneg hx, ofReal_re, mul_assoc, ← Real.exp_add,
      show κ * x + -κ * x = 0 by ring, Real.exp_zero, mul_one] at h1
    exact h1
  · intro x
    have hx : I * ((x : ℂ) * I) = ((-x : ℝ) : ℂ) := by
      push_cast
      rw [mul_comm (x : ℂ) I, ← mul_assoc, I_mul_I]
      ring
    simp only [hg, norm_mul, hnexp, hx]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      Real.exp_zero, mul_one]
    exact (norm_horizontalIntegral_le_integral hQn ha (by simp)).trans
      (integral_norm_rpow_le_lpMass hf ha (-x))
  · simpa using hz

/-- **Cauchy estimate.** On the line `Im c = 2`, `|Q(c + a) - Q(c - a)| ≤ ‖f‖_p^p e^{3 p (π + 1)}`
for every `a ≥ 0`. -/
theorem norm_sub_le_of_im_eq_two {p : ℝ} (hp : 0 < p) {f Q P : ℂ → ℂ} (hf : f ∈ PW p)
    (hQ : Continuous Q) (hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z)
    (hQn : ∀ z : ℂ, 0 ≤ z.im → ‖Q z‖ = ‖f z‖ ^ p) {a : ℝ} (ha : 0 ≤ a) {c : ℂ}
    (hc : c.im = 2) :
    ‖Q (c + a) - Q (c - a)‖ ≤ lpMass p f * Real.exp (p * (Real.pi + 1) * 3) := by
  have hI0 : 0 ≤ lpMass p f := integral_nonneg fun x ↦ by positivity
  have hcU : c ∈ upperHalfPlane := by
    change 0 < c.im
    rw [hc]
    norm_num
  have him : ∀ z : ℂ, ‖z - c‖ ≤ 1 → 1 ≤ z.im ∧ z.im ≤ 3 := by
    intro z hz
    have h1 := (abs_le.1 ((abs_im_le_norm (z - c)).trans hz))
    rw [sub_im, hc] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hd := hasDerivAt_horizontalIntegral hQ hP a hcU
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := c) (R := 1)
    (f := horizontalIntegral Q a) (C := lpMass p f * Real.exp (p * (Real.pi + 1) * 3)) one_pos
    ⟨fun z hz ↦ ?_, (continuous_horizontalIntegral hQ a).continuousOn⟩ fun z hz ↦ ?_
  · rwa [hd.deriv, div_one] at h
  · have hz' : ‖z - c‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact hz.le
    have hzU : z ∈ upperHalfPlane := by
      change 0 < z.im
      linarith [(him z hz').1]
    exact (hasDerivAt_horizontalIntegral hQ hP a hzU).differentiableAt.differentiableWithinAt
  · have hz' : ‖z - c‖ ≤ 1 := by
      rw [mem_sphere_iff_norm] at hz
      exact hz.le
    obtain ⟨h1, h3⟩ := him z hz'
    refine (norm_horizontalIntegral_le hp hf hQ hP hQn ha (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hI0
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `Q` is bounded on the line `Im w = 2`: `|Q(w)| ≤ 2 ‖f‖_p^p e^{3 p (π + 1)}`. -/
theorem norm_le_of_im_eq_two {p : ℝ} (hp : 0 < p) {f Q P : ℂ → ℂ} (hf : f ∈ PW p)
    (hQ : Continuous Q) (hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z)
    (hQn : ∀ z : ℂ, 0 ≤ z.im → ‖Q z‖ = ‖f z‖ ^ p) {w : ℂ} (hw : w.im = 2) :
    ‖Q w‖ ≤ 2 * (lpMass p f * Real.exp (p * (Real.pi + 1) * 3)) := by
  have hI0 : 0 ≤ lpMass p f := integral_nonneg fun x ↦ by positivity
  set K : ℝ := lpMass p f * Real.exp (p * (Real.pi + 1) * 3) with hK
  set z₁ : ℂ := w - (3 / 2 : ℝ) with hz₁
  have hz₁im : z₁.im = 2 := by simp [hz₁, hw]
  have h1 : ∀ t ∈ uIoc (-(1 / 2 : ℝ)) (1 / 2), ‖Q w - Q (z₁ + t)‖ ≤ K := by
    intro t ht
    rw [uIoc_of_le (by norm_num)] at ht
    set a : ℝ := (3 / 2 - t) / 2 with ha
    have ha0 : 0 ≤ a := by
      rw [ha]
      linarith [ht.2]
    have hc : (w - (a : ℂ)).im = 2 := by simp [hw]
    have h := norm_sub_le_of_im_eq_two hp hf hQ hP hQn ha0 hc
    have e1 : w - (a : ℂ) + a = w := by ring
    have e2 : w - (a : ℂ) - a = z₁ + t := by
      rw [hz₁, ha]
      push_cast
      ring
    rwa [e1, e2] at h
  have hcont : Continuous fun t : ℝ ↦ Q (z₁ + t) := hQ.comp (by fun_prop)
  have h2 : ∫ t in (-(1 / 2 : ℝ))..(1 / 2), (Q w - Q (z₁ + t)) =
      Q w - horizontalIntegral Q (1 / 2) z₁ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const, horizontalIntegral]
    congr 1
    rw [show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, one_smul]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [h2, show |(1 / 2 : ℝ) - -(1 / 2)| = 1 by norm_num, mul_one] at h3
  have h4 := norm_horizontalIntegral_le hp hf hQ hP hQn (a := 1 / 2) (by norm_num)
    (z := z₁) (by rw [hz₁im]; norm_num)
  have h5 : lpMass p f * Real.exp (p * (Real.pi + 1) * z₁.im) ≤ K := by
    rw [hK, hz₁im]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hI0
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  calc ‖Q w‖ = ‖Q w - horizontalIntegral Q (1 / 2) z₁ + horizontalIntegral Q (1 / 2) z₁‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖Q w - horizontalIntegral Q (1 / 2) z₁‖ + ‖horizontalIntegral Q (1 / 2) z₁‖ :=
        norm_add_le _ _
    _ ≤ K + K := add_le_add h3 (h4.trans h5)
    _ = 2 * K := by ring

/-- **Plancherel–Pólya for functions with real zeros.** For `p > 0`, a function `f ∈ PW^p`
with `f 0 = 1` and real zeros is bounded on the real line. -/
theorem exists_bound_of_realZeros {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : f ∈ PW p)
    (h0 : f 0 = 1) (hZ : RealSimpleZeros f) : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  obtain ⟨L, hL⟩ := logBranchExists hf h0 hZ
  obtain ⟨Q, hQ, hQL, hQn⟩ := exists_continuous_power hp hf.1.1 hL
  have hQd : DifferentiableOn ℂ (fun z ↦ Complex.exp (p * L z)) upperHalfPlane :=
    (hL.differentiableOn.const_mul _).cexp
  obtain ⟨P, hP₀⟩ := upperHalfPlanePrimitive _ hQd
  have hP : ∀ z ∈ upperHalfPlane, HasDerivAt P (Q z) z := fun z hz ↦ by
    rw [hQL z hz]
    exact hP₀ z hz
  set K : ℝ := lpMass p f * Real.exp (p * (Real.pi + 1) * 3)
  have hI0 : 0 ≤ lpMass p f := integral_nonneg fun x ↦ by positivity
  set M₂ : ℝ := (2 * K) ^ p⁻¹ + 1
  have hM₂0 : 0 < M₂ := by positivity
  have hline : ∀ x : ℝ, ‖f ((x : ℂ) + 2 * I)‖ ≤ M₂ := by
    intro x
    have hw : ((x : ℂ) + 2 * I).im = 2 := by simp
    have h1 := norm_le_of_im_eq_two hp hf hQ hP hQn hw
    rw [hQn _ (by rw [hw]; norm_num)] at h1
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hp.le)
    rw [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] at h2
    linarith
  have hg : HasExpTypeLE (fun z ↦ f (z + 2 * I)) Real.pi := hf.1.comp_add (2 * I)
  refine ⟨M₂ * Real.exp (Real.pi * 2), fun x ↦ ?_⟩
  have h := norm_le_mul_exp hg hM₂0 hline ((x : ℂ) - 2 * I)
  simp only [sub_add_cancel, sub_im, ofReal_im, mul_im, re_ofNat, I_im, mul_one, im_ofNat, I_re,
    mul_zero, add_zero, zero_sub, abs_neg, Nat.abs_ofNat] at h
  exact h

end LiteratureCartwrightAux

end PWExtremals
