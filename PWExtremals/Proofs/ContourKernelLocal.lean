/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PeriodicMap

/-!
# Local lemmas for the contour kernel of §8

Two self-contained ingredients of the proof of `ContourKernelStatement`
(`PWExtremals.Proofs.ContourKernel`).

* `deriv_pos_of_im_pos`: a function analytic at a real point `x₀`, real at `x₀` and with
  positive imaginary part in the upper half-plane near `x₀`, has a positive derivative at `x₀`
  (the order of `f - f(x₀)` at `x₀` is `1`, since a zero of order `n ≥ 2` would make
  `Im (f - f(x₀))` change sign in `ℍ`). It gives `ϱ_p'(x) > 0` on the positive real axis,
  including the zeros `τ_n`.
* `exists_le_norm_sin_rpow`: for `p ≥ 2`, on `{w ∈ ℍ : e^{Re Υ_p(w)} ≤ E₀}`,
  `c e^{2 Re Υ_p(w)} ≤ |sin(π w)|^p`. With `Υ_p(ϱ_p(z)) = Ψ_p(z)` and
  `e^{Re Ψ_p(z)} ≍ |z|` at `0` it gives `|sin(π ϱ_p(z))| ≥ c |z|^{2/p}`, the bound of the kernel
  `J_p` at `0`. Near an integer this is `e^{Re Υ_p(w)} ≤ C |w|^{p-1}`
  (`exists_exp_re_upsilon_le`): in the cone `|Re w| ≤ Im w` by (6.3) and Harnack's inequality
  for `Im H_p`, and below the cone because `Re Υ_p` increases along vertical lines. No boundary
  regularity of `H_p` at `0` is used.
-/

@[expose] public noncomputable section

namespace PWExtremals.ContourKernelAux

open MeasureTheory Complex Set Filter Topology

/-! ### Positivity of the derivative at a real point -/

/-- `Im (e^{iψ} c) = sin ψ · Re c + cos ψ · Im c`. -/
theorem im_exp_mul_I_mul (ψ : ℝ) (c : ℂ) :
    (Complex.exp ((ψ : ℂ) * I) * c).im = Real.sin ψ * c.re + Real.cos ψ * c.im := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_im, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
    sub_self, add_zero, add_im, zero_add]
  ring

/-- If `n ≥ 1` and `Im (e^{inθ} c) ≥ 0` for `0 < θ < π`, then `n = 1` or `c = 0`, and `c` is a
nonnegative real number. -/
theorem eq_one_of_im_exp_nonneg {n : ℕ} (hn : 1 ≤ n) {c : ℂ}
    (key : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      0 ≤ (Complex.exp (((n * θ : ℝ) : ℂ) * I) * c).im) :
    0 ≤ c.re ∧ c.im = 0 ∧ (2 ≤ n → c.re = 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have key' : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      0 ≤ Real.sin (n * θ) * c.re + Real.cos (n * θ) * c.im := by
    have hcl : IsClosed {θ : ℝ | 0 ≤ Real.sin (n * θ) * c.re + Real.cos (n * θ) * c.im} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : Ioo (0 : ℝ) Real.pi ⊆
        {θ : ℝ | 0 ≤ Real.sin (n * θ) * c.re + Real.cos (n * θ) * c.im} := fun θ hθ ↦ by
      have h := key θ hθ
      rwa [im_exp_mul_I_mul] at h
    have h := hcl.closure_subset_iff.2 hsub
    rwa [closure_Ioo hπ.ne] at h
  have h0 := key' 0 ⟨le_rfl, hπ.le⟩
  have h1 := key' (Real.pi / n) ⟨by positivity, div_le_self hπ.le (by exact_mod_cast hn)⟩
  have h2 := key' (Real.pi / (2 * n)) ⟨by positivity,
    div_le_self hπ.le (by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])⟩
  have e1 : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have e2 : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp
  rw [mul_zero, Real.sin_zero, Real.cos_zero] at h0
  rw [e1, Real.sin_pi, Real.cos_pi] at h1
  rw [e2, Real.sin_pi_div_two, Real.cos_pi_div_two] at h2
  refine ⟨by linarith, by linarith, fun hn2 ↦ ?_⟩
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h3 := key' (3 * Real.pi / (2 * n)) ⟨by positivity, by
    rw [div_le_iff₀ (by positivity)]
    nlinarith⟩
  have e3 : (n : ℝ) * (3 * Real.pi / (2 * n)) = Real.pi + Real.pi / 2 := by
    field_simp
    ring
  rw [e3, Real.sin_add, Real.cos_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two] at h3
  linarith

/-- A function analytic at a real point `x₀`, real at `x₀`, whose imaginary part is positive at
the points of the upper half-plane near `x₀`, has a positive (real) derivative at `x₀`. -/
theorem deriv_pos_of_im_pos {f : ℂ → ℂ} {x₀ : ℝ} (hf : AnalyticAt ℂ f x₀)
    (him : (f x₀).im = 0) (hpos : ∀ᶠ z in 𝓝[upperHalfPlane] (x₀ : ℂ), 0 < (f z).im) :
    ∃ d : ℝ, 0 < d ∧ deriv f x₀ = d := by
  set g : ℂ → ℂ := fun z ↦ f z - f x₀ with hg
  have hga : AnalyticAt ℂ g x₀ := hf.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 (x₀ : ℂ), g z = 0 := by
    intro h
    have := nhdsWithin_upperHalfPlane_neBot x₀
    obtain ⟨z, hz1, hz2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hpos).exists
    have hz3 : f z = f x₀ := sub_eq_zero.1 hz1
    rw [hz3, him] at hz2
    exact lt_irrefl _ hz2
  obtain ⟨n, h, hha, hh0, hgh⟩ := (hga.exists_eventuallyEq_pow_smul_ne_zero_iff).2 hne
  set c := h x₀ with hc
  have key : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
      0 ≤ (Complex.exp (((n * θ : ℝ) : ℂ) * I) * c).im := by
    intro θ hθ
    set u := Complex.exp ((θ : ℂ) * I) with hu
    have huim : 0 < u.im := by
      rw [hu, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hγ0 : Tendsto (fun r : ℝ ↦ (x₀ : ℂ) + r * u) (𝓝[>] 0) (𝓝 (x₀ : ℂ)) := by
      have h1 : Tendsto (fun r : ℝ ↦ (x₀ : ℂ) + r * u) (𝓝 0) (𝓝 ((x₀ : ℂ) + (0 : ℝ) * u)) :=
        (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hγ : Tendsto (fun r : ℝ ↦ (x₀ : ℂ) + r * u) (𝓝[>] 0)
        (𝓝[upperHalfPlane] (x₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hγ0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : (0 : ℝ) < r := hr
      change 0 < ((x₀ : ℂ) + r * u).im
      simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add]
      exact mul_pos hr0 huim
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < (u ^ n * h ((x₀ : ℂ) + r * u)).im := by
      filter_upwards [hγ.eventually hpos, hγ0.eventually hgh, self_mem_nhdsWithin]
        with r h1 h2 hr
      have hr0 : (0 : ℝ) < r := hr
      have h3 : g ((x₀ : ℂ) + r * u) =
          ((r ^ n : ℝ) : ℂ) * (u ^ n * h ((x₀ : ℂ) + r * u)) := by
        rw [h2, add_sub_cancel_left, smul_eq_mul, mul_pow]
        push_cast
        ring
      have h4 : 0 < (g ((x₀ : ℂ) + r * u)).im := by
        simp only [hg, sub_im, him, sub_zero]
        exact h1
      rw [h3, Complex.im_ofReal_mul] at h4
      exact (mul_pos_iff_of_pos_left (pow_pos hr0 n)).1 h4
    have hlim : Tendsto (fun r : ℝ ↦ (u ^ n * h ((x₀ : ℂ) + r * u)).im) (𝓝[>] 0)
        (𝓝 (u ^ n * c).im) :=
      (Complex.continuous_im.tendsto _).comp
        ((hha.continuousAt.tendsto.comp hγ0).const_mul (u ^ n))
    have h5 : 0 ≤ (u ^ n * c).im := ge_of_tendsto hlim (hev.mono fun r hr ↦ hr.le)
    have h6 : u ^ n = Complex.exp (((n * θ : ℝ) : ℂ) * I) := by
      rw [hu, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rwa [h6] at h5
  have hgx : g x₀ = 0 := by simp [hg]
  have hn : 1 ≤ n := by
    by_contra hcon
    have hn0 : n = 0 := by omega
    have h1 := hgh.self_of_nhds
    rw [hn0, pow_zero, one_smul, hgx] at h1
    exact hh0 h1.symm
  obtain ⟨hre, him', h2⟩ := eq_one_of_im_exp_nonneg hn key
  have hn1 : n = 1 := by
    by_contra hcon
    have hn2 : 2 ≤ n := by omega
    exact hh0 (Complex.ext (h2 hn2) him')
  have hcre : 0 < c.re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm him') hh0
  refine ⟨c.re, hcre, ?_⟩
  have hprod : HasDerivAt (fun z : ℂ ↦ (z - x₀) * h z) c x₀ := by
    have h1 := ((hasDerivAt_id' (x₀ : ℂ)).sub_const (x₀ : ℂ)).fun_mul
      hha.differentiableAt.hasDerivAt
    simpa [hc] using h1
  have hgd : HasDerivAt g c x₀ := by
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hgh] with z hz
    rw [hz, hn1, pow_one, smul_eq_mul]
  have hfd : HasDerivAt f c x₀ := by
    have h1 := hgd.add_const (f x₀)
    have e : (fun z ↦ g z + f x₀) = f := by
      funext z
      simp [hg]
    rwa [e] at h1
  rw [hfd.deriv]
  exact Complex.ext (by simp) (by simp [him'])

/-! ### Elementary bounds for `sin (π w)` -/

/-- `|sin(π w)|² = sin²(π Re w) + sinh²(π Im w)`. -/
theorem norm_sin_pi_mul_sq (w : ℂ) :
    ‖Complex.sin (Real.pi * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
  have hre : ((Real.pi : ℂ) * w).re = Real.pi * w.re := by simp
  have him : ((Real.pi : ℂ) * w).im = Real.pi * w.im := by simp
  rw [Complex.sin_eq, hre, him, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
    add_im, mul_im, zero_mul, add_zero, zero_add, sub_self]
  have h1 := Real.cosh_sq (Real.pi * w.im)
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * w.re)
  linear_combination Real.sin (Real.pi * w.re) ^ 2 * h1 + Real.sinh (Real.pi * w.im) ^ 2 * h2

/-- A Jordan-type bound: `2 |w| ≤ |sin(π w)|` for `|Re w| ≤ 1/2` and `Im w ≥ 0`. -/
theorem two_mul_norm_le_norm_sin {w : ℂ} (hre : |w.re| ≤ 1 / 2) (him : 0 ≤ w.im) :
    2 * ‖w‖ ≤ ‖Complex.sin (Real.pi * w)‖ := by
  have hπ := Real.pi_pos
  have hj : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h := Real.mul_le_sin (x := Real.pi * |w.re|) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * |w.re|) = 2 * |w.re| := by field_simp
    rw [e] at h
    rcases abs_cases w.re with ⟨h', _⟩ | ⟨h', _⟩
    · rw [h'] at h ⊢
      exact h.trans (le_abs_self _)
    · rw [h'] at h ⊢
      rw [mul_neg, mul_neg, Real.sin_neg] at h
      have h'' := neg_le_abs (Real.sin (Real.pi * w.re))
      linarith
  have h1 : (2 * w.re) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    calc (2 * w.re) ^ 2 = (2 * |w.re|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ |Real.sin (Real.pi * w.re)| ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
      _ = Real.sin (Real.pi * w.re) ^ 2 := sq_abs _
  have h2 : (2 * w.im) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    have h3 : Real.pi * w.im ≤ Real.sinh (Real.pi * w.im) :=
      Real.self_le_sinh_iff.2 (mul_nonneg hπ.le him)
    have h4 : 2 * w.im ≤ Real.pi * w.im := mul_le_mul_of_nonneg_right Real.two_le_pi him
    exact pow_le_pow_left₀ (by positivity) (h4.trans h3) 2
  have h5 : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin (Real.pi * w)‖ ^ 2 := by
    rw [norm_sin_pi_mul_sq, mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h5

/-- `|sin(π w)| ≤ 2π |w|` for `|w| ≤ 3/10`. -/
theorem norm_sin_le {w : ℂ} (hw : ‖w‖ ≤ 3 / 10) :
    ‖Complex.sin (Real.pi * w)‖ ≤ 2 * Real.pi * ‖w‖ := by
  have hζ : ‖(Real.pi : ℂ) * w‖ = Real.pi * ‖w‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hζ1 : ‖(Real.pi : ℂ) * w‖ ≤ 1 := by
    rw [hζ]
    have h1 := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
    have h2 := Real.pi_lt_d2
    nlinarith
  have e : Complex.sin (Real.pi * w) = ((Complex.exp (-(Real.pi * w) * I) - 1) -
      (Complex.exp (Real.pi * w * I) - 1)) * I / 2 := by
    rw [Complex.sin]
    ring
  have h1 : ‖Complex.exp (-(Real.pi * w) * I) - 1‖ ≤ 2 * ‖(Real.pi : ℂ) * w‖ := by
    have h := Complex.norm_exp_sub_one_le (x := -(Real.pi * w) * I) (by simpa using hζ1)
    simpa using h
  have h2 : ‖Complex.exp (Real.pi * w * I) - 1‖ ≤ 2 * ‖(Real.pi : ℂ) * w‖ := by
    have h := Complex.norm_exp_sub_one_le (x := Real.pi * w * I) (by simpa using hζ1)
    simpa using h
  have h3 := norm_sub_le (Complex.exp (-(Real.pi * w) * I) - 1)
    (Complex.exp (Real.pi * w * I) - 1)
  rw [e, norm_div, norm_mul, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by simp,
    div_le_iff₀ two_pos]
  rw [hζ] at h1 h2
  linarith

/-- `|sin(π (w - n))| = |sin(π w)|` for an integer `n`. -/
theorem norm_sin_sub_int (w : ℂ) (n : ℤ) :
    ‖Complex.sin (Real.pi * (w - n))‖ = ‖Complex.sin (Real.pi * w)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sin_pi_mul_sq, norm_sin_pi_mul_sq]
  have hre : (w - (n : ℂ)).re = w.re - n := by simp
  have him : (w - (n : ℂ)).im = w.im := by simp
  rw [hre, him, show Real.pi * (w.re - n) = Real.pi * w.re - n * Real.pi by ring,
    Real.sin_sub_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ n), abs_neg_one_zpow, one_pow,
    one_mul]

/-! ### The identity (6.3) in absolute values and Harnack's inequality for `Im H_p` -/

/-- (6.3) in absolute values: `e^{Re Υ_p(w)} |H_p(w)| = π |sin(π w)|^p` on `ℍ`. -/
theorem exp_re_upsilon_mul_norm {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) {w : ℂ} (hw : w ∈ upperHalfPlane) :
    Real.exp (Υ w).re * ‖periodicH p w‖ = Real.pi * ‖Complex.sin (Real.pi * w)‖ ^ p := by
  have h1 := congrArg norm (periodicPowerIdentity p hp Υ hΥ w hw)
  have h2 : ((p : ℂ) * logSinPi w).re = (logSinPi w).re * p := by
    rw [Complex.re_ofReal_mul]
    ring
  rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, h2, Real.exp_mul, ← Complex.norm_exp,
    PeriodicMapAux.exp_logSinPi hw] at h1
  rw [h1]
  field_simp

/-- Harnack's inequality for `Im H_p`: `Im H_p(w) ≥ Im w / (2 (1 + |w|²)) · Im H_p(i)`. -/
theorem im_periodicH_ge {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : w ∈ upperHalfPlane) :
    w.im / (2 * (1 + ‖w‖ ^ 2)) * (periodicH p I).im ≤ (periodicH p w).im := by
  have hI : (I : ℂ) ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hy : 0 < w.im := hw
  have hint : ∀ z : ℂ, z ∈ upperHalfPlane → Integrable fun x : ℝ ↦
      PeriodicMapAux.periodicDensity p x * (z.im / ‖(x : ℂ) - z‖ ^ 2) := fun z hz ↦ by
    refine (PeriodicMapAux.integrable_periodicHIntegrand hp hz).im.congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [RCLike.im_to_complex]
    exact PeriodicMapAux.im_periodicHIntegrand p z x
  rw [PeriodicMapAux.im_periodicH hp hw, PeriodicMapAux.im_periodicH hp hI,
    ← integral_const_mul]
  refine integral_mono ((hint I hI).const_mul _) (hint w hw) fun x ↦ ?_
  have hD : 0 < ‖(x : ℂ) - w‖ ^ 2 := pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hw x)) 2
  have hDI : ‖(x : ℂ) - I‖ ^ 2 = x ^ 2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hDw : ‖(x : ℂ) - w‖ ^ 2 = (x - w.re) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hN : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle : ‖(x : ℂ) - w‖ ^ 2 ≤ 2 * (1 + ‖w‖ ^ 2) * (x ^ 2 + 1) := by
    rw [hDw, hN]
    nlinarith [sq_nonneg (x + w.re), sq_nonneg (x * w.re), sq_nonneg (x * w.im),
      sq_nonneg w.re, sq_nonneg w.im, sq_nonneg x]
  simp only [I_im, hDI]
  calc w.im / (2 * (1 + ‖w‖ ^ 2)) * (PeriodicMapAux.periodicDensity p x * (1 / (x ^ 2 + 1)))
      = PeriodicMapAux.periodicDensity p x * (w.im / (2 * (1 + ‖w‖ ^ 2) * (x ^ 2 + 1))) := by
        field_simp
    _ ≤ PeriodicMapAux.periodicDensity p x * (w.im / ‖(x : ℂ) - w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hy.le hD hle)
          (PeriodicMapAux.periodicDensity_nonneg p x)

/-! ### The behaviour of `Re Υ_p` near an integer -/

/-- In the cone `|Re w| ≤ Im w`, near `0`: `e^{Re Υ_p(w)} ≤ C |w|^{p-1}`, from (6.3),
`|sin(π w)| ≤ 2π |w|` and Harnack's inequality for `Im H_p`. -/
theorem exp_re_upsilon_le_of_cone {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) {w : ℂ} (hw : 0 < w.im) (hcone : |w.re| ≤ w.im)
    (hsmall : ‖w‖ ≤ 3 / 10) :
    Real.exp (Υ w).re ≤
      8 * Real.pi * (2 * Real.pi) ^ p / (periodicH p I).im * ‖w‖ ^ (p - 1) := by
  have hI : (I : ℂ) ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hπ := Real.pi_pos
  have hh : 0 < (periodicH p I).im := PeriodicMapAux.im_periodicH_pos hp hI
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, zero_im] at hw
    exact lt_irrefl _ hw
  have hnorm : ‖w‖ ≤ 2 * w.im := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos hw] at h
    linarith
  have hH : ‖w‖ * (periodicH p I).im / 8 ≤ ‖periodicH p w‖ := by
    have h1 := im_periodicH_ge hp (w := w) hw
    have h2 : (periodicH p w).im ≤ ‖periodicH p w‖ :=
      (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : ‖w‖ / 8 ≤ w.im / (2 * (1 + ‖w‖ ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖w‖]
    have h4 := mul_le_mul_of_nonneg_right h3 hh.le
    linarith
  have hS : ‖Complex.sin (Real.pi * w)‖ ^ p ≤ (2 * Real.pi) ^ p * ‖w‖ ^ p := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_sin_le hsmall) hp.le
  have hid := exp_re_upsilon_mul_norm hp hΥ (w := w) hw
  have hE : Real.exp (Υ w).re * (‖w‖ * (periodicH p I).im / 8) ≤
      Real.pi * ((2 * Real.pi) ^ p * ‖w‖ ^ p) := by
    calc Real.exp (Υ w).re * (‖w‖ * (periodicH p I).im / 8)
        ≤ Real.exp (Υ w).re * ‖periodicH p w‖ :=
          mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
      _ = Real.pi * ‖Complex.sin (Real.pi * w)‖ ^ p := hid
      _ ≤ Real.pi * ((2 * Real.pi) ^ p * ‖w‖ ^ p) := mul_le_mul_of_nonneg_left hS hπ.le
  have hden : 0 < ‖w‖ * (periodicH p I).im / 8 := by positivity
  rw [Real.rpow_sub_one hw0.ne']
  calc Real.exp (Υ w).re
      ≤ Real.pi * ((2 * Real.pi) ^ p * ‖w‖ ^ p) / (‖w‖ * (periodicH p I).im / 8) :=
        (le_div_iff₀ hden).2 hE
    _ = 8 * Real.pi * (2 * Real.pi) ^ p / (periodicH p I).im * (‖w‖ ^ p / ‖w‖) := by
        field_simp

/-- Near `0`: `e^{Re Υ_p(w)} ≤ C |w|^{p-1}` for `w ∈ ℍ`, `|w| ≤ 3/20` (`p ≥ 1`). In the cone
`|Re w| ≤ Im w` this is `exp_re_upsilon_le_of_cone`; below the cone, `Re Υ_p` increases along
the vertical line up to the point `Re w + i |Re w|` of the cone. -/
theorem exists_exp_re_upsilon_le {p : ℝ} (hp : 1 ≤ p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 0 < w.im → ‖w‖ ≤ 3 / 20 →
      Real.exp (Υ w).re ≤ C * ‖w‖ ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hI : (I : ℂ) ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  have hh : 0 < (periodicH p I).im := PeriodicMapAux.im_periodicH_pos hp0 hI
  set C₁ := 8 * Real.pi * (2 * Real.pi) ^ p / (periodicH p I).im
  have hC₁0 : 0 < C₁ := by
    have := Real.pi_pos
    positivity
  have h2 : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow one_le_two (by linarith)
  refine ⟨C₁ * 2 ^ (p - 1), by positivity, fun w hw hsmall ↦ ?_⟩
  have hwp : 0 ≤ ‖w‖ ^ (p - 1) := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_or_gt |w.re| w.im with hcone | hbelow
  · calc Real.exp (Υ w).re ≤ C₁ * ‖w‖ ^ (p - 1) :=
          exp_re_upsilon_le_of_cone hp0 hΥ hw hcone (by linarith)
      _ = C₁ * 1 * ‖w‖ ^ (p - 1) := by ring
      _ ≤ C₁ * 2 ^ (p - 1) * ‖w‖ ^ (p - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC₁0.le) hwp
  · have hu : 0 < |w.re| := hw.trans hbelow
    set w' : ℂ := (w.re : ℂ) + ((|w.re| : ℝ) : ℂ) * I with hw'
    have hw're : w'.re = w.re := by simp [hw']
    have hw'im : w'.im = |w.re| := by simp [hw']
    have hw'n : ‖w'‖ ≤ 2 * ‖w‖ := by
      have h := Complex.norm_le_abs_re_add_abs_im w'
      rw [hw're, hw'im, abs_abs] at h
      have := Complex.abs_re_le_norm w
      linarith
    have hmono := (upsilonMonotone p hp0 Υ hΥ).2 w.re (mem_Ioi.2 hw) (mem_Ioi.2 hu) hbelow
    simp only [Complex.re_add_im] at hmono
    have hcone' := exp_re_upsilon_le_of_cone hp0 hΥ (w := w') (by rw [hw'im]; exact hu)
      (by rw [hw're, hw'im]) (by linarith)
    calc Real.exp (Υ w).re ≤ Real.exp (Υ w').re := Real.exp_le_exp.2 hmono.le
      _ ≤ C₁ * ‖w'‖ ^ (p - 1) := hcone'
      _ ≤ C₁ * (2 * ‖w‖) ^ (p - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hw'n (by linarith)) hC₁0.le
      _ = C₁ * 2 ^ (p - 1) * ‖w‖ ^ (p - 1) := by
          rw [Real.mul_rpow zero_le_two (norm_nonneg _)]
          ring

/-- `Re Υ_p(w - n) = Re Υ_p(w)` for an integer `n` (quasi-periodicity). -/
theorem re_upsilon_sub_int {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {w : ℂ} (hw : w ∈ upperHalfPlane) (n : ℤ) : (Υ (w - n)).re = (Υ w).re := by
  have hmem : ∀ (z : ℂ) (k : ℤ), z ∈ upperHalfPlane → z + (k : ℂ) ∈ upperHalfPlane := by
    intro z k hz
    have hz' : 0 < z.im := hz
    change 0 < (z + (k : ℂ)).im
    simpa using hz'
  have key : ∀ k : ℤ, ∀ z : ℂ, z ∈ upperHalfPlane → (Υ (z + (k : ℂ))).re = (Υ z).re := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro z _
      simp
    | succ i ih =>
      intro z hz
      have h := upsilonQuasiPeriodic p hp Υ hΥ _ (hmem z i hz)
      have e : z + (((i : ℤ) + 1 : ℤ) : ℂ) = z + ((i : ℤ) : ℂ) + 1 := by
        push_cast
        ring
      rw [e, h, sub_re, ih z hz]
      simp
    | pred i ih =>
      intro z hz
      have h := upsilonQuasiPeriodic p hp Υ hΥ _ (hmem z (-(i : ℤ) - 1) hz)
      have e : z + ((-(i : ℤ) - 1 : ℤ) : ℂ) + 1 = z + ((-(i : ℤ) : ℤ) : ℂ) := by
        push_cast
        ring
      rw [e] at h
      have h2 := ih z hz
      rw [h, sub_re] at h2
      simpa using h2
  have h := key (-n) w hw
  rwa [show w + ((-n : ℤ) : ℂ) = w - n by push_cast; ring] at h

/-! ### The lower bound for `sin (π w)` -/

/-- For `p ≥ 2` and every `E₀`: on `{w ∈ ℍ : e^{Re Υ_p(w)} ≤ E₀}`,
`c e^{2 Re Υ_p(w)} ≤ |sin(π w)|^p`. After a translation by the nearest integer to `Re w`:
near `0`, `e^{Re Υ_p(w)} ≤ C |w|^{p-1}` and `|w|^{2p-2} ≤ |w|^p ≤ (|sin(π w)|/2)^p`; away
from `0`, `|sin(π w)| ≥ 2 |w| ≥ 3/10`. -/
theorem exists_le_norm_sin_rpow {p : ℝ} (hp : 2 ≤ p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (E₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℂ, 0 < w.im → Real.exp (Υ w).re ≤ E₀ →
      c * Real.exp (Υ w).re ^ 2 ≤ ‖Complex.sin (Real.pi * w)‖ ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hCb⟩ := exists_exp_re_upsilon_le (by linarith : 1 ≤ p) hΥ
  have hE₁ : (0 : ℝ) < max E₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc₂ : 0 < (3 / 10 : ℝ) ^ p / max E₀ 1 ^ 2 :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) p) (pow_pos hE₁ 2)
  refine ⟨min (2 ^ p / C ^ 2) ((3 / 10) ^ p / max E₀ 1 ^ 2),
    lt_min (by positivity) hc₂, fun w hw hE ↦ ?_⟩
  have hw₀im : (w - (round w.re : ℂ)).im = w.im := by simp
  have hw₀re : |(w - (round w.re : ℂ)).re| ≤ 1 / 2 := by
    have h := abs_sub_round w.re
    simpa using h
  have hE₀ : (Υ (w - (round w.re : ℂ))).re = (Υ w).re := re_upsilon_sub_int hp0 hΥ hw _
  rw [← norm_sin_sub_int w (round w.re)]
  have hJ := two_mul_norm_le_norm_sin hw₀re (by rw [hw₀im]; exact hw.le)
  have hw₀pos : 0 < ‖w - (round w.re : ℂ)‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, zero_im] at hw₀im
    rw [← hw₀im] at hw
    exact lt_irrefl _ hw
  have hEpos : 0 < Real.exp (Υ w).re := Real.exp_pos _
  rcases le_or_gt ‖w - (round w.re : ℂ)‖ (3 / 20) with hs | hl
  · have h1 := hCb _ (by rw [hw₀im]; exact hw) hs
    rw [hE₀] at h1
    have h2 : Real.exp (Υ w).re ^ 2 ≤ C ^ 2 * ‖w - (round w.re : ℂ)‖ ^ p := by
      calc Real.exp (Υ w).re ^ 2 ≤ (C * ‖w - (round w.re : ℂ)‖ ^ (p - 1)) ^ 2 :=
            pow_le_pow_left₀ hEpos.le h1 2
        _ = C ^ 2 * (‖w - (round w.re : ℂ)‖ ^ (p - 1) *
            ‖w - (round w.re : ℂ)‖ ^ (p - 1)) := by ring
        _ = C ^ 2 * ‖w - (round w.re : ℂ)‖ ^ (p - 1 + (p - 1)) := by
            rw [Real.rpow_add hw₀pos]
        _ ≤ C ^ 2 * ‖w - (round w.re : ℂ)‖ ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hw₀pos
              (by linarith) (by linarith)) (sq_nonneg C)
    have h3 : (2 * ‖w - (round w.re : ℂ)‖) ^ p ≤
        ‖Complex.sin (Real.pi * (w - (round w.re : ℂ)))‖ ^ p :=
      Real.rpow_le_rpow (by positivity) hJ hp0.le
    rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at h3
    calc min (2 ^ p / C ^ 2) ((3 / 10) ^ p / max E₀ 1 ^ 2) * Real.exp (Υ w).re ^ 2
        ≤ 2 ^ p / C ^ 2 * Real.exp (Υ w).re ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ 2 ^ p / C ^ 2 * (C ^ 2 * ‖w - (round w.re : ℂ)‖ ^ p) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 ^ p * ‖w - (round w.re : ℂ)‖ ^ p := by
          field_simp
      _ ≤ ‖Complex.sin (Real.pi * (w - (round w.re : ℂ)))‖ ^ p := h3
  · have h3 : (3 / 10 : ℝ) ^ p ≤ ‖Complex.sin (Real.pi * (w - (round w.re : ℂ)))‖ ^ p :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hp0.le
    have h4 : Real.exp (Υ w).re ^ 2 ≤ max E₀ 1 ^ 2 :=
      pow_le_pow_left₀ hEpos.le (hE.trans (le_max_left _ _)) 2
    calc min (2 ^ p / C ^ 2) ((3 / 10) ^ p / max E₀ 1 ^ 2) * Real.exp (Υ w).re ^ 2
        ≤ (3 / 10) ^ p / max E₀ 1 ^ 2 * Real.exp (Υ w).re ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ ≤ (3 / 10) ^ p / max E₀ 1 ^ 2 * max E₀ 1 ^ 2 :=
          mul_le_mul_of_nonneg_left h4 hc₂.le
      _ = (3 / 10) ^ p := div_mul_cancel₀ _ (pow_pos hE₁ 2).ne'
      _ ≤ ‖Complex.sin (Real.pi * (w - (round w.re : ℂ)))‖ ^ p := h3

end PWExtremals.ContourKernelAux
