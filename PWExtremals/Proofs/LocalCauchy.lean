/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.LocalCauchy
public import PWExtremals.Proofs.CauchyTransform

/-!
# Proofs for `LocalCauchy`

Proofs of the planned statements of `PWExtremals.LocalCauchy` (Lemma 3.2, tex lines 420–465,
and the model integrals of its proof).

* `localIntegralA`: `2 ∫₀^∞ v^p/(1 + v²) dv = π / cos(πp/2)` (substitution `x = v²/(1 + v²)` in
  the Beta integral `B(s, 1 - s)`, then the reflection formula).
* `localJDivision`, `localJOne` (closed form `localJ_one_eq`), `localJSmall`: the model integrals
  `J_q`. `localJSmall` uses the folded form `J_q(η) = 2η ∫₀^r t^q/(t² - η²) dt`
  (`localJ_eq_fold`, valid for every `q > -1`, including `q = 0`) and the homogeneous model
  `K_q(η) = 2η ∫₀^∞ t^q/(t² - η²) dt = A i^{1-q} η^q` (`modelK_eq`): `K_q/η^q` is holomorphic on
  `ℍ` and constant on rays, hence constant.
* `verticalLimit` (3.9) and `localConstLarge_pos`, via the integrability lemma
  `integrable_pow_mul_norm_rpow_div_sub_pow`.
* `localExpansionSmall` (3.6), `localExpansionOne` (3.7), `localExpansionLarge` (3.8): the
  holomorphic local factor `c(z) = (τ + z)(ψ(τ + z)²)^{p/2}` (`exists_local_factor`), the window
  decomposition `∫ F/(x - τ - η) = f(η) J_q(η) + H(η)` with `H` Lipschitz on `ℍ ∩ B(0, δ)`
  (`window_decomposition`; the regular part is controlled by Cauchy estimates for
  `dslope f t`), and the vertical limit. For `p > 1` the orthogonality relation gives
  `G(τ + η) = (τ + η) η Q(η)` and `Q(η) → ∫ x|φ|^p/(x - τ)²` unrestrictedly.
* `localZeroLimit`, `cauchyBoundaryContinuity` (with `cauchyContinuation` of
  `PWExtremals.Proofs.CauchyTransform`; `cauchyBoundaryContinuity_of` takes it as a hypothesis).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

/-! ### Integrability of `|t|^q` -/

/-- `t ↦ |t|^q` is interval integrable on every interval for `q > -1`. -/
theorem intervalIntegrable_abs_rpow_of_neg_one_lt {q : ℝ} (hq : -1 < q) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ q) volume a b := by
  have h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun t : ℝ ↦ |t| ^ q) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hq).congr ?_
    intro t ht
    rw [uIoc_of_le hc] at ht
    simp [abs_of_pos ht.1]
  have h1 : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ ↦ |t| ^ q) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h0 c hc
    · have h := (IntervalIntegrable.iff_comp_neg eNorm_ne_top).1 (h0 (-c) (by linarith))
      simpa using h
  exact (h1 a).symm.trans (h1 b)

/-- The complex-valued version of `intervalIntegrable_abs_rpow_of_neg_one_lt`. -/
theorem intervalIntegrable_ofReal_abs_rpow {q : ℝ} (hq : -1 < q) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ)) volume a b :=
  ⟨(intervalIntegrable_abs_rpow_of_neg_one_lt hq a b).1.ofReal,
    (intervalIntegrable_abs_rpow_of_neg_one_lt hq a b).2.ofReal⟩

/-! ### The polynomial division step -/

/-- The pointwise identity behind `localJDivision`: for `t ≠ 0` and `t ≠ η`,
`|t|^p/(t - η) = ∑_{j < 2k} η^j |t|^q t^{2k-1-j} + η^{2k} |t|^q/(t - η)` with `q = p - 2k`. -/
theorem localJ_division_integrand (p : ℝ) (k : ℕ) {η : ℂ} (hη : η ∈ upperHalfPlane) {t : ℝ}
    (ht : t ≠ 0) :
    ((|t| ^ p : ℝ) : ℂ) / ((t : ℂ) - η) =
      (∑ j ∈ Finset.range (2 * k),
        η ^ j * (((|t| ^ (p - 2 * k) : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j))) +
      η ^ (2 * k) * (((|t| ^ (p - 2 * k) : ℝ) : ℂ) / ((t : ℂ) - η)) := by
  have hne := ofReal_sub_ne_zero hη t
  have habs : |t| ^ p = |t| ^ (p - 2 * k) * t ^ (2 * k) := by
    rw [← (even_two_mul k).pow_abs, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.2 ht)]
    push_cast
    ring_nf
  have hgeom := geom_sum₂_mul (t : ℂ) η (2 * k)
  rw [Commute.geom_sum₂_comm _ (Commute.all _ _)] at hgeom
  rw [habs, ofReal_mul, ofReal_pow]
  field_simp
  simp_rw [mul_assoc (((|t| ^ (p - 2 * k) : ℝ) : ℂ)), ← Finset.mul_sum]
  linear_combination -(((|t| ^ (p - 2 * k) : ℝ) : ℂ)) * hgeom

/-- The polynomial division step for `p > 1` (`LocalJDivisionStatement`). The hypothesis
`r > 0` is not needed. -/
theorem localJDivision {p r : ℝ} {k : ℕ} (hr : 0 < r) (hk : -1 < p - 2 * k) :
    LocalJDivisionStatement p r k := by
  -- `hr` is not needed: the identity holds for every `r`.
  have _ := hr
  intro η hη
  set q : ℝ := p - 2 * k
  have hI := intervalIntegrable_ofReal_abs_rpow hk (-r) r
  have hint : ∀ j ∈ Finset.range (2 * k), IntervalIntegrable
      (fun t : ℝ ↦ η ^ j * (((|t| ^ q : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j))) volume (-r) r :=
    fun j _ ↦ (hI.mul_continuousOn ((continuous_ofReal.pow _).continuousOn)).const_mul _
  have hint' : IntervalIntegrable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η)) volume
      (-r) r := by
    simpa [div_eq_mul_inv] using hI.mul_continuousOn (continuous_inv_ofReal_sub hη).continuousOn
  unfold localJ
  rw [intervalIntegral.integral_congr_ae (g := fun t : ℝ ↦
      (∑ j ∈ Finset.range (2 * k),
        η ^ j * (((|t| ^ q : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j))) +
      η ^ (2 * k) * (((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η)))
      ((Measure.ae_ne volume 0).mono fun t ht _ ↦ localJ_division_integrand p k hη ht)]
  have hsum : IntervalIntegrable (fun t : ℝ ↦ ∑ j ∈ Finset.range (2 * k),
      η ^ j * (((|t| ^ q : ℝ) : ℂ) * (t : ℂ) ^ (2 * k - 1 - j))) volume (-r) r := by
    convert IntervalIntegrable.sum _ hint using 1
    ext t
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_add hsum (hint'.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hint]
  simp_rw [intervalIntegral.integral_const_mul]

/-! ### The elementary integral `A` -/

/-- The map `v ↦ v²/(1 + v²)` sends `(0, ∞)` onto `(0, 1)`. -/
theorem image_sq_div_one_add_sq :
    (fun v : ℝ ↦ v ^ 2 / (1 + v ^ 2)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv : 0 < v := hv
    have h1 : 0 < 1 + v ^ 2 := by positivity
    exact ⟨by positivity, (div_lt_one h1).2 (by linarith)⟩
  · rintro ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    refine ⟨Real.sqrt (x / (1 - x)), Real.sqrt_pos.2 (div_pos hx0 h1x), ?_⟩
    simp only
    rw [Real.sq_sqrt (div_pos hx0 h1x).le]
    field_simp
    ring

/-- The map `v ↦ v²/(1 + v²)` is injective on `(0, ∞)`. -/
theorem injOn_sq_div_one_add_sq : InjOn (fun v : ℝ ↦ v ^ 2 / (1 + v ^ 2)) (Ioi 0) := by
  intro a ha b hb hab
  have ha : 0 < a := ha
  have hb : 0 < b := hb
  simp only at hab
  rw [div_eq_div_iff (by positivity) (by positivity)] at hab
  have h : a ^ 2 = b ^ 2 := by nlinarith
  exact (pow_left_inj₀ ha.le hb.le two_ne_zero).1 h

/-- The derivative of `v ↦ v²/(1 + v²)`. -/
theorem hasDerivAt_sq_div_one_add_sq (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ v ^ 2 / (1 + v ^ 2)) (2 * v / (1 + v ^ 2) ^ 2) v := by
  have h1 : (1 + v ^ 2) ≠ 0 := by positivity
  have h := (hasDerivAt_pow 2 v).div ((hasDerivAt_pow 2 v).const_add 1) h1
  convert h using 1
  field_simp
  ring

/-- The pointwise identity behind the substitution `x = v²/(1 + v²)` in the Beta integral
`B(s, 1 - s)` with `s = (p + 1)/2`. -/
theorem beta_substitution_integrand {p v : ℝ} (hv : 0 < v) :
    |2 * v / (1 + v ^ 2) ^ 2| •
        ((v ^ 2 / (1 + v ^ 2)) ^ ((p + 1) / 2 - 1) * (1 - v ^ 2 / (1 + v ^ 2)) ^ (-((p + 1) / 2)))
      = 2 * (v ^ p / (1 + v ^ 2)) := by
  set w : ℝ := 1 + v ^ 2 with hw
  have hw0 : 0 < w := by positivity
  have e1 : (v ^ 2 / w) ^ ((p + 1) / 2 - 1) = v ^ (p - 1) * w ^ (-((p + 1) / 2 - 1)) := by
    rw [Real.div_rpow (by positivity) hw0.le, Real.rpow_neg hw0.le, div_eq_mul_inv,
      ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    congr 2
    push_cast
    ring
  have e2 : (1 - v ^ 2 / w) ^ (-((p + 1) / 2)) = w ^ ((p + 1) / 2) := by
    have : 1 - v ^ 2 / w = w⁻¹ := by
      rw [hw]
      field_simp
      ring
    rw [this, Real.inv_rpow hw0.le, Real.rpow_neg hw0.le, inv_inv]
  have e3 : v ^ p = v ^ (p - 1) * v := by
    rw [← Real.rpow_add_one hv.ne']
    ring_nf
  have e4 : w ^ (-((p + 1) / 2 - 1)) * w ^ ((p + 1) / 2) = w := by
    rw [← Real.rpow_add hw0]
    ring_nf
    exact Real.rpow_one w
  rw [e1, e2, abs_of_pos (by positivity), e3, smul_eq_mul, mul_assoc (v ^ (p - 1)), e4]
  field_simp

/-- `∫₀¹ x^{s-1} (1 - x)^{-s} dx = π / sin(πs)` for `0 < s < 1` (Euler's Beta integral and the
reflection formula). -/
theorem integral_Ioo_rpow_mul_one_sub_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (-s) = Real.pi / Real.sin (Real.pi * s) := by
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (s : ℂ)) (t := 1 - (s : ℂ))
    (by simpa using hs0) (by simpa using hs1)
  rw [add_sub_cancel, Complex.Gamma_one, one_mul, Complex.Gamma_mul_Gamma_one_sub] at hG
  unfold Complex.betaIntegral at hG
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hG
  have hc : ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ ((s : ℂ) - 1) * (1 - (x : ℂ)) ^ (1 - (s : ℂ) - 1) =
      ((∫ x in Ioo (0 : ℝ) 1, x ^ (s - 1) * (1 - x) ^ (-s) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have h1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    rw [ofReal_mul, ofReal_cpow hx.1.le, ofReal_cpow h1]
    push_cast
    ring_nf
  apply ofReal_injective
  rw [← hc, ← hG]
  push_cast
  rfl

/-- The elementary integral `A = 2 ∫₀^∞ v^p/(1 + v²) dv = π / cos(πp/2)` for `-1 < p < 1`. -/
theorem localIntegralA {p : ℝ} (hp : -1 < p) (hp1 : p < 1) : LocalIntegralAStatement p := by
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun v _ ↦ (hasDerivAt_sq_div_one_add_sq v).hasDerivWithinAt) injOn_sq_div_one_add_sq
    (fun x : ℝ ↦ x ^ ((p + 1) / 2 - 1) * (1 - x) ^ (-((p + 1) / 2)))
  rw [image_sq_div_one_add_sq,
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ beta_substitution_integrand hv,
    integral_const_mul, integral_Ioo_rpow_mul_one_sub_rpow (by linarith) (by linarith)] at hcv
  unfold LocalIntegralAStatement localConstantA
  rw [← hcv, show Real.pi * ((p + 1) / 2) = Real.pi * p / 2 + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]

/-! ### Folding `J_q` onto `[0, r]` -/

/-- On `ℍ` the argument lies in `(0, π)`. -/
theorem arg_mem_Ioo_of_mem_upperHalfPlane {η : ℂ} (hη : η ∈ upperHalfPlane) :
    0 < arg η ∧ arg η < Real.pi := by
  have him : 0 < η.im := hη
  refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h ↦ ?_, arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  exact him.ne' (arg_eq_zero_iff.1 h.symm).2

/-- For `η ∈ ℍ` and real `t`, `t + η ≠ 0`. -/
theorem ofReal_add_ne_zero {η : ℂ} (hη : η ∈ upperHalfPlane) (t : ℝ) : (t : ℂ) + η ≠ 0 := by
  have h := ofReal_sub_ne_zero hη (-t)
  intro h'
  apply h
  push_cast
  linear_combination -h'

/-- For `η ∈ ℍ` and real `t`, `t² - η² ≠ 0`. -/
theorem ofReal_sq_sub_sq_ne_zero {η : ℂ} (hη : η ∈ upperHalfPlane) (t : ℝ) :
    (t : ℂ) ^ 2 - η ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  exact mul_ne_zero (ofReal_add_ne_zero hη t) (ofReal_sub_ne_zero hη t)

/-- `t ↦ 2η/(t² - η²)` is continuous on `ℝ` for `η ∈ ℍ`. -/
theorem continuous_two_mul_div_sq_sub_sq {η : ℂ} (hη : η ∈ upperHalfPlane) :
    Continuous fun t : ℝ ↦ 2 * η / ((t : ℂ) ^ 2 - η ^ 2) :=
  continuous_const.div ((continuous_ofReal.pow 2).sub continuous_const)
    (ofReal_sq_sub_sq_ne_zero hη)

/-- Folding `J_q` onto `[0, r]`: `J_q(η) = ∫₀^r |t|^q · 2η/(t² - η²) dt` for `q > -1`. -/
theorem localJ_eq_fold {q r : ℝ} (hq : -1 < q) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    localJ q r η = ∫ t in (0 : ℝ)..r, ((|t| ^ q : ℝ) : ℂ) * (2 * η / ((t : ℂ) ^ 2 - η ^ 2)) := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η))
      volume a b := fun a b ↦ by
    simpa [div_eq_mul_inv] using
      (intervalIntegrable_ofReal_abs_rpow hq a b).mul_continuousOn
        (continuous_inv_ofReal_sub hη).continuousOn
  have hJ : IntervalIntegrable
      (fun t : ℝ ↦ ((|-t| ^ q : ℝ) : ℂ) / (((-t : ℝ) : ℂ) - η)) volume 0 r := by
    have hc : Continuous fun t : ℝ ↦ (((-t : ℝ) : ℂ) - η)⁻¹ :=
      (continuous_inv_ofReal_sub hη).comp continuous_neg
    simpa [div_eq_mul_inv, abs_neg] using
      (intervalIntegrable_ofReal_abs_rpow hq 0 r).mul_continuousOn hc.continuousOn
  unfold localJ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-r) 0) (hI 0 r)]
  have hneg : ∫ t in (-r)..0, ((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η) =
      ∫ t in (0 : ℝ)..r, ((|-t| ^ q : ℝ) : ℂ) / (((-t : ℝ) : ℂ) - η) := by
    rw [intervalIntegral.integral_comp_neg (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η))]
    simp
  rw [hneg, ← intervalIntegral.integral_add hJ (hI 0 r)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h1 := ofReal_sub_ne_zero hη t
  have h2 := ofReal_add_ne_zero hη t
  have h3 := ofReal_sq_sub_sq_ne_zero hη t
  simp only [abs_neg, ofReal_neg]
  have h4 : -(t : ℂ) - η ≠ 0 := by
    intro h
    exact h2 (by linear_combination -h)
  field_simp
  ring

/-! ### The logarithmic case `J_1` -/

/-- For real `t` and `η ∈ ℍ`, `t² - η²` lies in the slit plane. -/
theorem ofReal_sq_sub_sq_mem_slitPlane {η : ℂ} (hη : η ∈ upperHalfPlane) (t : ℝ) :
    (t : ℂ) ^ 2 - η ^ 2 ∈ slitPlane := by
  have him : 0 < η.im := hη
  rw [mem_slitPlane_iff]
  by_cases h : η.re = 0
  · left
    simp only [sub_re, sq, mul_re, ofReal_re, ofReal_im, h]
    nlinarith
  · right
    simp only [sub_im, sq, mul_im, ofReal_re, ofReal_im]
    intro h'
    have : η.re * η.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h'' | h''
    · exact h h''
    · exact him.ne' h''

/-- `log(-η²) = 2 log η - iπ` for `η ∈ ℍ`. -/
theorem log_neg_sq_of_mem_upperHalfPlane {η : ℂ} (hη : η ∈ upperHalfPlane) :
    Complex.log (-η ^ 2) = 2 * Complex.log η - Real.pi * I := by
  have hη0 : η ≠ 0 := fun h ↦ by
    have him : 0 < η.im := hη
    simp [h] at him
  obtain ⟨h0, hπ⟩ := arg_mem_Ioo_of_mem_upperHalfPlane hη
  have hexp : Complex.exp (2 * Complex.log η - Real.pi * I) = -η ^ 2 := by
    rw [sub_eq_add_neg, Complex.exp_add, show (2 : ℂ) * Complex.log η =
      Complex.log η + Complex.log η by ring, Complex.exp_add, Complex.exp_log hη0,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [← hexp, Complex.log_exp]
  · simp only [sub_im, mul_im, log_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    linarith
  · simp only [sub_im, mul_im, log_im, ofReal_re, ofReal_im, I_re, I_im]
    norm_num
    linarith

/-- The closed form `J_1(η) = 2η log(1/η) + η (log(r² - η²) + iπ)` for `η ∈ ℍ`, `r ≥ 0`. -/
theorem localJ_one_eq {r : ℝ} (hr : 0 ≤ r) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    localJ 1 r η = 2 * η * Complex.log (1 / η) +
      η * (Complex.log ((r : ℂ) ^ 2 - η ^ 2) + Real.pi * I) := by
  rw [localJ_eq_fold (by norm_num) hη]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ ↦ η * Complex.log ((t : ℂ) ^ 2 - η ^ 2))
      (((|t| ^ (1 : ℝ) : ℝ) : ℂ) * (2 * η / ((t : ℂ) ^ 2 - η ^ 2))) t := by
    intro t ht
    rw [uIcc_of_le hr] at ht
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 - η ^ 2) (2 * (t : ℂ)) t := by
      have := ((hasDerivAt_id (t : ℂ)).pow 2).comp_ofReal.sub_const (η ^ 2)
      simpa using this
    have h := (hd.clog_real (ofReal_sq_sub_sq_mem_slitPlane hη t)).const_mul η
    convert h using 1
    rw [Real.rpow_one, abs_of_nonneg ht.1]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ((|t| ^ (1 : ℝ) : ℝ) : ℂ) * (2 * η / ((t : ℂ) ^ 2 - η ^ 2))) volume 0 r :=
    (intervalIntegrable_ofReal_abs_rpow (by norm_num) 0 r).mul_continuousOn
      (continuous_two_mul_div_sq_sub_sq hη).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hinv : Complex.log (1 / η) = -Complex.log η := by
    rw [one_div, Complex.log_inv _ (arg_mem_Ioo_of_mem_upperHalfPlane hη).2.ne]
  simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
  rw [log_neg_sq_of_mem_upperHalfPlane hη, hinv]
  ring

/-- `J_1(η) = 2η log(1/η) + O(|η|)` as `η → 0` in `ℍ`. -/
theorem localJOne {r : ℝ} (hr : 0 < r) : LocalJOneStatement r := by
  have hcont : ContinuousAt (fun η : ℂ ↦ Complex.log ((r : ℂ) ^ 2 - η ^ 2) + Real.pi * I) 0 := by
    refine ContinuousAt.add (ContinuousAt.clog ?_ ?_) continuousAt_const
    · exact (continuousAt_const.sub (continuousAt_id.pow 2))
    · rw [mem_slitPlane_iff]
      left
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      rw [← ofReal_pow, ofReal_re]
      positivity
  have hO : (fun η : ℂ ↦ η * (Complex.log ((r : ℂ) ^ 2 - η ^ 2) + Real.pi * I))
      =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
    have h1 := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))).isBigO_one ℂ
    simpa using (isBigO_refl (fun η : ℂ ↦ η) (𝓝[upperHalfPlane] 0)).mul h1
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [localJ_one_eq hr.le hη]
  ring

/-! ### The homogeneous model `K_q(η) = 2η ∫₀^∞ t^q/(t² - η²) dt` -/

/-- `t ↦ t^q/(1 + t²)` is integrable on `(0, ∞)` for `-1 < q < 1`. -/
theorem integrableOn_rpow_div_one_add_sq {q : ℝ} (hq : -1 < q) (hq1 : q < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ q / (1 + t ^ 2)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ ↦ t ^ q) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hq)
    refine Integrable.mono' h1
      (by fun_prop : Measurable fun t : ℝ ↦ t ^ q / (1 + t ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith)
  · have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (q - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' h2
      (by fun_prop : Measurable fun t : ℝ ↦ t ^ q / (1 + t ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_sub ht0, Real.rpow_two]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- A uniform lower bound for `|t² - η²|`: if `0 < b ≤ Im η` and `‖η‖ ≤ M`, then
`|t² - η²| ≥ c (1 + t²)` with `c = min (1/2) (b²/(2M² + 2))`. -/
theorem norm_sq_sub_sq_ge {η : ℂ} {b M : ℝ} (hb : 0 < b) (hηb : b ≤ η.im) (hηM : ‖η‖ ≤ M)
    (t : ℝ) : min (1 / 2) (b ^ 2 / (2 * M ^ 2 + 2)) * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ := by
  have h1 : b ^ 2 ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ := by
    rw [sq_sub_sq, norm_mul, sq]
    have e1 : b ≤ ‖(t : ℂ) + η‖ := by
      have := abs_im_le_norm ((t : ℂ) + η)
      simp only [add_im, ofReal_im, zero_add] at this
      exact hηb.trans ((le_abs_self _).trans this)
    have e2 : b ≤ ‖(t : ℂ) - η‖ := hηb.trans (im_le_norm_ofReal_sub t η)
    exact mul_le_mul e1 e2 hb.le (norm_nonneg _)
  have h2 : t ^ 2 - M ^ 2 ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ := by
    have := norm_sub_norm_le ((t : ℂ) ^ 2) (η ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    have hM : ‖η‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hηM 2
    linarith
  rcases le_total (t ^ 2) (2 * M ^ 2 + 1) with ht | ht
  · calc min (1 / 2) (b ^ 2 / (2 * M ^ 2 + 2)) * (1 + t ^ 2)
        ≤ b ^ 2 / (2 * M ^ 2 + 2) * (1 + t ^ 2) := by
          gcongr
          exact min_le_right _ _
      _ ≤ b ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := h1
  · calc min (1 / 2) (b ^ 2 / (2 * M ^ 2 + 2)) * (1 + t ^ 2) ≤ 1 / 2 * (1 + t ^ 2) := by
          gcongr
          exact min_le_left _ _
      _ ≤ t ^ 2 - M ^ 2 := by linarith
      _ ≤ _ := h2

/-- The constant of `norm_sq_sub_sq_ge` is positive. -/
theorem sq_sub_sq_const_pos {b M : ℝ} (hb : 0 < b) : 0 < min (1 / 2) (b ^ 2 / (2 * M ^ 2 + 2)) :=
  lt_min (by norm_num) (by positivity)

/-- The integral `∫₀^∞ t^q/(t² - η²) dt` behind the homogeneous model `K_q(η)`. -/
def modelKIntegral (q : ℝ) (η : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)

/-- Pointwise bound for the integrand of `modelKIntegral`. -/
theorem norm_modelK_integrand_le {q : ℝ} {η : ℂ} {b M : ℝ} (hb : 0 < b) (hηb : b ≤ η.im)
    (hηM : ‖η‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)‖ ≤
      (min (1 / 2) (b ^ 2 / (2 * M ^ 2 + 2)))⁻¹ * (t ^ q / (1 + t ^ 2)) := by
  have hlow := norm_sq_sub_sq_ge hb hηb hηM t
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [inv_mul_eq_div, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The integrand of `modelKIntegral` is integrable for `η ∈ ℍ` and `-1 < q < 1`. -/
theorem integrableOn_modelK_integrand {q : ℝ} (hq : -1 < q) (hq1 : q < 1) {η : ℂ}
    (hη : η ∈ upperHalfPlane) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)) (Ioi 0) := by
  have hb : 0 < η.im := hη
  refine Integrable.mono' ((integrableOn_rpow_div_one_add_sq hq hq1).const_mul
      (min (1 / 2) (η.im ^ 2 / (2 * ‖η‖ ^ 2 + 2)))⁻¹)
    (by fun_prop : Measurable fun t : ℝ ↦
      ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_modelK_integrand_le hb le_rfl le_rfl ht

/-- `modelKIntegral q` is complex differentiable on `ℍ` (differentiation under the integral
sign). -/
theorem differentiableOn_modelKIntegral {q : ℝ} (hq : -1 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (modelKIntegral q) upperHalfPlane := by
  intro η₀ hη₀
  have hb0 : 0 < η₀.im := hη₀
  set δ : ℝ := η₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set M : ℝ := ‖η₀‖ + δ
  set c : ℝ := min (1 / 2) (δ ^ 2 / (2 * M ^ 2 + 2))
  have hc : 0 < c := sq_sub_sq_const_pos hδ0
  have hball : ∀ η ∈ Metric.ball η₀ δ, δ ≤ η.im ∧ ‖η‖ ≤ M := by
    intro η hη
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have h1 := (abs_im_le_norm (η - η₀)).trans hη.le
    rw [sub_im, abs_le] at h1
    refine ⟨by linarith, ?_⟩
    have := norm_le_insert' η η₀
    linarith
  set F : ℂ → ℝ → ℂ := fun η t ↦ ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)
  set F' : ℂ → ℝ → ℂ := fun η t ↦ ((t ^ q : ℝ) : ℂ) * (2 * η) / ((t : ℂ) ^ 2 - η ^ 2) ^ 2
  have hderiv : ∀ t : ℝ, ∀ η ∈ upperHalfPlane, HasDerivAt (fun η ↦ F η t) (F' η t) η := by
    intro t η hη
    have hne := ofReal_sq_sub_sq_ne_zero hη t
    have h1 : HasDerivAt (fun x : ℂ ↦ (t : ℂ) ^ 2 - x ^ 2) (-(2 * η)) η := by
      simpa using (hasDerivAt_pow 2 η).const_sub ((t : ℂ) ^ 2)
    have h2 := (h1.inv hne).const_mul ((t ^ q : ℝ) : ℂ)
    convert h2 using 1
    · ext η'
      simp [F, div_eq_mul_inv]
    · simp only [F']
      field_simp
  have hsub : Metric.ball η₀ δ ⊆ upperHalfPlane := fun η hη ↦
    show 0 < η.im from lt_of_lt_of_le hδ0 (hball η hη).1
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (x₀ := η₀) (s := Metric.ball η₀ δ)
    (bound := fun t ↦ (2 * M * (c ^ 2)⁻¹) * (t ^ q / (1 + t ^ 2)))
    (Metric.ball_mem_nhds η₀ hδ0) (Eventually.of_forall fun η ↦ by fun_prop)
    (integrableOn_modelK_integrand hq hq1 hη₀) (by fun_prop) ?_
    ((integrableOn_rpow_div_one_add_sq hq hq1).const_mul _) ?_
  · exact hmain.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht η hη
    have ht0 : 0 < t := ht
    obtain ⟨hηb, hηM⟩ := hball η hη
    have hlow := norm_sq_sub_sq_ge hδ0 hηb hηM t
    simp only [F', norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ht0.le q), Complex.norm_ofNat]
    have h1 : c * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ := hlow
    have h2 : (c * (1 + t ^ 2)) ^ 2 ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : c ^ 2 * (1 + t ^ 2) ≤ (c * (1 + t ^ 2)) ^ 2 := by
      rw [mul_pow]
      gcongr
      nlinarith
    rw [div_le_iff₀ (pow_pos (norm_pos_iff.2 (ofReal_sq_sub_sq_ne_zero (hsub hη) t)) 2)]
    calc t ^ q * (2 * ‖η‖) ≤ t ^ q * (2 * M) := by gcongr
      _ = 2 * M * (c ^ 2)⁻¹ * (t ^ q / (1 + t ^ 2)) * (c ^ 2 * (1 + t ^ 2)) := by
          field_simp
      _ ≤ 2 * M * (c ^ 2)⁻¹ * (t ^ q / (1 + t ^ 2)) * ‖(t : ℂ) ^ 2 - η ^ 2‖ ^ 2 := by
          gcongr
          exact h3.trans h2
  · exact Eventually.of_forall fun t η hη ↦ hderiv t η (hsub hη)

/-- Points of `ℍ` are nonzero. -/
theorem ne_zero_of_mem_upperHalfPlane {η : ℂ} (hη : η ∈ upperHalfPlane) : η ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ (show (0 : ℂ).im > 0 from hη)

/-- `i ∈ ℍ`. -/
theorem I_mem_upperHalfPlane : I ∈ upperHalfPlane := show 0 < I.im by simp

/-- `(λη)^q = λ^q η^q` for `λ > 0` and `η ≠ 0` (principal branches). -/
theorem ofReal_mul_cpow_of_pos {l : ℝ} (hl : 0 < l) {η : ℂ} (hη : η ≠ 0) (q : ℝ) :
    ((l : ℂ) * η) ^ (q : ℂ) = ((l ^ q : ℝ) : ℂ) * η ^ (q : ℂ) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hl.ne') hη), cpow_def_of_ne_zero hη,
    log_ofReal_mul hl hη, add_mul, Complex.exp_add, Real.rpow_def_of_pos hl, ofReal_exp,
    ofReal_mul]

/-- `η^q ≠ 0` for `η ≠ 0`. -/
theorem cpow_ofReal_ne_zero {η : ℂ} (hη : η ≠ 0) (q : ℝ) : η ^ (q : ℂ) ≠ 0 :=
  fun h ↦ hη ((cpow_eq_zero_iff _ _).1 h).1

/-- Homogeneity: `∫₀^∞ t^q/(t² - (λη)²) dt = λ^{q-1} ∫₀^∞ t^q/(t² - η²) dt` for `λ > 0`. -/
theorem modelKIntegral_ofReal_mul {q l : ℝ} (hl : 0 < l) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    modelKIntegral q ((l : ℂ) * η) = ((l ^ (q - 1) : ℝ) : ℂ) * modelKIntegral q η := by
  unfold modelKIntegral
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - ((l : ℂ) * η) ^ 2)) 0 hl
  rw [mul_zero] at h
  have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have h2 : ∫ x in Ioi (0 : ℝ), (((l * x) ^ q : ℝ) : ℂ) /
      (((l * x : ℝ) : ℂ) ^ 2 - ((l : ℂ) * η) ^ 2) =
      ((l ^ (q - 2) : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have hne := ofReal_sq_sub_sq_ne_zero hη x
    have hl2 : l ^ q = l ^ (q - 2) * l ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hl]
      norm_num
    rw [Real.mul_rpow hl.le hx0.le, hl2]
    push_cast
    field_simp
  rw [h2, Complex.real_smul] at h
  have h3 : l ^ (q - 1) = l * l ^ (q - 2) := by
    rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hl.ne']
    ring
  rw [h3, ofReal_mul, mul_assoc, h]
  push_cast
  field_simp

/-- The ratio `K_q(η)/η^q = 2η ∫₀^∞ t^q/(t² - η²) dt / η^q`, constant on `ℍ`. -/
def modelRatio (q : ℝ) (η : ℂ) : ℂ := 2 * η * modelKIntegral q η / η ^ (q : ℂ)

/-- `modelRatio q` is invariant under positive dilations. -/
theorem modelRatio_ofReal_mul {q l : ℝ} (hl : 0 < l) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    modelRatio q ((l : ℂ) * η) = modelRatio q η := by
  have hη0 := ne_zero_of_mem_upperHalfPlane hη
  unfold modelRatio
  rw [modelKIntegral_ofReal_mul hl hη, ofReal_mul_cpow_of_pos hl hη0]
  have hlq : l ^ q = l * l ^ (q - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hl.ne', sub_add_cancel]
  rw [hlq]
  push_cast
  have h1 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have h2 : ((l ^ (q - 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hl _).ne'
  have h3 := cpow_ofReal_ne_zero hη0 q
  field_simp

/-- `modelRatio q` is complex differentiable on `ℍ`. -/
theorem differentiableOn_modelRatio {q : ℝ} (hq : -1 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (modelRatio q) upperHalfPlane := by
  refine DifferentiableOn.div ?_ ?_ fun η hη ↦
    cpow_ofReal_ne_zero (ne_zero_of_mem_upperHalfPlane hη) q
  · exact (differentiableOn_id.const_mul 2).mul (differentiableOn_modelKIntegral hq hq1)
  · intro η hη
    have hs : η ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (ne_of_gt (show 0 < η.im from hη)))
    exact (differentiableAt_id.cpow_const hs).differentiableWithinAt

/-- The derivative of `modelRatio q` vanishes on `ℍ` (Euler's relation for a function that is
constant on rays). -/
theorem deriv_modelRatio {q : ℝ} (hq : -1 < q) (hq1 : q < 1) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    deriv (modelRatio q) η = 0 := by
  have hη0 := ne_zero_of_mem_upperHalfPlane hη
  have hd : DifferentiableAt ℂ (modelRatio q) η :=
    (differentiableOn_modelRatio hq hq1 η hη).differentiableAt
      (isOpen_upperHalfPlane.mem_nhds hη)
  have hη' : HasDerivAt (modelRatio q) (deriv (modelRatio q) η) ((1 : ℂ) * η) := by
    rw [one_mul]
    exact hd.hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ w * η) η 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).mul_const η
  have h1 : HasDerivAt (fun w : ℂ ↦ modelRatio q (w * η)) (deriv (modelRatio q) η * η)
      ((1 : ℝ) : ℂ) := by
    rw [ofReal_one]
    exact hη'.comp (1 : ℂ) hlin
  have h2 := h1.comp_ofReal
  have h3 : HasDerivAt (fun y : ℝ ↦ modelRatio q ((y : ℂ) * η)) 0 1 := by
    apply (hasDerivAt_const (1 : ℝ) (modelRatio q η)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds one_pos] with y hy
    exact modelRatio_ofReal_mul hy hη
  exact (mul_eq_zero.1 (h2.unique h3)).resolve_right hη0

/-- At `η = i`: `2 ∫₀^∞ t^q/(t² + 1) dt = A`. -/
theorem two_mul_modelKIntegral_I {q : ℝ} (hq : -1 < q) (hq1 : q < 1) :
    2 * modelKIntegral q I = localConstantA q := by
  unfold modelKIntegral
  have h : ∫ t in Ioi (0 : ℝ), ((t ^ q : ℝ) : ℂ) / ((t : ℂ) ^ 2 - I ^ 2) =
      ((∫ t in Ioi (0 : ℝ), t ^ q / (1 + t ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [I_sq]
    push_cast
    ring_nf
  rw [h, ← localIntegralA hq hq1]
  push_cast
  ring

/-- The closed form of the homogeneous model: `K_q(η) = A i^{1-q} η^q` on `ℍ`, `-1 < q < 1`. -/
theorem modelK_eq {q : ℝ} (hq : -1 < q) (hq1 : q < 1) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    2 * η * modelKIntegral q η = localConstantA q * I ^ (1 - (q : ℂ)) * η ^ (q : ℂ) := by
  have hconst := isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane
    (differentiableOn_modelRatio hq hq1) (fun z hz ↦ deriv_modelRatio hq hq1 hz) hη
    I_mem_upperHalfPlane
  unfold modelRatio at hconst
  have hηq := cpow_ofReal_ne_zero (ne_zero_of_mem_upperHalfPlane hη) q
  have hIq := cpow_ofReal_ne_zero I_ne_zero q
  rw [div_eq_div_iff hηq hIq] at hconst
  rw [cpow_sub _ _ I_ne_zero, cpow_one, ← two_mul_modelKIntegral_I hq hq1]
  field_simp
  linear_combination (1 / 2 : ℂ) * hconst

/-- `J_q(η) = A i^{1-q} η^q + O(|η|)` as `η → 0` in `ℍ`, for `-1 < q < 1` and `r > 0`. -/
theorem localJSmall {p r : ℝ} (hp : -1 < p) (hp1 : p < 1) (hr : 0 < r) :
    LocalJSmallStatement p r := by
  set C : ℝ := ∫ t in Ioi r, (4 / 3 : ℝ) * t ^ (p - 2)
  have hCint : IntegrableOn (fun t : ℝ ↦ (4 / 3 : ℝ) * t ^ (p - 2)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr).const_mul _
  refine IsBigO.of_bound (2 * C) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (half_pos hr))] with η hη hball
  rw [Metric.mem_ball, dist_zero_right] at hball
  have hint := integrableOn_modelK_integrand hp hp1 hη
  have hfold : localJ p r η =
      2 * η * ∫ t in Ioc 0 r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2) := by
    rw [localJ_eq_fold hp hη, intervalIntegral.integral_of_le hr.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    simp only [abs_of_pos ht.1]
    ring
  have hsplit : modelKIntegral p η =
      (∫ t in Ioc 0 r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)) +
      ∫ t in Ioi r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2) := by
    unfold modelKIntegral
    rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hr.le))]
  have key : localJ p r η - localConstantA p * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ) =
      -(2 * η * ∫ t in Ioi r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)) := by
    rw [← modelK_eq hp hp1 hη, hfold, hsplit]
    ring
  have htail : ‖∫ t in Ioi r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)‖ ≤ C := by
    refine norm_integral_le_of_norm_le hCint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hr ht
    have hlow : 3 / 4 * t ^ 2 ≤ ‖(t : ℂ) ^ 2 - η ^ 2‖ := by
      have := norm_sub_norm_le ((t : ℂ) ^ 2) (η ^ 2)
      rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
      have h1 : ‖η‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hball.le 2
      have h2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le (le_of_lt ht) 2
      nlinarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.rpow_sub ht0, Real.rpow_two,
      div_le_iff₀ (norm_pos_iff.2 (ofReal_sq_sub_sq_ne_zero hη t))]
    calc t ^ p = 4 / 3 * (t ^ p / t ^ 2) * (3 / 4 * t ^ 2) := by field_simp
      _ ≤ 4 / 3 * (t ^ p / t ^ 2) * ‖(t : ℂ) ^ 2 - η ^ 2‖ := by gcongr
  rw [key, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖η‖ * ‖∫ t in Ioi r, ((t ^ p : ℝ) : ℂ) / ((t : ℂ) ^ 2 - η ^ 2)‖ ≤ 2 * ‖η‖ * C := by
        gcongr
    _ = 2 * C * ‖η‖ := by ring

/-! ### Integrability at a real zero of `φ` -/

/-- `|x - τ|^r` is integrable on `[τ - 1, τ + 1]` for `r > -1`. -/
theorem integrableOn_Icc_abs_sub_rpow_of_gt {r : ℝ} (hr : -1 < r) (τ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ |x - τ| ^ r) (Icc (τ - 1) (τ + 1)) := by
  have h := (intervalIntegrable_abs_rpow_of_neg_one_lt hr (-1) 1).comp_sub_right τ
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h
  convert h using 2 <;> ring

/-- At a real zero `τ` of `φ ∈ PW^p`, `|φ(x)| = |x - τ| |ψ(x)|` with `ψ = dslope φ τ`
continuous. -/
theorem norm_eq_abs_sub_mul_norm_dslope {φ : ℂ → ℂ} {τ : ℝ} (hτ : φ τ = 0) (x : ℝ) :
    ‖φ x‖ = |x - τ| * ‖dslope φ (τ : ℂ) x‖ := by
  have h := sub_smul_dslope φ (τ : ℂ) (x : ℂ)
  rw [hτ, sub_zero, smul_eq_mul] at h
  rw [← h, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs]

/-- `dslope φ τ` is continuous for `φ ∈ PW^p`. -/
theorem continuous_dslope_of_mem_PW {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) (τ : ℂ) :
    Continuous (dslope φ τ) :=
  (differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2
    hφ.1.1.differentiableOn)).continuous

/-- At a real zero `τ` of `φ ∈ PW^p`, `x ↦ x^n |φ(x)|^p / (x - τ)^n` is integrable whenever
`n < p + 1`: near `τ` it is `O(|x - τ|^{p - n})`, and away from `τ`, `|x/(x - τ)| ≤ 1 + |τ|`.
For `n = 1` this is the absolute convergence of (1.2); for `n = 2` (with `p > 1`) it is the
convergence of `C₃`. -/
theorem integrable_pow_mul_norm_rpow_div_sub_pow {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p)
    (hφ : φ ∈ PW p) {τ : ℝ} (hτ : φ τ = 0) {n : ℕ} (hn : (n : ℝ) < p + 1) :
    Integrable fun x : ℝ ↦ x ^ n * ‖φ x‖ ^ p / (x - τ) ^ n := by
  set w : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hw : Integrable w := hφ.2
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hwm : Measurable w := (continuous_norm_rpow_of_mem_PW hp.le hφ).measurable
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((continuous_dslope_of_mem_PW hφ τ).comp continuous_ofReal).continuousOn
      (s := Icc (τ - 1) (τ + 1)))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK τ ⟨by linarith, by linarith⟩)
  set g : ℝ → ℝ := fun x ↦ (1 + |τ|) ^ n * w x +
    (Icc (τ - 1) (τ + 1)).indicator (fun x ↦ (|τ| + 1) ^ n * (K ^ p * |x - τ| ^ (p - n))) x
  have hg : Integrable g :=
    (hw.const_mul _).add (IntegrableOn.integrable_indicator
      (((integrableOn_Icc_abs_sub_rpow_of_gt (by linarith) τ).const_mul (K ^ p)).const_mul _)
      measurableSet_Icc)
  have hmeas : Measurable fun x : ℝ ↦ x ^ n * w x / (x - τ) ^ n := by fun_prop
  refine hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  change ‖x ^ n * w x / (x - τ) ^ n‖ ≤ g x
  have hfirst : 0 ≤ (1 + |τ|) ^ n * w x := mul_nonneg (by positivity) (hw0 x)
  by_cases hx : x ∈ Icc (τ - 1) (τ + 1)
  · simp only [g, Set.indicator_of_mem hx]
    have hsecond : 0 ≤ (|τ| + 1) ^ n * (K ^ p * |x - τ| ^ (p - n)) :=
      mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg (abs_nonneg _) _))
    by_cases hxt : x = τ
    · have hw' : w x = 0 := by
        simp only [w, hxt, hτ, norm_zero, Real.zero_rpow hp.ne']
      have h0 : ‖x ^ n * w x / (x - τ) ^ n‖ = 0 := by
        rw [hw', mul_zero, zero_div, norm_zero]
      rw [h0]
      exact add_nonneg hfirst hsecond
    have hpos : 0 < |x - τ| := abs_pos.2 (sub_ne_zero.2 hxt)
    have hxabs : |x| ≤ |τ| + 1 := by
      have h1 : |x - τ| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      calc |x| = |τ + (x - τ)| := by ring_nf
        _ ≤ |τ| + |x - τ| := abs_add_le _ _
        _ ≤ |τ| + 1 := by linarith
    have hdK : ‖dslope φ (τ : ℂ) x‖ ^ p ≤ K ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hK x hx) hp.le
    calc ‖x ^ n * w x / (x - τ) ^ n‖
        = |x| ^ n * (‖dslope φ (τ : ℂ) x‖ ^ p * |x - τ| ^ (p - n)) := by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw0 x), abs_pow, abs_pow]
          simp only [w, norm_eq_abs_sub_mul_norm_dslope hτ]
          rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Real.rpow_sub hpos,
            Real.rpow_natCast]
          field_simp
      _ ≤ (|τ| + 1) ^ n * (K ^ p * |x - τ| ^ (p - n)) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left hfirst
  · simp only [g, Set.indicator_of_notMem hx, add_zero]
    have hxt : 1 < |x - τ| := by
      by_contra hcon
      push Not at hcon
      exact hx ⟨by linarith [(abs_le.1 hcon).1], by linarith [(abs_le.1 hcon).2]⟩
    have hpos : 0 < |x - τ| := by linarith
    have hxabs : |x| ≤ (1 + |τ|) * |x - τ| := by
      calc |x| = |(x - τ) + τ| := by ring_nf
        _ ≤ |x - τ| + |τ| := abs_add_le _ _
        _ ≤ (1 + |τ|) * |x - τ| := by nlinarith [abs_nonneg τ]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hw0 x), abs_pow, abs_pow,
      div_le_iff₀ (pow_pos hpos n)]
    calc |x| ^ n * w x ≤ ((1 + |τ|) * |x - τ|) ^ n * w x := by gcongr
      _ = (1 + |τ|) ^ n * w x * |x - τ| ^ n := by
          rw [mul_pow]
          ring

/-! ### The vertical limit (3.9) -/

/-- (3.9) `eq:vert`: `G_p(τ + iy) → 0` as `y → 0⁺` at a real zero `τ`, by dominated convergence
and the orthogonality relation (1.2). -/
theorem verticalLimit {p : ℝ} {τ₀ : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hortho : OrthogonalityInput p φ) (hτ : φ τ₀ = 0) : VerticalLimitStatement p φ τ₀ := by
  have hPW := hφ.1.1
  set w : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ p
  have hint := integrable_pow_mul_norm_rpow_div_sub_pow (n := 1) hp hPW hτ (by norm_num; linarith)
  simp only [pow_one] at hint
  have hwc : Continuous fun x : ℝ ↦ ((w x : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_norm_rpow_of_mem_PW hp.le hPW)
  set f : ℝ → ℂ := fun x ↦ (x : ℂ) * ((w x : ℝ) : ℂ) / ((x : ℂ) - (τ₀ : ℂ))
  have hf0 : ∫ x, f x = 0 := by
    have h : ∀ x : ℝ, f x = ((x * w x / (x - τ₀) : ℝ) : ℂ) := fun x ↦ by
      simp only [f]
      push_cast
      ring
    simp_rw [h]
    rw [integral_complex_ofReal, hortho τ₀ hτ, ofReal_zero]
  have hmem : ∀ y : ℝ, 0 < y → (τ₀ : ℂ) + y * I ∈ upperHalfPlane := fun y hy ↦
    show 0 < ((τ₀ : ℂ) + y * I).im by simpa using hy
  have hlim : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, (x : ℂ) * ((w x : ℝ) : ℂ) /
      ((x : ℂ) - ((τ₀ : ℂ) + y * I))) (𝓝[>] 0) (𝓝 (∫ x, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖x * w x / (x - τ₀)‖)
      ?_ ?_ hint.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((continuous_ofReal.mul hwc).div (continuous_ofReal.sub continuous_const)
        (ofReal_sub_ne_zero (hmem y hy))).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ ?_
      by_cases hxt : x = τ₀
      · subst hxt
        simp [w, hτ, Real.zero_rpow hp.ne']
      have hpos : 0 < |x - τ₀| := abs_pos.2 (sub_ne_zero.2 hxt)
      have hle : |x - τ₀| ≤ ‖(x : ℂ) - ((τ₀ : ℂ) + y * I)‖ := by
        have := abs_re_le_norm ((x : ℂ) - ((τ₀ : ℂ) + y * I))
        simpa using this
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul]
      exact div_le_div_of_nonneg_left (by positivity) hpos hle
    · filter_upwards [Measure.ae_ne volume τ₀] with x hx
      have hne : (x : ℂ) - (τ₀ : ℂ) ≠ 0 := by
        rw [← ofReal_sub]
        exact ofReal_ne_zero.2 (sub_ne_zero.2 hx)
      have hc : Continuous fun y : ℝ ↦ (x : ℂ) - ((τ₀ : ℂ) + y * I) := by fun_prop
      have hden : Tendsto (fun y : ℝ ↦ (x : ℂ) - ((τ₀ : ℂ) + y * I)) (𝓝 0)
          (𝓝 ((x : ℂ) - τ₀)) := by
        simpa using hc.tendsto 0
      exact ((tendsto_const_nhds (x := (x : ℂ) * ((w x : ℝ) : ℂ))).div hden hne).mono_left
        nhdsWithin_le_nhds
  have hτI : Tendsto (fun y : ℝ ↦ (τ₀ : ℂ) + y * I) (𝓝[>] 0) (𝓝 (τ₀ : ℂ)) := by
    have hc : Continuous fun y : ℝ ↦ (τ₀ : ℂ) + y * I := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := hτI.mul hlim
  rw [hf0, mul_zero] at h
  unfold VerticalLimitStatement cauchyG
  exact h

/-! ### Positivity of `C₃` -/

/-- `C₃ = ∫ t² |φ(t)|^p / (t - τ)² dt > 0` (and the integral converges) at a real zero `τ`,
`p > 1`. -/
theorem localConstLarge_pos {p : ℝ} {τ₀ : ℝ} {φ : ℂ → ℂ} (hp : 1 < p) (hφ : IsExtremal p φ)
    (hτ : φ τ₀ = 0) : LocalConstLargePosStatement p φ τ₀ := by
  have hPW := hφ.1.1
  have hint := integrable_pow_mul_norm_rpow_div_sub_pow (n := 2) (by linarith) hPW hτ
    (by norm_num; linarith)
  set F : ℝ → ℝ := fun t ↦ t ^ 2 * ‖φ t‖ ^ p / (t - τ₀) ^ 2
  have hF0 : 0 ≤ F := fun t ↦ by positivity
  unfold LocalConstLargePosStatement localConstLarge
  refine (integral_pos_iff_support_of_nonneg hF0 hint).2 ?_
  have hτ0 : τ₀ ≠ 0 := by
    rintro rfl
    have h1 := hφ.1.2
    rw [ofReal_zero] at hτ
    rw [hτ] at h1
    exact zero_ne_one h1
  have hcont := continuous_comp_ofReal_of_mem_PW hPW
  set U : Set ℝ := {t | t ≠ 0} ∩ {t | t ≠ τ₀} ∩ {t | φ t ≠ 0}
  have hU : IsOpen U :=
    ((isOpen_ne).inter isOpen_ne).inter (isOpen_ne_fun hcont continuous_const)
  have hUsub : U ⊆ Function.support F := by
    rintro t ⟨⟨ht0, htτ⟩, htφ⟩
    have h1 : 0 < ‖φ t‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 htφ) p
    have h2 : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 ht0).symm
    have h3 : 0 < (t - τ₀) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 htτ)).symm
    exact (div_pos (mul_pos h2 h1) h3).ne'
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ (t : ℂ) ≠ 0 ∧ t ≠ τ₀ :=
    (hcont.continuousAt.eventually_ne (by simp [hφ.1.2])).and (eventually_ne_nhds hτ0.symm)
  obtain ⟨t, ⟨htφ, htτ⟩, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  exact (hU.measure_pos volume ⟨t, ⟨⟨ht0, htτ⟩, htφ⟩⟩).trans_le (measure_mono hUsub)

/-! ### The regular part of a Cauchy integral with density `|t|^q f(t)` -/

/-- The regular part `R(η) = ∫_{-r}^r |t|^q · dslope f t η dt`; for `η ∈ ℍ` it is
`∫_{-r}^r |t|^q (f(t) - f(η))/(t - η) dt`. -/
def regularPart (q r : ℝ) (f : ℂ → ℂ) (η : ℂ) : ℂ :=
  ∫ t in (-r)..r, ((|t| ^ q : ℝ) : ℂ) * dslope f t η

/-- `dslope f t z` is bounded by a bound of `‖f'‖` on a closed ball containing `t` and `z`. -/
theorem norm_dslope_le_of_closedBall {f : ℂ → ℂ} {ρ ρ' M : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hρ' : ρ' < ρ)
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ', ‖deriv f z‖ ≤ M) {t z : ℂ}
    (ht : t ∈ Metric.closedBall (0 : ℂ) ρ') (hz : z ∈ Metric.closedBall (0 : ℂ) ρ') :
    ‖dslope f t z‖ ≤ M := by
  have hdiff : ∀ x ∈ Metric.closedBall (0 : ℂ) ρ', DifferentiableAt ℂ f x := fun x hx ↦
    hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hρ' hx))
  by_cases hzt : z = t
  · subst hzt
    rw [dslope_same]
    exact hM z hz
  · rw [dslope_of_ne _ hzt, slope_def_field, norm_div]
    have hpos : 0 < ‖z - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hzt)
    rw [div_le_iff₀ hpos]
    exact (convex_closedBall 0 ρ').norm_image_sub_le_of_norm_deriv_le hdiff hM ht hz

/-- Cauchy estimate for the derivative of `dslope f t`. -/
theorem norm_deriv_dslope_le {f : ℂ → ℂ} {ρ ρ' M : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) (hρ' : ρ' < ρ) (hρ'0 : 0 < ρ')
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ', ‖deriv f z‖ ≤ M) {t η : ℂ}
    (ht : t ∈ Metric.closedBall (0 : ℂ) ρ') (hη : η ∈ Metric.ball (0 : ℂ) (ρ' / 2)) :
    ‖deriv (dslope f t) η‖ ≤ M / (ρ' / 2) := by
  have hd : DifferentiableOn ℂ (dslope f t) (Metric.ball 0 ρ) :=
    (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball hρ' ht))).2 hf
  have hsub : Metric.closedBall η (ρ' / 2) ⊆ Metric.closedBall 0 ρ' := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right] at hη
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - η) + η‖ := by ring_nf
      _ ≤ ‖z - η‖ + ‖η‖ := norm_add_le _ _
      _ ≤ ρ' := by linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball η (by positivity : ρ' / 2 ≠ 0)]
    exact hd.mono (hsub.trans (Metric.closedBall_subset_ball hρ'))
  · intro z hz
    exact norm_dslope_le_of_closedBall hf hρ' hM ht (hsub (Metric.sphere_subset_closedBall hz))

/-- Off the diagonal, `dslope f t` has the derivative given by the quotient rule. -/
theorem hasDerivAt_dslope_of_ne {f : ℂ → ℂ} {t η : ℂ} (hf : DifferentiableAt ℂ f η)
    (hne : η ≠ t) :
    HasDerivAt (dslope f t) ((deriv f η * (η - t) - (f η - f t)) / (η - t) ^ 2) η := by
  have hev : dslope f t =ᶠ[𝓝 η] fun z ↦ (f z - f t) / (z - t) := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    rw [dslope_of_ne _ hz, slope_def_field]
  have h := (hf.hasDerivAt.sub_const (f t)).div ((hasDerivAt_id η).sub_const t)
    (sub_ne_zero.2 hne)
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp

/-- For `η ∈ ℍ` and real `t`, `η ≠ t`. -/
theorem ne_ofReal_of_mem_upperHalfPlane {η : ℂ} (hη : η ∈ upperHalfPlane) (t : ℝ) :
    η ≠ (t : ℂ) := fun h ↦ ofReal_sub_ne_zero hη t (by rw [h, sub_self])

/-- For `η ∈ ℍ`, `t ↦ dslope f t η` is continuous on `[-r, r]` when `f` is continuous on a ball
of radius `ρ > r`. -/
theorem continuousOn_dslope_ofReal {f : ℂ → ℂ} {ρ r : ℝ}
    (hf : ContinuousOn f (Metric.ball 0 ρ)) (hr : r < ρ) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    ContinuousOn (fun t : ℝ ↦ dslope f t η) (Icc (-r) r) := by
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Icc (-r) r) (Metric.ball 0 ρ) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt (abs_le.2 ht) hr
  have hc : ContinuousOn (fun t : ℝ ↦ (f η - f t) / (η - t)) (Icc (-r) r) :=
    (continuousOn_const.sub (hf.comp continuous_ofReal.continuousOn hmaps)).div
      (continuousOn_const.sub continuous_ofReal.continuousOn)
      fun t _ ↦ sub_ne_zero.2 (ne_ofReal_of_mem_upperHalfPlane hη t)
  refine hc.congr fun t _ ↦ ?_
  simp only
  rw [dslope_of_ne _ (ne_ofReal_of_mem_upperHalfPlane hη t), slope_def_field]

/-- Real points of `[-r, r]` lie in the closed ball of radius `ρ' ≥ r`. -/
theorem ofReal_mem_closedBall_of_mem_Ioc {r ρ' t : ℝ} (hr : r ≤ ρ') (ht : t ∈ Ioc (-r) r) :
    (t : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ' := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs]
  exact (abs_le.2 ⟨ht.1.le, ht.2⟩).trans hr

/-- Holomorphy of the regular part on `ℍ ∩ B(0, ρ'/2)`, with a derivative bound uniform in `η`.
Here `f` is holomorphic on `B(0, ρ)`, `r ≤ ρ' < ρ` and `‖f'‖ ≤ M` on `B̄(0, ρ')`. -/
theorem hasDerivAt_regularPart {q r ρ ρ' M : ℝ} {f : ℂ → ℂ} (hq : -1 < q) (hr : 0 < r)
    (hrρ' : r ≤ ρ') (hρ' : ρ' < ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ', ‖deriv f z‖ ≤ M) {η₀ : ℂ}
    (hη₀ : η₀ ∈ upperHalfPlane) (hη₀' : η₀ ∈ Metric.ball (0 : ℂ) (ρ' / 2)) :
    ∃ D : ℂ, HasDerivAt (regularPart q r f) D η₀ ∧
      ‖D‖ ≤ M / (ρ' / 2) * ∫ t in (-r)..r, |t| ^ q := by
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le hr hrρ'
  have hb0 : 0 < η₀.im := hη₀
  rw [Metric.mem_ball, dist_zero_right] at hη₀'
  set ε : ℝ := min η₀.im (ρ' / 2 - ‖η₀‖)
  have hε : 0 < ε := lt_min hb0 (by linarith)
  have hball : ∀ η ∈ Metric.ball η₀ ε, η ∈ upperHalfPlane ∧ η ∈ Metric.ball (0 : ℂ) (ρ' / 2) := by
    intro η hη
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have h1 := (abs_im_le_norm (η - η₀)).trans_lt hη
    rw [sub_im, abs_lt] at h1
    have hε1 : ε ≤ η₀.im := min_le_left _ _
    have hε2 : ε ≤ ρ' / 2 - ‖η₀‖ := min_le_right _ _
    refine ⟨show 0 < η.im by linarith [h1.1], ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖η‖ = ‖(η - η₀) + η₀‖ := by ring_nf
      _ ≤ ‖η - η₀‖ + ‖η₀‖ := norm_add_le _ _
      _ < ρ' / 2 := by linarith
  have hfc : ContinuousOn f (Metric.ball 0 ρ) := hf.continuousOn
  have hdf : DifferentiableAt ℂ f η₀ := hf.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  set μ : Measure ℝ := volume.restrict (Ioc (-r) r)
  have hIoc : ∀ g : ℝ → ℂ, ∫ t in (-r)..r, g t = ∫ t, g t ∂μ := fun g ↦
    intervalIntegral.integral_of_le (by linarith)
  have hpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ)) μ :=
    (by fun_prop : Measurable fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ)).aestronglyMeasurable
  have hpow_int : Integrable (fun t : ℝ ↦ |t| ^ q) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      (intervalIntegrable_abs_rpow_of_neg_one_lt hq (-r) r)
  have hmeasF : ∀ η ∈ upperHalfPlane,
      AEStronglyMeasurable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) * dslope f t η) μ := fun η hη ↦
    hpow_meas.mul (((continuousOn_dslope_ofReal hfc (lt_of_le_of_lt hrρ' hρ') hη).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  have hderiv_eq : ∀ t : ℝ, deriv (dslope f t) η₀ =
      (deriv f η₀ * (η₀ - t) - (f η₀ - f t)) / (η₀ - t) ^ 2 := fun t ↦
    (hasDerivAt_dslope_of_ne hdf (ne_ofReal_of_mem_upperHalfPlane hη₀ t)).deriv
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) * deriv (dslope f t) η₀) μ := by
    refine hpow_meas.mul ?_
    simp_rw [hderiv_eq]
    have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ)) (Ioc (-r) r) (Metric.ball 0 ρ) := fun t ht ↦
      Metric.closedBall_subset_ball hρ' (ofReal_mem_closedBall_of_mem_Ioc hrρ' ht)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.div ?_ ?_ fun t _ ↦
      pow_ne_zero 2 (sub_ne_zero.2 (ne_ofReal_of_mem_upperHalfPlane hη₀ t))
    · exact (continuousOn_const.mul (continuousOn_const.sub continuous_ofReal.continuousOn)).sub
        (continuousOn_const.sub (hfc.comp continuous_ofReal.continuousOn hmaps))
    · exact (continuousOn_const.sub continuous_ofReal.continuousOn).pow 2
  have hint : Integrable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) * dslope f t η₀) μ := by
    refine Integrable.mono' (hpow_int.mul_const M) (hmeasF η₀ hη₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left
      (norm_dslope_le_of_closedBall hf hρ' hM (ofReal_mem_closedBall_of_mem_Ioc hrρ' ht)
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound : ∀ᵐ t ∂μ, ∀ η ∈ Metric.ball η₀ ε,
      ‖((|t| ^ q : ℝ) : ℂ) * deriv (dslope f t) η‖ ≤ |t| ^ q * (M / (ρ' / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht η hη
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left (norm_deriv_dslope_le hf hρ' hρ'0 hM
      (ofReal_mem_closedBall_of_mem_Ioc hrρ' ht) (hball η hη).2)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun η t ↦ ((|t| ^ q : ℝ) : ℂ) * dslope f t η)
    (F' := fun η t ↦ ((|t| ^ q : ℝ) : ℂ) * deriv (dslope f t) η) (x₀ := η₀)
    (s := Metric.ball η₀ ε) (bound := fun t ↦ |t| ^ q * (M / (ρ' / 2)))
    (Metric.ball_mem_nhds η₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds η₀ hε) fun η hη ↦ hmeasF η (hball η hη).1)
    hint hmeasF' hbound (hpow_int.mul_const _) ?_
  · refine ⟨∫ t, ((|t| ^ q : ℝ) : ℂ) * deriv (dslope f t) η₀ ∂μ, ?_, ?_⟩
    · have heq : regularPart q r f = fun η ↦ ∫ t, ((|t| ^ q : ℝ) : ℂ) * dslope f t η ∂μ :=
        funext fun η ↦ hIoc _
      rw [heq]
      exact hmain.2
    · calc ‖∫ t, ((|t| ^ q : ℝ) : ℂ) * deriv (dslope f t) η₀ ∂μ‖
          ≤ ∫ t, |t| ^ q * (M / (ρ' / 2)) ∂μ :=
            norm_integral_le_of_norm_le (hpow_int.mul_const _)
              (hbound.mono fun t ht ↦ ht η₀ (Metric.mem_ball_self hε))
        _ = M / (ρ' / 2) * ∫ t in (-r)..r, |t| ^ q := by
            rw [integral_mul_const, intervalIntegral.integral_of_le (by linarith)]
            ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht η hη
    have hd : DifferentiableOn ℂ (dslope f t) (Metric.ball 0 ρ) :=
      (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball hρ' (ofReal_mem_closedBall_of_mem_Ioc hrρ' ht)))).2 hf
    have hηρ : η ∈ Metric.ball (0 : ℂ) ρ :=
      Metric.ball_subset_ball (by linarith) (hball η hη).2
    exact ((hd.differentiableAt (Metric.isOpen_ball.mem_nhds hηρ)).hasDerivAt).const_mul _

/-- The regular part is Lipschitz on `ℍ ∩ B(0, ρ'/2)`. -/
theorem norm_regularPart_sub_le {q r ρ ρ' M : ℝ} {f : ℂ → ℂ} (hq : -1 < q) (hr : 0 < r)
    (hrρ' : r ≤ ρ') (hρ' : ρ' < ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ', ‖deriv f z‖ ≤ M) {η η' : ℂ}
    (hη : η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (ρ' / 2))
    (hη' : η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (ρ' / 2)) :
    ‖regularPart q r f η' - regularPart q r f η‖ ≤
      (M / (ρ' / 2) * ∫ t in (-r)..r, |t| ^ q) * ‖η' - η‖ := by
  refine (convex_upperHalfPlane.inter (convex_ball 0 _)).norm_image_sub_le_of_norm_deriv_le
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) hη hη'
  · obtain ⟨D, hD, -⟩ := hasDerivAt_regularPart hq hr hrρ' hρ' hf hM hz.1 hz.2
    exact hD.differentiableAt
  · obtain ⟨D, hD, hDb⟩ := hasDerivAt_regularPart hq hr hrρ' hρ' hf hM hz.1 hz.2
    rw [hD.deriv]
    exact hDb

/-- For `η ∈ ℍ`: `∫_{-r}^r |t|^q f(t)/(t - η) dt = f(η) J_q(η) + R(η)`. -/
theorem integral_abs_rpow_mul_div_sub_eq {q r ρ : ℝ} {f : ℂ → ℂ} (hq : -1 < q) (hr : 0 < r)
    (hrρ : r < ρ) (hf : ContinuousOn f (Metric.ball 0 ρ)) {η : ℂ} (hη : η ∈ upperHalfPlane) :
    ∫ t in (-r)..r, ((|t| ^ q : ℝ) : ℂ) * f t / ((t : ℂ) - η) =
      f η * localJ q r η + regularPart q r f η := by
  have hI := intervalIntegrable_ofReal_abs_rpow hq (-r) r
  have h1 : IntervalIntegrable (fun t : ℝ ↦ f η * (((|t| ^ q : ℝ) : ℂ) / ((t : ℂ) - η)))
      volume (-r) r := by
    have := hI.mul_continuousOn (continuous_inv_ofReal_sub hη).continuousOn
    simpa [div_eq_mul_inv] using this.const_mul (f η)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ ((|t| ^ q : ℝ) : ℂ) * dslope f t η) volume (-r) r := by
    refine hI.mul_continuousOn ?_
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_dslope_ofReal hf hrρ hη
  unfold localJ regularPart
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hne := ofReal_sub_ne_zero hη t
  have hne' : η ≠ t := ne_ofReal_of_mem_upperHalfPlane hη t
  have hne'' : η - t ≠ 0 := sub_ne_zero.2 hne'
  rw [dslope_of_ne _ hne', slope_def_field]
  field_simp
  ring

/-- If `H` is `L`-Lipschitz on `ℍ ∩ B(0, δ)` and `H(iy) → H₀` as `y → 0⁺`, then
`‖H(η) - H₀‖ ≤ L ‖η‖` on `ℍ ∩ B(0, δ)`. -/
theorem norm_sub_le_of_lipschitz_of_tendsto {H : ℂ → ℂ} {L δ : ℝ} {H₀ : ℂ}
    (hL : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
      ∀ η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η' - H η‖ ≤ L * ‖η' - η‖)
    (hlim : Tendsto (fun y : ℝ ↦ H (y * I)) (𝓝[>] 0) (𝓝 H₀)) {η : ℂ}
    (hη : η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ) :
    ‖H η - H₀‖ ≤ L * ‖η‖ := by
  have hδ : 0 < δ := by
    have := hη.2
    rw [Metric.mem_ball, dist_zero_right] at this
    exact lt_of_le_of_lt (norm_nonneg _) this
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, ‖H η - H (y * I)‖ ≤ L * ‖η - y * I‖ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
    have hyI : (y : ℂ) * I ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ := by
      refine ⟨ofReal_mul_I_mem_upperHalfPlane hy.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_real, norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hy.1]
      exact hy.2
    exact hL _ hyI _ hη
  have h1 : Tendsto (fun y : ℝ ↦ ‖H η - H (y * I)‖) (𝓝[>] 0) (𝓝 ‖H η - H₀‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have h2 : Tendsto (fun y : ℝ ↦ L * ‖η - y * I‖) (𝓝[>] 0) (𝓝 (L * ‖η‖)) := by
    have hc : Continuous fun y : ℝ ↦ L * ‖η - y * I‖ := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2 hev

/-! ### The far part -/

/-- Off the window `Ioc (τ - r) (τ + r)`, `|x - τ| ≥ r`. -/
theorem le_abs_sub_of_notMem_Ioc {τ r x : ℝ} (hr : 0 ≤ r) (hx : x ∉ Ioc (τ - r) (τ + r)) :
    r ≤ |x - τ| := by
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-- For real `s` with `|s| ≥ r` and `‖η‖ ≤ r/2`, `‖s - η‖ ≥ |s|/2`. -/
theorem half_abs_le_norm_sub {r s : ℝ} (hs : r ≤ |s|) {η : ℂ} (hη : ‖η‖ ≤ r / 2) :
    |s| / 2 ≤ ‖(s : ℂ) - η‖ := by
  have := norm_sub_norm_le (s : ℂ) η
  rw [norm_real, Real.norm_eq_abs] at this
  linarith

/-- The far part `∫_{x ∉ (τ - r, τ + r]} F(x)/(x - (τ + η)) dx` is well defined for `‖η‖ ≤ r/2` when
`F(x)/(x - τ)` is integrable. -/
theorem integrableOn_farPart {F : ℝ → ℂ} {τ r : ℝ} (hr : 0 < r)
    (hFm : AEStronglyMeasurable F volume)
    (hF : IntegrableOn (fun x : ℝ ↦ F x / ((x : ℂ) - τ)) (Ioc (τ - r) (τ + r))ᶜ) {η : ℂ}
    (hη : ‖η‖ ≤ r / 2) :
    IntegrableOn (fun x : ℝ ↦ F x / ((x : ℂ) - ((τ : ℂ) + η))) (Ioc (τ - r) (τ + r))ᶜ := by
  refine Integrable.mono' (hF.norm.const_mul 2) ?_ ?_
  · exact (hFm.div₀ (by fun_prop : Measurable fun x : ℝ ↦
      (x : ℂ) - ((τ : ℂ) + η)).aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with x hx
    have hs := le_abs_sub_of_notMem_Ioc hr.le hx
    have hpos : 0 < |x - τ| := lt_of_lt_of_le hr hs
    have h1 := half_abs_le_norm_sub hs hη
    rw [ofReal_sub] at h1
    rw [norm_div, norm_div, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [sub_sub] at h1
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
    calc ‖F x‖ = 2 * (‖F x‖ / |x - τ|) * (|x - τ| / 2) := by field_simp
      _ ≤ 2 * (‖F x‖ / |x - τ|) * ‖(x : ℂ) - ((τ : ℂ) + η)‖ := by gcongr

/-- The far part is Lipschitz on `B̄(0, r/2)`. -/
theorem norm_farPart_sub_le {F : ℝ → ℂ} {τ r : ℝ} (hr : 0 < r)
    (hFm : AEStronglyMeasurable F volume)
    (hF : IntegrableOn (fun x : ℝ ↦ F x / ((x : ℂ) - τ)) (Ioc (τ - r) (τ + r))ᶜ) {η η' : ℂ}
    (hη : ‖η‖ ≤ r / 2) (hη' : ‖η'‖ ≤ r / 2) :
    ‖(∫ x in (Ioc (τ - r) (τ + r))ᶜ, F x / ((x : ℂ) - ((τ : ℂ) + η'))) -
        ∫ x in (Ioc (τ - r) (τ + r))ᶜ, F x / ((x : ℂ) - ((τ : ℂ) + η))‖ ≤
      (4 / r * ∫ x in (Ioc (τ - r) (τ + r))ᶜ, ‖F x / ((x : ℂ) - τ)‖) * ‖η' - η‖ := by
  rw [← integral_sub (integrableOn_farPart hr hFm hF hη') (integrableOn_farPart hr hFm hF hη)]
  rw [mul_comm, ← mul_assoc, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hF.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with x hx
  have hs := le_abs_sub_of_notMem_Ioc hr.le hx
  have hpos : 0 < |x - τ| := lt_of_lt_of_le hr hs
  have h1 := half_abs_le_norm_sub hs hη
  have h1' := half_abs_le_norm_sub hs hη'
  rw [ofReal_sub, sub_sub] at h1 h1'
  have hne : (x : ℂ) - ((τ : ℂ) + η) ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1)
  have hne' : (x : ℂ) - ((τ : ℂ) + η') ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1')
  have hxτ : (x : ℂ) - τ ≠ 0 := by
    rw [← ofReal_sub]
    exact ofReal_ne_zero.2 (abs_pos.1 hpos)
  have heq : F x / ((x : ℂ) - ((τ : ℂ) + η')) - F x / ((x : ℂ) - ((τ : ℂ) + η)) =
      F x / ((x : ℂ) - τ) * ((η' - η) * ((x : ℂ) - τ) /
        (((x : ℂ) - ((τ : ℂ) + η')) * ((x : ℂ) - ((τ : ℂ) + η)))) := by
    field_simp
    ring
  have hden : |x - τ| / 2 * (|x - τ| / 2) ≤
      ‖(x : ℂ) - ((τ : ℂ) + η')‖ * ‖(x : ℂ) - ((τ : ℂ) + η)‖ :=
    mul_le_mul h1' h1 (by positivity) (norm_nonneg _)
  have hkey : ‖(η' - η) * ((x : ℂ) - τ) /
      (((x : ℂ) - ((τ : ℂ) + η')) * ((x : ℂ) - ((τ : ℂ) + η)))‖ ≤ ‖η' - η‖ * 4 / r := by
    rw [norm_div, norm_mul, norm_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
    calc ‖η' - η‖ * |x - τ| = ‖η' - η‖ * 4 / |x - τ| * (|x - τ| / 2 * (|x - τ| / 2)) := by
          field_simp
          ring
      _ ≤ ‖η' - η‖ * 4 / r * (|x - τ| / 2 * (|x - τ| / 2)) := by
          gcongr
      _ ≤ _ := by gcongr
  rw [heq, norm_mul]
  calc ‖F x / ((x : ℂ) - τ)‖ * ‖(η' - η) * ((x : ℂ) - τ) /
        (((x : ℂ) - ((τ : ℂ) + η')) * ((x : ℂ) - ((τ : ℂ) + η)))‖
      ≤ ‖F x / ((x : ℂ) - τ)‖ * (‖η' - η‖ * 4 / r) := by gcongr
    _ = ‖η' - η‖ * (4 / r) * ‖F x / ((x : ℂ) - τ)‖ := by ring

/-! ### Limits of the model integrals -/

/-- `η → 0` in `𝓝[ℍ] 0`. -/
theorem tendsto_id_nhdsWithin_upperHalfPlane :
    Tendsto (fun η : ℂ ↦ η) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- `η^q → 0` as `η → 0` for `q > 0` (principal branch). -/
theorem tendsto_cpow_ofReal_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun η : ℂ ↦ η ^ (q : ℂ)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_cpow_real]
  have h := ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.comp
    (tendsto_norm_zero.mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))))
  rw [Real.zero_rpow hq.ne'] at h
  exact h

/-- `η log(1/η) → 0` as `η → 0` in `ℍ`. -/
theorem tendsto_mul_log_one_div_zero :
    Tendsto (fun η : ℂ ↦ η * Complex.log (1 / η)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : ∀ η : ℂ, ‖η * Complex.log (1 / η)‖ ≤ |‖η‖ * Real.log ‖η‖| + Real.pi * ‖η‖ := by
    intro η
    rw [norm_mul, one_div]
    have h1 := norm_le_abs_re_add_abs_im (Complex.log η⁻¹)
    simp only [log_re, log_im, norm_inv, Real.log_inv, abs_neg] at h1
    have h2 := abs_arg_le_pi η⁻¹
    calc ‖η‖ * ‖Complex.log η⁻¹‖ ≤ ‖η‖ * (|Real.log ‖η‖| + Real.pi) := by
          gcongr
          linarith
      _ = |‖η‖ * Real.log ‖η‖| + Real.pi * ‖η‖ := by
          rw [abs_mul, abs_norm]
          ring
  refine squeeze_zero (fun η ↦ norm_nonneg _) hb ?_
  have hn : Tendsto (fun η : ℂ ↦ ‖η‖) (𝓝[upperHalfPlane] 0) (𝓝 0) :=
    tendsto_norm_zero.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun η : ℂ ↦ |‖η‖ * Real.log ‖η‖|) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have := ((Real.continuous_mul_log.tendsto 0).comp hn).abs
    simpa using this
  simpa using h1.add (hn.const_mul Real.pi)

/-- `J_q(η) → 0` as `η → 0` in `ℍ`, for `0 < q < 1`. -/
theorem tendsto_localJ_small {q r : ℝ} (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    Tendsto (localJ q r) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have h1 := (localJSmall (by linarith) hq1 hr).trans_tendsto tendsto_id_nhdsWithin_upperHalfPlane
  have h2 := (tendsto_cpow_ofReal_zero hq).const_mul (localConstantA q * I ^ (1 - (q : ℂ)))
  simpa using h1.add h2

/-- `J_1(η) → 0` as `η → 0` in `ℍ`. -/
theorem tendsto_localJ_one {r : ℝ} (hr : 0 < r) :
    Tendsto (localJ 1 r) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  have h1 := (localJOne hr).trans_tendsto tendsto_id_nhdsWithin_upperHalfPlane
  have h2 := tendsto_mul_log_one_div_zero.const_mul 2
  simp only [mul_zero] at h2
  have h3 := h1.add h2
  simp only [add_zero] at h3
  refine h3.congr fun η ↦ ?_
  ring

/-- `η J_q(η) → 0` as `η → 0` in `ℍ`, for `-1 < q ≤ 2n + 1`. -/
theorem tendsto_mul_localJ_aux {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∀ q : ℝ, -1 < q → q ≤ 2 * n + 1 →
      Tendsto (fun η ↦ η * localJ q r η) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  induction n with
  | zero =>
    intro q hq hq1
    simp only [Nat.cast_zero, mul_zero, zero_add] at hq1
    rcases hq1.lt_or_eq with hq1 | rfl
    · have h1 := ((localJSmall hq hq1 hr).trans_tendsto
        tendsto_id_nhdsWithin_upperHalfPlane).mul tendsto_id_nhdsWithin_upperHalfPlane
      have h2 : Tendsto (fun η : ℂ ↦ η * η ^ (q : ℂ)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h := ((Real.continuousAt_rpow_const 0 (1 + q) (Or.inr (by linarith))).tendsto.comp
          (tendsto_norm_zero.mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))))
        rw [Real.zero_rpow (by linarith)] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η hη
        have hn : 0 < ‖η‖ := norm_pos_iff.2 (ne_zero_of_mem_upperHalfPlane hη)
        simp only [Function.comp, norm_mul, norm_cpow_real]
        rw [Real.rpow_add hn, Real.rpow_one]
      have h3 := h1.add (h2.const_mul (localConstantA q * I ^ (1 - (q : ℂ))))
      simp only [mul_zero, add_zero] at h3
      refine h3.congr fun η ↦ ?_
      ring
    · have h1 := ((localJOne hr).trans_tendsto
        tendsto_id_nhdsWithin_upperHalfPlane).mul tendsto_id_nhdsWithin_upperHalfPlane
      have h2 := (tendsto_mul_log_one_div_zero.mul tendsto_id_nhdsWithin_upperHalfPlane).const_mul 2
      have h3 := h1.add h2
      simp only [mul_zero, add_zero] at h3
      refine h3.congr fun η ↦ ?_
      ring
  | succ n ih =>
    intro q hq hqn
    by_cases hle : q ≤ 2 * n + 1
    · exact ih q hq hle
    push Not at hle
    have hq2 : -1 < q - 2 * ((1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      linarith
    have hdiv := localJDivision hr hq2
    have hih := ih (q - 2 * ((1 : ℕ) : ℝ)) hq2 (by push_cast at hqn ⊢; linarith)
    set c : ℕ → ℂ := fun j ↦ ∫ t in (-r)..r,
      ((|t| ^ (q - 2 * ((1 : ℕ) : ℝ)) : ℝ) : ℂ) * (t : ℂ) ^ (2 * 1 - 1 - j)
    have hP : Tendsto (fun η : ℂ ↦ η * ∑ j ∈ Finset.range (2 * 1), η ^ j * c j)
        (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have hc : Continuous fun η : ℂ ↦ η * ∑ j ∈ Finset.range (2 * 1), η ^ j * c j := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hQ : Tendsto (fun η : ℂ ↦ η ^ (2 * 1) * (η * localJ (q - 2 * ((1 : ℕ) : ℝ)) r η))
        (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have h0 : Tendsto (fun η : ℂ ↦ η ^ (2 * 1)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
        simpa using ((continuous_pow (2 * 1)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      simpa using h0.mul hih
    have h := hP.add hQ
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [hdiv η hη]
    simp only [c]
    ring

/-- `η J_q(η) → 0` as `η → 0` in `ℍ`, for every `q > -1`. -/
theorem tendsto_mul_localJ {q r : ℝ} (hq : -1 < q) (hr : 0 < r) :
    Tendsto (fun η ↦ η * localJ q r η) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge q
  exact tendsto_mul_localJ_aux hr n q hq (by linarith)

/-! ### The holomorphic local factor at a real zero -/

/-- For real `a`, `(a²)^{p/2} = |a|^p` (principal branch). -/
theorem ofReal_sq_cpow_half (a p : ℝ) :
    ((a : ℂ) ^ 2) ^ ((p : ℂ) / 2) = ((|a| ^ p : ℝ) : ℂ) := by
  have h1 : (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (p : ℂ) / 2 = ((p / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, ← ofReal_cpow (sq_nonneg a), ← sq_abs, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg a)]
  congr 2
  push_cast
  ring

/-- `dslope φ τ` is real on `ℝ` when `φ` is real on `ℝ` and `τ` is real. -/
theorem dslope_im_eq_zero {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) (hreal : ∀ x : ℝ, (φ x).im = 0)
    {τ : ℝ} (hτ : φ τ = 0) (x : ℝ) : (dslope φ (τ : ℂ) x).im = 0 := by
  have hne : ∀ y : ℝ, y ≠ τ → (dslope φ (τ : ℂ) y).im = 0 := by
    intro y hy
    have hy' : (y : ℂ) ≠ τ := fun h ↦ hy (ofReal_injective h)
    rw [dslope_of_ne _ hy', slope_def_field, hτ, sub_zero, ← ofReal_sub, div_ofReal_im,
      hreal y, zero_div]
  by_cases hx : x = τ
  · subst hx
    have hc : Continuous fun y : ℝ ↦ (dslope φ (x : ℂ) y).im :=
      continuous_im.comp ((continuous_dslope_of_mem_PW hφ x).comp continuous_ofReal)
    have h1 : Tendsto (fun y : ℝ ↦ (dslope φ (x : ℂ) y).im) (𝓝[≠] x)
        (𝓝 (dslope φ (x : ℂ) x).im) := hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y : ℝ ↦ (dslope φ (x : ℂ) y).im) (𝓝[≠] x) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hne y hy).symm)
    exact tendsto_nhds_unique h1 h2
  · exact hne x hx

/-- The holomorphic local factor at a real zero `τ` of `φ ∈ PW^p` (real on `ℝ`, `φ'(τ) ≠ 0`):
there is `c`, holomorphic near `0`, with `(τ + t)|φ(τ + t)|^p = |t|^p c(t)` for small real `t`
and `c(0) = τ |φ'(τ)|^p`. Explicitly `c(z) = (τ + z) (ψ(τ + z)²)^{p/2}`, `ψ = dslope φ τ`. -/
theorem exists_local_factor {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p)
    (hreal : ∀ x : ℝ, (φ x).im = 0) {τ : ℝ} (hτ : φ τ = 0) (hd : deriv φ τ ≠ 0) :
    ∃ ρ > 0, ∃ c : ℂ → ℂ, DifferentiableOn ℂ c (Metric.ball 0 ρ) ∧
      (∀ t : ℝ, |t| < ρ →
        ((τ + t : ℝ) : ℂ) * ((‖φ (τ + t : ℝ)‖ ^ p : ℝ) : ℂ) = ((|t| ^ p : ℝ) : ℂ) * c t) ∧
      c 0 = (τ : ℂ) * ((‖deriv φ τ‖ ^ p : ℝ) : ℂ) := by
  set ψ : ℂ → ℂ := dslope φ (τ : ℂ)
  have hψd : Differentiable ℂ ψ :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2
      hφ.1.1.differentiableOn)
  have hψreal : ∀ x : ℝ, ψ x = (((ψ x).re : ℝ) : ℂ) := fun x ↦
    Complex.ext (by simp) (by simp [ψ, dslope_im_eq_zero hφ hreal hτ x])
  have hψτ : ψ τ = deriv φ τ := dslope_same φ τ
  have hslit0 : ψ ((τ : ℂ) + 0) ^ 2 ∈ slitPlane := by
    rw [add_zero, hψreal τ, ← ofReal_pow, mem_slitPlane_iff, ofReal_re]
    left
    have : (ψ τ).re ≠ 0 := by
      intro h
      apply hd
      rw [← hψτ, hψreal τ, h, ofReal_zero]
    positivity
  have hcont : Continuous fun z : ℂ ↦ ψ ((τ : ℂ) + z) ^ 2 :=
    ((hψd.continuous).comp (continuous_const.add continuous_id)).pow 2
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hslit0))
  refine ⟨ρ, hρ, fun z ↦ ((τ : ℂ) + z) * (ψ ((τ : ℂ) + z) ^ 2) ^ ((p : ℂ) / 2), ?_, ?_, ?_⟩
  · intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiableAt_const (τ : ℂ)).add differentiableAt_id).mul ?_
    refine DifferentiableAt.cpow_const ?_ (hball hz)
    exact ((hψd _).comp z ((differentiableAt_const (τ : ℂ)).add differentiableAt_id)).pow 2
  · intro t _
    set a : ℝ := (ψ ((τ + t : ℝ) : ℂ)).re
    have ha : ψ ((τ + t : ℝ) : ℂ) = a := hψreal (τ + t)
    have hx : ‖φ ((τ + t : ℝ) : ℂ)‖ = |t| * |a| := by
      rw [norm_eq_abs_sub_mul_norm_dslope hτ (τ + t), add_sub_cancel_left]
      congr 1
      change ‖ψ ((τ + t : ℝ) : ℂ)‖ = |a|
      rw [ha, norm_real, Real.norm_eq_abs]
    beta_reduce
    rw [← ofReal_add, ha, ofReal_sq_cpow_half, hx, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    push_cast
    ring
  · set a : ℝ := (ψ (τ : ℂ)).re
    have ha : ψ (τ : ℂ) = a := hψreal τ
    beta_reduce
    rw [add_zero, ha, ofReal_sq_cpow_half, ← hψτ, ha, norm_real, Real.norm_eq_abs]

/-! ### The window decomposition -/

/-- Splitting a line integral into the window `(τ - r, τ + r]`, recentred at `τ`, and its
complement. -/
theorem integral_eq_window_add_compl {g : ℝ → ℂ} (hg : Integrable g) (τ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫ x, g x = (∫ t in (-r)..r, g (τ + t)) + ∫ x in (Ioc (τ - r) (τ + r))ᶜ, g x := by
  rw [← integral_add_compl measurableSet_Ioc hg, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_of_le (by linarith)]
  congr 3

/-- The window decomposition of a Cauchy integral whose density has the local form
`F(τ + t) = |t|^q f(t)` with `f` holomorphic: for `η ∈ ℍ`,
`∫ F(x)/(x - τ - η) dx = f(η) J_q(η) + H(η)` with `H` Lipschitz on `ℍ ∩ B(0, δ)`. -/
theorem window_decomposition {F : ℝ → ℂ} {f : ℂ → ℂ} {q r ρ τ : ℝ} (hq : -1 < q) (hr : 0 < r)
    (hrρ : r < ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ))
    (hFm : AEStronglyMeasurable F volume)
    (hFloc : ∀ t : ℝ, |t| ≤ r → F (τ + t) = ((|t| ^ q : ℝ) : ℂ) * f t)
    (hF1 : Integrable fun x : ℝ ↦ F x / ((x : ℂ) - τ))
    (hF2 : ∀ η ∈ upperHalfPlane, Integrable fun x : ℝ ↦ F x / ((x : ℂ) - ((τ : ℂ) + η))) :
    ∃ δ > 0, ∃ L : ℝ, ∃ H : ℂ → ℂ,
      (∀ η ∈ upperHalfPlane,
        ∫ x, F x / ((x : ℂ) - ((τ : ℂ) + η)) = f η * localJ q r η + H η) ∧
      ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
        ∀ η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η' - H η‖ ≤ L * ‖η' - η‖ := by
  set ρ' : ℝ := (r + ρ) / 2 with hρ'_def
  have hrρ' : r ≤ ρ' := by linarith
  have hρ' : ρ' < ρ := by linarith
  have hρ'0 : 0 < ρ' := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ').exists_bound_of_continuousOn
    (((hf.deriv Metric.isOpen_ball).continuousOn).mono (Metric.closedBall_subset_ball hρ'))
  set S : Set ℝ := Ioc (τ - r) (τ + r)
  set E : ℂ → ℂ := fun η ↦ ∫ x in Sᶜ, F x / ((x : ℂ) - ((τ : ℂ) + η))
  refine ⟨min (ρ' / 2) (r / 2), lt_min (by positivity) (by positivity),
    M / (ρ' / 2) * (∫ t in (-r)..r, |t| ^ q) + 4 / r * ∫ x in Sᶜ, ‖F x / ((x : ℂ) - τ)‖,
    fun η ↦ regularPart q r f η + E η, ?_, ?_⟩
  · intro η hη
    beta_reduce
    rw [integral_eq_window_add_compl (hF2 η hη) τ hr.le, ← add_assoc,
      ← integral_abs_rpow_mul_div_sub_eq hq hr hrρ hf.continuousOn hη]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    rw [hFloc t (abs_le.2 ht)]
    push_cast
    ring_nf
  · intro η hη η' hη'
    have hη1 : η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (ρ' / 2) :=
      ⟨hη.1, Metric.ball_subset_ball (min_le_left _ _) hη.2⟩
    have hη1' : η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) (ρ' / 2) :=
      ⟨hη'.1, Metric.ball_subset_ball (min_le_left _ _) hη'.2⟩
    have hn : ‖η‖ ≤ r / 2 := by
      have := hη.2
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith [min_le_right (ρ' / 2) (r / 2)]
    have hn' : ‖η'‖ ≤ r / 2 := by
      have := hη'.2
      rw [Metric.mem_ball, dist_zero_right] at this
      linarith [min_le_right (ρ' / 2) (r / 2)]
    have h1 := norm_regularPart_sub_le (q := q) hq hr hrρ' hρ' hf (fun z hz ↦ hM z hz) hη1 hη1'
    have h2 := norm_farPart_sub_le hr hFm hF1.integrableOn hn hn'
    calc ‖regularPart q r f η' + E η' - (regularPart q r f η + E η)‖
        = ‖(regularPart q r f η' - regularPart q r f η) + (E η' - E η)‖ := by ring_nf
      _ ≤ ‖regularPart q r f η' - regularPart q r f η‖ + ‖E η' - E η‖ := norm_add_le _ _
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add h1 h2

/-! ### Assembly of the expansions for `p ≤ 1` -/

/-- From the decomposition `G(η) = (τ + η)(c(η) J(η) + H(η))` with `H` Lipschitz, the vertical
limit `G(iy) → 0`, `c` continuous at `0` and `J → 0`: `‖H(η)‖ ≤ L ‖η‖`. -/
theorem norm_le_of_decomposition {G c J H : ℂ → ℂ} {τ : ℝ} (hτ0 : τ ≠ 0) {L δ : ℝ}
    (hdec : ∀ η ∈ upperHalfPlane, G η = ((τ : ℂ) + η) * (c η * J η + H η))
    (hLip : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
      ∀ η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η' - H η‖ ≤ L * ‖η' - η‖)
    (hG : Tendsto (fun y : ℝ ↦ G (y * I)) (𝓝[>] 0) (𝓝 0)) (hc : ContinuousAt c 0)
    (hJ : Tendsto J (𝓝[upperHalfPlane] 0) (𝓝 0)) :
    ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η‖ ≤ L * ‖η‖ := by
  have hI := tendsto_ofReal_mul_I_nhdsWithin
  have hτI : Tendsto (fun y : ℝ ↦ (τ : ℂ) + y * I) (𝓝[>] 0) (𝓝 (τ : ℂ)) := by
    have hc' : Continuous fun y : ℝ ↦ (τ : ℂ) + y * I := by fun_prop
    simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  have hτne : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ0
  have h1 := (hG.div hτI hτne).sub ((hc.tendsto.comp (hI.mono_right nhdsWithin_le_nhds)).mul
    (hJ.comp hI))
  simp only [zero_div, mul_zero, sub_zero] at h1
  have hlim : Tendsto (fun y : ℝ ↦ H (y * I)) (𝓝[>] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hmem := ofReal_mul_I_mem_upperHalfPlane (show 0 < y from hy)
    have hne : (τ : ℂ) + y * I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, zero_im] at this
      exact (ne_of_gt (show (0 : ℝ) < y from hy)) this
    change G ((y : ℂ) * I) / ((τ : ℂ) + y * I) - c (y * I) * J (y * I) = H (y * I)
    rw [hdec _ hmem]
    field_simp
    ring
  intro η hη
  simpa using norm_sub_le_of_lipschitz_of_tendsto hLip hlim hη

/-- Assembly of (3.6)–(3.7): if `G(η) = (τ + η)(c(η) J(η) + H(η))` on `ℍ` with `‖H(η)‖ ≤ L ‖η‖`
on `ℍ ∩ B(0, δ)`, `c` differentiable at `0`, `J → 0` and `J - Model = O(η)`, then
`G - τ c(0) Model = O(η)`. -/
theorem isBigO_of_decomposition {G J Model c H : ℂ → ℂ} {τ : ℂ} {L δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ η ∈ upperHalfPlane, G η = (τ + η) * (c η * J η + H η))
    (hH : ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η‖ ≤ L * ‖η‖)
    (hc : DifferentiableAt ℂ c 0) (hJ : Tendsto J (𝓝[upperHalfPlane] 0) (𝓝 0))
    (hJM : (fun η ↦ J η - Model η) =O[𝓝[upperHalfPlane] 0] fun η ↦ η) :
    (fun η ↦ G η - τ * c 0 * Model η) =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
  have hU : upperHalfPlane ∩ Metric.ball (0 : ℂ) δ ∈ 𝓝[upperHalfPlane] 0 :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
  have ha : DifferentiableAt ℂ (fun η ↦ (τ + η) * c η) 0 :=
    ((differentiableAt_const τ).add differentiableAt_id).mul hc
  have h1 : (fun η ↦ (τ + η) * c η - (τ + 0) * c 0) =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
    have := ha.isBigO_sub
    simpa using this.mono nhdsWithin_le_nhds
  have hT1 : (fun η ↦ ((τ + η) * c η - (τ + 0) * c 0) * J η)
      =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
    simpa using h1.mul (hJ.isBigO_one ℂ)
  have hT2 : (fun η ↦ τ * c 0 * (J η - Model η)) =O[𝓝[upperHalfPlane] 0] fun η ↦ η :=
    hJM.const_mul_left _
  have hHO : H =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
    refine IsBigO.of_bound L ?_
    filter_upwards [hU] with η hη
    exact hH η hη
  have hτη : (fun η : ℂ ↦ τ + η) =O[𝓝[upperHalfPlane] 0] fun _ ↦ (1 : ℂ) :=
    (((continuous_const.add continuous_id).tendsto (0 : ℂ)).mono_left
      nhdsWithin_le_nhds).isBigO_one ℂ
  have hT3 : (fun η ↦ (τ + η) * H η) =O[𝓝[upperHalfPlane] 0] fun η ↦ η := by
    simpa using hτη.mul hHO
  refine ((hT1.add hT2).add hT3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [hdec η hη]
  ring

/-! ### The local structure of `G_p` at a real zero -/

/-- The orthogonality relation (1.2) in complex form. -/
theorem integral_ortho_complex {p : ℝ} {φ : ℂ → ℂ} (hortho : OrthogonalityInput p φ) {τ : ℝ}
    (hτ : φ τ = 0) :
    ∫ x : ℝ, (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - τ) = 0 := by
  have h : ∀ x : ℝ, (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - τ) =
      ((x * ‖φ x‖ ^ p / (x - τ) : ℝ) : ℂ) := fun x ↦ by
    push_cast
    ring
  simp_rw [h]
  rw [integral_complex_ofReal, hortho τ hτ, ofReal_zero]

/-- The absolute convergence of (1.2) in complex form. -/
theorem integrable_ortho_complex {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : φ ∈ PW p) {τ : ℝ}
    (hτ : φ τ = 0) :
    Integrable fun x : ℝ ↦ (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - τ) := by
  have h : Integrable fun x : ℝ ↦ ((x ^ 1 * ‖φ x‖ ^ p / (x - τ) ^ 1 : ℝ) : ℂ) :=
    (integrable_pow_mul_norm_rpow_div_sub_pow (n := 1) hp hφ hτ (by norm_num; linarith)).ofReal
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  push_cast
  ring

/-- A real zero of an extremal function is not `0`. -/
theorem ne_zero_of_extremal_zero {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) {τ : ℝ}
    (hτ : φ τ = 0) : τ ≠ 0 := by
  rintro rfl
  have h1 := hφ.1.2
  rw [ofReal_zero] at hτ
  rw [hτ] at h1
  exact zero_ne_one h1

/-- The local structure of `G_p` at a real zero `τ` (the decomposition `E` of the guide):
`G_p(τ + η) = (τ + η)(c(η) J_p(η) + H(η))` on `ℍ`, with `c` holomorphic near `0`,
`c(0) = τ |φ'(τ)|^p` and `H` Lipschitz on `ℍ ∩ B(0, δ)`. -/
theorem local_structure {p : ℝ} {φ : ℂ → ℂ} {τ : ℝ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hτ : φ τ = 0) :
    ∃ ρ > 0, ∃ c : ℂ → ℂ, DifferentiableOn ℂ c (Metric.ball 0 ρ) ∧
      c 0 = (τ : ℂ) * ((‖deriv φ τ‖ ^ p : ℝ) : ℂ) ∧
      ∃ δ > 0, ∃ L : ℝ, ∃ H : ℂ → ℂ,
        (∀ η ∈ upperHalfPlane,
          cauchyG p φ (τ + η) = ((τ : ℂ) + η) * (c η * localJ p (ρ / 2) η + H η)) ∧
        ∀ η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ,
          ∀ η' ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ, ‖H η' - H η‖ ≤ L * ‖η' - η‖ := by
  have hPW := hφ.1.1
  obtain ⟨ρ, hρ, c, hc, hcid, hc0⟩ := exists_local_factor hPW hreal hτ (hZ.2 τ hτ)
  have hwc : Continuous fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_norm_rpow_of_mem_PW hp.le hPW)
  obtain ⟨δ, hδ, L, H, hid, hLip⟩ := window_decomposition (q := p) (r := ρ / 2) (ρ := ρ)
    (τ := τ) (F := fun x : ℝ ↦ (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ)) (by linarith) (half_pos hρ)
    (by linarith) hc (continuous_ofReal.mul hwc).aestronglyMeasurable
    (fun t ht ↦ hcid t (by linarith)) (integrable_ortho_complex hp hPW hτ)
    (fun η hη ↦ integrable_cauchyG_integrand hPW
      (show 0 < ((τ : ℂ) + η).im by simpa using (show 0 < η.im from hη)))
  refine ⟨ρ, hρ, c, hc, hc0, δ, hδ, L, H, fun η hη ↦ ?_, hLip⟩
  rw [← hid η hη]
  rfl

/-! ### The expansions (3.6) and (3.7) -/

/-- (3.6) `eq:smallp`, `0 < p < 1`: `G_p(τ + η) = C₁ i^{1-p} η^p + O(|η|)` as `η → 0` in `ℍ`. -/
theorem localExpansionSmall {p : ℝ} {τ₀ : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hp1 : p < 1)
    (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ)
    (hortho : OrthogonalityInput p φ) (hτ : φ τ₀ = 0) : LocalExpansionSmallStatement p φ τ₀ := by
  obtain ⟨ρ, hρ, c, hc, hc0, δ, hδ, L, H, hdec, hLip⟩ := local_structure hp hφ hreal hZ hτ
  have hcd : DifferentiableAt ℂ c 0 := hc.differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have hJ := tendsto_localJ_small hp hp1 (half_pos hρ)
  have hH := norm_le_of_decomposition (ne_zero_of_extremal_zero hφ hτ) hdec hLip
    (verticalLimit hp hφ hortho hτ) hcd.continuousAt hJ
  have h := isBigO_of_decomposition hδ hdec hH hcd hJ (localJSmall (by linarith) hp1 (half_pos hρ))
  refine h.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun η ↦ ?_
  simp only [localConstSmall, hc0]
  push_cast
  ring

/-- (3.7) `eq:pone`, `p = 1`: `G_1(τ + η) = C₂ η log(1/η) + O(|η|)` as `η → 0` in `ℍ`. -/
theorem localExpansionOne {τ₀ : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal 1 φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput 1 φ)
    (hτ : φ τ₀ = 0) : LocalExpansionOneStatement φ τ₀ := by
  obtain ⟨ρ, hρ, c, hc, hc0, δ, hδ, L, H, hdec, hLip⟩ := local_structure one_pos hφ hreal hZ hτ
  have hcd : DifferentiableAt ℂ c 0 := hc.differentiableAt (Metric.ball_mem_nhds 0 hρ)
  have hJ := tendsto_localJ_one (half_pos hρ)
  have hH := norm_le_of_decomposition (ne_zero_of_extremal_zero hφ hτ) hdec hLip
    (verticalLimit one_pos hφ hortho hτ) hcd.continuousAt hJ
  have h := isBigO_of_decomposition hδ hdec hH hcd hJ (localJOne (half_pos hρ))
  refine h.congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun η ↦ ?_
  simp only [localConstOne, hc0, Real.rpow_one]
  push_cast
  ring

/-! ### The expansion (3.8) for `p > 1` -/

/-- Pointwise identity `x w/(x - τ)² = τ⁻¹ (x² w/(x - τ)² - x w/(x - τ))` (also at `x = τ`, where
both sides vanish by the convention `a/0 = 0`). -/
theorem mul_div_sub_sq_eq {τ : ℝ} (hτ0 : τ ≠ 0) (x w : ℝ) :
    x * w / (x - τ) ^ 2 = τ⁻¹ * (x ^ 2 * w / (x - τ) ^ 2 - x ^ 1 * w / (x - τ) ^ 1) := by
  by_cases hx : x = τ
  · subst hx
    simp
  · have : x - τ ≠ 0 := sub_ne_zero.2 hx
    field_simp
    ring

/-- `x ↦ x |φ(x)|^p/(x - τ)²` is integrable at a real zero `τ ≠ 0` when `p > 1`. -/
theorem integrable_mul_norm_rpow_div_sub_sq {p : ℝ} {φ : ℂ → ℂ} (hp : 1 < p) (hφ : φ ∈ PW p)
    {τ : ℝ} (hτ : φ τ = 0) (hτ0 : τ ≠ 0) :
    Integrable fun x : ℝ ↦ x * ‖φ x‖ ^ p / (x - τ) ^ 2 := by
  have h2 := integrable_pow_mul_norm_rpow_div_sub_pow (n := 2) (by linarith) hφ hτ
    (by norm_num; linarith)
  have h1 := integrable_pow_mul_norm_rpow_div_sub_pow (n := 1) (by linarith) hφ hτ
    (by norm_num; linarith)
  refine ((h2.sub h1).const_mul τ⁻¹).congr (ae_of_all _ fun x ↦ ?_)
  exact (mul_div_sub_sq_eq hτ0 x _).symm

/-- `C₃ = τ ∫ x |φ(x)|^p/(x - τ)² dx`, by the orthogonality relation (1.2). -/
theorem localConstLarge_eq {p : ℝ} {φ : ℂ → ℂ} (hp : 1 < p) (hφ : φ ∈ PW p)
    (hortho : OrthogonalityInput p φ) {τ : ℝ} (hτ : φ τ = 0) (hτ0 : τ ≠ 0) :
    localConstLarge p φ τ = τ * ∫ x : ℝ, x * ‖φ x‖ ^ p / (x - τ) ^ 2 := by
  have h1 := integrable_pow_mul_norm_rpow_div_sub_pow (n := 1) (by linarith) hφ hτ
    (by norm_num; linarith)
  simp only [pow_one] at h1
  have h3 := integrable_mul_norm_rpow_div_sub_sq hp hφ hτ hτ0
  have hpt : ∀ x : ℝ, x ^ 2 * ‖φ x‖ ^ p / (x - τ) ^ 2 =
      x * ‖φ x‖ ^ p / (x - τ) + τ * (x * ‖φ x‖ ^ p / (x - τ) ^ 2) := by
    intro x
    by_cases hx : x = τ
    · subst hx
      simp
    · have : x - τ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  unfold localConstLarge
  simp_rw [hpt]
  rw [integral_add h1 (h3.const_mul τ), integral_const_mul, hortho τ hτ, zero_add]

/-- Dominated convergence along the vertical: `∫ F(x)/(x - τ - iy) dx → ∫ F(x)/(x - τ) dx` as
`y → 0⁺` when `F(x)/(x - τ)` is integrable. -/
theorem tendsto_integral_div_vertical {F : ℝ → ℂ} {τ : ℝ} (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable fun x : ℝ ↦ F x / ((x : ℂ) - τ)) :
    Tendsto (fun y : ℝ ↦ ∫ x : ℝ, F x / ((x : ℂ) - ((τ : ℂ) + y * I))) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, F x / ((x : ℂ) - τ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x / ((x : ℂ) - τ)‖)
    (Eventually.of_forall fun y ↦ hFm.div₀ (by fun_prop : Measurable fun x : ℝ ↦
      (x : ℂ) - ((τ : ℂ) + y * I)).aestronglyMeasurable) ?_ hF.norm ?_
  · refine Eventually.of_forall fun y ↦ ?_
    filter_upwards [Measure.ae_ne volume τ] with x hx
    have hpos : 0 < ‖(x : ℂ) - τ‖ := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact abs_pos.2 (sub_ne_zero.2 hx)
    have hle : ‖(x : ℂ) - τ‖ ≤ ‖(x : ℂ) - ((τ : ℂ) + y * I)‖ := by
      have := abs_re_le_norm ((x : ℂ) - ((τ : ℂ) + y * I))
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
      simpa using this
    rw [norm_div, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hle
  · filter_upwards [Measure.ae_ne volume τ] with x hx
    have hne : (x : ℂ) - τ ≠ 0 := by
      rw [← ofReal_sub]
      exact ofReal_ne_zero.2 (sub_ne_zero.2 hx)
    have hc : Continuous fun y : ℝ ↦ (x : ℂ) - ((τ : ℂ) + y * I) := by fun_prop
    have hden : Tendsto (fun y : ℝ ↦ (x : ℂ) - ((τ : ℂ) + y * I)) (𝓝 0)
        (𝓝 ((x : ℂ) - τ)) := by
      simpa using hc.tendsto 0
    exact ((tendsto_const_nhds (x := F x)).div hden hne).mono_left nhdsWithin_le_nhds

/-- (3.8) `eq:largep`, `p > 1`: `G_p(τ + η) = C₃ η + o(|η|)` as `η → 0` in `ℍ`. -/
theorem localExpansionLarge {p : ℝ} {τ₀ : ℝ} {φ : ℂ → ℂ} (hp : 1 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ)
    (hτ : φ τ₀ = 0) : LocalExpansionLargeStatement p φ τ₀ := by
  have hPW := hφ.1.1
  have hp0 : 0 < p := by linarith
  have hτ0 := ne_zero_of_extremal_zero hφ hτ
  obtain ⟨ρ, hρ, c, hc, hcid, -⟩ := exists_local_factor hPW hreal hτ (hZ.2 τ₀ hτ)
  have hwc : Continuous fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_norm_rpow_of_mem_PW hp0.le hPW)
  set F : ℝ → ℂ := fun x ↦ (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - τ₀)
  have hFm : AEStronglyMeasurable F volume :=
    ((continuous_ofReal.mul hwc).measurable.div
      (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) - τ₀)).aestronglyMeasurable
  have hFint : Integrable F := integrable_ortho_complex hp0 hPW hτ
  -- `F(x)/(x - τ) = x |φ(x)|^p / (x - τ)²`
  have hFdiv : ∀ x : ℝ, F x / ((x : ℂ) - τ₀) = ((x * ‖φ x‖ ^ p / (x - τ₀) ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [F]
    push_cast
    rw [div_div, ← pow_two]
  have hF1 : Integrable fun x : ℝ ↦ F x / ((x : ℂ) - τ₀) := by
    simp_rw [hFdiv]
    exact (integrable_mul_norm_rpow_div_sub_sq hp hPW hτ hτ0).ofReal
  have hF2 : ∀ η ∈ upperHalfPlane,
      Integrable fun x : ℝ ↦ F x / ((x : ℂ) - ((τ₀ : ℂ) + η)) := by
    intro η hη
    have hz : (τ₀ : ℂ) + η ∈ upperHalfPlane := by
      change 0 < ((τ₀ : ℂ) + η).im
      simpa using (show 0 < η.im from hη)
    have := hFint.mul_bdd (c := 1 / ((τ₀ : ℂ) + η).im)
      (continuous_inv_ofReal_sub hz).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_inv_ofReal_sub_le hz x)
    simpa [div_eq_mul_inv] using this
  have hFloc : ∀ t : ℝ, |t| ≤ ρ / 2 →
      F (τ₀ + t) = ((|t| ^ (p - 2) : ℝ) : ℂ) * ((t : ℂ) * c t) := by
    intro t ht
    simp only [F]
    rw [hcid t (by linarith), ← ofReal_sub, add_sub_cancel_left]
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0
      have habs : |t| ^ p = |t| ^ (p - 2) * t ^ 2 := by
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.2 ht0)]
        norm_num
      rw [habs]
      push_cast
      field_simp
  obtain ⟨δ, hδ, L, H, hid, hLip⟩ := window_decomposition (q := p - 2) (r := ρ / 2) (ρ := ρ)
    (τ := τ₀) (F := F) (f := fun z ↦ z * c z) (by linarith) (half_pos hρ) (by linarith)
    (differentiableOn_id.mul hc) hFm hFloc hF1 hF2
  set Q : ℂ → ℂ := fun η ↦ ∫ x : ℝ, F x / ((x : ℂ) - ((τ₀ : ℂ) + η))
  set Q₀ : ℂ := ∫ x : ℝ, F x / ((x : ℂ) - τ₀)
  -- `G(τ + η) = (τ + η) η Q(η)`
  have hGQ : ∀ η ∈ upperHalfPlane, cauchyG p φ (τ₀ + η) = ((τ₀ : ℂ) + η) * (η * Q η) := by
    intro η hη
    have hz : (τ₀ : ℂ) + η ∈ upperHalfPlane := by
      change 0 < ((τ₀ : ℂ) + η).im
      simpa using (show 0 < η.im from hη)
    unfold cauchyG
    congr 1
    rw [← sub_zero (∫ x : ℝ, _), ← integral_ortho_complex hortho hτ,
      ← integral_sub (integrable_cauchyG_integrand hPW hz) (integrable_ortho_complex hp0 hPW hτ),
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume τ₀] with x hx
    have h1 : (x : ℂ) - τ₀ ≠ 0 := by
      rw [← ofReal_sub]
      exact ofReal_ne_zero.2 (sub_ne_zero.2 hx)
    have h2 := ofReal_sub_ne_zero hz x
    simp only [F]
    field_simp
    ring
  -- vertical limit of `Q`
  have hQv : Tendsto (fun y : ℝ ↦ Q (y * I)) (𝓝[>] 0) (𝓝 Q₀) :=
    tendsto_integral_div_vertical hFm hF1
  have hI := tendsto_ofReal_mul_I_nhdsWithin
  have hcc : ContinuousAt c 0 := (hc.differentiableAt (Metric.ball_mem_nhds 0 hρ)).continuousAt
  have hcJ : Tendsto (fun η ↦ η * c η * localJ (p - 2) (ρ / 2) η) (𝓝[upperHalfPlane] 0)
      (𝓝 0) := by
    have h := (hcc.tendsto.mono_left nhdsWithin_le_nhds).mul
      (tendsto_mul_localJ (q := p - 2) (by linarith) (half_pos hρ))
    rw [mul_zero] at h
    refine h.congr fun η ↦ ?_
    ring
  have hHv : Tendsto (fun y : ℝ ↦ H (y * I)) (𝓝[>] 0) (𝓝 Q₀) := by
    have h := hQv.sub (hcJ.comp hI)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hmem := ofReal_mul_I_mem_upperHalfPlane (show 0 < y from hy)
    simp only [Function.comp, Q, hid _ hmem]
    ring
  have hHb := fun η (hη : η ∈ upperHalfPlane ∩ Metric.ball (0 : ℂ) δ) ↦
    norm_sub_le_of_lipschitz_of_tendsto hLip hHv hη
  have hH : Tendsto H (𝓝[upperHalfPlane] 0) (𝓝 Q₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hU : upperHalfPlane ∩ Metric.ball (0 : ℂ) δ ∈ 𝓝[upperHalfPlane] 0 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ))
    have hb : Tendsto (fun η : ℂ ↦ L * ‖η‖) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      simpa using (tendsto_norm_zero.mono_left nhdsWithin_le_nhds).const_mul L
    refine squeeze_zero' (Eventually.of_forall fun η ↦ norm_nonneg _) ?_ hb
    filter_upwards [hU] with η hη
    exact hHb η hη
  have hQ : Tendsto Q (𝓝[upperHalfPlane] 0) (𝓝 Q₀) := by
    have h := hcJ.add hH
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    simp only [Q, hid η hη]
  -- the constant
  have hC : (τ₀ : ℂ) * Q₀ = localConstLarge p φ τ₀ := by
    rw [localConstLarge_eq hp hPW hortho hτ hτ0]
    simp only [Q₀]
    simp_rw [hFdiv]
    rw [integral_complex_ofReal]
    push_cast
    ring
  have hlim : Tendsto (fun η ↦ ((τ₀ : ℂ) + η) * Q η - localConstLarge p φ τ₀)
      (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℂ ↦ (τ₀ : ℂ) + η) (𝓝[upperHalfPlane] 0) (𝓝 (τ₀ : ℂ)) := by
      have hc' : Continuous fun η : ℂ ↦ (τ₀ : ℂ) + η := by fun_prop
      simpa using (hc'.tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := upperHalfPlane))
    have h := (h1.mul hQ).sub_const (localConstLarge p φ τ₀ : ℂ)
    rwa [hC, sub_self] at h
  have ho := (isLittleO_one_iff ℂ).2 hlim |>.mul_isBigO
    (isBigO_refl (fun η : ℂ ↦ η) (𝓝[upperHalfPlane] 0))
  simp only [one_mul] at ho
  refine ho.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [hGQ η hη]
  ring

/-! ### The unrestricted limit at a zero and boundary continuity -/

/-- `G_p(τ + η) → 0` as `η → 0` in `ℍ` at a real zero `τ`, from each of the three expansions. -/
theorem localZeroLimit {p : ℝ} {τ₀ : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ)
    (hτ : φ τ₀ = 0) : LocalZeroLimitStatement p φ τ₀ := by
  have hid := tendsto_id_nhdsWithin_upperHalfPlane
  rcases lt_trichotomy p 1 with hp1 | rfl | hp1
  · have h1 := (localExpansionSmall hp hp1 hφ hreal hZ hortho hτ).trans_tendsto hid
    have h2 := (tendsto_cpow_ofReal_zero hp).const_mul
      ((localConstSmall p φ τ₀ : ℂ) * I ^ (1 - (p : ℂ)))
    have h := h1.add h2
    rw [mul_zero, add_zero] at h
    refine h.congr fun η ↦ ?_
    ring
  · have h1 := (localExpansionOne hφ hreal hZ hortho hτ).trans_tendsto hid
    have h2 := tendsto_mul_log_one_div_zero.const_mul (localConstOne φ τ₀ : ℂ)
    have h := h1.add h2
    rw [mul_zero, add_zero] at h
    refine h.congr fun η ↦ ?_
    ring
  · have h1 := (localExpansionLarge hp1 hφ hreal hZ hortho hτ).trans_tendsto hid
    have h2 := hid.const_mul (localConstLarge p φ τ₀ : ℂ)
    have h := h1.add h2
    rw [mul_zero, add_zero] at h
    refine h.congr fun η ↦ ?_
    ring

/-- Boundary continuity of `G_p` from the continuation across non-zeros and the limit at the
zeros. -/
theorem cauchyBoundaryContinuity_of {p : ℝ} {φ : ℂ → ℂ} (hC : CauchyContinuationStatement p φ)
    (hZero : ∀ τ : ℝ, φ τ = 0 → LocalZeroLimitStatement p φ τ) :
    CauchyBoundaryContinuityStatement p φ := by
  intro x
  by_cases hx : φ x = 0
  · refine ⟨0, ?_⟩
    have hmap : Tendsto (fun z : ℂ ↦ z - x) (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝[upperHalfPlane] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_,
        eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
      · have hc : Continuous fun z : ℂ ↦ z - x := by fun_prop
        simpa using hc.tendsto (x : ℂ)
      · change 0 < (z - x).im
        simpa using (show 0 < z.im from hz)
    refine ((hZero x hx).comp hmap).congr fun z ↦ ?_
    simp
  · obtain ⟨r, hr, g, hg, heq, -⟩ := hC x hx
    refine ⟨g x, ?_⟩
    have hgc : ContinuousAt g x :=
      (hg.differentiableAt (Metric.ball_mem_nhds _ hr)).continuousAt
    refine (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hU : Metric.ball (x : ℂ) r ∩ upperHalfPlane ∈ 𝓝[upperHalfPlane] (x : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin
    filter_upwards [hU] with z hz
    exact heq hz

/-- `G_p` extends continuously to the closed upper half-plane. -/
theorem cauchyBoundaryContinuity {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) (hortho : OrthogonalityInput p φ) :
    CauchyBoundaryContinuityStatement p φ :=
  cauchyBoundaryContinuity_of (cauchyContinuation hp hφ hreal)
    fun _ hτ ↦ localZeroLimit hp hφ hreal hZ hortho hτ

end PWExtremals
