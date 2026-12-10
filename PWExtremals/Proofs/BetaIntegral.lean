/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.BetaIntegral

/-!
# Proofs for the integral `I(m, p)` of Lemma 2.3

Proofs of the planned statements of `PWExtremals.BetaIntegral` (proof of Lemma 2.3, case
`m p < 1`, tex lines 363–374): convergence of `I(m, p)`, the comparison
`I(m, p) ≤ 2^{-(m-2)p/2} I(2, p)`, Euler's formula for the real Beta integral, the strict
monotonicity of `a ↦ B(a, b)`, the closed forms of `I(2, p)` and the sign `I(m, p) < 0`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- `|v| ^ (2 p) = (v ^ 2) ^ p`. -/
theorem abs_rpow_two_mul (v p : ℝ) : |v| ^ (2 * p) = (v ^ 2) ^ p := by
  rw [Real.rpow_mul (abs_nonneg v), Real.rpow_two, sq_abs]

/-- For `m = 2` the weight of `betaIntegrand` is `1`. -/
theorem betaIntegrand_two (p v : ℝ) :
    betaIntegrand 2 p v = |v ^ 2 - 1| ^ p - (v ^ 2) ^ p := by
  simp [betaIntegrand, abs_rpow_two_mul]

/-- For `0 < p ≤ 1` and `u ∈ [0, 1]`: `0 ≤ 1 - (1 - u) ^ p ≤ u`. -/
theorem one_sub_rpow_bounds {p u : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - (1 - u) ^ p ∧ 1 - (1 - u) ^ p ≤ u := by
  constructor
  · linarith [Real.rpow_le_one (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith) hp0.le]
  · linarith [Real.self_le_rpow_of_le_one (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith) hp1]

/-- On `[0, 1]` the complex Beta integrand is the cast of the real one. -/
theorem cpow_beta_eq {a b x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0, Complex.ofReal_cpow (by linarith)]
  push_cast
  ring_nf

/-- Mathlib's complex Beta integral at real arguments is the cast of `realBeta`. -/
theorem betaIntegral_ofReal (a b : ℝ) : Complex.betaIntegral a b = (realBeta a b : ℂ) := by
  rw [Complex.betaIntegral, realBeta, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => cpow_beta_eq hx.1.le hx.2.le)

/-- The real Beta integrand is integrable on `(0, 1)` for `a, b > 0`. -/
theorem betaIntegrand_integrableOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => s ^ (a - 1) * (1 - s) ^ (b - 1)) (Ioo 0 1) := by
  have h := (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioo
  simp only
  rw [cpow_beta_eq hx.1.le hx.2.le, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (by linarith [hx.2]) _)

/-- Euler's formula `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`. -/
theorem realBetaGamma : RealBetaGammaStatement := by
  intro a b ha hb
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa) (by simpa)
  rw [betaIntegral_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  have h' := Complex.ofReal_injective h
  have hpos : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  rw [eq_div_iff hpos.ne', h']
  ring

/-- `a ↦ B(a, b)` is strictly decreasing. -/
theorem realBetaStrictAnti : RealBetaStrictAntiStatement := by
  intro a a' b ha haa' hb
  have hi := betaIntegrand_integrableOn ha hb
  have hi' := betaIntegrand_integrableOn (ha.trans haa') hb
  have hpos : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (s ^ (a - 1) * (1 - s) ^ (b - 1) - s ^ (a' - 1) * (1 - s) ^ (b - 1)) := by
    have hlt : ∀ s ∈ Ioo (0 : ℝ) 1,
        0 < s ^ (a - 1) * (1 - s) ^ (b - 1) - s ^ (a' - 1) * (1 - s) ^ (b - 1) := by
      intro s hs
      have h1 : s ^ (a' - 1) < s ^ (a - 1) :=
        Real.rpow_lt_rpow_of_exponent_gt hs.1 hs.2 (by linarith)
      have h2 : 0 < (1 - s) ^ (b - 1) := Real.rpow_pos_of_pos (by linarith [hs.2]) _
      nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => (hlt s hs).le))
      (hi.sub hi')]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun s : ℝ =>
        s ^ (a - 1) * (1 - s) ^ (b - 1) - s ^ (a' - 1) * (1 - s) ^ (b - 1)) ∩ Ioo 0 1 :=
      fun s hs => ⟨(hlt s hs).ne', hs⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp
  rw [integral_sub hi hi'] at hpos
  unfold realBeta
  linarith

/-- `betaIntegrand m p` is even. -/
theorem betaIntegrand_neg (m : ℕ) (p v : ℝ) : betaIntegrand m p (-v) = betaIntegrand m p v := by
  simp [betaIntegrand]

/-- `betaIntegrand m p` only depends on `|v|`. -/
theorem betaIntegrand_abs (m : ℕ) (p v : ℝ) : betaIntegrand m p |v| = betaIntegrand m p v := by
  simp [betaIntegrand]

/-- `betaIntegrand m p` is continuous for `m ≥ 2` and `p > 0`. -/
theorem continuous_betaIntegrand_of_two_le {m : ℕ} {p : ℝ} (hm : 2 ≤ m) (hp : 0 < p) :
    Continuous (betaIntegrand m p) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he : 0 ≤ ((m : ℝ) - 2) * p := mul_nonneg (by linarith) hp.le
  have h2p : 0 ≤ 2 * p := by linarith
  unfold betaIntegrand
  exact (((continuous_pow 2).sub continuous_const).abs.rpow_const (fun _ => Or.inr hp.le)).sub
    (continuous_abs.rpow_const (fun _ => Or.inr h2p)) |>.mul
    (continuous_abs.rpow_const (fun _ => Or.inr he))

/-- For `w ≥ 1`: `(w - 1) ^ p = w ^ p (1 - w⁻¹) ^ p`. -/
theorem sub_one_rpow_eq {w : ℝ} (hw : 1 ≤ w) (p : ℝ) : (w - 1) ^ p = w ^ p * (1 - w⁻¹) ^ p := by
  have hw0 : 0 < w := by linarith
  rw [← Real.mul_rpow hw0.le (by linarith [inv_le_one_of_one_le₀ hw])]
  congr 1
  field_simp

/-- Tail bound: `|betaIntegrand m p v| ≤ v ^ (m p - 2)` for `v ≥ 1` and `0 < p ≤ 1`. -/
theorem norm_betaIntegrand_le {m : ℕ} {p v : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hv : 1 ≤ v) :
    ‖betaIntegrand m p v‖ ≤ v ^ ((m : ℝ) * p - 2) := by
  have hv0 : 0 < v := by linarith
  set w := v ^ 2 with hw
  have hw1 : 1 ≤ w := by nlinarith
  have hw0 : 0 < w := by linarith
  obtain ⟨h1, h2⟩ := one_sub_rpow_bounds hp hp1 (inv_nonneg.2 hw0.le)
    (inv_le_one_of_one_le₀ hw1)
  have hD : |(|v ^ 2 - 1| ^ p - |v| ^ (2 * p))| ≤ v ^ (2 * p - 2) := by
    rw [abs_rpow_two_mul, ← hw, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w - 1),
      sub_one_rpow_eq hw1]
    have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw0 p
    rw [abs_of_nonpos (by nlinarith)]
    calc -(w ^ p * (1 - w⁻¹) ^ p - w ^ p) = w ^ p * (1 - (1 - w⁻¹) ^ p) := by ring
      _ ≤ w ^ p * w⁻¹ := mul_le_mul_of_nonneg_left h2 hwp.le
      _ = v ^ (2 * p - 2) := by
        rw [← div_eq_mul_inv, ← Real.rpow_sub_one hw0.ne', hw, ← Real.rpow_two,
          ← Real.rpow_mul hv0.le]
        ring_nf
  rw [betaIntegrand, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _), abs_of_pos hv0]
  rw [abs_of_pos hv0] at hD
  calc |(|v ^ 2 - 1| ^ p - v ^ (2 * p))| * v ^ (((m : ℝ) - 2) * p)
      ≤ v ^ (2 * p - 2) * v ^ (((m : ℝ) - 2) * p) :=
        mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hv0.le _)
    _ = v ^ ((m : ℝ) * p - 2) := by
        rw [← Real.rpow_add hv0]
        ring_nf

/-- Convergence of `I(m, p)`. -/
theorem betaIntegrable : BetaIntegrableStatement := by
  intro m p hm hp hmp
  have hp2 : p < 1 / 2 := lt_half_of_mul_lt_one hm hp hmp
  refine (continuous_betaIntegrand_of_two_le hm hp).locallyIntegrable
    |>.integrable_of_isBigO_atTop_of_norm_isNegInvariant
      (g := fun v : ℝ => v ^ ((m : ℝ) * p - 2)) ?_ ?_ ?_
  · exact Eventually.of_forall fun v => by simp [betaIntegrand_neg]
  · refine Asymptotics.IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun v hv => ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact norm_betaIntegrand_le hp (by linarith) hv
  · exact ⟨Ioi 1, Ioi_mem_atTop 1, integrableOn_Ioi_rpow_of_lt (by linarith) one_pos⟩

/-- The comparison `I(m, p) ≤ 2^{-(m-2)p/2} I(2, p)`. -/
theorem betaComparison : BetaComparisonStatement := by
  intro m p hm hp hmp
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp2 : p < 1 / 2 := lt_half_of_mul_lt_one hm hp hmp
  have hint := betaIntegrable m p hm hp hmp
  have hint2 := betaIntegrable 2 p le_rfl hp (by push_cast; linarith)
  unfold betaI
  rw [← integral_const_mul]
  refine integral_mono hint (hint2.const_mul _) (fun v => ?_)
  set e := ((m : ℝ) - 2) * p with he_def
  have he : 0 ≤ e / 2 := by have : 0 ≤ e := mul_nonneg (by linarith) hp.le; linarith
  have hw : |v| ^ e = (v ^ 2) ^ (e / 2) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg v)]
    ring_nf
  have hc : (2 : ℝ) ^ (-(e / 2)) = (1 / 2) ^ (e / 2) := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num)]
  simp only [betaIntegrand_two]
  rw [betaIntegrand, abs_rpow_two_mul, ← he_def, hw, hc]
  rcases le_total (v ^ 2) (1 / 2) with h | h
  · have hD : 0 ≤ |v ^ 2 - 1| ^ p - (v ^ 2) ^ p := by
      have : (v ^ 2) ^ p ≤ |v ^ 2 - 1| ^ p :=
        Real.rpow_le_rpow (sq_nonneg v) (by rw [abs_of_nonpos (by linarith)]; linarith) hp.le
      linarith
    have hW : (v ^ 2) ^ (e / 2) ≤ (1 / 2) ^ (e / 2) := Real.rpow_le_rpow (sq_nonneg v) h he
    rw [mul_comm ((1 / 2 : ℝ) ^ (e / 2))]
    exact mul_le_mul_of_nonneg_left hW hD
  · have hD : |v ^ 2 - 1| ^ p - (v ^ 2) ^ p ≤ 0 := by
      have : |v ^ 2 - 1| ^ p ≤ (v ^ 2) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) hp.le
      linarith
    have hW : (1 / 2) ^ (e / 2) ≤ (v ^ 2) ^ (e / 2) := Real.rpow_le_rpow (by norm_num) h he
    rw [mul_comm ((1 / 2 : ℝ) ^ (e / 2))]
    exact mul_le_mul_of_nonpos_left hW hD

/-- By evenness, `I(2, p) = 2 ∫_{(0, ∞)} F₂`. -/
theorem betaI_two_eq (p : ℝ) : betaI 2 p = 2 * ∫ v in Ioi 0, betaIntegrand 2 p v := by
  rw [← integral_comp_abs, betaI]
  simp only [betaIntegrand_abs]

/-- The square map sends `(0, 1)` onto `(0, 1)`. -/
theorem image_sq_Ioo : (fun v : ℝ => v ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨v, ⟨h0, h1⟩, rfl⟩
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    refine ⟨√x, ⟨Real.sqrt_pos.2 h0, ?_⟩, Real.sq_sqrt h0.le⟩
    rw [Real.sqrt_lt' one_pos]
    linarith

/-- The map `v ↦ v⁻²` sends `(1, ∞)` onto `(0, 1)`. -/
theorem image_inv_sq_Ioi : (fun v : ℝ => (v ^ 2)⁻¹) '' Ioi 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : (1 : ℝ) < v ^ 2 := by nlinarith [mem_Ioi.1 hv]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ hv'⟩
  · rintro ⟨h0, h1⟩
    have hx : 1 < x⁻¹ := one_lt_inv_iff₀.2 ⟨h0, h1⟩
    refine ⟨√(x⁻¹), ?_, ?_⟩
    · exact (Real.lt_sqrt zero_le_one).2 (by simpa using hx)
    · simp only
      rw [Real.sq_sqrt (by positivity), inv_inv]

/-- `∫₀¹ (1 - v²)^p dv = B(1/2, 1 + p) / 2`. -/
theorem integral_one_sub_sq_rpow (p : ℝ) :
    ∫ v in Ioo (0 : ℝ) 1, (1 - v ^ 2) ^ p = realBeta (1 / 2) (1 + p) / 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun v => v ^ 2) (f' := fun v => 2 * v) measurableSet_Ioo
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun a ha b hb hab => (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 hab)
    (fun s => s ^ ((1 : ℝ) / 2 - 1) * (1 - s) ^ ((1 + p) - 1))
  rw [image_sq_Ioo] at h
  rw [realBeta, h, eq_div_iff two_ne_zero, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
  have hv0 : 0 < v := hv.1
  have hsq : (v ^ 2) ^ ((1 : ℝ) / 2 - 1) = v⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hv0.le]
    norm_num [Real.rpow_neg_one]
  simp only [smul_eq_mul]
  rw [hsq, abs_of_pos (by linarith), add_sub_cancel_left]
  field_simp


/-- The part of `I(2, p) / 2` over `(0, 1]`: `B(1/2, 1 + p) / 2 - 1 / (2 p + 1)`. -/
theorem integral_Ioc_betaIntegrand_two {p : ℝ} (hp : 0 < p) :
    ∫ v in Ioc (0 : ℝ) 1, betaIntegrand 2 p v = realBeta (1 / 2) (1 + p) / 2 - 1 / (2 * p + 1) := by
  have hc1 : ContinuousOn (fun v : ℝ => (1 - v ^ 2) ^ p) (Icc 0 1) :=
    ((continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr hp.le)).continuousOn
  have hc2 : ContinuousOn (fun v : ℝ => (v ^ 2) ^ p) (Icc 0 1) :=
    ((continuous_pow 2).rpow_const (fun _ => Or.inr hp.le)).continuousOn
  have hi1 := (hc1.integrableOn_Icc (μ := volume)).mono_set
    (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hi2 := (hc2.integrableOn_Icc (μ := volume)).mono_set
    (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
  have hpow : ∫ v in Ioo (0 : ℝ) 1, (v ^ 2) ^ p = 1 / (2 * p + 1) := by
    have h := integral_rpow (a := 0) (b := 1) (r := 2 * p) (Or.inl (by linarith))
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioo (fun v hv => by
      rw [← abs_rpow_two_mul, abs_of_pos hv.1])
  rw [integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun v => (1 - v ^ 2) ^ p - (v ^ 2) ^ p)
      (fun v hv => by
        simp only [betaIntegrand_two]
        rw [abs_of_nonpos (by nlinarith [hv.1, hv.2]), neg_sub]),
    integral_sub hi1 hi2, integral_one_sub_sq_rpow, hpow]


/-- The part of `I(2, p) / 2` over `(1, ∞)`, after the substitution `v = s^{-1/2}`:
`∫_{(1, ∞)} F₂ = (1/2) ∫₀¹ s^{-p-3/2} ((1 - s)^p - 1) ds`. -/
theorem integral_Ioi_one_betaIntegrand_two (p : ℝ) :
    ∫ v in Ioi 1, betaIntegrand 2 p v =
      (∫ s in Ioo (0 : ℝ) 1, s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1)) / 2 := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (1 : ℝ))
    (f := fun v => (v ^ 2)⁻¹) (f' := fun v => -(2 * v) / (v ^ 2) ^ 2) measurableSet_Ioi
    (fun x hx => by
      have hx0 : x ^ 2 ≠ 0 := by have : (1 : ℝ) < x := hx; positivity
      convert ((hasDerivAt_pow 2 x).inv hx0).hasDerivWithinAt using 1
      norm_num)
    (fun a ha b hb hab => by
      have ha' : (0 : ℝ) ≤ a := by have : (1 : ℝ) < a := ha; linarith
      have hb' : (0 : ℝ) ≤ b := by have : (1 : ℝ) < b := hb; linarith
      exact (pow_left_inj₀ ha' hb' two_ne_zero).1 (inv_inj.1 hab))
    (fun s => s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1))
  rw [image_inv_sq_Ioi] at h
  rw [h, eq_div_iff two_ne_zero, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv1 : (1 : ℝ) < v := hv
  have hv0 : 0 < v := by linarith
  have hw1 : 1 ≤ v ^ 2 := by nlinarith
  have hw0 : 0 < v ^ 2 := by positivity
  have hpow : ((v ^ 2)⁻¹) ^ (-p - 3 / 2) = (v ^ 2) ^ p * v ^ 3 := by
    rw [Real.inv_rpow hw0.le, ← Real.rpow_neg hw0.le, neg_sub, sub_neg_eq_add,
      Real.rpow_add hw0, ← Real.rpow_two v, ← Real.rpow_mul hv0.le (2 : ℝ) (3 / 2),
      show (2 : ℝ) * (3 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast, mul_comm]
  simp only [smul_eq_mul]
  rw [betaIntegrand_two, abs_of_nonneg (by linarith), sub_one_rpow_eq hw1, hpow,
    abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * v),
    abs_of_pos (by positivity : (0 : ℝ) < (v ^ 2) ^ 2)]
  field_simp


/-- The integrand `s^{-p-3/2} ((1 - s)^p - 1)` is integrable on `(0, 1)` for `0 < p < 1/2`. -/
theorem integrableOn_rpow_mul_one_sub_rpow_sub_one {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2) :
    IntegrableOn (fun s : ℝ => s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1)) (Ioo 0 1) := by
  have hg : IntegrableOn (fun s : ℝ => s ^ (-p - 1 / 2)) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hc : ContinuousOn (fun s : ℝ => s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1)) (Ioo 0 1) :=
    fun s hs => ((Real.continuousAt_rpow_const s _ (Or.inl hs.1.ne')).mul
      (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hp.le)).sub
        continuousAt_const)).continuousWithinAt
  refine hg.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun s hs => ?_))
  obtain ⟨h1, h2⟩ := one_sub_rpow_bounds hp (by linarith) hs.1.le hs.2.le
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  calc s ^ (-p - 3 / 2) * -((1 - s) ^ p - 1) ≤ s ^ (-p - 3 / 2) * s :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs.1.le _)
    _ = s ^ (-p - 1 / 2) := by
        rw [← Real.rpow_add_one hs.1.ne']
        ring_nf

/-- The integration by parts on `(0, 1)` behind the closed form of `I(2, p)`:
`(p + 1/2) ∫₀¹ s^{-p-3/2} ((1 - s)^p - 1) ds = 1 - p B(1/2 - p, p)`, from the primitive
`H(s) = s^{-p-1/2} ((1 - s)^p - 1)` (with `H(0) = 0`, `H(1) = -1`). -/
theorem integral_rpow_mul_one_sub_rpow_sub_one {p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2) :
    (p + 1 / 2) * ∫ s in Ioo (0 : ℝ) 1, s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1) =
      1 - p * realBeta (1 / 2 - p) p := by
  set H : ℝ → ℝ := fun s => s ^ (-p - 1 / 2) * ((1 - s) ^ p - 1) with hH
  set k : ℝ → ℝ := fun s => s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1) with hk_def
  set β : ℝ → ℝ := fun s => s ^ (1 / 2 - p - 1) * (1 - s) ^ (p - 1) with hβ_def
  have hk : IntegrableOn k (Ioo 0 1) := integrableOn_rpow_mul_one_sub_rpow_sub_one hp hp2
  have hβ : IntegrableOn β (Ioo 0 1) := betaIntegrand_integrableOn (by linarith) hp
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt H (-(p + 1 / 2) * k s - p * β s) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => s ^ (-p - 1 / 2)) ((-p - 1 / 2) * s ^ (-p - 1 / 2 - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ p - 1) (-1 * p * (1 - s) ^ (p - 1)) s :=
      (((hasDerivAt_id' s).const_sub 1).rpow_const (Or.inl (by linarith [hs.2]))).sub_const 1
    convert h1.mul h2 using 1
    simp only [hk_def, hβ_def]
    rw [show -p - 1 / 2 - 1 = -p - 3 / 2 by ring, show (1 : ℝ) / 2 - p - 1 = -p - 1 / 2 by ring]
    ring
  have hcont : ContinuousOn H (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0
      have hH0 : H 0 = 0 := by simp [hH]
      rw [ContinuousWithinAt, hH0]
      refine squeeze_zero_norm' (a := fun s : ℝ => s ^ (1 / 2 - p)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le hs.1 with h0 | hs0
        · subst h0
          rw [hH0, norm_zero]
          exact Real.rpow_nonneg le_rfl _
        obtain ⟨h1, h2⟩ := one_sub_rpow_bounds hp (by linarith) hs.1 hs.2
        simp only [hH]
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _), Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        calc s ^ (-p - 1 / 2) * -((1 - s) ^ p - 1) ≤ s ^ (-p - 1 / 2) * s :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hs.1 _)
          _ = s ^ (1 / 2 - p) := by
              rw [← Real.rpow_add_one hs0.ne']
              ring_nf
      · have h := (Real.continuousAt_rpow_const 0 (1 / 2 - p) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at h
        exact h.mono_left nhdsWithin_le_nhds
    · exact ((Real.continuousAt_rpow_const s _ (Or.inl hpos.ne')).mul
        (((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hp.le)).sub
          continuousAt_const)).continuousWithinAt
  have hint : IntervalIntegrable (fun s => -(p + 1 / 2) * k s - p * β s) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((hk.const_mul _).sub (hβ.const_mul _))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_sub (hk.const_mul _) (hβ.const_mul _), integral_const_mul,
    integral_const_mul] at hFTC
  have hH0 : H 0 = 0 := by simp [hH]
  have hH1 : H 1 = -1 := by simp [hH, Real.zero_rpow hp.ne']
  rw [hH0, hH1] at hFTC
  have hB : realBeta (1 / 2 - p) p = ∫ s in Ioo (0 : ℝ) 1, β s := rfl
  rw [hB]
  linarith


/-- The first closed form `I(2, p) = B(1/2, 1+p) - p/(p + 1/2) B(1/2 - p, p)`. -/
theorem betaTwoFormula : BetaTwoFormulaStatement := by
  intro p hp hp2
  have hint := betaIntegrable 2 p le_rfl hp (by push_cast; linarith)
  rw [betaI_two_eq, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint.integrableOn
      hint.integrableOn, integral_Ioc_betaIntegrand_two hp,
    integral_Ioi_one_betaIntegrand_two]
  have hK := integral_rpow_mul_one_sub_rpow_sub_one hp hp2
  set K := ∫ s in Ioo (0 : ℝ) 1, s ^ (-p - 3 / 2) * ((1 - s) ^ p - 1)
  have hK' : K = (1 - p * realBeta (1 / 2 - p) p) / (p + 1 / 2) := by
    rw [eq_div_iff (by linarith)]
    linarith
  rw [hK']
  field_simp
  ring

/-- `B(1/2, 1 + p) = p/(p + 1/2) B(1/2, p)` for `p > 0`. -/
theorem realBeta_half_one_add {p : ℝ} (hp : 0 < p) :
    realBeta (1 / 2) (1 + p) = p / (p + 1 / 2) * realBeta (1 / 2) p := by
  rw [realBetaGamma _ _ (by norm_num) (by linarith), realBetaGamma _ _ (by norm_num) hp,
    add_comm (1 : ℝ) p, Real.Gamma_add_one hp.ne', show (1 / 2 : ℝ) + (p + 1) = (1 / 2 + p) + 1
      by ring, Real.Gamma_add_one (by linarith)]
  have h1 : Real.Gamma (1 / 2 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h1]
  ring

/-- The difference form `I(2, p) = p/(p + 1/2) (B(1/2, p) - B(1/2 - p, p))`. -/
theorem betaTwoDiff : BetaTwoDiffStatement := by
  intro p hp hp2
  rw [betaTwoFormula p hp hp2, realBeta_half_one_add hp]
  ring

/-- The sign `I(m, p) < 0` for `m ≥ 2`, `0 < p`, `m p < 1`. -/
theorem betaNeg : BetaNegStatement :=
  betaI_neg_of betaComparison betaTwoDiff realBetaStrictAnti

/-- The second closed form `I(2, p) = B(1/2, 1+p) (1 - sec πp)`. -/
theorem betaTwoSec : BetaTwoSecStatement := by
  intro p hp hp2
  have hcos : 0 < Real.cos (Real.pi * p) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hrefl : Real.Gamma (1 / 2 + p) * Real.Gamma (1 / 2 - p) =
      Real.pi / Real.cos (Real.pi * p) := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 + p)
    rw [show 1 - (1 / 2 + p) = 1 / 2 - p by ring,
      show Real.pi * (1 / 2 + p) = Real.pi * p + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two] at h
    exact h
  have hhalf : Real.Gamma (1 / 2) ^ 2 = Real.pi := by
    rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  have hg1 : Real.Gamma (1 / 2 + p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg3 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg4 : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [betaTwoFormula p hp hp2, realBeta_half_one_add hp,
    realBetaGamma _ _ (by norm_num) hp, realBetaGamma _ _ (by linarith) hp,
    show 1 / 2 - p + p = 1 / 2 by ring]
  have hG2 : Real.Gamma (1 / 2 - p) =
      Real.Gamma (1 / 2) ^ 2 / (Real.Gamma (1 / 2 + p) * Real.cos (Real.pi * p)) := by
    rw [hhalf, eq_div_iff (mul_ne_zero hg1 hcos.ne'), ← mul_assoc,
      mul_comm (Real.Gamma (1 / 2 - p)), hrefl, div_mul_cancel₀ _ hcos.ne']
  rw [hG2]
  field_simp [hg1, hg3, hg4, hcos.ne']

end PWExtremals
