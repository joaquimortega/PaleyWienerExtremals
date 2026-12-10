/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.SimpleZeros
public import PWExtremals.Proofs.BetaIntegral

/-!
# Proofs for `SimpleZeros` (Lemma 2.3)

Proofs of the planned statements of `PWExtremals.SimpleZeros`.

* `zeroSplitMem`: `φ_{p,ε} ∈ PW^p` (tex line 341), from (2.9) (`zeroSplit_ofReal_add`).
* `zeroSplitDecrease`: the perturbation `φ_{p,ε}` decreases the mass for small `ε` when the zero
  has order `m ≥ 2` with `m p ≤ 1` (tex lines 344–374). The proof only uses an upper bound:
  the region where the integrand is `≤ 0` is dropped, the remaining integral over
  `|ξ| ≤ ε L` is rescaled to a parametric integral over `[-L, L]` that is continuous in `ε`,
  and `L` is chosen from `BetaNegStatement` (case `m p < 1`) or from the logarithmic divergence
  of the truncated `I(m, p)` (case `m p = 1`).
* `realZeros`: the zeros of an extremal function are real ([BCOS, Lemma 3.2]).
* `zeroEnumerationExists_of`: the positive zeros can be enumerated increasingly.
* `simpleZeros`, `realSimpleZeros`, `zeroDensity`: assembly, with `betaNeg` from
  `PWExtremals.Proofs.BetaIntegral`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### Elementary facts -/

/-- A zero of order `m ≥ 2` is a double zero: `φ t = 0` and `φ' t = 0`. -/
theorem HasZeroOfOrder.eq_zero_and_deriv_eq_zero {φ : ℂ → ℂ} {t : ℂ} {m : ℕ}
    (h : HasZeroOfOrder φ t m) (hm : 2 ≤ m) : φ t = 0 ∧ deriv φ t = 0 := by
  obtain ⟨g, hg, -, hφ⟩ := h
  have hφ' : φ = fun z ↦ (z - t) ^ m * g z := funext hφ
  refine ⟨by rw [hφ t, sub_self, zero_pow (by omega), zero_mul], ?_⟩
  have h1 : HasDerivAt (fun z ↦ (z - t) ^ m * g z)
      ((m : ℂ) * (t - t) ^ (m - 1) * 1 * g t + (t - t) ^ m * deriv g t) t :=
    (((hasDerivAt_id t).sub_const t).pow m).mul (hg t).hasDerivAt
  rw [hφ', h1.deriv]
  simp [zero_pow (show m - 1 ≠ 0 by omega), zero_pow (show m ≠ 0 by omega)]

/-- Quadratic polynomials have exponential type `0`. -/
theorem hasExpTypeLE_quadratic (c₀ c₁ c₂ : ℂ) :
    HasExpTypeLE (fun z ↦ c₀ + c₁ * z + c₂ * (z * z)) 0 := by
  have hq := (HasExpTypeLE.id.mul HasExpTypeLE.id).const_mul c₂
  rw [zero_add] at hq
  exact ((HasExpTypeLE.const c₀).add (HasExpTypeLE.id.const_mul c₁)).add hq

/-- `φ_{p,ε}` has exponential type at most `π` when `φ` does. -/
theorem hasExpTypeLE_zeroSplit {φ : ℂ → ℂ} (hφ : HasExpTypeLE φ Real.pi) (t ε : ℝ) :
    HasExpTypeLE (zeroSplit φ t ε) Real.pi := by
  have hd := (hφ.dslope Real.pi_pos.le t).dslope Real.pi_pos.le t
  have h1 := hasExpTypeLE_quadratic 1 (-((t : ℂ) - ε)⁻¹) 0
  have h2 := hasExpTypeLE_quadratic 1 (-((t : ℂ) + ε)⁻¹) 0
  have h := ((h1.mul h2).mul hd).const_mul ((t : ℂ) ^ 2)
  rw [zero_add, zero_add] at h
  convert h using 1
  funext z
  simp only [zeroSplit]
  ring

/-- The modulus of `φ_{p,ε}` on the real line: for `ξ ≠ 0`,
`|φ_{p,ε}(t + ξ)| = |1 - ε²/ξ²| / (1 - ε²/t²) · |φ(t + ξ)|` (from (2.9)). -/
theorem norm_zeroSplit_ofReal_add {φ : ℂ → ℂ} {t ε ξ : ℝ} (ht : t ≠ 0) (htε : |ε| < |t|)
    (h0 : φ t = 0) (h1 : deriv φ t = 0) (hξ : ξ ≠ 0) :
    ‖zeroSplit φ t ε ((t + ξ : ℝ) : ℂ)‖ =
      |1 - ε ^ 2 / ξ ^ 2| / (1 - ε ^ 2 / t ^ 2) * ‖φ ((t + ξ : ℝ) : ℂ)‖ := by
  have hβ : 0 < 1 - ε ^ 2 / t ^ 2 := by
    have hlt : ε ^ 2 < t ^ 2 := sq_lt_sq.2 htε
    have ht2 : 0 < t ^ 2 := by positivity
    rw [sub_pos, div_lt_one ht2]
    exact hlt
  rw [zeroSplit_ofReal_add ht htε h0 h1 hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  rw [show (ξ ^ 2 - ε ^ 2) / (ξ ^ 2 * (1 - ε ^ 2 / t ^ 2)) =
      (1 - ε ^ 2 / ξ ^ 2) / (1 - ε ^ 2 / t ^ 2) by field_simp, abs_div, abs_of_pos hβ]

/-- `0 < 1 - ε²/t²` when `|ε| < |t|`. -/
theorem one_sub_sq_div_sq_pos {t ε : ℝ} (htε : |ε| < |t|) : 0 < 1 - ε ^ 2 / t ^ 2 := by
  have hlt : ε ^ 2 < t ^ 2 := sq_lt_sq.2 htε
  have ht2 : 0 < t ^ 2 := lt_of_le_of_lt (sq_nonneg ε) hlt
  rw [sub_pos, div_lt_one ht2]
  exact hlt

/-! ### Membership of `φ_{p,ε}` in `PW^p` -/

/-- Membership of `φ_{p,ε}` in `PW^p` (tex line 341). -/
theorem zeroSplitMem {p : ℝ} (hp : 0 < p) : ZeroSplitMemStatement p := by
  intro φ hφ t ε ht h0 h1 hε0 hεt
  have htε : |ε| < |t| := by rwa [abs_of_pos hε0]
  have hβ := one_sub_sq_div_sq_pos htε
  set zs := zeroSplit φ t ε
  have hzc : Continuous zs := (differentiable_zeroSplit hφ.1.1 t ε).continuous
  refine ⟨hasExpTypeLE_zeroSplit hφ.1 t ε, ?_⟩
  set K : ℝ := (1 + ε ^ 2) / (1 - ε ^ 2 / t ^ 2)
  have hK : 0 ≤ K := div_nonneg (by positivity) hβ.le
  set g : ℝ → ℝ := fun x ↦ K ^ p * ‖φ (x : ℂ)‖ ^ p +
    (Icc (t - 1) (t + 1)).indicator (fun x ↦ ‖zs (x : ℂ)‖ ^ p) x
  have hg : Integrable g :=
    (hφ.2.const_mul (K ^ p)).add
      ((continuous_norm_rpow hp hzc).integrableOn_Icc.integrable_indicator measurableSet_Icc)
  refine hg.mono' (continuous_norm_rpow hp hzc).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hKφ : 0 ≤ K ^ p * ‖φ (x : ℂ)‖ ^ p :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hx : x ∈ Icc (t - 1) (t + 1)
  · simp only [g, indicator_of_mem hx]
    linarith
  · simp only [g, indicator_of_notMem hx, add_zero]
    have hξ1 : 1 < |x - t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hξ0 : x - t ≠ 0 := fun h ↦ by rw [h, abs_zero] at hξ1; linarith
    have hn := norm_zeroSplit_ofReal_add (φ := φ) ht htε h0 h1 hξ0
    rw [add_sub_cancel] at hn
    have hsq : 1 ≤ (x - t) ^ 2 := by
      rw [← sq_abs]; nlinarith
    have hfac : |1 - ε ^ 2 / (x - t) ^ 2| / (1 - ε ^ 2 / t ^ 2) ≤ K := by
      refine div_le_div_of_nonneg_right ?_ hβ.le
      have h2 : ε ^ 2 / (x - t) ^ 2 ≤ ε ^ 2 := div_le_self (sq_nonneg ε) hsq
      have h3 : 0 ≤ ε ^ 2 / (x - t) ^ 2 := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [← Real.mul_rpow hK (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [hn]
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)

/-! ### The mass of `φ_{p,ε}` -/

/-- The mass of `φ_{p,ε}` after the translation `x = t + ξ`:
`‖φ_{p,ε}‖_p^p = (1 - ε²/t²)^{-p} ∫ |1 - ε²/ξ²|^p |φ(t + ξ)|^p dξ`, with an integrable
integrand. -/
theorem lpMass_zeroSplit {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {t ε : ℝ}
    (ht : t ≠ 0) (h0 : φ t = 0) (h1 : deriv φ t = 0) (hε0 : 0 < ε) (hεt : ε < |t|) :
    Integrable (fun ξ : ℝ ↦ |1 - ε ^ 2 / ξ ^ 2| ^ p * ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p) ∧
      lpMass p (zeroSplit φ t ε) =
        (∫ ξ : ℝ, |1 - ε ^ 2 / ξ ^ 2| ^ p * ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p) /
          (1 - ε ^ 2 / t ^ 2) ^ p := by
  have htε : |ε| < |t| := by rwa [abs_of_pos hε0]
  have hβ := one_sub_sq_div_sq_pos htε
  have hβp : 0 < (1 - ε ^ 2 / t ^ 2) ^ p := Real.rpow_pos_of_pos hβ p
  have hG : Integrable (fun ξ : ℝ ↦ ‖zeroSplit φ t ε ((t + ξ : ℝ) : ℂ)‖ ^ p) :=
    (zeroSplitMem hp φ hφ t ε ht h0 h1 hε0 hεt).2.comp_add_left t
  have hae : ∀ᵐ ξ : ℝ, ‖zeroSplit φ t ε ((t + ξ : ℝ) : ℂ)‖ ^ p =
      |1 - ε ^ 2 / ξ ^ 2| ^ p * ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p / (1 - ε ^ 2 / t ^ 2) ^ p := by
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    rw [norm_zeroSplit_ofReal_add ht htε h0 h1 hξ,
      Real.mul_rpow (div_nonneg (abs_nonneg _) hβ.le) (norm_nonneg _),
      Real.div_rpow (abs_nonneg _) hβ.le]
    ring
  have hint : Integrable (fun ξ : ℝ ↦ |1 - ε ^ 2 / ξ ^ 2| ^ p * ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p) := by
    refine (hG.const_mul ((1 - ε ^ 2 / t ^ 2) ^ p)).congr ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
    generalize (1 - ε ^ 2 / t ^ 2) ^ p = c at hβp ⊢
    field_simp
  refine ⟨hint, ?_⟩
  have hmass : lpMass p (zeroSplit φ t ε) =
      ∫ ξ : ℝ, ‖zeroSplit φ t ε ((t + ξ : ℝ) : ℂ)‖ ^ p :=
    (integral_add_left_eq_self (fun x : ℝ ↦ ‖zeroSplit φ t ε (x : ℂ)‖ ^ p) t).symm
  rw [hmass, integral_congr_ae hae, integral_div]

/-! ### The integrand of `I(m, p)` -/

/-- For `v ≠ 0`, `betaIntegrand m p v = (|1 - 1/v²|^p - 1) |v|^{mp}`. -/
theorem betaIntegrand_eq_of_ne (m : ℕ) (p : ℝ) {v : ℝ} (hv : v ≠ 0) :
    betaIntegrand m p v = (|1 - 1 / v ^ 2| ^ p - 1) * |v| ^ ((m : ℝ) * p) := by
  have hav : 0 < |v| := abs_pos.2 hv
  have hsq : |1 - 1 / v ^ 2| = |v ^ 2 - 1| / |v| ^ 2 := by
    rw [show 1 - 1 / v ^ 2 = (v ^ 2 - 1) / v ^ 2 by field_simp, abs_div, abs_pow]
  have h2 : |v| ^ (2 * p) = (|v| ^ 2) ^ p := by
    rw [← Real.rpow_natCast_mul hav.le]
    norm_num
  have hpow : |1 - 1 / v ^ 2| ^ p = |v ^ 2 - 1| ^ p / |v| ^ (2 * p) := by
    rw [hsq, Real.div_rpow (abs_nonneg _) (by positivity), h2]
  have hm : |v| ^ ((m : ℝ) * p) = |v| ^ (((m : ℝ) - 2) * p) * |v| ^ (2 * p) := by
    rw [← Real.rpow_add hav]
    ring_nf
  rw [betaIntegrand, hpow, hm]
  field_simp

/-- `betaIntegrand m p v ≤ 0` for `|v| ≥ 1`. -/
theorem betaIntegrand_nonpos {m : ℕ} {p v : ℝ} (hp : 0 < p) (hv : 1 ≤ |v|) :
    betaIntegrand m p v ≤ 0 := by
  have h2 : |v| ^ (2 * p) = (|v| ^ 2) ^ p := by
    rw [← Real.rpow_natCast_mul (abs_nonneg v)]
    norm_num
  have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v]
  have hle : |v ^ 2 - 1| ≤ |v| ^ 2 := by
    rw [sq_abs, abs_of_nonneg (by linarith)]
    linarith
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  rw [h2, sub_nonpos]
  exact Real.rpow_le_rpow (abs_nonneg _) hle hp.le

/-- In the case `m p = 1`: `betaIntegrand m p v ≤ -p / v` for `v ≥ 1` (Bernoulli's
inequality `(1 - u)^p ≤ 1 - p u`). -/
theorem betaIntegrand_le_of_mul_eq_one {m : ℕ} {p v : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hmp : (m : ℝ) * p = 1) (hv : 1 ≤ v) : betaIntegrand m p v ≤ -p * v⁻¹ := by
  have hv0 : 0 < v := by linarith
  rw [betaIntegrand_eq_of_ne m p hv0.ne', hmp, Real.rpow_one, abs_of_pos hv0]
  have hu1 : 1 / v ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hu : 0 ≤ 1 - 1 / v ^ 2 := by linarith
  rw [abs_of_nonneg hu]
  have hb := rpow_one_add_le_one_add_mul_self (s := -(1 / v ^ 2)) (p := p) (by linarith) hp.le
    hp1
  rw [← sub_eq_add_neg] at hb
  have h3 : ((1 - 1 / v ^ 2) ^ p - 1) * v ≤ (p * -(1 / v ^ 2)) * v :=
    mul_le_mul_of_nonneg_right (by linarith) hv0.le
  calc _ ≤ (p * -(1 / v ^ 2)) * v := h3
    _ = -p * v⁻¹ := by field_simp

/-- In the case `m p = 1` the truncated integral `∫_{-L}^{L} betaIntegrand` diverges like
`-p log L`. -/
theorem intervalIntegral_betaIntegrand_le {m : ℕ} {p L : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hp1 : p ≤ 1) (hmp : (m : ℝ) * p = 1) (hL : 1 ≤ L) :
    ∫ v in (-L)..L, betaIntegrand m p v ≤
      (∫ v in (-1 : ℝ)..1, betaIntegrand m p v) - p * Real.log L := by
  have hc := continuous_betaIntegrand_of_two_le hm hp
  have hii : ∀ a b : ℝ, IntervalIntegrable (betaIntegrand m p) volume a b :=
    fun a b ↦ hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-L) (-1)) (hii (-1) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (-1) 1) (hii 1 L)]
  have hneg : ∫ v in (-L)..(-1), betaIntegrand m p v ≤ 0 := by
    have := intervalIntegral.integral_mono_on (by linarith : -L ≤ -1) (hii (-L) (-1))
      (intervalIntegrable_const (c := (0 : ℝ))) fun v hv ↦ betaIntegrand_nonpos hp (by
        rw [abs_of_neg (by linarith [hv.2])]; linarith [hv.2])
    simpa using this
  have hpos : ∫ v in (1 : ℝ)..L, betaIntegrand m p v ≤ -p * Real.log L := by
    have hinv : IntervalIntegrable (fun v : ℝ ↦ -p * v⁻¹) volume 1 L := by
      refine (continuousOn_const.mul (continuousOn_inv₀.mono ?_)).intervalIntegrable
      intro v hv
      rw [uIcc_of_le hL] at hv
      exact (by linarith [hv.1] : (0 : ℝ) < v).ne'
    have := intervalIntegral.integral_mono_on hL (hii 1 L) hinv
      fun v hv ↦ betaIntegrand_le_of_mul_eq_one hp hp1 hmp hv.1
    rwa [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith),
      div_one] at this
  linarith

/-! ### Truncation and rescaling -/

/-- Dropping a region where an integrable function is nonpositive does not decrease its
integral: `∫ f ≤ ∫_{-R}^{R} f` if `f ≤ 0` on `|x| ≥ R`. -/
theorem integral_le_intervalIntegral_of_nonpos_of_le_abs {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Integrable f) (hneg : ∀ x, R ≤ |x| → f x ≤ 0) :
    ∫ x, f x ≤ ∫ x in (-R)..R, f x := by
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -R) (b := R)) hf]
  have : ∫ x in (Ioc (-R) R)ᶜ, f x ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioc.compl fun x hx ↦ by
      refine hneg x ?_
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  linarith

/-- The rescaling `ξ = ε v` of the inner integral of (2.10)–(2.11):
`∫_{-εL}^{εL} (|1 - ε²/ξ²|^p - 1) |ξ|^{mp} a(ξ) dξ = ε^{mp+1} ∫_{-L}^{L} I_{m,p}(v) a(εv) dv`,
where `I_{m,p} = betaIntegrand m p`. -/
theorem intervalIntegral_zeroSplit_rescale (m : ℕ) (p : ℝ) {ε : ℝ} (hε : 0 < ε) (L : ℝ)
    (a : ℝ → ℝ) :
    ∫ ξ in (-(ε * L))..(ε * L), (|1 - ε ^ 2 / ξ ^ 2| ^ p - 1) * (|ξ| ^ ((m : ℝ) * p) * a ξ) =
      ε ^ ((m : ℝ) * p + 1) * ∫ v in (-L)..L, betaIntegrand m p v * a (ε * v) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun ξ ↦ (|1 - ε ^ 2 / ξ ^ 2| ^ p - 1) * (|ξ| ^ ((m : ℝ) * p) * a ξ)) hε.ne'
    (a := -L) (b := L)
  simp only [mul_neg, smul_eq_mul] at h
  have h2 : ∫ v in (-L)..L,
      (|1 - ε ^ 2 / (ε * v) ^ 2| ^ p - 1) * (|ε * v| ^ ((m : ℝ) * p) * a (ε * v)) =
      ε ^ ((m : ℝ) * p) * ∫ v in (-L)..L, betaIntegrand m p v * a (ε * v) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with v hv _
    rw [betaIntegrand_eq_of_ne m p hv, show ε ^ 2 / (ε * v) ^ 2 = 1 / v ^ 2 by field_simp,
      abs_mul, abs_of_pos hε, Real.mul_rpow hε.le (abs_nonneg _)]
    ring
  rw [h2] at h
  rw [Real.rpow_add hε, Real.rpow_one]
  field_simp at h ⊢
  linarith

/-! ### The small-`ε` expansion -/

/-- `m ≥ 2` and `m p ≤ 1` force `p ≤ 1`. -/
theorem le_one_of_two_le_of_mul_le_one {m : ℕ} {p : ℝ} (hm : 2 ≤ m)
    (hmp : (m : ℝ) * p ≤ 1) : p ≤ 1 := by
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- Choice of the truncation length `L`: the truncated integral `I_L = ∫_{-L}^{L} I_{m,p}` is
negative, and the leading term `ε^{mp+1} c I_L / 2` dominates `K₀ ε²` for small `ε`. For
`m p < 1` this uses `I(m, p) < 0` (`BetaNegStatement`, which also forces the integrability of
`I_{m,p}`); for `m p = 1` it uses `I_L ≤ I_1 - p log L` and takes `L` large. -/
theorem exists_betaIntegrand_truncation {m : ℕ} {p c K₀ : ℝ} (hm : 2 ≤ m) (hp : 0 < p)
    (hmp : (m : ℝ) * p ≤ 1) (hB : BetaNegStatement) (hc : 0 < c) (hK₀ : 0 ≤ K₀) :
    ∃ L : ℝ, 1 ≤ L ∧ (∫ v in (-L)..L, betaIntegrand m p v) < 0 ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ ((m : ℝ) * p + 1) *
        (c * (∫ v in (-L)..L, betaIntegrand m p v) / 2) + K₀ * ε ^ 2 ≤ 0 := by
  have hp1 := le_one_of_two_le_of_mul_le_one hm hmp
  rcases hmp.lt_or_eq with hlt | heq
  · have hneg := hB m p hm hp hlt
    have hint : Integrable (betaIntegrand m p) := by
      by_contra hni
      exact hneg.ne (integral_undef hni)
    have htend := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    obtain ⟨L, hL, hL1⟩ :=
      ((htend.eventually (gt_mem_nhds hneg)).and (eventually_ge_atTop 1)).exists
    simp only [id_eq] at hL
    refine ⟨L, hL1, hL, ?_⟩
    set I := ∫ v in (-L)..L, betaIntegrand m p v
    have hs : 0 < 1 - (m : ℝ) * p := by linarith
    have hcI : 0 < -(c * I / 2) := by nlinarith
    have h0 : Tendsto (fun ε : ℝ ↦ K₀ * ε ^ (1 - (m : ℝ) * p)) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 _ (Or.inr hs.le)).tendsto).const_mul K₀
      rw [Real.zero_rpow hs.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h0.eventually (gt_mem_nhds hcI), self_mem_nhdsWithin] with ε hε hε0
    have hε0' : (0 : ℝ) < ε := hε0
    have hε2 : ε ^ 2 = ε ^ ((m : ℝ) * p + 1) * ε ^ (1 - (m : ℝ) * p) := by
      rw [← Real.rpow_add hε0',
        show (m : ℝ) * p + 1 + (1 - (m : ℝ) * p) = (2 : ℕ) by push_cast; ring, Real.rpow_natCast]
    rw [hε2]
    have hpos : 0 < ε ^ ((m : ℝ) * p + 1) := Real.rpow_pos_of_pos hε0' _
    nlinarith
  · set B₁ := ∫ v in (-1 : ℝ)..1, betaIntegrand m p v
    set T := max 0 (B₁ + 2 * K₀ / c + 1)
    have hT : 0 ≤ T := le_max_left _ _
    have hT' : B₁ + 2 * K₀ / c + 1 ≤ T := le_max_right _ _
    have hL1 : 1 ≤ Real.exp (T / p) := Real.one_le_exp (div_nonneg hT hp.le)
    have hI := intervalIntegral_betaIntegrand_le hm hp hp1 heq hL1
    rw [Real.log_exp, mul_div_cancel₀ _ hp.ne'] at hI
    set L := Real.exp (T / p)
    set I := ∫ v in (-L)..L, betaIntegrand m p v
    have h2K : 0 ≤ 2 * K₀ / c := div_nonneg (by linarith) hc.le
    have hI2 : I ≤ -(2 * K₀ / c) - 1 := by linarith
    have hcI : c * I ≤ -(2 * K₀) - c := by
      have := mul_le_mul_of_nonneg_left hI2 hc.le
      have e : c * (-(2 * K₀ / c) - 1) = -(2 * K₀) - c := by field_simp
      linarith
    refine ⟨L, hL1, by linarith, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [heq, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith [sq_nonneg ε]

/-- The small-`ε` expansion of Lemma 2.3 (tex lines 344–374), in the form needed: some
`φ_{p,ε}`, `0 < ε < |t|`, lies in `PW^p` and has strictly smaller mass than `φ`. -/
theorem zeroSplitDecrease {p : ℝ} (hp : 0 < p) (hB : BetaNegStatement) :
    ZeroSplitDecreaseStatement p := by
  intro φ hφ t m ht hm hzo hmp
  obtain ⟨h0, h1⟩ := hzo.eq_zero_and_deriv_eq_zero hm
  obtain ⟨g, hg, hgt, hfg⟩ := hzo
  have hp1 := le_one_of_two_le_of_mul_le_one hm hmp
  set c := ‖g t‖ ^ p
  have hc : 0 < c := Real.rpow_pos_of_pos (norm_pos_iff.2 hgt) p
  set a : ℝ → ℝ := fun ξ ↦ ‖g ((t + ξ : ℝ) : ℂ)‖ ^ p
  have ha : Continuous a :=
    (continuous_norm_rpow hp hg.continuous).comp (continuous_const.add continuous_id)
  have ha0 : a 0 = c := by simp [a, c]
  set F : ℝ → ℝ := fun ξ ↦ ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p
  have hF : ∀ ξ, F ξ = |ξ| ^ ((m : ℝ) * p) * a ξ := by
    intro ξ
    simp only [F, a]
    rw [hfg, norm_mul, norm_pow,
      show ((t + ξ : ℝ) : ℂ) - (t : ℂ) = (ξ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast_mul (abs_nonneg _)]
  have hFint : Integrable F := hφ.2.comp_add_left t
  have hFM : ∫ ξ, F ξ = lpMass p φ :=
    integral_add_left_eq_self (fun x : ℝ ↦ ‖φ (x : ℂ)‖ ^ p) t
  set M := lpMass p φ
  have hM0 : 0 ≤ M := lpMass_nonneg p φ
  obtain ⟨L, hL1, hIL, hev⟩ :=
    exists_betaIntegrand_truncation hm hp hmp hB hc (div_nonneg hM0 (sq_nonneg t))
  set I := ∫ v in (-L)..L, betaIntegrand m p v
  set K : ℝ → ℝ := fun ε ↦ ∫ v in (-L)..L, betaIntegrand m p v * a (ε * v)
  have hKc : Continuous K :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_betaIntegrand_of_two_le hm hp).comp continuous_snd).mul
        (ha.comp (continuous_fst.mul continuous_snd))) (-L) L
  have hK0 : K 0 = c * I := by
    simp only [K, zero_mul, ha0]
    rw [intervalIntegral.integral_mul_const, mul_comm]
  have hKev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ε < c * I / 2 := by
    have hlt : K 0 < c * I / 2 := by rw [hK0]; nlinarith
    exact ((hKc.tendsto 0).eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
  have htpos : 0 < |t| := abs_pos.2 ht
  obtain ⟨ε, ⟨hKε, hfin⟩, hε0, hεt⟩ := ((hKev.and hev).and (Ioo_mem_nhdsGT htpos)).exists
  refine ⟨ε, hε0, hεt, zeroSplitMem hp φ hφ t ε ht h0 h1 hε0 hεt, ?_⟩
  obtain ⟨huF, hmass⟩ := lpMass_zeroSplit hp hφ ht h0 h1 hε0 hεt
  have htε : |ε| < |t| := by rwa [abs_of_pos hε0]
  have hβ := one_sub_sq_div_sq_pos htε
  have hβ1 : 1 - ε ^ 2 / t ^ 2 ≤ 1 := by
    have : 0 ≤ ε ^ 2 / t ^ 2 := by positivity
    linarith
  have hβp : 1 - ε ^ 2 / t ^ 2 ≤ (1 - ε ^ 2 / t ^ 2) ^ p := by
    have := Real.rpow_le_rpow_of_exponent_ge hβ hβ1 hp1
    rwa [Real.rpow_one] at this
  set u : ℝ → ℝ := fun ξ ↦ |1 - ε ^ 2 / ξ ^ 2| ^ p
  have huF' : Integrable fun ξ ↦ u ξ * F ξ := huF
  have hD : ∫ ξ, (u ξ * F ξ - F ξ) ≤ ε ^ ((m : ℝ) * p + 1) * K ε := by
    have hneg : ∀ ξ, ε * L ≤ |ξ| → u ξ * F ξ - F ξ ≤ 0 := by
      intro ξ hξ
      have hεξ : ε ≤ |ξ| := le_trans (le_mul_of_one_le_right hε0.le hL1) hξ
      have hq : ε ^ 2 / ξ ^ 2 ≤ 1 := by
        rw [← sq_abs ξ, div_le_one (by nlinarith)]
        nlinarith
      have hq0 : 0 ≤ ε ^ 2 / ξ ^ 2 := by positivity
      have hu1 : u ξ ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) (by rw [abs_of_nonneg (by linarith)]; linarith) hp.le
      have hF0 : 0 ≤ F ξ := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith
    calc ∫ ξ, (u ξ * F ξ - F ξ)
        ≤ ∫ ξ in (-(ε * L))..(ε * L), (u ξ * F ξ - F ξ) :=
          integral_le_intervalIntegral_of_nonpos_of_le_abs (by positivity) (huF'.sub hFint) hneg
      _ = ∫ ξ in (-(ε * L))..(ε * L),
            (|1 - ε ^ 2 / ξ ^ 2| ^ p - 1) * (|ξ| ^ ((m : ℝ) * p) * a ξ) := by
          refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
          simp only [u]
          rw [hF ξ]
          ring
      _ = ε ^ ((m : ℝ) * p + 1) * K ε := intervalIntegral_zeroSplit_rescale m p hε0 L a
  have hint : ∫ ξ, (u ξ * F ξ - F ξ) = (∫ ξ, u ξ * F ξ) - M := by
    rw [integral_sub huF' hFint, hFM]
  have hεpos : 0 < ε ^ ((m : ℝ) * p + 1) := Real.rpow_pos_of_pos hε0 _
  have hKε' : ε ^ ((m : ℝ) * p + 1) * K ε < ε ^ ((m : ℝ) * p + 1) * (c * I / 2) :=
    mul_lt_mul_of_pos_left hKε hεpos
  have hmain : (∫ ξ, u ξ * F ξ) < (1 - ε ^ 2 / t ^ 2) * M := by
    have e : (1 - ε ^ 2 / t ^ 2) * M = M - M / t ^ 2 * ε ^ 2 := by ring
    rw [e]
    linarith
  have hlhs : (∫ ξ : ℝ, |1 - ε ^ 2 / ξ ^ 2| ^ p * ‖φ ((t + ξ : ℝ) : ℂ)‖ ^ p) =
      ∫ ξ, u ξ * F ξ := rfl
  rw [hmass, hlhs, div_lt_iff₀ (Real.rpow_pos_of_pos hβ p)]
  calc _ < (1 - ε ^ 2 / t ^ 2) * M := hmain
    _ ≤ (1 - ε ^ 2 / t ^ 2) ^ p * M := mul_le_mul_of_nonneg_right hβp hM0
    _ = M * (1 - ε ^ 2 / t ^ 2) ^ p := mul_comm _ _

/-! ### Real zeros -/

/-- An entire function that is real on `ℝ` satisfies `conj (φ (conj z)) = φ z` (identity
theorem). -/
theorem conj_conj_eq_of_im_eq_zero {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hre : ∀ x : ℝ, (φ x).im = 0) (z : ℂ) :
    (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z := by
  have hc : Differentiable ℂ fun z ↦ (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) := fun z ↦ by
    simpa [Function.comp_def] using (hφ ((starRingEnd ℂ) z)).conj_conj
  have hlim : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · simpa using hx
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (starRingEnd ℂ) (φ ((starRingEnd ℂ) w)) = φ w :=
    hlim.frequently (Frequently.of_forall fun x ↦ by
      rw [Complex.conj_ofReal]
      exact Complex.conj_eq_iff_im.2 (hre x))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun w _ ↦ hc.analyticAt w)
    (fun w _ ↦ hφ.analyticAt w) isPreconnected_univ (mem_univ 0) hfreq (mem_univ z)

/-- The zeros of an extremal function are real ([BCOS, Lemma 3.2], first part): if
`φ(a + ib) = 0` with `b ≠ 0`, then also `φ(a - ib) = 0`, `φ = ((z-a)² + b²) φ₂`, and
`ψ = ((z-a)² + b² - δ z²) φ₂` with `δ = b² / (2(a² + b²))` is admissible with `|ψ| ≤ |φ|` on
`ℝ`, strictly where `x ≠ 0` and `φ(x) ≠ 0`. -/
theorem realZeros {p : ℝ} (hp : 0 < p) : RealZerosStatement p := by
  intro φ h w hw
  by_contra hb
  have hφd : Differentiable ℂ φ := h.1.1.1.1
  have hconj := conj_conj_eq_of_im_eq_zero hφd (h.im_eq_zero hp)
  have hw' : φ ((starRingEnd ℂ) w) = 0 := by
    have := hconj ((starRingEnd ℂ) w)
    rw [Complex.conj_conj, hw, map_zero] at this
    exact this.symm
  have hne : (starRingEnd ℂ) w ≠ w := fun h' ↦ hb (Complex.conj_eq_iff_im.1 h')
  set φ₂ := dslope (dslope φ w) ((starRingEnd ℂ) w)
  have hfac : ∀ z, φ z = (z - w) * (z - (starRingEnd ℂ) w) * φ₂ z := by
    intro z
    have e1 := sub_smul_dslope φ w z
    have e2 := sub_smul_dslope (dslope φ w) ((starRingEnd ℂ) w) z
    have e3 : dslope φ w ((starRingEnd ℂ) w) = 0 := by
      rw [dslope_of_ne _ hne, slope_def_field, hw, hw', sub_zero, zero_div]
    rw [hw, sub_zero, smul_eq_mul] at e1
    rw [e3, sub_zero, smul_eq_mul] at e2
    rw [← e1, ← e2]
    ring
  have hq : ∀ z : ℂ, (z - w) * (z - (starRingEnd ℂ) w) = (z - w.re) ^ 2 + w.im ^ 2 := by
    intro z
    have hw_eq : w = w.re + w.im * I := (Complex.re_add_im w).symm
    have hcw : (starRingEnd ℂ) w = w.re - w.im * I := by
      apply Complex.ext <;> simp
    linear_combination (-(z - (starRingEnd ℂ) w)) * hw_eq + (-(z - w.re - w.im * I)) * hcw +
      (-(w.im : ℂ) ^ 2) * Complex.I_sq
  have hb2 : 0 < w.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb))
  have hab : 0 < 2 * (w.re ^ 2 + w.im ^ 2) :=
    mul_pos two_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hb2)
  set δ : ℝ := w.im ^ 2 / (2 * (w.re ^ 2 + w.im ^ 2))
  have hδ : 0 < δ := div_pos hb2 hab
  set ψ : ℂ → ℂ := fun z ↦ ((z - w.re) ^ 2 + w.im ^ 2 - δ * z ^ 2) * φ₂ z
  have hφ₂type : HasExpTypeLE φ₂ Real.pi :=
    (h.1.1.1.dslope Real.pi_pos.le w).dslope Real.pi_pos.le _
  have hψtype : HasExpTypeLE ψ Real.pi := by
    have h2 := (hasExpTypeLE_quadratic ((w.re : ℂ) ^ 2 + (w.im : ℂ) ^ 2) (-2 * w.re)
      (1 - δ)).mul hφ₂type
    rw [zero_add] at h2
    convert h2 using 1
    funext z
    simp only [ψ]
    ring
  have hψ0 : ψ 0 = 1 := by
    simp only [ψ]
    rw [← h.1.2, hfac 0, hq 0]
    ring
  have hφx : ∀ x : ℝ, ‖φ x‖ = ((x - w.re) ^ 2 + w.im ^ 2) * ‖φ₂ x‖ := by
    intro x
    rw [hfac, hq, norm_mul,
      show ((x : ℂ) - w.re) ^ 2 + (w.im : ℂ) ^ 2 = (((x - w.re) ^ 2 + w.im ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hψx : ∀ x : ℝ, ‖ψ x‖ = |(x - w.re) ^ 2 + w.im ^ 2 - δ * x ^ 2| * ‖φ₂ x‖ := by
    intro x
    simp only [ψ]
    rw [norm_mul, show ((x : ℂ) - w.re) ^ 2 + (w.im : ℂ) ^ 2 - (δ : ℂ) * (x : ℂ) ^ 2 =
      (((x - w.re) ^ 2 + w.im ^ 2 - δ * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hkey : ∀ x : ℝ, |(x - w.re) ^ 2 + w.im ^ 2 - δ * x ^ 2| ≤ (x - w.re) ^ 2 + w.im ^ 2 ∧
      (x ≠ 0 → |(x - w.re) ^ 2 + w.im ^ 2 - δ * x ^ 2| < (x - w.re) ^ 2 + w.im ^ 2) := by
    intro x
    have h1 : δ * x ^ 2 ≤ ((x - w.re) ^ 2 + w.im ^ 2) / 2 := by
      simp only [δ]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hab (by norm_num)]
      nlinarith [sq_nonneg (w.re * (x - w.re) - w.im ^ 2)]
    have h2 : 0 ≤ δ * x ^ 2 := by positivity
    have hq0 : 0 ≤ (x - w.re) ^ 2 + w.im ^ 2 := by positivity
    rw [abs_of_nonneg (by linarith [hq0])]
    refine ⟨by linarith, fun hx ↦ ?_⟩
    have : 0 < δ * x ^ 2 :=
      mul_pos hδ (lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 hx)))
    linarith
  have hψc : Continuous ψ := hψtype.1.continuous
  have hle : ∀ x : ℝ, ‖ψ x‖ ^ p ≤ ‖φ x‖ ^ p := fun x ↦ by
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [hψx, hφx]
    exact mul_le_mul_of_nonneg_right (hkey x).1 (norm_nonneg _)
  have hψint : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ p) :=
    h.1.1.2.mono' (continuous_norm_rpow hp hψc).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hle x)
  have hadm : ψ ∈ Admissible p := ⟨⟨hψtype, hψint⟩, hψ0⟩
  have hmass := h.2 ψ hadm
  have hzero : ∫ y : ℝ, (‖φ y‖ ^ p - ‖ψ y‖ ^ p) = 0 := by
    rw [integral_sub h.1.1.2 hψint]
    have := integral_mono hψint h.1.1.2 hle
    exact le_antisymm (by unfold lpMass at hmass; linarith) (by linarith)
  have hEq : ∀ x : ℝ, ‖φ x‖ ^ p - ‖ψ x‖ ^ p = 0 := eq_zero_of_integral_eq_zero
    ((continuous_norm_rpow hp hφd.continuous).sub (continuous_norm_rpow hp hψc))
    (fun y ↦ sub_nonneg.2 (hle y)) (h.1.1.2.sub hψint) hzero
  obtain ⟨x, hφx0, hx0⟩ : ∃ x : ℝ, φ x ≠ 0 ∧ x ≠ 0 := by
    have hcont : ContinuousAt (fun x : ℝ ↦ φ x) 0 :=
      (hφd.continuous.comp continuous_ofReal).continuousAt
    have hev : ∀ᶠ x : ℝ in 𝓝 0, φ (x : ℂ) ≠ 0 :=
      hcont.eventually_ne (show φ ((0 : ℝ) : ℂ) ≠ 0 by simp [h.1.2])
    exact ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ) (a := 0))).exists
  have hφ₂x : φ₂ x ≠ 0 := fun h0 ↦ hφx0 (by rw [hfac, h0, mul_zero])
  have hlt : ‖ψ x‖ < ‖φ x‖ := by
    rw [hψx, hφx]
    exact mul_lt_mul_of_pos_right ((hkey x).2 hx0) (norm_pos_iff.2 hφ₂x)
  have := Real.rpow_lt_rpow (norm_nonneg _) hlt hp
  linarith [hEq x]

/-! ### The enumeration of the positive zeros -/

/-- The real zeros of an entire function with `φ 0 ≠ 0` in a compact subset of `ℝ` are finitely
many (otherwise they accumulate and `φ ≡ 0` by the identity theorem). -/
theorem finite_real_zeros_of_isCompact {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0)
    {K : Set ℝ} (hK : IsCompact K) : {x : ℝ | x ∈ K ∧ φ x = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun y hy ↦ hy.1
  rw [accPt_iff_frequently] at hx
  have hfreq : ∃ᶠ z in 𝓝[≠] (x : ℂ), φ z = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact (continuous_ofReal.tendsto x).frequently
      (hx.mono fun y hy ↦ ⟨hy.2.2, by simpa [Complex.ofReal_inj] using hy.1⟩)
  exact h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ ↦ hφ.analyticAt z) isPreconnected_univ (mem_univ _) hfreq (mem_univ 0))

/-- If `n_+(R) / R → 1`, the positive zeros are unbounded. -/
theorem exists_zero_gt_of_tendsto {φ : ℂ → ℂ}
    (hD : Tendsto (fun R : ℝ ↦ (zeroCountPos φ R : ℝ) / R) atTop (𝓝 1)) (s : ℝ) :
    ∃ t : ℝ, s < t ∧ 0 < t ∧ φ t = 0 := by
  by_contra! hcon
  set B := max s 0
  have hconst : ∀ R, B ≤ R → zeroCountPos φ R = zeroCountPos φ B := by
    intro R hR
    unfold zeroCountPos
    congr 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, -, hx⟩
      refine ⟨hx0, ?_, hx⟩
      by_contra hxs
      exact hcon x (lt_of_le_of_lt (le_max_left s 0) (not_le.1 hxs)) hx0 hx
    · rintro ⟨hx0, hxB, hx⟩
      exact ⟨hx0, hxB.trans hR, hx⟩
  have h2 : Tendsto (fun R : ℝ ↦ (zeroCountPos φ R : ℝ) / R) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ ↦ (zeroCountPos φ B : ℝ) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop B] with R hR
    rw [hconst R hR]
  exact one_ne_zero (tendsto_nhds_unique hD h2)

/-- The next zero: if the zeros are unbounded above and finite on compact sets, then for every
`s` the zeros `t > s` have a least element. -/
theorem exists_isLeast_zero_gt {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0)
    (hex : ∀ s : ℝ, ∃ t : ℝ, s < t ∧ φ t = 0) (s : ℝ) :
    ∃ t : ℝ, IsLeast {t : ℝ | s < t ∧ φ t = 0} t := by
  obtain ⟨t₀, hst₀, ht₀⟩ := hex s
  have hfin := finite_real_zeros_of_isCompact hφ h0 (isCompact_Icc (a := s) (b := t₀))
  set S := {x : ℝ | x ∈ Icc s t₀ ∧ φ x = 0} ∩ {x | s < x}
  obtain ⟨t₁, ht₁S, hmin⟩ := Set.exists_min_image S id (hfin.subset inter_subset_left)
    ⟨t₀, ⟨⟨⟨hst₀.le, le_rfl⟩, ht₀⟩, hst₀⟩⟩
  refine ⟨t₁, ⟨ht₁S.2, ht₁S.1.2⟩, fun x hx ↦ ?_⟩
  by_cases hxt : x ≤ t₀
  · exact hmin x ⟨⟨⟨hx.1.le, hxt⟩, hx.2⟩, hx.1⟩
  · exact ht₁S.1.1.2.trans (not_le.1 hxt).le

/-- Existence of the enumeration `τ_1 < τ_2 < ⋯` of the positive zeros of an extremal function
(tex line 192), from the density statement (2.7) (infinitely many positive zeros) and the
finiteness of the zeros on bounded intervals. -/
theorem zeroEnumerationExists_of {p : ℝ} (hp : 0 < p) (hD : ZeroDensityStatement p) :
    ZeroEnumerationExistsStatement p := by
  -- The construction does not need `0 < p` (the planned signature carries it); it is recorded
  -- in the proof term so that the hypothesis is not reported as unused.
  have := hp
  intro φ h
  have hφ : Differentiable ℂ φ := h.1.1.1.1
  have h0 : φ 0 ≠ 0 := by rw [h.1.2]; exact one_ne_zero
  have hex : ∀ s : ℝ, ∃ t : ℝ, s < t ∧ φ t = 0 := fun s ↦ by
    obtain ⟨t, hst, -, ht⟩ := exists_zero_gt_of_tendsto (hD φ h).1 s
    exact ⟨t, hst, ht⟩
  choose next hnext using exists_isLeast_zero_gt hφ h0 hex
  set τ : ℕ → ℝ := fun n ↦ next^[n] 0
  have hτs : ∀ n, τ (n + 1) = next (τ n) := fun n ↦ Function.iterate_succ_apply' next n 0
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hτs]
    exact (hnext _).1.1
  have hτ0 : τ 0 = 0 := rfl
  have henum : ZeroEnumeration φ τ := by
    refine ⟨hτ0, hmono, fun n hn ↦ ?_, fun t ht hφt ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hτs]
      exact (hnext _).1.2
    · have hexn : ∃ n, t ≤ τ n := by
        by_contra! hlt
        have hinj : Function.Injective fun n ↦ τ (n + 1) :=
          hmono.injective.comp (add_left_injective 1)
        refine (Set.infinite_range_of_injective hinj).not_finite
          ((finite_real_zeros_of_isCompact hφ h0 (isCompact_Icc (a := 0) (b := t))).subset ?_)
        rintro _ ⟨n, rfl⟩
        refine ⟨⟨?_, (hlt (n + 1)).le⟩, ?_⟩
        · change 0 ≤ τ (n + 1)
          rw [← hτ0]
          exact (hmono (Nat.succ_pos n)).le
        · change φ (τ (n + 1) : ℂ) = 0
          rw [hτs]
          exact (hnext _).1.2
      classical
      have hN0 : Nat.find hexn ≠ 0 := by
        intro hN
        have := Nat.find_spec hexn
        rw [hN, hτ0] at this
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hlt : τ k < t := not_le.1 (Nat.find_min hexn (by omega))
      have hle : t ≤ τ (k + 1) := by
        have := Nat.find_spec hexn
        rwa [hk] at this
      refine ⟨k + 1, by omega, le_antisymm ?_ hle⟩
      rw [hτs]
      exact (hnext (τ k)).2 ⟨hlt, hφt⟩
  exact ⟨τ, henum, ZeroEnumeration.tendsto_atTop hφ h0 henum⟩

/-! ### Assembly -/

/-- Lemma 2.3, first part (`u:lem:zeros`): the zeros of an extremal function are real and
simple, given the multiplicity bound [BCOS, Lemma 3.2]. -/
theorem simpleZeros {p : ℝ} (hp : 0 < p) (hM : MultiplicityBoundInput p) :
    SimpleZerosStatement p :=
  simpleZeros_of (realZeros hp) hM zeroOrder (zeroSplitDecrease hp betaNeg)

/-- The interface `RealSimpleZeros` for an extremal function. -/
theorem realSimpleZeros {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hM : MultiplicityBoundInput p)
    (h : IsExtremal p φ) : RealSimpleZeros φ :=
  simpleZeros hp hM φ h

/-- Equation (2.7) (`eq:LC`): `n_±(R) / R → 1`, from the Cartwright–Levinson input. -/
theorem zeroDensity {p : ℝ} (hp : 0 < p) (hM : MultiplicityBoundInput p)
    (hCL : CartwrightLevinsonInput) : ZeroDensityStatement p :=
  zeroDensity_of hp hCL (simpleZeros hp hM)

end PWExtremals
