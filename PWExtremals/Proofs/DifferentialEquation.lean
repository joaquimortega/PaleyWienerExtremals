/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.DifferentialEquation
public import PWExtremals.Proofs.CauchyTransform
public import PWExtremals.Proofs.LocalMaximal

/-!
# Proofs for `DifferentialEquation` (Lemma 3.1)

Proofs of the planned statements of `PWExtremals.DifferentialEquation`.

* `linearZeroCountOfDensity`: the bridge from the density limits (2.7) to the linear zero
  count `n(R) = O(1 + R)`.
* `partialFractionSummability`: the Tonelli bound after (3.5). Near a zero `t` the local Hölder
  bound (2.6) (`localHolder_of`) is used, away from it the local bound (2.5) and the splitting
  `1/(ab) ≤ 2 T^{-1/2} (a^{-3/2} + b^{-3/2})`; each term is `O((1 + |t|)^{-3/2})`, and the sum
  over the zeros converges by dyadic blocks (`summable_one_add_abs_rpow_of_linearZeroCount`).
* `integrationByParts`: (3.4), by the off-countable fundamental theorem of calculus on `[-R, R]`
  (`|φ|^p` need not be differentiable at the zeros when `p ≤ 1`) and `R → ∞`; the absolute
  convergence comes from the Hadamard expansion (3.5) and the Tonelli bound.
* `zeroTermIdentity`: the contribution of one zero (one use of the orthogonality relation
  (1.2), together with `∫ |φ|^p = 𝓜_p` and (3.11)).
* `differentialEquation`: Lemma 3.1, assembled in `differentialEquation_of_statements` from
  (3.3) (`hasDerivAt_cauchyG`), the three statements above and the Hadamard expansion at `z`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace DifferentialEquationAux

/-- If `n(R)/R → 1`, then `n(R) ≤ n(R₀) + 2R` for every natural `R`, for some natural `R₀`,
provided `n` is monotone on the naturals. -/
theorem exists_le_add_two_mul {n : ℝ → ℕ} (hn : Tendsto (fun R : ℝ ↦ (n R : ℝ) / R) atTop (𝓝 1))
    (hmono : ∀ R S : ℕ, R ≤ S → n R ≤ n S) :
    ∃ R₀ : ℕ, ∀ R : ℕ, (n R : ℝ) ≤ n R₀ + 2 * R := by
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hn.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨⌈max R₁ 1⌉₊, fun R ↦ ?_⟩
  rcases le_total R ⌈max R₁ 1⌉₊ with h | h
  · have := hmono R _ h
    have h2 : (0 : ℝ) ≤ 2 * R := by positivity
    exact_mod_cast (Nat.cast_le.2 this).trans (le_add_of_nonneg_right h2)
  · have hR : max R₁ 1 ≤ (R : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h)
    have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
    have h1 := hR₁ R ((le_max_left _ _).trans hR)
    rw [div_lt_iff₀ hR0] at h1
    have : (0 : ℝ) ≤ n ⌈max R₁ 1⌉₊ := Nat.cast_nonneg _
    linarith

/-- The real zero set is countable under a linear zero count (it is a countable union of
finite sets). -/
theorem countable_zeroSet_of_linearZeroCount {φ : ℂ → ℂ} (h : LinearZeroCountStatement φ) :
    {t : ℝ | φ t = 0}.Countable := by
  obtain ⟨C, hC⟩ := h
  have hU : {t : ℝ | φ t = 0} = ⋃ R : ℕ, {t : ℝ | φ t = 0 ∧ |t| ≤ R} := by
    refine Set.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨R, hR⟩ := exists_nat_ge |t|
      exact mem_iUnion.2 ⟨R, ht, hR⟩
    · obtain ⟨R, hR⟩ := mem_iUnion.1 ht
      exact hR.1
  rw [hU]
  exact countable_iUnion fun R ↦ (Set.finite_of_encard_le_coe (hC R)).countable

/-- The norm of the summand `|φ|^p / (x - z) · x / (t (x - t))` of the double sum/integral in
Lemma 3.1. -/
theorem norm_zeroTerm_integrand (p : ℝ) (φ : ℂ → ℂ) (z : ℂ) (t x : ℝ) :
    ‖((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t)))‖ =
      ‖φ x‖ ^ p * |x / (t * (x - t))| / ‖(x : ℂ) - z‖ := by
  have h : (x : ℂ) / ((t : ℂ) * ((x : ℂ) - t)) = ((x / (t * (x - t)) : ℝ) : ℂ) := by push_cast; rfl
  rw [h, norm_mul, norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  ring

/-- The summand `|φ|^p / (x - z) · x / (t (x - t))` is measurable in `x`. -/
theorem measurable_zeroTerm_integrand {p : ℝ} {φ : ℂ → ℂ} (hφ : Continuous φ) (z : ℂ) (t : ℝ) :
    Measurable fun x : ℝ ↦
      ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t))) := by
  have hφm : Measurable fun x : ℝ ↦ φ x := (hφ.comp continuous_ofReal).measurable
  have h1 : Measurable fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (hφm.norm.pow_const p)
  exact (h1.div (Complex.measurable_ofReal.sub_const z)).mul
    (Complex.measurable_ofReal.div (measurable_const.mul (Complex.measurable_ofReal.sub_const _)))

/-- Dyadic summation over the real zeros: under a linear zero count,
`∑_t (1 + |t|)^{-3/2} < ∞`. The shell `2^k ≤ 1 + |t| < 2^{k+1}` contains at most
`C (2^{k+1} + 1)` zeros, each contributing at most `2^{-3k/2}`. -/
theorem summable_one_add_abs_rpow_of_linearZeroCount {φ : ℂ → ℂ}
    (h : LinearZeroCountStatement φ) :
    Summable fun t : {t : ℝ // φ t = 0} ↦ (1 + |(t : ℝ)|) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, hC⟩ := h
  set Z := {t : ℝ // φ t = 0}
  set F : Z → ℝ := fun t ↦ (1 + |(t : ℝ)|) ^ (-(3 / 2) : ℝ)
  have hF0 : ∀ t, 0 ≤ F t := fun t ↦ Real.rpow_nonneg (by positivity) _
  set k : Z → ℕ := fun t ↦ ⌊Real.logb 2 (1 + |(t : ℝ)|)⌋₊
  have hlog0 : ∀ t : Z, 0 ≤ Real.logb 2 (1 + |(t : ℝ)|) := fun t ↦
    Real.logb_nonneg (by norm_num) (by linarith [abs_nonneg (t : ℝ)])
  have hk1 : ∀ t : Z, (2 : ℝ) ^ k t ≤ 1 + |(t : ℝ)| := by
    intro t
    have h1 : ((k t : ℕ) : ℝ) ≤ Real.logb 2 (1 + |(t : ℝ)|) := Nat.floor_le (hlog0 t)
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith [abs_nonneg (t : ℝ)])] at h2
  have hk2 : ∀ t : Z, 1 + |(t : ℝ)| < (2 : ℝ) ^ (k t + 1) := by
    intro t
    have h1 : Real.logb 2 (1 + |(t : ℝ)|) < ((k t + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith [abs_nonneg (t : ℝ)])] at h2
  set q : ℝ := (2 : ℝ) ^ (-(3 / 2) : ℝ) with hqdef
  have hFk : ∀ t : Z, F t ≤ q ^ k t := by
    intro t
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (hk1 t)
      (by norm_num : (-(3 / 2) : ℝ) ≤ 0)
    calc F t ≤ ((2 : ℝ) ^ k t) ^ (-(3 / 2) : ℝ) := h1
      _ = q ^ k t := by
        rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
  have hfib : ∀ n : ℕ, (k ⁻¹' {n}).encard ≤ ((C * (2 ^ (n + 1) + 1) : ℕ) : ℕ∞) := by
    intro n
    rw [← Subtype.val_injective.encard_image]
    refine (Set.encard_le_encard ?_).trans (hC (2 ^ (n + 1)))
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨t.2, ?_⟩
    have h1 := hk2 t
    rw [ht] at h1
    push_cast
    linarith
  have h2q : 2 * q < 1 := by
    have : 2 * q = (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [hqdef, ← Real.rpow_one_add' (by norm_num) (by norm_num)]
      norm_num
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgeo : Summable fun n : ℕ ↦ 3 * C * (2 * q) ^ n :=
    (summable_geometric_of_lt_one (by positivity) h2q).mul_left _
  have hbound : ∑' t : Z, ENNReal.ofReal (F t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, 3 * C * (2 * q) ^ n)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeo,
      ← tsum_fiberwise (fun t ↦ ENNReal.ofReal (F t)) k]
    refine tsum_le_tsum fun n ↦ ?_
    calc ∑' t : k ⁻¹' {n}, ENNReal.ofReal (F t)
        ≤ ∑' _ : k ⁻¹' {n}, ENNReal.ofReal (q ^ n) := by
          refine tsum_le_tsum fun t ↦ ENNReal.ofReal_le_ofReal ?_
          have := hFk t
          rwa [show k t = n from t.2] at this
      _ = (k ⁻¹' {n}).encard * ENNReal.ofReal (q ^ n) := ENNReal.tsum_set_const _ _
      _ ≤ ((C * (2 ^ (n + 1) + 1) : ℕ) : ENNReal) * ENNReal.ofReal (q ^ n) := by
          gcongr
          exact_mod_cast hfib n
      _ = ENNReal.ofReal ((C * (2 ^ (n + 1) + 1) : ℕ) * q ^ n) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (3 * C * (2 * q) ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          rw [mul_pow]
          have h1 : (2 : ℝ) ^ (n + 1) + 1 ≤ 3 * 2 ^ n := by
            rw [pow_succ]
            have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := n)
            linarith
          calc (C : ℝ) * (2 ^ (n + 1) + 1) * q ^ n ≤ C * (3 * 2 ^ n) * q ^ n := by gcongr
            _ = 3 * C * (2 ^ n * q ^ n) := by ring
  have := ENNReal.summable_toReal hbound
  simpa [ENNReal.toReal_ofReal (hF0 _)] using this

/-- The splitting behind the far part of the Tonelli bound: if `a, b > 0` and `T ≤ a + b`, then
`1/(ab) ≤ 2 T^{-1/2} (a^{-3/2} + b^{-3/2})` (if `a ≤ b`, then `b ≥ T/2` and
`1/(ab) ≤ a^{-3/2} b^{-1/2}`). -/
theorem one_div_mul_le_rpow {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hab : T ≤ a + b) :
    1 / (a * b) ≤ 2 * T ^ (-(1 / 2) : ℝ) * (a ^ (-(3 / 2) : ℝ) + b ^ (-(3 / 2) : ℝ)) := by
  wlog h : a ≤ b generalizing a b
  · have := this hb ha (by linarith) (le_of_not_ge h)
    rwa [mul_comm b a, add_comm (b ^ _)] at this
  have hb2 : T / 2 ≤ b := by linarith
  have h1 : 1 / (a * b) ≤ a ^ (-(3 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ) := by
    have e1 : a ^ (-(3 / 2) : ℝ) * a ^ (1 / 2 : ℝ) = a⁻¹ := by
      rw [← Real.rpow_add ha, ← Real.rpow_neg_one]
      norm_num
    have e2 : b ^ (1 / 2 : ℝ) * b⁻¹ = b ^ (-(1 / 2) : ℝ) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one hb.ne']
      norm_num
    have h2 : a ^ (1 / 2 : ℝ) ≤ b ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ha.le h (by norm_num)
    calc 1 / (a * b) = a ^ (-(3 / 2) : ℝ) * a ^ (1 / 2 : ℝ) * b⁻¹ := by
          rw [e1]
          field_simp
      _ ≤ a ^ (-(3 / 2) : ℝ) * b ^ (1 / 2 : ℝ) * b⁻¹ := by gcongr
      _ = a ^ (-(3 / 2) : ℝ) * b ^ (-(1 / 2) : ℝ) := by rw [mul_assoc, e2]
  have h3 : b ^ (-(1 / 2) : ℝ) ≤ 2 * T ^ (-(1 / 2) : ℝ) := by
    have h4 := Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    refine h4.trans ?_
    rw [Real.div_rpow hT.le (by norm_num), div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by norm_num)]
    gcongr
    calc (2 : ℝ) ^ (-(-(1 / 2)) : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h5 : 0 ≤ a ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg ha.le _
  have h6 : 0 ≤ b ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hb.le _
  calc 1 / (a * b) ≤ a ^ (-(3 / 2) : ℝ) * (2 * T ^ (-(1 / 2) : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 h5)
    _ ≤ _ := by nlinarith [Real.rpow_nonneg hT.le (-(1 / 2) : ℝ)]

/-- The near kernel `1_{[-1,1]}(s) |s|^{min(p,1) - 1}`, integrable for `p > 0`. -/
def nearKernel (p : ℝ) (s : ℝ) : ℝ := (Icc (-1) 1).indicator (fun s ↦ |s| ^ (min p 1 - 1)) s

/-- The far kernel `(1 + |s|)^{-3/2}`, integrable on `ℝ`. -/
def farKernel (s : ℝ) : ℝ := (1 + |s|) ^ (-(3 / 2) : ℝ)

/-- The near kernel is integrable for `p > 0`. -/
theorem integrable_nearKernel {p : ℝ} (hp : 0 < p) : Integrable (nearKernel p) := by
  have h := integrableOn_abs_sub_rpow (r := min p 1 - 1)
    (by have := lt_min hp one_pos; linarith) 0
  simp only [zero_sub, zero_add, sub_zero] at h
  exact h.integrable_indicator measurableSet_Icc

/-- The far kernel is integrable. -/
theorem integrable_farKernel : Integrable farKernel := by
  have h : Integrable fun s : ℝ ↦ (1 + ‖s‖) ^ (-(3 / 2) : ℝ) :=
    integrable_one_add_norm (by norm_num)
  exact h.congr (ae_of_all _ fun s ↦ by simp [farKernel, Real.norm_eq_abs])

/-- The near kernel is nonnegative. -/
theorem nearKernel_nonneg (p s : ℝ) : 0 ≤ nearKernel p s :=
  Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- The far kernel is nonnegative. -/
theorem farKernel_nonneg (s : ℝ) : 0 ≤ farKernel s :=
  Real.rpow_nonneg (by positivity) _

/-- For `z ∈ ℍ` and real `x`, `|x| ≤ (1 + |z| / Im z) |x - z|`. -/
theorem abs_le_mul_norm_ofReal_sub {z : ℂ} (hz : z ∈ upperHalfPlane) (x : ℝ) :
    |x| ≤ (1 + ‖z‖ / z.im) * ‖(x : ℂ) - z‖ := by
  have hzim : 0 < z.im := hz
  have h1 : |x| ≤ ‖(x : ℂ) - z‖ + ‖z‖ := by
    have := norm_add_le ((x : ℂ) - z) z
    rwa [sub_add_cancel, norm_real, Real.norm_eq_abs] at this
  have h2 : ‖z‖ ≤ ‖z‖ / z.im * ‖(x : ℂ) - z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hzim]
    exact mul_le_mul_of_nonneg_left (im_le_norm_ofReal_sub x z) (norm_nonneg _)
  nlinarith

/-- The pointwise bound behind the Tonelli estimate after (3.5): near the zero `t` the local
Hölder bound (2.6) gives `|φ(x)|^p ≤ D |x - t|^{min(p,1)}/(1 + |t|)`; away from it the local
bound (2.5) and `one_div_mul_le_rpow` give a bound by `(1 + |t|)^{-1/2}` times an integrable
function independent of `t`. -/
theorem zeroTerm_le {p C D : ℝ} {φ : ℂ → ℂ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ, ‖φ x‖ ^ p + ‖deriv φ x‖ ^ p ≤ C / (1 + |x|))
    (hD : ∀ x u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      |‖φ ((x + u : ℝ) : ℂ)‖ ^ p - ‖φ ((x + v : ℝ) : ℂ)‖ ^ p| ≤
        D * |u - v| ^ min p 1 / (1 + |x|))
    (hD0 : 0 ≤ D) (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) {t : ℝ} (ht : φ t = 0)
    (x : ℝ) :
    ‖φ x‖ ^ p * |x / (t * (x - t))| / ‖(x : ℂ) - z‖ ≤
      (1 + ‖z‖ / z.im) / |t| * (D / (1 + |t|) * nearKernel p (x - t) +
        4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (farKernel x + farKernel (x - t))) := by
  have hzim : 0 < z.im := hz
  set A : ℝ := 1 + ‖z‖ / z.im
  have hA : 0 ≤ A := by positivity
  set w : ℝ := ‖φ x‖ ^ p
  have hw : 0 ≤ w := Real.rpow_nonneg (norm_nonneg _) _
  have hRHS : 0 ≤ D / (1 + |t|) * nearKernel p (x - t) +
      4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (farKernel x + farKernel (x - t)) := by
    have := nearKernel_nonneg p (x - t)
    have := farKernel_nonneg x
    have := farKernel_nonneg (x - t)
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |t|) (-(1 / 2) : ℝ)
    positivity
  by_cases hxt : x = t
  · subst hxt
    simp only [sub_self, mul_zero, div_zero, abs_zero, zero_div]
    simpa using mul_nonneg (div_nonneg hA (abs_nonneg _)) hRHS
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_mul, div_zero, abs_zero, mul_zero, zero_div, div_zero, zero_mul, le_refl]
  have hxt' : 0 < |x - t| := abs_pos.2 (sub_ne_zero.2 hxt)
  have hxz : 0 < ‖(x : ℂ) - z‖ := norm_pos_iff.2 (ofReal_sub_ne_zero hz x)
  -- reduction to `w / |x - t|`
  have hred : w * |x / (t * (x - t))| / ‖(x : ℂ) - z‖ ≤ A / |t| * (w / |x - t|) := by
    rw [abs_div, abs_mul]
    have := abs_le_mul_norm_ofReal_sub hz x
    rw [div_le_iff₀ hxz]
    calc w * (|x| / (|t| * |x - t|)) = w / (|t| * |x - t|) * |x| := by ring
      _ ≤ w / (|t| * |x - t|) * (A * ‖(x : ℂ) - z‖) := by gcongr
      _ = A / |t| * (w / |x - t|) * ‖(x : ℂ) - z‖ := by field_simp
  refine hred.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hA (abs_nonneg _)))
  rcases le_or_gt |x - t| 1 with hnear | hfar
  · -- near the zero
    have hmem : x - t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le (x - t)],
      by linarith [le_abs_self (x - t)]⟩
    have h1 := hD t (x - t) 0 hnear (by simp)
    simp only [add_sub_cancel, add_zero, sub_zero, ht, norm_zero,
      Real.zero_rpow hp.ne', sub_zero] at h1
    rw [abs_of_nonneg hw] at h1
    have h2 : w / |x - t| ≤ D / (1 + |t|) * nearKernel p (x - t) := by
      rw [nearKernel, Set.indicator_of_mem hmem, div_le_iff₀ hxt']
      calc w ≤ D * |x - t| ^ min p 1 / (1 + |t|) := h1
        _ = D / (1 + |t|) * (|x - t| ^ (min p 1 - 1) * |x - t|) := by
          rw [Real.rpow_sub_one hxt'.ne']
          field_simp
        _ = _ := by ring
    refine h2.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by positivity) _)) (add_nonneg (farKernel_nonneg x)
      (farKernel_nonneg (x - t)))))
  · -- far from the zero
    have hw1 : w ≤ C / (1 + |x|) := by
      have := hC x
      have := Real.rpow_nonneg (norm_nonneg (deriv φ x)) p
      linarith
    have hT : 1 + |t| ≤ (1 + |x|) + (1 + |x - t|) := by
      have : |t| ≤ |x| + |x - t| := by
        calc |t| = |x - (x - t)| := by ring_nf
          _ ≤ |x| + |x - t| := abs_sub _ _
      linarith
    have hsplit := one_div_mul_le_rpow (by positivity : (0 : ℝ) < 1 + |x|)
      (by positivity : (0 : ℝ) < 1 + |x - t|) (by positivity) hT
    have h2 : 1 / |x - t| ≤ 2 / (1 + |x - t|) := by
      rw [div_le_div_iff₀ hxt' (by positivity)]
      linarith
    have h3 : w / |x - t| ≤ 2 * C * (1 / ((1 + |x|) * (1 + |x - t|))) := by
      calc w / |x - t| = w * (1 / |x - t|) := by ring
        _ ≤ C / (1 + |x|) * (2 / (1 + |x - t|)) := by gcongr
        _ = 2 * C * (1 / ((1 + |x|) * (1 + |x - t|))) := by field_simp
    have h4 : 0 ≤ D / (1 + |t|) * nearKernel p (x - t) :=
      mul_nonneg (by positivity) (nearKernel_nonneg p (x - t))
    calc w / |x - t| ≤ 2 * C * (1 / ((1 + |x|) * (1 + |x - t|))) := h3
      _ ≤ 2 * C * (2 * (1 + |t|) ^ (-(1 / 2) : ℝ) *
          ((1 + |x|) ^ (-(3 / 2) : ℝ) + (1 + |x - t|) ^ (-(3 / 2) : ℝ))) := by gcongr
      _ = 4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (farKernel x + farKernel (x - t)) := by
          simp only [farKernel]
          ring
      _ ≤ _ := le_add_of_nonneg_left h4

/-- The zeros of a continuous `φ` with `φ 0 = 1` stay at distance `≥ δ > 0` from `0`. -/
theorem exists_le_abs_of_zero {φ : ℂ → ℂ} (hφ : Continuous φ) (h0 : φ 0 = 1) :
    ∃ δ > 0, ∀ t : ℝ, φ t = 0 → δ ≤ |t| := by
  have hc : ContinuousAt (fun t : ℝ ↦ φ t) 0 := (hφ.comp continuous_ofReal).continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ t ≠ 0 := hc.eventually_ne (by simp [h0])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hδ' (by simpa [Real.dist_eq] using hlt) ht

/-- The per-zero constant bound: for `|t| ≥ δ > 0`, with `T = 1 + |t|`,
`A/|t| (D J/T + 4 C T^{-1/2} (2 I)) ≤ A (1 + 1/δ) (D J + 8 C I) T^{-3/2}`. -/
theorem zeroTerm_const_le {A C D I J δ t : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hδ : 0 < δ) (ht : δ ≤ |t|) :
    A / |t| * (D / (1 + |t|) * J + 4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (I + I)) ≤
      A * (1 + 1 / δ) * (D * J + 8 * C * I) * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  set T : ℝ := 1 + |t| with hTdef
  have ht0 : 0 < |t| := hδ.trans_le ht
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hinvT : 1 / T ≤ T ^ (-(1 / 2) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hinvt : 1 / |t| ≤ (1 + 1 / δ) / T := by
    rw [div_le_div_iff₀ ht0 hT0, hTdef]
    have : 1 ≤ |t| / δ := by rw [le_div_iff₀ hδ]; linarith
    calc 1 * (1 + |t|) = 1 + |t| := one_mul _
      _ ≤ |t| / δ + |t| := by linarith
      _ = (1 + 1 / δ) * |t| := by field_simp; ring
  have h32 : T ^ (-(3 / 2) : ℝ) = 1 / T * T ^ (-(1 / 2) : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hT0]
    norm_num
  rw [h32]
  calc A / |t| * (D / T * J + 4 * C * T ^ (-(1 / 2) : ℝ) * (I + I))
      = A * (1 / |t|) * (D * J * (1 / T) + 8 * C * I * T ^ (-(1 / 2) : ℝ)) := by ring
    _ ≤ A * ((1 + 1 / δ) / T) * (D * J * T ^ (-(1 / 2) : ℝ) + 8 * C * I * T ^ (-(1 / 2) : ℝ)) := by
        gcongr
    _ = A * (1 + 1 / δ) * (D * J + 8 * C * I) * (1 / T * T ^ (-(1 / 2) : ℝ)) := by ring

/-- The Hadamard expansion (3.5) inserted into the integrand: for real `x` with `φ(x) ≠ 0`,
`∑_t |φ(x)|^p / (x - z) · x / (t (x - t)) = |φ(x)|^p (φ'/φ)(x) / (x - z)`. -/
theorem tsum_zeroTerm_eq {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) (hφ0 : deriv φ 0 = 0)
    (hZ : RealSimpleZeros φ) (hhad : HadamardPartialFractionInput) (z : ℂ) {x : ℝ}
    (hφx : φ x ≠ 0) :
    ∑' t : {t : ℝ // φ t = 0}, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) *
      ((x : ℂ) / (((t : ℝ) : ℂ) * ((x : ℂ) - (t : ℝ)))) =
      ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z) := by
  have hH := hhad φ hφ.1.1.1 hφ.1.2 hZ x hφx
  rw [hφ0, sub_zero] at hH
  have hterm : ∀ t : {t : ℝ // φ t = 0},
      ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / (((t : ℝ) : ℂ) * ((x : ℂ) - (t : ℝ))))
        = ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) *
          (1 / ((x : ℂ) - ((t : ℝ) : ℂ)) + 1 / ((t : ℝ) : ℂ)) := by
    intro t
    have ht0 : ((t : ℝ) : ℂ) ≠ 0 := by
      intro h
      rw [ofReal_eq_zero] at h
      have := t.2
      rw [h] at this
      simp [hφ.1.2] at this
    have hxt : (x : ℂ) - ((t : ℝ) : ℂ) ≠ 0 := by
      intro h
      apply hφx
      rw [sub_eq_zero] at h
      rw [h]
      exact t.2
    rw [one_div_sub_add_one_div ht0 hxt]
  simp_rw [hterm]
  rw [tsum_mul_left, hH.tsum_eq]
  ring

/-- A function that equals a.e. the sum of a series of integrable functions whose `L¹` norms
are summable is integrable. -/
theorem integrable_of_eq_tsum {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {G : ℝ → ℂ}
    (hG : AEStronglyMeasurable G) (hF : ∀ i, Integrable (F i))
    (hs : Summable fun i ↦ ∫ x, ‖F i x‖) (heq : ∀ᵐ x, G x = ∑' i, F i x) : Integrable G := by
  refine ⟨hG, ?_⟩
  have hfin : ∑' i, ∫⁻ x, ‖F i x‖ₑ ≠ ⊤ := by
    have h1 : ∀ i, ∫⁻ x, ‖F i x‖ₑ = ENNReal.ofReal (∫ x, ‖F i x‖) := fun i ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hF i)).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun x ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖G x‖ₑ = ∫⁻ x, ‖∑' i, F i x‖ₑ :=
        lintegral_congr_ae (heq.mono fun x hx ↦ by simp only [hx])
    _ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ := lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ := lintegral_tsum fun i ↦ (hF i).aestronglyMeasurable.eNorm
    _ < ⊤ := lt_top_iff_ne_top.2 hfin

/-- If `φ` is entire and real on `ℝ`, then `φ'` is real on `ℝ`. -/
theorem im_deriv_eq_zero {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (x : ℝ) : (deriv φ x).im = 0 := by
  have h := ((hφ x).hasDerivAt.const_mul (-I)).real_of_complex
  have h1 : (fun y : ℝ ↦ (-I * φ y).re) = fun _ ↦ 0 := funext fun y ↦ by simp [hreal y]
  rw [h1] at h
  have h2 := h.unique (hasDerivAt_const (x : ℝ) (0 : ℝ))
  simpa using h2

/-- Off the zeros, `|φ|^p` is differentiable on `ℝ` with `(|φ|^p)' = p |φ|^p φ'/φ` (for `φ`
real on `ℝ`; written with real parts). -/
theorem hasDerivAt_norm_rpow {p : ℝ} {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) {x : ℝ} (hx : φ x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ‖φ y‖ ^ p) (p * ‖φ x‖ ^ p * ((deriv φ x).re / (φ x).re)) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ (φ y).re) (deriv φ x).re x :=
    (hφ x).hasDerivAt.real_of_complex
  have hφre : ∀ y : ℝ, φ y = (((φ y).re : ℝ) : ℂ) := fun y ↦
    Complex.ext (by simp) (by simp [hreal y])
  have hux : (φ x).re ≠ 0 := by
    intro h
    apply hx
    rw [hφre x, h, ofReal_zero]
  have hw : ∀ y : ℝ, ‖φ y‖ ^ p = ((φ y).re ^ 2) ^ (p / 2) := by
    intro y
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    conv_lhs => rw [hφre y, norm_real, Real.norm_eq_abs]
    congr 1
    push_cast
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ (φ y).re ^ 2) (2 * (φ x).re * (deriv φ x).re) x := by
    have := hu.fun_pow 2
    simpa using this
  have h3 := h2.rpow_const (p := p / 2) (Or.inl (pow_ne_zero 2 hux))
  simp_rw [hw]
  convert h3 using 1
  rw [Real.rpow_sub_one (pow_ne_zero 2 hux)]
  field_simp

end DifferentialEquationAux

open DifferentialEquationAux

/-- Bridge from Lemma 2.3 to the linear zero count: the density limits (2.7) and the
finiteness of the zero set on bounded intervals give `#{t : φ t = 0, |t| ≤ R} ≤ C (R + 1)`. -/
theorem linearZeroCountOfDensity {p : ℝ} : LinearZeroCountOfDensityStatement p := by
  intro hD φ hφ hfin
  obtain ⟨hpos, hneg⟩ := hD φ hφ
  have hsubP : ∀ R : ℝ, {x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0} ⊆ {t : ℝ | φ t = 0 ∧ |t| ≤ R} :=
    fun R x hx ↦ ⟨hx.2.2, by rw [abs_of_pos hx.1]; exact hx.2.1⟩
  have hsubN : ∀ R : ℝ, {x : ℝ | -R ≤ x ∧ x < 0 ∧ φ x = 0} ⊆ {t : ℝ | φ t = 0 ∧ |t| ≤ R} :=
    fun R x hx ↦ ⟨hx.2.2, by rw [abs_of_neg hx.2.1]; linarith [hx.1]⟩
  have hmonoP : ∀ R S : ℕ, R ≤ S → zeroCountPos φ R ≤ zeroCountPos φ S := by
    intro R S hRS
    refine Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, hx.2.1.trans (by exact_mod_cast hRS), hx.2.2⟩)
      ((hfin S).subset (hsubP S))
  have hmonoN : ∀ R S : ℕ, R ≤ S → zeroCountNeg φ R ≤ zeroCountNeg φ S := by
    intro R S hRS
    refine Set.ncard_le_ncard (fun x hx ↦ ⟨le_trans (by simpa using hRS) hx.1, hx.2.1, hx.2.2⟩)
      ((hfin S).subset (hsubN S))
  obtain ⟨R₁, hR₁⟩ := exists_le_add_two_mul hpos hmonoP
  obtain ⟨R₂, hR₂⟩ := exists_le_add_two_mul hneg hmonoN
  refine ⟨zeroCountPos φ R₁ + zeroCountNeg φ R₂ + 4, fun R ↦ ?_⟩
  have hsplit : {t : ℝ | φ t = 0 ∧ |t| ≤ R} ⊆
      {x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0} ∪ {x : ℝ | -(R : ℝ) ≤ x ∧ x < 0 ∧ φ x = 0} := by
    rintro x ⟨hx0, hxR⟩
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inr ⟨by linarith [neg_abs_le x], h, hx0⟩
    · subst h
      simp [hφ.1.2] at hx0
    · exact Or.inl ⟨h, (le_abs_self x).trans hxR, hx0⟩
  have hP := (hfin R).subset (hsubP R)
  have hN := (hfin R).subset (hsubN R)
  have hle : ((zeroCountPos φ R + zeroCountNeg φ R : ℕ) : ℝ) ≤
      ((zeroCountPos φ R₁ + zeroCountNeg φ R₂ + 4) * (R + 1) : ℕ) := by
    push_cast
    nlinarith [hR₁ R, hR₂ R, (Nat.cast_nonneg _ : (0 : ℝ) ≤ zeroCountPos φ R₁),
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ zeroCountNeg φ R₂), (Nat.cast_nonneg _ : (0 : ℝ) ≤ R)]
  calc {t : ℝ | φ t = 0 ∧ |t| ≤ R}.encard
      ≤ ({x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0} ∪ {x : ℝ | -(R : ℝ) ≤ x ∧ x < 0 ∧ φ x = 0}).encard :=
        Set.encard_le_encard hsplit
    _ ≤ {x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0}.encard +
        {x : ℝ | -(R : ℝ) ≤ x ∧ x < 0 ∧ φ x = 0}.encard := Set.encard_union_le _ _
    _ = ((zeroCountPos φ R + zeroCountNeg φ R : ℕ) : ℕ∞) := by
        rw [← hP.cast_ncard_eq, ← hN.cast_ncard_eq]
        simp [zeroCountPos, zeroCountNeg]
    _ ≤ _ := by exact_mod_cast hle

/-- The Tonelli bound displayed after (3.5): for `z ∈ ℍ`, each
`x ↦ |φ(x)|^p |x / (t (x - t))| / |x - z|` is integrable, with integral `O((1 + |t|)^{-3/2})`,
and these integrals are summable over the real zeros (dyadic blocks and the linear zero count).
The simplicity of the zeros (`_hZ`, kept from the planned signature) is not needed. -/
theorem partialFractionSummability {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (_hZ : RealSimpleZeros φ) (hloc : LocalBound p φ) (hcount : LinearZeroCountStatement φ) :
    PartialFractionSummabilityStatement p φ := by
  intro z hz
  have hzim : 0 < z.im := hz
  obtain ⟨C, hC⟩ := hloc
  obtain ⟨D, hD⟩ := localHolder_of hp hφ ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, add_zero, div_one] at h0
    have := Real.rpow_nonneg (norm_nonneg (φ ((0 : ℝ) : ℂ))) p
    have := Real.rpow_nonneg (norm_nonneg (deriv φ ((0 : ℝ) : ℂ))) p
    linarith
  have hD0 : 0 ≤ D := by
    have h0 := hD 0 1 0 (by norm_num) (by norm_num)
    simp only [sub_zero, abs_one, Real.one_rpow, mul_one, abs_zero, add_zero, div_one] at h0
    exact (abs_nonneg _).trans h0
  obtain ⟨δ, hδ, hδt⟩ := exists_le_abs_of_zero hφ.1.1.1.1.continuous hφ.1.2
  set A : ℝ := 1 + ‖z‖ / z.im
  have hA : 0 ≤ A := by positivity
  set I₀ : ℝ := ∫ s, farKernel s
  set J₁ : ℝ := ∫ s, nearKernel p s
  have hI₀ : 0 ≤ I₀ := integral_nonneg farKernel_nonneg
  have hJ₁ : 0 ≤ J₁ := integral_nonneg (nearKernel_nonneg p)
  set h : ℝ → ℝ → ℝ := fun t x ↦ A / |t| * (D / (1 + |t|) * nearKernel p (x - t) +
    4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (farKernel x + farKernel (x - t))) with hhdef
  have hnear : ∀ t : ℝ, Integrable fun x ↦ nearKernel p (x - t) :=
    fun t ↦ (integrable_nearKernel hp).comp_sub_right t
  have hfar : ∀ t : ℝ, Integrable fun x ↦ farKernel (x - t) :=
    fun t ↦ integrable_farKernel.comp_sub_right t
  have hfk : ∀ t : ℝ, Integrable fun x ↦ farKernel x + farKernel (x - t) :=
    fun t ↦ integrable_farKernel.add (hfar t)
  have hhi : ∀ t : ℝ, Integrable (h t) := fun t ↦
    (((hnear t).const_mul _).add ((hfk t).const_mul _)).const_mul _
  have hhint : ∀ t : ℝ, ∫ x, h t x = A / |t| * (D / (1 + |t|) * J₁ +
      4 * C * (1 + |t|) ^ (-(1 / 2) : ℝ) * (I₀ + I₀)) := by
    intro t
    simp only [hhdef]
    rw [integral_const_mul, integral_add ((hnear t).const_mul _)
      ((hfk t).const_mul _), integral_const_mul, integral_const_mul,
      integral_add integrable_farKernel (hfar t), integral_sub_right_eq_self (nearKernel p),
      integral_sub_right_eq_self farKernel]
  have hgm : ∀ t : ℝ, Measurable fun x : ℝ ↦
      ‖φ x‖ ^ p * |x / (t * (x - t))| / ‖(x : ℂ) - z‖ := by
    intro t
    have hφm : Measurable fun x : ℝ ↦ φ x :=
      (hφ.1.1.1.1.continuous.comp continuous_ofReal).measurable
    exact ((hφm.norm.pow_const p).mul (measurable_id.div (measurable_const.mul
      (measurable_id.sub_const t))).abs).div (Complex.measurable_ofReal.sub_const z).norm
  have hle : ∀ t : {t : ℝ // φ t = 0}, ∀ x : ℝ,
      ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖ ≤ h t x :=
    fun t x ↦ zeroTerm_le hC0 hC hD hD0 hp hz t.2 x
  have hnn : ∀ t : ℝ, ∀ x : ℝ, 0 ≤ ‖φ x‖ ^ p * |x / (t * (x - t))| / ‖(x : ℂ) - z‖ :=
    fun t x ↦ by positivity
  have hgi : ∀ t : {t : ℝ // φ t = 0}, Integrable fun x : ℝ ↦
      ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖ := fun t ↦
    (hhi t).mono' (hgm t).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hnn t x)]
      exact hle t x)
  refine ⟨hgi, ?_⟩
  refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg (hnn t))
    (fun t ↦ ?_) ((summable_one_add_abs_rpow_of_linearZeroCount hcount).mul_left
      (A * (1 + 1 / δ) * (D * J₁ + 8 * C * I₀)))
  calc ∫ x : ℝ, ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - (t : ℝ)))| / ‖(x : ℂ) - z‖
        ≤ ∫ x, h t x :=
        integral_mono (hgi t) (hhi t) (hle t)
    _ = _ := hhint t
    _ ≤ _ := zeroTerm_const_le hA hC0 hD0 hI₀ hJ₁ hδ (hδt t t.2)

/-- The integration by parts (3.4): `∫ |φ|^p/(x - z)² = p ∫ |φ|^p (φ'/φ)/(x - z)` on `ℍ`, with the
absolute convergence of the right-hand side. Integrability comes from the Hadamard expansion
(3.5) and the Tonelli bound (`partialFractionSummability`). Off the countable zero set,
`f = |φ|^p/(x - z)` has derivative `p |φ|^p (φ'/φ)/(x - z) - |φ|^p/(x - z)²` (`φ` is real on
`ℝ`), so the off-countable fundamental theorem of calculus on `[-R, R]` (which only needs `f`
continuous; this is how the non-differentiability of `|φ|^p` at the zeros for `p ≤ 1` is
handled) and `R → ∞` give the identity, since `f(±R) → 0` by the local bound (2.5). -/
theorem integrationByParts {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hφ0 : deriv φ 0 = 0) (hZ : RealSimpleZeros φ)
    (hloc : LocalBound p φ) (hcount : LinearZeroCountStatement φ)
    (hhad : HadamardPartialFractionInput) : IntegrationByPartsStatement p φ := by
  intro z hz
  have hzim : 0 < z.im := hz
  have hZc := countable_zeroSet_of_linearZeroCount hcount
  have : Countable {t : ℝ // φ t = 0} := hZc.to_subtype
  obtain ⟨hSi, hSs⟩ := partialFractionSummability hp hφ hZ hloc hcount z hz
  have hφd : Differentiable ℂ φ := hφ.1.1.1.1
  have hφm : Measurable fun x : ℝ ↦ φ x := (hφd.continuous.comp continuous_ofReal).measurable
  set W : ℝ → ℂ := fun x ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) with hW
  have hWm : Measurable W := Complex.measurable_ofReal.comp (hφm.norm.pow_const p)
  have hWc : Continuous W :=
    continuous_ofReal.comp (continuous_norm_rpow_of_mem_PW hp.le hφ.1.1)
  -- integrability of `|φ|^p (φ'/φ) / (x - z)`
  set F : {t : ℝ // φ t = 0} → ℝ → ℂ := fun t x ↦
    W x / ((x : ℂ) - z) * ((x : ℂ) / (((t : ℝ) : ℂ) * ((x : ℂ) - (t : ℝ))))
  have hnorm : ∀ t x, ‖F t x‖ =
      ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖ :=
    fun t x ↦ norm_zeroTerm_integrand p φ z t x
  have hFi : ∀ t, Integrable (F t) := by
    intro t
    refine (integrable_norm_iff
      (measurable_zeroTerm_integrand hφd.continuous z t).aestronglyMeasurable).1 ?_
    exact (hSi t).congr (ae_of_all _ fun x ↦ (hnorm t x).symm)
  have hFs : Summable fun t ↦ ∫ x, ‖F t x‖ := by
    simpa only [hnorm] using hSs
  set G : ℝ → ℂ := fun x ↦ W x * (deriv φ x / φ x) / ((x : ℂ) - z) with hG
  have hGm : Measurable G :=
    (hWm.mul (((measurable_deriv φ).comp Complex.measurable_ofReal).div hφm)).div
      (Complex.measurable_ofReal.sub_const z)
  have hGi : Integrable G := by
    refine integrable_of_eq_tsum hGm.aestronglyMeasurable hFi hFs ?_
    filter_upwards [hZc.ae_notMem volume] with x hx
    exact (tsum_zeroTerm_eq hφ hφ0 hZ hhad z hx).symm
  refine ⟨hGi, ?_⟩
  -- the fundamental theorem of calculus off the zero set
  have hW2 : Integrable fun x : ℝ ↦ W x / ((x : ℂ) - z) ^ 2 := by
    have h := (integrable_massCauchy_integrand hφ.1.1 hz).mul_bdd (c := 1 / z.im)
      (continuous_inv_ofReal_sub hz).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_inv_ofReal_sub_le hz x)
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp only [hW]
    rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv, mul_assoc]
  set f : ℝ → ℂ := fun x ↦ W x / ((x : ℂ) - z) with hf
  set f' : ℝ → ℂ := fun x ↦ p * G x - W x / ((x : ℂ) - z) ^ 2 with hf'
  have hf'i : Integrable f' := (hGi.const_mul _).sub hW2
  have hfc : Continuous f :=
    hWc.div (continuous_ofReal.sub continuous_const) (ofReal_sub_ne_zero hz)
  have hderiv : ∀ x : ℝ, φ x ≠ 0 → HasDerivAt f (f' x) x := by
    intro x hx
    have hw := (hasDerivAt_norm_rpow (p := p) hφd hreal hx).ofReal_comp
    have hden : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - z) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
    have hq := hw.div hden (ofReal_sub_ne_zero hz x)
    convert hq using 1
    have hxz := ofReal_sub_ne_zero hz x
    have e1 : deriv φ x = (((deriv φ x).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [im_deriv_eq_zero hφd hreal x])
    have e2 : φ x = (((φ x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hreal x])
    simp only [hf', hG, hW]
    rw [e1, e2]
    simp only [Complex.ofReal_re]
    push_cast
    field_simp
  have hFTC : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, f' x = f R - f (-R) := fun R hR ↦
    integral_eq_of_hasDerivAt_off_countable_of_le f f' (by linarith) hZc hfc.continuousOn
      (fun x hx ↦ hderiv x hx.2) hf'i.intervalIntegrable
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, f' x) atTop (𝓝 (∫ x, f' x)) :=
    intervalIntegral_tendsto_integral hf'i tendsto_neg_atTop_atBot tendsto_id
  -- the boundary terms vanish
  obtain ⟨C, hC⟩ := hloc
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, add_zero, div_one] at h0
    have := Real.rpow_nonneg (norm_nonneg (φ ((0 : ℝ) : ℂ))) p
    have := Real.rpow_nonneg (norm_nonneg (deriv φ ((0 : ℝ) : ℂ))) p
    linarith
  have hfb : ∀ x : ℝ, ‖f x‖ ≤ C / z.im / (1 + |x|) := by
    intro x
    have hw1 : ‖φ x‖ ^ p ≤ C / (1 + |x|) := by
      have := hC x
      have := Real.rpow_nonneg (norm_nonneg (deriv φ x)) p
      linarith
    have hxz : z.im ≤ ‖(x : ℂ) - z‖ := im_le_norm_ofReal_sub x z
    simp only [hf, hW]
    rw [norm_div, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖φ x‖ ^ p / ‖(x : ℂ) - z‖ ≤ (C / (1 + |x|)) / z.im := by
          gcongr
      _ = C / z.im / (1 + |x|) := by ring
  have habs : Tendsto (fun x : ℝ ↦ C / z.im / (1 + |x|)) (atBot ⊔ atTop) (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_add_const_left _ 1 ?_
    exact tendsto_sup.2 ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩
  have hf0 : Tendsto f (atBot ⊔ atTop) (𝓝 0) := squeeze_zero_norm hfb habs
  have hlim2 : Tendsto (fun R : ℝ ↦ f R - f (-R)) atTop (𝓝 0) := by
    have h1 := hf0.mono_left (le_sup_right : atTop ≤ atBot ⊔ atTop)
    have h2 := (hf0.mono_left (le_sup_left : atBot ≤ atBot ⊔ atTop)).comp tendsto_neg_atTop_atBot
    simpa using h1.sub h2
  have h0 : ∫ x, f' x = 0 := by
    refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
    filter_upwards [eventually_ge_atTop 0] with R hR
    exact hFTC R hR
  simp only [hf'] at h0
  rw [integral_sub (hGi.const_mul _) hW2, integral_const_mul, sub_eq_zero] at h0
  exact h0.symm

/-- The contribution of one zero `t` (a single use of the orthogonality relation (1.2)):
`z² ∫ |φ|^p / (x - z) · x / (t (x - t)) dx = G_p(z) (1/(z - t) + 1/t)`. The integrand equals
`(t (z - t))⁻¹ (z |φ|^p / (x - z) - (x |φ|^p / (x - t) - |φ|^p))` at every real `x` (both sides
vanish at `x = t`); the middle term integrates to `0` by (1.2), and `G_p = 𝓜_p z + z² ∫ ...`. -/
theorem zeroTermIdentity {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hortho : OrthogonalityInput p φ) : ZeroTermIdentityStatement p φ := by
  intro z hz t ht
  have ht0 : (t : ℂ) ≠ 0 := by
    intro h
    rw [ofReal_eq_zero] at h
    subst h
    simp [hφ.1.2] at ht
  have hzt : z - t ≠ 0 := by
    have := ofReal_sub_ne_zero hz t
    intro h
    apply this
    rw [← neg_sub, h, neg_zero]
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz))
  set W : ℝ → ℂ := fun x ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) with hW
  set V : ℝ → ℂ := fun x ↦ ((x * ‖φ x‖ ^ p / (x - t) : ℝ) : ℂ) with hV
  have hpt : ∀ x : ℝ, W x / ((x : ℂ) - z) * ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t))) =
      1 / ((t : ℂ) * (z - t)) * (z * (W x / ((x : ℂ) - z)) - (V x - W x)) := by
    intro x
    have hxz := ofReal_sub_ne_zero hz x
    by_cases hxt : x = t
    · subst hxt
      simp [hW, hV, ht, Real.zero_rpow hp.ne']
    · have hxt' : (x : ℂ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hxt)
      simp only [hW, hV]
      push_cast
      field_simp
      ring
  have hiM : Integrable fun x : ℝ ↦ W x / ((x : ℂ) - z) := integrable_massCauchy_integrand hφ.1.1 hz
  have hiV : Integrable V := (orthogonalityIntegrable hp hφ.1.1 t ht).ofReal
  have hiW : Integrable W := hφ.1.1.2.ofReal
  have hV0 : ∫ x, V x = 0 := by
    rw [hV, integral_complex_ofReal, hortho t ht, ofReal_zero]
  have hW0 : ∫ x, W x = extremalValue p := by
    rw [hW, integral_complex_ofReal, ← hφ.lpMass_eq]
    rfl
  have hint : ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) *
      ((x : ℂ) / ((t : ℂ) * ((x : ℂ) - t))) =
      ∫ x : ℝ, 1 / ((t : ℂ) * (z - t)) * (z * (W x / ((x : ℂ) - z)) - (V x - W x)) :=
    integral_congr_ae (ae_of_all _ hpt)
  rw [hint, integral_const_mul, integral_sub (hiM.const_mul z)
    (hiV.sub hiW : Integrable fun x ↦ V x - W x), integral_const_mul,
    integral_sub hiV hiW, hV0, hW0, cauchyG_eq_mass_add hφ hz]
  unfold massCauchy
  field_simp
  ring

namespace DifferentialEquationAux

/-- Assembly of Lemma 3.1 from the intermediate statements: the derivative formula (3.3), the
integration by parts (3.4), the interchange of sum and integral (justified by
`PartialFractionSummabilityStatement`), the contribution of each zero
(`ZeroTermIdentityStatement`) and the Hadamard expansion (3.5) at `z` and on `ℝ`. -/
theorem differentialEquation_of_statements {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hφ0 : deriv φ 0 = 0) (hZ : RealSimpleZeros φ) (hcount : LinearZeroCountStatement φ)
    (hhad : HadamardPartialFractionInput) (hS : PartialFractionSummabilityStatement p φ)
    (hI : IntegrationByPartsStatement p φ) (hT : ZeroTermIdentityStatement p φ) :
    DifferentialEquationStatement p φ := by
  intro z hz
  have hZc := countable_zeroSet_of_linearZeroCount hcount
  have : Countable {t : ℝ // φ t = 0} := hZc.to_subtype
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz))
  have hφz : φ z ≠ 0 := fun h ↦ (ne_of_gt (show (0 : ℝ) < z.im from hz)) (hZ.1 z h)
  set F : {t : ℝ // φ t = 0} → ℝ → ℂ := fun t x ↦
    ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) * ((x : ℂ) / (((t : ℝ) : ℂ) * ((x : ℂ) - (t : ℝ))))
  obtain ⟨hSi, hSs⟩ := hS z hz
  have hnorm : ∀ t x, ‖F t x‖ =
      ‖φ x‖ ^ p * |x / ((t : ℝ) * (x - t))| / ‖(x : ℂ) - z‖ :=
    fun t x ↦ norm_zeroTerm_integrand p φ z t x
  have hFi : ∀ t, Integrable (F t) := by
    intro t
    refine (integrable_norm_iff
      (measurable_zeroTerm_integrand hφ.1.1.1.1.continuous z t).aestronglyMeasurable).1 ?_
    exact (hSi t).congr (ae_of_all _ fun x ↦ (hnorm t x).symm)
  have hFs : Summable fun t ↦ ∫ x, ‖F t x‖ := by
    simpa only [hnorm] using hSs
  have hswap := integral_tsum_of_summable_integral_norm hFi hFs
  -- the pointwise sum on `ℝ` off the zero set
  have hsum_ae : ∀ᵐ x : ℝ, ∑' t, F t x =
      ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z) := by
    filter_upwards [hZc.ae_notMem volume] with x hx
    exact tsum_zeroTerm_eq hφ hφ0 hZ hhad z hx
  have hK : ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) * (deriv φ x / φ x) / ((x : ℂ) - z) =
      ∑' t, ∫ x, F t x := by
    rw [hswap]
    exact integral_congr_ae (hsum_ae.mono fun x hx ↦ hx.symm)
  have hzT : ∀ t : {t : ℝ // φ t = 0}, z ^ 2 * ∫ x, F t x =
      cauchyG p φ z * (1 / (z - ((t : ℝ) : ℂ)) + 1 / ((t : ℝ) : ℂ)) :=
    fun t ↦ hT z hz t t.2
  have hHz := hhad φ hφ.1.1.1 hφ.1.2 hZ z hφz
  rw [hφ0, sub_zero] at hHz
  have hmain : z ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2 =
      p * cauchyG p φ z * (deriv φ z / φ z) := by
    rw [(hI z hz).2, hK]
    calc z ^ 2 * ((p : ℂ) * ∑' t, ∫ x, F t x) = (p : ℂ) * ∑' t, z ^ 2 * ∫ x, F t x := by
          rw [tsum_mul_left]
          ring
      _ = (p : ℂ) * ∑' t : {t : ℝ // φ t = 0},
          cauchyG p φ z * (1 / (z - ((t : ℝ) : ℂ)) + 1 / ((t : ℝ) : ℂ)) := by
          simp_rw [hzT]
      _ = _ := by
          rw [tsum_mul_left, hHz.tsum_eq]
          ring
  refine (hasDerivAt_cauchyG hφ z hz).congr_deriv ?_
  rw [hmain]
  field_simp
  ring

end DifferentialEquationAux

/-- Lemma 3.1 (`u:lem:Cauchy-ode`), (1.4)/(3.2) `eq:diffeq2`, in the form
`G_p' = G_p (p φ'/φ + 2/z) - 𝓜_p` on `ℍ`, conditional on the orthogonality relation (1.2) and the
Hadamard expansion (3.5), from the local bound (2.5), the real simple zeros and the linear zero
count of Lemma 2.3. -/
theorem differentialEquation {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hφ0 : deriv φ 0 = 0) (hZ : RealSimpleZeros φ)
    (hloc : LocalBound p φ) (hcount : LinearZeroCountStatement φ)
    (hortho : OrthogonalityInput p φ) (hhad : HadamardPartialFractionInput) :
    DifferentialEquationStatement p φ :=
  differentialEquation_of_statements hφ hφ0 hZ hcount hhad
    (partialFractionSummability hp hφ hZ hloc hcount)
    (integrationByParts hp hφ hreal hφ0 hZ hloc hcount hhad)
    (zeroTermIdentity hp hφ hortho)

end PWExtremals
