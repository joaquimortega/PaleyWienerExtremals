/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ZeroExpansion

/-!
# Watson's lemma and the reversion of odd expansions

Auxiliary results for the non-integer case of Theorem 1.4 (§9): Watson's lemma for the
Laplace integral `∫₀^∞ e^{-xξ} B(ξ) dξ` of an even kernel `B` holomorphic at `0` with
exponential growth on `[0, ∞)` (`ZeroExpansionAux.watson`), and the reversion of an odd
asymptotic expansion `s = t + ∑ b_j t^{-2j-1} + O(t^{-2K-1})` into
`t = s - ∑ a_j s^{-2j-1} + O(s^{-2K-1})` (`ZeroExpansionAux.reversion_fixed`,
`ZeroExpansionAux.exists_forall_oddExpansionOrder`).

For the radius `0` of the zero series (`LaplaceRadiusStatement`): the analytic reversion, which
turns a convergent zero series into a geometric bound on the Watson coefficients
(`ZeroExpansionAux.exists_abs_le_geometric_of_summable`, via the analytic inverse function
theorem), and the converse direction, in which such a bound makes the Laplace kernel entire of
exponential type and `ϱ` analytic at `∞`
(`ZeroExpansionAux.not_notAnalyticAtInfinity_of_coeff_le`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace ZeroExpansionAux

/-- `∫₀^∞ t^k e^{-rt} dt = k!/r^{k+1}`. -/
theorem integral_pow_mul_exp_neg_mul (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(r * t)) = k.factorial / r ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  rw [show (k : ℝ) + 1 - 1 = k by ring, Real.Gamma_nat_eq_factorial] at h
  have h2 : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(r * t)) =
      ∫ t in Ioi (0 : ℝ), t ^ (k : ℝ) * Real.exp (-(r * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Real.rpow_natCast]
  rw [h2, h, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div_pow]
  field_simp

/-- Integrability of `t^k e^{-rt}` on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_mul (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-(r * t))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow_mul_exp_neg_mul k hr]
  positivity

/-- The even part of a polynomial: `∑_{k<2K} y^k c_k + ∑_{k<2K} (-y)^k c_k =
2 ∑_{j<K} y^{2j} c_{2j}`. -/
theorem sum_add_sum_neg {R : Type*} [CommRing R] (c : ℕ → R) (K : ℕ) (y : R) :
    ∑ k ∈ Finset.range (2 * K), y ^ k * c k + ∑ k ∈ Finset.range (2 * K), (-y) ^ k * c k =
      2 * ∑ j ∈ Finset.range K, y ^ (2 * j) * c (2 * j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ (fun k ↦ (-y) ^ k * c k),
      Finset.sum_range_succ (fun k ↦ (-y) ^ k * c k), Finset.sum_range_succ,
      (even_two_mul K).neg_pow y, (odd_two_mul_add_one K).neg_pow y]
    linear_combination ih

/-- Taylor expansion of an even function with a power series at `0`: only the even
coefficients appear, `f(y) = ∑_{j<K} y^{2j} c_{2j} + O(‖y‖^{2K})`. -/
theorem isBigO_sub_evenSum {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜}
    {P : FormalMultilinearSeries 𝕜 𝕜 𝕜} (hf : HasFPowerSeriesAt f P 0)
    (heven : ∀ y, f (-y) = f y) (K : ℕ) :
    (fun y ↦ f y - ∑ j ∈ Finset.range K, y ^ (2 * j) * P.coeff (2 * j)) =O[𝓝 0]
      (fun y ↦ ‖y‖ ^ (2 * K)) := by
  have h1 := hf.isBigO_sub_partialSum_pow (2 * K)
  simp only [zero_add] at h1
  have h2 : (fun y ↦ f (-y) - P.partialSum (2 * K) (-y)) =O[𝓝 0]
      (fun y ↦ ‖y‖ ^ (2 * K)) := by
    have hneg : Tendsto (fun y : 𝕜 ↦ -y) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_neg (0 : 𝕜)
    have h3 := h1.comp_tendsto hneg
    refine h3.trans_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp
  refine ((h1.add h2).const_mul_left (2⁻¹ : 𝕜)).congr_left fun y ↦ ?_
  rw [heven]
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul]
  have h := sum_add_sum_neg (fun k ↦ P.coeff k) K y
  linear_combination (-(2⁻¹ : 𝕜)) * h

/-- The even Taylor polynomial `∑_{j<K} ξ^{2j} β_{2j}` of `B` at `0` (`β = P.coeff`). -/
def evenPoly (P : FormalMultilinearSeries ℂ ℂ ℂ) (K : ℕ) (ξ : ℂ) : ℂ :=
  ∑ j ∈ Finset.range K, ξ ^ (2 * j) * P.coeff (2 * j)

/-- The remainder bound behind Watson's lemma: for an even `B` with a power series at `0` and
`‖B ξ‖ ≤ C e^{bξ}` on `[0, ∞)` (`b ≥ 1`), `‖B ξ - ∑_{j<K} ξ^{2j} β_{2j}‖ ≤ C₂ ξ^{2K} e^{bξ}`
for `ξ ≥ 0`. -/
theorem remainder_bound {B : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ}
    (hP : HasFPowerSeriesAt B P 0) (heven : ∀ ξ, B (-ξ) = B ξ) {b C : ℝ} (hb : 1 ≤ b)
    (hC : ∀ ξ : ℝ, 0 ≤ ξ → ‖B ξ‖ ≤ C * Real.exp (b * ξ)) (K : ℕ) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ξ : ℝ, 0 ≤ ξ →
      ‖B ξ - evenPoly P K ξ‖ ≤ C₂ * ξ ^ (2 * K) * Real.exp (b * ξ) := by
  have h0 := (isBigO_sub_evenSum hP heven K).comp_tendsto
    (Complex.continuous_ofReal.tendsto' (0 : ℝ) 0 (by simp))
  obtain ⟨c, hc, hcw⟩ := h0.exists_pos
  obtain ⟨η, hη, hηw⟩ := Metric.eventually_nhds_iff.1 hcw.bound
  set D₀ : ℝ := ∑ j ∈ Finset.range K, ‖P.coeff (2 * j)‖ * ((2 * j).factorial : ℝ)
  refine ⟨max c ((max C 0 + D₀) / η ^ (2 * K)), le_max_of_le_left hc.le, fun ξ hξ ↦ ?_⟩
  have hexp1 : 1 ≤ Real.exp (b * ξ) := Real.one_le_exp (by positivity)
  rcases lt_or_ge ξ η with hξη | hξη
  · have h1 := hηw (show dist ξ 0 < η by rw [Real.dist_eq, sub_zero, abs_of_nonneg hξ]; exact hξη)
    simp only [Function.comp_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hξ] at h1
    calc ‖B ξ - evenPoly P K ξ‖ ≤ c * ξ ^ (2 * K) := h1
      _ ≤ max c ((max C 0 + D₀) / η ^ (2 * K)) * ξ ^ (2 * K) * 1 := by
        rw [mul_one]; gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · have hpoly : ‖evenPoly P K ξ‖ ≤ D₀ * Real.exp (b * ξ) := by
      unfold evenPoly
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hξ]
      have h2 : ξ ^ (2 * j) ≤ (2 * j).factorial * Real.exp ξ := by
        have := Real.pow_div_factorial_le_exp ξ hξ (2 * j)
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      have h3 : Real.exp ξ ≤ Real.exp (b * ξ) := Real.exp_le_exp.2 (by nlinarith)
      calc ξ ^ (2 * j) * ‖P.coeff (2 * j)‖
          ≤ (2 * j).factorial * Real.exp (b * ξ) * ‖P.coeff (2 * j)‖ := by
            gcongr; exact h2.trans (by gcongr)
        _ = _ := by ring
    have hBξ : ‖B ξ‖ ≤ max C 0 * Real.exp (b * ξ) :=
      (hC ξ hξ).trans (by gcongr; exact le_max_left _ _)
    have hratio : 1 ≤ ξ ^ (2 * K) / η ^ (2 * K) := by
      rw [le_div_iff₀ (by positivity), one_mul]; gcongr
    calc ‖B ξ - evenPoly P K ξ‖ ≤ ‖B ξ‖ + ‖evenPoly P K ξ‖ := norm_sub_le _ _
      _ ≤ (max C 0 + D₀) * Real.exp (b * ξ) := by rw [add_mul]; exact add_le_add hBξ hpoly
      _ ≤ (max C 0 + D₀) * Real.exp (b * ξ) * (ξ ^ (2 * K) / η ^ (2 * K)) :=
        le_mul_of_one_le_right (by positivity) hratio
      _ = (max C 0 + D₀) / η ^ (2 * K) * ξ ^ (2 * K) * Real.exp (b * ξ) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- `e^{-xξ}` with real `x, ξ`, as a cast of the real exponential. -/
theorem cexp_neg_mul_ofReal (x ξ : ℝ) :
    Complex.exp (-(x : ℂ) * ξ) = ((Real.exp (-(x * ξ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf

/-- `∫₀^∞ e^{-xξ} ξ^k β dξ = β k! x^{-k-1}` for real `x > 0`. -/
theorem integral_cexp_mul_pow (k : ℕ) {x : ℝ} (hx : 0 < x) (β : ℂ) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * ((ξ : ℂ) ^ k * β) =
      β * (k.factorial : ℂ) * ((x : ℂ)⁻¹) ^ (k + 1) := by
  have h1 : ∀ ξ : ℝ, Complex.exp (-(x : ℂ) * ξ) * ((ξ : ℂ) ^ k * β) =
      ((ξ ^ k * Real.exp (-(x * ξ)) : ℝ) : ℂ) * β := by
    intro ξ; rw [cexp_neg_mul_ofReal]; push_cast; ring
  simp_rw [h1]
  rw [integral_mul_const, integral_complex_ofReal, integral_pow_mul_exp_neg_mul k hx]
  push_cast
  rw [inv_pow]
  ring

/-- Integrability of `e^{-xξ} ξ^k β` on `(0, ∞)` for real `x > 0`. -/
theorem integrable_cexp_mul_pow (k : ℕ) {x : ℝ} (hx : 0 < x) (β : ℂ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (-(x : ℂ) * ξ) * ((ξ : ℂ) ^ k * β))
      (volume.restrict (Ioi 0)) := by
  have h0 : Integrable (fun ξ : ℝ ↦ ((ξ ^ k * Real.exp (-(x * ξ)) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) := (integrableOn_pow_mul_exp_neg_mul k hx).ofReal
  refine (h0.mul_const β).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [cexp_neg_mul_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Watson's lemma (finite order, real variable): for an even `B` with a power series `P` at
`0`, continuous on `ℝ` and with `‖B ξ‖ ≤ C e^{bξ}` on `[0, ∞)` (`b ≥ 1`),
`∫₀^∞ e^{-xξ} B(ξ) dξ = ∑_{j<K} β_{2j} (2j)! x^{-2j-1} + O(x^{-2K-1})` for `x ≥ 2b`. -/
theorem watson {B : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ}
    (hP : HasFPowerSeriesAt B P 0) (heven : ∀ ξ, B (-ξ) = B ξ)
    (hcont : Continuous fun ξ : ℝ ↦ B ξ) {b C : ℝ} (hb : 1 ≤ b)
    (hC : ∀ ξ : ℝ, 0 ≤ ξ → ‖B ξ‖ ≤ C * Real.exp (b * ξ)) (K : ℕ) :
    ∃ D : ℝ, ∀ x : ℝ, 2 * b ≤ x →
      ‖(∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ) -
        ∑ j ∈ Finset.range K,
          P.coeff (2 * j) * ((2 * j).factorial : ℂ) * ((x : ℂ)⁻¹) ^ (2 * j + 1)‖ ≤
        D * x⁻¹ ^ (2 * K + 1) := by
  obtain ⟨C₂, hC₂, hR⟩ := remainder_bound hP heven hb hC K
  refine ⟨C₂ * (2 * K).factorial * 2 ^ (2 * K + 1), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxb : 0 < x - b := by linarith
  -- the polynomial part
  have hpolyint : ∀ j ∈ Finset.range K, Integrable
      (fun ξ : ℝ ↦ Complex.exp (-(x : ℂ) * ξ) * ((ξ : ℂ) ^ (2 * j) * P.coeff (2 * j)))
      (volume.restrict (Ioi 0)) := fun j _ ↦ integrable_cexp_mul_pow (2 * j) hx0 _
  have hpolyval : ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * evenPoly P K ξ =
      ∑ j ∈ Finset.range K,
        P.coeff (2 * j) * ((2 * j).factorial : ℂ) * ((x : ℂ)⁻¹) ^ (2 * j + 1) := by
    simp_rw [evenPoly, Finset.mul_sum]
    rw [integral_finsetSum _ hpolyint]
    exact Finset.sum_congr rfl fun j _ ↦ integral_cexp_mul_pow (2 * j) hx0 _
  have hpolyI : Integrable (fun ξ : ℝ ↦ Complex.exp (-(x : ℂ) * ξ) * evenPoly P K ξ)
      (volume.restrict (Ioi 0)) := by
    simp_rw [evenPoly, Finset.mul_sum]
    exact integrable_finsetSum _ hpolyint
  -- the integrand with `B`
  have hnexp : ∀ ξ : ℝ, ‖Complex.exp (-(x : ℂ) * ξ)‖ = Real.exp (-(x * ξ)) := by
    intro ξ; rw [cexp_neg_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hFint : Integrable (fun ξ : ℝ ↦ Complex.exp (-(x : ℂ) * ξ) * B ξ)
      (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hxb).const_mul C)
      ((Continuous.mul (by fun_prop) hcont).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ξ hξ ↦ ?_)
    rw [norm_mul, hnexp]
    calc Real.exp (-(x * ξ)) * ‖B ξ‖ ≤ Real.exp (-(x * ξ)) * (C * Real.exp (b * ξ)) := by
          gcongr; exact hC ξ (le_of_lt hξ)
      _ = C * Real.exp (-(x - b) * ξ) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- the remainder
  have hbound : ∀ ξ ∈ Ioi (0 : ℝ), ‖Complex.exp (-(x : ℂ) * ξ) * B ξ -
      Complex.exp (-(x : ℂ) * ξ) * evenPoly P K ξ‖ ≤
        C₂ * (ξ ^ (2 * K) * Real.exp (-((x - b) * ξ))) := by
    intro ξ hξ
    rw [← mul_sub, norm_mul, hnexp]
    calc Real.exp (-(x * ξ)) * ‖B ξ - evenPoly P K ξ‖
        ≤ Real.exp (-(x * ξ)) * (C₂ * ξ ^ (2 * K) * Real.exp (b * ξ)) := by
          gcongr; exact hR ξ (le_of_lt hξ)
      _ = C₂ * (ξ ^ (2 * K) * Real.exp (-((x - b) * ξ))) := by
          rw [show -((x - b) * ξ) = -(x * ξ) + b * ξ by ring, Real.exp_add]; ring
  rw [← hpolyval, ← integral_sub hFint hpolyI]
  calc ‖∫ ξ in Ioi (0 : ℝ), (Complex.exp (-(x : ℂ) * ξ) * B ξ -
        Complex.exp (-(x : ℂ) * ξ) * evenPoly P K ξ)‖
      ≤ ∫ ξ in Ioi (0 : ℝ), C₂ * (ξ ^ (2 * K) * Real.exp (-((x - b) * ξ))) :=
        norm_integral_le_of_norm_le ((integrableOn_pow_mul_exp_neg_mul (2 * K) hxb).const_mul C₂)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
    _ = C₂ * ((2 * K).factorial / (x - b) ^ (2 * K + 1)) := by
        rw [integral_const_mul, integral_pow_mul_exp_neg_mul (2 * K) hxb]
    _ = C₂ * ((2 * K).factorial * (1 / (x - b)) ^ (2 * K + 1)) := by
        rw [one_div_pow, mul_one_div]
    _ ≤ C₂ * ((2 * K).factorial * (2 / x) ^ (2 * K + 1)) := by
        have hkey : 1 / (x - b) ≤ 2 / x := by
          rw [div_le_div_iff₀ hxb hx0]; linarith
        gcongr
    _ = C₂ * (2 * K).factorial * 2 ^ (2 * K + 1) * x⁻¹ ^ (2 * K + 1) := by
        rw [div_eq_mul_inv, mul_pow]; ring

/-! ### Reversion of odd expansions -/

/-- Along a sequence `w → 0`, `w^m = O(w^k)` for `k ≤ m`. -/
theorem pow_isBigO_pow_of_le {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) {k m : ℕ}
    (hkm : k ≤ m) : (fun n ↦ w n ^ m) =O[atTop] (fun n ↦ w n ^ k) := by
  have h1 : (fun n ↦ w n ^ (m - k)) =O[atTop] (fun _ ↦ (1 : ℝ)) := (hw.pow (m - k)).isBigO_one ℝ
  exact (h1.mul (isBigO_refl (fun n ↦ w n ^ k) atTop)).congr
    (fun n ↦ by rw [← pow_add, Nat.sub_add_cancel hkm]) (fun n ↦ one_mul _)

/-- Local Lipschitz bound for `x ↦ x^{-k}` at `1`, along sequences tending to `1`. -/
theorem inv_pow_sub_isBigO (k : ℕ) {α β : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 1))
    (hβ : Tendsto β atTop (𝓝 1)) :
    (fun n ↦ (α n)⁻¹ ^ k - (β n)⁻¹ ^ k) =O[atTop] (fun n ↦ α n - β n) := by
  have hc : ContDiffAt ℝ 1 (fun x : ℝ ↦ x⁻¹ ^ k) 1 := (contDiffAt_inv ℝ one_ne_zero).pow k
  have hs := hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  exact hs.isBigO_sub.comp_tendsto (hα.prodMk_nhds hβ)

/-- A finite sum of `O(g)` terms (written pointwise) is `O(g)`. -/
theorem isBigO_fun_sum {ι : Type*} {s : Finset ι} {A : ι → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ i ∈ s, A i =O[atTop] g) : (fun n ↦ ∑ i ∈ s, A i n) =O[atTop] g :=
  (IsBigO.sum h).congr_left fun n ↦ Finset.sum_apply n s A

/-- The fixed-point map `Θ(w, x) = 1 - ∑_{j<K} b_j w^{2j+2} x^{-2j-1}` of the reversion. -/
def theta (b : ℕ → ℝ) (K : ℕ) (w x : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range K, b j * w ^ (2 * j + 2) * x⁻¹ ^ (2 * j + 1)

/-- The iterates `U_0 = 1`, `U_{i+1}(w) = Θ(w, U_i(w))`. -/
def iterU (b : ℕ → ℝ) (K : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | i + 1 => fun w ↦ theta b K w (iterU b K i w)

/-- `U_i(0) = 1`. -/
theorem iterU_zero (b : ℕ → ℝ) (K i : ℕ) : iterU b K i 0 = 1 := by
  cases i with
  | zero => rfl
  | succ i => simp [iterU, theta]

/-- `U_i` is even. -/
theorem iterU_neg (b : ℕ → ℝ) (K i : ℕ) (w : ℝ) : iterU b K i (-w) = iterU b K i w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [iterU, theta, ih]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(Even.neg_pow ⟨j + 1, by ring⟩ w)]

/-- `U_i` is analytic at `0`. -/
theorem iterU_analyticAt (b : ℕ → ℝ) (K i : ℕ) : AnalyticAt ℝ (iterU b K i) 0 := by
  induction i with
  | zero => exact analyticAt_const
  | succ i ih =>
    have h0 : iterU b K i 0 ≠ 0 := by rw [iterU_zero]; exact one_ne_zero
    have hinv := ih.inv h0
    refine analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_)
    exact (analyticAt_const.mul (analyticAt_id.pow _)).mul (hinv.pow _)

/-- Reversion of an odd expansion, at a fixed order `K`: if `s_n - t_n = O(t_n^{-1})` and
`s_n = t_n + ∑_{j<K} b_j t_n^{-2j-1} + O(t_n^{-2K-1})` with `t_n, s_n → ∞`, then
`t_n = s_n - ∑_{j<K} a_j s_n^{-2j-1} + O(s_n^{-2K-1})` for some real `a`. -/
theorem reversion_fixed {t s : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop atTop) (b : ℕ → ℝ) (K : ℕ)
    (h0 : (fun n ↦ s n - t n) =O[atTop] (fun n ↦ (t n)⁻¹))
    (h : (fun n ↦ s n - t n - ∑ j ∈ Finset.range K, b j * (t n)⁻¹ ^ (2 * j + 1)) =O[atTop]
      (fun n ↦ (t n)⁻¹ ^ (2 * K + 1))) :
    ∃ a : ℕ → ℝ, (fun n ↦ t n - (s n - ∑ j ∈ Finset.range K, a j * (s n)⁻¹ ^ (2 * j + 1)))
      =O[atTop] (fun n ↦ (s n)⁻¹ ^ (2 * K + 1)) := by
  set w : ℕ → ℝ := fun n ↦ (s n)⁻¹ with hw
  set σ : ℕ → ℝ := fun n ↦ t n / s n with hσ
  have hw0 : Tendsto w atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hti : Tendsto (fun n ↦ (t n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hspos : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have htpos : ∀ᶠ n in atTop, 0 < t n := ht.eventually_gt_atTop 0
  -- `σ → 1` and `t⁻¹ = σ⁻¹ w`
  have hst : Tendsto (fun n ↦ s n - t n) atTop (𝓝 0) := h0.trans_tendsto hti
  have hσ1 : Tendsto σ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - (s n - t n) * w n) atTop (𝓝 (1 - 0 * 0)) :=
      tendsto_const_nhds.sub (hst.mul hw0)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hspos] with n hn
    simp only [hσ, hw]
    field_simp
    ring
  have hσinv : Tendsto (fun n ↦ (σ n)⁻¹) atTop (𝓝 1) := by simpa using hσ1.inv₀ one_ne_zero
  have htw : ∀ᶠ n in atTop, (t n)⁻¹ = (σ n)⁻¹ * w n := by
    filter_upwards [hspos, htpos] with n hs' ht'
    simp only [hσ, hw]
    field_simp
  have htO : (fun n ↦ (t n)⁻¹) =O[atTop] w :=
    ((hσinv.isBigO_one ℝ).mul (isBigO_refl w atTop)).congr'
      (htw.mono fun n hn ↦ hn.symm) (Eventually.of_forall fun n ↦ one_mul _)
  -- the defect of the fixed-point equation
  have hH1 : (fun n ↦ σ n - theta b K (w n) (σ n)) =O[atTop] (fun n ↦ w n ^ (2 * K + 2)) := by
    have h2 := ((h.trans (htO.pow _)).neg_left).mul (isBigO_refl w atTop)
    refine h2.congr' ?_ (Eventually.of_forall fun n ↦ by ring)
    filter_upwards [hspos, htw] with n hs' htw'
    have e1 : (s n - t n) * w n = 1 - σ n := by
      simp only [hσ, hw]; field_simp
    have e2 : ∀ j, b j * (t n)⁻¹ ^ (2 * j + 1) * w n =
        b j * w n ^ (2 * j + 2) * (σ n)⁻¹ ^ (2 * j + 1) := by
      intro j; rw [htw', mul_pow]; ring
    simp only [theta]
    rw [neg_mul, sub_mul, e1, Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ e2 j]
    ring
  -- the iterates approximate `σ`
  have hUt : ∀ i, Tendsto (fun n ↦ iterU b K i (w n)) atTop (𝓝 1) := by
    intro i
    have := ((iterU_analyticAt b K i).continuousAt.tendsto).comp hw0
    rwa [iterU_zero] at this
  have hθ1 : (fun n ↦ theta b K (w n) (σ n) - 1) =O[atTop] (fun n ↦ w n ^ 2) := by
    have h3 : (fun n ↦ theta b K (w n) (σ n) - 1) = fun n ↦ ∑ j ∈ Finset.range K,
        (-(b j) * w n ^ (2 * j + 2) * (σ n)⁻¹ ^ (2 * j + 1)) := by
      funext n; simp only [theta, neg_mul, Finset.sum_neg_distrib]; ring
    rw [h3]
    refine isBigO_fun_sum (A := fun j n ↦ -(b j) * w n ^ (2 * j + 2) * (σ n)⁻¹ ^ (2 * j + 1))
      fun j _ ↦ ?_
    have h4 := ((pow_isBigO_pow_of_le hw0 (show 2 ≤ 2 * j + 2 by omega)).const_mul_left
      (-(b j))).mul ((hσinv.pow (2 * j + 1)).isBigO_one ℝ)
    simpa using h4
  have hH2 : ∀ i ≤ K, (fun n ↦ σ n - iterU b K i (w n)) =O[atTop]
      (fun n ↦ w n ^ (2 * i + 2)) := by
    intro i
    induction i with
    | zero =>
      intro _
      have h5 := hH1.trans (pow_isBigO_pow_of_le hw0 (show 2 ≤ 2 * K + 2 by omega))
      refine (h5.add hθ1).congr_left fun n ↦ ?_
      simp only [iterU]
      ring
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      have hdiff : (fun n ↦ theta b K (w n) (σ n) - theta b K (w n) (iterU b K i (w n)))
          =O[atTop] (fun n ↦ w n ^ (2 * (i + 1) + 2)) := by
        have h6 : (fun n ↦ theta b K (w n) (σ n) - theta b K (w n) (iterU b K i (w n))) =
            fun n ↦ ∑ j ∈ Finset.range K, (-(b j) * w n ^ (2 * j + 2)) *
              ((σ n)⁻¹ ^ (2 * j + 1) - (iterU b K i (w n))⁻¹ ^ (2 * j + 1)) := by
          funext n
          simp only [theta]
          rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [h6]
        refine isBigO_fun_sum (A := fun j n ↦ (-(b j) * w n ^ (2 * j + 2)) *
          ((σ n)⁻¹ ^ (2 * j + 1) - (iterU b K i (w n))⁻¹ ^ (2 * j + 1))) fun j _ ↦ ?_
        have h7 := ((pow_isBigO_pow_of_le hw0 (show 2 ≤ 2 * j + 2 by omega)).const_mul_left
          (-(b j))).mul ((inv_pow_sub_isBigO (2 * j + 1) hσ1 (hUt i)).trans ih')
        refine h7.congr_right fun n ↦ ?_
        ring
      have h8 := hH1.trans (pow_isBigO_pow_of_le hw0 (show 2 * (i + 1) + 2 ≤ 2 * K + 2 by omega))
      refine (h8.add hdiff).congr_left fun n ↦ ?_
      simp only [iterU]
      ring
  -- the Taylor expansion of `U_K` (only even powers, `U_K` being even)
  obtain ⟨P, hP⟩ := iterU_analyticAt b K K
  have hT := (isBigO_sub_evenSum hP (iterU_neg b K K) (K + 1)).comp_tendsto hw0
  have hT' : (fun n ↦ iterU b K K (w n) -
      ∑ j ∈ Finset.range (K + 1), w n ^ (2 * j) * P.coeff (2 * j)) =O[atTop]
        (fun n ↦ w n ^ (2 * K + 2)) := by
    refine hT.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
    simp only [Function.comp_apply]
    rw [norm_pow, norm_pow, norm_norm, one_mul, show 2 * (K + 1) = 2 * K + 2 by ring]
  have hγ0 : P.coeff 0 = 1 := by rw [← iterU_zero b K K]; exact hP.coeff_zero 1
  refine ⟨fun j ↦ -P.coeff (2 * (j + 1)), ?_⟩
  have hfin := ((hH2 K le_rfl).add hT').mul (isBigO_refl s atTop)
  refine hfin.congr' ?_ ?_
  · filter_upwards [hspos] with n hn
    have e3 : ∀ j ∈ Finset.range K, (s n)⁻¹ ^ (2 * (j + 1)) * P.coeff (2 * (j + 1)) * s n =
        -(-P.coeff (2 * (j + 1)) * (s n)⁻¹ ^ (2 * j + 1)) := by
      intro j _
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ]
      field_simp
    simp only [hσ, hw]
    rw [Finset.sum_range_succ', hγ0, sub_add_sub_cancel, sub_mul, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl e3, Finset.sum_neg_distrib]
    field_simp
    ring
  · filter_upwards [hspos] with n hn
    simp only [hw]
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

/-! ### Gluing the finite-order expansions -/

/-- The finite-order odd expansion `t_n = s_n - ∑_{j<K} a_j s_n^{-2j-1} + O(s_n^{-2K-1})`. -/
def OddExpansionOrder (t s : ℕ → ℝ) (a : ℕ → ℝ) (K : ℕ) : Prop :=
  (fun n ↦ t n - (s n - ∑ j ∈ Finset.range K, a j * (s n)⁻¹ ^ (2 * j + 1))) =O[atTop]
    (fun n ↦ (s n)⁻¹ ^ (2 * K + 1))

/-- An expansion of order `K` is one of every lower order. -/
theorem OddExpansionOrder.mono {t s : ℕ → ℝ} {a : ℕ → ℝ} {K K' : ℕ}
    (hs : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 0)) (hKK : K' ≤ K)
    (h : OddExpansionOrder t s a K) : OddExpansionOrder t s a K' := by
  unfold OddExpansionOrder at *
  have h1 := h.trans (pow_isBigO_pow_of_le hs (show 2 * K' + 1 ≤ 2 * K + 1 by omega))
  have h2 : (fun n ↦ ∑ j ∈ Finset.Ico K' K, a j * (s n)⁻¹ ^ (2 * j + 1)) =O[atTop]
      (fun n ↦ (s n)⁻¹ ^ (2 * K' + 1)) := by
    refine isBigO_fun_sum (A := fun j n ↦ a j * (s n)⁻¹ ^ (2 * j + 1)) fun j hj ↦ ?_
    have hj' := (Finset.mem_Ico.1 hj).1
    exact (pow_isBigO_pow_of_le hs (show 2 * K' + 1 ≤ 2 * j + 1 by omega)).const_mul_left _
  refine (h1.sub h2).congr_left fun n ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico _ hKK]
  ring

/-- Truncated uniqueness of odd expansions: if `∑_{j<K} d_j w_n^{2j+1} = O(w_n^{2K+1})` along a
sequence `w_n → 0` with `w_n ≠ 0`, then `d_j = 0` for `j < K`. -/
theorem coeff_eq_zero_of_isBigO {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hw0 : ∀ᶠ n in atTop, w n ≠ 0) {K : ℕ} {d : ℕ → ℝ}
    (h : (fun n ↦ ∑ j ∈ Finset.range K, d j * w n ^ (2 * j + 1)) =O[atTop]
      (fun n ↦ w n ^ (2 * K + 1))) : ∀ j < K, d j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hmem : k ∈ Finset.range K := Finset.mem_range.2 hk
  have htail : (fun n ↦ ∑ j ∈ (Finset.range K).erase k, d j * w n ^ (2 * j + 1)) =O[atTop]
      (fun n ↦ w n ^ (2 * k + 3)) := by
    refine isBigO_fun_sum (A := fun j n ↦ d j * w n ^ (2 * j + 1)) fun j hj ↦ ?_
    obtain ⟨hjk, -⟩ := Finset.mem_erase.1 hj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp only [ih j hlt (by omega), zero_mul]
      exact isBigO_zero _ _
    · exact (pow_isBigO_pow_of_le hw (show 2 * k + 3 ≤ 2 * j + 1 by omega)).const_mul_left _
  have hmain : (fun n ↦ d k * w n ^ (2 * k + 1)) =O[atTop] (fun n ↦ w n ^ (2 * k + 3)) := by
    have h1 := h.trans (pow_isBigO_pow_of_le hw (show 2 * k + 3 ≤ 2 * K + 1 by omega))
    refine (h1.sub htail).congr_left fun n ↦ ?_
    rw [← Finset.add_sum_erase _ _ hmem]
    ring
  by_contra hne
  rw [isBigO_const_mul_left_iff hne] at hmain
  have hlo : (fun n ↦ w n ^ (2 * k + 3)) =o[atTop] (fun n ↦ w n ^ (2 * k + 1)) := by
    have h2 : (fun n ↦ w n ^ 2) =o[atTop] (fun _ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 (by simpa using hw.pow 2)
    exact (h2.mul_isBigO (isBigO_refl (fun n ↦ w n ^ (2 * k + 1)) atTop)).congr
      (fun n ↦ by ring) (fun n ↦ by ring)
  refine isLittleO_irrefl ?_ (hmain.trans_isLittleO hlo)
  exact (hw0.mono fun n hn ↦ pow_ne_zero _ hn).frequently

/-- Gluing: if for every order `K` some coefficients give an odd expansion of order `K`, then a
single sequence of coefficients gives the expansions of all orders. -/
theorem exists_forall_oddExpansionOrder {t s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (hK : ∀ K, ∃ a : ℕ → ℝ, OddExpansionOrder t s a K) :
    ∃ a : ℕ → ℝ, ∀ K, OddExpansionOrder t s a K := by
  choose A hA using hK
  have hw : Tendsto (fun n ↦ (s n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hw0 : ∀ᶠ n in atTop, (s n)⁻¹ ≠ 0 :=
    (hs.eventually_gt_atTop 0).mono fun n hn ↦ inv_ne_zero hn.ne'
  -- two expansions of order `K` agree below `K`
  have huniq : ∀ {a a' : ℕ → ℝ} {K : ℕ}, OddExpansionOrder t s a K →
      OddExpansionOrder t s a' K → ∀ j < K, a j = a' j := by
    intro a a' K ha ha' j hj
    have hd := coeff_eq_zero_of_isBigO hw hw0 (d := fun j ↦ a j - a' j) (K := K)
      ((ha.sub ha').congr_left fun n ↦ by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring)
    exact sub_eq_zero.1 (hd j hj)
  refine ⟨fun j ↦ A (j + 1) j, fun K ↦ ?_⟩
  refine (hA K).congr_left fun n ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK := Finset.mem_range.1 hj
  rw [huniq ((hA K).mono hw (show j + 1 ≤ K by omega)) (hA (j + 1)) j (by omega)]

/-! ### Analytic reversion: geometric growth of the Watson coefficients -/

/-- Truncated uniqueness of power expansions: if `∑_{k<K} d_k w_n^k = O(w_n^K)` along a sequence
`w_n → 0` with `w_n ≠ 0`, then `d_k = 0` for `k < K`. -/
theorem coeff_eq_zero_of_isBigO_pow {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0))
    (hw0 : ∀ᶠ n in atTop, w n ≠ 0) {K : ℕ} {d : ℕ → ℝ}
    (h : (fun n ↦ ∑ k ∈ Finset.range K, d k * w n ^ k) =O[atTop] (fun n ↦ w n ^ K)) :
    ∀ k < K, d k = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hmem : k ∈ Finset.range K := Finset.mem_range.2 hk
  have htail : (fun n ↦ ∑ j ∈ (Finset.range K).erase k, d j * w n ^ j) =O[atTop]
      (fun n ↦ w n ^ (k + 1)) := by
    refine isBigO_fun_sum (A := fun j n ↦ d j * w n ^ j) fun j hj ↦ ?_
    obtain ⟨hjk, -⟩ := Finset.mem_erase.1 hj
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp only [ih j hlt (by omega), zero_mul]
      exact isBigO_zero _ _
    · exact (pow_isBigO_pow_of_le hw (show k + 1 ≤ j by omega)).const_mul_left _
  have hmain : (fun n ↦ d k * w n ^ k) =O[atTop] (fun n ↦ w n ^ (k + 1)) := by
    have h1 := h.trans (pow_isBigO_pow_of_le hw (show k + 1 ≤ K by omega))
    refine (h1.sub htail).congr_left fun n ↦ ?_
    rw [← Finset.add_sum_erase _ _ hmem]
    ring
  by_contra hne
  rw [isBigO_const_mul_left_iff hne] at hmain
  have hlo : (fun n ↦ w n ^ (k + 1)) =o[atTop] (fun n ↦ w n ^ k) := by
    have h2 : (fun n ↦ w n) =o[atTop] (fun _ ↦ (1 : ℝ)) := (isLittleO_one_iff ℝ).2 hw
    exact (h2.mul_isBigO (isBigO_refl (fun n ↦ w n ^ k) atTop)).congr
      (fun n ↦ by ring) (fun n ↦ by ring)
  refine isLittleO_irrefl ?_ (hmain.trans_isLittleO hlo)
  exact (hw0.mono fun n hn ↦ pow_ne_zero _ hn).frequently

/-- The odd part of a polynomial: `∑_{k<2K} [k odd] g(⌊k/2⌋) x^k = ∑_{j<K} g_j x^{2j+1}`. -/
theorem sum_range_odd {R : Type*} [CommSemiring R] (g : ℕ → R) (K : ℕ) (x : R) :
    ∑ k ∈ Finset.range (2 * K), (if Odd k then g (k / 2) else 0) * x ^ k =
      ∑ j ∈ Finset.range K, g j * x ^ (2 * j + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ¬ Odd (2 * K) := Nat.not_odd_iff_even.2 (even_two_mul K)
    have h3 : (2 * K + 1) / 2 = K := by omega
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    simp only [h1, odd_two_mul_add_one K, ↓reduceIte, h3, zero_mul, add_zero]

/-- Step A of the radius argument (analytic reversion): let `t_n, s_n → ∞` with
`s_n = t_n + ∑_{j<K} b_j t_n^{-2j-1} + O(t_n^{-2K-1})` and
`t_n = s_n - ∑_{j<K} c_j s_n^{-2j-1} + O(s_n^{-2K-1})` for every `K`. If `∑ |c_j| r^{2j+1}`
converges for some `r > 0`, then the `b_j` grow at most geometrically. -/
theorem exists_abs_le_geometric_of_summable {t s : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop atTop) {b c : ℕ → ℝ}
    (hb : ∀ K, (fun n ↦ s n - t n - ∑ j ∈ Finset.range K, b j * (t n)⁻¹ ^ (2 * j + 1))
      =O[atTop] (fun n ↦ (t n)⁻¹ ^ (2 * K + 1)))
    (hc : ∀ K, OddExpansionOrder t s c K) {r : ℝ} (hr : 0 < r)
    (hsum : Summable fun j ↦ |c j| * r ^ (2 * j + 1)) :
    ∃ C q : ℝ, 0 ≤ q ∧ ∀ j, |b j| ≤ C * q ^ (2 * j) := by
  -- the series `S(y) = ∑ c_j y^j` and `F(w) = w S(w²) = ∑ c_j w^{2j+1}`
  set PS := FormalMultilinearSeries.ofScalars ℝ c with hPS
  let r2 : NNReal := ⟨r ^ 2, by positivity⟩
  have hr2 : (r2 : ℝ) = r ^ 2 := rfl
  have hrad : (r2 : ENNReal) ≤ PS.radius := by
    refine PS.le_radius_of_summable_norm ?_
    refine (hsum.div_const r).congr fun j ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, hr2]
    field_simp
    ring
  have hrad0 : 0 < PS.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (by rw [← NNReal.coe_pos, hr2]; positivity)) hrad
  set S := PS.sum
  have hS : HasFPowerSeriesAt S PS 0 := (PS.hasFPowerSeriesOnBall hrad0).hasFPowerSeriesAt
  have hSa : AnalyticAt ℝ S 0 := hS.analyticAt
  set F : ℝ → ℝ := fun y ↦ y * S (y ^ 2) with hF
  have hFa : AnalyticAt ℝ F 0 :=
    analyticAt_id.mul (hSa.comp_of_eq (analyticAt_id.pow 2) (by simp))
  -- the sequences `w = 1/s`, `u = 1/t`
  set w : ℕ → ℝ := fun n ↦ (s n)⁻¹ with hw
  set u : ℕ → ℝ := fun n ↦ (t n)⁻¹ with hu
  have hw0 : Tendsto w atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hs
  have hu0 : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hspos : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have htpos : ∀ᶠ n in atTop, 0 < t n := ht.eventually_gt_atTop 0
  -- `E = s - t - F(w) = O(w^m)` for every `m`
  have hE : ∀ m, (fun n ↦ s n - t n - F (w n)) =O[atTop] (fun n ↦ w n ^ m) := by
    intro m
    have hw2 : Tendsto (fun n ↦ w n ^ 2) atTop (𝓝 0) := by simpa using hw0.pow 2
    have h1 : (fun n ↦ S (w n ^ 2) - ∑ j ∈ Finset.range m, c j * (w n ^ 2) ^ j) =O[atTop]
        (fun n ↦ w n ^ (2 * m)) := by
      have h2 := (hS.isBigO_sub_partialSum_pow m).comp_tendsto hw2
      refine (h2.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))).congr_left
        fun n ↦ ?_
      · simp [norm_pow, pow_mul]
      · simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum, hPS,
          FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have h3 := ((hc m).add (h1.mul (isBigO_refl w atTop))).neg_left
    refine (h3.trans ?_).congr_left fun n ↦ ?_
    · refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))
        (pow_isBigO_pow_of_le hw0 (show m ≤ 2 * m + 1 by omega))
      simp [w, pow_succ]
    · simp only [hF, sub_mul, Finset.sum_mul]
      have e : ∀ j ∈ Finset.range m, c j * (w n ^ 2) ^ j * w n = c j * (s n)⁻¹ ^ (2 * j + 1) := by
        intro j _; simp only [hw]; ring
      rw [Finset.sum_congr rfl e]
      ring
  -- `G(w) = w / (1 - w F(w))`, its local inverse `H` and `Ψ = F ∘ H`
  set Dn : ℝ → ℝ := fun y ↦ 1 - y * F y with hDn
  set G : ℝ → ℝ := fun y ↦ y / Dn y with hG
  have hDa : AnalyticAt ℝ Dn 0 := analyticAt_const.sub (analyticAt_id.mul hFa)
  have hD0 : Dn 0 = 1 := by simp [hDn]
  have hD0' : Dn 0 ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hGa : AnalyticAt ℝ G 0 := analyticAt_id.div hDa hD0'
  have hG0 : G 0 = 0 := by simp [hG]
  have hGd : deriv G 0 = 1 := by
    have h := (hasDerivAt_id (0 : ℝ)).div hDa.differentiableAt.hasDerivAt hD0'
    rw [show G = id / Dn from rfl, h.deriv, hD0]
    simp
  have hG' : deriv G 0 ≠ 0 := by rw [hGd]; exact one_ne_zero
  set H := hGa.hasStrictDerivAt.localInverse G (deriv G 0) 0 hG'
  have hHa : AnalyticAt ℝ H (G 0) := hGa.analyticAt_localInverse hG'
  have hHG : H (G 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hleft : ∀ᶠ y in 𝓝 0, H (G y) = y := hGa.hasStrictDerivAt.eventually_left_inverse hG'
  set Ψ : ℝ → ℝ := F ∘ H with hΨ
  have hΨa : AnalyticAt ℝ Ψ 0 := by
    have h := hFa.comp_of_eq hHa hHG
    rwa [hG0] at h
  -- `u - G(w) = O(w^m)`
  have hDt : Tendsto (fun n ↦ Dn (w n)) atTop (𝓝 1) := by
    rw [← hD0]; exact hDa.continuousAt.tendsto.comp hw0
  have huG : ∀ m, (fun n ↦ u n - G (w n)) =O[atTop] (fun n ↦ w n ^ m) := by
    intro m
    have hb1 : Tendsto (fun n ↦ w n * u n / Dn (w n)) atTop (𝓝 (0 * 0 / 1)) :=
      (hw0.mul hu0).div hDt one_ne_zero
    rw [mul_zero, zero_div] at hb1
    refine ((hE m).mul (hb1.isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun n ↦ mul_one _)
    filter_upwards [hspos, htpos, hDt.eventually_ne one_ne_zero] with n hs' ht' hD'
    have e : Dn (w n) * s n = s n - F (w n) := by
      simp only [hDn, hw]; field_simp
    simp only [hG]
    generalize Dn (w n) = d at e hD' ⊢
    generalize F (w n) = f at e ⊢
    simp only [hw, hu]
    field_simp
    linear_combination -e
  -- `s - t - Ψ(u) = O(w^m)`: `Ψ(G(w)) = F(w)` and `Ψ` is locally Lipschitz at `0`
  have hGw : Tendsto (fun n ↦ G (w n)) atTop (𝓝 0) := by
    rw [← hG0]; exact hGa.continuousAt.tendsto.comp hw0
  have hΨu : ∀ m, (fun n ↦ s n - t n - Ψ (u n)) =O[atTop] (fun n ↦ w n ^ m) := by
    intro m
    have hL := hΨa.hasStrictDerivAt.hasStrictFDerivAt.isBigO_sub.comp_tendsto
      (hGw.prodMk_nhds hu0)
    have h2 := hL.trans ((huG m).neg_left.congr_left fun n ↦ by simp)
    refine ((hE m).add h2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hw0.eventually hleft] with n hn
    simp only [Function.comp_apply, hΨ, hn]
    ring
  -- `w = O(u)`
  have hwu : w =O[atTop] u := by
    have hst : Tendsto (fun n ↦ s n - t n) atTop (𝓝 0) := by
      have h1 := (hb 0).trans_tendsto (by simpa using hu0)
      simpa using h1
    have hts : Tendsto (fun n ↦ 1 - (s n - t n) * w n) atTop (𝓝 (1 - 0 * 0)) :=
      tendsto_const_nhds.sub (hst.mul hw0)
    rw [mul_zero, sub_zero] at hts
    refine ((hts.isBigO_one ℝ).mul (isBigO_refl u atTop)).congr' ?_
      (Eventually.of_forall fun n ↦ one_mul _)
    filter_upwards [hspos, htpos] with n hs' ht'
    simp only [hw, hu]
    field_simp
    ring
  -- the Taylor expansion of `Ψ` at `0`
  obtain ⟨PΨ, hPΨ⟩ := hΨa
  have hT : ∀ M, (fun n ↦ Ψ (u n) - ∑ k ∈ Finset.range M, PΨ.coeff k * u n ^ k) =O[atTop]
      (fun n ↦ u n ^ M) := by
    intro M
    have h1 := (hPΨ.isBigO_sub_partialSum_pow M).comp_tendsto hu0
    refine (h1.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_))).congr_left
      fun n ↦ ?_
    · simp [norm_pow]
    · simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum,
        FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  -- comparison of the coefficients
  have hcoeff : ∀ j, PΨ.coeff (2 * j + 1) = b j := by
    intro j
    have h1 : (fun n ↦ ∑ k ∈ Finset.range (2 * (j + 1)),
        (PΨ.coeff k - if Odd k then b (k / 2) else 0) * u n ^ k) =O[atTop]
          (fun n ↦ u n ^ (2 * (j + 1))) := by
      have hA := hT (2 * (j + 1))
      have hB := (hΨu (2 * (j + 1))).trans (hwu.pow _)
      have hC := (hb (j + 1)).trans
        (pow_isBigO_pow_of_le hu0 (show 2 * (j + 1) ≤ 2 * (j + 1) + 1 by omega))
      refine ((hA.neg_left.sub hB).add hC).congr_left fun n ↦ ?_
      simp only [sub_mul, Finset.sum_sub_distrib, sum_range_odd]
      ring
    have h2 := coeff_eq_zero_of_isBigO_pow hu0 (htpos.mono fun n hn ↦ inv_ne_zero hn.ne') h1
      (2 * j + 1) (by omega)
    have h3 : (2 * j + 1) / 2 = j := by omega
    simp only [odd_two_mul_add_one j, ↓reduceIte, h3] at h2
    linarith
  -- the positive radius of `Ψ` gives the geometric bound
  obtain ⟨R, hR⟩ := hPΨ
  obtain ⟨ρ0, hρ0, hρ0R⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hR.r_pos
  obtain ⟨M, -, hM⟩ := PΨ.norm_mul_pow_le_of_lt_radius (lt_of_lt_of_le hρ0R hR.r_le)
  have hρ0' : (0 : ℝ) < ρ0 := by exact_mod_cast hρ0
  refine ⟨M / ρ0, (ρ0 : ℝ)⁻¹, by positivity, fun j ↦ ?_⟩
  have h := hM (2 * j + 1)
  rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, hcoeff j, Real.norm_eq_abs] at h
  rw [inv_pow, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  calc |b j| * (ρ0 * ρ0 ^ (2 * j)) = |b j| * ρ0 ^ (2 * j + 1) := by ring
    _ ≤ M := h

/-! ### Radius of convergence: the Laplace kernel is entire -/

/-- The horizontal strip `{|Im ξ| < c}` is convex. -/
theorem convex_strip (c : ℝ) : Convex ℝ {ξ : ℂ | |ξ.im| < c} := by
  have h : {ξ : ℂ | |ξ.im| < c} = Complex.imLm ⁻¹' Ioo (-c) c := by
    ext ξ; simp [abs_lt]
  rw [h]
  exact (convex_Ioo _ _).linear_preimage _

/-- Steps 5–8 of the radius argument: if the Taylor coefficients of the Laplace kernel `B` at `0`
satisfy `‖β_k‖ k! ≤ C q^k`, then `B` is entire of exponential type, and termwise integration
of the Laplace integral shows that `ϱ(x) - x - 1/2 + 1/p = ∑ β_k k! x^{-k-1}` for large real
`x`, contradicting `NotAnalyticAtInfinity`. -/
theorem not_notAnalyticAtInfinity_of_coeff_le {p a : ℝ} {ρ : ℂ → ℂ} {B : ℂ → ℂ}
    {P : FormalMultilinearSeries ℂ ℂ ℂ}
    (hBd : DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi}) (hP : HasFPowerSeriesAt B P 0)
    (hρ : ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ)
    {C q : ℝ} (hq : 0 ≤ q) (hC : ∀ k, ‖P.coeff k‖ * k.factorial ≤ C * q ^ k) :
    ¬ NotAnalyticAtInfinity p a ρ := by
  intro hNA
  apply hNA
  have hcoef : ∀ k, ‖P.coeff k‖ ≤ C * q ^ k / k.factorial := fun k ↦ by
    rw [le_div_iff₀ (by positivity)]; exact hC k
  -- the sum `P.sum` of the series is entire
  have hrad : P.radius = ⊤ := by
    refine P.radius_eq_top_of_summable_norm fun r ↦ ?_
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (q * r)).mul_left C)
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    calc ‖P.coeff n‖ * (r : ℝ) ^ n ≤ C * q ^ n / n.factorial * (r : ℝ) ^ n := by
          gcongr; exact hcoef n
      _ = C * ((q * r) ^ n / n.factorial) := by rw [mul_pow]; ring
  have hBt : HasFPowerSeriesOnBall P.sum P 0 ⊤ := by
    have h := P.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rwa [hrad] at h
  have hloc : B =ᶠ[𝓝 0] P.sum := by
    obtain ⟨r, hr⟩ := hP
    filter_upwards [Metric.eball_mem_nhds 0 hr.r_pos] with y hy
    simpa using hr.sum hy
  -- identity theorem in the strip
  set U : Set ℂ := {ξ : ℂ | |ξ.im| < 2 * Real.pi}
  have hUo : IsOpen U := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have h0U : (0 : ℂ) ∈ U := by simp [U, Real.pi_pos]
  have hEq : EqOn B P.sum U :=
    (hBd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hBt.analyticAt_of_mem (by simp)) (convex_strip _).isPreconnected h0U hloc
  have hreal : ∀ ξ : ℝ, B ξ = P.sum ξ := fun ξ ↦ hEq (by simp [U, Real.pi_pos])
  refine ⟨q + 1, fun k ↦ P.coeff k * k.factorial, by positivity, ?_, fun x hx ↦ ?_⟩
  · have hq1 : 0 < q + 1 := by positivity
    have hr0 : 0 ≤ q / (q + 1) := by positivity
    have hr1 : q / (q + 1) < 1 := by rw [div_lt_one hq1]; linarith
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * (q + 1)⁻¹))
    rw [norm_mul, Complex.norm_natCast]
    calc ‖P.coeff k‖ * (k.factorial : ℝ) * (q + 1)⁻¹ ^ (k + 1)
        ≤ C * q ^ k * (q + 1)⁻¹ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (hC k) (by positivity)
      _ = C * (q + 1)⁻¹ * (q / (q + 1)) ^ k := by rw [div_eq_mul_inv, mul_pow, pow_succ]; ring
  · have hxa : a < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxq : q + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    rw [hρ x (by simpa using hxa)]
    congr 1
    set F : ℕ → ℝ → ℂ := fun k ξ ↦ Complex.exp (-(x : ℂ) * ξ) * ((ξ : ℂ) ^ k * P.coeff k)
      with hF
    have hnorm : ∀ k, ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖ = ‖P.coeff k‖ * (k.factorial / x ^ (k + 1)) := by
      intro k
      rw [← integral_pow_mul_exp_neg_mul k hx0, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      simp only [hF, norm_mul, norm_pow, cexp_neg_mul_ofReal, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (mem_Ioi.1 hξ), abs_of_pos (Real.exp_pos _)]
      ring
    have hsum : Summable fun k ↦ ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖ := by
      have hr0 : 0 ≤ q / x := by positivity
      have hr1 : q / x < 1 := by rw [div_lt_one hx0]; linarith
      refine Summable.of_nonneg_of_le (fun k ↦ by rw [hnorm]; positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * x⁻¹))
      rw [hnorm]
      calc ‖P.coeff k‖ * (k.factorial / x ^ (k + 1))
          = ‖P.coeff k‖ * k.factorial * (x ^ (k + 1))⁻¹ := by ring
        _ ≤ C * q ^ k * (x ^ (k + 1))⁻¹ := mul_le_mul_of_nonneg_right (hC k) (by positivity)
        _ = C * x⁻¹ * (q / x) ^ k := by rw [div_eq_mul_inv, mul_pow, pow_succ, inv_pow]; ring
    calc ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ
        = ∫ ξ in Ioi (0 : ℝ), ∑' k, F k ξ := by
          congr 1; funext ξ
          rw [hreal ξ, FormalMultilinearSeries.sum, ← tsum_mul_left]
          congr 1; funext k
          rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
      _ = ∑' k, ∫ ξ in Ioi (0 : ℝ), F k ξ :=
          (integral_tsum_of_summable_integral_norm
            (fun k ↦ integrable_cexp_mul_pow k hx0 _) hsum).symm
      _ = ∑' k, P.coeff k * k.factorial * (x : ℂ)⁻¹ ^ (k + 1) := by
          congr 1; funext k
          exact integral_cexp_mul_pow k hx0 _

end ZeroExpansionAux

end PWExtremals
