/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.DifferentialEquation
public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.Meromorphic.Divisor

/-!
# The partial-fraction expansion of `f'/f` from Tau Ceti

Proof of the external input `HadamardPartialFractionInput` (the partial-fraction expansion (3.5)
`eq:sump` of the logarithmic derivative, used in `DifferentialEquation` for Lemma 3.1) from the
Tau Ceti theorems `TauCeti.OrderLE.logDeriv_eq_add_tsum` (Hadamard's partial fractions at order
at most one) and `TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div` (their
absolute convergence).

The bridges are:
* an entire function of exponential type has order at most one (`orderLE_one_of_hasExpTypeLE`,
  via `TauCeti.isBigO_exp_mul_norm_rpow`);
* the whole-plane divisor of an entire function with simple zeros is `1` at its zeros and `0`
  elsewhere (`divisor_eq_one_of_simple`, `mem_divisor_support_iff`), so Tau Ceti's sum over the
  divisor support, with multiplicities `1`, is the sum over the zero set;
* with real zeros, the divisor support is in bijection with `{t : ℝ // f t = 0}`
  (`realZeroEquiv`), along which the sum is transported by `Equiv.hasSum_iff`.

The helpers are reused by `PWExtremals.Literature.HadamardEven`.

## Main results

* `hadamardPartialFractionInput_holds`: `HadamardPartialFractionInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace LiteratureHadamardAux

/-- An entire function of exponential type at most `σ` (any real `σ`) has growth order at most
one in the sense of Tau Ceti (`TauCeti.OrderLE f 1`). Proof: the bound
`‖f z‖ ≤ C exp ((σ + 1) ‖z‖)` and `TauCeti.isBigO_exp_mul_norm_rpow`. -/
theorem orderLE_one_of_hasExpTypeLE {f : ℂ → ℂ} {σ : ℝ} (hf : HasExpTypeLE f σ) :
    TauCeti.OrderLE f 1 := by
  obtain ⟨C, hC⟩ := hf.2 1 one_pos
  refine TauCeti.orderLE_def.2 fun A' hA' ↦ ?_
  have h1 : f =O[Bornology.cobounded ℂ] fun s ↦ Real.exp ((σ + 1) * ‖s‖ ^ (1 : ℝ)) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun s ↦ ?_)
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC s
  exact h1.trans (TauCeti.isBigO_exp_mul_norm_rpow (σ + 1) hA')

/-- The whole-plane divisor of an entire function is `1` at a simple zero. -/
theorem divisor_eq_one_of_simple {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (h0 : f z = 0)
    (hd : deriv f z ≠ 0) : MeromorphicOn.divisor f Set.univ z = 1 := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun w _ ↦ hf.analyticAt w) (Set.mem_univ z),
    (hf.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd]
  simp

/-- For an entire function whose zeros are simple, the support of the whole-plane divisor is
the zero set. -/
theorem mem_divisor_support_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hZ : RealSimpleZeros f)
    (z : ℂ) : z ∈ (MeromorphicOn.divisor f Set.univ).support ↔ f z = 0 := by
  refine ⟨fun hz ↦ (hf.analyticAt z).apply_eq_zero_of_divisor_ne_zero hz, fun hz ↦ ?_⟩
  rw [Function.mem_support, divisor_eq_one_of_simple hf hz (hZ.2 z hz)]
  exact one_ne_zero

/-- For an entire function whose zeros are simple, the multiplicity `(divisor f univ ρ).toNat`
is `1` at every point `ρ` of the divisor support. -/
theorem divisor_toNat_eq_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hZ : RealSimpleZeros f)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) :
    (MeromorphicOn.divisor f Set.univ ρ).toNat = 1 := by
  have hρ : f ρ = 0 := (mem_divisor_support_iff hf hZ ρ).1 ρ.2
  rw [divisor_eq_one_of_simple hf hρ (hZ.2 ρ hρ)]
  rfl

/-- A complex zero of a function with real zeros is the real number given by its real part. -/
theorem ofReal_re_eq_of_zero {f : ℂ → ℂ} (hZ : RealSimpleZeros f) {z : ℂ} (hz : f z = 0) :
    ((z.re : ℝ) : ℂ) = z :=
  Complex.ext (by simp) (by simp [hZ.1 z hz])

/-- For an entire function with real simple zeros, the real zero set `{t : ℝ // f t = 0}` is in
bijection with the support of the whole-plane divisor, through `t ↦ (t : ℂ)`. -/
def realZeroEquiv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hZ : RealSimpleZeros f) :
    {t : ℝ // f t = 0} ≃ (MeromorphicOn.divisor f Set.univ).support where
  toFun t := ⟨((t : ℝ) : ℂ), (mem_divisor_support_iff hf hZ _).2 t.2⟩
  invFun ρ := ⟨(ρ : ℂ).re, by
    rw [ofReal_re_eq_of_zero hZ ((mem_divisor_support_iff hf hZ ρ).1 ρ.2)]
    exact (mem_divisor_support_iff hf hZ ρ).1 ρ.2⟩
  left_inv t := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (ofReal_re_eq_of_zero hZ ((mem_divisor_support_iff hf hZ ρ).1 ρ.2))

/-- Hadamard's partial fractions over the divisor support, with multiplicities `1`: for an
entire function of order at most one with simple zeros and `f 0 ≠ 0`, off the zeros,
`∑_ρ (1 / (z - ρ) + 1 / ρ) = f'(z)/f(z) - f'(0)/f(0)`, unconditionally. From
`TauCeti.OrderLE.logDeriv_eq_add_tsum` and
`TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div`. -/
theorem hasSum_divisor_support {f : ℂ → ℂ} (hO : TauCeti.OrderLE f 1) (hf : Differentiable ℂ f)
    (hZ : RealSimpleZeros f) (hf0 : f 0 ≠ 0) {z : ℂ} (hz : f z ≠ 0) :
    HasSum (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
        1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))
      (deriv f z / f z - deriv f 0 / f 0) := by
  have hS := (hO.summable_norm_divisor_mul_one_div_sub_add_one_div hf (by norm_num) z).of_norm
  have hT := hO.logDeriv_eq_add_tsum hf hf0 hz
  have hone : ∀ ρ : (MeromorphicOn.divisor f Set.univ).support,
      ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ) =
        1 / (z - ρ) + 1 / ρ := fun ρ ↦ by
    rw [divisor_toNat_eq_one hf hZ ρ, Nat.cast_one, one_mul]
  have hval : deriv f z / f z - deriv f 0 / f 0 =
      ∑' ρ : (MeromorphicOn.divisor f Set.univ).support,
        ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
    rw [← logDeriv_apply, ← logDeriv_apply, hT, add_sub_cancel_left]
  rw [hval]
  simpa only [hone] using hS.hasSum

end LiteratureHadamardAux

open LiteratureHadamardAux in
/-- The partial-fraction expansion (3.5) `HadamardPartialFractionInput` holds unconditionally.
Proof: Tau Ceti's `TauCeti.OrderLE.logDeriv_eq_add_tsum` and
`TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div` (Hadamard's partial
fractions at order at most one, absolutely convergent), applied with
`orderLE_one_of_hasExpTypeLE`; the multiplicities are `1` at simple zeros, and the sum over the
divisor support is transported to the real zero set by `realZeroEquiv`. -/
theorem hadamardPartialFractionInput_holds : HadamardPartialFractionInput := by
  intro f hf h0 hZ z hz
  have hf0 : f 0 ≠ 0 := by
    rw [h0]
    exact one_ne_zero
  have h := hasSum_divisor_support (orderLE_one_of_hasExpTypeLE hf) hf.1 hZ hf0 hz
  rw [h0, div_one] at h
  exact (realZeroEquiv hf.1 hZ).hasSum_iff.mpr h

end PWExtremals
