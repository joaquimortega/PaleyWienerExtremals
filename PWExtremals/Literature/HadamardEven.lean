/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import PWExtremals.Literature.HadamardPartialFraction

/-!
# The paired Hadamard product of an even function from Tau Ceti

Proof of the external input `HadamardEvenInput` (the paired product (4.1)
`eq:paired-product`, `f(z) = ∏_{n ≥ 1} (1 - z² / τ_n²)`, used in `Uniqueness` for §4) from the
Tau Ceti theorem `TauCeti.hadamard_of_orderLE_one` (Hadamard's factorization at order at most
one, `f s = exp (a + b s) ∏'_ρ E₁(s / ρ) ^ m_ρ` with a multipliable product over `ℂ`,
`exp a = f 0` and `b = logDeriv f 0`).

The bridges are:
* exponential type gives order at most one (`orderLE_one_of_hasExpTypeLE`, from
  `PWExtremals.Literature.HadamardPartialFraction`);
* `exp a = f 0 = 1`, and `b = f'(0) = 0` because `f` is even (`deriv_eq_zero_of_even`);
* the factors `E₁(s / ρ) ^ m_ρ` differ from `1` only on the zero set, which is
  `{±τ_n : n ≥ 1}` (the zeros are real and nonzero, the positive ones are enumerated by `τ`,
  the negative ones are their reflections by evenness), and `m_{±τ_n} = 1` (simple zeros);
* the product over `ℂ` is reindexed along the injection `(n, b) ↦ ±τ_{n+1}` of `ℕ × Bool`
  (`Function.Injective.hasProd_iff`) and collapsed over the finite fibres `Bool`
  (`HasProd.prod_fiberwise`), where `E₁(s/τ) E₁(-s/τ) = 1 - s²/τ²`
  (`weierstrassFactor_one_mul_neg`).

## Main results

* `hadamardEvenInput_holds`: `HadamardEvenInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureHadamardAux

/-- The derivative at `0` of an even function vanishes (`deriv_comp_neg`). -/
theorem deriv_eq_zero_of_even {f : ℂ → ℂ} (heven : ∀ z, f (-z) = f z) : deriv f 0 = 0 := by
  have h := deriv_comp_neg f 0
  simp only [heven, neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- The pair of genus-one Weierstrass factors at `±τ`:
`E₁(s / τ) E₁(-s / τ) = 1 - s² / τ²` for `τ ≠ 0`. -/
theorem weierstrassFactor_one_mul_neg {τ : ℂ} (hτ : τ ≠ 0) (s : ℂ) :
    weierstrassFactor 1 (τ⁻¹ * s) * weierstrassFactor 1 ((-τ)⁻¹ * s) = 1 - s ^ 2 / τ ^ 2 := by
  rw [weierstrassFactor_one_left, weierstrassFactor_one_left, inv_neg, neg_mul,
    mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  field_simp
  ring

/-- The enumeration `(n, b) ↦ ±τ_{n+1}` of the nonzero zeros of an even function, as complex
numbers: `true` gives `τ_{n+1}` and `false` gives `-τ_{n+1}`. -/
def signedZero (τ : ℕ → ℝ) (x : ℕ × Bool) : ℂ :=
  if x.2 then ((τ (x.1 + 1) : ℝ) : ℂ) else -((τ (x.1 + 1) : ℝ) : ℂ)

/-- The entries `τ_{n+1}` of a zero enumeration are positive. -/
theorem ZeroEnumeration.pos {f : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : ZeroEnumeration f τ) (n : ℕ) :
    0 < τ (n + 1) := by
  have h := hτ.strictMono (Nat.succ_pos n)
  rwa [hτ.zero_eq] at h

/-- The enumeration `signedZero τ` is injective. -/
theorem signedZero_injective {f : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : ZeroEnumeration f τ) :
    Function.Injective (signedZero τ) := by
  rintro ⟨n, b⟩ ⟨m, c⟩ h
  have hn := ZeroEnumeration.pos hτ n
  have hm := ZeroEnumeration.pos hτ m
  have key : ∀ k l : ℕ, τ (k + 1) = τ (l + 1) → k = l := fun k l hkl ↦
    Nat.succ_injective (hτ.strictMono.injective hkl)
  cases b <;> cases c <;> simp only [signedZero, ite_true, ite_false, Bool.false_eq_true] at h
  · have h' : τ (n + 1) = τ (m + 1) := by exact_mod_cast neg_injective h
    rw [key n m h']
  · have h' : -τ (n + 1) = τ (m + 1) := by exact_mod_cast h
    linarith
  · have h' : τ (n + 1) = -τ (m + 1) := by exact_mod_cast h
    linarith
  · have h' : τ (n + 1) = τ (m + 1) := by exact_mod_cast h
    rw [key n m h']

/-- Every zero of an even entire function with real zeros, `f 0 ≠ 0` and positive zeros
enumerated by `τ`, is some `±τ_{n+1}`. -/
theorem mem_range_signedZero {f : ℂ → ℂ} {τ : ℕ → ℝ} (heven : ∀ z, f (-z) = f z)
    (hf0 : f 0 ≠ 0) (hZ : RealSimpleZeros f) (hτ : ZeroEnumeration f τ) {z : ℂ}
    (hz : f z = 0) : z ∈ Set.range (signedZero τ) := by
  have hre := ofReal_re_eq_of_zero hZ hz
  set t := z.re
  rw [← hre] at hz ⊢
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have hz' : f ((-t : ℝ) : ℂ) = 0 := by
      rw [ofReal_neg, heven]
      exact hz
    obtain ⟨n, hn, hτn⟩ := hτ.surj (-t) (by linarith) hz'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨(k, false), ?_⟩
    simp only [signedZero, Bool.false_eq_true, ite_false, hτn, ofReal_neg, neg_neg]
  · rw [ht, ofReal_zero] at hz
    exact (hf0 hz).elim
  · obtain ⟨n, hn, hτn⟩ := hτ.surj t ht hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨(k, true), ?_⟩
    simp only [signedZero, ite_true, hτn]

end LiteratureHadamardAux

open LiteratureHadamardAux in
/-- The paired Hadamard product `HadamardEvenInput` holds unconditionally. Proof: Tau Ceti's
`TauCeti.hadamard_of_orderLE_one` (Hadamard's factorization at order at most one), applied with
`orderLE_one_of_hasExpTypeLE`; the exponential prefactor is `1` (`f 0 = 1` and `f'(0) = 0` by
evenness), the multiplicities are `1` at the simple zeros `±τ_n`, and the product over `ℂ` is
reindexed along `signedZero τ` and paired by `HasProd.prod_fiberwise`. -/
theorem hadamardEvenInput_holds : HadamardEvenInput := by
  intro f σ τ hf heven h0 hZ hτ z
  have hf0 : f 0 ≠ 0 := by
    rw [h0]
    exact one_ne_zero
  obtain ⟨a, b, ha, hb, hfac⟩ :=
    TauCeti.hadamard_of_orderLE_one (orderLE_one_of_hasExpTypeLE hf) hf.1 hf0
  obtain ⟨hmult, hfz⟩ := hfac z
  set P : ℂ → ℂ := fun ρ ↦
    weierstrassFactor 1 (ρ⁻¹ * z) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat with hP
  -- the exponential prefactor is `1`
  have hb0 : b = 0 := by
    rw [hb, logDeriv_apply, deriv_eq_zero_of_even heven, zero_div]
  have hval : ∏' ρ : ℂ, P ρ = f z := by
    rw [hfz, hb0, zero_mul, add_zero, ha, h0, one_mul]
  -- the factors at `±τ_{n+1}`
  have hPe : ∀ x : ℕ × Bool, P (signedZero τ x) =
      weierstrassFactor 1 ((signedZero τ x)⁻¹ * z) := by
    intro x
    have hzero : f (signedZero τ x) = 0 := by
      have h1 := hτ.isZero (x.1 + 1) (Nat.le_add_left 1 x.1)
      rcases x with ⟨n, _ | _⟩
      · simp only [signedZero, Bool.false_eq_true, ite_false]
        rw [heven]
        exact h1
      · exact h1
    rw [hP]
    beta_reduce
    rw [divisor_eq_one_of_simple hf.1 hzero (hZ.2 _ hzero)]
    exact pow_one _
  -- reindex along `signedZero τ`
  have hsupp : ∀ ρ ∉ Set.range (signedZero τ), P ρ = 1 := by
    intro ρ hρ
    have hfρ : f ρ ≠ 0 := fun h ↦ hρ (mem_range_signedZero heven hf0 hZ hτ h)
    rw [hP]
    beta_reduce
    rw [(hf.1.analyticAt ρ).divisor_apply_eq_zero hfρ]
    exact pow_zero _
  have hprod : HasProd (P ∘ signedZero τ) (f z) := by
    rw [← hval]
    exact ((signedZero_injective hτ).hasProd_iff hsupp).mpr hmult.hasProd
  -- pair the factors at `τ_{n+1}` and `-τ_{n+1}`
  refine hprod.prod_fiberwise fun n ↦ ?_
  convert hasProd_fintype (fun c : Bool ↦ (P ∘ signedZero τ) (n, c)) using 1
  rw [Fintype.prod_bool]
  simp only [Function.comp_apply, hPe]
  simp only [signedZero, ite_true, Bool.false_eq_true, ite_false]
  rw [weierstrassFactor_one_mul_neg (ofReal_ne_zero.mpr (ZeroEnumeration.pos hτ n).ne')]

end PWExtremals
