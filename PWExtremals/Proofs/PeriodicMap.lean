/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PeriodicMapAux
public import PWExtremals.Univalence

/-!
# Proofs for `PeriodicMap`: Lemmas 6.1–6.2 and the map `Υ_p`

Proofs of the planned statements of `PWExtremals/PeriodicMap.lean` (Section 6.1 of the paper,
tex lines 925–978). The analysis of `H_p` (absolute convergence, `Im H_p > 0`, reflection,
periodization, the differential equation (6.1), the expansion at `i∞`) is in
`PWExtremals.Proofs.PeriodicMapAux`. This file treats the branch `logSinPi` and the map `Υ_p`:
existence and the exact form (6.2), identity (6.3), univalence, quasi-periodicity, the values
on the lines `Re z = 0` and `Re z = 1/2` (eq. (8.1)), monotonicity and the expansion at `i∞`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace PeriodicMapAux

/-! ### The branch `logSinPi` (P7) -/

/-- `‖e^{2π i z}‖ = e^{-2π Im z}`. -/
theorem norm_exp_two_pi_I_mul (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * I * z)‖ = Real.exp (-2 * Real.pi * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- For `z ∈ ℍ`, `‖e^{2π i z}‖ < 1`. -/
theorem norm_exp_two_pi_I_mul_lt_one {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖Complex.exp (2 * Real.pi * I * z)‖ < 1 := by
  have hy : 0 < z.im := hz
  rw [norm_exp_two_pi_I_mul, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- For `z ∈ ℍ`, `Re (1 - e^{2π i z}) > 0`. -/
theorem re_one_sub_exp_pos {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 < (1 - Complex.exp (2 * Real.pi * I * z)).re := by
  have h1 := norm_exp_two_pi_I_mul_lt_one hz
  have h2 := Complex.re_le_norm (Complex.exp (2 * Real.pi * I * z))
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- For `z ∈ ℍ`, `1 - e^{2π i z}` lies in the slit plane. -/
theorem one_sub_exp_mem_slitPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    1 - Complex.exp (2 * Real.pi * I * z) ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (re_one_sub_exp_pos hz))

/-- For `z ∈ ℍ`, `1 - e^{2π i z} ≠ 0`. -/
theorem one_sub_exp_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) :
    1 - Complex.exp (2 * Real.pi * I * z) ≠ 0 :=
  slitPlane_ne_zero (one_sub_exp_mem_slitPlane hz)

/-- `exp (logSinPi z) = sin (π z)` on `ℍ`. -/
theorem exp_logSinPi {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Complex.exp (logSinPi z) = Complex.sin (Real.pi * z) := by
  have hne := one_sub_exp_ne_zero hz
  set A := Complex.exp (I * Real.pi * z) with hA
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (Real.log 2) = 2 := by
    rw [← Complex.ofReal_exp, Real.exp_log two_pos]
    norm_num
  have hI : Complex.exp (I * Real.pi / 2) = I := by
    rw [show I * (Real.pi : ℂ) / 2 = Real.pi / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  have hq : Complex.exp (2 * Real.pi * I * z) = A ^ 2 := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hm : Complex.exp (-(Real.pi * z) * I) = A⁻¹ := by
    rw [hA, ← Complex.exp_neg]
    congr 1
    ring
  have hp : Complex.exp (Real.pi * z * I) = A := by
    rw [hA]
    congr 1
    ring
  unfold logSinPi
  rw [Complex.exp_add, Complex.exp_log hne, Complex.exp_sub, Complex.exp_sub, h2, hI, ← hA, hq,
    Complex.sin.eq_1, hm, hp]
  field_simp

/-- `π cot (π z) = -iπ - 2π i e^{2π i z} / (1 - e^{2π i z})` on `ℍ`. -/
theorem pi_mul_cot_eq {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Real.pi * Complex.cot (Real.pi * z) =
      -(I * Real.pi) + -(2 * Real.pi * I * Complex.exp (2 * Real.pi * I * z)) /
        (1 - Complex.exp (2 * Real.pi * I * z)) := by
  have hne := one_sub_exp_ne_zero hz
  set A := Complex.exp (I * Real.pi * z) with hA
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hq : Complex.exp (2 * Real.pi * I * z) = A ^ 2 := by
    rw [hA, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hm : Complex.exp (-(Real.pi * z) * I) = A⁻¹ := by
    rw [hA, ← Complex.exp_neg]
    congr 1
    ring
  have hp : Complex.exp (Real.pi * z * I) = A := by
    rw [hA]
    congr 1
    ring
  rw [hq] at hne ⊢
  rw [Complex.cot_eq_cos_div_sin, Complex.sin.eq_1, Complex.cos.eq_1, hm, hp]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **P7.** `logSinPi` has derivative `π cot (π z)` on `ℍ`. -/
theorem hasDerivAt_logSinPi {z : ℂ} (hz : z ∈ upperHalfPlane) :
    HasDerivAt logSinPi (Real.pi * Complex.cot (Real.pi * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * I * w))
      (Complex.exp (2 * Real.pi * I * z) * (2 * Real.pi * I)) z := by
    have := ((hasDerivAt_id z).const_mul (2 * Real.pi * I : ℂ)).cexp
    simpa using this
  have h2 := (h1.const_sub 1).clog (one_sub_exp_mem_slitPlane hz)
  have h3 : HasDerivAt (fun w : ℂ ↦ I * Real.pi / 2 - Real.log 2 - I * Real.pi * w)
      (-(I * Real.pi)) z := by
    have := ((hasDerivAt_id z).const_mul (I * Real.pi : ℂ)).const_sub
      (I * Real.pi / 2 - Real.log 2 : ℂ)
    simpa [sub_sub] using this
  have h4 := h3.add h2
  rw [pi_mul_cot_eq hz]
  convert h4 using 1
  · funext w
    rfl
  · ring

/-- The value `logSinPi (iy) = π y - log 2 + log (1 - e^{-2π y}) + iπ/2` for `y > 0`. -/
theorem logSinPi_I_mul {y : ℝ} (hy : 0 < y) :
    logSinPi (y * I) = ((Real.pi * y - Real.log 2 + Real.log (1 - Real.exp (-2 * Real.pi * y)) :
      ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * I := by
  have he : Complex.exp (2 * Real.pi * I * (y * I)) = (Real.exp (-2 * Real.pi * y) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * Real.pi * y : ℂ) * Complex.I_sq
  have hpos : 0 ≤ 1 - Real.exp (-2 * Real.pi * y) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  unfold logSinPi
  rw [he, show (1 : ℂ) - (Real.exp (-2 * Real.pi * y) : ℂ) =
    ((1 - Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log hpos]
  push_cast
  linear_combination (-(Real.pi * y) : ℂ) * Complex.I_sq

/-- `Im logSinPi (iy) = π/2` for `y > 0`. -/
theorem im_logSinPi_I_mul {y : ℝ} (hy : 0 < y) : (logSinPi (y * I)).im = Real.pi / 2 := by
  rw [logSinPi_I_mul hy, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `e^{2π i (1/2 + i y)} = -e^{-2π y}`. -/
theorem exp_two_pi_I_mul_half_add (y : ℝ) :
    Complex.exp (2 * Real.pi * I * (1 / 2 + y * I)) = -(Real.exp (-2 * Real.pi * y) : ℂ) := by
  rw [Complex.ofReal_exp, show 2 * (Real.pi : ℂ) * I * (1 / 2 + y * I) =
    Real.pi * I + ((-2 * Real.pi * y : ℝ) : ℂ) by
      push_cast
      linear_combination (2 * Real.pi * y : ℂ) * Complex.I_sq,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `logSinPi (1/2 + i y) = π y - log 2 + log (1 + e^{-2π y})` (a real number). -/
theorem logSinPi_half_add (y : ℝ) :
    logSinPi (1 / 2 + y * I) =
      ((Real.pi * y - Real.log 2 + Real.log (1 + Real.exp (-2 * Real.pi * y)) : ℝ) : ℂ) := by
  have hpos : 0 ≤ 1 + Real.exp (-2 * Real.pi * y) := by positivity
  unfold logSinPi
  rw [exp_two_pi_I_mul_half_add, show (1 : ℂ) - -(Real.exp (-2 * Real.pi * y) : ℂ) =
    ((1 + Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log hpos]
  push_cast
  linear_combination (-(Real.pi * y) : ℂ) * Complex.I_sq

/-- `Im logSinPi (1/2 + i y) = 0`. -/
theorem im_logSinPi_half_add (y : ℝ) : (logSinPi (1 / 2 + y * I)).im = 0 := by
  rw [logSinPi_half_add, Complex.ofReal_im]

/-- `logSinPi (1/2 + i) = log cosh π`, the normalization of `IsPeriodicPrimitive`. -/
theorem logSinPi_half_add_I : logSinPi (1 / 2 + I) = (Real.log (Real.cosh Real.pi) : ℂ) := by
  have h := logSinPi_half_add 1
  simp only [Complex.ofReal_one, one_mul, mul_one] at h
  rw [h]
  congr 1
  have hc : Real.cosh Real.pi = Real.exp Real.pi * (1 + Real.exp (-2 * Real.pi)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [hc, Real.log_div (by positivity) two_ne_zero, Real.log_mul (Real.exp_pos _).ne'
    (by positivity), Real.log_exp]
  ring

/-! ### The map `Υ_p` from the statements on `H_p` -/

/-- `H_p(z) ≠ 0` on `ℍ` for `p > 0`. -/
theorem periodicH_ne_zero {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z ≠ 0 := fun h ↦ by
  have := im_periodicH_pos hp hz
  rw [h, Complex.zero_im] at this
  exact lt_irrefl _ this

/-- `H_p(z)` lies in the slit plane on `ℍ` for `p > 0`. -/
theorem periodicH_mem_slitPlane {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    periodicH p z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (im_periodicH_pos hp hz).ne')

/-- **P8.** The explicit map is a normalized primitive, given the ODE (6.1). -/
theorem isPeriodicPrimitive_periodicUpsilon_of {p : ℝ} (hp : 0 < p)
    (hODE : PeriodicODEStatement p) : IsPeriodicPrimitive p (periodicUpsilon p) where
  hasDerivAt z hz := by
    have hH := hODE hp z hz
    have hH0 := periodicH_ne_zero hp hz
    have h := ((hasDerivAt_logSinPi hz).const_mul (p : ℂ)).const_add (Real.log Real.pi : ℂ)
    have h2 := h.sub (hH.clog (periodicH_mem_slitPlane hp hz))
    convert h2 using 1
    · funext w
      rfl
    · field_simp
      ring
  normalization := by
    unfold periodicUpsilon
    rw [logSinPi_half_add_I]

/-- Every normalized primitive equals `periodicUpsilon p` on `ℍ`, given the ODE (6.1). -/
theorem eqOn_periodicUpsilon_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) : EqOn Υ (periodicUpsilon p) upperHalfPlane :=
  hΥ.eqOn (isPeriodicPrimitive_periodicUpsilon_of hp hODE)

/-- **P10.** Identity (6.3), given the ODE (6.1). -/
theorem periodicPowerIdentity_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Complex.exp (p * logSinPi z) = periodicH p z / Real.pi * Complex.exp (Υ z) := by
  have hH0 := periodicH_ne_zero hp hz
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [eqOn_periodicUpsilon_of hp hODE hΥ hz]
  unfold periodicUpsilon
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hH0, ← Complex.ofReal_exp,
    Real.exp_log Real.pi_pos]
  field_simp

/-- **P11.** `Υ_p` is injective on `ℍ`. -/
theorem injOn_of_isPeriodicPrimitive {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) : InjOn Υ upperHalfPlane :=
  hΥ.injOn (mul_pos hp (ellP_pos hp)) fun _ hz ↦ im_periodicH_pos hp hz

/-- **P12.** Quasi-periodicity `Υ_p(z + 1) = Υ_p(z) - i p π`, given (6.1) and the periodicity
of `H_p`. -/
theorem upsilon_add_one_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    (hper : PeriodicHPeriodicStatement p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : Υ (z + 1) = Υ z - p * Real.pi * I := by
  have hz1 : z + 1 ∈ upperHalfPlane := by
    have hy : 0 < z.im := hz
    change 0 < (z + 1).im
    simpa using hy
  rw [eqOn_periodicUpsilon_of hp hODE hΥ hz1, eqOn_periodicUpsilon_of hp hODE hΥ hz]
  unfold periodicUpsilon
  rw [logSinPi_add_one, hper hp z hz]
  ring

/-- `Re H_p(i y) = 0`, from the reflection symmetry. -/
theorem re_periodicH_I_mul (p y : ℝ) : (periodicH p (y * I)).re = 0 := by
  have h := periodicH_neg_conj p (y * I)
  have hc : -(starRingEnd ℂ (y * I)) = y * I := by
    simp [Complex.conj_ofReal]
  rw [hc] at h
  have := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

/-- `Re H_p(1/2 + i y) = 0`, from the reflection symmetry and periodicity. -/
theorem re_periodicH_half_add {p : ℝ} (hp : 0 < p) (hper : PeriodicHPeriodicStatement p)
    {y : ℝ} (hy : 0 < y) : (periodicH p (1 / 2 + y * I)).re = 0 := by
  have h := periodicH_neg_conj p (1 / 2 + y * I)
  have hc : -(starRingEnd ℂ (1 / 2 + y * I)) + 1 = 1 / 2 + y * I := by
    apply Complex.ext <;> norm_num
  have hmem : -(starRingEnd ℂ (1 / 2 + y * I)) ∈ upperHalfPlane := by
    change 0 < (-(starRingEnd ℂ (1 / 2 + y * I))).im
    simpa using hy
  have hp1 := hper hp _ hmem
  rw [hc] at hp1
  rw [← hp1] at h
  have := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

/-- If `Re w = 0` and `Im w > 0` then `Im (log w) = π/2`. -/
theorem im_log_of_re_eq_zero {w : ℂ} (hre : w.re = 0) (him : 0 < w.im) :
    (Complex.log w).im = Real.pi / 2 := by
  rw [Complex.log_im, Complex.arg_eq_pi_div_two_iff]
  exact ⟨hre, him⟩

/-- **P13.** `Im Υ_p(1/2 + i y) = -π/2`, given (6.1) and the periodicity of `H_p`. -/
theorem im_upsilon_half_add_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    (hper : PeriodicHPeriodicStatement p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {y : ℝ}
    (hy : 0 < y) : (Υ (1 / 2 + y * I)).im = -(Real.pi / 2) := by
  have hmem : (1 / 2 + y * I : ℂ) ∈ upperHalfPlane := by
    change 0 < (1 / 2 + y * I : ℂ).im
    simpa using hy
  rw [eqOn_periodicUpsilon_of hp hODE hΥ hmem]
  unfold periodicUpsilon
  rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul,
    im_logSinPi_half_add, im_log_of_re_eq_zero (re_periodicH_half_add hp hper hy)
      (im_periodicH_pos hp hmem)]
  simp

/-- **P13.** Equation (8.1): `Im Υ_p(i y) = (p - 1) π / 2`, given (6.1). -/
theorem im_upsilon_I_mul_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {y : ℝ} (hy : 0 < y) :
    (Υ (y * I)).im = (p - 1) * Real.pi / 2 := by
  have hmem : (y * I : ℂ) ∈ upperHalfPlane := ofReal_mul_I_mem_upperHalfPlane hy
  rw [eqOn_periodicUpsilon_of hp hODE hΥ hmem]
  unfold periodicUpsilon
  rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, im_logSinPi_I_mul hy,
    im_log_of_re_eq_zero (re_periodicH_I_mul p y) (im_periodicH_pos hp hmem)]
  simp
  ring

/-- `Im (p ℓ_p / H_p(z)) < 0` on `ℍ`. -/
theorem im_periodicDeriv_neg {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ((p : ℂ) * ellP p / periodicH p z).im < 0 := by
  have := im_ofReal_div_neg (mul_pos hp (ellP_pos hp)) (im_periodicH_pos hp hz)
  simpa using this

/-- **P14.** Monotonicity of `Im Υ_p` along horizontal lines and of `Re Υ_p` along vertical
half-lines. -/
theorem upsilon_monotone {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    (∀ y : ℝ, 0 < y → StrictAnti fun x : ℝ ↦ (Υ (x + y * I)).im) ∧
      ∀ x : ℝ, StrictMonoOn (fun y : ℝ ↦ (Υ (x + y * I)).re) (Ioi 0) := by
  constructor
  · intro y hy
    have hmem : ∀ x : ℝ, (x + y * I : ℂ) ∈ upperHalfPlane := fun x ↦ by
      change 0 < ((x : ℂ) + y * I).im
      simpa using hy
    refine strictAnti_of_hasDerivAt_neg (f' := fun x : ℝ ↦
      ((p : ℂ) * ellP p / periodicH p (x + y * I)).im) (fun x ↦ ?_) fun x ↦
      im_periodicDeriv_neg hp (hmem x)
    have h1 : HasDerivAt (fun w : ℂ ↦ -I * Υ (w + y * I))
        (-I * (p * ellP p / periodicH p (x + y * I))) (x : ℂ) := by
      have := (hΥ.hasDerivAt _ (hmem x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const
        ((y : ℂ) * I))
      simpa using this.const_mul (-I)
    have h2 := h1.real_of_complex
    convert h2 using 1
    · ext x
      simp
    · simp
  · intro x
    have hmem : ∀ y : ℝ, 0 < y → (x + y * I : ℂ) ∈ upperHalfPlane := fun y hy ↦ by
      change 0 < ((x : ℂ) + y * I).im
      simpa using hy
    have hder : ∀ y : ℝ, 0 < y → HasDerivAt (fun y : ℝ ↦ (Υ (x + y * I)).re)
        (-((p : ℂ) * ellP p / periodicH p (x + y * I)).im) y := by
      intro y hy
      have h1 : HasDerivAt (fun w : ℂ ↦ Υ (x + w * I))
          ((p * ellP p / periodicH p (x + y * I)) * I) (y : ℂ) := by
        have := (hΥ.hasDerivAt _ (hmem y hy)).comp (y : ℂ)
          (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ))
        convert this using 1
        · rfl
        · ring
      have h2 := h1.real_of_complex
      convert h2 using 1
      simp
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
      (f' := fun y : ℝ ↦ -((p : ℂ) * ellP p / periodicH p (x + y * I)).im)
      (fun y hy ↦ (hder y hy).continuousAt.continuousWithinAt) (fun y hy ↦ ?_) fun y hy ↦ ?_
    · rw [interior_Ioi] at hy
      exact (hder y hy).hasDerivWithinAt
    · rw [interior_Ioi] at hy
      exact neg_pos.2 (im_periodicDeriv_neg hp (hmem y hy))

/-- `e^{-2π y} ≤ 1/2` for `y ≥ 1`. -/
theorem exp_neg_two_pi_mul_le_half {y : ℝ} (hy : 1 ≤ y) : Real.exp (-2 * Real.pi * y) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (2 * Real.pi * y)
  have h2 : 2 ≤ Real.exp (2 * Real.pi * y) := by nlinarith [Real.pi_gt_three]
  rw [show -2 * Real.pi * y = -(2 * Real.pi * y) by ring, Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The constant `κ_p = 2 log π - p log 2 - log ℓ_p`. -/
theorem upsilonConst_eq {p : ℝ} (hp : 0 < p) :
    upsilonConst p = 2 * Real.log Real.pi - p * Real.log 2 - Real.log (ellP p) := by
  have hℓ := ellP_pos hp
  unfold upsilonConst
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hℓ.ne',
    Real.log_pow, Real.log_rpow two_pos]
  push_cast
  ring

/-- If `H = (i ℓ/π) (1 + δ)` with `‖δ‖ ≤ 1/2`, then `log H = log (ℓ/π) + iπ/2 + log (1 + δ)`. -/
theorem log_I_mul_one_add {c : ℝ} (hc : 0 < c) {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    Complex.log (I * c * (1 + δ)) = Real.log c + Real.pi / 2 * I + Complex.log (1 + δ) := by
  have hre : 0 < (1 + δ).re := by
    have := Complex.abs_re_le_norm δ
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le δ.re]
  have h0 : (1 + δ) ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
  have harg : |(1 + δ).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have him : ((Real.log c : ℂ) + Real.pi / 2 * I + Complex.log (1 + δ)).im =
      Real.pi / 2 + (1 + δ).arg := by
    simp [Complex.log_im]
  rw [← Complex.log_exp (x := (Real.log c : ℂ) + Real.pi / 2 * I + Complex.log (1 + δ))]
  · congr 1
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log h0, ← Complex.ofReal_exp,
      Real.exp_log hc, Complex.exp_pi_div_two_mul_I]
    ring
  · rw [him]
    linarith [abs_lt.1 harg, Real.pi_pos]
  · rw [him]
    linarith [abs_lt.1 harg, Real.pi_pos]

/-- **P15.** The expansion of `Υ_p` at `i∞`, given (6.1) and the expansion of `H_p`. -/
theorem upsilon_asymptotic_of {p : ℝ} (hp : 0 < p) (hODE : PeriodicODEStatement p)
    (hasymp : PeriodicHAsymptoticStatement p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) :
    ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ z.im →
      ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * z)‖ ≤
        C * Real.exp (-2 * Real.pi * z.im) := by
  obtain ⟨CH, hCH⟩ := hasymp hp
  have hℓ := ellP_pos hp
  set A := Real.pi / ellP p * CH
  have hlim : Tendsto (fun y : ℝ ↦ A * Real.exp (-2 * Real.pi * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -2 * Real.pi * y) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos])
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul A
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  refine ⟨3 / 2 * p + 3 / 2 * A, max 1 Y₀, fun z hz ↦ ?_⟩
  have hy1 : 1 ≤ z.im := (le_max_left _ _).trans hz
  have hzH : z ∈ upperHalfPlane := by
    change 0 < z.im
    linarith
  set e := Real.exp (-2 * Real.pi * z.im)
  have he : 0 < e := Real.exp_pos _
  -- the logarithm of `1 - q`
  set q := Complex.exp (2 * Real.pi * I * z)
  have hq : ‖q‖ = e := norm_exp_two_pi_I_mul z
  have hq2 : ‖-q‖ ≤ 1 / 2 := by rw [norm_neg, hq]; exact exp_neg_two_pi_mul_le_half hy1
  have hlogq : ‖Complex.log (1 + -q)‖ ≤ 3 / 2 * e := by
    have := Complex.norm_log_one_add_half_le_self hq2
    rwa [norm_neg, hq] at this
  -- the logarithm of `H_p`
  set c := ellP p / Real.pi
  have hc : 0 < c := div_pos hℓ Real.pi_pos
  set δ := (periodicH p z - I * c) / (I * c)
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hHδ : periodicH p z = I * c * (1 + δ) := by
    simp only [δ]
    field_simp
    ring
  have hδ : ‖δ‖ ≤ A * e := by
    simp only [δ, c]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, div_le_iff₀ hc]
    have := hCH z hy1
    simp only [A, c] at this ⊢
    calc ‖periodicH p z - I * ((ellP p / Real.pi : ℝ) : ℂ)‖ ≤ CH * e := this
      _ = Real.pi / ellP p * CH * e * (ellP p / Real.pi) := by
        field_simp
  have hδ2 : ‖δ‖ ≤ 1 / 2 := hδ.trans (hY₀ _ ((le_max_right _ _).trans hz))
  have hlogδ : ‖Complex.log (1 + δ)‖ ≤ 3 / 2 * (A * e) :=
    (Complex.norm_log_one_add_half_le_self hδ2).trans (by gcongr)
  have hlogH : Complex.log (periodicH p z) =
      Real.log c + Real.pi / 2 * I + Complex.log (1 + δ) := by
    rw [hHδ]
    exact log_I_mul_one_add hc hδ2
  -- assemble
  have hkey : Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * z) =
      p * Complex.log (1 + -q) - Complex.log (1 + δ) := by
    rw [eqOn_periodicUpsilon_of hp hODE hΥ hzH, periodicUpsilon, hlogH, upsilonConst_eq hp,
      Real.log_div hℓ.ne' Real.pi_ne_zero]
    simp only [logSinPi, q, ← sub_eq_add_neg]
    push_cast
    ring
  rw [hkey]
  calc ‖(p : ℂ) * Complex.log (1 + -q) - Complex.log (1 + δ)‖
      ≤ ‖(p : ℂ) * Complex.log (1 + -q)‖ + ‖Complex.log (1 + δ)‖ := norm_sub_le _ _
    _ ≤ p * (3 / 2 * e) + 3 / 2 * (A * e) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
        gcongr
    _ = (3 / 2 * p + 3 / 2 * A) * e := by ring

/-! ### Toward the boundary values of `H_p` (first step of P16) -/

/-- `∫₀¹ cot (π (t - z)) dt = i` for `z ∈ ℍ` (primitive `t ↦ logSinPi (z - t) / π`). -/
theorem integral_cot_pi_mul_sub {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ∫ t in (0 : ℝ)..1, Complex.cot (Real.pi * ((t : ℂ) - z)) = I := by
  have hy : 0 < z.im := hz
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hmem : ∀ t : ℝ, z - t ∈ upperHalfPlane := fun t ↦ by
    change 0 < (z - t).im
    simpa using hy
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ logSinPi (z - t) / Real.pi)
      (Complex.cot (Real.pi * ((t : ℂ) - z))) t := by
    intro t _
    have h1 := (hasDerivAt_logSinPi (hmem t)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_sub z)
    have h2 := (h1.div_const (Real.pi : ℂ)).comp_ofReal
    refine h2.congr_deriv ?_
    rw [show (Real.pi : ℂ) * ((t : ℂ) - z) = -(Real.pi * (z - t)) by ring,
      Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_cot_pi_mul_sub hz).intervalIntegrable 0 1)]
  have h := logSinPi_add_one (z - 1)
  rw [sub_add_cancel] at h
  push_cast
  rw [sub_zero, h]
  field_simp
  ring

/-- `H_p(z) = iπ sin^p (π u) + π ∫₀¹ (sin^p (π t) - sin^p (π u)) cot (π (t - z)) dt` for
`z ∈ ℍ` and any real `u` (the centred form behind the boundary values; take `u = Re z`). -/
theorem periodicH_eq_centred {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ upperHalfPlane) (u : ℝ) :
    periodicH p z = I * Real.pi * ((Real.sin (Real.pi * u) ^ p : ℝ) : ℂ) +
      Real.pi * ∫ t in (0 : ℝ)..1, (((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) -
        ((Real.sin (Real.pi * u) ^ p : ℝ) : ℂ)) * Complex.cot (Real.pi * ((t : ℂ) - z)) := by
  have hc := continuous_cot_pi_mul_sub hz
  have hu := continuous_ofReal.comp (continuous_sin_rpow hp)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) *
      Complex.cot (Real.pi * ((t : ℂ) - z))) volume 0 1 := (hu.mul hc).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.sin (Real.pi * u) ^ p : ℝ) : ℂ) *
      Complex.cot (Real.pi * ((t : ℂ) - z))) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable 0 1
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_cot_pi_mul_sub hz, periodicH_eq_periodization hp hz]
  ring

/-! ### Conditional reductions for the boundary statements -/

/-- A strictly increasing function on `(a, b)` with limit `L` at `a⁺` stays above `L`. -/
theorem lt_of_strictMonoOn_of_tendsto_left {θ : ℝ → ℝ} {a b L : ℝ}
    (hmono : StrictMonoOn θ (Ioo a b)) (hlim : Tendsto θ (𝓝[>] a) (𝓝 L)) {x : ℝ}
    (hx : x ∈ Ioo a b) : L < θ x := by
  have ham : a < (a + x) / 2 := by linarith [hx.1]
  have hm : (a + x) / 2 ∈ Ioo a b := ⟨ham, by linarith [hx.1, hx.2]⟩
  have hLe : L ≤ θ ((a + x) / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ham] with y hy
    exact (hmono.le_iff_le ⟨hy.1, hy.2.trans hm.2⟩ hm).2 hy.2.le
  exact hLe.trans_lt (hmono hm hx (by linarith [hx.1]))

/-- A strictly increasing function on `(a, b)` with limit `L` at `b⁻` stays below `L`. -/
theorem lt_of_strictMonoOn_of_tendsto_right {θ : ℝ → ℝ} {a b L : ℝ}
    (hmono : StrictMonoOn θ (Ioo a b)) (hlim : Tendsto θ (𝓝[<] b) (𝓝 L)) {x : ℝ}
    (hx : x ∈ Ioo a b) : θ x < L := by
  have hmb : (x + b) / 2 < b := by linarith [hx.2]
  have hm : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], hmb⟩
  have hLe : θ ((x + b) / 2) ≤ L := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hmb] with y hy
    exact (hmono.le_iff_le hm ⟨hm.1.trans hy.1, hy.2⟩).2 hy.1.le
  exact (hmono hx hm (by linarith [hx.2])).trans_le hLe

/-- **P16 ⇒ P17.** The boundary arcs (6.4) give boundary values on `∂Σ_p` at every non-integer
real point (through Group C's `arcPoint_mem_frontier_periodicDomain`). -/
theorem periodicBoundaryFrontier_of_arc {p : ℝ} (hArc : PeriodicBoundaryArcStatement p) :
    PeriodicBoundaryFrontierStatement p := fun hp Υ hΥ x hx ↦ by
  obtain ⟨θ, hmono, hlo, hhi, hlim⟩ := hArc hp Υ hΥ ⌊x⌋
  have hxI : x ∈ Ioo (⌊x⌋ : ℝ) (⌊x⌋ + 1) :=
    ⟨lt_of_le_of_ne (Int.floor_le x) fun h ↦ hx _ h.symm, Int.lt_floor_add_one x⟩
  refine ⟨arcPoint p ⌊x⌋ (θ x), arcPoint_mem_frontier_periodicDomain hp
    ⟨lt_of_strictMonoOn_of_tendsto_left hmono hlo hxI,
      lt_of_strictMonoOn_of_tendsto_right hmono hhi hxI⟩, ?_⟩
  convert hlim x hxI using 3
  unfold arcPoint
  congr 3
  ring

/-- The image theorem `Υ_p(ℍ) = Σ_p` from the boundary arcs (6.4), `Υ_p(ℍ) ⊆ Σ_p` and Lemma 3.7
(univalence is now unconditional). -/
theorem periodicImageStatement_of_arc {p : ℝ} (hArc : PeriodicBoundaryArcStatement p)
    (hmaps : PeriodicMapsToStatement p) (hBS : BoundarySurjectivityStatement) :
    PeriodicImageStatement p :=
  periodicImageStatement_of (fun hp _ hΥ ↦ injOn_of_isPeriodicPrimitive hp hΥ) hmaps
    (periodicBoundaryFrontier_of_arc hArc) hBS

end PeriodicMapAux

/-! ### The planned statements of `PeriodicMap` -/

open PeriodicMapAux

/-- Periodization of `H_p` (first display of the proof of Lemma 6.1). -/
theorem periodization (p : ℝ) : PeriodizationStatement p := fun hp _ hz ↦
  periodicH_eq_periodization hp hz

/-- `H_p` is holomorphic on `ℍ` (from the differential equation (6.1)). -/
theorem periodicHDifferentiable (p : ℝ) : PeriodicHDifferentiableStatement p := fun hp _ hz ↦
  (hasDerivAt_periodicH hp hz).differentiableAt.differentiableWithinAt

/-- `Im H_p > 0` on `ℍ`. -/
theorem periodicHImPos (p : ℝ) : PeriodicHImPosStatement p := fun hp _ hz ↦
  im_periodicH_pos hp hz

/-- `H_p` is `1`-periodic on `ℍ`. -/
theorem periodicHPeriodic (p : ℝ) : PeriodicHPeriodicStatement p := fun hp _ hz ↦
  periodicH_add_one hp hz

/-- The reflection symmetry `H_p(-conj z) = -conj H_p(z)`. -/
theorem periodicHReflect (p : ℝ) : PeriodicHReflectStatement p :=
  periodicH_neg_conj p

/-- Lemma 6.1, equation (6.1), in multiplied form. -/
theorem periodicODE (p : ℝ) : PeriodicODEStatement p := fun hp _ hz ↦
  hasDerivAt_periodicH hp hz

/-- The expansion `H_p(z) = i ℓ_p / π + O(e^{-2π Im z})` (with constant `4π`). -/
theorem periodicHAsymptotic (p : ℝ) : PeriodicHAsymptoticStatement p := fun hp ↦
  ⟨4 * Real.pi, fun _ hz ↦ norm_periodicH_sub_le hp hz⟩

/-- `logSinPi` is a holomorphic branch of `log sin (π z)` on `ℍ` with derivative
`π cot (π z)`. -/
theorem logSinPi_spec : LogSinPiStatement := fun _ hz ↦
  ⟨exp_logSinPi hz, hasDerivAt_logSinPi hz⟩

/-- Existence of `Υ_p`: `periodicUpsilon p` is a normalized primitive of `p ℓ_p / H_p`. -/
theorem upsilonExists (p : ℝ) : UpsilonExistsStatement p := fun hp ↦
  isPeriodicPrimitive_periodicUpsilon_of hp (periodicODE p)

/-- Every normalized primitive equals `periodicUpsilon p` on `ℍ` (the exact form (6.2)). -/
theorem upsilonEqOn (p : ℝ) : UpsilonEqOnStatement p := fun hp _ hΥ ↦
  eqOn_periodicUpsilon_of hp (periodicODE p) hΥ

/-- Identity (6.3). -/
theorem periodicPowerIdentity (p : ℝ) : PeriodicPowerIdentityStatement p := fun hp _ hΥ _ hz ↦
  periodicPowerIdentity_of hp (periodicODE p) hΥ hz

/-- Univalence part of Lemma 6.2. -/
theorem upsilonInjOn (p : ℝ) : UpsilonInjOnStatement p := fun hp _ hΥ ↦
  injOn_of_isPeriodicPrimitive hp hΥ

/-- Quasi-periodicity `Υ_p(z + 1) = Υ_p(z) - i p π`. -/
theorem upsilonQuasiPeriodic (p : ℝ) : UpsilonQuasiPeriodicStatement p := fun hp _ hΥ _ hz ↦
  upsilon_add_one_of hp (periodicODE p) (periodicHPeriodic p) hΥ hz

/-- `Im Υ_p(1/2 + i y) = -π/2`. -/
theorem upsilonImHalfLine (p : ℝ) : UpsilonImHalfLineStatement p := fun hp _ hΥ _ hy ↦
  im_upsilon_half_add_of hp (periodicODE p) (periodicHPeriodic p) hΥ hy

/-- Equation (8.1): `Im Υ_p(i y) = (p - 1) π / 2`. -/
theorem upsilonImAxis (p : ℝ) : UpsilonImAxisStatement p := fun hp _ hΥ _ hy ↦
  im_upsilon_I_mul_of hp (periodicODE p) hΥ hy

/-- Monotonicity of `Im Υ_p` on horizontal lines and of `Re Υ_p` on vertical half-lines. -/
theorem upsilonMonotone (p : ℝ) : UpsilonMonotoneStatement p := fun hp _ hΥ ↦
  upsilon_monotone hp hΥ

/-- The expansion of `Υ_p` at `i∞`, with the constant `κ_p`. -/
theorem upsilonAsymptotic (p : ℝ) : UpsilonAsymptoticStatement p := fun hp _ hΥ ↦
  upsilon_asymptotic_of hp (periodicODE p) (periodicHAsymptotic p) hΥ

end PWExtremals
