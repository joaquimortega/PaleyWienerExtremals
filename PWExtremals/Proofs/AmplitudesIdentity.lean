/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Amplitudes
public import PWExtremals.PowerIdentity
public import PWExtremals.PeriodicMap

/-!
# The amplitude identity on the domain of the phase map

Helper results for `PWExtremals.Proofs.Amplitudes` (§7.1 of the paper): the identity
`φ_p = α_p z^{-2/p} ϱ_p'^{-1/p} sin(πϱ_p)` on `Ω_p` (planned statement `amplitudeIdentity`),
derived inside `ℍ` from the logarithmic forms (4.3) (`LogFormulaStatement`) and (6.2)
(`UpsilonEqOnStatement`, `LogSinPiStatement`), `Υ_p ∘ ϱ_p = Ψ_p` and the chain rule
(guide `blueprint/modules/Amplitudes.md`, §4.1).
-/

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace PWExtremals.AmplitudesIdentity


/-- For `0 < Im u` and `0 < Im v`, the principal logarithms satisfy
`log (c u / v) = log c + log u - log v` for `c > 0`. -/
theorem log_ofReal_mul_div {c : ℝ} (hc : 0 < c) {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    Complex.log ((c : ℂ) * u / v) = (Real.log c : ℂ) + Complex.log u - Complex.log v := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hau := arg_lt_pi_iff.2 (Or.inr hu.ne')
  have hav := arg_lt_pi_iff.2 (Or.inr hv.ne')
  have hau0 := arg_nonneg_iff.2 hu.le
  have hav0 := arg_nonneg_iff.2 hv.le
  have him : ((Real.log c : ℂ) + Complex.log u - Complex.log v).im = u.arg - v.arg := by
    simp [log_im]
  rw [← Complex.log_exp (x := (Real.log c : ℂ) + Complex.log u - Complex.log v)
    (by rw [him]; linarith) (by rw [him]; linarith)]
  congr 1
  rw [Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc,
    Complex.exp_log hu0, Complex.exp_log hv0]

/-- The amplitude identity on `Ω` (planned statement `amplitudeIdentity`; guide §4.1): interior
derivation from the logarithmic forms (4.3) and (6.2), `Υ_p ∘ ϱ_p = Ψ_p` and the chain rule. -/
theorem amplitudeIdentity' {p : ℝ} (hp : 0 < p) {φ W Υ ρ L : ℂ → ℂ} {Ω : Set ℂ}
    (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hW : IsNormalizedPrimitive p φ W) (hΥ : IsPeriodicPrimitive p Υ)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hU : UpsilonEqOnStatement p) (hS : LogSinPiStatement)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hΩ : IsOpen Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im) :
    AmplitudeIdentityStatement p φ ρ Ω := by
  intro z hz
  have hzH : z ∈ upperHalfPlane := hρ.subset hz
  have hwH : ρ z ∈ upperHalfPlane := hρ.mapsTo hz
  have hz0 : z ≠ 0 := fun h ↦ by
    have : (0 : ℝ) < z.im := hzH
    simp [h] at this
  have hGz := hG z hzH
  have hHw := hH (ρ z) hwH
  have hG0 : cauchyG p φ z ≠ 0 := fun h ↦ by simp [h] at hGz
  have hH0 : periodicH p (ρ z) ≠ 0 := fun h ↦ by simp [h] at hHw
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hℓ0 : (ellP p : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  -- Step 1: the chain rule for `Υ ∘ ρ = Ψ_p`.
  have hρ' : HasDerivAt ρ (deriv ρ z) z :=
    ((hρd z hz).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (Υ ∘ ρ) (p * ellP p / periodicH p (ρ z) * deriv ρ z) z :=
    (hΥ.hasDerivAt (ρ z) hwH).comp z hρ'
  have hshift : HasDerivAt (shiftedMap p W) (extremalValue p / cauchyG p φ z) z :=
    (hW.hasDerivAt z hzH).sub_const _
  have heq : Υ ∘ ρ =ᶠ[𝓝 z] shiftedMap p W := by
    filter_upwards [hΩ.mem_nhds hz] with ζ hζ using hρ.comp_eq ζ hζ
  have hder := (hcomp.congr_of_eventuallyEq heq.symm).unique hshift
  have hρ'eq : deriv ρ z =
      ((extremalValue p / (p * ellP p) : ℝ) : ℂ) * periodicH p (ρ z) / cauchyG p φ z := by
    push_cast
    field_simp at hder ⊢
    linear_combination hder
  have hρ'0 : deriv ρ z ≠ 0 := by
    rw [hρ'eq]
    have : ((extremalValue p / (p * ellP p) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < extremalValue p / (p * ellP p) := by positivity
      exact_mod_cast this.ne'
    exact div_ne_zero (mul_ne_zero this hH0) hG0
  -- Step 2: the logarithm of `ρ'`.
  have hc : 0 < extremalValue p / (p * ellP p) := by positivity
  have hlog : Complex.log (deriv ρ z) = (Real.log (extremalValue p / (p * ellP p)) : ℂ) +
      Complex.log (periodicH p (ρ z)) - Complex.log (cauchyG p φ z) := by
    rw [hρ'eq, log_ofReal_mul_div hc hHw hGz]
  -- Step 3: the logarithmic identities.
  have h4 := hF z hzH
  have h6 := hU hp Υ hΥ hwH
  have hc6 := hρ.comp_eq z hz
  rw [h6] at hc6
  simp only [periodicUpsilon, shiftedMap] at hc6
  rw [h4, Real.log_div hM.ne' Real.pi_ne_zero] at hc6
  have hpL : (p : ℂ) * L z = p * logSinPi (ρ z) - Complex.log (deriv ρ z) +
      (Real.log (extremalValue p / (p * ellP p)) : ℂ) - 2 * Complex.log z := by
    rw [hlog]
    push_cast at hc6 ⊢
    linear_combination -hc6
  have hLz : L z = logSinPi (ρ z) + Complex.log (deriv ρ z) * (-(1 / p : ℂ)) +
      (Real.log (extremalValue p / (p * ellP p)) : ℂ) * (1 / p : ℂ) +
      Complex.log z * (-(2 / p : ℂ)) := by
    field_simp
    linear_combination hpL
  -- Step 4: exponentiate.
  rw [← hL.exp_eq z hzH, hLz, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    (hS (ρ z) hwH).1, ← cpow_def_of_ne_zero hρ'0, ← cpow_def_of_ne_zero hz0]
  have hα : (alphaP p : ℂ) = Complex.exp ((Real.log (extremalValue p / (p * ellP p)) : ℂ) *
      (1 / p : ℂ)) := by
    rw [alphaP, Real.rpow_def_of_pos hc, Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hα]
  ring

end PWExtremals.AmplitudesIdentity
