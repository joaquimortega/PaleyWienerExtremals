/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary
public import PWExtremals.Proofs.CorrectionInHardyStrip

/-!
# `F = G_p log φ_p / z²` belongs to `H²` (§5.2, tex lines 774–775)

Proof of `CorrectionInHardyStatement` (module `Monotonicity`): for the extremal function `φ_p`,
`F(z) = G_p(z) log φ_p(z) / z²` satisfies `sup_{y > 0} ∫ |F(x + iy)|² dx < ∞`.

The source's argument (`Im G_p(x + i0)` bounded, hence `G_p(· + i0) ∈ BMO`, and
`|log φ_p(z)| ≤ C|z|` away from the zeros) does not control the logarithmic singularities of
`log φ_p` at the zeros uniformly (notebook NB-046). The proof here uses the phase map of §6
instead of the BMO step; the hypotheses `EnvelopeBound` and `BoundedImaginaryPartInput` of the
statement are not used.

* **Symmetry.** `φ_p` is even and real, so `‖F(-x + iy)‖ = ‖F(x + iy)‖`; only `x ≥ 0` matters.
* **The quadrant `Re z > K`** (inside the domain `Ω_p` of the phase map `ϱ_p`). There
  `ϱ_p' = (𝓜_p/(p ℓ_p)) H_p(ϱ_p)/G_p` and
  `log φ_p = log sin(π ϱ_p) - p⁻¹ log ϱ_p' + p⁻¹ log (𝓜_p/(p ℓ_p)) - 2 p⁻¹ log z`
  (`phase_identities`; these are the two identities behind the amplitude formula of §7.1).
  Since `H_p` is bounded on `ℍ` and `ϱ_p' = 1 + O(1/(Re z)²)`, `G_p` is **bounded** in the
  quadrant, and `|log φ_p(z)| ≤ C (1 + |z|) + |log |1 - e^{2π i ϱ_p(z)}||`. The last term is
  square integrable on horizontal unit intervals, uniformly in the height, by the change of
  variables `u = Re ϱ_p(x + iy)` (`Proofs.CorrectionInHardyLogSin`).
* **The strip `0 ≤ Re z ≤ K`** (`Proofs.CorrectionInHardyStrip`): monotonicity of `Im log φ_p`
  along horizontal lines and of `log |φ_p|` along vertical lines (from the partial fractions of
  `φ_p'/φ_p`), the boundary continuity of `G_p`, and the local integrability of `log² |φ_p|`.

The literature inputs are those of §§2–6 (`MainAssemblyAux.LiteratureInputs`) and
`SchwarzReflectionInput` (for the Laplace representation of `ϱ_p`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology
open scoped ENNReal

namespace CorrectionInHardyAux

open MainAssemblyAux

/-! ### `H_p` is bounded on `ℍ` -/

/-- The centred form `K_p` of `H_p` is `1`-periodic on `ℂ`. -/
theorem boundaryForm_add_intCast (p : ℝ) (z : ℂ) (n : ℤ) :
    PeriodicBoundaryAux.boundaryForm p (z + n) = PeriodicBoundaryAux.boundaryForm p z := by
  have hre : (z + n).re = z.re + n := by simp
  have him : (z + n).im = z.im := by simp
  have h1 : ∀ s : ℝ, PeriodicMapAux.periodicDensity p (z.re + n + s) =
      PeriodicMapAux.periodicDensity p (z.re + s) := fun s ↦ by
    rw [add_right_comm]
    exact PeriodicMapAux.periodicDensity_add_int p _ n
  unfold PeriodicBoundaryAux.boundaryForm PeriodicBoundaryAux.centredIntegrand
  simp only [hre, him, h1, PeriodicMapAux.periodicDensity_add_int]

/-- `H_p` is bounded on `ℍ`: it is `1`-periodic, extends continuously to the real axis and
tends to `i ℓ_p/π` at `i∞`. -/
theorem exists_norm_periodicH_le {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ upperHalfPlane, ‖periodicH p w‖ ≤ C := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (PeriodicBoundaryAux.continuous_boundaryForm hp).continuousOn
  have hℓ := ellP_pos hp
  have hπ := Real.pi_pos
  refine ⟨max M (ellP p / Real.pi + 4 * Real.pi), le_max_of_le_right (by positivity),
    fun w hw ↦ ?_⟩
  have hwim : 0 < w.im := hw
  rcases le_total w.im 1 with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have hre : (w + ((-⌊w.re⌋ : ℤ) : ℂ)).re = w.re - ⌊w.re⌋ := by simp [sub_eq_add_neg]
    have him : (w + ((-⌊w.re⌋ : ℤ) : ℂ)).im = w.im := by simp
    rw [PeriodicBoundaryAux.periodicH_eq_boundaryForm hp hw,
      ← boundaryForm_add_intCast p w (-⌊w.re⌋)]
    refine hM _ ⟨?_, ?_⟩
    · change (w + ((-⌊w.re⌋ : ℤ) : ℂ)).re ∈ Icc (0 : ℝ) 1
      rw [hre]
      exact ⟨by linarith [Int.floor_le w.re], by linarith [Int.lt_floor_add_one w.re]⟩
    · change (w + ((-⌊w.re⌋ : ℤ) : ℂ)).im ∈ Icc (0 : ℝ) 1
      rw [him]
      exact ⟨hwim.le, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := PeriodicMapAux.norm_periodicH_sub_le hp h
    have h2 : ‖I * ((ellP p / Real.pi : ℝ) : ℂ)‖ = ellP p / Real.pi := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h3 : Real.exp (-2 * Real.pi * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h4 : ‖periodicH p w‖ ≤ ‖periodicH p w - I * ((ellP p / Real.pi : ℝ) : ℂ)‖ +
        ‖I * ((ellP p / Real.pi : ℝ) : ℂ)‖ := by
      have := norm_add_le (periodicH p w - I * ((ellP p / Real.pi : ℝ) : ℂ))
        (I * ((ellP p / Real.pi : ℝ) : ℂ))
      rwa [sub_add_cancel] at this
    rw [h2] at h4
    nlinarith

/-! ### The Laplace part of the phase is bounded -/

/-- `‖∫₀^∞ e^{-zξ} B(ξ) dξ‖` is bounded on the half-plane `Re z ≥ a + 2`. -/
theorem exists_norm_laplace_le {a : ℝ} {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a + 2 ≤ z.re →
      ‖∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ‖ ≤ C := by
  obtain ⟨C, hC⟩ := AmplitudesLaplace.kernel_bound hB one_pos
  refine ⟨max C 0, le_max_right _ _, fun z hz ↦ ?_⟩
  have hint : IntegrableOn (fun t : ℝ ↦ max C 0 * Real.exp (-t)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (max C 0)
  have hval : ∫ t in Ioi (0 : ℝ), max C 0 * Real.exp (-t) = max C 0 := by
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [← hval]
  refine norm_integral_le_of_norm_le hint ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht0 : 0 < t := ht
  have hBt := hC t
  rw [abs_of_pos ht0] at hBt
  rw [norm_mul, neg_mul, AmplitudesLaplace.norm_cexp_neg_mul_ofReal]
  calc Real.exp (-(z.re * t)) * ‖B t‖
      ≤ Real.exp (-(z.re * t)) * (C * Real.exp ((a + 1) * t)) :=
        mul_le_mul_of_nonneg_left hBt (Real.exp_pos _).le
    _ = C * Real.exp (-((z.re - a - 1) * t)) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ max C 0 * Real.exp (-t) := by
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          (le_max_right _ _)
        nlinarith

/-! ### The phase data of §§6–7 -/

/-- The data of §§6–7 for an extremal function (the body of `MainAssemblyAux.amplitudeData`,
keeping the phase map): a normalized primitive `W`, a phase map `ρ` on `Ω_p` with a Laplace
kernel `B`, and a quadrant `{Re z > R, Im z > 0}` inside `Ω_p`. -/
theorem exists_phaseData {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hU : UniqueExtremal p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    ∃ (W ρ B : ℂ → ℂ) (a R : ℝ), IsNormalizedPrimitive p φ W ∧
      IsPhaseMap p W (periodicUpsilon p) ρ (phaseDomain p W) ∧ IsLaplaceKernel a B ∧
      (∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) ∧
      {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ phaseDomain p W := by
  obtain ⟨W, hW⟩ := exists_normalizedPrimitive hp hφ
  have hRB := phaseRealBoundary_of_inputs hp hI
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hax : ImagAxisPhaseStatement p W := imagAxisPhase_of_even hW fun x ↦ by rw [hev]
  have hCI := conformalImage_of_inputs hp hI hφ hW
  have hcorr := correctionLimit_of_inputs hp hI hφ
  have hΥ := upsilonExists p hp
  have hImg := periodicImage_upsilon hp hI
  have hT := tipPreimage_of_inputs hp hI
  have hQ : PhaseDomainQuadrantStatement p := phaseDomainQuadrant p
  have hSplit := phaseSplitting_of_inputs hp hI hS hRB
  obtain ⟨a₀, ha₀, htip⟩ := hT hp φ W hφ hev hW hCI
  have hR : {z : ℂ | a₀ < z.re ∧ 0 < z.im} ⊆ phaseDomain p W :=
    fun z hz ↦ hQ hp φ W a₀ hφ hev hW hCI hax ha₀ htip
      ⟨by linarith [hz.1], hz.2, by linarith [hz.1, Complex.re_le_norm z]⟩
  by_cases hN : ∃ N : ℕ, 2 / p = N
  · obtain ⟨a, ha, ρ, hρ, B, hBd, hev', hconj, hb, hρB⟩ :=
      laplaceRepresentationResonant_of_splitting hSplit hT hQ (phaseAxisResonant p) hp hN φ W _
        hφ hev hW hcorr hCI hax hΥ hImg
    have hB : IsLaplaceKernel a B := isLaplaceKernel_of_entire ha.le hBd hev' hconj hb
    exact ⟨W, ρ, B, a, a₀, hW, hρ, hB, hρB, hR⟩
  · obtain ⟨a, -, ρ, hρ, hL⟩ :=
      laplaceRepresentation_of_splitting hSplit hT hp φ W _ hφ hev hW hcorr hCI hax hΥ hImg
    obtain ⟨B, hB, hρB⟩ := hL.exists_isLaplaceKernel
    exact ⟨W, ρ, B, a, a₀, hW, hρ, hB, hρB, hR⟩

/-- The two exact identities behind the amplitude formula of §7.1, on the domain `Ω` of the
phase map: `G_p = (𝓜_p/(p ℓ_p)) H_p(ϱ_p)/ϱ_p'` (chain rule for `Υ_p ∘ ϱ_p = Ψ_p`) and
`L = log sin(π ϱ_p) - p⁻¹ log ϱ_p' + p⁻¹ log (𝓜_p/(p ℓ_p)) - 2 p⁻¹ log z` (from (4.3) and (6.2);
this is the logarithm of the amplitude identity, derived inside the proof of
`AmplitudesIdentity.amplitudeIdentity'`). -/
theorem phase_identities {p : ℝ} (hp : 0 < p) {φ W ρ L : ℂ → ℂ} {Ω : Set ℂ}
    (hM : 0 < extremalValue p) (hW : IsNormalizedPrimitive p φ W)
    (hF : LogFormulaStatement p φ W L) (hρ : IsPhaseMap p W (periodicUpsilon p) ρ Ω)
    (hΩ : IsOpen Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im) {z : ℂ} (hz : z ∈ Ω) :
    deriv ρ z ≠ 0 ∧
      cauchyG p φ z =
        ((extremalValue p / (p * ellP p) : ℝ) : ℂ) * periodicH p (ρ z) / deriv ρ z ∧
      L z = logSinPi (ρ z) + Complex.log (deriv ρ z) * (-(1 / p : ℂ)) +
        (Real.log (extremalValue p / (p * ellP p)) : ℂ) * (1 / p : ℂ) +
        Complex.log z * (-(2 / p : ℂ)) := by
  have hℓ : 0 < ellP p := ellP_pos hp
  have hΥ : IsPeriodicPrimitive p (periodicUpsilon p) := upsilonExists p hp
  have hzH : z ∈ upperHalfPlane := hρ.subset hz
  have hwH : ρ z ∈ upperHalfPlane := hρ.mapsTo hz
  have hGz := hG z hzH
  have hHw := periodicHImPos p hp (ρ z) hwH
  have hG0 : cauchyG p φ z ≠ 0 := fun h ↦ by simp [h] at hGz
  have hH0 : periodicH p (ρ z) ≠ 0 := fun h ↦ by simp [h] at hHw
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hℓ0 : (ellP p : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hρ' : HasDerivAt ρ (deriv ρ z) z :=
    ((hρd z hz).differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have hcomp : HasDerivAt (periodicUpsilon p ∘ ρ)
      (p * ellP p / periodicH p (ρ z) * deriv ρ z) z :=
    (hΥ.hasDerivAt (ρ z) hwH).comp z hρ'
  have hshift : HasDerivAt (shiftedMap p W) (extremalValue p / cauchyG p φ z) z :=
    (hW.hasDerivAt z hzH).sub_const _
  have heq : periodicUpsilon p ∘ ρ =ᶠ[𝓝 z] shiftedMap p W := by
    filter_upwards [hΩ.mem_nhds hz] with ζ hζ using hρ.comp_eq ζ hζ
  have hder := (hcomp.congr_of_eventuallyEq heq.symm).unique hshift
  have hρ'eq : deriv ρ z =
      ((extremalValue p / (p * ellP p) : ℝ) : ℂ) * periodicH p (ρ z) / cauchyG p φ z := by
    push_cast
    field_simp at hder ⊢
    linear_combination hder
  have hc : 0 < extremalValue p / (p * ellP p) := by positivity
  have hc0 : ((extremalValue p / (p * ellP p) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hρ'0 : deriv ρ z ≠ 0 := by
    rw [hρ'eq]
    exact div_ne_zero (mul_ne_zero hc0 hH0) hG0
  have hlog : Complex.log (deriv ρ z) = (Real.log (extremalValue p / (p * ellP p)) : ℂ) +
      Complex.log (periodicH p (ρ z)) - Complex.log (cauchyG p φ z) := by
    rw [hρ'eq, AmplitudesIdentity.log_ofReal_mul_div hc hHw hGz]
  have h4 := hF z hzH
  have hc6 := hρ.comp_eq z hz
  simp only [periodicUpsilon, shiftedMap] at hc6
  rw [h4, Real.log_div hM.ne' Real.pi_ne_zero] at hc6
  have hpL : (p : ℂ) * L z = p * logSinPi (ρ z) - Complex.log (deriv ρ z) +
      (Real.log (extremalValue p / (p * ellP p)) : ℂ) - 2 * Complex.log z := by
    rw [hlog]
    push_cast at hc6 ⊢
    linear_combination -hc6
  refine ⟨hρ'0, ?_, ?_⟩
  · rw [hρ'eq]
    field_simp
  · field_simp
    linear_combination hpL

/-! ### Bounds in the quadrant -/

/-- `|log t| ≤ 1` for `1/2 ≤ t ≤ 2`. -/
theorem abs_log_le_one {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 2) : |Real.log t| ≤ 1 := by
  have ht : 0 < t := by linarith
  have ha := Real.log_le_sub_one_of_pos ht
  have hb := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
  rw [Real.log_inv] at hb
  have hinv : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ht two_pos]
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Elementary inequality used to absorb constants: `S + T n ≤ (X + S + T + Y)(1 + n)`. -/
theorem add_mul_le_absorb {X S T Y n : ℝ} (hX : 0 ≤ X) (hS : 0 ≤ S) (hT : 0 ≤ T) (hY : 0 ≤ Y)
    (hn : 0 ≤ n) : S + T * n ≤ (X + S + T + Y) * (1 + n) := by
  nlinarith [mul_nonneg hX hn, mul_nonneg hS hn, mul_nonneg hY hn]

/-- The norm of `ℓ = logSinPi w - p⁻¹ log d + p⁻¹ log c - 2 p⁻¹ log z` when `|d|` is close to
`1`, `|z| ≥ 1` and `|w| ≤ |z| + κ`. -/
theorem norm_le_of_phase_identity {p κ c : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) {ℓ w d z : ℂ}
    (h : ℓ = logSinPi w + Complex.log d * ((-(1 / p) : ℝ) : ℂ) +
      ((Real.log c : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ) + Complex.log z * ((-(2 / p) : ℝ) : ℂ))
    (hd1 : 1 / 2 ≤ ‖d‖) (hd2 : ‖d‖ ≤ 2) (hz : 1 ≤ ‖z‖) (hw : ‖w‖ ≤ ‖z‖ + κ) :
    ‖ℓ‖ ≤ (7 + Real.pi * κ + (1 + Real.pi) / p + |Real.log c| / p + 2 * Real.pi / p +
        (Real.pi + 2 / p)) * (1 + ‖z‖) +
      |Real.log ‖1 - Complex.exp (2 * Real.pi * I * w)‖| := by
  have hπ := Real.pi_pos
  have hp1 : 0 < 1 / p := by positivity
  have hlogd : ‖Complex.log d‖ ≤ 1 + Real.pi :=
    (norm_log_le_abs_log_add_pi _).trans (add_le_add_left (abs_log_le_one hd1 hd2) _)
  have hlogz : ‖Complex.log z‖ ≤ ‖z‖ + Real.pi := by
    refine (norm_log_le_abs_log_add_pi _).trans (add_le_add_left ?_ _)
    rw [abs_of_nonneg (Real.log_nonneg hz)]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ‖z‖)
    linarith
  have h1 := norm_logSinPi_le w
  have h2 : ‖Complex.log d * ((-(1 / p) : ℝ) : ℂ)‖ ≤ (1 + Real.pi) / p := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hp1]
    calc ‖Complex.log d‖ * (1 / p) ≤ (1 + Real.pi) * (1 / p) :=
          mul_le_mul_of_nonneg_right hlogd hp1.le
      _ = (1 + Real.pi) / p := by ring
  have h3 : ‖((Real.log c : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ)‖ = |Real.log c| / p := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hp1]
    ring
  have h4 : ‖Complex.log z * ((-(2 / p) : ℝ) : ℂ)‖ ≤ 2 / p * ‖z‖ + 2 * Real.pi / p := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / p)]
    calc ‖Complex.log z‖ * (2 / p) ≤ (‖z‖ + Real.pi) * (2 / p) :=
          mul_le_mul_of_nonneg_right hlogz (by positivity)
      _ = 2 / p * ‖z‖ + 2 * Real.pi / p := by ring
  have h5 : ‖ℓ‖ ≤ ‖logSinPi w‖ + ‖Complex.log d * ((-(1 / p) : ℝ) : ℂ)‖ +
      ‖((Real.log c : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ)‖ +
      ‖Complex.log z * ((-(2 / p) : ℝ) : ℂ)‖ := by
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  have h6 : Real.pi * ‖w‖ ≤ Real.pi * ‖z‖ + Real.pi * κ := by
    have := mul_le_mul_of_nonneg_left hw hπ.le
    linarith
  have hS0 : 0 ≤ 7 + Real.pi * κ + (1 + Real.pi) / p + |Real.log c| / p + 2 * Real.pi / p := by
    positivity
  have hT0 : 0 ≤ Real.pi + 2 / p := by positivity
  have hfin := add_mul_le_absorb (le_refl (0 : ℝ)) hS0 hT0 (le_refl (0 : ℝ)) (norm_nonneg z)
  rw [h3] at h5
  have hexp : (Real.pi + 2 / p) * ‖z‖ = Real.pi * ‖z‖ + 2 / p * ‖z‖ := by ring
  rw [zero_add, add_zero] at hfin
  linarith

/-- The imaginary part of `ℓ = logSinPi w - p⁻¹ log d + p⁻¹ log c - 2 p⁻¹ log z` when
`|Re w| ≤ |Re z| + κ`. -/
theorem abs_im_le_of_phase_identity {p κ c : ℝ} (hp : 0 < p) (hκ : 0 ≤ κ) {ℓ w d z : ℂ}
    (h : ℓ = logSinPi w + Complex.log d * ((-(1 / p) : ℝ) : ℂ) +
      ((Real.log c : ℝ) : ℂ) * ((1 / p : ℝ) : ℂ) + Complex.log z * ((-(2 / p) : ℝ) : ℂ))
    (hw : |w.re| ≤ |z.re| + κ) :
    |ℓ.im| ≤ (7 + Real.pi * κ + 3 * Real.pi / p + Real.pi) * (1 + |z.re|) := by
  have hπ := Real.pi_pos
  have hp1 : 0 < 1 / p := by positivity
  have him : ℓ.im = (logSinPi w).im + (Complex.log d).im * (-(1 / p)) +
      (Complex.log z).im * (-(2 / p)) := by
    rw [h]
    simp only [Complex.add_im, Complex.im_mul_ofReal, ← Complex.ofReal_mul, Complex.ofReal_im,
      add_zero]
  have h1 := abs_im_logSinPi_le w
  have h2 : |(Complex.log d).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi _
  have h3 : |(Complex.log z).im| ≤ Real.pi := by
    rw [Complex.log_im]
    exact Complex.abs_arg_le_pi _
  have a1 : |(Complex.log d).im * (-(1 / p))| ≤ Real.pi / p := by
    rw [abs_mul, abs_neg, abs_of_pos hp1]
    calc |(Complex.log d).im| * (1 / p) ≤ Real.pi * (1 / p) :=
          mul_le_mul_of_nonneg_right h2 hp1.le
      _ = Real.pi / p := by ring
  have a2 : |(Complex.log z).im * (-(2 / p))| ≤ 2 * Real.pi / p := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / p)]
    calc |(Complex.log z).im| * (2 / p) ≤ Real.pi * (2 / p) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * Real.pi / p := by ring
  have a3 := abs_add_le ((logSinPi w).im + (Complex.log d).im * (-(1 / p)))
    ((Complex.log z).im * (-(2 / p)))
  have a4 := abs_add_le (logSinPi w).im ((Complex.log d).im * (-(1 / p)))
  have h5 : Real.pi * |w.re| ≤ Real.pi * |z.re| + Real.pi * κ := by
    have := mul_le_mul_of_nonneg_left hw hπ.le
    linarith
  have h10 : Real.pi / p + 2 * Real.pi / p = 3 * Real.pi / p := by ring
  have hS0 : 0 ≤ 7 + Real.pi * κ + 3 * Real.pi / p := by positivity
  have hfin := add_mul_le_absorb (le_refl (0 : ℝ)) hS0 hπ.le (le_refl (0 : ℝ)) (abs_nonneg z.re)
  rw [zero_add, add_zero] at hfin
  rw [him]
  linarith

/-- **The quadrant.** There are a map `ρ` (the phase map `ϱ_p`), a threshold `R₁ ≥ 1` and a
constant `C` such that, for `Re z > R₁` and `Im z > 0`: `ρ` is differentiable at `z` with
`1/2 ≤ Re ρ'(z) ≤ 2` and `Im ρ(z) > 0`; `|G_p(z)| ≤ C`;
`|L(z)| ≤ C (1 + |z|) + |log |1 - e^{2π i ρ(z)}||`; and `|Im L(z)| ≤ C (1 + |Re z|)`. -/
theorem exists_quadrant_bounds {p : ℝ} (hp : 0 < p) (hI : LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hU : UniqueExtremal p) {φ L : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hL : IsLogBranch φ L) :
    ∃ (ρ : ℂ → ℂ) (R₁ C : ℝ), 1 ≤ R₁ ∧ 0 ≤ C ∧ ∀ z : ℂ, R₁ < z.re → 0 < z.im →
      (HasDerivAt ρ (deriv ρ z) z ∧ 1 / 2 ≤ (deriv ρ z).re ∧ (deriv ρ z).re ≤ 2 ∧
        0 < (ρ z).im) ∧
      ‖cauchyG p φ z‖ ≤ C ∧
      ‖L z‖ ≤ C * (1 + ‖z‖) + |Real.log ‖1 - Complex.exp (2 * Real.pi * I * ρ z)‖| ∧
      |(L z).im| ≤ C * (1 + |z.re|) := by
  obtain ⟨W, ρ, B, a, R, hW, hρ, hB, hρB, hR⟩ := exists_phaseData hp hI hS hU hφ
  have D := sectionThree hp hI hφ hW
  have hM := hφ.extremalValue_pos hp
  have hℓ := ellP_pos hp
  have hF : LogFormulaStatement p φ W L :=
    logFormula hp hφ hW hL D.ode (cauchyNearZero hφ D.real)
  obtain ⟨hΩ, hρd⟩ := phaseMapHolomorphic p hp φ W _ ρ hW (upsilonExists p hp)
    (periodicImage_upsilon hp hI) hρ
  obtain ⟨σ₁, hσ₁⟩ := AmplitudesLaplace.exists_norm_laplace_kernelOne_le hB (η := 1 / 2)
    (by norm_num)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_laplace_le hB
  obtain ⟨CH, hCH0, hCH⟩ := exists_norm_periodicH_le hp
  have hc0 : 0 < extremalValue p / (p * ellP p) := by positivity
  have hp1 : 0 < 1 / p := by positivity
  have hκ0 : 0 ≤ 1 / 2 + 1 / p + Cb := by positivity
  set c := extremalValue p / (p * ellP p)
  set κ := 1 / 2 + 1 / p + Cb
  set CA := 7 + Real.pi * κ + (1 + Real.pi) / p + |Real.log c| / p + 2 * Real.pi / p +
    (Real.pi + 2 / p)
  set CB := 7 + Real.pi * κ + 3 * Real.pi / p + Real.pi
  have hCA0 : 0 ≤ CA := by positivity
  have hCB0 : 0 ≤ CB := by positivity
  have hCG0 : 0 ≤ 2 * c * CH := by positivity
  refine ⟨ρ, max (max R (a + 2)) (max σ₁ 1), 2 * c * CH + CA + CB,
    le_max_of_le_right (le_max_right _ _), by positivity, fun z hzre hzim ↦ ?_⟩
  have hzR : R < z.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hzre
  have hza2 : a + 2 ≤ z.re :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hzre.le
  have hza : a < z.re := by linarith
  have hzσ : σ₁ < z.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hzre
  have hz1 : 1 < z.re := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hzre
  have hzΩ : z ∈ phaseDomain p W := hR ⟨hzR, hzim⟩
  have hwH : ρ z ∈ upperHalfPlane := hρ.mapsTo hzΩ
  have hzn : 1 ≤ ‖z‖ := hz1.le.trans (Complex.re_le_norm z)
  -- the derivative of the phase
  have hd := AmplitudesLaplace.deriv_eq_of_laplace hB hρB hza
  have hw := hσ₁ z hzσ
  have hdre : 1 / 2 ≤ (deriv ρ z).re := by
    rw [hd]
    linarith [AmplitudesLaplace.sub_le_re_one_add hw]
  have hdn : ‖deriv ρ z‖ ≤ 3 / 2 := by
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hdn' : 1 / 2 ≤ ‖deriv ρ z‖ := hdre.trans (Complex.re_le_norm _)
  have hdre2 : (deriv ρ z).re ≤ 2 := (Complex.re_le_norm _).trans (by linarith)
  have hρ' : HasDerivAt ρ (deriv ρ z) z :=
    ((hρd z hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)).hasDerivAt
  -- the phase is close to `z`
  have hρz : ‖ρ z - z‖ ≤ κ := by
    rw [hρB z hza]
    unfold laplacePhase
    have e : z + 1 / 2 - 1 / (p : ℂ) + (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ) - z =
        ((1 / 2 - 1 / p : ℝ) : ℂ) + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ := by
      push_cast
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |1 / 2 - 1 / p| ≤ 1 / 2 + 1 / p := by
      rw [abs_le]
      constructor <;> linarith
    have hκ : κ = 1 / 2 + 1 / p + Cb := rfl
    linarith [hCb z hza2]
  have hρn : ‖ρ z‖ ≤ ‖z‖ + κ := by
    have := norm_add_le (ρ z - z) z
    rw [sub_add_cancel] at this
    linarith
  have hρre : |(ρ z).re| ≤ |z.re| + κ := by
    have h1 : |(ρ z).re - z.re| ≤ κ := by
      have := Complex.abs_re_le_norm (ρ z - z)
      rw [Complex.sub_re] at this
      exact this.trans hρz
    have h2 := abs_sub_abs_le_abs_sub (ρ z).re z.re
    linarith
  -- the identities
  obtain ⟨-, hGeq, hLeq⟩ := phase_identities hp hM hW hF hρ hΩ hρd
    (fun z hz ↦ im_cauchyG_pos hp hφ hz) hzΩ
  have e1 : (-(1 / p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (1 / p : ℂ) = ((1 / p : ℝ) : ℂ) := by
    push_cast
    ring
  have e3 : (-(2 / p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, e2, e3] at hLeq
  have hG : ‖cauchyG p φ z‖ ≤ 2 * c * CH := by
    rw [hGeq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le,
      div_le_iff₀ (by linarith)]
    have h1 := mul_le_mul_of_nonneg_left (hCH (ρ z) hwH) hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdn' hCG0
    linarith
  have hLn := norm_le_of_phase_identity hp hκ0 hLeq hdn' (hdn.trans (by norm_num)) hzn hρn
  have hLi := abs_im_le_of_phase_identity hp hκ0 hLeq hρre
  have hn1 : 0 ≤ 1 + ‖z‖ := by positivity
  have hn2 : 0 ≤ 1 + |z.re| := by positivity
  refine ⟨⟨hρ', hdre, hdre2, hwH⟩, by linarith, ?_, ?_⟩
  · have h1 : CA * (1 + ‖z‖) ≤ (2 * c * CH + CA + CB) * (1 + ‖z‖) :=
      mul_le_mul_of_nonneg_right (by linarith) hn1
    linarith
  · have h1 : CB * (1 + |z.re|) ≤ (2 * c * CH + CA + CB) * (1 + |z.re|) :=
      mul_le_mul_of_nonneg_right (by linarith) hn2
    linarith

/-! ### Horizontal lines in the quadrant -/

/-- **A horizontal unit interval in the quadrant.** With the bounds of
`exists_quadrant_bounds`, the integral of `|F(x + iy)|²` over `k ≤ x ≤ k + 1`, `k > R₁`, is
`O(k⁻²)` uniformly in `y > 0`: `G_p` is bounded, and the logarithmic singularity of `L` is
integrated by the change of variables `u = Re ρ(x + iy)`. -/
theorem lintegral_quadrant_unit_le {p : ℝ} {φ L ρ : ℂ → ℂ} {R₁ C : ℝ} (hR₁ : 1 ≤ R₁)
    (hC : 0 ≤ C)
    (hQ : ∀ z : ℂ, R₁ < z.re → 0 < z.im →
      (HasDerivAt ρ (deriv ρ z) z ∧ 1 / 2 ≤ (deriv ρ z).re ∧ (deriv ρ z).re ≤ 2 ∧
        0 < (ρ z).im) ∧
      ‖cauchyG p φ z‖ ≤ C ∧
      ‖L z‖ ≤ C * (1 + ‖z‖) + |Real.log ‖1 - Complex.exp (2 * Real.pi * I * ρ z)‖| ∧
      |(L z).im| ≤ C * (1 + |z.re|))
    {Jr : ℝ} (hJr : 0 ≤ Jr) (hJ : ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t ≤ ENNReal.ofReal Jr)
    {k y : ℝ} (hk : R₁ < k) (hy : 0 < y) :
    ∫⁻ x in Icc k (k + 1), ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) ≤
      ENNReal.ofReal ((8 * C ^ 4 + 192 * C ^ 2 * Jr) / k ^ 2) := by
  have hk1 : 1 ≤ k := hR₁.trans hk.le
  have hk0 : 0 < k := by linarith
  have hmem : ∀ x ∈ Icc k (k + 1),
      R₁ < ((x : ℂ) + y * I).re ∧ 0 < ((x : ℂ) + y * I).im := fun x hx ↦
    ⟨by simpa using lt_of_lt_of_le hk hx.1, by simpa using hy⟩
  -- the change of variables `u = Re ρ(x + iy)`
  have hu : ∀ x ∈ Icc k (k + 1), HasDerivAt (fun x : ℝ ↦ (ρ ((x : ℂ) + y * I)).re)
      ((deriv ρ ((x : ℂ) + y * I)).re) x := by
    intro x hx
    obtain ⟨⟨hd, -, -, -⟩, -⟩ := hQ _ (hmem x hx).1 (hmem x hx).2
    have h2 : HasDerivAt (fun w : ℂ ↦ ρ (w + y * I)) (deriv ρ ((x : ℂ) + y * I)) (x : ℂ) :=
      HasDerivAt.comp_add_const (x : ℂ) ((y : ℂ) * I) hd
    exact h2.real_of_complex
  have hcv := lintegral_sinWeight_comp_le hu
    (fun x hx ↦ (hQ _ (hmem x hx).1 (hmem x hx).2).1.2.1)
    (fun x hx ↦ (hQ _ (hmem x hx).1 (hmem x hx).2).1.2.2.1)
  -- the pointwise bound
  have hpt : ∀ x ∈ Icc k (k + 1),
      ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) ≤
        ENNReal.ofReal (8 * C ^ 4 / k ^ 2) + ENNReal.ofReal (2 * C ^ 2 / k ^ 2) *
          (16 * sinWeight ((ρ ((x : ℂ) + y * I)).re)) := by
    intro x hx
    obtain ⟨⟨-, -, -, hρim⟩, hG, hLn, -⟩ := hQ _ (hmem x hx).1 (hmem x hx).2
    set z : ℂ := (x : ℂ) + y * I with hz
    set lam := |Real.log ‖1 - Complex.exp (2 * Real.pi * I * ρ z)‖| with hlam
    have hzre : z.re = x := by simp [hz]
    have hzk : k ≤ ‖z‖ := hx.1.trans (hzre ▸ Complex.re_le_norm z)
    have hz1 : 1 ≤ ‖z‖ := hk1.trans hzk
    have hreal : ‖correctionF p φ L z‖ ^ 2 ≤
        8 * C ^ 4 / k ^ 2 + 2 * C ^ 2 / k ^ 2 * lam ^ 2 := by
      have hF : ‖correctionF p φ L z‖ ^ 2 = ‖cauchyG p φ z‖ ^ 2 * ‖L z‖ ^ 2 / ‖z‖ ^ 4 := by
        unfold correctionF
        rw [norm_div, norm_mul, norm_pow, div_pow, mul_pow, ← pow_mul]
      have hGsq : ‖cauchyG p φ z‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
      have hLsq : ‖L z‖ ^ 2 ≤ 8 * C ^ 2 * ‖z‖ ^ 2 + 2 * lam ^ 2 := by
        have h1 : ‖L z‖ ≤ 2 * C * ‖z‖ + lam := by
          have := mul_le_mul_of_nonneg_left hz1 hC
          linarith
        have h2 : ‖L z‖ ^ 2 ≤ (2 * C * ‖z‖ + lam) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (2 * C * ‖z‖ - lam)]
      have hz2 : k ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hk0.le hzk 2
      have hz2' : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
      have h3 : k ^ 2 * ‖z‖ ^ 2 ≤ ‖z‖ ^ 4 := by nlinarith [sq_nonneg ‖z‖]
      have h4 : k ^ 2 ≤ ‖z‖ ^ 4 := by nlinarith [sq_nonneg ‖z‖]
      have hA : 0 ≤ 8 * C ^ 4 / k ^ 2 := by positivity
      have hB : 0 ≤ 2 * C ^ 2 / k ^ 2 * lam ^ 2 := by positivity
      rw [hF, div_le_iff₀ (by positivity)]
      calc ‖cauchyG p φ z‖ ^ 2 * ‖L z‖ ^ 2
          ≤ C ^ 2 * (8 * C ^ 2 * ‖z‖ ^ 2 + 2 * lam ^ 2) :=
            mul_le_mul hGsq hLsq (by positivity) (by positivity)
        _ = 8 * C ^ 4 / k ^ 2 * (k ^ 2 * ‖z‖ ^ 2) + 2 * C ^ 2 / k ^ 2 * lam ^ 2 * k ^ 2 := by
            field_simp
        _ ≤ 8 * C ^ 4 / k ^ 2 * ‖z‖ ^ 4 + 2 * C ^ 2 / k ^ 2 * lam ^ 2 * ‖z‖ ^ 4 :=
            add_le_add (mul_le_mul_of_nonneg_left h3 hA) (mul_le_mul_of_nonneg_left h4 hB)
        _ = (8 * C ^ 4 / k ^ 2 + 2 * C ^ 2 / k ^ 2 * lam ^ 2) * ‖z‖ ^ 4 := by ring
    have hlamE : ENNReal.ofReal (lam ^ 2) ≤ 16 * sinWeight ((ρ z).re) := by
      have hne : (1 - Complex.exp (2 * Real.pi * I * ρ z)) ≠ 0 :=
        PeriodicMapAux.one_sub_exp_ne_zero (show ρ z ∈ upperHalfPlane from hρim)
      have h := ofReal_log_sq_le (norm_pos_iff.2 hne) (norm_one_sub_exp_le_two hρim.le)
        (abs_sin_le_norm_one_sub_exp (ρ z))
      rwa [hlam, sq_abs]
    calc ENNReal.ofReal (‖correctionF p φ L z‖ ^ 2)
        ≤ ENNReal.ofReal (8 * C ^ 4 / k ^ 2 + 2 * C ^ 2 / k ^ 2 * lam ^ 2) :=
          ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (8 * C ^ 4 / k ^ 2) + ENNReal.ofReal (2 * C ^ 2 / k ^ 2 * lam ^ 2) :=
          ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (8 * C ^ 4 / k ^ 2) +
            ENNReal.ofReal (2 * C ^ 2 / k ^ 2) * ENNReal.ofReal (lam ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (8 * C ^ 4 / k ^ 2) +
            ENNReal.ofReal (2 * C ^ 2 / k ^ 2) * (16 * sinWeight ((ρ z).re)) :=
          add_le_add le_rfl (mul_le_mul_right hlamE _)
  have hvol : volume (Icc k (k + 1)) = 1 := by simp
  have h96 : (16 : ℝ≥0∞) * (6 * ENNReal.ofReal Jr) = ENNReal.ofReal (96 * Jr) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 96), ← mul_assoc]
    congr 1
    norm_num
  calc ∫⁻ x in Icc k (k + 1), ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2)
      ≤ ∫⁻ x in Icc k (k + 1), (ENNReal.ofReal (8 * C ^ 4 / k ^ 2) +
          ENNReal.ofReal (2 * C ^ 2 / k ^ 2) *
            (16 * sinWeight ((ρ ((x : ℂ) + y * I)).re))) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal (8 * C ^ 4 / k ^ 2) + ENNReal.ofReal (2 * C ^ 2 / k ^ 2) *
          (16 * ∫⁻ x in Icc k (k + 1), sinWeight ((ρ ((x : ℂ) + y * I)).re)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, hvol, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal (8 * C ^ 4 / k ^ 2) + ENNReal.ofReal (2 * C ^ 2 / k ^ 2) *
          (16 * (6 * ENNReal.ofReal Jr)) :=
        add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right
          (hcv.trans (mul_le_mul_right hJ _)) _) _)
    _ = ENNReal.ofReal ((8 * C ^ 4 + 192 * C ^ 2 * Jr) / k ^ 2) := by
        rw [h96, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The quadrant.** The integral of `|F(x + iy)|²` over `x > K`, `K > R₁` a natural number,
is bounded uniformly in `y > 0`. -/
theorem lintegral_quadrant_le {p : ℝ} {φ L ρ : ℂ → ℂ} {R₁ C : ℝ} (hR₁ : 1 ≤ R₁) (hC : 0 ≤ C)
    (hQ : ∀ z : ℂ, R₁ < z.re → 0 < z.im →
      (HasDerivAt ρ (deriv ρ z) z ∧ 1 / 2 ≤ (deriv ρ z).re ∧ (deriv ρ z).re ≤ 2 ∧
        0 < (ρ z).im) ∧
      ‖cauchyG p φ z‖ ≤ C ∧
      ‖L z‖ ≤ C * (1 + ‖z‖) + |Real.log ‖1 - Complex.exp (2 * Real.pi * I * ρ z)‖| ∧
      |(L z).im| ≤ C * (1 + |z.re|))
    {Jr : ℝ} (hJr : 0 ≤ Jr) (hJ : ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t ≤ ENNReal.ofReal Jr)
    {K : ℕ} (hK : R₁ < K) {y : ℝ} (hy : 0 < y) :
    ∫⁻ x in Ioi (K : ℝ), ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) ≤
      ENNReal.ofReal ((8 * C ^ 4 + 192 * C ^ 2 * Jr) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) := by
  have hC₁ : 0 ≤ 8 * C ^ 4 + 192 * C ^ 2 * Jr := by positivity
  have hsum : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h
  have hcover : Ioi (K : ℝ) ⊆ ⋃ j : ℕ, Icc ((K : ℝ) + j) ((K : ℝ) + j + 1) := by
    intro x hx
    have hx' : 0 ≤ x - K := by linarith [show (K : ℝ) < x from hx]
    refine mem_iUnion.2 ⟨⌊x - K⌋₊, ?_, ?_⟩
    · have := Nat.floor_le hx'
      linarith
    · have := Nat.lt_floor_add_one (x - K)
      linarith
  calc ∫⁻ x in Ioi (K : ℝ), ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2)
      ≤ ∫⁻ x in ⋃ j : ℕ, Icc ((K : ℝ) + j) ((K : ℝ) + j + 1),
          ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) :=
        lintegral_mono_set hcover
    _ ≤ ∑' j : ℕ, ∫⁻ x in Icc ((K : ℝ) + j) ((K : ℝ) + j + 1),
          ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((8 * C ^ 4 + 192 * C ^ 2 * Jr) * (1 / ((j : ℝ) + 1) ^ 2)) := by
        refine tsum_le_tsum fun j ↦ ?_
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hk : R₁ < (K : ℝ) + j := by linarith [hj]
        refine (lintegral_quadrant_unit_le hR₁ hC hQ hJr hJ hk hy).trans
          (ENNReal.ofReal_le_ofReal ?_)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hC₁ (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    _ = ENNReal.ofReal ((8 * C ^ 4 + 192 * C ^ 2 * Jr) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity)
          (hsum.mul_left _)]

end CorrectionInHardyAux

open CorrectionInHardyAux MainAssemblyAux

/-- **`F = G_p log φ_p / z²` belongs to `H²`** (§5.2, tex lines 774–775), for an extremal
function `φ` and the branch `L` of `log φ` on `ℍ` with `L → 0` at `0`: `F` is holomorphic on `ℍ`
and `sup_{y > 0} ∫ |F(x + iy)|² dx < ∞`. From the literature inputs of §§2–6, the Schwarz
reflection principle and Theorem 1.1 (`UniqueExtremal`, for the evenness of `φ`). This is the
content of `CorrectionInHardyStatement` without its unused hypotheses. -/
theorem inHardyTwo_correctionF {p : ℝ} (hp : 0 < p) (hI : MainAssemblyAux.LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hU : UniqueExtremal p) {φ L : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hL : IsLogBranch φ L) : InHardyTwo (correctionF p φ L) := by
  have hZ : RealSimpleZeros φ := realSimpleZeros hp hI.multiplicity hφ
  have hev : ∀ z, φ (-z) = φ z := hU.even hφ
  have hconj := hU.conj_conj hφ
  have hreal : ∀ x : ℝ, (φ x).im = 0 := hφ.im_eq_zero hp
  have h0 : CauchyNearZeroStatement p φ := cauchyNearZero hφ hreal
  have hc : CauchyBoundaryContinuityStatement p φ :=
    cauchyBoundaryContinuity hp hφ hreal hZ (hI.orthogonality φ hφ)
  have hT : TailBound p φ := tailBound hp hI.bernstein hφ
  obtain ⟨ρ, R₁, C, hR₁, hC, hQ⟩ := exists_quadrant_bounds hp hI hS hU hφ hL
  obtain ⟨K, hK⟩ := exists_nat_gt R₁
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hA : ∀ y : ℝ, 0 < y → |(L ((((K : ℝ)) : ℂ) + y * I)).im| ≤ C * (1 + K) := by
    intro y hy
    have h := (hQ ((((K : ℝ)) : ℂ) + y * I) (by simpa using hK) (by simpa using hy)).2.2.2
    simpa [abs_of_nonneg hK0] using h
  obtain ⟨Cs, hCs⟩ :=
    exists_strip_bound hp hφ hL hZ hI.hadamard hT h0 hc hev hconj hK0 hA
  have hJ : ∫⁻ t in Icc (0 : ℝ) 1, sinWeight t ≤
      ENNReal.ofReal (∫⁻ t in Icc (0 : ℝ) 1, sinWeight t).toReal :=
    (ENNReal.ofReal_toReal lintegral_sinWeight_unit_lt_top.ne).ge
  have hF : DifferentiableOn ℂ (correctionF p φ L) upperHalfPlane := by
    intro z hz
    have hG := (hasDerivAt_cauchyG hφ z hz).differentiableAt
    have hLz := hL.differentiableOn.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz)
    have hz0 : z ^ 2 ≠ 0 := pow_ne_zero 2 (PowerIdentityAux.ne_zero_of_mem hz)
    exact ((hG.mul hLz).div (differentiableAt_id.pow 2) hz0).differentiableWithinAt
  refine ⟨hF, 2 * (max Cs 0 + max ((8 * C ^ 4 + 192 * C ^ 2 *
    (∫⁻ t in Icc (0 : ℝ) 1, sinWeight t).toReal) * ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2) 0),
    fun y hy ↦ ?_⟩
  set Cq := (8 * C ^ 4 + 192 * C ^ 2 * (∫⁻ t in Icc (0 : ℝ) 1, sinWeight t).toReal) *
    ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ 2
  set f : ℝ → ℝ := fun x ↦ ‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2 with hf
  have hfc : Continuous f := by
    have h : Continuous fun x : ℝ ↦ correctionF p φ L ((x : ℂ) + y * I) :=
      hF.continuousOn.comp_continuous (by fun_prop) fun x ↦ add_mul_I_mem x hy
    exact h.norm.pow 2
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by positivity
  have heven : ∀ x, f (-x) = f x := fun x ↦ by
    simp only [hf]
    rw [norm_correctionF_neg hL hev hconj x hy]
  have hB0 : 0 ≤ max Cs 0 + max Cq 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hhalf : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (max Cs 0 + max Cq 0) := by
    rw [← Icc_union_Ioi_eq_Ici hK0, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    exact (lintegral_union_le _ _ _).trans (add_le_add
      ((hCs y hy).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((lintegral_quadrant_le hR₁ hC hQ ENNReal.toReal_nonneg hJ hK hy).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  have hneg : ∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (f x) =
      ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (f x) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (f x)) (Iic (0 : ℝ))
    simp only [heven] at h
    rw [← h]
    congr 2
    ext x
    simp
  have htotal : ∫⁻ x, ENNReal.ofReal (f x) ≤
      ENNReal.ofReal (2 * (max Cs 0 + max Cq 0)) := by
    calc ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ x in univ, ENNReal.ofReal (f x) := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in Iic (0 : ℝ) ∪ Ici 0, ENNReal.ofReal (f x) :=
          lintegral_mono_set fun x _ ↦ le_total x 0
      _ ≤ (∫⁻ x in Iic (0 : ℝ), ENNReal.ofReal (f x)) +
            ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (f x) := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (max Cs 0 + max Cq 0) + ENNReal.ofReal (max Cs 0 + max Cq 0) := by
          rw [hneg]
          exact add_le_add hhalf hhalf
      _ = ENNReal.ofReal (2 * (max Cs 0 + max Cq 0)) := by
          rw [← ENNReal.ofReal_add hB0 hB0]
          congr 1
          ring
  have hint : Integrable f :=
    ⟨hfc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2
      (htotal.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfc.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

/-- **`CorrectionInHardyStatement`** (§5.2, tex lines 774–775), from the literature inputs of
§§2–6 and the Schwarz reflection principle (`inHardyTwo_correctionF`). The hypotheses
`RealSimpleZeros` (a consequence of the inputs), `IsVerticalBoundaryValue`, `Continuous g`,
`EnvelopeBound` and `BoundedImaginaryPartInput` of the statement are not used: the BMO step of
the source is replaced by the phase map of §6 (see the module docstring). -/
theorem correctionInHardy {p : ℝ} (hp : 0 < p) (hI : MainAssemblyAux.LiteratureInputs p)
    (hS : SchwarzReflectionInput) : CorrectionInHardyStatement p :=
  fun _ _ _ _ hφ hU _ hL _ _ _ _ ↦ inHardyTwo_correctionF hp hI hS hU hφ hL

end PWExtremals
