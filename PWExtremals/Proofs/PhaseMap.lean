/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.PhaseMap
public import PWExtremals.CauchyTransform
public import PWExtremals.Univalence
public import PWExtremals.ConformalImage
public import PWExtremals.Proofs.PeriodicMap

/-!
# Proofs for `PhaseMap`: the phase map `ϱ_p` (§6.2)

Proofs of the planned statements of `PWExtremals/PhaseMap.lean` (Section 6.2 of the paper,
tex lines 980–1038). Helper lemmas are in the namespace `PWExtremals.PhaseMapAux`.

* The self-contained ingredients of Lemma 6.5: the Borel–Laplace identity (`borelLaplace`) and
  the Borel transform of an odd Laurent series (`oddBorelStatement`), the cosine transform
  (`cosineTransform`), the odd Laurent series (6.6) from the two reflection conditions
  (`oddLaurent`), and the passage from (6.5)–(6.6) to the Laplace form of Lemma 6.5
  (`laplaceFromSplitting`).
* `tipPreimage_of_boundaryArc` (the point `a_p`, from the boundary arcs of `Ψ_p`),
  `phaseAxisResonant` (`Re ϱ_p(iy) = 1/2 - 1/p` when `2/p ∈ ℕ`), `phaseDomainThreeHalves` (the
  case `p ≥ 3/2` of Lemma 6.3) and `phaseMapHolomorphic` (holomorphy of `ϱ_p` on `Ω_p`).
* `phaseDistortion`: Lemma 6.4.
* The theorems `phaseAxisResonant_of`, `phaseMapHolomorphic_of` and `phaseDistortion_of` take
  the statements of `PeriodicMap` they use as hypotheses; the unconditional versions apply the
  proofs of `PWExtremals.Proofs.PeriodicMap`.
* Reductions of Lemma 6.5 and of the package of §§7–9 to (6.5)–(6.6)
  (`PhaseSplittingStatement`): `laplaceRepresentation_of_splitting`,
  `laplaceRepresentationResonant_of_splitting`, `phaseContinuation_of_splitting`; and the
  assembly step of (6.5)–(6.6) from the extended remainder, `phaseSplitting_of_remainder`.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- `‖e^{-zξ} ξ^n‖ = ξ^n e^{-(Re z) ξ}` for `ξ ≥ 0`. -/
theorem norm_exp_mul_pow (z : ℂ) (n : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖Complex.exp (-z * ξ) * (ξ : ℂ) ^ n‖ = ξ ^ n * Real.exp (-z.re * ξ) := by
  rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hξ, mul_comm]
  congr 2
  simp

/-- `ξ^n e^{-zξ}` is integrable on `(0, ∞)` when `Re z > 0`. -/
theorem integrableOn_exp_mul_pow {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-z * ξ) * (ξ : ℂ) ^ n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := z.re)
    (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hz
  refine (integrable_norm_iff ?_).1 (h.congr_fun (fun ξ hξ ↦ ?_) measurableSet_Ioi)
  · exact (by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (-z * ξ) * (ξ : ℂ) ^ n)
      |>.aestronglyMeasurable
  · simp only [Real.rpow_one, Real.rpow_natCast]
    rw [norm_exp_mul_pow z n (le_of_lt hξ)]

/-- `ξ^n e^{-zξ} → 0` as `ξ → ∞` when `Re z > 0`. -/
theorem tendsto_exp_mul_pow {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Tendsto (fun ξ : ℝ ↦ Complex.exp (-z * ξ) * (ξ : ℂ) ^ n) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hz)
  have h2 : Tendsto (fun ξ : ℝ ↦ (z.re ^ n)⁻¹ * ((z.re * ξ) ^ n * Real.exp (-(z.re * ξ))))
      atTop (𝓝 0) := by simpa using h1.const_mul (z.re ^ n)⁻¹
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop 0] with ξ hξ
  rw [norm_exp_mul_pow z n hξ, mul_pow, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hz n).ne', one_mul, neg_mul]

/-- `∫₀^∞ e^{-zξ} ξ^n dξ = n! / z^{n+1}` for `Re z > 0`, by induction on `n` with integration by
parts. -/
theorem integral_exp_mul_pow {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * (ξ : ℂ) ^ n = n.factorial / z ^ (n + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  induction n with
  | zero =>
    have hre : (-z).re < 0 := by simpa using hz
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [integral_exp_mul_complex_Ioi hre 0]
    simp [div_neg, neg_div]
  | succ n ih =>
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1))
        (((n : ℂ) + 1) * (x : ℂ) ^ n) x := by
      intro x _
      have := (hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal
      simpa using this
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun ξ : ℝ ↦ -Complex.exp (-z * ξ) / z)
        (Complex.exp (-z * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun w : ℂ ↦ -Complex.exp (-z * w) / z)
          (-(Complex.exp (-z * x) * (-z * 1)) / z) (x : ℂ) :=
        (((hasDerivAt_id (x : ℂ)).const_mul (-z)).cexp.neg).div_const z
      convert h1.comp_ofReal using 1
      field_simp
    have huv' : IntegrableOn ((fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1)) *
        fun ξ : ℝ ↦ Complex.exp (-z * ξ)) (Ioi 0) :=
      (integrableOn_exp_mul_pow hz (n + 1)).congr_fun (fun ξ _ ↦ by simp [mul_comm])
        measurableSet_Ioi
    have hu'v : IntegrableOn ((fun ξ : ℝ ↦ ((n : ℂ) + 1) * (ξ : ℂ) ^ n) *
        fun ξ : ℝ ↦ -Complex.exp (-z * ξ) / z) (Ioi 0) := by
      have hI : IntegrableOn (fun ξ : ℝ ↦ -((n : ℂ) + 1) / z *
          (Complex.exp (-z * ξ) * (ξ : ℂ) ^ n)) (Ioi 0) :=
        (integrableOn_exp_mul_pow hz n).const_mul _
      exact hI.congr_fun (fun ξ _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioi
    have h0 : Tendsto ((fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1)) * fun ξ : ℝ ↦ -Complex.exp (-z * ξ) / z)
        (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : Continuous ((fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1)) *
          fun ξ : ℝ ↦ -Complex.exp (-z * ξ) / z) := by
        refine Continuous.mul (by fun_prop) ?_
        fun_prop
      simpa using hc.tendsto 0
    have hinf : Tendsto ((fun ξ : ℝ ↦ (ξ : ℂ) ^ (n + 1)) *
        fun ξ : ℝ ↦ -Complex.exp (-z * ξ) / z) atTop (𝓝 0) := by
      have := (tendsto_exp_mul_pow hz (n + 1)).const_mul (-1 / z)
      rw [mul_zero] at this
      refine this.congr fun ξ ↦ ?_
      simp only [Pi.mul_apply]
      ring
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
    have e1 : ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * (ξ : ℂ) ^ (n + 1) =
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) ^ (n + 1) * Complex.exp (-z * ξ) := by
      simp_rw [mul_comm]
    have e2 : ∫ ξ in Ioi (0 : ℝ), ((n : ℂ) + 1) * (ξ : ℂ) ^ n * (-Complex.exp (-z * ξ) / z) =
        -(((n : ℂ) + 1) / z) * ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * (ξ : ℂ) ^ n := by
      rw [← integral_const_mul]
      congr 1
      ext ξ
      ring
    rw [e1, hibp, e2, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The Borel–Laplace identity `∫₀^∞ e^{-zξ} ξ^n / n! dξ = z^{-n-1}`. -/
theorem integral_exp_mul_pow_div_factorial {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * ((ξ : ℂ) ^ n / (n.factorial : ℂ)) =
      1 / z ^ (n + 1) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp_rw [← mul_div_assoc]
  rw [integral_div, integral_exp_mul_pow hz n]
  field_simp

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Proof of `BorelLaplaceStatement`. -/
theorem borelLaplace : BorelLaplaceStatement := fun _ hz n ↦
  PhaseMapAux.integral_exp_mul_pow_div_factorial hz n

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- The point `a_p` of Lemma 6.3 from the boundary arcs of `Ψ_p`: the tip
`arcPoint p 0 (π/2) = -iπ/2` of `S_0^+` is the boundary value of `Ψ_p` at some `a ∈ (0, τ_1)`. -/
theorem exists_tip_of_boundaryArc {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (h : BoundaryArcStatement p φ W) : ∃ a : ℝ, 0 < a ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) := by
  obtain ⟨τ, -, hτ, -, -, hsurj, -, -⟩ := h
  have hθ : Real.pi / 2 ∈ arcRange p 0 := by
    have hm : 0 < min 1 p := lt_min one_pos hp
    simp only [arcRange, ↓reduceIte]
    exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  obtain ⟨x, hx, hlim⟩ := hsurj 0 _ hθ
  refine ⟨x, ?_, ?_⟩
  · have := hx.1
    rwa [hτ.zero_eq] at this
  · convert hlim using 2
    rw [arcPoint_pi_div_two]
    push_cast
    ring

/-- Backward quasi-periodicity: `Υ_p(z - m) = Υ_p(z) + i m p π` for `z ∈ ℍ` and `m ∈ ℕ`. -/
theorem upsilon_sub_nat {p : ℝ} (hp : 0 < p) (hQP : UpsilonQuasiPeriodicStatement p)
    {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ) {z : ℂ} (hz : z ∈ upperHalfPlane) (m : ℕ) :
    Υ (z - m) = Υ z + m * p * Real.pi * I := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hz' : z - ((m + 1 : ℕ) : ℂ) ∈ upperHalfPlane := by
      have hz0 : 0 < z.im := hz
      change 0 < (z - ((m + 1 : ℕ) : ℂ)).im
      simpa using hz0
    have h := hQP hp Υ hΥ _ hz'
    have e : z - ((m + 1 : ℕ) : ℂ) + 1 = z - m := by push_cast; ring
    rw [e, ih] at h
    push_cast at h ⊢
    linear_combination -h

/-- `Im Ψ_p(x + iy)` is strictly decreasing in `x`, since `Im Ψ_p' = Im (𝓜_p / G_p) < 0`. -/
theorem strictAnti_im_shiftedMap {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) {y : ℝ} (hy : 0 < y) :
    StrictAnti fun x : ℝ ↦ (shiftedMap p W (x + y * I)).im := by
  have hmem : ∀ x : ℝ, (x + y * I : ℂ) ∈ upperHalfPlane := fun x ↦ by
    change 0 < ((x : ℂ) + y * I).im
    simpa using hy
  refine strictAnti_of_hasDerivAt_neg (f' := fun x : ℝ ↦
    ((extremalValue p : ℂ) / cauchyG p φ (x + y * I)).im) (fun x ↦ ?_) fun x ↦
    im_ofReal_div_neg (hφ.extremalValue_pos hp) (im_cauchyG_pos hp hφ (hmem x))
  have h1 : HasDerivAt (fun w : ℂ ↦ -I * W (w + y * I))
      (-I * (extremalValue p / cauchyG p φ (x + y * I))) (x : ℂ) := by
    have := (hW.hasDerivAt _ (hmem x)).comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const
      ((y : ℂ) * I))
    simpa using this.const_mul (-I)
  have h2 := h1.real_of_complex
  convert h2 using 1
  · ext x
    simp
  · simp

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- `TipPreimageStatement` from the boundary arcs of `Ψ_p` (`BoundaryArcStatement`, Lemma 3.5,
with `n = 0` and `θ = π/2`). -/
theorem tipPreimage_of_boundaryArc {p : ℝ} (hArc : ∀ φ W : ℂ → ℂ, IsExtremal p φ →
    (∀ z, φ (-z) = φ z) → IsNormalizedPrimitive p φ W → ConformalImage p W →
    BoundaryArcStatement p φ W) :
    TipPreimageStatement p := fun hp φ W hφ hev hW hc ↦
  PhaseMapAux.exists_tip_of_boundaryArc hp (hArc φ W hφ hev hW hc)

/-- The resonant case `2/p ∈ ℕ`: `Re ϱ_p(iy) = 1/2 - 1/p` on `Ω_p ∩ iℝ₊`. The line
`Re w = 1/2 - 1/p ∈ ½ℤ` is mapped by `Υ_p` into `Im = π/2` (quasi-periodicity and (8.1)), and
`Im Υ_p` is strictly decreasing along horizontal lines. -/
theorem phaseAxisResonant_of {p : ℝ} (hQP : UpsilonQuasiPeriodicStatement p)
    (hAx : UpsilonImAxisStatement p) (hHalf : UpsilonImHalfLineStatement p)
    (hMono : UpsilonMonotoneStatement p) : PhaseAxisResonantStatement p := by
  rintro hp ⟨N, hN⟩ W Υ ρ hW hΥ hρ y hy hyΩ
  set w := ρ (y * I)
  have hw : 0 < w.im := hρ.mapsTo hyΩ
  have him : (Υ w).im = Real.pi / 2 := by
    rw [hρ.comp_eq _ hyΩ]
    exact hW y hy
  have hpN : p * N = 2 := by
    rw [← hN]
    field_simp
  have hx0 : (Υ (((1 / 2 - 1 / p : ℝ) : ℂ) + w.im * I)).im = Real.pi / 2 := by
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hpm : p * m = 1 := by rw [hm] at hpN; push_cast at hpN; linarith
      have hmem : ((1 / 2 : ℂ) + w.im * I) ∈ upperHalfPlane := by
        change 0 < ((1 / 2 : ℂ) + w.im * I).im
        simpa using hw
      have e : (((1 / 2 - 1 / p : ℝ) : ℂ) + w.im * I) = (1 / 2 + w.im * I) - m := by
        have : 1 / p = m := by field_simp; linarith
        rw [show (1 / 2 - 1 / p : ℝ) = 1 / 2 - m by rw [this]]
        push_cast
        ring
      rw [e, PhaseMapAux.upsilon_sub_nat hp hQP hΥ hmem m,
        show ((m : ℂ) * p * Real.pi * I) = ((m * p * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
        add_im, hHalf hp Υ hΥ w.im hw]
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linear_combination Real.pi * hpm
    · have hpm : p * m = 1 - p / 2 := by rw [hm] at hpN; push_cast at hpN; linarith
      have hmem : ((w.im : ℂ) * I) ∈ upperHalfPlane := by
        change 0 < ((w.im : ℂ) * I).im
        simpa using hw
      have e : (((1 / 2 - 1 / p : ℝ) : ℂ) + w.im * I) = (w.im * I) - m := by
        have : 1 / p = m + 1 / 2 := by
          field_simp
          linarith
        rw [show (1 / 2 - 1 / p : ℝ) = -m by rw [this]; ring]
        push_cast
        ring
      rw [e, PhaseMapAux.upsilon_sub_nat hp hQP hΥ hmem m,
        show ((m : ℂ) * p * Real.pi * I) = ((m * p * Real.pi : ℝ) : ℂ) * I by push_cast; ring,
        add_im, hAx hp Υ hΥ w.im hw]
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      linear_combination Real.pi * hpm
  have hinj := ((hMono hp Υ hΥ).1 w.im hw).injective
  have key : (fun x : ℝ ↦ (Υ (x + w.im * I)).im) w.re =
      (fun x : ℝ ↦ (Υ (x + w.im * I)).im) (1 / 2 - 1 / p) := by
    simp only [Complex.re_add_im, him, hx0]
  exact hinj key

/-- The remark before Lemma 6.3: for `p ≥ 3/2`, `{Re z ≥ 0, Im z > 0} ⊆ Ω_p`. There
`Im Ψ_p(z) ≤ Im Ψ_p(i Im z) = π/2` (monotonicity and (4.4)); `Ψ_p(z) ∈ Δ_p` excludes the
pockets `S_n^+`, `n ≥ 0`, and the pockets `S_n^+`, `n < 0`, lie above `π(p - 1) ≥ π/2`. -/
theorem phaseDomainThreeHalves (p : ℝ) : PhaseDomainThreeHalvesStatement p := by
  intro hp32 φ W hφ _ hW hconf hax z ⟨hre, him⟩
  have hp : 0 < p := by linarith
  refine ⟨him, ?_⟩
  have hΔ : shiftedMap p W z ∈ imageDomain p := hconf.2 ▸ mem_image_of_mem _ him
  have hle : (shiftedMap p W z).im ≤ Real.pi / 2 := by
    have hanti := PhaseMapAux.strictAnti_im_shiftedMap hp hφ hW him
    have h1 := hanti.antitone hre
    simp only [Complex.re_add_im, ofReal_zero, zero_add] at h1
    rw [← hax z.im him]
    exact h1
  simp only [periodicDomain, mem_compl_iff, mem_iUnion, not_exists]
  intro n hn
  rcases le_or_gt 0 n with h0 | h0
  · lift n to ℕ using h0
    simp only [imageDomain, mem_compl_iff, mem_iUnion, not_exists, mem_union, not_or] at hΔ
    exact (hΔ n).1 hn
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    have h1 := hn.1
    nlinarith [mul_nonneg (mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ -1 - n)) Real.pi_pos.le,
      mul_nonneg (by linarith : (0 : ℝ) ≤ p - 3 / 2) Real.pi_pos.le]

/-- `PhaseMapHolomorphicStatement`: on `Ω_p` the phase map is `Υ_p⁻¹ ∘ Ψ_p`, with the local
inverse of `Υ_p` given by the inverse function theorem (`Υ_p' = p ℓ_p / H_p ≠ 0`); the values
of `ρ` agree with it near each point by injectivity of `Υ_p` on `ℍ`. -/
theorem phaseMapHolomorphic_of {p : ℝ} (hH : PeriodicHImPosStatement p) :
    PhaseMapHolomorphicStatement p := by
  intro hp φ W Υ ρ hW hΥ hImg hρ
  have hΩ := isOpen_phaseDomain hp hW
  refine ⟨hΩ, fun z₀ hz₀ ↦ ?_⟩
  set w₀ := ρ z₀
  have hw₀ : w₀ ∈ upperHalfPlane := hρ.mapsTo hz₀
  have hd : DifferentiableOn ℂ Υ upperHalfPlane := fun z hz ↦
    (hΥ.hasDerivAt z hz).differentiableAt.differentiableWithinAt
  have hstrict : HasStrictDerivAt Υ (p * ellP p / periodicH p w₀) w₀ := by
    have := (hd.analyticAt (isOpen_upperHalfPlane.mem_nhds hw₀)).hasStrictDerivAt
    rwa [(hΥ.hasDerivAt w₀ hw₀).deriv] at this
  have hne : (p : ℂ) * ellP p / periodicH p w₀ ≠ 0 := by
    have h1 : periodicH p w₀ ≠ 0 := fun h ↦ by
      have := hH hp w₀ hw₀
      rw [h, zero_im] at this
      exact lt_irrefl _ this
    have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have h3 : (ellP p : ℂ) ≠ 0 := by exact_mod_cast (ellP_pos hp).ne'
    exact div_ne_zero (mul_ne_zero h2 h3) h1
  set g := hstrict.localInverse Υ _ w₀ hne
  have hg : HasDerivAt g (p * ellP p / periodicH p w₀)⁻¹ (Υ w₀) :=
    (hstrict.to_localInverse hne).hasDerivAt
  have hgw : g (Υ w₀) = w₀ := (hstrict.eventually_left_inverse hne).self_of_nhds
  have hgH : ∀ᶠ y in 𝓝 (Υ w₀), g y ∈ upperHalfPlane := by
    refine hg.continuousAt.preimage_mem_nhds ?_
    rw [hgw]
    exact isOpen_upperHalfPlane.mem_nhds hw₀
  have hΨ : DifferentiableAt ℂ (shiftedMap p W) z₀ :=
    hW.differentiableOn_shiftedMap.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz₀.1)
  have hΨz₀ : shiftedMap p W z₀ = Υ w₀ := (hρ.comp_eq z₀ hz₀).symm
  have hev : ∀ᶠ z in 𝓝 z₀, ρ z = g (shiftedMap p W z) := by
    have ht := hΨ.continuousAt.tendsto
    rw [hΨz₀] at ht
    filter_upwards [ht.eventually ((hstrict.eventually_right_inverse hne).and hgH),
      hΩ.mem_nhds hz₀] with z hz hzΩ
    refine hImg.1 (hρ.mapsTo hzΩ) hz.2 ?_
    rw [hρ.comp_eq z hzΩ, hz.1]
  have hcomp : DifferentiableAt ℂ (g ∘ shiftedMap p W) z₀ := by
    refine DifferentiableAt.comp z₀ ?_ hΨ
    rw [hΨz₀]
    exact hg.differentiableAt
  exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- For an even `φ`, `G_p(iy)` is purely imaginary: the integral `∫ x |φ|^p / (x - iy) dx` is
real, since the substitution `x ↦ -x` maps the integrand to its conjugate. -/
theorem re_cauchyG_I_mul (p : ℝ) {φ : ℂ → ℂ} (hev : ∀ z, φ (-z) = φ z) (y : ℝ) :
    (cauchyG p φ (y * I)).re = 0 := by
  set F : ℝ → ℂ := fun x ↦ ((x : ℂ) * ((‖φ (x : ℂ)‖ ^ p : ℝ) : ℂ)) / ((x : ℂ) - y * I)
    with hF_def
  have hF : ∀ x, F (-x) = starRingEnd ℂ (F x) := by
    intro x
    simp only [hF_def, ofReal_neg, hev, map_div₀, map_mul, conj_ofReal, map_sub, conj_I]
    rw [show -(x : ℂ) - y * I = -((x : ℂ) + y * I) by ring,
      show (x : ℂ) - (y : ℂ) * -I = (x : ℂ) + y * I by ring, neg_mul, neg_div_neg_eq]
  have hJ : starRingEnd ℂ (∫ x, F x) = ∫ x, F x := by
    rw [← integral_conj, ← integral_neg_eq_self F]
    simp only [hF]
  have hJim : (∫ x, F x).im = 0 := Complex.conj_eq_iff_im.1 hJ
  change ((y : ℂ) * I * ∫ x, F x).re = 0
  simp [mul_re, hJim]

/-- A Cesàro-type lemma: if `f' → L` at `+∞`, then `f(y)/y → L`. -/
theorem tendsto_div_of_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hf' : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun y ↦ f y / y) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.1 hf') (ε / 2) (by positivity)
  set Y := max Y₀ 1
  have hY : 0 < Y := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmvt : ∀ y, Y ≤ y → |(f y - L * y) - (f Y - L * Y)| ≤ ε / 2 * (y - Y) := by
    intro y hy
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t ↦ f t - L * t)
      (f' := fun t ↦ f' t - L) (C := ε / 2) (a := Y) (b := y) ?_ ?_ y ⟨hy, le_rfl⟩
    · simpa [Real.norm_eq_abs] using h
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hY ht.1
      have := (hd t ht0).sub ((hasDerivAt_id t).const_mul L)
      simp only [mul_one] at this
      exact this.hasDerivWithinAt
    · intro t ht
      have := hY₀ t (le_trans (le_max_left _ _) ht.1)
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
  refine ⟨max Y (2 * |f Y - L * Y| / ε + 1), fun y hy ↦ ?_⟩
  have hyY : Y ≤ y := le_trans (le_max_left _ _) hy
  have hy0 : 0 < y := lt_of_lt_of_le hY hyY
  have hyB : 2 * |f Y - L * Y| / ε + 1 ≤ y := le_trans (le_max_right _ _) hy
  rw [Real.dist_eq]
  have e : f y / y - L = ((f y - L * y) - (f Y - L * Y)) / y + (f Y - L * Y) / y := by
    field_simp
    ring
  have h1 : |(f y - L * y) - (f Y - L * Y)| / y ≤ ε / 2 := by
    rw [div_le_iff₀ hy0]
    nlinarith [hmvt y hyY]
  have h2 : |f Y - L * Y| / y < ε / 2 := by
    rw [div_lt_iff₀ hy0]
    have : 2 * |f Y - L * Y| / ε < y := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  rw [e]
  calc |((f y - L * y) - (f Y - L * Y)) / y + (f Y - L * Y) / y|
      ≤ |((f y - L * y) - (f Y - L * Y)) / y| + |(f Y - L * Y) / y| := abs_add_le _ _
    _ = |(f y - L * y) - (f Y - L * Y)| / y + |f Y - L * Y| / y := by
        rw [abs_div, abs_div, abs_of_pos hy0]
    _ < ε := by linarith

/-- Real and imaginary parts of the expansion `Υ_p(w) ≈ κ_p + i (p - 1) π / 2 - i p π w`. -/
theorem abs_re_im_sub_le_of_norm_le {p C : ℝ} {Υ : ℂ → ℂ} {w : ℂ}
    (h : ‖Υ w - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * w)‖ ≤ C) :
    |(Υ w).re - (upsilonConst p + p * Real.pi * w.im)| ≤ C ∧
      |(Υ w).im - ((p - 1) * Real.pi / 2 - p * Real.pi * w.re)| ≤ C := by
  refine ⟨le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans h),
    le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans h)⟩
  · congr 1
    simp [mul_re, mul_im]
  · congr 1
    simp [mul_re, mul_im]

/-- `y ↦ Re Ψ_p(iy)` has derivative `𝓜_p / Im G_p(iy)` on `(0, ∞)` when `φ` is even
(then `G_p(iy) = i Im G_p(iy)`). -/
theorem hasDerivAt_re_shiftedMap_I_mul {p : ℝ} {φ W : ℂ → ℂ} (hev : ∀ z, φ (-z) = φ z)
    (hW : IsNormalizedPrimitive p φ W) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (shiftedMap p W (t * I)).re)
      (extremalValue p / (cauchyG p φ (y * I)).im) y := by
  have hmem : (y : ℂ) * I ∈ upperHalfPlane := by
    change 0 < ((y : ℂ) * I).im
    simpa using hy
  have h1 : HasDerivAt (fun w : ℂ ↦ shiftedMap p W (w * I))
      (extremalValue p / cauchyG p φ (y * I) * I) (y : ℂ) := by
    have := (hW.hasDerivAt _ hmem).comp (y : ℂ) ((hasDerivAt_id (y : ℂ)).mul_const I)
    simpa [shiftedMap] using this.sub_const (Real.log (extremalValue p / Real.pi) : ℂ)
  have hG : cauchyG p φ (y * I) = ((cauchyG p φ (y * I)).im : ℂ) * I := by
    apply Complex.ext <;> simp [re_cauchyG_I_mul p hev y]
  set g := (cauchyG p φ (y * I)).im
  convert h1.real_of_complex using 1
  rw [hG, div_mul_eq_mul_div, mul_div_mul_right _ _ I_ne_zero, ← ofReal_div, ofReal_re]

/-- Under P14 and P15, `Re Υ_p ≤ κ_p + p π T + |C|` on `{0 < Im w ≤ T}` for `T ≥ max Y 1`. -/
theorem re_upsilon_le {p : ℝ} (hp : 0 < p) (hMono : UpsilonMonotoneStatement p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) {C Y : ℝ}
    (hC : ∀ z : ℂ, Y ≤ z.im → ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I -
      p * Real.pi * I * z)‖ ≤ C * Real.exp (-2 * Real.pi * z.im))
    {T : ℝ} (hT : max Y 1 ≤ T) {w : ℂ} (hw : 0 < w.im) (hwT : w.im ≤ T) :
    (Υ w).re ≤ upsilonConst p + p * Real.pi * T + |C| := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have h1 : (Υ w).re ≤ (Υ (w.re + T * I)).re := by
    have := ((hMono hp Υ hΥ).2 w.re).monotoneOn (mem_Ioi.2 hw) (mem_Ioi.2 hT0) hwT
    simpa only [Complex.re_add_im] using this
  have hz : Y ≤ ((w.re : ℂ) + T * I).im := by
    simpa using le_trans (le_max_left _ _) hT
  have h2 := (abs_re_im_sub_le_of_norm_le (hC _ hz)).1
  have h3 : C * Real.exp (-2 * Real.pi * ((w.re : ℂ) + T * I).im) ≤ |C| := by
    have he : Real.exp (-2 * Real.pi * ((w.re : ℂ) + T * I).im) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      nlinarith [Real.pi_pos]
    calc C * Real.exp _ ≤ |C| * Real.exp _ := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = |C| := mul_one _
  have h4 : ((w.re : ℂ) + T * I).im = T := by simp
  rw [h4] at h2 h3
  have := (abs_le.1 h2).2
  linarith

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Lemma 6.4 (`lem:distort`) from P14 (monotonicity of `Re Υ_p` on vertical lines) and P15
(the expansion of `Υ_p` at `i∞`). With `G_p(iy) = i g(y)` (evenness), `y ↦ Re Ψ_p(iy)` has
derivative `𝓜_p / g(y) → p π` (Lemma 5.2), so `Re Ψ_p(iy) / y → p π`; `Im Ψ_p(iy) = π/2`
(4.4) then puts `iy` in `Ω_p` for large `y`. P14–P15 force `η = Im ϱ_p(iy) → ∞`, and the
imaginary and real parts of P15 at `ϱ_p(iy)` give the two estimates. -/
theorem phaseDistortion_of {p : ℝ} (hMono : UpsilonMonotoneStatement p)
    (hAsym : UpsilonAsymptoticStatement p) : PhaseDistortionStatement p := by
  intro hp φ W Υ ρ hφ hev hW hcorr hax hΥ _ hρ
  have hM : 0 < extremalValue p := hφ.extremalValue_pos hp
  have hpπ : 0 < p * Real.pi := by positivity
  set f : ℝ → ℝ := fun y ↦ (shiftedMap p W (y * I)).re
  have hlim' : Tendsto (fun y : ℝ ↦ extremalValue p / (cauchyG p φ (y * I)).im) atTop
      (𝓝 (p * Real.pi)) := by
    have hne : extremalValue p / (p * Real.pi) ≠ 0 := by positivity
    convert (tendsto_const_nhds (x := extremalValue p)).div hcorr hne using 2
    field_simp
  have hfy : Tendsto (fun y ↦ f y / y) atTop (𝓝 (p * Real.pi)) :=
    PhaseMapAux.tendsto_div_of_hasDerivAt
      (fun y hy ↦ PhaseMapAux.hasDerivAt_re_shiftedMap_I_mul hev hW hy) hlim'
  have hfinf : Tendsto f atTop atTop := by
    refine (hfy.pos_mul_atTop hpπ tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [id]
    field_simp
  have hΩ : ∀ᶠ y : ℝ in atTop, (y : ℂ) * I ∈ phaseDomain p W := by
    filter_upwards [hfinf.eventually_gt_atTop 0, eventually_gt_atTop 0] with y hy hy0
    refine ⟨?_, mem_periodicDomain_of_re_pos hy⟩
    change 0 < ((y : ℂ) * I).im
    simpa using hy0
  obtain ⟨C, Y₀, hC⟩ := hAsym hp Υ hΥ
  set κ := upsilonConst p
  set η : ℝ → ℝ := fun y ↦ (ρ (y * I)).im
  have hreΥ : ∀ y : ℝ, (y : ℂ) * I ∈ phaseDomain p W → (Υ (ρ (y * I))).re = f y :=
      fun y hy ↦ by
    rw [hρ.comp_eq _ hy]
  have hη : Tendsto η atTop atTop := by
    rw [tendsto_atTop]
    intro T
    filter_upwards [hΩ, hfinf.eventually_gt_atTop (κ + p * Real.pi * max T (max Y₀ 1) + |C|)]
      with y hyΩ hy
    by_contra hlt
    rw [not_le] at hlt
    have := PhaseMapAux.re_upsilon_le hp hMono hΥ hC (le_max_right T _) (hρ.mapsTo hyΩ)
      (le_trans hlt.le (le_max_left _ _))
    rw [hreΥ y hyΩ] at this
    linarith
  -- the expansion at `ϱ_p(iy)`
  have hasym : ∀ᶠ y : ℝ in atTop, 0 < y ∧ 0 ≤ η y ∧
      |(ρ (y * I)).re - (1 / 2 - 1 / p)| ≤ |C| / (p * Real.pi) * Real.exp (-2 * Real.pi * η y) ∧
      |f y - κ - p * Real.pi * η y| ≤ |C| := by
    filter_upwards [hΩ, eventually_gt_atTop 0, hη.eventually_ge_atTop (max Y₀ 0)]
      with y hyΩ hy0 hηY
    have hY : Y₀ ≤ (ρ (y * I)).im := le_trans (le_max_left _ _) hηY
    have h0 : 0 ≤ η y := le_trans (le_max_right _ _) hηY
    obtain ⟨hre, him⟩ := PhaseMapAux.abs_re_im_sub_le_of_norm_le (hC _ hY)
    have hCe : C * Real.exp (-2 * Real.pi * (ρ (y * I)).im) ≤
        |C| * Real.exp (-2 * Real.pi * η y) := by
      gcongr
      exact le_abs_self C
    have hexp1 : Real.exp (-2 * Real.pi * η y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [Real.pi_pos]
    refine ⟨hy0, h0, ?_, ?_⟩
    · have hπ2 : (Υ (ρ (y * I))).im = Real.pi / 2 := by
        rw [hρ.comp_eq _ hyΩ]
        exact hax y hy0
      rw [hπ2] at him
      have e : Real.pi / 2 - ((p - 1) * Real.pi / 2 - p * Real.pi * (ρ (y * I)).re) =
          p * Real.pi * ((ρ (y * I)).re - (1 / 2 - 1 / p)) := by
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos hpπ] at him
      rw [div_mul_eq_mul_div, le_div_iff₀ hpπ, mul_comm]
      linarith
    · rw [hreΥ y hyΩ] at hre
      have e : f y - (κ + p * Real.pi * (ρ (y * I)).im) = f y - κ - p * Real.pi * η y := by ring
      rw [e] at hre
      calc |f y - κ - p * Real.pi * η y| ≤ |C| * Real.exp (-2 * Real.pi * η y) := hre.trans hCe
        _ ≤ |C| * 1 := by gcongr
        _ = |C| := mul_one _
  -- `η(y) / y → 1`
  have hηy : Tendsto (fun y ↦ η y / y) atTop (𝓝 1) := by
    set e : ℝ → ℝ := fun y ↦ f y - κ - p * Real.pi * η y with he_def
    have he : Tendsto (fun y ↦ e y / y) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := |C|)).div_atTop tendsto_id)
      filter_upwards [hasym] with y hy
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hy.1, id]
      exact div_le_div_of_nonneg_right hy.2.2.2 hy.1.le
    have hlim := ((hfy.sub ((tendsto_const_nhds (x := κ)).div_atTop tendsto_id)).sub he).div_const
      (p * Real.pi)
    rw [sub_zero, sub_zero, div_self hpπ.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [he_def, id]
    field_simp
    ring
  refine ⟨hΩ, fun ε hε ↦ ⟨|C| / (p * Real.pi), ?_⟩, hηy⟩
  set ε' := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'ε : ε' ≤ ε := min_le_left _ _
  filter_upwards [hasym, hηy.eventually (lt_mem_nhds (by linarith : 1 - ε' / 2 < 1))]
    with y hy hyη
  obtain ⟨hy0, -, hξ, -⟩ := hy
  have hηge : (1 - ε' / 2) * y ≤ η y := by
    rw [lt_div_iff₀ hy0] at hyη
    exact hyη.le
  refine hξ.trans ?_
  gcongr
  nlinarith [Real.pi_pos, mul_nonneg (by linarith : (0 : ℝ) ≤ ε - ε') hy0.le]

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- The real Gamma integral `∫₀^∞ ξ^n e^{-xξ} dξ = n! / x^{n+1}` for `x > 0`. -/
theorem integral_pow_mul_exp_neg {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-x * ξ) = n.factorial / x ^ (n + 1) := by
  have h := integral_exp_mul_pow (z := (x : ℂ)) (by simpa using hx) n
  have e : ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * (ξ : ℂ) ^ n =
      ((∫ ξ in Ioi (0 : ℝ), ξ ^ n * Real.exp (-x * ξ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext ξ
    push_cast
    ring
  rw [e] at h
  exact_mod_cast h

/-- `cosh x ≤ e^x` for `x ≥ 0`. -/
theorem cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have := Real.exp_le_exp.2 (by linarith : -x ≤ x)
  linarith

/-- Summability of `|c_k| / r^{2k+1}` gives `|c_k| ≤ S r^{2k+1}` with `S ≥ 0`. -/
theorem exists_abs_le_of_summable {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ k, |c k| ≤ S * r ^ (2 * k + 1) := by
  refine ⟨∑' k, |c k| / r ^ (2 * k + 1), tsum_nonneg fun k ↦ by positivity, fun k ↦ ?_⟩
  have := h.le_tsum k (fun j _ ↦ by positivity)
  rwa [div_le_iff₀ (by positivity)] at this

/-- Termwise bound for the Borel transform `oddBorel`. -/
theorem norm_oddBorel_term_le {c : ℕ → ℝ} {r S : ℝ}
    (hS : ∀ k, |c k| ≤ S * r ^ (2 * k + 1)) (k : ℕ) (ξ : ℂ) :
    ‖(c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)‖ ≤
      S * r * ((r * ‖ξ‖) ^ (2 * k) / (2 * k).factorial) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  calc |c k| * ‖ξ‖ ^ (2 * k) / (2 * k).factorial ≤
      S * r ^ (2 * k + 1) * ‖ξ‖ ^ (2 * k) / (2 * k).factorial := by
        gcongr
        exact hS k
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- `‖oddBorel c ξ‖ ≤ S r cosh(r ‖ξ‖)` when `|c_k| ≤ S r^{2k+1}`. -/
theorem norm_oddBorel_le {c : ℕ → ℝ} {r S : ℝ}
    (hS : ∀ k, |c k| ≤ S * r ^ (2 * k + 1)) (ξ : ℂ) :
    ‖oddBorel c ξ‖ ≤ S * r * Real.cosh (r * ‖ξ‖) := by
  have hsum : Summable fun k : ℕ ↦ S * r * ((r * ‖ξ‖) ^ (2 * k) / (2 * k).factorial) :=
    (Real.hasSum_cosh _).summable.mul_left _
  have hnorm : Summable fun k : ℕ ↦ ‖(c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)‖ :=
    hsum.of_nonneg_of_le (fun k ↦ norm_nonneg _) (norm_oddBorel_term_le hS · ξ)
  calc ‖oddBorel c ξ‖ ≤ ∑' k : ℕ, ‖(c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, S * r * ((r * ‖ξ‖) ^ (2 * k) / (2 * k).factorial) :=
        hnorm.tsum_le_tsum (norm_oddBorel_term_le hS · ξ) hsum
    _ = S * r * Real.cosh (r * ‖ξ‖) := by rw [tsum_mul_left, (Real.hasSum_cosh _).tsum_eq]

/-- `oddBorel c` is entire when `|c_k| ≤ S r^{2k+1}`. -/
theorem differentiable_oddBorel {c : ℕ → ℝ} {r S : ℝ} (hr : 0 < r) (hS0 : 0 ≤ S)
    (hS : ∀ k, |c k| ≤ S * r ^ (2 * k + 1)) : Differentiable ℂ (oddBorel c) := by
  intro ξ₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖ξ₀‖ + 1)) := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (oddBorel c) (Metric.ball 0 (‖ξ₀‖ + 1)) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((Real.hasSum_cosh (r * (‖ξ₀‖ + 1))).summable.mul_left (S * r))
      (fun k ↦ (by fun_prop : Differentiable ℂ fun ξ : ℂ ↦
        (c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)).differentiableOn) hU
      (fun k w hw ↦ (norm_oddBorel_term_le hS k w).trans ?_)
    have : ‖w‖ ≤ ‖ξ₀‖ + 1 := by simpa using (Metric.mem_ball.1 hw).le
    gcongr
  exact hd.differentiableAt (hU.mem_nhds (by simp))

/-- `e^{-zξ} oddBorel c ξ` is integrable on `(0, ∞)` for `Re z > a`. -/
theorem integrableOn_exp_mul_oddBorel {c : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hsum : ∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) {z : ℂ} (hz : a < z.re) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-z * ξ) * oddBorel c ξ) (Ioi 0) := by
  set r := (a + z.re) / 2 with hr_def
  have har : a < r := by rw [hr_def]; linarith
  have hrz : r < z.re := by rw [hr_def]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt ha har
  obtain ⟨S, hS0, hS⟩ := exists_abs_le_of_summable hr0 (hsum r har)
  have hcont : Continuous (oddBorel c) := (differentiable_oddBorel hr0 hS0 hS).continuous
  refine Integrable.mono' (g := fun ξ : ℝ ↦ S * r * Real.exp (-(z.re - r) * ξ)) ?_ ?_ ?_
  · exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.2 hrz)) 0).const_mul _
  · exact ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (-z * ξ)).mul
      (hcont.comp continuous_ofReal)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    have hξ0 : (0 : ℝ) ≤ ξ := le_of_lt hξ
    rw [norm_mul, Complex.norm_exp]
    have h1 : (-z * ξ).re = -z.re * ξ := by simp
    have h2 := (norm_oddBorel_le hS ξ).trans (mul_le_mul_of_nonneg_left
      (cosh_le_exp_of_nonneg (mul_nonneg hr0.le (norm_nonneg _))) (by positivity))
    rw [Complex.norm_real, Real.norm_of_nonneg hξ0] at h2
    rw [h1]
    calc Real.exp (-z.re * ξ) * ‖oddBorel c ξ‖ ≤
        Real.exp (-z.re * ξ) * (S * r * Real.exp (r * ξ)) := by gcongr
      _ = S * r * Real.exp (-(z.re - r) * ξ) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- The Laplace transform of `oddBorel c` is the odd Laurent series, termwise
(`hasSum_integral_of_summable_integral_norm` and the Borel–Laplace identity). -/
theorem hasSum_laplace_oddBorel {c : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hsum : ∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) {z : ℂ} (hz : a < z.re) :
    HasSum (fun k : ℕ ↦ (c k : ℂ) / z ^ (2 * k + 1))
      (∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * oddBorel c ξ) := by
  have hx : 0 < z.re := lt_of_le_of_lt ha hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hx
  set F : ℕ → ℝ → ℂ := fun k ξ ↦
    (c k : ℂ) / ((2 * k).factorial : ℂ) * (Complex.exp (-z * ξ) * (ξ : ℂ) ^ (2 * k)) with hF
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := fun k ↦
    (integrableOn_exp_mul_pow hx (2 * k)).const_mul _
  have hval : ∀ k, ∫ ξ in Ioi (0 : ℝ), F k ξ = (c k : ℂ) / z ^ (2 * k + 1) := by
    intro k
    have hf : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
    simp only [hF]
    rw [integral_const_mul, integral_exp_mul_pow hx]
    field_simp
  have hnorm : ∀ k, ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖ = |c k| / z.re ^ (2 * k + 1) := by
    intro k
    have hf : ((2 * k).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * k).factorial_ne_zero
    have e : ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖ = ∫ ξ in Ioi (0 : ℝ),
        |c k| / (2 * k).factorial * (ξ ^ (2 * k) * Real.exp (-z.re * ξ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      simp only [hF]
      rw [norm_mul, norm_exp_mul_pow z _ (le_of_lt hξ), norm_div, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    rw [e, integral_const_mul, integral_pow_mul_exp_neg hx]
    field_simp
  have hsumm : Summable fun k ↦ ∫ ξ in Ioi (0 : ℝ), ‖F k ξ‖ := by
    simp_rw [hnorm]
    exact hsum _ hz
  have h := hasSum_integral_of_summable_integral_norm hint hsumm
  simp_rw [hval] at h
  convert h using 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [oddBorel, hF, ← tsum_mul_left]
  congr 1
  ext k
  ring

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Proof of `OddBorelStatement`: `oddBorel c` is entire and even, of exponential type at most
`a`, and its Laplace transform is the odd Laurent series for `Re z > a`. -/
theorem oddBorelStatement : OddBorelStatement := by
  intro a c ha hsum
  obtain ⟨S, hS0, hS⟩ := PhaseMapAux.exists_abs_le_of_summable (by linarith : (0 : ℝ) < a + 1)
    (hsum _ (by linarith))
  refine ⟨PhaseMapAux.differentiable_oddBorel (by linarith) hS0 hS, fun ξ ↦ ?_,
    fun ε hε ↦ ?_, fun z hz ↦ (PhaseMapAux.hasSum_laplace_oddBorel ha hsum hz).tsum_eq.symm⟩
  · simp only [oddBorel, (even_two_mul _).neg_pow]
  · have hr : 0 < a + ε := by linarith
    obtain ⟨S', hS'0, hS'⟩ := PhaseMapAux.exists_abs_le_of_summable hr (hsum _ (by linarith))
    refine ⟨S' * (a + ε), fun ξ ↦ (PhaseMapAux.norm_oddBorel_le hS' ξ).trans ?_⟩
    gcongr
    exact PhaseMapAux.cosh_le_exp_of_nonneg (by positivity)

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- `‖cos w‖ ≤ e^{|Im w|}`. -/
theorem norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    gcongr
    simpa using neg_le_abs w.im
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    gcongr
    simpa using le_abs_self w.im
  have h3 := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith

/-- `‖sin w‖ ≤ e^{|Im w|}`. -/
theorem norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    gcongr
    simpa using neg_le_abs w.im
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    gcongr
    simpa using le_abs_self w.im
  have h3 := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  linarith

/-- `t ↦ t e^{-βt}` is integrable on `(a, ∞)` for `a ≥ 0`, `β > 0`. -/
theorem integrableOn_mul_exp_neg {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-β * t)) (Ioi a) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := β)
    (by norm_num) one_pos hβ
  refine (h.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).mono_set (Ioi_subset_Ioi ha)

/-- The cosine-transform integrand `ω(t) cos(tξ)` decays like `e^{-βt}` on `|Im ξ| ≤ δ`,
with `β = (2π - δ)/2`. -/
theorem norm_cosine_integrand_le {a δ C : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a)
    (hC : ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - (2 * Real.pi - δ) / 2) * t)))
    {t : ℝ} (ht : a < t) {ξ : ℂ} (hξ : |ξ.im| ≤ δ) :
    ‖(ω t : ℂ) * Complex.cos (t * ξ)‖ ≤ C * Real.exp (-((2 * Real.pi - δ) / 2) * t) := by
  have ht0 : 0 ≤ t := ha.trans ht.le
  have h1 := hC t ht
  have h2 : ‖Complex.cos (t * ξ)‖ ≤ Real.exp (δ * t) := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg ξ.im]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |ω t| * ‖Complex.cos (t * ξ)‖ ≤
      C * Real.exp (-((2 * Real.pi - (2 * Real.pi - δ) / 2) * t)) * Real.exp (δ * t) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((abs_nonneg _).trans h1)
    _ = C * Real.exp (-((2 * Real.pi - δ) / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- The derivative integrand `ω(t) (-sin(tξ) t)` is bounded by `t e^{-βt}` on `|Im ξ| ≤ δ`. -/
theorem norm_cosine_deriv_integrand_le {a δ C : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a)
    (hC : ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - (2 * Real.pi - δ) / 2) * t)))
    {t : ℝ} (ht : a < t) {ξ : ℂ} (hξ : |ξ.im| ≤ δ) :
    ‖(ω t : ℂ) * (-Complex.sin (t * ξ) * t)‖ ≤
      C * (t * Real.exp (-((2 * Real.pi - δ) / 2) * t)) := by
  have ht0 : 0 ≤ t := ha.trans ht.le
  have h1 := hC t ht
  have h2 : ‖Complex.sin (t * ξ)‖ ≤ Real.exp (δ * t) := by
    refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg ξ.im]
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg ht0]
  calc |ω t| * (‖Complex.sin (t * ξ)‖ * t) ≤
      C * Real.exp (-((2 * Real.pi - (2 * Real.pi - δ) / 2) * t)) * (Real.exp (δ * t) * t) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 ht0) (by positivity)
          ((abs_nonneg _).trans h1)
    _ = C * (t * Real.exp (-((2 * Real.pi - δ) / 2) * t)) := by
        have e : Real.exp (-((2 * Real.pi - (2 * Real.pi - δ) / 2) * t)) * Real.exp (δ * t) =
            Real.exp (-((2 * Real.pi - δ) / 2) * t) := by
          rw [← Real.exp_add]
          ring_nf
        rw [← e]
        ring

/-- `t ↦ ω(t)` (as a complex function) is a.e. strongly measurable on `(a, ∞)`. -/
theorem aestronglyMeasurable_ofReal_comp {a : ℝ} {ω : ℝ → ℝ} (hω : ContinuousOn ω (Ioi a)) :
    AEStronglyMeasurable (fun t : ℝ ↦ (ω t : ℂ)) (volume.restrict (Ioi a)) :=
  (continuous_ofReal.comp_continuousOn hω).aestronglyMeasurable measurableSet_Ioi

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Proof of `CosineTransformStatement`: holomorphy in `|Im ξ| < 2π` by differentiation under
the integral sign, evenness, boundedness on closed substrips, and the Laplace transform by
Fubini and `laplaceCosineStatement`. -/
theorem cosineTransform : CosineTransformStatement := by
  intro a ω ha hω hdec
  have hmeas := PhaseMapAux.aestronglyMeasurable_ofReal_comp hω
  have hFmeas : ∀ ξ : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ (ω t : ℂ) * Complex.cos (t * ξ))
      (volume.restrict (Ioi a)) := fun ξ ↦
    hmeas.mul (by fun_prop : Continuous fun t : ℝ ↦ Complex.cos (t * ξ)).aestronglyMeasurable
  -- the bound on closed substrips
  have hbd : ∀ δ, δ < 2 * Real.pi → ∃ C : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ δ →
      Integrable (fun t : ℝ ↦ (ω t : ℂ) * Complex.cos (t * ξ)) (volume.restrict (Ioi a)) ∧
      ‖phaseCosineTransform a ω ξ‖ ≤ C := by
    intro δ hδ
    have hβ : 0 < (2 * Real.pi - δ) / 2 := by linarith
    obtain ⟨C, hC⟩ := hdec _ hβ
    have hg : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-((2 * Real.pi - δ) / 2) * t)) (Ioi a) :=
      (integrableOn_exp_mul_Ioi (by linarith) a).const_mul C
    refine ⟨2 / Real.pi * ∫ t in Ioi a, C * Real.exp (-((2 * Real.pi - δ) / 2) * t),
      fun ξ hξ ↦ ⟨?_, ?_⟩⟩
    · refine hg.mono' (hFmeas ξ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact PhaseMapAux.norm_cosine_integrand_le ha hC ht hξ
    · rw [phaseCosineTransform, norm_mul]
      have h2 : ‖(2 / Real.pi : ℂ)‖ = 2 / Real.pi := by
        rw [show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [h2]
      gcongr
      refine norm_integral_le_of_norm_le hg ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact PhaseMapAux.norm_cosine_integrand_le ha hC ht hξ
  refine ⟨fun ξ₀ hξ₀ ↦ ?_, fun ξ ↦ ?_, fun δ hδ ↦ ?_, fun z hz ↦ ?_⟩
  · -- holomorphy
    have hξ₀' : |ξ₀.im| < 2 * Real.pi := hξ₀
    set δ := (|ξ₀.im| + 2 * Real.pi) / 2 with hδ_def
    have hδ : δ < 2 * Real.pi := by rw [hδ_def]; linarith
    have hr : 0 < δ - |ξ₀.im| := by rw [hδ_def]; linarith
    have hβ : 0 < (2 * Real.pi - δ) / 2 := by linarith
    obtain ⟨C, hC⟩ := hdec _ hβ
    have hball : ∀ ξ ∈ Metric.ball ξ₀ (δ - |ξ₀.im|), |ξ.im| ≤ δ := by
      intro ξ hξ
      have h1 : |(ξ - ξ₀).im| ≤ ‖ξ - ξ₀‖ := abs_im_le_norm _
      have h2 : ‖ξ - ξ₀‖ < δ - |ξ₀.im| := by simpa [dist_eq_norm] using hξ
      have h3 := abs_sub_abs_le_abs_sub ξ.im ξ₀.im
      rw [sub_im] at h1
      linarith
    have hξ₀δ : |ξ₀.im| ≤ δ := by rw [hδ_def]; linarith
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun ξ t ↦ (ω t : ℂ) * Complex.cos (t * ξ))
      (F' := fun ξ t ↦ (ω t : ℂ) * (-Complex.sin (t * ξ) * t))
      (bound := fun t ↦ C * (t * Real.exp (-((2 * Real.pi - δ) / 2) * t)))
      (Metric.ball_mem_nhds ξ₀ hr) (Eventually.of_forall hFmeas)
      ((hbd δ hδ).choose_spec ξ₀ hξ₀δ).1
      (hmeas.mul (by fun_prop : Continuous fun t : ℝ ↦
        -Complex.sin (t * ξ₀) * t).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ξ hξ
        exact PhaseMapAux.norm_cosine_deriv_integrand_le ha hC ht (hball ξ hξ))
      ((PhaseMapAux.integrableOn_mul_exp_neg ha hβ).const_mul C)
      (by
        filter_upwards with t ξ _
        have := (((hasDerivAt_id ξ).const_mul (t : ℂ)).ccos).const_mul (ω t : ℂ)
        simpa using this)
    exact (hderiv.2.const_mul (2 / Real.pi : ℂ)).differentiableAt.differentiableWithinAt
  · -- evenness
    simp only [phaseCosineTransform, mul_neg, Complex.cos_neg]
  · obtain ⟨C, hC⟩ := hbd δ hδ
    exact ⟨C, fun ξ hξ ↦ (hC ξ hξ).2⟩
  · -- the Laplace transform, by Fubini
    obtain ⟨C, hC⟩ := hdec Real.pi Real.pi_pos
    set f : ℝ → ℝ → ℂ := fun ξ t ↦ Complex.exp (-z * ξ) * ((ω t : ℂ) * Complex.cos (t * ξ))
      with hf
    have hint : Integrable (Function.uncurry f)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi a))) := by
      have hg : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-z.re * q.1) *
          (C * Real.exp (-Real.pi * q.2)))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi a))) :=
        Integrable.mul_prod (integrableOn_exp_mul_Ioi (by linarith) 0)
          ((integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos]) a).const_mul C)
      refine hg.mono' ?_ ?_
      · have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ (ω q.2 : ℂ))
            ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi a))) :=
          hmeas.comp_snd
        have h2 := ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ Complex.exp (-z * q.1)).mul
          ((by fun_prop : Continuous fun q : ℝ × ℝ ↦
            Complex.cos (q.2 * q.1)))).aestronglyMeasurable
          (μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi a)))
        refine (h2.mul h1).congr (ae_of_all _ fun q ↦ ?_)
        simp only [Function.uncurry, hf, Pi.mul_apply]
        ring
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
        obtain ⟨-, hq2⟩ := hq
        simp only [Function.uncurry, hf]
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hcos : ‖Complex.cos (q.2 * q.1)‖ ≤ 1 := by
          rw [← ofReal_mul, ← ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        have hre : (-z * q.1).re = -z.re * q.1 := by simp
        rw [hre]
        have h1 := hC q.2 hq2
        rw [show -((2 * Real.pi - Real.pi) * q.2) = -Real.pi * q.2 by ring] at h1
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        calc |ω q.2| * ‖Complex.cos (q.2 * q.1)‖ ≤ |ω q.2| * 1 := by gcongr
          _ ≤ C * Real.exp (-Real.pi * q.2) := by rw [mul_one]; exact h1
    have hinner : ∀ t : ℝ, ∫ ξ in Ioi (0 : ℝ), f ξ t = z * (ω t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2) := by
      intro t
      simp only [hf]
      rw [show (fun ξ : ℝ ↦ Complex.exp (-z * ξ) * ((ω t : ℂ) * Complex.cos (t * ξ))) =
          fun ξ : ℝ ↦ (ω t : ℂ) * (Complex.exp (-z * ξ) * Complex.cos (t * ξ)) by
            ext ξ; ring, integral_const_mul, laplaceCosineStatement z hz t]
      ring
    calc ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * phaseCosineTransform a ω ξ
        = ∫ ξ in Ioi (0 : ℝ), 2 / Real.pi * ∫ t in Ioi a, f ξ t := by
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          simp only [phaseCosineTransform, hf]
          rw [mul_left_comm, ← integral_const_mul]
      _ = 2 / Real.pi * ∫ t in Ioi a, ∫ ξ in Ioi (0 : ℝ), f ξ t := by
          rw [integral_const_mul, integral_integral_swap hint]
      _ = phaseCorrectionK a ω z := by
          simp only [hinner, phaseCorrectionK]

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- The cosine transform is real on the real axis: `B_K(conj ξ) = conj B_K(ξ)`. -/
theorem phaseCosineTransform_conj (a : ℝ) (ω : ℝ → ℝ) (ξ : ℂ) :
    phaseCosineTransform a ω (starRingEnd ℂ ξ) = starRingEnd ℂ (phaseCosineTransform a ω ξ) := by
  simp only [phaseCosineTransform, map_mul, ← integral_conj, map_div₀, map_ofNat, conj_ofReal,
    ← Complex.cos_conj]

/-- The Borel transform has real coefficients: `oddBorel c (conj ξ) = conj (oddBorel c ξ)`. -/
theorem oddBorel_conj (c : ℕ → ℝ) (ξ : ℂ) :
    oddBorel c (starRingEnd ℂ ξ) = starRingEnd ℂ (oddBorel c ξ) := by
  simp only [oddBorel, Complex.conj_tsum, map_div₀, map_mul, map_pow, conj_ofReal, map_natCast]

/-- `e^{-zξ} B_K(ξ)` is integrable on `(0, ∞)` for `Re z > 0`, under the hypotheses of
`CosineTransformStatement`. -/
theorem integrableOn_exp_mul_phaseCosineTransform {a : ℝ} {ω : ℝ → ℝ} (ha : 0 ≤ a)
    (hω : ContinuousOn ω (Ioi a))
    (hdec : ∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t)))
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-z * ξ) * phaseCosineTransform a ω ξ) (Ioi 0) := by
  obtain ⟨hd, -, hb, -⟩ := cosineTransform a ω ha hω hdec
  obtain ⟨C, hC⟩ := hb 0 (by positivity)
  have hcont : Continuous fun ξ : ℝ ↦ phaseCosineTransform a ω ξ :=
    hd.continuousOn.comp_continuous continuous_ofReal fun ξ ↦ by
      change |((ξ : ℂ)).im| < 2 * Real.pi
      simp [Real.pi_pos]
  refine Integrable.mono' (g := fun ξ : ℝ ↦ C * Real.exp (-z.re * ξ)) ?_ ?_ ?_
  · exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  · exact ((by fun_prop : Continuous fun ξ : ℝ ↦ Complex.exp (-z * ξ)).mul
      hcont).aestronglyMeasurable
  · refine ae_of_all _ fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_exp, mul_comm]
    have h1 : (-z * ξ).re = -z.re * ξ := by simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hC ξ (by simp)) (Real.exp_pos _).le

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Proof of `LaplaceFromSplittingStatement`: with `B = B_K + oddBorel c` (the cosine transform
of `ω` plus the Borel transform of the odd Laurent series), the map
`ρ' z = z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ` has the Laplace representation and agrees with
`ρ` on `{Re z > a, Im z > 0}`. -/
theorem laplaceFromSplitting (p : ℝ) : LaplaceFromSplittingStatement p := by
  intro a ρ ha hsplit
  obtain ⟨ω, c, hω, -, hdec, hsum, hρ⟩ := hsplit
  obtain ⟨hdK, hevK, hbK, hlapK⟩ := cosineTransform a ω ha hω hdec
  obtain ⟨hdR, hevR, hbR, hlapR⟩ := oddBorelStatement a c ha hsum
  set B : ℂ → ℂ := fun ξ ↦ phaseCosineTransform a ω ξ + oddBorel c ξ with hB
  refine ⟨fun z ↦ z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ,
    fun z hz hza ↦ ?_, B, hdK.add hdR.differentiableOn, fun ξ ↦ ?_, fun ξ ↦ ?_,
    fun ε hε δ _ hδ2 ↦ ?_, fun z _ ↦ rfl⟩
  · have hz0 : 0 < z.re := lt_of_le_of_lt ha hza
    simp only [hB, mul_add]
    rw [integral_add (PhaseMapAux.integrableOn_exp_mul_phaseCosineTransform ha hω hdec hz0)
      (PhaseMapAux.integrableOn_exp_mul_oddBorel ha hsum hza), hlapK z hz0, hlapR z hza,
      hρ z hz hza]
    ring
  · simp only [hB, hevK, hevR]
  · simp only [hB, map_add, PhaseMapAux.phaseCosineTransform_conj, PhaseMapAux.oddBorel_conj]
  · obtain ⟨C₁, hC₁⟩ := hbK δ hδ2
    obtain ⟨C₂, hC₂⟩ := hbR ε hε
    refine ⟨max C₁ 0 + max C₂ 0 * Real.exp ((a + ε) * δ), fun ξ hξ ↦ ?_⟩
    have hn : ‖ξ‖ ≤ |ξ.re| + δ := (Complex.norm_le_abs_re_add_abs_im ξ).trans (by linarith)
    have he1 : 1 ≤ Real.exp ((a + ε) * |ξ.re|) := Real.one_le_exp (by positivity)
    have h1 : ‖phaseCosineTransform a ω ξ‖ ≤ max C₁ 0 * Real.exp ((a + ε) * |ξ.re|) :=
      calc ‖phaseCosineTransform a ω ξ‖ ≤ max C₁ 0 := (hC₁ ξ hξ).trans (le_max_left _ _)
        _ = max C₁ 0 * 1 := (mul_one _).symm
        _ ≤ max C₁ 0 * Real.exp ((a + ε) * |ξ.re|) := by gcongr
    have h2 : ‖oddBorel c ξ‖ ≤ max C₂ 0 * Real.exp ((a + ε) * δ) *
        Real.exp ((a + ε) * |ξ.re|) :=
      calc ‖oddBorel c ξ‖ ≤ C₂ * Real.exp ((a + ε) * ‖ξ‖) := hC₂ ξ
        _ ≤ max C₂ 0 * Real.exp ((a + ε) * (|ξ.re| + δ)) := by
            gcongr
            exact le_max_left _ _
        _ = max C₂ 0 * Real.exp ((a + ε) * δ) * Real.exp ((a + ε) * |ξ.re|) := by
            rw [mul_add, Real.exp_add]
            ring
    calc ‖B ξ‖ ≤ ‖phaseCosineTransform a ω ξ‖ + ‖oddBorel c ξ‖ := norm_add_le _ _
      _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

/-- The iterated derivatives of `conj ∘ f ∘ conj` are `conj ∘ f⁽ⁿ⁾ ∘ conj`. -/
theorem iteratedDeriv_conj_conj (n : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv n (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) =
      starRingEnd ℂ ∘ iteratedDeriv n f ∘ starRingEnd ℂ := by
  induction n with
  | zero =>
    ext z
    simp
  | succ n ih => rw [iteratedDeriv_succ, iteratedDeriv_succ, ih, deriv_conj_conj]

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Proof of `OddLaurentStatement`. `F(w) = R(1/w)` has a removable singularity at `0`
(`R = o(|z|)`), so it is holomorphic on `|w| < 1/a`; `R` is odd (the two reflections), so `F` is
odd and its Taylor coefficients `F⁽ⁿ⁾(0)/n!` vanish for even `n`; they are real because
`F(conj w) = conj F(w)`. Absolute summability follows from boundedness of the Taylor terms at a
point `1/r'` with `a < r' < r`. -/
theorem oddLaurent : OddLaurentStatement := by
  intro a R ha hR hRo h1 h2
  have hodd : ∀ z : ℂ, a < ‖z‖ → R (-z) = -R z := by
    intro z hz
    have hz' : a < ‖starRingEnd ℂ z‖ := by rwa [Complex.norm_conj]
    have := h2 _ hz'
    rwa [Complex.conj_conj, h1 z hz, Complex.conj_conj] at this
  have hainv : 0 < a⁻¹ := inv_pos.2 ha
  set s : Set ℂ := Metric.ball 0 a⁻¹ with hs
  have hs0 : s ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hainv
  have hmem : ∀ w ∈ s, w ≠ 0 → a < ‖w⁻¹‖ := by
    intro w hw hw0
    rw [norm_inv]
    have hw' : ‖w‖ < a⁻¹ := by simpa [hs] using hw
    exact (lt_inv_comm₀ ha (norm_pos_iff.2 hw0)).2 hw'
  set f : ℂ → ℂ := fun w ↦ R w⁻¹ with hf
  have hopen : IsOpen {z : ℂ | a < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hfd : DifferentiableOn ℂ f (s \ {0}) := by
    rintro w ⟨hw, hw0⟩
    have hw0' : w ≠ 0 := hw0
    exact ((hR.differentiableAt (hopen.mem_nhds (hmem w hw hw0'))).comp w
      (differentiableAt_inv hw0')).differentiableWithinAt
  have hfo : (fun w ↦ f w - f 0) =o[𝓝[≠] (0 : ℂ)] fun w ↦ (w - 0)⁻¹ := by
    have hinv := tendsto_inv₀_nhdsNE_zero (α := ℂ)
    have h1' : (fun w : ℂ ↦ R w⁻¹) =o[𝓝[≠] 0] fun w ↦ w⁻¹ := hRo.comp_tendsto hinv
    have h2' : (fun _ : ℂ ↦ f 0) =o[𝓝[≠] 0] fun w ↦ w⁻¹ :=
      Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_cobounded_atTop.comp hinv))
    simpa only [sub_zero] using h1'.sub h2'
  have hFd := Complex.differentiableOn_update_limUnder_of_isLittleO hs0 hfd hfo
  set F := Function.update f 0 (limUnder (𝓝[≠] 0) f)
  have hFf : ∀ w, w ≠ 0 → F w = f w := fun w hw ↦ Function.update_of_ne hw _ _
  have hFc : ContinuousAt F 0 := (hFd.differentiableAt hs0).continuousAt
  have hFodd' : ∀ w ∈ s, w ≠ 0 → F (-w) = -F w := by
    intro w hw hw0
    rw [hFf _ (neg_ne_zero.2 hw0), hFf _ hw0]
    simp only [hf, inv_neg]
    exact hodd _ (hmem w hw hw0)
  have hF0 : F 0 = 0 := by
    have hA : Tendsto (fun w ↦ F (-w)) (𝓝[≠] 0) (𝓝 (F 0)) := by
      have : Tendsto (fun w : ℂ ↦ -w) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℂ)
      exact (hFc.tendsto.comp this).mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun w ↦ F (-w)) (𝓝[≠] 0) (𝓝 (-F 0)) := by
      refine (hFc.tendsto.neg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs0] with w hw hws
      exact (hFodd' w hws hw).symm
    have := tendsto_nhds_unique hA hB
    linear_combination this / 2
  have hFodd : ∀ w ∈ s, F (-w) = -F w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [hF0]
    · exact hFodd' w hw hw0
  have hFconj : ∀ w ∈ s, F (starRingEnd ℂ w) = starRingEnd ℂ (F w) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [hF0]
    · have hc0 : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).2 hw0
      rw [hFf _ hc0, hFf _ hw0]
      simp only [hf, ← map_inv₀]
      exact h1 _ (hmem w hw hw0)
  set D : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 with hD
  have hDeven : ∀ n, Even n → D n = 0 := by
    intro n hn
    have hev : (fun w ↦ F (-w)) =ᶠ[𝓝 0] -F := by
      filter_upwards [hs0] with w hw using hFodd w hw
    have := hev.iteratedDeriv_eq n
    rw [iteratedDeriv_comp_neg, iteratedDeriv_neg, neg_zero, hn.neg_one_pow, one_smul] at this
    simp only [hD]
    linear_combination this / 2
  have hDreal : ∀ n, starRingEnd ℂ (D n) = D n := by
    intro n
    have hev : (starRingEnd ℂ ∘ F ∘ starRingEnd ℂ) =ᶠ[𝓝 0] F := by
      filter_upwards [hs0] with w hw
      simp only [Function.comp, hFconj w hw, Complex.conj_conj]
    have := hev.iteratedDeriv_eq n
    rw [PhaseMapAux.iteratedDeriv_conj_conj] at this
    simpa using this
  set c : ℕ → ℝ := fun k ↦ (D (2 * k + 1) / (2 * k + 1).factorial).re
  have hcD : ∀ k, (c k : ℂ) = D (2 * k + 1) / (2 * k + 1).factorial := by
    intro k
    refine Complex.conj_eq_iff_re.1 ?_
    rw [map_div₀, hDreal, map_natCast]
  have hinj : Function.Injective fun k : ℕ ↦ 2 * k + 1 := fun k l hkl ↦ by
    simp only at hkl
    omega
  have htaylor : ∀ w ∈ s, HasSum (fun k : ℕ ↦ (c k : ℂ) * w ^ (2 * k + 1)) (F w) := by
    intro w hw
    have h := Complex.hasSum_taylorSeries_on_ball hFd hw
    simp only [sub_zero] at h
    rw [← hinj.hasSum_iff] at h
    · convert h using 1
      ext k
      have hf0 : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * k + 1).factorial_ne_zero
      simp only [Function.comp, smul_eq_mul, hcD, hD]
      field_simp
    · intro n hn
      have hne : Even n := by
        rcases Nat.even_or_odd n with he | ⟨k, hk⟩
        · exact he
        · exact absurd ⟨k, hk.symm⟩ hn
      have := hDeven n hne
      simp only [hD] at this
      simp [this]
  refine ⟨c, fun r hr ↦ ?_, fun z hz ↦ ?_⟩
  · set r' := (a + r) / 2 with hr'
    have har' : a < r' := by rw [hr']; linarith
    have hr'r : r' < r := by rw [hr']; linarith
    have hr'0 : 0 < r' := ha.trans har'
    have hr0 : 0 < r := hr'0.trans hr'r
    have hw : ((r' : ℂ))⁻¹ ∈ s := by
      simp only [hs, Metric.mem_ball, dist_zero_right, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr'0.le]
      exact inv_strictAnti₀ ha har'
    have hsum := (htaylor _ hw).summable
    obtain ⟨M, hM⟩ := hsum.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    have hq0 : 0 ≤ r' / r := by positivity
    have hq1 : r' / r < 1 := (div_lt_one hr0).2 hr'r
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    have hk := hM ⟨k, rfl⟩
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv,
      Real.norm_of_nonneg hr'0.le] at hk
    have e : |c k| / r ^ (2 * k + 1) = |c k| * r'⁻¹ ^ (2 * k + 1) * (r' / r) ^ (2 * k + 1) := by
      rw [div_pow, inv_pow]
      field_simp
    rw [e]
    exact mul_le_mul hk (pow_le_pow_of_le_one hq0 hq1.le (by omega)) (by positivity)
      (le_trans (norm_nonneg _) (hM ⟨0, rfl⟩))
  · have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz; linarith
    have hw : z⁻¹ ∈ s := by
      simp only [hs, Metric.mem_ball, dist_zero_right, norm_inv]
      exact inv_strictAnti₀ ha hz
    have h := htaylor _ hw
    rw [hFf _ (inv_ne_zero hz0)] at h
    simp only [hf, inv_inv] at h
    rw [← h.tsum_eq]
    congr 1
    ext k
    rw [inv_pow, div_eq_mul_inv]

end PWExtremals

namespace PWExtremals.PhaseMapAux

open MeasureTheory Complex Set Filter Topology

open Classical in
/-- The patched phase map, `phaseMap` on `Ω_p` and `ρ'` elsewhere, is a phase map on `Ω_p`. -/
theorem isPhaseMap_piecewise {p : ℝ} {W Υ ρ' : ℂ → ℂ} (h : PeriodicImage p Υ) :
    IsPhaseMap p W Υ (fun z ↦ if z ∈ phaseDomain p W then phaseMap p W Υ z else ρ' z)
      (phaseDomain p W) := by
  have h0 := isPhaseMap_phaseMap (W := W) h
  refine ⟨h0.subset, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [hz, ↓reduceIte]
    exact h0.mapsTo hz
  · simp only [hz, ↓reduceIte]
    exact h0.comp_eq z hz

open Classical in
/-- If `ρ'` has a Laplace representation and agrees with `phaseMap` on `{Re z > a, Im z > 0}`,
the patched phase map has the same Laplace representation. -/
theorem laplaceRepresentation_piecewise {p a : ℝ} {W Υ ρ' : ℂ → ℂ}
    (hagree : ∀ z : ℂ, 0 < z.im → a < z.re → ρ' z = phaseMap p W Υ z)
    (hL : LaplaceRepresentation p a ρ') :
    LaplaceRepresentation p a
      (fun z ↦ if z ∈ phaseDomain p W then phaseMap p W Υ z else ρ' z) := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := hL
  refine ⟨B, h1, h2, h3, h4, fun z hz ↦ ?_⟩
  by_cases hzΩ : z ∈ phaseDomain p W
  · simp only [hzΩ, ↓reduceIte]
    rw [← hagree z hzΩ.1 hz]
    exact h5 z hz
  · simp only [hzΩ, ↓reduceIte]
    exact h5 z hz

/-- The Laplace integral `z ↦ ∫₀^∞ e^{-zξ} B(ξ) dξ` of a kernel as in `LaplaceRepresentation`
is continuous on `{Re z > a}` (dominated convergence). -/
theorem continuousAt_laplace {a : ℝ} {B : ℂ → ℂ}
    (hd : DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi})
    (hb : ∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
      ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|))
    {x : ℂ} (hx : a < x.re) :
    ContinuousAt (fun z ↦ ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ) x := by
  set ε := (x.re - a) / 3 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  obtain ⟨C, hC⟩ := hb ε hε Real.pi Real.pi_pos (by linarith [Real.pi_pos])
  have hcont : Continuous fun ξ : ℝ ↦ B ξ :=
    hd.continuousOn.comp_continuous continuous_ofReal fun ξ ↦ by
      change |((ξ : ℂ)).im| < 2 * Real.pi
      simp [Real.pi_pos]
  have hball : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
  refine continuousAt_of_dominated (bound := fun ξ : ℝ ↦ C * Real.exp (-ε * ξ))
    (Eventually.of_forall fun z ↦ ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-z * ξ)).mul hcont).aestronglyMeasurable) ?_
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C)
    (ae_of_all _ fun ξ ↦ (by fun_prop : Continuous fun z : ℂ ↦
      Complex.exp (-z * ξ) * B ξ).continuousAt)
  filter_upwards [hball] with z hz
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξ0 : (0 : ℝ) ≤ ξ := le_of_lt hξ
  have hre : x.re - ε < z.re := by
    have h1 : |(z - x).re| ≤ ‖z - x‖ := abs_re_le_norm _
    have h2 : ‖z - x‖ < ε := by simpa [dist_eq_norm] using hz
    rw [sub_re] at h1
    linarith [neg_abs_le (z.re - x.re)]
  have hB := hC ξ (by simp [Real.pi_pos.le])
  simp only [ofReal_re, abs_of_nonneg hξ0] at hB
  rw [norm_mul, Complex.norm_exp]
  have h1 : (-z * ξ).re = -z.re * ξ := by simp
  rw [h1]
  calc Real.exp (-z.re * ξ) * ‖B ξ‖ ≤ Real.exp (-(x.re - ε) * ξ) * (C * Real.exp ((a + ε) * ξ)) :=
        mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hB (norm_nonneg _) (Real.exp_pos _).le
    _ = C * Real.exp (-ε * ξ) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        rw [hε_def]
        ring

end PWExtremals.PhaseMapAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The assembly step of (6.5)–(6.6) (guide, Q6(g)): if the remainder
`R = ϱ - z - 1/2 + 1/p - K` extends holomorphically to `{|z| > a}` with `R = o(|z|)` and the two
reflection symmetries, then `oddLaurent` gives `PhaseSplitting p a ρ`. This reduces
`PhaseSplittingStatement` to the extension and growth of `R` and the properties of `ω`. -/
theorem phaseSplitting_of_remainder {p a : ℝ} {ρ R : ℂ → ℂ} {ω : ℝ → ℝ} (ha : 0 < a)
    (hω : ContinuousOn ω (Ioi a)) (hωdef : ∀ t > a, ω t = (ρ (t * I)).re - (1 / 2 - 1 / p))
    (hdec : ∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t)))
    (hRd : DifferentiableOn ℂ R {z | a < ‖z‖}) (hRo : R =o[Bornology.cobounded ℂ] fun z ↦ z)
    (h1 : ∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z))
    (h2 : ∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z))
    (hρ : ∀ z : ℂ, 0 < z.im → a < z.re →
      ρ z = z + 1 / 2 - 1 / p + phaseCorrectionK a ω z + R z) :
    PhaseSplitting p a ρ := by
  obtain ⟨c, hc, hR⟩ := oddLaurent a R ha hRd hRo h1 h2
  refine ⟨ω, c, hω, hωdef, hdec, hc, fun z hz hza ↦ ?_⟩
  rw [hρ z hz hza, hR z (hza.trans_le (Complex.re_le_norm z))]

open Classical in
/-- Reduction of Lemma 6.5 to (6.5)–(6.6): `LaplaceRepresentationStatement` from
`PhaseSplittingStatement` and the point `a_p` (`TipPreimageStatement`), by
`laplaceFromSplitting` and patching (guide, Q8). The planned theorem `laplaceRepresentation`
follows once `phaseSplitting` is proved. -/
theorem laplaceRepresentation_of_splitting {p : ℝ} (hSplit : PhaseSplittingStatement p)
    (hT : TipPreimageStatement p) : LaplaceRepresentationStatement p := by
  intro hp φ W Υ hφ hev hW hcorr hconf hax hΥ hImg
  obtain ⟨a, ha, htip⟩ := hT hp φ W hφ hev hW hconf
  have hsplit := hSplit hp φ W Υ (phaseMap p W Υ) a hφ hev hW hcorr hconf hax hΥ hImg
    (isPhaseMap_phaseMap hImg) ha htip
  obtain ⟨ρ', hagree, hL⟩ := laplaceFromSplitting p a (phaseMap p W Υ) ha.le hsplit
  exact ⟨a, ha, _, PhaseMapAux.isPhaseMap_piecewise hImg,
    PhaseMapAux.laplaceRepresentation_piecewise hagree hL⟩

open Classical in
/-- Reduction of the resonant case of Lemma 6.5: when `2/p ∈ ℕ`, `Re ϱ_p(it) = 1/2 - 1/p` on
the axis `t > a_p` (`PhaseAxisResonantStatement`, inside `Ω_p` by Lemma 6.3), so `ω ≡ 0`,
`K ≡ 0` and the kernel is the entire function `oddBorel c`. The planned theorem
`laplaceRepresentationResonant` follows once `phaseSplitting` is proved. -/
theorem laplaceRepresentationResonant_of_splitting {p : ℝ} (hSplit : PhaseSplittingStatement p)
    (hT : TipPreimageStatement p) (hQ : PhaseDomainQuadrantStatement p)
    (hR : PhaseAxisResonantStatement p) : LaplaceRepresentationResonantStatement p := by
  intro hp hN φ W Υ hφ hev hW hcorr hconf hax hΥ hImg
  obtain ⟨a, ha, htip⟩ := hT hp φ W hφ hev hW hconf
  have hρ₀ := isPhaseMap_phaseMap (W := W) hImg
  obtain ⟨ω, c, -, hωdef, -, hsum, hρ⟩ := hSplit hp φ W Υ (phaseMap p W Υ) a hφ hev hW hcorr
    hconf hax hΥ hImg hρ₀ ha htip
  have hquad := hQ hp φ W a hφ hev hW hconf hax ha htip
  have hω0 : ∀ t > a, ω t = 0 := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have hmem : (t : ℂ) * I ∈ phaseDomain p W :=
      hquad ⟨by simp, by simpa using ht0, by simpa [abs_of_pos ht0] using ht.le⟩
    rw [hωdef t ht, hR hp hN W Υ (phaseMap p W Υ) hax hΥ hρ₀ t ht0 hmem, sub_self]
  have hK : ∀ z, phaseCorrectionK a ω z = 0 := by
    intro z
    rw [phaseCorrectionK, setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℂ))
      (fun t ht ↦ by simp [hω0 t ht]), integral_zero, mul_zero]
  obtain ⟨hdR, hevR, hbR, hlapR⟩ := oddBorelStatement a c ha.le hsum
  refine ⟨a, ha, fun z ↦ if z ∈ phaseDomain p W then phaseMap p W Υ z else
    z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * oddBorel c ξ,
    PhaseMapAux.isPhaseMap_piecewise hImg, oddBorel c, hdR, hevR, PhaseMapAux.oddBorel_conj c,
    hbR, fun z hz ↦ ?_⟩
  by_cases hzΩ : z ∈ phaseDomain p W
  · simp only [hzΩ, ↓reduceIte]
    rw [hρ z hzΩ.1 hz, hK, add_zero, hlapR z hz]
  · simp only [hzΩ, ↓reduceIte]

open Classical in
/-- Reduction of the package of §§7–9: `PhaseContinuationStatement` from (6.5)–(6.6), the point
`a_p`, Lemma 6.3 and the real boundary values of `ϱ_p` (`PhaseRealBoundaryStatement`). The
interpolation `ϱ_p(τ_n) = n` follows from the continuity of the Laplace form at `τ_n > a_p`
and the boundary value `n` of `ϱ_p` there. The planned theorem `phaseContinuation` follows once
`phaseSplitting` is proved. -/
theorem phaseContinuation_of_splitting {p : ℝ} (hSplit : PhaseSplittingStatement p)
    (hT : TipPreimageStatement p) (hQ : PhaseDomainQuadrantStatement p)
    (hB : PhaseRealBoundaryStatement p) : PhaseContinuationStatement p := by
  intro hp φ W Υ τ hφ hev hτ hW hcorr hconf hax hΥ hImg
  obtain ⟨a, ha, htip⟩ := hT hp φ W hφ hev hW hconf
  have hρ₀ := isPhaseMap_phaseMap (W := W) hImg
  have hsplit := hSplit hp φ W Υ (phaseMap p W Υ) a hφ hev hW hcorr hconf hax hΥ hImg hρ₀ ha
    htip
  obtain ⟨ρ', hagree, hL⟩ := laplaceFromSplitting p a (phaseMap p W Υ) ha.le hsplit
  have hLρ := PhaseMapAux.laplaceRepresentation_piecewise hagree hL
  refine ⟨a, ha, _, PhaseMapAux.isPhaseMap_piecewise hImg,
    fun z hz ↦ hQ hp φ W a hφ hev hW hconf hax ha htip ⟨hz.1, hz.2.1, hz.2.2.le⟩, hLρ,
    hLρ.phaseRealOnRay, ?_⟩
  have htend := hτ.tendsto_atTop hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero)
  obtain ⟨B, hBd, -, -, hBb, hρ'⟩ := hL
  filter_upwards [htend.eventually_gt_atTop a, eventually_ge_atTop 1] with n hn hn1
  have hnΩ : (τ n : ℂ) ∉ phaseDomain p W := fun h ↦ by
    have h1 : 0 < ((τ n : ℝ) : ℂ).im := h.1
    simp at h1
  simp only [hnΩ, ↓reduceIte]
  obtain ⟨r, hr, hrn⟩ := hB hp φ W Υ (phaseMap p W Υ) a τ hφ hev hτ hW hcorr hconf hax hΥ hImg
    hρ₀ ha htip (τ n) hn
  have hra : {z : ℂ | a < z.re} ∈ 𝓝 (τ n : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hn)
  have h1 : Tendsto ρ' (𝓝[upperHalfPlane] (τ n : ℂ)) (𝓝 (r : ℂ)) := by
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hra] with z hz hz'
    exact (hagree z hz hz').symm
  have hcont : ContinuousAt ρ' (τ n : ℂ) := by
    have h2 : (fun z ↦ z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ)
        =ᶠ[𝓝 (τ n : ℂ)] ρ' := by
      filter_upwards [hra] with z hz using (hρ' z hz).symm
    refine ContinuousAt.congr ?_ h2
    exact ((continuousAt_id.add continuousAt_const).sub continuousAt_const).add
      (PhaseMapAux.continuousAt_laplace hBd hBb (by simpa using hn))
  have := nhdsWithin_upperHalfPlane_neBot (τ n)
  rw [tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) h1, hrn n hn1 rfl,
    ofReal_natCast]

end PWExtremals

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- `PhaseMapHolomorphicStatement`, unconditionally (`Im H_p > 0` is `periodicHImPos`). -/
theorem phaseMapHolomorphic (p : ℝ) : PhaseMapHolomorphicStatement p :=
  phaseMapHolomorphic_of (periodicHImPos p)

/-- Lemma 6.4 (`PhaseDistortionStatement`), unconditionally (P14 is `upsilonMonotone`, P15 is
`upsilonAsymptotic`). -/
theorem phaseDistortion (p : ℝ) : PhaseDistortionStatement p :=
  phaseDistortion_of (upsilonMonotone p) (upsilonAsymptotic p)

/-- `PhaseAxisResonantStatement`, unconditionally (P12–P14 of `PeriodicMap`). -/
theorem phaseAxisResonant (p : ℝ) : PhaseAxisResonantStatement p :=
  phaseAxisResonant_of (upsilonQuasiPeriodic p) (upsilonImAxis p) (upsilonImHalfLine p)
    (upsilonMonotone p)

end PWExtremals
