/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseQuadrantAsymptotic
public import PWExtremals.Proofs.ContourKernelLocal
public import PWExtremals.Proofs.Positivity

/-!
# The contour kernel `J_p` of §8

Proof of `ContourKernelStatement` (`Positivity`; a gap of §8 of the source): for `p > 2` the
continued phase map `ϱ_p` gives a kernel
`J_p = α_p z^{-2/p} ϱ_p'^{-1/p} e^{iπϱ_p} = φ_p e^{iπϱ_p} / sin(πϱ_p)` which is continuous on the
closed first quadrant minus `0`, holomorphic inside, satisfies `Im J_p = φ_p` on `(0, ∞)` and
`|J_p(z)| ≤ C |z|^{-2/p} e^{-π Im z}`.

* **Continuation.** For `p ≥ 3/2` the quadrant `{Re z ≥ 0, Im z > 0}` lies in `Ω_p`, and `ϱ_p` has
  a real boundary value at every `x > 0` (`exists_tendsto_phase_real`: the argument of
  `PhaseRealBoundary`, now also on `(0, a_p]`). The Schwarz reflection principle continues `ϱ_p`
  across `(0, ∞)` (`exists_schwarz_extension`), and `ϱ_p' > 0` there
  (`ContourKernelAux.deriv_pos_of_im_pos`), also at the zeros `τ_n`.
* **Regularity.** On `Ω_p`, `ϱ_p' = (𝓜_p / (p ℓ_p)) H_p(ϱ_p) / G_p` is a quotient of two points
  of `ℍ`, so it avoids `(-∞, 0]`; hence `J_p` is holomorphic near every point of the closed
  quadrant except `0`.
* **`Im J_p = φ_p`.** `J_p sin(πϱ_p) = φ_p e^{iπϱ_p}` on `Ω_p` (the amplitude identity) extends
  to `(0, ∞)` by continuity, where `ϱ_p` is real and `ϱ_p' > 0`.
* **The bound.** At `∞`: `PhaseQuadrantAsymptoticStatement`. At `0`:
  `|J_p| ≤ |φ_p| / |sin(πϱ_p)|` and `|sin(πϱ_p(z))| ≥ c |z|^{2/p}`
  (`ContourKernelAux.exists_le_norm_sin_rpow`, with `e^{Re Υ_p(ϱ_p(z))} = e^{Re Ψ_p(z)} ≍ |z|`);
  this is where `p > 2` is used. In between: compactness. On `(0, ∞)`: continuity.

## Main results

* `contourKernel`: `ContourKernelStatement p` from the literature inputs of §§2–6, the Schwarz
  reflection principle and `PhaseQuadrantAsymptoticStatement p`.
* `contourKernel_of_inputs`: the same without the last hypothesis, which is proved
  (`phaseQuadrantAsymptotic_of_inputs`).
-/

@[expose] public noncomputable section

namespace PWExtremals.ContourKernelAux

open MeasureTheory Complex Set Filter Topology

/-! ### Real boundary values of the phase map on the whole positive axis -/

/-- For `p ≥ 1`, if the quadrant `{Re z ≥ 0, Im z > 0}` lies in `Ω_p` (true for `p ≥ 3/2`), the
phase map has a real boundary value at every `x > 0`: the argument of
`phaseRealBoundary_of_sectionThree`, where for `p ≥ 1` the first arc needs no restriction to
`x > a_p`, and any `a < τ_1` serves in Lemma 6.3. -/
theorem exists_tendsto_phase_real {p : ℝ} (hp1 : 1 ≤ p) {φ W Υ ρ : ℂ → ℂ} {τ : ℕ → ℝ}
    (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z) (hτ : ZeroEnumeration φ τ)
    (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W)
    (hΥ : IsPeriodicPrimitive p Υ) (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W))
    (hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W)
    (D : MainAssemblyAux.SectionThree p φ W) {x : ℝ} (hx0 : 0 < x) :
    ∃ r : ℝ, Tendsto ρ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)) := by
  have hp : 0 < p := by linarith
  have hσ : ZeroEnumeration (fun z ↦ φ (-z)) τ := by
    have h : (fun z ↦ φ (-z)) = φ := funext hev
    rw [h]
    exact hτ
  have hcurve := D.curve τ τ hτ hσ
  have hpos := D.positive τ hτ
  have hrel := D.relation
  have hτ1 : 0 < τ 1 := by
    have h := hτ.strictMono Nat.zero_lt_one
    rwa [hτ.zero_eq] at h
  have hQa : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ τ 1 / 2 ≤ ‖z‖} ⊆ phaseDomain p W :=
    fun z hz ↦ hQ ⟨hz.1, hz.2.1⟩
  have hevΩ : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ phaseDomain p W := by
    have hN : {z : ℂ | 0 < z.re} ∈ 𝓝 (x : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hx0)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hN] with z hz hz'
    exact hQ ⟨le_of_lt hz', hz⟩
  by_cases hφx : φ x = 0
  · obtain ⟨n, hn, hτn⟩ := hτ.surj x hx0 hφx
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨((k + 1 : ℕ) : ℝ), ?_⟩
    rw [← hτn]
    refine PhaseRealBoundaryAux.tendsto_phase_zero hp hφ hτ hW hconf hΥ hρ (half_pos hτ1) hQa
      hrel hpos hcurve k (D.zeroArg (τ (k + 1)) (hτ.isZero _ hn)).1 ?_
    have h := hτ.strictMono.monotone (show 1 ≤ k + 1 by omega)
    linarith
  · have hτtop := ZeroEnumeration.tendsto_atTop hφ.1.1.1.1
      (by rw [hφ.1.2]; exact one_ne_zero) hτ
    obtain ⟨m, hm⟩ := hτ.exists_mem_Ioo hτtop hx0 hφx
    have hdata := PhaseRealBoundaryAux.arc_data hτ hrel hpos hcurve hm
    have hθ : boundaryArg p φ x ∈ periodicArcRange p := by
      refine ⟨?_, hdata.1.2⟩
      have h1 := hdata.1.1
      have hmin : min 1 p = 1 := min_eq_left hp1
      have h0 : Real.pi / 2 * (1 - min 1 p) ≤ arcStart p m := by
        unfold arcStart
        split_ifs <;> simp [hmin]
      linarith
    obtain ⟨t, -, -, hρt⟩ := PhaseRealBoundaryAux.tendsto_phase_of_arc hp hΥ hρ (m : ℤ) hθ hevΩ
      hdata.2
    exact ⟨t, hρt⟩

/-! ### Schwarz reflection across the positive real axis -/

/-- A function holomorphic on the open first quadrant with a real boundary value (from `ℍ`) at
every `x > 0` extends to a function holomorphic on the right half-plane, real on `(0, ∞)`. -/
theorem exists_schwarz_extension (hS : SchwarzReflectionInput) {ρ₀ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ ρ₀ {z : ℂ | 0 < z.re ∧ 0 < z.im})
    (hreal : ∀ x : ℝ, 0 < x → ∃ r : ℝ, Tendsto ρ₀ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ))) :
    ∃ ρ₁ : ℂ → ℂ, DifferentiableOn ℂ ρ₁ {z : ℂ | 0 < z.re} ∧
      (∀ z : ℂ, 0 < z.re → 0 < z.im → ρ₁ z = ρ₀ z) ∧
      ∀ x : ℝ, 0 < x → (ρ₁ x).im = 0 := by
  set Q : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hQo : IsOpen Q :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  set f := extendFrom Q ρ₀
  have hf1 : ∀ z ∈ Q, f z = ρ₀ z := fun z hz ↦
    extendFrom_eq (subset_closure hz)
      ((hd.continuousOn.continuousAt (hQo.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  have hcl : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ closure Q := by
    intro x hx
    refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ (x : ℂ) + ε * I) (b := 𝓝[>] 0) ?_ ?_
    · have h : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * I) (𝓝 0) (𝓝 ((x : ℂ) + (0 : ℝ) * I)) :=
        (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      exact ⟨by simpa using hx, by simpa using hε'⟩
  have hlimQ : ∀ x : ℝ, 0 < x → ∃ r : ℝ, Tendsto ρ₀ (𝓝[Q] (x : ℂ)) (𝓝 (r : ℂ)) := by
    intro x hx
    obtain ⟨r, hr⟩ := hreal x hx
    exact ⟨r, hr.mono_left (nhdsWithin_mono _ fun z hz ↦ hz.2)⟩
  have hfval : ∀ x : ℝ, 0 < x → ∃ r : ℝ, f x = r := by
    intro x hx
    obtain ⟨r, hr⟩ := hlimQ x hx
    exact ⟨r, extendFrom_eq (hcl x hx) hr⟩
  have hrealpt : ∀ z ∈ U, z.im = 0 → ∃ x : ℝ, z = x ∧ 0 < x := by
    intro z hz hz0
    exact ⟨z.re, Complex.ext (by simp) (by simp [hz0]), hz⟩
  have hfc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}) := by
    refine continuousOn_extendFrom (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
      · exact subset_closure ⟨hz.1, h⟩
      · obtain ⟨x, rfl, hx⟩ := hrealpt z hz.1 h.symm
        exact hcl x hx
    · rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
      · exact ⟨ρ₀ z, (hd.continuousOn.continuousAt
          (hQo.mem_nhds ⟨hz.1, h⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩
      · obtain ⟨x, rfl, hx⟩ := hrealpt z hz.1 h.symm
        obtain ⟨r, hr⟩ := hlimQ x hx
        exact ⟨r, hr⟩
  have hfd : DifferentiableOn ℂ f (U ∩ upperHalfPlane) :=
    (hd.congr fun z hz ↦ hf1 z hz).mono fun z hz ↦ ⟨hz.1, hz.2⟩
  have hfr : ∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0 := by
    intro x hx
    obtain ⟨r, hr⟩ := hfval x (by simpa [hU] using hx)
    rw [hr]
    simp
  have hR := hS U f hUo (fun z hz ↦ by simpa [hU] using hz) hfd hfc hfr
  refine ⟨_, hR, fun z h1 h2 ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [h2.le, ↓reduceIte]
    exact hf1 z ⟨h1, h2⟩
  · obtain ⟨r, hr⟩ := hfval x hx
    have h0 : (0 : ℝ) ≤ ((x : ℂ)).im := by simp
    simp only [h0, ↓reduceIte, hr]
    simp

/-! ### The continued phase map -/

/-- **The continued phase map** for `p ≥ 3/2`: a phase map on `Ω_p` which is holomorphic on
`Ω_p ∪ {Re z > 0}`, real on `(0, ∞)`, with positive derivative there. -/
theorem exists_continued_phase (hS : SchwarzReflectionInput) {p : ℝ} (hp : 3 / 2 ≤ p)
    {φ W Υ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z)
    (hτ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W)
    (hax : ImagAxisPhaseStatement p W) (hΥ : IsPeriodicPrimitive p Υ)
    (hImg : PeriodicImage p Υ) (D : MainAssemblyAux.SectionThree p φ W) :
    ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      (∀ z ∈ phaseDomain p W ∪ {z : ℂ | 0 < z.re}, DifferentiableAt ℂ ρ z) ∧
      ∀ x : ℝ, 0 < x → (ρ x).im = 0 ∧ ∃ d : ℝ, 0 < d ∧ deriv ρ x = d := by
  have hp0 : 0 < p := by linarith
  have hρ₀ : IsPhaseMap p W Υ (phaseMap p W Υ) (phaseDomain p W) := isPhaseMap_phaseMap hImg
  obtain ⟨hΩ, hρ₀d⟩ := phaseMapHolomorphic p hp0 φ W Υ _ hW hΥ hImg hρ₀
  have hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W :=
    phaseDomainThreeHalves p hp φ W hφ hev hW hconf hax
  have hreal : ∀ x : ℝ, 0 < x →
      ∃ r : ℝ, Tendsto (phaseMap p W Υ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)) :=
    fun x hx ↦ exists_tendsto_phase_real (by linarith) hφ hev hτ hW hconf hΥ hρ₀ hQ D hx
  obtain ⟨ρ₁, hρ₁d, hρ₁Q, hρ₁R⟩ := exists_schwarz_extension hS
    (hρ₀d.mono fun z hz ↦ hQ ⟨le_of_lt hz.1, hz.2⟩) hreal
  have hUo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  set ρ : ℂ → ℂ := fun z ↦ if 0 < z.im then phaseMap p W Υ z else ρ₁ z with hρdef
  have hρH : ∀ z : ℂ, 0 < z.im → ρ z = phaseMap p W Υ z := fun z hz ↦ by
    simp only [hρdef, hz, ↓reduceIte]
  have hρU : ∀ z : ℂ, 0 < z.re → ρ z = ρ₁ z := fun z hz ↦ by
    by_cases h : 0 < z.im
    · simp only [hρdef, h, ↓reduceIte]
      exact (hρ₁Q z hz h).symm
    · simp only [hρdef, h, ↓reduceIte]
  have hevU : ∀ z : ℂ, 0 < z.re → ρ =ᶠ[𝓝 z] ρ₁ := fun z hz ↦
    Filter.eventually_of_mem (hUo.mem_nhds hz) fun w hw ↦ hρU w hw
  refine ⟨ρ, ⟨hρ₀.subset, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hρH z (hρ₀.subset hz)]
    exact hρ₀.mapsTo hz
  · rw [hρH z (hρ₀.subset hz)]
    exact hρ₀.comp_eq z hz
  · rcases hz with hz | hz
    · have hev' : ρ =ᶠ[𝓝 z] phaseMap p W Υ :=
        Filter.eventually_of_mem (isOpen_upperHalfPlane.mem_nhds (hρ₀.subset hz))
          fun w hw ↦ hρH w hw
      exact ((hρ₀d z hz).differentiableAt (hΩ.mem_nhds hz)).congr_of_eventuallyEq hev'
    · exact ((hρ₁d z hz).differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq (hevU z hz)
  · have hxU : (0 : ℝ) < ((x : ℂ)).re := by simpa using hx
    refine ⟨by rw [hρU _ hxU]; exact hρ₁R x hx, ?_⟩
    rw [(hevU _ hxU).deriv_eq]
    refine deriv_pos_of_im_pos ((hρ₁d.analyticAt (hUo.mem_nhds hxU))) (hρ₁R x hx) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hUo.mem_nhds hxU)] with z hz hz'
    rw [hρ₁Q z hz' hz]
    exact hρ₀.mapsTo (hQ ⟨le_of_lt hz', hz⟩)

/-! ### The kernel `J_p`: regularity -/

/-- `α_p > 0`. -/
theorem alphaP_pos {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : IsExtremal p φ) : 0 < alphaP p :=
  Real.rpow_pos_of_pos (div_pos (hφ.extremalValue_pos hp) (mul_pos hp (ellP_pos hp))) _

/-- On `Ω_p` the derivative of the phase map avoids `(-∞, 0]`: by the chain rule
`ϱ' G_p = (𝓜_p / (p ℓ_p)) H_p(ϱ)`, and `G_p(z)`, `H_p(ϱ(z))` lie in `ℍ`. -/
theorem deriv_phase_mem_slitPlane {p : ℝ} (hp : 0 < p) {φ W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W) (hΥ : IsPeriodicPrimitive p Υ)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hΩ : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω)
    (hρd : DifferentiableAt ℂ ρ z) : deriv ρ z ∈ slitPlane := by
  have hzH := hρ.subset hz
  have hwH := hρ.mapsTo hz
  have hG := im_cauchyG_pos hp hφ hzH
  have hH := periodicHImPos p hp _ hwH
  have hG0 : cauchyG p φ z ≠ 0 := fun h ↦ by
    rw [h, zero_im] at hG
    exact lt_irrefl _ hG
  have hH0 : periodicH p (ρ z) ≠ 0 := fun h ↦ by
    rw [h, zero_im] at hH
    exact lt_irrefl _ hH
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hℓ0 : (ellP p : ℂ) ≠ 0 := by exact_mod_cast (ellP_pos hp).ne'
  have hcomp : HasDerivAt (Υ ∘ ρ) (p * ellP p / periodicH p (ρ z) * deriv ρ z) z :=
    (hΥ.hasDerivAt (ρ z) hwH).comp z hρd.hasDerivAt
  have hshift : HasDerivAt (shiftedMap p W) (extremalValue p / cauchyG p φ z) z :=
    (hW.hasDerivAt z hzH).sub_const _
  have heq : Υ ∘ ρ =ᶠ[𝓝 z] shiftedMap p W := by
    filter_upwards [hΩ.mem_nhds hz] with ζ hζ using hρ.comp_eq ζ hζ
  have hder := (hcomp.congr_of_eventuallyEq heq.symm).unique hshift
  have key : deriv ρ z * cauchyG p φ z =
      ((extremalValue p / (p * ellP p) : ℝ) : ℂ) * periodicH p (ρ z) := by
    push_cast
    field_simp at hder ⊢
    linear_combination hder
  have hc : 0 < extremalValue p / (p * ellP p) :=
    div_pos (hφ.extremalValue_pos hp) (mul_pos hp (ellP_pos hp))
  rw [mem_slitPlane_iff]
  by_cases him : (deriv ρ z).im = 0
  · left
    have h1 := congrArg Complex.im key
    rw [mul_im, him, zero_mul, add_zero, Complex.im_ofReal_mul] at h1
    have h2 : 0 < (deriv ρ z).re * (cauchyG p φ z).im := by
      rw [h1]
      exact mul_pos hc hH
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [mul_nonneg (neg_nonneg.2 hcon) hG.le]
  · exact Or.inr him

/-- `J_p = jFun p ρ` is holomorphic near every point `z ∉ (-∞, 0]` where `ρ` is analytic with
`ρ'(z) ∉ (-∞, 0]`. -/
theorem differentiableAt_jFun {p : ℝ} {ρ : ℂ → ℂ} {z : ℂ} (hρ : AnalyticAt ℂ ρ z)
    (hz : z ∈ slitPlane) (hd : deriv ρ z ∈ slitPlane) : DifferentiableAt ℂ (jFun p ρ) z := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ (-(2 / p : ℂ))) z :=
    differentiableAt_id.cpow (differentiableAt_const _) hz
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ deriv ρ z ^ (-(1 / p : ℂ))) z :=
    hρ.deriv.differentiableAt.cpow (differentiableAt_const _) hd
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (Real.pi * I * ρ z)) z :=
    (hρ.differentiableAt.const_mul _).cexp
  exact (((differentiableAt_const (alphaP p : ℂ)).fun_mul h1).fun_mul h2).fun_mul h3

/-- `|J_p(z)| = α_p |z|^{-2/p} |ϱ'(z)|^{-1/p} e^{-π Im ϱ(z)}`. -/
theorem norm_jFun {p : ℝ} (hα : 0 ≤ alphaP p) (ρ : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hd : deriv ρ z ≠ 0) :
    ‖jFun p ρ z‖ = alphaP p * ‖z‖ ^ (-(2 / p)) * ‖deriv ρ z‖ ^ (-(1 / p)) *
      Real.exp (-(Real.pi * (ρ z).im)) := by
  have e1 : (-(2 / p : ℂ)) = ((-(2 / p) : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (-(1 / p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by
    push_cast
    ring
  have e3 : ((Real.pi : ℂ) * I * ρ z).re = -(Real.pi * (ρ z).im) := by simp
  unfold jFun
  rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hα, e1, e2,
    Complex.norm_cpow_of_ne_zero hz, Complex.norm_cpow_of_ne_zero hd, Complex.norm_exp, e3]
  simp only [ofReal_re, ofReal_im, mul_zero, Real.exp_zero, div_one]

/-- `J_p sin(πϱ_p) = φ_p e^{iπϱ_p}` on `Ω` (the amplitude identity). -/
theorem jFun_mul_sin {p : ℝ} {φ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hA : AmplitudeIdentityStatement p φ ρ Ω) {z : ℂ} (hz : z ∈ Ω) :
    jFun p ρ z * Complex.sin (Real.pi * ρ z) = φ z * Complex.exp (Real.pi * I * ρ z) := by
  rw [hA z hz, jFun]
  ring

/-! ### The kernel `J_p`: the three bounds -/

/-- **The bound at `0`.** For `p ≥ 2` there are `c, r₀ > 0` with
`|sin(πϱ_p(z))| ≥ c |z|^{2/p}` for `z ∈ Ω_p`, `|z| ≤ r₀`: with `w = ϱ_p(z)`,
`e^{Re Υ_p(w)} = e^{Re Ψ_p(z)} ≍ |z|` (normalization of `W_p` at `0`) and
`c₀ e^{2 Re Υ_p(w)} ≤ |sin(π w)|^p` (`exists_le_norm_sin_rpow`). -/
theorem exists_le_norm_sin_phase {p : ℝ} (hp : 2 ≤ p) {φ W Υ ρ : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W) (hΥ : IsPeriodicPrimitive p Υ)
    (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W)) :
    ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ z ∈ phaseDomain p W, ‖z‖ ≤ r₀ →
      c * ‖z‖ ^ (2 / p) ≤ ‖Complex.sin (Real.pi * ρ z)‖ := by
  have hp0 : 0 < p := by linarith
  have hM : 0 < extremalValue p := hφ.extremalValue_pos hp0
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ, hδ'⟩ := (Metric.tendsto_nhdsWithin_nhds.1 hW.tendsto_sub_log) 1 one_pos
  obtain ⟨c₀, hc₀, hc₀b⟩ := exists_le_norm_sin_rpow hp hΥ
    (Real.pi * Real.exp 1 / extremalValue p * (δ / 2))
  have hk : 0 < Real.pi / (Real.exp 1 * extremalValue p) := by positivity
  have hc₁ : 0 < c₀ * (Real.pi / (Real.exp 1 * extremalValue p)) ^ 2 :=
    mul_pos hc₀ (pow_pos hk 2)
  refine ⟨(c₀ * (Real.pi / (Real.exp 1 * extremalValue p)) ^ 2) ^ (1 / p), δ / 2,
    Real.rpow_pos_of_pos hc₁ _, half_pos hδ, fun z hz hzr ↦ ?_⟩
  have hzH : z ∈ upperHalfPlane := hρ.subset hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h ↦ by
    have h1 : (0 : ℝ) < z.im := hzH
    rw [h, zero_im] at h1
    exact lt_irrefl _ h1
  have h1 := hδ' hzH (by rw [dist_zero_right]; linarith)
  rw [dist_zero_right] at h1
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1))
  rw [sub_re, Complex.log_re] at h2
  have hΥw : (Υ (ρ z)).re = (W z).re - Real.log (extremalValue p / Real.pi) := by
    rw [hρ.comp_eq z hz]
    simp [shiftedMap]
  have hexpW1 : Real.exp (W z).re ≤ ‖z‖ * Real.exp 1 := by
    calc Real.exp (W z).re ≤ Real.exp (Real.log ‖z‖ + 1) :=
          Real.exp_le_exp.2 (by linarith [h2.2])
      _ = ‖z‖ * Real.exp 1 := by rw [Real.exp_add, Real.exp_log hz0]
  have hexpW2 : ‖z‖ / Real.exp 1 ≤ Real.exp (W z).re := by
    calc ‖z‖ / Real.exp 1 = Real.exp (Real.log ‖z‖ - 1) := by
          rw [Real.exp_sub, Real.exp_log hz0]
      _ ≤ Real.exp (W z).re := Real.exp_le_exp.2 (by linarith [h2.1])
  have hE : Real.exp (Υ (ρ z)).re = Real.exp (W z).re * Real.pi / extremalValue p := by
    rw [hΥw, Real.exp_sub, Real.exp_log (div_pos hM hπ)]
    field_simp
  have hEle : Real.exp (Υ (ρ z)).re ≤ Real.pi * Real.exp 1 / extremalValue p * (δ / 2) := by
    rw [hE]
    have h3 : Real.exp (W z).re ≤ δ / 2 * Real.exp 1 :=
      hexpW1.trans (mul_le_mul_of_nonneg_right hzr (Real.exp_pos _).le)
    calc Real.exp (W z).re * Real.pi / extremalValue p
        ≤ δ / 2 * Real.exp 1 * Real.pi / extremalValue p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hπ.le) hM.le
      _ = Real.pi * Real.exp 1 / extremalValue p * (δ / 2) := by ring
  have hEge : Real.pi / (Real.exp 1 * extremalValue p) * ‖z‖ ≤ Real.exp (Υ (ρ z)).re := by
    rw [hE]
    calc Real.pi / (Real.exp 1 * extremalValue p) * ‖z‖
        = ‖z‖ / Real.exp 1 * Real.pi / extremalValue p := by
          field_simp
      _ ≤ Real.exp (W z).re * Real.pi / extremalValue p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexpW2 hπ.le) hM.le
  have hmain := hc₀b (ρ z) (hρ.mapsTo hz) hEle
  have hsq : (Real.pi / (Real.exp 1 * extremalValue p) * ‖z‖) ^ 2 ≤
      Real.exp (Υ (ρ z)).re ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hk.le hz0.le) hEge 2
  have hS : c₀ * (Real.pi / (Real.exp 1 * extremalValue p)) ^ 2 * ‖z‖ ^ 2 ≤
      ‖Complex.sin (Real.pi * ρ z)‖ ^ p := by
    calc c₀ * (Real.pi / (Real.exp 1 * extremalValue p)) ^ 2 * ‖z‖ ^ 2
        = c₀ * (Real.pi / (Real.exp 1 * extremalValue p) * ‖z‖) ^ 2 := by ring
      _ ≤ c₀ * Real.exp (Υ (ρ z)).re ^ 2 := mul_le_mul_of_nonneg_left hsq hc₀.le
      _ ≤ ‖Complex.sin (Real.pi * ρ z)‖ ^ p := hmain
  have hroot := Real.rpow_le_rpow (mul_nonneg hc₁.le (sq_nonneg _)) hS
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow hc₁.le (sq_nonneg _), ← Real.rpow_natCast ‖z‖ 2,
    ← Real.rpow_mul (norm_nonneg _)] at hroot
  have e : ((2 : ℕ) : ℝ) * (1 / p) = 2 / p := by
    push_cast
    ring
  rwa [e] at hroot

/-- **The bound at `∞`** from the uniform asymptotics of the phase map: where
`|ϱ(z) - (z + 1/2 - 1/p)| ≤ 1/2` and `|ϱ'(z) - 1| ≤ 1/2`,
`|J_p(z)| ≤ 2 α_p e^{π/2} |z|^{-2/p} e^{-π Im z}`. -/
theorem norm_jFun_le_of_asymptotic {p : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ alphaP p) {ρ : ℂ → ℂ}
    {z : ℂ} (hz : z ≠ 0) (h1 : ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ 1 / 2)
    (h2 : ‖deriv ρ z - 1‖ ≤ 1 / 2) :
    ‖jFun p ρ z‖ ≤ alphaP p * 2 * Real.exp (Real.pi / 2) *
      (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by
  have hp0 : 0 < p := by linarith
  have hd : 1 / 2 ≤ ‖deriv ρ z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (1 - deriv ρ z)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h
    linarith
  have hd0 : deriv ρ z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hpow : ‖deriv ρ z‖ ^ (-(1 / p)) ≤ 2 := by
    rw [Real.rpow_neg (norm_nonneg _)]
    have h3 : (1 / 2 : ℝ) ≤ ‖deriv ρ z‖ ^ (1 / p) := by
      calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2) ^ (1 / p) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              ((div_le_one hp0).2 hp)
        _ ≤ ‖deriv ρ z‖ ^ (1 / p) := Real.rpow_le_rpow (by norm_num) hd (by positivity)
    calc (‖deriv ρ z‖ ^ (1 / p))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
      _ = 2 := by norm_num
  have him := PhaseQuadrantAsymptoticAux.im_phase_ge (ρ z) z p
  have hexp : Real.exp (-(Real.pi * (ρ z).im)) ≤
      Real.exp (Real.pi / 2) * Real.exp (-(Real.pi * z.im)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [Real.pi_pos]
  have hz' : 0 ≤ ‖z‖ ^ (-(2 / p)) := Real.rpow_nonneg (norm_nonneg _) _
  rw [norm_jFun hα ρ hz hd0]
  calc alphaP p * ‖z‖ ^ (-(2 / p)) * ‖deriv ρ z‖ ^ (-(1 / p)) *
        Real.exp (-(Real.pi * (ρ z).im))
      ≤ alphaP p * ‖z‖ ^ (-(2 / p)) * 2 *
        (Real.exp (Real.pi / 2) * Real.exp (-(Real.pi * z.im))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hα hz')) hexp
          (Real.exp_pos _).le (mul_nonneg (mul_nonneg hα hz') zero_le_two)
    _ = alphaP p * 2 * Real.exp (Real.pi / 2) *
        (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by ring

/-- **The bound in between**: a function continuous on the closed quadrant minus `0` is
bounded by a multiple of `|z|^{-2/p} e^{-π Im z}` on `{r₀ ≤ |z| ≤ R}`. -/
theorem exists_bound_middle {J : ℂ → ℂ} (hJ : ContinuousOn J (closedQuadrant \ {0})) {p : ℝ}
    (hp : 0 < p) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedQuadrant, r₀ ≤ ‖z‖ → ‖z‖ ≤ R →
      ‖J z‖ ≤ M * (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by
  set K : Set ℂ := (closedQuadrant ∩ {z : ℂ | r₀ ≤ ‖z‖}) ∩ Metric.closedBall 0 R
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) R).inter_left (IsClosed.inter ?_ ?_)
    · exact (isClosed_le continuous_const continuous_re).inter
        (isClosed_le continuous_const continuous_im)
    · exact isClosed_le continuous_const continuous_norm
  have hsub : K ⊆ closedQuadrant \ {0} := fun z hz ↦
    ⟨hz.1.1, fun h0 ↦ by
      have h1 : r₀ ≤ ‖z‖ := hz.1.2
      rw [mem_singleton_iff.1 h0, norm_zero] at h1
      linarith⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hJ.mono hsub)
  set R' := max R r₀
  have hR' : 0 < R' := lt_of_lt_of_le hr₀ (le_max_right _ _)
  set m := R' ^ (-(2 / p)) * Real.exp (-(Real.pi * R'))
  have hm : 0 < m := mul_pos (Real.rpow_pos_of_pos hR' _) (Real.exp_pos _)
  refine ⟨|M| / m, div_nonneg (abs_nonneg _) hm.le, fun z hz h1 h2 ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := hr₀.trans_le h1
  have hzK : z ∈ K := ⟨⟨hz, h1⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact h2⟩
  have hzR : ‖z‖ ≤ R' := h2.trans (le_max_left _ _)
  have h3 : R' ^ (-(2 / p)) ≤ ‖z‖ ^ (-(2 / p)) :=
    Real.rpow_le_rpow_of_nonpos hz0 hzR
      (neg_nonpos.2 (div_nonneg zero_le_two hp.le))
  have h4 : Real.exp (-(Real.pi * R')) ≤ Real.exp (-(Real.pi * z.im)) := by
    refine Real.exp_le_exp.2 ?_
    have h5 : z.im ≤ R' := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hzR
    nlinarith [Real.pi_pos]
  have h6 : m ≤ ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)) :=
    mul_le_mul h3 h4 (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  calc ‖J z‖ ≤ M := hM z hzK
    _ ≤ |M| := le_abs_self _
    _ = |M| / m * m := (div_mul_cancel₀ _ hm.ne').symm
    _ ≤ |M| / m * (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) :=
        mul_le_mul_of_nonneg_left h6 (div_nonneg (abs_nonneg _) hm.le)

end PWExtremals.ContourKernelAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology ContourKernelAux

/-- **The contour kernel of §8** (`ContourKernelStatement`, a gap of the source), from the
literature inputs of §§2–6 at `p`, the Schwarz reflection principle and the uniform asymptotics
of the phase map (`PhaseQuadrantAsymptoticStatement`). The phase map is continued across
`(0, ∞)` (`exists_continued_phase`); the amplitude identity holds on `Ω_p`
(`amplitudeIdentity`); and `J_p = jFun p ρ` has the four properties of `IsContourKernel`:
holomorphy near every point of the closed quadrant except `0`, `Im J_p = φ_p` on `(0, ∞)` by
continuity from `J_p sin(πϱ_p) = φ_p e^{iπϱ_p}`, and the bound
`|J_p(z)| ≤ C |z|^{-2/p} e^{-π Im z}` at `0` (`exists_le_norm_sin_phase`), at `∞` (`hQA`) and in
between (`exists_bound_middle`). -/
theorem contourKernel {p : ℝ} (hI : MainAssemblyAux.LiteratureInputs p)
    (hS : SchwarzReflectionInput) (hQA : PhaseQuadrantAsymptoticStatement p) :
    ContourKernelStatement p := by
  intro hp φ W Υ hφ hev hW hcorr hconf hax hΥ hImg
  have hp0 : 0 < p := by linarith
  have hπ := Real.pi_pos
  have D := MainAssemblyAux.sectionThree hp0 hI hφ hW
  obtain ⟨τ, hτ, -⟩ := MainAssemblyAux.zeroEnumerationExists hp0 hI φ hφ
  obtain ⟨ρ, hρ, hρd, hρreal⟩ :=
    exists_continued_phase hS (by linarith) hφ hev hτ hW hconf hax hΥ hImg D
  have hΩ := isOpen_phaseDomain hp0 hW
  have hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W :=
    phaseDomainThreeHalves p (by linarith) φ W hφ hev hW hconf hax
  obtain ⟨L, hL, hF⟩ := D.logBranch
  have hA : AmplitudeIdentityStatement p φ ρ (phaseDomain p W) :=
    amplitudeIdentity hp0 (hφ.extremalValue_pos hp0) (ellP_pos hp0) hW hΥ hL hF (upsilonEqOn p)
      logSinPi_spec hρ hΩ (fun z hz ↦ (hρd z (Or.inl hz)).differentiableWithinAt)
      (fun _ hz ↦ im_cauchyG_pos hp0 hφ hz) (periodicHImPos p hp0)
  refine ⟨ρ, hρ, hA, ?_⟩
  have hα : 0 < alphaP p := alphaP_pos hp0 hφ
  have hN : IsOpen (phaseDomain p W ∪ {z : ℂ | 0 < z.re}) :=
    hΩ.union (isOpen_lt continuous_const continuous_re)
  have hρan : ∀ z ∈ phaseDomain p W ∪ {z : ℂ | 0 < z.re}, AnalyticAt ℂ ρ z := fun z hz ↦
    DifferentiableOn.analyticAt (fun w hw ↦ (hρd w hw).differentiableWithinAt)
      (hN.mem_nhds hz)
  -- every point of the closed quadrant except `0` is a regular point of `J_p`
  have hreg : ∀ z ∈ closedQuadrant \ {0}, z ∈ phaseDomain p W ∪ {z : ℂ | 0 < z.re} ∧
      z ∈ slitPlane ∧ deriv ρ z ∈ slitPlane := by
    rintro z ⟨⟨hre, him⟩, hz0⟩
    rcases him.lt_or_eq with h | h
    · have hzΩ := hQ ⟨hre, h⟩
      exact ⟨Or.inl hzΩ, mem_slitPlane_iff.2 (Or.inr h.ne'),
        deriv_phase_mem_slitPlane hp0 hφ hW hΥ hρ hΩ hzΩ (hρd z (Or.inl hzΩ))⟩
    · have hre' : 0 < z.re := hre.lt_of_ne fun h0 ↦ hz0 (Complex.ext h0.symm h.symm)
      have hzx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h])
      obtain ⟨-, d, hd, hdd⟩ := hρreal z.re hre'
      refine ⟨Or.inr hre', mem_slitPlane_iff.2 (Or.inl hre'), ?_⟩
      rw [hzx, hdd]
      exact ofReal_mem_slitPlane.2 hd
  have hJd : ∀ z ∈ closedQuadrant \ {0}, DifferentiableAt ℂ (jFun p ρ) z := fun z hz ↦
    differentiableAt_jFun (hρan z (hreg z hz).1) (hreg z hz).2.1 (hreg z hz).2.2
  have hJc : ContinuousOn (jFun p ρ) (closedQuadrant \ {0}) := fun z hz ↦
    (hJd z hz).continuousAt.continuousWithinAt
  refine ⟨hJc, fun z hz ↦ (hJd z ⟨⟨hz.1.le, hz.2.le⟩, fun h0 ↦ ?_⟩).differentiableWithinAt,
    fun x hx ↦ ?_, ?_⟩
  · have h1 : 0 < z.re := hz.1
    rw [mem_singleton_iff.1 h0, zero_re] at h1
    exact lt_irrefl _ h1
  · -- `Im J_p = φ_p` on `(0, ∞)`
    obtain ⟨hρim, d, hd, hdd⟩ := hρreal x hx
    have hxK : (x : ℂ) ∈ closedQuadrant \ {0} := PositivityAux.ofReal_mem_quadrant hx
    have hevΩ : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ phaseDomain p W := by
      have hNx : {z : ℂ | 0 < z.re} ∈ 𝓝 (x : ℂ) :=
        (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hx)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hNx] with z hz hz'
      exact hQ ⟨le_of_lt hz', hz⟩
    have hρc : ContinuousAt ρ (x : ℂ) := (hρd _ (hreg _ hxK).1).continuousAt
    have hlhs : Tendsto (fun z ↦ jFun p ρ z * Complex.sin (Real.pi * ρ z))
        (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (jFun p ρ x * Complex.sin (Real.pi * ρ x))) :=
      (((hJd _ hxK).continuousAt.mul (Complex.continuous_sin.continuousAt.comp
        (continuousAt_const.mul hρc))).tendsto).mono_left nhdsWithin_le_nhds
    have hrhs : Tendsto (fun z ↦ φ z * Complex.exp (Real.pi * I * ρ z))
        (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (φ x * Complex.exp (Real.pi * I * ρ x))) :=
      ((hφ.1.1.1.1.continuous.continuousAt.mul (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hρc))).tendsto).mono_left nhdsWithin_le_nhds
    have hid : jFun p ρ x * Complex.sin (Real.pi * ρ x) =
        φ x * Complex.exp (Real.pi * I * ρ x) := by
      have := nhdsWithin_upperHalfPlane_neBot x
      exact tendsto_nhds_unique (hlhs.congr' (hevΩ.mono fun z hz ↦ jFun_mul_sin hA hz)) hrhs
    have hρx : ρ x = (((ρ x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hρim])
    have e1 : (x : ℂ) ^ (-(2 / p : ℂ)) = ((x ^ (-(2 / p)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hx.le]
      push_cast
      ring_nf
    have e2 : (d : ℂ) ^ (-(1 / p : ℂ)) = ((d ^ (-(1 / p)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hd.le]
      push_cast
      ring_nf
    have hJx : jFun p ρ x = ((alphaP p * x ^ (-(2 / p)) * d ^ (-(1 / p)) : ℝ) : ℂ) *
        Complex.exp (Real.pi * I * ρ x) := by
      rw [jFun, hdd, e1, e2]
      push_cast
      ring
    have hφx : φ x = ((alphaP p * x ^ (-(2 / p)) * d ^ (-(1 / p)) : ℝ) : ℂ) *
        Complex.sin (Real.pi * ρ x) := by
      rw [hJx] at hid
      have h1 : ((alphaP p * x ^ (-(2 / p)) * d ^ (-(1 / p)) : ℝ) : ℂ) *
          Complex.sin (Real.pi * ρ x) * Complex.exp (Real.pi * I * ρ x) =
          φ x * Complex.exp (Real.pi * I * ρ x) := by
        rw [← hid]
        ring
      exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h1).symm
    have e3 : Complex.exp (Real.pi * I * ρ x) =
        Complex.exp (((Real.pi * (ρ x).re : ℝ) : ℂ) * I) := by
      conv_lhs => rw [hρx]
      congr 1
      push_cast
      ring
    have e4 : Complex.sin ((Real.pi : ℂ) * ρ x) =
        ((Real.sin (Real.pi * (ρ x).re) : ℝ) : ℂ) := by
      conv_lhs => rw [hρx]
      push_cast
      rfl
    rw [hJx, hφx, e3, e4, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · -- the bound
    obtain ⟨Ca, Ra, hRa, hasym⟩ := hQA hp0 φ W Υ ρ hφ hev hW hcorr hconf hax hΥ hImg hρ
    obtain ⟨c, r₀, hc, hr₀, hsin⟩ := exists_le_norm_sin_phase hp.le hφ hW hΥ hρ
    obtain ⟨Cφ, hCφ⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
      hφ.1.1.1.1.continuous.continuousOn
    obtain ⟨M, -, hmid⟩ := exists_bound_middle hJc hp0 hr₀ (max Ra (2 * |Ca|))
    have hG0 : ∀ z : ℂ, 0 ≤ ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)) := fun z ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    -- near `0`
    have hnear : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → ‖z‖ ≤ r₀ →
        ‖jFun p ρ z‖ ≤ |Cφ| / c * Real.exp (Real.pi * r₀) *
          (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by
      intro z hre him hzr
      have hzΩ := hQ ⟨hre, him⟩
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h ↦ by
        rw [h, zero_im] at him
        exact lt_irrefl _ him
      have hs := hsin z hzΩ hzr
      have hspos : 0 < c * ‖z‖ ^ (2 / p) := mul_pos hc (Real.rpow_pos_of_pos hz0 _)
      have hid := congrArg norm (jFun_mul_sin hA hzΩ)
      rw [norm_mul, norm_mul, Complex.norm_exp] at hid
      have hexp : Real.exp ((Real.pi : ℂ) * I * ρ z).re ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : ((Real.pi : ℂ) * I * ρ z).re = -(Real.pi * (ρ z).im) := by simp
        rw [h1]
        exact neg_nonpos.2 (mul_nonneg hπ.le (hρ.mapsTo hzΩ).le)
      have hφz : ‖φ z‖ ≤ |Cφ| :=
        (hCφ z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hzr)).trans
          (le_abs_self _)
      have h1 : ‖jFun p ρ z‖ * (c * ‖z‖ ^ (2 / p)) ≤ |Cφ| := by
        calc ‖jFun p ρ z‖ * (c * ‖z‖ ^ (2 / p))
            ≤ ‖jFun p ρ z‖ * ‖Complex.sin (Real.pi * ρ z)‖ :=
              mul_le_mul_of_nonneg_left hs (norm_nonneg _)
          _ = ‖φ z‖ * Real.exp ((Real.pi : ℂ) * I * ρ z).re := hid
          _ ≤ |Cφ| * 1 := mul_le_mul hφz hexp (Real.exp_pos _).le (abs_nonneg _)
          _ = |Cφ| := mul_one _
      have h2 : ‖jFun p ρ z‖ ≤ |Cφ| / c * ‖z‖ ^ (-(2 / p)) := by
        rw [Real.rpow_neg hz0.le, ← div_eq_mul_inv, div_div, le_div_iff₀ hspos]
        exact h1
      have him' : z.im ≤ r₀ := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hzr
      have h3 : 1 ≤ Real.exp (Real.pi * r₀) * Real.exp (-(Real.pi * z.im)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      have h4 : 0 ≤ |Cφ| / c * ‖z‖ ^ (-(2 / p)) :=
        mul_nonneg (div_nonneg (abs_nonneg _) hc.le) (Real.rpow_nonneg (norm_nonneg _) _)
      calc ‖jFun p ρ z‖ ≤ |Cφ| / c * ‖z‖ ^ (-(2 / p)) * 1 := by
            rw [mul_one]
            exact h2
        _ ≤ |Cφ| / c * ‖z‖ ^ (-(2 / p)) *
            (Real.exp (Real.pi * r₀) * Real.exp (-(Real.pi * z.im))) :=
            mul_le_mul_of_nonneg_left h3 h4
        _ = |Cφ| / c * Real.exp (Real.pi * r₀) *
            (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by ring
    -- near `∞`
    have hfar : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → max Ra (2 * |Ca|) ≤ ‖z‖ →
        ‖jFun p ρ z‖ ≤ alphaP p * 2 * Real.exp (Real.pi / 2) *
          (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by
      intro z hre him hzR
      have hzR1 : Ra ≤ ‖z‖ := (le_max_left _ _).trans hzR
      have hzR2 : 2 * |Ca| ≤ ‖z‖ := (le_max_right _ _).trans hzR
      have hz0 : 0 < ‖z‖ := hRa.trans_le hzR1
      obtain ⟨-, h1, h2⟩ := hasym z hre him hzR1
      have hC : Ca / ‖z‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ hz0]
        have := le_abs_self Ca
        linarith
      exact norm_jFun_le_of_asymptotic (by linarith) hα.le (norm_pos_iff.1 hz0)
        (h1.trans hC) (h2.trans hC)
    -- the three regions, for `Im z > 0`
    have hopen : ∀ z : ℂ, 0 ≤ z.re → 0 < z.im →
        ‖jFun p ρ z‖ ≤ max (|Cφ| / c * Real.exp (Real.pi * r₀))
          (max M (alphaP p * 2 * Real.exp (Real.pi / 2))) *
          (‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) := by
      intro z hre him
      rcases le_or_gt ‖z‖ r₀ with h1 | h1
      · exact (hnear z hre him h1).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hG0 z))
      · rcases le_or_gt ‖z‖ (max Ra (2 * |Ca|)) with h2 | h2
        · exact (hmid z ⟨hre, him.le⟩ h1.le h2).trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (hG0 z))
        · exact (hfar z hre him h2.le).trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (hG0 z))
    refine ⟨max (|Cφ| / c * Real.exp (Real.pi * r₀))
      (max M (alphaP p * 2 * Real.exp (Real.pi / 2))), fun z hz hz0 ↦ ?_⟩
    rw [mul_assoc]
    rcases hz.2.lt_or_eq with him | him
    · exact hopen z hz.1 him
    · -- real points: continuity along `z + iε`
      have hγ0 : Tendsto (fun ε : ℝ ↦ z + ε * I) (𝓝[>] 0) (𝓝 z) := by
        have h : Tendsto (fun ε : ℝ ↦ z + ε * I) (𝓝 0) (𝓝 (z + (0 : ℝ) * I)) :=
          (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
        simpa using h.mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun ε : ℝ ↦ ‖jFun p ρ (z + ε * I)‖) (𝓝[>] 0) (𝓝 ‖jFun p ρ z‖) :=
        ((hJd z ⟨hz, hz0⟩).continuousAt.tendsto.comp hγ0).norm
      have hGc : ContinuousAt
          (fun w : ℂ ↦ ‖w‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * w.im))) z :=
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hz0))).mul
          (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_im).neg).continuousAt
      have h2 := (hGc.tendsto.comp hγ0).const_mul (max (|Cφ| / c * Real.exp (Real.pi * r₀))
        (max M (alphaP p * 2 * Real.exp (Real.pi / 2))))
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : (0 : ℝ) < ε := hε
      exact hopen _ (by simpa using hz.1) (by simpa [← him] using hε')

/-- `ContourKernelStatement p` from the literature inputs of §§2–6 at `p` and the Schwarz
reflection principle alone (`contourKernel` with `phaseQuadrantAsymptotic_of_inputs`). -/
theorem contourKernel_of_inputs {p : ℝ} (hI : MainAssemblyAux.LiteratureInputs p)
    (hS : SchwarzReflectionInput) : ContourKernelStatement p :=
  contourKernel hI hS (phaseQuadrantAsymptotic_of_inputs hI hS)

end PWExtremals
