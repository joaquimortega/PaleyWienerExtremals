/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# The Cauchy transform `G_p` of an extremal function

Section 3 of the paper (tex lines 377–504): basic properties of
`G_p(z) = z ∫ x |φ(x)|^p / (x - z) dx` (`cauchyG`, eq. (3.1) `eq:Hdef`) for an extremal function
`φ`.

* `lpMass_eq_extremalValue_of_isExtremal`, `extremalValue_pos_of_isExtremal`: `‖φ‖_p^p = 𝓜_p > 0`.
* `integrable_cauchyG_integrand`, `integrable_massCauchy_integrand`: absolute convergence on `ℍ`.
* `cauchyG_eq_mass_add`: the representation (3.11) `eq:Hrep`, `G_p = 𝓜_p z + z² ∫ |φ|^p/(x - z)`.
* `im_cauchyG`, `im_cauchyG_pos`: `Im G_p(x + iy) = ∫ t² y |φ(t)|^p / |t - z|² dt > 0`.
* `CauchyDerivStatement`: holomorphy of `G_p` on `ℍ` with the derivative formula (3.3) `eq:Hder`.
* `CauchyGrowthStatement`, `CauchyGrowthExplicitStatement`: the growth bound (3.10)
  `u:eq:H-growth` of Lemma 3.3.
* `CauchyNearZeroStatement`: Lemma 3.3, continuation across a segment around `0` with
  `G_p(z) = 𝓜_p z + O(z²)`.
* `SegmentContinuationStatement`, `CauchyContinuationStatement`: continuation of Cauchy integrals
  with analytic density across the real axis, and `Im G_p(x + i0) = π x² |φ(x)|^p` (used in the
  proof of Lemma 3.4).
* `OrthogonalityInput`: the orthogonality relation (1.2) `eq:ortho1` of [BCOS, Lemma 3.1].
* `boundaryValue`, `boundaryArg`: `F(x + i0)` and `θ_p(x) = arg G_p(x + i0)`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

/-! ### Elementary facts about extremal functions -/

/-- An extremal function realizes the infimum: `‖φ‖_p^p = 𝓜_p`. -/
theorem lpMass_eq_extremalValue_of_isExtremal {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) :
    lpMass p φ = extremalValue p := by
  have h : IsLeast (lpMass p '' Admissible p) (lpMass p φ) :=
    ⟨⟨φ, hφ.1, rfl⟩, by rintro _ ⟨f, hf, rfl⟩; exact hφ.2 f hf⟩
  exact h.csInf_eq.symm

/-- The restriction to `ℝ` of a function of `PW^p` is continuous. -/
theorem continuous_comp_ofReal_of_mem_PW {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) :
    Continuous fun x : ℝ ↦ φ x :=
  hφ.1.1.continuous.comp continuous_ofReal

/-- The density `x ↦ |φ(x)|^p` is continuous for `p ≥ 0`. -/
theorem continuous_norm_rpow_of_mem_PW {p : ℝ} {φ : ℂ → ℂ} (hp : 0 ≤ p) (hφ : φ ∈ PW p) :
    Continuous fun x : ℝ ↦ ‖φ x‖ ^ p :=
  (continuous_norm.comp (continuous_comp_ofReal_of_mem_PW hφ)).rpow_const fun _ ↦ Or.inr hp

/-- `𝓜_p > 0` (an extremal function is continuous with `φ(0) = 1`). -/
theorem extremalValue_pos_of_isExtremal {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p)
    (hφ : IsExtremal p φ) : 0 < extremalValue p := by
  rw [← lpMass_eq_extremalValue_of_isExtremal hφ]
  have hc := continuous_norm_rpow_of_mem_PW hp.le hφ.1.1
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) hφ.1.1.2).2 ?_
  refine hc.isOpen_support.measure_pos _ ⟨0, ?_⟩
  simp [Function.mem_support, hφ.1.2]

/-! ### The upper half-plane and boundary values -/

/-- The upper half-plane is open. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_im

/-- Every real point is a limit of points of the upper half-plane. -/
theorem nhdsWithin_upperHalfPlane_neBot (x : ℝ) : (𝓝[upperHalfPlane] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp ?_
  have h : closure upperHalfPlane = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h]
  simp

/-- The boundary value `F(x + i0) = lim F(z)` as `z → x` in `ℍ` (junk if the limit does not
exist; every statement using it also asserts the existence of the limit). -/
def boundaryValue (F : ℂ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[upperHalfPlane] (x : ℂ)) F

/-- `θ_p(x) = arg G_p(x + i0)`, the boundary argument of `G_p`. -/
def boundaryArg (p : ℝ) (φ : ℂ → ℂ) (x : ℝ) : ℝ :=
  Complex.arg (boundaryValue (cauchyG p φ) x)

/-- If `F(z) → c` as `z → x` in `ℍ`, then `F(x + i0) = c`. -/
theorem boundaryValue_eq_of_tendsto {F : ℂ → ℂ} {x : ℝ} {c : ℂ}
    (h : Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)) : boundaryValue F x = c :=
  haveI := nhdsWithin_upperHalfPlane_neBot x
  h.limUnder_eq

/-! ### Absolute convergence -/

/-- For `z ∈ ℍ` and real `x`, `x - z ≠ 0`. -/
theorem ofReal_sub_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlane) (x : ℝ) : (x : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at this
  exact (ne_of_gt (show 0 < z.im from hz)) this

/-- For real `x`, `Im z ≤ |x - z|`. -/
theorem im_le_norm_ofReal_sub (x : ℝ) (z : ℂ) : z.im ≤ ‖(x : ℂ) - z‖ := by
  have h := abs_im_le_norm ((x : ℂ) - z)
  simp only [sub_im, ofReal_im, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- For `z ∈ ℍ` and real `x`, `‖(x - z)⁻¹‖ ≤ 1 / Im z`. -/
theorem norm_inv_ofReal_sub_le {z : ℂ} (hz : z ∈ upperHalfPlane) (x : ℝ) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ 1 / z.im := by
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le hz (im_le_norm_ofReal_sub x z)

/-- `x ↦ (x - z)⁻¹` is continuous on `ℝ` for `z ∈ ℍ`. -/
theorem continuous_inv_ofReal_sub {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Continuous fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ :=
  (continuous_ofReal.sub continuous_const).inv₀ (ofReal_sub_ne_zero hz)

/-- The Cauchy transform `∫ |φ(x)|^p / (x - z) dx` of the density `|φ|^p`. -/
def massCauchy (p : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z)

/-- The integrand of `massCauchy` is integrable for `z ∈ ℍ`. -/
theorem integrable_massCauchy_integrand {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    Integrable fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) := by
  have hw : Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ)) := hφ.2.ofReal
  have := hw.mul_bdd (c := 1 / z.im) (continuous_inv_ofReal_sub hz).aestronglyMeasurable
    (ae_of_all _ fun x ↦ norm_inv_ofReal_sub_le hz x)
  simpa [div_eq_mul_inv] using this

/-- The integrand of `cauchyG` is integrable for `z ∈ ℍ`. -/
theorem integrable_cauchyG_integrand {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    Integrable fun x : ℝ ↦ (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) := by
  have hw : Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ)) := hφ.2.ofReal
  have hcont : Continuous fun x : ℝ ↦ (x : ℂ) * ((x : ℂ) - z)⁻¹ :=
    continuous_ofReal.mul (continuous_inv_ofReal_sub hz)
  refine (hw.bdd_mul (c := 1 + ‖z‖ * (1 / z.im)) hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)).congr (ae_of_all _ fun x ↦ ?_)
  · have hx : (x : ℂ) * ((x : ℂ) - z)⁻¹ = 1 + z * ((x : ℂ) - z)⁻¹ := by
      have := ofReal_sub_ne_zero hz x
      field_simp
      ring
    rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul]
    gcongr
    exact norm_inv_ofReal_sub_le hz x
  · simp only
    ring

/-- The representation (3.11) `eq:Hrep`: `G_p(z) = 𝓜_p z + z² ∫ |φ(x)|^p / (x - z) dx`. -/
theorem cauchyG_eq_mass_add {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    cauchyG p φ z = extremalValue p * z + z ^ 2 * massCauchy p φ z := by
  have h1 := integrable_massCauchy_integrand hφ.1.1 hz
  have hw : Integrable (fun x : ℝ ↦ ((‖φ x‖ ^ p : ℝ) : ℂ)) := hφ.1.1.2.ofReal
  have hpt : ∀ x : ℝ, (x : ℂ) * ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) =
      ((‖φ x‖ ^ p : ℝ) : ℂ) + z * (((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z)) := by
    intro x
    have := ofReal_sub_ne_zero hz x
    field_simp
    ring
  unfold cauchyG massCauchy
  simp_rw [hpt]
  rw [integral_add hw (h1.const_mul z), integral_const_mul, integral_complex_ofReal,
    ← lpMass_eq_extremalValue_of_isExtremal hφ]
  unfold lpMass
  ring

/-! ### The imaginary part of `G_p` -/

/-- Pointwise identity behind `im_cauchyG`. -/
theorem im_mul_cauchyG_integrand {z : ℂ} (hz : z ∈ upperHalfPlane) (t w : ℝ) :
    (z * ((t : ℂ) * (w : ℂ) / ((t : ℂ) - z))).im = t ^ 2 * z.im * w / ‖(t : ℂ) - z‖ ^ 2 := by
  have hd : Complex.normSq ((t : ℂ) - z) ≠ 0 :=
    (Complex.normSq_pos.mpr (ofReal_sub_ne_zero hz t)).ne'
  rw [Complex.sq_norm]
  simp only [Complex.mul_im, Complex.div_im, Complex.mul_re, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im] at hd ⊢
  rw [Complex.normSq_apply] at hd ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im] at hd ⊢
  field_simp
  ring

/-- `Im G_p(z) = ∫ t² Im z |φ(t)|^p / |t - z|² dt` for `z ∈ ℍ`. -/
theorem im_cauchyG {p : ℝ} {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (cauchyG p φ z).im = ∫ t : ℝ, t ^ 2 * z.im * ‖φ t‖ ^ p / ‖(t : ℂ) - z‖ ^ 2 := by
  have hint := (integrable_cauchyG_integrand hφ hz).const_mul z
  have him := integral_im hint
  simp only [RCLike.im_to_complex] at him
  unfold cauchyG
  rw [← integral_const_mul, ← him]
  exact integral_congr_ae (ae_of_all _ fun t ↦ im_mul_cauchyG_integrand hz t _)

/-- `Im G_p > 0` on `ℍ` for an extremal function. -/
theorem im_cauchyG_pos {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : 0 < (cauchyG p φ z).im := by
  have hzim : 0 < z.im := hz
  rw [im_cauchyG hφ.1.1 hz]
  set F : ℝ → ℝ := fun t ↦ t ^ 2 * z.im * ‖φ t‖ ^ p / ‖(t : ℂ) - z‖ ^ 2
  have hFint : Integrable F := by
    refine ((integrable_cauchyG_integrand hφ.1.1 hz).const_mul z).im.congr
      (ae_of_all _ fun t ↦ ?_)
    simp only [RCLike.im_to_complex]
    exact im_mul_cauchyG_integrand hz t _
  have hF0 : 0 ≤ F := fun t ↦ by positivity
  have hFc : Continuous F := by
    refine Continuous.div ?_ ?_ fun t ↦ (pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hz t)) 2).ne'
    · exact ((continuous_pow 2).mul continuous_const).mul
        (continuous_norm_rpow_of_mem_PW hp.le hφ.1.1)
    · exact ((continuous_ofReal.sub continuous_const).norm).pow 2
  refine (integral_pos_iff_support_of_nonneg hF0 hFint).2 (hFc.isOpen_support.measure_pos _ ?_)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ (t : ℂ) ≠ 0 :=
    (continuous_comp_ofReal_of_mem_PW hφ.1.1).continuousAt.eventually_ne (by simp [hφ.1.2])
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, htφ, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and hne).exists
  refine ⟨t, (?_ : 0 < F t).ne'⟩
  have h1 : 0 < ‖φ t‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 htφ) p
  have h2 : 0 < t ^ 2 := pow_pos (abs_pos.2 ht0) 2 |>.trans_eq (sq_abs t)
  have h3 : 0 < ‖(t : ℂ) - z‖ ^ 2 := pow_pos (norm_pos_iff.2 (ofReal_sub_ne_zero hz t)) 2
  exact div_pos (mul_pos (mul_pos h2 hzim) h1) h3

/-! ### Holomorphy, growth and continuation (statements) -/

/-- Holomorphy of `G_p` on `ℍ` and the derivative formula (3.3) `eq:Hder`:
`G_p'(z) = 2 G_p(z)/z - 𝓜_p + z² ∫ |φ(x)|^p / (x - z)² dx`.
To be proved for `φ` extremal by differentiation under the integral sign. -/
def CauchyDerivStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, HasDerivAt (cauchyG p φ)
    (2 * cauchyG p φ z / z - extremalValue p +
      z ^ 2 * ∫ x : ℝ, ((‖φ x‖ ^ p : ℝ) : ℂ) / ((x : ℂ) - z) ^ 2) z

/-- Lemma 3.3, growth bound (3.10) `u:eq:H-growth`: for every `ε > 0` there is `C_ε` with
`|G_p(z)| ≤ C_ε |z|` for `Im z ≥ ε`. To be proved from `TailBound p φ` (Lemma 2.1). -/
def CauchyGrowthStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ε ≤ z.im → ‖cauchyG p φ z‖ ≤ C * ‖z‖

/-- Lemma 3.3 with the explicit constant: if `∫_{|x| > R} |φ|^p ≤ C / (1 + R)` for all `R ≥ 0`,
then `|G_p(z)| ≤ (3 𝓜_p + 2C/ε) |z|` for `Im z ≥ ε` (the paper states `3 𝓜_p + 4C/ε`). -/
def CauchyGrowthExplicitStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, (∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ C / (1 + R)) →
    ∀ ε > 0, ∀ z : ℂ, ε ≤ z.im → ‖cauchyG p φ z‖ ≤ (3 * extremalValue p + 2 * C / ε) * ‖z‖

/-- Lemma 3.3, first assertion: `G_p` continues analytically across a segment around the origin,
with `G_p(z) = 𝓜_p z + O(z²)`. -/
def CauchyNearZeroStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
    EqOn g (cauchyG p φ) (Metric.ball 0 r ∩ upperHalfPlane) ∧
    (fun z ↦ g z - extremalValue p * z) =O[𝓝 0] fun z ↦ z ^ 2

/-- Continuation of a Cauchy integral with analytic density across the real axis (the
Plemelj–Sokhotski continuation): if `a` is holomorphic on the closed rectangle
`[α, β] × [-h, h]`, then `z ↦ ∫_α^β a(x) / (x - z) dx` (on its upper half) continues analytically
to the open rectangle; if moreover `a` is real on `[α, β]`, the continuation has imaginary part
`π a(x)` at real points. This is the tool behind Lemmas 3.2–3.4 ("`x |φ(x)|^p` is real analytic,
hence `G_p` continues analytically"); it also serves `H_p`. -/
def SegmentContinuationStatement : Prop :=
  ∀ (a : ℂ → ℂ) (α β h : ℝ), α < β → 0 < h →
    DifferentiableOn ℂ a (Icc α β ×ℂ Icc (-h) h) →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Ioo α β ×ℂ Ioo (-h) h) ∧
      (∀ z ∈ Ioo α β ×ℂ Ioo (-h) h, 0 < z.im → g z = ∫ x in α..β, a x / ((x : ℂ) - z)) ∧
      ((∀ x : ℝ, x ∈ Icc α β → (a x).im = 0) →
        ∀ x : ℝ, x ∈ Ioo α β → (g x).im = Real.pi * (a x).re)

/-- `G_p` continues analytically across every real point that is not a zero of `φ` (including
`0`), and its boundary values satisfy `Im G_p(x + i0) = π x² |φ(x)|^p` (proof of Lemma 3.4). -/
def CauchyContinuationStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x₀ : ℝ, φ x₀ ≠ 0 → ∃ r > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
    EqOn g (cauchyG p φ) (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) ∧
    ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r → (g x).im = Real.pi * x ^ 2 * ‖φ x‖ ^ p

/-! ### The orthogonality relation -/

/-- External input: the orthogonality relation (1.2) `eq:ortho1`,
`∫ x |φ(x)|^p / (x - τ) dx = 0` at every (real) zero `τ` of an extremal function
[BCOS, Lemma 3.1] (first variation). -/
def OrthogonalityInput (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → ∫ x : ℝ, x * ‖φ x‖ ^ p / (x - t) = 0

/-- The integral in (1.2) converges absolutely: at a real zero `t`, `|φ(x)|^p ≤ C |x - t|^p`
near `t`. To be proved for `0 < p` and `φ ∈ PW^p`. -/
def OrthogonalityIntegrableStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → Integrable fun x : ℝ ↦ x * ‖φ x‖ ^ p / (x - t)

end PWExtremals
