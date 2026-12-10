/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import PWExtremals.Proofs.ConformalImage

/-!
# The expansion of `G_p` at the origin (first identity of (4.2))

Proof of `CauchyGExpansionStatement` (first identity of (4.2) `eq:origin-symmetry`, tex lines
711–715): `G_p(z) = 𝓜_p z + iπ z² + O(z³)` as `z → 0` in `ℍ`, for an extremal function `φ`
with `|φ|` even on `ℝ`, conditionally on the two continuation statements of `CauchyTransform`
(Lemma 3.3): `CauchyNearZeroStatement` (`G_p = 𝓜_p z + O(z²)`, analytic continuation across
a segment around `0`) and `CauchyContinuationStatement` (continuation across `0` with
`Im G_p(x + i0) = π x² |φ(x)|^p`).

Let `g` be the continuation of `G_p` to a disc around `0`. With the iterated difference
quotients `h₁ = dslope g 0`, `h₂ = dslope h₁ 0`, `h₃ = dslope h₂ 0` (all holomorphic on the
disc), `g(z) = g(0) + h₁(0) z + h₂(0) z² + z³ h₃(z)` and `h₃` is bounded near `0`. The
coefficients are identified as follows.

* `g(0) = 0` and `h₁(0) = 𝓜_p`, from `G_p(z) = 𝓜_p z + O(z²)` in `ℍ`.
* `Re h₂(0) = 0`: by evenness `G_p(-conj z) = -conj G_p(z)` (`cauchyG_neg_conj`), so `G_p` is
  purely imaginary on the imaginary axis; there `g(iy) = i 𝓜_p y - y² h₂(iy)`.
* `Im h₂(0) = π`: on the real axis `Im g(x) = x² Im h₂(x)` and `Im g(x) = π x² |φ(x)|^p`,
  with `|φ(0)|^p = 1`.

The principal value `PV ∫ |φ|^p / x` (the real part of the `z²` coefficient) vanishes by
evenness; this is where evenness is used.

## Main results

* `exists_bound_sub_dslope`: the second-order Taylor bound with the iterated `dslope`s.
* `cauchyGExpansion`: `CauchyGExpansionStatement p φ` from `IsExtremal p φ`, evenness of
  `|φ|` on `ℝ`, `CauchyNearZeroStatement p φ` and `CauchyContinuationStatement p φ`.
* `conformalData_of_boundaryArc`, `conformalData_of_boundaryCurve`: the hypothesis
  `ConformalDataStatement p` of Theorem 1.1 (`uniqueExtremal_of_inputs`), assembled from
  Lemma 3.7, the boundary arcs (or Group B's boundary statements) and the limits at the zeros.

(4.1) needs no further proof here: `PairedProductStatement` is concluded by
`pairedProduct_of_hadamard` (from `HadamardEvenInput`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-- Second-order Taylor bound for a function holomorphic on a disc around `0`, written with
the iterated difference quotients `h₁ = dslope g 0` and `h₂ = dslope h₁ 0`:
`‖g z - (g 0 + h₁ 0 z + h₂ 0 z²)‖ ≤ C ‖z‖³` near `0`. -/
theorem exists_bound_sub_dslope {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball 0 r)) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖g z - (g 0 + dslope g 0 0 * z + dslope (dslope g 0) 0 0 * z ^ 2)‖ ≤ C * ‖z‖ ^ 3 := by
  set h₁ := dslope g 0
  set h₂ := dslope h₁ 0
  set h₃ := dslope h₂ 0
  have hb : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have hd₁ : DifferentiableOn ℂ h₁ (ball 0 r) := (Complex.differentiableOn_dslope hb).2 hg
  have hd₂ : DifferentiableOn ℂ h₂ (ball 0 r) := (Complex.differentiableOn_dslope hb).2 hd₁
  have hc₃ : ContinuousAt h₃ 0 :=
    continuousAt_dslope_same.2 (hd₂.differentiableAt hb)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖h₃ z‖ < ‖h₃ 0‖ + 1 :=
    hc₃.norm.eventually_lt continuousAt_const (by linarith)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨‖h₃ 0‖ + 1, δ, hδ, fun z hz ↦ ?_⟩
  have e₁ : g z = g 0 + z * h₁ z := by
    have := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have e₂ : h₁ z = h₁ 0 + z * h₂ z := by
    have := sub_smul_dslope h₁ 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have e₃ : h₂ z = h₂ 0 + z * h₃ z := by
    have := sub_smul_dslope h₂ 0 z
    rw [sub_zero, smul_eq_mul] at this
    rw [this]; ring
  have key : g z - (g 0 + h₁ 0 * z + h₂ 0 * z ^ 2) = z ^ 3 * h₃ z := by
    rw [e₁, e₂, e₃]; ring
  rw [key, norm_mul, norm_pow, mul_comm]
  have h3 : ‖h₃ z‖ ≤ ‖h₃ 0‖ + 1 := (hδb (by simpa using hz)).le
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- First identity of (4.2): `G_p(z) = 𝓜_p z + iπ z² + O(z³)` as `z → 0` in `ℍ`, for an
extremal function `φ` with `|φ|` even on `ℝ`, given the continuation of `G_p` across `0`
(Lemma 3.3: `CauchyNearZeroStatement` and `CauchyContinuationStatement`). -/
theorem cauchyGExpansion {p : ℝ} {φ : ℂ → ℂ} (hφ : IsExtremal p φ)
    (heven : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) (hN : CauchyNearZeroStatement p φ)
    (hC : CauchyContinuationStatement p φ) : CauchyGExpansionStatement p φ := by
  have := nhdsWithin_upperHalfPlane_zero_neBot
  have hφ0 : φ 0 = 1 := hφ.1.2
  have hφd : Differentiable ℂ φ := hφ.1.1.1.1
  set M : ℂ := (extremalValue p : ℂ) with hM
  -- the continuation `g` across `0`, with boundary values `Im g(x) = π x² |φ(x)|^p`
  obtain ⟨r, hr, g, hgd, hgG, hgim⟩ := hC 0 (by simp [hφ0])
  obtain ⟨r', hr', g', -, hg'G, hO⟩ := hN
  rw [ofReal_zero] at hgd hgG hgim
  have hb : ball (0 : ℂ) r ∈ 𝓝 0 := ball_mem_nhds 0 hr
  have hgc : ContinuousAt g 0 := (hgd.differentiableAt hb).continuousAt
  set h₁ := dslope g 0 with hh₁
  set h₂ := dslope h₁ 0 with hh₂
  have hd₁ : DifferentiableOn ℂ h₁ (ball 0 r) := (Complex.differentiableOn_dslope hb).2 hgd
  have hd₂ : DifferentiableOn ℂ h₂ (ball 0 r) := (Complex.differentiableOn_dslope hb).2 hd₁
  have hc₁ : ContinuousAt h₁ 0 := (hd₁.differentiableAt hb).continuousAt
  have hc₂ : ContinuousAt h₂ 0 := (hd₂.differentiableAt hb).continuousAt
  -- `g = 𝓜_p z + O(z²)` in `ℍ` near `0`
  obtain ⟨c, hc⟩ := hO.bound
  have hB : ∀ᶠ z in 𝓝[upperHalfPlane] (0 : ℂ), ‖g z - M * z‖ ≤ c * ‖z‖ ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds 0 hr), nhdsWithin_le_nhds (ball_mem_nhds 0 hr')]
      with z hz hzH hzr hzr'
    rw [hgG ⟨hzr, hzH⟩, ← hg'G ⟨hzr', hzH⟩]
    simpa using hz
  have hcz : Tendsto (fun z : ℂ ↦ ‖M‖ * ‖z‖ + c * ‖z‖ ^ 2) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have : Continuous fun z : ℂ ↦ ‖M‖ * ‖z‖ + c * ‖z‖ ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  -- `g 0 = 0`
  have hg0 : g 0 = 0 := by
    refine tendsto_nhds_unique (hgc.tendsto.mono_left nhdsWithin_le_nhds)
      (squeeze_zero_norm' ?_ hcz)
    filter_upwards [hB] with z hz
    calc ‖g z‖ = ‖M * z + (g z - M * z)‖ := by ring_nf
      _ ≤ ‖M * z‖ + ‖g z - M * z‖ := norm_add_le _ _
      _ ≤ ‖M‖ * ‖z‖ + c * ‖z‖ ^ 2 := by rw [norm_mul]; linarith
  -- `h₁ 0 = 𝓜_p`
  have hslope : ∀ z : ℂ, z ≠ 0 → h₁ z = g z / z := by
    intro z hz
    rw [hh₁, dslope_of_ne _ hz, slope_def_field, hg0, sub_zero, sub_zero]
  have hh₁0 : h₁ 0 = M := by
    refine tendsto_nhds_unique (l := 𝓝[upperHalfPlane] (0 : ℂ))
      (hc₁.tendsto.mono_left nhdsWithin_le_nhds) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      (g := fun z : ℂ ↦ c * ‖z‖)
    · filter_upwards [hB, self_mem_nhdsWithin] with z hz hzH
      have hz0 : z ≠ 0 := fun h ↦ by
        have : (0 : ℝ) < z.im := hzH
        simp [h] at this
      have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [hslope z hz0, show g z / z - M = (g z - M * z) / z by field_simp, norm_div]
      rw [div_le_iff₀ hnz]
      calc ‖g z - M * z‖ ≤ c * ‖z‖ ^ 2 := hz
        _ = c * ‖z‖ * ‖z‖ := by ring
    · have : Continuous fun z : ℂ ↦ c * ‖z‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the expansion `g z = 𝓜_p z + z² h₂ z`
  have hexp : ∀ z : ℂ, g z = M * z + z ^ 2 * h₂ z := by
    intro z
    have e₁ : z * h₁ z = g z := by
      have := sub_smul_dslope g 0 z
      rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at this
    have e₂ : z * h₂ z = h₁ z - M := by
      have := sub_smul_dslope h₁ 0 z
      rwa [sub_zero, smul_eq_mul, hh₁0] at this
    linear_combination (-1 : ℂ) * e₁ - z * e₂
  -- `Re h₂ 0 = 0`: `G_p` is purely imaginary on the imaginary axis
  have hre : (h₂ 0).re = 0 := by
    have ht : Tendsto (fun y : ℝ ↦ (h₂ ((y : ℂ) * I)).re) (𝓝[>] 0) (𝓝 (h₂ 0).re) := by
      have h0 : Tendsto (fun y : ℝ ↦ (y : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
        tendsto_ofReal_mul_I_nhdsWithin.mono_right nhdsWithin_le_nhds
      exact (continuous_re.tendsto _).comp (hc₂.tendsto.comp h0)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, (y : ℂ) * I ∈ ball (0 : ℂ) r :=
      (tendsto_ofReal_mul_I_nhdsWithin.mono_right nhdsWithin_le_nhds).eventually
        (ball_mem_nhds 0 hr)
    filter_upwards [hsmall, self_mem_nhdsWithin] with y hy hy0
    have hy0' : (0 : ℝ) < y := hy0
    have hH : (y : ℂ) * I ∈ upperHalfPlane := ofReal_mul_I_mem_upperHalfPlane hy0'
    have hsym := cauchyG_neg_conj (p := p) heven ((y : ℂ) * I)
    have hconj : -(starRingEnd ℂ) ((y : ℂ) * I) = (y : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hconj] at hsym
    have hGre : (cauchyG p φ ((y : ℂ) * I)).re = 0 := by
      have := congrArg re hsym
      simp only [neg_re, conj_re] at this
      linarith
    rw [← hgG ⟨hy, hH⟩, hexp] at hGre
    have hcalc : (M * ((y : ℂ) * I) + ((y : ℂ) * I) ^ 2 * h₂ ((y : ℂ) * I)).re =
        -(y ^ 2 * (h₂ ((y : ℂ) * I)).re) := by
      simp [hM, pow_two, mul_re, mul_im]
    rw [hcalc, neg_eq_zero] at hGre
    rcases mul_eq_zero.1 hGre with h | h
    · exact absurd h (by positivity)
    · exact h.symm
  -- `Im h₂ 0 = π`: the boundary values `Im g(x) = π x² |φ(x)|^p`
  have him : (h₂ 0).im = Real.pi := by
    have hφc : Continuous fun x : ℝ ↦ ‖φ (x : ℂ)‖ := by
      have := hφd.continuous
      fun_prop
    have ht1 : Tendsto (fun x : ℝ ↦ (h₂ (x : ℂ)).im) (𝓝[≠] 0) (𝓝 (h₂ 0).im) := by
      have h0 : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_ofReal.tendsto 0)
        exact this.mono_left nhdsWithin_le_nhds
      exact (continuous_im.tendsto _).comp (hc₂.tendsto.comp h0)
    have ht2 : Tendsto (fun x : ℝ ↦ Real.pi * ‖φ (x : ℂ)‖ ^ p) (𝓝[≠] 0) (𝓝 Real.pi) := by
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.pi * ‖φ (x : ℂ)‖ ^ p) 0 := by
        refine continuousAt_const.mul (hφc.continuousAt.rpow_const (Or.inl ?_))
        simp [hφ0]
      have := hcont.tendsto
      simp only [ofReal_zero, hφ0, norm_one, Real.one_rpow, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique ht1 (ht2.congr' ?_)
    have hsmall : ∀ᶠ x : ℝ in 𝓝[≠] 0, (x : ℂ) ∈ ball (0 : ℂ) r := by
      have : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_ofReal.tendsto 0)
      exact (this.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds 0 hr)
    filter_upwards [hsmall, self_mem_nhdsWithin] with x hx hx0
    have hx0' : x ≠ 0 := hx0
    have h1 := hgim x hx
    rw [hexp] at h1
    have hcalc : (M * (x : ℂ) + (x : ℂ) ^ 2 * h₂ (x : ℂ)).im = x ^ 2 * (h₂ (x : ℂ)).im := by
      simp [hM, pow_two, mul_im, ← ofReal_mul]
    rw [hcalc] at h1
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0'
    exact (mul_left_cancel₀ hx2 (by rw [h1]; ring)).symm
  have hh₂0 : h₂ 0 = (Real.pi : ℂ) * I := by
    apply Complex.ext <;> simp [hre, him]
  -- the final bound
  obtain ⟨C, δ, hδ, hbd⟩ := exists_bound_sub_dslope hr hgd
  refine ⟨C, min δ r, lt_min hδ hr, fun z hzH hz ↦ ?_⟩
  have hzr : z ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]; exact hz.trans_le (min_le_right _ _)
  have := hbd z (hz.trans_le (min_le_left _ _))
  rw [← hgG ⟨hzr, hzH⟩]
  rw [hg0, ← hh₁, hh₁0, ← hh₂, hh₂0, zero_add] at this
  exact this

/-! ### The conformal data of Theorem 1.1 -/

/-- `ConformalDataStatement p` (the conformal data used in the proof of Theorem 1.1 for
`0 < p < 1`) from Lemma 3.7 and, for every extremal `φ`, a normalized primitive `W` with the
power identity, the boundary arcs and the limits at the real zeros. -/
theorem conformalData_of_boundaryArc {p : ℝ} (hp : 0 < p) (hBS : BoundarySurjectivityStatement)
    (h : ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧
      PowerIdentity p φ W ∧ BoundaryArcStatement p φ W ∧ ZeroLimitExistsStatement φ W) :
    ConformalDataStatement p := by
  intro φ hφ
  obtain ⟨W, hW, hPI, hArc, hZ⟩ := h φ hφ
  exact ⟨W, hW, hPI, conformalImage_of_boundaryArc hp hφ hW hArc hBS,
    boundaryExtension_of_boundaryArc hφ.1.1.1.1 hφ.1.2 hArc hZ⟩

/-- `ConformalDataStatement p` from Lemma 3.7, the existence of zero enumerations and, for every
extremal `φ`, a normalized primitive `W` satisfying Group B's statements: the power identity,
`BoundaryRelationStatement`, `BoundaryCurveStatement` (for all zero enumerations) and
`ZeroLimitExistsStatement`. -/
theorem conformalData_of_boundaryCurve {p : ℝ} (hp : 0 < p)
    (hBS : BoundarySurjectivityStatement) (hE : ZeroEnumerationExistsStatement p)
    (h : ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧
      PowerIdentity p φ W ∧ BoundaryRelationStatement p φ W ∧
      (∀ τ σ : ℕ → ℝ, ZeroEnumeration φ τ → ZeroEnumeration (fun z ↦ φ (-z)) σ →
        BoundaryCurveStatement p W τ σ) ∧ ZeroLimitExistsStatement φ W) :
    ConformalDataStatement p := by
  refine conformalData_of_boundaryArc hp hBS fun φ hφ ↦ ?_
  obtain ⟨W, hW, hPI, hrel, hcurve, hZ⟩ := h φ hφ
  obtain ⟨τ, hτ, -⟩ := hE φ hφ
  obtain ⟨σ, hσ, -⟩ := hE.reflect hφ
  exact ⟨W, hW, hPI, boundaryArc_of_boundaryCurve hτ hσ hrel (hcurve τ σ hτ hσ), hZ⟩

end PWExtremals
