/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ConformalImage
public import PWExtremals.Competitors

/-!
# Uniqueness and evenness of the extremal function (Section 4, Theorem 1.1)

Section 4 (`sec:uniqueness`, tex lines 693–727). For `0 < p < 1` two minimizers `φ`, `ψ` have
conformal maps `Ψ`, `Ψ₂` onto the same domain `Δ_p` (Theorem 3.6), so `T = Ψ⁻¹ ∘ Ψ₂` is an
automorphism of `ℍ`. The paper asserts that `T` fixes `∞` "because `W_p(x) → ∞`". Here this
step is proved from the boundary extension of `Ψ` at the nonzero real points (valid for
`p < 1`, where the zeros are mapped to corners) and from `Ψ(ℍ) = Δ_p`: if `T(x*) = ∞` for a
real `x*`, then `Im Ψ₂` would be bounded below near `x*`, whereas `Im Ψ` is unbounded below
near `∞`. The normalization `W(z) = log z + o(1)` at the origin then gives `T = id`; it cannot
replace the information at `∞`, since `z ↦ z / (1 + κ z)` preserves it.

## Main results

* `eqOn_of_conformalImage`: two normalized primitives with conformal image `Δ_p` and
  boundary extensions coincide on `ℍ` (the proof of Theorem 1.1 for `0 < p < 1`).
* `eq_of_eqOn_normalizedPrimitive`: `W_p` determines `φ_p` through (3.14).
* `uniqueExtremal_of_inputs`: Theorem 1.1, assembled from the external inputs.
* `boundaryExtension_of_boundaryArc`: the hypothesis `BoundaryExtensionStatement` from the
  boundary arcs (`ConformalImage`) and the limits at the zeros (`PowerIdentity`).
* `cauchyG_neg_conj`, `normalizedPrimitive_neg_conj`, `shiftedMap_neg_conj`,
  `im_shiftedMap_I_mul`, `imagAxisPhase_of_even`: the symmetries in (4.2) and (4.4). Identity
  (4.4) follows from the symmetry of `Ψ_p` in (4.2); the paired product (4.1) is not needed for
  it.
* `PairedProductStatement` (4.1), `CauchyGExpansionStatement` (first part of (4.2)),
  `FirstQuadrantStatement` (proved: `firstQuadrant_of_conformalImage`). The logarithmic form
  (4.3) of (3.14) is `LogFormulaStatement` in `PowerIdentity`.

The evenness `φ_p(-z) = φ_p(z)` that follows from Theorem 1.1 is `UniqueExtremal.even` in
`Competitors`; the topology of `ℍ` is in `Basic`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-! ### External inputs and hypotheses -/

/-- A real Möbius map `z ↦ (a z + b) / (c z + d)`. -/
def mobius (a b c d : ℝ) (z : ℂ) : ℂ := (a * z + b) / (c * z + d)

/-- External input: two univalent maps of `ℍ` with the same image differ by an automorphism
of `ℍ`, and the automorphisms of `ℍ` are the real Möbius maps with positive determinant
[Ahlfors, *Complex Analysis*, Ch. 4, §3 (Schwarz lemma) and Ch. 6; Rudin, *Real and Complex
Analysis*, Thm. 12.6 (automorphisms of the disc), transported by a Cayley map]. It also uses
that the inverse of an injective holomorphic map is holomorphic (Rudin, *Real and Complex
Analysis*, Thm. 10.33, numbering to be checked). No simple connectivity is needed: `F⁻¹ ∘ F'`
is a biholomorphism of `ℍ`. -/
def ConformalEquivalenceInput : Prop :=
  ∀ F F' : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlane → InjOn F upperHalfPlane →
    DifferentiableOn ℂ F' upperHalfPlane → InjOn F' upperHalfPlane →
    F '' upperHalfPlane = F' '' upperHalfPlane →
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ upperHalfPlane, F' z = F (mobius a b c d z)

/-- Continuous extension of `Ψ_p` to `ℝ \ {0}`: `Ψ_p(z)` has a finite limit as `z → x` in
`ℍ`, for every real `x ≠ 0`. For `0 < p < 1` this follows from Lemma 3.4 (analytic
continuation across the intervals between zeros) and Lemma 3.2, (3.6) (near a zero
`Ψ_p' = 𝓜_p / G_p ≍ η^{-p}` is integrable, the zero is mapped to a corner). It fails for
`p ≥ 1`, where the zeros are mapped to `Re w = -∞`. Supplied by
`boundaryExtension_of_boundaryArc` from `BoundaryArcStatement` (`ConformalImage`) and
`ZeroLimitExistsStatement` (`PowerIdentity`). -/
def BoundaryExtensionStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → ∃ w : ℂ, Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

/-- External input: existence of an extremal function for every `p > 0` [Levin–Lubinsky;
BCOS, §2], where [Levin–Lubinsky] is E. Levin and D. S. Lubinsky, *`L_p` Christoffel
functions, `L_p` universality, and Paley–Wiener spaces*, J. Anal. Math. 125 (2015), 243–283
(cited at tex line 107; locator to be checked). -/
def ExtremalExistenceInput (p : ℝ) : Prop := ∃ φ : ℂ → ℂ, IsExtremal p φ

/-- External input: uniqueness of the extremal function for `p ≥ 1` [Levin–Lubinsky,
J. Anal. Math. 125 (2015), 243–283; locator to be checked]. The paper (tex line 107) attributes
the whole case `p ≥ 1`, including `p = 1`, to [Levin–Lubinsky]; for `p > 1` it is the strict
convexity of `L^p`. -/
def UniquenessOneLeInput (p : ℝ) : Prop :=
  ∀ φ ψ : ℂ → ℂ, IsExtremal p φ → IsExtremal p ψ → φ = ψ

/-- The data that §3 attaches to an extremal function: the normalized primitive `W_p`
(3.13), the identity (3.14) (`PowerIdentity`), Theorem 3.6 (`ConformalImage`) and the
continuous extension of `Ψ_p` to `ℝ \ {0}`. Supplied, for `0 < p < 1`, by `CauchyTransform`,
`DifferentialEquation`, `LocalCauchy`, `Univalence`, `PowerIdentity` and
`conformalImage_of_boundary`; the boundary extension is `boundaryExtension_of_boundaryArc`
applied to `BoundaryArcStatement` and to `ZeroLimitExistsStatement` (`PowerIdentity`, planned
from Lemma 3.2, (3.6)). -/
def ConformalDataStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧
    PowerIdentity p φ W ∧ ConformalImage p W ∧ BoundaryExtensionStatement p W

/-! ### Real Möbius maps -/

/-- Imaginary part of a real Möbius map. -/
theorem mobius_im (a b c d : ℝ) (z : ℂ) :
    (mobius a b c d z).im = (a * d - b * c) * z.im / normSq (c * z + d) := by
  simp only [mobius, div_im, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    add_re, mul_re, sub_zero]
  ring

/-- The denominator of a Möbius map with positive determinant does not vanish on `ℍ`. -/
theorem mobius_denom_ne_zero {a b c d : ℝ} (h : 0 < a * d - b * c) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : (c : ℂ) * z + d ≠ 0 := by
  have hz' : 0 < z.im := hz
  intro h0
  have him := congr_arg Complex.im h0
  have hre := congr_arg Complex.re h0
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, add_re,
    mul_re, sub_zero, zero_re] at him hre
  have hc : c = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · exact h
    · linarith
  subst hc
  have hd : d = 0 := by linarith
  subst hd
  simp at h

/-- A real Möbius map with positive determinant maps `ℍ` into `ℍ`. -/
theorem mobius_mem {a b c d : ℝ} (h : 0 < a * d - b * c) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    mobius a b c d z ∈ upperHalfPlane := by
  change 0 < (mobius a b c d z).im
  rw [mobius_im]
  have hz' : 0 < z.im := hz
  have := normSq_pos.2 (mobius_denom_ne_zero h hz)
  positivity

/-- The inverse Möbius map. -/
theorem mobius_mobius_inv {a b c d : ℝ} (h : 0 < a * d - b * c) {ζ : ℂ}
    (hζ : ζ ∈ upperHalfPlane) : mobius a b c d (mobius d (-b) (-c) a ζ) = ζ := by
  have h' : 0 < d * a - -b * -c := by linarith
  have hden := mobius_denom_ne_zero h' hζ
  have hwH := mobius_mem h' hζ
  set w := mobius d (-b) (-c) a ζ
  have hw : w * (((-c : ℝ) : ℂ) * ζ + a) = d * ζ + ((-b : ℝ) : ℂ) := div_mul_cancel₀ _ hden
  change ((a : ℂ) * w + b) / (c * w + d) = ζ
  rw [div_eq_iff (mobius_denom_ne_zero h hwH)]
  push_cast at hw ⊢
  linear_combination hw

/-- For `c ≠ 0` the inverse Möbius map sends a neighbourhood of `∞` in `ℍ` close to the real
point `-d/c`. -/
theorem mobius_inv_near {a b c d : ℝ} (h : 0 < a * d - b * c) (hc : c ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ R : ℝ, ∀ ζ ∈ upperHalfPlane, R < ‖ζ‖ →
      ‖mobius d (-b) (-c) a ζ - ((-d / c : ℝ) : ℂ)‖ < δ := by
  have hcabs : 0 < |c| := abs_pos.2 hc
  refine ⟨(|a| + (a * d - b * c) / (|c| * δ)) / |c|, fun ζ hζ hR ↦ ?_⟩
  have hden : ((-c : ℝ) : ℂ) * ζ + a ≠ 0 :=
    mobius_denom_ne_zero (by linarith : 0 < d * a - -b * -c) hζ
  have hN : 0 < ‖((-c : ℝ) : ℂ) * ζ + a‖ := norm_pos_iff.2 hden
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have heq : mobius d (-b) (-c) a ζ - ((-d / c : ℝ) : ℂ) =
      ((a * d - b * c : ℝ) : ℂ) / ((c : ℂ) * (((-c : ℝ) : ℂ) * ζ + a)) := by
    unfold mobius
    rw [div_sub' hden, div_eq_div_iff hden (mul_ne_zero hcC hden)]
    push_cast
    field_simp
    ring
  rw [heq, norm_div, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos h, div_lt_iff₀ (mul_pos hcabs hN)]
  have hlow : |c| * ‖ζ‖ - |a| ≤ ‖((-c : ℝ) : ℂ) * ζ + a‖ := by
    have := norm_sub_norm_le (((-c : ℝ) : ℂ) * ζ) (-(a : ℂ))
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_neg, sub_neg_eq_add] at this
    linarith
  have hR' : |a| + (a * d - b * c) / (|c| * δ) < |c| * ‖ζ‖ := by
    rw [div_lt_iff₀ hcabs] at hR
    linarith
  have hpos : (a * d - b * c) / (|c| * δ) < ‖((-c : ℝ) : ℂ) * ζ + a‖ := by linarith
  rw [div_lt_iff₀ (mul_pos hcabs hδ)] at hpos
  linarith [show ‖((-c : ℝ) : ℂ) * ζ + a‖ * (|c| * δ) = δ * (|c| * ‖((-c : ℝ) : ℂ) * ζ + a‖)
    by ring]

/-! ### Behaviour of `Ψ_p` near the boundary -/

/-- `BoundaryExtensionStatement` from the boundary arcs and the limits at the zeros: a real
`x ≠ 0` is either a zero of `φ` (`ZeroLimitExistsStatement`) or lies in a gap
`(τ_n, τ_{n+1})` or `(-σ_{n+1}, -σ_n)` between consecutive zeros (the enumerations tend to `∞`
by the identity theorem, `ZeroEnumeration.tendsto_atTop`), where `BoundaryArcStatement` gives
the limit. -/
theorem boundaryExtension_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ0 : φ 0 = 1) (h : BoundaryArcStatement p φ W) (hc : ZeroLimitExistsStatement φ W) :
    BoundaryExtensionStatement p W := by
  obtain ⟨τ, σ, hτ, hσ, hpos, -, hneg, -⟩ := h
  intro x hx
  by_cases hz : φ x = 0
  · obtain ⟨w, hw⟩ := hc x hz
    exact ⟨_, hw.sub_const _⟩
  rcases hx.lt_or_gt with hx | hx
  · have hσt := hσ.tendsto_atTop (hφ.comp differentiable_neg) (by simp [hφ0])
    obtain ⟨n, hn⟩ := hσ.exists_mem_Ioo hσt (neg_pos.2 hx) (by simpa using hz)
    obtain ⟨θ, -, hθ⟩ := hneg n (-x) hn
    exact ⟨_, by simpa using hθ⟩
  · obtain ⟨n, hn⟩ := hτ.exists_mem_Ioo (hτ.tendsto_atTop hφ (by simp [hφ0])) hx hz
    obtain ⟨θ, -, hθ⟩ := hpos n x hn
    exact ⟨_, hθ⟩

/-- Near any real point, `Im Ψ_p` is bounded below in `ℍ`: at `x ≠ 0` by the boundary
extension, at `0` by the normalization (`Im W_p(z) = arg z + o(1) ≥ o(1)`). -/
theorem exists_eventually_le_im {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hB : BoundaryExtensionStatement p W) (x : ℝ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), B ≤ (shiftedMap p W z).im := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨-1, ?_⟩
    have h := ((continuous_im.tendsto 0).comp hW.tendsto_sub_log).eventually_const_lt
      (show (-1 : ℝ) < (0 : ℂ).im by simp)
    rw [ofReal_zero]
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzH
    have harg : 0 ≤ z.arg := arg_nonneg_iff.2 (le_of_lt hzH)
    simp only [Function.comp_apply, sub_im, log_im] at hz
    rw [shiftedMap_im]
    linarith
  · obtain ⟨w, hw⟩ := hB x hx
    exact ⟨w.im - 1, ((continuous_im.tendsto w).comp hw).eventually_const_lt (by linarith)
      |>.mono fun z hz ↦ hz.le⟩

/-- `Im Ψ_p` is unbounded below near `∞` in `ℍ` (given `Ψ_p(ℍ) = Δ_p`, which contains the
right half-plane, and the boundary behaviour of `Ψ_p` on `ℝ`). -/
theorem exists_norm_gt_im_lt {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hB : BoundaryExtensionStatement p W) (hC : ConformalImage p W) (B R : ℝ) :
    ∃ ζ ∈ upperHalfPlane, R < ‖ζ‖ ∧ (shiftedMap p W ζ).im < B := by
  by_contra hcon
  push Not at hcon
  set K : Set ℂ := closedBall 0 R ∩ {z | 0 ≤ z.im}
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const continuous_im)
  have hbdd : ∃ B' : ℝ, ∀ z ∈ K ∩ upperHalfPlane, B' ≤ (shiftedMap p W z).im := by
    refine hKc.induction_on (p := fun s ↦ ∃ B' : ℝ, ∀ z ∈ s ∩ upperHalfPlane,
      B' ≤ (shiftedMap p W z).im) ⟨0, by simp⟩ (fun s t hst ⟨B', hB'⟩ ↦
        ⟨B', fun z hz ↦ hB' z ⟨hst hz.1, hz.2⟩⟩) (fun s t ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ↦
        ⟨min B₁ B₂, fun z hz ↦ hz.1.elim (fun hs ↦ (min_le_left _ _).trans (h₁ z ⟨hs, hz.2⟩))
          (fun ht ↦ (min_le_right _ _).trans (h₂ z ⟨ht, hz.2⟩))⟩) ?_
    intro z₀ hz₀
    have hz₀im : 0 ≤ z₀.im := hz₀.2
    rcases hz₀im.lt_or_eq with hpos | hzero
    · have hcont : ContinuousAt (fun z ↦ (shiftedMap p W z).im) z₀ :=
        continuous_im.continuousAt.comp
          ((hW.differentiableOn_shiftedMap z₀ hpos).differentiableAt
            (isOpen_upperHalfPlane.mem_nhds hpos)).continuousAt
      refine ⟨{z | (shiftedMap p W z₀).im - 1 < (shiftedMap p W z).im},
        mem_nhdsWithin_of_mem_nhds (hcont.eventually_const_lt (by linarith)),
        (shiftedMap p W z₀).im - 1, fun z hz ↦ hz.1.le⟩
    · obtain ⟨B', hB'⟩ := exists_eventually_le_im hW hB z₀.re
      have hz₀eq : ((z₀.re : ℝ) : ℂ) = z₀ := Complex.ext (by simp) (by simpa using hzero)
      rw [hz₀eq, eventually_nhdsWithin_iff] at hB'
      exact ⟨{z | z ∈ upperHalfPlane → B' ≤ (shiftedMap p W z).im},
        mem_nhdsWithin_of_mem_nhds hB', B', fun z hz ↦ hz.1 hz.2⟩
  obtain ⟨B', hB'⟩ := hbdd
  set m := min B B' - 1
  have hw : (1 : ℂ) + (m : ℂ) * I ∈ imageDomain p :=
    mem_imageDomain_of_re_pos (by simp)
  rw [← hC.2] at hw
  obtain ⟨ζ, hζ, hζw⟩ := hw
  have him : (shiftedMap p W ζ).im = m := by rw [hζw]; simp
  rcases lt_or_ge R ‖ζ‖ with hR | hR
  · have := hcon ζ hζ hR
    linarith [min_le_left B B']
  · have hζ' : 0 ≤ ζ.im := le_of_lt hζ
    have := hB' ζ ⟨⟨by simpa using hR, hζ'⟩, hζ⟩
    linarith [min_le_right B B']

/-- `Re Ψ_p(iε) → -∞` as `ε → 0⁺` (from `W_p(z) = log z + o(1)`). -/
theorem tendsto_re_shiftedMap_I_mul {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W) :
    Tendsto (fun ε : ℝ ↦ (shiftedMap p W ((ε : ℂ) * I)).re) (𝓝[>] 0) atBot := by
  have h1 := (continuous_re.tendsto 0).comp
    (hW.tendsto_sub_log.comp tendsto_ofReal_mul_I_nhdsWithin)
  have h2 : Tendsto (fun ε : ℝ ↦ ((W ((ε : ℂ) * I) - Complex.log ((ε : ℂ) * I)).re -
      Real.log (extremalValue p / Real.pi)) + Real.log ε) (𝓝[>] 0) atBot :=
    (h1.sub_const _).add_atBot Real.tendsto_log_nhdsGT_zero
  refine h2.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have hn : ‖(ε : ℂ) * I‖ = ε := by simp [abs_of_pos (show (0 : ℝ) < ε from hε)]
  simp only [sub_re, log_re, hn, shiftedMap, ofReal_re]
  ring

/-! ### The uniqueness argument -/

/-- The core of the proof of Theorem 1.1 for `0 < p < 1` (Section 4): two normalized
primitives `W`, `V` whose shifted maps map `ℍ` onto `Δ_p` and extend continuously to
`ℝ \ {0}` coincide on `ℍ`. The automorphism `T = Ψ_W⁻¹ ∘ Ψ_V` fixes `∞` (else `Im Ψ_V` would be
bounded below near the real point `T⁻¹(∞)` while `Im Ψ_W` is unbounded below near `∞`),
fixes `0` (else `Re Ψ_V(iε)` would stay bounded), and has derivative `1` at `0`. -/
theorem eqOn_of_conformalImage {p : ℝ} {φ ψ W V : ℂ → ℂ} (hE : ConformalEquivalenceInput)
    (hW : IsNormalizedPrimitive p φ W) (hV : IsNormalizedPrimitive p ψ V)
    (hCW : ConformalImage p W) (hCV : ConformalImage p V)
    (hBW : BoundaryExtensionStatement p W) (hBV : BoundaryExtensionStatement p V) :
    EqOn W V upperHalfPlane := by
  obtain ⟨a, b, c, d, hdet, hT⟩ := hE (shiftedMap p W) (shiftedMap p V)
    hW.differentiableOn_shiftedMap hCW.1 hV.differentiableOn_shiftedMap hCV.1
    (hCW.2.trans hCV.2.symm)
  -- Step 1: `T` fixes `∞`, i.e. `c = 0`.
  have hc : c = 0 := by
    by_contra hc
    obtain ⟨B, hBev⟩ := exists_eventually_le_im hV hBV (-d / c)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hBev
    obtain ⟨δ, hδ, hball⟩ := hBev
    obtain ⟨R, hR⟩ := mobius_inv_near hdet hc hδ
    obtain ⟨ζ, hζ, hRζ, hBζ⟩ := exists_norm_gt_im_lt hW hBW hCW B R
    have hz := mobius_mem (by linarith : 0 < d * a - -b * -c) hζ
    have h1 := hball (by rw [dist_eq_norm]; exact hR ζ hζ hRζ) hz
    rw [hT _ hz, mobius_mobius_inv hdet hζ] at h1
    linarith
  subst hc
  have hd : d ≠ 0 := by rintro rfl; simp at hdet
  set α := a / d with hα_def
  set β := b / d with hβ_def
  have hα : 0 < α := by
    have h1 : 0 < a * d := by simpa using hdet
    have h2 : α = a * d / d ^ 2 := by rw [hα_def]; field_simp
    rw [h2]; positivity
  have hT' : ∀ z ∈ upperHalfPlane, shiftedMap p V z = shiftedMap p W (α * z + β) := by
    intro z hz
    rw [hT z hz]
    congr 1
    unfold mobius
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    simp only [hα_def, hβ_def, ofReal_zero, zero_mul, zero_add, ofReal_div]
    field_simp
  have hmemα : ∀ z ∈ upperHalfPlane, (α : ℂ) * z + β ∈ upperHalfPlane := by
    intro z hz
    change 0 < ((α : ℂ) * z + β).im
    have : 0 < z.im := hz
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    positivity
  -- Step 2: `T` fixes `0`, i.e. `β = 0`.
  have hβ : β = 0 := by
    by_contra hβ
    obtain ⟨w, hw⟩ := hBW β hβ
    have hcurve : Tendsto (fun ε : ℝ ↦ (α : ℂ) * ((ε : ℂ) * I) + β) (𝓝[>] 0)
        (𝓝[upperHalfPlane] (β : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦
        hmemα _ (ofReal_mul_I_mem_upperHalfPlane hε)⟩
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun ε : ℝ ↦ (α : ℂ) * ((ε : ℂ) * I) + β := by fun_prop
      simpa using this.tendsto 0
    have h1 : Tendsto (fun ε : ℝ ↦ (shiftedMap p V ((ε : ℂ) * I)).re) (𝓝[>] 0) (𝓝 w.re) := by
      refine ((continuous_re.tendsto w).comp (hw.comp hcurve)).congr'
        (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      simp only [Function.comp_apply]
      rw [hT' _ (ofReal_mul_I_mem_upperHalfPlane hε)]
    exact not_tendsto_nhds_of_tendsto_atBot (tendsto_re_shiftedMap_I_mul hV) _ h1
  -- Step 3: `T` has derivative `1` at `0`, i.e. `α = 1`.
  have hVW : ∀ z ∈ upperHalfPlane, V z = W (α * z) := by
    intro z hz
    have := hT' z hz
    rw [hβ, ofReal_zero, add_zero] at this
    simpa [shiftedMap] using this
  have hlogα : Real.log α = 0 := by
    have hscale : Tendsto (fun z : ℂ ↦ (α : ℂ) * z) (𝓝[upperHalfPlane] 0)
        (𝓝[upperHalfPlane] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun z : ℂ ↦ (α : ℂ) * z := by fun_prop
        simpa using this.tendsto 0
      · simpa [hβ] using hmemα z hz
    have h1 := hW.tendsto_sub_log.comp hscale
    have h2 := hV.tendsto_sub_log
    have h3 : Tendsto (fun z ↦ (V z - Complex.log z) - (W (α * z) - Complex.log (α * z)))
        (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      simpa using h2.sub h1
    have h4 : Tendsto (fun _ : ℂ ↦ ((Real.log α : ℝ) : ℂ)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      refine h3.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hz)
      rw [hVW z hz, log_ofReal_mul hα hz0]
      ring
    have := nhdsWithin_upperHalfPlane_zero_neBot
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds h4
  have hα1 : α = 1 := by
    rcases Real.log_eq_zero.1 hlogα with h | h | h
    · linarith
    · exact h
    · linarith
  intro z hz
  rw [hVW z hz, hα1, ofReal_one, one_mul]

/-- `W_p` determines `φ_p`: if two extremal functions have normalized primitives that agree
on `ℍ`, then `G_p = G_{p,ψ}` (from `W' = 𝓜_p / G_p` and `𝓜_p ≠ 0`), hence `φ^p = ψ^p` on `ℍ` by
(3.14), hence `log φ = log ψ` (the difference of the branches is a constant in `2πiℤ/p`
tending to `0` at the origin), and `φ = ψ` by the identity theorem. -/
theorem eq_of_eqOn_normalizedPrimitive {p : ℝ} (hp : p ≠ 0) (hM : extremalValue p ≠ 0)
    {φ ψ W V : ℂ → ℂ} (hφ : Differentiable ℂ φ) (hψ : Differentiable ℂ ψ)
    (hW : IsNormalizedPrimitive p φ W) (hV : IsNormalizedPrimitive p ψ V)
    (hPW : PowerIdentity p φ W) (hPV : PowerIdentity p ψ V) (h : EqOn W V upperHalfPlane) :
    φ = ψ := by
  have hG : ∀ z ∈ upperHalfPlane, cauchyG p φ z = cauchyG p ψ z := by
    intro z hz
    have hev : W =ᶠ[𝓝 z] V := eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hz) h
    have h1 := (hW.hasDerivAt z hz).deriv
    have h2 := (hV.hasDerivAt z hz).deriv
    have h3 : (extremalValue p : ℂ) * (cauchyG p φ z)⁻¹ =
        (extremalValue p : ℂ) * (cauchyG p ψ z)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← h1, ← h2, hev.deriv_eq]
    exact inv_injective (mul_left_cancel₀ (by exact_mod_cast hM) h3)
  obtain ⟨L, hL, hLW⟩ := hPW
  obtain ⟨K, hK, hKV⟩ := hPV
  set g : ℂ → ℂ := fun z ↦ p * L z - p * K z with hg
  have hgd : DifferentiableOn ℂ g upperHalfPlane :=
    (hL.differentiableOn.const_mul _).sub (hK.differentiableOn.const_mul _)
  have hexp : ∀ z ∈ upperHalfPlane, Complex.exp (g z) = 1 := by
    intro z hz
    have : Complex.exp (p * L z) = Complex.exp (p * K z) := by
      rw [hLW z hz, hKV z hz, hG z hz, h hz]
    rw [hg, Complex.exp_sub, this, div_self (Complex.exp_ne_zero _)]
  have hderiv : EqOn (deriv g) 0 upperHalfPlane := by
    intro z hz
    have hgz := (hgd z hz).differentiableAt (isOpen_upperHalfPlane.mem_nhds hz)
    have h1 := hgz.hasDerivAt.cexp
    have hev : (fun w ↦ Complex.exp (g w)) =ᶠ[𝓝 z] fun _ ↦ 1 :=
      eventually_of_mem (isOpen_upperHalfPlane.mem_nhds hz) hexp
    have h2 : Complex.exp (g z) * deriv g z = 0 := by
      rw [← h1.deriv, hev.deriv_eq, deriv_const]
    simpa [Complex.exp_ne_zero] using h2
  have hconst : ∀ z ∈ upperHalfPlane, g z = g I := fun z hz ↦
    isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane hgd
      hderiv hz (show (0 : ℝ) < I.im by simp)
  have hlim : Tendsto g (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have := (hL.tendsto_zero.const_mul (p : ℂ)).sub (hK.tendsto_zero.const_mul (p : ℂ))
    simpa [hg] using this
  have hgI : g I = 0 := by
    have := nhdsWithin_upperHalfPlane_zero_neBot
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun z hz ↦ (hconst z hz).symm)) hlim
  have hLK : ∀ z ∈ upperHalfPlane, L z = K z := by
    intro z hz
    have h0 : (p : ℂ) * (L z - K z) = 0 := by
      have := (hconst z hz).trans hgI
      simpa [hg, mul_sub] using this
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hp')
  have heq : ∀ z ∈ upperHalfPlane, φ z = ψ z := fun z hz ↦ by
    rw [← hL.exp_eq z hz, ← hK.exp_eq z hz, hLK z hz]
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hφ.analyticAt z)
    (fun z _ ↦ hψ.analyticAt z) (z₀ := I)
    (eventually_of_mem (isOpen_upperHalfPlane.mem_nhds (show (0 : ℝ) < I.im by simp)) heq)

/-! ### Theorem 1.1 -/

/-- Theorem 1.1 (`thm:uniqueness`): for every `p > 0` the extremal function is unique.
Existence and the case `p ≥ 1` are external inputs [Levin–Lubinsky]; the case `0 < p < 1` is
`eqOn_of_conformalImage` and `eq_of_eqOn_normalizedPrimitive`, applied to the data of §3. -/
theorem uniqueExtremal_of_inputs {p : ℝ} (hp : 0 < p)
    (hex : ExtremalExistenceInput p) (hge : 1 ≤ p → UniquenessOneLeInput p)
    (hlt : p < 1 → ConformalDataStatement p) (hE : ConformalEquivalenceInput) :
    UniqueExtremal p := by
  obtain ⟨φ, hφ⟩ := hex
  refine ⟨φ, hφ, fun ψ hψ ↦ ?_⟩
  rcases le_or_gt 1 p with h1 | h1
  · exact hge h1 ψ φ hψ hφ
  · obtain ⟨W, hW, hPW, hCW, hBW⟩ := hlt h1 φ hφ
    obtain ⟨V, hV, hPV, hCV, hBV⟩ := hlt h1 ψ hψ
    exact (eq_of_eqOn_normalizedPrimitive hp.ne' (hφ.extremalValue_pos hp).ne' hφ.1.1.1.1
      hψ.1.1.1.1 hW hV hPW hPV
      (eqOn_of_conformalImage hE hW hV hCW hCV hBW hBV)).symm

/-! ### The symmetries (4.2) and (4.4) -/

/-- Second identity of (4.2): `G_p(-conj z) = -conj G_p(z)`, for every `z`, when `|φ|` is even on
`ℝ`. -/
theorem cauchyG_neg_conj {p : ℝ} {φ : ℂ → ℂ} (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖)
    (z : ℂ) : cauchyG p φ (-(starRingEnd ℂ) z) = -(starRingEnd ℂ) (cauchyG p φ z) := by
  unfold cauchyG
  have h1 : (∫ x : ℝ, ((x : ℂ) * ((‖φ (x : ℂ)‖ ^ p : ℝ) : ℂ)) / ((x : ℂ) - -(starRingEnd ℂ) z)) =
      ∫ x : ℝ, (starRingEnd ℂ) (((x : ℂ) * ((‖φ (x : ℂ)‖ ^ p : ℝ) : ℂ)) / ((x : ℂ) - z)) := by
    rw [← integral_neg_eq_self (fun x : ℝ ↦
      ((x : ℂ) * ((‖φ (x : ℂ)‖ ^ p : ℝ) : ℂ)) / ((x : ℂ) - -(starRingEnd ℂ) z)) volume]
    congr 1
    ext x
    simp only [ofReal_neg, hφ x, map_div₀, map_mul, conj_ofReal, map_sub]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring
  rw [h1, integral_conj, map_mul]
  ring

/-- `conj (log (-conj z)) = log z - iπ` on `ℍ`. -/
theorem conj_log_neg_conj {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (starRingEnd ℂ) (Complex.log (-(starRingEnd ℂ) z)) = Complex.log z - Real.pi * I := by
  have hz' : 0 < z.im := hz
  have hneg : (-z).im < 0 := by simpa using hz'
  have harg : (-z).arg ≠ Real.pi := fun h ↦ by
    have := arg_neg_iff.2 hneg
    rw [h] at this
    linarith [Real.pi_pos]
  rw [show -(starRingEnd ℂ) z = (starRingEnd ℂ) (-z) by simp, log_conj _ harg, conj_conj]
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz']

/-- First symmetry of `W_p` behind (4.2): if `|φ|` is even on `ℝ`, then
`W_p(-conj z) = conj W_p(z) + iπ` on `ℍ`. Indeed `conj W_p(-conj z) + iπ` is another normalized
primitive of `𝓜_p / G_p`. -/
theorem normalizedPrimitive_neg_conj {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    W (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (W z) + Real.pi * I := by
  set Vf : ℂ → ℂ := fun z ↦ (starRingEnd ℂ) (W (-(starRingEnd ℂ) z)) + Real.pi * I with hVf
  have hmem : ∀ z ∈ upperHalfPlane, -(starRingEnd ℂ) z ∈ upperHalfPlane := by
    intro z hz
    change 0 < (-(starRingEnd ℂ) z).im
    have : 0 < z.im := hz
    simpa using this
  have hderiv : ∀ z ∈ upperHalfPlane,
      HasDerivAt Vf ((extremalValue p : ℂ) / cauchyG p φ z) z := by
    intro z hz
    have h1 := (hW.hasDerivAt _ (hmem z hz)).comp ((starRingEnd ℂ) z) (hasDerivAt_neg _)
    have h2 := (h1.conj_conj).add_const ((Real.pi : ℂ) * I)
    rw [conj_conj] at h2
    have h3 : HasDerivAt Vf ((starRingEnd ℂ) ((extremalValue p : ℂ) /
        cauchyG p φ (-(starRingEnd ℂ) z) * -1)) z := h2
    convert h3 using 1
    rw [map_mul, map_div₀, conj_ofReal, cauchyG_neg_conj hφ, map_neg, conj_conj, map_neg,
      map_one]
    ring
  have hd : DifferentiableOn ℂ (fun z ↦ Vf z - W z) upperHalfPlane := fun z hz ↦
    ((hderiv z hz).differentiableAt.sub (hW.hasDerivAt z hz).differentiableAt)
      |>.differentiableWithinAt
  have h0 : EqOn (deriv fun z ↦ Vf z - W z) 0 upperHalfPlane := by
    intro z hz
    have := ((hderiv z hz).sub (hW.hasDerivAt z hz)).deriv
    rw [sub_self] at this
    exact this
  have hconst : ∀ z ∈ upperHalfPlane, Vf z - W z = Vf I - W I := fun z hz ↦
    isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane hd h0 hz
      (show (0 : ℝ) < I.im by simp)
  have hrefl : Tendsto (fun z : ℂ ↦ -(starRingEnd ℂ) z) (𝓝[upperHalfPlane] 0)
      (𝓝[upperHalfPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun z : ℂ ↦ -(starRingEnd ℂ) z := by fun_prop
    simpa using this.tendsto 0
  have hlim : Tendsto (fun z ↦ Vf z - W z) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h1 := ((continuous_conj.tendsto 0).comp (hW.tendsto_sub_log.comp hrefl)).sub
      hW.tendsto_sub_log
    simp only [map_zero, sub_zero] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    simp only [Function.comp_apply, map_sub, hVf, conj_log_neg_conj hz]
    ring
  have hI : Vf I - W I = 0 := by
    have := nhdsWithin_upperHalfPlane_zero_neBot
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun z hz ↦ (hconst z hz).symm)) hlim
  have h := (hconst z hz).trans hI
  rw [sub_eq_zero, hVf] at h
  have h' := congr_arg (starRingEnd ℂ) h
  simp only [map_add, conj_conj, map_mul, conj_ofReal, conj_I] at h'
  linear_combination h'

/-- Third identity of (4.2): `Ψ_p(-conj z) = conj Ψ_p(z) + iπ` on `ℍ`, when `|φ|` is even
on `ℝ`. -/
theorem shiftedMap_neg_conj {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    shiftedMap p W (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (shiftedMap p W z) + Real.pi * I := by
  simp only [shiftedMap, normalizedPrimitive_neg_conj hW hφ hz, map_sub, conj_ofReal]
  ring

/-- (4.4) (`eq:L-axis`): `Im Ψ_p(iy) = π/2` for `y > 0`, when `|φ|` is even on `ℝ`.
This follows from the symmetry (4.2) of `Ψ_p` alone. -/
theorem im_shiftedMap_I_mul {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) {y : ℝ} (hy : 0 < y) :
    (shiftedMap p W ((y : ℂ) * I)).im = Real.pi / 2 := by
  have h := shiftedMap_neg_conj hW hφ (ofReal_mul_I_mem_upperHalfPlane hy)
  have hy' : -(starRingEnd ℂ) ((y : ℂ) * I) = (y : ℂ) * I := by simp
  rw [hy'] at h
  have := congr_arg Complex.im h
  simp only [add_im, conj_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
    mul_zero, add_zero] at this
  linarith

/-- (4.4) in the form of the interface `ImagAxisPhaseStatement`, when `|φ|` is even on `ℝ`
(`im_shiftedMap_I_mul`). -/
theorem imagAxisPhase_of_even {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖) : ImagAxisPhaseStatement p W :=
  fun _ hy ↦ im_shiftedMap_I_mul hW hφ hy

/-! ### Further statements of Section 4 -/

/-- External input (Hadamard factorization, even case) [Levin, *Lectures on entire functions*,
Lecture 4; Boas, *Entire functions*, Thm. 2.10.1]: an even entire function of exponential
type with `f(0) = 1`, whose zeros are real and simple and whose positive zeros are enumerated
by `τ`, is the paired product `∏ (1 - z² / τ_n²)`. -/
def HadamardEvenInput : Prop :=
  ∀ (f : ℂ → ℂ) (σ : ℝ) (τ : ℕ → ℝ), HasExpTypeLE f σ → (∀ z, f (-z) = f z) → f 0 = 1 →
    RealSimpleZeros f → ZeroEnumeration f τ →
    ∀ z, HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((τ (n + 1) : ℝ) : ℂ) ^ 2) (f z)

/-- (4.1) (`eq:paired-product`): `φ_p(z) = ∏_{n ≥ 1} (1 - z² / τ_n²)`. -/
def PairedProductStatement (φ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ z, HasProd (fun n : ℕ ↦ 1 - z ^ 2 / ((τ (n + 1) : ℝ) : ℂ) ^ 2) (φ z)

/-- (4.1) from the Hadamard factorization, for an even extremal function with real simple
zeros. -/
theorem pairedProduct_of_hadamard {p : ℝ} {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hH : HadamardEvenInput)
    (hφ : IsExtremal p φ) (heven : ∀ z, φ (-z) = φ z) (hz : RealSimpleZeros φ)
    (hτ : ZeroEnumeration φ τ) : PairedProductStatement φ τ :=
  hH φ Real.pi τ hφ.1.1.1 heven hφ.1.2 hz hτ

/-- First identity of (4.2) (`eq:origin-symmetry`): `G_p(z) = 𝓜_p z + iπ z² + O(z³)` as
`z → 0` in `ℍ`. The coefficient `iπ` is `iπ |φ_p(0)|^p + PV ∫ |φ_p|^p / x`, the second term
vanishing because `φ_p` is even; the `O(z³)` uses the analytic continuation of Lemma 3.3.
As written it quantifies over an arbitrary `φ`; it is to be proved for `0 < p`, `φ` extremal
and even (`IsExtremal p φ`, `φ (-z) = φ z`). -/
def CauchyGExpansionStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ z ∈ upperHalfPlane, ‖z‖ < δ →
    ‖cauchyG p φ z - ((extremalValue p : ℂ) * z + Real.pi * I * z ^ 2)‖ ≤ C * ‖z‖ ^ 3

/-- The sentence after (4.4): `Ψ_p` maps the first quadrant onto
`Δ_p ∩ {u + iv : v < π/2}`. It follows from Theorem 3.6, the symmetry (4.2) of `Ψ_p` and
the normalization at `0`. -/
def FirstQuadrantStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  shiftedMap p W '' {z : ℂ | 0 < z.re ∧ 0 < z.im} = imageDomain p ∩ {w | w.im < Real.pi / 2}

/-- The sentence after (4.4), proved: if `|φ|` is even on `ℝ` and `Ψ_p` maps `ℍ` conformally
onto `Δ_p`, then `Ψ_p` maps the first quadrant onto `Δ_p ∩ {v < π/2}`. By the symmetry (4.2),
`Ψ_p(z)` lies on `v = π/2` only for `Re z = 0`; the first quadrant is connected and contains
points `ε(1 + i)` with `Im Ψ_p ≈ arg (1 + i) < π/2`. -/
theorem firstQuadrant_of_conformalImage {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hφ : ∀ x : ℝ, ‖φ (-(x : ℂ))‖ = ‖φ (x : ℂ)‖)
    (hC : ConformalImage p W) : FirstQuadrantStatement p W := by
  set Q : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im}
  have hQH : Q ⊆ upperHalfPlane := fun z hz ↦ hz.2
  have hQc : IsPreconnected Q :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hrefl : ∀ z ∈ upperHalfPlane, -(starRingEnd ℂ) z ∈ upperHalfPlane := by
    intro z hz
    change 0 < (-(starRingEnd ℂ) z).im
    have : 0 < z.im := hz
    simpa using this
  -- off the imaginary axis, `Ψ_p` avoids the line `v = π/2`
  have hne : ∀ z ∈ upperHalfPlane, z.re ≠ 0 → (shiftedMap p W z).im ≠ Real.pi / 2 := by
    intro z hz hre him
    have h1 := shiftedMap_neg_conj hW hφ hz
    have h2 : (starRingEnd ℂ) (shiftedMap p W z) + Real.pi * I = shiftedMap p W z := by
      apply Complex.ext
      · simp
      · simp only [add_im, conj_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
          mul_zero, add_zero]
        linarith
    have h3 := congr_arg Complex.re (hC.1 (hrefl z hz) hz (h1.trans h2))
    simp only [neg_re, conj_re] at h3
    exact hre (by linarith)
  -- a point of the first quadrant with `Im Ψ_p < π/2`
  have hex : ∃ z₁ ∈ Q, (shiftedMap p W z₁).im < Real.pi / 2 := by
    have ha : (1 + I).arg < Real.pi / 2 := arg_lt_pi_div_two_iff.2 (Or.inl (by simp))
    have hcurve : Tendsto (fun ε : ℝ ↦ (ε : ℂ) * (1 + I)) (𝓝[>] 0)
        (𝓝[upperHalfPlane] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ ?_⟩
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have : Continuous fun ε : ℝ ↦ (ε : ℂ) * (1 + I) := by fun_prop
        simpa using this.tendsto 0
      · change 0 < ((ε : ℂ) * (1 + I)).im
        simpa using hε
    have hlim : Tendsto (fun ε : ℝ ↦ (W ((ε : ℂ) * (1 + I))).im) (𝓝[>] 0)
        (𝓝 (1 + I).arg) := by
      have h := ((continuous_im.tendsto 0).comp (hW.tendsto_sub_log.comp hcurve)).add_const
        (1 + I).arg
      rw [zero_im, zero_add] at h
      refine h.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
      simp only [Function.comp_apply, sub_im, log_im, arg_real_mul _ hε]
      ring
    obtain ⟨ε, hε, hlt⟩ := ((eventually_nhdsWithin_of_forall fun _ h ↦ h).and
      (hlim.eventually (gt_mem_nhds ha))).exists
    refine ⟨(ε : ℂ) * (1 + I), ⟨?_, ?_⟩, by simpa using hlt⟩
    · simpa using (hε : (0 : ℝ) < ε)
    · simpa using (hε : (0 : ℝ) < ε)
  -- hence `Im Ψ_p < π/2` on the whole first quadrant
  have hlt : ∀ z ∈ Q, (shiftedMap p W z).im < Real.pi / 2 := by
    obtain ⟨z₁, hz₁, h₁⟩ := hex
    intro z hz
    by_contra hge
    push Not at hge
    have hcont : ContinuousOn (fun z ↦ (shiftedMap p W z).im) Q :=
      continuous_im.comp_continuousOn (hW.differentiableOn_shiftedMap.continuousOn.mono hQH)
    obtain ⟨z₂, hz₂, h₂⟩ := hQc.intermediate_value hz₁ hz hcont ⟨h₁.le, hge⟩
    exact hne z₂ (hQH hz₂) hz₂.1.ne' h₂
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, hlt z hz⟩
    rw [← hC.2]
    exact mem_image_of_mem _ (hQH hz)
  · rintro ⟨hw, hwim⟩
    rw [← hC.2] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    change (shiftedMap p W z).im < Real.pi / 2 at hwim
    rcases lt_trichotomy z.re 0 with hre | hre | hre
    · have hz' : -(starRingEnd ℂ) z ∈ Q := ⟨by simp; linarith, hrefl z hz⟩
      have h := hlt _ hz'
      rw [shiftedMap_neg_conj hW hφ hz] at h
      simp only [add_im, conj_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
        mul_zero, add_zero] at h
      linarith
    · have hz' : z = ((z.im : ℝ) : ℂ) * I := Complex.ext (by simp [hre]) (by simp)
      have h := im_shiftedMap_I_mul hW hφ (y := z.im) hz
      rw [← hz'] at h
      linarith
    · exact ⟨z, ⟨hre, hz⟩, rfl⟩

end PWExtremals
