/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseRealBoundary
public import PWExtremals.Proofs.IntegerCaseHerglotzPeriodic
public import PWExtremals.Proofs.IntegerCaseHerglotzMeasure

/-!
# Boundary behaviour of `μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` (Section 9, integer case)

For `2/p = N ∈ ℕ`, `Σ_p ⊆ Δ_p` and `μ_p(z) = Ψ_p⁻¹(Υ_p(z - c))`, `c = 1/p - 1/2 = (N - 1)/2`,
is a univalent self-map of `ℍ` (tex 1321–1323). This file proves its boundary behaviour
`IntegerCaseHerglotzAux.BoundaryData c μ_p`, which the source uses without proof (tex 1324–1329:
continuation across `|x| > c`, the density `Im μ_p(x)` on `[-c, c]` and its evenness), and the
boundary identity `μ_p(s_n) = τ_n` (tex 1323). The points `ζ = x - c` of the real axis fall into
the following classes.

* `ζ ∈ (n, n + 1)`, `n ≥ 0`: `Υ_p(ζ)` is a point of the arc of `∂S_n^+ ⊆ ∂Δ_p`, the boundary
  value of `Ψ_p` at a point of `(τ_n, τ_{n+1})`; the boundary correspondence of `Ψ_p` gives a
  real limit (`Setup.tendsto_psiInv_of_boundary`).
* `ζ ∈ (n, n + 1)`, `-N < n < 0`: `Υ_p(ζ)` is a point of an arc of a pocket inside `Δ_p`; the
  limit lies in `ℍ` (`Setup.tendsto_psiInv_of_interior`).
* `ζ = n ≥ 1`: `μ_p(z) → τ_n` by a crosscut argument in the plane of `Ψ_p`, mirror image of the
  one for `ϱ_p(τ_n) = n` (`PhaseRealBoundaryAux.tendsto_phase_zero`, which seeds it).
* `ζ = n`, `1 - N < n < 0` (then `p < 1`): `Υ_p(n)` is a corner inside `Δ_p`.
* `ζ = 0`: for `p < 1`, `Υ_p(0)` is a regular point of the arc of `∂S_0^+`; for `p ≥ 1`
  (`p = 1` or `p = 2`), `Re Υ_p → -∞` and `μ_p → 0`, by a crosscut argument with the small
  semicircles at `0`, on which `Ψ_p(z) = log z + O(1)`.
* `ζ ≤ 1 - N`: by the symmetry `μ_p(-conj z) = -conj μ_p(z)`.

The data of §3 for `Ψ_p` enter through `Setup`.
-/

@[expose] public noncomputable section

namespace PWExtremals.IntegerCaseHerglotzAux

open MeasureTheory Complex Set Filter Topology Metric PeriodicBoundaryAux PeriodicMapAux
  PhaseRealBoundaryAux

/-- The inverse `Ψ_p⁻¹` of `Ψ_p`, with values in `ℍ` (meaningful on `Δ_p`). -/
def psiInv (p : ℝ) (W : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn (shiftedMap p W) upperHalfPlane

/-- The map `μ_p(z) = Ψ_p⁻¹(Υ_p(z - c))`, `c = 1/p - 1/2`, of §9. -/
def muMap (p : ℝ) (W Υ : ℂ → ℂ) (z : ℂ) : ℂ :=
  psiInv p W (Υ (z - (herglotzHalfWidth p : ℝ)))

/-- The standing data of §9 in the integer case `pN = 2`: an even extremal function `φ` with
zeros `τ`, the conformal maps `Ψ_p` (through `W`) and `Υ_p` with `Σ_p ⊆ Δ_p`, and the boundary
data of §3 for `Ψ_p` (the boundary relation (3.15), the interval relation `V_p + θ_p = -πpn`,
the boundary curves (3.17)–(3.18) and Lemma 3.5 at the zeros). -/
structure Setup (p : ℝ) (N : ℕ) (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop where
  pos : 0 < p
  resonance : p * N = 2
  extremal : IsExtremal p φ
  even : ∀ z, φ (-z) = φ z
  zeros : ZeroEnumeration φ τ
  primitive : IsNormalizedPrimitive p φ W
  conformal : ConformalImage p W
  periodic : IsPeriodicPrimitive p Υ
  image : PeriodicImage p Υ
  subset : periodicDomain p ⊆ imageDomain p
  relation : BoundaryRelationStatement p φ W
  positive : PositiveIntervalStatement p φ W τ
  curve : BoundaryCurveStatement p W τ τ
  zeroArg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t

section Setup

variable {p : ℝ} {N : ℕ} {φ W Υ : ℂ → ℂ} {τ : ℕ → ℝ}

/-! ### The inverse of `Ψ_p` and the map `μ_p` -/

/-- `Υ_p(ℍ) ⊆ Δ_p`. -/
theorem Setup.upsilon_mem (S : Setup p N φ W Υ τ) {ζ : ℂ} (hζ : ζ ∈ upperHalfPlane) :
    Υ ζ ∈ imageDomain p :=
  S.subset (S.image.2 ▸ mem_image_of_mem Υ hζ)

/-- `Ψ_p⁻¹` maps `Δ_p` into `ℍ`. -/
theorem Setup.psiInv_mem (S : Setup p N φ W Υ τ) {v : ℂ} (hv : v ∈ imageDomain p) :
    psiInv p W v ∈ upperHalfPlane :=
  Function.invFunOn_mem (PhaseQuadrantAux.exists_preimage S.conformal hv)

/-- `Ψ_p(Ψ_p⁻¹ v) = v` on `Δ_p`. -/
theorem Setup.psi_psiInv (S : Setup p N φ W Υ τ) {v : ℂ} (hv : v ∈ imageDomain p) :
    shiftedMap p W (psiInv p W v) = v :=
  Function.invFunOn_eq (PhaseQuadrantAux.exists_preimage S.conformal hv)

/-- `Ψ_p` maps `ℍ` into `Δ_p`. -/
theorem Setup.psi_mem (S : Setup p N φ W Υ τ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    shiftedMap p W z ∈ imageDomain p :=
  S.conformal.2 ▸ mem_image_of_mem _ hz

/-- `Ψ_p⁻¹(Ψ_p z) = z` on `ℍ`. -/
theorem Setup.psiInv_psi (S : Setup p N φ W Υ τ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    psiInv p W (shiftedMap p W z) = z :=
  S.conformal.1 (S.psiInv_mem (S.psi_mem hz)) hz (S.psi_psiInv (S.psi_mem hz))

/-- `Ψ_p⁻¹` is continuous on `Δ_p`. -/
theorem Setup.continuousAt_psiInv (S : Setup p N φ W Υ τ) {v : ℂ} (hv : v ∈ imageDomain p) :
    ContinuousAt (psiInv p W) v :=
  (PhaseQuadrantAux.hasDerivAt_invFunOn S.pos S.extremal S.primitive S.conformal hv).continuousAt

/-- The boundary correspondence of `Ψ_p`. -/
theorem Setup.boundaryCorrespondence (S : Setup p N φ W Υ τ) :
    HasBoundaryCorrespondence (shiftedMap p W) :=
  shiftedMapBoundaryCorrespondence p φ W S.pos S.extremal S.primitive S.conformal

/-- `z - c ∈ ℍ` for `z ∈ ℍ` and real `c`. -/
theorem sub_ofReal_mem {z : ℂ} (hz : z ∈ upperHalfPlane) (c : ℝ) :
    z - (c : ℂ) ∈ upperHalfPlane := by
  change 0 < (z - (c : ℂ)).im
  have : 0 < z.im := hz
  simpa using this

/-- The real translation `z ↦ z - c` maps `𝓝[ℍ] x` to `𝓝[ℍ] (x - c)`. -/
theorem tendsto_sub_ofReal (x c : ℝ) :
    Tendsto (fun z : ℂ ↦ z - (c : ℂ)) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝[upperHalfPlane] ((x - c : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦
    sub_ofReal_mem hz c⟩
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous fun z : ℂ ↦ z - (c : ℂ) := by fun_prop
  simpa using this.tendsto (x : ℂ)

/-- `μ_p` maps `ℍ` into `ℍ`. -/
theorem Setup.muMap_mem (S : Setup p N φ W Υ τ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    muMap p W Υ z ∈ upperHalfPlane :=
  S.psiInv_mem (S.upsilon_mem (sub_ofReal_mem hz _))

/-- `μ_p` is holomorphic on `ℍ`. -/
theorem Setup.differentiableOn_muMap (S : Setup p N φ W Υ τ) :
    DifferentiableOn ℂ (muMap p W Υ) upperHalfPlane := by
  intro z hz
  have hz' := sub_ofReal_mem hz (herglotzHalfWidth p)
  have h1 := (PhaseQuadrantAux.hasDerivAt_invFunOn S.pos S.extremal S.primitive S.conformal
    (S.upsilon_mem hz')).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Υ (z - (herglotzHalfWidth p : ℝ))) z :=
    (S.periodic.hasDerivAt _ hz').differentiableAt.comp z (differentiableAt_id.sub_const _)
  exact (DifferentiableAt.comp z h1 h2).differentiableWithinAt

/-! ### Transfer of limits from `Υ_p` to `Ψ_p⁻¹ ∘ Υ_p` -/

/-- If `Υ_p(ζ) → w ∈ Δ_p` along a filter, then `Ψ_p⁻¹(Υ_p(ζ)) → Ψ_p⁻¹(w) ∈ ℍ`. -/
theorem Setup.tendsto_psiInv_of_interior (S : Setup p N φ W Υ τ) {l : Filter ℂ} {w : ℂ}
    (hw : w ∈ imageDomain p) (hΥ : Tendsto Υ l (𝓝 w)) :
    Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) l (𝓝 (psiInv p W w)) :=
  (S.continuousAt_psiInv hw).tendsto.comp hΥ

/-- If `Υ_p(ζ) → w` as `ζ → ζ₀` in `ℍ` and `w` is the boundary value of `Ψ_p` at the real
point `y`, then `Ψ_p⁻¹(Υ_p(ζ)) → y` (boundary correspondence of `Ψ_p`). -/
theorem Setup.tendsto_psiInv_of_boundary (S : Setup p N φ W Υ τ) {ζ₀ : ℂ} {y : ℝ} {w : ℂ}
    (hΥ : Tendsto Υ (𝓝[upperHalfPlane] ζ₀) (𝓝 w))
    (hΨ : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (y : ℂ)) (𝓝 w)) :
    Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] ζ₀) (𝓝 (y : ℂ)) := by
  classical
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  set z : ℕ → ℂ := fun k ↦ if u k ∈ upperHalfPlane then psiInv p W (Υ (u k)) else I
  have hzH : ∀ k, z k ∈ upperHalfPlane := fun k ↦ by
    by_cases h : u k ∈ upperHalfPlane
    · simp only [z, h, ↓reduceIte]
      exact S.psiInv_mem (S.upsilon_mem h)
    · simp only [z, h, ↓reduceIte]
      change 0 < I.im
      simp
  have hev : ∀ᶠ k in atTop, u k ∈ upperHalfPlane := hu.eventually self_mem_nhdsWithin
  have heq : ∀ᶠ k in atTop, z k = psiInv p W (Υ (u k)) := hev.mono fun k hk ↦ by simp [z, hk]
  have hΨz : Tendsto (fun k ↦ shiftedMap p W (z k)) atTop (𝓝 w) := by
    refine (hΥ.comp hu).congr' ?_
    filter_upwards [hev] with k hk
    simp only [Function.comp, z, hk, ↓reduceIte]
    exact (S.psi_psiInv (S.upsilon_mem hk)).symm
  exact (S.boundaryCorrespondence y w (tendsto_vertical_of_tendsto_nhdsWithin hΨ) z hzH
    hΨz).congr' heq

/-- **Regular points on the right.** For `ζ₀ ∈ (n, n + 1)`, `n ≥ 0`, `Ψ_p⁻¹(Υ_p(ζ))` has a real
limit as `ζ → ζ₀` in `ℍ`, a point of `(τ_n, τ_{n+1})`. -/
theorem Setup.exists_tendsto_psiInv_arc (S : Setup p N φ W Υ τ) (n : ℕ) {ζ₀ : ℝ}
    (hζ₀ : ζ₀ ∈ Ioo (n : ℝ) (n + 1)) :
    ∃ y ∈ Ioo (τ n) (τ (n + 1)),
      Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (ζ₀ : ℂ)) (𝓝 (y : ℂ)) := by
  have hζ₀' : ζ₀ ∈ Ioo (((n : ℤ) : ℝ)) (((n : ℤ) : ℝ) + 1) := by simpa using hζ₀
  have hθ := boundaryArgP_mem_periodicArcRange S.pos hζ₀'
  obtain ⟨y, hy, hΨ⟩ := exists_arc_preimage S.zeros S.relation S.curve n
    ⟨(arcStart_le p n).trans_lt hθ.1, hθ.2⟩
  exact ⟨y, hy, S.tendsto_psiInv_of_boundary (tendsto_upsilon_arcPoint S.pos S.periodic hζ₀') hΨ⟩

/-- **Regular points inside.** For `ζ₀ ∈ (n, n + 1)`, `-N < n < 0`, `Ψ_p⁻¹(Υ_p(ζ))` has a limit
in `ℍ` as `ζ → ζ₀` in `ℍ`. -/
theorem Setup.exists_tendsto_psiInv_inner (S : Setup p N φ W Υ τ) {n : ℤ} (hn0 : n < 0)
    (hnN : -N < n) {ζ₀ : ℝ} (hζ₀ : ζ₀ ∈ Ioo (n : ℝ) (n + 1)) :
    ∃ L ∈ upperHalfPlane,
      Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (ζ₀ : ℂ)) (𝓝 L) := by
  have hw := arcPoint_mem_imageDomain S.pos S.resonance hn0 hnN
    (boundaryArgP_mem_periodicArcRange S.pos hζ₀)
  exact ⟨_, S.psiInv_mem hw,
    S.tendsto_psiInv_of_interior hw (tendsto_upsilon_arcPoint S.pos S.periodic hζ₀)⟩

/-! ### The integer points `n ≥ 1`: `μ_p(s_n) = τ_n` -/

/-- The tip preimage `a_p ∈ (0, τ_1)`: `Ψ_p(a_p + i0) = -iπ/2`. -/
theorem Setup.exists_tip (S : Setup p N φ W Υ τ) :
    ∃ a ∈ Ioo (τ 0) (τ (0 + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) := by
  have hπ := Real.pi_pos
  have hm : 0 < min 1 p := lt_min one_pos S.pos
  obtain ⟨a, ha, h⟩ := exists_arc_preimage S.zeros S.relation S.curve 0 (θ := Real.pi / 2)
    ⟨by simp only [arcStart, ↓reduceIte]; positivity, by nlinarith⟩
  refine ⟨a, ha, ?_⟩
  convert h using 2
  apply Complex.ext <;> simp

/-- **The zeros.** `Ψ_p⁻¹(Υ_p(ζ)) → τ_n` as `ζ → n` in `ℍ`, for every `n = k + 1 ≥ 1` and every
`p`: the boundary identity `μ_p(s_n) = τ_n` (tex 1323). Crosscut argument in the plane of
`Ψ_p` with the semicircles `|w - τ_n| = r`: their images under `Ψ_p` lie in `Σ_p` (Lemma 6.3),
with end values on the arcs of `∂S_{n-1}^+` and `∂S_n^+`, which are boundary values of `Υ_p` at
points `≠ n`; so `Υ_p` maps a small half-disc at `n` away from them
(`PhaseRealBoundaryAux.exists_forall_ne`), and into the image of the inner half-disc
(`PhaseRealBoundaryAux.subset_image_inner`), which it meets because `ϱ_p(z) → n` as `z → τ_n`
(`PhaseRealBoundaryAux.tendsto_phase_zero`). -/
theorem Setup.tendsto_psiInv_zero (S : Setup p N φ W Υ τ) (k : ℕ) :
    Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (((k + 1 : ℕ) : ℝ) : ℂ))
      (𝓝 ((τ (k + 1) : ℝ) : ℂ)) := by
  have hp := S.pos
  have hΥd := differentiableOn_upsilon S.periodic
  have hΥinj := injOn_of_isPeriodicPrimitive hp S.periodic
  have hΨd := S.primitive.differentiableOn_shiftedMap
  have hΥbc := hasBoundaryCorrespondence_upsilon hp S.periodic
  obtain ⟨a, haI, htip⟩ := S.exists_tip
  have ha0 : 0 < a := by
    have := haI.1
    rwa [S.zeros.zero_eq] at this
  have hax : ImagAxisPhaseStatement p W :=
    imagAxisPhase_of_even S.primitive fun x ↦ by rw [S.even]
  have hQ := phaseDomainQuadrant p hp φ W a S.extremal S.even S.primitive S.conformal hax ha0
    htip
  have hρ : IsPhaseMap p W Υ (phaseMap p W Υ) (phaseDomain p W) := isPhaseMap_phaseMap S.image
  have hmono := S.zeros.strictMono
  have hak : a < τ (k + 1) := haI.2.trans_le (hmono.monotone (by omega))
  have hρlim := tendsto_phase_zero hp S.extremal S.zeros S.primitive S.conformal S.periodic hρ
    ha0 hQ S.relation S.positive S.curve k
    (S.zeroArg (τ (k + 1)) (S.zeros.isZero _ (by omega))).1 hak
  set t₀ := τ (k + 1) with ht₀
  set n₀ : ℝ := ((k + 1 : ℕ) : ℝ) with hn₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the radius of the semicircle
  have hlo_lt : max a (τ k) < t₀ := max_lt hak (hmono (Nat.lt_succ_self k))
  have hgap : 0 < τ (k + 1 + 1) - t₀ := sub_pos.2 (hmono (Nat.lt_succ_self _))
  obtain ⟨r, hr0, hrm⟩ : ∃ r, 0 < r ∧
      r < min (min ε (t₀ - max a (τ k))) (τ (k + 1 + 1) - t₀) :=
    ⟨_, half_pos (lt_min (lt_min hε (sub_pos.2 hlo_lt)) hgap),
      half_lt_self (lt_min (lt_min hε (sub_pos.2 hlo_lt)) hgap)⟩
  have hrε : r < ε := hrm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r < t₀ - max a (τ k) := hrm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr2 : r < τ (k + 1 + 1) - t₀ := hrm.trans_le (min_le_right _ _)
  have hra : a < t₀ - r := by linarith [le_max_left a (τ k)]
  have hrk : τ k < t₀ - r := by linarith [le_max_right a (τ k)]
  -- the end values of the semicircle
  have hI₁ : t₀ + r ∈ Ioo (τ (k + 1)) (τ (k + 1 + 1)) := ⟨by linarith, by linarith⟩
  have hI₂ : t₀ - r ∈ Ioo (τ k) (τ (k + 1)) := ⟨hrk, by linarith⟩
  have hd₁ := arc_data S.zeros S.relation S.positive S.curve hI₁
  have hd₂ := arc_data S.zeros S.relation S.positive S.curve hI₂
  have hθ₁ : boundaryArg p φ (t₀ + r) ∈ periodicArcRange p := by
    refine ⟨?_, hd₁.1.2⟩
    have h1 := hd₁.1.1
    simpa [arcStart] using h1
  have hθ₂ : boundaryArg p φ (t₀ - r) ∈ periodicArcRange p := by
    refine ⟨?_, hd₂.1.2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hta := boundaryArg_tip S.zeros S.relation S.positive S.curve haI htip
      have hlt := strictMonoOn_boundaryArg S.zeros S.relation 0 haI hI₂ hra
      have hle : Real.pi / 2 * (1 - min 1 p) ≤ Real.pi / 2 := by
        have := le_min zero_le_one hp.le
        nlinarith [Real.pi_pos]
      linarith
    · have h1 := hd₂.1.1
      simpa [arcStart, hk0.ne'] using h1
  obtain ⟨x₁, hx₁, hx₁θ⟩ := exists_boundaryArgP_eq hp ((k + 1 : ℕ) : ℤ) hθ₁
  obtain ⟨x₂, hx₂, hx₂θ⟩ := exists_boundaryArgP_eq hp ((k : ℕ) : ℤ) hθ₂
  have hΥ₁ := tendsto_upsilon_arcPoint hp S.periodic hx₁
  have hΥ₂ := tendsto_upsilon_arcPoint hp S.periodic hx₂
  rw [hx₁θ] at hΥ₁
  rw [hx₂θ] at hΥ₂
  have hx₁n : x₁ ≠ n₀ := by
    have := hx₁.1
    rw [Int.cast_natCast] at this
    exact this.ne'
  have hx₂n : x₂ ≠ n₀ := by
    have := hx₂.2
    rw [Int.cast_natCast] at this
    rw [hn₀]
    push_cast
    exact this.ne
  obtain ⟨s, hs, hdisj⟩ := exists_forall_ne hΨd hΥd hΥinj hΥbc (x₀ := n₀) (t₀ := t₀) (r := r)
    (fun ζ hζ hζr ↦ by
      have hζΩ : ζ ∈ phaseDomain p W :=
        mem_phaseDomain_of_near hQ ha0 hζ (by rw [hζr]; linarith)
      exact ⟨_, hρ.mapsTo hζΩ, hρ.comp_eq ζ hζΩ⟩)
    hd₁.2 hd₂.2 hx₁n hx₂n hΥ₁ hΥ₂
  -- the image of the half-disc at `n`
  have hE : IsPreconnected (Υ '' (upperHalfPlane ∩ ball (n₀ : ℂ) s)) :=
    (convex_upperHalfPlane.inter (convex_ball _ _)).isPreconnected.image _
      (hΥd.continuousOn.mono inter_subset_left)
  have hEF : Υ '' (upperHalfPlane ∩ ball (n₀ : ℂ) s) ⊆ shiftedMap p W '' upperHalfPlane := by
    rintro _ ⟨z, hz, rfl⟩
    rw [S.conformal.2]
    exact S.upsilon_mem hz.1
  have hdisj' : ∀ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r →
      shiftedMap p W ζ ∉ Υ '' (upperHalfPlane ∩ ball (n₀ : ℂ) s) := by
    rintro ζ hζ hζr ⟨z, hz, hzζ⟩
    have hzs : ‖z - n₀‖ < s := by
      have := hz.2
      rwa [mem_ball, dist_eq_norm] at this
    exact hdisj z hz.1 hzs ζ hζ hζr hzζ
  -- a point of the inner half-disc whose image lies in the image of the half-disc at `n`
  have hball : ∀ᶠ z in 𝓝[upperHalfPlane] (t₀ : ℂ), z ∈ ball (t₀ : ℂ) r :=
    nhdsWithin_le_nhds (ball_mem_nhds _ hr0)
  have hρev : ∀ᶠ z in 𝓝[upperHalfPlane] (t₀ : ℂ), phaseMap p W Υ z ∈ ball (n₀ : ℂ) s :=
    hρlim (ball_mem_nhds _ hs)
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (t₀ : ℂ),
      phaseMap p W Υ z ∈ ball (n₀ : ℂ) s ∧ z ∈ ball (t₀ : ℂ) r ∧ z ∈ upperHalfPlane :=
    hρev.and (hball.and self_mem_nhdsWithin)
  have := nhdsWithin_upperHalfPlane_neBot t₀
  obtain ⟨ζ₀, hζ₀1, hζ₀2, hζ₀H⟩ := hev.exists
  rw [mem_ball, dist_eq_norm] at hζ₀2
  have hζ₀Ω : ζ₀ ∈ phaseDomain p W :=
    mem_phaseDomain_of_near hQ ha0 hζ₀H (hζ₀2.trans (by linarith))
  have hsub := subset_image_inner hΨd S.conformal.1 hE hEF hdisj' hζ₀H hζ₀2
    ⟨phaseMap p W Υ ζ₀, ⟨hρ.mapsTo hζ₀Ω, hζ₀1⟩, hρ.comp_eq ζ₀ hζ₀Ω⟩
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (n₀ : ℂ) hs)] with ζ hζ
  obtain ⟨w, ⟨hwH, hwr⟩, hwζ⟩ := hsub ⟨ζ, hζ, rfl⟩
  rw [← hwζ, S.psiInv_psi hwH, dist_eq_norm]
  exact (show ‖w - t₀‖ < r from hwr).trans hrε

/-! ### The origin -/

/-- **The origin, `p ≥ 1`.** `Ψ_p⁻¹(Υ_p(ζ)) → 0` as `ζ → 0` in `ℍ` (for `p = 1`, `μ_1(1/2) = 0`;
for `p = 2`, `μ_2(0) = 0`). Crosscut argument with the semicircles `|w| = δ`, on which
`Re Ψ_p(w) ≥ log δ - 1 - log(𝓜_p/π)` since `W_p(w) - log w → 0`: the half-discs at `0` are
mapped by `Υ_p` far to the left (`tendsto_re_upsilon_zero_atBot`), and the inner half-disc is
met through the boundary values on `(0, τ_1)`, where `θ_p` is small near `0`. -/
theorem Setup.tendsto_psiInv_origin (S : Setup p N φ W Υ τ) (hp1 : 1 ≤ p) :
    Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (0 : ℂ)) (𝓝 0) := by
  have hp := S.pos
  have hΨd := S.primitive.differentiableOn_shiftedMap
  have hΥd := differentiableOn_upsilon S.periodic
  have hmin : min 1 p = 1 := min_eq_left hp1
  have hτ1 : 0 < τ 1 := by
    have := S.zeros.strictMono Nat.zero_lt_one
    rwa [S.zeros.zero_eq] at this
  -- `Ψ_p = log z + O(1)` near `0`
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ := Metric.mem_nhdsWithin_iff.1
    (S.primitive.tendsto_sub_log (ball_mem_nhds (0 : ℂ) one_pos))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδm⟩ : ∃ δ, 0 < δ ∧ δ < min (min ε δ₀) (τ 1) :=
    ⟨_, half_pos (lt_min (lt_min hε hδ₀) hτ1), half_lt_self (lt_min (lt_min hε hδ₀) hτ1)⟩
  have hδε : δ < ε := hδm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδδ₀ : δ < δ₀ := hδm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδτ : δ < τ 1 := hδm.trans_le (min_le_right _ _)
  set R := Real.log δ - 1 - Real.log (extremalValue p / Real.pi) with hR
  have hsemi : ∀ ζ ∈ upperHalfPlane, ‖ζ - (0 : ℂ)‖ = δ → R < (shiftedMap p W ζ).re := by
    intro ζ hζ hζδ
    rw [sub_zero] at hζδ
    have h1 : W ζ - Complex.log ζ ∈ ball (0 : ℂ) 1 :=
      hδ₀b ⟨by rw [mem_ball, dist_zero_right, hζδ]; exact hδδ₀, hζ⟩
    rw [mem_ball, dist_zero_right] at h1
    have h2 := (abs_re_le_norm _).trans_lt h1
    rw [sub_re, Complex.log_re, hζδ, abs_lt] at h2
    simp only [shiftedMap, sub_re, ofReal_re]
    rw [hR]
    linarith [h2.1]
  -- `Re Υ_p → -∞` at `0`
  obtain ⟨s, hs, hsb⟩ := Metric.mem_nhdsWithin_iff.1
    (tendsto_re_upsilon_zero_atBot hp1 S.periodic S.image.2 (Iic_mem_atBot R))
  have hE : IsPreconnected (Υ '' (upperHalfPlane ∩ ball (0 : ℂ) s)) :=
    (convex_upperHalfPlane.inter (convex_ball _ _)).isPreconnected.image _
      (hΥd.continuousOn.mono inter_subset_left)
  have hEF : Υ '' (upperHalfPlane ∩ ball (0 : ℂ) s) ⊆ shiftedMap p W '' upperHalfPlane := by
    rintro _ ⟨z, hz, rfl⟩
    rw [S.conformal.2]
    exact S.upsilon_mem hz.1
  have hdisj : ∀ ζ ∈ upperHalfPlane, ‖ζ - (0 : ℂ)‖ = δ →
      shiftedMap p W ζ ∉ Υ '' (upperHalfPlane ∩ ball (0 : ℂ) s) := by
    rintro ζ hζ hζδ ⟨z, hz, hzζ⟩
    have h1 : (Υ z).re ≤ R := hsb ⟨hz.2, hz.1⟩
    have h2 := hsemi ζ hζ hζδ
    rw [← hzζ] at h2
    linarith
  -- the seed: a boundary value of `Ψ_p` on `(0, δ/2)` with small `θ_p`
  have hδ'I : δ / 2 ∈ Ioo (τ 0) (τ (0 + 1)) :=
    ⟨by rw [S.zeros.zero_eq]; positivity, by rw [zero_add]; linarith⟩
  obtain ⟨hδ'0, hφδ'⟩ := S.zeros.pos_ne_zero_of_mem_Ioo hδ'I
  have hθstar : 0 < boundaryArg p φ (δ / 2) := (S.relation (δ / 2) hδ'0.ne' hφδ').2.1
  have hl := tendsto_boundaryArgP_left hp 0
  rw [hmin, sub_self, mul_zero, Int.cast_zero] at hl
  have hmins : 0 < min s 1 := lt_min hs one_pos
  obtain ⟨x, hxθ, hx⟩ :=
    ((hl.eventually (gt_mem_nhds hθstar)).and (Ioo_mem_nhdsGT hmins)).exists
  have hxI : x ∈ Ioo (((0 : ℤ) : ℝ)) (((0 : ℤ) : ℝ) + 1) := by
    rw [Int.cast_zero, zero_add]
    exact ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hθ := boundaryArgP_mem_periodicArcRange hp hxI
  obtain ⟨y, hy, hΨy⟩ := exists_arc_preimage S.zeros S.relation S.curve 0
    (θ := boundaryArgP p x)
    ⟨by simp only [arcStart, ↓reduceIte]; exact (periodicArcRange_subset p hθ).1, hθ.2⟩
  have hyθ : boundaryArg p φ y = boundaryArgP p x := by
    have h := (arc_data S.zeros S.relation S.positive S.curve hy).2
    have := nhdsWithin_upperHalfPlane_neBot y
    have heq := congrArg Complex.im (tendsto_nhds_unique h hΨy)
    simp only [arcPoint_im] at heq
    linarith
  have hyδ : y < δ / 2 := by
    by_contra hcon
    push Not at hcon
    have := (strictMonoOn_boundaryArg S.zeros S.relation 0).monotoneOn hδ'I hy hcon
    rw [hyθ] at this
    linarith
  rw [Nat.cast_zero] at hΨy
  have hlimx : Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (y : ℂ)) :=
    S.tendsto_psiInv_of_boundary (tendsto_upsilon_arcPoint hp S.periodic hxI) hΨy
  have hy0 : 0 < y := (S.zeros.pos_ne_zero_of_mem_Ioo hy).1
  have hball : ∀ᶠ ζ in 𝓝[upperHalfPlane] (x : ℂ), ζ ∈ ball (0 : ℂ) s := by
    refine nhdsWithin_le_nhds (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_left _ _)
  have hev : ∀ᶠ ζ in 𝓝[upperHalfPlane] (x : ℂ),
      dist (psiInv p W (Υ ζ)) (y : ℂ) < δ - y ∧ ζ ∈ ball (0 : ℂ) s ∧ ζ ∈ upperHalfPlane :=
    ((Metric.tendsto_nhds.1 hlimx) (δ - y) (by linarith)).and (hball.and self_mem_nhdsWithin)
  have := nhdsWithin_upperHalfPlane_neBot x
  obtain ⟨ζ₁, hζ₁d, hζ₁s, hζ₁H⟩ := hev.exists
  have hζ₀H : psiInv p W (Υ ζ₁) ∈ upperHalfPlane := S.psiInv_mem (S.upsilon_mem hζ₁H)
  have hζ₀δ : ‖psiInv p W (Υ ζ₁) - (0 : ℂ)‖ < δ := by
    rw [dist_eq_norm] at hζ₁d
    calc ‖psiInv p W (Υ ζ₁) - (0 : ℂ)‖ = ‖(psiInv p W (Υ ζ₁) - (y : ℂ)) + (y : ℂ)‖ := by
          congr 1
          ring
      _ ≤ ‖psiInv p W (Υ ζ₁) - (y : ℂ)‖ + ‖(y : ℂ)‖ := norm_add_le _ _
      _ < (δ - y) + y := by
          rw [norm_real, Real.norm_eq_abs, abs_of_pos hy0]
          linarith
      _ = δ := by ring
  have hsub := subset_image_inner hΨd S.conformal.1 hE hEF hdisj hζ₀H hζ₀δ
    ⟨ζ₁, ⟨hζ₁H, hζ₁s⟩, (S.psi_psiInv (S.upsilon_mem hζ₁H)).symm⟩
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) hs)] with ζ hζ
  obtain ⟨w, ⟨hwH, hwr⟩, hwζ⟩ := hsub ⟨ζ, hζ, rfl⟩
  rw [← hwζ, S.psiInv_psi hwH, dist_eq_norm]
  exact (show ‖w - (0 : ℂ)‖ < δ from hwr).trans hδε

/-- **The origin, `p < 1`.** `Υ_p(0)` is the corner `arcPoint p 0 (π(1 - p)/2)`, a regular
point of the arc of `∂S_0^+ ⊆ ∂Δ_p`, so `Ψ_p⁻¹(Υ_p(ζ))` has a real limit as `ζ → 0`. -/
theorem Setup.exists_tendsto_psiInv_origin (S : Setup p N φ W Υ τ) (hp1 : p < 1) :
    ∃ y : ℝ, Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (0 : ℂ)) (𝓝 (y : ℂ)) := by
  have hπ := Real.pi_pos
  have hp := S.pos
  have hmin : min 1 p = p := min_eq_right hp1.le
  have hcorner := tendsto_upsilon_corner hp hp1 S.periodic S.image.2 0
  obtain ⟨y, -, hΨ⟩ := exists_arc_preimage S.zeros S.relation S.curve 0
    (θ := Real.pi / 2 * (1 - p))
    ⟨by simp only [arcStart, ↓reduceIte]; nlinarith, by rw [hmin]; nlinarith⟩
  rw [Nat.cast_zero] at hΨ
  rw [Int.cast_zero, ofReal_zero] at hcorner
  exact ⟨y, S.tendsto_psiInv_of_boundary hcorner hΨ⟩

/-! ### All real points to the right of `1 - N` -/

/-- `N ≥ 1` when `pN = 2`. -/
theorem Setup.one_le (S : Setup p N φ W Υ τ) : 1 ≤ N := by
  have h := S.resonance
  refine Nat.one_le_iff_ne_zero.2 ?_
  rintro rfl
  simp at h

/-- `2c = N - 1` for `c = 1/p - 1/2` and `pN = 2`. -/
theorem Setup.two_mul_halfWidth (S : Setup p N φ W Υ τ) :
    2 * herglotzHalfWidth p = N - 1 := by
  have hp := S.pos
  have h := S.resonance
  unfold herglotzHalfWidth
  field_simp
  linarith

/-- For `pN = 2`, `Ψ_p⁻¹(Υ_p(ζ))` has a limit as `ζ → ζ₀` in `ℍ` at every real `ζ₀ > 1 - N`
(and at `ζ₀ = 0`): the limit is real for `ζ₀ ≥ 0` and lies in `ℍ` for `ζ₀ < 0`. -/
theorem Setup.exists_tendsto_psiInv (S : Setup p N φ W Υ τ) (ζ₀ : ℝ)
    (h : -((N : ℝ) - 1) < ζ₀ ∨ 0 ≤ ζ₀) :
    ∃ L : ℂ, Tendsto (fun ζ ↦ psiInv p W (Υ ζ)) (𝓝[upperHalfPlane] (ζ₀ : ℂ)) (𝓝 L) ∧
      (0 ≤ ζ₀ → L.im = 0) ∧ (ζ₀ < 0 → 0 < L.im) := by
  have hfl : ((⌊ζ₀⌋ : ℤ) : ℝ) ≤ ζ₀ := Int.floor_le ζ₀
  have hfl' : ζ₀ < (⌊ζ₀⌋ : ℤ) + 1 := Int.lt_floor_add_one ζ₀
  generalize ⌊ζ₀⌋ = n at hfl hfl'
  rcases hfl.eq_or_lt with heq | hlt
  · -- an integer point
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have hζ₀neg : ζ₀ < 0 := by
        rw [← heq]
        exact_mod_cast hn0
      have hb : -((N : ℝ) - 1) < ζ₀ := h.resolve_right (not_le.2 hζ₀neg)
      have hnN : 1 - (N : ℤ) < n := by
        have : ((1 - (N : ℤ) : ℤ) : ℝ) < n := by
          push_cast
          rw [heq]
          linarith
        exact_mod_cast this
      have hp1 : p < 1 := by
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
        nlinarith [S.resonance, S.pos]
      have hw := corner_mem_imageDomain S.pos hp1 S.resonance hn0 hnN
      have hcorner := tendsto_upsilon_corner S.pos hp1 S.periodic S.image.2 n
      rw [heq] at hcorner
      exact ⟨_, S.tendsto_psiInv_of_interior hw hcorner,
        fun h0 ↦ absurd h0 (not_le.2 hζ₀neg), fun _ ↦ S.psiInv_mem hw⟩
    · have hζ₀ : ζ₀ = 0 := by
        rw [← heq, hn0]
        simp
      subst hζ₀
      rw [ofReal_zero]
      rcases lt_or_ge p 1 with hp1 | hp1
      · obtain ⟨y, hy⟩ := S.exists_tendsto_psiInv_origin hp1
        exact ⟨y, hy, fun _ ↦ ofReal_im y, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
      · exact ⟨0, S.tendsto_psiInv_origin hp1, fun _ ↦ zero_im,
          fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
      have hζ₀ : ζ₀ = ((k + 1 : ℕ) : ℝ) := by
        rw [← heq, hk, Int.cast_natCast]
      subst hζ₀
      exact ⟨(τ (k + 1) : ℝ), S.tendsto_psiInv_zero k, fun _ ↦ ofReal_im _,
        fun h0 ↦ absurd h0 (not_lt.2 (Nat.cast_nonneg _))⟩
  · -- a point of an open interval `(n, n + 1)`
    have hI : ζ₀ ∈ Ioo (n : ℝ) (n + 1) := ⟨hlt, hfl'⟩
    rcases lt_or_ge n 0 with hn0 | hn0
    · have hζ₀neg : ζ₀ < 0 := by
        have : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : n + 1 ≤ 0)
        linarith
      have hb : -((N : ℝ) - 1) < ζ₀ := h.resolve_right (not_le.2 hζ₀neg)
      have hnN : -(N : ℤ) < n := by
        have : ((-(N : ℤ) : ℤ) : ℝ) < n := by
          push_cast
          linarith
        exact_mod_cast this
      obtain ⟨L, hL, hlim⟩ := S.exists_tendsto_psiInv_inner hn0 hnN hI
      exact ⟨L, hlim, fun h0 ↦ absurd h0 (not_le.2 hζ₀neg), fun _ ↦ hL⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
      have hI' : ζ₀ ∈ Ioo (m : ℝ) (m + 1) := by
        rw [hm, Int.cast_natCast] at hI
        exact hI
      obtain ⟨y, -, hlim⟩ := S.exists_tendsto_psiInv_arc m hI'
      exact ⟨y, hlim, fun _ ↦ ofReal_im y,
        fun h0 ↦ absurd h0 (not_lt.2 ((Nat.cast_nonneg m).trans hI'.1.le))⟩

/-! ### The symmetry and the boundary data of `μ_p` -/

/-- The oddness `μ_p(-conj z) = -conj μ_p(z)` on `ℍ`, from `Ψ_p(-conj z) = conj Ψ_p(z) + iπ`
((4.2)) and the reflection of `Υ_p` in the line `Re z = -c`. The source uses its consequence,
the evenness of `Im μ_p(x)` (tex 1329), without proof. -/
theorem Setup.muMap_neg_conj (S : Setup p N φ W Υ τ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    muMap p W Υ (-(starRingEnd ℂ z)) = -(starRingEnd ℂ (muMap p W Υ z)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by have := S.one_le; omega⟩
  have hpM : p * ((M : ℝ) + 1) = 2 := by
    have := S.resonance
    rw [hM] at this
    push_cast at this
    exact this
  have hcM : (M : ℝ) = 2 * herglotzHalfWidth p := by
    have := S.two_mul_halfWidth
    rw [hM] at this
    push_cast at this
    linarith
  have hz' := sub_ofReal_mem hz (herglotzHalfWidth p)
  have hμ := S.muMap_mem hz
  have h1 : Υ (-(starRingEnd ℂ z) - (herglotzHalfWidth p : ℝ)) =
      starRingEnd ℂ (Υ (z - (herglotzHalfWidth p : ℝ))) + (Real.pi : ℂ) * I := by
    have h := upsilon_neg_conj_sub S.pos S.periodic hpM hz'
    have e : -(starRingEnd ℂ (z - (herglotzHalfWidth p : ℝ))) - (M : ℂ) =
        -(starRingEnd ℂ z) - (herglotzHalfWidth p : ℝ) := by
      have hc : (M : ℂ) = 2 * ((herglotzHalfWidth p : ℝ) : ℂ) := by exact_mod_cast hcM
      rw [map_sub, conj_ofReal, hc]
      ring
    rwa [e] at h
  have h2 : shiftedMap p W (-(starRingEnd ℂ (muMap p W Υ z))) =
      starRingEnd ℂ (shiftedMap p W (muMap p W Υ z)) + (Real.pi : ℂ) * I :=
    shiftedMap_neg_conj S.primitive (fun x ↦ by rw [S.even]) hμ
  have h3 : shiftedMap p W (muMap p W Υ z) = Υ (z - (herglotzHalfWidth p : ℝ)) :=
    S.psi_psiInv (S.upsilon_mem hz')
  change psiInv p W (Υ (-(starRingEnd ℂ z) - (herglotzHalfWidth p : ℝ))) = _
  rw [h1, ← h3, ← h2]
  exact S.psiInv_psi (neg_conj_mem hμ)

/-- **The boundary behaviour of `μ_p`** (used in tex 1323–1329): `μ_p` is a holomorphic self-map of
`ℍ` with a limit from `ℍ` at every real point, real off `(-c, c)` and in `ℍ` on `(-c, c)`,
`c = 1/p - 1/2`, and `μ_p(-conj z) = -conj μ_p(z)`. -/
theorem Setup.boundaryData (S : Setup p N φ W Υ τ) :
    BoundaryData (herglotzHalfWidth p) (muMap p W Υ) where
  differentiableOn := S.differentiableOn_muMap
  im_nonneg := fun z hz ↦ (show 0 < (muMap p W Υ z).im from S.muMap_mem hz).le
  neg_conj := fun _ hz ↦ S.muMap_neg_conj hz
  exists_tendsto := by
    intro x
    have h2c := S.two_mul_halfWidth
    by_cases hx : herglotzHalfWidth p ≤ x ∨ -herglotzHalfWidth p < x
    · obtain ⟨L, hL, h0, h1⟩ := S.exists_tendsto_psiInv (x - herglotzHalfWidth p) (by
        rcases hx with hx | hx
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
      refine ⟨L, hL.comp (tendsto_sub_ofReal x (herglotzHalfWidth p)), fun hcx ↦ ?_,
        fun hxc ↦ h1 (by linarith [(abs_lt.1 hxc).2])⟩
      rcases hx with hx | hx
      · exact h0 (by linarith)
      · rcases le_abs'.1 hcx with h | h
        · exact absurd h (not_le.2 hx)
        · exact h0 (by linarith)
    · push Not at hx
      obtain ⟨L, hL, h0, -⟩ := S.exists_tendsto_psiInv (-x - herglotzHalfWidth p)
        (Or.inr (by linarith [hx.2]))
      have hL' : Tendsto (muMap p W Υ) (𝓝[upperHalfPlane] ((-x : ℝ) : ℂ)) (𝓝 L) :=
        hL.comp (tendsto_sub_ofReal (-x) (herglotzHalfWidth p))
      have h1 := hL'.comp (tendsto_neg_conj (-x))
      rw [neg_neg] at h1
      have h2 : Tendsto (fun z ↦ -(starRingEnd ℂ (muMap p W Υ (-(starRingEnd ℂ z)))))
          (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (-(starRingEnd ℂ L))) :=
        ((continuous_conj.tendsto _).comp h1).neg
      refine ⟨-(starRingEnd ℂ L), h2.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_),
        fun _ ↦ ?_, fun hxc ↦ ?_⟩
      · rw [S.muMap_neg_conj hz, map_neg, Complex.conj_conj, neg_neg]
      · simp [h0 (by linarith [hx.2])]
      · exact absurd (abs_lt.1 hxc).1 (not_lt.2 hx.2)

/-- **The boundary identity `μ_p(s_n) = τ_n`** (tex 1323), `s_n = n + 1/p - 1/2`, `n ≥ 1`. -/
theorem Setup.tendsto_muMap_referenceZero (S : Setup p N φ W Υ τ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (muMap p W Υ) (𝓝[upperHalfPlane] ((referenceZero p n : ℝ) : ℂ))
      (𝓝 ((τ n : ℝ) : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := tendsto_sub_ofReal (referenceZero p (k + 1)) (herglotzHalfWidth p)
  have e : referenceZero p (k + 1) - herglotzHalfWidth p = ((k + 1 : ℕ) : ℝ) := by
    rw [ZeroExpansionAux.referenceZero_eq]
    ring
  rw [e] at h1
  exact (S.tendsto_psiInv_zero k).comp h1

end Setup

end PWExtremals.IntegerCaseHerglotzAux
