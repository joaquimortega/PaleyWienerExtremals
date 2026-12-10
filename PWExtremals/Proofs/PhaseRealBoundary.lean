/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.MainAssembly

/-!
# Real boundary values of the phase map `ϱ_p` on `(a_p, ∞)`

Proof of `PhaseRealBoundaryStatement` (tex line 993 and the abstract: `ϱ_p = Υ_p⁻¹ ∘ Ψ_p` has a
real boundary value at every `x > a_p`, equal to `n` at the zero `τ_n`) from the boundary data of
§3 (`MainAssemblyAux.SectionThree`, hence from the literature inputs `LiteratureInputs p`), for
every `p > 0`, by a uniform argument which needs neither the limits of `Υ_p` at the integers nor
those of `Ψ_p` at the zeros (corners for `p < 1`, cusps for `p = 1`, channels for `p > 1`).

* **Lemma 6.3.** Near every `x > a_p`, the points of `ℍ` lie in `Ω_p` (`phaseDomainQuadrant`).
* **Regular points.** For `x ∈ (τ_m, τ_{m+1})`, `Ψ_p(z) → arcPoint p m θ_p(x)`; the parameter
  lies in the periodic arc range (for `m = 0` because `θ_p` increases and `θ_p(a_p) = π/2`), so
  `Υ_p` has the same limit at a point `t ∈ (m, m+1)`, and the boundary correspondence of `Υ_p`
  gives `ϱ_p(z) → t`.
* **Zeros.** At `τ_n` a crosscut argument in the `ϱ`-plane: for `0 < r < 1/2` the image under
  `Υ_p` of the semicircle `|ζ - n| = r` lies in `Δ_p` (there `Im Υ_p < -π/2`), and its end
  values are boundary values of `Ψ_p` at points `≠ τ_n`; by compactness `Ψ_p` maps a small
  half-disc `D_s` at `τ_n` away from it. The connected set `Ψ_p(D_s) ⊆ Σ_p` contains points
  `Υ_p(ζ)` with `|ζ - n| < r` (from the regular points just right of `τ_n`, where
  `θ_p → θ⁺(τ_n)`), hence lies in the image of the inner half-disc: `|ϱ_p(z) - n| < r` on `D_s`.

## Main results

* `phaseRealBoundary_of_sectionThree`, `phaseRealBoundary_of_inputs`:
  `PhaseRealBoundaryStatement p` for every `p > 0`, from the data of §3.
* `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem12_of_literature'`: the main
  theorems without the open target `PhaseRealBoundaryStatement`.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseRealBoundaryAux

open MeasureTheory Complex Set Filter Topology Metric

/-! ### Generic crosscut lemmas -/

/-- **Crosscut containment.** Let `F` be injective and holomorphic on `ℍ`. A preconnected set
`E ⊆ F(ℍ)` which avoids the image of the semicircle `|ζ - c| = r` (`ζ ∈ ℍ`) and contains the
image of a point of the inner half-disc lies in the image of the inner half-disc. -/
theorem subset_image_inner {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hinj : InjOn F upperHalfPlane) {c : ℂ} {r : ℝ} {E : Set ℂ} (hE : IsPreconnected E)
    (hEF : E ⊆ F '' upperHalfPlane) (hdisj : ∀ ζ ∈ upperHalfPlane, ‖ζ - c‖ = r → F ζ ∉ E)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ upperHalfPlane) (hζ₀r : ‖ζ₀ - c‖ < r) (hζ₀E : F ζ₀ ∈ E) :
    E ⊆ F '' (upperHalfPlane ∩ {ζ | ‖ζ - c‖ < r}) := by
  set Din : Set ℂ := upperHalfPlane ∩ {ζ | ‖ζ - c‖ < r}
  set Dout : Set ℂ := upperHalfPlane ∩ {ζ | r < ‖ζ - c‖}
  have hoin : IsOpen (F '' Din) := ShiftedBoundaryAux.isOpen_image_of_injOn hF hinj
    (isOpen_upperHalfPlane.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
  have hoout : IsOpen (F '' Dout) := ShiftedBoundaryAux.isOpen_image_of_injOn hF hinj
    (isOpen_upperHalfPlane.inter (isOpen_lt continuous_const (by fun_prop))) inter_subset_left
  have hdisj' : Disjoint (F '' Din) (F '' Dout) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba := hinj hb.1 ha.1 hab
    rw [hba] at hb
    exact lt_asymm (show ‖a - c‖ < r from ha.2) (show r < ‖a - c‖ from hb.2)
  have hcover : E ⊆ F '' Din ∪ F '' Dout := by
    intro e he
    obtain ⟨ζ, hζ, rfl⟩ := hEF he
    rcases lt_trichotomy ‖ζ - c‖ r with h | h | h
    · exact Or.inl ⟨ζ, ⟨hζ, h⟩, rfl⟩
    · exact absurd he (hdisj ζ hζ h)
    · exact Or.inr ⟨ζ, ⟨hζ, h⟩, rfl⟩
  rcases hE.subset_or_subset hoin hoout hdisj' hcover with h | h
  · exact h
  · exact (Set.disjoint_left.1 hdisj' ⟨ζ₀, ⟨hζ₀, hζ₀r⟩, rfl⟩ (h hζ₀E)).elim

/-- **Separation by compactness.** Let `F`, `G` be holomorphic on `ℍ`, `G` injective with the
boundary correspondence. If `F` maps the semicircle `|ζ - t₀| = r` (`ζ ∈ ℍ`) into `G(ℍ)`, and
the limits `v₁`, `v₂` of `F` at its ends `t₀ ± r` are boundary values of `G` at points
`x₁, x₂ ≠ x₀`, then `G` maps a small half-disc at `x₀` away from the image of the semicircle
(no cluster value of `G` at `x₀` lies in `G(ℍ)` or equals `v₁`, `v₂`). -/
theorem exists_forall_ne {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hG : DifferentiableOn ℂ G upperHalfPlane) (hGinj : InjOn G upperHalfPlane)
    (hGbc : HasBoundaryCorrespondence G) {x₀ t₀ r : ℝ}
    (hFG : ∀ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r → F ζ ∈ G '' upperHalfPlane)
    {v₁ v₂ : ℂ} (h₁ : Tendsto F (𝓝[upperHalfPlane] ((t₀ + r : ℝ) : ℂ)) (𝓝 v₁))
    (h₂ : Tendsto F (𝓝[upperHalfPlane] ((t₀ - r : ℝ) : ℂ)) (𝓝 v₂)) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ≠ x₀) (hx₂ : x₂ ≠ x₀) (hG₁ : Tendsto G (𝓝[upperHalfPlane] (x₁ : ℂ)) (𝓝 v₁))
    (hG₂ : Tendsto G (𝓝[upperHalfPlane] (x₂ : ℂ)) (𝓝 v₂)) :
    ∃ s > 0, ∀ z ∈ upperHalfPlane, ‖z - x₀‖ < s → ∀ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r →
      G z ≠ F ζ := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ z ∈ upperHalfPlane, ‖z - x₀‖ < 1 / ((k : ℝ) + 1) ∧
      ∃ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r ∧ G z = F ζ := fun k ↦ hcon _ (by positivity)
  choose z hzH hzx ζ hζH hζr hGF using hseq
  have hK : IsCompact (sphere (t₀ : ℂ) r ∩ {w : ℂ | 0 ≤ w.im}) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hζK : ∀ k, ζ k ∈ sphere (t₀ : ℂ) r ∩ {w : ℂ | 0 ≤ w.im} := fun k ↦
    ⟨by rw [mem_sphere, dist_eq_norm]; exact hζr k, (show 0 < (ζ k).im from hζH k).le⟩
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hζK
  have hzlim : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝[upperHalfPlane] (x₀ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ hzH (ψ k)⟩
    have h1 : Tendsto (fun k ↦ ‖z k - x₀‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hzx k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (tendsto_iff_norm_sub_tendsto_zero.2 h1).comp hψ.tendsto_atTop
  have hGz : ∀ v : ℂ, Tendsto (fun k ↦ F (ζ (ψ k))) atTop (𝓝 v) →
      Tendsto (fun k ↦ G (z (ψ k))) atTop (𝓝 v) := fun v hv ↦ by
    simpa only [hGF] using hv
  rcases (show 0 ≤ a.im from haK.2).eq_or_lt with ha0 | ha0
  · have ha : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← ha0])
    have hdist : |a.re - t₀| = r := by
      have h := haK.1
      rw [mem_sphere, dist_eq_norm, ha, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
      exact h
    have hζa : Tendsto (fun k ↦ ζ (ψ k)) atTop (𝓝[upperHalfPlane] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ hζH (ψ k)⟩
    have key : ∀ (x : ℝ) (v : ℂ), x ≠ x₀ → Tendsto G (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 v) →
        Tendsto (fun k ↦ F (ζ (ψ k))) atTop (𝓝 v) → False := by
      intro x v hx hGx hFv
      have h1 := hGbc x v (tendsto_vertical_of_tendsto_nhdsWithin hGx) (fun k ↦ z (ψ k))
        (fun k ↦ hzH (ψ k)) (hGz v hFv)
      exact hx (ofReal_injective (tendsto_nhds_unique h1 (tendsto_nhdsWithin_iff.1 hzlim).1))
    rcases (abs_eq (hdist ▸ abs_nonneg _)).1 hdist with h | h
    · have hax : a = ((t₀ + r : ℝ) : ℂ) := by rw [ha]; congr 1; linarith
      rw [hax] at hζa
      exact key x₁ v₁ hx₁ hG₁ (h₁.comp hζa)
    · have hax : a = ((t₀ - r : ℝ) : ℂ) := by rw [ha]; congr 1; linarith
      rw [hax] at hζa
      exact key x₂ v₂ hx₂ hG₂ (h₂.comp hζa)
  · have haH : a ∈ upperHalfPlane := ha0
    have hcont : Tendsto (fun k ↦ F (ζ (ψ k))) atTop (𝓝 (F a)) :=
      ((hF.continuousOn.continuousAt (isOpen_upperHalfPlane.mem_nhds haH)).tendsto).comp hlim
    have hmem : F a ∈ G '' upperHalfPlane := hFG a haH (by
      have h := haK.1
      rwa [mem_sphere, dist_eq_norm] at h)
    exact notMem_image_of_mapClusterPt hG hGinj
      (MapClusterPt.of_comp hzlim (hGz _ hcont).mapClusterPt) hmem

/-! ### Two ways to get a limit of the phase map -/

/-- **Local crosscut for `ϱ_p`.** Suppose that for every small `r > 0` there is `s > 0` such that
the half-disc `D_s` at `x₀` lies in `Ω`, `Ψ_p(D_s)` avoids the image under `Υ_p` of the
semicircle `|ζ - t₀| = r`, and some `z ∈ D_s` has `|ϱ_p(z) - t₀| < r`. Then `ϱ_p(z) → t₀` as
`z → x₀` in `ℍ`. -/
theorem tendsto_of_crosscut {p : ℝ} {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hΥ : DifferentiableOn ℂ Υ upperHalfPlane) (hinj : InjOn Υ upperHalfPlane)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hΨ : ContinuousOn (shiftedMap p W) upperHalfPlane)
    {x₀ t₀ r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ r, 0 < r → r < r₀ → ∃ s > 0,
      (∀ z ∈ upperHalfPlane, ‖z - x₀‖ < s → z ∈ Ω) ∧
      (∀ z ∈ upperHalfPlane, ‖z - x₀‖ < s → ∀ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r →
        shiftedMap p W z ≠ Υ ζ) ∧
      ∃ z ∈ upperHalfPlane, ‖z - x₀‖ < s ∧ ‖ρ z - t₀‖ < r) :
    Tendsto ρ (𝓝[upperHalfPlane] (x₀ : ℂ)) (𝓝 (t₀ : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r := min ε r₀ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε r₀; linarith
  have hrr₀ : r < r₀ := by have := min_le_right ε r₀; linarith
  obtain ⟨s, hs, hΩ, hdisj, z₀, hz₀H, hz₀s, hz₀r⟩ := h r hr0 hrr₀
  set D : Set ℂ := upperHalfPlane ∩ ball (x₀ : ℂ) s
  have hmemD : ∀ z, z ∈ D ↔ z ∈ upperHalfPlane ∧ ‖z - x₀‖ < s := fun z ↦ by
    simp [D, mem_ball, dist_eq_norm]
  have hE : IsPreconnected (shiftedMap p W '' D) :=
    (convex_upperHalfPlane.inter (convex_ball _ _)).isPreconnected.image _
      (hΨ.mono inter_subset_left)
  have hEF : shiftedMap p W '' D ⊆ Υ '' upperHalfPlane := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzH, hzs⟩ := (hmemD z).1 hz
    have hzΩ := hΩ z hzH hzs
    exact ⟨ρ z, hρ.mapsTo hzΩ, hρ.comp_eq z hzΩ⟩
  have hdisj' : ∀ ζ ∈ upperHalfPlane, ‖ζ - t₀‖ = r → Υ ζ ∉ shiftedMap p W '' D := by
    rintro ζ hζ hζr ⟨z, hz, hzζ⟩
    obtain ⟨hzH, hzs⟩ := (hmemD z).1 hz
    exact hdisj z hzH hzs ζ hζ hζr hzζ
  have hz₀Ω := hΩ z₀ hz₀H hz₀s
  have hsub := subset_image_inner hΥ hinj hE hEF hdisj' (hρ.mapsTo hz₀Ω) hz₀r
    ⟨z₀, (hmemD z₀).2 ⟨hz₀H, hz₀s⟩, (hρ.comp_eq z₀ hz₀Ω).symm⟩
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x₀ : ℂ), z ∈ D :=
    inter_mem_nhdsWithin _ (ball_mem_nhds _ hs)
  filter_upwards [hev] with z hz
  obtain ⟨hzH, hzs⟩ := (hmemD z).1 hz
  have hzΩ := hΩ z hzH hzs
  obtain ⟨ζ, ⟨hζH, hζr⟩, hζz⟩ := hsub ⟨z, hz, rfl⟩
  have hζeq : ζ = ρ z := hinj hζH (hρ.mapsTo hzΩ) (hζz.trans (hρ.comp_eq z hzΩ).symm)
  rw [dist_eq_norm, ← hζeq]
  exact (show ‖ζ - t₀‖ < r from hζr).trans hrε

/-- **Finite boundary points.** If `Ψ_p(z) → w` as `z → x₀` in `ℍ` (with `z ∈ Ω` eventually) and
`Υ_p(ζ) → w` as `ζ → t₀` in `ℍ`, then `ϱ_p(z) → t₀`, by the boundary correspondence of `Υ_p`. -/
theorem tendsto_of_boundaryCorrespondence {p : ℝ} {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hbc : HasBoundaryCorrespondence Υ) (hρ : IsPhaseMap p W Υ ρ Ω) {x₀ t₀ : ℝ} {w : ℂ}
    (hΩ : ∀ᶠ z in 𝓝[upperHalfPlane] (x₀ : ℂ), z ∈ Ω)
    (hΨ : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x₀ : ℂ)) (𝓝 w))
    (hΥ : Tendsto Υ (𝓝[upperHalfPlane] (t₀ : ℂ)) (𝓝 w)) :
    Tendsto ρ (𝓝[upperHalfPlane] (x₀ : ℂ)) (𝓝 (t₀ : ℂ)) := by
  classical
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  set ζ : ℕ → ℂ := fun k ↦ if u k ∈ Ω then ρ (u k) else I
  have hζH : ∀ k, ζ k ∈ upperHalfPlane := fun k ↦ by
    by_cases h : u k ∈ Ω
    · simp only [ζ, h, ↓reduceIte]
      exact hρ.mapsTo h
    · simp only [ζ, h, ↓reduceIte]
      change 0 < I.im
      simp
  have hevΩ : ∀ᶠ k in atTop, u k ∈ Ω := hu.eventually hΩ
  have heq : ∀ᶠ k in atTop, ζ k = ρ (u k) := hevΩ.mono fun k hk ↦ by simp [ζ, hk]
  have hΥζ : Tendsto (fun k ↦ Υ (ζ k)) atTop (𝓝 w) := by
    refine (hΨ.comp hu).congr' ?_
    filter_upwards [hevΩ] with k hk
    simp only [Function.comp, ζ, hk, ↓reduceIte]
    exact (hρ.comp_eq _ hk).symm
  exact (hbc t₀ w (tendsto_vertical_of_tendsto_nhdsWithin hΥ) ζ hζH hΥζ).congr' heq

/-! ### The boundary data of `Ψ_p` from §3 -/

section SectionThreeData

variable {p : ℝ} {φ W : ℂ → ℂ} {τ σ : ℕ → ℝ}

/-- On a gap `(τ_n, τ_{n+1})`, `Ψ_p(z) → arcPoint p n θ_p(x)` as `z → x` in `ℍ`, with
`θ_p(x) = arg G_p(x + i0)` in the parameter range `(arcStart p n, π/2 (1 + min(1,p)))`
((3.17)–(3.18), Lemma 3.5). -/
theorem arc_data (hτ : ZeroEnumeration φ τ) (hrel : BoundaryRelationStatement p φ W)
    (hpos : PositiveIntervalStatement p φ W τ) (hcurve : BoundaryCurveStatement p W τ σ)
    {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (τ n) (τ (n + 1))) :
    boundaryArg p φ x ∈ Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)) ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝 (arcPoint p n (boundaryArg p φ x))) := by
  obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
  have hmem : boundaryValue W x ∈ boundaryArc p n := hcurve.1 n ▸ mem_image_of_mem _ hx
  obtain ⟨θ, hθ, hθeq⟩ := hmem
  have him := hpos n x hx
  have hθ' : θ = boundaryArg p φ x := by
    have h := congrArg Complex.im hθeq
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at h
    linarith
  subst hθ'
  refine ⟨hθ, ?_⟩
  have key : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (boundaryValue W x - (Real.log (extremalValue p / Real.pi) : ℂ))) :=
    (hrel x hx0.ne' hφx).1.sub_const _
  rwa [hθeq, boundaryArc_point_sub] at key

/-- Every arc point `arcPoint p n θ` with `θ ∈ (arcStart p n, π/2 (1 + min(1,p)))` is the limit
of `Ψ_p` at a point of `(τ_n, τ_{n+1})` ((3.17)–(3.18)). -/
theorem exists_arc_preimage (hτ : ZeroEnumeration φ τ) (hrel : BoundaryRelationStatement p φ W)
    (hcurve : BoundaryCurveStatement p W τ σ) (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p))) :
    ∃ x ∈ Ioo (τ n) (τ (n + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ)) := by
  have hmem : ((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
      ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I ∈ boundaryArc p n := ⟨θ, hθ, rfl⟩
  rw [← hcurve.1 n] at hmem
  obtain ⟨x, hx, hxeq⟩ := hmem
  obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
  refine ⟨x, hx, ?_⟩
  have key : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (boundaryValue W x - (Real.log (extremalValue p / Real.pi) : ℂ))) :=
    (hrel x hx0.ne' hφx).1.sub_const _
  rwa [hxeq, boundaryArc_point_sub] at key

/-- `θ_p` is strictly increasing on every gap `(τ_n, τ_{n+1})`, since `θ_p' = -Im(𝓜_p/G_p) > 0`
there ((3.15)). -/
theorem strictMonoOn_boundaryArg (hτ : ZeroEnumeration φ τ)
    (hrel : BoundaryRelationStatement p φ W) (n : ℕ) :
    StrictMonoOn (boundaryArg p φ) (Ioo (τ n) (τ (n + 1))) := by
  have hder : ∀ x ∈ Ioo (τ n) (τ (n + 1)), HasDerivAt (boundaryArg p φ)
      (-((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im) x ∧
      0 < -((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im := by
    intro x hx
    obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
    obtain ⟨-, -, -, -, hneg, -, hd⟩ := hrel x hx0.ne' hφx
    exact ⟨hd, by linarith⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · exact fun x hx ↦ (hder x hx).1.continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hder x hx).1.deriv]
    exact (hder x hx).2

/-- At the tip preimage `a ∈ (0, τ_1)`, `Ψ_p(a + i0) = -iπ/2` forces `θ_p(a) = π/2`. -/
theorem boundaryArg_tip (hτ : ZeroEnumeration φ τ) (hrel : BoundaryRelationStatement p φ W)
    (hpos : PositiveIntervalStatement p φ W τ) (hcurve : BoundaryCurveStatement p W τ σ)
    {a : ℝ} (ha : a ∈ Ioo (τ 0) (τ (0 + 1)))
    (htip : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I)))) :
    boundaryArg p φ a = Real.pi / 2 := by
  have h := (arc_data hτ hrel hpos hcurve ha).2
  have := nhdsWithin_upperHalfPlane_neBot a
  have heq := congrArg Complex.im (tendsto_nhds_unique h htip)
  simp at heq
  linarith

end SectionThreeData

/-! ### The phase map near the regular points and near the zeros -/

/-- `arcStart p n ≤ π/2 (1 - min(1,p))`. -/
theorem arcStart_le (p : ℝ) (n : ℕ) : arcStart p n ≤ Real.pi / 2 * (1 - min 1 p) := by
  unfold arcStart
  split_ifs
  · have := min_le_left 1 p
    nlinarith [Real.pi_pos]
  · exact le_rfl

/-- Lemma 6.3 near a point `x₀ > a_p`: the points of `ℍ` within `x₀ - a` of `x₀` lie in `Ω_p`. -/
theorem mem_phaseDomain_of_near {p : ℝ} {W : ℂ → ℂ} {a x₀ : ℝ}
    (hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W) (ha : 0 < a) {z : ℂ}
    (hz : z ∈ upperHalfPlane) (hzx : ‖z - x₀‖ < x₀ - a) : z ∈ phaseDomain p W := by
  have hre : |z.re - x₀| < x₀ - a := by
    have := (abs_re_le_norm (z - x₀)).trans_lt hzx
    simpa using this
  rw [abs_lt] at hre
  refine hQ ⟨by linarith [hre.1], hz, ?_⟩
  exact (show a ≤ z.re by linarith [hre.1]).trans (re_le_norm z)

/-- Lemma 6.3 near a point `x₀ > a_p`, as an eventual statement in `𝓝[ℍ] x₀`. -/
theorem eventually_mem_phaseDomain {p : ℝ} {W : ℂ → ℂ} {a x₀ : ℝ}
    (hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W) (ha : 0 < a)
    (hx₀ : a < x₀) : ∀ᶠ z in 𝓝[upperHalfPlane] (x₀ : ℂ), z ∈ phaseDomain p W := by
  filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (x₀ : ℂ) (sub_pos.2 hx₀))] with z hz
  exact mem_phaseDomain_of_near hQ ha hz.1 (by rw [← dist_eq_norm]; exact hz.2)

/-- For `Re ζ > k + 1/2` (`k ∈ ℕ`), `Im Υ_p(ζ) < -π/2 - kpπ ≤ -π/2`, so `Υ_p(ζ) ∈ Σ_p` avoids
the pockets `S_m^-` as well: `Υ_p(ζ) ∈ Δ_p`. -/
theorem upsilon_mem_imageDomain {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ upperHalfPlane)
    (hζre : (k : ℝ) + 1 / 2 < ζ.re) : Υ ζ ∈ imageDomain p := by
  have hy : 0 < ζ.im := hζ
  have h1 : (Υ ζ).im < (Υ ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ζ.im * I)).im := by
    have := (upsilonMonotone p hp Υ hΥ).1 ζ.im hy hζre
    dsimp only at this
    rwa [Complex.re_add_im] at this
  have h2 : (Υ ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ζ.im * I)).im =
      -(Real.pi / 2) - k * p * Real.pi := by
    have hz : (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ζ.im * I ∈ upperHalfPlane := by
      change 0 < ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ζ.im * I).im
      simpa using hy
    have h := PhaseMapAux.upsilon_sub_nat hp (upsilonQuasiPeriodic p) hΥ hz k
    have e : (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + ζ.im * I - k = 1 / 2 + ζ.im * I := by
      push_cast
      ring
    have e2 : (k : ℂ) * p * Real.pi * I = (((k : ℝ) * p * Real.pi : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, e2] at h
    have h3 := congrArg Complex.im h
    rw [upsilonImHalfLine p hp Υ hΥ ζ.im hy, add_im, mul_im, ofReal_re, I_im, mul_one,
      ofReal_im, I_re, mul_zero, add_zero] at h3
    linarith
  have hkp : 0 ≤ (k : ℝ) * p * Real.pi := by positivity
  have hlt : (Υ ζ).im < 0 := by linarith [Real.pi_pos]
  have hSig : Υ ζ ∈ periodicDomain p := PeriodicBoundaryAux.mapsTo_periodicDomain hp hΥ hζ
  rw [imageDomain, mem_compl_iff, mem_iUnion, not_exists]
  intro m hm
  rcases hm with hm | hm
  · exact (mem_periodicDomain.1 hSig) m hm
  · have h4 : Real.pi * (1 + p * m) < (Υ ζ).im := hm.1
    have h5 : 0 < Real.pi * (1 + p * m) := by positivity
    linarith

/-- **Regular points.** If `Ψ_p(z) → arcPoint p n θ` at `x₀` with `θ` in the periodic arc range
(and `z ∈ Ω` eventually), then `ϱ_p(z) → t` for the point `t ∈ (n, n+1)` with `θ_p(t) = θ`
(`exists_boundaryArgP_eq`), at which `Υ_p` has the same limit. -/
theorem tendsto_phase_of_arc {p : ℝ} (hp : 0 < p) {W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hρ : IsPhaseMap p W Υ ρ Ω) {x₀ : ℝ} (n : ℤ) {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) (hΩ : ∀ᶠ z in 𝓝[upperHalfPlane] (x₀ : ℂ), z ∈ Ω)
    (hΨ : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x₀ : ℂ)) (𝓝 (arcPoint p n θ))) :
    ∃ t ∈ Ioo (n : ℝ) (n + 1), PeriodicBoundaryAux.boundaryArgP p t = θ ∧
      Tendsto ρ (𝓝[upperHalfPlane] (x₀ : ℂ)) (𝓝 (t : ℂ)) := by
  obtain ⟨t, ht, htθ⟩ := PeriodicBoundaryAux.exists_boundaryArgP_eq hp n hθ
  have hΥt := PeriodicBoundaryAux.tendsto_upsilon_arcPoint hp hΥ ht
  rw [htθ] at hΥt
  exact ⟨t, ht, htθ, tendsto_of_boundaryCorrespondence
    (PeriodicBoundaryAux.hasBoundaryCorrespondence_upsilon hp hΥ) hρ hΩ hΨ hΥt⟩

/-- **Zeros.** At a zero `τ_n = τ (k + 1) > a_p`, `ϱ_p(z) → n` as `z → τ_n` in `ℍ`, for every
`p > 0`. Crosscut argument in the `ϱ`-plane (`tendsto_of_crosscut`) with the semicircles
`|ζ - n| = r`, `0 < r < 1/2`:
* their images under `Υ_p` lie in `Δ_p` (`upsilon_mem_imageDomain`), and their end values
  `arcPoint p n θ_p(n + r)`, `arcPoint p (n - 1) θ_p(n - r)` are boundary values of `Ψ_p` at
  points of `(τ_n, τ_{n+1})` and `(τ_{n-1}, τ_n)` (`exists_arc_preimage`); so `exists_forall_ne`
  separates `Ψ_p(D_s)` from them;
* just right of `τ_n`, `θ_p(x) → θ⁺(τ_n) = π/2 (1 - min(1,p))` (Lemma 3.5), so the boundary value
  `t` of `ϱ_p` at such an `x` (`tendsto_phase_of_arc`) satisfies `n < t < n + r/2`. -/
theorem tendsto_phase_zero {p : ℝ} (hp : 0 < p) {φ W Υ ρ : ℂ → ℂ} {a : ℝ} {τ σ : ℕ → ℝ}
    (hφ : IsExtremal p φ) (hτ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W)
    (hconf : ConformalImage p W) (hΥ : IsPeriodicPrimitive p Υ)
    (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W)) (ha : 0 < a)
    (hQ : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W)
    (hrel : BoundaryRelationStatement p φ W) (hpos : PositiveIntervalStatement p φ W τ)
    (hcurve : BoundaryCurveStatement p W τ σ) (k : ℕ)
    (hzero : Tendsto (boundaryArg p φ) (𝓝[>] (τ (k + 1))) (𝓝 (Real.pi / 2 * (1 - min 1 p))))
    (hak : a < τ (k + 1)) :
    Tendsto ρ (𝓝[upperHalfPlane] (τ (k + 1) : ℂ)) (𝓝 (((k + 1 : ℕ) : ℝ) : ℂ)) := by
  have hΥd := PeriodicBoundaryAux.differentiableOn_upsilon hΥ
  have hΥinj := PeriodicMapAux.injOn_of_isPeriodicPrimitive hp hΥ
  have hΨd := hW.differentiableOn_shiftedMap
  have hΨbc := shiftedMapBoundaryCorrespondence p φ W hp hφ hW hconf
  have hmono := PeriodicBoundaryAux.boundaryArgP_strictMonoOn hp ((k + 1 : ℕ) : ℤ)
  have hleft := PeriodicBoundaryAux.tendsto_boundaryArgP_left hp ((k + 1 : ℕ) : ℤ)
  refine tendsto_of_crosscut hΥd hΥinj hρ hΨd.continuousOn (r₀ := 1 / 2) (by norm_num) ?_
  intro r hr hr2
  set t₀ : ℝ := ((k + 1 : ℕ) : ℝ) with ht₀
  have hcast1 : (((k + 1 : ℕ) : ℤ) : ℝ) = t₀ := Int.cast_natCast (k + 1)
  have hcast0 : (((k : ℕ) : ℤ) : ℝ) = (k : ℝ) := Int.cast_natCast k
  have ht₀k : t₀ = k + 1 := by
    rw [ht₀]
    push_cast
    ring
  -- the ends of the semicircle and the values of `Υ_p` there
  have hI₁ : t₀ + r ∈ Ioo ((((k + 1 : ℕ) : ℤ) : ℝ)) ((((k + 1 : ℕ) : ℤ) : ℝ) + 1) := by
    rw [hcast1]
    constructor <;> linarith
  have hI₂ : t₀ - r ∈ Ioo ((((k : ℕ) : ℤ) : ℝ)) ((((k : ℕ) : ℤ) : ℝ) + 1) := by
    rw [hcast0]
    constructor <;> linarith
  have hmono₀ := PeriodicBoundaryAux.boundaryArgP_strictMonoOn hp ((k : ℕ) : ℤ)
  have hθ₁ : PeriodicBoundaryAux.boundaryArgP p (t₀ + r) ∈ periodicArcRange p :=
    ⟨PeriodicMapAux.lt_of_strictMonoOn_of_tendsto_left hmono hleft hI₁,
      PeriodicMapAux.lt_of_strictMonoOn_of_tendsto_right hmono
        (PeriodicBoundaryAux.tendsto_boundaryArgP_right hp _) hI₁⟩
  have hθ₂ : PeriodicBoundaryAux.boundaryArgP p (t₀ - r) ∈ periodicArcRange p :=
    ⟨PeriodicMapAux.lt_of_strictMonoOn_of_tendsto_left hmono₀
        (PeriodicBoundaryAux.tendsto_boundaryArgP_left hp _) hI₂,
      PeriodicMapAux.lt_of_strictMonoOn_of_tendsto_right hmono₀
        (PeriodicBoundaryAux.tendsto_boundaryArgP_right hp _) hI₂⟩
  have hΥ₁ := PeriodicBoundaryAux.tendsto_upsilon_arcPoint hp hΥ hI₁
  have hΥ₂ := PeriodicBoundaryAux.tendsto_upsilon_arcPoint hp hΥ hI₂
  -- the same end values are boundary values of `Ψ_p` off `τ_n`
  obtain ⟨x₁, hx₁, hΨ₁⟩ := exists_arc_preimage hτ hrel hcurve (k + 1)
    ⟨(arcStart_le p (k + 1)).trans_lt hθ₁.1, hθ₁.2⟩
  obtain ⟨x₂, hx₂, hΨ₂⟩ := exists_arc_preimage hτ hrel hcurve k
    ⟨(arcStart_le p k).trans_lt hθ₂.1, hθ₂.2⟩
  obtain ⟨s₁, hs₁, hdisj⟩ := exists_forall_ne hΥd hΨd hconf.1 hΨbc (x₀ := τ (k + 1))
    (fun ζ hζ hζr ↦ by
      rw [hconf.2]
      refine upsilon_mem_imageDomain hp hΥ k hζ ?_
      have h := (abs_re_le_norm (ζ - t₀)).trans_eq hζr
      rw [sub_re, ofReal_re, abs_le] at h
      linarith [h.1]) hΥ₁ hΥ₂ hx₁.1.ne' hx₂.2.ne hΨ₁ hΨ₂
  set s := min s₁ (τ (k + 1) - a)
  have hs0 : 0 < s := lt_min hs₁ (sub_pos.2 hak)
  refine ⟨s, hs0, fun z hz hzs ↦ mem_phaseDomain_of_near hQ ha hz
    (hzs.trans_le (min_le_right _ _)),
    fun z hz hzs ζ hζ hζr ↦ hdisj z hz (hzs.trans_le (min_le_left _ _)) ζ hζ hζr, ?_⟩
  -- a point of `D_s` where `ϱ_p` is close to `n`
  have hI₃ : t₀ + r / 2 ∈ Ioo ((((k + 1 : ℕ) : ℤ) : ℝ)) ((((k + 1 : ℕ) : ℤ) : ℝ) + 1) := by
    rw [hcast1]
    constructor <;> linarith
  have hθm : Real.pi / 2 * (1 - min 1 p) < PeriodicBoundaryAux.boundaryArgP p (t₀ + r / 2) :=
    PeriodicMapAux.lt_of_strictMonoOn_of_tendsto_left hmono hleft hI₃
  have hlt : τ (k + 1) < min (τ (k + 1 + 1)) (τ (k + 1) + s / 2) :=
    lt_min (hτ.strictMono (Nat.lt_succ_self _)) (by linarith)
  obtain ⟨x, hxθ, hxI⟩ := ((hzero.eventually (gt_mem_nhds hθm)).and (Ioo_mem_nhdsGT hlt)).exists
  have hxn : x ∈ Ioo (τ (k + 1)) (τ (k + 1 + 1)) := ⟨hxI.1, hxI.2.trans_le (min_le_left _ _)⟩
  have hdata := arc_data hτ hrel hpos hcurve hxn
  have hθx : boundaryArg p φ x ∈ periodicArcRange p := by
    refine ⟨?_, hdata.1.2⟩
    have h1 := hdata.1.1
    simpa [arcStart] using h1
  obtain ⟨t, ht, htθ, hρt⟩ := tendsto_phase_of_arc hp hΥ hρ ((k + 1 : ℕ) : ℤ) hθx
    (eventually_mem_phaseDomain hQ ha (hak.trans hxI.1)) hdata.2
  have htlt : t < t₀ + r / 2 := by
    by_contra hcon
    push Not at hcon
    have h := hmono.monotoneOn hI₃ ht hcon
    rw [htθ] at h
    linarith
  rw [hcast1] at ht
  have hball : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ ball (x : ℂ) (s / 2) :=
    nhdsWithin_le_nhds (ball_mem_nhds _ (by positivity))
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ),
      dist (ρ z) t < r / 2 ∧ z ∈ ball (x : ℂ) (s / 2) ∧ z ∈ upperHalfPlane :=
    ((Metric.tendsto_nhds.1 hρt) (r / 2) (by positivity)).and (hball.and self_mem_nhdsWithin)
  have := nhdsWithin_upperHalfPlane_neBot x
  obtain ⟨z, hz1, hz2, hz3⟩ := hev.exists
  rw [mem_ball, dist_eq_norm] at hz2
  rw [dist_eq_norm] at hz1
  refine ⟨z, hz3, ?_, ?_⟩
  · have hxs := hxI.2.trans_le (min_le_right _ _)
    calc ‖z - τ (k + 1)‖ = ‖(z - x) + ((x - τ (k + 1) : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖z - x‖ + ‖((x - τ (k + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < s / 2 + s / 2 := by
          rw [norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hxI.1)]
          linarith
      _ = s := by ring
  · calc ‖ρ z - t₀‖ = ‖(ρ z - t) + ((t - t₀ : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖ρ z - t‖ + ‖((t - t₀ : ℝ) : ℂ)‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := by
          rw [norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.2 ht.1)]
          linarith
      _ = r := by ring

end PWExtremals.PhaseRealBoundaryAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology PhaseRealBoundaryAux

/-- **The real boundary values of `ϱ_p`** (`PhaseRealBoundaryStatement`, tex line 993), from the
data of §3 (`MainAssemblyAux.SectionThree`: the boundary relation (3.15), the interval relation
`V_p + θ_p = -πpn`, Lemma 3.5 at the zeros and the boundary curves (3.17)–(3.18)). The
hypotheses `CorrectionLimit` and `PeriodicImage` of the statement are not used; evenness of `φ`
enters through Lemma 6.3 and to reuse `τ` for the negative zeros. -/
theorem phaseRealBoundary_of_sectionThree {p : ℝ}
    (hD : ∀ φ W : ℂ → ℂ, IsExtremal p φ → IsNormalizedPrimitive p φ W →
      MainAssemblyAux.SectionThree p φ W) :
    PhaseRealBoundaryStatement p := by
  intro hp φ W Υ ρ a τ hφ hev hτ hW _ hconf hax hΥ _ hρ ha htip x hx
  have D := hD φ W hφ hW
  have hσ : ZeroEnumeration (fun z ↦ φ (-z)) τ := by
    have h : (fun z ↦ φ (-z)) = φ := funext hev
    rw [h]
    exact hτ
  have hcurve := D.curve τ τ hτ hσ
  have hpos := D.positive τ hτ
  have hrel := D.relation
  have hQ := phaseDomainQuadrant p hp φ W a hφ hev hW hconf hax ha htip
  have hx0 : 0 < x := ha.trans hx
  by_cases hφx : φ x = 0
  · obtain ⟨n, hn, hτn⟩ := hτ.surj x hx0 hφx
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨((k + 1 : ℕ) : ℝ), ?_, fun m _ hτm ↦ ?_⟩
    · rw [← hτn]
      exact tendsto_phase_zero hp hφ hτ hW hconf hΥ hρ ha hQ hrel hpos hcurve k
        (D.zeroArg (τ (k + 1)) (hτ.isZero _ hn)).1 (by rw [hτn]; exact hx)
    · rw [hτ.strictMono.injective (hτm.trans hτn.symm)]
  · have hτtop := ZeroEnumeration.tendsto_atTop hφ.1.1.1.1
      (by rw [hφ.1.2]; exact one_ne_zero) hτ
    obtain ⟨m, hm⟩ := hτ.exists_mem_Ioo hτtop hx0 hφx
    have hdata := arc_data hτ hrel hpos hcurve hm
    have hθ : boundaryArg p φ x ∈ periodicArcRange p := by
      refine ⟨?_, hdata.1.2⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have haI : a ∈ Ioo (τ 0) (τ (0 + 1)) := ⟨by rw [hτ.zero_eq]; exact ha, hx.trans hm.2⟩
        have hta := boundaryArg_tip hτ hrel hpos hcurve haI htip
        have hlt := strictMonoOn_boundaryArg hτ hrel 0 haI hm hx
        have hle : Real.pi / 2 * (1 - min 1 p) ≤ Real.pi / 2 := by
          have := le_min zero_le_one hp.le
          nlinarith [Real.pi_pos]
        linarith
      · have h1 := hdata.1.1
        simpa [arcStart, hm0.ne'] using h1
    obtain ⟨t, -, -, hρt⟩ := tendsto_phase_of_arc hp hΥ hρ (m : ℤ) hθ
      (eventually_mem_phaseDomain hQ ha hx) hdata.2
    exact ⟨t, hρt, fun n hn hτn ↦ absurd (hτ.isZero n hn) (by rw [hτn]; exact hφx)⟩

/-- `PhaseRealBoundaryStatement p` for `p > 0` from the literature inputs of §§2–6 at `p`
(through `MainAssemblyAux.sectionThree`). -/
theorem phaseRealBoundary_of_inputs {p : ℝ} (hp : 0 < p)
    (hI : MainAssemblyAux.LiteratureInputs p) : PhaseRealBoundaryStatement p :=
  phaseRealBoundary_of_sectionThree fun _ _ hφ hW ↦ MainAssemblyAux.sectionThree hp hI hφ hW

/-! ### The main theorems without the open target `PhaseRealBoundaryStatement` -/

/-- **Theorem 1.3** (`thm:analyticity`) from the literature inputs alone: the hypotheses of
`theorem13_of_literature` without the open target `PhaseRealBoundaryStatement`, which is now
proved (`phaseRealBoundary_of_inputs`). -/
theorem theorem13_of_literature'
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput) :
    Theorem13 :=
  theorem13_of_literature hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS fun p hp ↦
    phaseRealBoundary_of_inputs hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩

/-- **Theorem 1.4** (`thm:radius`): the hypotheses of `theorem14_of_literature` without the
open target `PhaseRealBoundaryStatement` (case `2/p ∉ ℕ`), which is now proved
(`phaseRealBoundary_of_inputs`). The open targets of the integer case remain. -/
theorem theorem14_of_literature'
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    (hSt : StieltjesInversionInput)
    -- open formalization targets
    (hIC : ∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → IntegerCaseHerglotzStatement p)
    (hEI : ∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → EndpointIntegrabilityStatement p) :
    Theorem14 :=
  theorem14_of_literature hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS hSt
    (fun p hp _ ↦
      phaseRealBoundary_of_inputs hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩)
    hIC hEI

/-- **Theorem 1.2** (`thm:monotonicity`): the hypotheses of `theorem12_of_literature` without the
open target `PhaseRealBoundaryStatement`, which is now proved (`phaseRealBoundary_of_inputs`).
The open targets `RegularizedIdentityStatement`, `CorrectionInHardyStatement` and
`KeyInequalityStatement` remain. -/
theorem theorem12_of_literature'
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput)
    (hH : HerglotzRepresentationInput) (hS : SchwarzReflectionInput)
    (hMon : MontelInput) (hHP : HardyPoissonInput) (hBIP : BoundedImaginaryPartInput)
    (hHopf : HopfLemmaInput) (hEMP : ExtendedMinimumPrincipleInput)
    -- open formalization targets
    (hRI : ∀ p : ℝ, 0 < p → RegularizedIdentityStatement p)
    (hCH : ∀ p : ℝ, 0 < p → CorrectionInHardyStatement p)
    (hKI : ∀ p : ℝ, 0 < p → KeyInequalityStatement p) :
    Theorem12 :=
  theorem12_of_literature hex hge hE hM hO hCL hR hB hhad hRM hUP hAI hH hS hMon hHP hBIP hHopf
    hEMP (fun p hp ↦
      phaseRealBoundary_of_inputs hp ⟨hM p hp, hO p hp, hCL, hR, hB, hhad, hRM, hUP, hAI, hH⟩)
    hRI hCH hKI

end PWExtremals
