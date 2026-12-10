/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ConformalImage
public import PWExtremals.Proofs.ImageDomain

/-!
# The boundary hypotheses of Theorem 3.6 from the boundary arcs

Proofs of `BoundaryLimitStatement` and `FrontierClusterStatement` (the hypotheses of
`conformalImage_of_boundary`, Theorem 3.6, tex line 666) from `BoundaryArcStatement`
((3.16)–(3.18) and Lemma 3.5 in the coordinates of `ImageDomain`).

* `boundaryLimit_of_boundaryArc`: outside the countable set formed by `0` and the real zeros
  of `φ`, every real point lies in a gap `(τ_n, τ_{n+1})` or `(-σ_{n+1}, -σ_n)`, where `Ψ_p` has
  a limit on a boundary arc, which lies on `∂Δ_p` (`arcPoint_mem_frontier`).
* `frontierCluster_of_boundaryArc`: by `FrontierImageDomainStatement`, a frontier point is
  an arc point `arcPoint p n θ` (or its reflection) with `θ` in the closure of the arc range.
  Taking arc parameters `θ_k → θ`, the real points `x_k` given by the arc clauses have a
  convergent subsequence in the compact closed gap, and the arc point is a cluster value of
  `Ψ_p` at the limit (`mapClusterPt_of_tendsto_seq`). Corners need no limit at the zeros.
* `boundaryArc_of_boundaryCurve`: `BoundaryArcStatement` from Group B's
  `BoundaryRelationStatement` and `BoundaryCurveStatement`.
* `conformalImage_of_boundaryArc`: Theorem 3.6 for an extremal function, from
  `BoundaryArcStatement` and `BoundarySurjectivityStatement` (univalence is unconditional).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-- If `F` tends to `w k` at the real points `x k` (from `ℍ`), `x k → x` and `w k → w`, then
`w` is a cluster value of `F` at `x` from `ℍ`. -/
theorem mapClusterPt_of_tendsto_seq {F : ℂ → ℂ} {x : ℕ → ℝ} {x₀ : ℝ} {w : ℕ → ℂ} {w₀ : ℂ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (h : ∀ k, Tendsto F (𝓝[upperHalfPlane] (x k : ℂ)) (𝓝 (w k))) :
    MapClusterPt w₀ (𝓝[upperHalfPlane] (x₀ : ℂ)) F := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨u, hu, hxu, huU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨s', hs's, hs', hws'⟩ := _root_.mem_nhds_iff.1 hs
  have hxc : Tendsto (fun k ↦ (x k : ℂ)) atTop (𝓝 (x₀ : ℂ)) :=
    (continuous_ofReal.tendsto x₀).comp hx
  obtain ⟨k, hku, hks⟩ :=
    ((hxc.eventually (hu.mem_nhds hxu)).and (hw.eventually (hs'.mem_nhds hws'))).exists
  have := nhdsWithin_upperHalfPlane_neBot (x k)
  have h1 : ∀ᶠ z in 𝓝[upperHalfPlane] (x k : ℂ), z ∈ u := nhdsWithin_le_nhds (hu.mem_nhds hku)
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x k : ℂ), z ∈ u ∧ z ∈ upperHalfPlane ∧ F z ∈ s' :=
    h1.and (eventually_mem_nhdsWithin.and ((h k).eventually (hs'.mem_nhds hks)))
  obtain ⟨z, hzu, hzH, hzs⟩ := hev.exists
  exact ⟨z, huU ⟨hzu, hzH⟩, hs's hzs⟩

/-- `arcPoint p n` is continuous at every `θ` with `sin θ ≠ 0`. -/
theorem continuousAt_arcPoint (p : ℝ) (n : ℤ) {θ : ℝ} (hs : Real.sin θ ≠ 0) :
    ContinuousAt (arcPoint p n) θ := by
  unfold arcPoint
  have : ContinuousAt (fun θ ↦ Real.log (Real.sin θ)) θ :=
    (Real.continuousAt_log hs).comp Real.continuous_sin.continuousAt
  exact (continuous_ofReal.continuousAt.comp this).add
    ((continuous_ofReal.comp (by fun_prop)).continuousAt.mul continuousAt_const)

/-- `BoundaryLimitStatement` from `BoundaryArcStatement`: outside `0` and the real zeros of
`φ` (a countable set), `Ψ_p` has a limit on a boundary arc, which lies on `∂Δ_p`. -/
theorem boundaryLimit_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hp : 0 < p)
    (hφ : Differentiable ℂ φ) (hφ0 : φ 0 = 1) (h : BoundaryArcStatement p φ W) :
    BoundaryLimitStatement p W := by
  obtain ⟨τ, σ, hτ, hσ, hpos, -, hneg, -⟩ := h
  have hτt := hτ.tendsto_atTop hφ (by simp [hφ0])
  have hσt := hσ.tendsto_atTop (hφ.comp differentiable_neg) (by simp [hφ0])
  have hcount : ({0} ∪ range τ ∪ range (fun n ↦ -σ n) : Set ℝ).Countable :=
    ((countable_singleton 0).union (countable_range τ)).union (countable_range _)
  filter_upwards [hcount.ae_notMem volume] with x hx
  simp only [mem_union, mem_singleton_iff, mem_range, not_or] at hx
  obtain ⟨⟨hx0, hxτ⟩, hxσ⟩ := hx
  rcases lt_or_gt_of_ne hx0 with hneg' | hpos'
  · have hz : φ (-((-x : ℝ) : ℂ)) ≠ 0 := by
      intro hz0
      obtain ⟨n, -, hn⟩ := hσ.surj (-x) (neg_pos.2 hneg') hz0
      exact hxσ ⟨n, by linarith⟩
    obtain ⟨n, hn⟩ := hσ.exists_mem_Ioo hσt (neg_pos.2 hneg') hz
    obtain ⟨θ, hθ, hlim⟩ := hneg n (-x) hn
    refine ⟨_, reflectHalf_arcPoint_mem_frontier hp hθ, ?_⟩
    simpa using hlim
  · have hz : φ (x : ℂ) ≠ 0 := by
      intro hz0
      obtain ⟨n, -, hn⟩ := hτ.surj x hpos' hz0
      exact hxτ ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hτ.exists_mem_Ioo hτt hpos' hz
    obtain ⟨θ, hθ, hlim⟩ := hpos n x hn
    exact ⟨_, arcPoint_mem_frontier hp hθ, hlim⟩

/-- The cluster-value step for one gap: if every arc point `arcPoint p n θ`, `θ ∈ arcRange p n`,
is the limit of `F` at some point of the bounded interval `(a, b)` (after the reflection `g`
and the sign change `ε`), then so is, as a cluster value, every arc point with parameter in
the closure of the range (corners included). -/
theorem exists_mapClusterPt_of_arc {p : ℝ} {n : ℕ} {F : ℂ → ℂ} {a b ε : ℝ} {g : ℂ → ℂ}
    (hg : Continuous g)
    (honto : ∀ θ ∈ arcRange p n, ∃ x ∈ Ioo a b,
      Tendsto F (𝓝[upperHalfPlane] ((ε * x : ℝ) : ℂ)) (𝓝 (g (arcPoint p n θ))))
    {θ : ℝ} (hθ : θ ∈ closure (arcRange p n)) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ x : ℝ, MapClusterPt (g (arcPoint p n θ)) (𝓝[upperHalfPlane] (x : ℂ)) F := by
  obtain ⟨t, htmem, htlim⟩ := mem_closure_iff_seq_limit.1 hθ
  choose xs hxs hlim using fun k ↦ honto (t k) (htmem k)
  obtain ⟨x₀, -, ψ, hψ, hxψ⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ Ioo_subset_Icc_self (hxs k) : ∀ k, xs k ∈ Icc a b)
  have hcont : ContinuousAt (fun θ ↦ g (arcPoint p n θ)) θ :=
    hg.continuousAt.comp (continuousAt_arcPoint p n
      (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).ne')
  have hw : Tendsto (fun k ↦ g (arcPoint p n (t (ψ k)))) atTop (𝓝 (g (arcPoint p n θ))) :=
    hcont.tendsto.comp (htlim.comp hψ.tendsto_atTop)
  have hx : Tendsto (fun k ↦ ε * xs (ψ k)) atTop (𝓝 (ε * x₀)) := hxψ.const_mul ε
  exact ⟨ε * x₀, mapClusterPt_of_tendsto_seq hx hw fun k ↦ hlim (ψ k)⟩

/-- `FrontierClusterStatement` from `FrontierImageDomainStatement` and `BoundaryArcStatement`:
every frontier point of `Δ_p` is a cluster value of `Ψ_p` at a real point. -/
theorem frontierCluster_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hp : 0 < p)
    (hF : FrontierImageDomainStatement p) (h : BoundaryArcStatement p φ W) :
    FrontierClusterStatement p W := by
  obtain ⟨τ, σ, -, -, -, hposo, -, hnego⟩ := h
  intro w hw
  obtain ⟨n, θ, ⟨hθcl, hθ0, hθπ⟩, hwθ | hwθ⟩ := hF hp w hw
  · subst hwθ
    refine exists_mapClusterPt_of_arc (a := τ n) (b := τ (n + 1)) (ε := 1) (g := id)
      continuous_id (fun θ' hθ' ↦ ?_) hθcl hθ0 hθπ
    obtain ⟨x, hx, hlim⟩ := hposo n θ' hθ'
    exact ⟨x, hx, by simpa using hlim⟩
  · subst hwθ
    refine exists_mapClusterPt_of_arc (a := σ n) (b := σ (n + 1)) (ε := -1)
      (g := reflectHalf) continuous_reflectHalf (fun θ' hθ' ↦ ?_) hθcl hθ0 hθπ
    obtain ⟨x, hx, hlim⟩ := hnego n θ' hθ'
    exact ⟨x, hx, by simpa using hlim⟩

/-! ### `BoundaryArcStatement` from the boundary curves of `PowerIdentity` -/

/-- A point strictly between two consecutive terms of a zero enumeration is positive and is
not a zero. -/
theorem ZeroEnumeration.pos_ne_zero_of_mem_Ioo {φ : ℂ → ℂ} {τ : ℕ → ℝ}
    (h : ZeroEnumeration φ τ) {n : ℕ} {x : ℝ} (hx : x ∈ Ioo (τ n) (τ (n + 1))) :
    0 < x ∧ φ x ≠ 0 := by
  have hτn : 0 ≤ τ n := h.zero_eq ▸ h.strictMono.monotone (Nat.zero_le n)
  have hx0 : 0 < x := hτn.trans_lt hx.1
  refine ⟨hx0, fun hφx ↦ ?_⟩
  obtain ⟨m, -, hm⟩ := h.surj x hx0 hφx
  rw [← hm] at hx
  have h1 := h.strictMono.lt_iff_lt.1 hx.1
  have h2 := h.strictMono.lt_iff_lt.1 hx.2
  omega

/-- The point of `boundaryArc p n` with parameter `θ`, shifted by `-log (𝓜_p/π)`, is
`arcPoint p n θ`. -/
theorem boundaryArc_point_sub (p : ℝ) (n : ℕ) (θ : ℝ) :
    ((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
        ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I -
      (Real.log (extremalValue p / Real.pi) : ℂ) = arcPoint p n θ := by
  apply Complex.ext <;> simp [arcPoint]

/-- The reflected point of `boundaryArc p n` with parameter `θ`, shifted by
`-log (𝓜_p/π)`, is `reflectHalf (arcPoint p n θ)`. -/
theorem boundaryArc_point_reflect_sub (p : ℝ) (n : ℕ) (θ : ℝ) :
    (starRingEnd ℂ) (((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
        ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I) + (Real.pi : ℂ) * I -
      (Real.log (extremalValue p / Real.pi) : ℂ) = reflectHalf (arcPoint p n θ) := by
  apply Complex.ext <;> simp [arcPoint, reflectHalf]

/-- `BoundaryArcStatement` from Group B's boundary statements: the limits of `W_p` at the
real points off the zeros (`BoundaryRelationStatement`, Lemma 3.4) and the images of the gaps
between consecutive zeros ((3.17)–(3.18) with Lemma 3.5, `BoundaryCurveStatement`), translated
to `Ψ_p` and the coordinates of `ImageDomain`. -/
theorem boundaryArc_of_boundaryCurve {p : ℝ} {φ W : ℂ → ℂ} {τ σ : ℕ → ℝ}
    (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hrel : BoundaryRelationStatement p φ W) (hcurve : BoundaryCurveStatement p W τ σ) :
    BoundaryArcStatement p φ W := by
  set L : ℂ := (Real.log (extremalValue p / Real.pi) : ℂ) with hL
  have key : ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 →
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue W x - L)) :=
    fun x hx hφx ↦ (hrel x hx hφx).1.sub_const L
  have hneg' : ∀ {n : ℕ} {x : ℝ}, x ∈ Ioo (σ n) (σ (n + 1)) →
      -x ∈ Ioo (-σ (n + 1)) (-σ n) ∧ -x ≠ 0 ∧ φ ((-x : ℝ) : ℂ) ≠ 0 := by
    intro n x hx
    obtain ⟨hx0, hφx⟩ := hσ.pos_ne_zero_of_mem_Ioo hx
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith, by simpa using hφx⟩
  refine ⟨τ, σ, hτ, hσ, ?_, ?_, ?_, ?_⟩
  · intro n x hx
    obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
    have hmem : boundaryValue W x ∈ boundaryArc p n := hcurve.1 n ▸ mem_image_of_mem _ hx
    obtain ⟨θ, hθ, hθeq⟩ := hmem
    refine ⟨θ, hθ, ?_⟩
    have := key x hx0.ne' hφx
    rwa [hθeq, hL, boundaryArc_point_sub] at this
  · intro n θ hθ
    have hmem : ((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
        ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I ∈ boundaryArc p n := ⟨θ, hθ, rfl⟩
    rw [← hcurve.1 n] at hmem
    obtain ⟨x, hx, hxeq⟩ := hmem
    obtain ⟨hx0, hφx⟩ := hτ.pos_ne_zero_of_mem_Ioo hx
    refine ⟨x, hx, ?_⟩
    have := key x hx0.ne' hφx
    rwa [hxeq, hL, boundaryArc_point_sub] at this
  · intro n x hx
    obtain ⟨hmx, hx0, hφx⟩ := hneg' hx
    have hmem : boundaryValue W (-x) ∈
        (fun w ↦ (starRingEnd ℂ) w + (Real.pi : ℂ) * I) '' boundaryArc p n :=
      hcurve.2 n ▸ mem_image_of_mem _ hmx
    obtain ⟨_, ⟨θ, hθ, rfl⟩, hθeq⟩ := hmem
    refine ⟨θ, hθ, ?_⟩
    have := key (-x) hx0 hφx
    rw [← hθeq, hL, boundaryArc_point_reflect_sub] at this
    simpa using this
  · intro n θ hθ
    have hmem : (starRingEnd ℂ) (((Real.log (extremalValue p / Real.pi) +
        Real.log (Real.sin θ) : ℝ) : ℂ) + ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I) +
        (Real.pi : ℂ) * I ∈
        (fun w ↦ (starRingEnd ℂ) w + (Real.pi : ℂ) * I) '' boundaryArc p n :=
      mem_image_of_mem _ ⟨θ, hθ, rfl⟩
    rw [← hcurve.2 n] at hmem
    obtain ⟨y, hy, hyeq⟩ := hmem
    have hx : -y ∈ Ioo (σ n) (σ (n + 1)) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨-, hy0, hφy⟩ := hneg' hx
    rw [neg_neg] at hy0 hφy
    refine ⟨-y, hx, ?_⟩
    have := key y hy0 hφy
    rw [hyeq, hL, boundaryArc_point_reflect_sub] at this
    simpa using this

/-! ### Theorem 3.6 from the boundary arcs -/

/-- Theorem 3.6 (`e:cf:onto`) for an extremal function: `Ψ_p` maps `ℍ` conformally onto `Δ_p`,
given the boundary arcs (`BoundaryArcStatement`) and Lemma 3.7. Univalence (Lemma 3.4) and the
geometry of `∂Δ_p` (`frontierImageDomain`) are proved. -/
theorem conformalImage_of_boundaryArc {p : ℝ} {φ W : ℂ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hArc : BoundaryArcStatement p φ W)
    (hBS : BoundarySurjectivityStatement) : ConformalImage p W := by
  have hinj : InjOn W upperHalfPlane :=
    hW.injOn (hφ.extremalValue_pos hp) fun z hz ↦ im_cauchyG_pos hp hφ hz
  exact conformalImage_of_boundary hp hW hinj
    (frontierCluster_of_boundaryArc hp (frontierImageDomain p) hArc)
    (boundaryLimit_of_boundaryArc hp hφ.1.1.1.1 hφ.1.2 hArc) hBS

end PWExtremals
