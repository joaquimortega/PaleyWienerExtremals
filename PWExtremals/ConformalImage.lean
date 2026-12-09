/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ImageDomain
public import PWExtremals.BoundarySurjectivity
public import PWExtremals.PowerIdentity

/-!
# Theorem 3.6: `Ψ_p` maps `ℍ` conformally onto `Δ_p`

Theorem 3.6 (`e:cf:onto`, tex lines 652–666): the shifted map `Ψ_p = W_p - log (𝓜_p / π)`
maps the upper half-plane conformally onto the image domain `Δ_p`.

The paper deduces it from Lemma 3.7 after observing that "the preceding discussion shows that
`Ψ_p` maps `ℍ` into `Δ_p`" and that real points other than `0` and the zeros are mapped to
finite points of `∂Δ_p`. The inclusion `Ψ_p(ℍ) ⊆ Δ_p` is not proved in the paper. Here it is
deduced (`mapsTo_imageDomain`) from the boundary correspondence in the form
`FrontierClusterStatement` (every point of `∂Δ_p` is a cluster value of `Ψ_p` at a real
point), by the open mapping theorem, injectivity and connectedness.

## Main results

* `notMem_image_of_mapClusterPt`: an injective holomorphic map of `ℍ` does not attain its
  cluster values at real boundary points.
* `mapsTo_imageDomain`: `Ψ_p(ℍ) ⊆ Δ_p`.
* `conformalImage_of_boundary`: Theorem 3.6, i.e. `ConformalImage p W`, from univalence
  (Lemma 3.4), `FrontierClusterStatement`, `BoundaryLimitStatement` and Lemma 3.7.
* `boundaryArc_eq`, `arcPoint_corner_eq`, `ZeroCornerLimitStatement.tendsto_shiftedMap`:
  translation of the boundary curves and corner limits of `PowerIdentity` (`boundaryArc`,
  `ZeroCornerLimitStatement`) into the coordinates `arcPoint`, `arcRange` of `ImageDomain`.
* `ShiftedMapBoundaryCorrespondenceStatement`: the boundary correspondence of `Ψ_p` (supplier
  of the interface `HasBoundaryCorrespondence`, used in §5 and §9).

## Hypotheses supplied by other modules

* `InjOn W upperHalfPlane`: univalence part of Lemma 3.4 (`Univalence`, `CauchyTransform`).
* `BoundaryArcStatement`: Lemma 3.4, (3.16)–(3.18) and Lemma 3.5 in the coordinates of
  `ImageDomain` (`PowerIdentity`). Together with `arcPoint_mem_frontier`,
  `reflectHalf_arcPoint_mem_frontier` and `FrontierImageDomainStatement` it yields
  `BoundaryLimitStatement` and `FrontierClusterStatement` (see the module guide). The corners
  (`p < 1`) are cluster values as limits of arc points, so Theorem 3.6 does not need the limits
  of `Ψ_p` at the zeros; these are `ZeroLimitExistsStatement` and `ZeroCornerLimitStatement`
  of `PowerIdentity`, used in §4 (`Uniqueness`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-! ### Hypotheses on the boundary behaviour of `Ψ_p` -/

/-- Boundary values (the hypothesis of Lemma 3.7 for `Ψ_p`): for almost every real `x`,
`Ψ_p(z)` tends to a finite point of `∂Δ_p` as `z → x` in `ℍ`. The exceptional set is `{0}`
together with the zeros of `φ_p`. -/
def BoundaryLimitStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ᵐ x : ℝ, ∃ w ∈ frontier (imageDomain p),
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

/-- Boundary correspondence: every point of `∂Δ_p` is a cluster value of `Ψ_p` at a real
boundary point (the boundary arcs are images of the intervals between consecutive zeros,
the corners for `p < 1` are limits of arc points). This is the converse inclusion that the
paper leaves implicit when it says that `Ψ_p` maps `ℍ` into `Δ_p`. -/
def FrontierClusterStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ w ∈ frontier (imageDomain p), ∃ x : ℝ,
    MapClusterPt w (𝓝[upperHalfPlane] (x : ℂ)) (shiftedMap p W)

/-- The boundary curves (3.16)–(3.18) with Lemma 3.5, in the coordinates of `ImageDomain`
(supplied by `PowerIdentity`). Here `τ` enumerates the positive zeros of `φ` and `σ` those of
`φ(-z)`, so that `τ_{-n} = -σ n`:

* `Ψ_p` has a limit at every `x ∈ (τ_n, τ_{n+1})`, a point `arcPoint p n θ` of the boundary
  arc of `S_n^+` with `θ = θ_p(x) ∈ arcRange p n`, and every such arc point is attained;
* symmetrically on the negative axis, with the reflected arcs of `S_n^-` (Lemma 3.5 applied
  to the negative zeros; the paper says "by symmetry", tex line 550).

Proving `BoundaryLimitStatement` and `FrontierClusterStatement` from this is elementary (see
the module guide). The limits at the zeros (the corners, `p < 1`) are not part of this
statement: Theorem 3.6 does not need them, and they are `ZeroLimitExistsStatement` and
`ZeroCornerLimitStatement` in `PowerIdentity` (`arcPoint_corner_eq` translates the values). -/
def BoundaryArcStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∃ τ σ : ℕ → ℝ, ZeroEnumeration φ τ ∧ ZeroEnumeration (fun z ↦ φ (-z)) σ ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (τ n) (τ (n + 1)), ∃ θ ∈ arcRange p n,
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ))) ∧
    (∀ n : ℕ, ∀ θ ∈ arcRange p n, ∃ x ∈ Ioo (τ n) (τ (n + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ))) ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (σ n) (σ (n + 1)), ∃ θ ∈ arcRange p n,
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n θ)))) ∧
    (∀ n : ℕ, ∀ θ ∈ arcRange p n, ∃ x ∈ Ioo (σ n) (σ (n + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n θ))))

/-- Boundary correspondence of `Ψ_p` (supplier of the interface `HasBoundaryCorrespondence`
for `Ψ_p`, used by `Monotonicity` and `ZeroExpansion`): if `Ψ_p(x + iy) → w` as `y → 0⁺` and
`Ψ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. The finite points of `∂Δ_p` are arc points and
corners, each the boundary value at a single real point (tips and channel ends lie at
`u = -∞`). Planned; it is a Carathéodory-type statement (see the module guide). -/
def ShiftedMapBoundaryCorrespondenceStatement (p : ℝ) : Prop :=
  ∀ φ W : ℂ → ℂ, 0 < p → IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
    HasBoundaryCorrespondence (shiftedMap p W)

/-! ### The boundary curves of `PowerIdentity` in the coordinates of `ImageDomain` -/

/-- The image curve `boundaryArc p n` of `PowerIdentity` ((3.17)–(3.18)) is the arc
`arcPoint p n '' arcRange p n` of `ImageDomain` shifted by `log(𝓜_p/π)`. -/
theorem boundaryArc_eq (p : ℝ) (n : ℕ) :
    boundaryArc p n = (fun w ↦ w + (Real.log (extremalValue p / Real.pi) : ℂ)) ''
      (arcPoint p n '' arcRange p n) := by
  ext w
  simp only [boundaryArc, arcRange, arcStart, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨arcPoint p n θ, ⟨θ, hθ, rfl⟩, ?_⟩
    apply Complex.ext
    · simp [arcPoint, add_comm]
    · simp [arcPoint]
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    apply Complex.ext
    · simp [arcPoint, add_comm]
    · simp [arcPoint]

/-- For `p < 1` the corner `arcPoint p n (π(1 - p)/2)` is `log cos(πp/2) + i V⁺(τ_n)`. -/
theorem arcPoint_corner_eq {p : ℝ} (hp1 : p < 1) (n : ℕ) :
    arcPoint p n (Real.pi / 2 * (1 - p)) =
      (Real.log (Real.cos (Real.pi * p / 2)) : ℂ) + (vPlus p n : ℂ) * I := by
  have hm : min 1 p = p := min_eq_right hp1.le
  have hs : Real.sin (Real.pi / 2 * (1 - p)) = Real.cos (Real.pi * p / 2) := by
    rw [show Real.pi / 2 * (1 - p) = Real.pi / 2 - Real.pi * p / 2 by ring,
      Real.sin_pi_div_two_sub]
  apply Complex.ext
  · simp [arcPoint, hs]
  · simp [arcPoint, vPlus, hm]
    ring

/-- The corner limits of `PowerIdentity` in the coordinates of `ImageDomain`: for `p < 1`,
`Ψ_p(z) → arcPoint p n (π(1 - p)/2)` as `z → τ_n` and
`Ψ_p(z) → reflectHalf (arcPoint p n (π(1 - p)/2))` as `z → -σ_n` in `ℍ`, `n ≥ 1`. -/
theorem ZeroCornerLimitStatement.tendsto_shiftedMap {p : ℝ} (hp1 : p < 1) {W : ℂ → ℂ}
    {τ σ : ℕ → ℝ} (h : ZeroCornerLimitStatement p W τ σ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (τ n : ℂ))
        (𝓝 (arcPoint p n (Real.pi / 2 * (1 - p)))) ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(σ n : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n (Real.pi / 2 * (1 - p))))) := by
  obtain ⟨h1, h2⟩ := h n hn
  have e : (fun z ↦ W z - (Real.log (extremalValue p / Real.pi) : ℂ)) = shiftedMap p W := rfl
  rw [arcPoint_corner_eq hp1, ← e]
  constructor
  · convert h1.sub_const (Real.log (extremalValue p / Real.pi) : ℂ) using 2
    push_cast
    ring
  · convert h2.sub_const (Real.log (extremalValue p / Real.pi) : ℂ) using 2
    apply Complex.ext <;> simp

/-! ### Elementary facts about `Ψ_p`

`shiftedMap_im`, `injOn_shiftedMap` and `IsNormalizedPrimitive.differentiableOn_shiftedMap` are
in `Objects`; the topology of `ℍ` (`isOpen_upperHalfPlane`, `isPreconnected_upperHalfPlane`,
`tendsto_ofReal_mul_I_nhdsWithin`) is in `Basic`. -/

/-- Near `0`, `Im W_p(iε) → π/2` (from the normalization `W_p(z) = log z + o(1)`). -/
theorem IsNormalizedPrimitive.tendsto_im_I_mul {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) :
    Tendsto (fun ε : ℝ ↦ (W ((ε : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have h := (continuous_im.tendsto 0).comp (hW.tendsto_sub_log.comp tendsto_ofReal_mul_I_nhdsWithin)
  have h2 : Tendsto (fun ε : ℝ ↦ (W ((ε : ℂ) * I) - Complex.log ((ε : ℂ) * I)).im +
      Real.pi / 2) (𝓝[>] 0) (𝓝 (0 + Real.pi / 2)) := by
    simpa [Function.comp_def] using h.add_const (Real.pi / 2)
  rw [zero_add] at h2
  refine h2.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have harg : ((ε : ℂ) * I).arg = Real.pi / 2 := by
    rw [arg_real_mul _ hε, arg_I]
  simp [log_im, harg]

/-! ### `Ψ_p(ℍ) ⊆ Δ_p` -/

/-- An injective holomorphic map `F` of `ℍ` does not attain a cluster value `w` of `F` at a
real boundary point: otherwise the open set `F(B)`, `B` a small disc around a preimage of
`w`, would contain values `F(z)` with `z` near the real axis and outside `B`. -/
theorem notMem_image_of_mapClusterPt {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane) (hinj : InjOn F upperHalfPlane) {x : ℝ}
    {w : ℂ} (hw : MapClusterPt w (𝓝[upperHalfPlane] (x : ℂ)) F) :
    w ∉ F '' upperHalfPlane := by
  rintro ⟨z₀, hz₀, rfl⟩
  have hy : 0 < z₀.im := hz₀
  set r := z₀.im / 2 with hr
  have hr0 : 0 < r := by positivity
  have hB : ball z₀ r ⊆ upperHalfPlane := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h := (abs_im_le_norm (z - z₀)).trans_lt hz
    rw [sub_im, abs_lt] at h
    change 0 < z.im
    linarith
  have hopen : IsOpen (F '' ball z₀ r) := by
    rcases (hF.analyticOnNhd isOpen_upperHalfPlane).is_constant_or_isOpen
      isPreconnected_upperHalfPlane with ⟨c, hc⟩ | h
    · exfalso
      have h1 : z₀ + I ∈ upperHalfPlane := by
        change 0 < (z₀ + I).im
        simp only [add_im, I_im]
        linarith
      have h2 := hinj hz₀ h1 ((hc z₀ hz₀).trans (hc _ h1).symm)
      exact I_ne_zero (by linear_combination -h2)
    · exact h _ hB isOpen_ball
  have hmem : F '' ball z₀ r ∈ 𝓝 (F z₀) := hopen.mem_nhds ⟨z₀, mem_ball_self hr0, rfl⟩
  have hfreq := (mapClusterPt_iff_frequently.1 hw) _ hmem
  have hnear : ∀ᶠ z in 𝓝 (x : ℂ), dist z (x : ℂ) < r := ball_mem_nhds _ hr0
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ upperHalfPlane ∧ z ∉ ball z₀ r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with z hzH hzx
    refine ⟨hzH, fun hzB ↦ ?_⟩
    rw [dist_eq_norm] at hzx
    rw [mem_ball, dist_eq_norm] at hzB
    have h1 := (abs_im_le_norm (z - x)).trans_lt hzx
    have h2 := (abs_im_le_norm (z - z₀)).trans_lt hzB
    rw [sub_im, ofReal_im, sub_zero] at h1
    rw [sub_im, abs_lt] at h2
    rw [abs_lt] at h1
    linarith
  obtain ⟨z, ⟨z', hz', hzz'⟩, hzH, hzB⟩ := (hfreq.and_eventually hev).exists
  exact hzB (hinj (hB hz') hzH hzz' ▸ hz')

/-- `Ψ_p` maps `ℍ` into `Δ_p` (the step "the preceding discussion shows" of the paper, tex
line 666), given univalence and the boundary correspondence `FrontierClusterStatement`.
The image `Ψ_p(ℍ)` is connected, meets `Δ_p` (at `Ψ_p(iε)`, whose imaginary part tends to
`π/2`) and does not meet `∂Δ_p` (`notMem_image_of_mapClusterPt`). -/
theorem mapsTo_imageDomain {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hinj : InjOn W upperHalfPlane)
    (hcl : FrontierClusterStatement p W) :
    MapsTo (shiftedMap p W) upperHalfPlane (imageDomain p) := by
  have hd := hW.differentiableOn_shiftedMap
  have hi : InjOn (shiftedMap p W) upperHalfPlane := injOn_shiftedMap hinj
  have hsub : shiftedMap p W '' upperHalfPlane ⊆ imageDomain p := by
    refine (isPreconnected_upperHalfPlane.image _ hd.continuousOn).subset_of_closure_inter_subset
      (isOpen_imageDomain hp) ?_ ?_
    · have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ (W ((ε : ℂ) * I)).im ∈ Ioo 0 Real.pi :=
        (eventually_nhdsWithin_of_forall fun _ h ↦ h).and (hW.tendsto_im_I_mul
          (Ioo_mem_nhds (by positivity) (by linarith [Real.pi_pos])))
      obtain ⟨ε, hε, h0, hπ⟩ := hev.exists
      refine ⟨shiftedMap p W ((ε : ℂ) * I), ⟨(ε : ℂ) * I, by simpa [upperHalfPlane] using hε,
        rfl⟩, strip_subset_imageDomain hp.le ?_⟩
      simp only [mem_ofPred_eq, shiftedMap_im]
      exact ⟨h0.le, hπ.le⟩
    · rintro w ⟨hwc, hwS⟩
      by_contra hwD
      have hfr : w ∈ frontier (imageDomain p) := by
        rw [(isOpen_imageDomain hp).frontier_eq]
        exact ⟨hwc, hwD⟩
      obtain ⟨x, hx⟩ := hcl w hfr
      exact notMem_image_of_mapClusterPt hd hi hx hwS
  exact fun z hz ↦ hsub ⟨z, hz, rfl⟩

/-! ### Theorem 3.6 -/

/-- Theorem 3.6 (`e:cf:onto`): `Ψ_p` maps `ℍ` conformally onto `Δ_p`, given univalence of
`W_p` (Lemma 3.4), the boundary correspondence and the boundary values of `Ψ_p`, and
Lemma 3.7. -/
theorem conformalImage_of_boundary {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hinj : InjOn W upperHalfPlane)
    (hcl : FrontierClusterStatement p W) (hlim : BoundaryLimitStatement p W)
    (hBS : BoundarySurjectivityStatement) : ConformalImage p W :=
  ⟨injOn_shiftedMap hinj, hBS _ _ (isOpen_imageDomain hp) (isSimplyConnected_imageDomain p)
    (imageDomain_ne_univ p) hW.differentiableOn_shiftedMap (injOn_shiftedMap hinj)
    (mapsTo_imageDomain hp hW hinj hcl) hlim⟩

end PWExtremals
