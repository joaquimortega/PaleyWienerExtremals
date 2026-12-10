/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.PowerIdentity

/-!
# Proofs for `PowerIdentity`

Proofs of the planned statements of `PWExtremals.PowerIdentity` (Section 3.3 of the paper,
tex lines 492–563).

* `upperHalfPlanePrimitive`: holomorphic functions on `ℍ` have primitives (exhaustion of `ℍ` by
  the discs `ball ((n + 1) I) (n + 1)`, Morera's theorem on discs).
* `normalizedPrimitiveExists`, `IsNormalizedPrimitive.bigO`: existence of `W_p` and the
  normalization `W_p(z) = log z + O(z)` (from `G_p = 𝓜_p z + O(z²)`, Lemma 3.3).
* `logBranchExists`, `logFormula`: the branch `L = log φ` on `ℍ` and the logarithmic form of the
  power identity (3.14).
* `primitiveContinuation`, `boundaryRelation`, `aroundZero`: Lemma 3.4, (3.15) and (3.16).
* `positiveInterval`, `negativeInterval`: `V_p + θ_p = -πpn`, resp. `π(2 + pn)`, through
  `Im L(x + i0) = -nπ`, resp. `nπ` (`im_boundaryValue_logBranch_pos`, `_neg`), whose key step is
  the jump of `Im L(x + i0)` by `π` at a simple zero (`im_boundaryValue_logBranch_jump`).
* `zeroArgLimit`, `zeroImWLimit`: Lemma 3.5 (the three regimes of Lemma 3.2; for `p > 1` the
  positivity of `C₃` is derived from the expansion, `localConstLarge_pos_of_expansion`).
* `boundaryCurve`: the boundary curves (3.17)–(3.18) and their reflections.
* `zeroLimitExists`, `zeroCornerLimit`: for `0 < p < 1`, `W_p` extends continuously to the
  zeros, which are mapped to the corners (the singularity `|W_p'| ≲ |z - τ|^{-p}` is integrable).

Helper lemmas live in the namespace `PWExtremals.PowerIdentityAux`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace PowerIdentityAux

/-! ### Generic facts -/

/-- Points of `ℍ` lie in the slit plane. -/
theorem mem_slitPlane_of_mem {z : ℂ} (hz : z ∈ upperHalfPlane) : z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))

/-- Points of `ℍ` are nonzero. -/
theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ upperHalfPlane) : z ≠ 0 := fun h ↦ by
  simp [h, upperHalfPlane] at hz

/-- For `z ∈ ℍ`, `0 ≤ arg z < π`. -/
theorem arg_mem_of_mem {z : ℂ} (hz : z ∈ upperHalfPlane) : 0 ≤ arg z ∧ arg z < Real.pi :=
  ⟨arg_nonneg_iff.2 (le_of_lt hz), arg_lt_pi_iff.2 (Or.inr (ne_of_gt hz))⟩

/-- The set `ℍ ∩ ball c r` is a neighbourhood of `c` within `ℍ`. -/
theorem inter_ball_mem_nhdsWithin (c : ℂ) {r : ℝ} (hr : 0 < r) :
    upperHalfPlane ∩ Metric.ball c r ∈ 𝓝[upperHalfPlane] c :=
  inter_mem_nhdsWithin _ (Metric.ball_mem_nhds c hr)

/-- `ℍ ∩ ball c r` is convex. -/
theorem convex_inter_ball (c : ℂ) (r : ℝ) : Convex ℝ (upperHalfPlane ∩ Metric.ball c r) :=
  convex_upperHalfPlane.inter (convex_ball c r)

/-- `ℍ ∩ ball c r` is open. -/
theorem isOpen_inter_ball (c : ℂ) (r : ℝ) : IsOpen (upperHalfPlane ∩ Metric.ball c r) :=
  isOpen_upperHalfPlane.inter Metric.isOpen_ball

/-- A holomorphic `D` on an open preconnected set with `exp ∘ D` constant is constant. -/
theorem eqOn_of_exp_eq_const {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) {D : ℂ → ℂ}
    (hD : DifferentiableOn ℂ D U) {κ : ℂ} (hexp : ∀ z ∈ U, exp (D z) = κ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) : EqOn D (fun _ ↦ D z₀) U := by
  refine hU.eqOn_of_deriv_eq hU' hD (differentiableOn_const _) (fun z hz ↦ ?_) hz₀ rfl
  have hDz : HasDerivAt D (deriv D z) z :=
    (hD.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h1 := hDz.cexp
  have h2 : HasDerivAt (fun w ↦ exp (D w)) 0 z := by
    refine (hasDerivAt_const z κ).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hexp w hw
  have := h1.unique h2
  rw [deriv_const]
  simpa [exp_ne_zero] using this

/-- A nonvanishing holomorphic `f` on an open preconnected `U` on which `f'/f` has a primitive
`P` has the holomorphic logarithm `P - c`. -/
theorem exists_exp_sub_eq {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) {f P : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0)
    (hP : ∀ z ∈ U, HasDerivAt P (deriv f z / f z) z) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ c : ℂ, ∀ z ∈ U, exp (P z - c) = f z := by
  set Q : ℂ → ℂ := fun z ↦ f z * exp (-P z)
  have hQ : ∀ z ∈ U, HasDerivAt Q 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have := hfz.mul (hP z hz).neg.cexp
    convert this using 1
    have := hf0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ U, Q z = Q z₀ := fun z hz ↦
    hU.is_const_of_deriv_eq_zero hU' (fun w hw ↦ (hQ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hQ w hw).deriv) hz hz₀
  have hQ0 : Q z₀ ≠ 0 := mul_ne_zero (hf0 z₀ hz₀) (exp_ne_zero _)
  refine ⟨-Complex.log (Q z₀), fun z hz ↦ ?_⟩
  rw [sub_neg_eq_add, exp_add, exp_log hQ0, ← hconst z hz]
  simp only [Q]
  rw [mul_left_comm, ← exp_add]
  simp

/-! ### Primitives on `ℍ` -/

/-- The disc `ball ((n + 1) I) (n + 1)`; these discs increase and exhaust `ℍ`. -/
def disc (n : ℕ) : Set ℂ := Metric.ball ((((n : ℝ) + 1 : ℝ) : ℂ) * I) ((n : ℝ) + 1)

/-- Membership in `ball (r I) r` for `r > 0`: `‖z‖² < 2 r Im z`. -/
theorem mem_ball_mul_I_iff {r : ℝ} (hr : 0 < r) {z : ℂ} :
    z ∈ Metric.ball ((r : ℂ) * I) r ↔ ‖z‖ ^ 2 < 2 * r * z.im := by
  rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, sub_im, mul_im]
  constructor <;> intro h <;> nlinarith

/-- Membership in `disc n`. -/
theorem mem_disc_iff {n : ℕ} {z : ℂ} : z ∈ disc n ↔ ‖z‖ ^ 2 < 2 * ((n : ℝ) + 1) * z.im :=
  mem_ball_mul_I_iff (by positivity)

/-- The discs lie in `ℍ`. -/
theorem disc_subset (n : ℕ) : disc n ⊆ upperHalfPlane := by
  intro z hz
  rw [mem_disc_iff] at hz
  change 0 < z.im
  by_contra h
  replace h := not_lt.mp h
  have : 2 * ((n : ℝ) + 1) * z.im ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  nlinarith [sq_nonneg ‖z‖]

/-- The discs increase. -/
theorem disc_mono {m n : ℕ} (hmn : m ≤ n) : disc m ⊆ disc n := by
  intro z hz
  have him : 0 < z.im := disc_subset m hz
  rw [mem_disc_iff] at hz ⊢
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  nlinarith

/-- `I` lies in every disc. -/
theorem I_mem_disc (n : ℕ) : I ∈ disc n := by
  rw [mem_disc_iff]
  simp only [norm_I, one_pow, I_im, mul_one]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- Every point of `ℍ` lies in the disc of index `⌈‖z‖² / (2 Im z)⌉₊`. -/
theorem mem_disc_index {z : ℂ} (hz : z ∈ upperHalfPlane) :
    z ∈ disc ⌈‖z‖ ^ 2 / (2 * z.im)⌉₊ := by
  have him : 0 < z.im := hz
  rw [mem_disc_iff]
  have h := Nat.le_ceil (‖z‖ ^ 2 / (2 * z.im))
  rw [div_le_iff₀ (by positivity)] at h
  nlinarith

/-- A holomorphic function on `ℍ` has a primitive on each disc, vanishing at `I`. -/
theorem exists_primitive_disc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upperHalfPlane) (n : ℕ) :
    ∃ F : ℂ → ℂ, F I = 0 ∧ ∀ z ∈ disc n, HasDerivAt F (f z) z :=
  (hf.mono (disc_subset n)).isExactOn_ball.with_val_at I 0

end PowerIdentityAux

open PowerIdentityAux

/-- Every holomorphic function on `ℍ` has a primitive. -/
theorem upperHalfPlanePrimitive : UpperHalfPlanePrimitiveStatement := by
  intro f hf
  choose F hF0 hF using exists_primitive_disc hf
  have hagree : ∀ m n, m ≤ n → EqOn (F m) (F n) (disc m) := by
    intro m n hmn
    refine Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz ↦ (hF m z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hF n z (disc_mono hmn hz)).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ ?_) (I_mem_disc m) ((hF0 m).trans (hF0 n).symm)
    rw [(hF m z hz).deriv, (hF n z (disc_mono hmn hz)).deriv]
  have hagree' : ∀ m n z, z ∈ disc m → z ∈ disc n → F m z = F n z := by
    intro m n z hm hn
    rcases le_total m n with h | h
    · exact hagree m n h hm
    · exact (hagree n m h hn).symm
  refine ⟨fun z ↦ F ⌈‖z‖ ^ 2 / (2 * z.im)⌉₊ z, fun z hz ↦ ?_⟩
  have hzN := mem_disc_index hz
  refine (hF _ z hzN).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hzN] with w hw
  exact hagree' _ _ w (mem_disc_index (disc_subset _ hw)) hw

namespace PowerIdentityAux

/-! ### Limits at boundary points -/

/-- A Cauchy criterion for limits at a boundary point within `ℍ`. -/
theorem exists_tendsto_of_cauchy {F : ℂ → ℂ} {c : ℂ} [(𝓝[upperHalfPlane] c).NeBot]
    (h : ∀ ε > 0, ∃ η > 0, ∀ z ∈ upperHalfPlane ∩ Metric.ball c η,
      ∀ w ∈ upperHalfPlane ∩ Metric.ball c η, dist (F z) (F w) < ε) :
    ∃ w, Tendsto F (𝓝[upperHalfPlane] c) (𝓝 w) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨η, hη, hb⟩ := h ε hε
  refine ⟨F '' (upperHalfPlane ∩ Metric.ball c η), ?_, ?_⟩
  · exact mem_map.2 (mem_of_superset (inter_ball_mem_nhdsWithin c hη) (subset_preimage_image _ _))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    exact hb z hz w hw

/-- If `F` is holomorphic on `S = ℍ ∩ ball 0 δ` with `‖F'‖ ≤ K` there, then `F` has a limit `c`
at `0` within `ℍ`, and `‖F z - c‖ ≤ K ‖z‖` on `S`. -/
theorem exists_tendsto_of_deriv_bound {F F' : ℂ → ℂ} {δ K : ℝ} (hδ : 0 < δ)
    (hF : ∀ z ∈ upperHalfPlane ∩ Metric.ball 0 δ, HasDerivAt F (F' z) z)
    (hK : ∀ z ∈ upperHalfPlane ∩ Metric.ball 0 δ, ‖F' z‖ ≤ K) :
    ∃ c, Tendsto F (𝓝[upperHalfPlane] 0) (𝓝 c) ∧
      ∀ z ∈ upperHalfPlane ∩ Metric.ball 0 δ, ‖F z - c‖ ≤ K * ‖z‖ := by
  have := nhdsWithin_upperHalfPlane_zero_neBot
  have hlip : ∀ x ∈ upperHalfPlane ∩ Metric.ball 0 δ, ∀ y ∈ upperHalfPlane ∩ Metric.ball 0 δ,
      ‖F y - F x‖ ≤ K * ‖y - x‖ := fun x hx y hy ↦
    (convex_inter_ball 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hF z hz).hasDerivWithinAt) hK hx hy
  obtain ⟨c, hc⟩ : ∃ c, Tendsto F (𝓝[upperHalfPlane] 0) (𝓝 c) := by
    refine exists_tendsto_of_cauchy fun ε hε ↦ ?_
    refine ⟨min δ (ε / (2 * (|K| + 1))), lt_min hδ (by positivity), fun z hz w hw ↦ ?_⟩
    have hz' : z ∈ upperHalfPlane ∩ Metric.ball 0 δ :=
      ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hz.2⟩
    have hw' : w ∈ upperHalfPlane ∩ Metric.ball 0 δ :=
      ⟨hw.1, Metric.ball_subset_ball (min_le_left _ _) hw.2⟩
    have hzn : ‖z‖ < ε / (2 * (|K| + 1)) := by
      have := lt_of_lt_of_le (Metric.mem_ball.1 hz.2) (min_le_right _ _)
      simpa using this
    have hwn : ‖w‖ < ε / (2 * (|K| + 1)) := by
      have := lt_of_lt_of_le (Metric.mem_ball.1 hw.2) (min_le_right _ _)
      simpa using this
    rw [dist_eq_norm]
    calc ‖F z - F w‖ ≤ K * ‖z - w‖ := hlip w hw' z hz'
      _ ≤ (|K| + 1) * ‖z - w‖ := by
          gcongr
          linarith [le_abs_self K]
      _ ≤ (|K| + 1) * (‖z‖ + ‖w‖) := by gcongr; exact norm_sub_le _ _
      _ < (|K| + 1) * (ε / (2 * (|K| + 1)) + ε / (2 * (|K| + 1))) := by gcongr
      _ = ε := by field_simp; ring
  refine ⟨c, hc, fun z hz ↦ ?_⟩
  have h1 : Tendsto (fun w ↦ ‖F z - F w‖) (𝓝[upperHalfPlane] 0) (𝓝 ‖F z - c‖) :=
    (tendsto_const_nhds.sub hc).norm
  have h2 : Tendsto (fun w ↦ K * ‖z - w‖) (𝓝[upperHalfPlane] 0) (𝓝 (K * ‖z - 0‖)) :=
    ((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).norm).const_mul K
  have h3 : (fun w ↦ ‖F z - F w‖) ≤ᶠ[𝓝[upperHalfPlane] 0] fun w ↦ K * ‖z - w‖ := by
    filter_upwards [inter_ball_mem_nhdsWithin 0 hδ] with w hw
    exact hlip w hw z hz
  simpa using le_of_tendsto_of_tendsto h1 h2 h3

/-! ### The estimate `G_p(z) = 𝓜_p z + O(z²)` inside `ℍ` -/

variable {p : ℝ} {φ W L : ℂ → ℂ}

/-- Explicit form of `CauchyNearZeroStatement` inside `ℍ`. -/
theorem exists_cauchyG_sub_bound (h0 : CauchyNearZeroStatement p φ) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ upperHalfPlane ∩ Metric.ball 0 δ,
      ‖cauchyG p φ z - extremalValue p * z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨r, hr, g, -, hgG, hO⟩ := h0
  obtain ⟨C, hC, hCb⟩ := hO.exists_pos
  rw [isBigOWith_iff, Metric.eventually_nhds_iff] at hCb
  obtain ⟨ε, hε, hεb⟩ := hCb
  refine ⟨min r ε, lt_min hr hε, C, hC.le, fun z hz ↦ ?_⟩
  have hzr : z ∈ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _) hz.2
  have hzε : dist z 0 < ε := lt_of_lt_of_le (Metric.mem_ball.1 hz.2) (min_le_right _ _)
  rw [← hgG ⟨hzr, hz.1⟩]
  simpa [norm_pow] using hεb hzε

/-- `G_p(z) ≠ 0` on `ℍ`. -/
theorem cauchyG_ne_zero (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    cauchyG p φ z ≠ 0 := fun h ↦ by
  have := im_cauchyG_pos hp hφ hz
  rw [h] at this
  simp at this

/-- `G_p(z) ∈ ℍ` for `z ∈ ℍ`. -/
theorem cauchyG_mem (hp : 0 < p) (hφ : IsExtremal p φ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    cauchyG p φ z ∈ upperHalfPlane :=
  im_cauchyG_pos hp hφ hz

/-- Near `0`, `𝓜_p / G_p - 1/z` is bounded on `ℍ`. -/
theorem exists_bound_div_sub_inv (hp : 0 < p) (hφ : IsExtremal p φ)
    (h0 : CauchyNearZeroStatement p φ) :
    ∃ δ > 0, ∃ K : ℝ, ∀ z ∈ upperHalfPlane ∩ Metric.ball 0 δ,
      ‖(extremalValue p : ℂ) / cauchyG p φ z - z⁻¹‖ ≤ K := by
  obtain ⟨δ, hδ, C, hC, hb⟩ := exists_cauchyG_sub_bound h0
  have hM := hφ.extremalValue_pos hp
  refine ⟨min δ (extremalValue p / (2 * (C + 1))), lt_min hδ (by positivity),
    2 * C / extremalValue p, fun z hz ↦ ?_⟩
  have hzδ : z ∈ upperHalfPlane ∩ Metric.ball 0 δ :=
    ⟨hz.1, Metric.ball_subset_ball (min_le_left _ _) hz.2⟩
  have hz0 := ne_zero_of_mem hz.1
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hzn : ‖z‖ < extremalValue p / (2 * (C + 1)) := by
    have := lt_of_lt_of_le (Metric.mem_ball.1 hz.2) (min_le_right _ _)
    simpa using this
  have hbz := hb z hzδ
  set G := cauchyG p φ z
  set M := extremalValue p
  have h1 : C * ‖z‖ ^ 2 ≤ M * ‖z‖ / 2 := by
    have h2 : (C + 1) * ‖z‖ < M / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hzn
      linarith
    nlinarith
  have hG : M * ‖z‖ / 2 ≤ ‖G‖ := by
    have hMz : ‖(M : ℂ) * z‖ = M * ‖z‖ := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hM.le]
    have := norm_sub_norm_le ((M : ℂ) * z) G
    rw [norm_sub_rev] at this
    linarith
  have hGpos : 0 < ‖G‖ := lt_of_lt_of_le (by positivity) hG
  have hG0 : G ≠ 0 := norm_pos_iff.1 hGpos
  have heq : (M : ℂ) / G - z⁻¹ = -((G - M * z) / (G * z)) := by
    field_simp
    ring
  rw [heq, norm_neg, norm_div, norm_mul, div_le_iff₀ (by positivity)]
  calc ‖G - M * z‖ ≤ C * ‖z‖ ^ 2 := hbz
    _ = 2 * C / M * (M * ‖z‖ / 2 * ‖z‖) := by field_simp
    _ ≤ 2 * C / M * (‖G‖ * ‖z‖) := by gcongr

/-- `G_p(z) / z → 𝓜_p` as `z → 0` in `ℍ`. -/
theorem tendsto_cauchyG_div (h0 : CauchyNearZeroStatement p φ) :
    Tendsto (fun z ↦ cauchyG p φ z / z) (𝓝[upperHalfPlane] 0) (𝓝 (extremalValue p : ℂ)) := by
  obtain ⟨δ, hδ, C, -, hb⟩ := exists_cauchyG_sub_bound h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).norm.const_mul C).trans_eq (by simp))
  filter_upwards [inter_ball_mem_nhdsWithin 0 hδ] with z hz
  have hz0 := ne_zero_of_mem hz.1
  have heq : cauchyG p φ z / z - extremalValue p = (cauchyG p φ z - extremalValue p * z) / z := by
    field_simp
  rw [heq, norm_div]
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [div_le_iff₀ hzpos]
  calc _ ≤ C * ‖z‖ ^ 2 := hb z hz
    _ = C * ‖id z‖ * ‖z‖ := by simp [sq, mul_assoc]

end PowerIdentityAux

variable {p : ℝ} {τ₀ : ℝ} {φ W L : ℂ → ℂ}

/-- Existence of the normalized primitive `W_p` of `𝓜_p / G_p` ((3.13)). -/
theorem normalizedPrimitiveExists (hp : 0 < p) (hφ : IsExtremal p φ)
    (hd : CauchyDerivStatement p φ) (h0 : CauchyNearZeroStatement p φ) :
    NormalizedPrimitiveExistsStatement p φ := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ (extremalValue p : ℂ) / cauchyG p φ z)
      upperHalfPlane := fun z hz ↦
    ((differentiableAt_const _).div (hd z hz).differentiableAt
      (cauchyG_ne_zero hp hφ hz)).differentiableWithinAt
  obtain ⟨W₀, hW₀⟩ := upperHalfPlanePrimitive _ hdiff
  obtain ⟨δ, hδ, K, hK⟩ := exists_bound_div_sub_inv hp hφ h0
  obtain ⟨c, hc, -⟩ := exists_tendsto_of_deriv_bound (F := fun z ↦ W₀ z - Complex.log z) hδ
    (fun z hz ↦ (hW₀ z hz.1).sub (hasDerivAt_log (mem_slitPlane_of_mem hz.1))) hK
  refine ⟨fun z ↦ W₀ z - c, ⟨fun z hz ↦ (hW₀ z hz).sub_const c, ?_⟩⟩
  have := hc.sub_const c
  rw [sub_self] at this
  exact this.congr fun z ↦ by ring

/-- The normalization `W_p(z) = log z + O(z)` as `z → 0` in `ℍ`. -/
theorem IsNormalizedPrimitive.bigO (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (h0 : CauchyNearZeroStatement p φ) :
    NormalizedPrimitiveBigOStatement W := by
  have := nhdsWithin_upperHalfPlane_zero_neBot
  obtain ⟨δ, hδ, K, hK⟩ := exists_bound_div_sub_inv hp hφ h0
  obtain ⟨c, hc, hcK⟩ := exists_tendsto_of_deriv_bound (F := fun z ↦ W z - Complex.log z) hδ
    (fun z hz ↦ (hW.hasDerivAt z hz.1).sub (hasDerivAt_log (mem_slitPlane_of_mem hz.1))) hK
  have hc0 : c = 0 := tendsto_nhds_unique hc hW.tendsto_sub_log
  subst hc0
  refine IsBigO.of_bound K ?_
  filter_upwards [inter_ball_mem_nhdsWithin 0 hδ] with z hz
  simpa using hcK z hz

namespace PowerIdentityAux

/-- The derivative of a logarithm branch: `L' = φ'/φ` on `ℍ`. -/
theorem hasDerivAt_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : HasDerivAt L (deriv φ z / φ z) z := by
  have hLz : HasDerivAt L (deriv L z) z :=
    (hL.differentiableOn.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt φ (exp (L z) * deriv L z) z := by
    refine hLz.cexp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlane.mem_nhds hz] with w hw
    exact (hL.exp_eq w hw).symm
  have h2 := (hdφ z).hasDerivAt.unique h1
  rw [hL.exp_eq z hz] at h2
  have hφz : φ z ≠ 0 := by
    rw [← hL.exp_eq z hz]
    exact exp_ne_zero _
  rw [h2, mul_div_cancel_left₀ _ hφz]
  exact hLz

end PowerIdentityAux

/-- Existence of the branch `L = log φ` on `ℍ` with `L → 0` at `0`. -/
theorem logBranchExists (hφ : φ ∈ PW p) (hφ0 : φ 0 = 1) (hZ : RealSimpleZeros φ) :
    LogBranchExistsStatement φ := by
  have hdφ : Differentiable ℂ φ := hφ.1.1
  have hne : ∀ z ∈ upperHalfPlane, φ z ≠ 0 := fun z hz h ↦
    (show 0 < z.im from hz).ne' (hZ.1 z h)
  have hdiff : DifferentiableOn ℂ (fun z ↦ deriv φ z / φ z) upperHalfPlane := fun z hz ↦
    ((hdφ.deriv z).div (hdφ z) (hne z hz)).differentiableWithinAt
  obtain ⟨P, hP⟩ := upperHalfPlanePrimitive _ hdiff
  obtain ⟨c, hc⟩ := exists_exp_sub_eq isOpen_upperHalfPlane isPreconnected_upperHalfPlane
    hdφ.differentiableOn hne hP (z₀ := I) (by simp [upperHalfPlane])
  -- a neighbourhood of `0` on which `φ` takes values in the slit plane
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, Metric.ball (0 : ℂ) δ ⊆ φ ⁻¹' slitPlane := by
    refine Metric.mem_nhds_iff.1 (hdφ.continuous.continuousAt.preimage_mem_nhds ?_)
    rw [hφ0]
    exact isOpen_slitPlane.mem_nhds one_mem_slitPlane
  set S := upperHalfPlane ∩ Metric.ball (0 : ℂ) δ
  have hz₁ : ((δ / 2 : ℝ) : ℂ) * I ∈ S := by
    refine ⟨ofReal_mul_I_mem_upperHalfPlane (by positivity), ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  set z₁ := ((δ / 2 : ℝ) : ℂ) * I
  -- on `S`, `P - c - log ∘ φ` is constant
  have hD : DifferentiableOn ℂ (fun z ↦ P z - c - Complex.log (φ z)) S := fun z hz ↦
    (((hP z hz.1).differentiableAt.sub_const c).sub
      ((hdφ z).clog (hδs hz.2))).differentiableWithinAt
  have hDexp : ∀ z ∈ S, exp (P z - c - Complex.log (φ z)) = 1 := by
    intro z hz
    rw [exp_sub, hc z hz.1, exp_log (hne z hz.1), div_self (hne z hz.1)]
  have hDc := eqOn_of_exp_eq_const (isOpen_inter_ball 0 δ)
    (convex_inter_ball 0 δ).isPreconnected hD hDexp hz₁
  set d := P z₁ - c - Complex.log (φ z₁)
  have hd1 : exp d = 1 := hDexp z₁ hz₁
  refine ⟨fun z ↦ P z - c - d, ⟨?_, fun z hz ↦ ?_, ?_⟩⟩
  · exact fun z hz ↦ (((hP z hz).differentiableAt.sub_const c).sub_const d).differentiableWithinAt
  · rw [exp_sub, hc z hz, hd1, div_one]
  · have hlim : Tendsto (fun z ↦ Complex.log (φ z)) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      have := ((continuousAt_clog (by rw [hφ0]; exact one_mem_slitPlane)).comp
        hdφ.continuous.continuousAt).tendsto
      simp only [Function.comp_def, hφ0, Complex.log_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine hlim.congr' ?_
    filter_upwards [inter_ball_mem_nhdsWithin 0 hδ] with z hz
    have := hDc hz
    simp only at this
    rw [show P z - c - d = Complex.log (φ z) by rw [← this]; ring]

/-- The logarithmic form of the power identity:
`W_p = p L + 2 log z - log G_p + log 𝓜_p` on `ℍ`. -/
theorem logFormula (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hd : CauchyDerivStatement p φ)
    (hode : DifferentialEquationStatement p φ) (h0 : CauchyNearZeroStatement p φ) :
    LogFormulaStatement p φ W L := by
  have _ := hd
  have := nhdsWithin_upperHalfPlane_zero_neBot
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hM := hφ.extremalValue_pos hp
  set M := extremalValue p
  set Φ : ℂ → ℂ := fun z ↦
    p * L z + 2 * Complex.log z - Complex.log (cauchyG p φ z) + (Real.log M : ℂ) - W z
  have hΦ : ∀ z ∈ upperHalfPlane, HasDerivAt Φ 0 z := by
    intro z hz
    have hz0 := ne_zero_of_mem hz
    have hG0 := cauchyG_ne_zero hp hφ hz
    have hφ0 : φ z ≠ 0 := by
      rw [← hL.exp_eq z hz]
      exact exp_ne_zero _
    have h := ((((hasDerivAt_logBranch hL hdφ hz).const_mul (p : ℂ)).add
      ((hasDerivAt_log (mem_slitPlane_of_mem hz)).const_mul 2)).sub
      ((hode z hz).clog (mem_slitPlane_of_mem (cauchyG_mem hp hφ hz)))).add_const
      (Real.log M : ℂ) |>.sub (hW.hasDerivAt z hz)
    convert h using 1
    field_simp
    ring
  have hconst : ∀ z ∈ upperHalfPlane, Φ z = Φ I := fun z hz ↦
    isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane
      (fun w hw ↦ (hΦ w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hΦ w hw).deriv) hz (by simp [upperHalfPlane])
  -- the limit of `Φ` at `0`
  have hlogdiv : Tendsto (fun z ↦ Complex.log (cauchyG p φ z / z)) (𝓝[upperHalfPlane] 0)
      (𝓝 (Real.log M : ℂ)) := by
    rw [ofReal_log hM.le]
    exact ((continuousAt_clog (mem_slitPlane_iff.2 (Or.inl (by simpa using hM)))).tendsto).comp
      (tendsto_cauchyG_div h0)
  have hlim : Tendsto Φ (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have h := ((hL.tendsto_zero.const_mul (p : ℂ)).sub hW.tendsto_sub_log).sub
      (hlogdiv.sub_const (Real.log M : ℂ))
    simp only [mul_zero, sub_self] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 := ne_zero_of_mem hz
    have hGz := cauchyG_mem hp hφ hz
    have hlog : Complex.log (cauchyG p φ z / z) =
        Complex.log (cauchyG p φ z) - Complex.log z := by
      have ⟨a1, a2⟩ := arg_mem_of_mem hz
      have ⟨b1, b2⟩ := arg_mem_of_mem hGz
      have h := log_exp (x := Complex.log (cauchyG p φ z) - Complex.log z)
        (by simp only [sub_im, log_im]; linarith) (by simp only [sub_im, log_im]; linarith)
      rwa [exp_sub, exp_log (cauchyG_ne_zero hp hφ hz), exp_log hz0] at h
    simp only [Φ, hlog]
    ring
  have hΦI : Φ I = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hconst z hz).symm
  intro z hz
  have h := (hconst z hz).trans hΦI
  simp only [Φ] at h
  linear_combination -h

namespace PowerIdentityAux

/-! ### Zero enumerations -/

variable {ψ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The enumerated zeros are nonnegative. -/
theorem zeroEnum_nonneg (hτ : ZeroEnumeration ψ τ) (n : ℕ) : 0 ≤ τ n :=
  hτ.zero_eq ▸ hτ.strictMono.monotone (Nat.zero_le n)

/-- The enumerated zeros `τ n`, `n ≥ 1`, are positive. -/
theorem zeroEnum_pos (hτ : ZeroEnumeration ψ τ) {n : ℕ} (hn : 1 ≤ n) : 0 < τ n :=
  hτ.zero_eq ▸ hτ.strictMono (by omega)

/-- There is no zero strictly between consecutive enumerated zeros. -/
theorem zeroEnum_apply_ne_zero (hτ : ZeroEnumeration ψ τ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (τ n) (τ (n + 1))) : ψ x ≠ 0 := by
  intro h
  have hx0 : 0 < x := lt_of_le_of_lt (zeroEnum_nonneg hτ n) hx.1
  obtain ⟨m, -, rfl⟩ := hτ.surj x hx0 h
  have h1 := hτ.strictMono.lt_iff_lt.1 hx.1
  have h2 := hτ.strictMono.lt_iff_lt.1 hx.2
  omega

/-- Points between consecutive positive zeros are positive non-zeros of `φ`. -/
theorem pos_interval_facts (hτ : ZeroEnumeration ψ τ) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (τ n) (τ (n + 1))) : x ≠ 0 ∧ ψ x ≠ 0 :=
  ⟨(lt_of_le_of_lt (zeroEnum_nonneg hτ n) hx.1).ne', zeroEnum_apply_ne_zero hτ hx⟩

/-- Points between consecutive negative zeros are negative non-zeros of `φ`. -/
theorem neg_interval_facts {σ : ℕ → ℝ} (hσ : ZeroEnumeration (fun z ↦ ψ (-z)) σ) {n : ℕ}
    {x : ℝ} (hx : x ∈ Ioo (-σ (n + 1)) (-σ n)) : x < 0 ∧ ψ x ≠ 0 := by
  refine ⟨lt_of_lt_of_le hx.2 (neg_nonpos.2 (zeroEnum_nonneg hσ n)), fun h ↦ ?_⟩
  have hx' : -x ∈ Ioo (σ n) (σ (n + 1)) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine zeroEnum_apply_ne_zero hσ hx' ?_
  simpa using h

/-- A negative zero `-σ n`, `n ≥ 1`, is a zero of `φ`. -/
theorem neg_zero_isZero {σ : ℕ → ℝ} (hσ : ZeroEnumeration (fun z ↦ ψ (-z)) σ) {n : ℕ}
    (hn : 1 ≤ n) : ψ ((-σ n : ℝ) : ℂ) = 0 := by
  simpa using hσ.isZero n hn

/-! ### Limits of boundary values -/

/-- If `F → w` at the real point `t` within `ℍ`, and `F(z) → f(x)` as `z → x` within `ℍ` for the
points `x` of a filter `l ≤ 𝓝 t`, then `f → w` along `l`. -/
theorem tendsto_of_tendsto_nhdsWithin {F : ℂ → ℂ} {f : ℝ → ℂ} {t : ℝ} {w : ℂ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 t) (hF : Tendsto F (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w))
    (hbv : ∀ᶠ x : ℝ in l, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (f x))) :
    Tendsto f l (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 hF) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨η, hη, hηb⟩ := h1
  have h2 : ∀ᶠ x in l, dist x t < η := hl (Metric.ball_mem_nhds t hη)
  filter_upwards [hbv, h2] with x hx hxt
  have := nhdsWithin_upperHalfPlane_neBot x
  have hball : Metric.ball (t : ℂ) η ∈ 𝓝 (x : ℂ) := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, ← dist_eq_norm]
    exact hxt
  have hmem : f x ∈ Metric.closedBall w (ε / 2) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hx ?_
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hzH
    exact (hηb hz hzH).le
  exact lt_of_le_of_lt (Metric.mem_closedBall.1 hmem) (half_lt_self hε)

/-- If `F → w` at the real point `t` within `ℍ`, then the boundary values `F(x + i0)` tend to `w`
as `x → t` along any filter `l ≤ 𝓝 t` on which the boundary values exist. -/
theorem tendsto_boundaryValue_of_tendsto {F : ℂ → ℂ} {t : ℝ} {w : ℂ} {l : Filter ℝ}
    (hl : l ≤ 𝓝 t) (hF : Tendsto F (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w))
    (hbv : ∀ᶠ x : ℝ in l, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue F x))) :
    Tendsto (boundaryValue F) l (𝓝 w) :=
  tendsto_of_tendsto_nhdsWithin hl hF hbv

/-- A function agreeing on `ball c r ∩ ℍ` with a function `g` continuous on the ball tends to
`g x` at every real point `x` of the ball. -/
theorem tendsto_of_eqOn_ball {F g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : ContinuousOn g (Metric.ball c r)) (heq : EqOn g F (Metric.ball c r ∩ upperHalfPlane))
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball c r) :
    Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (g x)) := by
  have hgx : Tendsto g (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (g x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((hg.continuousAt (Metric.isOpen_ball.mem_nhds hx)).tendsto)
  refine hgx.congr' ?_
  filter_upwards [inter_mem_nhdsWithin upperHalfPlane (Metric.isOpen_ball.mem_nhds hx)]
    with z hz
  exact heq ⟨hz.2, hz.1⟩

/-- The boundary value of a function agreeing on `ball c r ∩ ℍ` with a continuous `g`. -/
theorem boundaryValue_eq_of_eqOn_ball {F g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hg : ContinuousOn g (Metric.ball c r)) (heq : EqOn g F (Metric.ball c r ∩ upperHalfPlane))
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball c r) : boundaryValue F x = g x :=
  boundaryValue_eq_of_tendsto (tendsto_of_eqOn_ball hg heq hx)

/-- `log z → log x` as `z → x` within `ℍ`, for real `x ≠ 0`. -/
theorem tendsto_log_nhdsWithin {x : ℝ} (hx : x ≠ 0) :
    Tendsto Complex.log (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (Complex.log x)) := by
  rcases hx.lt_or_gt with hx | hx
  · refine ((continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using hx) (by simp)).mono
      ?_).tendsto
    intro z hz
    exact le_of_lt (show 0 < z.im from hz)
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_clog (mem_slitPlane_iff.2 (Or.inl (by simpa using hx)))).tendsto

/-- Real points of `ball (x₀ : ℂ) r` are the points of `(x₀ - r, x₀ + r)`. -/
theorem ofReal_mem_ball_iff {x x₀ r : ℝ} :
    (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r ↔ x ∈ Ioo (x₀ - r) (x₀ + r) := by
  rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_lt_iff,
    mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-! ### Local continuation of primitives -/

/-- A primitive of `f` on `ℍ ∩ ball c r`, where `f` agrees with a function `f̂` holomorphic on the
ball, continues to a primitive of `f̂` on the whole ball. -/
theorem exists_continuation_of_primitive {H f f₁ : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hH : ∀ z ∈ upperHalfPlane ∩ Metric.ball c r, HasDerivAt H (f z) z)
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball c r))
    (heq : EqOn f₁ f (Metric.ball c r ∩ upperHalfPlane)) :
    ∃ H₁ : ℂ → ℂ, (∀ z ∈ Metric.ball c r, HasDerivAt H₁ (f₁ z) z) ∧
      EqOn H₁ H (Metric.ball c r ∩ upperHalfPlane) := by
  obtain ⟨P, hP⟩ := hf₁.isExactOn_ball
  obtain ⟨a, ha⟩ := (isOpen_inter_ball c r).exists_eq_add_of_deriv_eq
    (convex_inter_ball c r).isPreconnected
    (fun z hz ↦ (hP z hz.2).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hH z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by rw [(hP z hz.2).deriv, (hH z hz).deriv, heq ⟨hz.2, hz.1⟩])
  refine ⟨fun z ↦ P z - a, fun z hz ↦ (hP z hz).sub_const a, fun z hz ↦ ?_⟩
  simp only [ha ⟨hz.2, hz.1⟩, add_sub_cancel_right]

/-! ### Monotone images of intervals -/

/-- A function with positive derivative on `(a, b)` and limits `A`, `B` at the ends maps
`(a, b)` onto `(A, B)`. -/
theorem image_Ioo_eq_of_tendsto {f f' : ℝ → ℝ} {a b A B : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Ioo a b, 0 < f' x)
    (ha : Tendsto f (𝓝[>] a) (𝓝 A)) (hb : Tendsto f (𝓝[<] b) (𝓝 B)) :
    f '' Ioo a b = Ioo A B := by
  have hcont : ContinuousOn f (Ioo a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hf x hx).deriv]
    exact hf' x hx
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · have hx' : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
      have h1 : f ((a + x) / 2) < f x := hmono hx' hx (by linarith [hx.1])
      have h2 : A ≤ f ((a + x) / 2) := by
        refine le_of_tendsto ha ?_
        filter_upwards [Ioo_mem_nhdsGT (show a < (a + x) / 2 by linarith [hx.1])] with s hs
        exact (hmono ⟨hs.1, hs.2.trans hx'.2⟩ hx' hs.2).le
      linarith
    · have hx' : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
      have h1 : f x < f ((x + b) / 2) := hmono hx hx' (by linarith [hx.2])
      have h2 : f ((x + b) / 2) ≤ B := by
        refine ge_of_tendsto hb ?_
        filter_upwards [Ioo_mem_nhdsLT (show (x + b) / 2 < b by linarith [hx.2])] with s hs
        exact (hmono hx' ⟨hx'.1.trans hs.1, hs.2⟩ hs.1).le
      linarith
  · rintro ⟨hAy, hyB⟩
    obtain ⟨x₁, hx₁, hx₁I⟩ : ∃ x₁, f x₁ < y ∧ x₁ ∈ Ioo a b :=
      ((ha.eventually (gt_mem_nhds hAy)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨x₂, hx₂, hx₂I⟩ : ∃ x₂, y < f x₂ ∧ x₂ ∈ Ioo a b :=
      ((hb.eventually (lt_mem_nhds hyB)).and (Ioo_mem_nhdsLT hab)).exists
    have h12 : x₁ ≤ x₂ := by
      by_contra h
      have := hmono hx₂I hx₁I (lt_of_not_ge h)
      linarith
    have hsub : Icc x₁ x₂ ⊆ Ioo a b := Icc_subset_Ioo hx₁I.1 hx₂I.2
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc h12 (hcont.mono hsub) ⟨hx₁.le, hx₂.le⟩
    exact ⟨x, hsub hx, hxy⟩

end PowerIdentityAux

variable {τ σ : ℕ → ℝ}

/-- Lemma 3.5, second assertion: the one-sided limits of `V_p` at the zeros. -/
theorem zeroImWLimit (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hpos : PositiveIntervalStatement p φ W τ) (hneg : NegativeIntervalStatement p φ W σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    ZeroImWLimitStatement p W τ σ := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hτz : φ (τ (k + 1) : ℂ) = 0 := hτ.isZero (k + 1) hn
  have hσz : φ ((-σ (k + 1) : ℝ) : ℂ) = 0 := neg_zero_isZero hσ hn
  have hτ1 := hτ.strictMono (Nat.lt_succ_self (k + 1))
  have hτ0 := hτ.strictMono (Nat.lt_succ_self k)
  have hσ1 : -σ (k + 1 + 1) < -σ (k + 1) := neg_lt_neg (hσ.strictMono (Nat.lt_succ_self (k + 1)))
  have hσ0 : -σ (k + 1) < -σ k := neg_lt_neg (hσ.strictMono (Nat.lt_succ_self k))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((harg _ hτz).1.const_sub (-(Real.pi * p * ((k + 1 : ℕ) : ℝ))))
    refine (h.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsGT hτ1] with x hx
      exact (hpos (k + 1) x hx).symm
    · congr 1
      simp only [vPlus]
      ring
  · have h := ((harg _ hτz).2.const_sub (-(Real.pi * p * (k : ℝ))))
    refine (h.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsLT hτ0] with x hx
      exact (hpos k x hx).symm
    · congr 1
      simp only [vMinus]
      push_cast
      ring
  · have h := ((harg _ hσz).1.const_sub (Real.pi * (2 + p * (k : ℝ))))
    refine (h.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsGT hσ0] with x hx
      exact (hneg k x hx).symm
    · congr 1
      simp only [vMinus]
      push_cast
      ring
  · have h := ((harg _ hσz).2.const_sub (Real.pi * (2 + p * ((k + 1 : ℕ) : ℝ))))
    refine (h.congr' ?_).trans_eq ?_
    · filter_upwards [Ioo_mem_nhdsLT hσ1] with x hx
      exact (hneg (k + 1) x hx).symm
    · congr 1
      simp only [vPlus]
      ring

/-- For `0 < p < 1` the zeros are mapped to the corners of the image domain. -/
theorem zeroCornerLimit (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hlim : ZeroLimitExistsStatement φ W) (hrel : BoundaryRelationStatement p φ W)
    (hV : ZeroImWLimitStatement p W τ σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    ZeroCornerLimitStatement p W τ σ := by
  have hM := hφ.extremalValue_pos hp
  have hcos : 0 < Real.cos (Real.pi * p / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have key : ∀ t b v : ℝ, t < b → φ t = 0 → (∀ x ∈ Ioo t b, x ≠ 0 ∧ φ x ≠ 0) →
      Tendsto (fun x ↦ (boundaryValue W x).im) (𝓝[>] t) (𝓝 v) →
      Tendsto W (𝓝[upperHalfPlane] (t : ℂ))
        (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
          : ℂ) + (v : ℂ) * I)) := by
    intro t b v htb ht hI hv
    obtain ⟨w, hw⟩ := hlim t ht
    have hbvl : Tendsto (boundaryValue W) (𝓝[>] t) (𝓝 w) := by
      refine tendsto_boundaryValue_of_tendsto nhdsWithin_le_nhds hw ?_
      filter_upwards [Ioo_mem_nhdsGT htb] with x hx
      exact (hrel x (hI x hx).1 (hI x hx).2).1
    have him : w.im = v := tendsto_nhds_unique ((continuous_im.tendsto w).comp hbvl) hv
    have hθ := (harg t ht).1
    rw [min_eq_right hp1.le] at hθ
    have hexp : Tendsto (fun x ↦ Real.exp (boundaryValue W x).re) (𝓝[>] t)
        (𝓝 (Real.exp w.re)) :=
      (Real.continuous_exp.tendsto _).comp ((continuous_re.tendsto w).comp hbvl)
    have hexp' : Tendsto (fun x ↦ Real.exp (boundaryValue W x).re) (𝓝[>] t)
        (𝓝 (extremalValue p / Real.pi * Real.sin (Real.pi / 2 * (1 - p)))) := by
      refine (((Real.continuous_sin.tendsto _).comp hθ).const_mul _).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT htb] with x hx
      exact ((hrel x (hI x hx).1 (hI x hx).2).2.2.2.1).symm
    have hre := tendsto_nhds_unique hexp hexp'
    have hsin : Real.sin (Real.pi / 2 * (1 - p)) = Real.cos (Real.pi * p / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      ring_nf
    have hre' : w.re = Real.log (extremalValue p / Real.pi) +
        Real.log (Real.cos (Real.pi * p / 2)) := by
      rw [← Real.log_exp w.re, hre, hsin,
        Real.log_mul (div_pos hM Real.pi_pos).ne' hcos.ne']
    have hw' : w = ((Real.log (extremalValue p / Real.pi) +
        Real.log (Real.cos (Real.pi * p / 2)) : ℝ) : ℂ) + (v : ℂ) * I := by
      apply Complex.ext <;> simp [hre', him]
    rw [← hw']
    exact hw
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨key _ _ _ (hτ.strictMono (Nat.lt_succ_self _)) (hτ.isZero _ hn)
    (fun x hx ↦ pos_interval_facts hτ hx) (hV _ hn).1, ?_⟩
  have h := key _ _ _ (neg_lt_neg (hσ.strictMono (Nat.lt_succ_self k))) (neg_zero_isZero hσ hn)
    (fun x hx ↦ ⟨(neg_interval_facts hσ hx).1.ne, (neg_interval_facts hσ hx).2⟩)
    (hV _ hn).2.2.1
  have hvm : vMinus p (k + 1) = vPlus p (k + 1) := by
    simp only [vMinus, vPlus, min_eq_right hp1.le]
    push_cast
    ring
  rw [hvm] at h
  simpa using h

/-- The boundary curves (3.17)–(3.18) and their reflections. -/
theorem boundaryCurve (hp : 0 < p) (hφ : IsExtremal p φ) (hτ : ZeroEnumeration φ τ)
    (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ) (hrel : BoundaryRelationStatement p φ W)
    (h0 : AroundZeroStatement p φ W) (hpos : PositiveIntervalStatement p φ W τ)
    (hneg : NegativeIntervalStatement p φ W σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    BoundaryCurveStatement p W τ σ := by
  have hM := hφ.extremalValue_pos hp
  set M := extremalValue p
  set arcPt : ℕ → ℝ → ℂ := fun n t ↦ ((Real.log (M / Real.pi) + Real.log (Real.sin t) : ℝ) : ℂ) +
    ((-(Real.pi * p * n) - t : ℝ) : ℂ) * I
  have harc : ∀ n, boundaryArc p n =
      arcPt n '' Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)) := by
    intro n
    ext w
    simp only [boundaryArc, Set.mem_ofPred_eq, mem_image, arcPt]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hre : ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 →
      (boundaryValue W x).re =
        Real.log (M / Real.pi) + Real.log (Real.sin (boundaryArg p φ x)) := by
    intro x hx hφx
    obtain ⟨-, h1, h2, h3, -⟩ := hrel x hx hφx
    have hsin : 0 < Real.sin (boundaryArg p φ x) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [← Real.log_exp (boundaryValue W x).re, h3,
      Real.log_mul (div_pos hM Real.pi_pos).ne' hsin.ne']
  have himθ : ∀ a b A B : ℝ, a < b → (∀ x ∈ Ioo a b, x ≠ 0 ∧ φ x ≠ 0) →
      Tendsto (boundaryArg p φ) (𝓝[>] a) (𝓝 A) → Tendsto (boundaryArg p φ) (𝓝[<] b) (𝓝 B) →
      boundaryArg p φ '' Ioo a b = Ioo A B := by
    intro a b A B hab hI ha hb
    exact image_Ioo_eq_of_tendsto hab
      (fun x hx ↦ (hrel x (hI x hx).1 (hI x hx).2).2.2.2.2.2.2)
      (fun x hx ↦ neg_pos.2 (hrel x (hI x hx).1 (hI x hx).2).2.2.2.2.1) ha hb
  constructor
  · intro n
    have hθI : boundaryArg p φ '' Ioo (τ n) (τ (n + 1)) =
        Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)) := by
      refine himθ _ _ _ _ (hτ.strictMono (Nat.lt_succ_self n))
        (fun x hx ↦ pos_interval_facts hτ hx) ?_ (harg _ (hτ.isZero (n + 1) (by omega))).2
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hτ.zero_eq]
        simpa [arcStart] using h0.1
      · simp only [arcStart, hn.ne', ↓reduceIte]
        exact (harg _ (hτ.isZero n hn)).1
    rw [harc, ← hθI, image_image]
    refine image_congr fun x hx ↦ ?_
    obtain ⟨hx0, hφx⟩ := pos_interval_facts hτ hx
    apply Complex.ext
    · simp [arcPt, hre x hx0 hφx]
    · simp [arcPt, hpos n x hx]
  · intro n
    have hθJ : boundaryArg p φ '' Ioo (-σ (n + 1)) (-σ n) =
        Ioo (Real.pi / 2 * (1 - min 1 p)) (Real.pi - arcStart p n) := by
      refine himθ _ _ _ _ (neg_lt_neg (hσ.strictMono (Nat.lt_succ_self n)))
        (fun x hx ↦ ⟨(neg_interval_facts hσ hx).1.ne, (neg_interval_facts hσ hx).2⟩)
        (harg _ (neg_zero_isZero hσ (by omega))).1 ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hσ.zero_eq]
        simpa [arcStart] using h0.2.1
      · simp only [arcStart, hn.ne', ↓reduceIte]
        have h := (harg _ (neg_zero_isZero hσ hn)).2
        convert h using 2
        ring
    have hθJ' : (fun t ↦ Real.pi - t) '' (boundaryArg p φ '' Ioo (-σ (n + 1)) (-σ n)) =
        Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)) := by
      rw [hθJ, image_const_sub_Ioo]
      congr 1 <;> ring
    rw [harc, ← hθJ', image_image, image_image, image_image]
    refine image_congr fun x hx ↦ ?_
    obtain ⟨hx0, hφx⟩ := neg_interval_facts hσ hx
    apply Complex.ext
    · simp [arcPt, hre x hx0.ne hφx, Real.sin_pi_sub]
    · simp [arcPt, hneg n x hx]
      ring

namespace PowerIdentityAux

/-- Local continuation of `G_p` across a real point `x₀ ≠ 0` with `φ(x₀) ≠ 0`, on a disc where
the continuation takes values in `ℍ`. -/
theorem exists_local_cauchyG (hc : CauchyContinuationStatement p φ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hφx₀ : φ x₀ ≠ 0) :
    ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
      EqOn g (cauchyG p φ) (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r, g z ∈ upperHalfPlane) ∧
      ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (x₀ : ℂ) r → (g x).im = Real.pi * x ^ 2 * ‖φ x‖ ^ p := by
  obtain ⟨r, hr, g, hg, hgG, him⟩ := hc x₀ hφx₀
  have hpos : 0 < (g x₀).im := by
    rw [him x₀ (Metric.mem_ball_self hr)]
    have := Real.rpow_pos_of_pos (norm_pos_iff.2 hφx₀) p
    positivity
  have hev : ∀ᶠ z in 𝓝 (x₀ : ℂ), 0 < (g z).im :=
    (continuous_im.continuousAt.comp (hg.continuousOn.continuousAt
      (Metric.ball_mem_nhds _ hr))).eventually (lt_mem_nhds hpos)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsub : Metric.ball (x₀ : ℂ) (min r ε) ⊆ Metric.ball (x₀ : ℂ) r :=
    Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨min r ε, lt_min hr hε, g, hg.mono hsub, fun z hz ↦ hgG ⟨hsub hz.1, hz.2⟩,
    fun z hz ↦ hεb z (Metric.ball_subset_ball (min_le_right _ _) hz),
    fun x hx ↦ him x (hsub hx)⟩

/-- Local continuation of `W_p` across a real point `x₀ ≠ 0` with `φ(x₀) ≠ 0`, as a primitive of
`𝓜_p / g`, where `g` is the continuation of `G_p` (with values in `ℍ`). -/
theorem exists_local_W (hW : IsNormalizedPrimitive p φ W) (hc : CauchyContinuationStatement p φ)
    {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (hφx₀ : φ x₀ ≠ 0) :
    ∃ r > 0, ∃ g W₁ : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
      EqOn g (cauchyG p φ) (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r, g z ∈ upperHalfPlane) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r, HasDerivAt W₁ ((extremalValue p : ℂ) / g z) z) ∧
      EqOn W₁ W (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) := by
  obtain ⟨r, hr, g, hg, hgG, hgH, -⟩ := exists_local_cauchyG hc hx₀ hφx₀
  have hg0 : ∀ z ∈ Metric.ball (x₀ : ℂ) r, g z ≠ 0 := fun z hz ↦ ne_zero_of_mem (hgH z hz)
  obtain ⟨H₁, hH₁, hH₁W⟩ := exists_continuation_of_primitive
    (f₁ := fun z ↦ (extremalValue p : ℂ) / g z) (fun z hz ↦ hW.hasDerivAt z hz.1)
    (fun z hz ↦ ((differentiableAt_const _).div
      (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hz)) (hg0 z hz)).differentiableWithinAt)
    (fun z hz ↦ by simp only [hgG hz])
  exact ⟨r, hr, g, H₁, hg, hgG, hgH, hH₁, hH₁W⟩

/-- Continuation of `W_p` (`primitiveContinuation` without the unused hypotheses). -/
theorem primitiveContinuation_aux (hW : IsNormalizedPrimitive p φ W)
    (hc : CauchyContinuationStatement p φ) : PrimitiveContinuationStatement φ W := by
  intro x₀ hx₀ hφx₀
  obtain ⟨r, hr, g, W₁, -, -, -, hW₁, hW₁W⟩ := exists_local_W hW hc hx₀ hφx₀
  exact ⟨r, hr, W₁, fun z hz ↦ (hW₁ z hz).differentiableAt.differentiableWithinAt, hW₁W⟩

/-- `W_p` has boundary values at real points that are neither `0` nor zeros of `φ`. -/
theorem tendsto_boundaryValue_W (hW : IsNormalizedPrimitive p φ W)
    (hc : CauchyContinuationStatement p φ) {x : ℝ} (hx : x ≠ 0) (hφx : φ x ≠ 0) :
    Tendsto W (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue W x)) := by
  obtain ⟨r, hr, g, hg, hgW⟩ := primitiveContinuation_aux hW hc x hx hφx
  rw [boundaryValue_eq_of_eqOn_ball hg.continuousOn hgW (Metric.mem_ball_self hr)]
  exact tendsto_of_eqOn_ball hg.continuousOn hgW (Metric.mem_ball_self hr)

end PowerIdentityAux

/-- Lemma 3.4: `W_p` continues analytically across every real point that is neither `0` nor a
zero of `φ`. -/
theorem primitiveContinuation (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hc : CauchyContinuationStatement p φ) :
    PrimitiveContinuationStatement φ W := by
  have _ := hp
  have _ := hφ
  exact primitiveContinuation_aux hW hc

/-- (3.16) `eq:aroundzero`, corrected: `θ⁺(0) = V⁺(0) = 0` and `θ⁻(0) = V⁻(0) = π`. -/
theorem aroundZero (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (h0 : CauchyNearZeroStatement p φ) (hc : CauchyContinuationStatement p φ) :
    AroundZeroStatement p φ W := by
  have hM := hφ.extremalValue_pos hp
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  obtain ⟨r, hr, g, hg, hgG, hO⟩ := h0
  have hmem : ∀ x : ℝ, |x| < r → (x : ℂ) ∈ Metric.ball (0 : ℂ) r := fun x hx ↦ by
    simpa using hx
  have hbvG : ∀ x : ℝ, |x| < r → boundaryValue (cauchyG p φ) x = g x := fun x hx ↦
    boundaryValue_eq_of_eqOn_ball hg.continuousOn hgG (hmem x hx)
  have himg : ∀ x : ℝ, |x| < r → 0 ≤ (g x).im := by
    intro x hx
    have := nhdsWithin_upperHalfPlane_neBot x
    refine ge_of_tendsto ((continuous_im.tendsto _).comp
      (tendsto_of_eqOn_ball hg.continuousOn hgG (hmem x hx))) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (im_cauchyG_pos hp hφ hz).le
  have hq : Tendsto (fun x : ℝ ↦ g x / x) (𝓝[≠] 0) (𝓝 (extremalValue p : ℂ)) := by
    obtain ⟨C, -, hCb⟩ := hO.exists_pos
    rw [isBigOWith_iff] at hCb
    have hCb' : ∀ᶠ x : ℝ in 𝓝 0, ‖g x - extremalValue p * x‖ ≤ C * ‖((x : ℂ)) ^ 2‖ :=
      (continuous_ofReal.tendsto' 0 0 (by simp)).eventually hCb
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ ↦ C * |x|) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ ↦ C * |x|) (𝓝 0) (𝓝 (C * |0|)) :=
        (continuous_abs.tendsto 0).const_mul C
      simpa using this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [nhdsWithin_le_nhds hCb', self_mem_nhdsWithin] with x hx hx0
    have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have heq : g x / x - extremalValue p = (g x - extremalValue p * x) / x := by field_simp
    rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.2 hx0')]
    calc _ ≤ C * ‖((x : ℂ)) ^ 2‖ := hx
      _ = C * |x| * ‖(x : ℂ)‖ := by simp [sq, mul_assoc]
  have hMs : (extremalValue p : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inl (by simpa using hM))
  have hrpos : ∀ᶠ x : ℝ in 𝓝 0, |x| < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
    simpa using hx
  -- `φ ≠ 0` near `0`
  obtain ⟨δ, hδ, hδφ⟩ : ∃ δ > 0, ∀ x : ℝ, |x| < δ → φ x ≠ 0 := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), φ z ≠ 0 :=
      hdφ.continuous.continuousAt.eventually_ne (by rw [hφ.1.2]; exact one_ne_zero)
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun x hx ↦ hεb (by simpa using hx)⟩
  have hδpos : ∀ᶠ x : ℝ in 𝓝 0, |x| < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with x hx
    simpa using hx
  have hf : Tendsto (fun x : ℝ ↦ boundaryValue W x - Complex.log x) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_nhdsWithin (t := 0) nhdsWithin_le_nhds
      (by simpa using hW.tendsto_sub_log) ?_
    filter_upwards [nhdsWithin_le_nhds hδpos, self_mem_nhdsWithin] with x hx hx0
    exact (tendsto_boundaryValue_W hW hc hx0 (hδφ x hx)).sub (tendsto_log_nhdsWithin hx0)
  have hfim := (continuous_im.tendsto _).comp hf
  rw [zero_im] at hfim
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (continuousAt_arg hMs).tendsto.comp (hq.mono_left (nhdsGT_le_nhdsNE 0))
    rw [arg_ofReal_of_nonneg hM.le] at h
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hrpos, self_mem_nhdsWithin] with x hx hx0
    have hx0' : (x : ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx0).ne'
    simp only [Function.comp_apply, boundaryArg, hbvG x hx]
    rw [← arg_real_mul (g x / x) (show 0 < x from hx0)]
    congr 1
    field_simp
  · have hq' : Tendsto (fun x : ℝ ↦ -(g x / x)) (𝓝[<] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (-(extremalValue p : ℂ))) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hq.mono_left (nhdsLT_le_nhdsNE 0)).neg, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hrpos, self_mem_nhdsWithin] with x hx hx0
      rw [neg_im, div_ofReal_im, neg_nonneg]
      exact div_nonpos_of_nonneg_of_nonpos (himg x hx) (le_of_lt hx0)
    have h := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using hM)
      (by simp)).comp hq'
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hrpos, self_mem_nhdsWithin] with x hx hx0
    have hx0' : x < 0 := hx0
    have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0'.ne
    simp only [Function.comp_apply, boundaryArg, hbvG x hx]
    rw [← arg_real_mul (-(g x / x)) (neg_pos.2 hx0')]
    congr 1
    push_cast
    field_simp
  · refine (hfim.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx0
    simp [log_im, arg_ofReal_of_nonneg (le_of_lt (show 0 < x from hx0))]
  · have h := (hfim.mono_left (nhdsLT_le_nhdsNE 0)).add_const Real.pi
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx0
    simp [log_im, arg_ofReal_of_neg (show x < 0 from hx0)]

namespace PowerIdentityAux

/-! ### Integrable singularities of `W_p'` at the zeros (`0 < p < 1`) -/

/-- The vertical segment `y ↦ t + iy` has derivative `i`. -/
theorem hasDerivAt_vertical (t y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (t : ℂ) + y * I) I y := by
  simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (t : ℂ)

/-- An FTC-type bound along a vertical segment: if `‖F'(t + iy)‖ ≤ A y^{-p}` for `0 < y < ρ`,
then `‖F(t + is) - F(t + is')‖ ≤ A (s^{1-p} - s'^{1-p}) / (1 - p)` for `0 < s' ≤ s < ρ`. -/
theorem norm_sub_le_vertical {F F' : ℂ → ℂ} {t A ρ p : ℝ} (hp1 : p < 1)
    (hF : ∀ y ∈ Ioo 0 ρ, HasDerivAt F (F' (t + y * I)) (t + y * I))
    (hb : ∀ y ∈ Ioo 0 ρ, ‖F' (t + y * I)‖ ≤ A * y ^ (-p))
    {s s' : ℝ} (hs' : 0 < s') (hss : s' ≤ s) (hs : s < ρ) :
    ‖F (t + s * I) - F (t + s' * I)‖ ≤ A * (s ^ (1 - p) - s' ^ (1 - p)) / (1 - p) := by
  have h1p : (1 - p) ≠ 0 := by linarith
  have hfd : ∀ y ∈ Ioo 0 ρ, HasDerivAt (fun y : ℝ ↦ F (t + y * I) - F (t + s' * I))
      (F' (t + y * I) * I) y := fun y hy ↦
    ((hF y hy).comp y (hasDerivAt_vertical t y)).sub_const _
  have hsub : Icc s' s ⊆ Ioo 0 ρ := fun y hy ↦ ⟨hs'.trans_le hy.1, hy.2.trans_lt hs⟩
  have hBd : ∀ y, 0 < y → HasDerivAt (fun y : ℝ ↦ A * (y ^ (1 - p) - s' ^ (1 - p)) / (1 - p))
      (A * y ^ (-p)) y := fun y hy ↦ by
    have := (((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hy.ne')).sub_const
      (s' ^ (1 - p))).const_mul A).div_const (1 - p)
    convert this using 1
    rw [show 1 - p - 1 = -p by ring]
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun y : ℝ ↦ F (t + y * I) - F (t + s' * I)) (f' := fun y ↦ F' (t + y * I) * I)
    (a := s') (b := s)
    (fun y hy ↦ (hfd y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hfd y (hsub (Ico_subset_Icc_self hy))).hasDerivWithinAt)
    (B := fun y : ℝ ↦ A * (y ^ (1 - p) - s' ^ (1 - p)) / (1 - p)) (B' := fun y ↦ A * y ^ (-p))
    (by simp) (fun y hy ↦ (hBd y (hs'.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hBd y (hs'.trans_le hy.1)).hasDerivWithinAt)
    (fun y hy ↦ by
      simp only [norm_mul, norm_I, mul_one]
      exact hb y (hsub (Ico_subset_Icc_self hy)))
    ⟨hss, le_rfl⟩
  simpa using h

/-- Points of the chord from `z ∈ ℍ` to `t + i‖z - t‖` stay at distance `≥ ‖z - t‖/2`
from `t`. -/
theorem norm_sub_ge_of_mem_segment {z w : ℂ} {t : ℝ} (hz : z ∈ upperHalfPlane)
    (hw : w ∈ segment ℝ z ((t : ℂ) + (‖z - t‖ : ℂ) * I)) : ‖z - t‖ / 2 ≤ ‖w - t‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have hzim : 0 < z.im := hz
  set s := ‖z - t‖
  have hs2 : s ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by
    simp only [s]
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  have hre : (a • z + b • ((t : ℂ) + (s : ℂ) * I) - t).re = a * (z.re - t) := by
    simp only [sub_re, add_re, smul_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, smul_eq_mul]
    linear_combination t * hab
  have him : (a • z + b • ((t : ℂ) + (s : ℂ) * I) - t).im = a * z.im + b * s := by
    simp only [sub_im, add_im, smul_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, smul_eq_mul]
    ring
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), Complex.sq_norm, normSq_apply, hre, him]
  have hexp : a * (z.re - t) * (a * (z.re - t)) + (a * z.im + b * s) * (a * z.im + b * s) =
      a ^ 2 * ((z.re - t) ^ 2 + z.im ^ 2) + 2 * (a * b) * (z.im * s) + b ^ 2 * s ^ 2 := by ring
  rw [hexp, ← hs2]
  have h1 : 0 ≤ 2 * (a * b) * (z.im * s) := by positivity
  have h2 : (s / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) * s ^ 2 := by
    have : 1 / 4 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    nlinarith [sq_nonneg s]
  nlinarith

end PowerIdentityAux

/-- For `0 < p < 1`, `W_p` has a limit at every real zero of `φ` (from (3.6)). -/
theorem zeroLimitExists (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hZ : RealSimpleZeros φ) (hW : IsNormalizedPrimitive p φ W)
    (hexp : ∀ t : ℝ, φ t = 0 → LocalExpansionSmallStatement p φ t) :
    ZeroLimitExistsStatement φ W := by
  intro t ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [hφ.1.2] at ht
  have hC₁ : 0 < localConstSmall p φ t := localConstSmall_pos hp hp1 ht0 (hZ.2 t ht)
  set C₁ := localConstSmall p φ t
  have hM := hφ.extremalValue_pos hp
  set M := extremalValue p
  have h1p : 0 < 1 - p := by linarith
  -- (1) the lower bound `|G_p(t + η)| ≥ (C₁/2) |η|^p` near `0`
  obtain ⟨ρ, hρ, hGlow⟩ : ∃ ρ > 0, ∀ z ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ,
      C₁ / 2 * ‖z - t‖ ^ p ≤ ‖cauchyG p φ z‖ := by
    obtain ⟨K, hK, hKb⟩ := (hexp t ht).exists_pos
    rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hKb
    obtain ⟨ε, hε, hεb⟩ := hKb
    refine ⟨min ε ((C₁ / (2 * K)) ^ (1 / (1 - p))), lt_min hε (by positivity), fun z hz ↦ ?_⟩
    have hηH : z - t ∈ upperHalfPlane := by
      change 0 < (z - t).im
      simpa using (show 0 < z.im from hz.1)
    have hηn : ‖z - t‖ < min ε ((C₁ / (2 * K)) ^ (1 / (1 - p))) := by
      have := hz.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have hb := hεb (show dist (z - t) 0 < ε by
      rw [dist_zero_right]
      exact hηn.trans_le (min_le_left _ _)) hηH
    simp only [add_sub_cancel] at hb
    have hη0 : 0 < ‖z - t‖ := norm_pos_iff.2 (ne_zero_of_mem hηH)
    have hnorm : ‖(C₁ : ℂ) * I ^ (1 - (p : ℂ)) * (z - t) ^ (p : ℂ)‖ = C₁ * ‖z - t‖ ^ p := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hC₁.le, norm_cpow_real,
        Complex.norm_cpow_of_ne_zero I_ne_zero]
      simp
    have hsmall : K * ‖z - t‖ ≤ C₁ / 2 * ‖z - t‖ ^ p := by
      have h1 : ‖z - t‖ ^ (1 - p) ≤ C₁ / (2 * K) := by
        calc ‖z - t‖ ^ (1 - p) ≤ ((C₁ / (2 * K)) ^ (1 / (1 - p))) ^ (1 - p) :=
              Real.rpow_le_rpow hη0.le (hηn.le.trans (min_le_right _ _)) h1p.le
          _ = C₁ / (2 * K) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1p.ne', Real.rpow_one]
      have h2 : ‖z - t‖ ^ p * ‖z - t‖ ^ (1 - p) = ‖z - t‖ := by
        rw [← Real.rpow_add hη0, add_sub_cancel, Real.rpow_one]
      calc K * ‖z - t‖ = K * (‖z - t‖ ^ p * ‖z - t‖ ^ (1 - p)) := by rw [h2]
        _ ≤ K * (‖z - t‖ ^ p * (C₁ / (2 * K))) := by gcongr
        _ = C₁ / 2 * ‖z - t‖ ^ p := by field_simp
    have := norm_sub_norm_le ((C₁ : ℂ) * I ^ (1 - (p : ℂ)) * (z - t) ^ (p : ℂ)) (cauchyG p φ z)
    rw [norm_sub_rev, hnorm] at this
    linarith
  -- (2) the derivative bound `|W'(z)| ≤ A |z - t|^{-p}`
  set A := 2 * M / C₁
  have hderiv : ∀ z ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ,
      ‖(M : ℂ) / cauchyG p φ z‖ ≤ A * ‖z - t‖ ^ (-p) := by
    intro z hz
    have hη0 : 0 < ‖z - t‖ := by
      refine norm_pos_iff.2 fun h ↦ ?_
      have := hz.1
      rw [sub_eq_zero] at h
      rw [h] at this
      simp [upperHalfPlane] at this
    have hl := hGlow z hz
    have hpos : 0 < C₁ / 2 * ‖z - t‖ ^ p := by positivity
    rw [norm_div, norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ (hpos.trans_le hl),
      Real.rpow_neg hη0.le]
    calc M = A * (‖z - t‖ ^ p)⁻¹ * (C₁ / 2 * ‖z - t‖ ^ p) := by
          simp only [A]
          field_simp
      _ ≤ A * (‖z - t‖ ^ p)⁻¹ * ‖cauchyG p φ z‖ := by gcongr
  -- (3) the chord estimate
  have hchord : ∀ z ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ,
      ‖W z - W ((t : ℂ) + (‖z - t‖ : ℂ) * I)‖ ≤ 4 * A * ‖z - t‖ ^ (1 - p) := by
    intro z hz
    set s := ‖z - t‖
    have hs : 0 < s := by
      refine norm_pos_iff.2 fun h ↦ ?_
      have := hz.1
      rw [sub_eq_zero] at h
      rw [h] at this
      simp [upperHalfPlane] at this
    have hzs : (t : ℂ) + (s : ℂ) * I ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ := by
      refine ⟨by simpa [upperHalfPlane] using hs, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I,
        mul_one, Real.norm_of_nonneg hs.le]
      have := hz.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
    have hseg := (convex_inter_ball (t : ℂ) ρ).segment_subset hz hzs
    have h := (convex_segment z ((t : ℂ) + (s : ℂ) * I)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := W) (f' := fun w ↦ (M : ℂ) / cauchyG p φ w) (C := A * (s / 2) ^ (-p))
      (fun w hw ↦ (hW.hasDerivAt w (hseg hw).1).hasDerivWithinAt)
      (fun w hw ↦ (hderiv w (hseg hw)).trans (by
        gcongr A * ?_
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sub_ge_of_mem_segment hz.1 hw)
          (by linarith)))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [norm_sub_rev] at h
    have hdist : ‖(t : ℂ) + (s : ℂ) * I - z‖ ≤ 2 * s := by
      calc ‖(t : ℂ) + (s : ℂ) * I - z‖ = ‖((s : ℂ) * I) - (z - t)‖ := by ring_nf
        _ ≤ ‖(s : ℂ) * I‖ + ‖z - t‖ := norm_sub_le _ _
        _ = 2 * s := by
            rw [norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg hs.le]
            ring
    have hpow : (s / 2) ^ (-p) * (s / 2) = (s / 2) ^ (1 - p) := by
      rw [show 1 - p = -p + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    calc ‖W z - W ((t : ℂ) + (s : ℂ) * I)‖ ≤ A * (s / 2) ^ (-p) * ‖(t : ℂ) + (s : ℂ) * I - z‖ := h
      _ ≤ A * (s / 2) ^ (-p) * (2 * s) := by gcongr
      _ = 4 * A * ((s / 2) ^ (-p) * (s / 2)) := by ring
      _ = 4 * A * (s / 2) ^ (1 - p) := by rw [hpow]
      _ ≤ 4 * A * s ^ (1 - p) := by
          gcongr
          linarith
  -- (4) the vertical estimate
  have hvert : ∀ s s' : ℝ, 0 < s' → s' ≤ s → s < ρ →
      ‖W ((t : ℂ) + s * I) - W ((t : ℂ) + s' * I)‖ ≤
        A * (s ^ (1 - p) - s' ^ (1 - p)) / (1 - p) := by
    intro s s' hs' hss hs
    refine norm_sub_le_vertical (F' := fun w ↦ (M : ℂ) / cauchyG p φ w) hp1
      (fun y hy ↦ hW.hasDerivAt _ (by simpa [upperHalfPlane] using hy.1)) (fun y hy ↦ ?_)
      hs' hss hs
    have hmem : (t : ℂ) + y * I ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ := by
      refine ⟨by simpa [upperHalfPlane] using hy.1, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I,
        mul_one, Real.norm_of_nonneg hy.1.le]
      exact hy.2
    have := hderiv _ hmem
    rwa [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg hy.1.le] at this
  -- (5) the Cauchy criterion
  have := nhdsWithin_upperHalfPlane_neBot t
  refine exists_tendsto_of_cauchy fun ε hε ↦ ?_
  set D := 8 * A + A / (1 - p)
  have hcont : Tendsto (fun η : ℝ ↦ D * η ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 - p) (Or.inr h1p.le)).tendsto).const_mul D
    rw [Real.zero_rpow h1p.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨η, hηε, hηρ⟩ := ((hcont.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT hρ)).exists
  refine ⟨η, hηρ.1, fun z hz w hw ↦ ?_⟩
  have hsub : upperHalfPlane ∩ Metric.ball (t : ℂ) η ⊆ upperHalfPlane ∩ Metric.ball (t : ℂ) ρ :=
    inter_subset_inter_right _ (Metric.ball_subset_ball hηρ.2.le)
  have hsη : ∀ u ∈ upperHalfPlane ∩ Metric.ball (t : ℂ) η, 0 < ‖u - t‖ ∧ ‖u - t‖ < η := by
    intro u hu
    refine ⟨norm_pos_iff.2 fun h ↦ ?_, ?_⟩
    · have := hu.1
      rw [sub_eq_zero] at h
      rw [h] at this
      simp [upperHalfPlane] at this
    · have := hu.2
      rwa [Metric.mem_ball, dist_eq_norm] at this
  obtain ⟨hz0, hzη⟩ := hsη z hz
  obtain ⟨hw0, hwη⟩ := hsη w hw
  have hpz : ‖z - t‖ ^ (1 - p) ≤ η ^ (1 - p) := Real.rpow_le_rpow hz0.le hzη.le h1p.le
  have hpw : ‖w - t‖ ^ (1 - p) ≤ η ^ (1 - p) := Real.rpow_le_rpow hw0.le hwη.le h1p.le
  have hv : ‖W ((t : ℂ) + (‖z - t‖ : ℂ) * I) - W ((t : ℂ) + (‖w - t‖ : ℂ) * I)‖ ≤
      A * η ^ (1 - p) / (1 - p) := by
    rcases le_total ‖w - t‖ ‖z - t‖ with h | h
    · refine (hvert _ _ hw0 h (hzη.trans hηρ.2)).trans ?_
      gcongr
      have : 0 ≤ ‖w - t‖ ^ (1 - p) := by positivity
      linarith
    · rw [norm_sub_rev]
      refine (hvert _ _ hz0 h (hwη.trans hηρ.2)).trans ?_
      gcongr
      have : 0 ≤ ‖z - t‖ ^ (1 - p) := by positivity
      linarith
  rw [dist_eq_norm]
  set z' := (t : ℂ) + (‖z - t‖ : ℂ) * I
  set w' := (t : ℂ) + (‖w - t‖ : ℂ) * I
  have e : W z - W w = (W z - W z' + (W z' - W w')) - (W w - W w') := by ring
  calc ‖W z - W w‖ ≤ ‖W z - W z'‖ + ‖W z' - W w'‖ + ‖W w - W w'‖ := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 4 * A * η ^ (1 - p) + A * η ^ (1 - p) / (1 - p) + 4 * A * η ^ (1 - p) := by
        gcongr
        · exact (hchord z (hsub hz)).trans (by gcongr)
        · exact (hchord w (hsub hw)).trans (by gcongr)
    _ = D * η ^ (1 - p) := by ring
    _ < ε := hηε

namespace PowerIdentityAux

/-! ### The boundary values of the logarithm branch -/

/-- The derivative of a function of a real variable obtained by restricting a complex
differentiable function, followed by `Im`. -/
theorem hasDerivAt_im_comp_ofReal {F : ℂ → ℂ} {F' : ℂ} {s : ℝ} (h : HasDerivAt F F' s) :
    HasDerivAt (fun y : ℝ ↦ (F y).im) F'.im s := by
  have := (h.const_mul (-I)).real_of_complex
  simpa using this

/-- The derivative of an entire function real on `ℝ` is real on `ℝ`. -/
theorem im_deriv_eq_zero (hdφ : Differentiable ℂ φ) (hreal : ∀ x : ℝ, (φ x).im = 0) (s : ℝ) :
    (deriv φ s).im = 0 := by
  have h1 := hasDerivAt_im_comp_ofReal (hdφ s).hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ (φ y).im) 0 s := by
    simp only [hreal]
    exact hasDerivAt_const s 0
  exact h1.unique h2

/-- Local continuation of the logarithm branch across a real point `x₀` with `φ(x₀) ≠ 0`. -/
theorem exists_local_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ) {x₀ : ℝ}
    (hφx₀ : φ x₀ ≠ 0) :
    ∃ r > 0, ∃ L₁ : ℂ → ℂ, (∀ z ∈ Metric.ball (x₀ : ℂ) r, φ z ≠ 0) ∧
      (∀ z ∈ Metric.ball (x₀ : ℂ) r, HasDerivAt L₁ (deriv φ z / φ z) z) ∧
      EqOn L₁ L (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane) := by
  obtain ⟨r, hr, hrφ⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hdφ.continuous.continuousAt.eventually_ne hφx₀)
  obtain ⟨L₁, hL₁, hL₁L⟩ := exists_continuation_of_primitive (H := L)
    (f := fun z ↦ deriv φ z / φ z) (f₁ := fun z ↦ deriv φ z / φ z)
    (fun z hz ↦ hasDerivAt_logBranch hL hdφ hz.1)
    (fun z hz ↦ ((hdφ.deriv z).div (hdφ z) (hrφ z hz)).differentiableWithinAt) (fun _ _ ↦ rfl)
  exact ⟨r, hr, L₁, hrφ, hL₁, hL₁L⟩

/-- The logarithm branch has boundary values at the real non-zeros of `φ`. -/
theorem tendsto_boundaryValue_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    {x : ℝ} (hφx : φ x ≠ 0) :
    Tendsto L (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue L x)) := by
  obtain ⟨r, hr, L₁, -, hL₁, hL₁L⟩ := exists_local_logBranch hL hdφ hφx
  have hcont : ContinuousOn L₁ (Metric.ball (x : ℂ) r) := fun z hz ↦
    (hL₁ z hz).continuousAt.continuousWithinAt
  rw [boundaryValue_eq_of_eqOn_ball hcont hL₁L (Metric.mem_ball_self hr)]
  exact tendsto_of_eqOn_ball hcont hL₁L (Metric.mem_ball_self hr)

/-- `exp (L(x + i0)) = φ(x)` at the real non-zeros of `φ`. -/
theorem exp_boundaryValue_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    {x : ℝ} (hφx : φ x ≠ 0) : exp (boundaryValue L x) = φ x := by
  have := nhdsWithin_upperHalfPlane_neBot x
  have h1 := (continuous_exp.tendsto _).comp (tendsto_boundaryValue_logBranch hL hdφ hφx)
  have h2 : Tendsto φ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (φ x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds hdφ.continuous.continuousAt.tendsto
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact hL.exp_eq z hz

/-- `x ↦ Im L(x + i0)` has derivative `0` at the real non-zeros of `φ` (`φ` real on `ℝ`). -/
theorem hasDerivAt_im_boundaryValue_logBranch (hL : IsLogBranch φ L)
    (hdφ : Differentiable ℂ φ) (hreal : ∀ x : ℝ, (φ x).im = 0) {s : ℝ} (hφs : φ s ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (boundaryValue L x).im) 0 s := by
  obtain ⟨r, hr, L₁, -, hL₁, hL₁L⟩ := exists_local_logBranch hL hdφ hφs
  have h := hasDerivAt_im_comp_ofReal (hL₁ s (Metric.mem_ball_self hr))
  have him : (deriv φ s / φ s).im = 0 := by
    simp [div_im, im_deriv_eq_zero hdφ hreal s, hreal s]
  rw [him] at h
  refine h.congr_of_eventuallyEq ?_
  have hball : ∀ᶠ x : ℝ in 𝓝 s, (x : ℂ) ∈ Metric.ball (s : ℂ) r :=
    continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with x hx
  exact congrArg Complex.im (boundaryValue_eq_of_eqOn_ball
    (fun z hz ↦ (hL₁ z hz).continuousAt.continuousWithinAt) hL₁L hx)

/-- `Im L(x + i0)` is constant on open intervals free of zeros of `φ`. -/
theorem im_boundaryValue_logBranch_eq (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) {a b : ℝ} (hI : ∀ s ∈ Ioo a b, φ s ≠ 0) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    (boundaryValue L x).im = (boundaryValue L y).im :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hasDerivAt_im_boundaryValue_logBranch hL hdφ hreal
      (hI s hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hasDerivAt_im_boundaryValue_logBranch hL hdφ hreal (hI s hs)).deriv) hx hy

/-- `Im L(x + i0) = 0` near `0`. -/
theorem im_boundaryValue_logBranch_near_zero (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hφ0 : φ 0 = 1) :
    ∃ r > 0, ∀ s ∈ Ioo (-r) r, (boundaryValue L s).im = 0 := by
  obtain ⟨r, hr, L₁, hrφ, -, -⟩ := exists_local_logBranch hL hdφ (x₀ := 0) (by simp [hφ0])
  have hbv0 : boundaryValue L (0 : ℝ) = 0 :=
    boundaryValue_eq_of_tendsto (by simpa using hL.tendsto_zero)
  have hI : ∀ u ∈ Ioo (-r) r, φ u ≠ 0 := fun u hu ↦
    hrφ u (ofReal_mem_ball_iff.2 (by simpa using hu))
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  rw [im_boundaryValue_logBranch_eq hL hdφ hreal hI hs ⟨by linarith, hr⟩, hbv0, zero_im]

/-- **The jump of `Im L(x + i0)` at a simple real zero**: if `Im L(· + i0)` equals `cm` just
left of a simple zero `τ₀` and `cp` just right of it, then `cm = cp + π`. -/
theorem im_boundaryValue_logBranch_jump (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    {τ₀ : ℝ} (hτ₀ : φ τ₀ = 0) (hd : deriv φ τ₀ ≠ 0) {a b cm cp : ℝ} (ha : a < τ₀) (hb : τ₀ < b)
    (hm : ∀ s ∈ Ioo a τ₀, (boundaryValue L s).im = cm)
    (hp' : ∀ s ∈ Ioo τ₀ b, (boundaryValue L s).im = cp) : cm = cp + Real.pi := by
  set ψ := dslope φ (τ₀ : ℂ)
  have hψd : Differentiable ℂ ψ := fun z ↦
    ((differentiableOn_dslope univ_mem).2 hdφ.differentiableOn).differentiableAt
      (Filter.univ_mem' fun _ ↦ trivial)
  have hψτ : ψ τ₀ ≠ 0 := by simpa [ψ, dslope_same] using hd
  have hφψ : ∀ z, φ z = (z - τ₀) * ψ z := fun z ↦ by
    have := sub_smul_dslope φ (τ₀ : ℂ) z
    rw [smul_eq_mul, hτ₀, sub_zero] at this
    exact this.symm
  obtain ⟨ρ, hρ, hρψ⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hψd.continuous.continuousAt.eventually_ne hψτ)
  -- a holomorphic logarithm `ℓ` of `ψ` on the disc
  obtain ⟨P, hP⟩ := (DifferentiableOn.isExactOn_ball (c := (τ₀ : ℂ)) (r := ρ)
    (f := fun z ↦ deriv ψ z / ψ z) fun z hz ↦
      ((hψd.deriv z).div (hψd z) (hρψ z hz)).differentiableWithinAt)
  obtain ⟨c, hc⟩ := exists_exp_sub_eq Metric.isOpen_ball (convex_ball _ _).isPreconnected
    hψd.differentiableOn hρψ hP (Metric.mem_ball_self hρ)
  set ℓ : ℂ → ℂ := fun z ↦ P z - c
  have hℓc : ContinuousOn ℓ (Metric.ball (τ₀ : ℂ) ρ) := fun z hz ↦
    ((hP z hz).sub_const c).continuousAt.continuousWithinAt
  -- on the half-disc, `L = log (z - τ₀) + ℓ + d`
  set U := Metric.ball (τ₀ : ℂ) ρ ∩ upperHalfPlane
  have hUo : IsOpen U := Metric.isOpen_ball.inter isOpen_upperHalfPlane
  have hUc : Convex ℝ U := (convex_ball _ _).inter convex_upperHalfPlane
  have hsubH : ∀ z ∈ U, z - τ₀ ∈ upperHalfPlane := fun z hz ↦ by
    change 0 < (z - τ₀).im
    simpa using (show 0 < z.im from hz.2)
  have hD : DifferentiableOn ℂ (fun z ↦ L z - Complex.log (z - τ₀) - ℓ z) U := fun z hz ↦
    (((hL.differentiableOn.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz.2)).sub
      (((hasDerivAt_id z).sub_const (τ₀ : ℂ)).clog
        (mem_slitPlane_of_mem (hsubH z hz))).differentiableAt).sub
      ((hP z hz.1).sub_const c).differentiableAt).differentiableWithinAt
  have hDexp : ∀ z ∈ U, exp (L z - Complex.log (z - τ₀) - ℓ z) = 1 := by
    intro z hz
    have hz0 : z - τ₀ ≠ 0 := ne_zero_of_mem (hsubH z hz)
    rw [exp_sub, exp_sub, hL.exp_eq z hz.2, exp_log hz0, hc z hz.1, hφψ z]
    field_simp [hρψ z hz.1]
  have hz₀ : (τ₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I ∈ U := by
    refine ⟨?_, by simpa [upperHalfPlane] using hρ⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hDc := eqOn_of_exp_eq_const hUo hUc.isPreconnected hD hDexp hz₀
  set d := L ((τ₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I) -
    Complex.log ((τ₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I - τ₀) - ℓ ((τ₀ : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I)
  -- boundary values of `L` near `τ₀`
  have hbv : ∀ s : ℝ, s ∈ Ioo (τ₀ - ρ) (τ₀ + ρ) → s ≠ τ₀ →
      (boundaryValue L s).im = Complex.arg ((s - τ₀ : ℝ) : ℂ) + (ℓ s).im + d.im := by
    intro s hs hsτ
    have := nhdsWithin_upperHalfPlane_neBot s
    have hsb : (s : ℂ) ∈ Metric.ball (τ₀ : ℂ) ρ := ofReal_mem_ball_iff.2 hs
    have hshift : Tendsto (fun z : ℂ ↦ z - τ₀) (𝓝[upperHalfPlane] (s : ℂ))
        (𝓝[upperHalfPlane] ((s - τ₀ : ℝ) : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
      · have : Continuous fun z : ℂ ↦ z - τ₀ := by fun_prop
        simpa using this.tendsto (s : ℂ)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        change 0 < (z - τ₀).im
        simpa using (show 0 < z.im from hz)
    have hlim : Tendsto L (𝓝[upperHalfPlane] (s : ℂ))
        (𝓝 (Complex.log ((s - τ₀ : ℝ) : ℂ) + ℓ s + d)) := by
      have h1 := ((tendsto_log_nhdsWithin (sub_ne_zero.2 hsτ)).comp hshift).add
        (tendsto_nhdsWithin_of_tendsto_nhds
          ((hℓc.continuousAt (Metric.isOpen_ball.mem_nhds hsb)).tendsto))
      refine (h1.add_const d).congr' ?_
      filter_upwards [inter_mem_nhdsWithin upperHalfPlane (Metric.isOpen_ball.mem_nhds hsb)]
        with z hz
      have := hDc ⟨hz.2, hz.1⟩
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      ring
    rw [boundaryValue_eq_of_tendsto hlim]
    simp [log_im]
  -- the limits from both sides
  have hκ : Tendsto (fun s : ℝ ↦ (ℓ s).im + d.im) (𝓝 τ₀) (𝓝 ((ℓ τ₀).im + d.im)) := by
    have h := (hℓc.continuousAt (Metric.ball_mem_nhds _ hρ)).tendsto.comp
      continuous_ofReal.continuousAt.tendsto
    exact ((continuous_im.tendsto _).comp h).add_const d.im
  have hplus : cp = (ℓ τ₀).im + d.im := by
    refine tendsto_const_nhds_iff.1 ((hκ.mono_left (nhdsWithin_le_nhds (s := Ioi τ₀))).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hb (by linarith : τ₀ < τ₀ + ρ))] with s hs
    have hs1 : s ∈ Ioo τ₀ b := ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hs2 : s ∈ Ioo (τ₀ - ρ) (τ₀ + ρ) :=
      ⟨by linarith [hs.1], hs.2.trans_le (min_le_right _ _)⟩
    rw [← hp' s hs1, hbv s hs2 hs.1.ne', arg_ofReal_of_nonneg (by linarith [hs.1])]
    ring
  have hminus : cm = (ℓ τ₀).im + d.im + Real.pi := by
    refine tendsto_const_nhds_iff.1 (((hκ.mono_left (nhdsWithin_le_nhds (s := Iio τ₀))).add_const
      Real.pi).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (max_lt ha (by linarith : τ₀ - ρ < τ₀))] with s hs
    have hs1 : s ∈ Ioo a τ₀ := ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩
    have hs2 : s ∈ Ioo (τ₀ - ρ) (τ₀ + ρ) :=
      ⟨(le_max_right _ _).trans_lt hs.1, by linarith [hs.2]⟩
    rw [← hm s hs1, hbv s hs2 hs.2.ne, arg_ofReal_of_neg (by linarith [hs.2])]
    ring
  rw [hplus, hminus]

/-! ### The boundary form of the logarithmic formula -/

/-- The logarithmic formula on the boundary, at a real point `x ≠ 0` with `φ(x) ≠ 0`. -/
theorem boundaryValue_logFormula (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) {x : ℝ} (hx : x ≠ 0) (hφx : φ x ≠ 0) :
    boundaryValue W x = p * boundaryValue L x + 2 * Complex.log x -
      Complex.log (boundaryValue (cauchyG p φ) x) + (Real.log (extremalValue p) : ℂ) := by
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have := nhdsWithin_upperHalfPlane_neBot x
  obtain ⟨r, hr, g, hg, hgG, hgH, -⟩ := exists_local_cauchyG hc hx hφx
  have hG : Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (g x)) :=
    tendsto_of_eqOn_ball hg.continuousOn hgG (Metric.mem_ball_self hr)
  have hlogG : Tendsto (fun z ↦ Complex.log (cauchyG p φ z)) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (Complex.log (g x))) :=
    (continuousAt_clog (mem_slitPlane_of_mem (hgH x (Metric.mem_ball_self hr)))).tendsto.comp hG
  have hR := ((((tendsto_boundaryValue_logBranch hL hdφ hφx).const_mul (p : ℂ)).add
    ((tendsto_log_nhdsWithin hx).const_mul 2)).sub hlogG).add_const
    (Real.log (extremalValue p) : ℂ)
  rw [boundaryValue_eq_of_tendsto hG]
  refine tendsto_nhds_unique (tendsto_boundaryValue_W hW hc hx hφx) (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hF z hz).symm

/-- Imaginary part of the boundary logarithmic formula: `V = p Im L + 2 arg x - θ`. -/
theorem im_boundaryValue_W (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) {x : ℝ} (hx : x ≠ 0) (hφx : φ x ≠ 0) :
    (boundaryValue W x).im =
      p * (boundaryValue L x).im + 2 * Complex.arg x - boundaryArg p φ x := by
  rw [boundaryValue_logFormula hφ hW hL hF hc hx hφx]
  simp [log_im, boundaryArg]

/-- `Im L(x + i0) = -nπ` on `(τ_n, τ_{n+1})`. -/
theorem im_boundaryValue_logBranch_pos (hφ : φ ∈ PW p) (hφ0 : φ 0 = 1)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) {τ : ℕ → ℝ}
    (hτ : ZeroEnumeration φ τ) (hL : IsLogBranch φ L) (n : ℕ) :
    ∀ x ∈ Ioo (τ n) (τ (n + 1)), (boundaryValue L x).im = -(n * Real.pi) := by
  have hdφ : Differentiable ℂ φ := hφ.1.1
  have hconst : ∀ k : ℕ, ∀ x ∈ Ioo (τ k) (τ (k + 1)), ∀ y ∈ Ioo (τ k) (τ (k + 1)),
      (boundaryValue L x).im = (boundaryValue L y).im := fun k x hx y hy ↦
    im_boundaryValue_logBranch_eq hL hdφ hreal (fun s hs ↦ zeroEnum_apply_ne_zero hτ hs) hx hy
  have hmid : ∀ k : ℕ, (τ k + τ (k + 1)) / 2 ∈ Ioo (τ k) (τ (k + 1)) := fun k ↦
    ⟨by linarith [hτ.strictMono (Nat.lt_succ_self k)],
      by linarith [hτ.strictMono (Nat.lt_succ_self k)]⟩
  suffices h : ∀ k : ℕ, (boundaryValue L ((τ k + τ (k + 1)) / 2)).im = -(k * Real.pi) by
    intro x hx
    rw [hconst n x hx _ (hmid n), h n]
  intro k
  induction k with
  | zero =>
    obtain ⟨r, hr, hr0⟩ := im_boundaryValue_logBranch_near_zero hL hdφ hreal hφ0
    have h1 : τ 1 > 0 := zeroEnum_pos hτ le_rfl
    have hx : min (r / 2) (τ 1 / 2) ∈ Ioo (τ 0) (τ (0 + 1)) := by
      rw [hτ.zero_eq]
      exact ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by simp; linarith)⟩
    rw [hconst 0 _ (hmid 0) _ hx, hr0 _ ⟨by linarith [lt_min (half_pos hr) (half_pos h1)],
      (min_le_left _ _).trans_lt (by linarith)⟩]
    simp
  | succ k ih =>
    have hjump := im_boundaryValue_logBranch_jump hL hdφ (hτ.isZero (k + 1) (by omega))
      (hZ.2 _ (hτ.isZero (k + 1) (by omega))) (hτ.strictMono (Nat.lt_succ_self k))
      (hτ.strictMono (Nat.lt_succ_self (k + 1)))
      (fun s hs ↦ (hconst k s hs _ (hmid k)).trans ih)
      (fun s hs ↦ hconst (k + 1) s hs _ (hmid (k + 1)))
    push_cast
    linarith

/-- `Im L(x + i0) = nπ` on `(τ_{-n-1}, τ_{-n}) = (-σ_{n+1}, -σ_n)`. -/
theorem im_boundaryValue_logBranch_neg (hφ : φ ∈ PW p) (hφ0 : φ 0 = 1)
    (hreal : ∀ x : ℝ, (φ x).im = 0) (hZ : RealSimpleZeros φ) {σ : ℕ → ℝ}
    (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ) (hL : IsLogBranch φ L) (n : ℕ) :
    ∀ x ∈ Ioo (-σ (n + 1)) (-σ n), (boundaryValue L x).im = n * Real.pi := by
  have hdφ : Differentiable ℂ φ := hφ.1.1
  have hconst : ∀ k : ℕ, ∀ x ∈ Ioo (-σ (k + 1)) (-σ k), ∀ y ∈ Ioo (-σ (k + 1)) (-σ k),
      (boundaryValue L x).im = (boundaryValue L y).im := fun k x hx y hy ↦
    im_boundaryValue_logBranch_eq hL hdφ hreal
      (fun s hs ↦ (neg_interval_facts hσ hs).2) hx hy
  have hmid : ∀ k : ℕ, (-σ (k + 1) + -σ k) / 2 ∈ Ioo (-σ (k + 1)) (-σ k) := fun k ↦
    ⟨by linarith [hσ.strictMono (Nat.lt_succ_self k)],
      by linarith [hσ.strictMono (Nat.lt_succ_self k)]⟩
  suffices h : ∀ k : ℕ, (boundaryValue L ((-σ (k + 1) + -σ k) / 2)).im = k * Real.pi by
    intro x hx
    rw [hconst n x hx _ (hmid n), h n]
  intro k
  induction k with
  | zero =>
    obtain ⟨r, hr, hr0⟩ := im_boundaryValue_logBranch_near_zero hL hdφ hreal hφ0
    have h1 : σ 1 > 0 := zeroEnum_pos hσ le_rfl
    have hx : -min (r / 2) (σ 1 / 2) ∈ Ioo (-σ (0 + 1)) (-σ 0) := by
      rw [hσ.zero_eq]
      refine ⟨neg_lt_neg ((min_le_right _ _).trans_lt (by simp; linarith)), ?_⟩
      simp only [neg_zero, neg_lt_zero]
      exact lt_min (by linarith) (by linarith)
    rw [hconst 0 _ (hmid 0) _ hx, hr0 _ ⟨neg_lt_neg ((min_le_left _ _).trans_lt (by linarith)),
      by linarith [lt_min (half_pos hr) (half_pos h1)]⟩]
    simp
  | succ k ih =>
    have hz : φ ((-σ (k + 1) : ℝ) : ℂ) = 0 := neg_zero_isZero hσ (by omega)
    have hjump := im_boundaryValue_logBranch_jump hL hdφ hz (hZ.2 _ hz)
      (neg_lt_neg (hσ.strictMono (Nat.lt_succ_self (k + 1))))
      (neg_lt_neg (hσ.strictMono (Nat.lt_succ_self k)))
      (fun s hs ↦ hconst (k + 1) s hs _ (hmid (k + 1)))
      (fun s hs ↦ (hconst k s hs _ (hmid k)).trans ih)
    push_cast
    linarith

end PowerIdentityAux

/-- `V_p + θ_p = -πpn` on `(τ_n, τ_{n+1})`. -/
theorem positiveInterval (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hτ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) : PositiveIntervalStatement p φ W τ := by
  have _ := hp
  intro n x hx
  obtain ⟨hx0, hφx⟩ := pos_interval_facts hτ hx
  rw [im_boundaryValue_W hφ hW hL hF hc hx0 hφx,
    im_boundaryValue_logBranch_pos hφ.1.1 hφ.1.2 hreal hZ hτ hL n x hx,
    arg_ofReal_of_nonneg (lt_of_le_of_lt (zeroEnum_nonneg hτ n) hx.1).le]
  ring

/-- `V_p + θ_p = π(2 + pn)` on `(τ_{-n-1}, τ_{-n})`. -/
theorem negativeInterval (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hW : IsNormalizedPrimitive p φ W) (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) : NegativeIntervalStatement p φ W σ := by
  have _ := hp
  intro n x hx
  obtain ⟨hx0, hφx⟩ := neg_interval_facts hσ hx
  rw [im_boundaryValue_W hφ hW hL hF hc hx0.ne hφx,
    im_boundaryValue_logBranch_neg hφ.1.1 hφ.1.2 hreal hZ hσ hL n x hx, arg_ofReal_of_neg hx0]
  ring

/-- Lemma 3.4, boundary relations (3.15): `e^{U_p} = (𝓜_p/π) sin θ_p`, `0 < θ_p < π` and
`V_p' = Im(𝓜_p / G_p(x + i0)) = -θ_p' < 0` at real points that are neither `0` nor zeros. -/
theorem boundaryRelation (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hW : IsNormalizedPrimitive p φ W) (hL : IsLogBranch φ L)
    (hF : LogFormulaStatement p φ W L) (hc : CauchyContinuationStatement p φ) :
    BoundaryRelationStatement p φ W := by
  have _ := hZ
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hM := hφ.extremalValue_pos hp
  intro x hx hφx
  obtain ⟨r, hr, g, hg, hgG, hgH, him⟩ := exists_local_cauchyG hc hx hφx
  have hxb : (x : ℂ) ∈ Metric.ball (x : ℂ) r := Metric.mem_ball_self hr
  have hbvG : boundaryValue (cauchyG p φ) x = g x :=
    boundaryValue_eq_of_eqOn_ball hg.continuousOn hgG hxb
  have hgx : 0 < (g x).im := hgH x hxb
  have hθ : boundaryArg p φ x = Complex.arg (g x) := by rw [boundaryArg, hbvG]
  -- the derivative of `V`
  have hV : HasDerivAt (fun s : ℝ ↦ (boundaryValue W s).im)
      ((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im x := by
    obtain ⟨r', hr', g', W₁, hg', hg'G, -, hW₁, hW₁W⟩ := exists_local_W hW hc hx hφx
    have hxb' : (x : ℂ) ∈ Metric.ball (x : ℂ) r' := Metric.mem_ball_self hr'
    have hbvG' : boundaryValue (cauchyG p φ) x = g' x :=
      boundaryValue_eq_of_eqOn_ball hg'.continuousOn hg'G hxb'
    rw [hbvG']
    refine (hasDerivAt_im_comp_ofReal (hW₁ x hxb')).congr_of_eventuallyEq ?_
    have hball : ∀ᶠ s : ℝ in 𝓝 x, (s : ℂ) ∈ Metric.ball (x : ℂ) r' :=
      continuous_ofReal.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr')
    filter_upwards [hball] with s hs
    exact congrArg Complex.im (boundaryValue_eq_of_eqOn_ball
      (fun z hz ↦ (hW₁ z hz).continuousAt.continuousWithinAt) hW₁W hs)
  refine ⟨tendsto_boundaryValue_W hW hc hx hφx, ?_, ?_, ?_, ?_, hV, ?_⟩
  · rw [hθ]
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hgx.le) fun h0 ↦ ?_
    have := (arg_eq_zero_iff.1 h0.symm).2
    linarith
  · rw [hθ]
    exact arg_lt_pi_iff.2 (Or.inr hgx.ne')
  · -- `e^{U} = (𝓜/π) sin θ`
    have hre : (boundaryValue W x).re = p * Real.log ‖φ x‖ + 2 * Real.log |x| -
        Real.log ‖g x‖ + Real.log (extremalValue p) := by
      rw [boundaryValue_logFormula hφ hW hL hF hc hx hφx, hbvG]
      have hLre : (boundaryValue L x).re = Real.log ‖φ x‖ := by
        rw [← exp_boundaryValue_logBranch hL hdφ hφx, norm_exp, Real.log_exp]
      simp [log_re, hLre]
    have hφpos : 0 < ‖φ x‖ := norm_pos_iff.2 hφx
    have hgpos : 0 < ‖g x‖ := norm_pos_iff.2 (ne_zero_of_mem (hgH x hxb))
    have e1 : Real.exp (p * Real.log ‖φ x‖) = ‖φ x‖ ^ p := by
      rw [Real.rpow_def_of_pos hφpos, mul_comm]
    have e2 : Real.exp (2 * Real.log |x|) = x ^ 2 := by
      rw [show (2 : ℝ) * Real.log |x| = Real.log (|x| ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity), sq_abs]
    rw [hre, Real.exp_add, Real.exp_sub, Real.exp_add, e1, e2, Real.exp_log hgpos,
      Real.exp_log hM, hθ, sin_arg, him x hxb]
    field_simp
  · rw [hbvG]
    exact im_ofReal_div_neg hM hgx
  · -- `θ' = -V'`: `V + θ = p Im L + 2 arg x` is locally constant
    obtain ⟨r₁, hr₁, -, hr₁φ, -, -⟩ := exists_local_logBranch hL hdφ hφx
    set δ := min r₁ |x|
    have hδ : 0 < δ := lt_min hr₁ (abs_pos.2 hx)
    have hI : ∀ s ∈ Ioo (x - δ) (x + δ), φ s ≠ 0 := fun s hs ↦
      hr₁φ s (ofReal_mem_ball_iff.2 ⟨by linarith [hs.1, min_le_left r₁ |x|],
        by linarith [hs.2, min_le_left r₁ |x|]⟩)
    have hsign : ∀ s ∈ Ioo (x - δ) (x + δ), s ≠ 0 ∧ Complex.arg s = Complex.arg x := by
      intro s hs
      have h1 := hs.1
      have h2 := hs.2
      have h3 : δ ≤ |x| := min_le_right _ _
      rcases hx.lt_or_gt with hneg | hpos
      · rw [abs_of_neg hneg] at h3
        have hs0 : s < 0 := by linarith
        exact ⟨hs0.ne, by rw [arg_ofReal_of_neg hs0, arg_ofReal_of_neg hneg]⟩
      · rw [abs_of_pos hpos] at h3
        have hs0 : 0 < s := by linarith
        exact ⟨hs0.ne', by rw [arg_ofReal_of_nonneg hs0.le, arg_ofReal_of_nonneg hpos.le]⟩
    have hxI : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
    refine (hV.const_sub (p * (boundaryValue L x).im + 2 * Complex.arg x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith)]
      with s hs
    obtain ⟨hs0, harg⟩ := hsign s hs
    rw [im_boundaryValue_W hφ hW hL hF hc hs0 (hI s hs), harg,
      im_boundaryValue_logBranch_eq hL hdφ hreal hI hs hxI]
    ring

namespace PowerIdentityAux

/-! ### Lemma 3.5: the boundary argument at the zeros -/

/-- A simple real zero `τ₀` is isolated. -/
theorem exists_ne_zero_near_simple (hdφ : Differentiable ℂ φ) {τ₀ : ℝ} (hτ₀ : φ τ₀ = 0)
    (hd : deriv φ τ₀ ≠ 0) : ∃ ρ > 0, ∀ s : ℝ, s ≠ 0 → |s| < ρ → φ ((τ₀ + s : ℝ) : ℂ) ≠ 0 := by
  set ψ := dslope φ (τ₀ : ℂ)
  have hψd : Differentiable ℂ ψ := fun z ↦
    ((differentiableOn_dslope univ_mem).2 hdφ.differentiableOn).differentiableAt
      (Filter.univ_mem' fun _ ↦ trivial)
  have hψτ : ψ τ₀ ≠ 0 := by simpa [ψ, dslope_same] using hd
  obtain ⟨ρ, hρ, hρψ⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hψd.continuous.continuousAt.eventually_ne hψτ)
  refine ⟨ρ, hρ, fun s hs0 hs ↦ ?_⟩
  have h := sub_smul_dslope φ (τ₀ : ℂ) ((τ₀ + s : ℝ) : ℂ)
  rw [smul_eq_mul, hτ₀, sub_zero] at h
  rw [← h]
  refine mul_ne_zero (by push_cast; simpa using hs0) (hρψ _ ?_)
  rw [Metric.mem_ball, dist_eq_norm]
  push_cast
  simpa using hs

/-- The shift `η ↦ τ₀ + η` maps `𝓝[ℍ] s` to `𝓝[ℍ] (τ₀ + s)`. -/
theorem tendsto_add_nhdsWithin (τ₀ s : ℝ) :
    Tendsto (fun η : ℂ ↦ (τ₀ : ℂ) + η) (𝓝[upperHalfPlane] (s : ℂ))
      (𝓝[upperHalfPlane] ((τ₀ + s : ℝ) : ℂ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
  · have : Continuous fun η : ℂ ↦ (τ₀ : ℂ) + η := by fun_prop
    simpa using this.tendsto (s : ℂ)
  · filter_upwards [self_mem_nhdsWithin] with η hη
    change 0 < ((τ₀ : ℂ) + η).im
    simpa using (show 0 < η.im from hη)

/-- Passing an estimate `‖H(τ₀ + η) - A(η)‖ ≤ B(η)`, valid on `ℍ ∩ ball 0 ε`, to the boundary
point `s`. -/
theorem norm_boundary_sub_le {H A : ℂ → ℂ} {B : ℂ → ℝ} {τ₀ ε s : ℝ} {h a : ℂ} {b : ℝ}
    (hb : ∀ η ∈ upperHalfPlane, ‖η‖ < ε → ‖H ((τ₀ : ℂ) + η) - A η‖ ≤ B η) (hs : |s| < ε)
    (hH : Tendsto H (𝓝[upperHalfPlane] ((τ₀ + s : ℝ) : ℂ)) (𝓝 h))
    (hA : Tendsto A (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 a))
    (hB : Tendsto B (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 b)) : ‖h - a‖ ≤ b := by
  have := nhdsWithin_upperHalfPlane_neBot s
  refine le_of_tendsto_of_tendsto (((hH.comp (tendsto_add_nhdsWithin τ₀ s)).sub hA).norm) hB ?_
  have hball : Metric.ball (0 : ℂ) ε ∈ 𝓝 (s : ℂ) :=
    Metric.isOpen_ball.mem_nhds (by simpa using hs)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball] with η hη hηb
  exact hb η hη (by simpa using hηb)

/-- `η^c → s^c` as `η → s ≠ 0` within `ℍ` (principal branches). -/
theorem tendsto_cpow_nhdsWithin {s : ℝ} (hs : s ≠ 0) (c : ℂ) :
    Tendsto (fun η : ℂ ↦ η ^ c) (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 ((s : ℂ) ^ c)) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hs)]
  refine (((tendsto_log_nhdsWithin hs).mul_const c).cexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [cpow_def_of_ne_zero (ne_zero_of_mem hη)]

/-- The norm `‖η‖ → |s|` as `η → s`. -/
theorem tendsto_const_mul_norm_nhdsWithin (K s : ℝ) :
    Tendsto (fun η : ℂ ↦ K * ‖η‖) (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 (K * |s|)) := by
  have : Tendsto (fun η : ℂ ↦ K * ‖η‖) (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 (K * ‖(s : ℂ)‖)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_norm.tendsto _)).const_mul K
  simpa using this

/-- If `F(s)/N(s) → u` with `N > 0`, then `arg F(s) → arg u`, provided `u ∈ slitPlane`, or `u` is
a negative real and `Im F ≥ 0`. -/
theorem tendsto_arg_of_tendsto_div {l : Filter ℝ} {F : ℝ → ℂ} {N : ℝ → ℝ} {u : ℂ}
    (hN : ∀ᶠ s in l, 0 < N s) (hF : Tendsto (fun s ↦ F s / N s) l (𝓝 u))
    (hu : u ∈ slitPlane ∨ (u.re < 0 ∧ u.im = 0 ∧ ∀ᶠ s in l, 0 ≤ (F s).im)) :
    Tendsto (fun s ↦ arg (F s)) l (𝓝 (arg u)) := by
  have heq : (fun s ↦ arg (F s / N s)) =ᶠ[l] fun s ↦ arg (F s) := by
    filter_upwards [hN] with s hs
    rw [div_eq_inv_mul, ← ofReal_inv, arg_real_mul _ (inv_pos.2 hs)]
  refine Tendsto.congr' heq ?_
  rcases hu with hu | ⟨hre, him, hpos⟩
  · exact (continuousAt_arg hu).tendsto.comp hF
  · rw [arg_eq_pi_iff.2 ⟨hre, him⟩]
    refine (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hF, ?_⟩
    filter_upwards [hN, hpos] with s hs hs'
    rw [div_ofReal_im]
    exact div_nonneg hs' hs.le

/-- `A/N → u` and `‖F - A‖/N → 0` give `F/N → u`. -/
theorem tendsto_div_of_sub {l : Filter ℝ} {F A : ℝ → ℂ} {N : ℝ → ℝ} {u : ℂ}
    (hN : ∀ᶠ s in l, 0 < N s) (hA : Tendsto (fun s ↦ A s / N s) l (𝓝 u))
    (hR : Tendsto (fun s ↦ ‖F s - A s‖ / N s) l (𝓝 0)) :
    Tendsto (fun s ↦ F s / N s) l (𝓝 u) := by
  have h0 : Tendsto (fun s ↦ (F s - A s) / N s) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hR.congr' ?_
    filter_upwards [hN] with s hs
    rw [norm_div, norm_real, Real.norm_of_nonneg hs.le]
  have := hA.add h0
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards with s
  ring

/-- `exp(θ i) ∈ slitPlane` and `arg exp(θ i) = θ` for `0 < θ < π`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    exp ((θ : ℂ) * I) ∈ slitPlane ∧ arg (exp ((θ : ℂ) * I)) = θ := by
  refine ⟨mem_slitPlane_iff.2 (Or.inr ?_), ?_⟩
  · rw [exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  · rw [← log_im, log_exp] <;> simp <;> linarith

/-- `I^c = exp((π c / 2) i)` for real `c`. -/
theorem I_cpow_ofReal (c : ℝ) : I ^ (c : ℂ) = exp (((Real.pi / 2 * c : ℝ) : ℂ) * I) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  push_cast
  ring_nf

/-- For `s < 0`, `s^p = |s|^p exp(iπp)` (principal branch). -/
theorem ofReal_cpow_of_neg {s : ℝ} (hs : s < 0) (p : ℝ) :
    (s : ℂ) ^ (p : ℂ) = ((|s| ^ p : ℝ) : ℂ) * exp (((Real.pi * p : ℝ) : ℂ) * I) := by
  have hlog : Complex.log (s : ℂ) = (Real.log |s| : ℂ) + (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [log_re]
    · simp [log_im, arg_ofReal_of_neg hs]
  rw [cpow_def_of_ne_zero (by exact_mod_cast hs.ne), hlog, add_mul, exp_add,
    Real.rpow_def_of_pos (abs_pos.2 hs.ne), ofReal_exp]
  push_cast
  ring_nf

/-- For `s < 0`, `log s = log |s| + iπ`. -/
theorem log_ofReal_of_neg {s : ℝ} (hs : s < 0) :
    Complex.log (s : ℂ) = (Real.log |s| : ℂ) + (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_ofReal_of_neg hs]

/-- Transport of a one-sided limit at `0` of `s ↦ f(τ₀ + s)` to a one-sided limit at `τ₀`. -/
theorem tendsto_nhdsGT_of_shift {f : ℝ → ℝ} {τ₀ : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun s ↦ f (τ₀ + s)) (𝓝[>] 0) l) : Tendsto f (𝓝[>] τ₀) l := by
  have hsh : Tendsto (fun x : ℝ ↦ x - τ₀) (𝓝[>] τ₀) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · have : Continuous fun x : ℝ ↦ x - τ₀ := by fun_prop
      simpa using this.tendsto τ₀
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.2 hx
  refine (h.comp hsh).congr fun x ↦ ?_
  simp

/-- Transport of a one-sided limit at `0` of `s ↦ f(τ₀ + s)` to a one-sided limit at `τ₀`. -/
theorem tendsto_nhdsLT_of_shift {f : ℝ → ℝ} {τ₀ : ℝ} {l : Filter ℝ}
    (h : Tendsto (fun s ↦ f (τ₀ + s)) (𝓝[<] 0) l) : Tendsto f (𝓝[<] τ₀) l := by
  have hsh : Tendsto (fun x : ℝ ↦ x - τ₀) (𝓝[<] τ₀) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · have : Continuous fun x : ℝ ↦ x - τ₀ := by fun_prop
      simpa using this.tendsto τ₀
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_neg.2 hx
  refine (h.comp hsh).congr fun x ↦ ?_
  simp

end PowerIdentityAux

namespace PowerIdentityAux

/-- Integrability of the integrand of `Im G_p`. -/
theorem integrable_im_cauchyG_integrand (hφ : φ ∈ PW p) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Integrable fun t : ℝ ↦ t ^ 2 * z.im * ‖φ t‖ ^ p / ‖(t : ℂ) - z‖ ^ 2 := by
  refine ((integrable_cauchyG_integrand hφ hz).const_mul z).im.congr (ae_of_all _ fun t ↦ ?_)
  simp only [RCLike.im_to_complex]
  exact im_mul_cauchyG_integrand hz t _

/-- `y Im G_p(τ₀ + i) ≤ Im G_p(τ₀ + iy)` for `0 < y ≤ 1`. -/
theorem im_cauchyG_vertical_ge (hφ : φ ∈ PW p) (τ₀ : ℝ) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    y * (cauchyG p φ ((τ₀ : ℂ) + I)).im ≤ (cauchyG p φ ((τ₀ : ℂ) + y * I)).im := by
  have hz1 : (τ₀ : ℂ) + I ∈ upperHalfPlane := by simp [upperHalfPlane]
  have hzy : (τ₀ : ℂ) + y * I ∈ upperHalfPlane := by simpa [upperHalfPlane] using hy
  rw [im_cauchyG hφ hz1, im_cauchyG hφ hzy, ← integral_const_mul]
  refine integral_mono ((integrable_im_cauchyG_integrand hφ hz1).const_mul y)
    (integrable_im_cauchyG_integrand hφ hzy) fun t ↦ ?_
  have h1 : ‖(t : ℂ) - ((τ₀ : ℂ) + I)‖ ^ 2 = (t - τ₀) ^ 2 + 1 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  have h2 : ‖(t : ℂ) - ((τ₀ : ℂ) + y * I)‖ ^ 2 = (t - τ₀) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp
    ring
  simp only [h1, h2, add_im, ofReal_im, I_im, zero_add, mul_im, ofReal_re, I_re, mul_zero,
    mul_one]
  have ha : 0 ≤ t ^ 2 * y * ‖φ t‖ ^ p := by positivity
  have key : t ^ 2 * y * ‖φ t‖ ^ p / ((t - τ₀) ^ 2 + 1) ≤
      t ^ 2 * y * ‖φ t‖ ^ p / ((t - τ₀) ^ 2 + y ^ 2) :=
    div_le_div_of_nonneg_left ha (by positivity) (by nlinarith)
  convert key using 1 <;> ring

/-- `C₃ > 0` as soon as the expansion (3.8) holds (it is `≥ Im G_p(τ₀ + i) / 2`). -/
theorem localConstLarge_pos_of_expansion (hp : 0 < p) (hφ : IsExtremal p φ) {τ₀ : ℝ}
    (h : LocalExpansionLargeStatement p φ τ₀) : 0 < localConstLarge p φ τ₀ := by
  set a := (cauchyG p φ ((τ₀ : ℂ) + I)).im
  have ha : 0 < a := im_cauchyG_pos hp hφ (by simp [upperHalfPlane])
  have hc := tendsto_ofReal_mul_I_nhdsWithin.eventually (h.def (half_pos ha))
  obtain ⟨y, hy, hyI⟩ := (hc.and (Ioo_mem_nhdsGT one_pos)).exists
  have hb : (cauchyG p φ ((τ₀ : ℂ) + y * I)).im - localConstLarge p φ τ₀ * y ≤ a / 2 * y := by
    have h1 : (cauchyG p φ ((τ₀ : ℂ) + y * I)).im - localConstLarge p φ τ₀ * y =
        (cauchyG p φ ((τ₀ : ℂ) + y * I) - (localConstLarge p φ τ₀ : ℂ) * (y * I)).im := by simp
    have h2 : ‖(y : ℂ) * I‖ = y := by
      rw [norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg hyI.1.le]
    rw [h1]
    refine (le_abs_self _).trans ((abs_im_le_norm _).trans ?_)
    have := hy
    rwa [h2] at this
  have hm := im_cauchyG_vertical_ge hφ.1.1 τ₀ hyI.1 hyI.2.le
  nlinarith [hyI.1]

end PowerIdentityAux

/-- Lemma 3.5, first assertion: `θ⁺(τ) = (π/2)(1 - min(1, p))` and
`θ⁻(τ) = (π/2)(1 + min(1, p))` at a real zero `τ`. -/
theorem zeroArgLimit (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (ht : φ τ₀ = 0)
    (hexp : (p < 1 → LocalExpansionSmallStatement p φ τ₀) ∧
      (p = 1 → LocalExpansionOneStatement φ τ₀) ∧ (1 < p → LocalExpansionLargeStatement p φ τ₀))
    (hc : CauchyContinuationStatement p φ) : ZeroArgLimitStatement p φ τ₀ := by
  have _ := hreal
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hτ₀ : τ₀ ≠ 0 := by
    rintro rfl
    simp [hφ.1.2] at ht
  obtain ⟨ρ₀, hρ₀, hiso⟩ := exists_ne_zero_near_simple hdφ ht (hZ.2 _ ht)
  set ρ := min ρ₀ |τ₀|
  have hρ : 0 < ρ := lt_min hρ₀ (abs_pos.2 hτ₀)
  set F : ℝ → ℂ := fun s ↦ boundaryValue (cauchyG p φ) (τ₀ + s)
  have hgood : ∀ s : ℝ, s ≠ 0 → |s| < ρ → τ₀ + s ≠ 0 ∧ φ ((τ₀ + s : ℝ) : ℂ) ≠ 0 := by
    intro s hs0 hs
    refine ⟨fun h ↦ ?_, hiso s hs0 (hs.trans_le (min_le_left _ _))⟩
    have : |s| < |τ₀| := hs.trans_le (min_le_right _ _)
    rw [show s = -τ₀ by linarith, abs_neg] at this
    exact lt_irrefl _ this
  have hFt : ∀ s : ℝ, s ≠ 0 → |s| < ρ →
      Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] ((τ₀ + s : ℝ) : ℂ)) (𝓝 (F s)) ∧
        0 < (F s).im := by
    intro s hs0 hs
    obtain ⟨h1, h2⟩ := hgood s hs0 hs
    obtain ⟨r, hr, g, hg, hgG, hgH, -⟩ := exists_local_cauchyG hc h1 h2
    have hxb := Metric.mem_ball_self (x := ((τ₀ + s : ℝ) : ℂ)) hr
    have hbv : F s = g ((τ₀ + s : ℝ) : ℂ) :=
      boundaryValue_eq_of_eqOn_ball hg.continuousOn hgG hxb
    rw [hbv]
    exact ⟨tendsto_of_eqOn_ball hg.continuousOn hgG hxb, hgH _ hxb⟩
  have hball : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 ∧ |s| < min ρ ε := by
    intro ε hε
    have h0 : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
    refine h0.and (nhdsWithin_le_nhds ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hρ hε)] with s hs
    simpa using hs
  have hFpos : ∀ᶠ s : ℝ in 𝓝[<] 0, 0 ≤ (F s).im := by
    filter_upwards [(hball hρ).filter_mono (nhdsLT_le_nhdsNE 0)] with s hs
    exact (hFt s hs.1 (hs.2.trans_le (min_le_left _ _))).2.le
  suffices h : Tendsto (fun s ↦ arg (F s)) (𝓝[>] 0) (𝓝 (Real.pi / 2 * (1 - min 1 p))) ∧
      Tendsto (fun s ↦ arg (F s)) (𝓝[<] 0) (𝓝 (Real.pi / 2 * (1 + min 1 p))) from
    ⟨tendsto_nhdsGT_of_shift h.1, tendsto_nhdsLT_of_shift h.2⟩
  rcases lt_trichotomy p 1 with hp1 | hp1 | hp1
  · -- `0 < p < 1`
    rw [min_eq_right hp1.le]
    obtain ⟨K, -, hKb⟩ := (hexp.1 hp1).exists_pos
    rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hKb
    obtain ⟨ε, hε, hεb⟩ := hKb
    have hC₁ : 0 < localConstSmall p φ τ₀ := localConstSmall_pos hp hp1 hτ₀ (hZ.2 _ ht)
    set C₁ := localConstSmall p φ τ₀
    set A : ℝ → ℂ := fun s ↦ (C₁ : ℂ) * I ^ (1 - (p : ℂ)) * (s : ℂ) ^ (p : ℂ)
    have hbd : ∀ s : ℝ, s ≠ 0 → |s| < min ρ ε → ‖F s - A s‖ ≤ K * |s| := fun s hs0 hs ↦
      norm_boundary_sub_le (H := cauchyG p φ)
        (A := fun η ↦ (C₁ : ℂ) * I ^ (1 - (p : ℂ)) * η ^ (p : ℂ)) (B := fun η ↦ K * ‖η‖)
        (fun η hη hηε ↦ hεb (by simpa using hηε) hη) (hs.trans_le (min_le_right _ _))
        (hFt s hs0 (hs.trans_le (min_le_left _ _))).1
        ((tendsto_cpow_nhdsWithin hs0 _).const_mul _) (tendsto_const_mul_norm_nhdsWithin K s)
    have hR : Tendsto (fun s ↦ ‖F s - A s‖ / (C₁ * |s| ^ p)) (𝓝[≠] 0) (𝓝 0) := by
      have hlim : Tendsto (fun s : ℝ ↦ K / C₁ * |s| ^ (1 - p)) (𝓝[≠] 0) (𝓝 0) := by
        have h := ((Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (by linarith))).tendsto.comp
          (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)).const_mul (K / C₁)
        simp only [Function.comp_def, Real.zero_rpow (by linarith : (1 - p) ≠ 0),
          mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun s ↦ by positivity) ?_ hlim
      filter_upwards [hball hε] with s hs
      have hspos : 0 < |s| := abs_pos.2 hs.1
      rw [div_le_iff₀ (by positivity)]
      calc ‖F s - A s‖ ≤ K * |s| := hbd s hs.1 hs.2
        _ = K / C₁ * |s| ^ (1 - p) * (C₁ * |s| ^ p) := by
          rw [Real.rpow_sub hspos, Real.rpow_one]
          field_simp
    have hu : I ^ (1 - (p : ℂ)) = exp (((Real.pi / 2 * (1 - p) : ℝ) : ℂ) * I) := by
      rw [← I_cpow_ofReal]
      push_cast
      ring_nf
    constructor
    · have hN : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < C₁ * |s| ^ p := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < |s| := abs_pos.2 (ne_of_gt hs)
        positivity
      have hA : Tendsto (fun s ↦ A s / ((C₁ * |s| ^ p : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 (exp (((Real.pi / 2 * (1 - p) : ℝ) : ℂ) * I))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : (0 : ℝ) < s := hs
        have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs' p
        have h1 : (C₁ : ℂ) ≠ 0 := by exact_mod_cast hC₁.ne'
        have h2 : ((s ^ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
        simp only [A]
        rw [abs_of_pos hs', ← ofReal_cpow hs'.le, ← hu, ofReal_mul]
        field_simp
      have hθ := arg_exp_mul_I_of_mem (θ := Real.pi / 2 * (1 - p))
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₁ * |s| ^ p) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsGT_le_nhdsNE 0)))
        (Or.inl hθ.1)
      rwa [hθ.2] at h
    · have hN : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < C₁ * |s| ^ p := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < |s| := abs_pos.2 (ne_of_lt hs)
        positivity
      have hu' : I ^ (1 - (p : ℂ)) * exp (((Real.pi * p : ℝ) : ℂ) * I) =
          exp (((Real.pi / 2 * (1 + p) : ℝ) : ℂ) * I) := by
        rw [hu, ← exp_add]
        congr 1
        push_cast
        ring
      have hA : Tendsto (fun s ↦ A s / ((C₁ * |s| ^ p : ℝ) : ℂ)) (𝓝[<] 0)
          (𝓝 (exp (((Real.pi / 2 * (1 + p) : ℝ) : ℂ) * I))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s < 0 := hs
        have hsp : 0 < |s| ^ p := Real.rpow_pos_of_pos (abs_pos.2 hs'.ne) p
        have h1 : (C₁ : ℂ) ≠ 0 := by exact_mod_cast hC₁.ne'
        have h2 : ((|s| ^ p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
        simp only [A]
        rw [ofReal_cpow_of_neg hs', ← hu', ofReal_mul]
        field_simp
        push_cast
        ring
      have hθ := arg_exp_mul_I_of_mem (θ := Real.pi / 2 * (1 + p))
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₁ * |s| ^ p) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsLT_le_nhdsNE 0)))
        (Or.inl hθ.1)
      rwa [hθ.2] at h
  · -- `p = 1`
    subst hp1
    rw [min_self]
    have hC₂ : 0 < localConstOne φ τ₀ := localConstOne_pos hτ₀ (hZ.2 _ ht)
    set C₂ := localConstOne φ τ₀
    obtain ⟨K, -, hKb⟩ := (hexp.2.1 rfl).exists_pos
    rw [isBigOWith_iff, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hKb
    obtain ⟨ε, hε, hεb⟩ := hKb
    set A : ℝ → ℂ := fun s ↦ (C₂ : ℂ) * s * (-Complex.log s)
    have hAt : ∀ s : ℝ, s ≠ 0 → Tendsto (fun η : ℂ ↦ (C₂ : ℂ) * η * Complex.log (1 / η))
        (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 (A s)) := by
      intro s hs0
      have h := ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (C₂ : ℂ)).mul
        (tendsto_log_nhdsWithin hs0).neg
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      rw [one_div, log_inv _ (arg_mem_of_mem hη).2.ne]
      rfl
    have hbd : ∀ s : ℝ, s ≠ 0 → |s| < min ρ ε → ‖F s - A s‖ ≤ K * |s| := fun s hs0 hs ↦
      norm_boundary_sub_le (H := cauchyG 1 φ)
        (A := fun η ↦ (C₂ : ℂ) * η * Complex.log (1 / η)) (B := fun η ↦ K * ‖η‖)
        (fun η hη hηε ↦ hεb (by simpa using hηε) hη) (hs.trans_le (min_le_right _ _))
        (hFt s hs0 (hs.trans_le (min_le_left _ _))).1 (hAt s hs0)
        (tendsto_const_mul_norm_nhdsWithin K s)
    have hlog : Tendsto (fun s : ℝ ↦ Real.log |s|) (𝓝[≠] 0) atBot := by
      simpa [Real.log_abs] using Real.tendsto_log_nhdsNE_zero
    have hevN : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (s ≠ 0 ∧ |s| < min ρ ε) ∧ Real.log |s| < 0 :=
      (hball hε).and (hlog.eventually (eventually_lt_atBot 0))
    have hR : Tendsto (fun s ↦ ‖F s - A s‖ / (C₂ * |s| * (-Real.log |s|))) (𝓝[≠] 0)
        (𝓝 0) := by
      have hlim : Tendsto (fun s : ℝ ↦ K / C₂ * (-(Real.log |s|)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
        have h := ((hlog.inv_tendsto_atBot).neg).const_mul (K / C₂)
        rw [neg_zero, mul_zero] at h
        exact h
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards [hevN] with s hs
        have := abs_pos.2 hs.1.1
        have : 0 < -Real.log |s| := by linarith [hs.2]
        positivity
      · filter_upwards [hevN] with s hs
        have hspos := abs_pos.2 hs.1.1
        have hl' : 0 < -Real.log |s| := by linarith [hs.2]
        have hl0 : Real.log |s| ≠ 0 := hs.2.ne
        rw [div_le_iff₀ (by positivity)]
        calc ‖F s - A s‖ ≤ K * |s| := hbd s hs.1.1 hs.1.2
          _ = K / C₂ * (-(Real.log |s|)⁻¹) * (C₂ * |s| * (-Real.log |s|)) := by
            field_simp
    constructor
    · have hN : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < C₂ * |s| * (-Real.log |s|) := by
        filter_upwards [hevN.filter_mono (nhdsGT_le_nhdsNE 0)] with s hs
        have := abs_pos.2 hs.1.1
        have : 0 < -Real.log |s| := by linarith [hs.2]
        positivity
      have hA : Tendsto (fun s ↦ A s / ((C₂ * |s| * (-Real.log |s|) : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hevN.filter_mono (nhdsGT_le_nhdsNE 0)] with s hs hs'
        have hs0 : (0 : ℝ) < s := hs
        have hl := hs'.2
        rw [abs_of_pos hs0] at hl ⊢
        have hpos : 0 < C₂ * s * -Real.log s := by
          have : 0 < -Real.log s := by linarith
          positivity
        have h1 : ((C₂ * s * -Real.log s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        simp only [A]
        rw [← ofReal_log hs0.le, eq_div_iff h1]
        push_cast
        ring
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₂ * |s| * (-Real.log |s|)) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsGT_le_nhdsNE 0)))
        (Or.inl one_mem_slitPlane)
      rw [arg_one] at h
      convert h using 2
      ring
    · have hN : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < C₂ * |s| * (-Real.log |s|) := by
        filter_upwards [hevN.filter_mono (nhdsLT_le_nhdsNE 0)] with s hs
        have := abs_pos.2 hs.1.1
        have : 0 < -Real.log |s| := by linarith [hs.2]
        positivity
      have hA : Tendsto (fun s ↦ A s / ((C₂ * |s| * (-Real.log |s|) : ℝ) : ℂ)) (𝓝[<] 0)
          (𝓝 (-1)) := by
        have hinv : Tendsto (fun s : ℝ ↦ (Real.log |s|)⁻¹) (𝓝[<] 0) (𝓝 0) :=
          (hlog.inv_tendsto_atBot).mono_left (nhdsLT_le_nhdsNE 0)
        have h : Tendsto (fun s : ℝ ↦ -1 - (Real.pi : ℂ) * I * (((Real.log |s|)⁻¹ : ℝ) : ℂ))
            (𝓝[<] 0) (𝓝 (-1 - (Real.pi : ℂ) * I * ((0 : ℝ) : ℂ))) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul
            ((continuous_ofReal.tendsto 0).comp hinv))
        simp only [ofReal_zero, mul_zero, sub_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hevN.filter_mono (nhdsLT_le_nhdsNE 0)] with s hs hs'
        have hs0 : s < 0 := hs
        have hl : Real.log |s| ≠ 0 := hs'.2.ne
        have hsa : |s| ≠ 0 := abs_ne_zero.2 hs0.ne
        have hsabs : (s : ℂ) = -((|s| : ℝ) : ℂ) := by
          rw [abs_of_neg hs0]
          push_cast
          ring
        have h1 : (C₂ : ℂ) ≠ 0 := by exact_mod_cast hC₂.ne'
        have h2 : ((|s| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa
        have h3 : ((Real.log |s| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
        simp only [A]
        rw [log_ofReal_of_neg hs0, hsabs]
        push_cast
        field_simp
        ring
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₂ * |s| * (-Real.log |s|)) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsLT_le_nhdsNE 0)))
        (Or.inr ⟨by simp, by simp, hFpos⟩)
      rw [arg_neg_one] at h
      convert h using 2
      ring
  · -- `p > 1`
    rw [min_eq_left hp1.le]
    have hC₃ := localConstLarge_pos_of_expansion hp hφ (hexp.2.2 hp1)
    set C₃ := localConstLarge p φ τ₀
    set A : ℝ → ℂ := fun s ↦ (C₃ : ℂ) * s
    have hR : Tendsto (fun s ↦ ‖F s - A s‖ / (C₃ * |s|)) (𝓝[≠] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hc := (hexp.2.2 hp1).def (show 0 < δ * C₃ / 2 by positivity)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc
      obtain ⟨ε, hε, hεb⟩ := hc
      filter_upwards [hball hε] with s hs
      have hspos : 0 < |s| := abs_pos.2 hs.1
      have hb : ‖F s - A s‖ ≤ δ * C₃ / 2 * |s| :=
        norm_boundary_sub_le (H := cauchyG p φ) (A := fun η ↦ (C₃ : ℂ) * η)
          (B := fun η ↦ δ * C₃ / 2 * ‖η‖)
          (fun η hη hηε ↦ hεb (by simpa using hηε) hη) (hs.2.trans_le (min_le_right _ _))
          (hFt s hs.1 (hs.2.trans_le (min_le_left _ _))).1
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul _)
          (tendsto_const_mul_norm_nhdsWithin _ s)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      calc ‖F s - A s‖ / (C₃ * |s|) ≤ (δ * C₃ / 2 * |s|) / (C₃ * |s|) := by gcongr
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    constructor
    · have hN : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < C₃ * |s| := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < |s| := abs_pos.2 (ne_of_gt hs)
        positivity
      have hA : Tendsto (fun s ↦ A s / ((C₃ * |s| : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : (0 : ℝ) < s := hs
        have h1 : ((C₃ * |s| : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos hC₃ (abs_pos.2 hs0.ne')).ne'
        simp only [A]
        rw [eq_div_iff h1, abs_of_pos hs0]
        push_cast
        ring
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₃ * |s|) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsGT_le_nhdsNE 0)))
        (Or.inl one_mem_slitPlane)
      rw [arg_one] at h
      convert h using 2
      ring
    · have hN : ∀ᶠ s in 𝓝[<] (0 : ℝ), 0 < C₃ * |s| := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have : 0 < |s| := abs_pos.2 (ne_of_lt hs)
        positivity
      have hA : Tendsto (fun s ↦ A s / ((C₃ * |s| : ℝ) : ℂ)) (𝓝[<] 0) (𝓝 (-1)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : s < 0 := hs
        have h1 : ((C₃ * |s| : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos hC₃ (abs_pos.2 hs0.ne)).ne'
        simp only [A]
        rw [eq_div_iff h1, abs_of_neg hs0]
        push_cast
        ring
      have h := tendsto_arg_of_tendsto_div (N := fun s ↦ C₃ * |s|) hN
        (tendsto_div_of_sub (F := F) (A := A) hN hA (hR.mono_left (nhdsLT_le_nhdsNE 0)))
        (Or.inr ⟨by simp, by simp, hFpos⟩)
      rw [arg_neg_one] at h
      convert h using 2
      ring

end PWExtremals
