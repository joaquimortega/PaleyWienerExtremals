/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Proofs.KeyInequalityGeometry
public import PWExtremals.Proofs.PhaseQuadrant
public import PWExtremals.Proofs.ConformalImage

/-!
# The harmonic function `J` of Lemma 5.3 (§5.3)

Analytic part of the proof of Lemma 5.3 (`KeyInequalityStatement`, tex lines 836–921), up to
the positivity of `J = Q ∘ R_n - Q` on `Ω_n`, where `Q = π⁻¹ arg Ψ_p⁻¹`.

* `invMap p W = Ψ_p⁻¹` on `Δ_p`; `tendsto_comp_invMap` turns the sequence forms of
  `ArgBoundaryValues` and `HasBoundaryCorrespondence` into limits along `𝓝[Δ_p] w`.
* `reflDiff p n A B w = π⁻¹ (-conj (log A(R_n w)) - log B(w))` is holomorphic in `w`, and
  `reflJ p n W = Im (reflDiff p n Ψ_p⁻¹ Ψ_p⁻¹) = Q ∘ R_n - Q`. The same expression with local
  holomorphic extensions `A`, `B` of `Ψ_p⁻¹` across the boundary arc is used for Hopf's lemma.
* `reflJ_nonneg`: `J ≥ 0` on `Ω_n`, from `ExtendedMinimumPrincipleInput` with an empty
  exceptional set (`liminf_reflJ`, by the three cases of `frontier_reflectionDomain_cases`).
* `reflJ_pos`: `J > 0` on all of `Ω_n`. If `J` vanished at a point, `reflDiff` would be a real
  constant `c` near it (open mapping theorem), so `R_n Ψ_p(z) = Ψ_p(e^{-πc}/conj z)` on an open
  subset of `ℍ`, hence on `ℍ` (identity theorem). Then `Δ_p` would be invariant under `R_n`
  with `Q ∘ R_n = Q`, against the boundary values `1` and `0` of `Q` at a point of an upper
  pocket and at its reflection (`false_of_reflect_symmetry`). No connectedness of `Ω_n` is
  needed.
* `exists_local_inverse`: `Ψ_p⁻¹` extends holomorphically across the open boundary arcs, with
  value `x` and derivative `G_p(x + i0)/𝓜_p` at the arc point over `x`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace KeyInequalityAux

open PhaseQuadrantAux

/-! ### The inverse map -/

/-- The inverse `Ψ_p⁻¹ : Δ_p → ℍ` of the conformal map `Ψ_p` (junk outside `Δ_p`). -/
def invMap (p : ℝ) (W : ℂ → ℂ) : ℂ → ℂ :=
  Function.invFunOn (shiftedMap p W) upperHalfPlane

variable {p : ℝ} {φ W : ℂ → ℂ}

/-- `Ψ_p⁻¹` maps `Δ_p` into `ℍ`. -/
theorem invMap_mem (hconf : ConformalImage p W) {w : ℂ} (hw : w ∈ imageDomain p) :
    invMap p W w ∈ upperHalfPlane :=
  Function.invFunOn_mem (exists_preimage hconf hw)

/-- `Ψ_p (Ψ_p⁻¹ w) = w` on `Δ_p`. -/
theorem shiftedMap_invMap (hconf : ConformalImage p W) {w : ℂ} (hw : w ∈ imageDomain p) :
    shiftedMap p W (invMap p W w) = w :=
  Function.invFunOn_eq (exists_preimage hconf hw)

/-- `Ψ_p` maps `ℍ` into `Δ_p`. -/
theorem shiftedMap_mem (hconf : ConformalImage p W) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    shiftedMap p W z ∈ imageDomain p := by
  rw [← hconf.2]
  exact mem_image_of_mem _ hz

/-- `Ψ_p⁻¹ (Ψ_p z) = z` on `ℍ`. -/
theorem invMap_shiftedMap (hconf : ConformalImage p W) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    invMap p W (shiftedMap p W z) = z :=
  hconf.1.leftInvOn_invFunOn hz

/-- Points of `ℍ` lie in the slit plane. -/
theorem mem_slitPlane_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    z ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hz))

/-- `0 < arg z < π` on `ℍ`. -/
theorem arg_mem_Ioo {z : ℂ} (hz : z ∈ upperHalfPlane) : 0 < arg z ∧ arg z < Real.pi := by
  have him : 0 < z.im := hz
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h ↦ ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  exact him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2

/-- From sequences to filters: a limit of `f(z_k)` along every sequence `z_k ∈ ℍ` with
`Ψ_p(z_k) → w` gives the limit of `f ∘ Ψ_p⁻¹` at `w` within `Δ_p`. -/
theorem tendsto_comp_invMap {α : Type*} [TopologicalSpace α] (hconf : ConformalImage p W)
    {f : ℂ → α} {w : ℂ} {a : α}
    (h : ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
      Tendsto (fun k ↦ shiftedMap p W (z k)) atTop (𝓝 w) →
        Tendsto (fun k ↦ f (z k)) atTop (𝓝 a)) :
    Tendsto (fun v ↦ f (invMap p W v)) (𝓝[imageDomain p] w) (𝓝 a) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  obtain ⟨hlim, hmem⟩ := tendsto_nhdsWithin_iff.1 hu
  classical
  set z : ℕ → ℂ := fun k ↦ if u k ∈ imageDomain p then invMap p W (u k) else I with hz
  have hzH : ∀ k, z k ∈ upperHalfPlane := by
    intro k
    simp only [hz]
    split_ifs with hk
    · exact invMap_mem hconf hk
    · change 0 < I.im
      simp
  have hΨz : Tendsto (fun k ↦ shiftedMap p W (z k)) atTop (𝓝 w) := by
    refine hlim.congr' ?_
    filter_upwards [hmem] with k hk
    simp only [hz, hk, ↓reduceIte]
    exact (shiftedMap_invMap hconf hk).symm
  refine (h z hzH hΨz).congr' ?_
  filter_upwards [hmem] with k hk
  simp only [hz, hk, ↓reduceIte, Function.comp_apply]

/-- `arg Ψ_p⁻¹ → 0` at the frontier points of `Δ_p` below the real axis (`Q = 0` there). -/
theorem tendsto_arg_invMap_zero (hconf : ConformalImage p W) (hArg : ArgBoundaryValues p W)
    {w : ℂ} (hw : w ∈ frontier (imageDomain p)) (him : w.im < 0) :
    Tendsto (fun v ↦ arg (invMap p W v)) (𝓝[imageDomain p] w) (𝓝 0) :=
  tendsto_comp_invMap hconf fun z hz hlim ↦ (hArg w hw z hz hlim).1 him

/-- `arg Ψ_p⁻¹ → π` at the frontier points of `Δ_p` above the line `v = π` (`Q = 1` there). -/
theorem tendsto_arg_invMap_pi (hconf : ConformalImage p W) (hArg : ArgBoundaryValues p W)
    {w : ℂ} (hw : w ∈ frontier (imageDomain p)) (him : Real.pi < w.im) :
    Tendsto (fun v ↦ arg (invMap p W v)) (𝓝[imageDomain p] w) (𝓝 Real.pi) :=
  tendsto_comp_invMap hconf fun z hz hlim ↦ (hArg w hw z hz hlim).2 him

/-- Boundary correspondence in filter form: if `Ψ_p(x + iy) → w` as `y → 0⁺`, then
`Ψ_p⁻¹(v) → x` as `v → w` in `Δ_p`. -/
theorem tendsto_invMap_of_vertical (hconf : ConformalImage p W)
    (hBC : HasBoundaryCorrespondence (shiftedMap p W)) {x : ℝ} {w : ℂ}
    (hv : Tendsto (fun y : ℝ ↦ shiftedMap p W (x + y * I)) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (invMap p W) (𝓝[imageDomain p] w) (𝓝 (x : ℂ)) :=
  tendsto_comp_invMap (f := id) hconf fun z hz hlim ↦ hBC x w hv z hz hlim

/-! ### The reflected difference of logarithms -/

/-- `π⁻¹ (-conj (log A(R_n w)) - log B(w))`, holomorphic in `w` when `A` and `B` are. For
`A = B = Ψ_p⁻¹` its imaginary part is `J = Q ∘ R_n - Q` with `Q = π⁻¹ arg Ψ_p⁻¹`. -/
def reflDiff (p : ℝ) (n : ℕ) (A B : ℂ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    (-(starRingEnd ℂ) (Complex.log (A (reflectChi p n w))) - Complex.log (B w))

/-- The imaginary part of `reflDiff` is `π⁻¹ (arg A(R_n w) - arg B(w))`. -/
theorem reflDiff_im (p : ℝ) (n : ℕ) (A B : ℂ → ℂ) (w : ℂ) :
    (reflDiff p n A B w).im = (arg (A (reflectChi p n w)) - arg (B w)) / Real.pi := by
  rw [reflDiff, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  simp only [sub_im, neg_im, conj_im, Complex.log_im, neg_neg]
  ring

/-- The derivative of `reflDiff`. -/
theorem hasDerivAt_reflDiff {n : ℕ} {A B : ℂ → ℂ} {a b w : ℂ}
    (hA : HasDerivAt A a (reflectChi p n w)) (hAs : A (reflectChi p n w) ∈ slitPlane)
    (hB : HasDerivAt B b w) (hBs : B w ∈ slitPlane) :
    HasDerivAt (reflDiff p n A B)
      ((Real.pi : ℂ)⁻¹ * (-(starRingEnd ℂ) (a / A (reflectChi p n w)) - b / B w)) w := by
  set c : ℂ := ((2 * chi p n : ℝ) : ℂ) * I
  have h1 : HasDerivAt (fun u : ℂ ↦ Complex.log (A (u + c))) (a / A (reflectChi p n w))
      ((starRingEnd ℂ) w) :=
    (HasDerivAt.comp_add_const ((starRingEnd ℂ) w) c hA).clog hAs
  have h2 := h1.conj_conj
  rw [Complex.conj_conj] at h2
  exact ((h2.neg).sub (hB.clog hBs)).const_mul _

/-- The harmonic function `J = Q ∘ R_n - Q` of §5.3, with `Q = π⁻¹ arg Ψ_p⁻¹` (tex line
850; the source's `Q = π⁻¹ Im Ψ_p⁻¹` is corrected). -/
def reflJ (p : ℝ) (n : ℕ) (W : ℂ → ℂ) (w : ℂ) : ℝ :=
  (reflDiff p n (invMap p W) (invMap p W) w).im

/-- `reflDiff` for `Ψ_p⁻¹` is differentiable at the points `w ∈ Δ_p` with `R_n w ∈ Δ_p`. -/
theorem differentiableAt_reflDiff_invMap (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W) (n : ℕ) {w : ℂ}
    (hw : w ∈ imageDomain p) (hRw : reflectChi p n w ∈ imageDomain p) :
    DifferentiableAt ℂ (reflDiff p n (invMap p W) (invMap p W)) w :=
  (hasDerivAt_reflDiff (hasDerivAt_invFunOn hp hφ hW hconf hRw)
    (mem_slitPlane_of_mem_upperHalfPlane (invMap_mem hconf hRw))
    (hasDerivAt_invFunOn hp hφ hW hconf hw)
    (mem_slitPlane_of_mem_upperHalfPlane (invMap_mem hconf hw))).differentiableAt

/-- `reflDiff` for `Ψ_p⁻¹` is holomorphic on `Ω_n`. -/
theorem differentiableOn_reflDiff_invMap (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W) (n : ℕ) :
    DifferentiableOn ℂ (reflDiff p n (invMap p W) (invMap p W)) (reflectionDomain p n) :=
  fun _ hw ↦ (differentiableAt_reflDiff_invMap hp hφ hW hconf n hw.1 hw.2.1).differentiableWithinAt

/-- `J` is harmonic on `Ω_n`. -/
theorem harmonicOnNhd_reflJ (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W) (n : ℕ) :
    InnerProductSpace.HarmonicOnNhd (reflJ p n W) (reflectionDomain p n) := fun _ hw ↦
  ((differentiableOn_reflDiff_invMap hp hφ hW hconf n).analyticAt
    ((isOpen_reflectionDomain hp n).mem_nhds hw)).harmonicAt_im

/-- `|J| ≤ 1` on `Ω_n`, since `0 < Q < 1` on `Δ_p`. -/
theorem abs_reflJ_le_one (hconf : ConformalImage p W) (n : ℕ) {w : ℂ}
    (hw : w ∈ reflectionDomain p n) : |reflJ p n W w| ≤ 1 := by
  obtain ⟨h1, h2⟩ := arg_mem_Ioo (invMap_mem hconf hw.1)
  obtain ⟨h3, h4⟩ := arg_mem_Ioo (invMap_mem hconf hw.2.1)
  have hπ := Real.pi_pos
  rw [reflJ, reflDiff_im, abs_le]
  constructor
  · rw [le_div_iff₀ hπ]
    linarith
  · rw [div_le_iff₀ hπ]
    linarith

/-- The boundary behaviour of `J` on `∂Ω_n`: `liminf J ≥ 0` at every frontier point, with no
exceptional points (corrected form of tex lines 917–918). -/
theorem liminf_reflJ (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hconf : ConformalImage p W) (hArg : ArgBoundaryValues p W) (n : ℕ) {w : ℂ}
    (hw : w ∈ frontier (reflectionDomain p n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ reflectionDomain p n, ‖z - w‖ < δ → -ε ≤ reflJ p n W z := by
  have hπ := Real.pi_pos
  have hπε : 0 < Real.pi * ε := mul_pos hπ hε
  rcases frontier_reflectionDomain_cases hp hw with ⟨hfr, him⟩ | ⟨-, hfr, him⟩ | ⟨hwD, hfix⟩
  · -- `w ∈ ∂Δ_p` below the real axis: `Q → 0` at `w`
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (tendsto_arg_invMap_zero hconf hArg hfr him) (Real.pi * ε) hπε
    refine ⟨δ, hδ, fun z hz hzw ↦ ?_⟩
    have h1 := h hz.1 (by rwa [dist_eq_norm])
    rw [Real.dist_eq, sub_zero] at h1
    have h2 := (arg_mem_Ioo (invMap_mem hconf hz.2.1)).1
    rw [reflJ, reflDiff_im, le_div_iff₀ hπ]
    linarith [(abs_lt.1 h1).2]
  · -- `R_n w ∈ ∂Δ_p` on an upper pocket: `Q ∘ R_n → 1` at `w`
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1
      (tendsto_arg_invMap_pi hconf hArg hfr him) (Real.pi * ε) hπε
    refine ⟨δ, hδ, fun z hz hzw ↦ ?_⟩
    have h1 := h hz.2.1 (by rwa [dist_eq_norm, norm_reflectChi_sub])
    rw [Real.dist_eq] at h1
    have h2 := (arg_mem_Ioo (invMap_mem hconf hz.1)).2
    rw [reflJ, reflDiff_im, le_div_iff₀ hπ]
    linarith [(abs_lt.1 h1).1]
  · -- `w ∈ Δ_p` on the line `v = χ_n`: `J` is continuous at `w` and `J(w) = 0`
    have hRD : reflectChi p n w ∈ imageDomain p := by rwa [hfix]
    have hc : ContinuousAt (reflJ p n W) w :=
      Complex.continuous_im.continuousAt.comp
        (differentiableAt_reflDiff_invMap hp hφ hW hconf n hwD hRD).continuousAt
    have h0 : reflJ p n W w = 0 := by
      rw [reflJ, reflDiff_im, hfix, sub_self, zero_div]
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc ε hε
    refine ⟨δ, hδ, fun z _ hzw ↦ ?_⟩
    have h1 := h (by rwa [dist_eq_norm])
    rw [Real.dist_eq, h0, sub_zero] at h1
    exact (abs_lt.1 h1).1.le

/-- `J ≥ 0` on `Ω_n`, by the extended minimum principle for bounded harmonic functions. -/
theorem reflJ_nonneg (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hconf : ConformalImage p W) (hArg : ArgBoundaryValues p W)
    (hEMP : ExtendedMinimumPrincipleInput) (n : ℕ) :
    ∀ z ∈ reflectionDomain p n, 0 ≤ reflJ p n W z :=
  hEMP (reflJ p n W) (reflectionDomain p n) ∅ (isOpen_reflectionDomain hp n)
    (interior_compl_reflectionDomain_nonempty p n) (harmonicOnNhd_reflJ hp hφ hW hconf n)
    ⟨1, fun _ hw ↦ abs_reflJ_le_one hconf n hw⟩
    fun _ hw _ _ hε ↦ liminf_reflJ hp hφ hW hconf hArg n hw hε

/-! ### Strict positivity of `J` -/

/-- The inversion `z ↦ ρ / conj z` is the positive multiple `(ρ/|z|²) z` of `z`. -/
theorem div_conj_eq {ρ : ℝ} (z : ℂ) :
    (ρ : ℂ) / (starRingEnd ℂ) z = ((ρ * (Complex.normSq z)⁻¹ : ℝ) : ℂ) * z := by
  rw [div_eq_mul_inv, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj]
  push_cast
  ring

/-- The inversion `z ↦ ρ / conj z` preserves `ℍ`. -/
theorem div_conj_mem {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (ρ : ℂ) / (starRingEnd ℂ) z ∈ upperHalfPlane := by
  have him : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at him
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  change 0 < ((ρ : ℂ) / (starRingEnd ℂ) z).im
  rw [div_conj_eq, Complex.im_ofReal_mul]
  positivity

/-- The inversion `z ↦ ρ / conj z` preserves the argument. -/
theorem arg_div_conj {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ 0) :
    arg ((ρ : ℂ) / (starRingEnd ℂ) z) = arg z := by
  have hN : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  rw [div_conj_eq]
  exact Complex.arg_real_mul z (by positivity)

/-- If `reflDiff p n A B w` is a real number `r`, then `A(R_n w) = e^{-πr} / conj B(w)`. -/
theorem eq_div_conj_of_reflDiff_eq {n : ℕ} {A B : ℂ → ℂ} {w : ℂ} {r : ℝ}
    (hA : A (reflectChi p n w) ≠ 0) (hB : B w ≠ 0) (h : reflDiff p n A B w = (r : ℂ)) :
    A (reflectChi p n w) = (Real.exp (-(Real.pi * r)) : ℂ) / (starRingEnd ℂ) (B w) := by
  set la := Complex.log (A (reflectChi p n w)) with hla
  set lb := Complex.log (B w) with hlb
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (starRingEnd ℂ) la = -lb - Real.pi * r := by
    rw [reflDiff, ← hla, ← hlb] at h
    have h' := congrArg (fun t ↦ (Real.pi : ℂ) * t) h
    simp only [mul_inv_cancel_left₀ hπ] at h'
    linear_combination -h'
  have h2 : la = -(starRingEnd ℂ) lb - Real.pi * r := by
    have := congrArg (starRingEnd ℂ) h1
    simpa using this
  have h3 : A (reflectChi p n w) = Complex.exp la := (Complex.exp_log hA).symm
  have h4 : (starRingEnd ℂ) (B w) = Complex.exp ((starRingEnd ℂ) lb) := by
    rw [Complex.exp_conj, hlb, Complex.exp_log hB]
  rw [h3, h2, h4, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

/-- `Δ_p` is not symmetric under `R_n` in the sense `R_n Ψ_p(z) = Ψ_p(ρ / conj z)`: otherwise
`Q ∘ R_n = Q` on `Δ_p`, while `Q → 1` at the tip `3πi/2` of `S_0^-` and `Q → 0` at its
reflection, a frontier point of `Δ_p` below the real axis. -/
theorem false_of_reflect_symmetry (hp : 0 < p) (hconf : ConformalImage p W)
    (hArg : ArgBoundaryValues p W) {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsym : ∀ z ∈ upperHalfPlane,
      reflectChi p n (shiftedMap p W z) = shiftedMap p W ((ρ : ℂ) / (starRingEnd ℂ) z)) :
    False := by
  have hπ := Real.pi_pos
  set w₁ : ℂ := reflectHalf (arcPoint p (0 : ℕ) (Real.pi / 2)) with hw₁
  have hfr : w₁ ∈ frontier (imageDomain p) := by
    refine reflectHalf_arcPoint_mem_frontier hp ?_
    have : 0 < min 1 p := lt_min one_pos hp
    simp only [arcRange, ↓reduceIte, mem_Ioo]
    exact ⟨by positivity, by nlinarith⟩
  have him : Real.pi < w₁.im := by
    simp only [hw₁, reflectHalf_im, arcPoint_im]
    simp only [Nat.cast_zero, Int.cast_zero, mul_zero]
    linarith
  have hopen := (isOpen_imageDomain hp).frontier_eq
  have hw₁not : w₁ ∉ imageDomain p := by
    rw [hopen] at hfr
    exact hfr.2
  -- `R_n` maps `Δ_p` into itself and preserves `arg Ψ_p⁻¹`
  have hmaps : ∀ w ∈ imageDomain p, reflectChi p n w ∈ imageDomain p ∧
      arg (invMap p W (reflectChi p n w)) = arg (invMap p W w) := by
    intro w hw
    have hz := invMap_mem hconf hw
    have hz0 : invMap p W w ≠ 0 := fun h ↦ by
      have : 0 < (invMap p W w).im := hz
      simp [h] at this
    have e : reflectChi p n w = shiftedMap p W ((ρ : ℂ) / (starRingEnd ℂ) (invMap p W w)) := by
      rw [← hsym _ hz, shiftedMap_invMap hconf hw]
    rw [e]
    exact ⟨shiftedMap_mem hconf (div_conj_mem hρ hz),
      by rw [invMap_shiftedMap hconf (div_conj_mem hρ hz), arg_div_conj hρ hz0]⟩
  have hRcl : reflectChi p n w₁ ∈ closure (imageDomain p) :=
    map_mem_closure (continuous_reflectChi p n) (frontier_subset_closure hfr)
      fun w hw ↦ (hmaps w hw).1
  have hRnot : reflectChi p n w₁ ∉ imageDomain p := fun h ↦ by
    have := (hmaps _ h).1
    rw [reflectChi_reflectChi] at this
    exact hw₁not this
  have hRfr : reflectChi p n w₁ ∈ frontier (imageDomain p) := by
    rw [hopen]
    exact ⟨hRcl, hRnot⟩
  have hRim : (reflectChi p n w₁).im < 0 := by
    rw [reflectChi_im]
    linarith [chi_neg hp.le n]
  have T1 := tendsto_arg_invMap_pi hconf hArg hfr him
  have T0 := tendsto_arg_invMap_zero hconf hArg hRfr hRim
  have hRt : Tendsto (reflectChi p n) (𝓝[imageDomain p] w₁)
      (𝓝[imageDomain p] (reflectChi p n w₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_reflectChi p n).tendsto w₁).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun w hw ↦ (hmaps w hw).1⟩
  have T0' : Tendsto (fun v ↦ arg (invMap p W v)) (𝓝[imageDomain p] w₁) (𝓝 0) :=
    (T0.comp hRt).congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hmaps w hw).2)
  have : (𝓝[imageDomain p] w₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hfr)
  exact Real.pi_ne_zero (tendsto_nhds_unique T1 T0')

/-- `J > 0` on `Ω_n` (tex line 920, without any connectedness of `Ω_n`): a zero of `J ≥ 0`
makes `reflDiff` constant near it, by the open mapping theorem, and then the identity
theorem on `ℍ` gives the symmetry excluded by `false_of_reflect_symmetry`. -/
theorem reflJ_pos (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hconf : ConformalImage p W) (hArg : ArgBoundaryValues p W) (n : ℕ)
    (hnn : ∀ z ∈ reflectionDomain p n, 0 ≤ reflJ p n W z) :
    ∀ z ∈ reflectionDomain p n, 0 < reflJ p n W z := by
  intro z₀ hz₀
  refine lt_of_le_of_ne (hnn z₀ hz₀) fun h0 ↦ ?_
  set Ψ := shiftedMap p W
  set F := reflDiff p n (invMap p W) (invMap p W)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_reflectionDomain hp n) z₀ hz₀
  have hFan : AnalyticOnNhd ℂ F (Metric.ball z₀ ε) :=
    ((differentiableOn_reflDiff_invMap hp hφ hW hconf n).mono hball).analyticOnNhd
      Metric.isOpen_ball
  have hz₀b : z₀ ∈ Metric.ball z₀ ε := Metric.mem_ball_self hε
  rcases hFan.is_constant_or_isOpen (convex_ball z₀ ε).isPreconnected with ⟨c, hc⟩ | hopen
  · -- `F` is constant on the ball, with a real value
    have hcim : c.im = 0 := by
      rw [← hc z₀ hz₀b]
      exact h0.symm
    have hcr : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hcim])
    set ρ : ℝ := Real.exp (-(Real.pi * c.re))
    have hρ0 : 0 < ρ := Real.exp_pos _
    set c' : ℂ := ((2 * chi p n : ℝ) : ℂ) * I with hc'
    -- the symmetry on the open set `Ψ⁻¹(ball)`
    have hloc : ∀ z ∈ upperHalfPlane, Ψ z ∈ Metric.ball z₀ ε →
        reflectChi p n (Ψ z) = Ψ ((ρ : ℂ) / (starRingEnd ℂ) z) := by
      intro z hz hzb
      have hΩ := hball hzb
      have hinv : invMap p W (Ψ z) = z := invMap_shiftedMap hconf hz
      have hA := invMap_mem hconf hΩ.2.1
      have hA0 : invMap p W (reflectChi p n (Ψ z)) ≠ 0 := fun h ↦ by
        have : 0 < (invMap p W (reflectChi p n (Ψ z))).im := hA
        simp [h] at this
      have hz0 : z ≠ 0 := fun h ↦ by
        have : 0 < z.im := hz
        simp [h] at this
      have hFz : F (Ψ z) = (c.re : ℂ) := by rw [hc _ hzb, ← hcr]
      have := eq_div_conj_of_reflDiff_eq (p := p) (n := n) hA0 (by rwa [hinv]) hFz
      rw [hinv] at this
      rw [← this]
      exact (shiftedMap_invMap hconf hΩ.2.1).symm
    -- the identity theorem on `ℍ`
    set f : ℂ → ℂ := fun u ↦ Ψ ((ρ : ℂ) / u) with hf
    have hAd : DifferentiableOn ℂ (⇑(starRingEnd ℂ) ∘ f ∘ ⇑(starRingEnd ℂ)) upperHalfPlane := by
      intro z hz
      have hz0 : (starRingEnd ℂ) z ≠ 0 := fun h ↦ by
        have : 0 < z.im := hz
        rw [map_eq_zero] at h
        simp [h] at this
      have h1 : DifferentiableAt ℂ f ((starRingEnd ℂ) z) :=
        (hasDerivAt_shiftedMap hW (div_conj_mem hρ0 hz)).differentiableAt.comp _
          ((differentiableAt_const _).div differentiableAt_id hz0)
      have h2 := h1.conj_conj
      rw [Complex.conj_conj] at h2
      exact h2.differentiableWithinAt
    have hBd : DifferentiableOn ℂ (fun z ↦ Ψ z - c') upperHalfPlane :=
      hW.differentiableOn_shiftedMap.sub_const c'
    set z₁ := invMap p W z₀
    have hz₁H : z₁ ∈ upperHalfPlane := invMap_mem hconf hz₀.1
    have hΨz₁ : Ψ z₁ = z₀ := shiftedMap_invMap hconf hz₀.1
    have hnhds : ∀ᶠ z in 𝓝 z₁, z ∈ upperHalfPlane ∧ Ψ z ∈ Metric.ball z₀ ε := by
      refine Filter.Eventually.and (isOpen_upperHalfPlane.eventually_mem hz₁H) ?_
      refine (hasDerivAt_shiftedMap hW hz₁H).continuousAt.preimage_mem_nhds ?_
      rw [show shiftedMap p W z₁ = z₀ from hΨz₁]
      exact Metric.ball_mem_nhds z₀ hε
    have hconjc : (starRingEnd ℂ) c' = -c' := by
      rw [hc', map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have heq : (⇑(starRingEnd ℂ) ∘ f ∘ ⇑(starRingEnd ℂ)) =ᶠ[𝓝 z₁] fun z ↦ Ψ z - c' := by
      filter_upwards [hnhds] with z hz
      have := hloc z hz.1 hz.2
      simp only [Function.comp_apply, hf]
      rw [← this, reflectChi, ← hc', map_add, Complex.conj_conj, hconjc]
      ring
    have hEq := (hAd.analyticOnNhd isOpen_upperHalfPlane).eqOn_of_preconnected_of_eventuallyEq
      (hBd.analyticOnNhd isOpen_upperHalfPlane) isPreconnected_upperHalfPlane hz₁H heq
    refine false_of_reflect_symmetry (n := n) hp hconf hArg hρ0 fun z hz ↦ ?_
    have h1 := hEq hz
    simp only [Function.comp_apply, hf] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    rw [Complex.conj_conj, map_sub, hconjc] at h2
    change reflectChi p n (Ψ z) = Ψ ((ρ : ℂ) / (starRingEnd ℂ) z)
    rw [h2, reflectChi, ← hc']
    ring
  · -- `F` is open: a value with negative imaginary part contradicts `J ≥ 0`
    have hO := hopen (Metric.ball z₀ ε) subset_rfl Metric.isOpen_ball
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO (F z₀) ⟨z₀, hz₀b, rfl⟩
    have hmem : F z₀ - ((δ / 2 : ℝ) : ℂ) * I ∈ Metric.ball (F z₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_I,
        mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨z₂, hz₂, hFz₂⟩ := hsub hmem
    have h1 := hnn z₂ (hball hz₂)
    have h2 : reflJ p n W z₂ = reflJ p n W z₀ - δ / 2 := by
      change (F z₂).im = (F z₀).im - δ / 2
      rw [hFz₂]
      simp
    rw [h2, ← h0] at h1
    linarith

/-! ### Holomorphic extension of `Ψ_p⁻¹` across the boundary arcs -/

/-- `Ψ_p⁻¹` extends holomorphically across the open arc of `∂S_n^+` over `(τ_n, τ_{n+1})`
(used implicitly at tex lines 836–841 and 920): at the arc point `w₀` over `x` there is a
function `E`, analytic at `w₀`, with `E(w₀) = x`, `E'(w₀) = G_p(x + i0)/𝓜_p`, and
`E = Ψ_p⁻¹` on `Δ_p` near `w₀`. The continuation `H` of `G_p` across `x`
(`AnalyticContinuationAcross`) has `H(x) = G_p(x + i0) ≠ 0`; a primitive of `𝓜_p/H` on a disc
(Morera) continues `Ψ_p` across `x` with nonzero derivative; `E` is its local inverse. That
`E` inverts `Ψ_p` on the side of `Δ_p` follows from the boundary correspondence
(`Ψ_p⁻¹(w) → x` as `w → w₀` in `Δ_p`), with no topological argument on the sides of the
arc. -/
theorem exists_local_inverse {τ : ℕ → ℝ} {g : ℝ → ℂ} (hp : 0 < p) (hφ : IsExtremal p φ)
    (hZ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W) (hconf : ConformalImage p W)
    (hvert : IsVerticalBoundaryValue (cauchyG p φ) g) (hD : BoundaryArgumentData p φ τ g)
    (hcont : AnalyticContinuationAcross p φ) (hArc : ArcBoundaryValues p W τ g)
    (hBC : HasBoundaryCorrespondence (shiftedMap p W)) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (τ n) (τ (n + 1))) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (arcPoint p n (arg (g x))) ∧
      E (arcPoint p n (arg (g x))) = x ∧
      HasDerivAt E (g x / extremalValue p) (arcPoint p n (arg (g x))) ∧
      ∀ᶠ w in 𝓝 (arcPoint p n (arg (g x))), w ∈ imageDomain p → invMap p W w = E w := by
  set M := extremalValue p
  have hM : 0 < M := hφ.extremalValue_pos hp
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set Ψ := shiftedMap p W
  set w₀ := arcPoint p n (arg (g x)) with hw₀
  obtain ⟨hx0, hφx⟩ := hZ.pos_ne_zero_of_mem_Ioo hx
  obtain ⟨r, hr, H, hHd, hHG⟩ := hcont x hx0.ne' hφx
  -- the continuation of `G_p` takes the boundary value at `x`
  have hHc : ContinuousAt H x :=
    (hHd.differentiableAt (Metric.ball_mem_nhds _ hr)).continuousAt
  have hHx : H x = g x := by
    have h1 : Tendsto (fun y : ℝ ↦ H ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (H x)) :=
      (hHc.tendsto.mono_left nhdsWithin_le_nhds).comp (tendsto_add_ofReal_mul_I_nhdsWithin x)
    have h2 : Tendsto (fun y : ℝ ↦ H ((x : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (g x)) := by
      refine (hvert x).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with y hy
      refine (hHG _ ?_ ?_).symm
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hy.1.le]
        exact hy.2
      · simpa using hy.1
    exact tendsto_nhds_unique h1 h2
  have hgim : 0 < (g x).im := by
    rw [hD.im_eq]
    have : 0 < ‖φ x‖ := norm_pos_iff.2 hφx
    positivity
  have hg0 : g x ≠ 0 := fun h ↦ by
    rw [h] at hgim
    simp at hgim
  -- a smaller disc on which the continuation does not vanish
  obtain ⟨r₁, hr₁, hne⟩ := Metric.eventually_nhds_iff_ball.1 (hHc.eventually_ne (hHx ▸ hg0))
  set r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  have hsub : Metric.ball (x : ℂ) r' ⊆ Metric.ball (x : ℂ) r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hne' : ∀ z ∈ Metric.ball (x : ℂ) r', H z ≠ 0 := fun z hz ↦
    hne z (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hfd : DifferentiableOn ℂ (fun z ↦ (M : ℂ) / H z) (Metric.ball (x : ℂ) r') :=
    (differentiableOn_const _).div (hHd.mono hsub) hne'
  obtain ⟨P, hP⟩ := hfd.isExactOn_ball
  -- on the upper half-disc `Ψ_p` differs from the primitive by a constant
  set S : Set ℂ := Metric.ball (x : ℂ) r' ∩ upperHalfPlane
  have hSo : IsOpen S := Metric.isOpen_ball.inter isOpen_upperHalfPlane
  have hSc : IsPreconnected S :=
    ((convex_ball _ _).inter convex_upperHalfPlane).isPreconnected
  have hdS : ∀ z ∈ S, HasDerivAt (fun z ↦ Ψ z - P z) 0 z := by
    intro z hz
    have h1 := hasDerivAt_shiftedMap hW hz.2
    rw [← hHG z (hsub hz.1) hz.2] at h1
    have h2 := h1.sub (hP z hz.1)
    rwa [sub_self] at h2
  set z₁ : ℂ := (x : ℂ) + ((r' / 2 : ℝ) : ℂ) * I
  have hz₁ : z₁ ∈ S := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · change 0 < z₁.im
      simp only [z₁, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      positivity
  set Ψt : ℂ → ℂ := fun z ↦ P z + (Ψ z₁ - P z₁) with hΨt
  have hΨeq : ∀ z ∈ S, Ψ z = Ψt z := by
    intro z hz
    have h := hSo.is_const_of_deriv_eq_zero hSc
      (fun z hz ↦ (hdS z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hdS z hz).deriv) hz hz₁
    simp only [hΨt]
    linear_combination h
  have hΨtd : ∀ z ∈ Metric.ball (x : ℂ) r', HasDerivAt Ψt ((M : ℂ) / H z) z := fun z hz ↦
    (hP z hz).add_const _
  have hxb : (x : ℂ) ∈ Metric.ball (x : ℂ) r' := Metric.mem_ball_self hr'
  have hlim : Tendsto Ψ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w₀) := by
    have h := hArc n hn x hx
    have e : w₀ = (Real.log (Real.sin (arg (g x))) : ℂ) +
        ((-(Real.pi * p * n) - arg (g x) : ℝ) : ℂ) * I := by
      simp [hw₀, arcPoint]
    rw [e]
    exact h
  have hΨtx : Ψt x = w₀ := by
    have h1 : Tendsto Ψt (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (Ψt x)) :=
      (hΨtd x hxb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto Ψt (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w₀) := by
      refine hlim.congr' ?_
      filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr'))
        self_mem_nhdsWithin] with z hz
      exact hΨeq z hz
    have := nhdsWithin_upperHalfPlane_neBot x
    exact tendsto_nhds_unique h1 h2
  -- the local inverse of the continuation
  have hΨta : AnalyticAt ℂ Ψt x :=
    DifferentiableOn.analyticAt
      (fun z hz ↦ (hΨtd z hz).differentiableAt.differentiableWithinAt)
      (Metric.ball_mem_nhds _ hr')
  have hderiv : deriv Ψt x = (M : ℂ) / g x := by rw [(hΨtd x hxb).deriv, hHx]
  have hdne : deriv Ψt (x : ℂ) ≠ 0 := by
    rw [hderiv]
    exact div_ne_zero hMc hg0
  have hstrict := hΨta.hasStrictDerivAt
  set E := hstrict.localInverse Ψt (deriv Ψt x) x hdne
  have hEa : AnalyticAt ℂ E (Ψt x) := hΨta.analyticAt_localInverse hdne
  have hleft := hstrict.eventually_left_inverse hdne
  have hEx : E (Ψt x) = x := hleft.self_of_nhds
  have hEd : HasDerivAt E (deriv Ψt x)⁻¹ (Ψt x) := (hstrict.to_localInverse hdne).hasDerivAt
  have hT : Tendsto (invMap p W) (𝓝[imageDomain p] w₀) (𝓝 (x : ℂ)) :=
    tendsto_invMap_of_vertical hconf hBC (tendsto_vertical_of_tendsto_nhdsWithin hlim)
  have hev := hT.eventually (hleft.and (Metric.ball_mem_nhds (x : ℂ) hr'))
  rw [hΨtx] at hEa hEx hEd
  refine ⟨E, hEa, hEx, ?_, ?_⟩
  · rw [hderiv, inv_div] at hEd
    exact hEd
  · filter_upwards [eventually_nhdsWithin_iff.1 hev] with w hw hwΔ
    obtain ⟨he, hb⟩ := hw hwΔ
    have hH := invMap_mem hconf hwΔ
    have e : Ψt (invMap p W w) = w := by
      rw [← hΨeq _ ⟨hb, hH⟩]
      exact shiftedMap_invMap hconf hwΔ
    rw [e] at he
    exact he.symm

end KeyInequalityAux

end PWExtremals
