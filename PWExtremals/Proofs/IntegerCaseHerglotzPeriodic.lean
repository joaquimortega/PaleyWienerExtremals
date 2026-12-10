/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PeriodicBoundary
public import PWExtremals.Proofs.PhaseMap

/-!
# The periodic map `Υ_p` at the integers and its reflection symmetry (Section 9)

Facts about `Υ_p` and the pockets `S_n^+` used for the boundary behaviour of
`μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` in the integer case `2/p = N` (tex 1321–1329).

* **Reflection.** `Υ_p(-conj z) = conj Υ_p(z) + i(p - 1)π` on `ℍ` (`upsilon_neg_conj`), and
  hence `Υ_p(-conj z - (N - 1)) = conj Υ_p(z) + iπ` when `pN = 2`
  (`upsilon_neg_conj_sub`): `Σ_p` is symmetric about `v = π/2`.
* **Pockets.** A point of the periodic boundary arc of `S_n^+` lies in no other pocket
  (`arcPoint_notMem_pocketPlus_of_ne`); a corner (`p < 1`) lies in exactly two pockets
  (`corner_notMem_pocketPlus`). With `S_n^- = S^+_{-n-N}` this puts the arcs and corners of the
  pockets `S_{-1}^+, …, S_{1-N}^+` inside `Δ_p` (`mem_imageDomain_of_forall`).
* **Integers.** The source gives the image of `(n, n + 1)` under `Υ_p` (tex 974–975, "completely
  analogous" to the nonperiodic case) and does not state the limits at the integers. For `p < 1`,
  `Υ_p(z) → arcPoint p n (π(1 - p)/2)`, the corner between `S_{n-1}^+` and `S_n^+`
  (`tendsto_upsilon_corner`); for `p ≥ 1`, `Re Υ_p(z) → -∞` as `z → 0`
  (`tendsto_re_upsilon_zero_atBot`). Both follow softly, without the local expansions of `H_p`:
  `Im Υ_p` is squeezed by its monotonicity on horizontal lines and the endpoint limits of
  `θ_p` (`eventually_im_upsilon_mem`); a wrong cluster value of `Re Υ_p` would, by the
  intermediate value theorem on small half-discs, produce a cluster value of `Υ_p` at a real
  point lying in `Σ_p = Υ_p(ℍ)`, which is impossible.
-/

@[expose] public noncomputable section

namespace PWExtremals.IntegerCaseHerglotzAux

open MeasureTheory Complex Set Filter Topology PeriodicBoundaryAux PeriodicMapAux

/-! ### The arc range and the reflection symmetry -/

/-- `θ_p` maps `(n, n + 1)` into the periodic arc range. -/
theorem boundaryArgP_mem_periodicArcRange {p : ℝ} (hp : 0 < p) {n : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (n : ℝ) (n + 1)) : boundaryArgP p x ∈ periodicArcRange p :=
  ⟨lt_of_strictMonoOn_of_tendsto_left (boundaryArgP_strictMonoOn hp n)
      (tendsto_boundaryArgP_left hp n) hx,
    lt_of_strictMonoOn_of_tendsto_right (boundaryArgP_strictMonoOn hp n)
      (tendsto_boundaryArgP_right hp n) hx⟩

/-- The periodic arc range lies in `(0, π)`. -/
theorem periodicArcRange_subset (p : ℝ) : periodicArcRange p ⊆ Ioo 0 Real.pi := by
  rintro θ ⟨h1, h2⟩
  have hm1 : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  exact ⟨by nlinarith, by nlinarith⟩

/-- The reflection of `Υ_p` in the imaginary axis: `Υ_p(-conj z) = conj Υ_p(z) + i(p - 1)π` on
`ℍ`. Indeed `conj Υ_p(-conj z)` is another primitive of `pℓ_p/H_p`
(`H_p(-conj z) = -conj H_p(z)`), and the constant is read off on the imaginary axis, where
`Im Υ_p = (p - 1)π/2` ((8.1)). -/
theorem upsilon_neg_conj {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Υ (-(starRingEnd ℂ z)) = starRingEnd ℂ (Υ z) + (((p - 1) * Real.pi : ℝ) : ℂ) * I := by
  set Vf : ℂ → ℂ := fun z ↦ (starRingEnd ℂ) (Υ (-(starRingEnd ℂ) z)) with hVf
  have hmem : ∀ z ∈ upperHalfPlane, -(starRingEnd ℂ) z ∈ upperHalfPlane := by
    intro z hz
    change 0 < (-(starRingEnd ℂ) z).im
    have : 0 < z.im := hz
    simpa using this
  have hderiv : ∀ z ∈ upperHalfPlane, HasDerivAt Vf (p * ellP p / periodicH p z) z := by
    intro z hz
    have h1 := (hΥ.hasDerivAt _ (hmem z hz)).comp ((starRingEnd ℂ) z) (hasDerivAt_neg _)
    have h2 := h1.conj_conj
    rw [conj_conj] at h2
    have h3 : HasDerivAt Vf ((starRingEnd ℂ) ((p : ℂ) * ellP p /
        periodicH p (-(starRingEnd ℂ) z) * -1)) z := h2
    convert h3 using 1
    rw [map_mul, map_div₀, map_mul, conj_ofReal, conj_ofReal, periodicH_neg_conj, map_neg,
      conj_conj, map_neg, map_one]
    ring
  have hd : DifferentiableOn ℂ (fun z ↦ Vf z - Υ z) upperHalfPlane := fun z hz ↦
    ((hderiv z hz).differentiableAt.sub (hΥ.hasDerivAt z hz).differentiableAt)
      |>.differentiableWithinAt
  have h0 : EqOn (deriv fun z ↦ Vf z - Υ z) 0 upperHalfPlane := by
    intro z hz
    have := ((hderiv z hz).sub (hΥ.hasDerivAt z hz)).deriv
    rw [sub_self] at this
    exact this
  have hI : (I : ℂ) ∈ upperHalfPlane := show (0 : ℝ) < I.im by simp
  have hconst : Vf z - Υ z = Vf I - Υ I :=
    isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane hd h0 hz hI
  have hax : (Υ I).im = (p - 1) * Real.pi / 2 := by
    have := upsilonImAxis p hp Υ hΥ 1 one_pos
    simpa using this
  have hVI : Vf I - Υ I = -((((p - 1) * Real.pi : ℝ) : ℂ) * I) := by
    have e : -(starRingEnd ℂ) I = I := by simp
    simp only [hVf, e]
    apply Complex.ext
    · simp
    · simp [hax]
      ring
  have h := hconst.trans hVI
  have h' := congr_arg (starRingEnd ℂ) h
  simp only [hVf, map_sub, conj_conj, map_neg, map_mul, conj_ofReal, conj_I] at h'
  linear_combination h'

/-- The reflection of `Υ_p` in the line `Re z = -(N - 1)/2` when `pN = 2`, `N = M + 1`:
`Υ_p(-conj z - M) = conj Υ_p(z) + iπ` on `ℍ`. -/
theorem upsilon_neg_conj_sub {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {M : ℕ} (hM : p * (M + 1) = 2) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Υ (-(starRingEnd ℂ z) - M) = starRingEnd ℂ (Υ z) + (Real.pi : ℂ) * I := by
  have hmem : -(starRingEnd ℂ) z ∈ upperHalfPlane := by
    change 0 < (-(starRingEnd ℂ) z).im
    have : 0 < z.im := hz
    simpa using this
  rw [PhaseMapAux.upsilon_sub_nat hp (upsilonQuasiPeriodic p) hΥ hmem M, upsilon_neg_conj hp hΥ hz]
  have e : (M : ℂ) * p = 2 - p := by
    have : (M : ℝ) * p = 2 - p := by linarith
    exact_mod_cast this
  push_cast
  linear_combination (Real.pi : ℂ) * I * e

/-! ### Pockets -/

/-- An arc point of `S_n^+` whose parameter `θ` is strictly closer to `π/2` than the
corresponding parameter `θ + πp(n - k)` of `S_k^+` does not lie in `S_k^+`. -/
theorem arcPoint_notMem_pocketPlus {p : ℝ} {n k : ℤ} {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (hfar : |θ - Real.pi / 2| < |θ + Real.pi * p * ((n : ℝ) - k) - Real.pi / 2|) :
    arcPoint p n θ ∉ pocketPlus p k := by
  intro hmem
  simp only [pocketPlus, mem_ofPred_eq, arcPoint_re, arcPoint_im] at hmem
  obtain ⟨h1, h2, h3⟩ := hmem
  set θ' := θ + Real.pi * p * ((n : ℝ) - k) with hθ'
  have harg : -(Real.pi * p * n) - θ + Real.pi * (1 + p * k) = Real.pi - θ' := by
    rw [hθ']; ring
  rw [harg, Real.sin_pi_sub] at h3
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'π : θ' < Real.pi := by rw [hθ']; linarith
  have hsin := sin_lt_sin_of_abs_lt hθ0.le hθπ.le hθ'0.le hθ'π.le hfar
  have hlog := Real.log_lt_log (Real.sin_pos_of_pos_of_lt_pi hθ'0 hθ'π) hsin
  linarith

/-- A point of the periodic boundary arc of `S_n^+` lies in no other pocket `S_k^+`. -/
theorem arcPoint_notMem_pocketPlus_of_ne {p : ℝ} (hp : 0 < p) {n k : ℤ} (hnk : n ≠ k) {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) : arcPoint p n θ ∉ pocketPlus p k := by
  obtain ⟨hθ0, hθπ⟩ := periodicArcRange_subset p hθ
  obtain ⟨hlo, hhi⟩ := hθ
  have hπ := Real.pi_pos
  have hminp : min 1 p ≤ p := min_le_right _ _
  refine arcPoint_notMem_pocketPlus hθ0 hθπ ?_
  have hu : |θ - Real.pi / 2| < Real.pi * p / 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hd : (1 : ℝ) ≤ |(n : ℝ) - k| := by
    have := Int.one_le_abs (sub_ne_zero.2 hnk)
    exact_mod_cast this
  have hw : Real.pi * p ≤ |Real.pi * p * ((n : ℝ) - k)| := by
    rw [abs_mul, abs_of_pos (mul_pos hπ hp)]
    nlinarith [mul_pos hπ hp]
  have h3 := abs_sub_abs_le_abs_sub (Real.pi * p * ((n : ℝ) - k)) (-(θ - Real.pi / 2))
  rw [abs_neg] at h3
  have e : Real.pi * p * ((n : ℝ) - k) - -(θ - Real.pi / 2) =
      θ + Real.pi * p * ((n : ℝ) - k) - Real.pi / 2 := by ring
  rw [e] at h3
  linarith

/-- For `p < 1`, the corner `arcPoint p n (π(1 - p)/2)` between `S_{n-1}^+` and `S_n^+` lies
in no other pocket. -/
theorem corner_notMem_pocketPlus {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {n k : ℤ} (h1 : k ≠ n)
    (h2 : k ≠ n - 1) : arcPoint p n (Real.pi / 2 * (1 - p)) ∉ pocketPlus p k := by
  have hπ := Real.pi_pos
  have hπp := mul_pos hπ hp
  refine arcPoint_notMem_pocketPlus (by nlinarith) (by nlinarith) ?_
  have e1 : |Real.pi / 2 * (1 - p) - Real.pi / 2| = Real.pi * p / 2 := by
    rw [show Real.pi / 2 * (1 - p) - Real.pi / 2 = -(Real.pi * p / 2) by ring, abs_neg,
      abs_of_pos (by positivity)]
  rw [e1]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hk : (k : ℝ) + 2 ≤ n := by
      have : k + 2 ≤ n := by omega
      exact_mod_cast this
    have : Real.pi * p / 2 <
        Real.pi / 2 * (1 - p) + Real.pi * p * ((n : ℝ) - k) - Real.pi / 2 := by
      nlinarith
    exact this.trans_le (le_abs_self _)
  · have hk : (n : ℝ) + 1 ≤ k := by exact_mod_cast hgt
    have : Real.pi / 2 * (1 - p) + Real.pi * p * ((n : ℝ) - k) - Real.pi / 2 <
        -(Real.pi * p / 2) := by
      nlinarith
    rw [lt_abs]
    right
    linarith

/-- When `pN = 2`, `Δ_p` is the complement of the pockets `S_k^+` with `k ≥ 0` or `k ≤ -N`
(`S_n^- = S^+_{-n-N}`). -/
theorem mem_imageDomain_of_forall {p : ℝ} {N : ℕ} (hN : p * N = 2) {w : ℂ}
    (h : ∀ k : ℤ, (0 ≤ k ∨ k ≤ -N) → w ∉ pocketPlus p k) : w ∈ imageDomain p := by
  rw [mem_imageDomain]
  intro m
  refine ⟨h m (Or.inl (by positivity)), ?_⟩
  rw [pocketMinus_eq_pocketPlus hN]
  exact h _ (Or.inr (by omega))

/-- When `pN = 2`, the periodic boundary arcs of the pockets `S_n^+`, `-N < n < 0`, lie in
`Δ_p`. -/
theorem arcPoint_mem_imageDomain {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : p * N = 2) {n : ℤ}
    (hn0 : n < 0) (hnN : -N < n) {θ : ℝ} (hθ : θ ∈ periodicArcRange p) :
    arcPoint p n θ ∈ imageDomain p :=
  mem_imageDomain_of_forall hN fun k hk ↦
    arcPoint_notMem_pocketPlus_of_ne hp (by omega) hθ

/-- When `pN = 2` and `p < 1`, the corners between the pockets `S_{n-1}^+` and `S_n^+`,
`1 - N < n < 0`, lie in `Δ_p`. -/
theorem corner_mem_imageDomain {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : p * N = 2)
    {n : ℤ} (hn0 : n < 0) (hnN : 1 - N < n) :
    arcPoint p n (Real.pi / 2 * (1 - p)) ∈ imageDomain p :=
  mem_imageDomain_of_forall hN fun k hk ↦
    corner_notMem_pocketPlus hp hp1 (by omega) (by omega)

/-- A point of `closure Σ_p` moved to the right lies in `Σ_p`. -/
theorem add_mem_periodicDomain_of_mem_closure {p : ℝ} {w : ℂ}
    (hw : w ∈ closure (periodicDomain p)) {t : ℝ} (ht : 0 < t) : w + t ∈ periodicDomain p := by
  rw [mem_periodicDomain]
  intro k h
  rw [mem_pocketPlus_iff_exp] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re] at h1 h2 h3
  have h4 := sin_le_exp_of_mem_closure_periodicDomain hw h1 h2
  have h5 : Real.exp w.re < Real.exp (w.re + t) := Real.exp_lt_exp.2 (by linarith)
  linarith

/-- For `p < 1` the corner `arcPoint p n (π(1 - p)/2)` lies in `closure Σ_p`. -/
theorem corner_mem_closure_periodicDomain {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (n : ℤ) :
    arcPoint p n (Real.pi / 2 * (1 - p)) ∈ closure (periodicDomain p) := by
  have hπ := Real.pi_pos
  have hmin : min 1 p = p := min_eq_right hp1.le
  set θ₀ := Real.pi / 2 * (1 - p) with hθ₀
  have hs : Real.sin θ₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)).ne'
  have hcont : ContinuousAt (fun θ ↦ arcPoint p n θ) θ₀ := by
    unfold arcPoint
    have : ContinuousAt (fun θ ↦ Real.log (Real.sin θ)) θ₀ :=
      (Real.continuousAt_log hs).comp Real.continuous_sin.continuousAt
    exact ((continuous_ofReal.continuousAt.comp this).add
      ((continuous_ofReal.comp (by fun_prop)).continuousAt.mul continuousAt_const))
  rw [← closure_closure]
  refine mem_closure_of_tendsto (b := 𝓝[>] θ₀) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hhi : θ₀ < Real.pi / 2 * (1 + p) := by rw [hθ₀]; nlinarith
  filter_upwards [Ioo_mem_nhdsGT hhi] with θ hθ
  refine frontier_subset_closure (arcPoint_mem_frontier_periodicDomain hp ?_)
  simpa [periodicArcRange, hmin, hθ₀] using hθ

/-! ### `Υ_p` near the integers -/

/-- **Squeeze of `Im Υ_p` at an integer `n`.** Near `n`, `Im Υ_p` lies between the endpoint
values of the arcs of `(n, n + 1)` and `(n - 1, n)`, up to `ε`: `Im Υ_p` is decreasing on
horizontal lines and has the boundary values `-πpk - θ_p(x)` on `(k, k + 1)`. -/
theorem eventually_im_upsilon_mem {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (n : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ),
      -(Real.pi * p * n) - Real.pi / 2 * (1 - min 1 p) - ε < (Υ z).im ∧
      (Υ z).im < -(Real.pi * p * (n - 1)) - Real.pi / 2 * (1 + min 1 p) + ε := by
  have hanti := (upsilonMonotone p hp Υ hΥ).1
  have hev1 : ∀ᶠ x in 𝓝[>] (n : ℝ),
      boundaryArgP p x < Real.pi / 2 * (1 - min 1 p) + ε / 2 ∧ x ∈ Ioo (n : ℝ) (n + 1) :=
    ((tendsto_boundaryArgP_left hp n).eventually (gt_mem_nhds (by linarith))).and
      (Ioo_mem_nhdsGT (by linarith))
  obtain ⟨x₁, hx₁θ, hx₁⟩ := hev1.exists
  have hright := tendsto_boundaryArgP_right hp (n - 1)
  have ecast : ((n - 1 : ℤ) : ℝ) + 1 = n := by push_cast; ring
  rw [ecast] at hright
  have hev2 : ∀ᶠ x in 𝓝[<] (n : ℝ),
      Real.pi / 2 * (1 + min 1 p) - ε / 2 < boundaryArgP p x ∧ x ∈ Ioo ((n : ℝ) - 1) n :=
    (hright.eventually (lt_mem_nhds (by linarith))).and (Ioo_mem_nhdsLT (by linarith))
  obtain ⟨x₂, hx₂θ, hx₂⟩ := hev2.exists
  have hx₂' : x₂ ∈ Ioo (((n - 1 : ℤ) : ℝ)) (((n - 1 : ℤ) : ℝ) + 1) := by
    rw [ecast]
    push_cast
    exact hx₂
  have hlim1 : Tendsto (fun z ↦ (Υ z).im) (𝓝[upperHalfPlane] (x₁ : ℂ))
      (𝓝 (-(Real.pi * p * n) - boundaryArgP p x₁)) := by
    have h := (continuous_im.tendsto _).comp (tendsto_upsilon_arcPoint hp hΥ hx₁)
    rwa [arcPoint_im] at h
  have hlim2 : Tendsto (fun z ↦ (Υ z).im) (𝓝[upperHalfPlane] (x₂ : ℂ))
      (𝓝 (-(Real.pi * p * ((n - 1 : ℤ) : ℝ)) - boundaryArgP p x₂)) := by
    have h := (continuous_im.tendsto _).comp (tendsto_upsilon_arcPoint hp hΥ hx₂')
    rwa [arcPoint_im] at h
  have hU1 : {z | -(Real.pi * p * n) - Real.pi / 2 * (1 - min 1 p) - ε < (Υ z).im} ∈
      𝓝[upperHalfPlane] (x₁ : ℂ) := hlim1.eventually (lt_mem_nhds (by linarith))
  have hU2 : {z | (Υ z).im < -(Real.pi * p * (n - 1)) - Real.pi / 2 * (1 + min 1 p) + ε} ∈
      𝓝[upperHalfPlane] (x₂ : ℂ) := hlim2.eventually (gt_mem_nhds (by push_cast; linarith))
  obtain ⟨δ₁, hδ₁, hb1⟩ := Metric.mem_nhdsWithin_iff.1 hU1
  obtain ⟨δ₂, hδ₂, hb2⟩ := Metric.mem_nhdsWithin_iff.1 hU2
  set r := min (min (x₁ - n) (n - x₂)) (min δ₁ δ₂)
  have hr0 : 0 < r := lt_min (lt_min (sub_pos.2 hx₁.1) (sub_pos.2 hx₂.2)) (lt_min hδ₁ hδ₂)
  have hr1 : r ≤ x₁ - n := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ n - x₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((n : ℝ) : ℂ) hr0)] with z hz
  obtain ⟨hzH, hzb⟩ := hz
  rw [Metric.mem_ball, dist_eq_norm] at hzb
  have hy : 0 < z.im := hzH
  have hre : |z.re - n| < r := by
    have := (abs_re_le_norm (z - ((n : ℝ) : ℂ))).trans_lt hzb
    simpa using this
  have him : z.im < r := by
    have := (abs_im_le_norm (z - ((n : ℝ) : ℂ))).trans_lt hzb
    simp only [sub_im, ofReal_im, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  rw [abs_lt] at hre
  have hmem : ∀ (x δ : ℝ), r ≤ δ →
      (x : ℂ) + z.im * I ∈ Metric.ball (x : ℂ) δ ∩ upperHalfPlane := fun x δ hδ ↦ by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
        norm_real, Real.norm_eq_abs, abs_of_pos hy]
      exact him.trans_le hδ
    · change 0 < ((x : ℂ) + z.im * I).im
      simpa using hy
  have hzeq : Υ z = Υ ((z.re : ℂ) + z.im * I) := by rw [Complex.re_add_im]
  have ha1 : (Υ ((x₁ : ℂ) + z.im * I)).im < (Υ ((z.re : ℂ) + z.im * I)).im :=
    hanti z.im hy (by linarith [hre.2])
  have ha2 : (Υ ((z.re : ℂ) + z.im * I)).im < (Υ ((x₂ : ℂ) + z.im * I)).im :=
    hanti z.im hy (by linarith [hre.1])
  have hb1' : -(Real.pi * p * n) - Real.pi / 2 * (1 - min 1 p) - ε <
      (Υ ((x₁ : ℂ) + z.im * I)).im := hb1 (hmem x₁ δ₁ hr3)
  have hb2' : (Υ ((x₂ : ℂ) + z.im * I)).im <
      -(Real.pi * p * (n - 1)) - Real.pi / 2 * (1 + min 1 p) + ε := hb2 (hmem x₂ δ₂ hr4)
  rw [hzeq]
  exact ⟨hb1'.trans ha1, ha2.trans hb2'⟩

/-- **Level points.** If `Re Υ_p` is frequently below and frequently at least `ℓ` near a real
point `x₀`, then there are points `c_k → x₀` in `ℍ` with `Re Υ_p(c_k) = ℓ` (intermediate value
theorem on the half-discs at `x₀`). -/
theorem exists_seq_re_upsilon_eq {p : ℝ} {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    {x₀ : ℂ} {ℓ : ℝ} (hlo : ∃ᶠ z in 𝓝[upperHalfPlane] x₀, (Υ z).re < ℓ)
    (hhi : ∃ᶠ z in 𝓝[upperHalfPlane] x₀, ℓ ≤ (Υ z).re) :
    ∃ c : ℕ → ℂ, Tendsto c atTop (𝓝[upperHalfPlane] x₀) ∧ ∀ k, (Υ (c k)).re = ℓ := by
  have hcont : ContinuousOn (fun z ↦ (Υ z).re) upperHalfPlane :=
    continuous_re.comp_continuousOn (differentiableOn_upsilon hΥ).continuousOn
  have key : ∀ k : ℕ, ∃ c ∈ upperHalfPlane ∩ Metric.ball x₀ (1 / ((k : ℝ) + 1)),
      (Υ c).re = ℓ := by
    intro k
    have hD : upperHalfPlane ∩ Metric.ball x₀ (1 / ((k : ℝ) + 1)) ∈ 𝓝[upperHalfPlane] x₀ :=
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨a, ha, haD⟩ := (hlo.and_eventually hD).exists
    obtain ⟨b, hb, hbD⟩ := (hhi.and_eventually hD).exists
    have hDc : IsPreconnected (upperHalfPlane ∩ Metric.ball x₀ (1 / ((k : ℝ) + 1))) :=
      (convex_upperHalfPlane.inter (convex_ball _ _)).isPreconnected
    obtain ⟨c, hc, hcℓ⟩ := hDc.intermediate_value haD hbD (hcont.mono inter_subset_left)
      ⟨ha.le, hb⟩
    exact ⟨c, hc, hcℓ⟩
  choose c hc hcℓ using key
  refine ⟨c, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ (hc k).1⟩, hcℓ⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := (hc k).2
  rw [Metric.mem_ball, dist_eq_norm] at this
  exact this.le

/-- If the boundary values `log sin θ_p(x)` of `Re Υ_p` are frequently below `ℓ` as `x → n⁺`,
then `Re Υ_p` is frequently below `ℓ` near `n` in `ℍ`. -/
theorem frequently_re_upsilon_lt {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (n : ℤ) {ℓ : ℝ}
    (h : ∃ᶠ x in 𝓝[>] (n : ℝ), Real.log (Real.sin (boundaryArgP p x)) < ℓ) :
    ∃ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ), (Υ z).re < ℓ := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  have hmin0 : 0 < min r 1 := lt_min hr one_pos
  have hI : Ioo (n : ℝ) (n + min r 1) ∈ 𝓝[>] (n : ℝ) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨x, hxℓ, hx⟩ := (h.and_eventually hI).exists
  have hxI : x ∈ Ioo (n : ℝ) (n + 1) := ⟨hx.1, hx.2.trans_le (by linarith [min_le_right r 1])⟩
  have hlim : Tendsto (fun z ↦ (Υ z).re) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 (Real.log (Real.sin (boundaryArgP p x)))) := by
    have h := (continuous_re.tendsto _).comp (tendsto_upsilon_arcPoint hp hΥ hxI)
    rwa [arcPoint_re] at h
  have hball : Metric.ball ((n : ℝ) : ℂ) r ∈ 𝓝 (x : ℂ) := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.2 hx.1)]
    linarith [hx.2, min_le_left r 1]
  have hball' : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ), z ∈ Metric.ball ((n : ℝ) : ℂ) r :=
    nhdsWithin_le_nhds hball
  have hev : ∀ᶠ z in 𝓝[upperHalfPlane] (x : ℂ),
      (Υ z).re < ℓ ∧ z ∈ Metric.ball ((n : ℝ) : ℂ) r ∧ z ∈ upperHalfPlane :=
    (hlim.eventually (gt_mem_nhds hxℓ)).and (hball'.and self_mem_nhdsWithin)
  have := nhdsWithin_upperHalfPlane_neBot x
  obtain ⟨z, hz1, hz2, hz3⟩ := hev.exists
  exact ⟨z, hrU ⟨hz2, hz3⟩, hz1⟩

/-- A cluster value of `Υ_p` at a real point does not lie in `Σ_p = Υ_p(ℍ)`. -/
theorem notMem_periodicDomain_of_tendsto {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hImg : Υ '' upperHalfPlane = periodicDomain p) {x₀ : ℝ}
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝[upperHalfPlane] (x₀ : ℂ))) {w : ℂ}
    (hw : Tendsto (fun k ↦ Υ (c k)) atTop (𝓝 w)) : w ∉ periodicDomain p := by
  rw [← hImg]
  exact notMem_image_of_tendsto' hp hΥ hc hw

/-- **The corners.** For `0 < p < 1`, `Υ_p(z) → arcPoint p n (π(1 - p)/2)` as `z → n` in `ℍ`:
the integer `n` is mapped to the corner between `S_{n-1}^+` and `S_n^+`. -/
theorem tendsto_upsilon_corner {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hImg : Υ '' upperHalfPlane = periodicDomain p) (n : ℤ) :
    Tendsto Υ (𝓝[upperHalfPlane] ((n : ℝ) : ℂ))
      (𝓝 (arcPoint p n (Real.pi / 2 * (1 - p)))) := by
  have hπ := Real.pi_pos
  have hmin : min 1 p = p := min_eq_right hp1.le
  set θ₀ := Real.pi / 2 * (1 - p) with hθ₀
  set uc := Real.log (Real.sin θ₀) with huc
  set vn := -(Real.pi * p * n) - θ₀ with hvn
  have hθ₀0 : 0 < θ₀ := by rw [hθ₀]; nlinarith
  have hθ₀π : θ₀ < Real.pi := by rw [hθ₀]; nlinarith
  have hsin0 : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi hθ₀0 hθ₀π
  -- the imaginary part
  have hIm : Tendsto (fun z ↦ (Υ z).im) (𝓝[upperHalfPlane] ((n : ℝ) : ℂ)) (𝓝 vn) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_im_upsilon_mem hp hΥ n hε] with z hz
    rw [hmin] at hz
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [hz.1]
    · have e : -(Real.pi * p * (n - 1)) - Real.pi / 2 * (1 + p) = vn := by rw [hvn, hθ₀]; ring
      linarith [hz.2, e]
  have harg : vn + Real.pi * (1 + p * n) = Real.pi - θ₀ := by rw [hvn]; ring
  -- lower bound for the real part: `Υ_p(z) ∉ S_n^+`
  have hlow : ∀ ε > 0, ∀ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ), uc - ε < (Υ z).re := by
    intro ε hε
    have hval : Real.log (Real.sin (vn + Real.pi * (1 + p * n))) = uc := by
      rw [harg, Real.sin_pi_sub]
    have hcont : ContinuousAt
        (fun v : ℝ ↦ Real.log (Real.sin (v + Real.pi * (1 + p * n)))) vn := by
      have hne : Real.sin (vn + Real.pi * (1 + p * n)) ≠ 0 := by
        rw [harg, Real.sin_pi_sub]
        exact hsin0.ne'
      have hs : ContinuousAt (fun v : ℝ ↦ Real.sin (v + Real.pi * (1 + p * n))) vn := by
        fun_prop
      exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hne) hs
    have h1 : ∀ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ),
        uc - ε < Real.log (Real.sin ((Υ z).im + Real.pi * (1 + p * n))) :=
      (hcont.tendsto.comp hIm).eventually (lt_mem_nhds (by rw [hval]; linarith))
    have h2 : ∀ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ),
        -(Real.pi * (1 + p * n)) < (Υ z).im ∧ (Υ z).im < -(Real.pi * p * n) :=
      (hIm.eventually (lt_mem_nhds (by rw [hvn]; linarith))).and
        (hIm.eventually (gt_mem_nhds (by rw [hvn]; linarith)))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hzH
    have hnot := (mem_periodicDomain.1 (mapsTo_periodicDomain hp hΥ hzH)) n
    by_contra hcon
    push Not at hcon
    exact hnot ⟨hz2.1, hz2.2, by linarith⟩
  -- upper bound for the real part: level points and the cluster argument
  have hupp : ∀ ε > 0, ∀ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ), (Υ z).re < uc + ε := by
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    have hhi : ∃ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ), uc + ε / 2 ≤ (Υ z).re :=
      hcon.mono fun z hz ↦ by
        push Not at hz
        linarith
    have hlo : ∃ᶠ z in 𝓝[upperHalfPlane] ((n : ℝ) : ℂ), (Υ z).re < uc + ε / 2 := by
      refine frequently_re_upsilon_lt hp hΥ n (Eventually.frequently ?_)
      have hc : ContinuousAt (fun θ ↦ Real.log (Real.sin θ)) θ₀ :=
        (Real.continuousAt_log hsin0.ne').comp Real.continuous_sin.continuousAt
      have hl := tendsto_boundaryArgP_left hp n
      rw [hmin] at hl
      exact (hc.tendsto.comp hl).eventually (gt_mem_nhds (by linarith))
    obtain ⟨c, hc, hcℓ⟩ := exists_seq_re_upsilon_eq hΥ hlo hhi
    have hlimc : Tendsto (fun k ↦ Υ (c k)) atTop
        (𝓝 (arcPoint p n θ₀ + ((ε / 2 : ℝ) : ℂ))) := by
      have hImc := hIm.comp hc
      have e1 : (fun k ↦ Υ (c k)) =
          fun k ↦ ((uc + ε / 2 : ℝ) : ℂ) + (((Υ (c k)).im : ℝ) : ℂ) * I := by
        funext k
        apply Complex.ext <;> simp [hcℓ k]
      have e2 : arcPoint p n θ₀ + ((ε / 2 : ℝ) : ℂ) =
          ((uc + ε / 2 : ℝ) : ℂ) + ((vn : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [arcPoint, huc, hvn]
      rw [e1, e2]
      exact tendsto_const_nhds.add
        (((continuous_ofReal.tendsto _).comp hImc).mul tendsto_const_nhds)
    exact notMem_periodicDomain_of_tendsto hp hΥ hImg hc hlimc
      (add_mem_periodicDomain_of_mem_closure (corner_mem_closure_periodicDomain hp hp1 n)
        (by positivity))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hlow (ε / 2) (by positivity), hupp (ε / 2) (by positivity),
    (Metric.tendsto_nhds.1 hIm) (ε / 2) (by positivity)] with z h1 h2 h3
  rw [dist_eq_norm]
  have h4 : |(Υ z - arcPoint p n θ₀).re| < ε / 2 := by
    rw [sub_re, arcPoint_re, abs_lt]
    constructor <;> linarith
  have h5 : |(Υ z - arcPoint p n θ₀).im| < ε / 2 := by
    rw [sub_im, arcPoint_im]
    rwa [Real.dist_eq] at h3
  calc ‖Υ z - arcPoint p n θ₀‖
      ≤ |(Υ z - arcPoint p n θ₀).re| + |(Υ z - arcPoint p n θ₀).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < ε := by linarith

/-- **The channel ends.** For `p ≥ 1`, `Re Υ_p(z) → -∞` as `z → 0` in `ℍ`: the cluster values
of `Im Υ_p` at `0` lie in `[0, π(p - 1)]`, and the horizontal strip `0 ≤ v ≤ π(p - 1)` lies in
`Σ_p`, so a level point argument excludes every finite cluster value of `Υ_p`. -/
theorem tendsto_re_upsilon_zero_atBot {p : ℝ} (hp1 : 1 ≤ p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hImg : Υ '' upperHalfPlane = periodicDomain p) :
    Tendsto (fun z ↦ (Υ z).re) (𝓝[upperHalfPlane] (0 : ℂ)) atBot := by
  have hp : 0 < p := by linarith
  have hπ := Real.pi_pos
  have hmin : min 1 p = 1 := min_eq_left hp1
  have e0 : (((0 : ℤ) : ℝ) : ℂ) = 0 := by simp
  rw [tendsto_atBot]
  intro b
  by_contra hcon
  rw [not_eventually] at hcon
  have hhi : ∃ᶠ z in 𝓝[upperHalfPlane] (0 : ℂ), b - 1 ≤ (Υ z).re :=
    hcon.mono fun z hz ↦ by
      push Not at hz
      linarith
  have hlo : ∃ᶠ z in 𝓝[upperHalfPlane] (0 : ℂ), (Υ z).re < b - 1 := by
    have h := frequently_re_upsilon_lt hp hΥ 0 (ℓ := b - 1) (Eventually.frequently ?_)
    · rwa [e0] at h
    have hl := tendsto_boundaryArgP_left hp 0
    rw [hmin, sub_self, mul_zero, Int.cast_zero] at hl
    have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.sin (boundaryArgP p x) ∈ Ioi (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
      obtain ⟨h0, hπ'⟩ := periodicArcRange_subset p
        (boundaryArgP_mem_periodicArcRange hp (n := 0) (by simpa using hx))
      exact Real.sin_pos_of_pos_of_lt_pi h0 hπ'
    have hs0 : Tendsto (fun x ↦ Real.sin (boundaryArgP p x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have := (Real.continuous_sin.tendsto 0).comp hl
      rw [Real.sin_zero] at this
      exact this
    have hsin : Tendsto (fun x ↦ Real.sin (boundaryArgP p x)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hs0, hpos⟩
    rw [Int.cast_zero]
    exact (Real.tendsto_log_nhdsGT_zero.comp hsin).eventually (eventually_lt_atBot (b - 1))
  obtain ⟨c, hc, hcℓ⟩ := exists_seq_re_upsilon_eq hΥ hlo hhi
  have hbd : ∀ ε > 0, ∀ᶠ k in atTop,
      -ε < (Υ (c k)).im ∧ (Υ (c k)).im < Real.pi * (p - 1) + ε := by
    intro ε hε
    have h := eventually_im_upsilon_mem hp hΥ 0 hε
    rw [e0] at h
    filter_upwards [hc.eventually h] with k hk
    rw [hmin, Int.cast_zero] at hk
    constructor
    · linarith [hk.1]
    · linarith [hk.2]
  obtain ⟨v, -, φ, hφ, hv⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_Icc (-1 : ℝ) (Real.pi * (p - 1) + 1))
    ((hbd 1 one_pos).mono fun k hk ↦ (⟨hk.1.le, hk.2.le⟩ :
      (Υ (c k)).im ∈ Icc (-1 : ℝ) (Real.pi * (p - 1) + 1))).frequently
  have hv0 : 0 ≤ v := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have := ge_of_tendsto hv ((hφ.tendsto_atTop.eventually (hbd ε hε)).mono fun k hk ↦ hk.1.le)
    linarith
  have hv1 : v ≤ Real.pi * (p - 1) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact le_of_tendsto hv ((hφ.tendsto_atTop.eventually (hbd ε hε)).mono fun k hk ↦ hk.2.le)
  have hlimc : Tendsto (fun k ↦ Υ (c (φ k))) atTop
      (𝓝 (((b - 1 : ℝ) : ℂ) + ((v : ℝ) : ℂ) * I)) := by
    have e1 : (fun k ↦ Υ (c (φ k))) =
        fun k ↦ ((b - 1 : ℝ) : ℂ) + (((Υ (c (φ k))).im : ℝ) : ℂ) * I := by
      funext k
      apply Complex.ext <;> simp [hcℓ (φ k)]
    rw [e1]
    exact tendsto_const_nhds.add (((continuous_ofReal.tendsto _).comp hv).mul tendsto_const_nhds)
  have hc' : Tendsto (fun k ↦ c (φ k)) atTop (𝓝[upperHalfPlane] ((0 : ℝ) : ℂ)) := by
    rw [ofReal_zero]
    exact hc.comp hφ.tendsto_atTop
  refine notMem_periodicDomain_of_tendsto hp hΥ hImg hc' hlimc ?_
  rw [mem_periodicDomain]
  rintro k ⟨h1, h2, -⟩
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at h1 h2
  rcases le_or_gt 0 k with hk0 | hk0
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith [mul_nonneg (mul_pos hπ hp).le hk']
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith [mul_nonneg (mul_pos hπ hp).le (by linarith : (0 : ℝ) ≤ -1 - k)]

end PWExtremals.IntegerCaseHerglotzAux
