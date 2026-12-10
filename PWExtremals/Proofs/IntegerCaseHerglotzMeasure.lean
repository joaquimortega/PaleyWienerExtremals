/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.MainAssembly

/-!
# From boundary values to the Herglotz data (Section 9, integer case)

The measure-theoretic step of `IntegerCaseHerglotzStatement` (tex 1323–1329, notebook NB-088):
a holomorphic self-map `μ` of `ℍ` which

* has a limit from `ℍ` at every real point, real off `(-c, c)` and in `ℍ` on `(-c, c)`,
* is odd in the sense `μ(-conj z) = -conj μ(z)`,
* tends to `τ_n` at `s_n = n + c`, where `τ_n - s_n → 0`,

has the Herglotz representation `μ(z) = z + π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx` with the continuous
even density `m = Im μ(· + i0)`, and its values at `s_n` are the Herglotz data
`HerglotzZeroData`.

* The Herglotz representation (`HerglotzRepresentationInput`) gives `a`, `b` and a measure `ν`.
* The Stieltjes inversion formula (`StieltjesInversionInput`) on the intervals `(-k, k)`
  identifies `ν` with `π⁻¹ m dx`: the limit of `Im μ` exists at *every* real point, so no point
  mass survives.
* Evaluation at `s_n` (the Cauchy integral over `[-c, c]` is continuous at `s_n > c`) and
  `τ_n - s_n → 0` give `b = 1` and vanishing constant term.

## Main results

* `IntegerCaseHerglotzAux.BoundaryData`: the boundary behaviour of `μ`.
* `IntegerCaseHerglotzAux.herglotzZeroData_of_boundaryData`: the Herglotz data from it.
-/

@[expose] public noncomputable section

namespace PWExtremals.IntegerCaseHerglotzAux

open MeasureTheory Complex Set Filter Topology

/-- The boundary behaviour of the map `μ_p` of §9 with respect to the interval `[-c, c]`:
`μ` is a holomorphic map of `ℍ` with `Im μ ≥ 0`, it has a limit from `ℍ` at every real point `x`,
real for `|x| ≥ c` and with positive imaginary part for `|x| < c`, and
`μ(-conj z) = -conj μ(z)`. -/
structure BoundaryData (c : ℝ) (μ : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ μ upperHalfPlane
  im_nonneg : ∀ z ∈ upperHalfPlane, 0 ≤ (μ z).im
  exists_tendsto : ∀ x : ℝ, ∃ L : ℂ, Tendsto μ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 L) ∧
    (c ≤ |x| → L.im = 0) ∧ (|x| < c → 0 < L.im)
  neg_conj : ∀ z ∈ upperHalfPlane, μ (-(starRingEnd ℂ z)) = -(starRingEnd ℂ (μ z))

/-- The reflection `z ↦ -conj z` maps `ℍ` into itself. -/
theorem neg_conj_mem {z : ℂ} (hz : z ∈ upperHalfPlane) :
    -(starRingEnd ℂ z) ∈ upperHalfPlane := by
  change 0 < (-(starRingEnd ℂ z)).im
  have : 0 < z.im := hz
  simpa using this

/-- The reflection `z ↦ -conj z` maps `𝓝[ℍ] (-x)` to `𝓝[ℍ] x`. -/
theorem tendsto_neg_conj (x : ℝ) :
    Tendsto (fun z : ℂ ↦ -(starRingEnd ℂ z)) (𝓝[upperHalfPlane] ((-x : ℝ) : ℂ))
      (𝓝[upperHalfPlane] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦
    neg_conj_mem hz⟩
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous fun z : ℂ ↦ -(starRingEnd ℂ z) := by fun_prop
  simpa using this.tendsto ((-x : ℝ) : ℂ)

section BoundaryData

variable {c : ℝ} {μ : ℂ → ℂ}

/-- `μ(z) → μ(x + i0)` as `z → x` in `ℍ`. -/
theorem BoundaryData.tendsto (h : BoundaryData c μ) (x : ℝ) :
    Tendsto μ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue μ x)) := by
  obtain ⟨L, hL, -⟩ := h.exists_tendsto x
  exact MainAssemblyAux.tendsto_boundaryValue ⟨L, hL⟩

/-- The boundary function of `μ` is continuous. -/
theorem BoundaryData.continuous (h : BoundaryData c μ) : Continuous (boundaryValue μ) :=
  MainAssemblyAux.continuous_boundaryValue fun x ↦ by
    obtain ⟨L, hL, -⟩ := h.exists_tendsto x
    exact ⟨L, hL⟩

/-- `μ(x + i0)` is real for `|x| ≥ c`. -/
theorem BoundaryData.im_eq_zero (h : BoundaryData c μ) {x : ℝ} (hx : c ≤ |x|) :
    (boundaryValue μ x).im = 0 := by
  obtain ⟨L, hL, h0, -⟩ := h.exists_tendsto x
  rw [boundaryValue_eq_of_tendsto hL]
  exact h0 hx

/-- `Im μ(x + i0) > 0` for `|x| < c`. -/
theorem BoundaryData.im_pos (h : BoundaryData c μ) {x : ℝ} (hx : |x| < c) :
    0 < (boundaryValue μ x).im := by
  obtain ⟨L, hL, -, h1⟩ := h.exists_tendsto x
  rw [boundaryValue_eq_of_tendsto hL]
  exact h1 hx

/-- `Im μ(x + i0) ≥ 0`. -/
theorem BoundaryData.im_boundaryValue_nonneg (h : BoundaryData c μ) (x : ℝ) :
    0 ≤ (boundaryValue μ x).im := by
  rcases lt_or_ge |x| c with hx | hx
  · exact (h.im_pos hx).le
  · exact (h.im_eq_zero hx).ge

/-- `μ(-x + i0) = -conj μ(x + i0)`. -/
theorem BoundaryData.boundaryValue_neg (h : BoundaryData c μ) (x : ℝ) :
    boundaryValue μ (-x) = -(starRingEnd ℂ (boundaryValue μ x)) := by
  have h1 : Tendsto (fun z ↦ μ (-(starRingEnd ℂ z))) (𝓝[upperHalfPlane] ((-x : ℝ) : ℂ))
      (𝓝 (boundaryValue μ x)) := (h.tendsto x).comp (tendsto_neg_conj x)
  have h2 : Tendsto (fun z ↦ -(starRingEnd ℂ (μ (-(starRingEnd ℂ z)))))
      (𝓝[upperHalfPlane] ((-x : ℝ) : ℂ)) (𝓝 (-(starRingEnd ℂ (boundaryValue μ x)))) :=
    ((continuous_conj.tendsto _).comp h1).neg
  refine boundaryValue_eq_of_tendsto (h2.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ ?_))
  have h3 := h.neg_conj _ (neg_conj_mem hz)
  rw [map_neg, Complex.conj_conj, neg_neg] at h3
  rw [h3]

/-- `Im μ(· + i0)` is even. -/
theorem BoundaryData.im_boundaryValue_neg (h : BoundaryData c μ) (x : ℝ) :
    (boundaryValue μ (-x)).im = (boundaryValue μ x).im := by
  rw [h.boundaryValue_neg]
  simp

end BoundaryData

/-- The Herglotz kernel `1/(t - z) - t/(1 + t²)`. -/
def herglotzKernel (z : ℂ) (t : ℝ) : ℂ := 1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)

/-- `|t/(1 + t²)| ≤ 1`. -/
theorem norm_ofReal_div_one_add_sq_le (t : ℝ) : ‖(t : ℂ) / (1 + (t : ℂ) ^ 2)‖ ≤ 1 := by
  have e : (t : ℂ) / (1 + (t : ℂ) ^ 2) = ((t / (1 + t ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (|t| - 1), sq_abs t]

/-- Uniform bound for the Herglotz kernel: if `t ≤ c < s` and `|z - s| ≤ (s - c)/2`, then
`|1/(t - z) - t/(1 + t²)| ≤ 2/(s - c) + 1`. -/
theorem norm_herglotzKernel_le {c s t : ℝ} {z : ℂ} (hcs : c < s) (ht : t ≤ c)
    (hz : ‖z - s‖ ≤ (s - c) / 2) : ‖herglotzKernel z t‖ ≤ 2 / (s - c) + 1 := by
  have hd : 0 < s - c := sub_pos.2 hcs
  have h1 : (s - c) / 2 ≤ ‖(t : ℂ) - z‖ := by
    have e : (t : ℂ) - z = ((t - s : ℝ) : ℂ) - (z - s) := by push_cast; ring
    have h2 : ‖((t - s : ℝ) : ℂ)‖ = s - t := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    have h3 := norm_sub_norm_le ((t - s : ℝ) : ℂ) (z - s)
    rw [e]
    linarith
  have h4 : ‖1 / ((t : ℂ) - z)‖ ≤ 2 / (s - c) := by
    rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) hd]
    linarith
  exact (norm_sub_le _ _).trans (add_le_add h4 (norm_ofReal_div_one_add_sq_le t))

/-- The integral `∫_{-c}^{c} (m(t)/π) (1/(t - z) - t/(1 + t²)) dt` is continuous at every real
`s > c` (as a function of `z ∈ ℂ`), for `m` continuous. -/
theorem continuousAt_integral_herglotzKernel {c s : ℝ} {m : ℝ → ℝ} (hc : 0 ≤ c) (hcs : c < s)
    (hm : Continuous m) :
    ContinuousAt (fun z : ℂ ↦ ∫ t in (-c)..c, ((m t / Real.pi : ℝ) : ℂ) * herglotzKernel z t)
      (s : ℂ) := by
  have hd : 0 < s - c := sub_pos.2 hcs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hm.continuousOn (s := Icc (-c) c))
  have hI : ∀ t ∈ uIoc (-c) c, t ∈ Icc (-c) c := fun t ht ↦ by
    rw [uIoc_of_le (by linarith)] at ht
    exact ⟨ht.1.le, ht.2⟩
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ M / Real.pi * (2 / (s - c) + 1)) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun z ↦ Measurable.aestronglyMeasurable ?_
    unfold herglotzKernel
    exact (Complex.measurable_ofReal.comp (hm.measurable.div_const _)).mul (by fun_prop)
  · filter_upwards [Metric.closedBall_mem_nhds (s : ℂ) (half_pos hd)] with z hz
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht' := hI t ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
    have h1 : |m t| ≤ M := by simpa using hM t ht'
    have h2 := norm_herglotzKernel_le hcs ht'.2 hz
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
    gcongr
  · refine Eventually.of_forall fun t ht ↦ ?_
    have ht' := hI t ht
    have hne : (t : ℂ) - (s : ℂ) ≠ 0 := by
      rw [← ofReal_sub, ofReal_ne_zero]
      linarith [ht'.2]
    unfold herglotzKernel
    exact continuousAt_const.mul (((continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) hne)).sub continuousAt_const)

/-- At a real point `s > c`, the integral of the Herglotz kernel against `m/π` over `[-c, c]`
is the real number `π⁻¹ ∫ m(t)/(t - s) dt - ∫ (m(t)/π) t/(1 + t²) dt`. -/
theorem integral_herglotzKernel_ofReal {c s : ℝ} {m : ℝ → ℝ} (hc : 0 ≤ c) (hcs : c < s)
    (hm : Continuous m) :
    ∫ t in (-c)..c, ((m t / Real.pi : ℝ) : ℂ) * herglotzKernel (s : ℂ) t =
      ((1 / Real.pi * (∫ t in (-c)..c, m t / (t - s)) -
        ∫ t in (-c)..c, m t / Real.pi * (t / (1 + t ^ 2)) : ℝ) : ℂ) := by
  have e : ∀ t : ℝ, ((m t / Real.pi : ℝ) : ℂ) * herglotzKernel (s : ℂ) t =
      ((1 / Real.pi * (m t / (t - s)) - m t / Real.pi * (t / (1 + t ^ 2)) : ℝ) : ℂ) := fun t ↦ by
    unfold herglotzKernel
    push_cast
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have h1 : IntervalIntegrable (fun t ↦ 1 / Real.pi * (m t / (t - s))) volume (-c) c := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (hm.continuousOn.div
      (by fun_prop) fun t ht ↦ ?_))
    rw [uIcc_of_le (by linarith)] at ht
    exact (sub_neg.2 (ht.2.trans_lt hcs)).ne
  have h2 : IntervalIntegrable (fun t ↦ m t / Real.pi * (t / (1 + t ^ 2))) volume (-c) c := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact (hm.div_const _).mul (continuous_id.div (by fun_prop) fun t ↦ by positivity)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]

/-- If `a + (b - 1) s_n → 0` along a sequence `s_n → ∞`, then `b = 1` and `a = 0`. -/
theorem eq_one_and_eq_zero_of_tendsto {a b : ℝ} {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (h : Tendsto (fun n ↦ a + (b - 1) * s n) atTop (𝓝 0)) : b = 1 ∧ a = 0 := by
  have hb : b = 1 := by
    by_contra hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · exact not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_add_const_left _ a
        (hs.const_mul_atTop_of_neg (sub_neg.2 hlt))) 0 h
    · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_add_const_left _ a
        (hs.const_mul_atTop (sub_pos.2 hgt))) 0 h
  refine ⟨hb, ?_⟩
  subst hb
  simp only [sub_self, zero_mul, add_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- **The Herglotz data from the boundary behaviour of `μ_p`** (§9, tex 1323–1329). Let `μ` be a
holomorphic self-map of `ℍ` with the boundary behaviour `BoundaryData c μ`, `c = 1/p - 1/2 ≥ 0`,
such that `μ(z) → τ_n` as `z → s_n = n + c` in `ℍ` (`n ≥ 1`) and `τ_n - s_n → 0`. Then
`m = Im μ(· + i0)` is a Herglotz density for the zeros:
`τ_n = s_n + π⁻¹ ∫_{-c}^{c} m(x)/(x - s_n) dx`. -/
theorem herglotzZeroData_of_boundaryData {p : ℝ} {τ : ℕ → ℝ} {μ : ℂ → ℂ}
    (hH : HerglotzRepresentationInput) (hSt : StieltjesInversionInput)
    (hc : 0 ≤ herglotzHalfWidth p) (hμ : BoundaryData (herglotzHalfWidth p) μ)
    (hτ : ∀ n : ℕ, 1 ≤ n →
      Tendsto μ (𝓝[upperHalfPlane] ((referenceZero p n : ℝ) : ℂ)) (𝓝 (τ n : ℂ)))
    (hasym : Tendsto (fun n : ℕ ↦ τ n - referenceZero p n) atTop (𝓝 0)) :
    HerglotzZeroData p τ (fun x ↦ (boundaryValue μ x).im) := by
  set c := herglotzHalfWidth p
  set m : ℝ → ℝ := fun x ↦ (boundaryValue μ x).im
  have hmc : Continuous m := continuous_im.comp hμ.continuous
  have hm0 : ∀ x, c ≤ |x| → m x = 0 := fun x hx ↦ hμ.im_eq_zero hx
  have hmnn : ∀ x, 0 ≤ m x := hμ.im_boundaryValue_nonneg
  have hπ := Real.pi_pos
  obtain ⟨a, b, ν, -, hint, hF⟩ := hH μ hμ.differentiableOn hμ.im_nonneg
  -- the Stieltjes inversion formula identifies the measure
  set g : ℝ → ENNReal := fun x ↦ ENNReal.ofReal (m x / Real.pi) with hg
  have hlim : ∀ x : ℝ, Tendsto (fun z ↦ (μ z).im) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (m x)) :=
    fun x ↦ (continuous_im.tendsto _).comp (hμ.tendsto x)
  have hν : ν = volume.withDensity g := by
    have h1 : ∀ k : ℕ, ν.restrict (Ioo (-((k : ℝ) + 1)) (k + 1)) =
        (volume.withDensity g).restrict (Ioo (-((k : ℝ) + 1)) (k + 1)) := fun k ↦ by
      rw [restrict_withDensity measurableSet_Ioo]
      exact hSt a b ν μ _ _ m hint hF hmc.continuousOn fun x _ ↦ hlim x
    have h2 : (⋃ k : ℕ, Ioo (-((k : ℝ) + 1)) (k + 1)) = univ := by
      refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
      obtain ⟨k, hk⟩ := exists_nat_gt |x|
      exact ⟨k, by rw [mem_Ioo, ← abs_lt]; linarith⟩
    have h3 := Measure.restrict_iUnion_congr.2 h1
    rwa [h2, Measure.restrict_univ, Measure.restrict_univ] at h3
  have hgmeas : Measurable g := (hmc.measurable.div_const _).ennreal_ofReal
  -- the representation on `ℍ` with the density `m/π` on `[-c, c]`
  set J : ℂ → ℂ := fun z ↦ ∫ t in (-c)..c, ((m t / Real.pi : ℝ) : ℂ) * herglotzKernel z t
    with hJdef
  have hJ : ∀ z ∈ upperHalfPlane, μ z = a + b * z + J z := by
    intro z hz
    rw [hF z hz, hν, integral_withDensity_eq_integral_toReal_smul hgmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    have e : ∀ t : ℝ, (g t).toReal • (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) =
        ((m t / Real.pi : ℝ) : ℂ) * herglotzKernel z t := fun t ↦ by
      rw [Complex.real_smul, hg, ENNReal.toReal_ofReal (div_nonneg (hmnn t) hπ.le)]
      rfl
    simp_rw [e]
    rw [hJdef]
    beta_reduce
    rw [intervalIntegral.integral_of_le (by linarith : -c ≤ c)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have ht' : c ≤ |t| := by
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      exact ht ⟨hlt.1, hlt.2.le⟩
    rw [hm0 t ht']
    simp
  -- evaluation at the points `s_n`
  set I₁ : ℝ → ℝ := fun s ↦ ∫ t in (-c)..c, m t / (t - s)
  set I₂ : ℝ := ∫ t in (-c)..c, m t / Real.pi * (t / (1 + t ^ 2))
  have hsn : ∀ n : ℕ, referenceZero p n = n + c := ZeroExpansionAux.referenceZero_eq p
  have hval : ∀ n : ℕ, 1 ≤ n →
      τ n = a + b * referenceZero p n + (1 / Real.pi * I₁ (referenceZero p n) - I₂) := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcs : c < referenceZero p n := by rw [hsn]; linarith
    have hcont : Tendsto (fun z : ℂ ↦ a + b * z + J z)
        (𝓝[upperHalfPlane] ((referenceZero p n : ℝ) : ℂ))
        (𝓝 (a + b * (referenceZero p n : ℝ) + J (referenceZero p n : ℝ))) :=
      (((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.add
        (continuousAt_integral_herglotzKernel hc hcs hmc)).tendsto).mono_left nhdsWithin_le_nhds
    have hμlim : Tendsto μ (𝓝[upperHalfPlane] ((referenceZero p n : ℝ) : ℂ))
        (𝓝 (a + b * (referenceZero p n : ℝ) + J (referenceZero p n : ℝ))) :=
      hcont.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hJ z hz).symm)
    have := nhdsWithin_upperHalfPlane_neBot (referenceZero p n)
    have heq := tendsto_nhds_unique (hτ n hn) hμlim
    rw [hJdef] at heq
    beta_reduce at heq
    rw [integral_herglotzKernel_ofReal hc hcs hmc] at heq
    exact_mod_cast heq
  -- the constants: `b = 1` and `a - I₂ = 0`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hmc.continuousOn (s := Icc (-c) c))
  have hI₁b : ∀ n : ℕ, 1 ≤ n → ‖1 / Real.pi * I₁ (referenceZero p n)‖ ≤
      1 / Real.pi * (M * (2 * c)) / n := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 : ‖I₁ (referenceZero p n)‖ ≤ M / n * |c - -c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [uIoc_of_le (by linarith)] at ht
      have hMt : |m t| ≤ M := by simpa using hM t ⟨ht.1.le, ht.2⟩
      have hM0 : 0 ≤ M := (abs_nonneg _).trans hMt
      have hts : (n : ℝ) ≤ |t - referenceZero p n| := by
        rw [hsn, abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.2]
      rw [Real.norm_eq_abs, abs_div]
      exact div_le_div₀ hM0 hMt hn0 hts
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    calc 1 / Real.pi * ‖I₁ (referenceZero p n)‖
        ≤ 1 / Real.pi * (M / n * |c - -c|) := by gcongr
      _ = 1 / Real.pi * (M * (2 * c)) / n := by
          rw [show c - -c = 2 * c by ring, abs_of_nonneg (by linarith)]
          ring
  have hI₁lim : Tendsto (fun n : ℕ ↦ 1 / Real.pi * I₁ (referenceZero p n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ 1 / Real.pi * (M * (2 * c)) / n) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1 / Real.pi * (M * (2 * c))))
    filter_upwards [eventually_ge_atTop 1] with n hn using hI₁b n hn
  have hlimA : Tendsto (fun n : ℕ ↦ (a - I₂) + (b - 1) * referenceZero p n) atTop (𝓝 0) := by
    have h := hasym.sub hI₁lim
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hval n hn]
    ring
  obtain ⟨hb1, ha0⟩ :=
    eq_one_and_eq_zero_of_tendsto (ZeroExpansionAux.tendsto_referenceZero p) hlimA
  refine ⟨hmc.continuousOn, hμ.im_boundaryValue_neg, fun x hx ↦ hμ.im_pos (abs_lt.2 hx),
    fun n hn ↦ ?_⟩
  rw [hval n hn, hb1]
  linarith

end PWExtremals.IntegerCaseHerglotzAux
