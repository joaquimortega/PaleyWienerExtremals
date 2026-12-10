/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.Herglotz
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# The Stieltjes inversion formula from Tau Ceti

Proof of the external input `StieltjesInversionInput` (Stieltjes inversion formula, used in
`ZeroExpansion` for §9) from the Tau Ceti theorem
`MeasureTheory.tendsto_intervalIntegral_im_resolventTransform`: for a finite measure `ν` on `ℝ`
and `c < d`, `π⁻¹ ∫_c^d Im m_ν(x + iη) dx → ν (c, d) + (ν {c} + ν {d}) / 2` as `η → 0⁺`, where
`m_ν = MeasureTheory.resolventTransform ν` is the Cauchy transform `∫ dν(t)/(t - z)`.

The measure `μ` of the input is only locally finite (`∫ dμ/(1 + t²) < ∞`), and `F` is only known
through its representation on `ℍ`. The proof localizes:

1. `Im F(x + iy) = b y + ∫ y/((t - x)² + y²) dμ(t)` on `ℍ` (`im_eq_add_integral`).
2. With `K = [α - 1, β + 1]` and `ν = μ|_K` (a finite measure), the part of the Poisson integral
   outside `K` is `O(y)` uniformly for `x ∈ [α, β]`, so
   `|Im m_ν(x + iy) - Im F(x + iy)| ≤ L y` (`abs_im_resolventTransform_sub_le`, with Tau Ceti's
   `MeasureTheory.im_resolventTransform` for the Poisson integral of `ν`).
3. The boundary limits of `Im F` are uniform on the compact `[α, β]`
   (`tendstoUniformlyOn_im`), hence `Im m_ν(· + iy) → m` uniformly on `[α, β]`, and the
   interval integrals converge. Uniqueness of limits against the Tau Ceti theorem gives
   `μ (c, d) + (μ {c} + μ {d}) / 2 = π⁻¹ ∫_c^d m` for `α ≤ c < d ≤ β` (`stieltjes_identity`).
4. Boundedness of `m` kills the atoms in `(α, β)`, `m ≥ 0` on `[α, β]`, and the two measures
   agree on every compact interval inside `(α, β)`, hence on `(α, β)`.

The vanishing theorem `TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add` is not used: its
hypotheses concern the values of `F` on the real axis, which the input leaves unspecified.

## Main results

* `LiteratureStieltjesAux.stieltjes_identity`: the inversion identity on subintervals.
* `stieltjesInversionInput_holds`: `StieltjesInversionInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureStieltjesAux

open LiteratureHerglotzAux

/-- The Herglotz representation `F = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ` on `ℍ`, as in
`StieltjesInversionInput`. -/
def HasHerglotzRep (a b : ℝ) (μ : Measure ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    F z = a + b * z + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ

/-- The boundary limits `Im F(z) → m x` as `z → x` inside `ℍ`, for every `x ∈ [α, β]`, as in
`StieltjesInversionInput`. -/
def HasBoundaryLimit (F : ℂ → ℂ) (m : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ x ∈ Icc α β, Tendsto (fun z ↦ (F z).im) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (m x))

/-- The imaginary part of the Herglotz integrand is the Poisson kernel
`Im z / ((t - Re z)² + (Im z)²)`. -/
theorem im_herglotzIntegrand (z : ℂ) (t : ℝ) :
    (herglotzIntegrand z t).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  have h : (t : ℂ) / (1 + (t : ℂ) ^ 2) = ((t / (1 + t ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [herglotzIntegrand, sub_im, h, ofReal_im, sub_zero, one_div, inv_im]
  simp only [sub_im, ofReal_im, zero_sub, neg_neg, normSq_apply, sub_re, ofReal_re]
  ring

/-- The Poisson kernel at a point of `ℍ` is integrable against `μ` when `∫ dμ/(1 + t²) < ∞`. -/
theorem integrable_poisson {μ : Measure ℝ} (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    Integrable (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2)) μ :=
  (integrable_herglotzIntegrand hμ hz).im.congr (.of_forall fun t ↦ im_herglotzIntegrand z t)

/-- On `ℍ`, `Im F(z) = b Im z + ∫ Im z/((t - Re z)² + (Im z)²) dμ(t)`. -/
theorem im_eq_add_integral {μ : Measure ℝ} {a b : ℝ} {F : ℂ → ℂ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (F z).im = b * z.im + ∫ t, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  have h1 : (∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ).im =
      ∫ t, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
    have h := integral_im (integrable_herglotzIntegrand hμ hz)
    simp only [RCLike.im_to_complex, im_herglotzIntegrand] at h
    exact h.symm
  rw [hrep z hz, add_im, add_im, h1]
  simp

/-- A compact interval has finite `μ`-measure when `∫ dμ/(1 + t²) < ∞`. -/
theorem measure_Icc_lt_top {μ : Measure ℝ} (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ)
    (c d : ℝ) : μ (Icc c d) < ⊤ := by
  have hε : (0 : ℝ) < 1 / (1 + (c ^ 2 + d ^ 2)) := by positivity
  refine (measure_mono fun t ht ↦ ?_).trans_lt (hμ.measure_norm_ge_lt_top hε)
  have ht2 : t ^ 2 ≤ c ^ 2 + d ^ 2 := by
    rcases le_total 0 t with h | h
    · nlinarith [ht.2, sq_nonneg c]
    · nlinarith [ht.1, sq_nonneg d]
  change 1 / (1 + (c ^ 2 + d ^ 2)) ≤ ‖1 / (1 + t ^ 2)‖
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Uniform boundary values.** If `Im F(z) → m x` as `z → x` inside `ℍ` for every `x` of a
compact set `s` on which `m` is continuous, then `Im F(x + iy) → m x` uniformly on `s` as
`y → 0⁺`. -/
theorem tendstoUniformlyOn_im {F : ℂ → ℂ} {m : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hm : ContinuousOn m s)
    (hF : ∀ x ∈ s, Tendsto (fun z ↦ (F z).im) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (m x))) :
    TendstoUniformlyOn (fun (y x : ℝ) ↦ (F (x + y * I)).im) m (𝓝[>] 0) s := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hpath : Tendsto (fun q : ℝ × ℝ ↦ (q.2 : ℂ) + q.1 * I) (𝓝[>] 0 ×ˢ 𝓝[s] x)
      (𝓝[upperHalfPlane] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun q : ℝ × ℝ ↦ (q.2 : ℂ) + q.1 * I := by fun_prop
      have h0 := hc.tendsto ((0 : ℝ), x)
      simp only [ofReal_zero, zero_mul, add_zero] at h0
      refine h0.mono_left ?_
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
    · refine (Filter.Eventually.prod_inl self_mem_nhdsWithin (𝓝[s] x)).mono fun q hq ↦ ?_
      change 0 < ((q.2 : ℂ) + q.1 * I).im
      simpa using hq
  have h1 : Tendsto (fun q : ℝ × ℝ ↦ m q.2) (𝓝[>] 0 ×ˢ 𝓝[s] x) (𝓝 (m x)) :=
    (hm x hx).tendsto.comp tendsto_snd
  exact (h1.prodMk_nhds ((hF x hx).comp hpath)).mono_right (nhds_le_uniformity (m x))

/-- The Poisson kernel at `x + iy`, `x ∈ [α, β]`, is at most `C y/(1 + t²)` for `t` outside
`[α - 1, β + 1]`, with `C = 3 + 2 (α² + β²)`. -/
theorem poisson_le_of_notMem {α β x t y : ℝ} (hx : x ∈ Icc α β)
    (ht : t ∉ Icc (α - 1) (β + 1)) (hy : 0 < y) :
    y / ((t - x) ^ 2 + y ^ 2) ≤ (3 + 2 * (α ^ 2 + β ^ 2)) * y * (1 / (1 + t ^ 2)) := by
  have hd : 1 ≤ (t - x) ^ 2 := by
    rcases not_and_or.1 ht with h | h
    · nlinarith [hx.1, not_le.1 h]
    · nlinarith [hx.2, not_le.1 h]
  have hx2 : x ^ 2 ≤ α ^ 2 + β ^ 2 := by
    rcases le_total 0 x with h | h
    · nlinarith [hx.2, sq_nonneg α]
    · nlinarith [hx.1, sq_nonneg β]
  have hR : 0 ≤ α ^ 2 + β ^ 2 := by positivity
  have key : 1 + t ^ 2 ≤ (3 + 2 * (α ^ 2 + β ^ 2)) * ((t - x) ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (t - 2 * x), mul_le_mul_of_nonneg_left hd hR, sq_nonneg y]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key hy.le]

/-- **Localization.** For `x ∈ [α, β]` and `y > 0`, the Cauchy transform of `μ|_K`,
`K = [α - 1, β + 1]`, has imaginary part within `L y` of `Im F(x + iy)`, where
`L = |b| + (3 + 2 (α² + β²)) ∫ dμ/(1 + t²)`. Tau Ceti's `MeasureTheory.im_resolventTransform`
writes `Im m_ν` as the Poisson integral over `K`; the Poisson integral over `ℝ \ K` is `O(y)`. -/
theorem abs_im_resolventTransform_sub_le {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    [IsFiniteMeasure (μ.restrict (Icc (α - 1) (β + 1)))] {x y : ℝ} (hx : x ∈ Icc α β)
    (hy : 0 < y) :
    |(resolventTransform (μ.restrict (Icc (α - 1) (β + 1))) (x + y * I)).im -
        (F (x + y * I)).im| ≤
      (|b| + (3 + 2 * (α ^ 2 + β ^ 2)) * ∫ t, 1 / (1 + t ^ 2) ∂μ) * y := by
  set K := Icc (α - 1) (β + 1)
  set C := 3 + 2 * (α ^ 2 + β ^ 2)
  set J := ∫ t, 1 / (1 + t ^ 2) ∂μ
  set z : ℂ := x + y * I with hzdef
  have hzre : z.re = x := by simp [hzdef]
  have hzim : z.im = y := by simp [hzdef]
  have hz : z ∈ upperHalfPlane := by
    change 0 < z.im
    rw [hzim]
    exact hy
  have hP := integrable_poisson hμ hz
  have hF := im_eq_add_integral hμ hrep hz
  have hR : (resolventTransform (μ.restrict K) z).im =
      ∫ t in K, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := im_resolventTransform
  have hsplit := integral_add_compl (s := K) measurableSet_Icc hP
  have hout0 : 0 ≤ ∫ t in Kᶜ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ := by
    refine setIntegral_nonneg measurableSet_Icc.compl fun t _ ↦ ?_
    rw [hzim]
    exact div_nonneg hy.le (by positivity)
  have hout1 : ∫ t in Kᶜ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ ≤ C * y * J := by
    calc ∫ t in Kᶜ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂μ
        ≤ ∫ t in Kᶜ, C * y * (1 / (1 + t ^ 2)) ∂μ := by
          refine setIntegral_mono_on hP.integrableOn (hμ.const_mul _).integrableOn
            measurableSet_Icc.compl fun t ht ↦ ?_
          rw [hzre, hzim]
          exact poisson_le_of_notMem hx ht hy
      _ = C * y * ∫ t in Kᶜ, 1 / (1 + t ^ 2) ∂μ := integral_const_mul _ _
      _ ≤ C * y * J := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_le_integral hμ (.of_forall fun t ↦ by positivity)
  have hb' : b * z.im = b * y := by rw [hzim]
  rw [hR, hF, ← hsplit, abs_le]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) hy.le,
      mul_le_mul_of_nonneg_right (neg_abs_le b) hy.le]

/-- The Cauchy transform of a finite measure is continuous along every horizontal line off the
real axis (Tau Ceti's Lipschitz bound `MeasureTheory.norm_resolventTransform_sub_le`). -/
theorem continuous_resolventTransform_horizontal (ν : Measure ℝ) [IsFiniteMeasure ν] {y : ℝ}
    (hy : y ≠ 0) : Continuous fun x : ℝ ↦ resolventTransform ν (x + y * I) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (ν.real univ / (|y| * |y|))) fun x x' ↦ ?_).continuous
  have hyz : ((x : ℂ) + y * I).im ≠ 0 := by simpa using hy
  have hyz' : ((x' : ℂ) + y * I).im ≠ 0 := by simpa using hy
  have h := norm_resolventTransform_sub_le (μ := ν) hyz hyz'
  have hsub : (x : ℂ) + y * I - (x' + y * I) = ((x - x' : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, norm_real, Real.norm_eq_abs] at h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at h
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  calc ‖resolventTransform ν (x + y * I) - resolventTransform ν (x' + y * I)‖
      ≤ |x - x'| / (|y| * |y|) * ν.real univ := h
    _ = ν.real univ / (|y| * |y|) * |x - x'| := by ring

/-- Uniform convergence on `[c, d]` passes to the interval integrals. -/
theorem tendsto_intervalIntegral_of_forall_abs_lt {G : ℝ → ℝ → ℝ} {m : ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hG : ∀ᶠ y in 𝓝[>] (0 : ℝ), IntervalIntegrable (G y) volume c d)
    (hm : IntervalIntegrable m volume c d)
    (hconv : ∀ ε > 0, ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc c d, |G y x - m x| < ε) :
    Tendsto (fun y ↦ ∫ x in c..d, G y x) (𝓝[>] 0) (𝓝 (∫ x in c..d, m x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (d - c + 1) := div_pos hε (by linarith)
  filter_upwards [hconv _ hε', hG] with y hy hGy
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hGy hm]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε / (d - c + 1)) fun x hx ↦ ?_) ?_
  · have hx' : x ∈ Icc c d := by
      rw [uIoc_of_le hcd] at hx
      exact Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs]
    exact (hy x hx').le
  · rw [abs_of_nonneg (by linarith : 0 ≤ d - c), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith

/-- `Im m_ν(x + iy) → m x` uniformly on `[α, β]`, for the localized measure
`ν = μ|_[α - 1, β + 1]`. -/
theorem eventually_abs_im_resolventTransform_sub_lt {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ}
    {m : ℝ → ℝ} (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ)
    (hrep : HasHerglotzRep a b μ F) (hm : ContinuousOn m (Icc α β))
    (hlim : HasBoundaryLimit F m α β) [IsFiniteMeasure (μ.restrict (Icc (α - 1) (β + 1)))]
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ x ∈ Icc α β,
      |(resolventTransform (μ.restrict (Icc (α - 1) (β + 1))) (x + y * I)).im - m x| < ε := by
  set L := |b| + (3 + 2 * (α ^ 2 + β ^ 2)) * ∫ t, 1 / (1 + t ^ 2) ∂μ with hL
  have hU := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_im isCompact_Icc hm hlim)
    (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (ε / 2 / (L + 1)) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hU, hsmall] with y hyU hy x hx
  have h1 := hyU x hx
  have h2 := abs_im_resolventTransform_sub_le hμ hrep hx hy.1
  rw [← hL] at h2
  have hLy : L * y < ε / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < L + 1)).1 hy.2
    nlinarith [hy.1]
  rw [Real.dist_eq, abs_sub_comm] at h1
  calc |(resolventTransform (μ.restrict (Icc (α - 1) (β + 1))) (x + y * I)).im - m x|
      ≤ |(resolventTransform (μ.restrict (Icc (α - 1) (β + 1))) (x + y * I)).im -
          (F (x + y * I)).im| + |(F (x + y * I)).im - m x| := abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Stieltjes inversion on subintervals.** For `α ≤ c < d ≤ β`,
`μ (c, d) + (μ {c} + μ {d}) / 2 = π⁻¹ ∫_c^d m`. Proof: Tau Ceti's
`MeasureTheory.tendsto_intervalIntegral_im_resolventTransform` for the localized finite measure,
compared with the uniform boundary values. -/
theorem stieltjes_identity {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ} {m : ℝ → ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    (hm : ContinuousOn m (Icc α β)) (hlim : HasBoundaryLimit F m α β) {c d : ℝ} (hc : α ≤ c)
    (hcd : c < d) (hd : d ≤ β) :
    μ.real (Ioo c d) + (μ.real {c} + μ.real {d}) / 2 =
      Real.pi⁻¹ * ∫ x in c..d, m x := by
  set K := Icc (α - 1) (β + 1)
  have : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 (measure_Icc_lt_top hμ _ _).ne
  have hT := tendsto_intervalIntegral_im_resolventTransform (μ := μ.restrict K) hcd
  have hsub : Icc c d ⊆ Icc α β := Icc_subset_Icc hc hd
  have hG : ∀ᶠ y : ℝ in 𝓝[>] 0,
      IntervalIntegrable (fun x : ℝ ↦ (resolventTransform (μ.restrict K) (x + y * I)).im)
        volume c d :=
    eventually_nhdsWithin_of_forall fun y hy ↦
      (continuous_im.comp (continuous_resolventTransform_horizontal _
        (ne_of_gt (show (0 : ℝ) < y from hy)))).intervalIntegrable c d
  have hconv : ∀ ε > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ x ∈ Icc c d,
      |(resolventTransform (μ.restrict K) (x + y * I)).im - m x| < ε := fun ε hε ↦
    (eventually_abs_im_resolventTransform_sub_lt hμ hrep hm hlim hε).mono
      fun y hy x hx ↦ hy x (hsub hx)
  have hT2 := (tendsto_intervalIntegral_of_forall_abs_lt hcd.le hG
    ((hm.mono hsub).intervalIntegrable_of_Icc hcd.le) hconv).const_mul Real.pi⁻¹
  have heq := tendsto_nhds_unique hT hT2
  have hIoo : Ioo c d ⊆ K := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcK : {c} ⊆ K := singleton_subset_iff.2 ⟨by linarith, by linarith⟩
  have hdK : {d} ⊆ K := singleton_subset_iff.2 ⟨by linarith, by linarith⟩
  rw [measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.2 hIoo,
    measureReal_restrict_apply (measurableSet_singleton c), inter_eq_left.2 hcK,
    measureReal_restrict_apply (measurableSet_singleton d), inter_eq_left.2 hdK] at heq
  exact heq

/-- The boundary values are nonnegative: `m x = lim (Im F(x + iy) - b y) ≥ 0`. -/
theorem nonneg_of_hasBoundaryLimit {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ} {m : ℝ → ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    (hlim : HasBoundaryLimit F m α β) {x : ℝ} (hx : x ∈ Icc α β) : 0 ≤ m x := by
  have h1 := tendsto_vertical_of_tendsto_nhdsWithin (hlim x hx)
  have hb : Tendsto (fun y : ℝ ↦ b * y) (𝓝[>] 0) (𝓝 (b * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := h1.sub hb
  rw [mul_zero, sub_zero] at h2
  refine ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have hy' : (0 : ℝ) < y := hy
  have hz : (x : ℂ) + y * I ∈ upperHalfPlane := by
    change 0 < ((x : ℂ) + y * I).im
    simpa using hy'
  rw [im_eq_add_integral hμ hrep hz]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, add_re, mul_re, sub_zero, add_sub_cancel_left]
  exact integral_nonneg fun t ↦ div_nonneg hy'.le (by positivity)

/-- `μ` has no atoms in `(α, β)`: by the inversion identity,
`μ {c} / 2 ≤ π⁻¹ ∫_c^d m ≤ π⁻¹ M (d - c)` for every `d ∈ (c, β)`. -/
theorem measure_singleton_eq_zero {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ} {m : ℝ → ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    (hm : ContinuousOn m (Icc α β)) (hlim : HasBoundaryLimit F m α β) {c : ℝ}
    (hc : c ∈ Ioo α β) : μ {c} = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  have key : ∀ d ∈ Ioo c β, μ.real {c} ≤ 2 * (Real.pi⁻¹ * (M * (d - c))) := by
    intro d hd
    have hid := stieltjes_identity hμ hrep hm hlim hc.1.le hd.1 hd.2.le
    have hint : ∫ x in c..d, m x ≤ M * (d - c) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := m) (a := c) (b := d)
        (C := M) fun x hx ↦ by
          rw [uIoc_of_le hd.1.le] at hx
          exact hM x ⟨by linarith [hc.1, hx.1], by linarith [hd.2, hx.2]⟩
      rw [abs_of_pos (sub_pos.2 hd.1), Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    have h0 : 0 ≤ μ.real (Ioo c d) := measureReal_nonneg
    have h1 : 0 ≤ μ.real {d} := measureReal_nonneg
    have h2 := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 Real.pi_pos.le)
    linarith
  have hlim0 : Tendsto (fun d : ℝ ↦ 2 * (Real.pi⁻¹ * (M * (d - c)))) (𝓝[>] c) (𝓝 0) := by
    have hcont : Continuous fun d : ℝ ↦ 2 * (Real.pi⁻¹ * (M * (d - c))) := by fun_prop
    simpa using (hcont.tendsto c).mono_left nhdsWithin_le_nhds
  have hle : μ.real {c} ≤ 0 :=
    ge_of_tendsto hlim0 (eventually_of_mem (Ioo_mem_nhdsGT hc.2) key)
  have hfin : μ {c} ≠ ⊤ := by
    rw [← Icc_self]
    exact (measure_Icc_lt_top hμ c c).ne
  exact (measureReal_eq_zero_iff hfin).1 (le_antisymm hle measureReal_nonneg)

/-- On a compact interval `[c, d] ⊆ (α, β)`, `μ [c, d] = π⁻¹ ∫_c^d m`. -/
theorem measure_Icc_eq {μ : Measure ℝ} {a b α β : ℝ} {F : ℂ → ℂ} {m : ℝ → ℝ}
    (hμ : Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ) (hrep : HasHerglotzRep a b μ F)
    (hm : ContinuousOn m (Icc α β)) (hlim : HasBoundaryLimit F m α β) {c d : ℝ} (hc : α < c)
    (hcd : c ≤ d) (hd : d < β) :
    μ (Icc c d) = ENNReal.ofReal (Real.pi⁻¹ * ∫ x in c..d, m x) := by
  have hc0 := measure_singleton_eq_zero hμ hrep hm hlim ⟨hc, hcd.trans_lt hd⟩
  have hd0 := measure_singleton_eq_zero hμ hrep hm hlim ⟨hc.trans_le hcd, hd⟩
  rcases hcd.eq_or_lt with rfl | hlt
  · simp [hc0]
  · have hid := stieltjes_identity hμ hrep hm hlim hc.le hlt hd.le
    have hc0' : μ.real {c} = 0 := by simp [measureReal_def, hc0]
    have hd0' : μ.real {d} = 0 := by simp [measureReal_def, hd0]
    have hfin : μ (Ioo c d) ≠ ⊤ :=
      ((measure_mono Ioo_subset_Icc_self).trans_lt (measure_Icc_lt_top hμ c d)).ne
    rw [← measure_congr (Ioo_ae_eq_Icc' hc0 hd0), ← ofReal_measureReal hfin, ← hid, hc0', hd0']
    simp

/-- The measure `m(x)/π dx` of a compact interval, for `m ≥ 0` continuous on it. -/
theorem withDensity_Icc_eq {m : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hm : ContinuousOn m (Icc c d))
    (hm0 : ∀ x ∈ Icc c d, 0 ≤ m x) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (m x / Real.pi)) (Icc c d) =
      ENNReal.ofReal (Real.pi⁻¹ * ∫ x in c..d, m x) := by
  rw [withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (hm.div_const _).integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        div_nonneg (hm0 x hx) Real.pi_pos.le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_div, div_eq_inv_mul]

/-- The open interval `(α, β)` is the increasing union of the compact intervals
`[α + 1/(n + 1), β - 1/(n + 1)]`. -/
theorem Ioo_eq_iUnion_Icc (α β : ℝ) :
    Ioo α β = ⋃ n : ℕ, Icc (α + 1 / ((n : ℝ) + 1)) (β - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_Ioo, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h1) (sub_pos.2 h2))
    refine ⟨n, ?_, ?_⟩ <;>
      linarith [min_le_left (x - α) (β - x), min_le_right (x - α) (β - x)]
  · rintro ⟨n, h1, h2⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    constructor <;> linarith

end LiteratureStieltjesAux

open LiteratureStieltjesAux in
/-- The Stieltjes inversion formula `StieltjesInversionInput` holds unconditionally. Proof: Tau
Ceti's `MeasureTheory.tendsto_intervalIntegral_im_resolventTransform` applied to the finite
measure `μ|_[α - 1, β + 1]`, whose Cauchy transform has the same boundary values of the imaginary
part on `[α, β]` as `F` (up to `O(y)`, `abs_im_resolventTransform_sub_le`); the boundary values
are uniform (`tendstoUniformlyOn_im`), which gives the inversion identity `stieltjes_identity` on
subintervals, and the two measures then agree on every compact interval inside `(α, β)`. -/
theorem stieltjesInversionInput_holds : StieltjesInversionInput := by
  intro a b μ F α β m hμ hrep hm hlim
  rw [← restrict_withDensity measurableSet_Ioo, Ioo_eq_iUnion_Icc, Measure.restrict_iUnion_congr]
  intro n
  set c := α + 1 / ((n : ℝ) + 1)
  set d := β - 1 / ((n : ℝ) + 1)
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hc : α < c := by linarith
  have hd : d < β := by linarith
  have : IsFiniteMeasure (μ.restrict (Icc c d)) :=
    isFiniteMeasure_restrict.2 (measure_Icc_lt_top hμ c d).ne
  refine Measure.ext_of_Icc _ _ fun a' b' _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
    Icc_inter_Icc]
  by_cases h : max a' c ≤ min b' d
  · have hc' : α < max a' c := lt_of_lt_of_le hc (le_max_right _ _)
    have hd' : min b' d < β := lt_of_le_of_lt (min_le_right _ _) hd
    have hsub : Icc (max a' c) (min b' d) ⊆ Icc α β :=
      Icc_subset_Icc hc'.le hd'.le
    rw [measure_Icc_eq hμ hrep hm hlim hc' h hd',
      withDensity_Icc_eq h (hm.mono hsub)
        fun x hx ↦ nonneg_of_hasBoundaryLimit hμ hrep hlim (hsub hx)]
  · rw [Icc_eq_empty h]
    simp

end PWExtremals
