/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Proofs.Theorem11
public import PWExtremals.Proofs.CorrectionLimit
public import PWExtremals.Proofs.CorrectionInHardyLogSin

/-!
# The function `F = G_p log φ_p / z²` on a vertical strip

Helper results for `PWExtremals.Proofs.CorrectionInHardy` (§5.2 of the paper, the claim
`F ∈ H²`, tex lines 774–775). Here `φ` is an even extremal function, real on `ℝ`, and `L` is the
branch of `log φ` on `ℍ` with `L(z) → 0` as `z → 0`.

* Symmetry: `L(-conj z) = conj L(z)` (`logBranch_neg_conj`), hence `Im L(iy) = 0` and
  `‖F(-conj z)‖ = ‖F(z)‖` (`norm_correctionF_neg_conj`).
* Monotonicity: the partial fractions of `φ'/φ` (`HadamardPartialFractionInput`) give
  `Im (φ'/φ) ≤ 0` on `ℍ` (`im_logDeriv_nonpos`), so `x ↦ Im L(x + iy)` is antitone and
  `y ↦ Re L(x + iy) = log |φ(x + iy)|` is monotone. Consequently, on the strip `0 ≤ Re z ≤ K`,
  `|Im L|` is bounded by its values on the line `Re z = K` and
  `log |φ(x)| ≤ Re L(x + iy) ≤ π y`.
* `log² |φ|` is locally integrable on `ℝ` (simple zeros; `lintegral_log_norm_sq_lt_top`).
* `F` is bounded near `0`, `G_p` is bounded on boxes `|Re z| ≤ R`, `0 < Im z ≤ 1`.
* `exists_strip_bound`: the integrals of `|F(x + iy)|²` over `0 ≤ x ≤ K` are bounded uniformly in
  `y > 0`, given a bound for `Im L` on the line `Re z = K`.
-/

@[expose] public noncomputable section

namespace PWExtremals.CorrectionInHardyAux

open MeasureTheory Complex Set Filter Topology
open scoped ENNReal

variable {p : ℝ} {φ L : ℂ → ℂ}

/-! ### Symmetry of the logarithm branch -/

/-- `Re L = log |φ|` on `ℍ`. -/
theorem re_logBranch (hL : IsLogBranch φ L) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (L z).re = Real.log ‖φ z‖ := by
  rw [← hL.exp_eq z hz, Complex.norm_exp, Real.log_exp]

/-- `φ` does not vanish on `ℍ` when it has a logarithm there. -/
theorem ne_zero_of_logBranch (hL : IsLogBranch φ L) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    φ z ≠ 0 := by
  rw [← hL.exp_eq z hz]
  exact Complex.exp_ne_zero _

/-- The reflection `z ↦ -conj z` preserves `ℍ`. -/
theorem neg_conj_mem {z : ℂ} (hz : z ∈ upperHalfPlane) :
    -(starRingEnd ℂ) z ∈ upperHalfPlane := by
  change 0 < (-(starRingEnd ℂ) z).im
  simpa using (show 0 < z.im from hz)

/-- The point `x + iy`, `y > 0`, lies in `ℍ`. -/
theorem add_mul_I_mem (x : ℝ) {y : ℝ} (hy : 0 < y) : (x : ℂ) + y * I ∈ upperHalfPlane := by
  change 0 < ((x : ℂ) + y * I).im
  simpa using hy

/-- For an even `φ`, real on `ℝ`, the branch `L` of `log φ` with `L → 0` at `0` satisfies
`L(-conj z) = conj L(z)` on `ℍ`. -/
theorem logBranch_neg_conj (hL : IsLogBranch φ L) (hev : ∀ z, φ (-z) = φ z)
    (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : L (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (L z) := by
  set D : ℂ → ℂ := fun w ↦ (starRingEnd ℂ) (L (-(starRingEnd ℂ) w)) - L w with hD
  have hLd : ∀ w ∈ upperHalfPlane, DifferentiableAt ℂ L w := fun w hw ↦
    hL.differentiableOn.differentiableAt (isOpen_upperHalfPlane.mem_nhds hw)
  have hdiff : ∀ w ∈ upperHalfPlane, DifferentiableAt ℂ D w := by
    intro w hw
    have hn : DifferentiableAt ℂ (fun v : ℂ ↦ -v) ((starRingEnd ℂ) w) := differentiableAt_id.neg
    have h1 : DifferentiableAt ℂ (fun v ↦ L (-v)) ((starRingEnd ℂ) w) :=
      (hLd _ (neg_conj_mem hw)).comp _ hn
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    have h3 : DifferentiableAt ℂ (fun w ↦ (starRingEnd ℂ) (L (-(starRingEnd ℂ) w))) w := by
      simpa [Function.comp_def] using h2
    exact h3.sub (hLd w hw)
  have hexp : ∀ w ∈ upperHalfPlane, Complex.exp (D w) = 1 := by
    intro w hw
    have hφw : φ w ≠ 0 := ne_zero_of_logBranch hL hw
    simp only [hD]
    rw [Complex.exp_sub, Complex.exp_conj, hL.exp_eq _ (neg_conj_mem hw), hL.exp_eq w hw, hev,
      hconj, div_self hφw]
  have hderiv : ∀ w ∈ upperHalfPlane, deriv D w = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun v ↦ Complex.exp (D v)) (Complex.exp (D w) * deriv D w) w :=
      (hdiff w hw).hasDerivAt.cexp
    have h2 : HasDerivAt (fun v ↦ Complex.exp (D v)) 0 w := by
      refine (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_upperHalfPlane.mem_nhds hw] with v hv using hexp v hv
    have h3 := h1.unique h2
    rwa [hexp w hw, one_mul] at h3
  have hI : I ∈ upperHalfPlane := by simp [upperHalfPlane]
  have hconst : ∀ w ∈ upperHalfPlane, D w = D I := fun w hw ↦
    isOpen_upperHalfPlane.is_const_of_deriv_eq_zero isPreconnected_upperHalfPlane
      (fun v hv ↦ (hdiff v hv).differentiableWithinAt) (fun v hv ↦ hderiv v hv) hw hI
  have hlim : Tendsto (fun ε : ℝ ↦ D ((ε : ℂ) * I)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := hL.tendsto_zero.comp tendsto_ofReal_mul_I_nhdsWithin
    have h2 := ((Complex.continuous_conj.tendsto 0).comp h1).sub h1
    simp only [map_zero, sub_zero] at h2
    refine h2.congr fun ε ↦ ?_
    simp [hD]
  have hD0 : D I = 0 := by
    refine tendsto_nhds_unique (Tendsto.congr' ?_ tendsto_const_nhds) hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hconst _ (ofReal_mul_I_mem_upperHalfPlane hε)).symm
  have h := hconst z hz
  rw [hD0] at h
  have h' := sub_eq_zero.1 h
  rw [← h', Complex.conj_conj]

/-- `L` is real on the positive imaginary axis. -/
theorem im_logBranch_mul_I (hL : IsLogBranch φ L) (hev : ∀ z, φ (-z) = φ z)
    (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z) {y : ℝ} (hy : 0 < y) :
    (L ((y : ℂ) * I)).im = 0 := by
  have h := logBranch_neg_conj hL hev hconj (ofReal_mul_I_mem_upperHalfPlane hy)
  have e : -(starRingEnd ℂ) ((y : ℂ) * I) = (y : ℂ) * I := by simp
  rw [e] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- `‖F(-conj z)‖ = ‖F(z)‖` on `ℍ`, for `F = G_p L / z²`. -/
theorem norm_correctionF_neg_conj (hL : IsLogBranch φ L) (hev : ∀ z, φ (-z) = φ z)
    (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z) {z : ℂ}
    (hz : z ∈ upperHalfPlane) :
    ‖correctionF p φ L (-(starRingEnd ℂ) z)‖ = ‖correctionF p φ L z‖ := by
  have hG := cauchyG_neg_conj (p := p) (φ := φ) (fun x ↦ by rw [hev]) z
  unfold correctionF
  rw [hG, logBranch_neg_conj hL hev hconj hz]
  simp [norm_neg]

/-- `‖F(-x + iy)‖ = ‖F(x + iy)‖` for `y > 0`. -/
theorem norm_correctionF_neg (hL : IsLogBranch φ L) (hev : ∀ z, φ (-z) = φ z)
    (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖correctionF p φ L (((-x : ℝ) : ℂ) + y * I)‖ = ‖correctionF p φ L ((x : ℂ) + y * I)‖ := by
  have e : (((-x : ℝ) : ℂ) + y * I) = -(starRingEnd ℂ) ((x : ℂ) + y * I) := by
    simp
    ring
  rw [e]
  exact norm_correctionF_neg_conj hL hev hconj (add_mul_I_mem x hy)

/-! ### Monotonicity from the partial fractions of `φ'/φ` -/

/-- `Im (φ'/φ) ≤ 0` on `ℍ`, from the partial-fraction expansion
`φ'/φ - φ'(0) = ∑_t (1/(z - t) + 1/t)` over the real zeros. -/
theorem im_logDeriv_nonpos (hH : HadamardPartialFractionInput) (hφ : HasExpTypeLE φ Real.pi)
    (h0 : φ 0 = 1) (hZ : RealSimpleZeros φ) (hd0 : deriv φ 0 = 0) {z : ℂ}
    (hz : z ∈ upperHalfPlane) : (deriv φ z / φ z).im ≤ 0 := by
  have hzim : 0 < z.im := hz
  have hφz : φ z ≠ 0 := fun h ↦ hzim.ne' (hZ.1 z h)
  have hs := ((Complex.hasSum_iff _ _).1 (hH φ hφ h0 hZ z hφz)).2
  have hle := hs.nonpos fun t ↦ by
    have h1 : (1 / (z - ((t : ℝ) : ℂ))).im = -z.im / Complex.normSq (z - ((t : ℝ) : ℂ)) := by
      rw [one_div, Complex.inv_im]
      simp
    have h2 : (1 / (((t : ℝ) : ℂ))).im = 0 := by
      rw [one_div, Complex.inv_im]
      simp
    rw [Complex.add_im, h1, h2, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  simpa [hd0] using hle

/-- `x ↦ Im L(x + iy)` is antitone for every `y > 0`. -/
theorem antitone_im_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) {y : ℝ} (hy : 0 < y) :
    Antitone fun x : ℝ ↦ (L ((x : ℂ) + y * I)).im := by
  have hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ (L ((x : ℂ) + y * I)).im)
      (deriv φ ((x : ℂ) + y * I) / φ ((x : ℂ) + y * I)).im x := by
    intro x
    have h1 := PowerIdentityAux.hasDerivAt_logBranch hL hdφ (add_mul_I_mem x hy)
    have h2 : HasDerivAt (fun w : ℂ ↦ L (w + y * I))
        (deriv φ ((x : ℂ) + y * I) / φ ((x : ℂ) + y * I)) (x : ℂ) :=
      HasDerivAt.comp_add_const (x : ℂ) ((y : ℂ) * I) h1
    exact PowerIdentityAux.hasDerivAt_im_comp_ofReal h2
  refine antitone_of_deriv_nonpos (fun x ↦ (hder x).differentiableAt) fun x ↦ ?_
  rw [(hder x).deriv]
  exact hneg _ (add_mul_I_mem x hy)

/-- `y ↦ Re L(x + iy) = log |φ(x + iy)|` is monotone on `(0, ∞)` for every real `x`. -/
theorem monotoneOn_re_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) (x : ℝ) :
    MonotoneOn (fun y : ℝ ↦ (L ((x : ℂ) + y * I)).re) (Ioi 0) := by
  have hder : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y : ℝ ↦ (L ((x : ℂ) + y * I)).re)
      (-(deriv φ ((x : ℂ) + y * I) / φ ((x : ℂ) + y * I)).im) y := by
    intro y hy
    have h1 := PowerIdentityAux.hasDerivAt_logBranch hL hdφ (add_mul_I_mem x hy)
    have h2 : HasDerivAt (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) I y := by
      have h := ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x : ℂ)
      simpa using h
    have h3 := HasDerivAt.scomp y h1 h2
    have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h3
    simpa [Function.comp_def] using h4
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun y hy ↦ (hder y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · rw [interior_Ioi] at hy
    exact (hder y hy).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hy
    rw [(hder y hy).deriv]
    linarith [hneg _ (add_mul_I_mem x hy)]

/-- `log |φ(x)| ≤ Re L(x + iy)` for `y > 0`, at the real non-zeros of `φ`. -/
theorem log_norm_le_re_logBranch (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) {x y : ℝ} (hy : 0 < y)
    (hx : φ x ≠ 0) : Real.log ‖φ x‖ ≤ (L ((x : ℂ) + y * I)).re := by
  have hmono := monotoneOn_re_logBranch hL hdφ hneg x
  have hlim : Tendsto (fun s : ℝ ↦ (L ((x : ℂ) + s * I)).re) (𝓝[>] 0)
      (𝓝 (Real.log ‖φ x‖)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ Real.log ‖φ ((x : ℂ) + s * I)‖) 0 := by
      have h1 : ContinuousAt (fun s : ℝ ↦ ‖φ ((x : ℂ) + s * I)‖) 0 :=
        (hdφ.continuous.comp (by fun_prop)).norm.continuousAt
      exact h1.log (by simpa using hx)
    have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [ofReal_zero, zero_mul, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (re_logBranch hL (add_mul_I_mem x hs)).symm
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hy] with s hs
  exact hmono hs.1 hy hs.2.le

/-- `Re L(z) ≤ π Im z` on `ℍ` (Phragmén–Lindelöf: `|φ(z)| ≤ e^{π Im z}`). -/
theorem re_logBranch_le (hL : IsLogBranch φ L) (hφ : HasExpTypeLE φ Real.pi)
    (h1 : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (L z).re ≤ Real.pi * z.im := by
  have h := CorrectionLimitAux.norm_le_exp_mul_im hφ h1 (z := z) (le_of_lt hz)
  rwa [← hL.exp_eq z hz, Complex.norm_exp, Real.exp_le_exp] at h

/-- On the strip `0 ≤ Re z ≤ K`, `|Im L|` is bounded by its values on the line `Re z = K`. -/
theorem abs_im_logBranch_le (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) (hev : ∀ z, φ (-z) = φ z)
    (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z) {K A x y : ℝ} (hy : 0 < y)
    (hA : |(L ((K : ℂ) + y * I)).im| ≤ A) (hx : x ∈ Icc (0 : ℝ) K) :
    |(L ((x : ℂ) + y * I)).im| ≤ A := by
  have hanti := antitone_im_logBranch hL hdφ hneg hy
  have h0 : (L (((0 : ℝ) : ℂ) + y * I)).im = 0 := by
    simpa using im_logBranch_mul_I hL hev hconj hy
  have h1 : (L ((x : ℂ) + y * I)).im ≤ 0 := h0 ▸ hanti hx.1
  have h2 : (L ((K : ℂ) + y * I)).im ≤ (L ((x : ℂ) + y * I)).im := hanti hx.2
  rw [abs_of_nonpos h1]
  linarith [neg_abs_le (L ((K : ℂ) + y * I)).im]

/-! ### Local integrability of `log² |φ|` -/

/-- The real zeros of an entire function with `φ(0) ≠ 0` form a null set. -/
theorem ae_ne_zero (hdφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0) : ∀ᵐ x : ℝ, φ (x : ℂ) ≠ 0 := by
  have hc : {x : ℝ | φ (x : ℂ) = 0}.Countable := by
    have he : {x : ℝ | φ (x : ℂ) = 0} =
        ⋃ n : ℕ, {x : ℝ | x ∈ Icc (-(n : ℝ)) n ∧ φ (x : ℂ) = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_Icc]
      refine ⟨fun h ↦ ⟨⌈|x|⌉₊, ?_, h⟩, fun ⟨_, h⟩ ↦ h.2⟩
      have := Nat.le_ceil |x|
      exact abs_le.1 this
    rw [he]
    exact countable_iUnion fun n ↦ (finite_real_zeros_of_isCompact hdφ h0 isCompact_Icc).countable
  exact measure_eq_zero_iff_ae_notMem.1 (hc.measure_zero volume)

/-- `log² |φ(x)| ≤ 16 |φ(x)|^{-1/2}` on `ℝ` (both sides vanish at the zeros of `φ`, by the
conventions `log 0 = 0` and `0^{-1/2} = 0`). -/
theorem log_norm_sq_le (hle : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1) (x : ℝ) :
    Real.log ‖φ (x : ℂ)‖ ^ 2 ≤ 16 * ‖φ (x : ℂ)‖ ^ (-(1 / 2) : ℝ) := by
  rcases eq_or_ne (φ (x : ℂ)) 0 with h | h
  · simp [h, Real.zero_rpow]
  · exact log_sq_le_rpow (norm_pos_iff.2 h) ((hle x).trans one_le_two)

/-- `log² |φ|` is integrable on compact intervals: `φ` is entire, `|φ| ≤ 1` on `ℝ`, and its real
zeros are simple. -/
theorem lintegral_log_norm_sq_lt_top (hdφ : Differentiable ℂ φ) (hle : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1)
    (hZ : RealSimpleZeros φ) (a b : ℝ) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2) < ⊤ := by
  refine isCompact_Icc.induction_on
    (p := fun s : Set ℝ ↦ ∫⁻ x in s, ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2) < ⊤)
    (by simp) (fun s t hst ht ↦ (lintegral_mono_set hst).trans_lt ht)
    (fun s t hs ht ↦ (lintegral_union_le _ s t).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩))
    fun x₀ _ ↦ ?_
  -- a local lower bound `c |x - x₀|^m ≤ |φ(x)|`, `m ∈ {0, 1}`
  by_cases hx₀ : φ (x₀ : ℂ) = 0
  · -- simple zero: `φ(z) = (z - x₀) ψ(z)` with `ψ(x₀) ≠ 0`
    set ψ := dslope φ (x₀ : ℂ)
    have hψd : Differentiable ℂ ψ := fun z ↦
      ((differentiableOn_dslope univ_mem).2 hdφ.differentiableOn).differentiableAt
        (Filter.univ_mem' fun _ ↦ trivial)
    have hψc : Continuous ψ := hψd.continuous
    have hψ0 : ψ x₀ ≠ 0 := by simpa [ψ, dslope_same] using hZ.2 _ hx₀
    have hφψ : ∀ z, φ z = (z - x₀) * ψ z := fun z ↦ by
      have := sub_smul_dslope φ (x₀ : ℂ) z
      rw [smul_eq_mul, hx₀, sub_zero] at this
      exact this.symm
    have hc : 0 < ‖ψ x₀‖ / 2 := by positivity
    obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 (hψc.comp continuous_ofReal).continuousAt
      (‖ψ x₀‖ / 2) hc
    have hlow : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), ‖ψ x₀‖ / 2 * |x - x₀| ≤ ‖φ (x : ℂ)‖ := by
      intro x hx
      have hd : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h1 := hδψ hd
      simp only [Function.comp_apply, dist_eq_norm] at h1
      have h2 : ‖ψ x₀‖ / 2 ≤ ‖ψ x‖ := by
        have := norm_sub_norm_le (ψ x₀) (ψ x)
        rw [norm_sub_rev] at this
        linarith
      rw [hφψ, norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_comm |x - x₀|]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hint : IntegrableOn (fun x : ℝ ↦ 16 * (‖ψ x₀‖ / 2) ^ (-(1 / 2) : ℝ) *
        |x - x₀| ^ (-(1 / 2) : ℝ)) (Icc (x₀ - δ / 2) (x₀ + δ / 2)) := by
      have h := (intervalIntegrable_abs_rpow_of_neg_one_lt (q := -(1 / 2)) (by norm_num)
        (-(δ / 2)) (δ / 2)).comp_sub_right x₀
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)] at h
      have e1 : -(δ / 2) + x₀ = x₀ - δ / 2 := by ring
      have e2 : δ / 2 + x₀ = x₀ + δ / 2 := by ring
      rw [e1, e2] at h
      exact h.const_mul _
    refine ⟨Icc (x₀ - δ / 2) (x₀ + δ / 2),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
      hint.lintegral_lt_top
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [hx₀, Real.zero_rpow]
    · have hpos : 0 < ‖ψ x₀‖ / 2 * |x - x₀| := mul_pos hc (abs_pos.2 (sub_ne_zero.2 hne))
      calc Real.log ‖φ (x : ℂ)‖ ^ 2 ≤ 16 * ‖φ (x : ℂ)‖ ^ (-(1 / 2) : ℝ) := log_norm_sq_le hle x
        _ ≤ 16 * (‖ψ x₀‖ / 2 * |x - x₀|) ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hpos (hlow x hx) (by norm_num)) (by norm_num)
        _ = 16 * (‖ψ x₀‖ / 2) ^ (-(1 / 2) : ℝ) * |x - x₀| ^ (-(1 / 2) : ℝ) := by
            rw [Real.mul_rpow hc.le (abs_nonneg _), mul_assoc]
  · have hc : 0 < ‖φ (x₀ : ℂ)‖ / 2 := by positivity
    obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1
      (hdφ.continuous.comp continuous_ofReal).continuousAt (‖φ (x₀ : ℂ)‖ / 2) hc
    have hlow : ∀ x ∈ Icc (x₀ - δ / 2) (x₀ + δ / 2), ‖φ (x₀ : ℂ)‖ / 2 ≤ ‖φ (x : ℂ)‖ := by
      intro x hx
      have hd : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
      have h1 := hδφ hd
      simp only [Function.comp_apply, dist_eq_norm] at h1
      have := norm_sub_norm_le (φ (x₀ : ℂ)) (φ (x : ℂ))
      rw [norm_sub_rev] at this
      linarith
    refine ⟨Icc (x₀ - δ / 2) (x₀ + δ / 2),
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ ↦ 16 * (‖φ (x₀ : ℂ)‖ / 2) ^ (-(1 / 2) : ℝ))
        (Icc (x₀ - δ / 2) (x₀ + δ / 2)) := integrableOn_const (by simp)
    refine (setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt
      hconst.lintegral_lt_top
    calc Real.log ‖φ (x : ℂ)‖ ^ 2 ≤ 16 * ‖φ (x : ℂ)‖ ^ (-(1 / 2) : ℝ) := log_norm_sq_le hle x
      _ ≤ 16 * (‖φ (x₀ : ℂ)‖ / 2) ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hc (hlow x hx) (by norm_num)) (by norm_num)

/-! ### Bounds for `G_p` and `F` near the real axis -/

/-- `F = G_p L / z²` is bounded near `0` in `ℍ`: `G_p(z) = O(z)` and `L(z) = O(z)`. -/
theorem exists_norm_correctionF_le_near_zero (hφ : IsExtremal p φ) (hL : IsLogBranch φ L)
    (h0 : CauchyNearZeroStatement p φ) :
    ∃ r > 0, ∃ C : ℝ, ∀ z ∈ upperHalfPlane, ‖z‖ < r → ‖correctionF p φ L z‖ ≤ C := by
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  obtain ⟨r₁, hr₁, g, -, hgG, hgO⟩ := h0
  obtain ⟨K₁, hK₁⟩ := hgO.bound
  obtain ⟨r₂, hr₂, L₁, -, hL₁, hL₁L⟩ :=
    PowerIdentityAux.exists_local_logBranch hL hdφ (x₀ := 0) (by simp [hφ.1.2])
  simp only [ofReal_zero] at hL₁ hL₁L
  have hL₁0 : L₁ 0 = 0 := by
    have hc : Tendsto L₁ (𝓝[upperHalfPlane] 0) (𝓝 (L₁ 0)) :=
      (hL₁ 0 (Metric.mem_ball_self hr₂)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc' : Tendsto L₁ (𝓝[upperHalfPlane] 0) (𝓝 0) := by
      refine hL.tendsto_zero.congr' ?_
      filter_upwards [PowerIdentityAux.inter_ball_mem_nhdsWithin 0 hr₂] with z hz
      exact (hL₁L ⟨hz.2, hz.1⟩).symm
    have := nhdsWithin_upperHalfPlane_zero_neBot
    exact tendsto_nhds_unique hc hc'
  obtain ⟨K₂, hK₂⟩ := (hL₁ 0 (Metric.mem_ball_self hr₂)).isBigO_sub.bound
  have hb₁ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r₁ := Metric.ball_mem_nhds 0 hr₁
  have hb₂ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_mem_nhds 0 hr₂
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (‖g z - extremalValue p * z‖ ≤ K₁ * ‖z ^ 2‖ ∧
      ‖L₁ z - L₁ 0‖ ≤ K₂ * ‖z - 0‖) ∧ z ∈ Metric.ball (0 : ℂ) r₁ ∧ z ∈ Metric.ball (0 : ℂ) r₂ :=
    (hK₁.and hK₂).and (hb₁.and hb₂)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨r, hr, (|extremalValue p| + |K₁| * r) * |K₂|, fun z hz hzr ↦ ?_⟩
  obtain ⟨⟨hg1, hl1⟩, hz1, hz2⟩ := hball z (by simpa using hzr)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (PowerIdentityAux.ne_zero_of_mem hz)
  have hGz : ‖cauchyG p φ z‖ ≤ (|extremalValue p| + |K₁| * r) * ‖z‖ := by
    rw [← hgG ⟨hz1, hz⟩]
    have h1 : ‖g z‖ ≤ ‖(extremalValue p : ℂ) * z‖ + K₁ * ‖z ^ 2‖ := by
      have := norm_sub_norm_le (g z) ((extremalValue p : ℂ) * z)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow] at h1
    have h2 : K₁ * ‖z‖ ^ 2 ≤ |K₁| * r * ‖z‖ := by
      have := mul_le_mul (le_abs_self K₁) hzr.le (norm_nonneg z) (abs_nonneg K₁)
      nlinarith [norm_nonneg z, mul_nonneg (abs_nonneg K₁) (norm_nonneg z)]
    linarith
  have hLz : ‖L z‖ ≤ |K₂| * ‖z‖ := by
    rw [← hL₁L ⟨hz2, hz⟩]
    rw [hL₁0, sub_zero, sub_zero] at hl1
    exact hl1.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) (norm_nonneg z))
  unfold correctionF
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖cauchyG p φ z‖ * ‖L z‖
      ≤ ((|extremalValue p| + |K₁| * r) * ‖z‖) * (|K₂| * ‖z‖) :=
        mul_le_mul hGz hLz (norm_nonneg _) (by positivity)
    _ = (|extremalValue p| + |K₁| * r) * |K₂| * ‖z‖ ^ 2 := by ring

/-- `G_p` is bounded on the boxes `|Re z| ≤ R`, `0 < Im z ≤ 1` (it extends continuously to the
real axis). -/
theorem exists_norm_cauchyG_le_box (hφ : IsExtremal p φ)
    (hc : CauchyBoundaryContinuityStatement p φ) (R : ℝ) :
    ∃ C : ℝ, ∀ z ∈ upperHalfPlane, |z.re| ≤ R → z.im ≤ 1 → ‖cauchyG p φ z‖ ≤ C := by
  have hGd := hasDerivAt_cauchyG hφ
  have hcl : closure upperHalfPlane = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hGt : ∀ z ∈ upperHalfPlane,
      Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] z) (𝓝 (cauchyG p φ z)) := fun z hz ↦
    (hGd z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : ∀ z ∈ {z : ℂ | 0 ≤ z.im},
      ∃ c, Tendsto (cauchyG p φ) (𝓝[upperHalfPlane] z) (𝓝 c) := by
    intro z hz
    rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h | h
    · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h])
      rw [hzr]
      exact hc z.re
    · exact ⟨_, hGt z h⟩
  have hcont : ContinuousOn (extendFrom upperHalfPlane (cauchyG p φ)) {z : ℂ | 0 ≤ z.im} :=
    continuousOn_extendFrom (by rw [hcl]) hlim
  have hK : IsCompact (Icc (-R) R ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono fun z hz ↦ hz.2.1)
  refine ⟨C, fun z hz hre him ↦ ?_⟩
  have hE : extendFrom upperHalfPlane (cauchyG p φ) z = cauchyG p φ z :=
    extendFrom_eq (by rw [hcl]; exact (show (0 : ℝ) < z.im from hz).le) (hGt z hz)
  rw [← hE]
  exact hC z ⟨abs_le.1 hre, (show (0 : ℝ) < z.im from hz).le, him⟩

/-! ### The strip `0 ≤ Re z ≤ K` -/

/-- Pointwise bound for `|F|²` on the strip at heights `y ≤ 1`, off the real zeros of `φ`:
either `z` is near `0`, or `|F|² ≤ |G_p|² |L|² / r⁴` with `|Re L| ≤ π + |log |φ(x)||`. -/
theorem norm_correctionF_sq_le_low (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hφt : HasExpTypeLE φ Real.pi) (hle : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) {r C₀ CG A x y : ℝ} (hr : 0 < r)
    (hnear : ∀ z ∈ upperHalfPlane, ‖z‖ < r → ‖correctionF p φ L z‖ ≤ C₀)
    (hG : ‖cauchyG p φ ((x : ℂ) + y * I)‖ ≤ CG) (hy : 0 < y) (hy1 : y ≤ 1) (hx : φ x ≠ 0)
    (hA : |(L ((x : ℂ) + y * I)).im| ≤ A) :
    ‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2 ≤
      C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2) +
        2 * CG ^ 2 / r ^ 4 * Real.log ‖φ (x : ℂ)‖ ^ 2 := by
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzH : z ∈ upperHalfPlane := add_mul_I_mem x hy
  have hπ := Real.pi_pos
  have hterm1 : 0 ≤ CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2) := by positivity
  have hterm2 : 0 ≤ 2 * CG ^ 2 / r ^ 4 * Real.log ‖φ (x : ℂ)‖ ^ 2 := by positivity
  rcases lt_or_ge ‖z‖ r with hzr | hzr
  · have h : ‖correctionF p φ L z‖ ^ 2 ≤ C₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnear z hzH hzr) 2
    linarith
  · have hzim : z.im = y := by simp [hz]
    have hre1 : (L z).re ≤ Real.pi := by
      have h := re_logBranch_le hL hφt hle hzH
      rw [hzim] at h
      nlinarith
    have hre2 : Real.log ‖φ (x : ℂ)‖ ≤ (L z).re := log_norm_le_re_logBranch hL hdφ hneg hy hx
    have hresq : (L z).re ^ 2 ≤ 2 * Real.pi ^ 2 + 2 * Real.log ‖φ (x : ℂ)‖ ^ 2 := by
      rcases le_total 0 (L z).re with h | h
      · have h1 : (L z).re ^ 2 ≤ Real.pi ^ 2 := pow_le_pow_left₀ h hre1 2
        nlinarith [sq_nonneg (Real.log ‖φ (x : ℂ)‖), sq_nonneg Real.pi]
      · have h1 : (-(L z).re) ^ 2 ≤ (-Real.log ‖φ (x : ℂ)‖) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [neg_sq, neg_sq] at h1
        nlinarith [sq_nonneg (Real.log ‖φ (x : ℂ)‖), sq_nonneg Real.pi]
    have himsq : (L z).im ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hA) (le_of_abs_le hA)
    have hLsq : ‖L z‖ ^ 2 ≤ 2 * Real.pi ^ 2 + 2 * Real.log ‖φ (x : ℂ)‖ ^ 2 + A ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    have hGsq : ‖cauchyG p φ z‖ ^ 2 ≤ CG ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
    have hz4 : r ^ 4 ≤ ‖z‖ ^ 4 := pow_le_pow_left₀ hr.le hzr 4
    have hr4 : 0 < r ^ 4 := by positivity
    have hF : ‖correctionF p φ L z‖ ^ 2 = ‖cauchyG p φ z‖ ^ 2 * ‖L z‖ ^ 2 / ‖z‖ ^ 4 := by
      unfold correctionF
      rw [norm_div, norm_mul, norm_pow, div_pow, mul_pow, ← pow_mul]
    rw [hF]
    calc ‖cauchyG p φ z‖ ^ 2 * ‖L z‖ ^ 2 / ‖z‖ ^ 4
        ≤ CG ^ 2 * (2 * Real.pi ^ 2 + 2 * Real.log ‖φ (x : ℂ)‖ ^ 2 + A ^ 2) / r ^ 4 :=
          div_le_div₀ (by positivity) (mul_le_mul hGsq hLsq (by positivity) (by positivity))
            hr4 hz4
      _ = CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2) +
            2 * CG ^ 2 / r ^ 4 * Real.log ‖φ (x : ℂ)‖ ^ 2 := by ring
      _ ≤ C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2) +
            2 * CG ^ 2 / r ^ 4 * Real.log ‖φ (x : ℂ)‖ ^ 2 := by nlinarith [sq_nonneg C₀]

/-- Pointwise bound for `|F|` on the strip at heights `y ≥ 1`: `|G_p(z)| ≤ C |z|` and
`|L(z)| ≤ (π + B₁ + A) |z|`. -/
theorem norm_correctionF_le_high (hL : IsLogBranch φ L) (hdφ : Differentiable ℂ φ)
    (hφt : HasExpTypeLE φ Real.pi) (hle : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1)
    (hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0) {Cg B₁ A x y : ℝ}
    (hG : ‖cauchyG p φ ((x : ℂ) + y * I)‖ ≤ Cg * ‖(x : ℂ) + y * I‖) (hCg : 0 ≤ Cg)
    (hB : ‖L ((x : ℂ) + I)‖ ≤ B₁) (hy : 1 ≤ y) (hA : |(L ((x : ℂ) + y * I)).im| ≤ A) :
    ‖correctionF p φ L ((x : ℂ) + y * I)‖ ≤ Cg * (Real.pi + B₁ + A) := by
  have hy0 : 0 < y := by linarith
  have hπ := Real.pi_pos
  have hmono := monotoneOn_re_logBranch hL hdφ hneg x
  have h1 : (L ((x : ℂ) + ((1 : ℝ) : ℂ) * I)).re ≤ (L ((x : ℂ) + y * I)).re :=
    hmono (by simp : (1 : ℝ) ∈ Ioi (0 : ℝ)) hy0 hy
  simp only [ofReal_one, one_mul] at h1
  set z : ℂ := (x : ℂ) + y * I with hz
  have hzH : z ∈ upperHalfPlane := add_mul_I_mem x hy0
  have hzim : z.im = y := by simp [hz]
  have hzn : y ≤ ‖z‖ := by
    rw [← hzim]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hz1 : 1 ≤ ‖z‖ := hy.trans hzn
  have hre1 : (L z).re ≤ Real.pi * y := by
    have h := re_logBranch_le hL hφt hle hzH
    rwa [hzim] at h
  have h2 : |(L ((x : ℂ) + I)).re| ≤ B₁ := (Complex.abs_re_le_norm _).trans hB
  have hre2 : -B₁ ≤ (L z).re := by linarith [neg_abs_le (L ((x : ℂ) + I)).re]
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans hB
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hLn : ‖L z‖ ≤ (Real.pi + B₁ + A) * ‖z‖ := by
    have e1 : ‖L z‖ ≤ |(L z).re| + |(L z).im| := Complex.norm_le_abs_re_add_abs_im _
    have e2 : |(L z).re| ≤ Real.pi * y + B₁ :=
      abs_le.2 ⟨by nlinarith, by linarith⟩
    have e3 : Real.pi * y ≤ Real.pi * ‖z‖ := mul_le_mul_of_nonneg_left hzn hπ.le
    have e4 : B₁ ≤ B₁ * ‖z‖ := le_mul_of_one_le_right hB0 hz1
    have e5 : A ≤ A * ‖z‖ := le_mul_of_one_le_right hA0 hz1
    nlinarith
  unfold correctionF
  rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖cauchyG p φ z‖ * ‖L z‖
      ≤ (Cg * ‖z‖) * ((Real.pi + B₁ + A) * ‖z‖) :=
        mul_le_mul hG hLn (norm_nonneg _) (by positivity)
    _ = Cg * (Real.pi + B₁ + A) * ‖z‖ ^ 2 := by ring

/-- **The strip.** If `|Im L| ≤ A` on the line `Re z = K`, the integrals of `|F(x + iy)|²` over
`0 ≤ x ≤ K` are bounded uniformly in `y > 0`. -/
theorem exists_strip_bound (hp : 0 < p) (hφ : IsExtremal p φ) (hL : IsLogBranch φ L)
    (hZ : RealSimpleZeros φ) (hH : HadamardPartialFractionInput) (hT : TailBound p φ)
    (h0 : CauchyNearZeroStatement p φ) (hc : CauchyBoundaryContinuityStatement p φ)
    (hev : ∀ z, φ (-z) = φ z) (hconj : ∀ z, (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z)
    {K A : ℝ} (hK : 0 ≤ K) (hA : ∀ y : ℝ, 0 < y → |(L ((K : ℂ) + y * I)).im| ≤ A) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      ∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2) ≤
        ENNReal.ofReal C := by
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have hφt : HasExpTypeLE φ Real.pi := hφ.1.1.1
  have hle : ∀ x : ℝ, ‖φ (x : ℂ)‖ ≤ 1 := hφ.norm_le_one hp
  have hneg : ∀ z ∈ upperHalfPlane, (deriv φ z / φ z).im ≤ 0 := fun z hz ↦
    im_logDeriv_nonpos hH hφt hφ.1.2 hZ (hφ.deriv_zero hp) hz
  have hAs : ∀ y : ℝ, 0 < y → ∀ x ∈ Icc (0 : ℝ) K, |(L ((x : ℂ) + y * I)).im| ≤ A :=
    fun y hy x hx ↦ abs_im_logBranch_le hL hdφ hneg hev hconj hy (hA y hy) hx
  obtain ⟨r, hr, C₀, hnear⟩ := exists_norm_correctionF_le_near_zero hφ hL h0
  obtain ⟨CG, hCG⟩ := exists_norm_cauchyG_le_box hφ hc K
  obtain ⟨Cg, hCg⟩ := cauchyGrowth hφ hT 1 one_pos
  have hCg0 : 0 ≤ Cg := by
    have h := hCg I (by simp)
    rw [Complex.norm_I, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLc : ContinuousOn (fun x : ℝ ↦ L ((x : ℂ) + I)) (Icc 0 K) := by
    refine hL.differentiableOn.continuousOn.comp (by fun_prop) fun x _ ↦ ?_
    simpa using add_mul_I_mem x one_pos
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hLc
  have hI₂ := lintegral_log_norm_sq_lt_top hdφ hle hZ 0 K
  have hae := ae_ne_zero hdφ (by rw [hφ.1.2]; exact one_ne_zero)
  have hvol : volume (Icc (0 : ℝ) K) = ENNReal.ofReal K := by simp
  have hC₁ : 0 ≤ C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2) := by positivity
  have hC₂ : 0 ≤ 2 * CG ^ 2 / r ^ 4 := by positivity
  refine ⟨max ((C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2)) * K +
      2 * CG ^ 2 / r ^ 4 *
        (∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2)).toReal)
    ((Cg * (Real.pi + B₁ + A)) ^ 2 * K), fun y hy ↦ ?_⟩
  rcases le_total y 1 with hy1 | hy1
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc ∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2)
        ≤ ∫⁻ x in Icc (0 : ℝ) K,
            (ENNReal.ofReal (C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2)) +
              ENNReal.ofReal (2 * CG ^ 2 / r ^ 4) *
                ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2)) := by
          refine setLIntegral_mono_ae' measurableSet_Icc ?_
          filter_upwards [hae] with x hx hxK
          have hGx := hCG _ (add_mul_I_mem x hy)
            (by simpa [abs_of_nonneg hxK.1] using hxK.2) (by simpa using hy1)
          have h := norm_correctionF_sq_le_low hL hdφ hφt hle hneg hr hnear hGx hy hy1 hx
            (hAs y hy x hxK)
          refine (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans ?_)
          rw [ENNReal.ofReal_mul hC₂]
      _ = ENNReal.ofReal (C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2)) *
            ENNReal.ofReal K + ENNReal.ofReal (2 * CG ^ 2 / r ^ 4) *
              ∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, hvol,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal ((C₀ ^ 2 + CG ^ 2 / r ^ 4 * (2 * Real.pi ^ 2 + A ^ 2)) * K +
            2 * CG ^ 2 / r ^ 4 *
              (∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (Real.log ‖φ (x : ℂ)‖ ^ 2)).toReal) := by
          rw [ENNReal.ofReal_add (mul_nonneg hC₁ hK) (mul_nonneg hC₂ ENNReal.toReal_nonneg),
            ENNReal.ofReal_mul hC₁, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_toReal hI₂.ne]
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    calc ∫⁻ x in Icc (0 : ℝ) K, ENNReal.ofReal (‖correctionF p φ L ((x : ℂ) + y * I)‖ ^ 2)
        ≤ ∫⁻ _ in Icc (0 : ℝ) K, ENNReal.ofReal ((Cg * (Real.pi + B₁ + A)) ^ 2) := by
          refine setLIntegral_mono' measurableSet_Icc fun x hxK ↦ ENNReal.ofReal_le_ofReal ?_
          have h := norm_correctionF_le_high hL hdφ hφt hle hneg
            (hCg _ (by simpa using hy1)) hCg0 (hB₁ x hxK) hy1 (hAs y hy x hxK)
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = ENNReal.ofReal ((Cg * (Real.pi + B₁ + A)) ^ 2 * K) := by
          rw [setLIntegral_const, hvol, ENNReal.ofReal_mul (by positivity)]

end PWExtremals.CorrectionInHardyAux
