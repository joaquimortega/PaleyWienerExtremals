/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Positivity

/-!
# Proofs for the positivity of the Fourier transform for `p > 2` (§8)

Proofs of the planned statements of `PWExtremals.Positivity` (§8 and formula (1.7)):

* `absolutelyMonotone`: differentiation under the integral sign in the cosh transform
  `2 ∫₀^∞ K(y) cosh(ξy) dy` (`AbsolutelyMonotoneStatement`).
* `contourIdentity`: Cauchy's theorem for `J(z) cos(ξz)` on the rectangles `[ε, R] × [0, T]`,
  then `T → ∞`, `ε → 0` and `R → ∞` (`ContourIdentityStatement`).
* `positiveIntegral`: formula (1.7) (`PositiveIntegralStatement`). The positivity of
  `K_p(y) = Re J_p(iy)` comes from `phaseStrip` and `re_jFun_pos`, the improper Fourier integral
  from `contourIdentity`. The cosine-representation clause identifies the density of
  Theorem 1.3 with the cosh transform by Abel summation: the damped kernel `J(z) e^{-εz}` is
  again a contour kernel, and by Fubini the damped Fourier integrals are Poisson integrals of the
  density (`PositivityAux.tendsto_integral_mul_poissonKer`), which converge at every point of
  continuity. No Dirichlet integral or Riemann–Lebesgue lemma is needed.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology ComplexConjugate
open scoped ContDiff

namespace PositivityAux

/-- `c_k(t) = (e^t + (-1)^k e^{-t})/2`: `cosh` for even `k`, `sinh` for odd `k`. -/
def ck (k : ℕ) (t : ℝ) : ℝ := (Real.exp t + (-1) ^ k * Real.exp (-t)) / 2

/-- `c_0 = cosh`. -/
theorem ck_zero (t : ℝ) : ck 0 t = Real.cosh t := by
  simp [ck, Real.cosh_eq]

/-- `c_k' = c_{k+1}`. -/
theorem hasDerivAt_ck (k : ℕ) (t : ℝ) : HasDerivAt (ck k) (ck (k + 1) t) t := by
  have h1 := Real.hasDerivAt_exp t
  have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  have h3 := (h1.add (h2.const_mul ((-1 : ℝ) ^ k))).div_const 2
  have e : ck (k + 1) t = (Real.exp t + (-1) ^ k * (Real.exp (-t) * -1)) / 2 := by
    rw [ck, pow_succ]; ring
  rw [e]
  exact h3

/-- `|c_k(t)| ≤ e^{|t|}`. -/
theorem abs_ck_le (k : ℕ) (t : ℝ) : |ck k t| ≤ Real.exp |t| := by
  have e1 := Real.exp_le_exp.2 (le_abs_self t)
  have e2 := Real.exp_le_exp.2 (neg_le_abs t)
  have e3 := Real.exp_pos t
  have e4 := Real.exp_pos (-t)
  unfold ck
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> rw [abs_le] <;> constructor <;>
    nlinarith

/-- `c_k(t) ≥ 0` for `t ≥ 0`. -/
theorem ck_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ck k t := by
  have e1 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  have e4 := Real.exp_pos (-t)
  unfold ck
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith

/-- `c_k(t) > 0` for `t > 0`. -/
theorem ck_pos (k : ℕ) {t : ℝ} (ht : 0 < t) : 0 < ck k t := by
  have e1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.2 (by linarith)
  have e4 := Real.exp_pos (-t)
  unfold ck
  rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> nlinarith

/-- The integrand `K(y) y^k c_k(ξ y)` of the `k`-th derivative of the cosh transform. -/
def coshIntegrand (K : ℝ → ℝ) (k : ℕ) (ξ y : ℝ) : ℝ := K y * (y ^ k * ck k (ξ * y))

/-- The candidate `k`-th derivative `2 ∫₀^∞ K(y) y^k c_k(ξ y) dy` of the cosh transform. -/
def coshDeriv (K : ℝ → ℝ) (k : ℕ) (ξ : ℝ) : ℝ := 2 * ∫ y in Ioi (0 : ℝ), coshIntegrand K k ξ y

/-- The cosh transform is `coshDeriv K 0`. -/
theorem coshTransform_eq (K : ℝ → ℝ) : coshTransform K = coshDeriv K 0 := by
  funext ξ
  simp [coshTransform, coshDeriv, coshIntegrand, ck_zero]

/-- `y^s e^{-δ y}` is integrable on `(0, ∞)` for `s > -1`, `δ > 0`. -/
theorem integrableOn_rpow_mul_exp {s δ : ℝ} (hs : -1 < s) (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ ↦ y ^ s * Real.exp (-δ * y)) (Ioi 0) := by
  simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hδ

/-- The domination of `coshIntegrand` on `|ξ| ≤ π - δ`. -/
theorem norm_coshIntegrand_le {p C δ : ℝ} {K : ℝ → ℝ} (hpos : ∀ y, 0 < y → 0 < K y)
    (hC : ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y)))
    (k : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ Real.pi - δ) {y : ℝ} (hy : 0 < y) :
    ‖coshIntegrand K k ξ y‖ ≤ C * (y ^ ((k : ℝ) - 2 / p) * Real.exp (-δ * y)) := by
  have hK := hpos y hy
  have hKC := hC y hy
  have hck := abs_ck_le k (ξ * y)
  have hpow : y ^ ((k : ℝ) - 2 / p) = y ^ (-(2 / p)) * y ^ k := by
    rw [sub_eq_neg_add, Real.rpow_add hy, Real.rpow_natCast]
  have hexp : Real.exp (-(Real.pi * y)) * Real.exp |ξ * y| ≤ Real.exp (-δ * y) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [abs_mul, abs_of_pos hy]
    nlinarith
  rw [Real.norm_eq_abs, coshIntegrand, abs_mul, abs_mul, abs_of_pos hK,
    abs_of_pos (pow_pos hy k), hpow]
  calc K y * (y ^ k * |ck k (ξ * y)|)
      ≤ (C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y))) * (y ^ k * Real.exp |ξ * y|) := by
        gcongr
        exact hK.le.trans hKC
    _ = C * y ^ (-(2 / p)) * y ^ k * (Real.exp (-(Real.pi * y)) * Real.exp |ξ * y|) := by ring
    _ ≤ C * y ^ (-(2 / p)) * y ^ k * Real.exp (-δ * y) := by
        have : 0 ≤ C * y ^ (-(2 / p)) * y ^ k := by
          have : 0 < C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y)) := hK.trans_le hKC
          have h2 : 0 < C * y ^ (-(2 / p)) := by
            by_contra h; push Not at h
            nlinarith [Real.exp_pos (-(Real.pi * y))]
          positivity
        gcongr
    _ = C * (y ^ (-(2 / p)) * y ^ k * Real.exp (-δ * y)) := by ring


/-- `c_k` is continuous. -/
theorem continuous_ck (k : ℕ) : Continuous (ck k) := by
  unfold ck; fun_prop

/-- Measurability of the integrand on `(0, ∞)`. -/
theorem aestronglyMeasurable_coshIntegrand {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0)) (k : ℕ)
    (ξ : ℝ) : AEStronglyMeasurable (coshIntegrand K k ξ) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  have h : Continuous fun y : ℝ ↦ y ^ k * ck k (ξ * y) :=
    (continuous_pow k).mul ((continuous_ck k).comp (continuous_const.mul continuous_id))
  exact hK.mul h.continuousOn

/-- Integrability of the integrand on `(0, ∞)` for `|ξ| ≤ π - δ`. -/
theorem integrableOn_coshIntegrand {p C δ : ℝ} (hp : 2 < p) (hδ : 0 < δ) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Ioi 0)) (hpos : ∀ y, 0 < y → 0 < K y)
    (hC : ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y)))
    (k : ℕ) {ξ : ℝ} (hξ : |ξ| ≤ Real.pi - δ) :
    IntegrableOn (coshIntegrand K k ξ) (Ioi 0) := by
  have hβ : -1 < (k : ℝ) - 2 / p := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  refine Integrable.mono' ((integrableOn_rpow_mul_exp hβ hδ).const_mul C)
    (aestronglyMeasurable_coshIntegrand hK k ξ) ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦
    norm_coshIntegrand_le hpos hC k hξ hy)

/-- Differentiation of the integrand in `ξ`. -/
theorem hasDerivAt_coshIntegrand (K : ℝ → ℝ) (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun x ↦ coshIntegrand K k x y) (coshIntegrand K (k + 1) x y) x := by
  have h := ((hasDerivAt_ck k (x * y)).comp x ((hasDerivAt_id x).mul_const y)).const_mul (y ^ k)
  have h2 := h.const_mul (K y)
  have e : coshIntegrand K (k + 1) x y = K y * (y ^ k * (ck (k + 1) (x * y) * (1 * y))) := by
    rw [coshIntegrand, pow_succ]; ring
  rw [e]
  exact h2

/-- Differentiation under the integral sign: `(coshDeriv K k)' = coshDeriv K (k + 1)` on
`(-π, π)`. -/
theorem hasDerivAt_coshDeriv {p C : ℝ} (hp : 2 < p) {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0))
    (hpos : ∀ y, 0 < y → 0 < K y)
    (hC : ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y)))
    (k : ℕ) {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi) Real.pi) :
    HasDerivAt (coshDeriv K k) (coshDeriv K (k + 1) ξ) ξ := by
  have hξ' : |ξ| < Real.pi := abs_lt.2 ⟨hξ.1, hξ.2⟩
  set δ := (Real.pi - |ξ|) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hball : ∀ x ∈ Metric.ball ξ δ, |x| ≤ Real.pi - δ := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x ξ
    rw [hδdef] at hx ⊢
    linarith
  have hβ : -1 < ((k + 1 : ℕ) : ℝ) - 2 / p := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0)) (F := fun x y ↦ coshIntegrand K k x y)
    (F' := fun x y ↦ coshIntegrand K (k + 1) x y)
    (bound := fun y ↦ C * (y ^ (((k + 1 : ℕ) : ℝ) - 2 / p) * Real.exp (-δ * y)))
    (Metric.ball_mem_nhds ξ hδ)
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_coshIntegrand hK k x)
    (integrableOn_coshIntegrand hp hδ hK hpos hC k (hball ξ (Metric.mem_ball_self hδ)))
    (aestronglyMeasurable_coshIntegrand hK (k + 1) ξ)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy x hx ↦
      norm_coshIntegrand_le hpos hC (k + 1) (hball x hx) hy))
    ((integrableOn_rpow_mul_exp hβ hδ).const_mul C)
    (Eventually.of_forall fun y x _ ↦ hasDerivAt_coshIntegrand K k x y)
  exact hderiv.const_mul 2

end PositivityAux

open PositivityAux in
/-- Absolute monotonicity (consequence of (1.7)): for `p > 2` and a positive continuous `K`
with `K(y) ≤ C y^{-2/p} e^{-πy}`, the cosh transform `2 ∫₀^∞ K(y) cosh(ξy) dy` is smooth on
`(-π, π)`, its derivatives are `≥ 0` on `[0, π)` and `> 0` on `(0, π)`. -/
theorem absolutelyMonotone {p : ℝ} (hp : 2 < p) {K : ℝ → ℝ} (hK : ContinuousOn K (Ioi 0))
    (hpos : ∀ y, 0 < y → 0 < K y)
    (hbound : ∃ C : ℝ, ∀ y, 0 < y → K y ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y))) :
    AbsolutelyMonotoneStatement (coshTransform K) := by
  obtain ⟨C, hC⟩ := hbound
  have hD := fun k ξ (hξ : ξ ∈ Ioo (-Real.pi) Real.pi) ↦ hasDerivAt_coshDeriv hp hK hpos hC k hξ
  have hU : IsOpen (Ioo (-Real.pi) Real.pi) := isOpen_Ioo
  have hiter : ∀ k, EqOn (iteratedDeriv k (coshTransform K)) (coshDeriv K k)
      (Ioo (-Real.pi) Real.pi) := by
    intro k
    induction k with
    | zero => intro ξ _; simp [coshTransform_eq]
    | succ k ih =>
      intro ξ hξ
      rw [iteratedDeriv_succ]
      have : iteratedDeriv k (coshTransform K) =ᶠ[𝓝 ξ] coshDeriv K k :=
        Filter.eventually_of_mem (hU.mem_nhds hξ) ih
      rw [this.deriv_eq]
      exact (hD k ξ hξ).deriv
  have hcd : ∀ n : ℕ, ∀ k, ContDiffOn ℝ n (coshDeriv K k) (Ioo (-Real.pi) Real.pi) := by
    intro n
    induction n with
    | zero =>
      intro k
      exact contDiffOn_zero.2 fun ξ hξ ↦ (hD k ξ hξ).continuousAt.continuousWithinAt
    | succ n ih =>
      intro k
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun ξ hξ ↦ (hD k ξ hξ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (ih (k + 1)).congr fun ξ hξ ↦ (hD k ξ hξ).deriv
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [coshTransform_eq]
    exact contDiffOn_infty.2 fun n ↦ hcd n 0
  · intro k ξ hξ
    rw [hiter k ⟨by linarith [hξ.1], hξ.2⟩, coshDeriv]
    refine mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ ?_)
    exact mul_nonneg (hpos y hy).le (mul_nonneg (pow_nonneg (le_of_lt hy) k)
      (ck_nonneg k (mul_nonneg hξ.1 (le_of_lt hy))))
  · intro k ξ hξ
    rw [hiter k ⟨by linarith [hξ.1], hξ.2⟩, coshDeriv]
    have hξ' : |ξ| ≤ Real.pi - (Real.pi - ξ) := by rw [abs_of_pos hξ.1]; linarith
    have hint := integrableOn_coshIntegrand hp (by linarith [hξ.2]) hK hpos hC k hξ'
    have hposf : ∀ y ∈ Ioi (0 : ℝ), 0 < coshIntegrand K k ξ y := fun y hy ↦
      mul_pos (hpos y hy) (mul_pos (pow_pos hy k) (ck_pos k (mul_pos hξ.1 hy)))
    refine mul_pos two_pos ((setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).2 ?_)
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy ↦ (hposf y hy).le)
    · have : Function.support (coshIntegrand K k ξ) ∩ Ioi 0 = Ioi 0 :=
        inter_eq_right.2 fun y hy ↦ (hposf y hy).ne'
      rw [this, Real.volume_Ioi]
      exact ENNReal.zero_lt_top

namespace PositivityAux

/-- `‖cos w‖ ≤ e^{|Im w|}`. -/
theorem norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : Complex.cos w = (Complex.exp (w * I) + Complex.exp (-w * I)) / 2 := by
    rw [← Complex.two_cos]; ring
  rw [h2, norm_div, Complex.norm_ofNat]
  have h3 := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  rw [Complex.norm_exp, Complex.norm_exp] at h3
  have e1 : (w * I).re = -w.im := by simp
  have e2 : (-w * I).re = w.im := by simp
  rw [e1, e2] at h3
  have e3 := Real.exp_le_exp.2 (neg_le_abs w.im)
  have e4 := Real.exp_le_exp.2 (le_abs_self w.im)
  rw [div_le_iff₀ two_pos]
  linarith

/-- The integrand `J(z) cos(ξ z)` of the contour argument of §8. -/
def contourIntegrand (J : ℂ → ℂ) (ξ : ℝ) (z : ℂ) : ℂ := J z * Complex.cos (ξ * z)

/-- The bound `‖J(z) cos(ξz)‖ ≤ C ‖z‖^{-2/p} e^{-(π - |ξ|) Im z}` on the closed quadrant. -/
theorem norm_contourIntegrand_le {p C : ℝ} {J : ℂ → ℂ}
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    (ξ : ℝ) {z : ℂ} (hz : z ∈ closedQuadrant) (hz0 : z ≠ 0) :
    ‖contourIntegrand J ξ z‖ ≤
      C * ‖z‖ ^ (-(2 / p)) * Real.exp (-((Real.pi - |ξ|) * z.im)) := by
  have h1 := hC z hz hz0
  have h2 := norm_cos_le_exp_abs_im ((ξ : ℂ) * z)
  have him : ((ξ : ℂ) * z).im = ξ * z.im := by simp
  rw [him, abs_mul, abs_of_nonneg hz.2] at h2
  rw [contourIntegrand, norm_mul]
  calc ‖J z‖ * ‖Complex.cos (ξ * z)‖
      ≤ (C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) * Real.exp (|ξ| * z.im) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * ‖z‖ ^ (-(2 / p)) * Real.exp (-((Real.pi - |ξ|) * z.im)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Points `x + iy` with `x ≥ 0`, `y > 0` lie in the closed quadrant minus `0`. -/
theorem mem_quadrant_of_im_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x : ℂ) + y * I ∈ closedQuadrant \ {0} := by
  refine ⟨⟨by simpa using hx, by simpa using hy.le⟩, fun h ↦ ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.1 h)
  simp at this
  linarith

/-- Points `x + iy` with `x > 0`, `y ≥ 0` lie in the closed quadrant minus `0`. -/
theorem mem_quadrant_of_re_pos {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (x : ℂ) + y * I ∈ closedQuadrant \ {0} := by
  refine ⟨⟨by simpa using hx.le, by simpa using hy⟩, fun h ↦ ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.1 h)
  simp at this
  linarith

/-- Continuity of the integrand on the closed quadrant minus `0`. -/
theorem continuousOn_contourIntegrand {p : ℝ} {φ J : ℂ → ℂ} (hJ : IsContourKernel p φ J)
    (ξ : ℝ) : ContinuousOn (contourIntegrand J ξ) (closedQuadrant \ {0}) :=
  hJ.continuousOn.mul (by fun_prop)

/-- `C ≥ 0` in the bound of a contour kernel. -/
theorem contourKernel_const_nonneg {p C : ℝ} {J : ℂ → ℂ}
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im))) : 0 ≤ C := by
  have h := hC 1 ⟨by simp, by simp⟩ one_ne_zero
  simpa using (norm_nonneg _).trans h

/-- Integrability of the integrand on vertical half-lines `x + i(0, ∞)`, `x ≥ 0`, with the
uniform bound `C y^{-2/p} e^{-(π-|ξ|)y}`. -/
theorem norm_vertical_le {p C : ℝ} {J : ℂ → ℂ} (hp : 0 < p)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    (ξ : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ‖contourIntegrand J ξ (x + y * I)‖ ≤
      C * (y ^ (-(2 / p)) * Real.exp (-(Real.pi - |ξ|) * y)) := by
  have hm := mem_quadrant_of_im_pos hx hy
  have h := norm_contourIntegrand_le hC ξ hm.1 hm.2
  have hC0 := contourKernel_const_nonneg hC
  have hn : y ≤ ‖(x : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at this
    rwa [abs_of_pos hy] at this
  have hr : ‖(x : ℂ) + y * I‖ ^ (-(2 / p)) ≤ y ^ (-(2 / p)) :=
    Real.rpow_le_rpow_of_nonpos hy hn (by have := div_pos two_pos hp; linarith)
  have him : ((x : ℂ) + y * I).im = y := by simp
  rw [him] at h
  calc _ ≤ _ := h
    _ ≤ C * y ^ (-(2 / p)) * Real.exp (-((Real.pi - |ξ|) * y)) := by gcongr
    _ = _ := by ring_nf

/-- Integrability of the integrand on vertical half-lines `x + i(0, ∞)`, `x ≥ 0`. -/
theorem integrableOn_vertical {p C : ℝ} {φ J : ℂ → ℂ} (hp : 2 < p) (hJ : IsContourKernel p φ J)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    {ξ : ℝ} (hξ : |ξ| < Real.pi) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ contourIntegrand J ξ (x + y * I)) (Ioi 0) := by
  have hβ : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have hγ : 0 < Real.pi - |ξ| := by linarith
  refine Integrable.mono' ((integrableOn_rpow_mul_exp hβ hγ).const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_contourIntegrand hJ ξ).comp (by fun_prop) fun y hy ↦ ?_
    exact mem_quadrant_of_im_pos hx hy
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦
      norm_vertical_le (by linarith) hC ξ hx hy)


/-- Positive reals lie in the closed quadrant minus `0`. -/
theorem ofReal_mem_quadrant {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ closedQuadrant \ {0} :=
  ⟨⟨by simpa using hx.le, by simp⟩, by simpa using hx.ne'⟩

/-- Integrability of the integrand on `(0, R]` (bound `C x^{-2/p}`). -/
theorem integrableOn_horizontal {p C : ℝ} {φ J : ℂ → ℂ} (hp : 2 < p) (hJ : IsContourKernel p φ J)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    (ξ R : ℝ) : IntegrableOn (fun x : ℝ ↦ contourIntegrand J ξ x) (Ioc 0 R) := by
  have hβ : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / p))) (Ioc 0 R) := by
    rcases le_total 0 R with hR | hR
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
        (intervalIntegral.intervalIntegrable_rpow' hβ)
    · rw [Ioc_eq_empty (by linarith)]
      exact integrableOn_empty
  refine Integrable.mono' (hint.const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine (continuousOn_contourIntegrand hJ ξ).comp (by fun_prop) fun x hx ↦ ?_
    exact ofReal_mem_quadrant hx.1
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hm := ofReal_mem_quadrant hx.1
    have h := norm_contourIntegrand_le hC ξ hm.1 hm.2
    simpa [Complex.norm_real, abs_of_pos hx.1] using h

/-- Cauchy's theorem on the rectangle with corners `ε` and `R + iT`. -/
theorem rect_identity {p : ℝ} {φ J : ℂ → ℂ} (hJ : IsContourKernel p φ J) (ξ : ℝ) {ε R T : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (hT : 0 ≤ T) :
    (∫ x in ε..R, contourIntegrand J ξ x) - (∫ x in ε..R, contourIntegrand J ξ (x + T * I)) +
      I • (∫ y in (0 : ℝ)..T, contourIntegrand J ξ (R + y * I)) -
      I • (∫ y in (0 : ℝ)..T, contourIntegrand J ξ (ε + y * I)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (contourIntegrand J ξ) (ε : ℂ) (R + T * I) ?_ ?_
  · simpa using h
  · refine (continuousOn_contourIntegrand hJ ξ).mono fun z hz ↦ ?_
    rw [mem_reProdIm] at hz
    simp only [ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, ofReal_im, add_im, mul_im, zero_add] at hz
    rw [uIcc_of_le hεR, uIcc_of_le hT] at hz
    have h1 := hz.1.1
    have h2 := hz.2.1
    rw [← Complex.re_add_im z]
    exact mem_quadrant_of_re_pos (by linarith) h2
  · refine DifferentiableOn.mul (hJ.differentiableOn.mono fun z hz ↦ ?_) (by fun_prop)
    rw [mem_reProdIm] at hz
    simp only [ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, ofReal_im, add_im, mul_im, zero_add] at hz
    rw [min_eq_left hεR, max_eq_right hεR, min_eq_left hT, max_eq_right hT] at hz
    exact ⟨by linarith [hz.1.1], hz.2.1⟩

/-- The rectangle identity after `T → ∞`. -/
theorem strip_identity {p C : ℝ} {φ J : ℂ → ℂ} (hp : 2 < p) (hJ : IsContourKernel p φ J)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    {ξ : ℝ} (hξ : |ξ| < Real.pi) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    (∫ x in ε..R, contourIntegrand J ξ x) +
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)) -
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (ε + y * I)) = 0 := by
  have hγ : 0 < Real.pi - |ξ| := by linarith
  have hC0 := contourKernel_const_nonneg hC
  have htop : Tendsto (fun T : ℝ ↦ ∫ x in ε..R, contourIntegrand J ξ (x + T * I)) atTop
      (𝓝 0) := by
    have hexp : Tendsto (fun T : ℝ ↦ C * Real.exp (-((Real.pi - |ξ|) * T)) * |R - ε|) atTop
        (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hγ)).const_mul C
      simpa using this.mul_const |R - ε|
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le hεR] at hx
    have hm := mem_quadrant_of_re_pos (x := x) (y := T) (by linarith [hx.1]) (by linarith)
    have h := norm_contourIntegrand_le hC ξ hm.1 hm.2
    have hn : 1 ≤ ‖(x : ℂ) + T * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + T * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    have hβ0 : -(2 / p) ≤ 0 := by
      have := div_pos two_pos (by linarith : 0 < p)
      linarith
    have hr : ‖(x : ℂ) + T * I‖ ^ (-(2 / p)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn hβ0
    have him : ((x : ℂ) + T * I).im = T := by simp
    rw [him] at h
    calc _ ≤ _ := h
      _ ≤ C * 1 * Real.exp (-((Real.pi - |ξ|) * T)) := by gcongr
      _ = _ := by ring
  have hR := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_vertical hp hJ hC hξ (x := R) (by linarith)) tendsto_id
  have hε' := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_vertical hp hJ hC hξ (x := ε) hε.le) tendsto_id
  have hlim := ((tendsto_const_nhds (x := ∫ x in ε..R, contourIntegrand J ξ x)).sub htop).add
    (hR.const_smul I) |>.sub (hε'.const_smul I)
  have heq : (fun T : ℝ ↦ (∫ x in ε..R, contourIntegrand J ξ x) -
      (∫ x in ε..R, contourIntegrand J ξ (x + T * I)) +
      I • (∫ y in (0 : ℝ)..id T, contourIntegrand J ξ (R + y * I)) -
      I • (∫ y in (0 : ℝ)..id T, contourIntegrand J ξ (ε + y * I))) =ᶠ[atTop] fun _ ↦ 0 :=
    (eventually_ge_atTop 0).mono fun T hT ↦ rect_identity hJ ξ hε hεR hT
  have := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  simpa using this

/-- The quadrant identity after `ε → 0`:
`∫₀^R J(x) cos(ξx) dx + i ∫₀^∞ J(R+iy) cos(ξ(R+iy)) dy - i ∫₀^∞ J(iy) cosh(ξy) dy = 0`. -/
theorem quadrant_identity {p C : ℝ} {φ J : ℂ → ℂ} (hp : 2 < p) (hJ : IsContourKernel p φ J)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    {ξ : ℝ} (hξ : |ξ| < Real.pi) {R : ℝ} (hR : 0 < R) :
    (∫ x in (0 : ℝ)..R, contourIntegrand J ξ x) +
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)) -
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (y * I)) = 0 := by
  have hβ : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have hγ : 0 < Real.pi - |ξ| := by linarith
  -- the bottom edge
  have h1 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..R, contourIntegrand J ξ x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, contourIntegrand J ξ x)) := by
    have hint : IntegrableOn (fun x : ℝ ↦ contourIntegrand J ξ x) (uIcc 0 R) := by
      rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
      exact integrableOn_horizontal hp hJ hC ξ R
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint 0 left_mem_uIcc
    refine hc.tendsto.mono_left (nhdsWithin_le_of_mem ?_)
    rw [uIcc_of_le hR.le]
    exact Icc_mem_nhdsGT hR
  -- the left edge, by dominated convergence
  have h2 : Tendsto (fun ε : ℝ ↦ ∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (ε + y * I)) (𝓝[>] 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (y * I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ C * (y ^ (-(2 / p)) * Real.exp (-(Real.pi - |ξ|) * y))) ?_ ?_
      ((integrableOn_rpow_mul_exp hβ hγ).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (integrableOn_vertical hp hJ hC hξ (le_of_lt hε)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦
        norm_vertical_le (by linarith) hC ξ (le_of_lt hε) hy)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
      have hm : (y : ℂ) * I ∈ closedQuadrant \ {0} := by
        simpa using mem_quadrant_of_im_pos (le_refl 0) hy
      refine ((continuousOn_contourIntegrand hJ ξ) _ hm).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ ↦ (ε : ℂ) + y * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mem_quadrant_of_im_pos (le_of_lt hε) hy
  have hlim := (h1.add (tendsto_const_nhds
    (x := I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I))))).sub (h2.const_smul I)
  have heq : (fun ε : ℝ ↦ (∫ x in ε..R, contourIntegrand J ξ x) +
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)) -
      I • (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (ε + y * I))) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact strip_identity hp hJ hC hξ hε.1 hε.2.le
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds


/-- The right edge vanishes as `R → ∞`: `‖∫₀^∞ J(R+iy) cos(ξ(R+iy)) dy‖ = O(R^{-2/p})`. -/
theorem tendsto_rightEdge {p C : ℝ} {J : ℂ → ℂ} (hp : 2 < p)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    Tendsto (fun R : ℝ ↦ ∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)) atTop (𝓝 0) := by
  have hγ : 0 < Real.pi - |ξ| := by linarith
  have hC0 := contourKernel_const_nonneg hC
  have hβ : 0 < 2 / p := div_pos two_pos (by linarith)
  set M := ∫ y in Ioi (0 : ℝ), C * Real.exp (-(Real.pi - |ξ|) * y) with hM
  have hlim : Tendsto (fun R : ℝ ↦ R ^ (-(2 / p)) * M) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hβ).mul_const M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hint : IntegrableOn (fun y : ℝ ↦ R ^ (-(2 / p)) * (C * Real.exp (-(Real.pi - |ξ|) * y)))
      (Ioi 0) := ((exp_neg_integrableOn_Ioi 0 hγ).const_mul C).const_mul _
  calc ‖∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)‖
      ≤ ∫ y in Ioi (0 : ℝ), R ^ (-(2 / p)) * (C * Real.exp (-(Real.pi - |ξ|) * y)) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
        have hm := mem_quadrant_of_re_pos (x := R) (y := y) hR (le_of_lt hy)
        have h := norm_contourIntegrand_le hC ξ hm.1 hm.2
        have hn : R ≤ ‖(R : ℂ) + y * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + y * I)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at this
          rwa [abs_of_pos hR] at this
        have hr : ‖(R : ℂ) + y * I‖ ^ (-(2 / p)) ≤ R ^ (-(2 / p)) :=
          Real.rpow_le_rpow_of_nonpos hR hn (by linarith)
        have him : ((R : ℂ) + y * I).im = y := by simp
        rw [him] at h
        calc _ ≤ _ := h
          _ ≤ C * R ^ (-(2 / p)) * Real.exp (-((Real.pi - |ξ|) * y)) := by gcongr
          _ = _ := by ring_nf
    _ = R ^ (-(2 / p)) * M := by rw [hM, integral_const_mul]

end PositivityAux

open PositivityAux in
/-- The contour identity of §8: for `p > 2` and a contour kernel `J` (`IsContourKernel`), for
`|ξ| < π`, `2 ∫₀^R φ(x) cos(ξx) dx → 2 ∫₀^∞ Re J(iy) cosh(ξy) dy` as `R → ∞`. Cauchy's theorem
on the rectangles `[ε, R] × [0, T]`, then `T → ∞`, `ε → 0`, and `R → ∞`. -/
theorem contourIdentity {p : ℝ} (hp : 2 < p) {φ J : ℂ → ℂ} (hJ : IsContourKernel p φ J) :
    ContourIdentityStatement φ J := by
  intro ξ hξ
  obtain ⟨C, hC⟩ := hJ.bound
  have hξ' : |ξ| < Real.pi := abs_lt.2 ⟨hξ.1, hξ.2⟩
  -- the real part of the left edge
  have hleft : (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (y * I)).re =
      ∫ y in Ioi (0 : ℝ), (J (y * I)).re * Real.cosh (ξ * y) := by
    have hint := integrableOn_vertical hp hJ hC hξ' (x := 0) le_rfl
    simp only [ofReal_zero, zero_add] at hint
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have : Complex.cos (ξ * (y * I)) = (Real.cosh (ξ * y) : ℂ) := by
      rw [← mul_assoc, Complex.cos_mul_I]; push_cast; ring_nf
    simp only
    rw [Complex.reCLM_apply, contourIntegrand, this, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  -- the bottom edge
  have hbot : ∀ R : ℝ, 0 < R → (∫ x in (0 : ℝ)..R, contourIntegrand J ξ x).im =
      ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x) := by
    intro R hR
    have hint : IntervalIntegrable (fun x : ℝ ↦ contourIntegrand J ξ x) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (integrableOn_horizontal hp hJ hC ξ R)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le hR.le] at hx
    have : Complex.cos (ξ * x) = (Real.cos (ξ * x) : ℂ) := by push_cast; ring_nf
    rw [Complex.imCLM_apply, contourIntegrand, this, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, hJ.im_eq x hx.1]
  have key : ∀ R : ℝ, 0 < R → 2 * ∫ x in (0 : ℝ)..R, (φ x).re * Real.cos (ξ * x) =
      coshTransform (fun y ↦ (J (y * I)).re) ξ -
        2 * (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)).re := by
    intro R hR
    have h := congrArg Complex.im (quadrant_identity hp hJ hC hξ' hR)
    simp only [sub_im, add_im, smul_eq_mul, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      zero_im] at h
    rw [hbot R hR, hleft] at h
    rw [coshTransform]
    linarith
  have hlim := tendsto_rightEdge hp hC hξ'
  have hre : Tendsto (fun R : ℝ ↦ coshTransform (fun y ↦ (J (y * I)).re) ξ -
      2 * (∫ y in Ioi (0 : ℝ), contourIntegrand J ξ (R + y * I)).re) atTop
      (𝓝 (coshTransform (fun y ↦ (J (y * I)).re) ξ)) := by
    have := (tendsto_const_nhds (x := coshTransform (fun y ↦ (J (y * I)).re) ξ)).sub
      ((Complex.continuous_re.tendsto 0).comp hlim |>.const_mul 2)
    simpa using this
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (key R hR).symm

namespace PositivityAux

/-- The Poisson kernel `P_ε(t) = ε / (ε² + t²)`. -/
def poissonKer (ε t : ℝ) : ℝ := ε / (ε ^ 2 + t ^ 2)

/-- `P_ε ≥ 0`. -/
theorem poissonKer_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ poissonKer ε t := by
  unfold poissonKer; positivity

/-- `P_ε(t) ≤ ε / δ²` for `|t| ≥ δ > 0`. -/
theorem poissonKer_le_of_le {ε δ t : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (ht : δ ≤ |t|) :
    poissonKer ε t ≤ ε / δ ^ 2 := by
  unfold poissonKer
  have h1 : δ ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; gcongr
  exact div_le_div_of_nonneg_left hε (by positivity) (by nlinarith)

/-- `P_ε(t) ≤ 1 / ε`. -/
theorem poissonKer_le_inv {ε : ℝ} (hε : 0 < ε) (t : ℝ) : poissonKer ε t ≤ 1 / ε := by
  unfold poissonKer
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg t]

/-- `P_ε` is continuous. -/
theorem continuous_poissonKer {ε : ℝ} (hε : 0 < ε) : Continuous (poissonKer ε) := by
  change Continuous fun t ↦ ε / (ε ^ 2 + t ^ 2)
  exact continuous_const.div (continuous_const.add (continuous_pow 2)) fun t ↦
    (by positivity : 0 < ε ^ 2 + t ^ 2).ne'

/-- `∫_a^b P_ε(t - ξ) dt = arctan((b - ξ)/ε) - arctan((a - ξ)/ε)`. -/
theorem integral_poissonKer {ε : ℝ} (hε : 0 < ε) (a b ξ : ℝ) :
    ∫ t in a..b, poissonKer ε (t - ξ) =
      Real.arctan ((b - ξ) / ε) - Real.arctan ((a - ξ) / ε) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.arctan ((t - ξ) / ε)) (fun t _ ↦ ?_)
    (((continuous_poissonKer hε).comp (continuous_sub_right ξ)).intervalIntegrable _ _)
  have h := (Real.hasDerivAt_arctan ((t - ξ) / ε)).comp t
    (((hasDerivAt_id t).sub_const ξ).div_const ε)
  have e : poissonKer ε (t - ξ) = 1 / (1 + ((t - ξ) / ε) ^ 2) * (1 / ε) := by
    rw [poissonKer]
    field_simp
  rw [e]
  exact h

/-- `0 ≤ ∫₀^π P_ε(t - ξ) dt ≤ π` for `ξ ∈ [0, π]`. -/
theorem integral_poissonKer_le {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    ∫ t in (0 : ℝ)..Real.pi, poissonKer ε (t - ξ) ≤ Real.pi := by
  rw [integral_poissonKer hε]
  linarith [Real.arctan_lt_pi_div_two ((Real.pi - ξ) / ε),
    Real.neg_pi_div_two_lt_arctan ((0 - ξ) / ε)]

/-- `∫₀^π P_ε(t - ξ) dt → π` as `ε → 0⁺`, for `0 < ξ < π`. -/
theorem tendsto_integral_poissonKer {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi) :
    Tendsto (fun ε ↦ ∫ t in (0 : ℝ)..Real.pi, poissonKer ε (t - ξ)) (𝓝[>] 0)
      (𝓝 Real.pi) := by
  have h1 : Tendsto (fun ε : ℝ ↦ Real.arctan ((Real.pi - ξ) / ε)) (𝓝[>] 0)
      (𝓝 (Real.pi / 2)) := by
    refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith [hξ.2] : 0 < Real.pi - ξ)).congr
      fun ε ↦ (div_eq_mul_inv _ _).symm
  have h2 : Tendsto (fun ε : ℝ ↦ Real.arctan ((0 - ξ) / ε)) (𝓝[>] 0)
      (𝓝 (-(Real.pi / 2))) := by
    refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
    exact (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith [hξ.1] : 0 - ξ < 0)).congr
      fun ε ↦ (div_eq_mul_inv _ _).symm
  have h := h1.sub h2
  rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_poissonKer hε _ _ _).symm


/-- Interval integrability of `g(η) P_ε(η + c)`. -/
theorem intervalIntegrable_mul_poissonKer {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    IntervalIntegrable (fun η ↦ g η * poissonKer ε (η + c)) volume a b :=
  hg.mul_continuousOn
    ((continuous_poissonKer hε).comp (continuous_id.add continuous_const)).continuousOn

/-- The Poisson kernel is an approximate identity: for `g` integrable on `[0, π]` and continuous
at `ξ ∈ (0, π)`, `∫₀^π g(η) (P_ε(η - ξ) + P_ε(η + ξ)) dη → π g(ξ)` as `ε → 0⁺`. -/
theorem tendsto_integral_mul_poissonKer {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 Real.pi) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 Real.pi)
    (hc : ContinuousAt g ξ) :
    Tendsto (fun ε ↦ ∫ η in (0 : ℝ)..Real.pi,
      g η * (poissonKer ε (η - ξ) + poissonKer ε (η + ξ))) (𝓝[>] 0)
      (𝓝 (Real.pi * g ξ)) := by
  have hpi := Real.pi_pos
  have hgc : IntervalIntegrable (fun η ↦ g η - g ξ) volume 0 Real.pi :=
    hg.sub intervalIntegrable_const
  -- the main term
  have hA : Tendsto (fun ε ↦ ∫ η in (0 : ℝ)..Real.pi, (g η - g ξ) * poissonKer ε (η - ξ))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro e he
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hc (e / (4 * Real.pi)) (by positivity)
    set M := ∫ η in (0 : ℝ)..Real.pi, |g η - g ξ|
    have hM : 0 ≤ M := intervalIntegral.integral_nonneg hpi.le fun _ _ ↦ abs_nonneg _
    refine ⟨e * δ ^ 2 / (2 * (M + 1)), by positivity, fun ε hε hεd ↦ ?_⟩
    have hε0 : 0 < ε := hε
    rw [dist_zero_right] at hεd ⊢
    rw [Real.norm_eq_abs, abs_of_pos hε0] at hεd
    have hPint : IntervalIntegrable (fun η ↦ poissonKer ε (η - ξ)) volume 0 Real.pi :=
      ((continuous_poissonKer hε0).comp (continuous_sub_right ξ)).intervalIntegrable _ _
    have hbd : ‖∫ η in (0 : ℝ)..Real.pi, (g η - g ξ) * poissonKer ε (η - ξ)‖ ≤
        ∫ η in (0 : ℝ)..Real.pi, (e / (4 * Real.pi) * poissonKer ε (η - ξ) +
          ε / δ ^ 2 * |g η - g ξ|) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hpi.le
        (Eventually.of_forall fun η _ ↦ ?_) ((hPint.const_mul _).add (hgc.abs.const_mul _))
      have hP := poissonKer_nonneg hε0.le (η - ξ)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP]
      by_cases hη : |η - ξ| < δ
      · have h1 : |g η - g ξ| < e / (4 * Real.pi) := by
          have := hδg (by rwa [Real.dist_eq])
          rwa [Real.dist_eq] at this
        have : 0 ≤ ε / δ ^ 2 * |g η - g ξ| := by positivity
        nlinarith
      · push Not at hη
        have h2 := poissonKer_le_of_le hε0.le hδ hη
        have : 0 ≤ e / (4 * Real.pi) * poissonKer ε (η - ξ) := by positivity
        have h3 : |g η - g ξ| * poissonKer ε (η - ξ) ≤ |g η - g ξ| * (ε / δ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        linarith
    have heq : ∫ η in (0 : ℝ)..Real.pi, (e / (4 * Real.pi) * poissonKer ε (η - ξ) +
          ε / δ ^ 2 * |g η - g ξ|) =
        e / (4 * Real.pi) * (∫ η in (0 : ℝ)..Real.pi, poissonKer ε (η - ξ)) +
          ε / δ ^ 2 * M := by
      rw [intervalIntegral.integral_add (hPint.const_mul _) (hgc.abs.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hP1 := integral_poissonKer_le hε0 ξ
    have hP0 : 0 ≤ ∫ η in (0 : ℝ)..Real.pi, poissonKer ε (η - ξ) :=
      intervalIntegral.integral_nonneg hpi.le fun η _ ↦ poissonKer_nonneg hε0.le _
    have h4 : e / (4 * Real.pi) * (∫ η in (0 : ℝ)..Real.pi, poissonKer ε (η - ξ)) ≤ e / 4 := by
      calc _ ≤ e / (4 * Real.pi) * Real.pi := by gcongr
        _ = e / 4 := by field_simp
    have h5 : ε / δ ^ 2 * M ≤ e / 2 := by
      have hδ2 : 0 < δ ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ2]
      have : ε * (2 * (M + 1)) < e * δ ^ 2 := by
        rwa [lt_div_iff₀ (by positivity)] at hεd
      nlinarith
    linarith
  -- the mass of the kernel
  have hB : Tendsto (fun ε ↦ g ξ * ∫ η in (0 : ℝ)..Real.pi, poissonKer ε (η - ξ)) (𝓝[>] 0)
      (𝓝 (g ξ * Real.pi)) := (tendsto_integral_poissonKer hξ).const_mul _
  -- the reflected term
  have hC : Tendsto (fun ε ↦ ∫ η in (0 : ℝ)..Real.pi, g η * poissonKer ε (η + ξ)) (𝓝[>] 0)
      (𝓝 0) := by
    set N := ∫ η in (0 : ℝ)..Real.pi, |g η|
    have hlim : Tendsto (fun ε : ℝ ↦ ε / ξ ^ 2 * N) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ε : ℝ ↦ ε / ξ ^ 2 * N := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    calc ‖∫ η in (0 : ℝ)..Real.pi, g η * poissonKer ε (η + ξ)‖
        ≤ ∫ η in (0 : ℝ)..Real.pi, ε / ξ ^ 2 * |g η| := by
          refine intervalIntegral.norm_integral_le_of_norm_le hpi.le
            (Eventually.of_forall fun η hη ↦ ?_) (hg.abs.const_mul _)
          have hP := poissonKer_nonneg hε0.le (η + ξ)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP, mul_comm]
          refine mul_le_mul_of_nonneg_right (poissonKer_le_of_le hε0.le hξ.1 ?_)
            (abs_nonneg _)
          rw [abs_of_pos (by linarith [hη.1, hξ.1])]
          linarith [hη.1]
      _ = ε / ξ ^ 2 * N := intervalIntegral.integral_const_mul _ _
  have h := (hA.add hB).add hC
  rw [zero_add, add_zero, mul_comm] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have hPint : IntervalIntegrable (fun η ↦ poissonKer ε (η - ξ)) volume 0 Real.pi :=
    ((continuous_poissonKer hε0).comp (continuous_sub_right ξ)).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun η ↦ (g η - g ξ) * poissonKer ε (η - ξ)) volume 0
      Real.pi := by
    simpa [sub_eq_add_neg] using intervalIntegrable_mul_poissonKer hgc hε0 (-ξ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1
    (hPint.const_mul _), ← intervalIntegral.integral_add (h1.add (hPint.const_mul _))
    (intervalIntegrable_mul_poissonKer hg hε0 ξ)]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  ring


/-- The damped function `f(z) e^{-εz}` (Abel summation of the Fourier integral). -/
def damped (f : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ := f z * Complex.exp (-(ε : ℂ) * z)

/-- `e^{-εx}` is real on the real line. -/
theorem exp_neg_mul_ofReal (ε x : ℝ) :
    Complex.exp (-(ε : ℂ) * x) = (Real.exp (-ε * x) : ℂ) := by
  push_cast; ring_nf

/-- Damping preserves contour kernels: `J(z) e^{-εz}` is a contour kernel for `φ(z) e^{-εz}`. -/
theorem isContourKernel_damped {p ε : ℝ} (hε : 0 ≤ ε) {φ J : ℂ → ℂ}
    (hJ : IsContourKernel p φ J) : IsContourKernel p (damped φ ε) (damped J ε) where
  continuousOn := by
    unfold damped
    exact hJ.continuousOn.mul (by fun_prop)
  differentiableOn := by
    unfold damped
    exact hJ.differentiableOn.mul (by fun_prop)
  im_eq x hx := by
    simp only [damped, exp_neg_mul_ofReal, mul_im, mul_re, ofReal_re, ofReal_im, mul_zero,
      zero_add, sub_zero, hJ.im_eq x hx]
  bound := by
    obtain ⟨C, hC⟩ := hJ.bound
    refine ⟨C, fun z hz hz0 ↦ ?_⟩
    rw [damped, norm_mul, Complex.norm_exp]
    have h1 : Real.exp ((-(ε : ℂ) * z).re) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        Left.neg_nonpos_iff]
      exact mul_nonneg hε hz.1
    calc ‖J z‖ * _ ≤ ‖J z‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hC z hz hz0

/-- The damped Fourier integrand is integrable on `(0, ∞)`. -/
theorem integrableOn_damped_re {p C ε : ℝ} (hp : 2 < p) (hε : 0 < ε) {φ J : ℂ → ℂ}
    (hJ : IsContourKernel p φ J)
    (hC : ∀ z ∈ closedQuadrant, z ≠ 0 →
      ‖J z‖ ≤ C * ‖z‖ ^ (-(2 / p)) * Real.exp (-(Real.pi * z.im)))
    (ξ : ℝ) : IntegrableOn (fun x : ℝ ↦ (damped φ ε x).re * Real.cos (ξ * x)) (Ioi 0) := by
  have hβ : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have heq : EqOn (fun x : ℝ ↦ (J x).im * Real.exp (-ε * x) * Real.cos (ξ * x))
      (fun x : ℝ ↦ (damped φ ε x).re * Real.cos (ξ * x)) (Ioi 0) := by
    intro x hx
    simp only [damped, exp_neg_mul_ofReal, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      hJ.im_eq x hx]
  refine IntegrableOn.congr_fun ?_ heq measurableSet_Ioi
  refine Integrable.mono' ((integrableOn_rpow_mul_exp hβ hε).const_mul C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hc : ContinuousOn (fun x : ℝ ↦ J x) (Ioi 0) :=
      hJ.continuousOn.comp continuous_ofReal.continuousOn fun x hx ↦ ofReal_mem_quadrant hx
    exact ((Complex.continuous_im.comp_continuousOn hc).mul (by fun_prop)).mul (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hm := ofReal_mem_quadrant hx0
    have h := hC x hm.1 hm.2
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, ofReal_im, mul_zero,
      neg_zero, Real.exp_zero, mul_one] at h
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := Complex.abs_im_le_norm (J x)
    have h2 := Real.abs_cos_le_one (ξ * x)
    calc |(J x).im| * Real.exp (-ε * x) * |Real.cos (ξ * x)|
        ≤ ‖J x‖ * Real.exp (-ε * x) * 1 := by gcongr
      _ ≤ C * x ^ (-(2 / p)) * Real.exp (-ε * x) * 1 := by gcongr
      _ = _ := by ring

/-- The contour identity for the damped kernel, with an absolutely convergent Fourier integral:
`2 ∫₀^∞ φ(x) e^{-εx} cos(ξx) dx = 2 ∫₀^∞ Re(J(iy) e^{-iεy}) cosh(ξy) dy`. -/
theorem damped_identity {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) {φ J : ℂ → ℂ}
    (hJ : IsContourKernel p φ J) {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi) Real.pi) :
    2 * ∫ x in Ioi (0 : ℝ), (damped φ ε x).re * Real.cos (ξ * x) =
      coshTransform (fun y ↦ (damped J ε (y * I)).re) ξ := by
  obtain ⟨C, hC⟩ := hJ.bound
  have h1 := contourIdentity hp (isContourKernel_damped hε.le hJ) ξ hξ
  have h2 := (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_damped_re hp hε hJ hC ξ)
    tendsto_id).const_mul 2
  exact tendsto_nhds_unique h2 h1

/-- `cos(ξ · iy) = cosh(ξ y)`. -/
theorem cos_mul_ofReal_mul_I (ξ y : ℝ) :
    Complex.cos (ξ * (y * I)) = (Real.cosh (ξ * y) : ℂ) := by
  rw [← mul_assoc, Complex.cos_mul_I]; push_cast; ring_nf

/-- Removing the damping on the imaginary axis: dominated convergence as `ε → 0⁺`. -/
theorem tendsto_coshTransform_damped {p : ℝ} (hp : 2 < p) {φ J : ℂ → ℂ}
    (hJ : IsContourKernel p φ J) {ξ : ℝ} (hξ : |ξ| < Real.pi) :
    Tendsto (fun ε ↦ coshTransform (fun y ↦ (damped J ε (y * I)).re) ξ) (𝓝[>] 0)
      (𝓝 (coshTransform (fun y ↦ (J (y * I)).re) ξ)) := by
  obtain ⟨C, hC⟩ := hJ.bound
  have hβ : -1 < -(2 / p) := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).2 hp
    linarith
  have hγ : 0 < Real.pi - |ξ| := by linarith
  have hcJ : ContinuousOn (fun y : ℝ ↦ J (y * I)) (Ioi 0) :=
    hJ.continuousOn.comp (by fun_prop) fun y hy ↦ by
      simpa using mem_quadrant_of_im_pos (le_refl 0) hy
  unfold coshTransform
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ C * (y ^ (-(2 / p)) * Real.exp (-(Real.pi - |ξ|) * y))) ?_ ?_
    ((integrableOn_rpow_mul_exp hβ hγ).const_mul C) ?_).const_mul 2
  · refine Eventually.of_forall fun ε ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    simp only [damped]
    exact (Complex.continuous_re.comp_continuousOn (hcJ.mul (by fun_prop))).mul (by fun_prop)
  · refine Eventually.of_forall fun ε ↦ ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hy0 : (0 : ℝ) < y := hy
    have h := norm_vertical_le (by linarith) hC ξ (x := 0) le_rfl hy0
    simp only [ofReal_zero, zero_add] at h
    rw [contourIntegrand, norm_mul, cos_mul_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _)] at h
    have he : ‖Complex.exp (-(ε : ℂ) * (y * I))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.cosh_pos _)]
    calc |(damped J ε (y * I)).re| * Real.cosh (ξ * y)
        ≤ ‖J (y * I)‖ * Real.cosh (ξ * y) := by
          gcongr
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [damped, norm_mul, he, mul_one]
      _ ≤ _ := h
  · refine Eventually.of_forall fun y ↦ ?_
    have hc : Continuous fun ε : ℝ ↦ (damped J ε (y * I)).re * Real.cosh (ξ * y) :=
      (Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_ofReal.neg.mul continuous_const)))).mul continuous_const
    simpa [damped] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- `∫₀^∞ cos(a x) e^{-εx} dx = ε / (ε² + a²)`. -/
theorem integral_cos_mul_exp {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.cos (a * x) * Real.exp (-ε * x) = poissonKer ε a := by
  set c : ℂ := -(ε : ℂ) + a * I with hcdef
  have hc : c.re < 0 := by simp [hcdef]; linarith
  have h := integral_exp_mul_complex_Ioi hc 0
  have hint := integrableOn_exp_mul_complex_Ioi hc 0
  have hre : ∀ x : ℝ, (Complex.exp (c * x)).re = Real.cos (a * x) * Real.exp (-ε * x) := by
    intro x
    rw [Complex.exp_re]
    simp [hcdef]
    ring_nf
  calc ∫ x in Ioi (0 : ℝ), Real.cos (a * x) * Real.exp (-ε * x)
      = ∫ x in Ioi (0 : ℝ), (Complex.exp (c * x)).re := by simp only [hre]
    _ = (∫ x in Ioi (0 : ℝ), Complex.exp (c * x)).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]; rfl
    _ = poissonKer ε a := by
        rw [h]
        simp only [ofReal_zero, mul_zero, Complex.exp_zero, poissonKer]
        rw [neg_div, neg_re, Complex.div_re]
        simp [hcdef, Complex.normSq]
        field_simp

/-- `∫₀^∞ cos(ηx) cos(ξx) e^{-εx} dx = (P_ε(η - ξ) + P_ε(η + ξ)) / 2`. -/
theorem integral_cos_mul_cos_mul_exp {ε : ℝ} (hε : 0 < ε) (η ξ : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.cos (η * x) * Real.cos (ξ * x) * Real.exp (-ε * x) =
      (poissonKer ε (η - ξ) + poissonKer ε (η + ξ)) / 2 := by
  have hint : ∀ a : ℝ, IntegrableOn (fun x ↦ Real.cos (a * x) * Real.exp (-ε * x)) (Ioi 0) := by
    intro a
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hε) (by fun_prop) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hpt : ∀ x : ℝ, Real.cos (η * x) * Real.cos (ξ * x) * Real.exp (-ε * x) =
      (Real.cos ((η - ξ) * x) * Real.exp (-ε * x) +
        Real.cos ((η + ξ) * x) * Real.exp (-ε * x)) / 2 := by
    intro x
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp only [hpt]
  rw [integral_div, integral_add (hint _) (hint _), integral_cos_mul_exp hε,
    integral_cos_mul_exp hε]

/-- `Re φ(x) = π⁻¹ ∫₀^π g(η) cos(ηx) dη` for a cosine representation with real density. -/
theorem re_eq_of_cosineRepresentation {φ : ℂ → ℂ} {g : ℝ → ℝ}
    (hrep : CosineRepresentation φ (fun ξ ↦ (g ξ : ℂ))) (x : ℝ) :
    (φ x).re = Real.pi⁻¹ * ∫ η in (0 : ℝ)..Real.pi, g η * Real.cos (η * x) := by
  rw [hrep x]
  have h : ∫ η in (0 : ℝ)..Real.pi, (g η : ℂ) * Complex.cos (η * x) =
      ((∫ η in (0 : ℝ)..Real.pi, g η * Real.cos (η * x) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    push_cast; ring_nf
  rw [h, ← ofReal_inv, ← ofReal_mul, ofReal_re]

/-- Fubini for the damped Fourier integral of a cosine representation: it is the Poisson
integral `π⁻¹ ∫₀^π g(η) (P_ε(η - ξ) + P_ε(η + ξ)) dη`. -/
theorem damped_cosine {ε : ℝ} (hε : 0 < ε) {φ : ℂ → ℂ} {g : ℝ → ℝ}
    (hgi : IntervalIntegrable g volume 0 Real.pi)
    (hrep : CosineRepresentation φ (fun ξ ↦ (g ξ : ℂ))) (ξ : ℝ) :
    2 * ∫ x in Ioi (0 : ℝ), (damped φ ε x).re * Real.cos (ξ * x) =
      Real.pi⁻¹ * ∫ η in (0 : ℝ)..Real.pi,
        g η * (poissonKer ε (η - ξ) + poissonKer ε (η + ξ)) := by
  have hpi := Real.pi_pos
  set F : ℝ → ℝ → ℝ := fun x η ↦ g η * (Real.cos (η * x) * Real.cos (ξ * x) *
    Real.exp (-ε * x)) with hF
  have h1 : ∀ x : ℝ, (damped φ ε x).re * Real.cos (ξ * x) =
      Real.pi⁻¹ * ∫ η in Ioc (0 : ℝ) Real.pi, F x η := by
    intro x
    simp only [damped, exp_neg_mul_ofReal, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
      re_eq_of_cosineRepresentation hrep x, intervalIntegral.integral_of_le hpi.le, hF]
    rw [mul_assoc, mul_assoc, ← integral_mul_const]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    simp only
    ring
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 Real.pi))) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hε).mul_prod hgi.1.norm) ?_ ?_
    · exact hgi.1.aestronglyMeasurable.comp_snd.mul (Continuous.aestronglyMeasurable
        (by fun_prop))
    · refine Eventually.of_forall fun z ↦ ?_
      simp only [Function.uncurry, hF, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 := Real.abs_cos_le_one (z.2 * z.1)
      have h3 := Real.abs_cos_le_one (ξ * z.1)
      calc |g z.2| * (|Real.cos (z.2 * z.1)| * |Real.cos (ξ * z.1)| * Real.exp (-ε * z.1))
          ≤ |g z.2| * (1 * 1 * Real.exp (-ε * z.1)) := by gcongr
        _ = _ := by ring
  have h2 : ∫ x in Ioi (0 : ℝ), ∫ η in Ioc (0 : ℝ) Real.pi, F x η =
      ∫ η in Ioc (0 : ℝ) Real.pi, ∫ x in Ioi (0 : ℝ), F x η := integral_integral_swap hint
  have h3 : ∀ η : ℝ, ∫ x in Ioi (0 : ℝ), F x η =
      g η * ((poissonKer ε (η - ξ) + poissonKer ε (η + ξ)) / 2) := by
    intro η
    simp only [hF]
    rw [integral_const_mul, integral_cos_mul_cos_mul_exp hε]
  simp only [h1, integral_const_mul, h2, h3, intervalIntegral.integral_of_le hpi.le]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  simp only
  ring


/-- The density of a cosine representation from `AnalyticityStatement` is continuous on
`(-π, π)`: there it is `Re F(ξ) / (π² - ξ²)^{1-2/p}` with `F` holomorphic. -/
theorem continuousAt_of_analytic {p : ℝ} {g : ℝ → ℝ} {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F {ξ | |ξ.re| < 3 * Real.pi})
    (hFg : ∀ ξ : ℝ, ξ ∈ Ioo (-Real.pi) Real.pi →
      F ξ = (((Real.pi ^ 2 - ξ ^ 2) ^ (1 - 2 / p) * g ξ : ℝ) : ℂ))
    {ξ : ℝ} (hξ : ξ ∈ Ioo (-Real.pi) Real.pi) : ContinuousAt g ξ := by
  have hpi := Real.pi_pos
  have hopen : IsOpen {ξ : ℂ | |ξ.re| < 3 * Real.pi} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hmem : (ξ : ℂ) ∈ {ξ : ℂ | |ξ.re| < 3 * Real.pi} := by
    change |(ξ : ℂ).re| < 3 * Real.pi
    rw [ofReal_re, abs_lt]
    constructor <;> linarith [hξ.1, hξ.2]
  have hFc : ContinuousAt (fun η : ℝ ↦ (F η).re) ξ :=
    Complex.continuous_re.continuousAt.comp
      ((hFd.differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp
        continuous_ofReal.continuousAt)
  have hpos : 0 < Real.pi ^ 2 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hw : ContinuousAt (fun η : ℝ ↦ (Real.pi ^ 2 - η ^ 2) ^ (1 - 2 / p)) ξ :=
    (continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (Or.inl hpos.ne')
  refine (hFc.div hw (Real.rpow_pos_of_pos hpos _).ne').congr ?_
  filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with η hη
  have hpos' : 0 < Real.pi ^ 2 - η ^ 2 := by nlinarith [hη.1, hη.2]
  change (F η).re / _ = g η
  rw [hFg η hη, ofReal_re]
  field_simp [(Real.rpow_pos_of_pos hpos' (1 - 2 / p)).ne']

end PositivityAux

open PositivityAux in
/-- Formula (1.7) for `p > 2`: `K_p(y) = Re J_p(iy)` is positive and continuous on `(0, ∞)`,
`K_p(y) ≤ C y^{-2/p} e^{-πy}`, and `φ̂_p = 2 ∫₀^∞ K_p(y) cosh(ξy) dy`, both as the improper
Fourier integral on `(-π, π)` (`contourIdentity`) and as the density of the cosine
representation of Theorem 1.3. The latter is identified with the former by Abel summation:
the damped integrals `2 ∫₀^∞ φ(x) e^{-εx} cos(ξx) dx` are, by the contour identity for
`J(z) e^{-εz}`, cosh transforms tending to `2 ∫₀^∞ K_p(y) cosh(ξy) dy`, and, by Fubini,
Poisson integrals of the density tending to its value at `ξ`. -/
theorem positiveIntegral {p : ℝ} (hp : 2 < p) {φ W Υ ρ : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : IsExtremal p φ) (heven : ∀ z, φ (-z) = φ z) (hreal : ∀ z, φ (conj z) = conj (φ z))
    (hzeros : RealSimpleZeros φ) (hℓ : 0 < ellP p)
    (hΥ : IsPeriodicPrimitive p Υ)
    (hΨ : ImagAxisPhaseStatement p W) (hax : UpsilonImAxisStatement p)
    (hhalf : UpsilonImHalfLineStatement p)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hiy : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ Ω)
    (hA : AmplitudeIdentityStatement p φ ρ Ω) (hJ : IsContourKernel p φ (jFun p ρ))
    (hT : AnalyticityStatement p φ) :
    PositiveIntegralStatement p φ := by
  set J := jFun p ρ
  have hpi := Real.pi_pos
  obtain ⟨C, hC⟩ := hJ.bound
  have hstrip := phaseStrip hp hΥ (mul_pos (by linarith) hℓ) hH hρ hiy hΨ hax hhalf
  have hKpos : ∀ y : ℝ, 0 < y → 0 < (J (y * I)).re := by
    intro y hy
    obtain ⟨him, hre⟩ := imaginaryAxis_real_pos hφ.1.1.1.1.continuous heven hreal hzeros.1
      hφ.1.2 y
    obtain ⟨h0, h1, -⟩ := hstrip y hy
    exact re_jFun_pos hA (hiy y hy) him hre h0 h1
  have hKcont : ContinuousOn (fun y : ℝ ↦ (J (y * I)).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn (hJ.continuousOn.comp (by fun_prop)
      fun y hy ↦ by simpa using mem_quadrant_of_im_pos (le_refl 0) hy)
  have hKbound : ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      (J (y * I)).re ≤ C * y ^ (-(2 / p)) * Real.exp (-(Real.pi * y)) := by
    refine ⟨C, fun y hy ↦ (Complex.re_le_norm _).trans ?_⟩
    have hm : (y : ℂ) * I ∈ closedQuadrant \ {0} := by
      simpa using mem_quadrant_of_im_pos (le_refl 0) hy
    have h := hC _ hm.1 hm.2
    simpa [Complex.norm_real, abs_of_pos hy] using h
  refine ⟨fun y ↦ (J (y * I)).re, hKcont, hKpos, hKbound, contourIdentity hp hJ, ?_⟩
  obtain ⟨g, -, hgi, hrep, ⟨F, hFd, hFg, -, -⟩, -⟩ := hT
  have hgK : ∀ ξ ∈ Ioo 0 Real.pi, g ξ = coshTransform (fun y ↦ (J (y * I)).re) ξ := by
    intro ξ hξ
    have hξ' : ξ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hξ.1], hξ.2⟩
    have hcont := continuousAt_of_analytic hFd hFg hξ'
    have hlim1 := tendsto_coshTransform_damped hp hJ (abs_lt.2 ⟨hξ'.1, hξ'.2⟩)
    have hlim2 := (tendsto_integral_mul_poissonKer hgi hξ hcont).const_mul Real.pi⁻¹
    have heq : (fun ε ↦ coshTransform (fun y ↦ (damped J ε (y * I)).re) ξ) =ᶠ[𝓝[>] 0]
        fun ε ↦ Real.pi⁻¹ * ∫ η in (0 : ℝ)..Real.pi,
          g η * (poissonKer ε (η - ξ) + poissonKer ε (η + ξ)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← damped_identity hp hε hJ hξ', damped_cosine hε hgi hrep ξ]
    have := tendsto_nhds_unique (hlim1.congr' heq) hlim2
    rw [this, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul]
  intro z
  rw [hrep z]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hne] with ξ hne hξ
  rw [uIoc_of_le hpi.le] at hξ
  rw [hgK ξ ⟨hξ.1, lt_of_le_of_ne hξ.2 hne⟩]

end PWExtremals
