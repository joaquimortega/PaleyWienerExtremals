/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.CauchyTransform

/-!
# The orthogonality relation (1.2) at the zeros of an extremal function

Proof of the external input `OrthogonalityInput` ([BCOS, Lemma 3.3(a)], the relation (1.2)
`eq:ortho1` of the paper): for every `p > 0`, every extremal function `φ` of `PW^p` and every
real zero `t` of `φ` (of any multiplicity),
`∫ x |φ(x)|^p / (x - t) dx = 0`.

The proof is the first-variation argument of [BCOS, Lemma 3.1] with `r(z) = z / (z - t)`,
written so that one argument covers every `p > 0`.

* The competitor is `shiftZero φ t ε z = ((1 + ε) z - t) · φ(z) / (z - t)` (the quotient is the
  entire function `dslope φ t`), which moves the zero `t` to `t / (1 + ε)` (and removes it for
  `ε = -1`). It is `φ` for `ε = 0`, it lies in `PW^p` and takes the value `1` at `0`; on the
  real line `|shiftZero φ t ε x| = |φ(x)| |1 + ε x/(x - t)|`. Only real `ε` is needed, because
  the kernel `x / (x - t)` is real.
* The mass `ε ↦ ∫ |shiftZero φ t ε|^p` is differentiable at `ε = 0` with derivative
  `p ∫ x |φ(x)|^p / (x - t) dx` (`hasDerivAt_lpMass_shiftZero`), by dominated convergence of
  the difference quotients. The domination is elementary: for `0 < |ε| ≤ 1`,
  `|(|1 + ε r|^p - 1) / ε| ≤ |1 + r|^p + |1 - r|^p + |r|` (`abs_quotient_le`; for `p ≤ 1` from
  `|a^p - 1| ≤ |a - 1|`, for `p ≥ 1` from the convexity of `|·|^p`), and the three terms
  multiplied by `|φ|^p` are `|shiftZero φ t 1|^p`, `|shiftZero φ t (-1)|^p` and the integrand of
  (1.2), which is absolutely integrable (`orthogonalityIntegrable`).
* Since `ε = 0` is a minimum of the mass, the derivative vanishes.

## Main results

* `orthogonalityInput_holds`: `OrthogonalityInput p φ` for every `p > 0` and every extremal `φ`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureOrthogonalityAux

/-! ### Scalar inequalities for `ε ↦ |1 + ε r|^p` -/

/-- For `0 < p ≤ 1` and `a ≥ 0`, `|a^p - 1| ≤ |a - 1|`. -/
theorem abs_rpow_sub_one_le {p a : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ a) :
    |a ^ p - 1| ≤ |a - 1| := by
  rcases le_total 1 a with h | h
  · have h1 : 1 ≤ a ^ p := Real.one_le_rpow h hp.le
    have h2 : a ^ p ≤ a := Real.rpow_le_self_of_one_le h hp1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1 : a ^ p ≤ 1 := Real.rpow_le_one ha h hp.le
    have h2 : a ≤ a ^ p := Real.self_le_rpow_of_le_one ha h hp1
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Two-point convexity of `|·|^p` for `p ≥ 1`:
`|a x + b y|^p ≤ a |x|^p + b |y|^p` when `a, b ≥ 0` and `a + b = 1`. -/
theorem abs_rpow_convex {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : ℝ) :
    |a * x + b * y| ^ p ≤ a * |x| ^ p + b * |y| ^ p := by
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 := (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab
  simp only [smul_eq_mul] at h2
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans h2

/-- The difference quotient of `ε ↦ |1 + ε r|^p` at `0`, for `0 < ε ≤ 1` and `p ≥ 1`: the
upper bound comes from `1 + ε r = (1 - ε) · 1 + ε (1 + r)` and the lower bound from
`1 = (1 + ε r) / (1 + ε) + ε (1 - r) / (1 + ε)`. -/
theorem abs_quotient_le_of_pos {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (r : ℝ) :
    |ε⁻¹ * (|1 + ε * r| ^ p - 1)| ≤ |1 + r| ^ p + |1 - r| ^ p := by
  have hA := abs_rpow_convex hp (sub_nonneg.2 hε1) hε.le (by ring) 1 (1 + r)
  have hB := abs_rpow_convex hp (a := 1 / (1 + ε)) (b := ε / (1 + ε)) (by positivity)
    (by positivity) (by field_simp) (1 + ε * r) (1 - r)
  have e1 : (1 - ε) * 1 + ε * (1 + r) = 1 + ε * r := by ring
  have e2 : 1 / (1 + ε) * (1 + ε * r) + ε / (1 + ε) * (1 - r) = 1 := by field_simp; ring
  rw [e1] at hA
  rw [e2] at hB
  simp only [abs_one, Real.one_rpow] at hA hB
  have hB' : 1 + ε ≤ |1 + ε * r| ^ p + ε * |1 - r| ^ p := by
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 1 + ε by positivity)
    have e3 : (1 + ε) * (1 / (1 + ε) * |1 + ε * r| ^ p + ε / (1 + ε) * |1 - r| ^ p) =
        |1 + ε * r| ^ p + ε * |1 - r| ^ p := by field_simp
    linarith
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    have e : ε⁻¹ * (|1 + ε * r| ^ p - 1) - -(|1 + r| ^ p + |1 - r| ^ p) =
        ε⁻¹ * (|1 + ε * r| ^ p + ε * |1 - r| ^ p - (1 + ε) + ε * (1 + |1 + r| ^ p)) := by
      field_simp; ring
    rw [e]
    have h : 0 ≤ ε * (1 + |1 + r| ^ p) := by positivity
    exact mul_nonneg (inv_nonneg.2 hε.le) (by linarith)
  · rw [← sub_nonneg]
    have e : |1 + r| ^ p + |1 - r| ^ p - ε⁻¹ * (|1 + ε * r| ^ p - 1) =
        ε⁻¹ * ((1 - ε) * 1 + ε * |1 + r| ^ p - |1 + ε * r| ^ p + ε * (1 + |1 - r| ^ p)) := by
      field_simp; ring
    rw [e]
    have h : 0 ≤ ε * (1 + |1 - r| ^ p) := by positivity
    exact mul_nonneg (inv_nonneg.2 hε.le) (by linarith)

/-- The difference quotient of `ε ↦ |1 + ε r|^p` at `0` is bounded by
`|1 + r|^p + |1 - r|^p + |r|` for `0 < |ε| ≤ 1` and every `p > 0`. -/
theorem abs_quotient_le {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : ε ≠ 0) (hε1 : |ε| ≤ 1) (r : ℝ) :
    |ε⁻¹ * (|1 + ε * r| ^ p - 1)| ≤ |1 + r| ^ p + |1 - r| ^ p + |r| := by
  have hP : 0 ≤ |1 + r| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have hM : 0 ≤ |1 - r| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_total p 1 with hp1 | hp1
  · have h1 := abs_rpow_sub_one_le hp hp1 (abs_nonneg (1 + ε * r))
    have h2 : |(|1 + ε * r| - 1)| ≤ |ε| * |r| := by
      have h := abs_abs_sub_abs_le (1 + ε * r) 1
      rwa [abs_one, add_sub_cancel_left, abs_mul] at h
    have hε0 : 0 < |ε| := abs_pos.2 hε
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hε0]
    nlinarith [abs_nonneg r]
  · rcases lt_or_gt_of_ne hε with hneg | hpos
    · have h := abs_quotient_le_of_pos hp1 (ε := -ε) (by linarith)
        (by rw [abs_of_neg hneg] at hε1; exact hε1) (-r)
      have e : (-ε)⁻¹ * (|1 + -ε * -r| ^ p - 1) = -(ε⁻¹ * (|1 + ε * r| ^ p - 1)) := by
        rw [neg_mul_neg, inv_neg, neg_mul]
      rw [e, abs_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h
      linarith [abs_nonneg r]
    · have h := abs_quotient_le_of_pos hp1 hpos (by rwa [abs_of_pos hpos] at hε1) r
      linarith [abs_nonneg r]

/-- `ε ↦ |1 + ε r|^p` has derivative `p r` at `0`, in difference-quotient form. -/
theorem tendsto_quotient (p r : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ * (|1 + ε * r| ^ p - 1)) (𝓝[≠] 0) (𝓝 (p * r)) := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε * r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add 1
  have h2 : HasDerivAt (fun ε : ℝ ↦ (1 + ε * r) ^ p) (p * r) 0 := by
    have h := h1.rpow_const (p := p) (Or.inl (by simp))
    simpa [mul_comm] using h
  have h3 : HasDerivAt (fun ε : ℝ ↦ |1 + ε * r| ^ p) (p * r) 0 := by
    refine h2.congr_of_eventuallyEq ?_
    have hpos : ∀ᶠ ε : ℝ in 𝓝 0, 0 < 1 + ε * r :=
      continuousAt_const.eventually_lt h1.continuousAt (by simp)
    filter_upwards [hpos] with ε hε
    rw [abs_of_pos hε]
  have h4 := hasDerivAt_iff_tendsto_slope_zero.1 h3
  simpa using h4

/-! ### The competitor moving a zero -/

/-- The competitor `z ↦ ((1 + ε) z - t) · φ(z) / (z - t)` of the first variation, i.e.
`φ(z) (1 + ε z / (z - t))`; the quotient `φ(z) / (z - t)` is the entire function `dslope φ t`
when `φ(t) = 0`. It moves the zero `t` of `φ` to `t / (1 + ε)` (for `ε = -1` it removes it). -/
def shiftZero (φ : ℂ → ℂ) (t ε : ℝ) (z : ℂ) : ℂ :=
  (((1 + ε : ℝ) : ℂ) * z - (t : ℂ)) * dslope φ (t : ℂ) z

/-- For `ε = 0` the competitor is `φ`. -/
theorem shiftZero_zero {φ : ℂ → ℂ} {t : ℝ} (ht : φ t = 0) : shiftZero φ t 0 = φ := by
  funext z
  have h := sub_smul_dslope φ (t : ℂ) z
  rw [ht, sub_zero, smul_eq_mul] at h
  simpa [shiftZero] using h

/-- The competitor takes the value `φ 0` at the origin. -/
theorem shiftZero_apply_zero {φ : ℂ → ℂ} {t : ℝ} (ht : φ t = 0) (ε : ℝ) :
    shiftZero φ t ε 0 = φ 0 := by
  have h := sub_smul_dslope φ (t : ℂ) 0
  rw [ht, sub_zero, smul_eq_mul] at h
  simpa [shiftZero] using h

/-- The competitor is entire. -/
theorem differentiable_shiftZero {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (t ε : ℝ) :
    Differentiable ℂ (shiftZero φ t ε) := by
  have hd : Differentiable ℂ (dslope φ (t : ℂ)) := differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 hφ.differentiableOn)
  exact ((differentiable_id.const_mul _).sub_const _).mul hd

/-- The competitor has exponential type at most `π`. -/
theorem hasExpTypeLE_shiftZero {φ : ℂ → ℂ} (hφ : HasExpTypeLE φ Real.pi) (t ε : ℝ) :
    HasExpTypeLE (shiftZero φ t ε) Real.pi := by
  have h1 : HasExpTypeLE (fun z : ℂ ↦ ((1 + ε : ℝ) : ℂ) * z + -(t : ℂ)) 0 :=
    (HasExpTypeLE.id.const_mul _).add (HasExpTypeLE.const _)
  have h := h1.mul (hφ.dslope Real.pi_pos.le (t : ℂ))
  rw [zero_add] at h
  convert h using 1
  funext z
  rw [shiftZero, sub_eq_add_neg]

/-- The modulus of the competitor on the real line:
`|shiftZero φ t ε x| = |φ(x)| |1 + ε x / (x - t)|` for `x ≠ t`. -/
theorem norm_shiftZero_ofReal {φ : ℂ → ℂ} {t : ℝ} (ht : φ t = 0) (ε : ℝ) {x : ℝ}
    (hx : x ≠ t) :
    ‖shiftZero φ t ε (x : ℂ)‖ = ‖φ x‖ * |1 + ε * (x / (x - t))| := by
  have hxt : x - t ≠ 0 := sub_ne_zero.2 hx
  have hne : (x : ℂ) ≠ (t : ℂ) := fun h ↦ hx (ofReal_injective h)
  have e : ((1 + ε : ℝ) : ℂ) * (x : ℂ) - (t : ℂ) = (((1 + ε) * x - t : ℝ) : ℂ) := by
    push_cast
    ring
  have e' : 1 + ε * (x / (x - t)) = ((1 + ε) * x - t) / (x - t) := by
    field_simp
    ring
  rw [shiftZero, dslope_of_ne _ hne, slope_def_field, ht, sub_zero, e, norm_mul, norm_div,
    ← ofReal_sub, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, e', abs_div]
  ring

/-- The `p`-th power of the modulus of the competitor on the real line. -/
theorem norm_shiftZero_ofReal_rpow {φ : ℂ → ℂ} {t : ℝ} (ht : φ t = 0) (p ε : ℝ) {x : ℝ}
    (hx : x ≠ t) :
    ‖shiftZero φ t ε (x : ℂ)‖ ^ p = ‖φ x‖ ^ p * |1 + ε * (x / (x - t))| ^ p := by
  rw [norm_shiftZero_ofReal ht ε hx, Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]

/-- The competitor has finite `L^p` mass: off `[t - 1, t + 1]` it is bounded by
`(1 + |ε| (1 + |t|)) |φ|`, and it is continuous. -/
theorem integrable_shiftZero {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {t : ℝ}
    (ht : φ t = 0) (ε : ℝ) : Integrable fun x : ℝ ↦ ‖shiftZero φ t ε (x : ℂ)‖ ^ p := by
  set zs := shiftZero φ t ε
  have hzc : Continuous zs := (differentiable_shiftZero hφ.1.1 t ε).continuous
  set K : ℝ := 1 + |ε| * (1 + |t|)
  have hK : 0 ≤ K := by positivity
  set g : ℝ → ℝ := fun x ↦ K ^ p * ‖φ (x : ℂ)‖ ^ p +
    (Icc (t - 1) (t + 1)).indicator (fun x ↦ ‖zs (x : ℂ)‖ ^ p) x
  have hg : Integrable g :=
    (hφ.2.const_mul (K ^ p)).add
      ((continuous_norm_rpow hp hzc).integrableOn_Icc.integrable_indicator measurableSet_Icc)
  refine hg.mono' (continuous_norm_rpow hp hzc).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hKφ : 0 ≤ K ^ p * ‖φ (x : ℂ)‖ ^ p :=
    mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hx : x ∈ Icc (t - 1) (t + 1)
  · simp only [g, indicator_of_mem hx]
    linarith
  · simp only [g, indicator_of_notMem hx, add_zero]
    have hξ1 : 1 < |x - t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hpos : 0 < |x - t| := by linarith
    have hxt : x ≠ t := fun h ↦ by rw [h, sub_self, abs_zero] at hξ1; linarith
    have hr : |x / (x - t)| ≤ 1 + |t| := by
      rw [abs_div, div_le_iff₀ hpos]
      calc |x| = |(x - t) + t| := by ring_nf
        _ ≤ |x - t| + |t| := abs_add_le _ _
        _ ≤ (1 + |t|) * |x - t| := by nlinarith [abs_nonneg t]
    have hfac : |1 + ε * (x / (x - t))| ≤ K := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hr (abs_nonneg ε)) 1
    rw [← Real.mul_rpow hK (norm_nonneg _)]
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [norm_shiftZero_ofReal ht ε hxt, mul_comm]
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)

/-- The competitor is admissible when `φ` is. -/
theorem shiftZero_mem_admissible {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ Admissible p)
    {t : ℝ} (ht : φ t = 0) (ε : ℝ) : shiftZero φ t ε ∈ Admissible p :=
  ⟨⟨hasExpTypeLE_shiftZero hφ.1.1 t ε, integrable_shiftZero hp hφ.1 ht ε⟩,
    (shiftZero_apply_zero ht ε).trans hφ.2⟩

/-! ### The first variation -/

/-- The first variation of the mass along the competitors `shiftZero φ t ε`:
`d/dε ∫ |shiftZero φ t ε|^p = p ∫ x |φ(x)|^p / (x - t) dx` at `ε = 0`, for every `p > 0`, every
`φ ∈ PW^p` and every real zero `t` of `φ`. -/
theorem hasDerivAt_lpMass_shiftZero {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ PW p) {t : ℝ}
    (ht : φ t = 0) :
    HasDerivAt (fun ε : ℝ ↦ lpMass p (shiftZero φ t ε))
      (p * ∫ x : ℝ, x * ‖φ x‖ ^ p / (x - t)) 0 := by
  set F : ℝ → ℝ → ℝ := fun ε x ↦ ε⁻¹ * (‖shiftZero φ t ε (x : ℂ)‖ ^ p - ‖φ (x : ℂ)‖ ^ p)
  have hint : ∀ ε : ℝ, Integrable fun x : ℝ ↦ ‖shiftZero φ t ε (x : ℂ)‖ ^ p :=
    integrable_shiftZero hp hφ ht
  have hcont : ∀ ε : ℝ, Continuous fun x : ℝ ↦ ‖shiftZero φ t ε (x : ℂ)‖ ^ p := fun ε ↦
    continuous_norm_rpow hp (differentiable_shiftZero hφ.1.1 t ε).continuous
  have hF : ∀ ε : ℝ, ∫ x : ℝ, F ε x = ε⁻¹ * (lpMass p (shiftZero φ t ε) - lpMass p φ) := by
    intro ε
    rw [integral_const_mul, integral_sub (hint ε) hφ.2]
    rfl
  have hFx : ∀ (ε : ℝ) {x : ℝ}, x ≠ t →
      F ε x = ‖φ (x : ℂ)‖ ^ p * (ε⁻¹ * (|1 + ε * (x / (x - t))| ^ p - 1)) := by
    intro ε x hx
    simp only [F]
    rw [norm_shiftZero_ofReal_rpow ht p ε hx]
    ring
  set bound : ℝ → ℝ := fun x ↦ ‖shiftZero φ t 1 (x : ℂ)‖ ^ p +
    ‖shiftZero φ t (-1) (x : ℂ)‖ ^ p + ‖x * ‖φ (x : ℂ)‖ ^ p / (x - t)‖
  have hbound : Integrable bound :=
    ((hint 1).add (hint (-1))).add (orthogonalityIntegrable hp hφ t ht).norm
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[≠] 0, AEStronglyMeasurable (F ε) volume :=
    Eventually.of_forall fun ε ↦
      (((hcont ε).sub (continuous_norm_rpow hp hφ.1.1.continuous)).const_mul
        ε⁻¹).aestronglyMeasurable
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 ∧ |ε| ≤ 1 := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |ε| ≤ 1 := by
      refine nhdsWithin_le_nhds ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
      simpa [Real.dist_eq] using hε
    exact h1.and h2
  have hdom : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ᵐ x : ℝ, ‖F ε x‖ ≤ bound x := by
    filter_upwards [hsmall] with ε hε
    filter_upwards [Measure.ae_ne volume t] with x hx
    have hw : 0 ≤ ‖φ (x : ℂ)‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have hq := abs_quotient_le hp hε.1 hε.2 (x / (x - t))
    have e3 : ‖x * ‖φ (x : ℂ)‖ ^ p / (x - t)‖ = ‖φ (x : ℂ)‖ ^ p * |x / (x - t)| := by
      rw [Real.norm_eq_abs, mul_div_right_comm, abs_mul, abs_of_nonneg hw, mul_comm]
    simp only [bound]
    rw [hFx ε hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw,
      norm_shiftZero_ofReal_rpow ht p 1 hx, norm_shiftZero_ofReal_rpow ht p (-1) hx, e3,
      one_mul, neg_one_mul, ← sub_eq_add_neg, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hq hw
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun ε : ℝ ↦ F ε x) (𝓝[≠] 0)
      (𝓝 (p * (x * ‖φ (x : ℂ)‖ ^ p / (x - t)))) := by
    filter_upwards [Measure.ae_ne volume t] with x hx
    have h := (tendsto_quotient p (x / (x - t))).const_mul (‖φ (x : ℂ)‖ ^ p)
    have e : ‖φ (x : ℂ)‖ ^ p * (p * (x / (x - t))) = p * (x * ‖φ (x : ℂ)‖ ^ p / (x - t)) := by
      ring
    rw [e] at h
    exact h.congr fun ε ↦ (hFx ε hx).symm
  have key := tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hlim
  rw [integral_const_mul] at key
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine key.congr fun ε ↦ ?_
  rw [hF ε, zero_add, shiftZero_zero ht, smul_eq_mul]

end LiteratureOrthogonalityAux

open LiteratureOrthogonalityAux

/-- The orthogonality relation (1.2) `eq:ortho1`, [BCOS, Lemma 3.3(a)], holds for every `p > 0`
and every extremal function: `∫ x |φ(x)|^p / (x - t) dx = 0` at every real zero `t` of `φ`.
Proof (first variation, [BCOS, Lemma 3.1] with `r(z) = z / (z - t)`): the competitors
`shiftZero φ t ε`, `ε ∈ ℝ`, are admissible and equal `φ` for `ε = 0`, so the mass
`ε ↦ ∫ |shiftZero φ t ε|^p` has a minimum at `ε = 0`; its derivative there is
`p ∫ x |φ(x)|^p / (x - t) dx` (`hasDerivAt_lpMass_shiftZero`). -/
theorem orthogonalityInput_holds :
    ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ := by
  intro p hp φ h t ht
  have hmin : IsLocalMin (fun ε : ℝ ↦ lpMass p (shiftZero φ t ε)) 0 := by
    refine Eventually.of_forall fun ε ↦ ?_
    simp only [shiftZero_zero ht]
    exact h.2 _ (shiftZero_mem_admissible hp h.1 ht ε)
  have h0 := hmin.hasDerivAt_eq_zero (hasDerivAt_lpMass_shiftZero hp h.1.1 ht)
  exact (mul_eq_zero.1 h0).resolve_left hp.ne'

end PWExtremals
