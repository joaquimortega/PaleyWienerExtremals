/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# Counting points from Poisson sums (the Tauberian step of Cartwright–Levinson)

This file is the real-variable part of the proof of `CartwrightLevinsonInput`
(`PWExtremals.Literature.CartwrightLevinson`). For a set `Λ ⊆ ℝ` (the zero set of the function)
and `y > 0`, the sum over `t ∈ Λ` of the angles

`poissonAngle t a b y = arctan ((b - t)/y) - arctan ((a - t)/y) = ∫_a^b y / ((x - t)² + y²) dx`

subtended by `[a, b]` at the points `t + iy` is `π` times the harmonic measure of `[a, b]` seen
from the points of `Λ` at height `y`. If these sums are `π (b - a) + o(y)` uniformly for
`|a|, |b| ≤ c y` (`PoissonAsymptotics Λ`), then `Λ` has density `1`:
`#(Λ ∩ [sR, tR]) / R → t - s` (`PoissonAsymptotics.tendsto_ncard_div`).

The proof is elementary. Points of `Λ` in `[sR, tR]` subtend an angle at least `π - 2δ` on the
enlarged interval `[(s - δ)R, (t + δ)R]` at height `δ²R`, which bounds their number from above.
For the lower bound one uses the shrunk interval `[(s + δ)R, (t - δ)R]`: the points of `[sR, tR]`
contribute at most `π` each, and the contribution at height `δ²R` of the points outside is at
most `2δ` times their contribution at height `δR`, which is `O(R)` by the hypothesis again.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureCartwrightAux

/-- The angle subtended by the interval `[a, b]` at the point `t + iy` (for `y > 0`):
`arctan ((b - t)/y) - arctan ((a - t)/y) = ∫_a^b y / ((x - t)² + y²) dx`. -/
def poissonAngle (t a b y : ℝ) : ℝ :=
  Real.arctan ((b - t) / y) - Real.arctan ((a - t) / y)

/-- The subtended angle is nonnegative. -/
theorem poissonAngle_nonneg {t a b y : ℝ} (hy : 0 < y) (hab : a ≤ b) :
    0 ≤ poissonAngle t a b y := by
  rw [poissonAngle, sub_nonneg]
  exact Real.arctan_strictMono.monotone (by gcongr)

/-- The subtended angle is at most `π`. -/
theorem poissonAngle_le_pi (t a b y : ℝ) : poissonAngle t a b y ≤ Real.pi := by
  have h1 := Real.arctan_lt_pi_div_two ((b - t) / y)
  have h2 := Real.neg_pi_div_two_lt_arctan ((a - t) / y)
  rw [poissonAngle]
  linarith

/-- A point at distance at least `d` from the complement of `[a, b]` subtends an angle at least
`π - 2y/d`. -/
theorem poissonAngle_ge {t a b y d : ℝ} (hy : 0 < y) (hd : 0 < d) (h1 : a + d ≤ t)
    (h2 : t ≤ b - d) : Real.pi - 2 * y / d ≤ poissonAngle t a b y := by
  have key : ∀ u : ℝ, d ≤ u → Real.pi / 2 - y / d ≤ Real.arctan (u / y) := by
    intro u hu
    have h3 : Real.arctan (d / y) ≤ Real.arctan (u / y) :=
      Real.arctan_strictMono.monotone (by gcongr)
    have h4 : Real.arctan (d / y) = Real.pi / 2 - Real.arctan (y / d) := by
      rw [← Real.arctan_inv_of_pos (div_pos hy hd), inv_div]
    have h5 : Real.arctan (y / d) ≤ y / d := Real.arctan_le_self (div_pos hy hd).le
    linarith
  have h3 := key (b - t) (by linarith)
  have h4 := key (t - a) (by linarith)
  have h5 : Real.arctan ((a - t) / y) = -Real.arctan ((t - a) / y) := by
    rw [← Real.arctan_neg]
    congr 1
    ring
  have h6 : 2 * y / d = y / d + y / d := by ring
  rw [poissonAngle, h5, h6]
  linarith

/-- The derivative of `x ↦ arctan ((x - t)/y)` is the Poisson kernel `y / ((x - t)² + y²)`. -/
theorem hasDerivAt_arctan_div (t x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - t) / y)) (y / ((x - t) ^ 2 + y ^ 2)) x := by
  have h := (((hasDerivAt_id' x).sub_const t).div_const y).arctan
  convert h using 1
  have h1 : (x - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The Poisson kernel is continuous in the horizontal variable. -/
theorem continuous_poissonKernel (t : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ y / ((x - t) ^ 2 + y ^ 2) :=
  continuous_const.div (by fun_prop) fun x ↦ by positivity

/-- The subtended angle is the integral of the Poisson kernel. -/
theorem poissonAngle_eq_integral (t a b : ℝ) {y : ℝ} (hy : 0 < y) :
    poissonAngle t a b y = ∫ x in a..b, y / ((x - t) ^ 2 + y ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_arctan_div t x hy)
    ((continuous_poissonKernel t hy).intervalIntegrable _ _)]
  rfl

/-- For a point at distance at least `y₂` from `[a, b]`, the angle at height `y₁ ≤ y₂` is at most
`2 y₁/y₂` times the angle at height `y₂`. -/
theorem poissonAngle_le_mul {t a b y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) (hab : a ≤ b)
    (hd : t ≤ a - y₂ ∨ b + y₂ ≤ t) :
    poissonAngle t a b y₁ ≤ 2 * y₁ / y₂ * poissonAngle t a b y₂ := by
  have h2 : 0 < y₂ := h1.trans_le h12
  rw [poissonAngle_eq_integral t a b h1, poissonAngle_eq_integral t a b h2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab
    ((continuous_poissonKernel t h1).intervalIntegrable _ _)
    (((continuous_poissonKernel t h2).const_mul _).intervalIntegrable _ _) fun x hx ↦ ?_
  have hx2 : y₂ ^ 2 ≤ (x - t) ^ 2 := by
    rcases hd with h | h
    · have h3 : y₂ ≤ x - t := by linarith [hx.1]
      nlinarith
    · have h3 : y₂ ≤ t - x := by linarith [hx.2]
      nlinarith
  have e : 2 * y₁ / y₂ * (y₂ / ((x - t) ^ 2 + y₂ ^ 2)) = 2 * y₁ / ((x - t) ^ 2 + y₂ ^ 2) := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 ≤ y₁ ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg h1.le (sub_nonneg.2 hx2), mul_nonneg h1.le h3,
    mul_nonneg h1.le (sq_nonneg (x - t))]

/-- The hypothesis of the Tauberian step: the Poisson sums of `Λ` over intervals are summable,
and they are `π (b - a) + o(y)` as `y → ∞`, uniformly for `|a|, |b| ≤ c y`. -/
structure PoissonAsymptotics (Λ : Set ℝ) : Prop where
  summable : ∀ a b y : ℝ, 0 < y → a ≤ b → Summable fun t : Λ ↦ poissonAngle t a b y
  asymp : ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ y in atTop, ∀ a b : ℝ, a ≤ b → |a| ≤ c * y →
    |b| ≤ c * y → |∑' t : Λ, poissonAngle t a b y - Real.pi * (b - a)| ≤ ε * y

/-- A set with summable Poisson sums is locally finite. -/
theorem PoissonAsymptotics.finite {Λ : Set ℝ} (h : PoissonAsymptotics Λ) (u v : ℝ) :
    {i : Λ | u ≤ (i : ℝ) ∧ (i : ℝ) ≤ v}.Finite := by
  rcases lt_or_ge v u with huv | huv
  · refine Set.finite_empty.subset fun i hi ↦ ?_
    exact absurd (hi.1.trans hi.2) (not_le.2 huv)
  have hs := h.summable (u - 1) (v + 1) 1 one_pos (by linarith)
  have hpos : (0 : ℝ) < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  refine (Filter.eventually_cofinite.1 hev).subset fun i hi ↦ ?_
  have h1 := poissonAngle_ge (t := i) (a := u - 1) (b := v + 1) one_pos one_pos
    (by linarith [hi.1]) (by linarith [hi.2])
  simp only [mem_ofPred_eq, not_lt]
  linarith

/-- The number of points of `Λ` in `[u, v]`, as the cardinality of a finset of the subtype. -/
theorem PoissonAsymptotics.ncard_eq {Λ : Set ℝ} (h : PoissonAsymptotics Λ) (u v : ℝ) :
    (Λ ∩ Icc u v).ncard = (h.finite u v).toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ (h.finite u v),
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, h1, h2⟩
    exact ⟨⟨x, hx⟩, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i.2, h1, h2⟩

/-- Upper bound for the number of points in `[u, v]` by the Poisson sum of the enlarged interval
`[u - d, v + d]`. -/
theorem PoissonAsymptotics.card_mul_le {Λ : Set ℝ} (h : PoissonAsymptotics Λ) {u v d y : ℝ}
    (hy : 0 < y) (hd : 0 < d) (huv : u ≤ v) :
    ((Λ ∩ Icc u v).ncard : ℝ) * (Real.pi - 2 * y / d) ≤
      ∑' t : Λ, poissonAngle t (u - d) (v + d) y := by
  rw [h.ncard_eq u v]
  have hs := h.summable (u - d) (v + d) y hy (by linarith)
  have h1 := Finset.card_nsmul_le_sum (h.finite u v).toFinset
    (fun t : Λ ↦ poissonAngle t (u - d) (v + d) y) (Real.pi - 2 * y / d) (fun i hi ↦ by
      rw [Set.Finite.mem_toFinset] at hi
      exact poissonAngle_ge hy hd (by linarith [hi.1]) (by linarith [hi.2]))
  rw [nsmul_eq_mul] at h1
  exact h1.trans (hs.sum_le_tsum _ fun i _ ↦ poissonAngle_nonneg hy (by linarith))

/-- Lower bound for the number of points in `[u, v]`: the Poisson sum of the shrunk interval
`[u + y₂, v - y₂]` at height `y₁ ≤ y₂` is at most `π` times that number plus `2 y₁/y₂` times the
Poisson sum at height `y₂`. -/
theorem PoissonAsymptotics.tsum_le_card {Λ : Set ℝ} (h : PoissonAsymptotics Λ) {u v y₁ y₂ : ℝ}
    (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) (huv : u + y₂ ≤ v - y₂) :
    ∑' t : Λ, poissonAngle t (u + y₂) (v - y₂) y₁ ≤
      ((Λ ∩ Icc u v).ncard : ℝ) * Real.pi +
        2 * y₁ / y₂ * ∑' t : Λ, poissonAngle t (u + y₂) (v - y₂) y₂ := by
  have h2 : 0 < y₂ := h1.trans_le h12
  have hs1 := h.summable (u + y₂) (v - y₂) y₁ h1 huv
  have hs2 := h.summable (u + y₂) (v - y₂) y₂ h2 huv
  set T := (h.finite u v).toFinset with hT
  have hg : Summable (fun i : Λ ↦ if i ∈ T then Real.pi else 0) :=
    summable_of_ne_finset_zero (s := T) fun i hi ↦ ite_eq_right hi
  have hle : ∀ i : Λ, poissonAngle i (u + y₂) (v - y₂) y₁ ≤
      (if i ∈ T then Real.pi else 0) + 2 * y₁ / y₂ * poissonAngle i (u + y₂) (v - y₂) y₂ := by
    intro i
    have hnn : 0 ≤ 2 * y₁ / y₂ * poissonAngle i (u + y₂) (v - y₂) y₂ :=
      mul_nonneg (by positivity) (poissonAngle_nonneg h2 huv)
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      linarith [poissonAngle_le_pi (i : ℝ) (u + y₂) (v - y₂) y₁]
    · rw [ite_eq_right hi, zero_add]
      refine poissonAngle_le_mul h1 h12 huv ?_
      rw [hT, Set.Finite.mem_toFinset, mem_ofPred_eq, not_and_or, not_le, not_le] at hi
      rcases hi with hi | hi
      · left
        linarith
      · right
        linarith
  have h3 := hs1.tsum_le_tsum hle (hg.add (hs2.mul_left _))
  rw [hg.tsum_add (hs2.mul_left _), tsum_mul_left,
    tsum_eq_sum (s := T) fun i hi ↦ ite_eq_right hi, Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi,
    Finset.sum_const, nsmul_eq_mul] at h3
  rw [h.ncard_eq u v]
  exact h3

/-- Asymptotic upper bound: eventually `#(Λ ∩ [sR, tR]) (π - 2δ) ≤ (π (t - s + 2δ) + δ²) R`. -/
theorem PoissonAsymptotics.eventually_upper {Λ : Set ℝ} (h : PoissonAsymptotics Λ) {s t δ : ℝ}
    (hst : s ≤ t) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ R : ℝ in atTop, ((Λ ∩ Icc (s * R) (t * R)).ncard : ℝ) * (Real.pi - 2 * δ) ≤
      (Real.pi * (t - s + 2 * δ) + δ ^ 2) * R := by
  set c := (|s| + |t| + 1) / δ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hev := (tendsto_id.const_mul_atTop (pow_pos hδ 2)).eventually (h.asymp c 1 hc0 one_pos)
  filter_upwards [hev, eventually_gt_atTop 0] with R hR hR0
  have hy : 0 < δ ^ 2 * R := by positivity
  have hd : 0 < δ * R := by positivity
  have hcy : c * (δ ^ 2 * R) = (|s| + |t| + 1) * R := by
    rw [hc]
    field_simp
  have h1 := h.card_mul_le (u := s * R) (v := t * R) hy hd (by gcongr)
  have e : 2 * (δ ^ 2 * R) / (δ * R) = 2 * δ := by field_simp
  rw [e] at h1
  have hs0 := abs_nonneg s
  have ht0 := abs_nonneg t
  have h2 := hR (s * R - δ * R) (t * R + δ * R) (by nlinarith) ?_ ?_
  · have h3 := (abs_le.1 h2).2
    simp only [id] at h3
    nlinarith
  · simp only [id]
    rw [hcy, show s * R - δ * R = (s - δ) * R by ring, abs_mul, abs_of_pos hR0]
    refine mul_le_mul_of_nonneg_right ?_ hR0.le
    have := abs_sub s δ
    rw [abs_of_pos hδ] at this
    linarith
  · simp only [id]
    rw [hcy, show t * R + δ * R = (t + δ) * R by ring, abs_mul, abs_of_pos hR0]
    refine mul_le_mul_of_nonneg_right ?_ hR0.le
    have := abs_add_le t δ
    rw [abs_of_pos hδ] at this
    linarith

/-- Asymptotic lower bound: eventually
`(π (t - s - 2δ) - δ² - 2δ (π (t - s - 2δ) + δ)) R ≤ π #(Λ ∩ [sR, tR])`. -/
theorem PoissonAsymptotics.eventually_lower {Λ : Set ℝ} (h : PoissonAsymptotics Λ) {s t δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hst : s + 2 * δ ≤ t) :
    ∀ᶠ R : ℝ in atTop,
      (Real.pi * (t - s - 2 * δ) - δ ^ 2 - 2 * δ * (Real.pi * (t - s - 2 * δ) + δ)) * R ≤
        ((Λ ∩ Icc (s * R) (t * R)).ncard : ℝ) * Real.pi := by
  set c₁ := (|s| + |t| + 1) / δ ^ 2 with hc₁
  set c₂ := (|s| + |t| + 1) / δ with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  have hev1 := (tendsto_id.const_mul_atTop (pow_pos hδ 2)).eventually (h.asymp c₁ 1 hc₁0 one_pos)
  have hev2 := (tendsto_id.const_mul_atTop hδ).eventually (h.asymp c₂ 1 hc₂0 one_pos)
  filter_upwards [hev1, hev2, eventually_gt_atTop 0] with R hR1 hR2 hR0
  simp only [id] at hR1 hR2
  have hy1 : 0 < δ ^ 2 * R := by positivity
  have hy12 : δ ^ 2 * R ≤ δ * R := by
    refine mul_le_mul_of_nonneg_right ?_ hR0.le
    nlinarith
  have hcy1 : c₁ * (δ ^ 2 * R) = (|s| + |t| + 1) * R := by
    rw [hc₁]
    field_simp
  have hcy2 : c₂ * (δ * R) = (|s| + |t| + 1) * R := by
    rw [hc₂]
    field_simp
  have hab : s * R + δ * R ≤ t * R - δ * R := by nlinarith
  have hs0 := abs_nonneg s
  have ht0 := abs_nonneg t
  have ha : |s * R + δ * R| ≤ (|s| + |t| + 1) * R := by
    rw [show s * R + δ * R = (s + δ) * R by ring, abs_mul, abs_of_pos hR0]
    refine mul_le_mul_of_nonneg_right ?_ hR0.le
    have := abs_add_le s δ
    rw [abs_of_pos hδ] at this
    linarith
  have hb : |t * R - δ * R| ≤ (|s| + |t| + 1) * R := by
    rw [show t * R - δ * R = (t - δ) * R by ring, abs_mul, abs_of_pos hR0]
    refine mul_le_mul_of_nonneg_right ?_ hR0.le
    have := abs_sub t δ
    rw [abs_of_pos hδ] at this
    linarith
  have h1 := h.tsum_le_card (u := s * R) (v := t * R) hy1 hy12 hab
  have e : 2 * (δ ^ 2 * R) / (δ * R) = 2 * δ := by field_simp
  rw [e] at h1
  have h2 := (abs_le.1 (hR1 _ _ hab (by rw [hcy1]; exact ha) (by rw [hcy1]; exact hb))).1
  have h3 := (abs_le.1 (hR2 _ _ hab (by rw [hcy2]; exact ha) (by rw [hcy2]; exact hb))).2
  have h4 : 2 * δ * ∑' t' : Λ, poissonAngle t' (s * R + δ * R) (t * R - δ * R) (δ * R) ≤
      2 * δ * (Real.pi * (t * R - δ * R - (s * R + δ * R)) + 1 * (δ * R)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

/-- **The Tauberian step.** A set `Λ ⊆ ℝ` whose Poisson sums over intervals are asymptotically
`π` times the length has density `1`: `#(Λ ∩ [sR, tR]) / R → t - s` for `s < t`. -/
theorem PoissonAsymptotics.tendsto_ncard_div {Λ : Set ℝ} (h : PoissonAsymptotics Λ) {s t : ℝ}
    (hst : s < t) :
    Tendsto (fun R : ℝ ↦ ((Λ ∩ Icc (s * R) (t * R)).ncard : ℝ) / R) atTop (𝓝 (t - s)) := by
  have hpi := Real.pi_pos
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 ∧ s + 2 * δ ≤ t := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < min 1 ((t - s) / 2) :=
      eventually_lt_nhds (lt_min one_pos (by linarith))
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with δ hδ
    have h2 := hδ.trans_le (min_le_left _ _)
    have h3 := hδ.trans_le (min_le_right _ _)
    exact ⟨h2.le, by linarith⟩
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · have hcont : ContinuousAt (fun δ : ℝ ↦ (Real.pi * (t - s - 2 * δ) - δ ^ 2 -
        2 * δ * (Real.pi * (t - s - 2 * δ) + δ)) / Real.pi) 0 := by fun_prop
    have h0 : l < (Real.pi * (t - s - 2 * 0) - (0 : ℝ) ^ 2 -
        2 * 0 * (Real.pi * (t - s - 2 * 0) + 0)) / Real.pi := by
      rw [lt_div_iff₀ hpi]
      nlinarith
    have hev := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (lt_mem_nhds h0)
    obtain ⟨δ, hδl, ⟨hδ1, hδst⟩, hδ0⟩ :=
      (hev.and (hsmall.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
    filter_upwards [h.eventually_lower hδ0 hδ1 hδst, eventually_gt_atTop 0] with R hR hR0
    rw [lt_div_iff₀ hR0]
    rw [lt_div_iff₀ hpi] at hδl
    have h1 := mul_lt_mul_of_pos_right hδl hR0
    have h2 : l * R * Real.pi < ((Λ ∩ Icc (s * R) (t * R)).ncard : ℝ) * Real.pi := by linarith
    exact lt_of_mul_lt_mul_right h2 hpi.le
  · have hcont : ContinuousAt (fun δ : ℝ ↦ (Real.pi * (t - s + 2 * δ) + δ ^ 2) /
        (Real.pi - 2 * δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hpi.ne'])
    have h0 : (Real.pi * (t - s + 2 * 0) + (0 : ℝ) ^ 2) / (Real.pi - 2 * 0) < u := by
      rw [div_lt_iff₀ (by simpa using hpi)]
      nlinarith
    have hev := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (gt_mem_nhds h0)
    obtain ⟨δ, hδu, ⟨hδ1, -⟩, hδ0⟩ :=
      (hev.and (hsmall.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
    have hδ0' : 0 < δ := hδ0
    have hden : 0 < Real.pi - 2 * δ := by linarith [Real.pi_gt_three]
    filter_upwards [h.eventually_upper hst.le hδ0' hδ1, eventually_gt_atTop 0] with R hR hR0
    rw [div_lt_iff₀ hR0]
    rw [div_lt_iff₀ hden] at hδu
    have h1 := mul_lt_mul_of_pos_right hδu hR0
    have h2 : ((Λ ∩ Icc (s * R) (t * R)).ncard : ℝ) * (Real.pi - 2 * δ) <
        u * R * (Real.pi - 2 * δ) := by linarith
    exact lt_of_mul_lt_mul_right h2 hden.le

end LiteratureCartwrightAux

end PWExtremals
