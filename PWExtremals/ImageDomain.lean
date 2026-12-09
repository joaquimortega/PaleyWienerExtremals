/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# The image domain `Δ_p` and the periodic domain `Σ_p`

Elementary geometry of the pockets `S_n^±` (§3.3, tex lines 562–572), of the image domain
`Δ_p = ℂ \ ⋃_{n ≥ 0} (S_n^+ ∪ S_n^-)` of Theorem 3.6 (`e:cf:onto`) and of the periodic domain
`Σ_p = ℂ \ ⋃_{n ∈ ℤ} S_n^+` of §6.1 (tex lines 976–978).

The pockets are defined in `PWExtremals.Objects` with the corrected profile
`sin (v + π(1 + pn))` for `S_n^+` (the source prints `sin (π(1 + pn) - v)`). With
`θ = -πpn - v` this is `sin θ`, the profile of the boundary curves (3.17)–(3.18)
(`eq:boundary1`, `eq:boundary2`) and of Lemma 3.5.

## Main results

* `mem_pocketMinus_iff`, `imageDomain_reflect`: `S_n^-` is the reflection of `S_n^+` in the
  line `v = π/2`, so `Δ_p` is invariant under `w ↦ conj w + iπ` (compare the third identity
  of (4.2)).
* `strip_subset_imageDomain`: the closed strip `0 ≤ Im w ≤ π` lies in `Δ_p`.
* `periodicDomain_subset_imageDomain_iff`: for `p > 0`, `Σ_p ⊆ Δ_p ↔ 2/p ∈ ℤ_{>0}`
  (the "resonance" used in §§6–9); `pocketMinus_eq_pocketPlus` is the underlying identity
  `S_n^- = S^+_{-n-N}` when `pN = 2`.
* `isOpen_imageDomain`, `isSimplyConnected_imageDomain`, `imageDomain_ne_univ`: the hypotheses
  on `Δ_p` needed to apply Lemma 3.7; `isOpen_periodicDomain`,
  `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ`: the same for `Σ_p` (§6.1, tex
  line 977). Both domains are simply connected by `isSimplyConnected_of_add_ofReal_mem`.
* `arcPoint_mem_pocketPlus`, `arcPoint_mem_frontier`: the boundary curves of the paper lie
  on the frontier of `Δ_p`; `corner_mem_pocketPlus` (corners for `p < 1`) and
  `pocketPlus_disjoint` (`p ≥ 1`).
* `periodicArcRange`, `arcPoint_mem_frontier_periodicDomain`: the boundary arcs of `S_n^+`,
  `n ∈ ℤ`, that lie on `∂Σ_p` (the images of the intervals `(n, n + 1)` under `Υ_p`).
* `imageDomain_two`: `Δ_2 = Σ_2` (sanity check `p = 2`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### Reflections -/

/-- The reflection `w ↦ conj w + iπ` in the horizontal line `v = π/2`. -/
def reflectHalf (w : ℂ) : ℂ := (starRingEnd ℂ) w + (Real.pi : ℂ) * I

/-- Real part of `reflectHalf`. -/
@[simp] theorem reflectHalf_re (w : ℂ) : (reflectHalf w).re = w.re := by
  simp [reflectHalf]

/-- Imaginary part of `reflectHalf`. -/
@[simp] theorem reflectHalf_im (w : ℂ) : (reflectHalf w).im = Real.pi - w.im := by
  simp [reflectHalf]; ring

/-- `reflectHalf` is an involution. -/
@[simp] theorem reflectHalf_reflectHalf (w : ℂ) : reflectHalf (reflectHalf w) = w := by
  apply Complex.ext <;> simp

/-- `reflectHalf` is continuous. -/
@[fun_prop] theorem continuous_reflectHalf : Continuous reflectHalf := by
  unfold reflectHalf; fun_prop

/-! ### Pockets -/

/-- The profile of `S_n^+` is positive inside its strip. -/
theorem sin_pos_of_mem_strip {p : ℝ} {n : ℤ} {v : ℝ} (h1 : -(Real.pi * (1 + p * n)) < v)
    (h2 : v < -(Real.pi * p * n)) : 0 < Real.sin (v + Real.pi * (1 + p * n)) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Membership in `S_n^+` without logarithms: `e^u ≤ sin (v + π(1 + pn))`. -/
theorem mem_pocketPlus_iff_exp {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketPlus p n ↔ -(Real.pi * (1 + p * n)) < w.im ∧ w.im < -(Real.pi * p * n) ∧
      Real.exp w.re ≤ Real.sin (w.im + Real.pi * (1 + p * n)) := by
  simp only [pocketPlus, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (Real.le_log_iff_exp_le (sin_pos_of_mem_strip h1 h2)).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (Real.le_log_iff_exp_le (sin_pos_of_mem_strip h1 h2)).2 h3⟩

/-- `S_n^+` described with the closed strip: the endpoints are excluded automatically
because the profile vanishes there. -/
theorem pocketPlus_eq_closed (p : ℝ) (n : ℤ) :
    pocketPlus p n = {w : ℂ | -(Real.pi * (1 + p * n)) ≤ w.im ∧ w.im ≤ -(Real.pi * p * n) ∧
      Real.exp w.re ≤ Real.sin (w.im + Real.pi * (1 + p * n))} := by
  ext w
  rw [mem_pocketPlus_iff_exp, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.le, h2.le, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hs : 0 < Real.sin (w.im + Real.pi * (1 + p * n)) := (Real.exp_pos _).trans_le h3
    refine ⟨lt_of_le_of_ne h1 fun h ↦ ?_, lt_of_le_of_ne h2 fun h ↦ ?_, h3⟩
    · rw [← h] at hs; simp at hs
    · rw [h, show -(Real.pi * p * n) + Real.pi * (1 + p * n) = Real.pi by ring] at hs
      simp at hs

/-- Each pocket `S_n^+` is closed in `ℂ`. -/
theorem isClosed_pocketPlus (p : ℝ) (n : ℤ) : IsClosed (pocketPlus p n) := by
  rw [pocketPlus_eq_closed]
  simp only [ofPred_and]
  refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;> fun_prop

/-- Points of a pocket have nonpositive real part. -/
theorem re_nonpos_of_mem_pocketPlus {p : ℝ} {n : ℤ} {w : ℂ} (hw : w ∈ pocketPlus p n) :
    w.re ≤ 0 := by
  rw [mem_pocketPlus_iff_exp] at hw
  exact Real.exp_le_one_iff.1 (hw.2.2.trans (Real.sin_le_one _))

/-- Pockets are closed under leftward horizontal translation: if `w + t ∈ S_n^+` with
`t ≥ 0`, then `w ∈ S_n^+`. -/
theorem mem_pocketPlus_of_add {p : ℝ} {n : ℤ} {w : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hw : w + t ∈ pocketPlus p n) : w ∈ pocketPlus p n := by
  simp only [pocketPlus, mem_ofPred_eq, add_im, ofReal_im, add_zero, add_re, ofReal_re] at hw ⊢
  exact ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩

/-- Membership in the boundary-side translate: `S_{n+1}^+ = S_n^+ - iπp`. -/
theorem mem_pocketPlus_succ_iff {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketPlus p (n + 1) ↔ w + (Real.pi * p : ℝ) * I ∈ pocketPlus p n := by
  simp only [pocketPlus, mem_ofPred_eq, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
    I_re, mul_zero, add_zero, add_re, mul_re, sub_self, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    convert h3 using 3; ring
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, ?_⟩
    convert h3 using 3; ring

/-- `S_n^+` is symmetric about its centre line `v = χ_n = -π/2 - πpn` (used in §5.3). -/
theorem mem_pocketPlus_reflect_center {p : ℝ} {n : ℤ} {w : ℂ} :
    (starRingEnd ℂ) w - ((Real.pi + 2 * Real.pi * p * n : ℝ) : ℂ) * I ∈ pocketPlus p n ↔
      w ∈ pocketPlus p n := by
  simp only [pocketPlus, mem_ofPred_eq, sub_im, conj_im, mul_im, ofReal_re, I_im, mul_one,
    ofReal_im, I_re, mul_zero, add_zero, sub_re, conj_re, mul_re, sub_self, sub_zero]
  have key : Real.sin (-w.im - (Real.pi + 2 * Real.pi * p * n) + Real.pi * (1 + p * n)) =
      Real.sin (w.im + Real.pi * (1 + p * n)) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  rw [key]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩

/-- `S_n^-` is the reflection of `S_n^+` in the line `v = π/2`. -/
theorem mem_pocketMinus_iff {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketMinus p n ↔ reflectHalf w ∈ pocketPlus p n := by
  simp only [pocketMinus, pocketPlus, mem_ofPred_eq, reflectHalf_im, reflectHalf_re]
  have key : Real.sin (Real.pi - w.im + Real.pi * (1 + p * n)) =
      Real.sin (w.im - Real.pi * (1 + p * n)) := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  rw [key]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩

/-- `S_n^-` as a preimage of `S_n^+`. -/
theorem pocketMinus_eq_preimage (p : ℝ) (n : ℤ) :
    pocketMinus p n = reflectHalf ⁻¹' pocketPlus p n := by
  ext w; exact mem_pocketMinus_iff

/-- Each pocket `S_n^-` is closed in `ℂ`. -/
theorem isClosed_pocketMinus (p : ℝ) (n : ℤ) : IsClosed (pocketMinus p n) := by
  rw [pocketMinus_eq_preimage]
  exact (isClosed_pocketPlus p n).preimage continuous_reflectHalf

/-- Points of `S_n^-` have nonpositive real part. -/
theorem re_nonpos_of_mem_pocketMinus {p : ℝ} {n : ℤ} {w : ℂ} (hw : w ∈ pocketMinus p n) :
    w.re ≤ 0 := by
  simpa using re_nonpos_of_mem_pocketPlus (mem_pocketMinus_iff.1 hw)

/-- Resonance: if `p N = 2`, then `S_n^- = S^+_{-n-N}`. -/
theorem pocketMinus_eq_pocketPlus {p : ℝ} {N : ℕ} (hN : p * N = 2) (n : ℤ) :
    pocketMinus p n = pocketPlus p (-n - N) := by
  ext w
  simp only [pocketMinus, pocketPlus, mem_ofPred_eq, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast]
  have e1 : -(Real.pi * (1 + p * (-(n : ℝ) - N))) = Real.pi * (1 + p * n) := by
    linear_combination Real.pi * hN
  have e2 : -(Real.pi * p * (-(n : ℝ) - N)) = Real.pi * (2 + p * n) := by
    linear_combination Real.pi * hN
  have e3 : w.im + Real.pi * (1 + p * (-(n : ℝ) - N)) = w.im - Real.pi * (1 + p * n) := by
    linear_combination (-Real.pi) * hN
  rw [e1, e2, e3]

/-! ### The image domain and the periodic domain -/

/-- Membership in `Δ_p`. -/
theorem mem_imageDomain {p : ℝ} {w : ℂ} :
    w ∈ imageDomain p ↔ ∀ n : ℕ, w ∉ pocketPlus p n ∧ w ∉ pocketMinus p n := by
  simp [imageDomain]

/-- Membership in `Σ_p`. -/
theorem mem_periodicDomain {p : ℝ} {w : ℂ} :
    w ∈ periodicDomain p ↔ ∀ n : ℤ, w ∉ pocketPlus p n := by
  simp [periodicDomain]

/-- (a) `Δ_p` is invariant under the reflection `w ↦ conj w + iπ` in `v = π/2`. -/
theorem imageDomain_reflect {p : ℝ} {w : ℂ} :
    reflectHalf w ∈ imageDomain p ↔ w ∈ imageDomain p := by
  simp only [mem_imageDomain, mem_pocketMinus_iff, reflectHalf_reflectHalf]
  exact forall_congr' fun _ ↦ and_comm

/-- The open right half-plane lies in `Δ_p`. -/
theorem mem_imageDomain_of_re_pos {p : ℝ} {w : ℂ} (hw : 0 < w.re) : w ∈ imageDomain p :=
  mem_imageDomain.2 fun _ ↦ ⟨fun h ↦ (re_nonpos_of_mem_pocketPlus h).not_gt hw,
    fun h ↦ (re_nonpos_of_mem_pocketMinus h).not_gt hw⟩

/-- The open right half-plane lies in `Σ_p`. -/
theorem mem_periodicDomain_of_re_pos {p : ℝ} {w : ℂ} (hw : 0 < w.re) :
    w ∈ periodicDomain p :=
  mem_periodicDomain.2 fun _ h ↦ (re_nonpos_of_mem_pocketPlus h).not_gt hw

/-- `Δ_p` is closed under rightward horizontal translation. -/
theorem add_ofReal_mem_imageDomain {p : ℝ} {w : ℂ} {t : ℝ} (hw : w ∈ imageDomain p)
    (ht : 0 ≤ t) : w + t ∈ imageDomain p := by
  rw [mem_imageDomain] at hw ⊢
  refine fun n ↦ ⟨fun h ↦ (hw n).1 (mem_pocketPlus_of_add ht h), fun h ↦ (hw n).2 ?_⟩
  rw [mem_pocketMinus_iff] at h ⊢
  refine mem_pocketPlus_of_add ht ?_
  convert h using 1
  apply Complex.ext <;> simp

/-- `Σ_p` is closed under rightward horizontal translation. -/
theorem add_ofReal_mem_periodicDomain {p : ℝ} {w : ℂ} {t : ℝ} (hw : w ∈ periodicDomain p)
    (ht : 0 ≤ t) : w + t ∈ periodicDomain p := by
  rw [mem_periodicDomain] at hw ⊢
  exact fun n h ↦ hw n (mem_pocketPlus_of_add ht h)

/-- `Σ_p` is invariant under the vertical translation `w ↦ w - iπp`. -/
theorem sub_period_mem_periodicDomain {p : ℝ} {w : ℂ} :
    w - (Real.pi * p : ℝ) * I ∈ periodicDomain p ↔ w ∈ periodicDomain p := by
  simp only [mem_periodicDomain]
  constructor
  · intro h n hn
    refine h (n + 1) ?_
    rw [mem_pocketPlus_succ_iff]; simpa using hn
  · intro h n hn
    refine h (n - 1) ?_
    rw [← sub_add_cancel n 1, mem_pocketPlus_succ_iff] at hn
    simpa using hn

/-- (b) The closed horizontal strip `0 ≤ Im w ≤ π` lies in `Δ_p` (for `p ≥ 0`). -/
theorem strip_subset_imageDomain {p : ℝ} (hp : 0 ≤ p) :
    {w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} ⊆ imageDomain p := by
  rintro w ⟨h0, hπ⟩
  rw [mem_imageDomain]
  intro n
  have hpn : 0 ≤ Real.pi * p * n := by positivity
  constructor
  · rintro ⟨-, h2, -⟩
    push_cast at h2
    linarith
  · rintro ⟨h1, -, -⟩
    push_cast at h1
    nlinarith

/-! ### Resonance -/

/-- The tip `i(3π/2)` of `S_0^-` (the point with `u = 0`). -/
theorem tip_mem_pocketMinus_zero (p : ℝ) :
    ((3 * Real.pi / 2 : ℝ) : ℂ) * I ∈ pocketMinus p 0 := by
  simp only [pocketMinus, mem_ofPred_eq, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
    mul_zero, add_zero, mul_re, sub_self, Int.cast_zero]
  refine ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos], ?_⟩
  rw [show 3 * Real.pi / 2 - Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.log_one]

/-- If `0 < θ < π` and `sin θ = 1` then `θ = π/2`. -/
theorem eq_pi_div_two_of_sin_eq_one {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (h : Real.sin θ = 1) : θ = Real.pi / 2 := by
  have hc : Real.cos θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ
    rw [h] at this
    nlinarith
  refine Real.injOn_cos ⟨h0.le, hπ.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [hc, Real.cos_pi_div_two]

/-- (c) The resonance criterion: for `p > 0`, `Σ_p ⊆ Δ_p` if and only if `2/p` is a positive
integer. -/
theorem periodicDomain_subset_imageDomain_iff {p : ℝ} (hp : 0 < p) :
    periodicDomain p ⊆ imageDomain p ↔ ∃ N : ℕ, 0 < N ∧ 2 / p = N := by
  constructor
  · intro hsub
    have hw := tip_mem_pocketMinus_zero p
    have hnot : ((3 * Real.pi / 2 : ℝ) : ℂ) * I ∉ periodicDomain p := fun h ↦
      ((mem_imageDomain.1 (hsub h)) 0).2 (by simpa using hw)
    rw [mem_periodicDomain] at hnot
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    simp only [pocketPlus, mem_ofPred_eq, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
      mul_zero, add_zero, mul_re, sub_self] at hm
    obtain ⟨h1, h2, h3⟩ := hm
    set θ := 3 * Real.pi / 2 + Real.pi * (1 + p * m) with hθ
    have hθ0 : 0 < θ := by linarith
    have hθπ : θ < Real.pi := by linarith
    have hs : Real.sin θ = 1 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have := (Real.le_log_iff_exp_le hpos).1 h3
      rw [Real.exp_zero] at this
      exact le_antisymm (Real.sin_le_one θ) this
    have hθ' := eq_pi_div_two_of_sin_eq_one hθ0 hθπ hs
    have hpm : p * m = -2 := by
      have : Real.pi * (p * m + 2) = 0 := by rw [hθ] at hθ'; linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h Real.pi_ne_zero
      · linarith
    have hm_neg : (m : ℝ) < 0 := by
      by_contra h
      push Not at h
      nlinarith
    refine ⟨(-m).toNat, ?_, ?_⟩
    · have : m < 0 := by exact_mod_cast hm_neg
      omega
    · have : ((-m).toNat : ℝ) = -(m : ℝ) := by
        have : (0 : ℤ) ≤ -m := by
          have : m < 0 := by exact_mod_cast hm_neg
          omega
        rw [show ((-m).toNat : ℝ) = (((-m).toNat : ℤ) : ℝ) by norm_cast, Int.toNat_of_nonneg this]
        push_cast; ring
      rw [this]
      field_simp
      linarith
  · rintro ⟨N, -, hN⟩ w hw
    have hpN : p * N = 2 := by
      rw [hN.symm]; field_simp
    rw [mem_periodicDomain] at hw
    rw [mem_imageDomain]
    intro n
    refine ⟨hw n, ?_⟩
    rw [pocketMinus_eq_pocketPlus hpN]
    exact hw _

/-- `Δ_2 = Σ_2` (the sanity case `p = 2`). -/
theorem imageDomain_two : imageDomain 2 = periodicDomain 2 := by
  refine Subset.antisymm (fun w hw ↦ ?_)
    ((periodicDomain_subset_imageDomain_iff two_pos).2 ⟨1, one_pos, by norm_num⟩)
  rw [mem_imageDomain] at hw
  rw [mem_periodicDomain]
  intro m hm
  rcases le_or_gt 0 m with h | h
  · lift m to ℕ using h
    exact (hw m).1 hm
  · have hm' : m = -((-m - 1).toNat : ℤ) - (1 : ℕ) := by omega
    rw [hm', ← pocketMinus_eq_pocketPlus (by norm_num)] at hm
    exact (hw _).2 hm

/-! ### Topology of `Δ_p` and `Σ_p` -/

/-- For `p > 0` the pockets `S_n^+`, `n ∈ ℤ`, form a locally finite family. -/
theorem locallyFinite_pocketPlus {p : ℝ} (hp : 0 < p) :
    LocallyFinite fun n : ℤ ↦ pocketPlus p n := by
  intro w
  refine ⟨{z : ℂ | |z.im - w.im| < 1}, ?_, ?_⟩
  · exact IsOpen.mem_nhds (isOpen_lt (by fun_prop) continuous_const) (by simp)
  · have hπp : 0 < Real.pi * p := mul_pos Real.pi_pos hp
    refine (Set.finite_Icc ⌊(-w.im - 1 - Real.pi) / (Real.pi * p)⌋
      ⌈(1 - w.im) / (Real.pi * p)⌉).subset ?_
    rintro n ⟨z, ⟨h1, h2, -⟩, hz⟩
    simp only [mem_ofPred_eq, abs_lt] at hz
    refine ⟨?_, ?_⟩
    · have : (-w.im - 1 - Real.pi) / (Real.pi * p) ≤ n := by
        rw [div_le_iff₀ hπp]; linarith
      exact_mod_cast (Int.floor_le _).trans this
    · have : (n : ℝ) ≤ (1 - w.im) / (Real.pi * p) := by
        rw [le_div_iff₀ hπp]; linarith
      exact_mod_cast this.trans (Int.le_ceil _)

/-- For `p > 0` the union of the pockets `S_n^+`, `n ∈ ℤ`, is closed. -/
theorem isClosed_iUnion_pocketPlus {p : ℝ} (hp : 0 < p) :
    IsClosed (⋃ n : ℤ, pocketPlus p n) :=
  (locallyFinite_pocketPlus hp).isClosed_iUnion (isClosed_pocketPlus p)

/-- For `p > 0`, `Σ_p` is open. -/
theorem isOpen_periodicDomain {p : ℝ} (hp : 0 < p) : IsOpen (periodicDomain p) :=
  (isClosed_iUnion_pocketPlus hp).isOpen_compl

/-- For `p > 0`, `Δ_p` is open. -/
theorem isOpen_imageDomain {p : ℝ} (hp : 0 < p) : IsOpen (imageDomain p) := by
  have hlf := (locallyFinite_pocketPlus hp).comp_injective Nat.cast_injective
  have h1 : IsClosed (⋃ n : ℕ, pocketPlus p n) :=
    hlf.isClosed_iUnion fun n ↦ isClosed_pocketPlus p n
  have h2 : IsClosed (⋃ n : ℕ, pocketMinus p n) := by
    simp only [pocketMinus_eq_preimage]
    exact (hlf.preimage_continuous continuous_reflectHalf).isClosed_iUnion
      fun n ↦ (isClosed_pocketPlus p n).preimage continuous_reflectHalf
  unfold imageDomain
  rw [isOpen_compl_iff, iUnion_union_distrib]
  exact h1.union h2

/-- `Δ_p` is a proper subset of `ℂ`: it misses the tip `i(3π/2)` of `S_0^-`. -/
theorem imageDomain_ne_univ (p : ℝ) : imageDomain p ≠ univ := by
  intro h
  have h' : ((3 * Real.pi / 2 : ℝ) : ℂ) * I ∈ imageDomain p := h ▸ mem_univ _
  exact ((mem_imageDomain.1 h') 0).2 (by simpa using tip_mem_pocketMinus_zero p)

/-- A set `U ⊆ ℂ` that contains the open right half-plane and is stable under rightward
horizontal translation is contractible, hence simply connected. -/
theorem isSimplyConnected_of_add_ofReal_mem {U : Set ℂ}
    (hpos : ∀ w : ℂ, 0 < w.re → w ∈ U) (hadd : ∀ w ∈ U, ∀ t : ℝ, 0 ≤ t → w + t ∈ U) :
    IsSimplyConnected U := by
  have hpush : ∀ (w : U) (t : ℝ), 0 ≤ t → (w : ℂ) + t ∈ U :=
    fun w _ ht ↦ hadd _ w.2 _ ht
  let one : U := ⟨1, hpos 1 (by norm_num)⟩
  let f : C(U, U) :=
    ⟨fun w ↦ ⟨(w : ℂ) + (|(w : ℂ).re| + 1 : ℝ), hpush w _ (by positivity)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  have H1 : (ContinuousMap.id U).Homotopic f := ⟨{
      toFun := fun x ↦ ⟨(x.2 : ℂ) + ((x.1 : ℝ) * (|(x.2 : ℂ).re| + 1) : ℝ),
        hpush x.2 _ (mul_nonneg x.1.2.1 (by positivity))⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun w ↦ by ext; simp
      map_one_left := fun w ↦ by ext; simp [f] }⟩
  have hre : ∀ (t : unitInterval) (w : U),
      0 < ((((1 - (t : ℝ) : ℝ) : ℂ) * (f w : ℂ) + (t : ℝ))).re := by
    intro t w
    have h1 : 1 ≤ (f w : ℂ).re := by
      simp only [f, ContinuousMap.coe_mk, add_re, ofReal_re]
      linarith [neg_abs_le (w : ℂ).re]
    have ht1 := t.2.2
    simp only [add_re, re_ofReal_mul, ofReal_re]
    nlinarith
  have H2 : f.Homotopic (ContinuousMap.const U one) := ⟨{
      toFun := fun x ↦ ⟨(((1 - (x.1 : ℝ) : ℝ) : ℂ) * (f x.2 : ℂ) + (x.1 : ℝ)),
        hpos _ (hre x.1 x.2)⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      map_zero_left := fun w ↦ by ext; simp
      map_one_left := fun w ↦ by ext; simp [one] }⟩
  have : ContractibleSpace U :=
    (contractible_iff_id_nullhomotopic _).2 ⟨one, H1.trans H2⟩
  exact SimplyConnectedSpace.ofContractible _

/-- `Δ_p` is simply connected, for every `p`. -/
theorem isSimplyConnected_imageDomain (p : ℝ) : IsSimplyConnected (imageDomain p) :=
  isSimplyConnected_of_add_ofReal_mem (fun _ ↦ mem_imageDomain_of_re_pos)
    (fun _ hw _ ↦ add_ofReal_mem_imageDomain hw)

/-- `Σ_p` is simply connected, for every `p` (needed to apply Lemma 3.7 to `Υ_p`). -/
theorem isSimplyConnected_periodicDomain (p : ℝ) : IsSimplyConnected (periodicDomain p) :=
  isSimplyConnected_of_add_ofReal_mem (fun _ ↦ mem_periodicDomain_of_re_pos)
    (fun _ hw _ ↦ add_ofReal_mem_periodicDomain hw)

/-- `Δ_p` is path connected. -/
theorem isPathConnected_imageDomain (p : ℝ) : IsPathConnected (imageDomain p) :=
  (isSimplyConnected_imageDomain p).isPathConnected

/-! ### Boundary arcs, tips and corners -/

/-- The point `log sin θ + i(-πpn - θ)` of the boundary curve of `S_n^+`; in the coordinates
of `Ψ_p` this is the parametrization (3.17)–(3.18) with `θ = θ_p(x)`. -/
def arcPoint (p : ℝ) (n : ℤ) (θ : ℝ) : ℂ :=
  (Real.log (Real.sin θ) : ℂ) + ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I

/-- Real part of `arcPoint`. -/
@[simp] theorem arcPoint_re (p : ℝ) (n : ℤ) (θ : ℝ) :
    (arcPoint p n θ).re = Real.log (Real.sin θ) := by
  simp [arcPoint]

/-- Imaginary part of `arcPoint`. -/
@[simp] theorem arcPoint_im (p : ℝ) (n : ℤ) (θ : ℝ) :
    (arcPoint p n θ).im = -(Real.pi * p * n) - θ := by
  simp [arcPoint]

/-- The points of the boundary curve belong to the pocket `S_n^+`. -/
theorem arcPoint_mem_pocketPlus (p : ℝ) (n : ℤ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    arcPoint p n θ ∈ pocketPlus p n := by
  simp only [pocketPlus, mem_ofPred_eq, arcPoint_re, arcPoint_im]
  refine ⟨by linarith, by linarith, le_of_eq ?_⟩
  rw [show -(Real.pi * p * n) - θ + Real.pi * (1 + p * n) = Real.pi - θ by ring,
    Real.sin_pi_sub]

/-- The tip of `S_n^+` (the point with `u = 0`, `v = -πpn - π/2`) is `arcPoint p n (π/2)`. -/
theorem arcPoint_pi_div_two (p : ℝ) (n : ℤ) :
    arcPoint p n (Real.pi / 2) = ((-(Real.pi * p * n) - Real.pi / 2 : ℝ) : ℂ) * I := by
  simp [arcPoint]

/-- (d) The tip of `S_n^+` belongs to `S_n^+`. -/
theorem tip_mem_pocketPlus (p : ℝ) (n : ℤ) :
    ((-(Real.pi * p * n) - Real.pi / 2 : ℝ) : ℂ) * I ∈ pocketPlus p n := by
  rw [← arcPoint_pi_div_two]
  exact arcPoint_mem_pocketPlus p n (by positivity) (by linarith [Real.pi_pos])

/-- `Σ_p` is a proper subset of `ℂ`: it misses the tip `-iπ/2` of `S_0^+`. -/
theorem periodicDomain_ne_univ (p : ℝ) : periodicDomain p ≠ univ := by
  intro h
  have h' : ((-(Real.pi * p * ((0 : ℤ) : ℝ)) - Real.pi / 2 : ℝ) : ℂ) * I ∈ periodicDomain p :=
    h ▸ mem_univ _
  exact (mem_periodicDomain.1 h') 0 (tip_mem_pocketPlus p 0)

/-- The parameter range of the boundary arc of `S_n^+` which lies on `∂Δ_p` (Lemma 3.5):
`θ^+(τ_n) < θ < θ^-(τ_{n+1})` for `n ≥ 1` and `0 < θ < θ^-(τ_1)` for `n = 0`, where
`θ^±(τ_n) = (π/2)(1 ∓ min(1, p))`. -/
def arcRange (p : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p))

/-- The arc parameters lie in `(0, π)`. -/
theorem arcRange_subset (p : ℝ) (n : ℕ) : arcRange p n ⊆ Ioo 0 Real.pi := by
  rintro θ ⟨h1, h2⟩
  have hm : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  refine ⟨lt_of_le_of_lt ?_ h1, h2.trans_le (by nlinarith)⟩
  split_ifs
  · exact le_rfl
  · nlinarith

/-- If `0 ≤ x, y ≤ π` and `y` is at least as far from `π/2` as `x`, then `sin y ≤ sin x`. -/
theorem sin_le_sin_of_abs_le {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (hy0 : 0 ≤ y)
    (hyπ : y ≤ Real.pi) (h : |x - Real.pi / 2| ≤ |y - Real.pi / 2|) :
    Real.sin y ≤ Real.sin x := by
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two, ← Real.cos_abs (y - _),
    ← Real.cos_abs (x - _)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ h
  rw [abs_le]; constructor <;> linarith

/-- The parameter range `π/2 (1 - min(1,p)) < θ < π/2 (1 + min(1,p))` of the boundary arc of
`S_n^+` that lies on `∂Σ_p` (the image of `(n, n+1)` under `Υ_p`, tex line 975), for every
`n ∈ ℤ`. -/
def periodicArcRange (p : ℝ) : Set ℝ :=
  Ioo (Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p))

/-- Points just to the right of a periodic boundary arc lie in `Σ_p`. -/
theorem arcPoint_add_mem_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) {ε : ℝ} (hε : 0 < ε) :
    arcPoint p n θ + ε ∈ periodicDomain p := by
  obtain ⟨hlo, hhi⟩ := hθ
  have hminp : min 1 p ≤ p := min_le_right _ _
  have hmin1 : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  have hθ0 : 0 < θ := by
    have : 0 ≤ Real.pi / 2 * (1 - min 1 p) := by nlinarith
    linarith
  have hθπ : θ < Real.pi := by nlinarith
  rw [mem_periodicDomain]
  intro m hmem
  simp only [pocketPlus, mem_ofPred_eq, add_re, arcPoint_re, ofReal_re, add_im, arcPoint_im,
    ofReal_im, add_zero] at hmem
  obtain ⟨h1, h2, h3⟩ := hmem
  set θ' := θ + Real.pi * p * ((n : ℝ) - m) with hθ'
  have harg : -(Real.pi * p * n) - θ + Real.pi * (1 + p * m) = Real.pi - θ' := by
    rw [hθ']; ring
  rw [harg, Real.sin_pi_sub] at h3
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  have hθ'π : θ' < Real.pi := by rw [hθ']; linarith
  have hfar : |θ - Real.pi / 2| ≤ |θ' - Real.pi / 2| := by
    rw [← sq_le_sq]
    have hk : (n : ℝ) - m ≥ 1 ∨ (n : ℝ) - m = 0 ∨ (n : ℝ) - m ≤ -1 := by
      rcases lt_trichotomy n m with h | h | h
      · right; right
        have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
        linarith
      · right; left; rw [h]; ring
      · left
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
        linarith
    rcases hk with hk | hk | hk
    · have h2a : 0 ≤ 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) := by
        nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le,
          mul_nonneg (mul_pos hπ hp).le (sub_nonneg.2 hk)]
      have : 0 ≤ Real.pi * p * ((n : ℝ) - m) := by
        have := mul_pos hπ hp; nlinarith
      rw [hθ']; nlinarith
    · rw [hθ', hk]; simp
    · have hk' : 0 ≤ -1 - ((n : ℝ) - m) := by linarith
      have h2a : 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
        nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le, mul_nonneg (mul_pos hπ hp).le hk']
      have : Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
        have := mul_pos Real.pi_pos hp
        nlinarith
      rw [hθ']; nlinarith
  have hsin := sin_le_sin_of_abs_le hθ0.le hθπ.le hθ'0.le hθ'π.le hfar
  have hlog := Real.log_le_log (Real.sin_pos_of_pos_of_lt_pi hθ'0 hθ'π) hsin
  linarith

/-- The periodic boundary arcs (`n ∈ ℤ`, `θ ∈ periodicArcRange p`) lie on `∂Σ_p`. -/
theorem arcPoint_mem_frontier_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) : arcPoint p n θ ∈ frontier (periodicDomain p) := by
  have hmin1 : min 1 p ≤ 1 := min_le_left _ _
  have hπ := Real.pi_pos
  have hθ0 : 0 < θ := by
    have : 0 ≤ Real.pi / 2 * (1 - min 1 p) := by nlinarith
    linarith [hθ.1]
  have hθπ : θ < Real.pi := by nlinarith [hθ.2]
  rw [(isOpen_periodicDomain hp).frontier_eq]
  refine ⟨?_, fun h ↦ (mem_periodicDomain.1 h) n (arcPoint_mem_pocketPlus p n hθ0 hθπ)⟩
  refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ arcPoint p n θ + ε) (b := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall fun ε hε ↦ arcPoint_add_mem_periodicDomain hp hθ hε)
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous fun ε : ℝ ↦ arcPoint p n θ + ε := by fun_prop
  simpa using this.tendsto 0

/-- Points just to the right of a boundary arc lie in `Δ_p`. -/
theorem arcPoint_add_mem_imageDomain {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ arcRange p n) {ε : ℝ} (hε : 0 < ε) : arcPoint p n θ + ε ∈ imageDomain p := by
  obtain ⟨hθ0, hθπ⟩ := arcRange_subset p n hθ
  obtain ⟨hlo, hhi⟩ := hθ
  have hminp : min 1 p ≤ p := min_le_right _ _
  have hπ := Real.pi_pos
  rw [mem_imageDomain]
  intro m
  constructor
  · intro hmem
    simp only [pocketPlus, mem_ofPred_eq, add_re, arcPoint_re, ofReal_re, add_im, arcPoint_im,
      ofReal_im, add_zero, Int.cast_natCast] at hmem
    obtain ⟨h1, h2, h3⟩ := hmem
    set θ' := θ + Real.pi * p * ((n : ℝ) - m) with hθ'
    have harg : -(Real.pi * p * n) - θ + Real.pi * (1 + p * m) = Real.pi - θ' := by
      rw [hθ']; ring
    rw [harg, Real.sin_pi_sub] at h3
    have hθ'0 : 0 < θ' := by rw [hθ']; linarith
    have hθ'π : θ' < Real.pi := by rw [hθ']; linarith
    -- `θ'` is at least as far from `π/2` as `θ`
    have hfar : |θ - Real.pi / 2| ≤ |θ' - Real.pi / 2| := by
      rw [← sq_le_sq]
      have hk : (n : ℝ) - m ≥ 1 ∨ (n : ℝ) - m = 0 ∨ (n : ℝ) - m ≤ -1 := by
        rcases lt_trichotomy n m with h | h | h
        · right; right
          have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
          linarith
        · right; left; rw [h]; ring
        · left
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
          linarith
      rcases hk with hk | hk | hk
      · -- here `n ≥ 1`
        have hn : n ≠ 0 := by
          rintro rfl
          have : (0 : ℝ) ≤ m := m.cast_nonneg
          simp at hk; linarith
        simp only [hn, ↓reduceIte] at hlo
        have h2a : 0 ≤ 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) := by
          nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le,
            mul_nonneg (mul_pos hπ hp).le (sub_nonneg.2 hk)]
        have : 0 ≤ Real.pi * p * ((n : ℝ) - m) := by positivity
        rw [hθ']; nlinarith
      · rw [hθ', hk]; simp
      · have hk' : 0 ≤ -1 - ((n : ℝ) - m) := by linarith
        have h2a : 2 * (θ - Real.pi / 2) + Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
          nlinarith [mul_le_mul_of_nonneg_left hminp hπ.le, mul_nonneg (mul_pos hπ hp).le hk']
        have : Real.pi * p * ((n : ℝ) - m) ≤ 0 := by
          have := mul_pos Real.pi_pos hp
          nlinarith
        rw [hθ']; nlinarith
    have hsin := sin_le_sin_of_abs_le hθ0.le hθπ.le hθ'0.le hθ'π.le hfar
    have hlog := Real.log_le_log (Real.sin_pos_of_pos_of_lt_pi hθ'0 hθ'π) hsin
    linarith
  · intro hmem
    rw [mem_pocketMinus_iff] at hmem
    have := hmem.2.1
    simp only [reflectHalf_im, add_im, arcPoint_im, ofReal_im, add_zero,
      Int.cast_natCast] at this
    have : 0 ≤ Real.pi * p * n := by positivity
    have : 0 ≤ Real.pi * p * m := by positivity
    linarith

/-- (d) The boundary arcs of `S_n^+` (`n ≥ 0`, `θ ∈ arcRange p n`) lie on `∂Δ_p`. -/
theorem arcPoint_mem_frontier {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ} (hθ : θ ∈ arcRange p n) :
    arcPoint p n θ ∈ frontier (imageDomain p) := by
  obtain ⟨hθ0, hθπ⟩ := arcRange_subset p n hθ
  rw [(isOpen_imageDomain hp).frontier_eq]
  refine ⟨?_, fun h ↦ ((mem_imageDomain.1 h) n).1 (arcPoint_mem_pocketPlus p n hθ0 hθπ)⟩
  refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ arcPoint p n θ + ε) (b := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall fun ε hε ↦ arcPoint_add_mem_imageDomain hp hθ hε)
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  have : Continuous fun ε : ℝ ↦ arcPoint p n θ + ε := by fun_prop
  simpa using this.tendsto 0

/-- (d) The reflected arcs (boundary arcs of `S_n^-`) lie on `∂Δ_p`. -/
theorem reflectHalf_arcPoint_mem_frontier {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ arcRange p n) : reflectHalf (arcPoint p n θ) ∈ frontier (imageDomain p) := by
  obtain ⟨hθ0, hθπ⟩ := arcRange_subset p n hθ
  rw [(isOpen_imageDomain hp).frontier_eq]
  refine ⟨?_, fun h ↦ ((mem_imageDomain.1 (imageDomain_reflect.1 h)) n).1
    (arcPoint_mem_pocketPlus p n hθ0 hθπ)⟩
  refine mem_closure_of_tendsto (f := fun ε : ℝ ↦ reflectHalf (arcPoint p n θ) + ε)
    (b := 𝓝[>] 0) ?_ (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ ↦ reflectHalf (arcPoint p n θ) + ε := by fun_prop
    simpa using this.tendsto 0
  · have h := arcPoint_add_mem_imageDomain hp hθ hε
    rw [← imageDomain_reflect] at h
    convert h using 1
    apply Complex.ext <;> simp

/-- The corner between `S_n^+` and `S_{n+1}^+`: the arc point of `S_n^+` at
`θ^-(τ_{n+1}) = π(1+p)/2` is the arc point of `S_{n+1}^+` at `θ^+(τ_{n+1}) = π(1-p)/2`. -/
theorem arcPoint_corner (p : ℝ) (n : ℤ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) = arcPoint p (n + 1) (Real.pi / 2 * (1 - p)) := by
  apply Complex.ext
  · simp only [arcPoint_re]
    rw [← Real.sin_pi_sub (Real.pi / 2 * (1 - p))]
    congr 2; ring
  · simp only [arcPoint_im]; push_cast; ring

/-- (d) For `0 < p < 1` the corner `arcPoint p n (π(1+p)/2)` belongs to both `S_n^+` and
`S_{n+1}^+`; in particular consecutive pockets overlap. -/
theorem corner_mem_pocketPlus {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) ∈ pocketPlus p n ∩ pocketPlus p (n + 1) := by
  have hπ := Real.pi_pos
  refine ⟨arcPoint_mem_pocketPlus p n (by positivity) (by nlinarith), ?_⟩
  rw [arcPoint_corner]
  exact arcPoint_mem_pocketPlus p (n + 1) (by nlinarith) (by nlinarith)

/-- For `0 < p < 1` consecutive pockets overlap. -/
theorem pocketPlus_inter_succ_nonempty {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) :
    (pocketPlus p n ∩ pocketPlus p (n + 1)).Nonempty :=
  ⟨_, corner_mem_pocketPlus hp0 hp1 n⟩

/-- (d) For `0 < p < 1` the corners `arcPoint p n (π(1+p)/2)`, `n ≥ 0`, lie on `∂Δ_p`. -/
theorem corner_mem_frontier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) ∈ frontier (imageDomain p) := by
  have hπ := Real.pi_pos
  have hmin : min 1 p = p := min_eq_right hp1.le
  set θ₀ := Real.pi / 2 * (1 + p) with hθ₀
  have hs : Real.sin θ₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  have hcont : ContinuousAt (fun θ ↦ arcPoint p n θ) θ₀ := by
    unfold arcPoint
    have : ContinuousAt (fun θ ↦ Real.log (Real.sin θ)) θ₀ :=
      (Real.continuousAt_log hs).comp Real.continuous_sin.continuousAt
    exact ((continuous_ofReal.continuousAt.comp this).add
      ((continuous_ofReal.comp (by fun_prop)).continuousAt.mul continuousAt_const))
  rw [← isClosed_frontier.closure_eq]
  refine mem_closure_of_tendsto (b := 𝓝[<] θ₀) (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hlo : (if n = 0 then (0 : ℝ) else Real.pi / 2 * (1 - min 1 p)) < θ₀ := by
    split_ifs
    · positivity
    · rw [hmin]; nlinarith
  filter_upwards [Ioo_mem_nhdsLT hlo] with θ hθ
  refine arcPoint_mem_frontier hp0 ?_
  simpa [arcRange, hmin, hθ₀] using hθ

/-- (d) For `p ≥ 1` the pockets `S_n^+` are pairwise disjoint (they are separated by channels
of height `π(p - 1)`). -/
theorem pocketPlus_disjoint {p : ℝ} (hp : 1 ≤ p) {m n : ℤ} (h : m ≠ n) :
    Disjoint (pocketPlus p m) (pocketPlus p n) := by
  rw [Set.disjoint_left]
  rintro w ⟨h1, h2, -⟩ ⟨h3, h4, -⟩
  rcases lt_or_gt_of_ne h with hmn | hmn
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have : 1 ≤ p * ((n : ℝ) - m) := by nlinarith
    nlinarith [Real.pi_pos]
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
    have : 1 ≤ p * ((m : ℝ) - n) := by nlinarith
    nlinarith [Real.pi_pos]

/-- Characterization of `∂Δ_p` (the converse of `arcPoint_mem_frontier`,
`reflectHalf_arcPoint_mem_frontier` and `corner_mem_frontier`): every frontier point of `Δ_p`
is a point of a boundary arc, a corner (for `p < 1`), or the reflection of one. Elementary
(to be proved in the implementation phase); it is the geometric input that turns the
boundary curves (3.17)–(3.18) and Lemma 3.5 into the hypothesis `FrontierClusterStatement`
of `ConformalImage`. Only claimed for `0 < p` (guarded): for `p = 0` all pockets `S_n^+`
coincide and `arcPoint 0 0 (3π/4) ∈ ∂Δ_0` is not of this form. -/
def FrontierImageDomainStatement (p : ℝ) : Prop :=
  0 < p → ∀ w ∈ frontier (imageDomain p), ∃ n : ℕ,
    ∃ θ ∈ closure (arcRange p n) ∩ Ioo 0 Real.pi,
      w = arcPoint p n θ ∨ w = reflectHalf (arcPoint p n θ)

end PWExtremals
