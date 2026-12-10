/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.FourierContinuation

/-!
# The reflection identity (7.14) and Theorem 1.3 from their ingredients

Helper results for `PWExtremals.Proofs.FourierContinuation` (§7.3 of the paper):

* `ampT_eqOn'`: `T_±` only depends on the values of the kernel on the strip `|Im ξ| < 2π`
  (planned statement `ampT_eqOn`).
* `reflection_of`: the reflection identity (7.14) from the vanishing of the remainder kernel `F`
  of (7.11) and the holomorphy of `T_+` in the strip (identity theorem on `0 < Re s < 2π`).
* `analyticity_of`: Theorem 1.3 from the exact cosine representation (7.12), the reflection
  identity, the holomorphy and reality of `T_+`, and (integer case) an entire extension of `T_+`.
-/

@[expose] public noncomputable section

open MeasureTheory Complex Set Filter Topology

namespace PWExtremals.FourierReflection


/-- The strip `|Im ξ| < 2π` is star-shaped with respect to `0`. -/
theorem isSegmentStar_horizontalStrip (c : ℝ) : IsSegmentStar (horizontalStrip c) := by
  intro ξ hξ t ht0 ht1
  simp only [horizontalStrip, mem_ofPred_eq] at hξ ⊢
  have : ((t : ℂ) * ξ).im = t * ξ.im := by simp
  rw [this, abs_mul, abs_of_nonneg ht0]
  calc t * |ξ.im| ≤ 1 * |ξ.im| := by gcongr
    _ < c := by rwa [one_mul]

/-- Segment convolutions only see the values on a star-shaped set. -/
theorem segConv_eqOn {f g f' g' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S)
    (hf : EqOn f f' S) (hg : EqOn g g' S) : EqOn (segConv f g) (segConv f' g') S := by
  intro ξ hξ
  simp only [segConv]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h1 : (t : ℂ) * ξ ∈ S := hS ξ hξ t ht.1 ht.2
  have h2 : (1 - (t : ℂ)) * ξ ∈ S := by
    have := hS ξ hξ (1 - t) (by linarith [ht.2]) (by linarith [ht.1])
    simpa using this
  rw [hf h1, hg h2]

/-- Iterated convolutions only see the values on a star-shaped set. -/
theorem convPow_eqOn {f f' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S) (hf : EqOn f f' S)
    (n : ℕ) : EqOn (convPow f n) (convPow f' n) S := by
  induction n with
  | zero => simpa only [convPow] using hf
  | succ n ih =>
    simp only [convPow]
    exact segConv_eqOn hS ih hf

/-- `B₁` only sees the values of `B` on a set. -/
theorem kernelOne_eqOn {B B' : ℂ → ℂ} {S : Set ℂ} (h : EqOn B' B S) :
    EqOn (kernelOne B') (kernelOne B) S := fun ξ hξ ↦ by
  simp only [kernelOne]
  rw [h hξ]

/-- `e_±` only sees the values of `B` on a star-shaped set. -/
theorem expSeries_eqOn {B B' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S) (s : ℂ)
    (h : EqOn B' B S) : EqOn (expSeries s B') (expSeries s B) S := fun ξ hξ ↦ by
  simp only [expSeries]
  exact tsum_congr fun n ↦ by rw [convPow_eqOn hS h n hξ]

/-- `d` only sees the values of `B` on a star-shaped set. -/
theorem binomSeries_eqOn {p : ℝ} {B B' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S)
    (h : EqOn B' B S) : EqOn (binomSeries p B') (binomSeries p B) S := fun ξ hξ ↦ by
  simp only [binomSeries]
  exact tsum_congr fun n ↦ by rw [convPow_eqOn hS (kernelOne_eqOn h) n hξ]

/-- `a_±` only sees the values of `B` on a star-shaped set. -/
theorem ampKernel_eqOn {p : ℝ} {B B' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S) (s : ℂ)
    (h : EqOn B' B S) : EqOn (ampKernel p s B') (ampKernel p s B) S := fun ξ hξ ↦ by
  simp only [ampKernel]
  rw [binomSeries_eqOn hS h hξ, expSeries_eqOn hS s h hξ,
    segConv_eqOn hS (binomSeries_eqOn hS h) (expSeries_eqOn hS s h) hξ]

/-- `T_±` only sees the values of `B` on a star-shaped set. -/
theorem ampT_eqOn_of_star {p : ℝ} {B B' : ℂ → ℂ} {S : Set ℂ} (hS : IsSegmentStar S) (s : ℂ)
    (h : EqOn B' B S) : EqOn (ampT p s B') (ampT p s B) S := fun ξ hξ ↦ by
  simp only [ampT]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦
    (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (t * ξ)) fun t ht ↦ ?_]
  rw [uIcc_of_le zero_le_one] at ht
  simp only
  rw [ampKernel_eqOn hS s h (hS ξ hξ t ht.1 ht.2)]

/-- `ampT_eqOn`: kernels agreeing on the strip give the same `T_±` on the strip. -/
theorem ampT_eqOn' {p : ℝ} {B B' : ℂ → ℂ} (s : ℂ)
    (h : EqOn B' B (horizontalStrip (2 * Real.pi))) :
    EqOn (ampT p s B') (ampT p s B) (horizontalStrip (2 * Real.pi)) :=
  ampT_eqOn_of_star (isSegmentStar_horizontalStrip _) s h

/-! ### The reflection identity (7.14) -/

/-- The strip `|Im ξ| < c` is open. -/
theorem isOpen_horizontalStrip (c : ℝ) : IsOpen (horizontalStrip c) :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

/-- The branch identity `e^{iπ(1/2-1/p)} (t + iπ)^{2/p-1} = (π - it)^{2/p-1}` (principal powers;
`t + iπ = i (π - it)` with `Re (π - it) > 0`). -/
theorem exp_mul_cpow_add_pi_I (p t : ℝ) :
    Complex.exp (Real.pi * I * (1 / 2 - 1 / p)) * ((t : ℂ) + Real.pi * I) ^ ((2 / p : ℂ) - 1) =
      ((Real.pi : ℂ) - t * I) ^ ((2 / p : ℂ) - 1) := by
  set w : ℂ := (Real.pi : ℂ) - t * I with hw_def
  have hwre : w.re = Real.pi := by simp [hw_def]
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hwre; exact Real.pi_ne_zero hwre.symm
  have harg : |w.arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hwre]; exact Real.pi_pos))
  have h1 : (t : ℂ) + Real.pi * I = I * w := by
    rw [hw_def]; ring_nf; rw [I_sq]; ring
  have hlog : Complex.log (I * w) = Complex.log I + Complex.log w := by
    refine (log_mul_eq_add_log_iff I_ne_zero hw).2 ⟨?_, ?_⟩ <;>
      rw [arg_I] <;> linarith [(abs_lt.1 harg).1, (abs_lt.1 harg).2, Real.pi_pos]
  rw [h1, cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hw), cpow_def_of_ne_zero hw, hlog, log_I,
    ← Complex.exp_add]
  congr 1
  ring

/-- The branch identity `e^{-iπ(1/2-1/p)} (t - iπ)^{2/p-1} = (π + it)^{2/p-1}` (principal powers;
`t - iπ = -i (π + it)` with `Re (π + it) > 0`). -/
theorem exp_mul_cpow_sub_pi_I (p t : ℝ) :
    Complex.exp (-(Real.pi * I * (1 / 2 - 1 / p))) *
        ((t : ℂ) - Real.pi * I) ^ ((2 / p : ℂ) - 1) =
      ((Real.pi : ℂ) + t * I) ^ ((2 / p : ℂ) - 1) := by
  set w : ℂ := (Real.pi : ℂ) + t * I with hw_def
  have hwre : w.re = Real.pi := by simp [hw_def]
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hwre; exact Real.pi_ne_zero hwre.symm
  have harg : |w.arg| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [hwre]; exact Real.pi_pos))
  have h1 : (t : ℂ) - Real.pi * I = -I * w := by
    rw [hw_def]; ring_nf; rw [I_sq]; ring
  have hnI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  have hlog : Complex.log (-I * w) = Complex.log (-I) + Complex.log w := by
    refine (log_mul_eq_add_log_iff hnI hw).2 ⟨?_, ?_⟩ <;>
      rw [arg_neg_I] <;> linarith [(abs_lt.1 harg).1, (abs_lt.1 harg).2, Real.pi_pos]
  rw [h1, cpow_def_of_ne_zero (mul_ne_zero hnI hw), cpow_def_of_ne_zero hw, hlog, log_neg_I,
    ← Complex.exp_add]
  congr 1
  ring

/-- The remainder kernel in terms of `h(s) = s^{2/p-1} T_+(is)`:
`F(t) = h(π - it) - h(π + it)` (uses `T_-(t - iπ) = T_+(iπ - t)`). -/
theorem remainderKernel_eq {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (t : ℝ) :
    remainderKernel p (ampT p 1 B) (ampT p (-1) B) t =
      ((Real.pi : ℂ) - t * I) ^ ((2 / p : ℂ) - 1) * ampT p 1 B (I * ((Real.pi : ℂ) - t * I)) -
      ((Real.pi : ℂ) + t * I) ^ ((2 / p : ℂ) - 1) *
        ampT p 1 B (I * ((Real.pi : ℂ) + t * I)) := by
  have e1 : (t : ℂ) + Real.pi * I = I * ((Real.pi : ℂ) - t * I) := by
    ring_nf; rw [I_sq]; ring
  have e2 : ampT p (-1) B ((t : ℂ) - Real.pi * I) = ampT p 1 B (I * ((Real.pi : ℂ) + t * I)) := by
    rw [← ampT_neg hB]
    congr 1
    ring_nf; rw [I_sq]; ring
  rw [remainderKernel, e2, ← exp_mul_cpow_add_pi_I p t, ← exp_mul_cpow_sub_pi_I p t, e1]

/-- The open vertical strip `0 < Re s < 2π`. -/
def reflStrip : Set ℂ := {s | 0 < s.re ∧ s.re < 2 * Real.pi}

/-- `reflStrip` is open. -/
theorem isOpen_reflStrip : IsOpen reflStrip := by
  have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {s : ℂ | s.re < 2 * Real.pi} := isOpen_lt continuous_re continuous_const
  exact h1.inter h2

/-- `reflStrip` is convex. -/
theorem convex_reflStrip : Convex ℝ reflStrip :=
  (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)

/-- For `s` in `reflStrip`, `is` lies in the strip `|Im ξ| < 2π`. -/
theorem I_mul_mem_horizontalStrip {s : ℂ} (hs : s ∈ reflStrip) :
    I * s ∈ horizontalStrip (2 * Real.pi) := by
  simp only [horizontalStrip, mem_ofPred_eq, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
  rw [abs_of_pos hs.1]
  exact hs.2

/-- `h(s) = s^{2/p-1} T(is)` is holomorphic on `reflStrip` when `T` is holomorphic on the strip
`|Im ξ| < 2π`. -/
theorem differentiableOn_reflH {p : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) :
    DifferentiableOn ℂ (fun s ↦ s ^ ((2 / p : ℂ) - 1) * T (I * s)) reflStrip := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.mul ?_ ?_
  · exact differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hs.1)
  · exact ((hT _ (I_mul_mem_horizontalStrip hs)).differentiableAt
      ((isOpen_horizontalStrip _).mem_nhds (I_mul_mem_horizontalStrip hs))).comp s
      (differentiableAt_id.const_mul I)

/-- `s ↦ 2π - s` maps `reflStrip` to itself. -/
theorem two_pi_sub_mem_reflStrip {s : ℂ} (hs : s ∈ reflStrip) :
    2 * (Real.pi : ℂ) - s ∈ reflStrip := by
  have : (2 * (Real.pi : ℂ) - s).re = 2 * Real.pi - s.re := by simp
  exact ⟨by rw [this]; linarith [hs.2], by rw [this]; linarith [hs.1]⟩

/-- The reflection identity (7.14) from the vanishing of the remainder kernel, given the
holomorphy of `T_+` on the strip `|Im ξ| < 2π` (identity theorem on `0 < Re s < 2π`, the
equality holding on the segment `{π - it : t > 0}`). -/
theorem reflection_of {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ)
    (hT : DifferentiableOn ℂ (ampT p 1 B) (horizontalStrip (2 * Real.pi)))
    (hF : RemainderVanishesStatement p (ampT p 1 B) (ampT p (-1) B)) :
    ReflectionStatement p (ampT p 1 B) := by
  set h : ℂ → ℂ := fun s ↦ s ^ ((2 / p : ℂ) - 1) * ampT p 1 B (I * s) with h_def
  have hh : DifferentiableOn ℂ h reflStrip := differentiableOn_reflH hT
  have hh' : DifferentiableOn ℂ (fun s ↦ h (2 * Real.pi - s)) reflStrip :=
    hh.comp ((differentiableOn_const _).sub differentiableOn_id)
      fun s hs ↦ two_pi_sub_mem_reflStrip hs
  have hz₀ : (Real.pi : ℂ) - 1 * I ∈ reflStrip := by
    constructor <;> simp [Real.pi_pos]
  have htend : Tendsto (fun t : ℝ ↦ (Real.pi : ℂ) - t * I) (𝓝[≠] 1)
      (𝓝[≠] ((Real.pi : ℂ) - (1 : ℝ) * I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.sub (continuous_ofReal.mul continuous_const)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro heq
      exact ht (by simpa using congrArg Complex.im heq)
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 1, h ((Real.pi : ℂ) - t * I) =
      h (2 * Real.pi - ((Real.pi : ℂ) - t * I)) := by
    have : ∀ᶠ t : ℝ in 𝓝[≠] 1, 0 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [this] with t ht
    have h0 := hF t ht
    rw [remainderKernel_eq hB] at h0
    have e : 2 * (Real.pi : ℂ) - ((Real.pi : ℂ) - t * I) = (Real.pi : ℂ) + t * I := by ring
    simp only [h_def, e]
    exact sub_eq_zero.1 h0
  have hfreq := htend.frequently (p := fun s ↦ h s = h (2 * Real.pi - s)) hev.frequently
  push_cast at hfreq hz₀
  have hEq := (hh.analyticOnNhd isOpen_reflStrip).eqOn_of_preconnected_of_frequently_eq
    (hh'.analyticOnNhd isOpen_reflStrip) convex_reflStrip.isPreconnected hz₀ hfreq
  intro s hs1 hs2
  have := hEq ⟨hs1, hs2⟩
  simpa [h_def] using this

/-! ### Theorem 1.3 -/

/-- The constant `c₀ = α_p π / Γ(2/p)` of (7.13). -/
def cZero (p : ℝ) : ℝ := alphaP p * Real.pi / Real.Gamma (2 / p)

/-- The continuation `Φ₀(ξ) = c₀ (π + ξ)^{1-2/p} T(i(π - ξ))`, holomorphic on `-π < Re ξ < 3π`. -/
def contPhi (p : ℝ) (T : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (cZero p : ℂ) * ((Real.pi : ℂ) + ξ) ^ (1 - (2 / p : ℂ)) * T (I * ((Real.pi : ℂ) - ξ))

/-- The even gluing `F(ξ) = Φ₀(ξ)` for `Re ξ ≥ 0` and `F(ξ) = Φ₀(-ξ)` otherwise. -/
def contF (p : ℝ) (T : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  if 0 ≤ ξ.re then contPhi p T ξ else contPhi p T (-ξ)

/-- `x^{1-r} x^{r-1} = 1` for `x ≠ 0` (principal powers). -/
theorem cpow_one_sub_mul_cpow_sub_one {x : ℂ} (hx : x ≠ 0) (r : ℂ) :
    x ^ (1 - r) * x ^ (r - 1) = 1 := by
  rw [← cpow_add _ _ hx, show 1 - r + (r - 1) = 0 by ring, cpow_zero]

/-- `Φ₀` is even on `|Re ζ| < π`, by the reflection identity (7.14). -/
theorem contPhi_neg {p : ℝ} {T : ℂ → ℂ} (hR : ReflectionStatement p T) {ζ : ℂ}
    (hζ : |ζ.re| < Real.pi) : contPhi p T (-ζ) = contPhi p T ζ := by
  have h1 := (abs_lt.1 hζ).1
  have h2 := (abs_lt.1 hζ).2
  set u : ℂ := (Real.pi : ℂ) - ζ with hu_def
  set v : ℂ := (Real.pi : ℂ) + ζ with hv_def
  have hure : u.re = Real.pi - ζ.re := by simp [hu_def]
  have hvre : v.re = Real.pi + ζ.re := by simp [hv_def]
  have hu : u ≠ 0 := fun h ↦ by rw [h] at hure; simp at hure; linarith
  have hv : v ≠ 0 := fun h ↦ by rw [h] at hvre; simp at hvre; linarith
  have hRu := hR u (by rw [hure]; linarith) (by rw [hure]; linarith)
  have e : 2 * (Real.pi : ℂ) - u = v := by rw [hu_def, hv_def]; ring
  rw [e] at hRu
  have hu1 := cpow_one_sub_mul_cpow_sub_one hu (2 / p : ℂ)
  have hv1 := cpow_one_sub_mul_cpow_sub_one hv (2 / p : ℂ)
  have en : (Real.pi : ℂ) + -ζ = u := by rw [hu_def]; ring
  have en' : (Real.pi : ℂ) - -ζ = v := by rw [hv_def]; ring
  simp only [contPhi, en, en']
  linear_combination (-(cZero p : ℂ) * u ^ (1 - (2 / p : ℂ)) * v ^ (1 - (2 / p : ℂ))) * hRu +
    (-(cZero p : ℂ) * u ^ (1 - (2 / p : ℂ)) * T (I * v)) * hv1 +
    ((cZero p : ℂ) * v ^ (1 - (2 / p : ℂ)) * T (I * u)) * hu1

/-- `Φ₀` is holomorphic at every `ξ` with `-π < Re ξ < 3π`. -/
theorem differentiableAt_contPhi {p : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) {ξ : ℂ}
    (h1 : -Real.pi < ξ.re) (h2 : ξ.re < 3 * Real.pi) : DifferentiableAt ℂ (contPhi p T) ξ := by
  have hmem : I * ((Real.pi : ℂ) - ξ) ∈ horizontalStrip (2 * Real.pi) := by
    simp only [horizontalStrip, mem_ofPred_eq, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      sub_re, ofReal_re]
    rw [abs_lt]
    constructor <;> linarith
  refine ((differentiableAt_const _).mul ?_).mul ?_
  · refine (differentiableAt_const _ |>.add differentiableAt_id).cpow (differentiableAt_const _) ?_
    refine Or.inl ?_
    change 0 < ((Real.pi : ℂ) + ξ).re
    simp only [add_re, ofReal_re]
    linarith
  · exact ((hT _ hmem).differentiableAt ((isOpen_horizontalStrip _).mem_nhds hmem)).comp ξ
      ((differentiableAt_const _ |>.sub differentiableAt_id).const_mul I)

/-- `F = Φ₀` on `-π < Re ξ < 3π`. -/
theorem contF_eq_contPhi {p : ℝ} {T : ℂ → ℂ} (hR : ReflectionStatement p T) {ξ : ℂ}
    (h1 : -Real.pi < ξ.re) : contF p T ξ = contPhi p T ξ := by
  unfold contF
  split_ifs with h
  · rfl
  · exact contPhi_neg hR (abs_lt.2 ⟨h1, by linarith [Real.pi_pos, not_le.1 h]⟩)

/-- `F = Φ₀ ∘ neg` on `-3π < Re ξ < π`. -/
theorem contF_eq_contPhi_neg {p : ℝ} {T : ℂ → ℂ} (hR : ReflectionStatement p T) {ξ : ℂ}
    (h2 : ξ.re < Real.pi) : contF p T ξ = contPhi p T (-ξ) := by
  unfold contF
  split_ifs with h
  · rw [contPhi_neg hR (abs_lt.2 ⟨by linarith [Real.pi_pos], h2⟩)]
  · rfl

/-- `F` is holomorphic on the strip `|Re ξ| < 3π`. -/
theorem differentiableOn_contF {p : ℝ} {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) (hR : ReflectionStatement p T) :
    DifferentiableOn ℂ (contF p T) {ξ | |ξ.re| < 3 * Real.pi} := by
  intro ξ hξ
  have hξ' : |ξ.re| < 3 * Real.pi := hξ
  have h1 := (abs_lt.1 hξ').1
  have h2 := (abs_lt.1 hξ').2
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_or_ge (-Real.pi) ξ.re with h | h
  · refine (differentiableAt_contPhi (p := p) hT h h2).congr_of_eventuallyEq ?_
    have hopen : IsOpen {ζ : ℂ | -Real.pi < ζ.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds h] with ζ hζ
    exact contF_eq_contPhi hR hζ
  · have hd : DifferentiableAt ℂ (fun ζ ↦ contPhi p T (-ζ)) ξ := by
      refine (differentiableAt_contPhi (p := p) hT ?_ ?_).comp ξ differentiableAt_id.neg
      · simp only [neg_re]; linarith
      · simp only [neg_re]; linarith
    refine hd.congr_of_eventuallyEq ?_
    have hopen : IsOpen {ζ : ℂ | ζ.re < Real.pi} := isOpen_lt continuous_re continuous_const
    filter_upwards [hopen.mem_nhds (by change ξ.re < Real.pi; linarith [Real.pi_pos])] with ζ hζ
    exact contF_eq_contPhi_neg hR hζ

/-- The density `g ξ = Re (fourierDensity p T ξ)` of Theorem 1.3. -/
def gDens (p : ℝ) (T : ℂ → ℂ) (ξ : ℝ) : ℝ := (fourierDensity p T ξ).re

/-- If `T` is real on the imaginary axis, the density `fourierDensity p T` is real. -/
theorem ofReal_gDens {p : ℝ} {T : ℂ → ℂ} (hT : ∀ s : ℝ, (T (I * s)).im = 0) (ξ : ℝ) :
    (gDens p T ξ : ℂ) = fourierDensity p T ξ := by
  have h := hT (Real.pi - |ξ|)
  push_cast at h
  apply Complex.ext
  · simp [gDens]
  · simp [fourierDensity, h]

/-- For `ξ ∈ (-π, π)`: `g ξ = c₀ (π - ξ)^{2/p-1} T(i(π - ξ))` with the principal power; for
`ξ < 0` this uses the reflection identity (7.14). -/
theorem ofReal_gDens_eq {p : ℝ} {T : ℂ → ℂ} (hT : ∀ s : ℝ, (T (I * s)).im = 0)
    (hR : ReflectionStatement p T) {ξ : ℝ} (h1 : -Real.pi < ξ) (h2 : ξ < Real.pi) :
    (gDens p T ξ : ℂ) =
      (cZero p : ℂ) * ((Real.pi : ℂ) - ξ) ^ ((2 / p : ℂ) - 1) * T (I * ((Real.pi : ℂ) - ξ)) := by
  rw [ofReal_gDens hT]
  unfold fourierDensity
  rcases le_or_gt 0 ξ with h | h
  · rw [abs_of_nonneg h, Complex.ofReal_mul, ofReal_cpow (by linarith : 0 ≤ Real.pi - ξ)]
    simp only [cZero]
    push_cast
    ring
  · rw [abs_of_neg h, Complex.ofReal_mul, ofReal_cpow (by linarith : 0 ≤ Real.pi - -ξ)]
    have hs : (((Real.pi : ℂ) + ξ)).re = Real.pi + ξ := by simp
    have hRs := hR ((Real.pi : ℂ) + ξ) (by rw [hs]; linarith) (by rw [hs]; linarith)
    have e : 2 * (Real.pi : ℂ) - ((Real.pi : ℂ) + ξ) = (Real.pi : ℂ) - ξ := by ring
    rw [e] at hRs
    simp only [cZero]
    push_cast
    rw [sub_neg_eq_add, mul_assoc, hRs]
    ring

/-- The values of `F` on `(-π, π)`: `F ξ = (π² - ξ²)^{1-2/p} g ξ`. -/
theorem contF_ofReal {p : ℝ} {T : ℂ → ℂ} (hT : ∀ s : ℝ, (T (I * s)).im = 0)
    (hR : ReflectionStatement p T) {ξ : ℝ} (h1 : -Real.pi < ξ) (h2 : ξ < Real.pi) :
    contF p T ξ = (((Real.pi ^ 2 - ξ ^ 2) ^ (1 - 2 / p) * gDens p T ξ : ℝ) : ℂ) := by
  rw [contF_eq_contPhi hR (by simpa using h1), Complex.ofReal_mul, ofReal_gDens_eq hT hR h1 h2]
  have hsq : Real.pi ^ 2 - ξ ^ 2 = (Real.pi - ξ) * (Real.pi + ξ) := by ring
  rw [hsq, Real.mul_rpow (by linarith) (by linarith), Complex.ofReal_mul,
    ofReal_cpow (by linarith : 0 ≤ Real.pi - ξ), ofReal_cpow (by linarith : 0 ≤ Real.pi + ξ)]
  have hu : (Real.pi : ℂ) - ξ ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hu1 := cpow_one_sub_mul_cpow_sub_one hu (2 / p : ℂ)
  simp only [contPhi]
  push_cast
  linear_combination (-(cZero p : ℂ) * ((Real.pi : ℂ) + ξ) ^ (1 - 2 / (p : ℂ)) *
    T (I * ((Real.pi : ℂ) - ξ))) * hu1

/-- The value `F(π) = c₀ (2π)^{1-2/p}`. -/
theorem contPhi_pi {p : ℝ} {T : ℂ → ℂ} (hT0 : T 0 = 1) :
    contPhi p T Real.pi = ((cZero p * (2 * Real.pi) ^ (1 - 2 / p) : ℝ) : ℂ) := by
  simp only [contPhi, sub_self, mul_zero, hT0, mul_one]
  rw [Complex.ofReal_mul, ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- A polynomial factor does not change the exponential type:
`ξ ↦ a (π - ξ)^k T(i(π - ξ))` has exponential type `max c 0` if `T` has type `c`. -/
theorem hasExpTypeLE_poly_mul {T : ℂ → ℂ} {c : ℝ} (h : HasExpTypeLE T c) (a : ℂ) (k : ℕ) :
    HasExpTypeLE (fun ξ ↦ a * ((Real.pi : ℂ) - ξ) ^ k * T (I * ((Real.pi : ℂ) - ξ)))
      (max c 0) := by
  have hd := h.1
  refine ⟨by fun_prop, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h.2 (ε / 2) (by positivity)
  have hC₁0 : 0 ≤ C₁ := by
    have := hC₁ 0
    simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  set m := max c 0
  refine ⟨‖a‖ * (k.factorial / (ε / 2) ^ k) * C₁ * Real.exp ((m + ε) * Real.pi), fun z ↦ ?_⟩
  have h2 : ‖(Real.pi : ℂ) - z‖ ≤ Real.pi + ‖z‖ := by
    calc ‖(Real.pi : ℂ) - z‖ ≤ ‖(Real.pi : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = Real.pi + ‖z‖ := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hw : ‖I * ((Real.pi : ℂ) - z)‖ ≤ Real.pi + ‖z‖ := by
    rw [norm_mul, norm_I, one_mul]; exact h2
  have hpoly : ‖(Real.pi : ℂ) - z‖ ^ k ≤
      k.factorial / (ε / 2) ^ k * Real.exp ((ε / 2) * (Real.pi + ‖z‖)) := by
    have h1 := Real.pow_div_factorial_le_exp ((ε / 2) * (Real.pi + ‖z‖)) (by positivity) k
    calc ‖(Real.pi : ℂ) - z‖ ^ k ≤ (Real.pi + ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) h2 k
      _ = k.factorial / (ε / 2) ^ k * (((ε / 2) * (Real.pi + ‖z‖)) ^ k / k.factorial) := by
        have hε2 : (ε / 2) ^ k ≠ 0 := by positivity
        rw [mul_pow]
        field_simp
      _ ≤ k.factorial / (ε / 2) ^ k * Real.exp ((ε / 2) * (Real.pi + ‖z‖)) := by gcongr
  have hexp : Real.exp ((c + ε / 2) * ‖I * ((Real.pi : ℂ) - z)‖) ≤
      Real.exp ((m + ε / 2) * (Real.pi + ‖z‖)) := by
    apply Real.exp_le_exp.2
    calc (c + ε / 2) * ‖I * ((Real.pi : ℂ) - z)‖ ≤ (m + ε / 2) * ‖I * ((Real.pi : ℂ) - z)‖ := by
          gcongr; exact le_max_left _ _
      _ ≤ (m + ε / 2) * (Real.pi + ‖z‖) := by gcongr
  have hT := (hC₁ (I * ((Real.pi : ℂ) - z))).trans (mul_le_mul_of_nonneg_left hexp hC₁0)
  have hee : Real.exp ((ε / 2) * (Real.pi + ‖z‖)) * Real.exp ((m + ε / 2) * (Real.pi + ‖z‖)) =
      Real.exp ((m + ε) * Real.pi) * Real.exp ((m + ε) * ‖z‖) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc ‖a * ((Real.pi : ℂ) - z) ^ k * T (I * ((Real.pi : ℂ) - z))‖
      = ‖a‖ * ‖(Real.pi : ℂ) - z‖ ^ k * ‖T (I * ((Real.pi : ℂ) - z))‖ := by
        rw [norm_mul, norm_mul, norm_pow]
    _ ≤ ‖a‖ * (k.factorial / (ε / 2) ^ k * Real.exp ((ε / 2) * (Real.pi + ‖z‖))) *
        (C₁ * Real.exp ((m + ε / 2) * (Real.pi + ‖z‖))) := by gcongr
    _ = ‖a‖ * (k.factorial / (ε / 2) ^ k) * C₁ * (Real.exp ((ε / 2) * (Real.pi + ‖z‖)) *
        Real.exp ((m + ε / 2) * (Real.pi + ‖z‖))) := by ring
    _ = ‖a‖ * (k.factorial / (ε / 2) ^ k) * C₁ * Real.exp ((m + ε) * Real.pi) *
        Real.exp ((m + ε) * ‖z‖) := by rw [hee]; ring

/-- `α_p > 0` when `𝓜_p > 0`, `ℓ_p > 0` and `p > 0`. -/
theorem alphaP_pos {p : ℝ} (hp : 0 < p) (hM : 0 < extremalValue p) (hℓ : 0 < ellP p) :
    0 < alphaP p :=
  Real.rpow_pos_of_pos (div_pos hM (mul_pos hp hℓ)) _

/-- `c₀ > 0` when `α_p > 0` and `p > 0`. -/
theorem cZero_pos {p : ℝ} (hp : 0 < p) (hα : 0 < alphaP p) : 0 < cZero p :=
  div_pos (mul_pos hα Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity))

/-- The density `g` is interval integrable on `[0, π]`: it is `c₀ (π - ξ)^{2/p-1}` times a
continuous function there, and `2/p - 1 > -1`. -/
theorem intervalIntegrable_gDens {p : ℝ} (hp : 0 < p) {T : ℂ → ℂ}
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi))) :
    IntervalIntegrable (gDens p T) volume 0 Real.pi := by
  have hpow : IntervalIntegrable (fun ξ : ℝ ↦ (Real.pi - ξ) ^ (2 / p - 1)) volume 0 Real.pi := by
    have h2p : -1 < 2 / p - 1 := by
      have : 0 < 2 / p := by positivity
      linarith
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := Real.pi) (b := 0)
      h2p).comp_sub_left Real.pi
    simp only [sub_self, sub_zero] at h
    exact h
  have hcont : ContinuousOn (fun ξ : ℝ ↦ cZero p * (T (I * ((Real.pi : ℂ) - ξ))).re)
      (uIcc 0 Real.pi) := by
    refine continuousOn_const.mul (continuous_re.comp_continuousOn ?_)
    refine hT.continuousOn.comp (by fun_prop) fun ξ hξ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hξ
    simp only [horizontalStrip, mem_ofPred_eq, mul_im, I_re, I_im, zero_mul, one_mul, zero_add,
      sub_re, ofReal_re]
    rw [abs_of_nonneg (by linarith [hξ.2])]
    linarith [hξ.1, Real.pi_pos]
  refine (hpow.mul_continuousOn hcont).congr fun ξ hξ ↦ ?_
  rw [uIoc_of_le Real.pi_pos.le] at hξ
  simp only [gDens, fourierDensity, abs_of_pos hξ.1, cZero]
  rw [re_ofReal_mul]
  ring

/-- Theorem 1.3 from its ingredients: the exact cosine representation (7.12), the reflection
identity (7.14), the holomorphy of `T` in the strip `|Im ξ| < 2π`, its reality on the imaginary
axis and `T 0 = 1`, and (integer case) an entire function of exponential type agreeing with `T`
on the strip. -/
theorem analyticity_of {p : ℝ} (hp : 0 < p) {φ T : ℂ → ℂ} (hα : 0 < alphaP p)
    (hT : DifferentiableOn ℂ T (horizontalStrip (2 * Real.pi)))
    (hTim : ∀ s : ℝ, (T (I * s)).im = 0) (hT0 : T 0 = 1)
    (hE : ExactCosineStatement p φ T) (hR : ReflectionStatement p T)
    (hint : (∃ N : ℕ, 2 / p = N) → ∃ T' : ℂ → ℂ, ∃ c : ℝ, HasExpTypeLE T' c ∧
      EqOn T' T (horizontalStrip (2 * Real.pi))) :
    AnalyticityStatement p φ := by
  have hc0 := cZero_pos hp hα
  have hpos : 0 < cZero p * (2 * Real.pi) ^ (1 - 2 / p) :=
    mul_pos hc0 (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨gDens p T, fun ξ ↦ ?_, intervalIntegrable_gDens hp hT, ?_,
    ⟨contF p T, differentiableOn_contF hT hR, fun ξ hξ ↦ contF_ofReal hTim hR hξ.1 hξ.2,
      ⟨_, hpos, ?_⟩, ⟨_, hpos, ?_⟩⟩, ?_⟩
  · simp only [gDens, fourierDensity_neg]
  · intro z
    rw [fourierFormula_of_exactCosine hE z]
    congr 1
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [ofReal_gDens hTim]
  · rw [contF_eq_contPhi hR (by simp [Real.pi_pos]), contPhi_pi hT0]
  · rw [contF_eq_contPhi_neg hR (by simp [Real.pi_pos]), neg_neg, contPhi_pi hT0]
  · rintro ⟨N, hN⟩
    obtain ⟨T', c, hT', hEq⟩ := hint ⟨N, hN⟩
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, Nat.cast_zero] at hN
        exact absurd hN (by positivity)
      · exact h0
    refine ⟨fun ξ ↦ (cZero p : ℂ) * ((Real.pi : ℂ) - ξ) ^ (N - 1) * T' (I * ((Real.pi : ℂ) - ξ)),
      max c 0, hasExpTypeLE_poly_mul hT' _ _, fun ξ hξ ↦ ?_⟩
    have hmem : I * ((Real.pi : ℂ) - ξ) ∈ horizontalStrip (2 * Real.pi) := by
      simp only [horizontalStrip, mem_ofPred_eq, mul_im, I_re, I_im, zero_mul, one_mul,
        zero_add, sub_re, ofReal_re]
      rw [abs_lt]
      constructor <;> linarith [hξ.1, hξ.2, Real.pi_pos]
    have hNc : (2 / p : ℂ) - 1 = ((N - 1 : ℕ) : ℂ) := by
      have : (2 / p : ℂ) = (N : ℂ) := by exact_mod_cast hN
      rw [this, Nat.cast_sub hN1, Nat.cast_one]
    simp only
    rw [ofReal_gDens_eq hTim hR hξ.1 hξ.2, hEq hmem, hNc, cpow_natCast]

end PWExtremals.FourierReflection
