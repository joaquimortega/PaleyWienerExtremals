/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.TailEstimate
public import PWExtremals.Proofs.CorrectionLimit

/-!
# Bernstein's inequality for entire functions of exponential type

Proof of the external input `BernsteinInput` (`TailEstimate`, used in Lemma 2.1, tex line 266):
an entire function `f` of exponential type at most `π` with `|f| ≤ M` on `ℝ` satisfies
`|f'| ≤ π M` on `ℝ`, with the sharp constant `π`.

The proof is the one through M. Riesz's interpolation formula
`f'(0) = (1/π) ∑_{k ∈ ℤ} (-1)^k f(k + 1/2) / (k + 1/2)²`, in a truncated form that avoids
infinite series of functions. After a translation and a normalization, `|f| ≤ 1` on `ℝ`, so
`|f(z)| ≤ e^{π |Im z|}` by the Phragmén–Lindelöf principle (`upperGrowth`). For an integer
`N ≥ 1` the function

`R_N(z) = f(z) / cos(π z) - ∑_{|b| < N} (f(b) / (-π sin(π b))) / (z - b)`,

where `b` runs over the zeros `±(j + 1/2)`, `j < N`, of `cos(π z)` in the disc `|z| < N`, has
removable singularities in the closed disc (`differentiableAt_quot`), and
`R_N'(0) = f'(0) - (1/π) ∑_{|b| < N} f(b) / (sin(π b) b²)`. On the circle `|z| = N`,
`|f / cos(π z)| ≤ 4 + 2 e^{π/2}` (`exp_le_mul_norm_cosPi`) and the sum is at most
`(2/π) ∑_{j < N} 1 / (j + 1/2)`, so Cauchy's estimate gives

`|f'(0)| ≤ (1/π) ∑_{|b| < N} 1 / b² + ((4 + 2 e^{π/2}) + (2/π) ∑_{j < N} 1/(j + 1/2)) / N`

(`norm_deriv_zero_le_add`). The first term is at most `π` because `∑_{j ≥ 0} 1/(2j+1)² = π²/8`
(from `hasSum_zeta_two`), and the second tends to `0` (Cesàro), which gives `|f'(0)| ≤ π`.

## Main results

* `LiteratureBernsteinAux.differentiableAt_quot`: removable singularities of a quotient at
  simple zeros of the denominator.
* `LiteratureBernsteinAux.norm_deriv_add_sum_le`: Cauchy's estimate for a quotient minus its
  principal parts.
* `LiteratureBernsteinAux.norm_deriv_zero_le_pi`: `|f'(0)| ≤ π` if `|f(z)| ≤ e^{π |Im z|}`.
* `bernsteinInput_holds`: `BernsteinInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

namespace LiteratureBernsteinAux

/-! ### Removable singularities of a quotient and Cauchy's estimate -/

/-- The quotient `G / c` of two functions, with the value `G' / c'` at the zeros of `c`. -/
def quot (G c : ℂ → ℂ) (z : ℂ) : ℂ :=
  if c z = 0 then deriv G z / deriv c z else G z / c z

/-- Away from the zeros of `c`, `quot G c` is the quotient. -/
theorem quot_of_ne {G c : ℂ → ℂ} {z : ℂ} (hz : c z ≠ 0) : quot G c z = G z / c z := by
  simp [quot, hz]

/-- Removable singularities: if `G` and `c` are entire and `G` vanishes at a simple zero `z₀`
of `c` (or `c z₀ ≠ 0`), then `quot G c` is differentiable at `z₀`. -/
theorem differentiableAt_quot {G c : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hc : Differentiable ℂ c) {z₀ : ℂ} (h : c z₀ = 0 → G z₀ = 0 ∧ deriv c z₀ ≠ 0) :
    DifferentiableAt ℂ (quot G c) z₀ := by
  by_cases hz : c z₀ = 0
  · obtain ⟨hG0, hc'⟩ := h hz
    have hdG : DifferentiableAt ℂ (dslope G z₀) z₀ :=
      ((Complex.differentiableOn_dslope univ_mem).2 hG.differentiableOn).differentiableAt
        univ_mem
    have hdc : DifferentiableAt ℂ (dslope c z₀) z₀ :=
      ((Complex.differentiableOn_dslope univ_mem).2 hc.differentiableOn).differentiableAt
        univ_mem
    have hne0 : dslope c z₀ z₀ ≠ 0 := by rwa [dslope_same]
    have hne : ∀ᶠ z in 𝓝 z₀, dslope c z₀ z ≠ 0 := hdc.continuousAt.eventually_ne hne0
    refine (hdG.div hdc hne0).congr_of_eventuallyEq ?_
    filter_upwards [hne] with z hz'
    by_cases hzz : z = z₀
    · subst hzz
      simp [quot, hz, dslope_same]
    · rw [dslope_of_ne _ hzz, slope_def_field, hz, sub_zero] at hz'
      have hcz : c z ≠ 0 := fun h0 ↦ hz' (by rw [h0, zero_div])
      have hsub : z - z₀ ≠ 0 := sub_ne_zero.2 hzz
      rw [quot_of_ne hcz, Pi.div_apply, dslope_of_ne _ hzz, dslope_of_ne _ hzz,
        slope_def_field, slope_def_field, hG0, hz, sub_zero, sub_zero]
      field_simp
  · have hne : ∀ᶠ z in 𝓝 z₀, c z ≠ 0 := (hc z₀).continuousAt.eventually_ne hz
    refine ((hG z₀).div (hc z₀) hz).congr_of_eventuallyEq ?_
    filter_upwards [hne] with z hz'
    rw [quot_of_ne hz', Pi.div_apply]

/-- The truncated partial fraction estimate behind M. Riesz's interpolation formula. Let `f`
and `c` be entire, `c 0 = 1`, `c' 0 = 0`, and let `b i` (`i ∈ s`) be distinct simple zeros of
`c` exhausting its zeros in the closed disc of radius `R`. If
`f / c - ∑ i ∈ s, (f (b i) / c' (b i)) / (z - b i)` is bounded by `C` on the circle `|z| = R`,
then `|f' 0 + ∑ i ∈ s, (f (b i) / c' (b i)) / (b i)²| ≤ C / R` (Cauchy's estimate for the
function in the previous display, whose singularities at the `b i` are removable). -/
theorem norm_deriv_add_sum_le {f c : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hc : Differentiable ℂ c) {ι : Type*} (s : Finset ι) {b : ι → ℂ} (hb : Set.InjOn b s)
    (hcb : ∀ i ∈ s, c (b i) = 0) (hcb' : ∀ i ∈ s, deriv c (b i) ≠ 0) {R C : ℝ} (hR : 0 < R)
    (hzero : ∀ z ∈ closedBall (0 : ℂ) R, c z = 0 → ∃ i ∈ s, b i = z)
    (hc0 : c 0 = 1) (hc0' : deriv c 0 = 0) (hcs : ∀ z ∈ sphere (0 : ℂ) R, c z ≠ 0)
    (hC : ∀ z ∈ sphere (0 : ℂ) R,
      ‖f z / c z - ∑ i ∈ s, f (b i) / deriv c (b i) / (z - b i)‖ ≤ C) :
    ‖deriv f 0 + ∑ i ∈ s, f (b i) / deriv c (b i) / b i ^ 2‖ ≤ C / R := by
  set ρ : ι → ℂ := fun i ↦ f (b i) / deriv c (b i) with hρ
  set G : ℂ → ℂ := fun z ↦ f z - ∑ i ∈ s, ρ i * dslope c (b i) z with hGdef
  have hds : ∀ a : ℂ, Differentiable ℂ (dslope c a) := fun a ↦
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hc.differentiableOn)
  have hGd : Differentiable ℂ G :=
    hf.sub (Differentiable.fun_sum fun i _ ↦ (hds (b i)).const_mul (ρ i))
  -- `G` vanishes at the nodes
  have hGb : ∀ i ∈ s, G (b i) = 0 := by
    intro i hi
    have hsum : ∑ j ∈ s, ρ j * dslope c (b j) (b i) = ρ i * dslope c (b i) (b i) := by
      refine Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun h ↦ absurd hi h)
      have hne : b i ≠ b j := fun h ↦ hji (hb hj hi h.symm)
      rw [dslope_of_ne _ hne, slope_def_field, hcb i hi, hcb j hj, sub_zero, zero_div, mul_zero]
    rw [hGdef]
    simp only
    rw [hsum, dslope_same, hρ]
    simp only
    rw [div_mul_cancel₀ _ (hcb' i hi), sub_self]
  -- the quotient away from the zeros of `c`
  have hQv : ∀ z, c z ≠ 0 → quot G c z = f z / c z - ∑ i ∈ s, ρ i / (z - b i) := by
    intro z hz
    rw [quot_of_ne hz, hGdef]
    simp only
    rw [sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : z ≠ b i := fun h ↦ hz (h ▸ hcb i hi)
    rw [dslope_of_ne _ hne, slope_def_field, hcb i hi, sub_zero]
    field_simp
  have hQd : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (quot G c) z := by
    intro z hz
    refine differentiableAt_quot hGd hc fun h0 ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hzero z hz h0
    exact ⟨hGb i hi, hcb' i hi⟩
  have hQ : DiffContOnCl ℂ (quot G c) (ball (0 : ℂ) R) :=
    DifferentiableOn.diffContOnCl_ball (U := closedBall (0 : ℂ) R)
      (fun z hz ↦ (hQd z hz).differentiableWithinAt) Subset.rfl
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hQ
    (fun z hz ↦ by rw [hQv z (hcs z hz)]; exact hC z hz)
  -- the derivative at the origin
  have hb0 : ∀ i ∈ s, b i ≠ 0 := fun i hi h ↦ by
    have := hcb i hi
    rw [h, hc0] at this
    exact one_ne_zero this
  have hev : quot G c =ᶠ[𝓝 0] fun z ↦ f z / c z - ∑ i ∈ s, ρ i / (z - b i) := by
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), c z ≠ 0 :=
      (hc 0).continuousAt.eventually_ne (by rw [hc0]; exact one_ne_zero)
    filter_upwards [hne] with z hz using hQv z hz
  have hder : HasDerivAt (fun z ↦ f z / c z - ∑ i ∈ s, ρ i / (z - b i))
      (deriv f 0 + ∑ i ∈ s, ρ i / b i ^ 2) 0 := by
    have h1 : HasDerivAt (fun z ↦ f z / c z) (deriv f 0) 0 := by
      have := (hf 0).hasDerivAt.fun_div (hc 0).hasDerivAt (by rw [hc0]; exact one_ne_zero)
      simpa [hc0, hc0'] using this
    have h2 : HasDerivAt (fun z ↦ ∑ i ∈ s, ρ i / (z - b i)) (∑ i ∈ s, -(ρ i / b i ^ 2)) 0 := by
      refine HasDerivAt.fun_sum fun i hi ↦ ?_
      have h3 : HasDerivAt (fun z : ℂ ↦ z - b i) 1 0 := (hasDerivAt_id 0).sub_const (b i)
      have h4 := (hasDerivAt_const (0 : ℂ) (ρ i)).div h3 (by simpa using hb0 i hi)
      convert h4 using 1
      field_simp [hb0 i hi]
      ring
    have h5 := h1.sub h2
    rw [Finset.sum_neg_distrib, sub_neg_eq_add] at h5
    exact h5
  rw [← hder.deriv, ← hev.deriv_eq]
  exact hcauchy

/-! ### The function `cos (π z)` and its zeros -/

/-- The entire function `z ↦ cos (π z)`, whose zeros are the nodes `k + 1/2`, `k ∈ ℤ`. -/
def cosPi (z : ℂ) : ℂ := Complex.cos (Real.pi * z)

/-- The derivative of `cos (π z)` is `-π sin (π z)`. -/
theorem hasDerivAt_cosPi (z : ℂ) :
    HasDerivAt cosPi (-(Real.pi * Complex.sin (Real.pi * z))) z := by
  have h := ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).ccos
  simp only [id_eq, mul_one] at h
  have e : -(Real.pi * Complex.sin (Real.pi * z)) = -Complex.sin (Real.pi * z) * Real.pi := by
    ring
  rw [e]
  exact h

/-- `cos (π z)` is entire. -/
theorem differentiable_cosPi : Differentiable ℂ cosPi := fun z ↦
  (hasDerivAt_cosPi z).differentiableAt

/-- `cos (π · 0) = 1`. -/
theorem cosPi_zero : cosPi 0 = 1 := by simp [cosPi]

/-- The derivative of `cos (π z)` vanishes at the origin. -/
theorem deriv_cosPi_zero : deriv cosPi 0 = 0 := by
  rw [(hasDerivAt_cosPi 0).deriv]
  simp

/-- At a zero of `cos (π z)` the derivative has modulus `π`. -/
theorem norm_deriv_cosPi_of_eq_zero {z : ℂ} (hz : cosPi z = 0) : ‖deriv cosPi z‖ = Real.pi := by
  have h := Complex.sin_sq_add_cos_sq (Real.pi * z)
  rw [cosPi] at hz
  rw [hz, zero_pow two_ne_zero, add_zero] at h
  have h2 : ‖Complex.sin (Real.pi * z)‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_one]
  have h3 : ‖Complex.sin (Real.pi * z)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  rw [(hasDerivAt_cosPi z).deriv, norm_neg, norm_mul, h3, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

/-- The nodes `j + 1/2` and `-(j + 1/2)`, `j ∈ ℕ`: the zeros of `cos (π z)`. -/
def node : ℕ ⊕ ℕ → ℝ := Sum.elim (fun j ↦ (j : ℝ) + 1 / 2) (fun j ↦ -((j : ℝ) + 1 / 2))

/-- The node of index `inl j` is `j + 1/2`. -/
theorem node_inl (j : ℕ) : node (Sum.inl j) = (j : ℝ) + 1 / 2 := rfl

/-- The node of index `inr j` is `-(j + 1/2)`. -/
theorem node_inr (j : ℕ) : node (Sum.inr j) = -((j : ℝ) + 1 / 2) := rfl

/-- `|j + 1/2| = j + 1/2`. -/
theorem abs_node_inl (j : ℕ) : |node (Sum.inl j)| = (j : ℝ) + 1 / 2 := by
  rw [node_inl]
  exact abs_of_pos (by positivity)

/-- `|-(j + 1/2)| = j + 1/2`. -/
theorem abs_node_inr (j : ℕ) : |node (Sum.inr j)| = (j : ℝ) + 1 / 2 := by
  rw [node_inr, abs_neg]
  exact abs_of_pos (by positivity)

/-- The nodes are pairwise distinct. -/
theorem node_injective : Function.Injective node := by
  refine Function.Injective.sumElim (fun a b h ↦ ?_) (fun a b h ↦ ?_) (fun a b h ↦ ?_)
  · simpa using h
  · simpa using h
  · linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

/-- `cos (π z)` vanishes at the nodes. -/
theorem cosPi_node (i : ℕ ⊕ ℕ) : cosPi (node i) = 0 := by
  rw [cosPi, Complex.cos_eq_zero_iff]
  rcases i with j | j
  · refine ⟨(j : ℤ), ?_⟩
    rw [node_inl]
    push_cast
    ring
  · refine ⟨-((j : ℤ) + 1), ?_⟩
    rw [node_inr]
    push_cast
    ring

/-- Every zero of `cos (π z)` in the closed disc of radius `N` is one of the nodes
`±(j + 1/2)` with `j < N`. -/
theorem exists_node_of_cosPi_eq_zero {N : ℕ} {z : ℂ} (hz : ‖z‖ ≤ N) (h : cosPi z = 0) :
    ∃ i ∈ (Finset.range N).disjSum (Finset.range N), (node i : ℂ) = z := by
  rw [cosPi, Complex.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hzk : z = ((k : ℝ) + 1 / 2 : ℝ) := by
    have : (Real.pi : ℂ) * z = Real.pi * ((k : ℂ) + 1 / 2) := by rw [hk]; ring
    rw [mul_left_cancel₀ hpi this]
    push_cast
    ring
  rw [hzk, Complex.norm_real, Real.norm_eq_abs] at hz
  rcases k with j | j
  · refine ⟨Sum.inl j, ?_, ?_⟩
    · rw [Finset.inl_mem_disjSum, Finset.mem_range]
      have h1 : ((j : ℝ) + 1 / 2) ≤ N := by
        have := (le_abs_self _).trans hz
        simpa using this
      have h2 : (j : ℝ) < N := by linarith
      exact_mod_cast h2
    · rw [hzk, node_inl]
      simp
  · refine ⟨Sum.inr j, ?_, ?_⟩
    · rw [Finset.inr_mem_disjSum, Finset.mem_range]
      have h1 : -(((Int.negSucc j : ℤ) : ℝ) + 1 / 2) ≤ N := (neg_le_abs _).trans hz
      rw [Int.cast_negSucc] at h1
      push_cast at h1
      have h2 : (j : ℝ) < N := by linarith
      exact_mod_cast h2
    · rw [hzk, node_inr, Int.cast_negSucc]
      push_cast
      ring

/-- The real and imaginary parts of `cos w`. -/
theorem cos_re_im (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im ∧
    (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
  have h := Complex.cos_eq w
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh] at h
  constructor
  · rw [h]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [h]
    simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- `|cos (Re w)| ≤ |cos w|`. -/
theorem abs_cos_re_le_norm_cos (w : ℂ) : |Real.cos w.re| ≤ ‖Complex.cos w‖ := by
  have h := Complex.abs_re_le_norm (Complex.cos w)
  rw [(cos_re_im w).1, abs_mul, abs_of_pos (Real.cosh_pos _)] at h
  have h1 : (1 : ℝ) ≤ Real.cosh w.im := Real.one_le_cosh _
  nlinarith [abs_nonneg (Real.cos w.re)]

/-- `|sinh (Im w)| ≤ |cos w|`. -/
theorem abs_sinh_im_le_norm_cos (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.cos w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply, (cos_re_im w).1, (cos_re_im w).2]
  have h1 := Real.cosh_sq w.im
  have h2 := Real.sin_sq_add_cos_sq w.re
  nlinarith [sq_nonneg (Real.cos w.re * Real.sinh w.im), sq_nonneg (Real.cos w.re)]

/-- The lower bound for `cos (π z)` on the circles `|z| = N`, `N ≥ 1` an integer, which stay
away from the nodes: `e^{π |Im z|} ≤ (4 + 2 e^{π/2}) |cos (π z)|`. -/
theorem exp_le_mul_norm_cosPi {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ = N) :
    Real.exp (Real.pi * |z.im|) ≤ (4 + 2 * Real.exp (Real.pi / 2)) * ‖cosPi z‖ := by
  have hre : ((Real.pi : ℂ) * z).re = Real.pi * z.re := Complex.re_ofReal_mul _ _
  have him : ((Real.pi : ℂ) * z).im = Real.pi * z.im := Complex.im_ofReal_mul _ _
  have hE : 0 < Real.exp (Real.pi / 2) := Real.exp_pos _
  have hc0 : 0 ≤ ‖cosPi z‖ := norm_nonneg _
  rcases le_or_gt (1 / 2) |z.im| with hy | hy
  · -- far from the real axis: `|cos| ≥ sinh`
    have h1 := abs_sinh_im_le_norm_cos ((Real.pi : ℂ) * z)
    rw [him, Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos, Real.sinh_eq] at h1
    have ht : 1 ≤ Real.pi * |z.im| := by nlinarith [Real.pi_gt_three]
    have h2 : 2 ≤ Real.exp (Real.pi * |z.im|) := by
      have := Real.add_one_le_exp (Real.pi * |z.im|)
      linarith
    have h3 : Real.exp (-(Real.pi * |z.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : Real.exp (Real.pi * |z.im|) ≤ 4 * ‖cosPi z‖ := by
      rw [cosPi]
      linarith
    nlinarith
  · -- near the real axis: `|cos (π z)| ≥ |cos (π Re z)| ≥ 1/2`
    have h1 := abs_cos_re_le_norm_cos ((Real.pi : ℂ) * z)
    rw [hre] at h1
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : z.re ^ 2 + z.im ^ 2 = (N : ℝ) ^ 2 := by
      rw [← hz, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hx : |z.re| ≤ N := hz ▸ Complex.abs_re_le_norm z
    have hx0 : 0 ≤ |z.re| := abs_nonneg _
    have hy2 : z.im ^ 2 < 1 / 4 := by
      have : |z.im| ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
      rw [sq_abs] at this
      linarith
    set t : ℝ := N - |z.re| with ht
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 / 4 := by
      have hprod : t * (N + |z.re|) = z.im ^ 2 := by
        rw [ht]
        have : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
        nlinarith
      nlinarith
    have hcos : |Real.cos (Real.pi * z.re)| = |Real.cos (Real.pi * t)| := by
      have : Real.pi * |z.re| = N * Real.pi - Real.pi * t := by rw [ht]; ring
      rw [← Real.cos_abs (Real.pi * z.re), abs_mul, abs_of_pos Real.pi_pos, this,
        Real.cos_nat_mul_pi_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hlow : 1 / 2 ≤ Real.cos (Real.pi * t) := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * t)
      have h3 : Real.pi * t ≤ 1 := by nlinarith [Real.pi_le_four, Real.pi_pos]
      have h4 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht0
      nlinarith
    have h5 : 1 / 2 ≤ ‖cosPi z‖ := by
      rw [cosPi]
      exact (hlow.trans (le_abs_self _)).trans (hcos ▸ h1)
    have h6 : Real.exp (Real.pi * |z.im|) ≤ Real.exp (Real.pi / 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    nlinarith

/-- `∑_{j ≥ 0} 1 / (2 j + 1)² = π² / 8`. -/
theorem hasSum_one_div_odd_sq :
    HasSum (fun j : ℕ ↦ 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 8) := by
  have hz := hasSum_zeta_two
  have heven : HasSum (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2) (1 / 4 * (Real.pi ^ 2 / 6)) := by
    have e : (fun k : ℕ ↦ 1 / ((2 * k : ℕ) : ℝ) ^ 2) = fun k : ℕ ↦ 1 / 4 * (1 / (k : ℝ) ^ 2) := by
      funext k
      push_cast
      ring
    rw [e]
    exact hz.mul_left _
  have hodd : Summable (fun k : ℕ ↦ 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz.summable.comp_injective (i := fun k : ℕ ↦ 2 * k + 1) fun a b h ↦ by
      simpa using h
  have h := (HasSum.even_add_odd (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) heven hodd.hasSum).unique hz
  convert hodd.hasSum using 1
  linarith

/-- `∑_{j < N} 1 / (j + 1/2)² ≤ π² / 2`. -/
theorem sum_one_div_sq_le (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2) ^ 2 ≤ Real.pi ^ 2 / 2 := by
  have h := sum_le_hasSum (Finset.range N) (fun j _ ↦ by positivity) hasSum_one_div_odd_sq
  have h2 : ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2) ^ 2 =
      4 * ∑ j ∈ Finset.range N, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp
    ring
  rw [h2]
  linarith

/-- `∑_{j < N} 1 / (N - (j + 1/2)) = ∑_{j < N} 1 / (j + 1/2)`. -/
theorem sum_one_div_sub_eq (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / ((N : ℝ) - ((j : ℝ) + 1 / 2)) =
      ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2) := by
  rw [← Finset.sum_range_reflect (fun j ↦ 1 / ((j : ℝ) + 1 / 2)) N]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring_nf

/-- Cesàro: `(1/N) ∑_{j < N} 1 / (j + 1/2) → 0`. -/
theorem tendsto_inv_mul_sum_one_div :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2)) atTop
      (𝓝 0) := by
  refine Filter.Tendsto.cesaro ?_
  have h : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine h.inv_tendsto_atTop.congr fun j ↦ ?_
  rw [Pi.inv_apply]
  exact (one_div _).symm

/-! ### The truncated interpolation formula -/

/-- The truncated form of M. Riesz's interpolation formula
`f' 0 = (1/π) ∑_k (-1)^k f (k + 1/2) / (k + 1/2)²`, as an inequality: for an entire function
with `|f z| ≤ e^{π |Im z|}` and every integer `N ≥ 1`,
`|f' 0| ≤ π + (4 + 2 e^{π/2}) / N + (2/π) (1/N) ∑_{j < N} 1 / (j + 1/2)`. The first term comes
from `(1/π) ∑_k 1 / (k + 1/2)² = π`, the others from Cauchy's estimate on `|z| = N`. -/
theorem norm_deriv_zero_le_add {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgr : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)) {N : ℕ} (hN : 1 ≤ N) :
    ‖deriv f 0‖ ≤ Real.pi + (4 + 2 * Real.exp (Real.pi / 2)) / N +
      2 / Real.pi * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ∀ x : ℝ, ‖f x‖ ≤ 1 := fun x ↦ by simpa using hgr x
  set s := (Finset.range N).disjSum (Finset.range N) with hs
  set C₀ : ℝ := 4 + 2 * Real.exp (Real.pi / 2)
  set T : ℝ := ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2)
  set ρ : ℕ ⊕ ℕ → ℂ := fun i ↦ f (node i) / deriv cosPi (node i) with hρ
  have hρn : ∀ i, ‖ρ i‖ ≤ 1 / Real.pi := by
    intro i
    rw [hρ]
    simp only
    rw [norm_div, norm_deriv_cosPi_of_eq_zero (cosPi_node i)]
    exact div_le_div_of_nonneg_right (h1 _) hpi.le
  have hnode : ∀ i ∈ s, |node i| < N := by
    intro i hi
    rcases i with j | j
    · rw [hs, Finset.inl_mem_disjSum, Finset.mem_range] at hi
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [abs_node_inl]
      linarith
    · rw [hs, Finset.inr_mem_disjSum, Finset.mem_range] at hi
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [abs_node_inr]
      linarith
  -- the quotient `f / cos (π z)` on the circle
  have hsph : ∀ z ∈ sphere (0 : ℂ) N, cosPi z ≠ 0 ∧ ‖f z / cosPi z‖ ≤ C₀ := by
    intro z hz
    have hz' : ‖z‖ = N := by simpa using hz
    have hlow := exp_le_mul_norm_cosPi hN hz'
    have hpos : 0 < ‖cosPi z‖ := by
      by_contra hcon
      have h0 : ‖cosPi z‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
      rw [h0, mul_zero] at hlow
      exact absurd hlow (not_le.2 (Real.exp_pos _))
    refine ⟨norm_pos_iff.1 hpos, ?_⟩
    rw [norm_div, div_le_iff₀ hpos]
    exact (hgr z).trans hlow
  -- the bound on the circle
  have hC : ∀ z ∈ sphere (0 : ℂ) N,
      ‖f z / cosPi z - ∑ i ∈ s, ρ i / (z - node i)‖ ≤ C₀ + 2 / Real.pi * T := by
    intro z hz
    have hz' : ‖z‖ = N := by simpa using hz
    have hterm : ∀ i ∈ s, ‖ρ i / (z - node i)‖ ≤ 1 / Real.pi * (1 / (N - |node i|)) := by
      intro i hi
      have hd : 0 < (N : ℝ) - |node i| := sub_pos.2 (hnode i hi)
      have hle : (N : ℝ) - |node i| ≤ ‖z - node i‖ := by
        have := norm_sub_norm_le z (node i : ℂ)
        rwa [hz', Complex.norm_real, Real.norm_eq_abs] at this
      rw [norm_div, div_eq_mul_one_div]
      exact mul_le_mul (hρn i) (one_div_le_one_div_of_le hd hle) (by positivity)
        (by positivity)
    calc ‖f z / cosPi z - ∑ i ∈ s, ρ i / (z - node i)‖
        ≤ ‖f z / cosPi z‖ + ‖∑ i ∈ s, ρ i / (z - node i)‖ := norm_sub_le _ _
      _ ≤ C₀ + ∑ i ∈ s, 1 / Real.pi * (1 / (N - |node i|)) :=
        add_le_add (hsph z hz).2 ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
      _ = C₀ + 2 / Real.pi * T := by
        rw [hs, Finset.sum_disjSum]
        simp only [abs_node_inl, abs_node_inr]
        rw [← Finset.mul_sum, sum_one_div_sub_eq]
        ring
  have hcore := norm_deriv_add_sum_le hf differentiable_cosPi s (b := fun i ↦ (node i : ℂ))
    (fun i _ j _ h ↦ node_injective (Complex.ofReal_injective h)) (fun i _ ↦ cosPi_node i)
    (fun i _ h ↦ by
      have h2 := norm_deriv_cosPi_of_eq_zero (cosPi_node i)
      rw [h, norm_zero] at h2
      exact hpi.ne h2)
    hN0 (fun z hz h ↦ exists_node_of_cosPi_eq_zero (by simpa using hz) h) cosPi_zero
    deriv_cosPi_zero (fun z hz ↦ (hsph z hz).1) hC
  -- the interpolation sum
  have hsum : ‖∑ i ∈ s, ρ i / (node i : ℂ) ^ 2‖ ≤ Real.pi := by
    calc ‖∑ i ∈ s, ρ i / (node i : ℂ) ^ 2‖
        ≤ ∑ i ∈ s, 1 / Real.pi * (1 / |node i| ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (hρn i) (by positivity)
      _ = 2 / Real.pi * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2) ^ 2 := by
          rw [hs, Finset.sum_disjSum]
          simp only [abs_node_inl, abs_node_inr]
          rw [← Finset.mul_sum]
          ring
      _ ≤ 2 / Real.pi * (Real.pi ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (sum_one_div_sq_le N) (by positivity)
      _ = Real.pi := by
          field_simp
  calc ‖deriv f 0‖
      = ‖(deriv f 0 + ∑ i ∈ s, ρ i / (node i : ℂ) ^ 2) - ∑ i ∈ s, ρ i / (node i : ℂ) ^ 2‖ := by
        rw [add_sub_cancel_right]
    _ ≤ (C₀ + 2 / Real.pi * T) / N + Real.pi := (norm_sub_le _ _).trans (add_le_add hcore hsum)
    _ = Real.pi + C₀ / N + 2 / Real.pi * ((N : ℝ)⁻¹ * T) := by
        field_simp
        ring

/-- Bernstein's inequality at the origin, normalized: an entire function with
`|f z| ≤ e^{π |Im z|}` satisfies `|f' 0| ≤ π`. -/
theorem norm_deriv_zero_le_pi {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hgr : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)) : ‖deriv f 0‖ ≤ Real.pi := by
  have hlim : Tendsto (fun N : ℕ ↦ Real.pi + (4 + 2 * Real.exp (Real.pi / 2)) / N +
      2 / Real.pi * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1 / 2))) atTop
      (𝓝 Real.pi) := by
    have h1 := tendsto_const_div_atTop_nhds_zero_nat (4 + 2 * Real.exp (Real.pi / 2))
    have h2 := tendsto_inv_mul_sum_one_div.const_mul (2 / Real.pi)
    have h3 := ((tendsto_const_nhds (x := Real.pi)).add h1).add h2
    simpa using h3
  exact ge_of_tendsto hlim
    (eventually_atTop.2 ⟨1, fun N hN ↦ norm_deriv_zero_le_add hf hgr hN⟩)

end LiteratureBernsteinAux

open LiteratureBernsteinAux in
/-- **Bernstein's inequality** (the external input `BernsteinInput` holds): an entire function
`f` of exponential type at most `π` with `|f| ≤ M` on `ℝ` satisfies `|f'| ≤ π M` on `ℝ`.
Reduction to `norm_deriv_zero_le_pi` by the translation `z ↦ z + x`, the normalization by
`M + ε` and the Phragmén–Lindelöf bound `upperGrowth`. -/
theorem bernsteinInput_holds : BernsteinInput := by
  intro f hf M hM x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have key : ∀ ε > 0, ‖deriv f x‖ ≤ Real.pi * (M + ε) := by
    intro ε hε
    have hM' : 0 < M + ε := by linarith
    set g : ℂ → ℂ := fun z ↦ ((M + ε : ℝ) : ℂ)⁻¹ * f (z + x) with hg
    have hgt : HasExpTypeLE g Real.pi := (hf.comp_add (x : ℂ)).const_mul _
    have hg1 : ∀ t : ℝ, ‖g t‖ ≤ 1 := by
      intro t
      rw [hg]
      simp only
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le,
        ← Complex.ofReal_add, inv_mul_le_iff₀ hM', mul_one]
      exact (hM (t + x)).trans (by linarith)
    have hgd : HasDerivAt g (((M + ε : ℝ) : ℂ)⁻¹ * deriv f x) 0 := by
      have h := ((hf.1 ((0 : ℂ) + x)).hasDerivAt.comp_add_const (0 : ℂ) (x : ℂ)).const_mul
        (((M + ε : ℝ) : ℂ)⁻¹)
      rwa [zero_add] at h
    have h := norm_deriv_zero_le_pi hgt.1 (upperGrowth g hgt hg1)
    rw [hgd.deriv, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM'.le,
      inv_mul_le_iff₀ hM'] at h
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (ε / Real.pi) (div_pos hε Real.pi_pos)
  rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero] at h
  exact h

end PWExtremals
