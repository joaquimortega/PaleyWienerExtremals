/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.ZeroExpansionAux

/-!
# The lack of symmetry of `Σ_p` (Section 9, case `2/p ∉ ℤ`)

Auxiliary results for `PhaseNotAnalyticStatement` ("by lack of symmetry, `ϱ_p` is not analytic
in any domain `|z| > R`", §9):

* `ZeroExpansionAux.laplace_kernelData`: the kernel `B` of a Laplace representation, its power
  series `P` at `0` (odd coefficients zero, even coefficients times `(2j)!` real) and the
  exponential bound used by Watson's lemma;
* `ZeroExpansionAux.coeff_eq_of_laplace_eq_tsum`: if the Laplace integral equals a convergent
  series `∑ ℓ_k x^{-k-1}` on a ray, then `ℓ_k = B^{(k)}(0)` (Watson's lemma and truncated
  uniqueness);
* the Laurent tail `∑ ℓ_k z^{-k-1}`: holomorphy on `|z| > R`, its bound, and the vanishing of its
  real part on the imaginary axis when the odd coefficients vanish and the even ones are real
  (`ZeroExpansionAux.re_laurentTail_I_mul`);
* `ZeroExpansionAux.periodicDomain_symm_of_frequently`: if `Υ` maps points of the line
  `Re z = x₀` accumulating in `ℍ` into the line `Im w = π/2`, then `Σ_p = Υ(ℍ)` is invariant
  under the reflection `w ↦ conj w + iπ`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace ZeroExpansionAux

/-! ### The kernel data of a Laplace representation -/

/-- The kernel data of a Laplace representation `ϱ(z) = z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ`:
the canonical power series `P` of `B` at `0` (coefficients `B^{(k)}(0)/k!`), whose odd
coefficients vanish (`B` is even) and whose even coefficients times `(2j)!` are real (`ϱ` is real
on `(a, ∞)`, `LaplaceRepresentation.phaseRealOnRay`), and the bound `‖B ξ‖ ≤ C e^{bξ}` on
`[0, ∞)` with `b ≥ 1` (the hypotheses of `watson`) and `b > a`. -/
theorem laplace_kernelData {p a : ℝ} {ρ : ℂ → ℂ} (hL : LaplaceRepresentation p a ρ) :
    ∃ (B : ℂ → ℂ) (P : FormalMultilinearSeries ℂ ℂ ℂ) (b C : ℝ),
      DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi} ∧ HasFPowerSeriesAt B P 0 ∧
      (∀ ξ, B (-ξ) = B ξ) ∧ Continuous (fun ξ : ℝ ↦ B ξ) ∧ 1 ≤ b ∧ a < b ∧
      (∀ ξ : ℝ, 0 ≤ ξ → ‖B ξ‖ ≤ C * Real.exp (b * ξ)) ∧
      (∀ z : ℂ, a < z.re →
        ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ) ∧
      (∀ k, P.coeff (2 * k + 1) = 0) ∧
      (∀ j, (P.coeff (2 * j) * ((2 * j).factorial : ℂ)).im = 0) := by
  have hreal := hL.phaseRealOnRay
  obtain ⟨B, hBd, heven, -, hbound, hρ⟩ := hL
  have hstrip : {ξ : ℂ | |ξ.im| < 2 * Real.pi} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds
      (by simp [Real.pi_pos])
  set P := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n B 0 / n.factorial)
    with hPdef
  have hP : HasFPowerSeriesAt B P 0 := (hBd.analyticAt hstrip).hasFPowerSeriesAt
  have hcont : Continuous fun ξ : ℝ ↦ B ξ :=
    hBd.continuousOn.comp_continuous continuous_ofReal fun ξ ↦ by simp [Real.pi_pos]
  obtain ⟨C, hC⟩ := hbound 1 one_pos 1 one_pos (by linarith [Real.pi_gt_three])
  set bb := |a| + 1
  have hbb1 : 1 ≤ bb := by linarith [abs_nonneg a]
  have hC' : ∀ ξ : ℝ, 0 ≤ ξ → ‖B ξ‖ ≤ max C 0 * Real.exp (bb * ξ) := by
    intro ξ hξ
    have h1 := hC ξ (by simp)
    simp only [ofReal_re, abs_of_nonneg hξ] at h1
    calc ‖B ξ‖ ≤ C * Real.exp ((a + 1) * ξ) := h1
      _ ≤ max C 0 * Real.exp ((a + 1) * ξ) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * Real.exp (bb * ξ) := by
        gcongr
        linarith [le_abs_self a]
  -- the odd coefficients vanish
  have hodd : ∀ k, P.coeff (2 * k + 1) = 0 := by
    intro k
    rw [hPdef, FormalMultilinearSeries.coeff_ofScalars]
    have h := iteratedDeriv_comp_neg (2 * k + 1) B 0
    rw [show (fun x ↦ B (-x)) = B from funext heven, neg_zero,
      (odd_two_mul_add_one k).neg_one_pow, smul_eq_mul, neg_one_mul] at h
    have h0 : iteratedDeriv (2 * k + 1) B 0 = 0 := by linear_combination h / 2
    rw [h0, zero_div]
  -- the Laplace integral is real on `(a, ∞)`
  have himL : ∀ x : ℝ, a < x →
      (∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ).im = 0 := by
    intro x hx
    have h1 := hreal x hx
    rw [hρ x (by simpa using hx)] at h1
    have hp' : ((1 : ℂ) / (p : ℂ)).im = 0 := by
      rw [show (1 : ℂ) / (p : ℂ) = ((1 / p : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    simpa [hp'] using h1
  -- the even coefficients times `(2j)!` are real
  have him : ∀ j, (P.coeff (2 * j) * ((2 * j).factorial : ℂ)).im = 0 := by
    intro j
    obtain ⟨D, hD⟩ := watson hP heven hcont hbb1 hC' (j + 1)
    have hw : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have hw0 : ∀ᶠ n : ℕ in atTop, ((n : ℝ))⁻¹ ≠ 0 :=
      (eventually_ne_atTop 0).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.2 hn)
    have h1 : (fun n : ℕ ↦ ∑ i ∈ Finset.range (j + 1),
        (P.coeff (2 * i) * ((2 * i).factorial : ℂ)).im * ((n : ℝ)⁻¹) ^ (2 * i + 1)) =O[atTop]
          (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * (j + 1) + 1)) := by
      refine IsBigO.of_bound D ?_
      filter_upwards [eventually_ge_atTop ⌈max (2 * bb) (a + 1)⌉₊] with n hn
      have hn' : max (2 * bb) (a + 1) ≤ n := Nat.ceil_le.1 hn
      have hx1 : 2 * bb ≤ n := le_trans (le_max_left _ _) hn'
      have hx2 : a < n := by linarith [le_max_right (2 * bb) (a + 1)]
      have hn0 : (0 : ℝ) < n := by linarith
      have h3 : ∑ i ∈ Finset.range (j + 1),
          (P.coeff (2 * i) * ((2 * i).factorial : ℂ)).im * ((n : ℝ)⁻¹) ^ (2 * i + 1) =
          -((∫ ξ in Ioi (0 : ℝ), Complex.exp (-((n : ℝ) : ℂ) * ξ) * B ξ) -
            ∑ i ∈ Finset.range (j + 1), P.coeff (2 * i) * ((2 * i).factorial : ℂ) *
              (((n : ℝ) : ℂ)⁻¹) ^ (2 * i + 1)).im := by
        rw [Complex.sub_im, himL n hx2, Complex.im_sum, zero_sub, neg_neg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (((n : ℝ) : ℂ)⁻¹) ^ (2 * i + 1) = ((((n : ℝ))⁻¹ ^ (2 * i + 1) : ℝ) : ℂ) by
          push_cast; rfl, Complex.im_mul_ofReal]
      rw [h3, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact (Complex.abs_im_le_norm _).trans (hD n hx1)
    exact coeff_eq_zero_of_isBigO hw hw0 h1 j (by omega)
  exact ⟨B, P, bb, max C 0, hBd, hP, heven, hcont, hbb1, by linarith [le_abs_self a], hC', hρ,
    hodd, him⟩

/-! ### Identification of the coefficients of a convergent expansion -/

/-- A sum over `k < 2K` whose odd terms vanish is the sum of its even terms. -/
theorem sum_range_two_mul_of_odd_eq_zero {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (hg : ∀ j, g (2 * j + 1) = 0) (K : ℕ) :
    ∑ k ∈ Finset.range (2 * K), g k = ∑ j ∈ Finset.range K, g (2 * j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, hg, add_zero, Finset.sum_range_succ]

/-- The terms of the Laurent tail: `‖ℓ z^{-k-1}‖ ≤ ‖ℓ‖ R^{-k-1}` for `‖z‖ ≥ R > 0`. -/
theorem norm_laurent_term_le {R : ℝ} (hR : 0 < R) (ℓ : ℂ) (k : ℕ) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖ℓ * z⁻¹ ^ (k + 1)‖ ≤ ‖ℓ‖ * R⁻¹ ^ (k + 1) := by
  rw [norm_mul, norm_pow, norm_inv]
  gcongr

/-- Tail bound for a series `∑ ℓ_k x^{-k-1}` with `S = ∑ ‖ℓ_k‖ R^{-k-1} < ∞`: for real
`x ≥ R > 0`, `‖∑_{k ≥ M} ℓ_k x^{-k-1}‖ ≤ S R^{M+1} x^{-M-1}`. -/
theorem norm_tsum_sub_sum_le {R : ℝ} (hR : 0 < R) {ℓ : ℕ → ℂ}
    (hsum : Summable fun k ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) (M : ℕ) {x : ℝ} (hx : R ≤ x) :
    ‖(∑' k, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)) - ∑ k ∈ Finset.range M, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)‖ ≤
      (∑' k, ‖ℓ k‖ * R⁻¹ ^ (k + 1)) * R ^ (M + 1) * x⁻¹ ^ (M + 1) := by
  have hx0 : 0 < x := hR.trans_le hx
  have hnx : R ≤ ‖(x : ℂ)‖ := by rwa [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hfs : Summable fun k ↦ ℓ k * (x : ℂ)⁻¹ ^ (k + 1) :=
    hsum.of_norm_bounded fun k ↦ norm_laurent_term_le hR _ k hnx
  have hq0 : 0 ≤ R * x⁻¹ := by positivity
  have hq1 : R * x⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hx0]; exact hx
  have hgs : Summable fun k ↦ ‖ℓ (k + M)‖ * R⁻¹ ^ (k + M + 1) :=
    (summable_nat_add_iff M).2 hsum
  have htail : ∑' k, ‖ℓ (k + M)‖ * R⁻¹ ^ (k + M + 1) ≤ ∑' k, ‖ℓ k‖ * R⁻¹ ^ (k + 1) := by
    rw [← hsum.sum_add_tsum_nat_add M]
    have : 0 ≤ ∑ k ∈ Finset.range M, ‖ℓ k‖ * R⁻¹ ^ (k + 1) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    linarith
  rw [show (∑' k, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)) -
      ∑ k ∈ Finset.range M, ℓ k * (x : ℂ)⁻¹ ^ (k + 1) =
      ∑' k, ℓ (k + M) * (x : ℂ)⁻¹ ^ (k + M + 1) by
    rw [← hfs.sum_add_tsum_nat_add M]; ring]
  have hbd : ∀ k, ‖ℓ (k + M) * (x : ℂ)⁻¹ ^ (k + M + 1)‖ ≤
      ‖ℓ (k + M)‖ * R⁻¹ ^ (k + M + 1) * (R * x⁻¹) ^ (M + 1) := by
    intro k
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le, mul_assoc]
    gcongr
    calc x⁻¹ ^ (k + M + 1) = R⁻¹ ^ (k + M + 1) * (R * x⁻¹) ^ (k + M + 1) := by
          rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
      _ ≤ R⁻¹ ^ (k + M + 1) * (R * x⁻¹) ^ (M + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega)) (by positivity)
  refine (tsum_of_norm_bounded (hgs.mul_right ((R * x⁻¹) ^ (M + 1))).hasSum hbd).trans ?_
  rw [tsum_mul_right, mul_pow, ← mul_assoc]
  gcongr

/-- Truncated uniqueness of complex expansions in powers of `x⁻¹`: if
`‖∑_{i<M} e_i x^{-i-1}‖ ≤ D x^{-M-1}` for all large real `x`, then `e_i = 0` for `i < M`. -/
theorem coeff_eq_zero_of_norm_le {e : ℕ → ℂ} {M : ℕ} {D c : ℝ}
    (h : ∀ x : ℝ, c < x →
      ‖∑ i ∈ Finset.range M, e i * (x : ℂ)⁻¹ ^ (i + 1)‖ ≤ D * x⁻¹ ^ (M + 1)) :
    ∀ i < M, e i = 0 := by
  have hw : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hw0 : ∀ᶠ n : ℕ in atTop, ((n : ℝ))⁻¹ ≠ 0 :=
    (eventually_ne_atTop 0).mono fun n hn ↦ inv_ne_zero (Nat.cast_ne_zero.2 hn)
  have key : ∀ L : ℂ →ₗ[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) → ∀ i < M, L (e i) = 0 := by
    intro L hL
    set d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else L (e (k - 1)) with hd
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.range (M + 1), d k * ((n : ℝ)⁻¹) ^ k) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (M + 1)) := by
      refine IsBigO.of_bound D ?_
      filter_upwards [eventually_gt_atTop ⌈c⌉₊] with n hn
      have hcn : c < n := (Nat.le_ceil c).trans_lt (by exact_mod_cast hn)
      have hs : ∑ k ∈ Finset.range (M + 1), d k * ((n : ℝ)⁻¹) ^ k =
          L (∑ i ∈ Finset.range M, e i * ((n : ℝ) : ℂ)⁻¹ ^ (i + 1)) := by
        rw [Finset.sum_range_succ', map_sum]
        simp only [hd, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero,
          mul_one, add_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show e i * ((n : ℝ) : ℂ)⁻¹ ^ (i + 1) = ((n : ℝ)⁻¹ ^ (i + 1)) • e i by
          rw [Complex.real_smul]; push_cast; ring, map_smul, smul_eq_mul, mul_comm]
      rw [hs, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact (hL _).trans (h n hcn)
    intro i hi
    have := coeff_eq_zero_of_isBigO_pow hw hw0 hO (i + 1) (by omega)
    simpa [hd] using this
  intro i hi
  apply Complex.ext
  · simpa using key Complex.reLm (fun z ↦ Complex.abs_re_le_norm z) i hi
  · simpa using key Complex.imLm (fun z ↦ Complex.abs_im_le_norm z) i hi

/-- If the Laplace integral of an even kernel `B` (with the hypotheses of `watson`) equals a
convergent series `∑ ℓ_k x^{-k-1}` on a ray `x > c`, then `ℓ_k = P.coeff k · k!`, the
derivative `B^{(k)}(0)`: compare Watson's expansion with the truncations of the series. -/
theorem coeff_eq_of_laplace_eq_tsum {B : ℂ → ℂ} {P : FormalMultilinearSeries ℂ ℂ ℂ}
    (hP : HasFPowerSeriesAt B P 0) (heven : ∀ ξ, B (-ξ) = B ξ)
    (hcont : Continuous fun ξ : ℝ ↦ B ξ) {b C : ℝ} (hb : 1 ≤ b)
    (hC : ∀ ξ : ℝ, 0 ≤ ξ → ‖B ξ‖ ≤ C * Real.exp (b * ξ)) (hodd : ∀ k, P.coeff (2 * k + 1) = 0)
    {R : ℝ} (hR : 0 < R) {ℓ : ℕ → ℂ} (hsum : Summable fun k ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) {c : ℝ}
    (heq : ∀ x : ℝ, c < x → (∫ ξ in Ioi (0 : ℝ), Complex.exp (-(x : ℂ) * ξ) * B ξ) =
      ∑' k, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)) :
    ∀ k, ℓ k = P.coeff k * (k.factorial : ℂ) := by
  intro k
  obtain ⟨D, hD⟩ := watson hP heven hcont hb hC (k + 1)
  set S := ∑' k, ‖ℓ k‖ * R⁻¹ ^ (k + 1)
  have h := coeff_eq_zero_of_norm_le (e := fun i ↦ ℓ i - P.coeff i * (i.factorial : ℂ))
    (M := 2 * (k + 1)) (D := D + S * R ^ (2 * (k + 1) + 1)) (c := max c (max (2 * b) R)) ?_ k
    (by omega)
  · exact sub_eq_zero.1 h
  intro x hx
  have hx1 : c < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : 2 * b ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx.le
  have hx3 : R ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx.le
  have hw := hD x hx2
  have ht := norm_tsum_sub_sum_le hR hsum (2 * (k + 1)) hx3
  have hpoly : ∑ j ∈ Finset.range (k + 1),
      P.coeff (2 * j) * ((2 * j).factorial : ℂ) * ((x : ℂ)⁻¹) ^ (2 * j + 1) =
      ∑ i ∈ Finset.range (2 * (k + 1)), P.coeff i * (i.factorial : ℂ) * (x : ℂ)⁻¹ ^ (i + 1) :=
    (sum_range_two_mul_of_odd_eq_zero (fun i ↦ P.coeff i * (i.factorial : ℂ) *
      (x : ℂ)⁻¹ ^ (i + 1)) (fun j ↦ by simp [hodd j]) (k + 1)).symm
  rw [heq x hx1, hpoly] at hw
  calc ‖∑ i ∈ Finset.range (2 * (k + 1)),
        (ℓ i - P.coeff i * (i.factorial : ℂ)) * (x : ℂ)⁻¹ ^ (i + 1)‖
      = ‖((∑' k, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)) - ∑ i ∈ Finset.range (2 * (k + 1)),
          P.coeff i * (i.factorial : ℂ) * (x : ℂ)⁻¹ ^ (i + 1)) -
        ((∑' k, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)) -
          ∑ i ∈ Finset.range (2 * (k + 1)), ℓ i * (x : ℂ)⁻¹ ^ (i + 1))‖ := by
        congr 1
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
    _ ≤ D * x⁻¹ ^ (2 * (k + 1) + 1) + S * R ^ (2 * (k + 1) + 1) * x⁻¹ ^ (2 * (k + 1) + 1) :=
        (norm_sub_le _ _).trans (add_le_add hw ht)
    _ = (D + S * R ^ (2 * (k + 1) + 1)) * x⁻¹ ^ (2 * (k + 1) + 1) := by ring

/-! ### The Laurent tail `∑ ℓ_k z^{-k-1}` -/

/-- The Laurent tail `∑ ℓ_k z^{-k-1}` is holomorphic on `|z| > R` when
`∑ ‖ℓ_k‖ R^{-k-1} < ∞` (uniform convergence). -/
theorem differentiableOn_laurentTail {R : ℝ} (hR : 0 < R) {ℓ : ℕ → ℂ}
    (hsum : Summable fun k ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) :
    DifferentiableOn ℂ (fun z ↦ ∑' k, ℓ k * z⁻¹ ^ (k + 1)) {z : ℂ | R < ‖z‖} := by
  refine differentiableOn_tsum_of_summable_norm hsum (fun k z hz ↦ ?_)
    (isOpen_lt continuous_const continuous_norm)
    (fun k z hz ↦ norm_laurent_term_le hR _ k (le_of_lt hz))
  have hz' : R < ‖z‖ := hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz'
    linarith
  exact (((differentiableAt_inv hz0).pow (k + 1)).const_mul (ℓ k)).differentiableWithinAt

/-- The bound `‖∑ ℓ_k z^{-k-1}‖ ≤ ∑ ‖ℓ_k‖ R^{-k-1}` for `‖z‖ ≥ R > 0`. -/
theorem norm_laurentTail_le {R : ℝ} (hR : 0 < R) {ℓ : ℕ → ℂ}
    (hsum : Summable fun k ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) {z : ℂ} (hz : R ≤ ‖z‖) :
    ‖∑' k, ℓ k * z⁻¹ ^ (k + 1)‖ ≤ ∑' k, ‖ℓ k‖ * R⁻¹ ^ (k + 1) :=
  tsum_of_norm_bounded hsum.hasSum fun k ↦ norm_laurent_term_le hR _ k hz

/-- `(iy)^{-2j-1}` is purely imaginary: `(iy)^{-2j-1} = (-1)^{j+1} y^{-2j-1} i`. -/
theorem inv_I_mul_pow_odd (y : ℝ) (j : ℕ) :
    ((y : ℂ) * I)⁻¹ ^ (2 * j + 1) = ((-(-1) ^ j * y⁻¹ ^ (2 * j + 1) : ℝ) : ℂ) * I := by
  rw [mul_inv, Complex.inv_I, mul_pow, pow_succ (-I), pow_mul, neg_sq, I_sq]
  push_cast
  ring

/-- The real part of the Laurent tail vanishes on the imaginary axis `z = iy`, `y ≥ R`, when the
odd coefficients vanish and the even ones are real: each term `ℓ_{2j} (iy)^{-2j-1}` is purely
imaginary. -/
theorem re_laurentTail_I_mul {R : ℝ} (hR : 0 < R) {ℓ : ℕ → ℂ}
    (hsum : Summable fun k ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) (hodd : ∀ j, ℓ (2 * j + 1) = 0)
    (hreal : ∀ j, (ℓ (2 * j)).im = 0) {y : ℝ} (hy : R ≤ y) :
    (∑' k, ℓ k * ((y : ℂ) * I)⁻¹ ^ (k + 1)).re = 0 := by
  have hny : R ≤ ‖(y : ℂ) * I‖ := by
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hR.le.trans hy)]
  rw [Complex.re_tsum (hsum.of_norm_bounded fun k ↦ norm_laurent_term_le hR _ k hny)]
  convert tsum_zero with k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hℓ : ℓ (2 * j) = ((ℓ (2 * j)).re : ℂ) := Complex.ext (by simp) (by simp [hreal j])
    rw [hℓ, inv_I_mul_pow_odd, ← mul_assoc, ← ofReal_mul, re_ofReal_mul, I_re, mul_zero]
  · simp [hodd j]

/-! ### The symmetry of `Σ_p` -/

/-- The symmetry step of the "lack of symmetry" argument (§9): if `Υ` is holomorphic on `ℍ`,
`Υ(ℍ) = Σ_p`, and `Υ` maps points `z` of the line `Re z = x₀` accumulating at `z₀ ∈ ℍ` into the
line `Im w = π/2`, then `h(z) = conj Υ(2x₀ - conj z) + iπ - Υ(z)` vanishes on `ℍ` (identity
theorem), so `Σ_p` is invariant under the reflection `w ↦ conj w + iπ`. -/
theorem periodicDomain_symm_of_frequently {p x₀ : ℝ} {Υ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Υ upperHalfPlane) (himg : Υ '' upperHalfPlane = periodicDomain p)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlane)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, z.re = x₀ ∧ (Υ z).im = Real.pi / 2) :
    ∀ w ∈ periodicDomain p, starRingEnd ℂ w + (Real.pi : ℂ) * I ∈ periodicDomain p := by
  set σ : ℂ → ℂ := fun z ↦ 2 * (x₀ : ℂ) - starRingEnd ℂ z
  have hσim : ∀ z, (σ z).im = z.im := by intro z; simp [σ]
  have hσσ : ∀ z, σ (σ z) = z := by
    intro z; simp only [σ, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    ring
  have hσH : ∀ z ∈ upperHalfPlane, σ z ∈ upperHalfPlane := fun z hz ↦ by
    simpa [upperHalfPlane, hσim] using hz
  set h : ℂ → ℂ := fun z ↦ starRingEnd ℂ (Υ (σ z)) + (Real.pi : ℂ) * I - Υ z
  have hh : AnalyticOnNhd ℂ h upperHalfPlane := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_upperHalfPlane
    have hG : DifferentiableAt ℂ (fun w ↦ Υ (2 * (x₀ : ℂ) - w)) (starRingEnd ℂ z) :=
      DifferentiableAt.comp (g := Υ) (f := fun w ↦ 2 * (x₀ : ℂ) - w) (starRingEnd ℂ z)
        (hd.differentiableAt (isOpen_upperHalfPlane.mem_nhds (hσH z hz))) (by fun_prop)
    have h1 := hG.conj_conj
    rw [Complex.conj_conj] at h1
    exact ((h1.add_const _).sub
      (hd.differentiableAt (isOpen_upperHalfPlane.mem_nhds hz))).differentiableWithinAt
  have hzero : EqOn h 0 upperHalfPlane := by
    refine hh.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      convex_upperHalfPlane.isPreconnected hz₀ (hfreq.mono fun z hz ↦ ?_)
    have hσz : σ z = z := by
      apply Complex.ext <;> simp [σ, hz.1]
      ring
    simp only [h, hσz, Pi.zero_apply]
    apply Complex.ext
    · simp
    · simp [hz.2]
      ring
  intro w hw
  rw [← himg] at hw ⊢
  obtain ⟨z, hz, rfl⟩ := hw
  refine ⟨σ z, hσH z hz, ?_⟩
  have h0 := hzero (hσH z hz)
  simp only [h, hσσ, Pi.zero_apply] at h0
  linear_combination -h0

end ZeroExpansionAux

end PWExtremals
