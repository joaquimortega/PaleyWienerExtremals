/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.HardyPoissonAux

/-!
# The Poisson representation of functions in `H²(ℍ)`

Proof of the external input `HardyPoissonInput` (Garnett, *Bounded Analytic Functions*,
Ch. II; used for the Poisson formula (5.4) of §5.2 in `Monotonicity`): a function `F` in the
Hardy space `H²` of the upper half-plane is the Poisson integral of any almost-everywhere
vertical boundary function `f`,
`F(z) = (Im z/π) ∫ f(t)/|z - t|² dt`.

The proof has two steps.

* **Slices.** For `s > 0`, `w ↦ F(w + is)` is holomorphic on `{Im w > -s}` and bounded on
  `{Im w ≥ 0}` by the point bound `norm_sq_le_of_slice_bound`, so it is the Poisson integral
  of the slice `F(· + is)` (`LiteratureHardyAux.eq_poisson_of_bounded`):
  `F(z + is) = (Im z/π) ∫ F(t + is)/|z - t|² dt` (`LiteratureHardyAux.slice_poisson`).
* **Limit.** Along `s_n = 1/(n + 1)`, the slices converge to `f` almost everywhere and are
  bounded in `L²`; by Fatou `f ∈ L²`. For the bounded integrable weight `κ = |z - ·|⁻²`, the
  truncation `a ≤ min(a, M) + a²/M` and dominated convergence give
  `∫ F(t + is_n) κ(t) dt → ∫ f κ` (`LiteratureHardyAux.tendsto_integral_mul_of_ae_tendsto`),
  while `F(z + is_n) → F(z)`.

## Provenance

The statement is the case `p = 2` of
`TauCeti.MemUpperHalfPlaneHardy.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice` of Tau
Ceti (https://github.com/TauCetiProject/TauCeti, `HEAD` commit
`ba0390d8fd9facf55f1932147519a0b3d99fe411` of 10 December 2026, file
`TauCeti/Analysis/Complex/UpperHalfPlane/Hardy/Boundary/Basic.lean`; Copyright (c) 2026 The Tau
Ceti contributors, Apache 2.0). That proof extracts a weak limit of the slices in the reflexive
space `L^p` and identifies it with `f` through Fatou's nontangential theorem; the Hardy space,
Poisson integral and nontangential limit modules it uses are not present at the Tau Ceti
`v4.36.0` tag used here. Only the measurability argument of
`TauCeti.MemUpperHalfPlaneHardy.aestronglyMeasurable_of_ae_tendsto_slice` and the Fatou bound of
`TauCeti.MemUpperHalfPlaneHardy.eLpNorm_le_of_ae_tendsto_slice` are followed here; the limit is
taken by a truncation argument instead.

## Main results

* `hardyPoissonInput_holds`: `HardyPoissonInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology
open scoped ENNReal

namespace LiteratureHardyAux

/-- The truncation inequality `a ≤ min a M + a²/M` in `ℝ≥0∞`, for `0 < M < ∞`. -/
theorem le_min_add_sq_div {a M : ℝ≥0∞} (hM : M ≠ 0) (hMt : M ≠ ⊤) :
    a ≤ min a M + a ^ 2 / M := by
  rcases le_total a M with h | h
  · rw [min_eq_left h]
    exact le_self_add
  · rw [min_eq_right h]
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (a / M) := by
        gcongr
        exact (ENNReal.le_div_iff_mul_le (Or.inl hM) (Or.inl hMt)).2 (by simpa using h)
      _ ≤ M + a ^ 2 / M := by
        rw [pow_two, mul_div_assoc]
        exact le_add_self

/-- `(a + b)² ≤ 2 (a² + b²)` in `ℝ≥0∞`. -/
theorem add_sq_le_two_mul (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simpa only [ENNReal.rpow_two] using h

/-- A function `u` with `∫ |u|² < ∞` times a bounded integrable weight `κ ≥ 0` is integrable:
`|u| κ ≤ K |u|² + κ`. -/
theorem integrable_mul_of_lintegral_sq {u : ℝ → ℂ} {κ : ℝ → ℝ} {B K : ℝ}
    (hu : AEStronglyMeasurable u) (huB : ∫⁻ t, ‖u t‖ₑ ^ 2 ≤ ENNReal.ofReal B)
    (hκ : Integrable κ) (hκ0 : ∀ t, 0 ≤ κ t) (hκK : ∀ t, κ t ≤ K) :
    Integrable (fun t ↦ u t * (κ t : ℂ)) := by
  refine ⟨hu.mul (continuous_ofReal.comp_aestronglyMeasurable hκ.aestronglyMeasurable), ?_⟩
  have hpt : ∀ t, ‖u t * (κ t : ℂ)‖ₑ ≤ ENNReal.ofReal K * ‖u t‖ₑ ^ 2 + ENNReal.ofReal (κ t) := by
    intro t
    have hk : ‖(κ t : ℂ)‖ₑ = ENNReal.ofReal (κ t) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hκ0 t)]
    have hx : ‖u t‖ₑ ≤ ‖u t‖ₑ ^ 2 + 1 := by
      rcases le_total ‖u t‖ₑ 1 with h | h
      · exact h.trans le_add_self
      · calc ‖u t‖ₑ = ‖u t‖ₑ * 1 := (mul_one _).symm
          _ ≤ ‖u t‖ₑ * ‖u t‖ₑ := by gcongr
          _ ≤ ‖u t‖ₑ ^ 2 + 1 := by rw [pow_two]; exact le_self_add
    rw [eNorm_mul, hk]
    calc ‖u t‖ₑ * ENNReal.ofReal (κ t) ≤ (‖u t‖ₑ ^ 2 + 1) * ENNReal.ofReal (κ t) := by gcongr
      _ = ‖u t‖ₑ ^ 2 * ENNReal.ofReal (κ t) + ENNReal.ofReal (κ t) := by rw [add_mul, one_mul]
      _ ≤ ‖u t‖ₑ ^ 2 * ENNReal.ofReal K + ENNReal.ofReal (κ t) := by
        gcongr
        exact hκK t
      _ = ENNReal.ofReal K * ‖u t‖ₑ ^ 2 + ENNReal.ofReal (κ t) := by rw [mul_comm]
  change ∫⁻ t, ‖u t * (κ t : ℂ)‖ₑ < ⊤
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_left' (hu.eNorm.pow_const 2 |>.const_mul _),
    lintegral_const_mul'' _ (hu.eNorm.pow_const 2),
    ← ofReal_integral_eq_lintegral_ofReal hκ (ae_of_all _ hκ0)]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (huB.trans_lt ENNReal.ofReal_lt_top), ENNReal.ofReal_lt_top⟩

/-- **Fatou's lemma for squares.** An almost-everywhere limit of functions with
`∫ |g n|² ≤ B` satisfies `∫ |f|² ≤ B`. -/
theorem lintegral_eNorm_sq_le_of_ae_tendsto {g : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {B : ℝ≥0∞}
    (hg : ∀ n, AEStronglyMeasurable (g n))
    (hlim : ∀ᵐ t, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)))
    (hgB : ∀ n, ∫⁻ t, ‖g n t‖ₑ ^ 2 ≤ B) : ∫⁻ t, ‖f t‖ₑ ^ 2 ≤ B := by
  calc ∫⁻ t, ‖f t‖ₑ ^ 2 = ∫⁻ t, liminf (fun n ↦ ‖g n t‖ₑ ^ 2) atTop := by
        refine lintegral_congr_ae (hlim.mono fun t ht ↦ ?_)
        exact (((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp ht)).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ t, ‖g n t‖ₑ ^ 2) atTop :=
        lintegral_liminf_le' fun n ↦ (hg n).eNorm.pow_const 2
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hgB)

/-- **Weighted convergence of an `L²`-bounded, almost everywhere convergent sequence.** If
`g n → f` almost everywhere, `∫ |g n|² ≤ B` and `∫ |f|² ≤ B`, and `κ ≥ 0` is integrable and
bounded by `K`, then `∫ g n κ → ∫ f κ`. Proof: `|g n - f| κ ≤ min(|g n - f|, M) κ +
K |g n - f|²/M`; the first term tends to `0` by dominated convergence, the second is at most
`4KB/M`. -/
theorem tendsto_integral_mul_of_ae_tendsto {g : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {κ : ℝ → ℝ} {B K : ℝ}
    (hg : ∀ n, AEStronglyMeasurable (g n)) (hf : AEStronglyMeasurable f)
    (hlim : ∀ᵐ t, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)))
    (hgB : ∀ n, ∫⁻ t, ‖g n t‖ₑ ^ 2 ≤ ENNReal.ofReal B)
    (hfB : ∫⁻ t, ‖f t‖ₑ ^ 2 ≤ ENNReal.ofReal B)
    (hκ : Integrable κ) (hκ0 : ∀ t, 0 ≤ κ t) (hκK : ∀ t, κ t ≤ K) :
    Tendsto (fun n ↦ ∫ t, g n t * (κ t : ℂ)) atTop (𝓝 (∫ t, f t * (κ t : ℂ))) := by
  have ha : ∀ n, AEMeasurable (fun t ↦ ‖g n t - f t‖ₑ) := fun n ↦ ((hg n).sub hf).eNorm
  have hκm : AEMeasurable (fun t ↦ ENNReal.ofReal (κ t)) :=
    hκ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hκfin : ∫⁻ t, ENNReal.ofReal (κ t) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hκ (ae_of_all _ hκ0)]
    exact ENNReal.ofReal_ne_top
  have hmin : ∀ (M : ℝ≥0∞) (n : ℕ),
      AEMeasurable (fun t ↦ min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t)) := fun M n ↦
    ((ha n).min aemeasurable_const).mul hκm
  -- The differences are bounded in `L²`.
  set W : ℝ≥0∞ := 2 * (ENNReal.ofReal B + ENNReal.ofReal B) with hW_def
  have hW : W ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
  have ha2 : ∀ n, ∫⁻ t, ‖g n t - f t‖ₑ ^ 2 ≤ W := by
    intro n
    have hm2 : AEMeasurable (fun t ↦ ‖g n t‖ₑ ^ 2 + ‖f t‖ₑ ^ 2) :=
      ((hg n).eNorm.pow_const 2).add (hf.eNorm.pow_const 2)
    calc ∫⁻ t, ‖g n t - f t‖ₑ ^ 2 ≤ ∫⁻ t, 2 * (‖g n t‖ₑ ^ 2 + ‖f t‖ₑ ^ 2) := by
          refine lintegral_mono fun t ↦ ?_
          calc ‖g n t - f t‖ₑ ^ 2 ≤ (‖g n t‖ₑ + ‖f t‖ₑ) ^ 2 := by
                gcongr
                exact eNorm_sub_le
            _ ≤ _ := add_sq_le_two_mul _ _
      _ = 2 * ((∫⁻ t, ‖g n t‖ₑ ^ 2) + ∫⁻ t, ‖f t‖ₑ ^ 2) := by
          rw [lintegral_const_mul'' _ hm2, lintegral_add_left' ((hg n).eNorm.pow_const 2)]
      _ ≤ W := by
          rw [hW_def]
          exact mul_le_mul_of_nonneg_left (add_le_add (hgB n) hfB) zero_le
  -- Dominated convergence for the truncations.
  have hY : ∀ M : ℝ≥0∞, M ≠ ⊤ → Tendsto
      (fun n ↦ ∫⁻ t, min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t)) atTop (𝓝 0) := by
    intro M hM
    have h := tendsto_lintegral_of_dominated_convergence' (f := fun _ ↦ 0)
      (F := fun n t ↦ min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t))
      (fun t ↦ M * ENNReal.ofReal (κ t)) (hmin M)
      (fun n ↦ ae_of_all _ fun t ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le)
      (by
        rw [lintegral_const_mul'' _ hκm]
        exact ENNReal.mul_ne_top hM hκfin)
      (hlim.mono fun t ht ↦ by
        have h1 : Tendsto (fun n ↦ g n t - f t) atTop (𝓝 0) := by
          simpa using ht.sub_const (f t)
        have h2 : Tendsto (fun n ↦ ‖g n t - f t‖ₑ) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (continuous_eNorm.tendsto _).comp h1
        have h3 := ENNReal.Tendsto.mul_const (h2.min (tendsto_const_nhds (x := M)))
          (b := ENNReal.ofReal (κ t)) (Or.inr ENNReal.ofReal_ne_top)
        simpa using h3)
    simpa using h
  -- The main estimate.
  have hXle : ∀ M : ℝ≥0∞, M ≠ 0 → M ≠ ⊤ → ∀ n,
      ∫⁻ t, ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t) ≤
        (∫⁻ t, min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t)) + ENNReal.ofReal K / M * W := by
    intro M hM0 hMt n
    calc ∫⁻ t, ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t)
        ≤ ∫⁻ t, (min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t) +
          ENNReal.ofReal K / M * ‖g n t - f t‖ₑ ^ 2) := by
          refine lintegral_mono fun t ↦ ?_
          have h1 := le_min_add_sq_div (a := ‖g n t - f t‖ₑ) hM0 hMt
          calc ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t) ≤
                (min ‖g n t - f t‖ₑ M + ‖g n t - f t‖ₑ ^ 2 / M) * ENNReal.ofReal (κ t) := by
                gcongr
            _ = min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t) +
                ‖g n t - f t‖ₑ ^ 2 / M * ENNReal.ofReal (κ t) := add_mul _ _ _
            _ ≤ min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t) +
                ‖g n t - f t‖ₑ ^ 2 / M * ENNReal.ofReal K := by
                gcongr
                exact hκK t
            _ = _ := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                ring
      _ = (∫⁻ t, min ‖g n t - f t‖ₑ M * ENNReal.ofReal (κ t)) +
          ENNReal.ofReal K / M * ∫⁻ t, ‖g n t - f t‖ₑ ^ 2 := by
          rw [lintegral_add_left' (hmin M n), lintegral_const_mul'' _ ((ha n).pow_const 2)]
      _ ≤ _ := by
          gcongr
          exact ha2 n
  -- Hence the weighted `L¹` distance tends to `0`.
  have hX : Tendsto (fun n ↦ ∫⁻ t, ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t)) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hT : Tendsto (fun N : ℕ ↦ ENNReal.ofReal K / N * W) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul
        ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal K))
        (Or.inr hW) (b := W)
      simpa [div_eq_mul_inv] using h
    obtain ⟨N, hN, hN1⟩ := ((hT.eventually (gt_mem_nhds hε2)).and (eventually_ge_atTop 1)).exists
    have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hY N (ENNReal.natCast_ne_top N)) (ε / 2) hε2]
      with n hn
    calc ∫⁻ t, ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t) ≤ _ :=
          hXle N hN0 (ENNReal.natCast_ne_top N) n
      _ ≤ ε / 2 + ε / 2 := add_le_add hn hN.le
      _ = ε := ENNReal.add_halves ε
  -- Conclusion.
  have hXr : Tendsto (fun n ↦ (∫⁻ t, ‖g n t - f t‖ₑ * ENNReal.ofReal (κ t)).toReal) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hX
  have hgi := fun n ↦ integrable_mul_of_lintegral_sq (hg n) (hgB n) hκ hκ0 hκK
  have hfi := integrable_mul_of_lintegral_sq hf hfB hκ hκ0 hκK
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hXr)
  rw [← integral_sub (hgi n) hfi]
  refine (norm_integral_le_lintegral_norm _).trans_eq ?_
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [ofReal_norm, ← sub_mul, eNorm_mul, ← ofReal_norm (κ t : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (hκ0 t)]

/-- **Poisson representation of the slices.** If `F` is holomorphic on `ℍ` with
`∫ |F(x + iy)|² dx ≤ C` for all `y > 0`, then for `s > 0` and `z ∈ ℍ`,
`F(z + is) = (Im z/π) ∫ F(t + is)/|z - t|² dt`. -/
theorem slice_poisson {F : ℂ → ℂ} {C : ℝ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hC : ∀ y : ℝ, 0 < y → Integrable (fun x : ℝ ↦ ‖F (x + y * I)‖ ^ 2) ∧
      ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 ≤ C)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.im) :
    F (z + s * I) =
      ((z.im / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, F (t + s * I) / ((‖z - t‖ ^ 2 : ℝ) : ℂ) := by
  have hd : DifferentiableOn ℂ (fun w ↦ F (w + s * I)) {w : ℂ | -s < w.im} := by
    refine hF.comp (differentiableOn_id.add_const _) fun w hw ↦ ?_
    have h1 : -s < w.im := hw
    change 0 < (w + s * I).im
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  have hb : ∀ w : ℂ, 0 ≤ w.im →
      ‖F (w + s * I)‖ ≤ Real.sqrt (2 * C / (Real.pi * (s / 2))) := by
    intro w hw
    refine Real.le_sqrt_of_sq_le (norm_sq_le_of_slice_bound hF hC (half_pos hs) ?_)
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  exact (eq_poisson_of_bounded hs hd hb hz).2

end LiteratureHardyAux

open LiteratureHardyAux in
/-- **`HardyPoissonInput` holds**: a function in `H²(ℍ)` is the Poisson integral of any
almost-everywhere vertical boundary function. -/
theorem hardyPoissonInput_holds : HardyPoissonInput := by
  intro F f hF hlim z hz
  obtain ⟨hFd, C, hC⟩ := hF
  have hz' : 0 < z.im := hz
  -- The heights `s n = 1/(n + 1)` and the slices.
  have hs : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  have hs0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hgc : ∀ n : ℕ, Continuous (fun t : ℝ ↦ F (t + ((n : ℝ) + 1)⁻¹ * I)) := fun n ↦
    hFd.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
      change 0 < ((t : ℂ) + (((n : ℝ) + 1)⁻¹ : ℝ) * I).im
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact hs n
  have hglim : ∀ᵐ t : ℝ,
      Tendsto (fun n : ℕ ↦ F (t + ((n : ℝ) + 1)⁻¹ * I)) atTop (𝓝 (f t)) :=
    hlim.mono fun t ht ↦ ht.comp hs0
  have hgB : ∀ n : ℕ, ∫⁻ t : ℝ, ‖F (t + ((n : ℝ) + 1)⁻¹ * I)‖ₑ ^ 2 ≤ ENNReal.ofReal C :=
    fun n ↦ by
      rw [lintegral_eNorm_sq_eq (hC _ (hs n)).1]
      exact ENNReal.ofReal_le_ofReal (hC _ (hs n)).2
  have hfm : AEStronglyMeasurable f :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hgc n).aestronglyMeasurable) hglim
  have hfB : ∫⁻ t, ‖f t‖ₑ ^ 2 ≤ ENNReal.ofReal C :=
    lintegral_eNorm_sq_le_of_ae_tendsto (fun n ↦ (hgc n).aestronglyMeasurable) hglim hgB
  -- The Poisson kernel `κ = |z - ·|⁻²`.
  have hκeq : ∀ t : ℝ, (‖z - t‖ ^ 2)⁻¹ = ((t - z.re) ^ 2 + z.im ^ 2)⁻¹ := fun t ↦ by
    rw [norm_sub_ofReal_sq]
  have hκ : Integrable (fun t : ℝ ↦ (‖z - t‖ ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq z.re hz').congr (ae_of_all _ fun t ↦ (hκeq t).symm)
  have hκK : ∀ t : ℝ, (‖z - t‖ ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ := fun t ↦ by
    rw [hκeq]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  have hdiv : ∀ (u : ℝ → ℂ) (t : ℝ),
      u t / ((‖z - t‖ ^ 2 : ℝ) : ℂ) = u t * (((‖z - t‖ ^ 2)⁻¹ : ℝ) : ℂ) := fun u t ↦ by
    rw [ofReal_inv, div_eq_mul_inv]
  have hconv := tendsto_integral_mul_of_ae_tendsto (fun n ↦ (hgc n).aestronglyMeasurable) hfm
    hglim hgB hfB hκ (fun t ↦ by positivity) hκK
  -- Both sides of the slice formula converge.
  have hshift : Tendsto (fun n : ℕ ↦ z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 z) := by
    have h := (((continuous_ofReal.tendsto 0).comp (hs0.mono_right nhdsWithin_le_nhds)).mul_const
      I).const_add z
    simpa [Function.comp_def] using h
  have hFlim : Tendsto (fun n : ℕ ↦ F (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)) atTop (𝓝 (F z)) :=
    (hFd.continuousOn.continuousAt (isOpen_upperHalfPlane.mem_nhds hz)).tendsto.comp hshift
  have hRlim : Tendsto (fun n : ℕ ↦ F (z + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I)) atTop
      (𝓝 (((z.im / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, f t * (((‖z - t‖ ^ 2)⁻¹ : ℝ) : ℂ))) := by
    refine (hconv.const_mul _).congr fun n ↦ ?_
    rw [slice_poisson hFd hC (hs n) hz']
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t ↦
      (hdiv (fun t : ℝ ↦ F (t + (((n : ℝ) + 1)⁻¹ : ℝ) * I)) t).symm)
  rw [tendsto_nhds_unique hFlim hRlim]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ (hdiv f t).symm)

end PWExtremals
