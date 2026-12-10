/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.ReproducingGauss
public import PWExtremals.Literature.PlancherelPolya

/-!
# The reproducing formula of Paley–Wiener theory

Proof of the external input `ReproducingInput` (`LocalMaximal`, used in Lemma 2.2, tex line 297):
there is a Schwartz function `η` with `f = η ∗ f` and `f' = η' ∗ f` on `ℝ` for every `f ∈ PW^p`,
`p > 0`.

The kernel is `η = 𝓕⁻¹ ψ` (`LiteratureReproducingAux.kernel`), where `ψ` is a smooth bump equal
to `1` on `[-2, 2]` (in Mathlib's normalisation `𝓕 f(w) = ∫ f(t) e^{-2πitw} dt`, a function of
exponential type `π` has spectrum in `[-1/2, 1/2]`; the wider plateau lets us use the crude
growth bound `|f(z)| ≤ C e^{(π + 1)|z|}` only).

Let `g` be entire, bounded on `ℝ`, with `|g(x + iy)| ≤ C e^{(π + 1)(|x| + |y|)}`, and put
`G_γ(t) = g(t) e^{-γt²}`, `γ > 0`. Then

* `∫ η(-t) G_γ(t) dt = ∫ ψ(w) 𝓕G_γ(w) dw` (self-adjointness of the Fourier transform, since
  `η(-t) = 𝓕ψ(t)`),
* `g(0) = G_γ(0) = ∫ 𝓕G_γ(w) dw` (Fourier inversion; `𝓕G_γ` is integrable by the Gaussian bound
  of `ReproducingGauss`),
* `|∫ (1 - ψ(w)) 𝓕G_γ(w) dw| ≤ 2 |C| √(2π) e^{-2π/γ}` (the Gaussian bound on `|w| ≥ 2`).

Letting `γ → 0` (dominated convergence, `g` bounded and `η` integrable) gives
`∫ η(-t) g(t) dt = g(0)`; applied to `g(z) = f(z + x)` this is `f = η ∗ f`. The formula for `f'`
follows by differentiation under the integral sign.

The boundedness of `f ∈ PW^p` on `ℝ` is the Plancherel–Pólya theorem (`PlancherelPolyaInput`),
proved in `PWExtremals.Literature.PlancherelPolya` (`plancherelPolyaInput_holds`). It cannot be
avoided: the Bochner integral `∫ η(x - t) f(t) dt` has to converge.

## Main results

* `LiteratureReproducingAux.eq_integral_kernel_mul`,
  `LiteratureReproducingAux.deriv_eq_integral_deriv_kernel_mul`: the reproducing formulas for an
  entire function of exponential type bounded on `ℝ`.
* `reproducingInput_of_plancherelPolya`: `PlancherelPolyaInput → ReproducingInput`.
* `reproducingInput_holds`: `ReproducingInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteratureReproducingAux

open MeasureTheory Complex Set Filter Topology SchwartzMap
open scoped FourierTransform Real

/-- The bump function on `ℝ` equal to `1` on `[-2, 2]` and supported in `[-3, 3]`. -/
def cutoffBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

/-- The cut-off `ψ`, equal to `1` on `[-2, 2]` and supported in `[-3, 3]`, as a Schwartz
function. -/
def cutoff : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x : ℝ ↦ ((cutoffBump x : ℝ) : ℂ))
    (cutoffBump.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero)
    (ofRealCLM.contDiff.comp cutoffBump.contDiff)

/-- The values of the cut-off are those of the bump function. -/
theorem cutoff_apply (w : ℝ) : cutoff w = ((cutoffBump w : ℝ) : ℂ) := rfl

/-- The cut-off equals `1` on `[-2, 2]`. -/
theorem cutoff_eq_one {w : ℝ} (hw : |w| ≤ 2) : cutoff w = 1 := by
  rw [cutoff_apply, cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump] using hw), ofReal_one]

/-- `|1 - ψ| ≤ 1`, since `0 ≤ ψ ≤ 1`. -/
theorem norm_one_sub_cutoff_le (w : ℝ) : ‖1 - cutoff w‖ ≤ 1 := by
  rw [cutoff_apply, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [cutoffBump.nonneg (x := w), cutoffBump.le_one (x := w)]

/-- The reproducing kernel `η = 𝓕⁻¹ ψ`. -/
def kernel : 𝓢(ℝ, ℂ) := 𝓕⁻ cutoff

/-- `η(-t) = 𝓕ψ(t)`. -/
theorem kernel_neg (t : ℝ) : kernel (-t) = 𝓕 (⇑cutoff) t := by
  rw [kernel, fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]

/-- Self-adjointness of the `L¹` Fourier transform on `ℝ`. -/
theorem integral_fourier_smul {φ ψ : ℝ → ℂ} (hφ : Integrable φ) (hψ : Integrable ψ) :
    ∫ ξ, (𝓕 φ ξ) • ψ ξ = ∫ x, φ x • 𝓕 ψ x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := 𝐞) (μ := volume) (ν := volume)
    (L := innerₗ ℝ) (f := φ) (g := ψ) Real.continuous_fourierChar
    continuous_inner hφ hψ
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  rw [hflip] at this
  exact this

variable {g : ℂ → ℂ} {C M γ : ℝ}

/-- `t ↦ g(t) e^{-γt²}` is integrable when `g` is entire and bounded on `ℝ`. -/
theorem integrable_mul_gauss (hd : Differentiable ℂ g) (hM : ∀ t : ℝ, ‖g t‖ ≤ M) (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq hγ).const_mul M) ?_
    (Eventually.of_forall fun t ↦ ?_)
  · exact ((hd.continuous.comp continuous_ofReal).mul (by fun_prop)).aestronglyMeasurable
  · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM t) (Real.exp_pos _).le

/-- The Gaussian bound for the Fourier transform of `g e^{-γt²}` at frequencies
`2π|w| ≥ π + 1`. -/
theorem norm_fourier_mul_gauss_le (hd : Differentiable ℂ g)
    (hC : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|))
    (hγ : 0 < γ) {w : ℝ} (hw : π + 1 ≤ 2 * π * |w|) :
    ‖𝓕 (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) w‖ ≤
      2 * |C| * Real.sqrt (π / γ) * Real.exp ((π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2) := by
  rw [fourier_mul_gauss_eq]
  have hξ : |2 * π * w| = 2 * π * |w| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have h := norm_integral_gauss_mul_le hd (a := π + 1) (b := π + 1) (by positivity) hC hγ
    (ξ := 2 * π * w) (by rw [hξ]; exact hw)
  refine h.trans (le_of_eq ?_)
  rw [hξ]
  congr 2
  rw [← sq_abs w]
  field_simp
  ring

/-- The Fourier transform of `g e^{-γt²}` is integrable. -/
theorem integrable_fourier_mul_gauss (hd : Differentiable ℂ g) (hM : ∀ t : ℝ, ‖g t‖ ≤ M)
    (hC : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|))
    (hγ : 0 < γ) :
    Integrable (𝓕 (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ))) := by
  set G : ℝ → ℂ := fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)
  have hGi : Integrable G := integrable_mul_gauss hd hM hγ
  have hcont : Continuous (𝓕 G) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hGi
  set K : ℝ := max (∫ t, ‖G t‖) (2 * |C| * Real.sqrt (π / γ))
  refine Integrable.mono' ((integrable_exp_abs_sub_sq (a := (π + 1) * π / γ)
    (γ := π ^ 2 / γ) (by positivity)).const_mul K) hcont.aestronglyMeasurable
    (Eventually.of_forall fun w ↦ ?_)
  rcases le_or_gt (π + 1) (2 * π * |w|) with hw | hw
  · refine (norm_fourier_mul_gauss_le hd hC hγ hw).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have h1 : ‖𝓕 G w‖ ≤ ∫ t, ‖G t‖ :=
      VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    have h2 : (0 : ℝ) ≤ (π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2 := by
      have : (π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2 = π * |w| / γ * (π + 1 - π * |w|) := by
        rw [← sq_abs w]; field_simp
      rw [this]
      have : 0 ≤ π + 1 - π * |w| := by nlinarith [abs_nonneg w, Real.pi_pos]
      positivity
    have h3 : 0 ≤ K := (integral_nonneg fun t ↦ norm_nonneg _).trans (le_max_left _ _)
    calc ‖𝓕 G w‖ ≤ K := h1.trans (le_max_left _ _)
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * Real.exp ((π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp h2) h3

/-- Fourier inversion at `0` for `G = g e^{-γt²}`, split with the cut-off: `g(0)` is the
integral of `G` against the kernel plus a remainder supported on `|w| ≥ 2`. -/
theorem eq_integral_kernel_add (hd : Differentiable ℂ g) (hM : ∀ t : ℝ, ‖g t‖ ≤ M)
    (hC : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|))
    (hγ : 0 < γ) :
    g 0 = (∫ t : ℝ, kernel (-t) * (g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ))) +
      ∫ w : ℝ, (1 - cutoff w) * 𝓕 (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) w := by
  set G : ℝ → ℂ := fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ) with hG
  have hGi : Integrable G := integrable_mul_gauss hd hM hγ
  have hFi : Integrable (𝓕 G) := integrable_fourier_mul_gauss hd hM hC hγ
  have hGc : Continuous G := (hd.continuous.comp continuous_ofReal).mul (by fun_prop)
  have hinv : 𝓕⁻ (𝓕 G) 0 = G 0 := hGi.fourierInv_fourier_eq hFi hGc.continuousAt
  have hG0 : G 0 = g 0 := by simp [hG]
  have h1 : 𝓕⁻ (𝓕 G) 0 = ∫ w, 𝓕 G w := by
    rw [Real.fourierInv_eq]
    simp
  have h2 : ∫ t : ℝ, kernel (-t) * G t = ∫ w, cutoff w * 𝓕 G w := by
    simp_rw [kernel_neg]
    exact integral_fourier_smul cutoff.integrable hGi
  have hcF : Integrable (fun w ↦ cutoff w * 𝓕 G w) :=
    hFi.bdd_mul (c := 1) cutoff.continuous.aestronglyMeasurable (Eventually.of_forall fun w ↦ by
      rw [cutoff_apply, norm_real, Real.norm_eq_abs, abs_of_nonneg cutoffBump.nonneg]
      exact cutoffBump.le_one)
  have hcF' : Integrable (fun w ↦ (1 - cutoff w) * 𝓕 G w) :=
    (hFi.sub hcF).congr (Eventually.of_forall fun w ↦ by simp only [Pi.sub_apply]; ring)
  rw [h2, ← integral_add hcF hcF', ← hG0, ← hinv, h1]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  ring

/-- The remainder in `eq_integral_kernel_add` is exponentially small as `γ → 0`. -/
theorem norm_integral_one_sub_cutoff_le (hd : Differentiable ℂ g)
    (hC : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|))
    (hγ : 0 < γ) :
    ‖∫ w : ℝ, (1 - cutoff w) * 𝓕 (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) w‖ ≤
      2 * |C| * Real.sqrt (2 * π) * Real.exp (-(2 * π / γ)) := by
  set G : ℝ → ℂ := fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)
  set K : ℝ := 2 * |C| * Real.sqrt (π / γ) * Real.exp (-(2 * π / γ)) with hK
  have hpt : ∀ w : ℝ, ‖(1 - cutoff w) * 𝓕 G w‖ ≤ K * Real.exp (-(π / (2 * γ)) * w ^ 2) := by
    intro w
    rcases le_or_gt |w| 2 with hw | hw
    · rw [cutoff_eq_one hw, sub_self, zero_mul, norm_zero]
      positivity
    · have hw' : π + 1 ≤ 2 * π * |w| := by nlinarith [Real.pi_gt_three]
      have h1 := norm_fourier_mul_gauss_le hd hC hγ hw'
      have hexp : (π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2 ≤
          -(2 * π / γ) + -(π / (2 * γ)) * w ^ 2 := by
        have h3 : 0 ≤ π * |w| * (π * |w| - (π + 1)) - (2 * π + π * |w| ^ 2 / 2) := by
          nlinarith [Real.pi_gt_three, mul_pos Real.pi_pos (sub_pos.2 hw),
            mul_pos (sub_pos.2 hw) (sub_pos.2 hw),
            mul_pos (mul_pos Real.pi_pos (sub_pos.2 hw)) (sub_pos.2 hw),
            mul_pos (mul_pos Real.pi_pos Real.pi_pos) (sub_pos.2 hw),
            mul_pos (mul_pos Real.pi_pos Real.pi_pos) (mul_pos (sub_pos.2 hw) (sub_pos.2 hw))]
        have h4 : -(2 * π / γ) + -(π / (2 * γ)) * w ^ 2 -
            ((π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2) =
            (π * |w| * (π * |w| - (π + 1)) - (2 * π + π * |w| ^ 2 / 2)) / γ := by
          rw [← sq_abs w]
          field_simp
          ring
        have h5 := div_nonneg h3 hγ.le
        linarith
      calc ‖(1 - cutoff w) * 𝓕 G w‖ ≤ 1 * ‖𝓕 G w‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_one_sub_cutoff_le w) (norm_nonneg _)
        _ = ‖𝓕 G w‖ := one_mul _
        _ ≤ 2 * |C| * Real.sqrt (π / γ) *
            Real.exp ((π + 1) * π / γ * |w| - π ^ 2 / γ * w ^ 2) := h1
        _ ≤ 2 * |C| * Real.sqrt (π / γ) *
            Real.exp (-(2 * π / γ) + -(π / (2 * γ)) * w ^ 2) := by
            gcongr
        _ = K * Real.exp (-(π / (2 * γ)) * w ^ 2) := by
            rw [Real.exp_add, hK]
            ring
  have hpos : (0 : ℝ) < π / (2 * γ) := by positivity
  calc ‖∫ w : ℝ, (1 - cutoff w) * 𝓕 G w‖ ≤ ∫ w : ℝ, ‖(1 - cutoff w) * 𝓕 G w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, K * Real.exp (-(π / (2 * γ)) * w ^ 2) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w ↦ norm_nonneg _)
          ((integrable_exp_neg_mul_sq hpos).const_mul K) (Eventually.of_forall hpt)
    _ = K * Real.sqrt (π / (π / (2 * γ))) := by
        rw [integral_const_mul, integral_gaussian]
    _ = 2 * |C| * Real.sqrt (2 * π) * Real.exp (-(2 * π / γ)) := by
        have h6 : Real.sqrt (π / γ) * Real.sqrt (π / (π / (2 * γ))) = Real.sqrt (2 * π) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          field_simp
        rw [hK, ← h6]
        ring

/-- **The reproducing formula at the origin.** If `g` is entire, bounded on `ℝ` and
`|g(x + iy)| ≤ C e^{(π + 1)(|x| + |y|)}`, then `∫ η(-t) g(t) dt = g(0)`. -/
theorem integral_kernel_neg_mul (hd : Differentiable ℂ g) (hM : ∀ t : ℝ, ‖g t‖ ≤ M)
    (hC : ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|)) :
    ∫ t : ℝ, kernel (-t) * g t = g 0 := by
  have hgc : Continuous fun t : ℝ ↦ g t := hd.continuous.comp continuous_ofReal
  have hkc : Continuous fun t : ℝ ↦ kernel (-t) := kernel.continuous.comp continuous_neg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hlim1 : Tendsto (fun γ : ℝ ↦ ∫ t : ℝ, kernel (-t) *
      (g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (∫ t : ℝ, kernel (-t) * g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖kernel (-t)‖ * M)
      (Eventually.of_forall fun γ ↦ ?_) ?_ ?_ (Eventually.of_forall fun t ↦ ?_)
    · exact (hkc.mul (hgc.mul (by fun_prop))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      refine Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖g t‖ * Real.exp (-γ * t ^ 2) ≤ M * 1 :=
            mul_le_mul (hM t) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t]))
              (Real.exp_pos _).le hM0
        _ = M := mul_one M
    · exact (kernel.integrable.comp_neg).norm.mul_const M
    · have h : Tendsto (fun γ : ℝ ↦ kernel (-t) * (g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)))
          (𝓝 0) (𝓝 (kernel (-t) * (g t * ((Real.exp (-0 * t ^ 2) : ℝ) : ℂ)))) := by
        have : Continuous fun γ : ℝ ↦
            kernel (-t) * (g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) := by fun_prop
        exact this.tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun γ : ℝ ↦ ∫ w : ℝ, (1 - cutoff w) *
      𝓕 (fun t : ℝ ↦ g t * ((Real.exp (-γ * t ^ 2) : ℝ) : ℂ)) w) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun γ : ℝ ↦ 2 * |C| * Real.sqrt (2 * π) * Real.exp (-(2 * π / γ)))
        (𝓝[>] 0) (𝓝 (2 * |C| * Real.sqrt (2 * π) * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_neg_atTop_atBot.comp ?_
      exact ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop Real.two_pi_pos).congr
        fun γ ↦ (div_eq_mul_inv _ _).symm
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun γ ↦ norm_nonneg _) ?_ hb
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact norm_integral_one_sub_cutoff_le hd hC hγ
  have hsum := hlim1.add hlim2
  rw [add_zero] at hsum
  have hconst : Tendsto (fun _ : ℝ ↦ g 0) (𝓝[>] 0) (𝓝 (∫ t : ℝ, kernel (-t) * g t)) := by
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact (eq_integral_kernel_add hd hM hC hγ).symm
  exact tendsto_nhds_unique hconst tendsto_const_nhds

variable {f : ℂ → ℂ}

/-- **The reproducing formula.** If `f` is entire with `|f(z)| ≤ C e^{(π + 1)|z|}` and bounded on
`ℝ`, then `f(x) = ∫ η(x - t) f(t) dt` for every real `x`. -/
theorem eq_integral_kernel_mul (hd : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((π + 1) * ‖z‖)) (hM : ∀ t : ℝ, ‖f t‖ ≤ M) (x : ℝ) :
    f x = ∫ t : ℝ, kernel (x - t) * f t := by
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    simpa using h
  have key := integral_kernel_neg_mul (g := fun z ↦ f (z + x))
    (C := C * Real.exp ((π + 1) * |x|)) (M := M) (hd.comp (differentiable_id.add_const _))
    (fun t ↦ by simpa using hM (t + x)) (fun z ↦ ?_)
  · simp only [zero_add] at key
    rw [← key, ← integral_add_right_eq_self (fun t : ℝ ↦ kernel (x - t) * f t) x]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [sub_add_cancel_right, ofReal_add]
  · have h1 : ‖z + x‖ ≤ |z.re| + |z.im| + |x| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs]
      linarith [norm_le_abs_re_add_abs_im z]
    calc ‖f (z + x)‖ ≤ C * Real.exp ((π + 1) * ‖z + x‖) := hC _
      _ ≤ C * Real.exp ((π + 1) * (|z.re| + |z.im| + |x|)) := by
          gcongr
      _ = C * Real.exp ((π + 1) * |x|) * Real.exp ((π + 1) * |z.re| + (π + 1) * |z.im|) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf

/-- A quadratic decay bound for the derivative of the reproducing kernel. -/
theorem exists_deriv_kernel_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, (1 + |s|) ^ 2 * ‖deriv (⇑kernel) s‖ ≤ D := by
  refine ⟨2 ^ 2 * ((Finset.Iic ((2, 0) : ℕ × ℕ)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)
    (derivCLM ℝ ℂ kernel), by positivity, fun s ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
    le_rfl le_rfl (derivCLM ℝ ℂ kernel) s
  rwa [norm_iteratedFDeriv_zero, derivCLM_apply, Real.norm_eq_abs] at h

/-- **The reproducing formula for the derivative**, `f'(x) = ∫ η'(x - t) f(t) dt`, by
differentiation under the integral sign. -/
theorem deriv_eq_integral_deriv_kernel_mul (hd : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((π + 1) * ‖z‖)) (hM : ∀ t : ℝ, ‖f t‖ ≤ M) (x : ℝ) :
    deriv f x = ∫ t : ℝ, deriv (⇑kernel) (x - t) * f t := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_kernel_le
  have hfc : Continuous fun t : ℝ ↦ f t := hd.continuous.comp continuous_ofReal
  have hdk : Continuous (deriv (⇑kernel)) := by
    have h : (⇑(derivCLM ℝ ℂ kernel) : ℝ → ℂ) = deriv (⇑kernel) :=
      funext fun s ↦ derivCLM_apply ℝ kernel s
    exact h ▸ (derivCLM ℝ ℂ kernel).continuous
  have h1 : HasDerivAt (fun y : ℝ ↦ f y) (deriv f x) x := (hd x).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, kernel (y - t) * f t)
      (∫ t : ℝ, deriv (⇑kernel) (x - t) * f t) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball x 1)
      (bound := fun t ↦ 4 * D * M * (1 + (x - t) ^ 2)⁻¹)
      (F := fun y t ↦ kernel (y - t) * f t)
      (F' := fun y t ↦ deriv (⇑kernel) (y - t) * f t)
      (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun y ↦ ?_) ?_ ?_
      (Eventually.of_forall fun t y hy ↦ ?_) ?_ (Eventually.of_forall fun t y _ ↦ ?_)).2
    · exact ((kernel.continuous.comp (continuous_const.sub continuous_id)).mul
        hfc).aestronglyMeasurable
    · refine Integrable.mono' ((kernel.integrable.comp_sub_left x).norm.mul_const M)
        ((kernel.continuous.comp (continuous_const.sub continuous_id)).mul
          hfc).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)
    · exact ((hdk.comp (continuous_const.sub continuous_id)).mul hfc).aestronglyMeasurable
    · rw [Metric.mem_ball, Real.dist_eq] at hy
      have h3 : |x - t| ≤ 1 + |y - t| := by
        have h4 : x - t = (x - y) + (y - t) := by ring
        rw [h4]
        refine (abs_add_le _ _).trans ?_
        rw [abs_sub_comm x y]
        linarith
      have h5 : 1 + (x - t) ^ 2 ≤ 4 * (1 + |y - t|) ^ 2 := by
        rw [← sq_abs (x - t)]
        nlinarith [abs_nonneg (x - t), abs_nonneg (y - t)]
      have h6 : (0 : ℝ) < 1 + (x - t) ^ 2 := by positivity
      have h7 := hD (y - t)
      have h8 : ‖deriv (⇑kernel) (y - t)‖ ≤ 4 * D * (1 + (x - t) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ h6]
        nlinarith [norm_nonneg (deriv (⇑kernel) (y - t))]
      rw [norm_mul]
      calc ‖deriv (⇑kernel) (y - t)‖ * ‖f t‖ ≤ 4 * D * (1 + (x - t) ^ 2)⁻¹ * M :=
            mul_le_mul h8 (hM t) (norm_nonneg _) (by positivity)
        _ = 4 * D * M * (1 + (x - t) ^ 2)⁻¹ := by ring
    · exact (integrable_inv_one_add_sq.comp_sub_left x).const_mul (4 * D * M)
    · have h9 : HasDerivAt (fun y : ℝ ↦ kernel (y - t)) (deriv (⇑kernel) (y - t)) y :=
        HasDerivAt.comp_sub_const y t (kernel.differentiableAt (x := y - t)).hasDerivAt
      exact h9.mul_const (f t)
  have h3 : (fun y : ℝ ↦ f y) = fun y : ℝ ↦ ∫ t : ℝ, kernel (y - t) * f t :=
    funext fun y ↦ eq_integral_kernel_mul hd hC hM y
  rw [h3] at h1
  exact h1.unique h2

end PWExtremals.LiteratureReproducingAux

namespace PWExtremals

open LiteratureReproducingAux

/-- The reproducing formula `ReproducingInput` follows from the Plancherel–Pólya theorem
(boundedness on `ℝ` of the functions in `PW^p`). -/
theorem reproducingInput_of_plancherelPolya (h : PlancherelPolyaInput) : ReproducingInput := by
  refine ⟨kernel, fun p hp f hf x ↦ ?_⟩
  obtain ⟨M, hM⟩ := h p hp f hf
  obtain ⟨C, hC⟩ := hf.1.2 1 one_pos
  exact ⟨eq_integral_kernel_mul hf.1.1 hC hM x,
    deriv_eq_integral_deriv_kernel_mul hf.1.1 hC hM x⟩

/-- The reproducing formula `ReproducingInput` holds unconditionally, with the kernel
`η = 𝓕⁻¹ ψ` of `LiteratureReproducingAux.kernel`: the boundedness on `ℝ` that the proof needs is
the Plancherel–Pólya theorem `plancherelPolyaInput_holds`. -/
theorem reproducingInput_holds : ReproducingInput :=
  reproducingInput_of_plancherelPolya plancherelPolyaInput_holds

end PWExtremals
