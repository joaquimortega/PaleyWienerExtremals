/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.LocalMaximal
public import PWExtremals.Literature.PlancherelPolyaAux

/-!
# The Plancherel–Pólya theorem: functions in `PW^p` are bounded on `ℝ`

Proof of the external input `PlancherelPolyaInput` (`LocalMaximal`; M. Plancherel and G. Pólya,
*Fonctions entières et intégrales de Fourier multiples*, Comment. Math. Helv. 10 (1937),
110–163): for `p > 0`, an entire function `f` with `|f(z)| ≤ C e^{a|z|}` and
`∫_ℝ |f|^p < ∞` is bounded on `ℝ`.

Let `g(z) = f(z) e^{iaz}` (`rot`), so `|g| = |f|` on `ℝ` and `|g(z)| ≤ C e^{a|Re z|}` in the
closed upper half-plane, and let `W_A(z) = ∫_{-A}^{A} |g(z + t)|^p dt` (`window`).

1. `W_A ≤ ∫_ℝ |f|^p` on `ℝ` and `W_A ≤ 2A (C e^{aA})^p` on the positive imaginary axis; by the
   Phragmén–Lindelöf step in the two quadrants (`window_rot_le_of_quadrant`, comparison function
   `-iσ(z + σ)²`), `W_A` is bounded in the closed upper half-plane.
2. By the Phragmén–Lindelöf step in the half-plane (`window_rot_le_integral`, comparison
   function `1 - iz`), `W_A ≤ ∫_ℝ |f|^p` there, with a bound independent of `A`.
3. Hence `∫_{-A}^{A} |f(t + iy)|^p dt ≤ e^{pa|y|} ∫_ℝ |f|^p` (`integral_norm_rpow_line_le`; the
   lower half-plane by `z ↦ f(-z)`).
4. The sub-mean-value inequality on the unit disc about a real `x` gives
   `π |f(x)|^p ≤ 2 e^{pa} ∫_ℝ |f|^p` (`norm_rpow_mul_pi_le`).

## Main results

* `LiteraturePlancherelPolyaAux.integral_norm_rpow_line_le`: the Plancherel–Pólya inequality on
  horizontal lines (in windows).
* `LiteraturePlancherelPolyaAux.exists_forall_norm_ofReal_le`: boundedness on `ℝ`.
* `plancherelPolyaInput_holds`: `PlancherelPolyaInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteraturePlancherelPolyaAux

open MeasureTheory Complex Set Filter Topology Metric Real
open scoped Interval

/-- The rotated function `g(z) = f(z) e^{iaz}`: it has the modulus of `f` on `ℝ` and is bounded
on the positive imaginary axis when `|f(z)| ≤ C e^{a|z|}`. -/
def rot (a : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z * Complex.exp (I * a * z)

variable {f : ℂ → ℂ} {C a p A : ℝ}

/-- The rotated function is entire. -/
theorem differentiable_rot (hf : Differentiable ℂ f) (a : ℝ) : Differentiable ℂ (rot a f) := by
  unfold rot
  fun_prop

/-- The modulus of the rotated function. -/
theorem norm_rot (a : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ‖rot a f z‖ = ‖f z‖ * Real.exp (-(a * z.im)) := by
  rw [rot, norm_mul, Complex.norm_exp]
  congr 2
  simp

/-- In the closed upper half-plane the rotated function grows at most like `e^{a|Re z|}`,
uniformly on horizontal windows. -/
theorem norm_rot_add_le (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a)
    (hC0 : 0 ≤ C) {z : ℂ} (hz : 0 ≤ z.im) {t : ℝ} (ht : |t| ≤ A) :
    ‖rot a f (z + t)‖ ≤ C * Real.exp (a * (|z.re| + A)) := by
  have him : (z + t).im = z.im := by simp
  have h1 : ‖z + t‖ ≤ |z.re| + A + z.im := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [him, abs_of_nonneg hz, add_re, ofReal_re]
    linarith [abs_add_le z.re t]
  rw [norm_rot, him]
  calc ‖f (z + t)‖ * Real.exp (-(a * z.im))
      ≤ C * Real.exp (a * (|z.re| + A + z.im)) * Real.exp (-(a * z.im)) := by
        refine mul_le_mul_of_nonneg_right ((hC _).trans ?_) (Real.exp_pos _).le
        gcongr
    _ = C * Real.exp (a * (|z.re| + A)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- The window integral of the rotated function in the closed upper half-plane. -/
theorem window_rot_le (hf : Differentiable ℂ f) (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖))
    (ha : 0 ≤ a) (hC0 : 0 ≤ C) (hp : 0 < p) (hA : 0 ≤ A) {z : ℂ} (hz : 0 ≤ z.im) :
    window p A (rot a f) z ≤ 2 * A * (C * Real.exp (a * (|z.re| + A))) ^ p := by
  have hAA : -A ≤ A := by linarith
  have hc : Continuous fun t : ℝ ↦ ‖rot a f (z + t)‖ ^ p :=
    ((differentiable_rot hf a).continuous.comp (by fun_prop)).norm.rpow_const
      fun _ ↦ Or.inr hp.le
  have h1 : window p A (rot a f) z ≤
      ∫ _t in (-A)..A, (C * Real.exp (a * (|z.re| + A))) ^ p := by
    refine intervalIntegral.integral_mono_on hAA (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht ↦ ?_
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_rot_add_le hC ha hC0 hz (abs_le.2 ⟨ht.1, ht.2⟩)) hp.le
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- On the real axis the window integral is at most the `L^p` mass of `f`. -/
theorem window_rot_ofReal_le (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hA : 0 ≤ A) (x : ℝ) :
    window p A (rot a f) x ≤ ∫ t : ℝ, ‖f t‖ ^ p := by
  have h1 : window p A (rot a f) x = ∫ t in (-A)..A, ‖f ((x + t : ℝ) : ℂ)‖ ^ p := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [norm_rot, ← ofReal_add, ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [h1, intervalIntegral.integral_comp_add_left (fun t : ℝ ↦ ‖f (t : ℂ)‖ ^ p) x,
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_le_integral hint
    (Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- **Phragmén–Lindelöf in a quadrant.** In each of the two closed quadrants of the closed upper
half-plane (`σ = 1`: `Re z ≥ 0`; `σ = -1`: `Re z ≤ 0`) the window integral of the rotated
function is bounded by the larger of its bounds on the real and on the imaginary axis. The
comparison function is `s(z) = -iσ(z + σ)²`, with `Re s = 2(σ Re z + 1) Im z ≥ 0`. -/
theorem window_rot_le_of_quadrant (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) (hA : 0 ≤ A) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hzr : 0 ≤ σ * z.re) (hzi : 0 ≤ z.im) :
    window p A (rot a f) z ≤
      max (∫ t : ℝ, ‖f t‖ ^ p) (2 * A * (C * Real.exp (a * A)) ^ p) := by
  set B : ℝ := max (∫ t : ℝ, ‖f t‖ ^ p) (2 * A * (C * Real.exp (a * A)) ^ p)
  set F : Set ℂ := {z : ℂ | 0 ≤ σ * z.re ∧ 0 ≤ z.im}
  set s : ℂ → ℂ := fun z ↦ -(σ : ℂ) * I * (z + σ) ^ 2 with hs
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hF : IsClosed F := by
    have h1 : IsClosed {z : ℂ | 0 ≤ σ * z.re} := isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const (by fun_prop)
    exact h1.inter h2
  have hsd : Differentiable ℂ s := by
    simp only [hs]
    fun_prop
  have hsre : ∀ w : ℂ, (s w).re = 2 * (σ * w.re + 1) * w.im := fun w ↦ by
    have : (s w).re = 2 * (σ * w.re + σ ^ 2) * w.im := by
      simp only [hs, pow_two]
      simp
      ring
    rw [this, hσ2]
  have hsnorm : ∀ w : ℂ, ‖s w‖ = ‖w + σ‖ ^ 2 := fun w ↦ by
    simp only [hs, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, hσabs, norm_I, norm_pow,
      one_mul]
  have hsF : ∀ w ∈ F, 0 ≤ (s w).re ∧ s w ≠ 0 := fun w hw ↦ by
    refine ⟨?_, ?_⟩
    · rw [hsre]
      have := hw.1
      have := hw.2
      positivity
    · have h1 : w + σ ≠ 0 := fun h ↦ by
        have h2 : (w + σ).re = 0 := by rw [h]; simp
        rw [add_re, ofReal_re] at h2
        have h3 : σ * w.re + σ ^ 2 = 0 := by
          have : σ * w.re + σ ^ 2 = σ * (w.re + σ) := by ring
          rw [this, h2, mul_zero]
        nlinarith [hw.1]
      rw [← norm_pos_iff, hsnorm]
      exact pow_pos (norm_pos_iff.2 h1) 2
  have hI0 : 0 ≤ ∫ t : ℝ, ‖f t‖ ^ p :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine window_le_of_damping (differentiable_rot hf a) hp hA hF hsd hsF
    (hI0.trans (le_max_left _ _)) (fun w hw hwi ↦ ?_) (fun ε hε δ hδ ↦ ?_) z ⟨hzr, hzi⟩
  · -- non-interior points lie on the real or on the imaginary axis
    have h1 : ¬(0 < σ * w.re ∧ 0 < w.im) := fun h ↦ by
      have hopen : IsOpen {z : ℂ | 0 < σ * z.re ∧ 0 < z.im} := by
        have h3 : IsOpen {z : ℂ | 0 < σ * z.re} := isOpen_lt continuous_const (by fun_prop)
        have h4 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const (by fun_prop)
        exact h3.inter h4
      have hsub : {z : ℂ | 0 < σ * z.re ∧ 0 < z.im} ⊆ F := fun v hv ↦ ⟨hv.1.le, hv.2.le⟩
      exact hwi (interior_maximal hsub hopen h)
    rcases hw.2.eq_or_lt with h2 | h2
    · have hwreal : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
      rw [hwreal]
      exact (window_rot_ofReal_le hint hA _).trans (le_max_left _ _)
    · have h3 : σ * w.re = 0 := le_antisymm (not_lt.1 fun h ↦ h1 ⟨h, h2⟩) hw.1
      have h4 : w.re = 0 := by
        rcases hσ with rfl | rfl <;> linarith
      have h5 := window_rot_le hf hC ha hC0 hp hA hw.2
      rw [h4, abs_zero, zero_add] at h5
      exact h5.trans (le_max_right _ _)
  · -- decay at infinity
    set D : ℝ := 2 * A * (C * Real.exp (a * A)) ^ p with hD
    have hD0 : 0 ≤ D := by positivity
    obtain ⟨R, hR⟩ := exists_forall_mul_exp_le hD0 (mul_nonneg hp.le ha) hε hδ
    refine ⟨max R 2, fun w hw hwR ↦ ?_⟩
    have hw2 : 2 ≤ ‖w‖ := (le_max_right _ _).trans hwR
    have h1 : ‖w‖ / 2 ≤ Real.sqrt ‖s w‖ := by
      rw [hsnorm, Real.sqrt_sq (norm_nonneg _)]
      have h2 : ‖w‖ - 1 ≤ ‖w + σ‖ := by
        have h3 := norm_sub_norm_le w (-(σ : ℂ))
        rw [norm_neg, norm_real, Real.norm_eq_abs, hσabs, sub_neg_eq_add] at h3
        exact h3
      linarith
    have h2 : window p A (rot a f) w ≤ D * Real.exp (p * a * ‖w‖) := by
      refine (window_rot_le hf hC ha hC0 hp hA hw.2).trans ?_
      have h3 : C * Real.exp (a * (|w.re| + A)) ≤ C * Real.exp (a * A) * Real.exp (a * ‖w‖) := by
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith [abs_re_le_norm w]
      calc 2 * A * (C * Real.exp (a * (|w.re| + A))) ^ p
          ≤ 2 * A * (C * Real.exp (a * A) * Real.exp (a * ‖w‖)) ^ p := by
            gcongr
        _ = D * Real.exp (p * a * ‖w‖) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, hD]
            ring_nf
    calc window p A (rot a f) w * Real.exp (-(ε * ‖s w‖ ^ (3 / 4 : ℝ)))
        ≤ D * Real.exp (p * a * ‖w‖) * Real.exp (-(ε * ‖s w‖ ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ δ := hR ‖w‖ ‖s w‖ (norm_nonneg _) ((le_max_left _ _).trans hwR) h1

/-- **Phragmén–Lindelöf in the half-plane.** In the closed upper half-plane the window integral
of the rotated function is at most the `L^p` mass of `f`: it is bounded there by the quadrant
step, and at most the mass on the real axis. The comparison function is `s(z) = 1 - iz`. -/
theorem window_rot_le_integral (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) (hA : 0 ≤ A) {z : ℂ}
    (hz : 0 ≤ z.im) : window p A (rot a f) z ≤ ∫ t : ℝ, ‖f t‖ ^ p := by
  set D : ℝ := max (∫ t : ℝ, ‖f t‖ ^ p) (2 * A * (C * Real.exp (a * A)) ^ p)
  set F : Set ℂ := {z : ℂ | 0 ≤ z.im}
  set s : ℂ → ℂ := fun z ↦ 1 - I * z with hs
  have hF : IsClosed F := isClosed_le continuous_const (by fun_prop)
  have hsd : Differentiable ℂ s := by
    simp only [hs]
    fun_prop
  have hsre : ∀ w : ℂ, (s w).re = 1 + w.im := fun w ↦ by simp [hs]
  have hsF : ∀ w ∈ F, 0 ≤ (s w).re ∧ s w ≠ 0 := fun w hw ↦ by
    have h1 : 0 < (s w).re := by
      rw [hsre]
      have : 0 ≤ w.im := hw
      positivity
    exact ⟨h1.le, fun h ↦ by simp [h] at h1⟩
  have hI0 : 0 ≤ ∫ t : ℝ, ‖f t‖ ^ p :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hbdd : ∀ w ∈ F, window p A (rot a f) w ≤ D := fun w hw ↦ by
    rcases le_total 0 w.re with h | h
    · exact window_rot_le_of_quadrant hf hC ha hC0 hint hp hA (Or.inl rfl) (by simpa using h) hw
    · exact window_rot_le_of_quadrant hf hC ha hC0 hint hp hA (Or.inr rfl)
        (by simpa using h) hw
  refine window_le_of_damping (differentiable_rot hf a) hp hA hF hsd hsF hI0
    (fun w hw hwi ↦ ?_) (fun ε hε δ hδ ↦ ?_) z hz
  · have h1 : ¬0 < w.im := fun h ↦ by
      have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const (by fun_prop)
      have hsub : {z : ℂ | 0 < z.im} ⊆ F := fun v (hv : 0 < v.im) ↦ hv.le
      exact hwi (interior_maximal hsub hopen h)
    have h2 : w.im = 0 := le_antisymm (not_lt.1 h1) hw
    have hwreal : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
    rw [hwreal]
    exact window_rot_ofReal_le hint hA _
  · obtain ⟨R, hR⟩ := exists_forall_mul_exp_le' (hI0.trans (le_max_left _ _)) hε hδ
    refine ⟨max R 2, fun w hw hwR ↦ ?_⟩
    have hw2 : 2 ≤ ‖w‖ := (le_max_right _ _).trans hwR
    have h1 : ‖w‖ / 2 ≤ ‖s w‖ := by
      have h3 := norm_sub_norm_le (I * w) (1 : ℂ)
      rw [norm_mul, norm_I, one_mul, norm_one, ← norm_neg (I * w - 1), neg_sub] at h3
      linarith
    exact (mul_le_mul_of_nonneg_right (hbdd w hw) (Real.exp_pos _).le).trans
      (hR ‖w‖ ‖s w‖ ((le_max_left _ _).trans hwR) h1)

/-- **The Plancherel–Pólya inequality on horizontal lines above the real axis**, in windows:
`∫_{-A}^{A} |f(t + iy)|^p dt ≤ e^{pay} ∫_ℝ |f|^p` for `y ≥ 0`. -/
theorem integral_norm_rpow_line_le_of_nonneg (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) (hA : 0 ≤ A) {y : ℝ}
    (hy : 0 ≤ y) :
    ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p ≤ Real.exp (p * a * y) * ∫ t : ℝ, ‖f t‖ ^ p := by
  have h1 := window_rot_le_integral (z := y * I) hf hC ha hC0 hint hp hA (by simpa using hy)
  have h2 : window p A (rot a f) (y * I) =
      Real.exp (-(p * a * y)) * ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p := by
    rw [window, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have him : ((y : ℂ) * I + t).im = y := by simp
    simp only [norm_rot, him]
    rw [Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul, add_comm, mul_comm]
    congr 2
    ring
  rw [h2] at h1
  have h3 : ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p =
      Real.exp (p * a * y) * (Real.exp (-(p * a * y)) * ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p) := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [h3]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- **The Plancherel–Pólya inequality on horizontal lines**, in windows:
`∫_{-A}^{A} |f(t + iy)|^p dt ≤ e^{pa|y|} ∫_ℝ |f|^p`. For `y < 0` apply the case `y > 0` to
`z ↦ f(-z)`. -/
theorem integral_norm_rpow_line_le (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) (hA : 0 ≤ A) (y : ℝ) :
    ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p ≤ Real.exp (p * a * |y|) * ∫ t : ℝ, ‖f t‖ ^ p := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact integral_norm_rpow_line_le_of_nonneg hf hC ha hC0 hint hp hA hy
  · have hint' : Integrable fun x : ℝ ↦ ‖(fun z ↦ f (-z)) x‖ ^ p := by
      have := hint.comp_neg
      simpa only [ofReal_neg] using this
    have h1 := integral_norm_rpow_line_le_of_nonneg (f := fun z ↦ f (-z)) (y := -y)
      (hf.comp differentiable_neg) (fun z ↦ by simpa using hC (-z)) ha hC0 hint' hp hA
      (by linarith)
    have h2 : ∫ t : ℝ, ‖(fun z ↦ f (-z)) (t : ℂ)‖ ^ p = ∫ t : ℝ, ‖f t‖ ^ p := by
      have := integral_neg_eq_self (fun t : ℝ ↦ ‖f (t : ℂ)‖ ^ p) volume
      simpa only [ofReal_neg] using this
    have h3 : ∫ t in (-A)..A, ‖(fun z ↦ f (-z)) ((t : ℂ) + (-y : ℝ) * I)‖ ^ p =
        ∫ t in (-A)..A, ‖f (t + y * I)‖ ^ p := by
      have := intervalIntegral.integral_comp_neg (a := -A) (b := A)
        (fun t : ℝ ↦ ‖f ((t : ℂ) + y * I)‖ ^ p)
      rw [neg_neg] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [ofReal_neg]
      congr 3
      ring
    rw [h2, h3] at h1
    rwa [abs_of_nonpos hy]

/-- **The pointwise bound.** An entire function with `|f(z)| ≤ C e^{a|z|}` and finite `L^p` mass
on `ℝ` satisfies `π |f(x)|^p ≤ 2 e^{pa} ∫_ℝ |f|^p` for real `x`: sub-mean-value inequality on the
unit disc about `x`, which lies in the rectangle `[x - 1, x + 1] × [-1, 1]`, and the
Plancherel–Pólya inequality on the lines `Im z = y`, `|y| ≤ 1`. -/
theorem norm_rpow_mul_pi_le (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a) (hC0 : 0 ≤ C)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) (x : ℝ) :
    ‖f x‖ ^ p * π ≤ 2 * (Real.exp (p * a) * ∫ t : ℝ, ‖f t‖ ^ p) := by
  set J : ℝ := ∫ t : ℝ, ‖f t‖ ^ p
  have hJ0 : 0 ≤ J := integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  set S : Set ℝ := Icc (x - 1) (x + 1) with hS
  set T : Set ℝ := Icc (-1 : ℝ) 1 with hT
  set G : ℝ × ℝ → ℝ := fun q ↦ ‖f (q.1 + q.2 * I)‖ ^ p with hG
  have hGc : Continuous G :=
    (hf.continuous.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hGi : IntegrableOn G (S ×ˢ T) (volume.prod volume) :=
    hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hGi' : Integrable G ((volume.restrict S).prod (volume.restrict T)) := by
    rwa [Measure.prod_restrict]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hemb := Complex.measurableEquivRealProd.measurableEmbedding
  have hGz : ∀ z : ℂ, G (Complex.measurableEquivRealProd z) = ‖f z‖ ^ p := fun z ↦ by
    simp only [hG, Complex.measurableEquivRealProd_apply, re_add_im]
  -- the disc inequality
  have h1 : ‖f x‖ ^ p * π ≤ ∫ z in closedBall (x : ℂ) 1, ‖f z‖ ^ p := by
    have := norm_rpow_mul_le_setIntegral_closedBall (h := f) (c := x) (r := 1)
      (fun z _ ↦ hf.analyticAt z) zero_le_one hp
    simpa using this
  -- the disc lies in the rectangle
  have hsub : closedBall (x : ℂ) 1 ⊆ Complex.measurableEquivRealProd ⁻¹' (S ×ˢ T) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h2 := (abs_re_le_norm (z - x)).trans hz
    have h3 := (abs_im_le_norm (z - x)).trans hz
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h2 h3
    rw [abs_le] at h2 h3
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, hS, hT, mem_Icc]
    exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, ⟨h3.1, h3.2⟩⟩
  have hint2 : IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p)
      (Complex.measurableEquivRealProd ⁻¹' (S ×ˢ T)) := by
    have h4 := (hmp.integrableOn_comp_preimage hemb (f := G) (s := S ×ˢ T)).2
      (by rwa [← Measure.volume_eq_prod] at hGi)
    exact h4.congr_fun (fun z _ ↦ hGz z)
      ((measurableSet_Icc.prod measurableSet_Icc).preimage
        Complex.measurableEquivRealProd.measurable)
  have h2 : ∫ z in closedBall (x : ℂ) 1, ‖f z‖ ^ p ≤
      ∫ z in Complex.measurableEquivRealProd ⁻¹' (S ×ˢ T), ‖f z‖ ^ p :=
    setIntegral_mono_set hint2
      (Eventually.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall hsub)
  have h3 : ∫ z in Complex.measurableEquivRealProd ⁻¹' (S ×ˢ T), ‖f z‖ ^ p =
      ∫ y in T, ∫ t in S, G (t, y) := by
    have h5 := hmp.setIntegral_preimage_emb hemb G (S ×ˢ T)
    simp only [hGz] at h5
    rw [h5, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hGi']
  -- the lines
  have hline : ∀ y ∈ T, ∫ t in S, G (t, y) ≤ Real.exp (p * a) * J := fun y hy ↦ by
    have hc : Continuous fun t : ℝ ↦ ‖f (t + y * I)‖ ^ p :=
      (hf.continuous.comp (by fun_prop)).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hA : (0 : ℝ) ≤ |x| + 2 := by positivity
    have hSsub : S ⊆ Ioc (-(|x| + 2)) (|x| + 2) := fun t ht ↦
      ⟨by linarith [ht.1, neg_abs_le x], by linarith [ht.2, le_abs_self x]⟩
    have h6 : ∫ t in S, G (t, y) ≤ ∫ t in (-(|x| + 2))..(|x| + 2), ‖f (t + y * I)‖ ^ p := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hc.integrableOn_Ioc
        (Eventually.of_forall fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall hSsub)
    refine h6.trans ((integral_norm_rpow_line_le hf hC ha hC0 hint hp hA y).trans ?_)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hJ0
    have hy1 : |y| ≤ 1 := abs_le.2 ⟨hy.1, hy.2⟩
    nlinarith [mul_nonneg hp.le ha]
  have h4 : ∫ y in T, ∫ t in S, G (t, y) ≤ ∫ _y in T, Real.exp (p * a) * J :=
    setIntegral_mono_on hGi'.integral_prod_right (integrableOn_const (by simp [hT]))
      measurableSet_Icc hline
  have h5 : ∫ _y in T, Real.exp (p * a) * J = 2 * (Real.exp (p * a) * J) := by
    rw [setIntegral_const, hT, Measure.real, Real.volume_Icc]
    norm_num
  linarith [h1.trans (h2.trans (h3.le.trans h4))]

/-- An entire function of exponential type with finite `L^p` mass on `ℝ`, `p > 0`, is bounded
on `ℝ`. -/
theorem exists_forall_norm_ofReal_le (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (a * ‖z‖)) (ha : 0 ≤ a)
    (hint : Integrable fun x : ℝ ↦ ‖f x‖ ^ p) (hp : 0 < p) : ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M := by
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0)
    simpa using h
  refine ⟨(2 * (Real.exp (p * a) * ∫ t : ℝ, ‖f t‖ ^ p) / π) ^ p⁻¹, fun x ↦ ?_⟩
  have h1 : ‖f x‖ ^ p ≤ 2 * (Real.exp (p * a) * ∫ t : ℝ, ‖f t‖ ^ p) / π := by
    rw [le_div_iff₀ pi_pos]
    exact norm_rpow_mul_pi_le hf hC ha hC0 hint hp x
  calc ‖f x‖ = (‖f x‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hp.ne').symm
    _ ≤ (2 * (Real.exp (p * a) * ∫ t : ℝ, ‖f t‖ ^ p) / π) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (inv_nonneg.2 hp.le)

end PWExtremals.LiteraturePlancherelPolyaAux

namespace PWExtremals

open LiteraturePlancherelPolyaAux

/-- The Plancherel–Pólya theorem `PlancherelPolyaInput` holds unconditionally: the functions in
`PW^p`, `p > 0`, are bounded on `ℝ`. -/
theorem plancherelPolyaInput_holds : PlancherelPolyaInput := fun p hp f hf ↦ by
  obtain ⟨C, hC⟩ := hf.1.2 1 one_pos
  exact exists_forall_norm_ofReal_le hf.1.1 hC (by positivity) hf.2 hp

end PWExtremals
