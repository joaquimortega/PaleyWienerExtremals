/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# Amplitudes of the extremal function

This file formalizes §7.1 of the paper: the amplitude representation of `φ_p` in terms of the
phase map `ϱ_p` (the display after (7.2), the amplitudes `A_±` of (7.3) and the representation
(7.4)), the convolution series `e_±`, `d`, `a_±`, the functions `T_±` of (7.9) and Lemma 7.1
(equations (7.5)–(7.8)). Equation numbers are those of the compiled source.

* `alphaP p`: the constant `α_p = (𝓜_p / (p ℓ_p))^{1/p}`.
* `IsLaplaceKernel a B`: the kernel `B` of Lemma 6.5 (the body of the interface
  `LaplaceRepresentation`, including the reality `B (conj ξ) = conj (B ξ)` used in the proof of
  Lemma 7.1).
* `laplacePhase p B z = z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ`.
* `segConv f g ξ = ∫₀^ξ f(t) g(ξ - t) dt` along the segment `[0, ξ]`, and
  `convPow f n = f^{*(n+1)}`.
* `expSeries s B = e_±`, `kernelOne B = B₁`, `binomSeries p B = d`, `ampKernel p s B = a_±`,
  `ampT p s B = T_±` (the sign `±` is `s = 1` or `s = -1`).
* `amplitude p ρ s z = ρ'(z)^{-1/p} e^{± iπ (ρ(z) - z)} = A_±(z)`.

Proved here: the symmetry relations (7.6) `T_±(0) = 1`, `T_+(-ξ) = T_-(ξ)` and
`T_-(ξ) = conj T_+(conj ξ)`, the convolution bounds (7.8) (without the superfluous factor
`π^{n-1}`), and the envelope `sup_x x² |φ_p(x)|^p < ∞` from the real amplitude formula
(`envelopeBound_of_realAmplitude`, supplier of the interface `EnvelopeBound` used in §5.2).
The exact logarithmic forms (4.3) and (6.2) used to derive the amplitude identity are
`LogFormulaStatement` (`PowerIdentity`) and `UpsilonEqOnStatement` with `LogSinPiStatement`
(`PeriodicMap`); the holomorphy of `ϱ_p` on `Ω_p` is `PhaseMapHolomorphicStatement`
(`PhaseMap`). The statements `AmplitudeIdentityStatement`, `AmplitudeRepresentationStatement`,
`RealAmplitudeStatement`, `AmplitudeLaplaceStatement`, `AmpTRegularStatement` and
`AmpTEntireStatement` are proved in the implementation phase; see
`blueprint/modules/Amplitudes.md`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology ComplexConjugate

/-! ### The constant `α_p` and the Laplace kernel -/

/-- The constant `α_p = (𝓜_p / (p ℓ_p))^{1/p}` of §7.1 (written `c_p` in (7.12)–(7.13)). -/
def alphaP (p : ℝ) : ℝ := (extremalValue p / (p * ellP p)) ^ (1 / p)

/-- The open horizontal strip `{ξ : |Im ξ| < c}`. -/
def horizontalStrip (c : ℝ) : Set ℂ := {ξ | |ξ.im| < c}

/-- `B` is the kernel of Lemma 6.5 with exponent `a`: holomorphic and even in the strip
`|Im ξ| < 2π`, real on the real line, and bounded by `C_{ε,δ} e^{(a + ε)|Re ξ|}` on every closed
substrip `|Im ξ| ≤ δ < 2π` (the conditions on `B` in the interface `LaplaceRepresentation`).
The reality condition is used in the proof of Lemma 7.1 ("since both `B` and `B₁` are
real"). -/
structure IsLaplaceKernel (a : ℝ) (B : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ B (horizontalStrip (2 * Real.pi))
  even : ∀ ξ, B (-ξ) = B ξ
  conj_apply : ∀ ξ, B (conj ξ) = conj (B ξ)
  bound : ∀ ε > 0, ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C : ℝ,
    ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖B ξ‖ ≤ C * Real.exp ((a + ε) * |ξ.re|)

/-- The phase defined by a Laplace kernel, `z + 1/2 - 1/p + ∫₀^∞ e^{-zξ} B(ξ) dξ` (6.7). -/
def laplacePhase (p : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- A Laplace kernel representing `ρ` gives the interface `LaplaceRepresentation`. -/
theorem laplaceRepresentation_of_isLaplaceKernel {p a : ℝ} {B ρ : ℂ → ℂ}
    (hB : IsLaplaceKernel a B) (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z) :
    LaplaceRepresentation p a ρ :=
  ⟨B, hB.differentiableOn, hB.even, hB.conj_apply, hB.bound, hρ⟩

/-- The interface `LaplaceRepresentation` gives a Laplace kernel representing `ρ`. -/
theorem LaplaceRepresentation.exists_isLaplaceKernel {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) :
    ∃ B : ℂ → ℂ, IsLaplaceKernel a B ∧ ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
  exact ⟨B, ⟨h1, h2, h3, h4⟩, h5⟩

/-! ### Segment convolutions and the series `e_±`, `d`, `a_±`, `T_±` -/

/-- The convolution `(f ⋆ g)(ξ) = ∫₀^ξ f(t) g(ξ - t) dt` along the segment from `0` to `ξ`,
parametrized as `ξ ∫₀¹ f(tξ) g((1 - t)ξ) dt`. -/
def segConv (f g : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ξ * ∫ t in (0 : ℝ)..1, f (t * ξ) * g ((1 - t) * ξ)

/-- The iterated convolution `convPow f n = f^{*(n+1)}`, with `f^{*(n+2)} = f^{*(n+1)} ⋆ f`. -/
def convPow (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n + 1 => segConv (convPow f n) f

/-- `e_±(ξ) = ∑_{n ≥ 1} (± iπ)^n B^{*n}(ξ) / n!`, with `s = ±1`. -/
def expSeries (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, (s * Real.pi * I) ^ (n + 1) / (n + 1).factorial * convPow B n ξ

/-- The kernel `B₁(ξ) = -ξ B(ξ)` of `b'`. The source prints `-ξ B(ξ)/π`; see the notebook. -/
def kernelOne (B : ℂ → ℂ) (ξ : ℂ) : ℂ := -(ξ * B ξ)

/-- `d(ξ) = ∑_{n ≥ 1} binom(-1/p, n) B₁^{*n}(ξ)`. -/
def binomSeries (p : ℝ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, Ring.choose (-(1 / p) : ℂ) (n + 1) * convPow (kernelOne B) n ξ

/-- `a_± = d + e_± + d ⋆ e_±`. -/
def ampKernel (p : ℝ) (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  binomSeries p B ξ + expSeries s B ξ + segConv (binomSeries p B) (expSeries s B) ξ

/-- `T_±(ξ) = 1 + ξ ∫₀¹ (1 - t)^{2/p - 1} a_±(tξ) dt`, equation (7.9). -/
def ampT (p : ℝ) (s : ℂ) (B : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  1 + ξ * ∫ t in (0 : ℝ)..1, (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p s B (t * ξ)

/-- The amplitudes `A_±(z) = ρ'(z)^{-1/p} e^{± iπ (ρ(z) - z)}` of (7.3), with `s = ±1`
(principal branch of the power). -/
def amplitude (p : ℝ) (ρ : ℂ → ℂ) (s z : ℂ) : ℂ :=
  deriv ρ z ^ (-(1 / p : ℂ)) * Complex.exp (s * Real.pi * I * (ρ z - z))

/-! ### Statements -/

/-- The amplitude identity on the domain `Ω` of the phase map (the formula for `φ_p` displayed
after (7.2), continued to `Ω`): `φ_p(z) = α_p z^{-2/p} ϱ_p'(z)^{-1/p} sin(πϱ_p(z))`, with
principal branches. -/
def AmplitudeIdentityStatement (p : ℝ) (φ ρ : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, φ z = alphaP p * z ^ (-(2 / p : ℂ)) * deriv ρ z ^ (-(1 / p : ℂ)) *
    Complex.sin (Real.pi * ρ z)

/-- The amplitude representation (7.4) on a right half-plane:
`φ_p(z) = α_p/(2i) z^{-2/p} (e^{iπz} A_+(z) - e^{-iπz} A_-(z))` for `Re z > σ`. -/
def AmplitudeRepresentationStatement (p : ℝ) (φ ρ : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
    φ z = alphaP p / (2 * I) * z ^ (-(2 / p : ℂ)) *
      (Complex.exp (Real.pi * I * z) * amplitude p ρ 1 z -
        Complex.exp (-(Real.pi * I * z)) * amplitude p ρ (-1) z)

/-- The real form of the amplitude identity (displayed after (7.2)): for large real `x`, `ϱ_p(x)`
and `ϱ_p'(x)` are real, `ϱ_p'(x) > 1/2`, and
`φ_p(x) = α_p x^{-2/p} ϱ_p'(x)^{-1/p} sin(πϱ_p(x))`; in particular `φ_p(x)` and `sin(πϱ_p(x))`
have the same sign. -/
def RealAmplitudeStatement (p : ℝ) (φ ρ : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ x : ℝ, σ < x → (ρ x).im = 0 ∧ (deriv ρ x).im = 0 ∧ 1 / 2 < (deriv ρ x).re ∧
    φ x = ((alphaP p * x ^ (-(2 / p)) * (deriv ρ x).re ^ (-(1 / p)) *
      Real.sin (Real.pi * (ρ x).re) : ℝ) : ℂ)

/-- Lemma 7.1, Laplace form (7.5): for some abscissa `σ` (the source claims `σ = a_p + π`; any
`σ` suffices downstream), `z^{-2/p} A_±(z) = e^{± iπ(1/2 - 1/p)}/Γ(2/p) ∫₀^∞ e^{-zξ} ξ^{2/p-1}
T_±(ξ) dξ` for `Re z > σ`, where `A_±` are built from the phase `laplacePhase p B`. -/
def AmplitudeLaplaceStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ s : ℂ, (s = 1 ∨ s = -1) → ∀ z : ℂ, σ < z.re →
    z ^ (-(2 / p : ℂ)) * amplitude p (laplacePhase p B) s z =
      Complex.exp (s * Real.pi * I * (1 / 2 - 1 / p)) / (Real.Gamma (2 / p) : ℂ) *
        ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (2 / p - 1) : ℝ) : ℂ) * ampT p s B ξ

/-- Lemma 7.1, regularity: `T_±` is holomorphic in the strip `|Im ξ| < 2π` and of at most
exponential growth on every closed substrip. -/
def AmpTRegularStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (s = 1 ∨ s = -1) →
    DifferentiableOn ℂ (ampT p s B) (horizontalStrip (2 * Real.pi)) ∧
    ∀ δ, 0 < δ → δ < 2 * Real.pi → ∃ C c : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ δ →
      ‖ampT p s B ξ‖ ≤ C * Real.exp (c * |ξ.re|)

/-- The integer case of §7.3: if `B` is entire of exponential type, so are `T_±`. -/
def AmpTEntireStatement (p : ℝ) (B : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, (s = 1 ∨ s = -1) → ∃ c : ℝ, HasExpTypeLE (ampT p s B) c

/-! ### The envelope (supplier of the interface `EnvelopeBound`) -/

/-- The envelope `sup_x x² |φ_p(x)|^p < ∞` (interface `EnvelopeBound`, used in §5.2) from the real
amplitude formula: `x² |φ_p(x)|^p = |α_p|^p |sin πϱ_p(x)|^p / ϱ_p'(x) ≤ 2 |α_p|^p` for large `x`,
`|φ_p| ≤ 1` on bounded sets, and evenness. -/
theorem envelopeBound_of_realAmplitude {p : ℝ} (hp : 0 < p) {φ ρ : ℂ → ℂ}
    (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) (heven : ∀ z, φ (-z) = φ z)
    (hA : RealAmplitudeStatement p φ ρ) : EnvelopeBound p φ := by
  obtain ⟨σ, hσ⟩ := hA
  set σ' := max σ 1
  have key : ∀ x : ℝ, σ' < x → x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ 2 * |alphaP p| ^ p := by
    intro x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    obtain ⟨-, -, hd, hφx⟩ := hσ x (lt_of_le_of_lt (le_max_left _ _) hx)
    set d := (deriv ρ x).re
    have hd0 : 0 < d := by linarith
    rw [hφx, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), abs_of_pos (Real.rpow_pos_of_pos hd0 _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hx0.le, ← Real.rpow_mul hd0.le]
    have e1 : -(2 / p) * p = -2 := by field_simp
    have e2 : -(1 / p) * p = -1 := by field_simp
    rw [e1, e2, Real.rpow_neg_one]
    have hs : |Real.sin (Real.pi * (ρ x).re)| ^ p ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hp.le
    have hx2 : x ^ 2 * x ^ (-2 : ℝ) = 1 := by
      rw [Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hdinv : d⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hd0 (by norm_num)]; linarith
    calc x ^ 2 * (|alphaP p| ^ p * x ^ (-2 : ℝ) * d⁻¹ * |Real.sin (Real.pi * (ρ x).re)| ^ p)
        = |alphaP p| ^ p * (x ^ 2 * x ^ (-2 : ℝ)) * d⁻¹ *
            |Real.sin (Real.pi * (ρ x).re)| ^ p := by ring
      _ ≤ |alphaP p| ^ p * 1 * 2 * 1 := by
          rw [hx2]
          gcongr
      _ = 2 * |alphaP p| ^ p := by ring
  refine ⟨max (2 * |alphaP p| ^ p) (σ' ^ 2), fun x ↦ ?_⟩
  rcases lt_or_ge σ' |x| with h | h
  · rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      exact (key x h).trans (le_max_left _ _)
    · rw [abs_of_neg hx] at h
      have := key (-x) h
      have hn : φ ((-x : ℝ) : ℂ) = φ (x : ℂ) := by push_cast; exact heven _
      rw [hn, neg_sq] at this
      exact this.trans (le_max_left _ _)
  · have h1 : ‖φ (x : ℂ)‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _) (hle x) hp.le
    have h2 : x ^ 2 ≤ σ' ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    calc x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ σ' ^ 2 * 1 := by
          exact mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact le_max_right _ _

/-! ### Symmetries of the convolution series (proof of (7.6)) -/

/-- Parity transfer for segment convolutions. -/
theorem segConv_neg {f g f' g' : ℂ → ℂ} {c₁ c₂ : ℂ} (hf : ∀ ζ, f (-ζ) = c₁ * f' ζ)
    (hg : ∀ ζ, g (-ζ) = c₂ * g' ζ) (ξ : ℂ) :
    segConv f g (-ξ) = -(c₁ * c₂) * segConv f' g' ξ := by
  have h : ∀ t : ℝ, f (t * -ξ) * g ((1 - t) * -ξ) =
      (c₁ * c₂) * (f' (t * ξ) * g' ((1 - t) * ξ)) := by
    intro t
    rw [mul_neg, mul_neg, hf, hg]
    ring
  simp only [segConv, h, intervalIntegral.integral_const_mul]
  ring

/-- `B^{*(n+1)}` has parity `(-1)^n` when `B` is even. -/
theorem convPow_neg_of_even {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (n : ℕ) (ξ : ℂ) :
    convPow B n (-ξ) = (-1) ^ n * convPow B n ξ := by
  induction n generalizing ξ with
  | zero => simp [convPow, hB]
  | succ n ih =>
    simp only [convPow]
    rw [segConv_neg (c₁ := (-1) ^ n) (c₂ := 1) ih (fun ζ ↦ by rw [hB, one_mul])]
    ring

/-- `B₁ = kernelOne B` is odd when `B` is even. -/
theorem kernelOne_neg {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    kernelOne B (-ξ) = -1 * kernelOne B ξ := by
  simp [kernelOne, hB]

/-- All iterated convolutions of `B₁` are odd when `B` is even. -/
theorem convPow_kernelOne_neg {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (n : ℕ) (ξ : ℂ) :
    convPow (kernelOne B) n (-ξ) = -1 * convPow (kernelOne B) n ξ := by
  induction n generalizing ξ with
  | zero => exact kernelOne_neg hB ξ
  | succ n ih =>
    simp only [convPow]
    rw [segConv_neg ih (kernelOne_neg hB)]
    ring

/-- `e_+(-ξ) = -e_-(ξ)` when `B` is even. -/
theorem expSeries_neg {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    expSeries 1 B (-ξ) = -1 * expSeries (-1) B ξ := by
  simp only [expSeries, neg_one_mul, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [convPow_neg_of_even hB]
  ring

/-- `d` is odd when `B` is even. -/
theorem binomSeries_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    binomSeries p B (-ξ) = -1 * binomSeries p B ξ := by
  simp only [binomSeries, neg_one_mul, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rw [convPow_kernelOne_neg hB]
  ring

/-- `a_+(-ξ) = -a_-(ξ)` when `B` is even. -/
theorem ampKernel_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    ampKernel p 1 B (-ξ) = -1 * ampKernel p (-1) B ξ := by
  simp only [ampKernel]
  rw [binomSeries_neg hB, expSeries_neg hB,
    segConv_neg (binomSeries_neg hB) (expSeries_neg hB)]
  ring

/-- Symmetry (7.6): `T_+(-ξ) = T_-(ξ)` when `B` is even. -/
theorem ampT_neg {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ξ, B (-ξ) = B ξ) (ξ : ℂ) :
    ampT p 1 B (-ξ) = ampT p (-1) B ξ := by
  have h : ∀ t : ℝ, (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p 1 B (t * -ξ) =
      -1 * ((((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p (-1) B (t * ξ)) := by
    intro t
    rw [mul_neg, ampKernel_neg hB]
    ring
  simp only [ampT, h, intervalIntegral.integral_const_mul]
  ring

/-- Normalization (7.6): `T_±(0) = 1`. -/
theorem ampT_zero (p : ℝ) (s : ℂ) (B : ℂ → ℂ) : ampT p s B 0 = 1 := by
  simp [ampT]

/-- Conjugation of interval integrals over `[0, 1]`. -/
theorem conj_intervalIntegral_zero_one (f : ℝ → ℂ) :
    conj (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, conj (f t) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_conj.symm

/-- Conjugation symmetry transfer for segment convolutions. -/
theorem segConv_conj {f g f' g' : ℂ → ℂ} (hf : ∀ ζ, f (conj ζ) = conj (f' ζ))
    (hg : ∀ ζ, g (conj ζ) = conj (g' ζ)) (ξ : ℂ) :
    segConv f g (conj ξ) = conj (segConv f' g' ξ) := by
  have h : ∀ t : ℝ, f (t * conj ξ) * g ((1 - t) * conj ξ) =
      conj (f' (t * ξ) * g' ((1 - t) * ξ)) := by
    intro t
    have h1 : (t : ℂ) * conj ξ = conj (t * ξ) := by simp
    have h2 : (1 - (t : ℂ)) * conj ξ = conj ((1 - t) * ξ) := by simp
    rw [h1, h2, hf, hg, map_mul]
  simp only [segConv, h]
  rw [map_mul, conj_intervalIntegral_zero_one]

/-- Iterated convolutions of a function real on the real line are real on the real line. -/
theorem convPow_conj {f : ℂ → ℂ} (hf : ∀ ζ, f (conj ζ) = conj (f ζ)) (n : ℕ) (ξ : ℂ) :
    convPow f n (conj ξ) = conj (convPow f n ξ) := by
  induction n generalizing ξ with
  | zero => exact hf ξ
  | succ n ih => exact segConv_conj ih hf ξ

/-- `B₁` is real on the real line when `B` is. -/
theorem kernelOne_conj {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    kernelOne B (conj ξ) = conj (kernelOne B ξ) := by
  simp [kernelOne, hB]

/-- `e_-(ξ) = conj e_+(conj ξ)` when `B` is real on the real line. -/
theorem expSeries_conj {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    expSeries 1 B (conj ξ) = conj (expSeries (-1) B ξ) := by
  simp only [expSeries, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [convPow_conj hB, map_mul, map_div₀, map_pow]
  simp

/-- `d(conj ξ) = conj d(ξ)` when `B` is real on the real line. -/
theorem binomSeries_conj {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    binomSeries p B (conj ξ) = conj (binomSeries p B ξ) := by
  simp only [binomSeries, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  have hc : Ring.choose (-(1 / p) : ℂ) (n + 1) =
      ((Ring.choose (-(1 / p) : ℝ) (n + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_choose]
    push_cast
    rfl
  rw [convPow_conj (kernelOne_conj hB), map_mul, hc, conj_ofReal]

/-- `a_+(conj ξ) = conj a_-(ξ)` when `B` is real on the real line. -/
theorem ampKernel_conj {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    ampKernel p 1 B (conj ξ) = conj (ampKernel p (-1) B ξ) := by
  simp only [ampKernel, map_add]
  rw [binomSeries_conj hB, expSeries_conj hB,
    segConv_conj (binomSeries_conj hB) (expSeries_conj hB)]

/-- Symmetry (7.6): `T_-(ξ) = conj T_+(conj ξ)` when `B` is real on the real line. -/
theorem ampT_conj {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (conj ζ) = conj (B ζ)) (ξ : ℂ) :
    ampT p (-1) B ξ = conj (ampT p 1 B (conj ξ)) := by
  have h : ∀ t : ℝ, (((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p 1 B (t * conj ξ) =
      conj ((((1 - t) ^ (2 / p - 1) : ℝ) : ℂ) * ampKernel p (-1) B (t * ξ)) := by
    intro t
    have h1 : (t : ℂ) * conj ξ = conj (t * ξ) := by simp
    rw [h1, ampKernel_conj hB, map_mul, conj_ofReal]
  simp only [ampT, h]
  rw [map_add, map_one, map_mul, conj_conj, conj_intervalIntegral_zero_one]
  simp only [conj_conj]

/-- `T_+` is real on the imaginary axis when `B` is even and real on the real line
(consequence of (7.6)). -/
theorem ampT_imaginaryAxis_im {p : ℝ} {B : ℂ → ℂ} (hB : ∀ ζ, B (-ζ) = B ζ)
    (hB' : ∀ ζ, B (conj ζ) = conj (B ζ)) (s : ℝ) : (ampT p 1 B (I * s)).im = 0 := by
  have h := ampT_conj (p := p) hB' (-(I * s))
  rw [← ampT_neg hB, neg_neg] at h
  have hc : conj (-(I * (s : ℂ))) = I * s := by simp
  rw [hc] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-! ### Convolution bounds (7.8) -/

/-- A star-shaped set with respect to `0`, for segments parametrized by `t ∈ [0, 1]`. -/
def IsSegmentStar (S : Set ℂ) : Prop := ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) * ξ ∈ S

/-- The first bound of (7.8): if `‖B ξ‖ ≤ C e^{w(ξ)}` on a star-shaped set `S` with a weight
satisfying `w(tξ) + w((1-t)ξ) ≤ w(ξ)` (e.g. `w = a |Re ξ|` or `w = a ‖ξ‖`, `a ≥ 0`), then
`‖B^{*(n+1)}(ξ)‖ ≤ C^{n+1} e^{w(ξ)} ‖ξ‖^n / n!`. -/
theorem norm_convPow_le {B : ℂ → ℂ} {S : Set ℂ} {w : ℂ → ℝ} {C : ℝ} (hS : IsSegmentStar S)
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    (hC : 0 ≤ C) (hB : ∀ ξ ∈ S, ‖B ξ‖ ≤ C * Real.exp (w ξ)) (n : ℕ) :
    ∀ ξ ∈ S, ‖convPow B n ξ‖ ≤ C ^ (n + 1) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial := by
  induction n with
  | zero => intro ξ hξ; simpa [convPow] using hB ξ hξ
  | succ n ih =>
    intro ξ hξ
    have key : ∀ t ∈ Ioc (0 : ℝ) 1, ‖convPow B n (t * ξ) * B ((1 - t) * ξ)‖ ≤
        C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial * t ^ n := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have hmem1 : (t : ℂ) * ξ ∈ S := hS ξ hξ t ht0 ht.2
      have hmem2 : (1 - (t : ℂ)) * ξ ∈ S := by
        have := hS ξ hξ (1 - t) (by linarith [ht.2]) (by linarith)
        simpa using this
      have h1 := ih _ hmem1
      have h2 := hB _ hmem2
      have hwt := hw ξ hξ t ht0 ht.2
      have hn1 : ‖(t : ℂ) * ξ‖ = t * ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      rw [norm_mul]
      calc ‖convPow B n (t * ξ)‖ * ‖B ((1 - t) * ξ)‖
          ≤ (C ^ (n + 1) * Real.exp (w (t * ξ)) * ‖(t : ℂ) * ξ‖ ^ n / n.factorial) *
              (C * Real.exp (w ((1 - t) * ξ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C ^ (n + 2) * Real.exp (w (t * ξ) + w ((1 - t) * ξ)) * ‖ξ‖ ^ n /
              n.factorial * t ^ n := by
            rw [hn1, Real.exp_add, mul_pow]; ring
        _ ≤ C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial * t ^ n := by
            gcongr
    have hint : ‖∫ t in (0 : ℝ)..1, convPow B n (t * ξ) * B ((1 - t) * ξ)‖ ≤
        ∫ t in (0 : ℝ)..1, C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial * t ^ n :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun t ht ↦ key t ht)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hint
    simp only [convPow, segConv, norm_mul]
    calc ‖ξ‖ * ‖∫ t in (0 : ℝ)..1, convPow B n (t * ξ) * B ((1 - t) * ξ)‖
        ≤ ‖ξ‖ * (C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ n / n.factorial *
            ((1 ^ (n + 1) - 0 ^ (n + 1)) / (n + 1))) := by gcongr
      _ = C ^ (n + 1 + 1) * Real.exp (w ξ) * ‖ξ‖ ^ (n + 1) / (n + 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- The second bound of (7.8): if `‖B₁ ξ‖ ≤ C ‖ξ‖ e^{w(ξ)}` on a star-shaped set, then
`‖B₁^{*(n+1)}(ξ)‖ ≤ C^{n+1} e^{w(ξ)} ‖ξ‖^{2n+1} / (2n+1)!`. -/
theorem norm_convPow_le_of_linear {B₁ : ℂ → ℂ} {S : Set ℂ} {w : ℂ → ℝ} {C : ℝ}
    (hS : IsSegmentStar S)
    (hw : ∀ ξ ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → w (t * ξ) + w ((1 - t) * ξ) ≤ w ξ)
    (hC : 0 ≤ C) (hB : ∀ ξ ∈ S, ‖B₁ ξ‖ ≤ C * ‖ξ‖ * Real.exp (w ξ)) (n : ℕ) :
    ∀ ξ ∈ S, ‖convPow B₁ n ξ‖ ≤
      C ^ (n + 1) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 1) / (2 * n + 1).factorial := by
  induction n with
  | zero => intro ξ hξ; have := hB ξ hξ; simp only [zero_add, pow_one, mul_zero,
      Nat.factorial_one, Nat.cast_one, div_one, convPow]; linarith
  | succ n ih =>
    intro ξ hξ
    have key : ∀ t ∈ Ioc (0 : ℝ) 1, ‖convPow B₁ n (t * ξ) * B₁ ((1 - t) * ξ)‖ ≤
        C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 2) / (2 * n + 1).factorial *
          (t ^ (2 * n + 1) - t ^ (2 * n + 2)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
      have hmem1 : (t : ℂ) * ξ ∈ S := hS ξ hξ t ht0 ht.2
      have hmem2 : (1 - (t : ℂ)) * ξ ∈ S := by
        have := hS ξ hξ (1 - t) ht1 (by linarith)
        simpa using this
      have h1 := ih _ hmem1
      have h2 := hB _ hmem2
      have hwt := hw ξ hξ t ht0 ht.2
      have hn1 : ‖(t : ℂ) * ξ‖ = t * ‖ξ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      have hn2 : ‖(1 - (t : ℂ)) * ξ‖ = (1 - t) * ‖ξ‖ := by
        have : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [norm_mul, this, Complex.norm_real, Real.norm_of_nonneg ht1]
      rw [norm_mul]
      calc ‖convPow B₁ n (t * ξ)‖ * ‖B₁ ((1 - t) * ξ)‖
          ≤ (C ^ (n + 1) * Real.exp (w (t * ξ)) * ‖(t : ℂ) * ξ‖ ^ (2 * n + 1) /
              (2 * n + 1).factorial) *
              (C * ‖(1 - (t : ℂ)) * ξ‖ * Real.exp (w ((1 - t) * ξ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = C ^ (n + 2) * Real.exp (w (t * ξ) + w ((1 - t) * ξ)) * ‖ξ‖ ^ (2 * n + 2) /
              (2 * n + 1).factorial * (t ^ (2 * n + 1) - t ^ (2 * n + 2)) := by
            rw [hn1, hn2, Real.exp_add, mul_pow]; ring
        _ ≤ C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 2) / (2 * n + 1).factorial *
              (t ^ (2 * n + 1) - t ^ (2 * n + 2)) := by
            have : 0 ≤ t ^ (2 * n + 1) - t ^ (2 * n + 2) := by
              have : t ^ (2 * n + 2) = t ^ (2 * n + 1) * t := by ring
              rw [this]; nlinarith [pow_nonneg ht0 (2 * n + 1)]
            gcongr
    have hint : ‖∫ t in (0 : ℝ)..1, convPow B₁ n (t * ξ) * B₁ ((1 - t) * ξ)‖ ≤
        ∫ t in (0 : ℝ)..1, C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 2) /
          (2 * n + 1).factorial * (t ^ (2 * n + 1) - t ^ (2 * n + 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun t ht ↦ key t ht)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow] at hint
    simp only [convPow, segConv, norm_mul]
    calc ‖ξ‖ * ‖∫ t in (0 : ℝ)..1, convPow B₁ n (t * ξ) * B₁ ((1 - t) * ξ)‖
        ≤ ‖ξ‖ * (C ^ (n + 2) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * n + 2) / (2 * n + 1).factorial *
            ((1 ^ (2 * n + 1 + 1) - 0 ^ (2 * n + 1 + 1)) / (↑(2 * n + 1) + 1) -
              (1 ^ (2 * n + 2 + 1) - 0 ^ (2 * n + 2 + 1)) / (↑(2 * n + 2) + 1))) := by
          gcongr
      _ = C ^ (n + 1 + 1) * Real.exp (w ξ) * ‖ξ‖ ^ (2 * (n + 1) + 1) /
            (2 * (n + 1) + 1).factorial := by
        have hf : ((2 * (n + 1) + 1).factorial : ℝ) =
            (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by ring, Nat.factorial_succ,
            Nat.factorial_succ]
          push_cast
          ring
        rw [hf]
        push_cast
        field_simp
        ring

end PWExtremals
