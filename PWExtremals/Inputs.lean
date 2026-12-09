/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Basic

/-!
# Shared external inputs

Classical theorems that Mathlib does not have and that several groups of modules use. As every
`...Input`, they are never assumed globally: a theorem or statement that needs one takes it as
an explicit hypothesis.

* `HerglotzRepresentationInput`: the Herglotz–Nevanlinna representation of Pick functions
  (used in `CorrectionLimit` for Lemma 5.2 and in `ZeroExpansion` for §9).
* `SchwarzReflectionInput`: the Schwarz reflection principle (used in `PhaseMap` for §6.2 and in
  the plans of `Positivity` and `ZeroExpansion`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- External input: the Herglotz (Nevanlinna) representation of Pick functions
[Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, AMS 2014, §3.4,
Thm. 3.20] (in the 1st ed., GSM 99, Thm. 3.20 is only the case `|F z| ≤ M / Im z`). Teschl
assumes `F(ℍ) ⊆ ℍ`; if `Im F` vanishes somewhere, `F` is a real constant (take `b = 0`,
`μ = 0`). Every holomorphic `F : ℍ → ℂ` with `Im F ≥ 0` has the form
`F(z) = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ(t)` with `a ∈ ℝ`, `b ≥ 0` and a positive Borel
measure `μ` on `ℝ` with `∫ dμ(t)/(1 + t²) < ∞`. Its companion, the Stieltjes inversion
formula, identifies `μ` from the boundary values of `Im F`. -/
def HerglotzRepresentationInput : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlane → (∀ z ∈ upperHalfPlane, 0 ≤ (F z).im) →
    ∃ (a b : ℝ) (μ : Measure ℝ), 0 ≤ b ∧ Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ ∧
      ∀ z ∈ upperHalfPlane,
        F z = a + b * z + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ

/-- External input: the Schwarz reflection principle [Ahlfors, *Complex Analysis*, §4.6.5].
If `U` is open and symmetric about `ℝ`, `f` is holomorphic on `U ∩ ℍ`, continuous on
`U ∩ {Im z ≥ 0}` and real on `U ∩ ℝ`, then `f` extended by `z ↦ conj (f (conj z))` is holomorphic
on `U`. (Provable from Mathlib's Morera theorem on discs, `Complex.IsConservativeOn.isExactOn_ball`;
the reflection in `iℝ` is the rotated case.) -/
def SchwarzReflectionInput : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → (∀ z ∈ U, starRingEnd ℂ z ∈ U) →
    DifferentiableOn ℂ f (U ∩ upperHalfPlane) → ContinuousOn f (U ∩ {z | 0 ≤ z.im}) →
    (∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0) →
    DifferentiableOn ℂ (fun z ↦ if 0 ≤ z.im then f z else starRingEnd ℂ (f (starRingEnd ℂ z))) U

end PWExtremals
