/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Paley–Wiener spaces and the point-evaluation extremal problem

This file fixes the objects of the paper *Paley–Wiener extremals via conformal maps*.

* `PWExtremals.HasExpTypeLE f σ`: `f` is entire of exponential type at most `σ`.
* `PWExtremals.PW p`: the Paley–Wiener class `PW^p`, entire functions of exponential type at
  most `π` whose restriction to `ℝ` has `∫ |f|^p < ∞`. For `0 < p < 1` this is not a normed
  space; only the class matters here.
* `PWExtremals.lpMass p f = ∫_ℝ |f(x)|^p dx`.
* `PWExtremals.extremalValue p`: the constant `𝓜_p` of the paper, an infimum over the
  admissible class `{f ∈ PW^p : f 0 = 1}`.
* `PWExtremals.IsExtremal p φ`: `φ` is admissible and minimizes `lpMass p`.
* `PWExtremals.upperHalfPlane`: `{z : ℂ | 0 < z.im}` as a subset of `ℂ`.
* `PWExtremals.ZeroEnumeration φ τ`: `τ 0 = 0` and `τ 1 < τ 2 < ⋯` lists the positive zeros.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The open upper half-plane, as a subset of `ℂ`. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- `f` is an entire function of exponential type at most `σ`. -/
def HasExpTypeLE (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  Differentiable ℂ f ∧ ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp ((σ + ε) * ‖z‖)

/-- The `L^p` mass `∫_ℝ |f(x)|^p dx` of the restriction of `f` to the real line. -/
def lpMass (p : ℝ) (f : ℂ → ℂ) : ℝ := ∫ x : ℝ, ‖f (x : ℂ)‖ ^ p

/-- The Paley–Wiener class `PW^p`: entire functions of exponential type at most `π`
whose restriction to `ℝ` has finite `L^p` mass. -/
def PW (p : ℝ) : Set (ℂ → ℂ) :=
  {f | HasExpTypeLE f Real.pi ∧ Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ p)}

/-- The admissible class of the extremal problem: `f ∈ PW^p` with `f 0 = 1`. -/
def Admissible (p : ℝ) : Set (ℂ → ℂ) := {f | f ∈ PW p ∧ f 0 = 1}

/-- The extremal constant `𝓜_p = inf {‖f‖_p^p : f ∈ PW^p, f 0 = 1}`. -/
def extremalValue (p : ℝ) : ℝ := sInf (lpMass p '' Admissible p)

/-- `φ` is an extremal function (a minimizer) of the point-evaluation problem in `PW^p`. -/
def IsExtremal (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  φ ∈ Admissible p ∧ ∀ f ∈ Admissible p, lpMass p φ ≤ lpMass p f

/-- The zero set of a function. -/
def zeroSet (φ : ℂ → ℂ) : Set ℂ := {z | φ z = 0}

/-- `τ` enumerates the positive real zeros of `φ` in increasing order, with the paper's
convention `τ 0 = 0`. The indices `n ≥ 1` carry the zeros `τ_n`. -/
structure ZeroEnumeration (φ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop where
  zero_eq : τ 0 = 0
  strictMono : StrictMono τ
  isZero : ∀ n, 1 ≤ n → φ (τ n : ℂ) = 0
  surj : ∀ t : ℝ, 0 < t → φ (t : ℂ) = 0 → ∃ n, 1 ≤ n ∧ τ n = t

/-- The reference sequence `n + 1/p - 1/2` for the positive zeros. -/
def referenceZero (p : ℝ) (n : ℕ) : ℝ := n + 1 / p - 1 / 2

end PWExtremals
