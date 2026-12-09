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
* `PWExtremals.upperHalfPlane`: `{z : ℂ | 0 < z.im}` as a subset of `ℂ`, with the topological
  facts used throughout: `isOpen_upperHalfPlane`, `convex_upperHalfPlane`,
  `isPreconnected_upperHalfPlane`, `ofReal_mul_I_mem_upperHalfPlane`,
  `nhdsWithin_upperHalfPlane_neBot` (every real point is approached from `ℍ`),
  `tendsto_ofReal_mul_I_nhdsWithin` (`iε → 0` inside `ℍ`) and
  `tendsto_vertical_of_tendsto_nhdsWithin` (limits from `ℍ` give vertical boundary values).
* `PWExtremals.ZeroEnumeration φ τ`: `τ 0 = 0` and `τ 1 < τ 2 < ⋯` lists the positive zeros.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The open upper half-plane, as a subset of `ℂ`. -/
def upperHalfPlane : Set ℂ := {z | 0 < z.im}

/-- The upper half-plane is open. -/
theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_im

/-- The upper half-plane is convex. -/
theorem convex_upperHalfPlane : Convex ℝ upperHalfPlane :=
  convex_halfSpace_im_gt 0

/-- The upper half-plane is preconnected. -/
theorem isPreconnected_upperHalfPlane : IsPreconnected upperHalfPlane :=
  convex_upperHalfPlane.isPreconnected

/-- The point `iε`, `ε > 0`, lies in `ℍ`. -/
theorem ofReal_mul_I_mem_upperHalfPlane {ε : ℝ} (hε : 0 < ε) :
    (ε : ℂ) * I ∈ upperHalfPlane := by
  change 0 < ((ε : ℂ) * I).im
  simpa using hε

/-- Every real point is approached from `ℍ`: `𝓝[ℍ] x ≠ ⊥`. -/
theorem nhdsWithin_upperHalfPlane_neBot (x : ℝ) : (𝓝[upperHalfPlane] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp ?_
  have h : closure upperHalfPlane = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h]
  simp

/-- `𝓝[ℍ] 0 ≠ ⊥`. -/
theorem nhdsWithin_upperHalfPlane_zero_neBot : (𝓝[upperHalfPlane] (0 : ℂ)).NeBot := by
  simpa using nhdsWithin_upperHalfPlane_neBot 0

/-- The curve `ε ↦ iε` tends to `0` inside `ℍ`. -/
theorem tendsto_ofReal_mul_I_nhdsWithin :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * I) (𝓝[>] 0) (𝓝[upperHalfPlane] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε ↦ ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ ↦ (ε : ℂ) * I := by fun_prop
    simpa using this.tendsto 0
  · exact ofReal_mul_I_mem_upperHalfPlane hε

/-- The vertical segment `y ↦ x + iy` tends to the real point `x` inside `ℍ` as `y → 0⁺`. -/
theorem tendsto_add_ofReal_mul_I_nhdsWithin (x : ℝ) :
    Tendsto (fun y : ℝ ↦ (x : ℂ) + y * I) (𝓝[>] 0) (𝓝[upperHalfPlane] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun y : ℝ ↦ (x : ℂ) + y * I := by fun_prop
    simpa using this.tendsto 0
  · change 0 < ((x : ℂ) + y * I).im
    simpa using hy

/-- A limit of `F` at a real point `x` from `ℍ` is also its vertical boundary value:
`F(x + iy) → c` as `y → 0⁺`. This turns the limits `Tendsto F (𝓝[ℍ] x)` of groups B and C into
the vertical boundary values used in §5. -/
theorem tendsto_vertical_of_tendsto_nhdsWithin {α : Type*} [TopologicalSpace α] {F : ℂ → α}
    {x : ℝ} {c : α} (h : Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 c)) :
    Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 c) :=
  h.comp (tendsto_add_ofReal_mul_I_nhdsWithin x)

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
