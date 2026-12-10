/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Inputs
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# The Schwarz reflection principle from Tau Ceti

Proof of the external input `SchwarzReflectionInput` (Schwarz reflection principle, used in
`PhaseMap` for §6.2 and in `ZeroExpansion` for §9) from the Tau Ceti theorem
`TauCeti.differentiableOn_schwarzReflection_of_symmetric`. The extension
`TauCeti.schwarzReflection f` is, by `TauCeti.schwarzReflection_def`, the function
`z ↦ if 0 ≤ z.im then f z else conj (f (conj z))` of the input, and `U ∩ ℍ` is
`U ∩ {z | 0 < z.im}`; the only bridge needed is that a point of `U` with `z.im = 0` is the real
number `z.re`.

## Main results

* `schwarzReflectionInput_holds`: `SchwarzReflectionInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The Schwarz reflection principle `SchwarzReflectionInput` holds unconditionally. Proof:
Tau Ceti's `TauCeti.differentiableOn_schwarzReflection_of_symmetric`, whose extension
`TauCeti.schwarzReflection f` is the function of the input (`TauCeti.schwarzReflection_def`). -/
theorem schwarzReflectionInput_holds : SchwarzReflectionInput := by
  intro U f hU hconj hdiff hcont hreal
  have hreal' : ∀ z ∈ U, z.im = 0 → (f z).im = 0 := by
    intro z hz hzim
    have hz' : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzim])
    rw [← hz'] at hz ⊢
    exact hreal z.re hz
  have hext : TauCeti.schwarzReflection f =
      fun z ↦ if 0 ≤ z.im then f z else starRingEnd ℂ (f (starRingEnd ℂ z)) :=
    funext (TauCeti.schwarzReflection_def f)
  rw [← hext]
  exact TauCeti.differentiableOn_schwarzReflection_of_symmetric hU hconj hcont hdiff hreal'

end PWExtremals
