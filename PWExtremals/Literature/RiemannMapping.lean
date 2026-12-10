/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.BoundarySurjectivity
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

/-!
# The Riemann mapping theorem from Tau Ceti

Proof of the external input `RiemannMappingInput` (the Riemann mapping theorem normalized at a
base point, used for Lemma 3.7 in `BoundarySurjectivity`) from the Tau Ceti theorem
`TauCeti.exists_isNormalizedRiemannMapOn`: a proper simply connected open subset of `ℂ` has a
holomorphic bijection onto the unit disc sending a prescribed point to `0` (and with positive
derivative there, which the input does not need).

## Main results

* `riemannMappingInput_holds`: `RiemannMappingInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The Riemann mapping theorem `RiemannMappingInput` holds unconditionally. Proof: Tau Ceti's
`TauCeti.exists_isNormalizedRiemannMapOn` gives a normalized Riemann map
(`TauCeti.IsNormalizedRiemannMapOn`), which is holomorphic and injective on `D`, maps `D` onto
the unit disc and sends the base point to `0`. -/
theorem riemannMappingInput_holds : RiemannMappingInput := by
  intro D hD hsc hne w₀ hw₀
  obtain ⟨R, hR⟩ := TauCeti.exists_isNormalizedRiemannMapOn hD hsc hne hw₀
  exact ⟨R, hR.differentiableOn, hR.injOn, hR.image_eq, hR.map_base⟩

end PWExtremals
