/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.MassDerivative
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Montel's theorem for entire functions from Tau Ceti

Proof of the external input `MontelInput` (Montel's theorem for entire functions, used in the
continuity step of Lemma 5.1 in `MassDerivative`) from Tau Ceti's selection theorem
`TauCeti.montel` with `Ω = univ`. A sequence bounded by a fixed continuous function `B` is
locally bounded (`TauCeti.IsLocallyBoundedOn`), since `B` is bounded on compact sets, and
locally uniform convergence on `univ` is locally uniform convergence.

## Main results

* `montelInput_holds`: `MontelInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Montel's theorem for entire functions, `MontelInput`, holds unconditionally. Proof: Tau
Ceti's `TauCeti.montel` on `Ω = univ`; the bound `‖f k z‖ ≤ B z` with `B` continuous makes the
sequence locally bounded on `univ` (a continuous function is bounded above on a compact set). -/
theorem montelInput_holds : MontelInput := by
  intro f B hB hf hfB
  have hloc : TauCeti.IsLocallyBoundedOn f (univ : Set ℂ) := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K _ hK ↦ ?_
    obtain ⟨C, hC⟩ := hK.bddAbove_image hB.continuousOn
    exact ⟨C, fun k z hz ↦ (hfB k z).trans (hC (mem_image_of_mem B hz))⟩
  obtain ⟨ψ, g, hψ, -, hconv⟩ :=
    TauCeti.montel isOpen_univ (fun k ↦ (hf k).differentiableOn) hloc
  exact ⟨ψ, g, hψ, tendstoLocallyUniformlyOn_univ.mp hconv⟩

end PWExtremals
