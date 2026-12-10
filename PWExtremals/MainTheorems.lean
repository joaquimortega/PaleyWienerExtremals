/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import PWExtremals.Monotonicity
public import PWExtremals.FourierContinuation
public import PWExtremals.ZeroExpansion

/-!
# The main theorems

The four main results of *Paley–Wiener extremals via conformal maps*, stated as propositions,
and the reductions of each of them to the external inputs and to the module statements.

* `Theorem11`: for every `p > 0` the extremal function `φ_p` is unique (Theorem 1.1).
* `Theorem12`: `p ↦ 𝓜_p` is `C¹`, equation (1.6) holds with a negative right-hand side, and
  `p ↦ p 𝓜_p` is strictly increasing (Theorem 1.2).
* `Theorem13`: cosine representation and analytic continuation of `φ̂_p` (Theorem 1.3).
* `Theorem14`: the odd zero expansion and its domain of convergence (Theorem 1.4), with the
  corrections recorded in the notebook (strict positivity for `2/p ≥ 2`, the case `p = 2`).

The propositions are frozen. Comparator (`comparator.json`) checks that the generated
standalone file proves the main theorems with the same statements and the standard axioms.
-/

@[expose] public noncomputable section

namespace PWExtremals

/-- Theorem 1.1 (`thm:uniqueness`): for every `p > 0` there is a unique extremal function. -/
def Theorem11 : Prop :=
  ∀ p : ℝ, 0 < p → UniqueExtremal p

/-- Theorem 1.2 (`thm:monotonicity`), in the form `MonotonicityStatement`. -/
def Theorem12 : Prop :=
  MonotonicityStatement

/-- Theorem 1.3 (`thm:analyticity`), for every `p > 0` and every extremal function. -/
def Theorem13 : Prop :=
  ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → AnalyticityStatement p φ

/-- Theorem 1.4 (`thm:radius`), for every `p > 0`. -/
def Theorem14 : Prop :=
  ∀ p : ℝ, 0 < p → ZeroExpansionStatement p

/-- Theorem 1.1 from the literature inputs (existence for every `p > 0`, uniqueness for
`p ≥ 1` [LevinLubinsky], the classification of the automorphisms of `ℍ`) and the conformal data
of §3 for `0 < p < 1`. -/
theorem theorem11_of_inputs
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hlt : ∀ p : ℝ, 0 < p → p < 1 → ConformalDataStatement p)
    (hE : ConformalEquivalenceInput) : Theorem11 :=
  fun p hp ↦ uniqueExtremal_of_inputs hp (hex p hp) (hge p) (hlt p hp) hE

/-- Theorem 1.2 from Lemma 5.1 (`MassDerivativeStatement`) and the positivity of
`∫ |φ_p|^p log |φ_p| + 𝓜_p / p` proved in §5.2–5.3 (`EntropyPositivityStatement`). -/
theorem theorem12_of_statements (hmass : MassDerivativeStatement)
    (hent : ∀ p : ℝ, 0 < p → EntropyPositivityStatement p) : Theorem12 :=
  Monotonicity.monotonicity_of_massDerivative hmass hent

end PWExtremals
