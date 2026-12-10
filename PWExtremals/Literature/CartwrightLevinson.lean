/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Literature.CartwrightLevinsonBounded

/-!
# The Cartwright–Levinson theorem for real functions with real zeros

Proof of the external input `CartwrightLevinsonInput` (`SimpleZeros`; B. Ya. Levin, *Lectures on
entire functions*, Lecture 17, the paper's [Levin, p. 129]) in the form used for (2.7)
`eq:LC`: if `p > 0` and `f ∈ PW^p` is real on `ℝ`, with `f 0 = 1`, real simple zeros and exact
type `π`, then `n_±(R) / R → 1`.

The general Cartwright–Levinson theorem is not formalized. For real zeros a direct argument is
available, split over four files (helpers in `PWExtremals.LiteratureCartwrightAux`).

1. `CartwrightLevinsonBounded`: `f` is bounded on `ℝ` (`exists_bound_of_realZeros`, the
   Plancherel–Pólya theorem for functions with real zeros). The power `Q = f^p` is holomorphic
   on the upper half-plane `ℍ`; Phragmén–Lindelöf applied to the horizontal integrals
   `∫_{-a}^{a} Q(z + t) dt`, a Cauchy estimate and an average bound `f` on `Im z = 2`.
2. `CartwrightLevinsonPick`: with `|f| ≤ M` on `ℝ` and `L = log f` on `ℍ`, the function
   `N = π z - i L + i log M` is a Pick function (`upperGrowth`), so
   `N = a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ` (`herglotzRepresentationInput_holds`), and the
   exact type gives `b = 0`. Hence `N(x₂ + iy) - N(x₁ + iy) = o(y)` for `|x₁|, |x₂| ≤ c y`.
3. `CartwrightLevinsonPoisson`: the imaginary part of Hadamard's partial fractions
   (`hadamardPartialFractionInput_holds`), integrated over a horizontal segment, gives
   `∑_t (arctan ((b - t)/y) - arctan ((a - t)/y)) = Im L(a + iy) - Im L(b + iy)`, the sum over
   the zeros `t`. By 2 this is `π (b - a) + o(y)`.
4. `CartwrightLevinsonCount`: a set whose Poisson sums are `π (b - a) + o(y)` has density `1`
   (an elementary Tauberian argument with the heights `δ²R` and `δR`).

## Main results

* `cartwrightLevinsonInput_holds`: `CartwrightLevinsonInput` holds.
* `LiteratureCartwrightAux.cartwrightLevinson_of_bounded`: the same conclusion from a bound
  for `f` on `ℝ` (this is all that the extremal functions need, by `IsExtremal.norm_le_one`).
* `LiteratureCartwrightAux.exists_bound_of_realZeros`: `f ∈ PW^p` with `f 0 = 1` and real zeros
  is bounded on `ℝ`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

open LiteratureCartwrightAux in
/-- The Cartwright–Levinson input `CartwrightLevinsonInput` holds unconditionally: for `p > 0`
and `f ∈ PW^p` real on `ℝ`, with `f 0 = 1`, real simple zeros and exact type `π`
(no dilation `f(c ·)`, `c > 1`, lies in `PW^p`), `n_±(R) / R → 1`. Proof: `f` is bounded on `ℝ`
(`exists_bound_of_realZeros`), and the bounded case is `cartwrightLevinson_of_bounded`. -/
theorem cartwrightLevinsonInput_holds : CartwrightLevinsonInput := by
  intro p hp f hf h0 hreal hZ hc
  obtain ⟨M, hM⟩ := exists_bound_of_realZeros hp hf h0 hZ
  exact cartwrightLevinson_of_bounded hf h0 hreal hZ hc hM

end PWExtremals
