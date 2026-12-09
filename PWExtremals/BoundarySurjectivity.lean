/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# Boundary surjectivity of univalent maps (Lemma 3.7)

Lemma 3.7 (`lem:boundary-surjectivity`, tex lines 667–690): if `D ⊊ ℂ` is a simply
connected domain and `F : ℍ → D` is univalent with boundary limits in `∂D` at almost every real
point, then `F(ℍ) = D`.

The proof of the paper composes `F` with a Cayley map and a Riemann map `R : D → 𝔻`, so that
`f = R ∘ F ∘ T` is an inner function with `f(0) = 0`, and compares `Σ |a_n|² = 1` with the
area bound `Σ n |a_n|² ≤ 1`. The Riemann mapping theorem, the Parseval identity for
unimodular boundary values and the area formula for univalent maps of the disc are not in
Mathlib; they are stated here as external inputs. The elementary coefficient argument is proved:

* `coeff_eq_zero_of_hasSum`: if `a 0 = 0`, `Σ ‖a n‖² = 1` and `Σ n ‖a n‖² ≤ 1` (with
  `HasSum`, so that the second series converges), then `a n = 0` for `n ≥ 2` and
  `‖a 1‖ = 1`.
* `eq_mul_of_hasSum`: the corresponding power series is the rotation `z ↦ a 1 * z`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-! ### The coefficient lemma -/

/-- The coefficient step of Lemma 3.7: if `a 0 = 0`, `Σ ‖a n‖² = 1` and `Σ n ‖a n‖² = s ≤ 1`,
then all coefficients of index `n ≥ 2` vanish and `‖a 1‖ = 1`. -/
theorem coeff_eq_zero_of_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0)
    (h1 : HasSum (fun n ↦ ‖a n‖ ^ 2) 1) {s : ℝ}
    (h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2) s) (hs : s ≤ 1) :
    (∀ n, 2 ≤ n → a n = 0) ∧ ‖a 1‖ = 1 := by
  -- the series `Σ (n - 1) ‖a n‖²` has nonnegative terms and sum `s - 1 ≤ 0`
  have hb : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2 - ‖a n‖ ^ 2) (s - 1) := h2.sub h1
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖a n‖ ^ 2 - ‖a n‖ ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [sq_nonneg ‖a n‖]
  have hs1 : s - 1 = 0 := le_antisymm (by linarith) (hb.nonneg hnn)
  rw [hs1] at hb
  have hzero := (hasSum_zero_iff_of_nonneg hnn).1 hb
  have han : ∀ n, 2 ≤ n → a n = 0 := by
    intro n hn
    have h := congr_fun hzero n
    simp only [Pi.zero_apply] at h
    have : (1 : ℝ) < n := by exact_mod_cast hn
    have : ‖a n‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a n‖]
    simpa using this
  refine ⟨han, ?_⟩
  have hsingle : HasSum (fun n ↦ ‖a n‖ ^ 2) (‖a 1‖ ^ 2) := by
    refine hasSum_single 1 fun n hn ↦ ?_
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [h0]
      · exact absurd rfl hn
    · simp [han n h]
  have := h1.unique hsingle
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this.symm)

/-- The power series with the coefficients of `coeff_eq_zero_of_hasSum` is a rotation. -/
theorem eq_mul_of_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0) (h1 : HasSum (fun n ↦ ‖a n‖ ^ 2) 1)
    {s : ℝ} (h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2) s) (hs : s ≤ 1) {z w : ℂ}
    (hz : HasSum (fun n ↦ a n * z ^ n) w) : w = a 1 * z ∧ ‖a 1‖ = 1 := by
  obtain ⟨han, ha1⟩ := coeff_eq_zero_of_hasSum h0 h1 h2 hs
  refine ⟨hz.unique ?_, ha1⟩
  convert hasSum_single (f := fun n ↦ a n * z ^ n) 1 (fun n hn ↦ ?_) using 1
  · simp
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [h0]
      · exact absurd rfl hn
    · simp [han n h]

/-! ### External inputs -/

/-- The `n`-th Taylor coefficient `f^{(n)}(0) / n!` at the origin. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

/-- External input: the Riemann mapping theorem, normalized at a base point
[Ahlfors, *Complex Analysis*, Ch. 6, Thm. 1]. Mathlib only has partial results, as private
lemmas of `Mathlib/Analysis/Complex/RiemannMapping.lean`. -/
def RiemannMappingInput : Prop :=
  ∀ D : Set ℂ, IsOpen D → IsSimplyConnected D → D ≠ univ → ∀ w₀ ∈ D,
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R D ∧ InjOn R D ∧ R '' D = ball 0 1 ∧ R w₀ = 0

/-- External input (Parseval identity for unimodular radial limits): if `f` is holomorphic
on the unit disc, maps it into itself, and `|f(r e^{iθ})| → 1` as `r → 1⁻` for almost every
`θ`, then `Σ |a_n|² = 1` for its Taylor coefficients `a_n`. For an inner function this is
`‖f‖²_{H²} = 1` [Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces*,
§1.1 and §2.4 (sections to be checked)]. It follows from Parseval on
the circles `|z| = r` (Mathlib: `tsum_sq_fourierCoeff`), dominated convergence (`|f| ≤ 1`)
and monotone convergence in `r`. -/
def UnimodularParsevalInput : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (ball 0 1) →
    (∀ᵐ θ : ℝ, Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * exp ((θ : ℂ) * I))‖) (𝓝[<] 1) (𝓝 1)) →
    HasSum (fun n ↦ ‖taylorCoeff f n‖ ^ 2) 1

/-- External input (area formula for univalent maps of `𝔻`, `area f(𝔻) = π Σ n |a_n|²`; not
Gronwall's area theorem, which concerns the exterior class `Σ`): if `f` is holomorphic and
injective on the unit disc and maps it into itself, then `Σ n |a_n|² = area(f(𝔻)) / π ≤ 1`, the
series being convergent [Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent
functions*, §1.3 (sections to be checked)]. Injectivity is essential: `z²` gives
`Σ n |a_n|² = 2`. Mathlib has the injective change of variables formula
(`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`), but not the computation
`∫_𝔻 |f'|² = π Σ n |a_n|²`. -/
def AreaInequalityInput : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
    MapsTo f (ball 0 1) (ball 0 1) →
    ∃ s ≤ 1, HasSum (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeff f n‖ ^ 2) s

/-! ### Lemma 3.7 -/

/-- Lemma 3.7 (`lem:boundary-surjectivity`): let `D ⊊ ℂ` be a simply connected domain and
`F : ℍ → D` univalent. Suppose that for almost every real `x`, `F(z)` tends to a finite point
of `∂D` as `z → x` in `ℍ`. Then `F(ℍ) = D`.
To be proved from `RiemannMappingInput`, `UnimodularParsevalInput`, `AreaInequalityInput`
and `coeff_eq_zero_of_hasSum` (see the module guide). -/
def BoundarySurjectivityStatement : Prop :=
  ∀ (D : Set ℂ) (F : ℂ → ℂ), IsOpen D → IsSimplyConnected D → D ≠ univ →
    DifferentiableOn ℂ F upperHalfPlane → InjOn F upperHalfPlane →
    MapsTo F upperHalfPlane D →
    (∀ᵐ x : ℝ, ∃ w ∈ frontier D, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)) →
    F '' upperHalfPlane = D

end PWExtremals
