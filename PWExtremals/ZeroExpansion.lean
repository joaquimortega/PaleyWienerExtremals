/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# The zero expansion and its domain of convergence (Section 9, Theorem 1.4)

Theorem 1.4 (`thm:radius`, equation (1.8) `eq:zero-expansion`): the positive zeros of `φ_p`
satisfy `τ_n = s_n - ∑_{j ≤ N} a_j s_n^{-2j-1} + O(n^{-2N-3})` with `s_n = n + 1/p - 1/2`,
for unique real `a_j`; the series `∑ a_j w^{2j+1}` has radius `0` unless `2/p ∈ ℤ`, and for
`2/p = N ≥ 2` its coefficients are positive and it converges exactly on `|w| ≤ 2p/(2-p)`.

* `HasZeroExpansion p τ a`: equation (1.8) for every `N`.
* `ZeroExpansionStatement p`: Theorem 1.4 (corrected: `a_j > 0` for `N ≥ 2`, `a = 0` for `p = 2`).
* Integer case: `HerglotzZeroData` is the Herglotz representation of
  `μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` at the points `s_n` (§9). The coefficients are the even
  moments `herglotzCoeff`. The convergence on the boundary circle needs
  `EndpointIntegrabilityStatement`, which the paper does not prove.
* Non-integer case: the expansion comes from the Laplace representation of `ϱ_p` (Lemma 6.5,
  `LaplaceRepresentation`) and `ϱ_p(τ_n) = n` (`PhaseInterpolation`); radius `0` comes from
  `NotAnalyticAtInfinity`, i.e. the "lack of symmetry" of `Σ_p` about `v = π/2`.

Proved here: uniqueness of the coefficients (`ZeroExpansion.hasZeroExpansion_unique`),
positivity of the Herglotz coefficients (`ZeroExpansion.herglotzCoeff_pos`), and the symmetry
lemma `ZeroExpansion.exists_int_of_periodicDomain_symm` (`Σ_p` symmetric about `v = π/2`
forces `2/p ∈ ℤ`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

/-- The truncated odd expansion `s - ∑_{j ≤ N} a_j s^{-2j-1}` of equation (1.8). -/
def oddExpansionPartial (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  s - ∑ j ∈ Finset.range (N + 1), a j * s⁻¹ ^ (2 * j + 1)

/-- Equation (1.8) (`eq:zero-expansion`): for every `N ≥ 0`,
`τ_n = s_n - ∑_{j ≤ N} a_j s_n^{-2j-1} + O(n^{-2N-3})` as `n → ∞`, with
`s_n = referenceZero p n = n + 1/p - 1/2`. -/
def HasZeroExpansion (p : ℝ) (τ : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (fun n : ℕ ↦ τ n - oddExpansionPartial a N (referenceZero p n)) =O[atTop]
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * N + 3))

/-- Theorem 1.4 (`thm:radius`), for the zeros `τ` of an extremal function `φ`:
* there are unique real coefficients `a` with the expansion (1.8);
* if `2/p` is not an integer, the series `∑ a_j w^{2j+1}` has radius of convergence `0`;
* if `2/p = 1` (`p = 2`), all `a_j` vanish;
* if `2/p = N ≥ 2`, all `a_j` are strictly positive and the series converges exactly on the
  closed disc `|w| ≤ 2p/(2-p)` (absolutely on the circle, divergence outside).
The source states `a_j ≥ 0` for every integer `2/p` and leaves `p = 2` (radius `∞`, the
formula `2p/(2-p)` being undefined) implicit; see the notebook. Meaningful for `0 < p`. -/
def ZeroExpansionStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, ∀ τ : ℕ → ℝ, IsExtremal p φ → ZeroEnumeration φ τ →
    (∃! a : ℕ → ℝ, HasZeroExpansion p τ a) ∧
    ∀ a : ℕ → ℝ, HasZeroExpansion p τ a →
      ((∀ N : ℕ, 2 / p ≠ N) →
        ∀ r : ℝ, 0 < r → ¬ Summable (fun j : ℕ ↦ |a j| * r ^ (2 * j + 1))) ∧
      (2 / p = 1 → a = 0) ∧
      (∀ N : ℕ, 2 ≤ N → 2 / p = N →
        (∀ j, 0 < a j) ∧
        Summable (fun j : ℕ ↦ a j * (2 * p / (2 - p)) ^ (2 * j + 1)) ∧
        ∀ r : ℝ, 2 * p / (2 - p) < r → ¬ Summable (fun j : ℕ ↦ a j * r ^ (2 * j + 1)))

/-! ### The integer case `2/p = N` -/

/-- The half-width `c = 1/p - 1/2` of the support of the Herglotz measure of `μ_p`; for
`2/p = N` it equals `(N - 1)/2`, and `1/c = 2p/(2 - p)`. -/
def herglotzHalfWidth (p : ℝ) : ℝ := 1 / p - 1 / 2

/-- The Laurent coefficients `a_j = π⁻¹ ∫_{-c}^{c} x^{2j} m(x) dx` of
`z - μ(z) = -π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx = ∑_j a_j z^{-2j-1}` (`m` even). -/
def herglotzCoeff (c : ℝ) (m : ℝ → ℝ) (j : ℕ) : ℝ :=
  1 / Real.pi * ∫ x in (-c)..c, x ^ (2 * j) * m x

/-- Section 9, case `2/p ∈ ℤ`: the Herglotz representation
`μ_p(z) = z + π⁻¹ ∫_{-c}^{c} Im μ_p(x)/(x - z) dx` of the univalent self-map
`μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` of `ℍ`, evaluated at `z = s_n`, where `μ_p(s_n) = τ_n`.
Here `m = Im μ_p(· + i0)` on `[-c, c]`, `c = 1/p - 1/2`: continuous, even, positive inside.
(The source's second, even-reduced formula drops a factor `2`; see the notebook.) -/
structure HerglotzZeroData (p : ℝ) (τ : ℕ → ℝ) (m : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn m (Icc (-herglotzHalfWidth p) (herglotzHalfWidth p))
  even : ∀ x : ℝ, m (-x) = m x
  pos : ∀ x ∈ Ioo (-herglotzHalfWidth p) (herglotzHalfWidth p), 0 < m x
  eq : ∀ n : ℕ, 1 ≤ n → τ n = referenceZero p n +
    1 / Real.pi * ∫ x in (-herglotzHalfWidth p)..(herglotzHalfWidth p),
      m x / (x - referenceZero p n)

/-- External input (Herglotz–Nevanlinna representation, [Teschl, Thm 3.20]): a holomorphic
self-map of the closed upper half-plane is `a + b z + ∫ (1/(t - z) - t/(1 + t²)) dμ(t)`. The same
statement is `HerglotzRepresentationInput` in `CorrectionLimit` (Group D); proposed for
`Interfaces`. Its companion, the Stieltjes inversion formula, is used to identify `μ`. -/
def NevanlinnaRepresentationInput : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlane → (∀ z ∈ upperHalfPlane, 0 ≤ (F z).im) →
    ∃ (a b : ℝ) (μ : Measure ℝ), 0 ≤ b ∧ Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ ∧
      ∀ z ∈ upperHalfPlane,
        F z = a + b * z + ∫ t, (1 / ((t : ℂ) - z) - (t : ℂ) / (1 + (t : ℂ) ^ 2)) ∂μ

/-- Boundary correspondence for a map `F` on `ℍ` (Carathéodory-type): if `F(x + iy) → w` as
`y → 0⁺` and `F(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. For `F = Ψ_p` it complements
Theorem 3.7 and the boundary curves (Groups B–C); for `F = Υ_p` it is the periodic analogue. -/
def HasBoundaryCorrespondence (F : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (w : ℂ), Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 w) →
    ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
      Tendsto (fun k ↦ F (z k)) atTop (𝓝 w) → Tendsto z atTop (𝓝 (x : ℂ))

/-- Section 9, case `2/p = N`: the zeros of the extremal have a Herglotz representation,
through `μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)`, a univalent self-map of `ℍ` because
`Σ_p ⊆ Δ_p` (Group C, `periodicDomain_subset_imageDomain_iff`). The proof also uses Schwarz
reflection, the Stieltjes inversion formula and the boundary behaviour of `Υ_p` at the real
axis (the analogue of Group C's `BoundaryArcStatement` for `Υ_p`), which are not all listed;
see the guide. -/
def IntegerCaseHerglotzStatement (p : ℝ) : Prop :=
  ∀ (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ), 0 < p → (∃ N : ℕ, 2 / p = N) →
    IsExtremal p φ → UniqueExtremal p → ZeroEnumeration φ τ →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → periodicDomain p ⊆ imageDomain p →
    HasBoundaryCorrespondence (shiftedMap p W) → HasBoundaryCorrespondence Υ →
    NevanlinnaRepresentationInput →
    ∃ m : ℝ → ℝ, HerglotzZeroData p τ m

/-- Convergence of the zero series on the boundary circle `|w| = 2p/(2-p)` is equivalent to
`∫_{-c}^{c} m(x)/(c - x) dx < ∞`. The source asserts the closed disc without proof; the local
behaviour `m(c - t) ≍ t^{1-p}` (`p < 1`) and `m(c - t) ≍ log⁻²(1/t)` (`p = 1`) suggests it is
true. A gap in the source, recorded in the notebook. -/
def EndpointIntegrabilityStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, ∀ τ : ℕ → ℝ, ∀ m : ℝ → ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) →
    IsExtremal p φ → ZeroEnumeration φ τ → HerglotzZeroData p τ m →
      IntegrableOn (fun x ↦ m x / (herglotzHalfWidth p - x))
        (Ioo (-herglotzHalfWidth p) (herglotzHalfWidth p))

/-- The Herglotz data give the expansion (1.8) with the moments as coefficients (geometric
expansion of `1/(x - s)`, the odd moments vanish since `m` is even); the identity holds with
a convergent series for every `n ≥ 1`. Formalizable now. -/
def HerglotzExpansionStatement : Prop :=
  ∀ p : ℝ, ∀ τ : ℕ → ℝ, ∀ m : ℝ → ℝ, 0 < p → p ≤ 2 → HerglotzZeroData p τ m →
    HasZeroExpansion p τ (herglotzCoeff (herglotzHalfWidth p) m)

/-- Domain of convergence of the moment series `∑ a_j w^{2j+1}`,
`a_j = π⁻¹ ∫_{-c}^{c} x^{2j} m` with `m ≥ 0` even, continuous and positive inside:
absolute convergence for `|w| < 1/c`, divergence for `|w| > 1/c`, and convergence at
`|w| = 1/c` if and only if `∫ m(x)/(c - x) dx < ∞`. Formalizable now. -/
def HerglotzRadiusStatement : Prop :=
  ∀ c : ℝ, ∀ m : ℝ → ℝ, 0 < c → ContinuousOn m (Icc (-c) c) → (∀ x, m (-x) = m x) →
    (∀ x ∈ Ioo (-c) c, 0 < m x) →
    (∀ r : ℝ, 0 ≤ r → r < 1 / c →
      Summable (fun j : ℕ ↦ herglotzCoeff c m j * r ^ (2 * j + 1))) ∧
    (∀ r : ℝ, 1 / c < r → ¬ Summable (fun j : ℕ ↦ herglotzCoeff c m j * r ^ (2 * j + 1))) ∧
    (Summable (fun j : ℕ ↦ herglotzCoeff c m j * (1 / c) ^ (2 * j + 1)) ↔
      IntegrableOn (fun x ↦ m x / (c - x)) (Ioo (-c) c))

/-! ### The non-integer case -/

/-- `ϱ_p(τ_n) = n` for all large `n` (abstract of the paper, §6). The boundary values of
`ϱ_p = Υ_p⁻¹ ∘ Ψ_p` on `(a_p, ∞)` are given by the analytic continuation, which the Laplace
representation provides; `IsPhaseMap` only covers points of `ℍ`. Supplied by
`PhaseContinuationStatement` (`PhaseMap`, Group D). -/
def PhaseInterpolation (ρ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ρ (τ n : ℂ) = n

/-- `ϱ_p` is real on the ray `(a, ∞)` (§6: "`ϱ_p` is real on the real line"). -/
def PhaseRealOnRay (ρ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ x : ℝ, a < x → (ρ (x : ℂ)).im = 0

/-- `ϱ_p(z) - z - 1/2 + 1/p` is not, on any ray `(R, ∞)`, the restriction of a function
holomorphic at `∞` given by a convergent series `∑ ℓ_k z^{-k-1}`. -/
def NotAnalyticAtInfinity (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ¬ ∃ (R : ℝ) (ℓ : ℕ → ℂ), 0 < R ∧ Summable (fun k : ℕ ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) ∧
    ∀ x : ℝ, max a R < x →
      ρ (x : ℂ) = x + 1 / 2 - 1 / p + ∑' k : ℕ, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)

/-- Section 9, case `2/p ∉ ℤ`, existence: repeated integration by parts (Watson's lemma) in
the Laplace representation of `ϱ_p` gives `s_n = τ_n + ∑_j b_j τ_n^{-2j-1} + O(τ_n^{-2N-3})`
with `b_j = B^{(2j)}(0)` (only even derivatives, `B` being even), and reverting this odd
expansion gives (1.8). Formalizable now. -/
def LaplaceExpansionStatement : Prop :=
  ∀ p a : ℝ, ∀ ρ : ℂ → ℂ, ∀ τ : ℕ → ℝ, 0 < p → LaplaceRepresentation p a ρ →
    PhaseRealOnRay ρ a → PhaseInterpolation ρ τ → Tendsto τ atTop atTop →
      ∃ c : ℕ → ℝ, HasZeroExpansion p τ c

/-- Section 9, case `2/p ∉ ℤ`, radius `0`: if the zero series had a positive radius, then so
would the reverted series in powers of `1/τ` (analytic inverse function theorem), whose
coefficients are `B^{(2j)}(0)`; then `B` would be entire of exponential type (identity theorem
in the strip) and `ϱ_p - z - 1/2 + 1/p` would be holomorphic at `∞`. Formalizable now. -/
def LaplaceRadiusStatement : Prop :=
  ∀ p a : ℝ, ∀ ρ : ℂ → ℂ, ∀ τ : ℕ → ℝ, 0 < p → LaplaceRepresentation p a ρ →
    PhaseRealOnRay ρ a → PhaseInterpolation ρ τ → Tendsto τ atTop atTop →
    NotAnalyticAtInfinity p a ρ → ∀ c : ℕ → ℝ, HasZeroExpansion p τ c →
      ∀ r : ℝ, 0 < r → ¬ Summable (fun j : ℕ ↦ |c j| * r ^ (2 * j + 1))

/-- Section 9, "by lack of symmetry, `ϱ_p` is not analytic in any domain `|z| > R`" (case
`2/p ∉ ℤ`). Proof: an expansion at `∞` has real odd coefficients, so `Re ϱ_p(iy) = 1/2 - 1/p`
for large `y`; since `Im Ψ_p(iy) = π/2` (equation (4.4)), `Υ_p` maps the line
`Re z = 1/2 - 1/p` into `Im w = π/2`, so `Σ_p = Υ_p(ℍ)` is symmetric about `v = π/2`, which
forces `2/p ∈ ℤ` (`ZeroExpansion.exists_int_of_periodicDomain_symm`). The set
`{Re z ≥ 0, Im z > 0, |z| > a}` is contained in the domain of `ϱ_p` (§6.2, Lemma 6.3).
The hypotheses match the package `PhaseContinuationStatement` of `PhaseMap` (Group D). -/
def PhaseNotAnalyticStatement (p : ℝ) : Prop :=
  ∀ (φ W Υ ρ : ℂ → ℂ) (Ω : Set ℂ) (a : ℝ), 0 < p → (∀ N : ℕ, 2 / p ≠ N) →
    IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
    (∀ y : ℝ, 0 < y → (shiftedMap p W (y * I)).im = Real.pi / 2) →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ Ω →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ Ω →
    LaplaceRepresentation p a ρ → PhaseRealOnRay ρ a → NotAnalyticAtInfinity p a ρ

namespace ZeroExpansion

/-- Eventually `0 < s_n`. -/
theorem eventually_referenceZero_pos (p : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < referenceZero p n := by
  filter_upwards [eventually_ge_atTop (⌈|1 / p - 1 / 2|⌉₊ + 1)] with n hn
  have h1 : ((⌈|1 / p - 1 / 2|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Nat.le_ceil |1 / p - 1 / 2|
  have h3 := neg_abs_le (1 / p - 1 / 2)
  push_cast at h1
  unfold referenceZero
  linarith

/-- `n⁻¹ = O(s_n⁻¹)`. -/
theorem inv_isBigO_inv_referenceZero (p : ℝ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (referenceZero p n)⁻¹) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (⌈|1 / p - 1 / 2|⌉₊ + 1)] with n hn
  have h1 : ((⌈|1 / p - 1 / 2|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Nat.le_ceil |1 / p - 1 / 2|
  have h3 := neg_abs_le (1 / p - 1 / 2)
  have h4 := le_abs_self (1 / p - 1 / 2)
  push_cast at h1
  have hn0 : (0 : ℝ) < n := by linarith [abs_nonneg (1 / p - 1 / 2)]
  have hs0 : 0 < referenceZero p n := by unfold referenceZero; linarith
  have hs1 : referenceZero p n ≤ 2 * n := by unfold referenceZero; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0),
    abs_of_pos (inv_pos.2 hs0)]
  calc (n : ℝ)⁻¹ = 2 * (2 * (n : ℝ))⁻¹ := by field_simp
    _ ≤ 2 * (referenceZero p n)⁻¹ := by gcongr

/-- `n^{-(k+2)} = o(n^{-k})`. -/
theorem inv_pow_add_two_isLittleO (k : ℕ) :
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (k + 2)) =o[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ k) := by
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have h2 : (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 h
  refine (h2.mul_isBigO (isBigO_refl (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ k) atTop)).congr
    (fun n ↦ by ring) (fun n ↦ by ring)

/-- Uniqueness of the coefficients in (1.8) (the first assertion of Theorem 1.4): two odd
asymptotic expansions of the same sequence in powers of `s_n⁻¹` coincide. -/
theorem hasZeroExpansion_unique {p : ℝ} {τ a b : ℕ → ℝ} (ha : HasZeroExpansion p τ a)
    (hb : HasZeroExpansion p τ b) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hdiff : (fun n : ℕ ↦ (a k - b k) * ((referenceZero p n)⁻¹) ^ (2 * k + 1)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * k + 3)) := by
    refine ((ha k).sub (hb k)).congr_left fun n ↦ ?_
    simp only [oddExpansionPartial, Finset.sum_range_succ]
    have hs : ∑ j ∈ Finset.range k, a j * (referenceZero p n)⁻¹ ^ (2 * j + 1) =
        ∑ j ∈ Finset.range k, b j * (referenceZero p n)⁻¹ ^ (2 * j + 1) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.1 hj)]
    rw [hs]
    ring
  by_contra hne
  have hne' : a k - b k ≠ 0 := sub_ne_zero.2 hne
  have h1 : (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * k + 3)) =o[atTop]
      (fun n : ℕ ↦ ((referenceZero p n)⁻¹) ^ (2 * k + 1)) :=
    (inv_pow_add_two_isLittleO (2 * k + 1)).trans_isBigO
      ((inv_isBigO_inv_referenceZero p).pow _)
  have h2 := hdiff.trans_isLittleO h1
  rw [isLittleO_const_mul_left_iff hne'] at h2
  refine isLittleO_irrefl ?_ h2
  refine Eventually.frequently ?_
  filter_upwards [eventually_referenceZero_pos p] with n hn
  exact pow_ne_zero _ (inv_ne_zero hn.ne')

/-- Strict positivity of the Herglotz coefficients (the source's "strictly positive", §9). -/
theorem herglotzCoeff_pos {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc (-c) c))
    (hpos : ∀ x ∈ Ioo (-c) c, 0 < m x) (j : ℕ) : 0 < herglotzCoeff c m j := by
  have hnn : ∀ x ∈ Icc (-c) c, 0 ≤ m x := by
    intro x hx
    have hcl : closure (Ioo (-c) c) = Icc (-c) c := closure_Ioo (by linarith)
    have hm' : ContinuousOn m (closure (Ioo (-c) c)) := hcl ▸ hm
    have hsub : m '' Ioo (-c) c ⊆ Ici 0 := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hpos y hy).le
    have hx' : m x ∈ closure (m '' Ioo (-c) c) := hm'.image_closure ⟨x, hcl ▸ hx, rfl⟩
    exact closure_minimal hsub isClosed_Ici hx'
  unfold herglotzCoeff
  refine mul_pos (by positivity) (intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_)
  · exact (continuousOn_pow _).mul hm
  · intro x hx
    exact mul_nonneg (Even.pow_nonneg ⟨j, by ring⟩ x) (hnn x ⟨by linarith [hx.1], hx.2⟩)
  · refine ⟨c / 2, ⟨by linarith, by linarith⟩, mul_pos (by positivity) (hpos _ ⟨?_, ?_⟩)⟩ <;>
      linarith

/-- The point `-iπ/2` (the tip `u = 0` of the pocket `S_0^+`) is not in `Σ_p`. -/
theorem neg_pi_div_two_mul_I_notMem_periodicDomain (p : ℝ) :
    -((Real.pi / 2 : ℝ) : ℂ) * I ∉ periodicDomain p := by
  intro h
  apply h
  refine mem_iUnion.2 ⟨0, ?_⟩
  have him : (-((Real.pi / 2 : ℝ) : ℂ) * I).im = -(Real.pi / 2) := by simp
  have hre : (-((Real.pi / 2 : ℝ) : ℂ) * I).re = 0 := by simp
  change _ ∧ _ ∧ _
  simp only [him, hre, Int.cast_zero, mul_zero, add_zero, mul_one, neg_zero]
  have hpi := Real.pi_pos
  refine ⟨by linarith, by linarith, ?_⟩
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.log_one]

/-- If `Σ_p` is invariant under the reflection `w ↦ conj w + iπ` in the line `v = π/2`, then
`2/p` is an integer: the tip `-iπ/2` of `S_0^+` must be reflected onto a tip `iχ_n` of some
`S_n^+`, i.e. `3π/2 = -π/2 - πpn`. -/
theorem exists_int_of_periodicDomain_symm {p : ℝ} (hp : p ≠ 0)
    (h : ∀ w ∈ periodicDomain p, (starRingEnd ℂ w + (Real.pi : ℂ) * I) ∈ periodicDomain p) :
    ∃ n : ℤ, 2 / p = n := by
  set w₀ : ℂ := -((Real.pi / 2 : ℝ) : ℂ) * I
  set w₁ : ℂ := starRingEnd ℂ w₀ + (Real.pi : ℂ) * I
  have hw : starRingEnd ℂ w₁ + (Real.pi : ℂ) * I = w₀ := by
    simp only [w₁, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h1 : w₁ ∉ periodicDomain p := by
    intro hw₁
    have h2 := h w₁ hw₁
    rw [hw] at h2
    exact neg_pi_div_two_mul_I_notMem_periodicDomain p h2
  have hw₁im : w₁.im = 3 * Real.pi / 2 := by
    simp only [w₁, w₀, add_im, conj_im, neg_mul, neg_im, mul_im, ofReal_re, ofReal_im, I_re,
      I_im, mul_one, mul_zero, add_zero, neg_neg]
    ring
  have hw₁re : w₁.re = 0 := by
    simp only [w₁, w₀, add_re, conj_re, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, I_re,
      I_im, mul_zero, mul_one, neg_zero, zero_add, sub_self]
  simp only [periodicDomain, mem_compl_iff, not_not, mem_iUnion] at h1
  obtain ⟨n, hn1, hn2, hn3⟩ := h1
  rw [hw₁im] at hn1 hn2 hn3
  rw [hw₁re] at hn3
  have hpi := Real.pi_pos
  set t := 3 * Real.pi / 2 + Real.pi * (1 + p * n) with ht
  have ht0 : 0 < t := by linarith
  have htπ : t < Real.pi := by nlinarith
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hsin1 : Real.sin t = 1 := le_antisymm (Real.sin_le_one t)
    ((Real.log_nonneg_iff hsin).1 hn3)
  obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.1 hsin1
  -- `t = π/2 + 2πk` with `0 < t < π` forces `k = 0`
  have hk0 : k = 0 := by
    have e1 : (k : ℝ) * (2 * Real.pi) < Real.pi / 2 := by linarith
    have e2 : -(Real.pi / 2) < (k : ℝ) * (2 * Real.pi) := by linarith
    have e3 : (k : ℝ) < 1 / 4 := by nlinarith [e1]
    have e4 : -(1 / 4 : ℝ) < k := by nlinarith [e2]
    have e5 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [e3])
    have e6 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [e4])
    omega
  subst hk0
  refine ⟨-n, ?_⟩
  have hpn : p * n = -2 := by
    have : Real.pi * (p * n + 2) = 0 := by simp at hk; nlinarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hpi.ne'
    · linarith
  field_simp
  push_cast
  linarith

end ZeroExpansion

end PWExtremals
