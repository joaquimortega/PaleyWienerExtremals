/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.Competitors

/-!
# A Peetre-type maximal inequality (Lemma 2.2) and the local bounds (2.5), (2.6)

* Lemma 2.2 (`u:lem:local`, tex lines 289–311): for fixed `p, N > 0` there is `C` with
  `|f(x)|^p + |f'(x)|^p ≤ C ∫ |f(t)|^p (1 + |x - t|)^{-N} dt` for every `f ∈ PW^p`
  (`PeetreStatement`).
* Estimate (2.5) (`u:eq:local`, tex lines 312–316): `|φ(x)|^p + |φ'(x)|^p ≤ C / (1 + |x|)` for an
  extremal function (`LocalBoundStatement`, the interface `LocalBound`).
* Estimate (2.6) (`eq:local-holder`, tex lines 317–322): a Hölder bound for `|φ|^p` on unit
  windows (`LocalHolderStatement`).

The proof of Lemma 2.2 rests on the reproducing formula `f = η ∗ f`, `f' = η' ∗ f` for a
Schwartz function `η` with `η̂ = 1` on `[-π, π]` (`ReproducingInput`, Paley–Wiener theory, not
in Mathlib). For `0 < p < 1` the paper absorbs a supremum that must be finite a priori; this
needs `f` bounded on `ℝ`, which for a general `f ∈ PW^p` is the Plancherel–Pólya theorem
(`PlancherelPolyaInput`). For an extremal function boundedness is free (`‖φ x‖ ≤ 1`, proved in
`Competitors`), so (2.5) and (2.6) do not depend on `PlancherelPolyaInput`. The purely
real-variable parts are `PeetreBootstrapStatement` (`0 < p < 1`) and `PeetreHolderStatement`
(`1 ≤ p`); neither needs an input, and the first is proved here (`peetreBootstrap`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology SchwartzMap

/-- External input: the reproducing formula of Paley–Wiener theory. There is a Schwartz
function `η` (any `η` with `η̂ = 1` on `[-π, π]` works) such that every `f ∈ PW^p`, `p > 0`,
satisfies `f = η ∗ f` and `f' = η' ∗ f` on `ℝ` (tex line 297; the Paley–Wiener–Schwartz
theorem together with the boundedness of `f` on `ℝ`). The guard `0 < p` is needed: for `p < 0`
the class `PW p` contains `cosh (π z)`. -/
def ReproducingInput : Prop :=
  ∃ η : 𝓢(ℝ, ℂ), ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, ∀ x : ℝ,
    f x = ∫ t : ℝ, η (x - t) * f t ∧ deriv f x = ∫ t : ℝ, deriv (⇑η) (x - t) * f t

/-- External input: the Plancherel–Pólya theorem, functions in `PW^p` (`p > 0`) are bounded on
`ℝ` (M. Plancherel and G. Pólya, *Fonctions entières et intégrales de Fourier multiples*,
Comment. Math. Helv. 10 (1937), 110–163; B. Ya. Levin, *Lectures on entire functions*,
Lecture 20 (reference to be checked)). Needed only for Lemma 2.2 for a general `f`,
`0 < p < 1`. -/
def PlancherelPolyaInput : Prop :=
  ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M

/-- The local average `∫ |f(t)|^p (1 + |x - t|)^{-N} dt` of Lemma 2.2. -/
def peetreIntegral (p N : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, ‖f t‖ ^ p * (1 + |x - t|) ^ (-N)

/-- Lemma 2.2 (`u:lem:local`, (2.2)): for fixed `p, N > 0` there is `C` such that
`|f(x)|^p + |f'(x)|^p ≤ C ∫ |f(t)|^p (1 + |x - t|)^{-N} dt` for all `f ∈ PW^p` and `x ∈ ℝ`.
Only claimed for `0 < p` and `0 < N` (the planned theorems carry both hypotheses): it fails for
`N < 0` (`f = sinc(πz)`, `p = 2`, `N = -2`, `x = 0`: the Bochner integral of the non-integrable
`sinc²(πt) (1 + |t|)²` is `0`) and for `p < 0` (`(1 + n z²) cosh(πz) ∈ PW^p` has value `1` at `0`
and mass `→ 0` as `n → ∞`). -/
def PeetreStatement (p N : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f ∈ PW p, ∀ x : ℝ, ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤ C * peetreIntegral p N f x

/-- Lemma 2.2 restricted to functions bounded on `ℝ`; this version does not need the
Plancherel–Pólya theorem and suffices for extremal functions. Only claimed for `0 < p` and
`0 < N`; it fails for `N < 0` (same example as `PeetreStatement`, `sinc(πz)` is bounded). -/
def PeetreBoundedStatement (p N : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f ∈ PW p, (∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M) →
    ∀ x : ℝ, ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤ C * peetreIntegral p N f x

/-- The real-variable core of the proof of Lemma 2.2 for `0 < p < 1` (tex lines 301–310): a
pointwise kernel bound `g, h ≤ K ∫ g(t) (1 + |x - t|)^{-N/p} dt` for a bounded `g ≥ 0`
self-improves to `h(x)^p ≤ K ∫ g(t)^p (1 + |x - t|)^{-N} dt`. Boundedness of `g` makes the
absorbed supremum `sup_y g(y)^p (1 + |x - y|)^{-N}` finite. -/
def PeetreBootstrapStatement : Prop :=
  ∀ p N K : ℝ, 0 < p → p < 1 → 0 ≤ N → 0 ≤ K → ∀ g h : ℝ → ℝ, (∀ t, 0 ≤ g t) →
    BddAbove (range g) → (∀ y, Integrable fun t ↦ g t ^ p * (1 + |y - t|) ^ (-N)) →
    (∀ x, g x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p))) → (∀ x, 0 ≤ h x) →
    (∀ x, h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p))) →
    ∀ x, h x ^ p ≤ K * ∫ t, g t ^ p * (1 + |x - t|) ^ (-N)

/-- The real-variable core of the proof of Lemma 2.2 for `1 ≤ p` (Hölder's inequality with the
probability-like weight `(1 + |s|)^{-2}`, of total mass `2`). -/
def PeetreHolderStatement : Prop :=
  ∀ p N K : ℝ, 1 ≤ p → 0 ≤ N → 0 ≤ K → ∀ g h : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
    (∀ y, Integrable fun t ↦ g t ^ p * (1 + |y - t|) ^ (-N)) →
    (∀ x, 0 ≤ h x) → (∀ x, h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p + 2))) →
    ∀ x, h x ^ p ≤ (2 * K) ^ p * ∫ t, g t ^ p * (1 + |x - t|) ^ (-N)

/-- Estimate (2.5) (`u:eq:local`) for extremal functions, in the form of the interface
`LocalBound`. It follows from `PeetreBoundedStatement p 2` and `TailBound p φ`
(`localBound_of`). -/
def LocalBoundStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → LocalBound p φ

/-- Estimate (2.6) (`eq:local-holder`): for `|u|, |v| ≤ 1`,
`| |φ(x+u)|^p - |φ(x+v)|^p | ≤ C |u - v|^{min(p,1)} / (1 + |x|)`. The paper states it for
`|x| ≥ 2`; it holds for every real `x` (with a larger `C`), which is what is formalized. -/
def LocalHolderStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
    |‖φ ((x + u : ℝ) : ℂ)‖ ^ p - ‖φ ((x + v : ℝ) : ℂ)‖ ^ p| ≤
      C * |u - v| ^ min p 1 / (1 + |x|)

/-- With the Plancherel–Pólya theorem, the bounded version of Lemma 2.2 gives the full one. -/
theorem peetre_of_bounded {p N : ℝ} (hp : 0 < p) (hPP : PlancherelPolyaInput)
    (h : PeetreBoundedStatement p N) : PeetreStatement p N := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun f hf x ↦ hC f hf (hPP p hp f hf) x⟩

/-- An extremal function is bounded on `ℝ` (by `1`), as required by `PeetreBoundedStatement`. -/
theorem IsExtremal.exists_bound {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ) :
    ∃ M : ℝ, ∀ x : ℝ, ‖φ x‖ ≤ M :=
  ⟨1, h.norm_le_one hp⟩

/-- The weight bound used for (2.5): `∫ |φ(t)|^p (1 + |x - t|)^{-2} dt ≤ (2 C_T + 2 𝓜_p)/(1 + |x|)`,
from the tail bound (split at `|t| = |x|/2`). -/
theorem peetreIntegral_two_le {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ) {C : ℝ}
    (hC : ∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ C / (1 + R)) (x : ℝ) :
    peetreIntegral p 2 φ x ≤ (2 * max C 0 + 2 * extremalValue p) / (1 + |x|) := by
  set S : Set ℝ := {t : ℝ | |x| / 2 < |t|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  set w : ℝ → ℝ := fun t ↦ (1 + |x - t|) ^ (-(2 : ℝ))
  have hw1 : ∀ t, 1 ≤ 1 + |x - t| := fun t ↦ by linarith [abs_nonneg (x - t)]
  have hw0 : ∀ t, 0 ≤ w t := fun t ↦ Real.rpow_nonneg (by linarith [hw1 t]) _
  have hwle : ∀ t, w t ≤ 1 := fun t ↦ Real.rpow_le_one_of_one_le_of_nonpos (hw1 t) (by norm_num)
  set F : ℝ → ℝ := fun t ↦ ‖φ t‖ ^ p
  have hF : Integrable F := h.1.1.2
  have hF0 : ∀ t, 0 ≤ F t := fun t ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hwc : Continuous w := by
    refine Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl ?_
    linarith [hw1 t]
  have hG : Integrable fun t ↦ F t * w t :=
    hF.mono' ((continuous_norm_rpow hp h.1.1.1.1.continuous).mul hwc).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hF0 t) (hw0 t))]
        exact mul_le_of_le_one_right (hF0 t) (hwle t))
  have hx1 : 0 < 1 + |x| := by linarith [abs_nonneg x]
  -- the part `|t| > |x|/2`
  have h1 : ∫ t in S, F t * w t ≤ 2 * max C 0 / (1 + |x|) := by
    calc ∫ t in S, F t * w t ≤ ∫ t in S, F t :=
          setIntegral_mono_on hG.integrableOn hF.integrableOn hS fun t _ ↦
            mul_le_of_le_one_right (hF0 t) (hwle t)
      _ ≤ C / (1 + |x| / 2) := hC (|x| / 2) (by positivity)
      _ ≤ max C 0 / (1 + |x| / 2) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ 2 * max C 0 / (1 + |x|) := by
          rw [div_le_div_iff₀ (by positivity) hx1]
          nlinarith [le_max_right C 0, abs_nonneg x]
  -- the part `|t| ≤ |x|/2`
  have hwS : ∀ t ∈ Sᶜ, w t ≤ 2 / (1 + |x|) := fun t ht ↦ by
    have ht' : |t| ≤ |x| / 2 := not_lt.1 ht
    have hxt : |x| / 2 ≤ |x - t| := by
      have := abs_sub_abs_le_abs_sub x t
      linarith
    have hb : (1 + |x|) / 2 ≤ 1 + |x - t| := by linarith
    calc w t ≤ (1 + |x - t|) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (hw1 t) (by norm_num)
      _ = (1 + |x - t|)⁻¹ := Real.rpow_neg_one _
      _ ≤ ((1 + |x|) / 2)⁻¹ := inv_anti₀ (by positivity) hb
      _ = 2 / (1 + |x|) := by rw [inv_div]
  have h2 : ∫ t in Sᶜ, F t * w t ≤ 2 * extremalValue p / (1 + |x|) := by
    calc ∫ t in Sᶜ, F t * w t ≤ ∫ t in Sᶜ, F t * (2 / (1 + |x|)) :=
          setIntegral_mono_on hG.integrableOn (hF.integrableOn.mul_const _) hS.compl
            fun t ht ↦ mul_le_mul_of_nonneg_left (hwS t ht) (hF0 t)
      _ = (∫ t in Sᶜ, F t) * (2 / (1 + |x|)) := integral_mul_const _ _
      _ ≤ (∫ t, F t) * (2 / (1 + |x|)) :=
          mul_le_mul_of_nonneg_right (setIntegral_le_integral hF (Eventually.of_forall hF0))
            (by positivity)
      _ = 2 * extremalValue p / (1 + |x|) := by
          rw [show (∫ t, F t) = lpMass p φ from rfl, h.lpMass_eq]
          ring
  have hsplit := integral_add_compl hS hG
  unfold peetreIntegral
  change ∫ t, F t * w t ≤ _
  rw [← hsplit]
  calc (∫ t in S, F t * w t) + ∫ t in Sᶜ, F t * w t
      ≤ 2 * max C 0 / (1 + |x|) + 2 * extremalValue p / (1 + |x|) := add_le_add h1 h2
    _ = (2 * max C 0 + 2 * extremalValue p) / (1 + |x|) := by ring

/-- Estimate (2.5) (`u:eq:local`): Lemma 2.2 with `N = 2` (for bounded functions) and the tail
bound of Lemma 2.1 give `|φ(x)|^p + |φ'(x)|^p ≤ C / (1 + |x|)`. -/
theorem localBound_of {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hP : PeetreBoundedStatement p 2)
    (hT : TailBound p φ) (h : IsExtremal p φ) : LocalBound p φ := by
  obtain ⟨C₁, hC₁⟩ := hP
  obtain ⟨C, hC⟩ := hT
  refine ⟨max C₁ 0 * (2 * max C 0 + 2 * extremalValue p), fun x ↦ ?_⟩
  have hI0 : 0 ≤ peetreIntegral p 2 φ x := integral_nonneg fun t ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (by linarith [abs_nonneg (x - t)]) _)
  calc ‖φ x‖ ^ p + ‖deriv φ x‖ ^ p ≤ C₁ * peetreIntegral p 2 φ x :=
        hC₁ φ h.1.1 (h.exists_bound hp) x
    _ ≤ max C₁ 0 * peetreIntegral p 2 φ x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hI0
    _ ≤ max C₁ 0 * ((2 * max C 0 + 2 * extremalValue p) / (1 + |x|)) :=
        mul_le_mul_of_nonneg_left (peetreIntegral_two_le hp h hC x) (le_max_right _ _)
    _ = max C₁ 0 * (2 * max C 0 + 2 * extremalValue p) / (1 + |x|) := by ring

/-- The pointwise kernel inequality behind the bootstrap (tex 305–307): if `a^p W^{-N} ≤ M` and
`W ≤ V U` (all weights `≥ 1`), then `a U^{-N/p} ≤ V^{N/p} M^{(1-p)/p} a^p W^{-N}`. -/
theorem bootstrap_key {p N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hN : 0 ≤ N) {a W V U Mv : ℝ}
    (ha : 0 ≤ a) (hW : 1 ≤ W) (hV : 1 ≤ V) (hU : 1 ≤ U) (hWVU : W ≤ V * U)
    (hM : a ^ p * W ^ (-N) ≤ Mv) :
    a * U ^ (-(N / p)) ≤ V ^ (N / p) * Mv ^ ((1 - p) / p) * (a ^ p * W ^ (-N)) := by
  have hW0 : 0 < W := by linarith
  have hV0 : 0 < V := by linarith
  have hU0 : 0 < U := by linarith
  have hq : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have hNp : 0 ≤ N / p := div_nonneg hN hp0.le
  have hap : 0 ≤ a ^ p := Real.rpow_nonneg ha p
  have hMv : 0 ≤ Mv := (mul_nonneg hap (Real.rpow_nonneg hW0.le _)).trans hM
  -- (i) a^p ≤ Mv * W^N
  have h1 : a ^ p ≤ Mv * W ^ N := by
    have hWN : 0 < W ^ N := Real.rpow_pos_of_pos hW0 N
    have := mul_le_mul_of_nonneg_right hM hWN.le
    rwa [mul_assoc, ← Real.rpow_add hW0, neg_add_cancel, Real.rpow_zero, mul_one] at this
  -- (ii) a ≤ a^p * (Mv * W^N)^q
  have h2 : a ≤ a ^ p * (Mv * W ^ N) ^ ((1 - p) / p) := by
    rcases ha.eq_or_lt with rfl | hapos
    · exact mul_nonneg hap (Real.rpow_nonneg (mul_nonneg hMv (Real.rpow_nonneg hW0.le _)) _)
    · calc a = a ^ p * (a ^ p) ^ ((1 - p) / p) := by
            rw [← Real.rpow_mul ha, ← Real.rpow_add hapos]
            have : p + p * ((1 - p) / p) = 1 := by field_simp; ring
            rw [this, Real.rpow_one]
        _ ≤ a ^ p * (Mv * W ^ N) ^ ((1 - p) / p) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hap h1 hq) hap
  -- (iii) U^{-N/p} ≤ V^{N/p} W^{-N/p}
  have h3 : U ^ (-(N / p)) ≤ V ^ (N / p) * W ^ (-(N / p)) := by
    rw [Real.rpow_neg hU0.le, Real.rpow_neg hW0.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hW0 _)]
    calc (U ^ (N / p))⁻¹ * W ^ (N / p) ≤ (U ^ (N / p))⁻¹ * (V * U) ^ (N / p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hW0.le hWVU hNp)
            (inv_nonneg.2 (Real.rpow_nonneg hU0.le _))
      _ = V ^ (N / p) := by
          rw [Real.mul_rpow hV0.le hU0.le]
          field_simp
  -- combine
  have hexp : N * ((1 - p) / p) + -(N / p) = -N := by field_simp; ring
  calc a * U ^ (-(N / p))
      ≤ (a ^ p * (Mv * W ^ N) ^ ((1 - p) / p)) * (V ^ (N / p) * W ^ (-(N / p))) :=
        mul_le_mul h2 h3 (Real.rpow_nonneg hU0.le _)
          (mul_nonneg hap (Real.rpow_nonneg (mul_nonneg hMv (Real.rpow_nonneg hW0.le _)) _))
    _ = V ^ (N / p) * Mv ^ ((1 - p) / p) * (a ^ p * W ^ (-N)) := by
        rw [Real.mul_rpow hMv (Real.rpow_nonneg hW0.le _), ← Real.rpow_mul hW0.le, ← hexp,
          Real.rpow_add hW0]
        ring

/-- The Peetre bootstrap for `0 < p < 1` (tex 301–310), with the a priori finiteness of the
absorbed supremum supplied by the boundedness of `g`. -/
theorem peetreBootstrap : PeetreBootstrapStatement := by
  intro p N K hp0 hp1 hN hK g h hg0 hgB hint hg hh0 hh x
  set q : ℝ := (1 - p) / p with hqdef
  have hq : 0 ≤ q := div_nonneg (by linarith) hp0.le
  obtain ⟨B, hB⟩ := hgB
  have hgB' : ∀ t, g t ≤ B := fun t ↦ hB ⟨t, rfl⟩
  have hw1 : ∀ a b : ℝ, 1 ≤ 1 + |a - b| := fun a b ↦ by linarith [abs_nonneg (a - b)]
  have hw0 : ∀ a b : ℝ, 0 < 1 + |a - b| := fun a b ↦ by linarith [abs_nonneg (a - b)]
  set I : ℝ → ℝ := fun y ↦ ∫ t, g t ^ p * (1 + |y - t|) ^ (-N) with hIdef
  have hI0 : ∀ y, 0 ≤ I y := fun y ↦ integral_nonneg fun t ↦
    mul_nonneg (Real.rpow_nonneg (hg0 t) _) (Real.rpow_nonneg (hw0 y t).le _)
  have hMbdd : ∀ y, BddAbove (range fun z ↦ g z ^ p * (1 + |z - y|) ^ (-N)) := fun y ↦
    ⟨B ^ p, by
      rintro _ ⟨z, rfl⟩
      have h1 : g z ^ p ≤ B ^ p := Real.rpow_le_rpow (hg0 z) (hgB' z) hp0.le
      have h2 : (1 + |z - y|) ^ (-N) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (hw1 z y) (by linarith)
      calc g z ^ p * (1 + |z - y|) ^ (-N) ≤ g z ^ p * 1 :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hg0 z) _)
        _ ≤ B ^ p := by rw [mul_one]; exact h1⟩
  set M : ℝ → ℝ := fun y ↦ ⨆ z, g z ^ p * (1 + |z - y|) ^ (-N)
  have hMle : ∀ y z, g z ^ p * (1 + |z - y|) ^ (-N) ≤ M y := fun y z ↦ le_ciSup (hMbdd y) z
  have hM0 : ∀ y, 0 ≤ M y := fun y ↦
    (mul_nonneg (Real.rpow_nonneg (hg0 0) _) (Real.rpow_nonneg (hw0 0 y).le _)).trans
      (hMle y 0)
  -- the integrated kernel bound
  have keyI : ∀ x y, ∫ t, g t * (1 + |x - t|) ^ (-(N / p)) ≤
      (1 + |x - y|) ^ (N / p) * M y ^ q * I y := fun x y ↦ by
    rw [hIdef]
    simp only
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦
      mul_nonneg (hg0 t) (Real.rpow_nonneg (hw0 x t).le _)) ((hint y).const_mul _)
      (Eventually.of_forall fun t ↦ ?_)
    have hWVU : 1 + |y - t| ≤ (1 + |x - y|) * (1 + |x - t|) := by
      have h1 : |y - t| ≤ |x - y| + |x - t| := by
        calc |y - t| = |(x - t) - (x - y)| := by ring_nf
          _ ≤ |x - t| + |x - y| := abs_sub _ _
          _ = |x - y| + |x - t| := add_comm _ _
      nlinarith [abs_nonneg (x - y), abs_nonneg (x - t)]
    have hM := hMle y t
    rw [abs_sub_comm t y] at hM
    exact bootstrap_key hp0 hp1 hN (hg0 t) (hw1 y t) (hw1 x y) (hw1 x t) hWVU hM
  -- absorption: `M y ≤ K I y`
  have habs : ∀ y, M y ≤ K * I y := fun y ↦ by
    have hstep : M y ≤ K ^ p * M y ^ (1 - p) * I y ^ p := by
      refine ciSup_le fun z ↦ ?_
      have hz : g z ≤ K * ((1 + |z - y|) ^ (N / p) * M y ^ q * I y) :=
        (hg z).trans (mul_le_mul_of_nonneg_left (keyI z y) hK)
      have hV := hw0 z y
      have hpow : g z ^ p ≤ K ^ p * (1 + |z - y|) ^ N * M y ^ (1 - p) * I y ^ p := by
        calc g z ^ p ≤ (K * ((1 + |z - y|) ^ (N / p) * M y ^ q * I y)) ^ p :=
              Real.rpow_le_rpow (hg0 z) hz hp0.le
          _ = K ^ p * (1 + |z - y|) ^ N * M y ^ (1 - p) * I y ^ p := by
              have hA : 0 ≤ (1 + |z - y|) ^ (N / p) := Real.rpow_nonneg hV.le _
              have hB' : 0 ≤ M y ^ q := Real.rpow_nonneg (hM0 y) _
              rw [Real.mul_rpow hK (mul_nonneg (mul_nonneg hA hB') (hI0 y)),
                Real.mul_rpow (mul_nonneg hA hB') (hI0 y),
                Real.mul_rpow hA hB', ← Real.rpow_mul hV.le,
                ← Real.rpow_mul (hM0 y)]
              have e1 : N / p * p = N := by field_simp
              have e2 : q * p = 1 - p := by rw [hqdef]; field_simp
              rw [e1, e2]
              ring
      calc g z ^ p * (1 + |z - y|) ^ (-N)
          ≤ (K ^ p * (1 + |z - y|) ^ N * M y ^ (1 - p) * I y ^ p) * (1 + |z - y|) ^ (-N) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hV.le _)
        _ = K ^ p * M y ^ (1 - p) * I y ^ p := by
            have : (1 + |z - y|) ^ N * (1 + |z - y|) ^ (-N) = 1 := by
              rw [← Real.rpow_add hV, add_neg_cancel, Real.rpow_zero]
            calc K ^ p * (1 + |z - y|) ^ N * M y ^ (1 - p) * I y ^ p * (1 + |z - y|) ^ (-N)
                = K ^ p * M y ^ (1 - p) * I y ^ p *
                    ((1 + |z - y|) ^ N * (1 + |z - y|) ^ (-N)) := by ring
              _ = K ^ p * M y ^ (1 - p) * I y ^ p := by rw [this, mul_one]
    rcases (hM0 y).eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hK (hI0 y)
    · have hsplit : M y = M y ^ p * M y ^ (1 - p) := by
        rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
      have h1 : M y ^ p * M y ^ (1 - p) ≤ (K * I y) ^ p * M y ^ (1 - p) := by
        rw [← hsplit, Real.mul_rpow hK (hI0 y)]
        calc M y ≤ K ^ p * M y ^ (1 - p) * I y ^ p := hstep
          _ = K ^ p * I y ^ p * M y ^ (1 - p) := by ring
      have h2 : M y ^ p ≤ (K * I y) ^ p :=
        le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hpos _)
      exact (Real.rpow_le_rpow_iff (hM0 y) (mul_nonneg hK (hI0 y)) hp0).1 h2
  -- conclusion
  have hKI : 0 ≤ K * I x := mul_nonneg hK (hI0 x)
  have hx1 : h x ≤ (K * I x) ^ (1 / p) := by
    calc h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p)) := hh x
      _ ≤ K * ((1 + |x - x|) ^ (N / p) * M x ^ q * I x) :=
          mul_le_mul_of_nonneg_left (keyI x x) hK
      _ = K * M x ^ q * I x := by simp only [sub_self, abs_zero, add_zero, Real.one_rpow]; ring
      _ ≤ K * (K * I x) ^ q * I x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hM0 x) (habs x) hq) hK) (hI0 x)
      _ = (K * I x) ^ (1 / p) := by
          have e : (1 : ℝ) + q = 1 / p := by rw [hqdef]; field_simp; ring
          rw [← e, Real.rpow_add' hKI (by rw [e]; positivity), Real.rpow_one]
          ring
  calc h x ^ p ≤ ((K * I x) ^ (1 / p)) ^ p := Real.rpow_le_rpow (hh0 x) hx1 hp0.le
    _ = K * I x := by
        rw [← Real.rpow_mul hKI, one_div_mul_cancel hp0.ne', Real.rpow_one]

end PWExtremals
