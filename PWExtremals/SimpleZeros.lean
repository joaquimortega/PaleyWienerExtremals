/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.Competitors
public import PWExtremals.BetaIntegral

/-!
# Real and simple zeros (Lemma 2.3)

Lemma 2.3 (`u:lem:zeros`, tex lines 329–375): all zeros of an extremal function `φ` are real
and simple, and the zero-counting functions satisfy `n_±(R) / R → 1` (equation (2.7), `eq:LC`).

Structure of the formalization.

* `RealZerosStatement`: the zeros are real ([BCOS, Lemma 3.2]; the paper cites it, but the BCOS
  argument is an elementary competitor argument and is planned as a proof).
* `MultiplicityBoundInput`: a zero of order `m ≥ 2` has `m p ≤ 1` ([BCOS, Lemma 3.2], via the
  first variation [BCOS, Lemma 3.1] with `r(z) = z² / (z - t)²`). This also covers the paper's
  appeal to [BCOS, Theorem 1.4] for `p ≥ 1/2`: for `p > 1/2` every `m ≥ 2` has `m p > 1`, and
  `p = 1/2`, `m = 2` is the case `m p = 1` treated in the paper.
* `zeroSplit φ t ε` is the perturbation `φ_{p,ε}` (tex line 340), written with difference
  quotients so that it is entire; `ZeroSplitDecreaseStatement` is the small-`ε` expansion
  (tex lines 344–374), which uses `BetaNegStatement` when `m p < 1`.
* `CartwrightLevinsonInput` gives (2.7) for a real function of exact type `π` with real simple
  zeros; the exact type of an extremal function is proved in `Competitors`.
* `ZeroEnumerationExistsStatement`: the positive zeros form an increasing sequence `τ_n → ∞`
  (the hypothesis `ZeroEnumeration φ τ` of the later sections); `ZeroEnumeration.tendsto_atTop`
  and `ZeroEnumeration.exists_mem_Ioo` are the elementary facts about such enumerations.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- `φ` has a zero of exact order `m` at `t`: `φ(z) = (z - t)^m g(z)` with `g` entire and
`g(t) ≠ 0`. -/
def HasZeroOfOrder (φ : ℂ → ℂ) (t : ℂ) (m : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g t ≠ 0 ∧ ∀ z, φ z = (z - t) ^ m * g z

/-- The perturbation `φ_{p,ε}(z) = (1 - z/(t-ε)) (1 - z/(t+ε)) (1 - z/t)^{-2} φ(z)` of the proof of
Lemma 2.3 (tex line 340; it does not depend on `p`), written as
`t² (1 - z/(t-ε)) (1 - z/(t+ε)) · dslope (dslope φ t) t z`. When `φ(t) = φ'(t) = 0` it agrees with
the paper's formula for `z ≠ t` (`zeroSplit_eq`) and, unlike the literal quotient under Lean's
division, it is entire (`differentiable_zeroSplit`). -/
def zeroSplit (φ : ℂ → ℂ) (t ε : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) ^ 2 * ((1 - z / ((t : ℂ) - ε)) * (1 - z / ((t : ℂ) + ε))) *
    dslope (dslope φ t) t z

/-- External input: [BCOS, Lemma 3.2] in its corrected form (proof via the first variation
[BCOS, Lemma 3.1] applied to `r(z) = z² / (z - t)²`, which is admissible when `m p > 1`): a zero of
order `m ≥ 2` of an extremal function satisfies `m p ≤ 1`. Used at tex line 336. -/
def MultiplicityBoundInput (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ (t : ℝ) (m : ℕ), 2 ≤ m → HasZeroOfOrder φ t m →
    (m : ℝ) * p ≤ 1

/-- The number `n_+(R)` of zeros of `φ` in `(0, R]` (counted without multiplicity; after
Lemma 2.3 all zeros are simple). -/
def zeroCountPos (φ : ℂ → ℂ) (R : ℝ) : ℕ :=
  Set.ncard {x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0}

/-- The number `n_-(R)` of zeros of `φ` in `[-R, 0)`. -/
def zeroCountNeg (φ : ℂ → ℂ) (R : ℝ) : ℕ :=
  Set.ncard {x : ℝ | -R ≤ x ∧ x < 0 ∧ φ x = 0}

/-- External input: the Cartwright–Levinson theorem (B. Ya. Levin, *Lectures on entire
functions*, AMS 1996, Lecture 17 "Zeros of functions of class C"; the paper's
[Levin, p. 129]), specialized: let `p > 0` and `f ∈ PW^p` (hence of Cartwright class) be real on
`ℝ`, with `f(0) = 1` and only real simple zeros, and of exact type `π`, expressed as
`f(c ·) ∉ PW^p` for every `c > 1`. Then `n_±(R) / R → 1`. Exact type and reality are both
needed: `sinc(πz/2)` (real, type `π/2`) and `e^{iπz/2} sinc(πz/2)` (type `π`, zeros `2ℤ \ {0}`
real and simple, not real on `ℝ`) lie in `PW²` and have zero density `1/2`. -/
def CartwrightLevinsonInput : Prop :=
  ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, f 0 = 1 → (∀ x : ℝ, (f x).im = 0) → RealSimpleZeros f →
    (∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p) →
    Tendsto (fun R : ℝ ↦ (zeroCountPos f R : ℝ) / R) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ (zeroCountNeg f R : ℝ) / R) atTop (𝓝 1)

/-- The zeros of an extremal function are real ([BCOS, Lemma 3.2], first part). Planned proof:
if `φ(a + ib) = 0` with `b ≠ 0`, then `φ(a - ib) = 0` (`φ` is real on `ℝ`), and
`ψ(z) = ((z-a)² + b² - δ z²) / ((z-a)² + b²) · φ(z)` is admissible with `|ψ| < |φ|` off the
zeros. -/
def RealZerosStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ z : ℂ, φ z = 0 → z.im = 0

/-- Zeros of entire functions have a finite order (the analytic input to the case analysis of
Lemma 2.3): if `φ` is entire, `φ(0) ≠ 0` and `φ(t) = φ'(t) = 0`, then `φ` has a zero of some
order `m ≥ 2` at `t`. Proved from Mathlib's `analyticOrderAt` API (`zeroOrder`). -/
def ZeroOrderStatement : Prop :=
  ∀ φ : ℂ → ℂ, Differentiable ℂ φ → φ 0 ≠ 0 → ∀ t : ℂ, φ t = 0 → deriv φ t = 0 →
    ∃ m : ℕ, 2 ≤ m ∧ HasZeroOfOrder φ t m

/-- Membership of `φ_{p,ε}` in `PW^p` (tex line 341) for `φ ∈ PW^p` (not necessarily
normalized) with a double zero at a real `t ≠ 0` and `0 < ε < |t|`. This is the form used by
the proof of `ZeroSplitDecreaseStatement`. Only claimed for `0 < p`. -/
def ZeroSplitMemStatement (p : ℝ) : Prop :=
  ∀ φ ∈ PW p, ∀ t ε : ℝ, t ≠ 0 → φ t = 0 → deriv φ t = 0 → 0 < ε → ε < |t| →
    zeroSplit φ t ε ∈ PW p

/-- Admissibility of `φ_{p,ε}` (tex line 341). Only claimed for `0 < p`; false for
`p = -3/10`, `φ = (1 - z/4)²(1 - z/5)³ cosh(πz)`, `t = 4`, `ε = 1`. It follows from
`ZeroSplitMemStatement` (`zeroSplitAdmissible_of_mem`). -/
def ZeroSplitAdmissibleStatement (p : ℝ) : Prop :=
  ∀ φ ∈ Admissible p, ∀ t ε : ℝ, t ≠ 0 → φ t = 0 → deriv φ t = 0 → 0 < ε → ε < |t| →
    zeroSplit φ t ε ∈ Admissible p

/-- The small-`ε` expansion of Lemma 2.3 (tex lines 344–374), only claimed for `0 < p`: if
`φ ∈ PW^p` has a zero of order `m ≥ 2` at a real `t ≠ 0` with `m p ≤ 1`, then some `φ_{p,ε}`
lies in `PW^p` and has strictly smaller mass. (For `m p < 1`:
`‖φ_{p,ε}‖_p^p - ‖φ‖_p^p = c^p ε^{mp+1} I(m,p) + O(ε²)`; for `m p = 1`:
`= -2p c^p ε² log(1/ε) + O(ε²)`.) Membership in `PW^p` is part of the conclusion so that the
statement is not vacuous (`lpMass` of a non-integrable function is `0`). -/
def ZeroSplitDecreaseStatement (p : ℝ) : Prop :=
  ∀ φ ∈ PW p, ∀ (t : ℝ) (m : ℕ), t ≠ 0 → 2 ≤ m → HasZeroOfOrder φ t m → (m : ℝ) * p ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε < |t| ∧ zeroSplit φ t ε ∈ PW p ∧
      lpMass p (zeroSplit φ t ε) < lpMass p φ

/-- Lemma 2.3 (`u:lem:zeros`), first part: the zeros of an extremal function are real and
simple, in the form of the interface `RealSimpleZeros`. -/
def SimpleZerosStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → RealSimpleZeros φ

/-- Lemma 2.3, equation (2.7) (`eq:LC`): `n_+(R) / R → 1` and `n_-(R) / R → 1`. -/
def ZeroDensityStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ →
    Tendsto (fun R : ℝ ↦ (zeroCountPos φ R : ℝ) / R) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ (zeroCountNeg φ R : ℝ) / R) atTop (𝓝 1)

/-- The positive zeros of an extremal function can be listed as `τ_1 < τ_2 < ⋯` with
`τ_n → ∞` (tex line 192; assumed as `ZeroEnumeration φ τ` by `PowerIdentity`,
`ConformalImage`, `Monotonicity`, `PhaseMap`, `ZeroExpansion` and `Uniqueness`). It follows
from (2.7) (infinitely many positive zeros) and the finiteness of the zero set on bounded
intervals (`φ 0 = 1` and the identity theorem). The second conjunct also follows from the first
(`ZeroEnumeration.tendsto_atTop`). -/
def ZeroEnumerationExistsStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ τ : ℕ → ℝ, ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop

/-- The negative zeros: apply `ZeroEnumerationExistsStatement` to the reflection
`z ↦ φ (-z)`, which is extremal (`IsExtremal.reflect`). -/
theorem ZeroEnumerationExistsStatement.reflect {p : ℝ} {φ : ℂ → ℂ}
    (hE : ZeroEnumerationExistsStatement p) (h : IsExtremal p φ) :
    ∃ σ : ℕ → ℝ, ZeroEnumeration (fun z ↦ φ (-z)) σ ∧ Tendsto σ atTop atTop :=
  hE _ h.reflect

/-- An enumeration of the positive zeros of an entire function with `φ 0 ≠ 0` tends to `∞`:
otherwise the zeros `τ_n` accumulate at a finite point and `φ ≡ 0` by the identity theorem. -/
theorem ZeroEnumeration.tendsto_atTop {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : Differentiable ℂ φ)
    (h0 : φ 0 ≠ 0) (h : ZeroEnumeration φ τ) : Tendsto τ atTop atTop := by
  refine h.strictMono.monotone.tendsto_atTop_atTop fun b ↦ ?_
  by_contra! hb
  have hbdd : BddAbove (range τ) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hb n).le⟩
  set L := ⨆ n, τ n
  have hlt : ∀ n, τ n < L := fun n ↦
    (h.strictMono (Nat.lt_succ_self n)).trans_le (le_ciSup hbdd (n + 1))
  have hlim : Tendsto (fun n ↦ ((τ (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (L : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · exact (continuous_ofReal.tendsto L).comp
        ((tendsto_atTop_ciSup h.strictMono.monotone hbdd).comp (tendsto_add_atTop_nat 1))
    · simpa [Complex.ofReal_inj] using (hlt (n + 1)).ne
  have hfreq : ∃ᶠ z in 𝓝[≠] (L : ℂ), φ z = 0 :=
    hlim.frequently (Frequently.of_forall fun n ↦ h.isZero (n + 1) (by omega))
  exact h0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ ↦ hφ.analyticAt z) isPreconnected_univ (mem_univ _) hfreq (mem_univ 0))

/-- If the enumeration `τ` of the positive zeros tends to `∞`, every `t > 0` with `φ t ≠ 0`
lies in some gap `(τ_n, τ_{n+1})`, `n ≥ 0` (with `τ_0 = 0`). -/
theorem ZeroEnumeration.exists_mem_Ioo {φ : ℂ → ℂ} {τ : ℕ → ℝ} (h : ZeroEnumeration φ τ)
    (hτ : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 < t) (hφt : φ t ≠ 0) :
    ∃ n, t ∈ Ioo (τ n) (τ (n + 1)) := by
  have hex : ∃ m, t ≤ τ m := (hτ.eventually_ge_atTop t).exists
  classical
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, h.zero_eq] at this
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hspec := Nat.find_spec hex
  rw [hn] at hspec
  refine ⟨n, not_le.1 (Nat.find_min hex (by omega)), hspec.lt_of_ne ?_⟩
  rintro heq
  exact hφt (heq ▸ h.isZero (n + 1) (by omega))

/-- The double difference quotient at a double zero: `dslope (dslope φ t) t z = φ z / (z - t)²`
for `z ≠ t`, if `φ(t) = φ'(t) = 0`. -/
theorem dslope_dslope_of_ne {φ : ℂ → ℂ} {t z : ℂ} (h0 : φ t = 0) (h1 : deriv φ t = 0)
    (hz : z ≠ t) : dslope (dslope φ t) t z = φ z / (z - t) ^ 2 := by
  have hzt : z - t ≠ 0 := sub_ne_zero.2 hz
  rw [dslope_of_ne _ hz, slope_def_field, dslope_same, h1, dslope_of_ne _ hz, slope_def_field,
    h0]
  field_simp
  simp

/-- `φ_{p,ε}` is entire when `φ` is. -/
theorem differentiable_zeroSplit {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (t ε : ℝ) :
    Differentiable ℂ (zeroSplit φ t ε) := by
  have h1 : Differentiable ℂ (dslope φ t) := differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 hφ.differentiableOn)
  have h2 : Differentiable ℂ (dslope (dslope φ t) t) := differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 h1.differentiableOn)
  unfold zeroSplit
  fun_prop

/-- Off `z = t`, `zeroSplit` is the paper's `φ_{p,ε}`. -/
theorem zeroSplit_eq {φ : ℂ → ℂ} {t ε : ℝ} (ht : t ≠ 0) (h0 : φ t = 0) (h1 : deriv φ t = 0)
    {z : ℂ} (hz : z ≠ t) :
    zeroSplit φ t ε z =
      (1 - z / ((t : ℂ) - ε)) * (1 - z / ((t : ℂ) + ε)) / (1 - z / t) ^ 2 * φ z := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hzt : z - t ≠ 0 := sub_ne_zero.2 hz
  have hzt' : (t : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [zeroSplit, dslope_dslope_of_ne h0 h1 hz]
  field_simp
  ring

/-- `φ_{p,ε}(0) = φ(0)`. -/
theorem zeroSplit_zero {φ : ℂ → ℂ} {t ε : ℝ} (ht : t ≠ 0) (h0 : φ t = 0) (h1 : deriv φ t = 0) :
    zeroSplit φ t ε 0 = φ 0 := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  rw [zeroSplit_eq ht h0 h1 (Ne.symm ht')]
  simp

/-- Admissibility of `φ_{p,ε}` follows from membership and `zeroSplit_zero`. -/
theorem zeroSplitAdmissible_of_mem {p : ℝ} (h : ZeroSplitMemStatement p) :
    ZeroSplitAdmissibleStatement p := fun φ hφ t ε ht h0 h1 hε0 hε1 ↦
  ⟨h φ hφ.1 t ε ht h0 h1 hε0 hε1, by rw [zeroSplit_zero ht h0 h1, hφ.2]⟩

/-- Equation (2.9) (`eq:perturb`): on the real line, with `x = t + ξ`, `ξ ≠ 0`,
`φ_{p,ε}(t + ξ) = (ξ² - ε²) / (ξ² (1 - ε²/t²)) · φ(t + ξ)`. -/
theorem zeroSplit_ofReal_add {φ : ℂ → ℂ} {t ε ξ : ℝ} (ht : t ≠ 0) (htε : |ε| < |t|)
    (h0 : φ t = 0) (h1 : deriv φ t = 0) (hξ : ξ ≠ 0) :
    zeroSplit φ t ε ((t + ξ : ℝ) : ℂ) =
      (((ξ ^ 2 - ε ^ 2) / (ξ ^ 2 * (1 - ε ^ 2 / t ^ 2)) : ℝ) : ℂ) * φ ((t + ξ : ℝ) : ℂ) := by
  have hne : ((t + ξ : ℝ) : ℂ) ≠ t := by
    rw [Ne, Complex.ofReal_inj]; intro h; exact hξ (by linarith)
  have htm : t - ε ≠ 0 := by
    intro h; have : t = ε := by linarith
    rw [this] at htε; exact lt_irrefl _ htε
  have htp : t + ε ≠ 0 := by
    intro h; have : t = -ε := by linarith
    rw [this, abs_neg] at htε; exact lt_irrefl _ htε
  have hsq : t ^ 2 - ε ^ 2 ≠ 0 := by
    have : t ^ 2 - ε ^ 2 = (t - ε) * (t + ε) := by ring
    rw [this]; exact mul_ne_zero htm htp
  have htm' : (t : ℂ) - ε ≠ 0 := by exact_mod_cast htm
  have htp' : (t : ℂ) + ε ≠ 0 := by exact_mod_cast htp
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  have hsq' : (t : ℂ) ^ 2 - ε ^ 2 ≠ 0 := by exact_mod_cast hsq
  rw [zeroSplit, dslope_dslope_of_ne h0 h1 hne]
  push_cast
  rw [show (t : ℂ) + ξ - t = ξ by ring]
  field_simp
  ring

/-- Lemma 2.3, first part, from its ingredients: realness of zeros, the multiplicity bound
input, finiteness of zero orders and the small-`ε` expansion. -/
theorem simpleZeros_of {p : ℝ} (hR : RealZerosStatement p) (hM : MultiplicityBoundInput p)
    (hO : ZeroOrderStatement) (hD : ZeroSplitDecreaseStatement p) : SimpleZerosStatement p := by
  intro φ h
  refine ⟨hR φ h, fun z hz hd ↦ ?_⟩
  have him := hR φ h z hz
  set t : ℝ := z.re with htdef
  have hzt : z = (t : ℂ) := Complex.ext (by simp [htdef]) (by simp [him])
  rw [hzt] at hz hd
  have ht : t ≠ 0 := by
    intro ht0
    rw [ht0] at hz
    simp [h.1.2] at hz
  obtain ⟨m, hm, hzo⟩ := hO φ h.1.1.1.1 (by simp [h.1.2]) t hz hd
  obtain ⟨ε, -, -, hmem, hlt⟩ := hD φ h.1.1 t m ht hm hzo (hM φ h t m hm hzo)
  have hadm : zeroSplit φ t ε ∈ Admissible p := ⟨hmem, by rw [zeroSplit_zero ht hz hd, h.1.2]⟩
  exact absurd (h.2 _ hadm) (not_le.2 hlt)

/-- Equation (2.7) from the Cartwright–Levinson input, the simplicity of zeros and the exact
type and reality of extremal functions (both proved in `Competitors`). -/
theorem zeroDensity_of {p : ℝ} (hp : 0 < p) (hCL : CartwrightLevinsonInput)
    (hS : SimpleZerosStatement p) : ZeroDensityStatement p := fun φ h ↦
  hCL p hp φ h.1.1 h.1.2 (h.im_eq_zero hp) (hS φ h) fun _ hc ↦ h.comp_mul_not_mem_PW hp hc

/-- Zeros of entire functions that are not identically zero have finite order
(`ZeroOrderStatement`), via Mathlib's `analyticOrderAt` and a global quotient. -/
theorem zeroOrder : ZeroOrderStatement := by
  intro φ hφ h0 t ht hd
  have han : AnalyticAt ℂ φ t := hφ.analyticAt t
  have hne : analyticOrderAt φ t ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hφ.analyticAt z) isPreconnected_univ (mem_univ t) htop
    exact h0 (hEq (mem_univ 0))
  obtain ⟨g, hg, hgt, hfg⟩ := (han.analyticOrderAt_ne_top).1 hne
  set n := analyticOrderNatAt φ t
  have hn0 : n ≠ 0 := by
    intro h
    rw [h] at hfg
    have := hfg.self_of_nhds
    simp only [pow_zero, one_smul] at this
    exact hgt (this ▸ ht)
  have hn1 : n ≠ 1 := by
    intro h
    rw [h] at hfg
    have hD : HasDerivAt (fun z ↦ (z - t) ^ 1 • g z) (g t) t := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (z - t) ^ 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t
      have h2 := h1.mul hg.differentiableAt.hasDerivAt
      convert h2 using 1
      simp
    have := hfg.deriv_eq
    rw [this, hD.deriv] at hd
    exact hgt hd
  have hn2 : 2 ≤ n := by omega
  refine ⟨n, hn2, Function.update (fun z ↦ φ z / (z - t) ^ n) t (g t), ?_, ?_, ?_⟩
  · intro z
    rcases eq_or_ne z t with hzt | hz
    · rw [hzt]
      have hev : Function.update (fun z ↦ φ z / (z - t) ^ n) t (g t) =ᶠ[𝓝 t] g := by
        filter_upwards [hfg] with w hw
        rcases eq_or_ne w t with hwt | hwt
        · rw [hwt, Function.update_self]
        · rw [Function.update_of_ne hwt, hw, smul_eq_mul]
          have : (w - t) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwt)
          field_simp
      exact (hev.differentiableAt_iff).2 hg.differentiableAt
    · have hev : Function.update (fun z ↦ φ z / (z - t) ^ n) t (g t) =ᶠ[𝓝 z]
          fun z ↦ φ z / (z - t) ^ n := by
        filter_upwards [isOpen_ne.mem_nhds hz] with w hw
        exact Function.update_of_ne hw _ _
      refine (hev.differentiableAt_iff).2 ?_
      exact (hφ z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hz))
  · simpa using hgt
  · intro z
    rcases eq_or_ne z t with hzt | hz
    · rw [hzt, ht, sub_self, zero_pow hn0, zero_mul]
    · rw [Function.update_of_ne hz]
      have : (z - t) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
      field_simp

end PWExtremals
