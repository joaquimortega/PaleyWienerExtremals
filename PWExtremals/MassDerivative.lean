/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces
public import PWExtremals.TailEstimate
public import PWExtremals.CorrectionLimit

/-!
# The derivative of `p ↦ 𝓜_p` (Lemma 5.1)

This file formalizes Lemma 5.1 (`e:env:derivative`, equation (5.1) `e:eq:mass-derivative`):
`p ↦ 𝓜_p` is `C¹` on `(0, ∞)` with `d𝓜_p/dp = ∫ |φ_p|^p log |φ_p|`.

* `logMoment p f = ∫ |f|^p log |f|`.
* The sandwich (5.2) `e:env:sandwich` and the elementary power bounds
  `s^p (q - p) log s ≤ s^q - s^p ≤ s^q (q - p) log s` give, for extremals `φ_p` and `φ_q`,
  `(q - p) logMoment p φ_q ≤ 𝓜_q - 𝓜_p ≤ (q - p) logMoment q φ_p` (proved here).
* `hasDerivAt_extremalValue_of_tendsto`: the derivative formula follows once the two
  log-moments are continuous at `q = p` (proved here).
* `ExponentRegularity`: the continuity in the exponent that the paper derives (incorrectly
  attributed to Lemma 2.2) from the local uniform convergence `φ_q → φ_p` and a tail bound
  uniform in `q` (`TailEstimateUniformStatement` of `TailEstimate`, proved there from
  `BernsteinInput`).
* `MassDerivativeStatement`: Lemma 5.1.
* `ExtremalContinuityOfInputsStatement`, `LebesgueRangeOfTailStatement`: the steps of the proof
  with their inputs visible in the type (`MontelInput`; the Phragmén–Lindelöf bound
  `UpperGrowthStatement` of `CorrectionLimit`; Lemma 2.1, `TailBound`).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The logarithmic moment `∫_ℝ |f(x)|^p log |f(x)| dx` of Lemma 5.1. Since `Real.log 0 = 0`
and `0 ^ p = 0` for `p ≠ 0`, the convention `0 log 0 = 0` is automatic. -/
def logMoment (p : ℝ) (f : ℂ → ℂ) : ℝ := ∫ x : ℝ, ‖f x‖ ^ p * Real.log ‖f x‖

/-- Lemma 5.1 (`e:env:derivative`): for every family `φ` of extremal functions, `p ↦ 𝓜_p` is
`C¹` on `(0, ∞)`, `|φ_p|^p log |φ_p|` is integrable and `d𝓜_p/dp = ∫ |φ_p|^p log |φ_p|`
(equation (5.1)). By Theorem 1.1 the family is unique; the statement does not need this. -/
def MassDerivativeStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ p * Real.log ‖φ p x‖) ∧
      HasDerivAt extremalValue (logMoment p (φ p)) p

/-- External input (Montel's theorem for entire functions; [J. B. Conway, *Functions of One
Complex Variable I*, 2nd ed., Thm VII.2.9], [W. Rudin, *Real and Complex Analysis*, 3rd ed.,
Thm 14.6] (Rudin: reference to be checked)): a sequence of entire functions bounded by a fixed
continuous function (hence locally uniformly bounded) has a locally uniformly convergent
subsequence. Not in Mathlib (`Mathlib/Analysis/LocallyConvex/Montel.lean` is about Montel
spaces). -/
def MontelInput : Prop :=
  ∀ (f : ℕ → ℂ → ℂ) (B : ℂ → ℝ), Continuous B → (∀ k, Differentiable ℂ (f k)) →
    (∀ k z, ‖f k z‖ ≤ B z) →
      ∃ (ψ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ψ ∧
        TendstoLocallyUniformly (fun k ↦ f (ψ k)) g atTop

/-- Proof of Lemma 5.1, continuity step: `𝓜_q → 𝓜_p` and `φ_q → φ_p` locally uniformly as
`q → p`. A predicate on the family `φ`; the paper proves it from Montel's theorem, the
Phragmén–Lindelöf bound, Fatou's lemma and `UniqueExtremal p`, which is
`ExtremalContinuityOfInputsStatement`. -/
def ExtremalContinuityStatement (φ : ℝ → ℂ → ℂ) (p : ℝ) : Prop :=
  Tendsto extremalValue (𝓝 p) (𝓝 (extremalValue p)) ∧
    TendstoLocallyUniformly φ (φ p) (𝓝 p)

/-- Proof of Lemma 5.1: `φ_p ∈ L^q` for every `q > p/2` (dyadic Hölder argument from
Lemma 2.1 and `|φ_p| ≤ 1`). A predicate on `(p, φ)`; for extremal functions it is
`LebesgueRangeOfTailStatement`. -/
def LebesgueRangeStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ q : ℝ, p / 2 < q → Integrable (fun x : ℝ ↦ ‖φ (x : ℂ)‖ ^ q)

/-- The continuity step of Lemma 5.1 with its inputs visible in the type (the bound
`limsup 𝓜_q ≤ 𝓜_p` uses `φ_p ∈ L^{p₀}`, `p₀ < p`, hence Lemma 2.1 for `φ_p`; the normal-family
bound `|φ_q(z)| ≤ e^{π |Im z|}` is the Phragmén–Lindelöf bound `UpperGrowthStatement`). -/
def ExtremalContinuityOfInputsStatement : Prop :=
  MontelInput → UpperGrowthStatement →
    ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
      ∀ p : ℝ, 0 < p → UniqueExtremal p → TailBound p (φ p) → ExtremalContinuityStatement φ p

/-- "`φ_p ∈ L^q` for `q > p/2`" for an extremal function, from Lemma 2.1. -/
def LebesgueRangeOfTailStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ), 0 < p → IsExtremal p φ → TailBound p φ → LebesgueRangeStatement p φ

/-- Continuity in the exponent of the log-moments of the family `φ` near `p`: the integrals
`∫ |φ_q|^r` and `∫ |φ_q|^r log |φ_q|` exist for `(q, r)` near `(p, p)`, and
`∫ |φ_q|^r log |φ_q| → ∫ |φ_p|^p log |φ_p|`. The cases `r = p` (equation (5.3) `eq:left`),
`q = p` and `r = q` (continuity of the derivative, needed for `C¹`) are all used. -/
structure ExponentRegularity (φ : ℝ → ℂ → ℂ) (p : ℝ) : Prop where
  integrable : ∀ᶠ qr : ℝ × ℝ in 𝓝 (p, p),
    Integrable (fun x : ℝ ↦ ‖φ qr.1 x‖ ^ qr.2) ∧
      Integrable (fun x : ℝ ↦ ‖φ qr.1 x‖ ^ qr.2 * Real.log ‖φ qr.1 x‖)
  tendsto : Tendsto (fun qr : ℝ × ℝ ↦ logMoment qr.2 (φ qr.1)) (𝓝 (p, p))
    (𝓝 (logMoment p (φ p)))

/-- `ExponentRegularity` follows from the continuity of `q ↦ φ_q`, the uniform tail bound and
`|φ_q| ≤ 1` (dominated convergence on `[-R, R]`, dyadic Hölder on `|x| > R`). -/
def ExponentRegularityStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    (∀ q : ℝ, 0 < q → ∀ x : ℝ, ‖φ q x‖ ≤ 1) → TailEstimateUniformStatement →
    ∀ p : ℝ, 0 < p → ExtremalContinuityStatement φ p → ExponentRegularity φ p

namespace MassDerivative

/-- Lower power bound: `s^p (q - p) log s ≤ s^q - s^p` for `s ≥ 0` and `p, q ≠ 0`. -/
theorem rpow_mul_log_le_rpow_sub_rpow {s p q : ℝ} (hs : 0 ≤ s) (hp : p ≠ 0) (hq : q ≠ 0) :
    s ^ p * ((q - p) * Real.log s) ≤ s ^ q - s ^ p := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [Real.zero_rpow hp, Real.zero_rpow hq]
  · have h1 : s ^ q = s ^ p * Real.exp ((q - p) * Real.log s) := by
      rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos hs, ← Real.exp_add]
      ring_nf
    have h2 := Real.add_one_le_exp ((q - p) * Real.log s)
    have h3 : 0 < s ^ p := Real.rpow_pos_of_pos hs p
    rw [h1]
    nlinarith

/-- Upper power bound: `s^q - s^p ≤ s^q (q - p) log s` for `s ≥ 0` and `p, q ≠ 0`. -/
theorem rpow_sub_rpow_le_rpow_mul_log {s p q : ℝ} (hs : 0 ≤ s) (hp : p ≠ 0) (hq : q ≠ 0) :
    s ^ q - s ^ p ≤ s ^ q * ((q - p) * Real.log s) := by
  have h := rpow_mul_log_le_rpow_sub_rpow hs hq hp
  linarith

/-- Monotonicity in the exponent: if `f ∈ PW^p` and `|f| ≤ 1` on `ℝ`, then `|f|^q` is
integrable for every `q ≥ p` (the case `q > p` of "`φ_p ∈ L^q` for `q > p/2`"). -/
theorem integrable_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : f ∈ PW p)
    (hle : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ q) := by
  have hcont : Continuous fun x : ℝ ↦ ‖f (x : ℂ)‖ :=
    (hf.1.1.continuous.comp Complex.continuous_ofReal).norm
  refine hf.2.mono' ((hcont.rpow_const fun _ ↦ Or.inr (hp.le.trans hpq)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hle x) hp.le hpq

/-- The identity `(s^q - s^p)/(q - p) = ∫_0^1 s^{p + t(q - p)} log s dt` of the proof of
Lemma 5.1, in multiplied-out form, for `s > 0`. -/
theorem rpow_sub_rpow_eq_integral {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    s ^ q - s ^ p = (q - p) * ∫ t in (0 : ℝ)..1, s ^ (p + t * (q - p)) * Real.log s := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ s ^ (p + t * (q - p)))
      (s ^ (p + t * (q - p)) * Real.log s * (q - p)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ p + t * (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).mul_const (q - p)).const_add p
    exact (Real.hasStrictDerivAt_const_rpow hs _).hasDerivAt.comp t h1
  have hcont : Continuous fun t : ℝ ↦ s ^ (p + t * (q - p)) * Real.log s * (q - p) := by
    simp_rw [Real.rpow_def_of_pos hs]
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at this
  simp only [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith [this]

/-- The sandwich (5.2) combined with the power bounds: for extremal `φ_p`, `φ_q` with
`φ_q ∈ L^p` and `φ_p ∈ L^q`, `(q - p) ∫ |φ_q|^p log |φ_q| ≤ 𝓜_q - 𝓜_p ≤
(q - p) ∫ |φ_p|^q log |φ_p|`. No sign condition on `q - p` is needed. -/
theorem sandwich {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {φp φq : ℂ → ℂ}
    (hφp : IsExtremal p φp) (hφq : IsExtremal q φq)
    (hqp : Integrable (fun x : ℝ ↦ ‖φq x‖ ^ p))
    (hpq : Integrable (fun x : ℝ ↦ ‖φp x‖ ^ q))
    (hlq : Integrable (fun x : ℝ ↦ ‖φq x‖ ^ p * Real.log ‖φq x‖))
    (hlp : Integrable (fun x : ℝ ↦ ‖φp x‖ ^ q * Real.log ‖φp x‖)) :
    (q - p) * logMoment p φq ≤ extremalValue q - extremalValue p ∧
      extremalValue q - extremalValue p ≤ (q - p) * logMoment q φp := by
  have hqq : Integrable (fun x : ℝ ↦ ‖φq x‖ ^ q) := hφq.1.1.2
  have hpp : Integrable (fun x : ℝ ↦ ‖φp x‖ ^ p) := hφp.1.1.2
  have hφq_adm : φq ∈ Admissible p := ⟨⟨hφq.1.1.1, hqp⟩, hφq.1.2⟩
  have hφp_adm : φp ∈ Admissible q := ⟨⟨hφp.1.1.1, hpq⟩, hφp.1.2⟩
  have eq_q := hφq.lpMass_eq.symm
  have eq_p := hφp.lpMass_eq.symm
  constructor
  · -- `𝓜_p ≤ ∫ |φ_q|^p`
    have hle : extremalValue p ≤ lpMass p φq := by
      rw [eq_p]; exact hφp.2 φq hφq_adm
    have hint : (q - p) * logMoment p φq ≤ lpMass q φq - lpMass p φq := by
      unfold logMoment lpMass
      rw [← integral_const_mul, ← integral_sub hqq hqp]
      refine integral_mono (hlq.const_mul (q - p)) (hqq.sub hqp) fun x ↦ ?_
      have := rpow_mul_log_le_rpow_sub_rpow (norm_nonneg (φq x)) hp hq
      simp only
      linarith
    rw [eq_q]
    linarith
  · have hle : extremalValue q ≤ lpMass q φp := by
      rw [eq_q]; exact hφq.2 φp hφp_adm
    have hint : lpMass q φp - lpMass p φp ≤ (q - p) * logMoment q φp := by
      unfold logMoment lpMass
      rw [← integral_const_mul, ← integral_sub hpq hpp]
      refine integral_mono (hpq.sub hpp) (hlp.const_mul (q - p)) fun x ↦ ?_
      have := rpow_sub_rpow_le_rpow_mul_log (norm_nonneg (φp x)) hp hq
      simp only
      linarith
    rw [eq_p]
    linarith

/-- The derivative formula (5.1) at `p`, given extremals for all exponents, the integrability
needed in (5.2) for `q` near `p`, and the continuity at `q = p` of `q ↦ ∫ |φ_q|^p log |φ_q|`
(equation (5.3)) and of `q ↦ ∫ |φ_p|^q log |φ_p|`. -/
theorem hasDerivAt_extremalValue_of_tendsto {φ : ℝ → ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q))
    (hint : ∀ᶠ q in 𝓝 p,
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ p) ∧ Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ q) ∧
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ p * Real.log ‖φ q x‖) ∧
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ q * Real.log ‖φ p x‖))
    (h₁ : Tendsto (fun q ↦ logMoment p (φ q)) (𝓝 p) (𝓝 (logMoment p (φ p))))
    (h₂ : Tendsto (fun q ↦ logMoment q (φ p)) (𝓝 p) (𝓝 (logMoment p (φ p)))) :
    HasDerivAt extremalValue (logMoment p (φ p)) p := by
  rw [hasDerivAt_iff_tendsto_slope]
  set D := logMoment p (φ p)
  -- `|slope - D| ≤ |A q - D| + |B q - D|` with `A q, B q` the two log-moments.
  have hpos : ∀ᶠ q in 𝓝 p, 0 < q := lt_mem_nhds hp
  have key : ∀ᶠ q in 𝓝[≠] p,
      |slope extremalValue p q - D| ≤ |logMoment p (φ q) - D| + |logMoment q (φ p) - D| := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hint.and hpos),
      self_mem_nhdsWithin] with q ⟨⟨hqp, hpq, hlq, hlp⟩, hq⟩ hne
    have hne' : q - p ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨h1, h2⟩ := sandwich hp.ne' hq.ne' (hext p hp) (hext q hq) hqp hpq hlq hlp
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne' with hneg | hpos'
    · have a1 : logMoment q (φ p) ≤ (extremalValue q - extremalValue p) / (q - p) := by
        rw [le_div_iff_of_neg hneg]; linarith
      have a2 : (extremalValue q - extremalValue p) / (q - p) ≤ logMoment p (φ q) := by
        rw [div_le_iff_of_neg hneg]; linarith
      rw [abs_le]
      constructor <;>
        cases abs_cases (logMoment p (φ q) - D) <;> cases abs_cases (logMoment q (φ p) - D) <;>
        linarith
    · have a1 : logMoment p (φ q) ≤ (extremalValue q - extremalValue p) / (q - p) := by
        rw [le_div_iff₀ hpos']; linarith
      have a2 : (extremalValue q - extremalValue p) / (q - p) ≤ logMoment q (φ p) := by
        rw [div_le_iff₀ hpos']; linarith
      rw [abs_le]
      constructor <;>
        cases abs_cases (logMoment p (φ q) - D) <;> cases abs_cases (logMoment q (φ p) - D) <;>
        linarith
  have hA : Tendsto (fun q ↦ |logMoment p (φ q) - D| + |logMoment q (φ p) - D|) (𝓝[≠] p)
      (𝓝 0) := by
    have h₁' := (h₁.sub_const D).abs
    have h₂' := (h₂.sub_const D).abs
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (h₁'.add h₂'))
  have hsq : Tendsto (fun q ↦ slope extremalValue p q - D) (𝓝[≠] p) (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using key) hA
  simpa using hsq.add_const D

/-- `C¹` on `(0, ∞)` from a pointwise derivative `D` that is continuous on `(0, ∞)`. -/
theorem contDiffOn_one_of_hasDerivAt {f D : ℝ → ℝ}
    (hf : ∀ p : ℝ, 0 < p → HasDerivAt f (D p) p) (hD : ContinuousOn D (Ioi 0)) :
    ContDiffOn ℝ 1 f (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hD.congr fun x hx ↦ (hf x hx).deriv

/-- Lemma 5.1 from `ExponentRegularity` at every `p > 0`. -/
theorem massDerivative_of_exponentRegularity {φ : ℝ → ℂ → ℂ}
    (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q))
    (hreg : ∀ p : ℝ, 0 < p → ExponentRegularity φ p) :
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ p * Real.log ‖φ p x‖) ∧
      HasDerivAt extremalValue (logMoment p (φ p)) p := by
  have hderiv : ∀ p : ℝ, 0 < p → HasDerivAt extremalValue (logMoment p (φ p)) p := by
    intro p hp
    have hr := hreg p hp
    -- the maps `q ↦ (q, p)`, `q ↦ (p, q)` tend to `(p, p)`
    have t1 : Tendsto (fun q : ℝ ↦ (q, p)) (𝓝 p) (𝓝 (p, p)) :=
      (continuous_id.prodMk continuous_const).tendsto' p (p, p) rfl
    have t2 : Tendsto (fun q : ℝ ↦ (p, q)) (𝓝 p) (𝓝 (p, p)) :=
      (continuous_const.prodMk continuous_id).tendsto' p (p, p) rfl
    have hint := (t1.eventually hr.integrable).and (t2.eventually hr.integrable)
    refine hasDerivAt_extremalValue_of_tendsto hp hext ?_ (hr.tendsto.comp t1)
      (hr.tendsto.comp t2)
    filter_upwards [hint] with q ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨a1, b1, a2, b2⟩
  have hcont : ContinuousOn (fun p ↦ logMoment p (φ p)) (Ioi 0) := by
    intro p hp
    have t3 : Tendsto (fun q : ℝ ↦ (q, q)) (𝓝 p) (𝓝 (p, p)) :=
      (continuous_id.prodMk continuous_id).tendsto' p (p, p) rfl
    exact ((hreg p hp).tendsto.comp t3).mono_left nhdsWithin_le_nhds
  refine ⟨contDiffOn_one_of_hasDerivAt hderiv hcont, fun p hp ↦ ⟨?_, hderiv p hp⟩⟩
  have t0 : Tendsto (fun _ : ℝ ↦ (p, p)) (𝓝 p) (𝓝 (p, p)) := tendsto_const_nhds
  exact ((t0.eventually (hreg p hp).integrable).self_of_nhds).2

end MassDerivative

end PWExtremals
