/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Interfaces

/-!
# Competitors and trivial facts about extremal functions

Section 2 of the paper ("Preliminaries", tex lines 254–257) uses freely a list of elementary
facts about an extremal function `φ = φ_p`. This file proves them from the definitions of
`PWExtremals.Basic`, together with the closure properties of the class `HasExpTypeLE` that
are needed to build competitors.

* Closure of exponential type under products, dilations, translations, reflections,
  conjugation `z ↦ conj (f (conj z))` and difference quotients (`dslope`).
* `csinc z = sin z / z` (entire, of exponential type `1`).
* For an extremal `φ` and `0 < p`: `lpMass p φ = 𝓜_p`, `0 < 𝓜_p`, `‖φ x‖ ≤ 1` on `ℝ`,
  `φ` is real on `ℝ` ([BCOS, Lemma 2.3], proved here), `φ'(0) = 0`, the reflections
  `z ↦ φ (-z)` and `z ↦ conj (φ (conj z))` are extremal (so uniqueness forces `φ` to be even
  and real), and `φ` has exact type `π` in the sense that no dilation `φ (c z)`, `c > 1`,
  lies in `PW p`.
* The competitors of Lemma 2.1: `z ↦ φ ((1-ε) z) sinc (ε z)` and `z ↦ φ ((1-ε) z) φ (ε z)`
  are admissible for `0 < ε < 1`, with the change-of-variables formula for their mass.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-! ### Exponential type -/

namespace HasExpTypeLE

variable {f g : ℂ → ℂ} {a b : ℝ}

/-- The constant in an exponential-type bound is nonnegative. -/
lemma const_nonneg {C σ : ℝ} (h : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * ‖z‖)) : 0 ≤ C := by
  have h0 := h 0
  simp only [norm_zero, mul_zero, Real.exp_zero, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Exponential type is monotone in the type. -/
theorem mono (hf : HasExpTypeLE f a) (hab : a ≤ b) : HasExpTypeLE f b := by
  refine ⟨hf.1, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 ε hε
  have h0 : 0 ≤ C := const_nonneg hC
  refine ⟨C, fun z ↦ (hC z).trans ?_⟩
  gcongr

/-- Constants have exponential type `0`. -/
theorem const (c : ℂ) : HasExpTypeLE (fun _ ↦ c) 0 := by
  refine ⟨differentiable_const c, fun ε hε ↦ ⟨‖c‖, fun z ↦ ?_⟩⟩
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

/-- The identity has exponential type `0`. -/
theorem id : HasExpTypeLE (fun z ↦ z) 0 := by
  refine ⟨differentiable_id, fun ε hε ↦ ⟨1 / ε, fun z ↦ ?_⟩⟩
  have h := Real.add_one_le_exp (ε * ‖z‖)
  rw [zero_add, div_mul_eq_mul_div, one_mul, le_div_iff₀ hε]
  nlinarith [norm_nonneg z]

/-- Exponential types add under products. -/
theorem mul (hf : HasExpTypeLE f a) (hg : HasExpTypeLE g b) :
    HasExpTypeLE (fun z ↦ f z * g z) (a + b) := by
  refine ⟨hf.1.mul hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hf.2 (ε / 2) (by positivity)
  obtain ⟨C₂, hC₂⟩ := hg.2 (ε / 2) (by positivity)
  refine ⟨C₁ * C₂, fun z ↦ ?_⟩
  rw [norm_mul]
  calc ‖f z‖ * ‖g z‖
      ≤ (C₁ * Real.exp ((a + ε / 2) * ‖z‖)) * (C₂ * Real.exp ((b + ε / 2) * ‖z‖)) :=
        mul_le_mul (hC₁ z) (hC₂ z) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ z))
    _ = C₁ * C₂ * Real.exp ((a + b + ε) * ‖z‖) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        ring_nf

/-- A sum of two functions of exponential type at most `a` has exponential type at most `a`. -/
theorem add (hf : HasExpTypeLE f a) (hg : HasExpTypeLE g a) :
    HasExpTypeLE (fun z ↦ f z + g z) a := by
  refine ⟨hf.1.add hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hf.2 ε hε
  obtain ⟨C₂, hC₂⟩ := hg.2 ε hε
  refine ⟨C₁ + C₂, fun z ↦ (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hC₁ z) (hC₂ z)

/-- Multiplying by a constant does not change the exponential type. -/
theorem const_mul (hf : HasExpTypeLE f a) (c : ℂ) : HasExpTypeLE (fun z ↦ c * f z) a := by
  simpa using (const c).mul hf

/-- Dilation: `z ↦ f (c z)` has exponential type at most `‖c‖ a`. -/
theorem comp_mul (hf : HasExpTypeLE f a) (c : ℂ) :
    HasExpTypeLE (fun z ↦ f (c * z)) (‖c‖ * a) := by
  refine ⟨hf.1.comp (differentiable_id.const_mul c), fun ε hε ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨‖f 0‖, fun z ↦ ?_⟩
    simp only [zero_mul, norm_zero, zero_add]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
  · have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨C, hC⟩ := hf.2 (ε / ‖c‖) (div_pos hε hc')
    refine ⟨C, fun z ↦ (hC (c * z)).trans_eq ?_⟩
    rw [norm_mul]
    congr 2
    field_simp [hc'.ne']

/-- Translation does not change the exponential type. -/
theorem comp_add (hf : HasExpTypeLE f a) (w : ℂ) : HasExpTypeLE (fun z ↦ f (z + w)) a := by
  refine ⟨hf.1.comp (differentiable_id.add_const w), fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 ε hε
  have h0 := const_nonneg hC
  refine ⟨C * Real.exp (|a + ε| * ‖w‖), fun z ↦ (hC (z + w)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h1 : |‖z + w‖ - ‖z‖| ≤ ‖w‖ := by
    simpa using abs_norm_sub_norm_le (z + w) z
  have h2 : (a + ε) * (‖z + w‖ - ‖z‖) ≤ |a + ε| * ‖w‖ :=
    (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  linarith

/-- Reflection `z ↦ f (-z)` does not change the exponential type. -/
theorem comp_neg (hf : HasExpTypeLE f a) : HasExpTypeLE (fun z ↦ f (-z)) a :=
  ⟨hf.1.comp differentiable_neg, fun ε hε ↦ (hf.2 ε hε).imp fun C hC z ↦ by
    simpa using hC (-z)⟩

/-- Conjugation `z ↦ conj (f (conj z))` does not change the exponential type. -/
theorem conj_conj (hf : HasExpTypeLE f a) :
    HasExpTypeLE (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) a := by
  refine ⟨fun z ↦ ?_, fun ε hε ↦ (hf.2 ε hε).imp fun C hC z ↦ by
    simpa using hC ((starRingEnd ℂ) z)⟩
  have h := (hf.1 ((starRingEnd ℂ) z)).conj_conj
  simpa [Function.comp_def] using h

/-- The difference quotient `dslope f w` has the same exponential type as `f`
(for a nonnegative type). -/
theorem dslope (hf : HasExpTypeLE f a) (ha : 0 ≤ a) (w : ℂ) :
    HasExpTypeLE (_root_.dslope f w) a := by
  have hd : Differentiable ℂ (_root_.dslope f w) := differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 hf.1.differentiableOn)
  refine ⟨hd, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 ε hε
  have hC0 := const_nonneg hC
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall w 1).exists_bound_of_continuousOn hd.continuous.continuousOn
  have hK : 0 ≤ max B 0 + C + ‖f w‖ := by
    have := le_max_right B 0; have := norm_nonneg (f w); linarith
  refine ⟨max B 0 + C + ‖f w‖, fun z ↦ ?_⟩
  have he : 1 ≤ Real.exp ((a + ε) * ‖z‖) := Real.one_le_exp (by positivity)
  by_cases hz : z ∈ Metric.closedBall w 1
  · calc ‖_root_.dslope f w z‖ ≤ B := hB z hz
      _ ≤ max B 0 + C + ‖f w‖ := by
          have := le_max_left B 0; have := norm_nonneg (f w); linarith
      _ ≤ _ := le_mul_of_one_le_right hK he
  · have hzw : z ≠ w := fun h ↦ hz (h ▸ Metric.mem_closedBall_self zero_le_one)
    have h1 : 1 < ‖z - w‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    rw [dslope_of_ne _ hzw, slope_def_field, norm_div]
    calc ‖f z - f w‖ / ‖z - w‖ ≤ ‖f z - f w‖ :=
          div_le_self (norm_nonneg _) h1.le
      _ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ C * Real.exp ((a + ε) * ‖z‖) + ‖f w‖ * Real.exp ((a + ε) * ‖z‖) :=
          add_le_add (hC z) (le_mul_of_one_le_right (norm_nonneg _) he)
      _ ≤ (max B 0 + C + ‖f w‖) * Real.exp ((a + ε) * ‖z‖) := by
          have := le_max_right B 0
          nlinarith [Real.exp_pos ((a + ε) * ‖z‖)]

end HasExpTypeLE

/-- `‖sin z‖ ≤ e^{‖z‖}`. -/
lemma norm_sin_le_exp_norm (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by simpa using (abs_le.1 (Complex.abs_im_le_norm z)).2)
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp ‖z‖ := by
    rw [Complex.norm_exp]
    have := (abs_le.1 (Complex.abs_im_le_norm z)).1
    exact Real.exp_le_exp.2 (by simp; linarith)
  have h3 := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  linarith

/-- The complex sine has exponential type `1`. -/
theorem hasExpTypeLE_sin : HasExpTypeLE Complex.sin 1 := by
  refine ⟨Complex.differentiable_sin, fun ε hε ↦ ⟨1, fun z ↦ ?_⟩⟩
  rw [one_mul]
  exact (norm_sin_le_exp_norm z).trans
    (Real.exp_le_exp.2 (by nlinarith [norm_nonneg z]))

/-- The entire function `sinc z = sin z / z` (with `sinc 0 = 1`), defined as the difference
quotient of `sin` at `0`. -/
def csinc : ℂ → ℂ := dslope Complex.sin 0

/-- `csinc` is entire of exponential type `1`. -/
theorem hasExpTypeLE_csinc : HasExpTypeLE csinc 1 :=
  hasExpTypeLE_sin.dslope zero_le_one 0

/-- On the real line `csinc` is Mathlib's `Real.sinc`. -/
theorem csinc_ofReal (x : ℝ) : csinc (x : ℂ) = (Real.sinc x : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [csinc, dslope_same, Complex.deriv_sin]
  · have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    rw [csinc, dslope_of_ne _ hx', slope_def_field, Real.sinc_of_ne_zero hx]
    push_cast
    simp

/-- `|sinc x| ≤ 1` on the real line. -/
theorem norm_csinc_ofReal_le_one (x : ℝ) : ‖csinc (x : ℂ)‖ ≤ 1 := by
  rw [csinc_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_sinc_le_one x

/-- `|sinc x| ≤ 1 / |x|` on the real line. -/
theorem norm_csinc_ofReal_le_inv {x : ℝ} (hx : x ≠ 0) : ‖csinc (x : ℂ)‖ ≤ |x|⁻¹ := by
  rw [csinc_ofReal, Complex.norm_real, Real.norm_eq_abs, Real.sinc_of_ne_zero hx, abs_div,
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (abs_nonneg x)) (Real.abs_sin_le_one x)

/-! ### Elementary facts about `lpMass` and `PW` -/

/-- `lpMass` is nonnegative. -/
theorem lpMass_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ lpMass p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- For an entire `f` and `0 < p`, the function `x ↦ ‖f x‖ ^ p` is continuous on `ℝ`. -/
theorem continuous_norm_rpow {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun x : ℝ ↦ ‖f x‖ ^ p :=
  ((hf.comp Complex.continuous_ofReal).norm).rpow_const fun _ ↦ Or.inr hp.le

/-- A continuous nonnegative integrable function on `ℝ` with zero integral vanishes. -/
theorem eq_zero_of_integral_eq_zero {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x)
    (hi : Integrable F) (h : ∫ x, F x = 0) (x : ℝ) : F x = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ h0 x) hi).1 h
  exact congrFun ((Continuous.ae_eq_iff_eq volume hF continuous_zero).1 hae) x

/-- Change of variables for the mass of a dilation. -/
theorem lpMass_comp_mul (p : ℝ) (f : ℂ → ℂ) {c : ℝ} (hc : 0 < c) :
    lpMass p (fun z ↦ f (c * z)) = c⁻¹ * lpMass p f := by
  have h := Measure.integral_comp_mul_left (fun x : ℝ ↦ ‖f x‖ ^ p) c
  simp only [Complex.ofReal_mul, smul_eq_mul, abs_inv, abs_of_pos hc] at h
  exact h

/-- Change of variables for the mass of a product competitor `z ↦ f (c z) S z`. -/
theorem lpMass_comp_mul_mul (p : ℝ) (f S : ℂ → ℂ) {c : ℝ} (hc : 0 < c) :
    lpMass p (fun z ↦ f (c * z) * S z) =
      c⁻¹ * ∫ y : ℝ, ‖f y‖ ^ p * ‖S ((y / c : ℝ) : ℂ)‖ ^ p := by
  have h := Measure.integral_comp_mul_left
    (fun y : ℝ ↦ ‖f y‖ ^ p * ‖S ((y / c : ℝ) : ℂ)‖ ^ p) c
  simp only [smul_eq_mul, abs_inv, abs_of_pos hc] at h
  rw [← h, lpMass]
  congr 1
  ext x
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_div_cancel_left₀ _ hc.ne']
  push_cast
  ring_nf

/-- The dilation-multiplier competitor: if `f ∈ PW^p`, `0 < c ≤ 1`, and `S` is entire of type
at most `(1 - c) π` and bounded on `ℝ`, then `z ↦ f (c z) S z ∈ PW^p`. -/
theorem mem_PW_comp_mul_mul {p c : ℝ} (hp : 0 < p) {f S : ℂ → ℂ} (hf : f ∈ PW p)
    (hc : 0 < c) (hS : HasExpTypeLE S ((1 - c) * Real.pi)) {B : ℝ}
    (hSB : ∀ x : ℝ, ‖S x‖ ≤ B) : (fun z ↦ f (c * z) * S z) ∈ PW p := by
  refine ⟨?_, ?_⟩
  · have h := (hf.1.comp_mul (c : ℂ)).mul hS
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le] at h
    convert h using 1
    ring
  · have hint : Integrable (fun x : ℝ ↦ ‖f ((c : ℂ) * x)‖ ^ p) := by
      simpa [Complex.ofReal_mul] using hf.2.comp_mul_left' hc.ne'
    refine (hint.mul_const (B ^ p)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (continuous_norm_rpow hp
        ((hf.1.1.comp (differentiable_id.const_mul _)).mul hS.1).continuous).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hSB x) hp.le)
        (Real.rpow_nonneg (norm_nonneg _) _)

/-- Translation and normalization: if `f ∈ PW^p` and `w : ℝ`, then
`z ↦ (f w)⁻¹ f (z + w) ∈ PW^p`. -/
theorem mem_PW_translate {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) (w : ℝ) :
    (fun z ↦ (f w)⁻¹ * f (z + w)) ∈ PW p := by
  refine ⟨(hf.1.comp_add w).const_mul _, ?_⟩
  have h := (hf.2.comp_add_right w).const_mul (‖f w‖⁻¹ ^ p)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [norm_mul, norm_inv, Complex.ofReal_add]
  rw [Real.mul_rpow (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)]

/-! ### Extremal functions -/

variable {p : ℝ} {φ : ℂ → ℂ}

/-- For an extremal function, `lpMass p φ = 𝓜_p`. -/
theorem IsExtremal.lpMass_eq (h : IsExtremal p φ) : lpMass p φ = extremalValue p := by
  have hl : IsLeast (lpMass p '' Admissible p) (lpMass p φ) :=
    ⟨⟨φ, h.1, rfl⟩, by rintro _ ⟨f, hf, rfl⟩; exact h.2 f hf⟩
  exact hl.csInf_eq.symm

/-- The mass of an extremal function is positive. -/
theorem IsExtremal.lpMass_pos (hp : 0 < p) (h : IsExtremal p φ) : 0 < lpMass p φ := by
  rcases (lpMass_nonneg p φ).lt_or_eq with hlt | heq
  · exact hlt
  · have h0 := eq_zero_of_integral_eq_zero (continuous_norm_rpow hp h.1.1.1.1.continuous)
      (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) h.1.1.2 heq.symm 0
    simp [h.1.2] at h0

/-- If an extremal function exists, then `𝓜_p > 0`. -/
theorem IsExtremal.extremalValue_pos (hp : 0 < p) (h : IsExtremal p φ) :
    0 < extremalValue p :=
  h.lpMass_eq ▸ h.lpMass_pos hp

/-- An extremal function satisfies `‖φ x‖ ≤ 1` on the real line: the normalized translate
`z ↦ φ (z + x) / φ x` is admissible and has mass `lpMass p φ / ‖φ x‖ ^ p`. -/
theorem IsExtremal.norm_le_one (hp : 0 < p) (h : IsExtremal p φ) (x : ℝ) : ‖φ x‖ ≤ 1 := by
  by_cases hx : φ x = 0
  · simp [hx]
  have hpos : 0 < ‖φ x‖ := norm_pos_iff.2 hx
  have hadm : (fun z ↦ (φ x)⁻¹ * φ (z + x)) ∈ Admissible p :=
    ⟨mem_PW_translate h.1.1 x, by simp [hx]⟩
  have hmass : lpMass p (fun z ↦ (φ x)⁻¹ * φ (z + x)) = (‖φ x‖ ^ p)⁻¹ * lpMass p φ := by
    unfold lpMass
    have h1 := integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦ ‖φ t‖ ^ p) x
    simp only [norm_mul, norm_inv]
    simp_rw [Real.mul_rpow (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _),
      Real.inv_rpow (norm_nonneg _)]
    rw [integral_const_mul, ← h1]
    push_cast
    rfl
  have hle := h.2 _ hadm
  rw [hmass] at hle
  have hm := h.lpMass_pos hp
  have hpx : 0 < ‖φ x‖ ^ p := Real.rpow_pos_of_pos hpos p
  have h1 : ‖φ x‖ ^ p ≤ 1 := by
    have : 1 * lpMass p φ ≤ (‖φ x‖ ^ p)⁻¹ * lpMass p φ := by simpa using hle
    have h2 := le_of_mul_le_mul_right this hm
    exact (one_le_inv₀ hpx).1 h2
  by_contra hgt
  push Not at hgt
  exact absurd h1 (not_le.2 (Real.one_lt_rpow hgt hp))

/-- The reflection `z ↦ φ (-z)` of an extremal function is extremal. -/
theorem IsExtremal.reflect (h : IsExtremal p φ) : IsExtremal p (fun z ↦ φ (-z)) := by
  have hint : Integrable (fun x : ℝ ↦ ‖φ (-(x : ℂ))‖ ^ p) := by
    simpa using h.1.1.2.comp_neg
  have hmass : lpMass p (fun z ↦ φ (-z)) = lpMass p φ := by
    unfold lpMass
    simpa using integral_neg_eq_self (fun x : ℝ ↦ ‖φ x‖ ^ p) volume
  refine ⟨⟨⟨h.1.1.1.comp_neg, hint⟩, by simpa using h.1.2⟩, fun f hf ↦ ?_⟩
  rw [hmass]
  exact h.2 f hf

/-- The conjugate `z ↦ conj (φ (conj z))` of an extremal function is extremal. -/
theorem IsExtremal.conj_conj (h : IsExtremal p φ) :
    IsExtremal p (fun z ↦ (starRingEnd ℂ) (φ ((starRingEnd ℂ) z))) := by
  have hmass : lpMass p (fun z ↦ (starRingEnd ℂ) (φ ((starRingEnd ℂ) z))) = lpMass p φ := by
    unfold lpMass
    simp
  refine ⟨⟨⟨h.1.1.1.conj_conj, by simpa using h.1.1.2⟩, by simp [h.1.2]⟩, fun f hf ↦ ?_⟩
  rw [hmass]
  exact h.2 f hf

/-- An extremal function is real on the real line ([BCOS, Lemma 2.3]): otherwise
`ψ = (φ + φ^*) / 2`, which equals `Re φ` on `ℝ`, would have strictly smaller mass. -/
theorem IsExtremal.im_eq_zero (hp : 0 < p) (h : IsExtremal p φ) (x : ℝ) : (φ x).im = 0 := by
  set ψ : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (φ z + (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)))
    with hψ
  have hψx : ∀ y : ℝ, ψ y = ((φ y).re : ℂ) := fun y ↦ by
    apply Complex.ext <;> simp [hψ]
    ring
  have hle : ∀ y : ℝ, ‖ψ y‖ ^ p ≤ ‖φ y‖ ^ p := fun y ↦ by
    rw [hψx, Complex.norm_real, Real.norm_eq_abs]
    exact Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) hp.le
  have hψc : Continuous ψ :=
    (((h.1.1.1.add h.1.1.1.conj_conj).const_mul (1 / 2 : ℂ)).1).continuous
  have hψint : Integrable (fun y : ℝ ↦ ‖ψ y‖ ^ p) :=
    h.1.1.2.mono' (continuous_norm_rpow hp hψc).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hle y)
  have hadm : ψ ∈ Admissible p := by
    refine ⟨⟨(h.1.1.1.add h.1.1.1.conj_conj).const_mul _, hψint⟩, ?_⟩
    simp [hψ, h.1.2]
    norm_num
  have hmass := h.2 ψ hadm
  have hzero : ∫ y : ℝ, (‖φ y‖ ^ p - ‖ψ y‖ ^ p) = 0 := by
    rw [integral_sub h.1.1.2 hψint]
    have := integral_mono hψint h.1.1.2 hle
    exact le_antisymm (by unfold lpMass at hmass; linarith) (by linarith)
  have hx : ‖φ x‖ ^ p - ‖ψ x‖ ^ p = 0 := eq_zero_of_integral_eq_zero
    ((continuous_norm_rpow hp h.1.1.1.1.continuous).sub (continuous_norm_rpow hp hψc))
    (fun y ↦ sub_nonneg.2 (hle y)) (h.1.1.2.sub hψint) hzero x
  rw [sub_eq_zero, hψx, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_left_inj (norm_nonneg _) (abs_nonneg _) hp.ne'] at hx
  exact Complex.abs_re_eq_norm.1 hx.symm

/-- An extremal function satisfies `φ'(0) = 0`: it is real on `ℝ` and `x ↦ φ x` attains its
maximum `1` at `0`. -/
theorem IsExtremal.deriv_zero (hp : 0 < p) (h : IsExtremal p φ) : deriv φ 0 = 0 := by
  have hd : HasDerivAt φ (deriv φ 0) ((0 : ℝ) : ℂ) := by
    simpa using (h.1.1.1.1 0).hasDerivAt
  have hre := hd.real_of_complex
  have hmax : IsLocalMax (fun y : ℝ ↦ (φ y).re) 0 :=
    Eventually.of_forall fun y ↦ by
      have h1 := Complex.re_le_norm (φ y)
      have h2 := h.norm_le_one hp y
      simp only [Complex.ofReal_zero, h.1.2, Complex.one_re]
      linarith
  have h1 := hmax.hasDerivAt_eq_zero hre
  have h3 := hre.ofReal_comp
  have h4 : (fun y : ℝ ↦ (((φ y).re : ℝ) : ℂ)) = fun y : ℝ ↦ φ y :=
    funext fun y ↦ Complex.ext (by simp) (by simp [h.im_eq_zero hp y])
  rw [h4] at h3
  have h5 := hd.comp_ofReal.unique h3
  rw [h5, h1, Complex.ofReal_zero]

/-- Uniqueness forces the extremal function to be even. -/
theorem UniqueExtremal.even (hu : UniqueExtremal p) (h : IsExtremal p φ) (z : ℂ) :
    φ (-z) = φ z := by
  obtain ⟨ψ, _, huniq⟩ := hu
  exact congrFun ((huniq _ h.reflect).trans (huniq _ h).symm) z

/-- Uniqueness forces the extremal function to be real: `conj (φ (conj z)) = φ z`. -/
theorem UniqueExtremal.conj_conj (hu : UniqueExtremal p) (h : IsExtremal p φ) (z : ℂ) :
    (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z := by
  obtain ⟨ψ, _, huniq⟩ := hu
  exact congrFun ((huniq _ h.conj_conj).trans (huniq _ h).symm) z

/-- An extremal function has exact type `π`: no dilation `z ↦ φ (c z)` with `c > 1` lies in
`PW^p`, since it would be admissible with mass `𝓜_p / c < 𝓜_p`. -/
theorem IsExtremal.comp_mul_not_mem_PW (hp : 0 < p) (h : IsExtremal p φ) {c : ℝ}
    (hc : 1 < c) : (fun z ↦ φ (c * z)) ∉ PW p := by
  intro hmem
  have hle := h.2 _ ⟨hmem, by simpa using h.1.2⟩
  rw [lpMass_comp_mul p φ (zero_lt_one.trans hc)] at hle
  have hm := h.lpMass_pos hp
  have : c⁻¹ * lpMass p φ < lpMass p φ := by
    have hci : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    nlinarith
  linarith

/-! ### The competitors of Lemma 2.1 -/

/-- The competitor `z ↦ φ ((1 - ε) z) sinc (ε z)` of Lemma 2.1 (first step). -/
def sincCompetitor (φ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  φ (((1 - ε : ℝ) : ℂ) * z) * csinc (ε * z)

/-- The competitor `z ↦ φ ((1 - ε) z) φ (ε z)` of Lemma 2.1 (second step). -/
def selfCompetitor (φ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  φ (((1 - ε : ℝ) : ℂ) * z) * φ (ε * z)

/-- The sinc competitor is admissible for `0 < ε < 1`. -/
theorem sincCompetitor_mem_admissible (hp : 0 < p) (hφ : φ ∈ Admissible p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : sincCompetitor φ ε ∈ Admissible p := by
  refine ⟨mem_PW_comp_mul_mul hp hφ.1 (by linarith) ?_ (B := 1) fun x ↦ ?_, ?_⟩
  · have h := hasExpTypeLE_csinc.comp_mul (ε : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_one] at h
    exact h.mono (by nlinarith [Real.pi_gt_three])
  · simpa [← Complex.ofReal_mul] using norm_csinc_ofReal_le_one (ε * x)
  · simp [sincCompetitor, hφ.2, csinc, dslope_same, Complex.deriv_sin]

/-- The self competitor is admissible for `0 < ε < 1` when `φ` is extremal. -/
theorem selfCompetitor_mem_admissible (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : selfCompetitor φ ε ∈ Admissible p := by
  refine ⟨mem_PW_comp_mul_mul hp h.1.1 (by linarith) ?_ (B := 1) fun x ↦ ?_, ?_⟩
  · have h' := h.1.1.1.comp_mul (ε : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hε0.le] at h'
    convert h' using 1
    ring
  · simpa [← Complex.ofReal_mul] using h.norm_le_one hp (ε * x)
  · simp [selfCompetitor, h.1.2]

/-- Mass of the sinc competitor after the change of variables `y = (1 - ε) x`. -/
theorem lpMass_sincCompetitor (φ : ℂ → ℂ) {ε : ℝ} (hε1 : ε < 1) :
    lpMass p (sincCompetitor φ ε) =
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p := by
  have h := lpMass_comp_mul_mul p φ (fun z ↦ csinc (ε * z)) (c := 1 - ε) (by linarith)
  unfold sincCompetitor
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  congr 3
  push_cast
  congr 1
  ring

/-- Mass of the self competitor after the change of variables `y = (1 - ε) x`. -/
theorem lpMass_selfCompetitor (φ : ℂ → ℂ) {ε : ℝ} (hε1 : ε < 1) :
    lpMass p (selfCompetitor φ ε) =
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖φ ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p := by
  have h := lpMass_comp_mul_mul p φ (fun z ↦ φ (ε * z)) (c := 1 - ε) (by linarith)
  unfold selfCompetitor
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  congr 3
  push_cast
  congr 1
  ring

end PWExtremals
