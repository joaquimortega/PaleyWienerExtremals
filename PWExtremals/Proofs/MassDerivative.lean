/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.MassDerivative

/-!
# Proofs for Lemma 5.1 (the derivative of `p ↦ 𝓜_p`)

Proofs of the planned statements of `PWExtremals.MassDerivative`.

* A quantitative dyadic tail lemma (`MassDerivativeAux.lintegral_tail_le`): if `0 ≤ f` and
  `∫_{|x|>R} f^a ≤ C/(1 + R)`, then `∫_{|x|≥R} f^b ≤ K R^{-η}` for `b` in a range below `a`.
  It replaces the Hölder inequality of the source (tex lines 754–758) by the pointwise splitting
  `s^b ≤ μ^{b-a} s^a + μ^b` on dyadic shells.
* `lebesgueRangeOfTail`: `φ_p ∈ L^q` for `q > p/2` (`LebesgueRangeOfTailStatement`).
* `extremalContinuityOfInputs` (`ExtremalContinuityOfInputsStatement`): `𝓜_q → 𝓜_p` and
  `φ_q → φ_p` locally uniformly. One sequential lemma (`admissible_of_tendsto`, Fatou) gives
  both lower semicontinuity of `𝓜` (without uniqueness) and the identification of every Montel
  limit with `φ_p` (with uniqueness); `limsup 𝓜_q ≤ 𝓜_p` is dominated convergence.
* `exponentRegularity` (`ExponentRegularityStatement`): uniform dyadic tails with the fixed
  exponent `s₀ = 4p/5`, and dominated convergence on `|x| < R` with a constant majorant.
* `massDerivative`: Lemma 5.1 (`MassDerivativeStatement`) from `MontelInput`,
  `UpperGrowthStatement`, `TailEstimateUniformStatement` and `UniqueExtremal p` for all `p > 0`;
  `massDerivative_of_bernstein` with the tail bound from `BernsteinInput`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace MassDerivativeAux

/-- The pointwise splitting `s^b ≤ μ^{b-a} s^a + μ^b` for `s ≥ 0`, `μ > 0`, `0 ≤ b ≤ a`
(case split on `s ≥ μ`); it replaces Hölder's inequality on each dyadic shell. -/
theorem rpow_le_split {s m a b : ℝ} (hs : 0 ≤ s) (hm : 0 < m) (hb : 0 ≤ b) (hba : b ≤ a) :
    s ^ b ≤ m ^ (b - a) * s ^ a + m ^ b := by
  rcases le_or_gt m s with h | h
  · have hs' : 0 < s := hm.trans_le h
    have e : s ^ b = s ^ (b - a) * s ^ a := by rw [← Real.rpow_add hs']; ring_nf
    have h2 : s ^ (b - a) ≤ m ^ (b - a) := Real.rpow_le_rpow_of_nonpos hm h (by linarith)
    have h3 : 0 ≤ m ^ b := (Real.rpow_pos_of_pos hm b).le
    rw [e]
    nlinarith [Real.rpow_nonneg hs a]
  · have : s ^ b ≤ m ^ b := Real.rpow_le_rpow hs h.le hb
    have : 0 ≤ m ^ (b - a) * s ^ a := mul_nonneg (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hs _)
    linarith

/-- The dyadic shell `{2^k R ≤ |x| < 2^{k+1} R}`. -/
def shell (R : ℝ) (k : ℕ) : Set ℝ := {x | 2 ^ k * R ≤ |x| ∧ |x| < 2 ^ (k + 1) * R}

/-- Dyadic shells are measurable. -/
theorem measurableSet_shell (R : ℝ) (k : ℕ) : MeasurableSet (shell R k) := by
  unfold shell
  exact (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

/-- For `R > 0` the shells cover `{|x| ≥ R}`. -/
theorem subset_iUnion_shell {R : ℝ} (hR : 0 < R) : {x : ℝ | R ≤ |x|} ⊆ ⋃ k, shell R k := by
  intro x hx
  have h1 : 1 ≤ |x| / R := by rw [le_div_iff₀ hR]; simpa using hx
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 one_lt_two
  refine mem_iUnion.2 ⟨n, ?_, ?_⟩
  · rwa [le_div_iff₀ hR] at hn1
  · rwa [div_lt_iff₀ hR] at hn2

/-- The shell `k` has measure at most `4 · 2^k R`. -/
theorem volume_shell_le (R : ℝ) (k : ℕ) :
    volume (shell R k) ≤ ENNReal.ofReal (4 * (2 ^ k * R)) := by
  have hsub : shell R k ⊆ Ioo (-(2 ^ (k + 1) * R)) (2 ^ (k + 1) * R) := by
    intro x hx
    exact abs_lt.1 hx.2
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Ioo]
  apply le_of_eq
  congr 1
  ring

/-- The shell `k` lies in the tail `{|x| > 2^k R / 2}`. -/
theorem shell_subset {R : ℝ} (hR : 0 < R) (k : ℕ) :
    shell R k ⊆ {x : ℝ | 2 ^ k * R / 2 < |x|} := by
  intro x hx
  have : 0 < 2 ^ k * R := by positivity
  change 2 ^ k * R / 2 < |x|
  linarith [hx.1]

/-- The bound on one dyadic shell: with `μ = (2^k R)^{-c}`, the splitting and the tail
hypothesis give `∫_{shell k} f^b ≤ (2C + 4) 2^{-ηk} R^{-η}`. -/
theorem lintegral_shell_le {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {a b c η C : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hc1 : c * (a - b) ≤ 1 - η)
    (hc2 : 1 + η ≤ c * b) (hC : 0 ≤ C)
    (htail : ∀ R, 0 ≤ R →
      ∫⁻ x in {x | R < |x|}, ENNReal.ofReal (f x ^ a) ≤ ENNReal.ofReal (C / (1 + R)))
    {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    ∫⁻ x in shell R k, ENNReal.ofReal (f x ^ b) ≤
      ENNReal.ofReal ((2 * C + 4) * ((2 : ℝ) ^ (-η)) ^ k * R ^ (-η)) := by
  have hR0 : 0 < R := by linarith
  set T : ℝ := 2 ^ k * R with hT
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    nlinarith
  have hT0 : 0 < T := by linarith
  set m : ℝ := T ^ (-c) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos hT0 _
  -- pointwise split
  have hpt : ∀ x, ENNReal.ofReal (f x ^ b) ≤
      ENNReal.ofReal (m ^ (b - a)) * ENNReal.ofReal (f x ^ a) + ENNReal.ofReal (m ^ b) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hm0.le _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hm0.le _) (Real.rpow_nonneg (h0 x) _))
        (Real.rpow_nonneg hm0.le _)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_split (h0 x) hm0 hb hba)
  have hmeas : Measurable fun x ↦ ENNReal.ofReal (m ^ (b - a)) * ENNReal.ofReal (f x ^ a) :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hf.pow_const a))
  have h1 : ∫⁻ x in shell R k, ENNReal.ofReal (f x ^ b) ≤
      ENNReal.ofReal (m ^ (b - a)) * ENNReal.ofReal (C / (1 + T / 2)) +
        ENNReal.ofReal (m ^ b) * ENNReal.ofReal (4 * T) := by
    calc ∫⁻ x in shell R k, ENNReal.ofReal (f x ^ b)
        ≤ ∫⁻ x in shell R k, (ENNReal.ofReal (m ^ (b - a)) * ENNReal.ofReal (f x ^ a) +
            ENNReal.ofReal (m ^ b)) := lintegral_mono fun x ↦ hpt x
      _ = ENNReal.ofReal (m ^ (b - a)) * (∫⁻ x in shell R k, ENNReal.ofReal (f x ^ a)) +
            ENNReal.ofReal (m ^ b) * volume (shell R k) := by
          rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const]
      _ ≤ _ := by
          gcongr
          · exact (lintegral_mono_set (shell_subset hR0 k)).trans (htail _ (by positivity))
          · exact volume_shell_le R k
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hm0.le _), ← ENNReal.ofReal_mul
    (Real.rpow_nonneg hm0.le _), ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hm0.le _)
      (div_nonneg hC (by positivity))) (mul_nonneg (Real.rpow_nonneg hm0.le _) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  -- real inequality
  have e1 : m ^ (b - a) = T ^ (c * (a - b)) := by
    rw [hm, ← Real.rpow_mul hT0.le]; ring_nf
  have e2 : m ^ b = T ^ (-(c * b)) := by
    rw [hm, ← Real.rpow_mul hT0.le]; ring_nf
  have eT : T ^ (-η) = ((2 : ℝ) ^ (-η)) ^ k * R ^ (-η) := by
    have e3 : ((2 : ℝ) ^ k) ^ (-η) = ((2 : ℝ) ^ (-η)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 ^ (-η)),
        ← Real.rpow_mul zero_le_two, mul_comm]
    rw [hT, Real.mul_rpow (by positivity) hR0.le, e3]
  have b1 : C / (1 + T / 2) ≤ 2 * C * T ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hT0]
    nlinarith
  have b2 : T ^ (c * (a - b)) * T ^ (-1 : ℝ) ≤ T ^ (-η) := by
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have b3 : T ^ (-(c * b)) * (4 * T) ≤ 4 * T ^ (-η) := by
    have : T ^ (-(c * b)) * T = T ^ (-(c * b) + 1) := by
      rw [Real.rpow_add hT0, Real.rpow_one]
    have h' : T ^ (-(c * b) + 1) ≤ T ^ (-η) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    nlinarith
  rw [e1, e2, mul_assoc, ← eT]
  calc T ^ (c * (a - b)) * (C / (1 + T / 2)) + T ^ (-(c * b)) * (4 * T)
      ≤ T ^ (c * (a - b)) * (2 * C * T ^ (-1 : ℝ)) + 4 * T ^ (-η) := by gcongr
    _ = 2 * C * (T ^ (c * (a - b)) * T ^ (-1 : ℝ)) + 4 * T ^ (-η) := by ring
    _ ≤ 2 * C * T ^ (-η) + 4 * T ^ (-η) := by gcongr
    _ = (2 * C + 4) * T ^ (-η) := by ring

/-- The quantitative dyadic tail lemma: if `0 ≤ f` and `∫_{|x|>R} f^a ≤ C/(1 + R)` for all
`R ≥ 0`, and `0 ≤ b ≤ a`, `c (a - b) ≤ 1 - η`, `1 + η ≤ c b` with `η > 0`, then
`∫_{|x| ≥ R} f^b ≤ (2C + 4)/(1 - 2^{-η}) R^{-η}` for `R ≥ 1`. -/
theorem lintegral_tail_le {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {a b c η C : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hc1 : c * (a - b) ≤ 1 - η)
    (hc2 : 1 + η ≤ c * b) (hη : 0 < η) (hC : 0 ≤ C)
    (htail : ∀ R, 0 ≤ R →
      ∫⁻ x in {x | R < |x|}, ENNReal.ofReal (f x ^ a) ≤ ENNReal.ofReal (C / (1 + R)))
    {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ x in {x | R ≤ |x|}, ENNReal.ofReal (f x ^ b) ≤
      ENNReal.ofReal ((2 * C + 4) / (1 - 2 ^ (-η)) * R ^ (-η)) := by
  have hR0 : 0 < R := by linarith
  set θ : ℝ := 2 ^ (-η)
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg zero_le_two _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hK : 0 ≤ 2 * C + 4 := by linarith
  have hsum : Summable fun k : ℕ ↦ (2 * C + 4) * θ ^ k * R ^ (-η) :=
    ((summable_geometric_of_lt_one hθ0 hθ1).mul_left (2 * C + 4)).mul_right _
  calc ∫⁻ x in {x | R ≤ |x|}, ENNReal.ofReal (f x ^ b)
      ≤ ∫⁻ x in ⋃ k, shell R k, ENNReal.ofReal (f x ^ b) :=
        lintegral_mono_set (subset_iUnion_shell hR0)
    _ ≤ ∑' k, ∫⁻ x in shell R k, ENNReal.ofReal (f x ^ b) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * C + 4) * θ ^ k * R ^ (-η)) :=
        tsum_le_tsum fun k ↦ lintegral_shell_le hf h0 hb hba hc1 hc2 hC htail hR k
    _ = ENNReal.ofReal (∑' k : ℕ, (2 * C + 4) * θ ^ k * R ^ (-η)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (mul_nonneg hK (pow_nonneg hθ0 k))
          (Real.rpow_nonneg hR0.le _)) hsum).symm
    _ = _ := by
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hθ0 hθ1, div_eq_mul_inv]

/-- A tail bound in the Bochner form of `TailBound` gives the `lintegral` form. -/
theorem lintegral_tail_of_integral {f : ℝ → ℝ} {a C : ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hint : Integrable (fun x ↦ f x ^ a))
    (h : ∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, f x ^ a ≤ C / (1 + R)) (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ x in {x | R < |x|}, ENNReal.ofReal (f x ^ a) ≤ ENNReal.ofReal (max C 0 / (1 + R)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (h0 x) a)]
  exact ENNReal.ofReal_le_ofReal ((h R hR).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)))

/-- The part `|x| < R` of the `L^b` mass of a function with values in `[0, 1]` is at most
`2R`. -/
theorem lintegral_lt_le {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {b : ℝ}
    (hb : 0 ≤ b) (R : ℝ) :
    ∫⁻ x in {x | R ≤ |x|}ᶜ, ENNReal.ofReal (f x ^ b) ≤ ENNReal.ofReal (2 * R) := by
  have hsub : {x : ℝ | R ≤ |x|}ᶜ ⊆ Ioo (-R) R := fun x hx ↦ abs_lt.1 (not_le.1 hx)
  calc ∫⁻ x in {x | R ≤ |x|}ᶜ, ENNReal.ofReal (f x ^ b)
      ≤ ∫⁻ _ in {x | R ≤ |x|}ᶜ, 1 :=
        lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (Real.rpow_le_one (h0 x) (h1 x) hb)
    _ = volume {x : ℝ | R ≤ |x|}ᶜ := by rw [setLIntegral_const, one_mul]
    _ ≤ volume (Ioo (-R) R) := measure_mono hsub
    _ = ENNReal.ofReal (2 * R) := by rw [Real.volume_Ioo]; ring_nf

/-- Integrability of `f^b` from the tail bound for `f^a` (same hypotheses as
`lintegral_tail_le`, and `f ≤ 1`). -/
theorem integrable_rpow_of_tail {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) {a b c η C : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hc1 : c * (a - b) ≤ 1 - η) (hc2 : 1 + η ≤ c * b) (hη : 0 < η) (hC : 0 ≤ C)
    (htail : ∀ R, 0 ≤ R →
      ∫⁻ x in {x | R < |x|}, ENNReal.ofReal (f x ^ a) ≤ ENNReal.ofReal (C / (1 + R))) :
    Integrable (fun x ↦ f x ^ b) := by
  refine ⟨(hf.pow_const b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ Real.rpow_nonneg (h0 x) b)]
  have hs : MeasurableSet {x : ℝ | 1 ≤ |x|} := measurableSet_le measurable_const measurable_norm
  rw [← lintegral_add_compl _ hs]
  exact ENNReal.add_lt_top.2
    ⟨(lintegral_tail_le hf h0 hb hba hc1 hc2 hη hC htail le_rfl).trans_lt ENNReal.ofReal_lt_top,
      (lintegral_lt_le h0 h1 hb 1).trans_lt ENNReal.ofReal_lt_top⟩

end MassDerivativeAux

open MassDerivativeAux

/-- "`φ_p ∈ L^q` for `q > p/2`" (proof of Lemma 5.1, tex lines 754–758), from Lemma 2.1 and
`|φ_p| ≤ 1`: for `q ≥ p` by `integrable_rpow_of_le`, for `p/2 < q < p` by the dyadic tail
lemma with `c = 2/p` and `η = 2q/p - 1`. -/
theorem lebesgueRangeOfTail : LebesgueRangeOfTailStatement := by
  intro p φ hp hφ hT q hq
  rcases le_or_gt p q with hpq | hqp
  · exact MassDerivative.integrable_rpow_of_le hp hpq hφ.1.1 (hφ.norm_le_one hp)
  obtain ⟨C, hC⟩ := hT
  have hf : Measurable fun x : ℝ ↦ ‖φ (x : ℂ)‖ :=
    (hφ.1.1.1.1.continuous.comp continuous_ofReal).norm.measurable
  have hq0 : 0 ≤ q := by linarith
  refine integrable_rpow_of_tail (a := p) (c := 2 / p) (η := 2 * q / p - 1) hf
    (fun x ↦ norm_nonneg _) (hφ.norm_le_one hp) hq0 hqp.le ?_ ?_ ?_ (le_max_right C 0)
    (lintegral_tail_of_integral (fun x ↦ norm_nonneg _) hφ.1.1.2 hC)
  · rw [le_sub_iff_add_le]; field_simp; ring_nf; rfl
  · field_simp; ring_nf; rfl
  · rw [sub_pos, lt_div_iff₀ hp]; linarith

/-! ### Continuity of `q ↦ (𝓜_q, φ_q)` -/

namespace MassDerivativeAux

/-- Pointwise convergence from local uniform convergence. -/
theorem tendsto_of_tendstoLocallyUniformly {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} (h : TendstoLocallyUniformly F f l) (z : ℂ) :
    Tendsto (fun n ↦ F n z) l (𝓝 (f z)) :=
  ((tendstoLocallyUniformly_iff_forall_isCompact.1 h) {z} isCompact_singleton).tendsto_at
    (mem_singleton z)

/-- An entire function with `|g(z)| ≤ e^{π |Im z|}` has exponential type at most `π`. -/
theorem hasExpTypeLE_of_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∀ z, ‖g z‖ ≤ Real.exp (Real.pi * |z.im|)) : HasExpTypeLE g Real.pi := by
  refine ⟨hg, fun ε hε ↦ ⟨1, fun z ↦ ?_⟩⟩
  rw [one_mul]
  refine (hb z).trans (Real.exp_le_exp.2 ?_)
  have h1 := Complex.abs_im_le_norm z
  nlinarith [Real.pi_pos, norm_nonneg z]

/-- The Montel step: from any sequence of positive exponents, the extremal functions have a
subsequence converging locally uniformly to an entire `g` with `|g(z)| ≤ e^{π |Im z|}`. -/
theorem exists_subseq_tendstoLocallyUniformly (hM : MontelInput) (hUG : UpperGrowthStatement)
    {φ : ℝ → ℂ → ℂ} (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q)) {u : ℕ → ℝ}
    (hu : ∀ k, 0 < u k) :
    ∃ (ψ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ψ ∧
      TendstoLocallyUniformly (fun k ↦ φ (u (ψ k))) g atTop ∧ Differentiable ℂ g ∧
      ∀ z, ‖g z‖ ≤ Real.exp (Real.pi * |z.im|) := by
  have hB : Continuous fun z : ℂ ↦ Real.exp (Real.pi * |z.im|) := by fun_prop
  obtain ⟨ψ, g, hψ, hlim⟩ := hM (fun k ↦ φ (u k)) _ hB
    (fun k ↦ (hext (u k) (hu k)).1.1.1.1)
    (fun k z ↦ hUG _ (hext (u k) (hu k)).1.1.1 ((hext (u k) (hu k)).norm_le_one (hu k)) z)
  refine ⟨ψ, g, hψ, hlim, ?_, fun z ↦ ?_⟩
  · rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.2 hlim).differentiableOn
      (Eventually.of_forall fun k ↦ (hext _ (hu _)).1.1.1.1.differentiableOn) isOpen_univ
  · refine le_of_tendsto' (tendsto_of_tendstoLocallyUniformly hlim z).norm fun k ↦ ?_
    exact hUG _ (hext _ (hu _)).1.1.1 ((hext _ (hu _)).norm_le_one (hu _)) z

/-- The Fatou step: if `q_k → p > 0`, `φ_{q_k} → g` pointwise on `ℝ` with `g` entire,
`|g(z)| ≤ e^{π |Im z|}`, `g(0) = 1`, and `𝓜_{q_k} ≤ c` eventually, then `g` is admissible for
`p` and `∫ |g|^p ≤ c`. -/
theorem admissible_of_tendsto {φ : ℝ → ℂ → ℂ} (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q))
    {p : ℝ} (hp : 0 < p) {u : ℕ → ℝ} (hu : ∀ k, 0 < u k) (hup : Tendsto u atTop (𝓝 p))
    {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hgb : ∀ z, ‖g z‖ ≤ Real.exp (Real.pi * |z.im|))
    (hlim : ∀ z, Tendsto (fun k ↦ φ (u k) z) atTop (𝓝 (g z))) {c : ℝ}
    (hc : ∀ᶠ k in atTop, extremalValue (u k) ≤ c) :
    g ∈ Admissible p ∧ lpMass p g ≤ c := by
  have hg0 : g 0 = 1 := by
    refine tendsto_nhds_unique (hlim 0) ?_
    simp only [fun k ↦ (hext (u k) (hu k)).1.2]
    exact tendsto_const_nhds
  have hcont : Continuous fun x : ℝ ↦ ‖g (x : ℂ)‖ ^ p :=
    (hg.continuous.comp continuous_ofReal).norm.rpow_const fun _ ↦ Or.inr hp.le
  -- Fatou
  set F : ℕ → ℝ → ENNReal := fun k x ↦ ENNReal.ofReal (‖φ (u k) (x : ℂ)‖ ^ u k)
  have hFm : ∀ k, Measurable (F k) := fun k ↦ ENNReal.measurable_ofReal.comp
    (((hext (u k) (hu k)).1.1.1.1.continuous.comp continuous_ofReal).norm.rpow_const
      fun _ ↦ Or.inr (hu k).le).measurable
  have hFlim : ∀ x : ℝ, liminf (fun k ↦ F k x) atTop = ENNReal.ofReal (‖g (x : ℂ)‖ ^ p) := by
    intro x
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
    exact ((hlim x).norm).rpow hup (Or.inr hp)
  have hFint : ∀ k, ∫⁻ x, F k x = ENNReal.ofReal (extremalValue (u k)) := by
    intro k
    rw [← (hext (u k) (hu k)).lpMass_eq, lpMass, ofReal_integral_eq_lintegral_ofReal
      (hext (u k) (hu k)).1.1.2 (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  have hfatou := lintegral_liminf_le (μ := volume) (u := atTop) hFm
  simp only [hFlim, hFint] at hfatou
  have hc0 : 0 ≤ c := by
    obtain ⟨k, hk⟩ := hc.exists
    have h0 : 0 ≤ extremalValue (u k) := (hext (u k) (hu k)).lpMass_eq ▸ lpMass_nonneg _ _
    exact h0.trans hk
  have hle : ∫⁻ x : ℝ, ENNReal.ofReal (‖g (x : ℂ)‖ ^ p) ≤ ENNReal.ofReal c := by
    refine hfatou.trans (liminf_le_of_frequently_le' ?_)
    exact (hc.mono fun k hk ↦ ENNReal.ofReal_le_ofReal hk).frequently
  have hint : Integrable fun x : ℝ ↦ ‖g (x : ℂ)‖ ^ p := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨⟨hasExpTypeLE_of_bound hg hgb, hint⟩, hg0⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hc0, lpMass, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact hle

/-- `limsup_{q → p} 𝓜_q ≤ 𝓜_p`: `𝓜_q ≤ ∫ |φ_p|^q → ∫ |φ_p|^p` by dominated convergence with
majorant `|φ_p|^{3p/4}` (integrable by `lebesgueRangeOfTail`). -/
theorem eventually_extremalValue_lt {φ : ℝ → ℂ → ℂ}
    (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q)) {p : ℝ} (hp : 0 < p)
    (hT : TailBound p (φ p)) {b : ℝ} (hb : extremalValue p < b) :
    ∀ᶠ q in 𝓝 p, extremalValue q < b := by
  have hφ := hext p hp
  have hL := lebesgueRangeOfTail p (φ p) hp hφ hT
  have hp₀ : p / 2 < 3 * p / 4 := by linarith
  have hev : ∀ᶠ q in 𝓝 p, 3 * p / 4 < q := lt_mem_nhds (by linarith)
  have hconv : Tendsto (fun q ↦ lpMass q (φ p)) (𝓝 p) (𝓝 (lpMass p (φ p))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖φ p x‖ ^ (3 * p / 4))
      ?_ ?_ (hL _ hp₀) ?_
    · refine Eventually.of_forall fun q ↦ ?_
      exact ((hφ.1.1.1.1.continuous.comp continuous_ofReal).norm.measurable.pow_const
        q).aestronglyMeasurable
    · filter_upwards [hev] with q hq
      refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hφ.norm_le_one hp x)
        (by linarith) hq.le
    · exact Eventually.of_forall fun x ↦ Real.continuousAt_const_rpow' hp.ne' |>.tendsto
  rw [hφ.lpMass_eq] at hconv
  filter_upwards [hconv.eventually (gt_mem_nhds hb), hev] with q hq hq'
  have hq0 : 0 < q := by linarith
  have hadm : φ p ∈ Admissible q := ⟨⟨hφ.1.1.1, hL q (by linarith)⟩, hφ.1.2⟩
  calc extremalValue q = lpMass q (φ q) := ((hext q hq0).lpMass_eq).symm
    _ ≤ lpMass q (φ p) := (hext q hq0).2 _ hadm
    _ < b := hq

end MassDerivativeAux

/-- The continuity step of Lemma 5.1 (tex lines 759–761): `𝓜_q → 𝓜_p` and `φ_q → φ_p` locally
uniformly as `q → p`, from Montel's theorem, the Phragmén–Lindelöf bound, Fatou's lemma, the
tail bound for `φ_p` (for `limsup 𝓜_q ≤ 𝓜_p`) and uniqueness. -/
theorem extremalContinuityOfInputs : ExtremalContinuityOfInputsStatement := by
  intro hM hUG φ hext p hp hU hT
  have hφ := hext p hp
  have hpos : ∀ᶠ q in 𝓝 p, 0 < q := lt_mem_nhds hp
  -- lower semicontinuity of `𝓜` at `p`
  have hlow : ∀ a < extremalValue p, ∀ᶠ q in 𝓝 p, a < extremalValue q := by
    intro a ha
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨u, hup, hu⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hpos)
    obtain ⟨ψ, g, hψ, hlim, hg, hgb⟩ :=
      exists_subseq_tendstoLocallyUniformly hM hUG hext fun k ↦ (hu k).2
    have hup' := hup.comp hψ.tendsto_atTop
    obtain ⟨hadm, hle⟩ := admissible_of_tendsto hext hp (fun k ↦ (hu (ψ k)).2) hup' hg hgb
      (tendsto_of_tendstoLocallyUniformly hlim)
      (Eventually.of_forall fun k ↦ (not_lt.1 (hu (ψ k)).1))
    have := hφ.2 g hadm
    rw [hφ.lpMass_eq] at this
    linarith
  refine ⟨tendsto_order.2 ⟨hlow, fun b hb ↦
    MassDerivativeAux.eventually_extremalValue_lt hext hp hT hb⟩, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨u, hup, hu⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hpos)
  obtain ⟨ψ, g, hψ, hlim, hg, hgb⟩ :=
    exists_subseq_tendstoLocallyUniformly hM hUG hext fun k ↦ (hu k).2
  have hup' := hup.comp hψ.tendsto_atTop
  -- the limit is admissible with mass `≤ 𝓜_p`, hence extremal, hence `φ_p`
  have hδ : ∀ δ > 0, g ∈ Admissible p ∧ lpMass p g ≤ extremalValue p + δ := fun δ hδ ↦
    admissible_of_tendsto hext hp (fun k ↦ (hu (ψ k)).2) hup' hg hgb
      (tendsto_of_tendstoLocallyUniformly hlim)
      ((hup'.eventually (MassDerivativeAux.eventually_extremalValue_lt hext hp hT
        (lt_add_of_pos_right _ hδ))).mono fun _ h ↦ h.le)
  have hadm := (hδ 1 one_pos).1
  have hle : lpMass p g ≤ extremalValue p :=
    le_of_forall_pos_lt_add fun δ hδ' ↦ (hδ (δ / 2) (by positivity)).2.trans_lt (by linarith)
  have hgext : IsExtremal p g := ⟨hadm, fun f hf ↦ hle.trans (hφ.lpMass_eq ▸ hφ.2 f hf)⟩
  have hgφ : g = φ p := hU.unique hgext hφ
  subst hgφ
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) K ‹_›) ε hε).exists
  obtain ⟨x, hx, hxε⟩ := not_forall₂.1 (hu (ψ k)).1
  exact hxε (hk x hx)

/-! ### Continuity in the exponent -/

namespace MassDerivativeAux

/-- `s^r |log s| ≤ s^{s₀}/(r - s₀)` on `[0, 1]` for `0 < s₀ < r`. -/
theorem abs_rpow_mul_log_le {s r s₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs₀ : 0 < s₀)
    (hr : s₀ < r) : |s ^ r * Real.log s| ≤ s ^ s₀ / (r - s₀) := by
  rcases hs0.eq_or_lt with rfl | hs
  · rw [Real.zero_rpow (by linarith : r ≠ 0), zero_mul, abs_zero]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) (by linarith)
  have e : s ^ r * Real.log s = s ^ s₀ * (Real.log s * s ^ (r - s₀)) := by
    rw [Real.rpow_sub hs]
    field_simp
  rw [e, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.le _), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (Real.abs_log_mul_self_rpow_lt s (r - s₀) hs hs1 (by linarith)).le (Real.rpow_nonneg hs.le _)

/-- `s^r ≤ s^{s₀}` on `[0, 1]` for `0 ≤ s₀ ≤ r`. -/
theorem rpow_le_rpow_of_le_one {s r s₀ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs₀ : 0 ≤ s₀)
    (hr : s₀ ≤ r) : s ^ r ≤ s ^ s₀ :=
  Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 hs₀ hr

/-- The integrand of the log-moments is measurable. -/
theorem measurable_rpow_mul_log {f : ℂ → ℂ} (hf : Continuous f) (r : ℝ) :
    Measurable fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ r * Real.log ‖f (x : ℂ)‖ := by
  have h : Measurable fun x : ℝ ↦ ‖f (x : ℂ)‖ := (hf.comp continuous_ofReal).norm.measurable
  exact (h.pow_const r).mul (Real.measurable_log.comp h)

/-- Pointwise continuity of `(s, r) ↦ s^r log s` at `(s*, p)`, `p > 0`, along a filter on which
`r` stays above `s₀ + δ`, `s₀ > 0`. -/
theorem tendsto_rpow_mul_log {ι : Type*} {l : Filter ι} {S R : ι → ℝ} {s p s₀ δ : ℝ}
    (hp : 0 < p) (hs₀ : 0 < s₀) (hδ : 0 < δ) (hS : Tendsto S l (𝓝 s)) (hR : Tendsto R l (𝓝 p))
    (hS0 : ∀ i, 0 ≤ S i) (hS1 : ∀ᶠ i in l, S i ≤ 1) (hRδ : ∀ᶠ i in l, s₀ + δ ≤ R i) :
    Tendsto (fun i ↦ S i ^ R i * Real.log (S i)) l (𝓝 (s ^ p * Real.log s)) := by
  by_cases hs : s = 0
  · subst hs
    rw [Real.zero_rpow hp.ne', zero_mul]
    have hlim : Tendsto (fun i ↦ S i ^ s₀ / δ) l (𝓝 0) := by
      simpa [Real.zero_rpow hs₀.ne'] using (hS.rpow_const (Or.inr hs₀.le)).div_const δ
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hRδ, hS1] with i hi hi1
    rw [Real.norm_eq_abs]
    refine (abs_rpow_mul_log_le (hS0 i) hi1 hs₀ (by linarith)).trans ?_
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (hS0 i) _) hδ (by linarith)
  · exact (hS.rpow hR (Or.inl hs)).mul (hS.log hs)

end MassDerivativeAux

/-- Continuity in the exponent of the log-moments (the corrected (5.3), and the joint
continuity needed for `C¹`): with `s₀ = 4p/5`, the uniform tail bound and the dyadic tail lemma
bound `∫_{|x| ≥ R} |φ_q|^{s₀}` by `K R^{-2/5}` uniformly for `(q, r)` near `(p, p)`; since
`|φ_q|^r |log |φ_q|| ≤ (10/p) |φ_q|^{s₀}`, the tails are uniformly small, and on `|x| < R`
dominated convergence (constant majorant, pointwise convergence `φ_q → φ_p`) applies. -/
theorem exponentRegularity : ExponentRegularityStatement := by
  intro φ hext hle1 hTU p hp hcont
  set a₀ : ℝ := 9 * p / 10 with ha₀
  set b₀ : ℝ := 11 * p / 10 with hb₀
  set s₀ : ℝ := 4 * p / 5 with hs₀
  set M : ℝ := extremalValue p + 1
  have hs₀0 : 0 < s₀ := by positivity
  obtain ⟨C, hC⟩ := hTU a₀ b₀ M (by positivity)
  set C' : ℝ := max C 0
  set K : ℝ := (2 * C' + 4) / (1 - 2 ^ (-(2 / 5 : ℝ)))
  have hθ1 : (2 : ℝ) ^ (-(2 / 5 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have hK0 : 0 ≤ K := div_nonneg (by linarith [le_max_right C 0]) (by linarith)
  -- the neighbourhood of `(p, p)`
  have h1 : Tendsto Prod.fst (𝓝 (p, p)) (𝓝 p) := continuous_fst.tendsto _
  have h2 : Tendsto Prod.snd (𝓝 (p, p)) (𝓝 p) := continuous_snd.tendsto _
  have hN : ∀ᶠ qr : ℝ × ℝ in 𝓝 (p, p),
      qr.1 ∈ Ioo a₀ b₀ ∧ qr.2 ∈ Ioo a₀ b₀ ∧ extremalValue qr.1 < M := by
    have hI : Ioo a₀ b₀ ∈ 𝓝 p := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h1.eventually hI, h2.eventually hI,
      h1.eventually (hcont.1.eventually (gt_mem_nhds (lt_add_one _)))] with qr hq hr hm
    exact ⟨hq, hr, hm⟩
  have hpN : p ∈ Ioo a₀ b₀ := ⟨by linarith, by linarith⟩
  -- uniform tails for `q ∈ (a₀, b₀)` with `𝓜_q < M`
  have key : ∀ q ∈ Ioo a₀ b₀, extremalValue q < M →
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ s₀) ∧ ∀ R : ℝ, 1 ≤ R →
        ∫⁻ x in {x | R ≤ |x|}, ENNReal.ofReal (‖φ q x‖ ^ s₀) ≤
          ENNReal.ofReal (K * R ^ (-(2 / 5 : ℝ))) := by
    intro q hq hqM
    have hq0 : 0 < q := by linarith [hq.1]
    have hφq := hext q hq0
    have hf : Measurable fun x : ℝ ↦ ‖φ q (x : ℂ)‖ :=
      (hφq.1.1.1.1.continuous.comp continuous_ofReal).norm.measurable
    have htail := lintegral_tail_of_integral (fun x ↦ norm_nonneg _) hφq.1.1.2
      (hC q ⟨hq.1.le, hq.2.le⟩ _ hφq hqM.le)
    have hc1 : 2 / p * (q - s₀) ≤ 1 - 2 / 5 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith [hq.2]
    have hc2 : 1 + 2 / 5 ≤ 2 / p * s₀ := by
      rw [hs₀, div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
    have hsq : s₀ ≤ q := by linarith [hq.1]
    refine ⟨integrable_rpow_of_tail hf (fun x ↦ norm_nonneg _) (hle1 q hq0) hs₀0.le hsq hc1 hc2
      (by norm_num) (le_max_right C 0) htail, fun R hR ↦ ?_⟩
    exact lintegral_tail_le hf (fun x ↦ norm_nonneg _) hs₀0.le hsq hc1 hc2 (by norm_num)
      (le_max_right C 0) htail hR
  -- pointwise bounds on `(a₀, b₀)`
  have hbound : ∀ q r : ℝ, 0 < q → r ∈ Ioo a₀ b₀ → ∀ x : ℝ,
      ‖‖φ q x‖ ^ r * Real.log ‖φ q x‖‖ ≤ 10 / p * ‖φ q x‖ ^ s₀ := by
    intro q r hq hr x
    rw [Real.norm_eq_abs]
    refine (abs_rpow_mul_log_le (norm_nonneg _) (hle1 q hq x) hs₀0 (by linarith [hr.1])).trans ?_
    rw [div_eq_mul_one_div, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [div_le_div_iff₀ (by linarith [hr.1]) hp]
    linarith [hr.1]
  have hmeas : ∀ q r : ℝ, 0 < q →
      Measurable fun x : ℝ ↦ ‖φ q (x : ℂ)‖ ^ r * Real.log ‖φ q (x : ℂ)‖ :=
    fun q r hq ↦ measurable_rpow_mul_log (hext q hq).1.1.1.1.continuous r
  have hintF : ∀ q r : ℝ, q ∈ Ioo a₀ b₀ → r ∈ Ioo a₀ b₀ → extremalValue q < M →
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ r * Real.log ‖φ q x‖) := by
    intro q r hq hr hqM
    have hq0 : 0 < q := by linarith [hq.1]
    exact ((key q hq hqM).1.const_mul (10 / p)).mono' (hmeas q r hq0).aestronglyMeasurable
      (Eventually.of_forall (hbound q r hq0 hr))
  refine ⟨?_, ?_⟩
  · filter_upwards [hN] with qr ⟨hq, hr, hqM⟩
    have hq0 : 0 < qr.1 := by linarith [hq.1]
    refine ⟨(key qr.1 hq hqM).1.mono' ?_ (Eventually.of_forall fun x ↦ ?_), hintF _ _ hq hr hqM⟩
    · exact ((hext qr.1 hq0).1.1.1.1.continuous.comp
        continuous_ofReal).norm.measurable.pow_const _ |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact rpow_le_rpow_of_le_one (norm_nonneg _) (hle1 _ hq0 x) hs₀0.le (by linarith [hr.1])
  -- the convergence
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `R` with `(10/p) K R^{-2/5} < ε/3`
  obtain ⟨R, hR1, hRε⟩ : ∃ R : ℝ, 1 ≤ R ∧ 10 / p * (K * R ^ (-(2 / 5 : ℝ))) < ε / 3 := by
    have ht : Tendsto (fun R : ℝ ↦ 10 / p * (K * R ^ (-(2 / 5 : ℝ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul K).const_mul
        (10 / p)
    obtain ⟨R, hR⟩ := ((ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨R, hR.2, hR.1⟩
  set S : Set ℝ := {x | R ≤ |x|}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  -- uniform smallness of the tails
  have htailF : ∀ q r : ℝ, q ∈ Ioo a₀ b₀ → r ∈ Ioo a₀ b₀ → extremalValue q < M →
      ‖∫ x in S, ‖φ q x‖ ^ r * Real.log ‖φ q x‖‖ < ε / 3 := by
    intro q r hq hr hqM
    have hq0 : 0 < q := by linarith [hq.1]
    obtain ⟨hi, hl⟩ := key q hq hqM
    refine (norm_integral_le_integral_norm _).trans_lt (lt_of_le_of_lt ?_ hRε)
    calc ∫ x in S, ‖‖φ q x‖ ^ r * Real.log ‖φ q x‖‖
        ≤ ∫ x in S, 10 / p * ‖φ q x‖ ^ s₀ :=
          setIntegral_mono (hintF q r hq hr hqM).norm.integrableOn
            ((hi.const_mul _).integrableOn) (hbound q r hq0 hr)
      _ = 10 / p * ∫ x in S, ‖φ q x‖ ^ s₀ := integral_const_mul _ _
      _ ≤ 10 / p * (K * R ^ (-(2 / 5 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hi.aestronglyMeasurable.restrict]
          exact ENNReal.toReal_le_of_le_ofReal
            (mul_nonneg hK0 (Real.rpow_nonneg (by linarith) _)) (hl R hR1)
  -- convergence on `|x| < R` by dominated convergence
  have hfin : volume Sᶜ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_Ioo_lt_top (a := -R) (b := R)).ne (measure_mono ?_)
    exact fun x hx ↦ abs_lt.1 (not_le.1 hx)
  have hconv : Tendsto (fun qr : ℝ × ℝ ↦ ∫ x in Sᶜ, ‖φ qr.1 x‖ ^ qr.2 * Real.log ‖φ qr.1 x‖)
      (𝓝 (p, p)) (𝓝 (∫ x in Sᶜ, ‖φ p x‖ ^ p * Real.log ‖φ p x‖)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 10 / p) ?_ ?_
      (integrableOn_const hfin) ?_
    · filter_upwards [hN] with qr ⟨hq, _, _⟩
      exact (hmeas qr.1 qr.2 (by linarith [hq.1])).aestronglyMeasurable
    · filter_upwards [hN] with qr ⟨hq, hr, _⟩
      have hq0 : 0 < qr.1 := by linarith [hq.1]
      refine Eventually.of_forall fun x ↦ (hbound qr.1 qr.2 hq0 hr x).trans ?_
      refine mul_le_of_le_one_right (by positivity) ?_
      exact Real.rpow_le_one (norm_nonneg _) (hle1 _ hq0 x) hs₀0.le
    · refine Eventually.of_forall fun x ↦ ?_
      have hφx : Tendsto (fun qr : ℝ × ℝ ↦ ‖φ qr.1 x‖) (𝓝 (p, p)) (𝓝 ‖φ p x‖) :=
        ((tendsto_of_tendstoLocallyUniformly hcont.2 x).comp h1).norm
      refine tendsto_rpow_mul_log hp hs₀0 (δ := p / 10) (by positivity) hφx h2
        (fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [hN] with qr ⟨hq, _, _⟩
        exact hle1 _ (by linarith [hq.1]) x
      · filter_upwards [hN] with qr ⟨_, hr, _⟩
        linarith [hr.1]
  filter_upwards [hN, hconv.eventually (Metric.ball_mem_nhds _ (by linarith : (0 : ℝ) < ε / 3))]
    with qr ⟨hq, hr, hqM⟩ hball
  have hpM : extremalValue p < M := lt_add_one _
  have eq1 := integral_add_compl hSm (hintF _ _ hq hr hqM)
  have eq2 := integral_add_compl hSm (hintF _ _ hpN hpN hpM)
  have t1 := htailF _ _ hq hr hqM
  have t2 := htailF _ _ hpN hpN hpM
  rw [Real.dist_eq] at hball
  rw [Real.norm_eq_abs] at t1 t2
  rw [Real.dist_eq]
  unfold logMoment
  rw [abs_lt]
  constructor <;> linarith [abs_lt.1 t1, abs_lt.1 t2, abs_lt.1 hball]

/-! ### Lemma 5.1 -/

/-- Lemma 2.1 for one extremal function, from the uniform tail bound (`a = b = p`,
`M = 𝓜_p`). -/
theorem MassDerivativeAux.tailBound_of_tailEstimateUniform (hTU : TailEstimateUniformStatement)
    {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (h : IsExtremal p φ) : TailBound p φ := by
  obtain ⟨C, hC⟩ := hTU p p (extremalValue p) hp
  exact ⟨C, fun R hR ↦ hC p ⟨le_rfl, le_rfl⟩ φ h le_rfl R hR⟩

/-- Lemma 5.1 (`e:env:derivative`): `p ↦ 𝓜_p` is `C¹` on `(0, ∞)` with derivative
`∫ |φ_p|^p log |φ_p|`, from Montel's theorem, the Phragmén–Lindelöf bound
`UpperGrowthStatement`, the uniform tail bound (Lemma 2.1) and uniqueness (Theorem 1.1). -/
theorem massDerivative (hM : MontelInput) (hUG : UpperGrowthStatement)
    (hTU : TailEstimateUniformStatement) (hU : ∀ p : ℝ, 0 < p → UniqueExtremal p) :
    MassDerivativeStatement := by
  intro φ hext
  refine MassDerivative.massDerivative_of_exponentRegularity hext fun p hp ↦ ?_
  have hcont := extremalContinuityOfInputs hM hUG φ hext p hp (hU p hp)
    (tailBound_of_tailEstimateUniform hTU hp (hext p hp))
  exact exponentRegularity φ hext (fun q hq x ↦ (hext q hq).norm_le_one hq x) hTU p hp hcont

/-- Lemma 5.1 with the tail bound supplied by Bernstein's inequality (`tailEstimateUniform`). -/
theorem massDerivative_of_bernstein (hM : MontelInput) (hUG : UpperGrowthStatement)
    (hB : BernsteinInput) (hU : ∀ p : ℝ, 0 < p → UniqueExtremal p) :
    MassDerivativeStatement :=
  massDerivative hM hUG (tailEstimateUniform hB) hU

/-! ### Integrability of the log-moment integrand -/

/-- `|φ|^p log |φ|` is integrable when `φ` is continuous, `|φ| ≤ 1` on `ℝ` and `φ ∈ L^q` for
every `q > p/2` (`LebesgueRangeStatement`): it is bounded by `(4/p) |φ|^{3p/4}`. -/
theorem MassDerivativeAux.integrable_rpow_mul_log_of_lebesgueRange {p : ℝ} (hp : 0 < p)
    {φ : ℂ → ℂ} (hφ : Continuous φ) (hle : ∀ x : ℝ, ‖φ x‖ ≤ 1) (hL : LebesgueRangeStatement p φ) :
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖) := by
  refine ((hL (3 * p / 4) (by linarith)).const_mul (4 / p)).mono'
    (MassDerivativeAux.measurable_rpow_mul_log hφ p).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (MassDerivativeAux.abs_rpow_mul_log_le (norm_nonneg _) (hle x) (by positivity)
    (by linarith : 3 * p / 4 < p)).trans (le_of_eq ?_)
  field_simp
  ring

end PWExtremals
