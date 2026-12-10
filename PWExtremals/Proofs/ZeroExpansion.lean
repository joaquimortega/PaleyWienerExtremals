/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ZeroExpansion
public import PWExtremals.SimpleZeros
public import PWExtremals.Proofs.ZeroExpansionAux
public import PWExtremals.Proofs.ZeroExpansionPhase
public import PWExtremals.Proofs.AmplitudesLaplace

/-!
# Proofs for the zero expansion (Section 9, Theorem 1.4)

Proofs of the planned statements of `PWExtremals.ZeroExpansion`:

* `herglotzExpansion`: the Herglotz data give the expansion (1.8) with the even moments as
  coefficients (`HerglotzExpansionStatement`).
* `herglotzRadius`: the moment series converges on `|w| < 1/c`, diverges on `|w| > 1/c`, and
  converges on `|w| = 1/c` iff `∫ m(x)/(c - x) dx < ∞` (`HerglotzRadiusStatement`).
* `laplaceExpansion`: Watson's lemma and the reversion of odd expansions
  (`PWExtremals.Proofs.ZeroExpansionAux`) give (1.8) from the Laplace representation
  (`LaplaceExpansionStatement`); the shared Watson data are `ZeroExpansionAux.laplace_watsonData`.
* `laplaceRadius`: radius `0` in the non-integer case (`LaplaceRadiusStatement`), by analytic
  reversion (the Watson coefficients would grow geometrically), the identity theorem (the
  Laplace kernel would be entire of exponential type) and termwise Laplace integration
  (`ϱ_p` would be analytic at `∞`, contradicting `NotAnalyticAtInfinity`).
* `phaseNotAnalytic`: "by lack of symmetry, `ϱ_p` is not analytic at `∞`" in the non-integer
  case (`PhaseNotAnalyticStatement`), with the helpers of `PWExtremals.Proofs.ZeroExpansionPhase`
  (identification of the coefficients `ℓ_k = B^{(k)}(0)`, the real part of `ϱ_p(iy)`, and the
  symmetry of `Σ_p` that would force `2/p ∈ ℤ`).
* `zeroExpansion_of_data`, `zeroExpansion`: Theorem 1.4 (`ZeroExpansionStatement`), conditional
  on `EndpointIntegrabilityStatement`, `IntegerCaseHerglotzStatement`,
  `PhaseContinuationStatement` and the conformal data.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Asymptotics

namespace ZeroExpansionAux

/-- The finite geometric expansion
`s/(s² - x²) = ∑_{j ≤ N} x^{2j} s^{-2j-1} + x^{2N+2}/(s^{2N+1}(s² - x²))`. -/
theorem div_sq_sub_sq_eq (N : ℕ) {s x : ℝ} (hs : s ≠ 0) (hsx : s ^ 2 - x ^ 2 ≠ 0) :
    s / (s ^ 2 - x ^ 2) = ∑ j ∈ Finset.range (N + 1), x ^ (2 * j) * s⁻¹ ^ (2 * j + 1) +
      x ^ (2 * N + 2) / (s ^ (2 * N + 1) * (s ^ 2 - x ^ 2)) := by
  induction N with
  | zero => simp; field_simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    simp only [inv_pow]
    field_simp
    ring

/-- `s_n = n + c` with `c = 1/p - 1/2`. -/
theorem referenceZero_eq (p : ℝ) (n : ℕ) :
    referenceZero p n = n + herglotzHalfWidth p := by
  unfold referenceZero herglotzHalfWidth; ring

/-- For `p ≤ 2` the half-width `1/p - 1/2` is nonnegative. -/
theorem herglotzHalfWidth_nonneg {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    0 ≤ herglotzHalfWidth p := by
  unfold herglotzHalfWidth
  have : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le hp hp2
  linarith

/-- A function continuous on `[-c, c]` and positive on `(-c, c)` is nonnegative on `[-c, c]`. -/
theorem nonneg_of_continuousOn {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ}
    (hm : ContinuousOn m (Icc (-c) c)) (hpos : ∀ x ∈ Ioo (-c) c, 0 < m x) :
    ∀ x ∈ Icc (-c) c, 0 ≤ m x := by
  intro x hx
  have hcl : closure (Ioo (-c) c) = Icc (-c) c := closure_Ioo (by linarith)
  have hm' : ContinuousOn m (closure (Ioo (-c) c)) := hcl ▸ hm
  have hsub : m '' Ioo (-c) c ⊆ Ici 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hpos y hy).le
  have hx' : m x ∈ closure (m '' Ioo (-c) c) := hm'.image_closure ⟨x, hcl ▸ hx, rfl⟩
  exact closure_minimal hsub isClosed_Ici hx'

/-- Summability of a nonnegative real sequence in terms of `ENNReal.ofReal`. -/
theorem summable_iff_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) :
    Summable f ↔ ∑' j, ENNReal.ofReal (f j) ≠ ⊤ := by
  constructor
  · intro hs
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hs]
    exact ENNReal.ofReal_ne_top
  · intro h
    exact (ENNReal.summable_toReal h).congr fun j ↦ ENNReal.toReal_ofReal (hf j)

/-- Even moments over the half interval: `herglotzCoeff c m j = (2/π) ∫₀^c x^{2j} m(x) dx`. -/
theorem herglotzCoeff_eq_half {c : ℝ} {m : ℝ → ℝ} (hc : 0 ≤ c)
    (hm : ContinuousOn m (Icc (-c) c)) (heven : ∀ x, m (-x) = m x) (j : ℕ) :
    herglotzCoeff c m j = 2 / Real.pi * ∫ x in (0 : ℝ)..c, x ^ (2 * j) * m x := by
  have hcont : ContinuousOn (fun x ↦ x ^ (2 * j) * m x) (Icc (-c) c) :=
    (continuousOn_pow _).mul hm
  have h1 : IntervalIntegrable (fun x ↦ x ^ (2 * j) * m x) volume (-c) 0 :=
    (hcont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hc)
      ).intervalIntegrable
  have h2 : IntervalIntegrable (fun x ↦ x ^ (2 * j) * m x) volume 0 c :=
    (hcont.mono (by rw [uIcc_of_le hc]; exact Icc_subset_Icc (by linarith) le_rfl)
      ).intervalIntegrable
  have h3 : ∫ x in (-c)..0, x ^ (2 * j) * m x = ∫ x in (0 : ℝ)..c, x ^ (2 * j) * m x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun x ↦ x ^ (2 * j) * m x)
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [heven, (even_two_mul j).neg_pow]
  unfold herglotzCoeff
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, h3]
  ring

/-- The moment bound `a_j ≤ π⁻¹ c^{2j} M (2c)` when `|m| ≤ M` on `[-c, c]`. -/
theorem herglotzCoeff_le {c M : ℝ} {m : ℝ → ℝ} (hc : 0 ≤ c)
    (hM : ∀ x ∈ Icc (-c) c, ‖m x‖ ≤ M) (j : ℕ) :
    herglotzCoeff c m j ≤ 1 / Real.pi * (c ^ (2 * j) * M * (2 * c)) := by
  unfold herglotzCoeff
  have hb : ∀ x ∈ uIoc (-c) c, ‖x ^ (2 * j) * m x‖ ≤ c ^ (2 * j) * M := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    rw [norm_mul, norm_pow, Real.norm_eq_abs]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨hx.1.le, hx.2⟩) _)
      (hM x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) (pow_nonneg hc _)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show |c - -c| = 2 * c by rw [abs_of_nonneg (by linarith)]; ring, Real.norm_eq_abs] at h1
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) (by positivity)

/-- The boundary case of `HerglotzRadiusStatement`: by monotone convergence,
`∑_j a_j c^{-2j-1} = (2/π) ∫₀^c m(x) c/(c² - x²) dx` in `[0, ∞]`, and `c/(c² - x²)` is
comparable to `1/(c - x)` on `(0, c)`, while `m/(c - x)` is bounded on `(-c, 0]`. -/
theorem herglotzRadius_boundary {c : ℝ} {m : ℝ → ℝ} (hc : 0 < c)
    (hm : ContinuousOn m (Icc (-c) c)) (heven : ∀ x, m (-x) = m x)
    (hpos : ∀ x ∈ Ioo (-c) c, 0 < m x) :
    Summable (fun j : ℕ ↦ herglotzCoeff c m j * (1 / c) ^ (2 * j + 1)) ↔
      IntegrableOn (fun x ↦ m x / (c - x)) (Ioo (-c) c) := by
  have hnn := nonneg_of_continuousOn hc hm hpos
  set g : ℕ → ℝ → ℝ := fun j x ↦ x ^ (2 * j) * m x * (1 / c) ^ (2 * j + 1) with hgdef
  set G : ℝ → ℝ := fun x ↦ m x * (c / (c ^ 2 - x ^ 2)) with hGdef
  set F : ℝ → ℝ := fun x ↦ m x / (c - x) with hFdef
  have hsub0 : Ioo 0 c ⊆ Icc (-c) c := fun x hx ↦ ⟨by linarith [hx.1], hx.2.le⟩
  have hmIoo : ContinuousOn m (Ioo 0 c) := hm.mono hsub0
  -- the coefficients as integrals over `(0, c)`
  have hgcont : ∀ j, ContinuousOn (g j) (Icc 0 c) := fun j ↦
    ((continuousOn_pow _).mul (hm.mono (Icc_subset_Icc (by linarith) le_rfl))).mul
      continuousOn_const
  have hgint : ∀ j, IntegrableOn (g j) (Ioo 0 c) := fun j ↦
    (hgcont j).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hgnn : ∀ j, ∀ x ∈ Ioo 0 c, 0 ≤ g j x := fun j x hx ↦
    mul_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (hnn x (hsub0 hx))) (by positivity)
  have hcoef : ∀ j, herglotzCoeff c m j * (1 / c) ^ (2 * j + 1) =
      2 / Real.pi * ∫ x in Ioo 0 c, g j x := by
    intro j
    rw [herglotzCoeff_eq_half hc.le hm heven, intervalIntegral.integral_of_le hc.le,
      integral_Ioc_eq_integral_Ioo, mul_assoc, ← integral_mul_const]
  have hI0 : ∀ j, 0 ≤ ∫ x in Ioo 0 c, g j x := fun j ↦
    setIntegral_nonneg measurableSet_Ioo (hgnn j)
  have hS : Summable (fun j ↦ herglotzCoeff c m j * (1 / c) ^ (2 * j + 1)) ↔
      Summable (fun j ↦ ∫ x in Ioo 0 c, g j x) := by
    simp_rw [hcoef]
    exact summable_mul_left_iff (by positivity)
  -- the geometric series of the kernel
  have hden : ∀ x ∈ Ioo 0 c, 0 < c ^ 2 - x ^ 2 := fun x hx ↦ by nlinarith [hx.1, hx.2]
  have hG : ∀ x ∈ Ioo 0 c, HasSum (fun j ↦ g j x) (G x) := by
    intro x hx
    have hq0 : 0 ≤ (x / c) ^ 2 := sq_nonneg _
    have hq1 : (x / c) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (by positivity)]; nlinarith [hx.1, hx.2]
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (m x * (1 / c))
    convert this using 1
    · funext j
      simp only [hgdef]
      rw [← pow_mul, div_eq_mul_one_div x c, mul_pow, pow_succ]
      ring
    · have h1 := (hden x hx).ne'
      simp only [hGdef]
      field_simp
  -- monotone convergence
  have hlin : ∫⁻ x in Ioo 0 c, ENNReal.ofReal (G x) =
      ∑' j, ENNReal.ofReal (∫ x in Ioo 0 c, g j x) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo
      (g := fun x ↦ ∑' j, ENNReal.ofReal (g j x)) ?_]
    · rw [lintegral_tsum fun j ↦ (((hgcont j).mono Ioo_subset_Icc_self).aemeasurable
        measurableSet_Ioo).ennreal_ofReal]
      congr 1
      funext j
      exact (ofReal_integral_eq_lintegral_ofReal (hgint j)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall (hgnn j)))).symm
    · intro x hx
      dsimp only
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hgnn j x hx) (hG x hx).summable,
        (hG x hx).tsum_eq]
  -- integrability of `G` on `(0, c)` in terms of the lower integral
  have hGcont : ContinuousOn G (Ioo 0 c) :=
    hmIoo.mul (continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2))
      fun x hx ↦ (hden x hx).ne')
  have hGnn : ∀ x ∈ Ioo 0 c, 0 ≤ G x := fun x hx ↦
    mul_nonneg (hnn x (hsub0 hx)) (div_nonneg hc.le (hden x hx).le)
  have hGae : 0 ≤ᵐ[volume.restrict (Ioo 0 c)] G :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall hGnn)
  have hGint : IntegrableOn G (Ioo 0 c) ↔ ∫⁻ x in Ioo 0 c, ENNReal.ofReal (G x) < ⊤ :=
    ⟨fun h ↦ (hasFiniteIntegral_iff_ofReal hGae).1 h.2,
      fun h ↦ ⟨hGcont.aestronglyMeasurable measurableSet_Ioo,
        (hasFiniteIntegral_iff_ofReal hGae).2 h⟩⟩
  -- comparison of `F` and `G` on `(0, c)`
  have hFcont : ContinuousOn F (Ioo 0 c) :=
    hmIoo.div (continuousOn_const.sub continuousOn_id) fun x hx ↦ by
      have : 0 < c - x := by linarith [hx.2]
      exact this.ne'
  have hGF : ∀ x ∈ Ioo 0 c, G x = F x * (c / (c + x)) := by
    intro x hx
    have h1 : c - x ≠ 0 := by linarith [hx.2]
    have h2 : c + x ≠ 0 := by linarith [hx.1]
    have h3 := (hden x hx).ne'
    simp only [hGdef, hFdef]
    field_simp
    ring
  have hFnn : ∀ x ∈ Ioo 0 c, 0 ≤ F x := fun x hx ↦
    div_nonneg (hnn x (hsub0 hx)) (by linarith [hx.2])
  have hratio : ∀ x ∈ Ioo 0 c, 1 / 2 ≤ c / (c + x) ∧ c / (c + x) ≤ 1 := by
    intro x hx
    have h2 : 0 < c + x := by linarith [hx.1]
    constructor
    · rw [le_div_iff₀ h2]; linarith [hx.2]
    · rw [div_le_one h2]; linarith [hx.1]
  have hFG : IntegrableOn F (Ioo 0 c) ↔ IntegrableOn G (Ioo 0 c) := by
    constructor
    · intro h
      refine h.mono' (hGcont.aestronglyMeasurable measurableSet_Ioo) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (hGnn x hx), hGF x hx]
      exact mul_le_of_le_one_right (hFnn x hx) (hratio x hx).2
    · intro h
      refine (h.const_mul 2).mono' (hFcont.aestronglyMeasurable measurableSet_Ioo) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (hFnn x hx), hGF x hx]
      nlinarith [hFnn x hx, (hratio x hx).1]
  -- the part `(-c, 0]` is harmless
  have hFIoo : IntegrableOn F (Ioo 0 c) ↔ IntegrableOn F (Ioo (-c) c) := by
    constructor
    · intro h
      have hneg : IntegrableOn F (Icc (-c) 0) := by
        refine ContinuousOn.integrableOn_Icc ?_
        exact (hm.mono (Icc_subset_Icc le_rfl hc.le)).div
          (continuousOn_const.sub continuousOn_id) fun x hx ↦ by
            have : 0 < c - x := by linarith [hx.2]
            exact this.ne'
      refine (hneg.union h).mono_set fun x hx ↦ ?_
      rcases le_or_gt x 0 with h0 | h0
      · exact Or.inl ⟨hx.1.le, h0⟩
      · exact Or.inr ⟨h0, hx.2⟩
    · intro h
      exact h.mono_set (Ioo_subset_Ioo (by linarith) le_rfl)
  rw [hS, summable_iff_tsum_ofReal_ne_top hI0, ← hlin, ← lt_top_iff_ne_top, ← hGint, ← hFG,
    hFIoo]

end ZeroExpansionAux

open ZeroExpansionAux in
/-- `HerglotzExpansionStatement`: the Herglotz data give the expansion (1.8) with the even
moments `herglotzCoeff` as coefficients. -/
theorem herglotzExpansion : HerglotzExpansionStatement := by
  intro p τ m hp hp2 hd N
  set c := herglotzHalfWidth p
  have hc : 0 ≤ c := herglotzHalfWidth_nonneg hp hp2
  have hcc : -c ≤ c := by linarith
  have hu : uIcc (-c) c = Icc (-c) c := uIcc_of_le hcc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hd.continuousOn
  set a := herglotzCoeff c m with hadef
  refine IsBigO.of_bound (1 / Real.pi * (M * c ^ (2 * N + 2) * (2 * c))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s := referenceZero p n with hsdef
  have hs : s = n + c := referenceZero_eq p n
  have hspos : 0 < s := by linarith
  -- pointwise facts on `[-c, c]`
  have hxs : ∀ x ∈ Icc (-c) c, n ≤ s - x ∧ n ≤ s + x := by
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  have hden : ∀ x ∈ Icc (-c) c, s ^ 2 - x ^ 2 ≠ 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hxs x hx
    have : s ^ 2 - x ^ 2 = (s - x) * (s + x) := by ring
    rw [this]; exact mul_ne_zero (by linarith) (by linarith)
  have hmc : ContinuousOn m (uIcc (-c) c) := hu ▸ hd.continuousOn
  -- the remainder kernel
  set R : ℝ → ℝ := fun x ↦ x ^ (2 * N + 2) / (s ^ (2 * N + 1) * (s ^ 2 - x ^ 2)) with hRdef
  have hRc : ContinuousOn R (uIcc (-c) c) := by
    rw [hu]
    refine (continuousOn_pow _).div (continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_pow _))) fun x hx ↦ mul_ne_zero (pow_ne_zero _ hspos.ne') (hden x hx)
  -- symmetrization
  have hsym : ∫ x in (-c)..c, m x / (x - s) = -∫ x in (-c)..c, m x * (s / (s ^ 2 - x ^ 2)) := by
    have h1 : ∫ x in (-c)..c, m x / (x - s) = ∫ x in (-c)..c, m x / (-x - s) := by
      have := intervalIntegral.integral_comp_neg (a := -c) (b := c) (fun x ↦ m x / (x - s))
      simp only [neg_neg] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [hd.even]
    have hi1 : IntervalIntegrable (fun x ↦ m x / (x - s)) volume (-c) c := by
      refine (hmc.div (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_).intervalIntegrable
      rw [hu] at hx
      have := (hxs x hx).1
      exact (show id x - s < 0 by simp only [id]; linarith).ne
    have hi2 : IntervalIntegrable (fun x ↦ m x / (-x - s)) volume (-c) c := by
      refine (hmc.div (continuousOn_neg.sub continuousOn_const) fun x hx ↦ ?_).intervalIntegrable
      rw [hu] at hx
      have := (hxs x hx).2
      exact (show -x - s < 0 by linarith).ne
    have h2 : (∫ x in (-c)..c, m x / (x - s)) + ∫ x in (-c)..c, m x / (-x - s) =
        -(2 * ∫ x in (-c)..c, m x * (s / (s ^ 2 - x ^ 2))) := by
      rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [hu] at hx
      have h3 : x - s ≠ 0 := by linarith [(hxs x hx).1]
      have h4 : -x - s ≠ 0 := by linarith [(hxs x hx).2]
      have h5 := hden x hx
      field_simp
      ring
    linarith
  -- geometric expansion of the symmetrized kernel
  have hmom : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (fun x ↦ s⁻¹ ^ (2 * j + 1) * (x ^ (2 * j) * m x)) volume (-c) c :=
    fun j _ ↦ (continuousOn_const.mul ((continuousOn_pow _).mul hmc)).intervalIntegrable
  have hexp : ∫ x in (-c)..c, m x * (s / (s ^ 2 - x ^ 2)) =
      (∑ j ∈ Finset.range (N + 1), s⁻¹ ^ (2 * j + 1) * ∫ x in (-c)..c, x ^ (2 * j) * m x) +
        ∫ x in (-c)..c, m x * R x := by
    have hsum : IntervalIntegrable
        (fun x ↦ ∑ j ∈ Finset.range (N + 1), s⁻¹ ^ (2 * j + 1) * (x ^ (2 * j) * m x))
        volume (-c) c :=
      (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul ((continuousOn_pow _).mul hmc)).intervalIntegrable
    calc ∫ x in (-c)..c, m x * (s / (s ^ 2 - x ^ 2))
        = ∫ x in (-c)..c, ((∑ j ∈ Finset.range (N + 1),
            s⁻¹ ^ (2 * j + 1) * (x ^ (2 * j) * m x)) + m x * R x) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [hu] at hx
          simp only [hRdef]
          rw [div_sq_sub_sq_eq N hspos.ne' (hden x hx), mul_add, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∫ x in (-c)..c, ∑ j ∈ Finset.range (N + 1),
            s⁻¹ ^ (2 * j + 1) * (x ^ (2 * j) * m x)) + ∫ x in (-c)..c, m x * R x :=
          intervalIntegral.integral_add hsum (hmc.mul hRc).intervalIntegrable
      _ = _ := by
          rw [intervalIntegral.integral_finsetSum hmom]
          simp_rw [intervalIntegral.integral_const_mul]
  have hkey : τ n - oddExpansionPartial a N s = -(1 / Real.pi) * ∫ x in (-c)..c, m x * R x := by
    have hA : ∑ j ∈ Finset.range (N + 1), a j * s⁻¹ ^ (2 * j + 1) =
        1 / Real.pi * ∑ j ∈ Finset.range (N + 1),
          s⁻¹ ^ (2 * j + 1) * ∫ x in (-c)..c, x ^ (2 * j) * m x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hadef, herglotzCoeff]
      ring
    unfold oddExpansionPartial
    rw [hA, hd.eq n hn, ← hsdef, hsym, hexp]
    ring
  -- the bound on the remainder
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by linarith, hc⟩)
  have hnpos : (0 : ℝ) < n := by linarith
  have hbound : ∀ x ∈ uIoc (-c) c,
      ‖m x * R x‖ ≤ M * (c ^ (2 * N + 2) / (n ^ (2 * N + 1) * n ^ 2)) := by
    intro x hx
    rw [uIoc_of_le hcc] at hx
    have hx' : x ∈ Icc (-c) c := ⟨hx.1.le, hx.2⟩
    obtain ⟨h1, h2⟩ := hxs x hx'
    have hR0 : 0 ≤ R x := by
      simp only [hRdef]
      refine div_nonneg (Even.pow_nonneg ⟨N + 1, by ring⟩ x)
        (mul_nonneg (pow_nonneg hspos.le _) ?_)
      nlinarith
    have hR1 : R x ≤ c ^ (2 * N + 2) / (n ^ (2 * N + 1) * n ^ 2) := by
      simp only [hRdef]
      have hxc : x ^ (2 * N + 2) ≤ c ^ (2 * N + 2) := by
        rw [show x ^ (2 * N + 2) = |x| ^ (2 * N + 2) from
          (Even.pow_abs ⟨N + 1, by ring⟩ x).symm]
        exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 ⟨hx'.1, hx'.2⟩) _
      have hd1 : (n : ℝ) ^ (2 * N + 1) ≤ s ^ (2 * N + 1) :=
        pow_le_pow_left₀ hnpos.le (by linarith) _
      have hd2 : (n : ℝ) ^ 2 ≤ s ^ 2 - x ^ 2 := by nlinarith
      exact div_le_div₀ (pow_nonneg hc _) hxc (by positivity)
        (mul_le_mul hd1 hd2 (by positivity) (pow_nonneg hspos.le _))
    rw [norm_mul, Real.norm_of_nonneg hR0]
    exact mul_le_mul (hM x hx') hR1 hR0 hM0
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hkey, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity)]
  have hcabs : |c - -c| = 2 * c := by rw [abs_of_nonneg (by linarith)]; ring
  rw [hcabs] at hI
  have hnorm : ‖((n : ℝ)⁻¹) ^ (2 * N + 3)‖ = 1 / (n ^ (2 * N + 1) * n ^ 2) := by
    rw [norm_pow, norm_inv, Real.norm_of_nonneg hnpos.le, inv_pow, ← pow_add, one_div]
  rw [hnorm]
  calc 1 / Real.pi * ‖∫ x in (-c)..c, m x * R x‖
      ≤ 1 / Real.pi * (M * (c ^ (2 * N + 2) / (n ^ (2 * N + 1) * n ^ 2)) * (2 * c)) := by
        gcongr
    _ = 1 / Real.pi * (M * c ^ (2 * N + 2) * (2 * c)) * (1 / (n ^ (2 * N + 1) * n ^ 2)) := by
        ring

open ZeroExpansionAux in
/-- `HerglotzRadiusStatement`: the moment series `∑ a_j w^{2j+1}` converges for `|w| < 1/c`,
diverges for `|w| > 1/c`, and converges at `|w| = 1/c` iff `∫ m(x)/(c - x) dx < ∞`. -/
theorem herglotzRadius : HerglotzRadiusStatement := by
  intro c m hc hm heven hpos
  have hnn := nonneg_of_continuousOn hc hm hpos
  refine ⟨?_, ?_, ?_⟩
  · -- inside the disc: comparison with a geometric series
    intro r hr0 hr1
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
    have hcr : c * r < 1 := by rwa [lt_div_iff₀ hc, mul_comm] at hr1
    have hq0 : 0 ≤ (c * r) ^ 2 := sq_nonneg _
    have hq1 : (c * r) ^ 2 < 1 := by nlinarith [mul_nonneg hc.le hr0]
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (ZeroExpansion.herglotzCoeff_pos hc hm hpos j).le (pow_nonneg hr0 _))
      (fun j ↦ ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left
        (1 / Real.pi * (M * (2 * c)) * r))
    calc herglotzCoeff c m j * r ^ (2 * j + 1)
        ≤ 1 / Real.pi * (c ^ (2 * j) * M * (2 * c)) * r ^ (2 * j + 1) :=
          mul_le_mul_of_nonneg_right (herglotzCoeff_le hc.le hM j) (pow_nonneg hr0 _)
      _ = 1 / Real.pi * (M * (2 * c)) * r * ((c * r) ^ 2) ^ j := by ring
  · -- outside the disc: the terms stay bounded below
    intro r hr hs
    have hr0 : 0 < r := lt_trans (by positivity) hr
    set b := 1 / r with hbdef
    have hb0 : 0 < b := by positivity
    have hbc : b < c := by
      rw [hbdef, div_lt_iff₀ hr0]
      rwa [div_lt_iff₀ hc, mul_comm] at hr
    set d := (b + c) / 2 with hddef
    have hbd : b < d := by linarith
    have hdc : d < c := by linarith
    have hsub : Icc b d ⊆ Ioo (-c) c := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbd.le)
      (hm.mono (hsub.trans Ioo_subset_Icc_self))
    have hδ : 0 < m x0 := hpos x0 (hsub hx0)
    have hlow : ∀ j, 1 / Real.pi * (m x0 * (d - b)) * r ≤
        herglotzCoeff c m j * r ^ (2 * j + 1) := by
      intro j
      have hcont : ContinuousOn (fun x ↦ x ^ (2 * j) * m x) (Icc (-c) c) :=
        (continuousOn_pow _).mul hm
      have h1 : ∫ x in b..d, x ^ (2 * j) * m x ≤ ∫ x in (-c)..c, x ^ (2 * j) * m x := by
        refine intervalIntegral.integral_mono_interval (by linarith) hbd.le hdc.le ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact mul_nonneg (Even.pow_nonneg ⟨j, by ring⟩ x) (hnn x ⟨hx.1.le, hx.2⟩)
        · exact (hcont.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      have h2 : ∫ _ in b..d, b ^ (2 * j) * m x0 ≤ ∫ x in b..d, x ^ (2 * j) * m x := by
        refine intervalIntegral.integral_mono_on hbd.le intervalIntegrable_const
          ((hcont.mono ?_).intervalIntegrable) fun x hx ↦ ?_
        · rw [uIcc_of_le hbd.le]; exact hsub.trans Ioo_subset_Icc_self
        · exact mul_le_mul (pow_le_pow_left₀ hb0.le hx.1 _) (hmin hx) hδ.le
            (pow_nonneg (hb0.le.trans hx.1) _)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have h3 : b ^ (2 * j) * r ^ (2 * j + 1) = r := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, show b * r = 1 by rw [hbdef]; field_simp,
          one_pow, one_mul]
      unfold herglotzCoeff
      calc 1 / Real.pi * (m x0 * (d - b)) * r
          = 1 / Real.pi * (m x0 * (d - b)) * (b ^ (2 * j) * r ^ (2 * j + 1)) := by rw [h3]
        _ = 1 / Real.pi * ((d - b) * (b ^ (2 * j) * m x0)) * r ^ (2 * j + 1) := by ring
        _ ≤ 1 / Real.pi * (∫ x in (-c)..c, x ^ (2 * j) * m x) * r ^ (2 * j + 1) := by
          gcongr
          linarith
    have hK : 0 < 1 / Real.pi * (m x0 * (d - b)) * r :=
      mul_pos (mul_pos (by positivity) (mul_pos hδ (by linarith))) hr0
    obtain ⟨j, hj⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hK)).exists
    linarith [hlow j]
  · exact herglotzRadius_boundary hc hm heven hpos

/-- `s_n⁻¹ = O(n⁻¹)` for `s_n = n + 1/p - 1/2`. -/
theorem ZeroExpansionAux.inv_referenceZero_isBigO (p : ℝ) :
    (fun n : ℕ ↦ (referenceZero p n)⁻¹) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  set c := 1 / p - 1 / 2 with hc
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (⌈2 * |c|⌉₊ + 1)] with n hn
  have h1 : ((⌈2 * |c|⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Nat.le_ceil (2 * |c|)
  have h3 := neg_abs_le c
  push_cast at h1
  have hn0 : (0 : ℝ) < n := by linarith [abs_nonneg c]
  have hs : (n : ℝ) / 2 ≤ referenceZero p n := by unfold referenceZero; linarith
  have hs0 : 0 < referenceZero p n := by linarith
  rw [Real.norm_of_nonneg (inv_nonneg.2 hs0.le), Real.norm_of_nonneg (inv_nonneg.2 hn0.le)]
  calc (referenceZero p n)⁻¹ ≤ ((n : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) hs
    _ = 2 * (n : ℝ)⁻¹ := by field_simp

/-- `s_n = n + 1/p - 1/2 → ∞`. -/
theorem ZeroExpansionAux.tendsto_referenceZero (p : ℝ) :
    Tendsto (fun n : ℕ ↦ referenceZero p n) atTop atTop := by
  refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
    (tendsto_const_nhds (x := 1 / p - 1 / 2))).congr fun n ↦ ?_
  simp only [referenceZero]
  ring

open ZeroExpansionAux in
/-- The Watson data of a Laplace representation along the zeros (§9, case `2/p ∉ ℤ`): the kernel
`B`, its canonical power series `P` at `0` (coefficients `B^{(k)}(0)/k!`), whose odd
coefficients vanish (`B` is even) and whose even coefficients times `(2j)!` are real (`ϱ` is real
on `(a, ∞)`, `LaplaceRepresentation.phaseRealOnRay`), and Watson's lemma along the zeros,
`s_n = τ_n + ∑_{j<K} b_j τ_n^{-2j-1} + O(τ_n^{-2K-1})` with `b_j = Re (P.coeff (2j) (2j)!)`. -/
theorem ZeroExpansionAux.laplace_watsonData {p a : ℝ} {ρ : ℂ → ℂ} {τ : ℕ → ℝ}
    (hL : LaplaceRepresentation p a ρ) (hI : PhaseInterpolation ρ τ)
    (htend : Tendsto τ atTop atTop) :
    ∃ (B : ℂ → ℂ) (P : FormalMultilinearSeries ℂ ℂ ℂ),
      DifferentiableOn ℂ B {ξ | |ξ.im| < 2 * Real.pi} ∧ HasFPowerSeriesAt B P 0 ∧
      (∀ z : ℂ, a < z.re →
        ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ) ∧
      (∀ k, P.coeff (2 * k + 1) = 0) ∧
      (∀ j, (P.coeff (2 * j) * ((2 * j).factorial : ℂ)).im = 0) ∧
      ∀ K, (fun n ↦ referenceZero p n - τ n - ∑ j ∈ Finset.range K,
        (P.coeff (2 * j) * ((2 * j).factorial : ℂ)).re * (τ n)⁻¹ ^ (2 * j + 1))
          =O[atTop] (fun n ↦ (τ n)⁻¹ ^ (2 * K + 1)) := by
  obtain ⟨B, P, bb, C, hBd, hP, heven, hcont, hbb1, hab, hC', hρ, hodd, him⟩ :=
    laplace_kernelData hL
  refine ⟨B, P, hBd, hP, hρ, hodd, him, fun K ↦ ?_⟩
  -- Watson's lemma along the zeros
  obtain ⟨D, hD⟩ := watson hP heven hcont hbb1 hC' K
  refine IsBigO.of_bound D ?_
  filter_upwards [hI, htend.eventually_ge_atTop (2 * bb)] with n hn hτ
  have hτpos : 0 < τ n := by linarith
  have hτa : a < (τ n : ℂ).re := by simp only [ofReal_re]; linarith
  have h1 := hρ (τ n) hτa
  rw [hn] at h1
  have h2 : referenceZero p n - τ n =
      (∫ ξ in Ioi (0 : ℝ), Complex.exp (-(τ n : ℂ) * ξ) * B ξ).re := by
    have h3 := congrArg Complex.re h1
    have hp' : ((1 : ℂ) / (p : ℂ)).re = 1 / p := by
      rw [show (1 : ℂ) / (p : ℂ) = ((1 / p : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    simp only [natCast_re, add_re, sub_re, ofReal_re, div_ofNat_re, one_re, hp'] at h3
    simp only [referenceZero]
    linarith
  have h4 : ∑ j ∈ Finset.range K, (P.coeff (2 * j) * ((2 * j).factorial : ℂ)).re *
      (τ n)⁻¹ ^ (2 * j + 1) = (∑ j ∈ Finset.range K,
        P.coeff (2 * j) * ((2 * j).factorial : ℂ) * ((τ n : ℂ)⁻¹) ^ (2 * j + 1)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((τ n : ℂ)⁻¹) ^ (2 * j + 1) = (((τ n)⁻¹ ^ (2 * j + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_mul_ofReal]
  rw [h2, h4, ← Complex.sub_re, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (Complex.abs_re_le_norm _).trans (hD (τ n) hτ)

open ZeroExpansionAux in
/-- `LaplaceExpansionStatement`: Watson's lemma in the Laplace representation of `ϱ_p` gives
`s_n = τ_n + ∑ b_j τ_n^{-2j-1} + O(τ_n^{-2K-1})` (`ϱ_p(τ_n) = n`, `laplace_watsonData`), and the
reversion of this odd expansion gives (1.8). (The hypothesis `0 < p` is not needed.) -/
theorem laplaceExpansion : LaplaceExpansionStatement := by
  intro p a ρ τ _ hL hI htend
  obtain ⟨B, P, -, -, -, -, -, hexp⟩ := laplace_watsonData hL hI htend
  have hs := tendsto_referenceZero p
  have hrev : ∀ K, ∃ c : ℕ → ℝ, OddExpansionOrder τ (fun n ↦ referenceZero p n) c K :=
    fun K ↦ reversion_fixed htend hs _ K (by simpa using hexp 0) (hexp K)
  obtain ⟨c, hc⟩ := exists_forall_oddExpansionOrder hs hrev
  refine ⟨c, fun N ↦ ?_⟩
  have h1 := (hc (N + 1)).trans ((inv_referenceZero_isBigO p).pow (2 * (N + 1) + 1))
  rw [show 2 * (N + 1) + 1 = 2 * N + 3 by ring] at h1
  exact h1

open ZeroExpansionAux in
/-- `LaplaceRadiusStatement`: if the zero series had a positive radius, the analytic inverse
function theorem would make the Watson coefficients `B^{(2j)}(0)` grow at most geometrically
(`exists_abs_le_geometric_of_summable`); then `B` would be entire of exponential type and
`ϱ_p(x) - x - 1/2 + 1/p = ∑_k B^{(k)}(0) x^{-k-1}` for large real `x`
(`not_notAnalyticAtInfinity_of_coeff_le`), contradicting `NotAnalyticAtInfinity`.
(The hypothesis `0 < p` is not needed.) -/
theorem laplaceRadius : LaplaceRadiusStatement := by
  intro p a ρ τ _ hL hI htend hNA c hc r hr hsum
  obtain ⟨B, P, hBd, hP, hρ, hodd, him, hexp⟩ := laplace_watsonData hL hI htend
  have hs := tendsto_referenceZero p
  -- the expansion (1.8) as odd expansions of every order
  have hc' : ∀ K, OddExpansionOrder τ (fun n ↦ referenceZero p n) c K := by
    intro K
    have h1 : OddExpansionOrder τ (fun n ↦ referenceZero p n) c (K + 1) := by
      have h2 := (hc K).trans ((ZeroExpansion.inv_isBigO_inv_referenceZero p).pow (2 * K + 3))
      rw [show 2 * K + 3 = 2 * (K + 1) + 1 by ring] at h2
      exact h2
    exact h1.mono (tendsto_inv_atTop_zero.comp hs) (by omega)
  obtain ⟨C, q, hq, hb⟩ := exists_abs_le_geometric_of_summable htend hs hexp hc' hr hsum
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hb 0)
  refine not_notAnalyticAtInfinity_of_coeff_le hBd hP hρ (C := C) hq (fun k ↦ ?_) hNA
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hre : P.coeff (2 * j) * ((2 * j).factorial : ℂ) =
        (((P.coeff (2 * j) * ((2 * j).factorial : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [him j])
    rw [← Complex.norm_natCast, ← norm_mul, hre, Complex.norm_real, Real.norm_eq_abs]
    exact hb j
  · rw [hodd j, norm_zero, zero_mul]
    positivity

open ZeroExpansionAux in
/-- `PhaseNotAnalyticStatement` (§9, case `2/p ∉ ℤ`, "by lack of symmetry"). Suppose
`ϱ(x) = x + 1/2 - 1/p + ∑ ℓ_k x^{-k-1}` on a ray, the series converging for `|z| > R`, and let
`ϱ̃` be the right-hand side, holomorphic on `|z| > R`. Comparing with Watson's expansion of the
Laplace integral gives `ℓ_k = B^{(k)}(0)`: real, and zero for odd `k`
(`coeff_eq_of_laplace_eq_tsum`), so `Re ϱ̃(iy) = 1/2 - 1/p` (`re_laurentTail_I_mul`).
`ϱ` is holomorphic on `Re z > a` (`AmplitudesLaplace.differentiableOn_of_laplace`), so `ϱ = ϱ̃`
on `Re z > max(a, R)`; `ϱ̃` maps `D = {Im z > R'}` into `ℍ` (`R' ≥ ∑ ‖ℓ_k‖ R^{-k-1}`), and
`Υ_p ∘ ϱ̃ = Ψ_p` on `D` (identity theorem from the quadrant, where `Υ_p ∘ ϱ = Ψ_p`). The points
`ϱ̃(iy)`, distinct since `Ψ_p` is injective, lie on `Re z = 1/2 - 1/p` and are mapped by `Υ_p`
into `Im w = π/2` (equation (4.4)); hence `Σ_p` is symmetric about `v = π/2`
(`periodicDomain_symm_of_frequently`) and `2/p ∈ ℤ`
(`ZeroExpansion.exists_int_of_periodicDomain_symm`), a contradiction. The hypothesis
`IsExtremal p φ` is not needed; of `PeriodicImage p Υ` only `Υ_p(ℍ) = Σ_p` is used, and of
`ConformalImage p W` only the injectivity of `Ψ_p`. -/
theorem phaseNotAnalytic (p : ℝ) : PhaseNotAnalyticStatement p := by
  intro φ W Υ ρ Ω a hp hZ _ hW hCI hIA hΥ hPI hρ hquad hL
  rintro ⟨R, ℓ, hR, hsum, hρR⟩
  obtain ⟨B, P, b, C, -, hP, heven, hcont, hb, -, hC, hρL, hodd, him⟩ := laplace_kernelData hL
  set m := max a R
  have hRm : R ≤ m := le_max_right _ _
  have ham : a ≤ m := le_max_left _ _
  set S := ∑' k, ‖ℓ k‖ * R⁻¹ ^ (k + 1)
  set ρt : ℂ → ℂ := fun z ↦ z + 1 / 2 - 1 / p + ∑' k, ℓ k * z⁻¹ ^ (k + 1)
  -- the coefficients are the derivatives `B^{(k)}(0)`: real, and zero for odd `k`
  have hcoef := coeff_eq_of_laplace_eq_tsum hP heven hcont hb hC hodd hR hsum (c := m)
    (fun x hx ↦ by
      have h1 := hρL x (by simpa using ham.trans_lt hx)
      rw [hρR x hx] at h1
      exact (add_left_cancel h1).symm)
  have hℓodd : ∀ j, ℓ (2 * j + 1) = 0 := fun j ↦ by rw [hcoef, hodd, zero_mul]
  have hℓreal : ∀ j, (ℓ (2 * j)).im = 0 := fun j ↦ by rw [hcoef]; exact him j
  -- holomorphy of `ρ` on `Re z > a` and of `ρt` on `|z| > R`
  have hρd : DifferentiableOn ℂ ρ {z | a < z.re} := by
    obtain ⟨B', hB', hρB'⟩ := hL.exists_isLaplaceKernel
    exact AmplitudesLaplace.differentiableOn_of_laplace hB' hρB'
  have hρtd : DifferentiableOn ℂ ρt {z : ℂ | R < ‖z‖} :=
    DifferentiableOn.add (by fun_prop) (differentiableOn_laurentTail hR hsum)
  -- identity theorem on `Re z > m`: `ρ = ρt` there
  set H₁ : Set ℂ := {z | m < z.re}
  have hH₁o : IsOpen H₁ := isOpen_lt continuous_const continuous_re
  have hH₁a : H₁ ⊆ {z | a < z.re} := fun z hz ↦ lt_of_le_of_lt ham hz
  have hH₁R : H₁ ⊆ {z : ℂ | R < ‖z‖} := fun z hz ↦
    lt_of_lt_of_le (lt_of_le_of_lt hRm hz) ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hEq₁ : EqOn ρ ρt H₁ := by
    refine ((hρd.mono hH₁a).analyticOnNhd hH₁o).eqOn_of_preconnected_of_frequently_eq
      ((hρtd.mono hH₁R).analyticOnNhd hH₁o) (convex_halfSpace_re_gt m).isPreconnected
      (z₀ := ((m + 1 : ℝ) : ℂ)) (show m < ((m + 1 : ℝ) : ℂ).re by simp) ?_
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (m + 1)) (𝓝[≠] ((m + 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto _)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rwa [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show m < m + 1 by linarith))] with x hx
    exact hρR x hx
  -- `ρt` maps `D = {Im z > R'}` into `ℍ`
  set R' := max m S
  set D : Set ℂ := {z | R' < z.im}
  have hDo : IsOpen D := isOpen_lt continuous_const continuous_im
  have hDnorm : ∀ z ∈ D, R < ‖z‖ := fun z hz ↦
    lt_of_lt_of_le (lt_of_le_of_lt (hRm.trans (le_max_left m S)) hz)
      ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  have hDH : ∀ z ∈ D, z ∈ upperHalfPlane := fun z hz ↦
    (hR.trans_le (hRm.trans (le_max_left _ _))).trans hz
  have hDmaps : MapsTo ρt D upperHalfPlane := by
    intro z hz
    have h1 := norm_laurentTail_le hR hsum (hDnorm z hz).le
    have h2 := Complex.abs_im_le_norm (∑' k, ℓ k * z⁻¹ ^ (k + 1))
    have h3 : S ≤ R' := le_max_right _ _
    have hzim : R' < z.im := hz
    change 0 < (ρt z).im
    have h4 : (ρt z).im = z.im + (∑' k, ℓ k * z⁻¹ ^ (k + 1)).im := by
      simp [ρt]
    rw [h4]
    linarith [neg_abs_le (∑' k, ℓ k * z⁻¹ ^ (k + 1)).im]
  have hΥd : DifferentiableOn ℂ Υ upperHalfPlane := fun z hz ↦
    (hΥ.hasDerivAt z hz).differentiableAt.differentiableWithinAt
  -- identity theorem on `D`: `Υ ∘ ρt = Ψ` there
  have hEq₂ : EqOn (Υ ∘ ρt) (shiftedMap p W) D := by
    have hz₁D : ((m + 1 : ℝ) : ℂ) + ((R' + 1 : ℝ) : ℂ) * I ∈ D := by simp [D]
    have hz₁H : ((m + 1 : ℝ) : ℂ) + ((R' + 1 : ℝ) : ℂ) * I ∈ H₁ := by simp [H₁]
    refine ((hΥd.comp (hρtd.mono fun z hz ↦ hDnorm z hz) hDmaps).analyticOnNhd
      hDo).eqOn_of_preconnected_of_eventuallyEq
      ((hW.differentiableOn_shiftedMap.mono fun z hz ↦ hDH z hz).analyticOnNhd hDo)
      (convex_halfSpace_im_gt R').isPreconnected hz₁D ?_
    filter_upwards [hDo.mem_nhds hz₁D, hH₁o.mem_nhds hz₁H] with z hzD hzH
    have hzre : m < z.re := hzH
    have hzim : R' < z.im := hzD
    have hzΩ : z ∈ Ω := by
      refine hquad ⟨by linarith, hDH z hzD, ?_⟩
      have := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
      linarith [le_max_left m S]
    change Υ (ρt z) = shiftedMap p W z
    rw [← hEq₁ hzH]
    exact hρ.comp_eq z hzΩ
  -- the points `γ y = ρt(iy)`, `y > R'`, of the line `Re z = 1/2 - 1/p`
  set γ : ℝ → ℂ := fun y ↦ ρt ((y : ℂ) * I)
  have hyD : ∀ y : ℝ, R' < y → (y : ℂ) * I ∈ D := fun y hy ↦ by simpa [D] using hy
  have hγH : ∀ y : ℝ, R' < y → γ y ∈ upperHalfPlane := fun y hy ↦ hDmaps (hyD y hy)
  have hγre : ∀ y : ℝ, R' < y → (γ y).re = 1 / 2 - 1 / p := by
    intro y hy
    have hRy : R ≤ y := (hRm.trans (le_max_left _ _)).trans hy.le
    have h1 := re_laurentTail_I_mul hR hsum hℓodd hℓreal hRy
    simp only [γ, ρt, add_re, sub_re, h1, add_zero]
    simp
  have hγim : ∀ y : ℝ, R' < y → (Υ (γ y)).im = Real.pi / 2 := by
    intro y hy
    have h1 : Υ (γ y) = shiftedMap p W ((y : ℂ) * I) := hEq₂ (hyD y hy)
    rw [h1]
    exact hIA y (lt_of_le_of_lt (hR.le.trans (hRm.trans (le_max_left _ _))) hy)
  have hγinj : ∀ y₁ y₂ : ℝ, R' < y₁ → R' < y₂ → γ y₁ = γ y₂ → y₁ = y₂ := by
    intro y₁ y₂ h₁ h₂ he
    have e₁ : Υ (γ y₁) = shiftedMap p W ((y₁ : ℂ) * I) := hEq₂ (hyD y₁ h₁)
    have e₂ : Υ (γ y₂) = shiftedMap p W ((y₂ : ℂ) * I) := hEq₂ (hyD y₂ h₂)
    have h3 := hCI.1 (hDH _ (hyD y₁ h₁)) (hDH _ (hyD y₂ h₂)) (by rw [← e₁, ← e₂, he])
    simpa using congrArg Complex.im h3
  -- the points `γ y` accumulate at `γ y₀`
  set y₀ : ℝ := R' + 1
  have hy₀ : R' < y₀ := by linarith
  have hγc : ContinuousAt γ y₀ := by
    have h1 : ContinuousAt ρt ((y₀ : ℂ) * I) :=
      (hρtd.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (hDnorm _ (hyD y₀ hy₀)))).continuousAt
    exact ContinuousAt.comp (g := ρt) (f := fun y : ℝ ↦ (y : ℂ) * I) h1 (by fun_prop)
  have hfreq : ∃ᶠ z in 𝓝[≠] γ y₀, z.re = 1 / 2 - 1 / p ∧ (Υ z).im = Real.pi / 2 := by
    have ht : Tendsto γ (𝓝[≠] y₀) (𝓝[≠] (γ y₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds hγc, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hy₀)] with y hy hyR
      exact fun he ↦ hy (hγinj y y₀ hyR hy₀ he)
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hy₀)] with y hy
    exact ⟨hγre y hy, hγim y hy⟩
  -- `Σ_p` would be symmetric about `v = π/2`, forcing `2/p ∈ ℕ`
  have hsymm := periodicDomain_symm_of_frequently hΥd hPI.2 (hγH y₀ hy₀) hfreq
  obtain ⟨n, hn⟩ := ZeroExpansion.exists_int_of_periodicDomain_symm hp.ne' hsymm
  have hn0 : 0 ≤ n := by
    have h2 : (0 : ℝ) < 2 / p := by positivity
    rw [hn] at h2
    exact_mod_cast h2.le
  exact hZ n.toNat (by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg hn0).symm)

open ZeroExpansionAux in
/-- Theorem 1.4 (`ZeroExpansionStatement`) from per-extremal data: in the integer case
`2/p ∈ ℕ` the Herglotz data of the zeros (`HerglotzZeroData`, the conclusion of
`IntegerCaseHerglotzStatement`) and the endpoint integrability (a gap of the source); in the
non-integer case a Laplace representation of a phase map interpolating the zeros which is not
analytic at `∞` (the conclusions of `PhaseContinuationStatement` and
`PhaseNotAnalyticStatement`); the radius `0` comes from `laplaceRadius`. -/
theorem zeroExpansion_of_data {p : ℝ} (hp : 0 < p) (hEI : EndpointIntegrabilityStatement p)
    (hint : (∃ N : ℕ, 2 / p = N) → ∀ φ τ, IsExtremal p φ → ZeroEnumeration φ τ →
      ∃ m : ℝ → ℝ, HerglotzZeroData p τ m)
    (hnon : (∀ N : ℕ, 2 / p ≠ N) → ∀ φ τ, IsExtremal p φ → ZeroEnumeration φ τ →
      ∃ (a : ℝ) (ρ : ℂ → ℂ), LaplaceRepresentation p a ρ ∧ PhaseInterpolation ρ τ ∧
        NotAnalyticAtInfinity p a ρ) :
    ZeroExpansionStatement p := by
  intro φ τ hφ hτ
  have htend : Tendsto τ atTop atTop :=
    hτ.tendsto_atTop hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero)
  by_cases hZ : ∃ N : ℕ, 2 / p = N
  · obtain ⟨m, hm⟩ := hint hZ φ τ hφ hτ
    obtain ⟨N0, hN0⟩ := hZ
    have hN0pos : (1 : ℝ) ≤ N0 := by
      have h2p : 0 < 2 / p := by positivity
      rw [hN0] at h2p
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h2p)
    have hp2 : p ≤ 2 := by
      have : 1 ≤ 2 / p := hN0 ▸ hN0pos
      rwa [le_div_iff₀ hp, one_mul] at this
    have hE := herglotzExpansion p τ m hp hp2 hm
    refine ⟨⟨_, hE, fun b hb ↦ ZeroExpansion.hasZeroExpansion_unique hb hE⟩, fun b hb ↦ ?_⟩
    obtain rfl := ZeroExpansion.hasZeroExpansion_unique hb hE
    refine ⟨fun h ↦ absurd hN0 (h N0), fun h1 ↦ ?_, fun N hN h2 ↦ ?_⟩
    · have hp2' : p = 2 := by
        have := h1; field_simp at this; linarith
      funext j
      simp [herglotzCoeff, herglotzHalfWidth, hp2']
    · set c := herglotzHalfWidth p with hcdef
      have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hpN : p * N = 2 := by rw [← h2]; field_simp
      have hc : 0 < c := by
        rw [hcdef, herglotzHalfWidth]
        have : p ≤ 1 := by nlinarith
        have : 1 ≤ 1 / p := by rw [le_div_iff₀ hp]; linarith
        linarith
      have h1c : 2 * p / (2 - p) = 1 / c := by
        rw [hcdef, herglotzHalfWidth]
        have h2p : 2 - p ≠ 0 := by nlinarith
        field_simp
      obtain ⟨-, hB, hC⟩ := herglotzRadius c m hc hm.continuousOn hm.even hm.pos
      refine ⟨ZeroExpansion.herglotzCoeff_pos hc hm.continuousOn hm.pos, ?_, fun r hr ↦ ?_⟩
      · rw [h1c]
        exact hC.2 (hEI φ τ m hp ⟨N, h2⟩ hφ hτ hm)
      · exact hB r (h1c ▸ hr)
  · push Not at hZ
    obtain ⟨a, ρ, hL, hI, hNA⟩ := hnon hZ φ τ hφ hτ
    obtain ⟨c, hc⟩ := laplaceExpansion p a ρ τ hp hL hI htend
    refine ⟨⟨c, hc, fun b hb ↦ ZeroExpansion.hasZeroExpansion_unique hb hc⟩, fun b hb ↦
      ⟨fun _ ↦ laplaceRadius p a ρ τ hp hL hI htend hNA b hb, fun h1 ↦ absurd h1 ?_,
        fun N _ hN ↦ absurd hN (hZ N)⟩⟩
    simpa using hZ 1

/-- Theorem 1.4 (`ZeroExpansionStatement`) from the module statements: the integer case from
`IntegerCaseHerglotzStatement` (with `Σ_p ⊆ Δ_p` from `periodicDomain_subset_imageDomain_iff`)
and `EndpointIntegrabilityStatement`, the non-integer case from `PhaseContinuationStatement` and
`phaseNotAnalytic` (with `laplaceRadius`), given uniqueness of the extremal and, for each
extremal, the conformal data `W_p`, `Υ_p` of §§3–6. -/
theorem zeroExpansion {p : ℝ} (hp : 0 < p)
    (hEI : EndpointIntegrabilityStatement p) (hIC : IntegerCaseHerglotzStatement p)
    (hPC : PhaseContinuationStatement p) (hU : UniqueExtremal p)
    (hdata : ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ W Υ : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧
      CorrectionLimit p φ ∧ ConformalImage p W ∧ ImagAxisPhaseStatement p W ∧
      IsPeriodicPrimitive p Υ ∧ PeriodicImage p Υ ∧
      HasBoundaryCorrespondence (shiftedMap p W) ∧ HasBoundaryCorrespondence Υ)
    (hArc : PeriodicBoundaryArcStatement p) (hH : HerglotzRepresentationInput)
    (hS : SchwarzReflectionInput) (hSt : StieltjesInversionInput) :
    ZeroExpansionStatement p := by
  refine zeroExpansion_of_data hp hEI ?_ ?_
  · intro hZ φ τ hφ hτ
    obtain ⟨W, Υ, hW, -, hCI, -, hΥ, hPI, hBW, hBΥ⟩ := hdata φ hφ
    obtain ⟨N, hN⟩ := hZ
    have hN0 : 0 < N := by
      have h2p : (0 : ℝ) < 2 / p := by positivity
      rw [hN] at h2p
      exact_mod_cast h2p
    exact hIC φ W Υ τ hp ⟨N, hN⟩ hφ hU hτ hW hCI hΥ hPI
      ((periodicDomain_subset_imageDomain_iff hp).2 ⟨N, hN0, hN⟩) hBW hBΥ hArc hH hS hSt
  · intro hZ φ τ hφ hτ
    obtain ⟨W, Υ, hW, hCL, hCI, hIA, hΥ, hPI, -, -⟩ := hdata φ hφ
    obtain ⟨a, -, ρ, hρ, hquad, hL, -, hI⟩ :=
      hPC hp φ W Υ τ hφ (hU.even hφ) hτ hW hCL hCI hIA hΥ hPI
    exact ⟨a, ρ, hL, hI,
      phaseNotAnalytic p φ W Υ ρ (phaseDomain p W) a hp hZ hφ hW hCI hIA hΥ hPI hρ hquad hL⟩

end PWExtremals
