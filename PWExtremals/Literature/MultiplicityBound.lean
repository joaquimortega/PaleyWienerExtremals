/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.SimpleZeros

/-!
# The multiplicity bound for the zeros of an extremal function

Proof of the external input `MultiplicityBoundInput p` for every `p > 0` ([BCOS, Lemma 3.2] in
its corrected form; used at tex line 336 in the proof of Lemma 2.3): a zero of order `m ≥ 2` of
an extremal function satisfies `m p ≤ 1`.

In [BCOS] this follows from the first variation [BCOS, Lemma 3.1] applied to the rational
multiplier `r(z) = z² / (z - t)²`, which is admissible exactly when `m p > 1`. Here the
derivative is not formed. The competitor is the one of the first variation,
`ψ_s = (1 - s² r) φ`, in the entire form

`ψ_s(z) = ((z - t)² - s² z²) · dslope (dslope φ t) t z`  (`zeroSpread φ t s`),

and its mass is estimated directly for small `s > 0` by three pointwise bounds on the real line:

* on `|x - t| ≤ 2 s |t|` (a set of length `4 s |t|`), `|ψ_s(x)| ≤ C s^m`, so the mass there is
  at most `C' s^{m p + 1}`;
* outside that set, `0 ≤ (x - t)² - s² x² ≤ (x - t)²`, so `|ψ_s(x)| ≤ |φ(x)|`;
* on a fixed interval `[ρ/2, ρ]` near the origin, where `|φ| ≥ 1/2`,
  `|ψ_s(x)|^p ≤ |φ(x)|^p - κ s²` by Bernoulli's inequality.

Hence `‖ψ_s‖_p^p ≤ ‖φ‖_p^p - (ρ κ / 2) s² + C'' s^{m p + 1}`, which is `< ‖φ‖_p^p` for small `s`
when `m p > 1`, contradicting extremality.

## Main results

* `LiteratureMultiplicityAux.exists_admissible_lpMass_lt`: an admissible function with a real
  zero of order `m ≥ 2`, `m p > 1`, is not a minimizer.
* `multiplicityBoundInput_holds`: `MultiplicityBoundInput p` holds for every `p > 0`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace LiteratureMultiplicityAux

/-! ### Real-variable inequalities -/

/-- Bernoulli's inequality in the form `(1 - u)^p ≤ 1 - min(p, 1) u` for `0 ≤ u ≤ 1`. -/
theorem one_sub_rpow_le {p u : ℝ} (hp : 0 < p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) ^ p ≤ 1 - min p 1 * u := by
  rcases le_total p 1 with h | h
  · rw [min_eq_left h]
    have hb := rpow_one_add_le_one_add_mul_self (s := -u) (by linarith) hp.le h
    rw [← sub_eq_add_neg] at hb
    linarith
  · rw [min_eq_right h, one_mul]
    have hb := Real.rpow_le_rpow_of_exponent_ge' (x := 1 - u) (by linarith) (by linarith)
      zero_le_one h
    rwa [Real.rpow_one] at hb

/-- Away from the zero, `|x - t| ≥ 2 s |t|` with `s ≤ 1/2`, the multiplier `1 - s² x²/(x - t)²`
is nonnegative: `s² x² ≤ (x - t)²`. -/
theorem sq_mul_sq_le_of_le_abs_sub {s t x : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2)
    (hx : 2 * s * |t| ≤ |x - t|) : s ^ 2 * x ^ 2 ≤ (x - t) ^ 2 := by
  have h1 : |x| ≤ |x - t| + |t| := by
    have := abs_add_le (x - t) t
    rwa [sub_add_cancel] at this
  have h2 : |s * x| ≤ |x - t| := by
    rw [abs_mul, abs_of_nonneg hs0]
    nlinarith [abs_nonneg x, abs_nonneg t, abs_nonneg (x - t)]
  have h3 := sq_le_sq.2 h2
  calc s ^ 2 * x ^ 2 = (s * x) ^ 2 := by ring
    _ ≤ (x - t) ^ 2 := h3

/-- Near the zero, `|x - t| ≤ 2 s |t|` with `s ≤ 1/2`, the polynomial factor of the competitor
is small: `|(x - t)² - s² x²| ≤ 8 s² t²`. -/
theorem abs_sq_sub_le_of_abs_sub_le {s t x : ℝ} (hs : s ≤ 1 / 2)
    (hx : |x - t| ≤ 2 * s * |t|) : |(x - t) ^ 2 - s ^ 2 * x ^ 2| ≤ 8 * s ^ 2 * t ^ 2 := by
  have hst : s * |t| ≤ 1 / 2 * |t| := mul_le_mul_of_nonneg_right hs (abs_nonneg t)
  have h1 : (x - t) ^ 2 ≤ 4 * s ^ 2 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (x - t)) hx 2
    rw [sq_abs] at this
    calc (x - t) ^ 2 ≤ (2 * s * |t|) ^ 2 := this
      _ = 4 * s ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  have h2 : |x| ≤ 2 * |t| := by
    have h := abs_add_le (x - t) t
    rw [sub_add_cancel] at h
    linarith
  have h3 : x ^ 2 ≤ 4 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) h2 2
    rw [sq_abs] at this
    calc x ^ 2 ≤ (2 * |t|) ^ 2 := this
      _ = 4 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
  have h4 : s ^ 2 * x ^ 2 ≤ s ^ 2 * (4 * t ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
  have h5 : 0 ≤ s ^ 2 * x ^ 2 := by positivity
  have h6 : 0 ≤ (x - t) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- On the gain interval `[ρ/2, ρ]`, `0 < ρ ≤ |t|/2`: the point `x` is far from `t`, the
multiplier `1 - s² x²/(x - t)²` is at most `1 - s² r₀` with `r₀ = ρ²/(16 t²)`, and
`s² r₀ ≤ 1`. -/
theorem sq_sub_le_of_mem_Icc {s t ρ x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ |t| / 2) (hx : x ∈ Icc (ρ / 2) ρ) :
    |t| / 2 ≤ |x - t| ∧
      (x - t) ^ 2 - s ^ 2 * x ^ 2 ≤ (1 - s ^ 2 * (ρ ^ 2 / (16 * t ^ 2))) * (x - t) ^ 2 ∧
      s ^ 2 * (ρ ^ 2 / (16 * t ^ 2)) ≤ 1 := by
  have htpos : 0 < |t| := by linarith
  have ht : t ≠ 0 := abs_pos.1 htpos
  have hx0 : 0 < x := by linarith [hx.1]
  have hxa : |x| = x := abs_of_pos hx0
  have h1 : |t| ≤ |x| + |x - t| := by
    have := abs_sub x (x - t)
    rwa [sub_sub_cancel] at this
  have hfar : |t| / 2 ≤ |x - t| := by linarith [hx.2]
  have h2 : |x - t| ≤ 2 * |t| := by
    have := abs_sub x t
    linarith [hx.2]
  have hsq_hi : (x - t) ^ 2 ≤ 4 * t ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (x - t)) h2 2
    rw [sq_abs, mul_pow, sq_abs] at this
    linarith
  have hρ2 : ρ ^ 2 ≤ t ^ 2 / 4 := by
    have := pow_le_pow_left₀ hρ0.le hρ 2
    rw [div_pow, sq_abs] at this
    linarith
  have hx2' : ρ ^ 2 / 4 ≤ x ^ 2 := by nlinarith [hx.1]
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have ht2 : 0 < t ^ 2 := by positivity
  set r := ρ ^ 2 / (16 * t ^ 2) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r * (4 * t ^ 2) = ρ ^ 2 / 4 := by
    rw [hr]
    field_simp
    ring
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    linarith
  have h5 : r * (x - t) ^ 2 ≤ x ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq_hi hr0).trans (by rw [hr4]; exact hx2')
  have h6 : s ^ 2 * (r * (x - t) ^ 2) ≤ s ^ 2 * x ^ 2 :=
    mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
  refine ⟨hfar, by linarith, ?_⟩
  calc s ^ 2 * r ≤ 1 * 1 := mul_le_mul hs2 hr1 hr0 zero_le_one
    _ = 1 := one_mul 1

/-! ### The double difference quotient at a multiple zero -/

/-- The double difference quotient of an entire function is entire. -/
theorem differentiable_dslope_dslope {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (t : ℂ) :
    Differentiable ℂ (dslope (dslope φ t) t) := by
  have h1 : Differentiable ℂ (dslope φ t) := differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 hφ.differentiableOn)
  exact differentiableOn_univ.1
    ((differentiableOn_dslope Filter.univ_mem).2 h1.differentiableOn)

/-- At a double zero, `φ z = (z - t)² · dslope (dslope φ t) t z` for every `z`. -/
theorem eq_sq_mul_dslope_dslope {φ : ℂ → ℂ} {t : ℂ} (h0 : φ t = 0) (h1 : deriv φ t = 0)
    (z : ℂ) : φ z = (z - t) ^ 2 * dslope (dslope φ t) t z := by
  have e1 := sub_smul_dslope φ t z
  have e2 := sub_smul_dslope (dslope φ t) t z
  rw [h0, sub_zero, smul_eq_mul] at e1
  rw [dslope_same, h1, sub_zero, smul_eq_mul] at e2
  rw [← e1, ← e2]
  ring

/-- At a zero of order `m ≥ 2` with cofactor `g` (`φ z = (z - t)^m g z`), the double difference
quotient is `(z - t)^(m-2) g z`, also at `z = t`. -/
theorem dslope_dslope_eq {φ g : ℂ → ℂ} {t : ℂ} {m : ℕ} (hφ : Differentiable ℂ φ)
    (hg : Differentiable ℂ g) (hm : 2 ≤ m) (h0 : φ t = 0) (h1 : deriv φ t = 0)
    (hfg : ∀ z, φ z = (z - t) ^ m * g z) (z : ℂ) :
    dslope (dslope φ t) t z = (z - t) ^ (m - 2) * g z := by
  have hD : Continuous (dslope (dslope φ t) t) := (differentiable_dslope_dslope hφ t).continuous
  have hG : Continuous fun z ↦ (z - t) ^ (m - 2) * g z :=
    ((continuous_id.sub continuous_const).pow _).mul hg.continuous
  have heq : EqOn (dslope (dslope φ t) t) (fun z ↦ (z - t) ^ (m - 2) * g z) {t}ᶜ := by
    intro w hw
    have hw' : (w - t) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hw)
    refine mul_left_cancel₀ hw' ?_
    change (w - t) ^ 2 * dslope (dslope φ t) t w = (w - t) ^ 2 * ((w - t) ^ (m - 2) * g w)
    rw [← eq_sq_mul_dslope_dslope h0 h1 w, hfg w, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hm]
  exact congrFun (Continuous.ext_on (dense_compl_singleton t) hD hG heq) z

/-! ### The competitor -/

/-- The competitor `ψ_s(z) = (1 - s² z²/(z - t)²) φ(z)` of the first variation [BCOS, Lemma 3.1]
with the multiplier `r(z) = z²/(z - t)²`, written as
`((z - t)² - s² z²) · dslope (dslope φ t) t z` so that it is entire. At a double zero `t` of
`φ` it replaces the factor `(z - t)²` of `φ` by `(z - t)² - s² z²`, whose zeros are
`t/(1 ± s)`. -/
def zeroSpread (φ : ℂ → ℂ) (t s : ℝ) (z : ℂ) : ℂ :=
  ((z - t) ^ 2 - (s : ℂ) ^ 2 * z ^ 2) * dslope (dslope φ t) t z

/-- `ψ_s` has exponential type at most `π` when `φ` does. -/
theorem hasExpTypeLE_zeroSpread {φ : ℂ → ℂ} (hφ : HasExpTypeLE φ Real.pi) (t s : ℝ) :
    HasExpTypeLE (zeroSpread φ t s) Real.pi := by
  have hd := (hφ.dslope Real.pi_pos.le t).dslope Real.pi_pos.le t
  have h := (hasExpTypeLE_quadratic ((t : ℂ) ^ 2) (-2 * t) (1 - (s : ℂ) ^ 2)).mul hd
  rw [zero_add] at h
  convert h using 1
  funext z
  simp only [zeroSpread]
  ring

/-- `ψ_s(0) = φ(0)` at a double zero `t` of `φ`. -/
theorem zeroSpread_zero {φ : ℂ → ℂ} {t : ℝ} (s : ℝ) (h0 : φ t = 0) (h1 : deriv φ t = 0) :
    zeroSpread φ t s 0 = φ 0 := by
  rw [eq_sq_mul_dslope_dslope h0 h1 0, zeroSpread]
  ring

/-- The modulus of `φ` on the real line at a double zero `t`:
`|φ(x)| = (x - t)² |dslope (dslope φ t) t x|`. -/
theorem norm_ofReal_eq {φ : ℂ → ℂ} {t : ℝ} (h0 : φ t = 0) (h1 : deriv φ t = 0) (x : ℝ) :
    ‖φ x‖ = (x - t) ^ 2 * ‖dslope (dslope φ t) t x‖ := by
  rw [eq_sq_mul_dslope_dslope h0 h1 x, norm_mul, norm_pow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The modulus of `ψ_s` on the real line:
`|ψ_s(x)| = |(x - t)² - s² x²| |dslope (dslope φ t) t x|`. -/
theorem norm_zeroSpread_ofReal (φ : ℂ → ℂ) (t s x : ℝ) :
    ‖zeroSpread φ t s x‖ = |(x - t) ^ 2 - s ^ 2 * x ^ 2| * ‖dslope (dslope φ t) t x‖ := by
  rw [zeroSpread, norm_mul,
    show ((x : ℂ) - t) ^ 2 - (s : ℂ) ^ 2 * (x : ℂ) ^ 2 =
      (((x - t) ^ 2 - s ^ 2 * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]

/-! ### Pointwise bounds on the real line -/

/-- The three pointwise bounds on `|ψ_s|^p` in one inequality: for an entire `φ` with
`φ(0) = 1` and a zero of order `m ≥ 2` at a real `t ≠ 0`, there are `κ, ρ > 0` and `C ≥ 0` such
that for `0 < s ≤ 1/8` and every real `x`,
`|ψ_s(x)|^p ≤ |φ(x)|^p - κ s² 1_{[ρ/2, ρ]}(x) + C s^{mp} 1_{[t - 2s|t|, t + 2s|t|]}(x)`. -/
theorem exists_pointwise_bound {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ0 : φ 0 = 1) {t : ℝ} (ht : t ≠ 0) {m : ℕ} (hm : 2 ≤ m) (hzo : HasZeroOfOrder φ t m) :
    ∃ κ ρ C : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ∀ x : ℝ,
      ‖zeroSpread φ t s x‖ ^ p ≤
        ‖φ x‖ ^ p - (Icc (ρ / 2) ρ).indicator (fun _ ↦ κ * s ^ 2) x +
          (Icc (t - 2 * s * |t|) (t + 2 * s * |t|)).indicator
            (fun _ ↦ C * s ^ ((m : ℝ) * p)) x := by
  obtain ⟨h0, h1⟩ := hzo.eq_zero_and_deriv_eq_zero hm
  obtain ⟨g, hg, -, hfg⟩ := hzo
  have htpos : 0 < |t| := abs_pos.2 ht
  -- a neighbourhood of the origin where `|φ| ≥ 1/2`
  have hcont : ContinuousAt (fun x : ℝ ↦ ‖φ x‖) 0 :=
    (hφ.continuous.comp continuous_ofReal).norm.continuousAt
  have hhalf : (1 / 2 : ℝ) < ‖φ ((0 : ℝ) : ℂ)‖ := by
    rw [Complex.ofReal_zero, hφ0, norm_one]
    norm_num
  obtain ⟨ρ₀, hρ₀, hρ₀φ⟩ :=
    Metric.eventually_nhds_iff.1 (hcont.tendsto.eventually (lt_mem_nhds hhalf))
  set ρ := min (ρ₀ / 2) (|t| / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρt : ρ ≤ |t| / 2 := min_le_right _ _
  have hρρ₀ : ρ ≤ ρ₀ / 2 := min_le_left _ _
  have hφJ : ∀ x ∈ Icc (ρ / 2) ρ, 1 / 2 ≤ ‖φ x‖ := fun x hx ↦ (hρ₀φ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [hx.1])]
    linarith [hx.2])).le
  -- a bound for the cofactor `g` near `t`
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t - |t|) (b := t + |t|)).exists_bound_of_continuousOn
    (hg.continuous.comp continuous_ofReal).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ⟨by linarith, by linarith⟩)
  set r₀ := ρ ^ 2 / (16 * t ^ 2)
  have hr₀ : 0 < r₀ := by positivity
  set c := min p 1
  have hc : 0 < c := lt_min hp one_pos
  refine ⟨c * r₀ * (1 / 2) ^ p, ρ, (2 * M * (2 * |t|) ^ m) ^ p,
    mul_pos (mul_pos hc hr₀) (Real.rpow_pos_of_pos (by norm_num) p), hρ, by positivity,
    fun s hs0 hs x ↦ ?_⟩
  have hN : ‖dslope (dslope φ t) t x‖ = |x - t| ^ (m - 2) * ‖g x‖ := by
    rw [dslope_dslope_eq hφ hg hm h0 h1 hfg, norm_mul, norm_pow, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hφx := norm_ofReal_eq h0 h1 x
  have hψx := norm_zeroSpread_ofReal φ t s x
  have hN0 : 0 ≤ ‖dslope (dslope φ t) t x‖ := norm_nonneg _
  have hF0 : 0 ≤ ‖φ x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  by_cases hB : x ∈ Icc (t - 2 * s * |t|) (t + 2 * s * |t|)
  · -- the loss region near `t`
    have hxt : |x - t| ≤ 2 * s * |t| := abs_sub_le_iff.2 ⟨by linarith [hB.2], by linarith [hB.1]⟩
    have hxt1 : |x - t| ≤ |t| := by nlinarith
    have hJ : x ∉ Icc (ρ / 2) ρ := by
      intro hJ
      have := (sq_sub_le_of_mem_Icc hs0.le (by linarith) hρ hρt hJ).1
      nlinarith
    rw [indicator_of_mem hB, indicator_of_notMem hJ, sub_zero]
    have hle : ‖zeroSpread φ t s x‖ ≤ 2 * M * (2 * |t|) ^ m * s ^ m := by
      rw [hψx, hN]
      have h8 := abs_sq_sub_le_of_abs_sub_le (by linarith) hxt
      have hpow : |x - t| ^ (m - 2) ≤ (2 * s * |t|) ^ (m - 2) :=
        pow_le_pow_left₀ (abs_nonneg _) hxt _
      have hgx : ‖g x‖ ≤ M := by
        have h := abs_sub_le_iff.1 hxt1
        exact hM x ⟨by linarith [h.2], by linarith [h.1]⟩
      calc |(x - t) ^ 2 - s ^ 2 * x ^ 2| * (|x - t| ^ (m - 2) * ‖g x‖)
          ≤ 8 * s ^ 2 * t ^ 2 * ((2 * s * |t|) ^ (m - 2) * M) :=
            mul_le_mul h8 (mul_le_mul hpow hgx (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = 2 * M * (2 * |t|) ^ m * s ^ m := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
            rw [Nat.add_sub_cancel_left, ← sq_abs t]
            ring
    calc ‖zeroSpread φ t s x‖ ^ p ≤ (2 * M * (2 * |t|) ^ m * s ^ m) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle hp.le
      _ = (2 * M * (2 * |t|) ^ m) ^ p * s ^ ((m : ℝ) * p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast_mul hs0.le]
      _ ≤ ‖φ x‖ ^ p + (2 * M * (2 * |t|) ^ m) ^ p * s ^ ((m : ℝ) * p) := by linarith
  · rw [indicator_of_notMem hB, add_zero]
    have hxt : 2 * s * |t| ≤ |x - t| := by
      by_contra hlt
      rw [not_le] at hlt
      have h := abs_sub_lt_iff.1 hlt
      exact hB ⟨by linarith [h.2], by linarith [h.1]⟩
    have hsq := sq_mul_sq_le_of_le_abs_sub hs0.le (by linarith) hxt
    by_cases hJ : x ∈ Icc (ρ / 2) ρ
    · -- the gain region near the origin
      rw [indicator_of_mem hJ]
      obtain ⟨-, hle, hu1⟩ := sq_sub_le_of_mem_Icc hs0.le (by linarith) hρ hρt hJ
      have hu0 : 0 ≤ s ^ 2 * r₀ := by positivity
      have h1' : ‖zeroSpread φ t s x‖ ≤ (1 - s ^ 2 * r₀) * ‖φ x‖ := by
        rw [hψx, hφx, abs_of_nonneg (sub_nonneg.2 hsq), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hle hN0
      have hhalfp : (1 / 2 : ℝ) ^ p ≤ ‖φ x‖ ^ p :=
        Real.rpow_le_rpow (by norm_num) (hφJ x hJ) hp.le
      have hc0 : 0 ≤ c * (s ^ 2 * r₀) := by positivity
      calc ‖zeroSpread φ t s x‖ ^ p ≤ ((1 - s ^ 2 * r₀) * ‖φ x‖) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) h1' hp.le
        _ = (1 - s ^ 2 * r₀) ^ p * ‖φ x‖ ^ p := Real.mul_rpow (by linarith) (norm_nonneg _)
        _ ≤ (1 - c * (s ^ 2 * r₀)) * ‖φ x‖ ^ p :=
            mul_le_mul_of_nonneg_right (one_sub_rpow_le hp hu0 hu1) hF0
        _ ≤ ‖φ x‖ ^ p - c * r₀ * (1 / 2) ^ p * s ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hhalfp hc0]
    · -- elsewhere the competitor is pointwise smaller
      rw [indicator_of_notMem hJ, sub_zero]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
      rw [hψx, hφx, abs_of_nonneg (sub_nonneg.2 hsq)]
      refine mul_le_mul_of_nonneg_right ?_ hN0
      nlinarith [sq_nonneg (s * x)]

/-! ### The mass of the competitor -/

/-- Integrating the pointwise bound: `ψ_s ∈ PW^p` and
`‖ψ_s‖_p^p ≤ ‖φ‖_p^p - (ρ/2) κ s² + 4 s |t| C s^a`. -/
theorem lpMass_zeroSpread_le {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ PW p)
    {t s κ ρ C a : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hbound : ∀ x : ℝ, ‖zeroSpread φ t s x‖ ^ p ≤
      ‖φ x‖ ^ p - (Icc (ρ / 2) ρ).indicator (fun _ ↦ κ * s ^ 2) x +
        (Icc (t - 2 * s * |t|) (t + 2 * s * |t|)).indicator (fun _ ↦ C * s ^ a) x) :
    zeroSpread φ t s ∈ PW p ∧
      lpMass p (zeroSpread φ t s) ≤
        lpMass p φ - ρ / 2 * (κ * s ^ 2) + 4 * s * |t| * (C * s ^ a) := by
  have htype := hasExpTypeLE_zeroSpread hφ.1 t s
  have hJi : Integrable ((Icc (ρ / 2) ρ).indicator fun _ : ℝ ↦ κ * s ^ 2) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hBi : Integrable
      ((Icc (t - 2 * s * |t|) (t + 2 * s * |t|)).indicator fun _ : ℝ ↦ C * s ^ a) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hFJ : Integrable fun x : ℝ ↦
      ‖φ x‖ ^ p - (Icc (ρ / 2) ρ).indicator (fun _ ↦ κ * s ^ 2) x := hφ.2.sub hJi
  have hU : Integrable fun x : ℝ ↦
      ‖φ x‖ ^ p - (Icc (ρ / 2) ρ).indicator (fun _ ↦ κ * s ^ 2) x +
        (Icc (t - 2 * s * |t|) (t + 2 * s * |t|)).indicator (fun _ ↦ C * s ^ a) x :=
    hFJ.add hBi
  have hΨ : Integrable fun x : ℝ ↦ ‖zeroSpread φ t s x‖ ^ p :=
    hU.mono' (continuous_norm_rpow hp htype.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hbound x)
  refine ⟨⟨htype, hΨ⟩, ?_⟩
  have hmono := integral_mono hΨ hU hbound
  have hst : 0 ≤ s * |t| := mul_nonneg hs (abs_nonneg t)
  rw [integral_add hFJ hBi, integral_sub hφ.2 hJi,
    integral_indicator_const _ measurableSet_Icc, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith),
    smul_eq_mul, smul_eq_mul] at hmono
  calc lpMass p (zeroSpread φ t s)
      ≤ lpMass p φ - (ρ - ρ / 2) * (κ * s ^ 2) +
          (t + 2 * s * |t| - (t - 2 * s * |t|)) * (C * s ^ a) := hmono
    _ = lpMass p φ - ρ / 2 * (κ * s ^ 2) + 4 * s * |t| * (C * s ^ a) := by ring

/-- An admissible function with a zero of order `m ≥ 2` at a real point, `m p > 1`, is not a
minimizer: some `ψ_s` is admissible with strictly smaller mass. -/
theorem exists_admissible_lpMass_lt {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} (hφ : φ ∈ Admissible p)
    {t : ℝ} {m : ℕ} (hm : 2 ≤ m) (hzo : HasZeroOfOrder φ t m) (hmp : 1 < (m : ℝ) * p) :
    ∃ ψ ∈ Admissible p, lpMass p ψ < lpMass p φ := by
  obtain ⟨h0, h1⟩ := hzo.eq_zero_and_deriv_eq_zero hm
  have ht : t ≠ 0 := by
    rintro rfl
    rw [Complex.ofReal_zero, hφ.2] at h0
    exact one_ne_zero h0
  obtain ⟨κ, ρ, C, hκ, hρ, -, hb⟩ := exists_pointwise_bound hp hφ.1.1.1 hφ.2 ht hm hzo
  have ha : 0 < (m : ℝ) * p - 1 := by linarith
  have htend : Tendsto (fun s : ℝ ↦ 4 * |t| * C * s ^ ((m : ℝ) * p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto).const_mul (4 * |t| * C)
    rw [Real.zero_rpow ha.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hgain : 0 < ρ / 2 * κ := by positivity
  obtain ⟨s, hs, hs0, hs8⟩ := ((htend.eventually (gt_mem_nhds hgain)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  obtain ⟨hmem, hle⟩ := lpMass_zeroSpread_le hp hφ.1 hs0.le hρ.le (hb s hs0 hs8.le)
  refine ⟨zeroSpread φ t s, ⟨hmem, by rw [zeroSpread_zero s h0 h1, hφ.2]⟩, ?_⟩
  have hpow : s ^ ((m : ℝ) * p) = s ^ ((m : ℝ) * p - 1) * s := by
    rw [← Real.rpow_add_one hs0.ne', sub_add_cancel]
  rw [hpow] at hle
  have hs2 : 0 < s ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hs hs2]

end LiteratureMultiplicityAux

/-- The multiplicity bound `MultiplicityBoundInput p` ([BCOS, Lemma 3.2] in its corrected form)
holds for every `p > 0`: a zero of order `m ≥ 2` of an extremal function has `m p ≤ 1`. -/
theorem multiplicityBoundInput_holds : ∀ p : ℝ, 0 < p → MultiplicityBoundInput p := by
  intro p hp φ h t m hm hzo
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ψ, hψ, hψlt⟩ :=
    LiteratureMultiplicityAux.exists_admissible_lpMass_lt hp h.1 hm hzo hlt
  exact absurd (h.2 ψ hψ) (not_le.2 hψlt)

end PWExtremals
