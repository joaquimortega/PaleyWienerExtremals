/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Uniqueness
public import PWExtremals.Literature.PlancherelPolya
public import PWExtremals.Literature.Montel
public import PWExtremals.Proofs.CorrectionLimit

/-!
# Existence of an extremal function in `PW^p`, `p > 0`

Proof of the external input `ExtremalExistenceInput p` (`Uniqueness`; E. Levin and
D. S. Lubinsky, *`L_p` Christoffel functions, `L_p` universality, and Paley–Wiener spaces*,
J. Anal. Math. 125 (2015), 243–283; [BCOS, §2]) for every `p > 0`: the point-evaluation problem
`inf {∫_ℝ |f|^p : f ∈ PW^p, f(0) = 1}` has a minimizer.

1. The admissible class is not empty: `sinc(π z / k)^k` has exponential type `π`, takes the value
   `1` at `0` and is `O((1 + |x|)^{-k})` on `ℝ`, so its `p`-th power is integrable when
   `k p > 1` (`admissible_nonempty`).
2. Take admissible `f_n` whose masses tend to the infimum `m` of the masses. By the pointwise
   Plancherel–Pólya inequality `π |f(x)|^p ≤ 2 e^{p(π + 1)} ∫_ℝ |f|^p`, whose constant does not
   depend on `f` (`norm_ofReal_le_of_lpMass_le`), the `f_n` are uniformly bounded on `ℝ`, and by
   the Phragmén–Lindelöf bound `upperGrowth` they satisfy `|f_n(z)| ≤ K e^{π |Im z|}`
   (`norm_le_mul_exp`).
3. Montel's theorem (`montelInput_holds`) gives a subsequence converging locally uniformly to an
   entire `g` with `g(0) = 1` and the same bound, so `g` has exponential type at most `π`.
4. Fatou's lemma gives `∫_ℝ |g|^p ≤ m`, so `g` is admissible and minimizes the mass
   (`exists_admissible_lpMass_le`).

## Main results

* `LiteratureExistenceAux.admissible_nonempty`: the admissible class is not empty.
* `LiteratureExistenceAux.exists_admissible_lpMass_le`: the compactness step.
* `extremalExistenceInput_holds`: `ExtremalExistenceInput p` holds for every `p > 0`.
-/

@[expose] public noncomputable section

namespace PWExtremals.LiteratureExistenceAux

open MeasureTheory Complex Set Filter Topology

/-! ### An admissible function -/

/-- The function `z ↦ sinc(π z / k)^k`, of exponential type `π`, equal to `1` at the origin and
`O((1 + |x|)^{-k})` on `ℝ`. -/
def sincPow (k : ℕ) (z : ℂ) : ℂ := csinc (((Real.pi / k : ℝ) : ℂ) * z) ^ k

/-- `sincPow k` takes the value `1` at the origin. -/
theorem sincPow_zero (k : ℕ) : sincPow k 0 = 1 := by
  simp [sincPow, csinc, dslope_same, Complex.deriv_sin]

/-- `sincPow k` is entire of exponential type at most `π` for `k ≥ 1`. -/
theorem hasExpTypeLE_sincPow {k : ℕ} (hk : 0 < k) : HasExpTypeLE (sincPow k) Real.pi := by
  refine ⟨(hasExpTypeLE_csinc.1.comp (differentiable_id.const_mul _)).pow k, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hasExpTypeLE_csinc.2 (ε / Real.pi) (div_pos hε Real.pi_pos)
  refine ⟨C ^ k, fun z ↦ ?_⟩
  have hnorm : ‖((Real.pi / k : ℝ) : ℂ) * z‖ = Real.pi / k * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hC (((Real.pi / k : ℝ) : ℂ) * z)
  rw [hnorm] at h1
  calc ‖sincPow k z‖ = ‖csinc (((Real.pi / k : ℝ) : ℂ) * z)‖ ^ k := norm_pow _ _
    _ ≤ (C * Real.exp ((1 + ε / Real.pi) * (Real.pi / k * ‖z‖))) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ = C ^ k * Real.exp ((Real.pi + ε) * ‖z‖) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        field_simp

/-- `|sinc(a x)| ≤ (1 + 1/a) / (1 + |x|)` on the real line, for `a > 0`. -/
theorem norm_csinc_mul_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ‖csinc ((a * x : ℝ) : ℂ)‖ ≤ (1 + a⁻¹) * (1 + |x|)⁻¹ := by
  have h0 : 0 < 1 + |x| := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ h0, mul_add, mul_one]
  refine add_le_add (norm_csinc_ofReal_le_one _) ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using ha.le
  · have h1 := norm_csinc_ofReal_le_inv (mul_ne_zero ha.ne' hx)
    rw [abs_mul, abs_of_pos ha, mul_inv] at h1
    calc ‖csinc ((a * x : ℝ) : ℂ)‖ * |x| ≤ a⁻¹ * |x|⁻¹ * |x| := by gcongr
      _ = a⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hx), mul_one]

/-- `|sincPow k|^p` is integrable on `ℝ` when `k p > 1`. -/
theorem integrable_norm_sincPow_rpow {p : ℝ} (hp : 0 < p) {k : ℕ} (hk : 0 < k)
    (hkp : 1 < k * p) : Integrable fun x : ℝ ↦ ‖sincPow k (x : ℂ)‖ ^ p := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : 0 < Real.pi / k := div_pos Real.pi_pos hk'
  have hint : Integrable fun x : ℝ ↦
      (1 + (Real.pi / k)⁻¹) ^ (k * p : ℝ) * (1 + ‖x‖) ^ (-(k * p : ℝ)) :=
    (integrable_one_add_norm (by simpa using hkp)).const_mul _
  refine hint.mono'
    (continuous_norm_rpow hp (hasExpTypeLE_sincPow hk).1.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have h1 : ‖sincPow k (x : ℂ)‖ = ‖csinc ((Real.pi / k * x : ℝ) : ℂ)‖ ^ k := by
    rw [sincPow, norm_pow, Complex.ofReal_mul]
  have h3 : 0 < 1 + |x| := by positivity
  calc ‖sincPow k (x : ℂ)‖ ^ p = ‖csinc ((Real.pi / k * x : ℝ) : ℂ)‖ ^ (k * p : ℝ) := by
        rw [h1, Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]
    _ ≤ ((1 + (Real.pi / k)⁻¹) * (1 + |x|)⁻¹) ^ (k * p : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_csinc_mul_le ha x) (by positivity)
    _ = (1 + (Real.pi / k)⁻¹) ^ (k * p : ℝ) * (1 + ‖x‖) ^ (-(k * p : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow h3.le,
          Real.norm_eq_abs, Real.rpow_neg h3.le]

/-- The admissible class `{f ∈ PW^p : f(0) = 1}` is not empty for `p > 0`: it contains
`sinc(π z / k)^k` as soon as `k p > 1`. -/
theorem admissible_nonempty {p : ℝ} (hp : 0 < p) : (Admissible p).Nonempty := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / p)
  have hk0 : 0 < k := by
    have h : (0 : ℝ) < k := (one_div_pos.2 hp).trans hk
    exact_mod_cast h
  have hkp : 1 < k * p := by rwa [div_lt_iff₀ hp] at hk
  exact ⟨sincPow k, ⟨hasExpTypeLE_sincPow hk0, integrable_norm_sincPow_rpow hp hk0 hkp⟩,
    sincPow_zero k⟩

/-! ### Uniform bounds in terms of the mass -/

/-- The pointwise Plancherel–Pólya bound with a constant depending only on `p` and on a bound
for the mass: `|f(x)| ≤ (2 e^{p(π + 1)} M / π)^{1/p}` for `f ∈ PW^p` with `∫_ℝ |f|^p ≤ M`. -/
theorem norm_ofReal_le_of_lpMass_le {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : f ∈ PW p) {M : ℝ}
    (hM : lpMass p f ≤ M) (x : ℝ) :
    ‖f x‖ ≤ (2 * (Real.exp (p * (Real.pi + 1)) * M) / Real.pi) ^ p⁻¹ := by
  obtain ⟨C, hC⟩ := hf.1.2 1 one_pos
  have h1 : ‖f x‖ ^ p ≤ 2 * (Real.exp (p * (Real.pi + 1)) * M) / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    refine (LiteraturePlancherelPolyaAux.norm_rpow_mul_pi_le hf.1.1 hC (by positivity)
      (HasExpTypeLE.const_nonneg hC) hf.2 hp x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le) zero_le_two
  calc ‖f x‖ = (‖f x‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hp.ne').symm
    _ ≤ (2 * (Real.exp (p * (Real.pi + 1)) * M) / Real.pi) ^ p⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (inv_nonneg.2 hp.le)

/-- The Phragmén–Lindelöf bound with a constant: an entire function of exponential type at most
`π` bounded by `K > 0` on `ℝ` satisfies `|f(z)| ≤ K e^{π |Im z|}`. -/
theorem norm_le_mul_exp {f : ℂ → ℂ} (hf : HasExpTypeLE f Real.pi) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x : ℝ, ‖f x‖ ≤ K) (z : ℂ) : ‖f z‖ ≤ K * Real.exp (Real.pi * |z.im|) := by
  have hb' : ∀ x : ℝ, ‖((K⁻¹ : ℝ) : ℂ) * f x‖ ≤ 1 := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hK.le),
      inv_mul_le_iff₀ hK, mul_one]
    exact hb x
  have h := upperGrowth (fun w ↦ ((K⁻¹ : ℝ) : ℂ) * f w) (hf.const_mul _) hb' z
  rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hK.le),
    inv_mul_le_iff₀ hK] at h

/-- An entire function with `|g(z)| ≤ K e^{π |Im z|}` has exponential type at most `π`. -/
theorem hasExpTypeLE_of_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ z, ‖g z‖ ≤ K * Real.exp (Real.pi * |z.im|)) : HasExpTypeLE g Real.pi := by
  refine ⟨hg, fun ε hε ↦ ⟨K, fun z ↦ (hb z).trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have h1 := Complex.abs_im_le_norm z
  nlinarith [Real.pi_pos, norm_nonneg z]

/-! ### The compactness step -/

/-- The compactness step: if `f_n` are admissible and their masses tend to `m`, there is an
admissible `g` with `∫_ℝ |g|^p ≤ m`. The `f_n` are uniformly bounded by `K e^{π |Im z|}`
(Plancherel–Pólya and Phragmén–Lindelöf), a subsequence converges locally uniformly to an entire
`g` (Montel), and Fatou's lemma bounds the mass of `g`. -/
theorem exists_admissible_lpMass_le {p : ℝ} (hp : 0 < p) {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, f n ∈ Admissible p) {m : ℝ}
    (hm : Tendsto (fun n ↦ lpMass p (f n)) atTop (𝓝 m)) :
    ∃ g ∈ Admissible p, lpMass p g ≤ m := by
  obtain ⟨M, hM⟩ := hm.bddAbove_range
  have hM' : ∀ n, lpMass p (f n) ≤ M := fun n ↦ hM (mem_range_self n)
  set K : ℝ := max ((2 * (Real.exp (p * (Real.pi + 1)) * M) / Real.pi) ^ p⁻¹) 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  have hbound : ∀ n z, ‖f n z‖ ≤ K * Real.exp (Real.pi * |z.im|) := fun n z ↦
    norm_le_mul_exp (hf n).1.1 hK (fun x ↦
      (norm_ofReal_le_of_lpMass_le hp (hf n).1 (hM' n) x).trans (le_max_left _ _)) z
  -- Montel
  have hB : Continuous fun z : ℂ ↦ K * Real.exp (Real.pi * |z.im|) := by fun_prop
  obtain ⟨ψ, g, hψ, hlim⟩ := montelInput_holds f _ hB (fun n ↦ (hf n).1.1.1) hbound
  have hg : Differentiable ℂ g := by
    rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.2 hlim).differentiableOn
      (Eventually.of_forall fun k ↦ (hf (ψ k)).1.1.1.differentiableOn) isOpen_univ
  have hpt : ∀ z, Tendsto (fun k ↦ f (ψ k) z) atTop (𝓝 (g z)) := fun z ↦
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hlim) {z} isCompact_singleton).tendsto_at
      (mem_singleton z)
  have hgb : ∀ z, ‖g z‖ ≤ K * Real.exp (Real.pi * |z.im|) := fun z ↦
    le_of_tendsto' (hpt z).norm fun k ↦ hbound (ψ k) z
  have hg0 : g 0 = 1 := by
    refine tendsto_nhds_unique (hpt 0) ?_
    simp only [fun k ↦ (hf (ψ k)).2]
    exact tendsto_const_nhds
  -- Fatou
  have hnn : ∀ (h : ℂ → ℂ), 0 ≤ᵐ[volume] fun x : ℝ ↦ ‖h (x : ℂ)‖ ^ p := fun h ↦
    Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hFm : ∀ k, Measurable fun x : ℝ ↦ ENNReal.ofReal (‖f (ψ k) (x : ℂ)‖ ^ p) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (continuous_norm_rpow hp (hf (ψ k)).1.1.1.continuous).measurable
  have hFlim : ∀ x : ℝ, liminf (fun k ↦ ENNReal.ofReal (‖f (ψ k) (x : ℂ)‖ ^ p)) atTop =
      ENNReal.ofReal (‖g (x : ℂ)‖ ^ p) := fun x ↦
    (ENNReal.tendsto_ofReal ((hpt x).norm.rpow_const (Or.inr hp.le))).liminf_eq
  have hFint : ∀ k, ∫⁻ x : ℝ, ENNReal.ofReal (‖f (ψ k) (x : ℂ)‖ ^ p) =
      ENNReal.ofReal (lpMass p (f (ψ k))) := fun k ↦ by
    rw [lpMass, ofReal_integral_eq_lintegral_ofReal (hf (ψ k)).1.2 (hnn _)]
  have hliminf : liminf (fun k ↦ ENNReal.ofReal (lpMass p (f (ψ k)))) atTop =
      ENNReal.ofReal m :=
    (ENNReal.tendsto_ofReal (hm.comp hψ.tendsto_atTop)).liminf_eq
  have hfatou := lintegral_liminf_le (μ := volume) (u := atTop) hFm
  simp only [hFlim, hFint, hliminf] at hfatou
  have hint : Integrable fun x : ℝ ↦ ‖g (x : ℂ)‖ ^ p := by
    refine ⟨(continuous_norm_rpow hp hg.continuous).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hnn g)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hm0 : 0 ≤ m := ge_of_tendsto' hm fun n ↦ lpMass_nonneg _ _
  refine ⟨g, ⟨⟨hasExpTypeLE_of_bound hg hK.le hgb, hint⟩, hg0⟩, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hm0, lpMass,
    ofReal_integral_eq_lintegral_ofReal hint (hnn g)]
  exact hfatou

end PWExtremals.LiteratureExistenceAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology LiteratureExistenceAux

/-- Existence of an extremal function, `ExtremalExistenceInput p`, holds for every `p > 0`
(Levin–Lubinsky; [BCOS, §2]). Proof: the set of masses of the admissible functions is not empty
(`admissible_nonempty`) and bounded below by `0`; a minimizing sequence has, by
`exists_admissible_lpMass_le` (Plancherel–Pólya, Phragmén–Lindelöf, Montel, Fatou), an
admissible limit whose mass is at most the infimum. -/
theorem extremalExistenceInput_holds : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p := by
  intro p hp
  have hne : (lpMass p '' Admissible p).Nonempty := (admissible_nonempty hp).image _
  have hbdd : BddBelow (lpMass p '' Admissible p) :=
    ⟨0, by rintro _ ⟨f, -, rfl⟩; exact lpMass_nonneg p f⟩
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose f hf hfu using hmem
  have hm : Tendsto (fun n ↦ lpMass p (f n)) atTop (𝓝 (sInf (lpMass p '' Admissible p))) := by
    simpa only [hfu] using hu
  obtain ⟨g, hg, hle⟩ := exists_admissible_lpMass_le hp hf hm
  exact ⟨g, hg, fun h hh ↦ hle.trans (csInf_le hbdd (mem_image_of_mem _ hh))⟩

end PWExtremals
