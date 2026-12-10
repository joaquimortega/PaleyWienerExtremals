/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.LocalMaximal
public import PWExtremals.TailEstimate

/-!
# Proofs for `LocalMaximal`: Lemma 2.2 and the local bounds (2.5), (2.6)

* `peetreHolder`: the real-variable core of Lemma 2.2 for `1 ≤ p` (Hölder's inequality with the
  weight `(1 + |x - t|)^{-2}`, of total mass `2`).
* `peetreBounded`: Lemma 2.2 for bounded `f ∈ PW^p`, conditional on `ReproducingInput`
  (Schwartz decay of the kernel, then `peetreBootstrap` or `peetreHolder`); `peetre` adds
  `PlancherelPolyaInput`.
* `localBound`: estimate (2.5) for extremal functions, conditional on `ReproducingInput` and
  `BernsteinInput` (through `TailEstimate.tailBound`).
* `localHolder_of`: estimate (2.6) for every real `x`, from (2.5) alone.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology SchwartzMap

/-- The weight `(1 + |x - t|)^{-r}`, `1 < r`, is integrable in `t`. -/
theorem integrable_one_add_abs_sub_rpow_neg {r : ℝ} (hr : 1 < r) (x : ℝ) :
    Integrable fun t : ℝ ↦ (1 + |x - t|) ^ (-r) := by
  have h : Integrable fun s : ℝ ↦ (1 + ‖s‖) ^ (-r) :=
    integrable_one_add_norm (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_left x

/-- The weight `t ↦ (1 + |x - t|)^a` is continuous. -/
theorem continuous_one_add_abs_sub_rpow (x a : ℝ) :
    Continuous fun t : ℝ ↦ (1 + |x - t|) ^ a :=
  Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity)

/-- For `0 ≤ b`, `(1 + |x - t|)^{-b} ≤ 1`. -/
theorem one_add_abs_sub_rpow_neg_le_one {b : ℝ} (hb : 0 ≤ b) (x t : ℝ) :
    (1 + |x - t|) ^ (-b) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (x - t)]) (by linarith)

/-- A Schwartz function on `ℝ` decays like `(1 + |s|)^{-a}` for every real `a`. -/
theorem exists_norm_le_one_add_abs_rpow_neg (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, ‖f s‖ ≤ C * (1 + |s|) ^ (-a) := by
  set k : ℕ := ⌈a⌉₊
  set C : ℝ := 2 ^ (k, 0).1 * ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hk : ∀ s : ℝ, (1 + |s|) ^ k * ‖f s‖ ≤ C := fun s ↦ by
    have := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f s
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hC : 0 ≤ C := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hk 0)
  refine ⟨C, hC, fun s ↦ ?_⟩
  have hs : 0 < 1 + |s| := by positivity
  have hs1 : 1 ≤ 1 + |s| := by linarith [abs_nonneg s]
  calc ‖f s‖ ≤ C / (1 + |s|) ^ k := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hk s
    _ = C * (1 + |s|) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg hs.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ C * (1 + |s|) ^ (-a) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith [Nat.le_ceil a])) hC

/-- Step A of the proof of Lemma 2.2: a Schwartz function and its derivative are both bounded
by `K (1 + |s|)^{-a}`. -/
theorem exists_kernel_decay (η : 𝓢(ℝ, ℂ)) (a : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ s : ℝ, ‖η s‖ ≤ K * (1 + |s|) ^ (-a) ∧
      ‖deriv (⇑η) s‖ ≤ K * (1 + |s|) ^ (-a) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_le_one_add_abs_rpow_neg η a
  obtain ⟨C₂, -, h₂⟩ := exists_norm_le_one_add_abs_rpow_neg
    (SchwartzMap.derivCLM ℝ ℂ η) a
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun s ↦ ⟨?_, ?_⟩⟩
  · exact (h₁ s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [← SchwartzMap.derivCLM_apply ℝ]
    exact (h₂ s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Step B of the proof of Lemma 2.2: if `‖κ s‖ ≤ K (1 + |s|)^{-a}` then
`‖∫ κ(x - t) f(t) dt‖ ≤ K ∫ |f(t)| (1 + |x - t|)^{-a} dt`, provided the right side is
integrable. -/
theorem norm_integral_kernel_mul_le {κ : ℝ → ℂ} {f : ℂ → ℂ} {K a x : ℝ}
    (hκ : ∀ s, ‖κ s‖ ≤ K * (1 + |s|) ^ (-a))
    (hint : Integrable fun t : ℝ ↦ ‖f t‖ * (1 + |x - t|) ^ (-a)) :
    ‖∫ t : ℝ, κ (x - t) * f t‖ ≤ K * ∫ t : ℝ, ‖f t‖ * (1 + |x - t|) ^ (-a) := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul K) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  calc ‖κ (x - t)‖ * ‖f t‖ ≤ K * (1 + |x - t|) ^ (-a) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right (hκ _) (norm_nonneg _)
    _ = K * (‖f t‖ * (1 + |x - t|) ^ (-a)) := by ring

/-- For `f ∈ PW^p` and `b ≥ 0`, `t ↦ |f(t)|^p (1 + |y - t|)^{-b}` is integrable. -/
theorem integrable_norm_rpow_mul_weight {p b : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) (hb : 0 ≤ b)
    (y : ℝ) : Integrable fun t : ℝ ↦ ‖f t‖ ^ p * (1 + |y - t|) ^ (-b) :=
  hf.2.mul_bdd (continuous_one_add_abs_sub_rpow y _).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact one_add_abs_sub_rpow_neg_le_one hb y t)

/-- For `f ∈ PW^p` bounded by `M` on `ℝ`, `p ≤ 1` and `b ≥ 0`,
`t ↦ |f(t)| (1 + |y - t|)^{-b}` is integrable (`|f| ≤ M^{1-p} |f|^p`). -/
theorem integrable_norm_mul_weight_of_le_one {p b M : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p)
    (hp1 : p ≤ 1) (hb : 0 ≤ b) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (y : ℝ) :
    Integrable fun t : ℝ ↦ ‖f t‖ * (1 + |y - t|) ^ (-b) := by
  refine ((integrable_norm_rpow_mul_weight hf hb y).const_mul (M ^ (1 - p))).mono'
    (((hf.1.1.continuous.comp continuous_ofReal).norm).mul
      (continuous_one_add_abs_sub_rpow y _)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have hw := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + |y - t| by positivity) (-b)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hw)]
  have h1 : ‖f t‖ ≤ ‖f t‖ ^ p * M ^ (1 - p) := by
    calc ‖f t‖ = ‖f t‖ ^ p * ‖f t‖ ^ (1 - p) := by
          rw [← Real.rpow_add' (norm_nonneg _) (by norm_num), add_sub_cancel, Real.rpow_one]
      _ ≤ ‖f t‖ ^ p * M ^ (1 - p) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hM t) (by linarith))
          (Real.rpow_nonneg (norm_nonneg _) _)
  calc ‖f t‖ * (1 + |y - t|) ^ (-b) ≤ ‖f t‖ ^ p * M ^ (1 - p) * (1 + |y - t|) ^ (-b) :=
        mul_le_mul_of_nonneg_right h1 hw
    _ = M ^ (1 - p) * (‖f t‖ ^ p * (1 + |y - t|) ^ (-b)) := by ring

/-- For `f` entire and bounded by `M` on `ℝ` and `1 < r`, `t ↦ |f(t)| (1 + |y - t|)^{-r}` is
integrable. -/
theorem integrable_norm_mul_weight_of_bdd {r M : ℝ} {f : ℂ → ℂ} (hfc : Continuous f)
    (hr : 1 < r) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (y : ℝ) :
    Integrable fun t : ℝ ↦ ‖f t‖ * (1 + |y - t|) ^ (-r) :=
  (integrable_one_add_abs_sub_rpow_neg hr y).bdd_mul
    ((hfc.comp continuous_ofReal).norm).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by rw [norm_norm]; exact hM t)


/-- `∫ (1 + |x - t|)^{-2} dt = 2`. -/
theorem integral_one_add_abs_sub_rpow_neg_two (x : ℝ) :
    ∫ t : ℝ, (1 + |x - t|) ^ (-(2 : ℝ)) = 2 := by
  rw [integral_sub_left_eq_self (fun s : ℝ ↦ (1 + |s|) ^ (-(2 : ℝ))) volume x,
    integral_comp_abs (f := fun s : ℝ ↦ (1 + s) ^ (-(2 : ℝ)))]
  have hint : IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-(2 : ℝ))) (Ioi 0) := by
    have h := (integrable_one_add_abs_sub_rpow_neg (r := 2) one_lt_two 0).integrableOn
      (s := Ioi 0)
    refine h.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos (show (0 : ℝ) < s from hs)]
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -(1 + s)⁻¹)
      ((1 + s) ^ (-(2 : ℝ))) s := by
    intro s hs
    have hs1 : (0 : ℝ) < 1 + s := by have : (0 : ℝ) ≤ s := hs; positivity
    have := (((hasDerivAt_id' s).const_add 1).inv hs1.ne').neg
    refine this.congr_deriv ?_
    rw [Real.rpow_neg hs1.le, Real.rpow_two]
    ring
  have hlim : Tendsto (fun s : ℝ ↦ -(1 + s)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 + s) atTop atTop :=
      tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim]
  norm_num


/-- The real-variable core of Lemma 2.2 for `1 ≤ p`: Hölder's inequality with the weight
`(1 + |x - t|)^{-2}` of total mass `2`. -/
theorem peetreHolder : PeetreHolderStatement := by
  intro p N K hp hN hK g h hg hg0 hint hh0 hh x
  have hw0 : ∀ t : ℝ, 0 < 1 + |x - t| := fun t ↦ by positivity
  have hw1 : ∀ t : ℝ, 1 ≤ 1 + |x - t| := fun t ↦ by linarith [abs_nonneg (x - t)]
  have hwc : ∀ a : ℝ, Continuous fun t : ℝ ↦ (1 + |x - t|) ^ a := fun a ↦
    Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (hw0 t).ne'
  have hI0 : 0 ≤ ∫ t, g t ^ p * (1 + |x - t|) ^ (-N) := integral_nonneg fun t ↦
    mul_nonneg (Real.rpow_nonneg (hg0 t) _) (Real.rpow_nonneg (hw0 t).le _)
  rcases hp.eq_or_lt with rfl | hp1
  · -- `p = 1`: monotonicity of the weight
    have hint1 : Integrable fun t ↦ g t * (1 + |x - t|) ^ (-N) := by
      simpa only [Real.rpow_one] using hint x
    have hmono : ∫ t, g t * (1 + |x - t|) ^ (-(N / 1 + 2)) ≤
        ∫ t, g t * (1 + |x - t|) ^ (-N) :=
      integral_mono_of_nonneg (Eventually.of_forall fun t ↦
          mul_nonneg (hg0 t) (Real.rpow_nonneg (hw0 t).le _)) hint1
        (Eventually.of_forall fun t ↦ mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hw1 t) (by linarith)) (hg0 t))
    have hI0' : 0 ≤ ∫ t, g t * (1 + |x - t|) ^ (-N) := by simpa only [Real.rpow_one] using hI0
    simp only [Real.rpow_one]
    calc h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / 1 + 2)) := hh x
      _ ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-N) := mul_le_mul_of_nonneg_left hmono hK
      _ ≤ 2 * K * ∫ t, g t * (1 + |x - t|) ^ (-N) := by nlinarith
  · -- `1 < p`: Hölder
    set q : ℝ := p.conjExponent
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
    have hp0 : 0 < p := by linarith
    have hq0 : 0 < q := hpq.symm.left_pos
    have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    set F : ℝ → ℝ := fun t ↦ g t * (1 + |x - t|) ^ (-((N + 2) / p))
    set G : ℝ → ℝ := fun t ↦ (1 + |x - t|) ^ (-(2 / q))
    have hF0 : ∀ t, 0 ≤ F t := fun t ↦ mul_nonneg (hg0 t) (Real.rpow_nonneg (hw0 t).le _)
    have hG0 : ∀ t, 0 ≤ G t := fun t ↦ Real.rpow_nonneg (hw0 t).le _
    have hFG : ∀ t, F t * G t = g t * (1 + |x - t|) ^ (-(N / p + 2)) := fun t ↦ by
      simp only [F, G]
      rw [mul_assoc, ← Real.rpow_add (hw0 t)]
      congr 2
      have : (N + 2) / p + 2 / q = N / p + 2 * (p⁻¹ + q⁻¹) := by ring
      linarith [this, hinv]
    have hFp : ∀ t, F t ^ p = g t ^ p * (1 + |x - t|) ^ (-(N + 2)) := fun t ↦ by
      simp only [F]
      rw [Real.mul_rpow (hg0 t) (Real.rpow_nonneg (hw0 t).le _), ← Real.rpow_mul (hw0 t).le]
      congr 2
      field_simp
    have hGq : ∀ t, G t ^ q = (1 + |x - t|) ^ (-(2 : ℝ)) := fun t ↦ by
      simp only [G]
      rw [← Real.rpow_mul (hw0 t).le]
      congr 1
      field_simp
    have hFpi : Integrable fun t ↦ F t ^ p := by
      simp only [hFp]
      refine (hint x).mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact ((hg.rpow_const fun t ↦ Or.inr hp0.le).mul (hwc _)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hg0 t) _)
          (Real.rpow_nonneg (hw0 t).le _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (hw1 t) (by linarith)) (Real.rpow_nonneg (hg0 t) _)
    have hGqi : Integrable fun t ↦ G t ^ q := by
      simp only [hGq]
      exact integrable_one_add_abs_sub_rpow_neg one_lt_two x
    have hFm : MemLp F (ENNReal.ofReal p) := by
      refine (integrable_norm_rpow_iff (f := F) (hg.mul (hwc _)).aestronglyMeasurable
        (by simpa using hp0) ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal hp0.le]
      exact hFpi.congr (Eventually.of_forall fun t ↦ by simp only [Real.norm_of_nonneg (hF0 t)])
    have hGm : MemLp G (ENNReal.ofReal q) := by
      refine (integrable_norm_rpow_iff (f := G) (hwc _).aestronglyMeasurable
        (by simpa using hq0) ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal hq0.le]
      exact hGqi.congr (Eventually.of_forall fun t ↦ by simp only [Real.norm_of_nonneg (hG0 t)])
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hF0)
      (Eventually.of_forall hG0) hFm hGm
    set I : ℝ := ∫ t, g t ^ p * (1 + |x - t|) ^ (-N)
    have hFpI : ∫ t, F t ^ p ≤ I :=
      integral_mono_of_nonneg (Eventually.of_forall fun t ↦ Real.rpow_nonneg (hF0 t) _)
        (hint x) (Eventually.of_forall fun t ↦ by
          change F t ^ p ≤ _
          rw [hFp]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (hw1 t) (by linarith))
            (Real.rpow_nonneg (hg0 t) _))
    have hGq2 : ∫ t, G t ^ q = 2 := by
      simp only [hGq]
      exact integral_one_add_abs_sub_rpow_neg_two x
    have hkey : ∫ t, g t * (1 + |x - t|) ^ (-(N / p + 2)) ≤ I ^ (1 / p) * 2 ^ (1 / q) := by
      rw [← integral_congr_ae (Eventually.of_forall hFG), ← hGq2]
      refine hhold.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by
        rw [hGq2]; norm_num) _))
      exact Real.rpow_le_rpow (integral_nonneg fun t ↦ Real.rpow_nonneg (hF0 t) _) hFpI
        (by positivity)
    have hhx : h x ≤ K * (I ^ (1 / p) * 2 ^ (1 / q)) :=
      (hh x).trans (mul_le_mul_of_nonneg_left hkey hK)
    calc h x ^ p ≤ (K * (I ^ (1 / p) * 2 ^ (1 / q))) ^ p :=
          Real.rpow_le_rpow (hh0 x) hhx hp0.le
      _ = K ^ p * I * 2 ^ (p - 1) := by
          rw [Real.mul_rpow hK (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hI0, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hp0.ne',
            Real.rpow_one, ← hpq.div_conj_eq_sub_one]
          ring_nf
      _ ≤ K ^ p * I * 2 ^ p := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
          (mul_nonneg (Real.rpow_nonneg hK _) hI0)
      _ = (2 * K) ^ p * I := by rw [Real.mul_rpow zero_le_two hK]; ring

/-- Lemma 2.2 for functions bounded on `ℝ`, conditional on the reproducing formula: Schwartz
decay of the kernel (step A), the pointwise bound (step B) and the real-variable cores
`peetreBootstrap` (`p < 1`) and `peetreHolder` (`p ≥ 1`). -/
theorem peetreBounded {p N : ℝ} (hp : 0 < p) (hN : 0 < N) (hR : ReproducingInput) :
    PeetreBoundedStatement p N := by
  obtain ⟨η, hη⟩ := hR
  rcases lt_or_ge p 1 with hp1 | hp1
  · obtain ⟨K, hK0, hK⟩ := exists_kernel_decay η (N / p)
    refine ⟨2 * K, fun f hf hfM x ↦ ?_⟩
    obtain ⟨M, hM⟩ := hfM
    have hNp : 0 ≤ N / p := by positivity
    have hint' := integrable_norm_mul_weight_of_le_one hf hp1.le hNp hM
    have hg : ∀ y : ℝ, ‖f y‖ ≤ K * ∫ t : ℝ, ‖f t‖ * (1 + |y - t|) ^ (-(N / p)) := fun y ↦ by
      rw [(hη p hp f hf y).1]
      exact norm_integral_kernel_mul_le (fun s ↦ (hK s).1) (hint' y)
    have hd : ∀ y : ℝ, ‖deriv f y‖ ≤ K * ∫ t : ℝ, ‖f t‖ * (1 + |y - t|) ^ (-(N / p)) :=
      fun y ↦ by
        rw [(hη p hp f hf y).2]
        exact norm_integral_kernel_mul_le (fun s ↦ (hK s).2) (hint' y)
    have hbdd : BddAbove (range fun t : ℝ ↦ ‖f t‖) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
    have hint := integrable_norm_rpow_mul_weight hf hN.le
    have h1 := peetreBootstrap p N K hp hp1 hN.le hK0 (fun t ↦ ‖f t‖) (fun t ↦ ‖f t‖)
      (fun _ ↦ norm_nonneg _) hbdd hint hg (fun _ ↦ norm_nonneg _) hg x
    have h2 := peetreBootstrap p N K hp hp1 hN.le hK0 (fun t ↦ ‖f t‖) (fun t ↦ ‖deriv f t‖)
      (fun _ ↦ norm_nonneg _) hbdd hint hg (fun _ ↦ norm_nonneg _) hd x
    change ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤ 2 * K * ∫ t : ℝ, ‖f t‖ ^ p * (1 + |x - t|) ^ (-N)
    linarith
  · obtain ⟨K, hK0, hK⟩ := exists_kernel_decay η (N / p + 2)
    refine ⟨2 * (2 * K) ^ p, fun f hf hfM x ↦ ?_⟩
    obtain ⟨M, hM⟩ := hfM
    have hr : 1 < N / p + 2 := by linarith [show 0 ≤ N / p by positivity]
    have hint' := integrable_norm_mul_weight_of_bdd hf.1.1.continuous hr hM
    have hg : ∀ y : ℝ, ‖f y‖ ≤ K * ∫ t : ℝ, ‖f t‖ * (1 + |y - t|) ^ (-(N / p + 2)) :=
      fun y ↦ by
        rw [(hη p hp f hf y).1]
        exact norm_integral_kernel_mul_le (fun s ↦ (hK s).1) (hint' y)
    have hd : ∀ y : ℝ, ‖deriv f y‖ ≤ K * ∫ t : ℝ, ‖f t‖ * (1 + |y - t|) ^ (-(N / p + 2)) :=
      fun y ↦ by
        rw [(hη p hp f hf y).2]
        exact norm_integral_kernel_mul_le (fun s ↦ (hK s).2) (hint' y)
    have hgc : Continuous fun t : ℝ ↦ ‖f t‖ := (hf.1.1.continuous.comp continuous_ofReal).norm
    have hint := integrable_norm_rpow_mul_weight hf hN.le
    have h1 := peetreHolder p N K hp1 hN.le hK0 (fun t ↦ ‖f t‖) (fun t ↦ ‖f t‖) hgc
      (fun _ ↦ norm_nonneg _) hint (fun _ ↦ norm_nonneg _) hg x
    have h2 := peetreHolder p N K hp1 hN.le hK0 (fun t ↦ ‖f t‖) (fun t ↦ ‖deriv f t‖) hgc
      (fun _ ↦ norm_nonneg _) hint (fun _ ↦ norm_nonneg _) hd x
    change ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤
      2 * (2 * K) ^ p * ∫ t : ℝ, ‖f t‖ ^ p * (1 + |x - t|) ^ (-N)
    linarith

/-- Lemma 2.2 (`u:lem:local`, (2.2)) for every `f ∈ PW^p`, conditional on the reproducing
formula and the Plancherel–Pólya theorem. -/
theorem peetre {p N : ℝ} (hp : 0 < p) (hN : 0 < N) (hR : ReproducingInput)
    (hPP : PlancherelPolyaInput) : PeetreStatement p N :=
  peetre_of_bounded hp hPP (peetreBounded hp hN hR)

/-- Estimate (2.5) (`u:eq:local`) for every extremal function, conditional on the reproducing
formula and Bernstein's inequality (through the tail bound of Lemma 2.1). -/
theorem localBound {p : ℝ} (hp : 0 < p) (hR : ReproducingInput) (hB : BernsteinInput) :
    LocalBoundStatement p := fun _ h ↦
  localBound_of hp (peetreBounded hp two_pos hR) (tailBound hp hB h) h

/-! ### Estimate (2.6) -/

/-- For `0 ≤ p ≤ 1` and `a, b ≥ 0`, `|a^p - b^p| ≤ |a - b|^p`. -/
theorem abs_rpow_sub_rpow_le_abs_sub_rpow {p a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hba)
  have h1 : a ^ p ≤ (a - b) ^ p + b ^ p := by
    simpa using Real.rpow_add_le_add_rpow (sub_nonneg.2 hba) hb hp0 hp1
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hba hp0)), abs_of_nonneg (sub_nonneg.2 hba)]
  linarith

/-- The tangent-line inequality for `t ↦ t^p`, `p ≥ 1`: for `0 ≤ b ≤ a`,
`a^p - b^p ≤ p a^{p-1} (a - b)` (Bernoulli's inequality). -/
theorem rpow_sub_rpow_le_mul_of_le {p a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hp : 1 ≤ p) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  rcases (hb.trans hba).eq_or_lt with ha | ha
  · have hb0 : b = 0 := le_antisymm (ha ▸ hba) hb
    subst hb0
    rw [← ha]
    simp
  have hs : -1 ≤ b / a - 1 := by have := div_nonneg hb ha.le; linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  rw [add_sub_cancel, Real.div_rpow hb ha.le] at hbern
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have h1 : a ^ p + p * (a ^ p * (b / a - 1)) ≤ b ^ p := by
    have := mul_le_mul_of_nonneg_left hbern hap.le
    rw [mul_div_cancel₀ _ hap.ne'] at this
    linarith
  have h2 : a ^ p * (b / a - 1) = -(a ^ (p - 1) * (a - b)) := by
    rw [Real.rpow_sub_one ha.ne']
    field_simp
    ring
  rw [h2] at h1
  linarith

/-- For `p ≥ 1` and `0 ≤ a, b ≤ S`, `|a^p - b^p| ≤ p S^{p-1} |a - b|`. -/
theorem abs_rpow_sub_rpow_le_mul {p a b S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haS : a ≤ S)
    (hbS : b ≤ S) (hp : 1 ≤ p) : |a ^ p - b ^ p| ≤ p * S ^ (p - 1) * |a - b| := by
  wlog hba : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha hbS haS (le_of_not_ge hba)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb hba (by linarith))),
    abs_of_nonneg (sub_nonneg.2 hba)]
  refine (rpow_sub_rpow_le_mul_of_le hb hba hp).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ha haS (by linarith)) (by linarith)) (sub_nonneg.2 hba)

/-- If `0 ≤ a`, `0 < p` and `a^p ≤ B`, then `a ≤ B^{1/p}`. -/
theorem le_rpow_one_div_of_rpow_le {p a B : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (h : a ^ p ≤ B) :
    a ≤ B ^ (1 / p) :=
  calc a = (a ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul ha, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ B ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h (by positivity)

/-- Estimate (2.6) (`eq:local-holder`) for every real `x`, from the local bound (2.5): on the
window `|s| ≤ 1` both `|φ(x+s)|^p` and `|φ'(x+s)|^p` are `≤ 2C/(1+|x|)`; then the mean value
inequality and `|a^p - b^p| ≤ |a-b|^p` (`p ≤ 1`) or `≤ p S^{p-1}|a-b|` (`p > 1`). -/
theorem localHolder_of {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ)
    (hL : LocalBound p φ) : LocalHolderStatement p φ := by
  obtain ⟨C, hC⟩ := hL
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [abs_zero, add_zero, div_one] at h0
    have := Real.rpow_nonneg (norm_nonneg (φ ((0 : ℝ) : ℂ))) p
    have := Real.rpow_nonneg (norm_nonneg (deriv φ ((0 : ℝ) : ℂ))) p
    linarith
  -- the bounds on the unit window around `x`
  have hloc : ∀ x s : ℝ, |s| ≤ 1 → ‖φ ((x + s : ℝ) : ℂ)‖ ^ p ≤ 2 * C / (1 + |x|) ∧
      ‖deriv φ ((x + s : ℝ) : ℂ)‖ ^ p ≤ 2 * C / (1 + |x|) := fun x s hs ↦ by
    have hxs : C / (1 + |x + s|) ≤ 2 * C / (1 + |x|) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : |x| ≤ |x + s| + |s| := by
        calc |x| = |(x + s) - s| := by ring_nf
          _ ≤ |x + s| + |s| := abs_sub _ _
      nlinarith [abs_nonneg (x + s)]
    have h1 := hC (x + s)
    have h2 := Real.rpow_nonneg (norm_nonneg (φ ((x + s : ℝ) : ℂ))) p
    have h3 := Real.rpow_nonneg (norm_nonneg (deriv φ ((x + s : ℝ) : ℂ))) p
    constructor <;> linarith
  -- the mean value inequality on the window
  have hlip : ∀ x u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      ‖φ ((x + u : ℝ) : ℂ) - φ ((x + v : ℝ) : ℂ)‖ ≤ (2 * C / (1 + |x|)) ^ (1 / p) * |u - v| := by
    intro x u v hu hv
    have hmem : ∀ s : ℝ, |s| ≤ 1 → x + s ∈ Icc (x - 1) (x + 1) := fun s hs ↦
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ ↦ φ y)
      (f' := fun y : ℝ ↦ deriv φ y) (s := Icc (x - 1) (x + 1)) (x := x + v) (y := x + u)
      (C := (2 * C / (1 + |x|)) ^ (1 / p))
      (fun y _ ↦ ((h.1.1.1.1 y).hasDerivAt.comp_ofReal).hasDerivWithinAt)
      (fun y hy ↦ by
        have hy' : |y - x| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have := (hloc x (y - x) hy').2
        rw [add_sub_cancel] at this
        exact le_rpow_one_div_of_rpow_le (norm_nonneg _) hp this)
      (convex_Icc _ _) (hmem v hv) (hmem u hu)
    simpa [Real.norm_eq_abs] using this
  rcases le_or_gt p 1 with hp1 | hp1
  · refine ⟨2 * C, fun x u v hu hv ↦ ?_⟩
    rw [min_eq_left hp1]
    set B : ℝ := 2 * C / (1 + |x|)
    have hB : 0 ≤ B := by positivity
    calc |‖φ ((x + u : ℝ) : ℂ)‖ ^ p - ‖φ ((x + v : ℝ) : ℂ)‖ ^ p|
        ≤ |‖φ ((x + u : ℝ) : ℂ)‖ - ‖φ ((x + v : ℝ) : ℂ)‖| ^ p :=
          abs_rpow_sub_rpow_le_abs_sub_rpow (norm_nonneg _) (norm_nonneg _) hp.le hp1
      _ ≤ (B ^ (1 / p) * |u - v|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_norm_sub_norm_le _ _).trans
            (hlip x u v hu hv)) hp.le
      _ = B * |u - v| ^ p := by
          rw [Real.mul_rpow (Real.rpow_nonneg hB _) (abs_nonneg _), ← Real.rpow_mul hB,
            one_div_mul_cancel hp.ne', Real.rpow_one]
      _ = 2 * C * |u - v| ^ p / (1 + |x|) := by simp only [B]; ring
  · refine ⟨2 * p * C, fun x u v hu hv ↦ ?_⟩
    rw [min_eq_right hp1.le, Real.rpow_one]
    set B : ℝ := 2 * C / (1 + |x|)
    have hB : 0 ≤ B := by positivity
    have hbd : ∀ s : ℝ, |s| ≤ 1 → ‖φ ((x + s : ℝ) : ℂ)‖ ≤ B ^ (1 / p) := fun s hs ↦
      le_rpow_one_div_of_rpow_le (norm_nonneg _) hp (hloc x s hs).1
    calc |‖φ ((x + u : ℝ) : ℂ)‖ ^ p - ‖φ ((x + v : ℝ) : ℂ)‖ ^ p|
        ≤ p * (B ^ (1 / p)) ^ (p - 1) * |‖φ ((x + u : ℝ) : ℂ)‖ - ‖φ ((x + v : ℝ) : ℂ)‖| :=
          abs_rpow_sub_rpow_le_mul (norm_nonneg _) (norm_nonneg _) (hbd u hu) (hbd v hv)
            hp1.le
      _ ≤ p * (B ^ (1 / p)) ^ (p - 1) * (B ^ (1 / p) * |u - v|) :=
          mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (hlip x u v hu hv))
            (mul_nonneg hp.le (Real.rpow_nonneg (Real.rpow_nonneg hB _) _))
      _ = p * B * |u - v| := by
          have hβ : (B ^ (1 / p)) ^ (p - 1) * B ^ (1 / p) = B := by
            have e : 1 / p * (p - 1) + 1 / p = 1 := by field_simp; ring
            rw [← Real.rpow_mul hB, ← Real.rpow_add' hB (by rw [e]; norm_num), e,
              Real.rpow_one]
          calc p * (B ^ (1 / p)) ^ (p - 1) * (B ^ (1 / p) * |u - v|)
              = p * ((B ^ (1 / p)) ^ (p - 1) * B ^ (1 / p)) * |u - v| := by ring
            _ = p * B * |u - v| := by rw [hβ]
      _ = 2 * p * C * |u - v| / (1 + |x|) := by simp only [B]; ring

end PWExtremals
