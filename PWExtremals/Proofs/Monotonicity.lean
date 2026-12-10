/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import PWExtremals.Proofs.MassDerivative

/-!
# Proofs for §5.2–5.3 (strict monotonicity of `p 𝓜_p`)

Proofs of planned statements of `PWExtremals.Monotonicity`.

* `bridgePositivity` (`BridgePositivityStatement`): the limit in (5.6) is positive. The integral
  over `(0, τ_N)` splits into the finite sum `∑_{n < N} n ∫_{τ_n}^{τ_{n+1}} Re g/x² w_R`, whose
  terms are nonnegative (`IntervalPositivity`), so it is at least the `n = 1` term; then
  `N → ∞` and `R → ∞` (dominated convergence on `(τ_1, τ_2)`).
* `intervalPositivity` (`IntervalPositivityStatement`): split `(τ_n, τ_{n+1})` where
  `θ = arg g` crosses `π/2`; on each half the substitution `t = θ(x)`
  (`integral_image_eq_integral_abs_deriv_smul`, which needs no differentiability of the
  inverse), then the reflection `t ↦ π - t`, reduce the claim to the pointwise inequality given by
  `KeyInequality`.
* `argBoundaryValues` (`ArgBoundaryValuesStatement`): case analysis of the frontier points of
  `Δ_p` (arc points, corners), then the boundary correspondence.
* `entropyPositivity_of_chain`: `EntropyPositivityStatement p` from the predicates
  `RegularizedIdentity` (corrected (5.5)) and `KeyInequality` (Lemma 5.3) and the interfaces;
  `monotonicity_of_chain`: Theorem 1.2 with Lemma 5.1 supplied by `massDerivative`.

`RegularizedIdentityStatement` and `KeyInequalityStatement` are not proved here.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace MonotonicityAux

/-- On `[τ_n, τ_{n+1})` the counting function of the positive zeros is `n`. -/
theorem zeroCount_eq {τ : ℕ → ℝ} (hτ : StrictMono τ) {n : ℕ} {x : ℝ} (h1 : τ n ≤ x)
    (h2 : x < τ (n + 1)) : zeroCount τ x = n := by
  have e : {m : ℕ | 1 ≤ m ∧ τ m ≤ x} = Icc 1 n := by
    ext m
    simp only [mem_ofPred_eq, mem_Icc, and_congr_right_iff]
    intro _
    constructor
    · intro hm
      exact Nat.lt_succ_iff.1 (hτ.lt_iff_lt.1 (hm.trans_lt h2))
    · intro hm
      exact (hτ.monotone hm).trans h1
  unfold zeroCount
  rw [show (Nat.card {m : ℕ // 1 ≤ m ∧ τ m ≤ x}) = Nat.card (Icc 1 n) from
    congrArg (fun s : Set ℕ ↦ Nat.card s) e]
  simp

/-- The weight `R²/(x² + R²)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_poissonWeight {R : ℝ} (hR : 0 < R) : AntitoneOn (poissonWeight R) (Ioi 0) := by
  intro x hx y _ hxy
  unfold poissonWeight
  have hx' : (0 : ℝ) < x := hx
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith

/-- The weight `R²/(x² + R²)` is positive for `R > 0`. -/
theorem poissonWeight_pos {R : ℝ} (hR : 0 < R) (x : ℝ) : 0 < poissonWeight R x := by
  unfold poissonWeight
  positivity

/-- The partial integral over `(0, τ_N)`, `N ≥ 2`, is at least the contribution of
`(τ_1, τ_2)`. -/
theorem integral_partial_ge {τ : ℕ → ℝ} {k : ℝ → ℝ} (hτ0 : τ 0 = 0) (hτ : StrictMono τ)
    (hint : IntegrableOn (fun x ↦ (zeroCount τ x : ℝ) * k x) (Ioi 0))
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ∫ x in Ioo (τ n) (τ (n + 1)), k x) {N : ℕ} (hN : 2 ≤ N) :
    ∫ x in Ioo (τ 1) (τ 2), k x ≤ ∫ x in (0 : ℝ)..τ N, (zeroCount τ x : ℝ) * k x := by
  have hle : ∀ n, τ n ≤ τ (n + 1) := fun n ↦ (hτ (Nat.lt_succ_self n)).le
  have hnn : ∀ n, 0 ≤ τ n := fun n ↦ hτ0 ▸ hτ.monotone (Nat.zero_le n)
  have hII : ∀ n, IntervalIntegrable (fun x ↦ (zeroCount τ x : ℝ) * k x) volume (τ n)
      (τ (n + 1)) := by
    intro n
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle n)]
    exact hint.mono_set fun x hx ↦ (hnn n).trans_lt hx.1
  have hterm : ∀ n, ∫ x in τ n..τ (n + 1), (zeroCount τ x : ℝ) * k x =
      n * ∫ x in Ioo (τ n) (τ (n + 1)), k x := by
    intro n
    rw [intervalIntegral.integral_of_le (hle n), integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [zeroCount_eq hτ hx.1.le hx.2]
  rw [← hτ0, ← intervalIntegral.sum_integral_adjacent_intervals fun n _ ↦ hII n]
  simp_rw [hterm]
  have h1 : (1 : ℕ) ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have := Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ) * ∫ x in Ioo (τ n) (τ (n + 1)), k x)
    (fun n _ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact mul_nonneg (Nat.cast_nonneg n) (hpos n hn).le) h1
  simpa using this

/-- A continuous strictly increasing function on `(a, b)` with limits `L` at `a⁺` and `U` at `b⁻`
maps `(a, b)` onto `(L, U)`. -/
theorem image_Ioo_eq {θ : ℝ → ℝ} {a b L U : ℝ} (hab : a < b) (hc : ContinuousOn θ (Ioo a b))
    (hm : StrictMonoOn θ (Ioo a b)) (hL : Tendsto θ (𝓝[>] a) (𝓝 L))
    (hU : Tendsto θ (𝓝[<] b) (𝓝 U)) : θ '' Ioo a b = Ioo L U := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor
    · have hy : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
      have hLy : L ≤ θ ((a + x) / 2) := by
        refine le_of_tendsto hL ?_
        filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
        exact (hm ⟨hz.1, hz.2.trans hy.2⟩ hy hz.2).le
      exact hLy.trans_lt (hm hy hx (by linarith [hx.1]))
    · have hy : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
      have hyU : θ ((x + b) / 2) ≤ U := by
        refine ge_of_tendsto hU ?_
        filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
        exact (hm hy ⟨hy.1.trans hz.1, hz.2⟩ hz.1).le
      exact (hm hx hy (by linarith [hx.2])).trans_le hyU
  · rintro ⟨hLt, htU⟩
    obtain ⟨y, hy1, hy2⟩ := ((hL.eventually (gt_mem_nhds hLt)).and (Ioo_mem_nhdsGT hab)).exists
    obtain ⟨y', hy1', hy2'⟩ :=
      ((hU.eventually (lt_mem_nhds htU)).and (Ioo_mem_nhdsLT hab)).exists
    have hyy' : y ≤ y' := by
      by_contra h
      exact absurd (hm.monotoneOn hy2' hy2 (not_le.1 h).le) (not_le.2 (hy1.trans hy1'))
    have hsub : Icc y y' ⊆ Ioo a b := fun z hz ↦ ⟨hy2.1.trans_le hz.1, hz.2.trans_lt hy2'.2⟩
    obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hyy' (hc.mono hsub) ⟨hy1.le, hy1'.le⟩
    exact ⟨x, hsub hx, hxt⟩

/-- The substitution `t = θ(x)` on a set where `θ` is injective with nonnegative derivative
`θ'`, for an integrand of the form `k = θ' · H · cot θ`: the integral of `k` over `S` is the
integral over `θ(S)` of `H(θ⁻¹ t) cot t`, and integrability transfers. -/
theorem integral_eq_integral_image {θ θ' k H : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hd : ∀ x ∈ S, HasDerivWithinAt θ (θ' x) S x) (hinj : InjOn θ S)
    (hpos : ∀ x ∈ S, 0 ≤ θ' x)
    (hk : ∀ x ∈ S, θ' x * (H x * (Real.cos (θ x) / Real.sin (θ x))) = k x)
    (hint : IntegrableOn k S) :
    IntegrableOn (fun t ↦ H (Function.invFunOn θ S t) * (Real.cos t / Real.sin t)) (θ '' S) ∧
      ∫ x in S, k x =
        ∫ t in θ '' S, H (Function.invFunOn θ S t) * (Real.cos t / Real.sin t) := by
  set F : ℝ → ℝ := fun t ↦ H (Function.invFunOn θ S t) * (Real.cos t / Real.sin t)
  have heq : EqOn (fun x ↦ |θ' x| • F (θ x)) k S := by
    intro x hx
    simp only [F, smul_eq_mul, abs_of_nonneg (hpos x hx), hinj.leftInvOn_invFunOn hx]
    exact hk x hx
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul hS hd hinj F).2
    (hint.congr_fun heq.symm hS), ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul hS hd hinj F]
  exact (setIntegral_congr_fun hS heq).symm

/-- The reflection `t ↦ c - t` of an integral over an open interval. -/
theorem integral_Ioo_reflect {F : ℝ → ℝ} {A B c : ℝ} (hF : IntegrableOn F (Ioo (c - B) (c - A))) :
    IntegrableOn (fun t ↦ F (c - t)) (Ioo A B) ∧
      ∫ t in Ioo (c - B) (c - A), F t = ∫ t in Ioo A B, F (c - t) := by
  have hd : ∀ t ∈ Ioo A B, HasDerivWithinAt (fun t ↦ c - t) (-1) (Ioo A B) t :=
    fun t _ ↦ ((hasDerivAt_id t).const_sub c).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ ↦ c - t) (Ioo A B) := fun x _ y _ h ↦ sub_right_inj.1 h
  have him : (fun t : ℝ ↦ c - t) '' Ioo A B = Ioo (c - B) (c - A) := image_const_sub_Ioo c A B
  have h1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj F
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj F
  simp only [him, abs_neg, abs_one, one_smul] at h1 h2
  exact ⟨h1.1 hF, h2⟩

/-- Every frontier parameter `θ ∈ closure (arcRange p n) ∩ (0, π)` is reached from a positive
real point `x` (an arc point by `BoundaryArcStatement`, or a corner `τ_n` / `τ_{n+1}` by
`ZeroCornerLimitStatement` when `p < 1`), and its reflection from `-x'` with `x' > 0`. -/
theorem exists_pos_tendsto_arcPoint {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ} {τ σ : ℕ → ℝ}
    (hZ : ZeroEnumeration φ τ) (hZσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hA : BoundaryArcStatement p φ W) (hC : p < 1 → ZeroCornerLimitStatement p W τ σ) {n : ℕ}
    {θ : ℝ} (hθ : θ ∈ closure (arcRange p n) ∩ Ioo 0 Real.pi) :
    (∃ x : ℝ, 0 < x ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ))) ∧
    (∃ x : ℝ, 0 < x ∧ Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
      (𝓝 (reflectHalf (arcPoint p n θ)))) := by
  have hπ := Real.pi_pos
  have hm0 : 0 < min 1 p := lt_min one_pos hp
  have hpos : ∀ {ρ : ℕ → ℝ} {f : ℂ → ℂ}, ZeroEnumeration f ρ → ∀ m, 1 ≤ m → 0 < ρ m :=
    fun hρ m hm ↦ hρ.zero_eq ▸ hρ.strictMono (by omega : 0 < m)
  have hnn : ∀ {ρ : ℕ → ℝ} {f : ℂ → ℂ}, ZeroEnumeration f ρ → ∀ m, 0 ≤ ρ m :=
    fun hρ m ↦ hρ.zero_eq ▸ hρ.strictMono.monotone (Nat.zero_le m)
  set s : ℝ := if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p) with hs
  set e : ℝ := Real.pi / 2 * (1 + min 1 p) with he
  have hse : s < e := by
    rw [hs]
    split_ifs
    · positivity
    · nlinarith
  have hcl : closure (arcRange p n) = Icc s e := closure_Ioo hse.ne
  obtain ⟨hθcl, hθ0, hθπ⟩ := hθ
  rw [hcl] at hθcl
  -- the corner case at `τ_m`, `m ≥ 1`, for `p < 1`
  have corner : ∀ m : ℕ, 1 ≤ m → p < 1 →
      (∃ x : ℝ, 0 < x ∧ Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝 (arcPoint p m (Real.pi / 2 * (1 - p))))) ∧
      (∃ x : ℝ, 0 < x ∧ Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
        (𝓝 (reflectHalf (arcPoint p m (Real.pi / 2 * (1 - p)))))) := by
    intro m hm hp1
    obtain ⟨h1, h2⟩ := (hC hp1).tendsto_shiftedMap hp1 hm
    exact ⟨⟨τ m, hpos hZ m hm, h1⟩, ⟨σ m, hpos hZσ m hm, h2⟩⟩
  rcases hθcl.1.eq_or_lt with hθs | hθs
  · -- `θ = s`: a corner at `τ_n`
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hs] at hθs
      linarith
    have hsn : s = Real.pi / 2 * (1 - min 1 p) := by simp [hs, hn.ne']
    rcases lt_or_ge p 1 with hp1 | hp1
    · rw [← hθs, hsn, min_eq_right hp1.le]
      exact corner n hn hp1
    · rw [hsn, min_eq_left hp1] at hθs
      linarith
  rcases hθcl.2.eq_or_lt with hθe | hθe
  · -- `θ = e`: a corner at `τ_{n+1}`
    rcases lt_or_ge p 1 with hp1 | hp1
    · rw [hθe, he, min_eq_right hp1.le, arcPoint_corner]
      have := corner (n + 1) (by omega) hp1
      push_cast at this
      exact this
    · rw [he, min_eq_left hp1] at hθe
      linarith
  -- an interior arc point
  obtain ⟨τ', σ', hτ', hσ', -, h2, -, h4⟩ := hA
  have hθr : θ ∈ arcRange p n := ⟨hθs, hθe⟩
  obtain ⟨x, hx, hxl⟩ := h2 n θ hθr
  obtain ⟨x', hx', hx'l⟩ := h4 n θ hθr
  exact ⟨⟨x, (hnn hτ' n).trans_lt hx.1, hxl⟩, ⟨x', (hnn hσ' n).trans_lt hx'.1, hx'l⟩⟩

end MonotonicityAux

open MonotonicityAux

/-- The left side of (5.6) has a positive limit (§5.3 with the strictness step of the guide):
`∫ |φ|^p log |φ| + 𝓜_p / p ≥ 2 ∫_{τ_1}^{τ_2} Re g/x² > 0`. -/
theorem bridgePositivity : BridgePositivityStatement := by
  intro p φ τ g _ hZ hτ hid hIP hlim
  set k : ℝ → ℝ → ℝ := fun R x ↦ (g x).re / x ^ 2 * poissonWeight R x with hk
  -- for each `R > 0`, the left side is at least `2 ∫_{I_1} k_R`
  have hR : ∀ R : ℝ, 0 < R → 2 * ∫ x in Ioo (τ 1) (τ 2), k R x ≤
      2 * ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x := by
    intro R hR0
    have hint := (hid R hR0).1
    have hint' : IntegrableOn (fun x ↦ (zeroCount τ x : ℝ) * k R x) (Ioi 0) := by
      refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp only [hk]
      ring
    have hpos : ∀ n : ℕ, 1 ≤ n → 0 < ∫ x in Ioo (τ n) (τ (n + 1)), k R x := fun n hn ↦
      (hIP n hn (poissonWeight R) (antitoneOn_poissonWeight hR0)
        (fun x _ ↦ poissonWeight_pos hR0 x)).2
    have hconv := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 hint' hτ
    have hge : ∫ x in Ioo (τ 1) (τ 2), k R x ≤
        ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * k R x :=
      ge_of_tendsto hconv ((eventually_ge_atTop 2).mono fun N hN ↦
        integral_partial_ge hZ.zero_eq hZ.strictMono hint' hpos hN)
    have e : ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * k R x =
        ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [hk]
      ring
    linarith
  -- `R → ∞` on `I_1`
  have hI1 := hIP 1 le_rfl (fun _ ↦ 1) (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ one_pos)
  have hconv1 : Tendsto (fun R ↦ 2 * ∫ x in Ioo (τ 1) (τ 2), k R x) atTop
      (𝓝 (2 * ∫ x in Ioo (τ 1) (τ 2), (g x).re / x ^ 2 * 1)) := by
    refine Tendsto.const_mul 2 ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖(g x).re / x ^ 2 * 1‖)
      ?_ ?_ hI1.1.norm ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR0
      exact (hIP 1 le_rfl (poissonWeight R) (antitoneOn_poissonWeight hR0)
        (fun x _ ↦ poissonWeight_pos hR0 x)).1.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with R hR0
      refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨h0, h1⟩ := Monotonicity.poissonWeight_mem hR0 x
      simp only [hk, mul_one, norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
    · refine Eventually.of_forall fun x ↦ ?_
      exact (Monotonicity.tendsto_poissonWeight x).const_mul _
  have hge := le_of_tendsto_of_tendsto hconv1 hlim
    ((eventually_gt_atTop 0).mono fun R hR0 ↦ hR R hR0)
  linarith [hI1.2]

/-- §5.3: Lemma 5.3 makes every interval `(τ_n, τ_{n+1})` contribute positively, for every
positive antitone weight. Integrability is elementary (continuous `Re g/x²`, antitone `w`).
For positivity, split `(τ_n, τ_{n+1})` where `θ = arg g` is below or above `π/2`; on each part
the substitution `t = θ(x)` (with `Re g/x² w = θ' · H · cot θ`, `H = |g|² w/(𝓜_p x²)`) and the
reflection `t ↦ π - t` turn the integral into `∫_{π/2-ω}^{π/2} cot t (H(x_-) - H(x_+)) dt`,
positive by `KeyInequality` and the monotonicity of `w`. -/
theorem intervalPositivity : IntervalPositivityStatement := by
  intro p φ τ g hp hM hZ hD hK n hn w hw hwpos
  set a := τ n
  set b := τ (n + 1)
  have ha : 0 < a := hZ.zero_eq ▸ hZ.strictMono (by omega : 0 < n)
  have hab : a < b := hZ.strictMono (Nat.lt_succ_self n)
  set I : Set ℝ := Ioo a b
  set θ : ℝ → ℝ := fun t ↦ arg (g t) with hθ
  set M := extremalValue p
  set θ' : ℝ → ℝ := fun x ↦ M * (g x).im / ‖g x‖ ^ 2 with hθ'
  set k : ℝ → ℝ := fun x ↦ (g x).re / x ^ 2 * w x with hk
  -- integrability
  have hwI : IntegrableOn w (Icc a b) :=
    (hw.mono fun x (hx : x ∈ Icc a b) ↦ mem_Ioi.2 (ha.trans_le hx.1)).integrableOn_isCompact
      isCompact_Icc
  have hcI : ContinuousOn (fun x : ℝ ↦ (g x).re / x ^ 2) (Icc a b) := by
    refine ((continuous_re.comp hD.continuous).continuousOn).div
      (continuous_pow 2).continuousOn fun x hx ↦ ?_
    have : 0 < x := ha.trans_le hx.1
    positivity
  have hintI : IntegrableOn k I := (hwI.continuousOn_mul hcI isCompact_Icc).mono_set
    Ioo_subset_Icc_self
  refine ⟨hintI, ?_⟩
  -- the boundary function on `I`
  have hφ : ∀ x ∈ I, φ x ≠ 0 := by
    intro x hx h0
    obtain ⟨m, _, hmx⟩ := hZ.surj x (ha.trans hx.1) h0
    have h1 : n < m := hZ.strictMono.lt_iff_lt.1 (hmx ▸ hx.1)
    have h2 : m < n + 1 := hZ.strictMono.lt_iff_lt.1 (hmx ▸ hx.2)
    omega
  have him : ∀ x ∈ I, 0 < (g x).im := by
    intro x hx
    rw [hD.im_eq]
    have : 0 < x := ha.trans hx.1
    have : 0 < ‖φ x‖ := norm_pos_iff.2 (hφ x hx)
    positivity
  have hg0 : ∀ x ∈ I, 0 < ‖g x‖ := fun x hx ↦ norm_pos_iff.2 fun h ↦ by
    have := him x hx
    rw [h] at this
    simp at this
  have hd : ∀ x ∈ I, HasDerivAt θ (θ' x) x := fun x hx ↦ hD.hasDerivAt_arg n hn x hx
  have hθ'pos : ∀ x ∈ I, 0 < θ' x := fun x hx ↦ by
    have := him x hx
    have := hg0 x hx
    simp only [hθ']
    positivity
  have hcont : ContinuousOn θ I := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn θ I := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hcont fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact hθ'pos x hx
  -- the range of `θ`
  have hmin0 : 0 < min 1 p := lt_min one_pos hp
  have hmin1 : min 1 p ≤ 1 := min_le_left 1 p
  set L := Real.pi / 2 * (1 - min 1 p) with hL
  set U := Real.pi / 2 * (1 + min 1 p) with hU
  have hπ := Real.pi_pos
  have hL0 : 0 ≤ L := by rw [hL]; nlinarith
  have hLπ : L < Real.pi / 2 := by rw [hL]; nlinarith
  have hUπ : Real.pi / 2 < U := by rw [hU]; nlinarith
  have hLU : Real.pi - L = U := by rw [hL, hU]; ring
  have himage : θ '' I = Ioo L U :=
    image_Ioo_eq hab hcont hmono (hD.tendsto_left n hn) (hD.tendsto_right n hn)
  -- the two halves
  have hθm : Measurable θ := Complex.measurable_arg.comp hD.continuous.measurable
  set Im' : Set ℝ := I ∩ θ ⁻¹' Iio (Real.pi / 2) with hIm'
  set Ip : Set ℝ := I ∩ θ ⁻¹' Ioi (Real.pi / 2) with hIp
  have hImm : MeasurableSet Im' := measurableSet_Ioo.inter (hθm measurableSet_Iio)
  have hIpm : MeasurableSet Ip := measurableSet_Ioo.inter (hθm measurableSet_Ioi)
  have himm : θ '' Im' = Ioo L (Real.pi / 2) := by
    rw [hIm', image_inter_preimage, himage, Ioo_inter_Iio, min_eq_right hUπ.le]
  have himp : θ '' Ip = Ioo (Real.pi / 2) U := by
    rw [hIp, image_inter_preimage, himage, Ioo_inter_Ioi, max_eq_right hLπ.le]
  -- the integrand in the variable `θ`
  set H : ℝ → ℝ := fun x ↦ ‖g x‖ ^ 2 * w x / (M * x ^ 2) with hH
  have hkH : ∀ x ∈ I, θ' x * (H x * (Real.cos (θ x) / Real.sin (θ x))) = k x := by
    intro x hx
    have hs := Complex.norm_mul_sin_arg (g x)
    have hc := Complex.norm_mul_cos_arg (g x)
    have hx0 : x ≠ 0 := (ha.trans hx.1).ne'
    have hg := (hg0 x hx).ne'
    have hsin : Real.sin (θ x) ≠ 0 := by
      intro h
      simp only [hθ] at h
      rw [h, mul_zero] at hs
      exact (him x hx).ne' hs.symm
    simp only [hθ', hH, hk, hθ] at hsin ⊢
    rw [← hs, ← hc]
    field_simp
  have hcv : ∀ S ⊆ I, MeasurableSet S →
      IntegrableOn (fun t ↦ H (Function.invFunOn θ S t) * (Real.cos t / Real.sin t)) (θ '' S) ∧
        ∫ x in S, k x =
          ∫ t in θ '' S, H (Function.invFunOn θ S t) * (Real.cos t / Real.sin t) :=
    fun S hSI hS ↦ integral_eq_integral_image hS (fun x hx ↦ (hd x (hSI hx)).hasDerivWithinAt)
      (hmono.injOn.mono hSI) (fun x hx ↦ (hθ'pos x (hSI hx)).le) (fun x hx ↦ hkH x (hSI hx))
      (hintI.mono_set hSI)
  obtain ⟨hFm, eqm⟩ := hcv Im' inter_subset_left hImm
  obtain ⟨hFp, eqp⟩ := hcv Ip inter_subset_left hIpm
  rw [himm] at hFm eqm
  rw [himp] at hFp eqp
  set Fm : ℝ → ℝ := fun t ↦ H (Function.invFunOn θ Im' t) * (Real.cos t / Real.sin t)
  set Fp : ℝ → ℝ := fun t ↦ H (Function.invFunOn θ Ip t) * (Real.cos t / Real.sin t)
  have hFp' : IntegrableOn Fp (Ioo (Real.pi - Real.pi / 2) (Real.pi - L)) := by
    rwa [hLU, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
  obtain ⟨hFr, eqr⟩ := integral_Ioo_reflect hFp'
  rw [hLU, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at eqr
  -- splitting `I` at `θ = π/2`
  have hsplit : ∫ x in I, k x = (∫ x in Im', k x) + ∫ x in Ip, k x := by
    have e1 := integral_inter_add_sdiff (hθm (measurableSet_Iio (a := Real.pi / 2))) hintI
    have e2 := integral_inter_add_sdiff (hθm (measurableSet_Ioi (a := Real.pi / 2))) (hintI.mono_set
      (sdiff_subset : I \ θ ⁻¹' Iio (Real.pi / 2) ⊆ I))
    have hset : (I \ θ ⁻¹' Iio (Real.pi / 2)) ∩ θ ⁻¹' Ioi (Real.pi / 2) = Ip := by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_Iio, mem_Ioi, hIp]
      constructor
      · rintro ⟨⟨hx, _⟩, h⟩
        exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, not_lt.2 h.le⟩, h⟩
    have hnull : volume ((I \ θ ⁻¹' Iio (Real.pi / 2)) \ θ ⁻¹' Ioi (Real.pi / 2)) = 0 := by
      refine Set.Subsingleton.measure_zero ?_ _
      intro x hx y hy
      simp only [Set.mem_sdiff, mem_preimage, mem_Iio, mem_Ioi, not_lt] at hx hy
      exact hmono.injOn hx.1.1 hy.1.1 (by linarith [hx.1.2, hx.2, hy.1.2, hy.2])
    rw [hset, setIntegral_measure_zero _ hnull, add_zero] at e2
    rw [← e1, ← e2]
  -- pointwise positivity in the variable `t`
  have hptw : ∀ t ∈ Ioo L (Real.pi / 2), 0 < Fm t + Fp (Real.pi - t) := by
    intro t ht
    have htm : t ∈ θ '' Im' := himm ▸ ht
    have htp : Real.pi - t ∈ θ '' Ip := by
      rw [himp]
      constructor <;> linarith [ht.1, ht.2]
    have hx := Function.invFunOn_mem htm
    have hθx := Function.invFunOn_eq htm
    have hx' := Function.invFunOn_mem htp
    have hθx' := Function.invFunOn_eq htp
    set x := Function.invFunOn θ Im' t
    set x' := Function.invFunOn θ Ip (Real.pi - t)
    have hxx' : x < x' :=
      (hmono.lt_iff_lt hx.1 hx'.1).1 (by rw [hθx, hθx']; linarith [ht.2])
    have hx0 : 0 < x := ha.trans hx.1.1
    have hx'0 : 0 < x' := hx0.trans hxx'
    have hsum : θ x + θ x' = Real.pi := by rw [hθx, hθx']; ring
    have hkey := hK n hn x x' hx.1.1 hxx' hx'.1.2 hsum
    have hsq : (‖g x'‖ / x') ^ 2 < (‖g x‖ / x) ^ 2 :=
      pow_lt_pow_left₀ hkey (by positivity) two_ne_zero
    have hwle : w x' ≤ w x := hw (mem_Ioi.2 hx0) (mem_Ioi.2 hx'0) hxx'.le
    have hwx : 0 < w x := hwpos x hx0
    have hHlt : H x' < H x := by
      have e : ∀ y, 0 < y → H y = (‖g y‖ / y) ^ 2 * w y / M := by
        intro y hy
        simp only [hH]
        field_simp
      rw [e x hx0, e x' hx'0]
      refine div_lt_div_of_pos_right ?_ hM
      calc (‖g x'‖ / x') ^ 2 * w x' ≤ (‖g x'‖ / x') ^ 2 * w x :=
            mul_le_mul_of_nonneg_left hwle (by positivity)
        _ < (‖g x‖ / x) ^ 2 * w x := mul_lt_mul_of_pos_right hsq hwx
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
      (by linarith [ht.2])
    have e : Fm t + Fp (Real.pi - t) = (H x - H x') * (Real.cos t / Real.sin t) := by
      simp only [Fm, Fp, Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    rw [e]
    exact mul_pos (by linarith) (div_pos hcos hsin)
  have hintsum : IntegrableOn (fun t ↦ Fm t + Fp (Real.pi - t)) (Ioo L (Real.pi / 2)) :=
    hFm.add hFr
  have hpos_int : 0 < ∫ t in Ioo L (Real.pi / 2), (Fm t + Fp (Real.pi - t)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hptw t ht).le) hintsum]
    have hsub : Ioo L (Real.pi / 2) ⊆
        Function.support (fun t ↦ Fm t + Fp (Real.pi - t)) ∩ Ioo L (Real.pi / 2) :=
      fun t ht ↦ ⟨(hptw t ht).ne', ht⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  rw [integral_add hFm hFr, ← eqm, ← eqr, ← eqp, ← hsplit] at hpos_int
  exact hpos_int

/-- The boundary values of `Q = π⁻¹ arg Ψ_p⁻¹` (supplier of `ArgBoundaryValues`): a frontier
point `w` of `Δ_p` with `Im w < 0` is an arc point (or corner) over some `x > 0`, one with
`Im w > π` the reflection of one over some `-x'`, `x' > 0`
(`FrontierImageDomainStatement`, `BoundaryArcStatement`, `ZeroCornerLimitStatement`); the
boundary correspondence forces `z_k → x` (resp. `-x'`), so `arg z_k → 0` (resp. `π`).
The hypotheses `IsExtremal p φ`, `IsNormalizedPrimitive p φ W` and `ConformalImage p W` are not
used. -/
theorem argBoundaryValues (p : ℝ) : ArgBoundaryValuesStatement p := by
  intro φ W τ σ hp _ _ _ hZ hZσ hBC hA hC hF w hw z hz hlim
  obtain ⟨n, θ, hθ, hw'⟩ := hF hp w hw
  obtain ⟨⟨x, hx, hxl⟩, ⟨x', hx', hx'l⟩⟩ := exists_pos_tendsto_arcPoint hp hZ hZσ hA hC hθ
  have hπ := Real.pi_pos
  have hθ0 : 0 < θ := hθ.2.1
  have hpn : 0 ≤ Real.pi * p * ((n : ℤ) : ℝ) := by positivity
  have himA : (arcPoint p n θ).im < 0 := by rw [arcPoint_im]; linarith
  have himR : Real.pi < (reflectHalf (arcPoint p n θ)).im := by
    rw [reflectHalf_im]; linarith
  constructor
  · intro him
    rcases hw' with rfl | rfl
    · have hzx := hBC x _ (tendsto_vertical_of_tendsto_nhdsWithin hxl) z hz hlim
      have harg : Tendsto arg (𝓝 (x : ℂ)) (𝓝 0) := by
        have := (Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hx)).tendsto
        rwa [Complex.arg_ofReal_of_nonneg hx.le] at this
      exact harg.comp hzx
    · linarith
  · intro him
    rcases hw' with rfl | rfl
    · linarith
    · have hl : Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (((-x' : ℝ) : ℂ)))
          (𝓝 (reflectHalf (arcPoint p n θ))) := by
        rwa [Complex.ofReal_neg]
      have hzx := hBC (-x') _ (tendsto_vertical_of_tendsto_nhdsWithin hl) z hz hlim
      have harg := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := ((-x' : ℝ) : ℂ)) (by simp; linarith) (by simp)
      exact harg.comp (tendsto_nhdsWithin_iff.2 ⟨hzx, Eventually.of_forall fun k ↦
        show 0 ≤ (z k).im from le_of_lt (hz k)⟩)

/-- The inequality in (1.6) (`EntropyPositivityStatement`) from the chain of §5.2–5.3, with the
two analytic inputs that remain open here as predicates: the corrected (5.5)
(`RegularizedIdentity`, the conclusion of `RegularizedIdentityStatement`) and Lemma 5.3
(`KeyInequality`, the conclusion of `KeyInequalityStatement`), together with Lemma 2.1
(`TailBound`), Lemma 5.2 (`CorrectionLimit`), `LogAxisGrowth`, the boundary data of `G_p` on the
intervals between zeros and `τ_n → ∞`. The integrability comes from `TailBound` and
`|φ_p| ≤ 1`; then `bridgeLimit_of_regularizedIdentity`, `intervalPositivity` and
`bridgePositivity` conclude. -/
theorem entropyPositivity_of_chain {p : ℝ}
    (h : ∀ φ : ℂ → ℂ, IsExtremal p φ →
      TailBound p φ ∧ CorrectionLimit p φ ∧ LogAxisGrowth φ ∧
      ∃ (τ : ℕ → ℝ) (g : ℝ → ℂ), ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop ∧
        RegularizedIdentity p φ τ g ∧ BoundaryArgumentData p φ τ g ∧ KeyInequality τ g) :
    EntropyPositivityStatement p := by
  intro hp φ hφ
  obtain ⟨hT, hcorr, hlog, τ, g, hZ, hτ, hid, hD, hK⟩ := h φ hφ
  have hint : Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖) :=
    MassDerivativeAux.integrable_rpow_mul_log_of_lebesgueRange hp hφ.1.1.1.1.continuous
      (hφ.norm_le_one hp) (lebesgueRangeOfTail p φ hp hφ hT)
  refine ⟨hint, bridgePositivity p φ τ g hp hZ hτ hid ?_
    (Monotonicity.bridgeLimit_of_regularizedIdentity hp hid hcorr hlog hint)⟩
  exact intervalPositivity p φ τ g hp (hφ.extremalValue_pos hp) hZ hD hK

/-- Theorem 1.2 (`thm:monotonicity`) from Lemma 5.1 (`massDerivative`: Montel, Phragmén–Lindelöf,
the uniform tail bound, uniqueness) and the chain of §5.2–5.3 (`entropyPositivity_of_chain`),
whose two open analytic inputs (the corrected (5.5) and Lemma 5.3) enter as the predicates
`RegularizedIdentity` and `KeyInequality`. -/
theorem monotonicity_of_chain (hM : MontelInput) (hUG : UpperGrowthStatement)
    (hTU : TailEstimateUniformStatement) (hU : ∀ p : ℝ, 0 < p → UniqueExtremal p)
    (hchain : ∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
      CorrectionLimit p φ ∧ LogAxisGrowth φ ∧
      ∃ (τ : ℕ → ℝ) (g : ℝ → ℂ), ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop ∧
        RegularizedIdentity p φ τ g ∧ BoundaryArgumentData p φ τ g ∧ KeyInequality τ g) :
    MonotonicityStatement :=
  Monotonicity.monotonicity_of_massDerivative (massDerivative hM hUG hTU hU) fun p hp ↦
    entropyPositivity_of_chain fun φ hφ ↦
      ⟨MassDerivativeAux.tailBound_of_tailEstimateUniform hTU hp hφ, hchain p hp φ hφ⟩

end PWExtremals
