/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.BoundarySurjectivity

/-!
# Proof of Lemma 3.7 (boundary surjectivity) from the external inputs

Proof of `BoundarySurjectivityStatement` (Lemma 3.7, `lem:boundary-surjectivity`, tex lines
667–690) from `RiemannMappingInput`, `UnimodularParsevalInput` and `AreaInequalityInput`.

Let `D ⊊ ℂ` be simply connected and open, `F : ℍ → D` univalent with boundary limits in `∂D`
at almost every real point. With the Cayley map `T ζ = i (1 - ζ) / (1 + ζ)` (`cayley`) from the
unit disc onto `ℍ` and a Riemann map `R : D → 𝔻` with `R (F i) = 0`, the function
`f = R ∘ F ∘ T` is holomorphic and injective on the disc, maps it into itself and fixes `0`.

* *Unimodular radial limits.* `T (e^{iθ}) = tan (θ/2)` (`cayley_exp`), so the radius to
  `e^{iθ}` is mapped by `T` to a path in `ℍ` ending at the real point `tan (θ/2)`. Outside a
  null set of `θ`, `F` has a limit `w ∈ ∂D` there (`ae_cos_ne_zero_and`: the map
  `x ↦ 2 arctan x + 2πk` sends null sets to null sets). An injective holomorphic map onto the
  disc is proper: `‖R z‖ → 1` as `z → w ∉ D` within `D` (`tendsto_norm_nhdsWithin_one`, by the
  open mapping theorem and compactness). Hence `|f (r e^{iθ})| → 1` for almost every `θ`.
* By the two inputs, `Σ |a_n|² = 1` and `Σ n |a_n|² ≤ 1`, so `f ζ = a₁ ζ` with `|a₁| = 1`
  (`eq_mul_of_hasSum`), `f` maps the disc onto itself and `F (ℍ) = D`.

## Main results

* `cayley`, `mapsTo_cayley`, `injOn_cayley`, `differentiableOn_cayley`, `cayley_exp`: the
  Cayley map.
* `not_mapClusterPt_of_injOn`, `tendsto_norm_nhdsWithin_one`: properness of an injective open
  map of `D` onto the unit disc.
* `ae_cos_ne_zero_and`: null sets of the real line pulled back by `θ ↦ tan (θ/2)`.
* `boundarySurjectivity`: Lemma 3.7 from the three external inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

/-! ### The Cayley map -/

/-- The Cayley map `T ζ = i (1 - ζ) / (1 + ζ)`, mapping the unit disc onto `ℍ`, with
`T 0 = i` and `T (e^{iθ}) = tan (θ / 2)`. -/
def cayley (ζ : ℂ) : ℂ := I * (1 - ζ) / (1 + ζ)

/-- `T 0 = i`. -/
@[simp] theorem cayley_zero : cayley 0 = I := by simp [cayley]

/-- On the unit disc, `1 + ζ ≠ 0`. -/
theorem one_add_ne_zero_of_norm_lt_one {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 1 + ζ ≠ 0 := by
  intro h
  have : ζ = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hζ
  exact lt_irrefl _ hζ

/-- The Cayley map sends the unit disc into the upper half-plane. -/
theorem cayley_im_pos {ζ : ℂ} (hζ : ‖ζ‖ < 1) : 0 < (cayley ζ).im := by
  have h1 := one_add_ne_zero_of_norm_lt_one hζ
  have hn : ζ.re * ζ.re + ζ.im * ζ.im < 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
    nlinarith [norm_nonneg ζ]
  have hd : 0 < normSq (1 + ζ) := normSq_pos.2 h1
  rw [cayley, mul_div_assoc, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, div_re]
  simp only [sub_re, one_re, add_re, sub_im, one_im, add_im, zero_sub, zero_add]
  rw [← add_div]
  apply div_pos _ hd
  nlinarith

/-- The Cayley map sends the unit disc into `ℍ`. -/
theorem mapsTo_cayley : MapsTo cayley (ball 0 1) upperHalfPlane := fun ζ hζ ↦
  cayley_im_pos (by simpa using hζ)

/-- The Cayley map is injective on the unit disc. -/
theorem injOn_cayley : InjOn cayley (ball 0 1) := by
  intro a ha b hb h
  have ha1 := one_add_ne_zero_of_norm_lt_one (by simpa using ha)
  have hb1 := one_add_ne_zero_of_norm_lt_one (by simpa using hb)
  rw [cayley, cayley, div_eq_div_iff ha1 hb1] at h
  linear_combination (I / 2) * h + (a - b) * I_sq

/-- The Cayley map is holomorphic on the unit disc. -/
theorem differentiableOn_cayley : DifferentiableOn ℂ cayley (ball 0 1) := by
  intro ζ hζ
  have h1 := one_add_ne_zero_of_norm_lt_one (by simpa using hζ)
  unfold cayley
  exact ((differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
    |>.div ((differentiableAt_const _).add differentiableAt_id) h1).differentiableWithinAt

/-- The Cayley map is continuous away from `-1`. -/
theorem continuousAt_cayley {ζ : ℂ} (h : 1 + ζ ≠ 0) : ContinuousAt cayley ζ := by
  unfold cayley
  exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
    (continuousAt_const.add continuousAt_id) h

/-- `e^{iθ} = (cos (θ/2) + i sin (θ/2))²`. -/
theorem exp_mul_I_eq_sq (θ : ℝ) :
    exp ((θ : ℂ) * I) =
      ((Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * I) ^ 2 := by
  rw [ofReal_cos, ofReal_sin, ← exp_mul_I, sq, ← exp_add]
  congr 1
  push_cast
  ring

/-- `1 + e^{iθ} ≠ 0` when `cos (θ/2) ≠ 0`. -/
theorem one_add_exp_ne_zero {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    1 + exp ((θ : ℂ) * I) ≠ 0 := by
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hsc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have key : 1 + exp ((θ : ℂ) * I) = 2 * c * (c + s * I) := by
    rw [exp_mul_I_eq_sq]
    linear_combination (-1 : ℂ) * hsc + (s : ℂ) ^ 2 * I_sq
  rw [key]
  refine mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hc)) fun h ↦ hc ?_
  have := congrArg re h
  simpa using this

/-- The Cayley map on the unit circle: `T (e^{iθ}) = tan (θ / 2)` when `cos (θ/2) ≠ 0`. -/
theorem cayley_exp {θ : ℝ} (hc : Real.cos (θ / 2) ≠ 0) :
    cayley (exp ((θ : ℂ) * I)) = (Real.tan (θ / 2) : ℂ) := by
  have h1 := one_add_exp_ne_zero hc
  rw [cayley, div_eq_iff h1, exp_mul_I_eq_sq, Real.tan_eq_sin_div_cos]
  set c := Real.cos (θ / 2)
  set s := Real.sin (θ / 2)
  have hsc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  have k1 : 1 + ((c : ℂ) + s * I) ^ 2 = 2 * c * (c + s * I) := by
    linear_combination (-1 : ℂ) * hsc + (s : ℂ) ^ 2 * I_sq
  have k2 : I * (1 - ((c : ℂ) + s * I) ^ 2) = 2 * s * (c + s * I) := by
    linear_combination (-I) * hsc + (-2 * c * s - s ^ 2 * I : ℂ) * I_sq
  rw [k1, k2]
  push_cast
  field_simp

/-! ### Properness of an injective open map onto the disc -/

/-- Let `R` be injective on the open set `D` and map open subsets of `D` to open sets. If
`w ∉ D` and `v ∈ D`, then `R v` is not a cluster value of `R` as `z → w` within `D`: the open
set `R (B ∩ D)`, `B` a small disc around `v`, would contain values `R z` with `z` near `w`,
outside `B`. -/
theorem not_mapClusterPt_of_injOn {D : Set ℂ} {R : ℂ → ℂ} (hD : IsOpen D) (hinj : InjOn R D)
    (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (R '' s)) {w v : ℂ} (hw : w ∉ D) (hv : v ∈ D) :
    ¬ MapClusterPt (R v) (𝓝[D] w) R := by
  intro hcl
  have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
  set ε := dist v w / 2 with hε_def
  have hε : 0 < ε := half_pos (dist_pos.2 hvw)
  have hBo : IsOpen (R '' (ball v ε ∩ D)) :=
    hopen _ inter_subset_right (isOpen_ball.inter hD)
  have hmem : R '' (ball v ε ∩ D) ∈ 𝓝 (R v) :=
    hBo.mem_nhds ⟨v, ⟨mem_ball_self hε, hv⟩, rfl⟩
  have hfreq := (mapClusterPt_iff_frequently.1 hcl) _ hmem
  have hev : ∀ᶠ z in 𝓝[D] w, z ∈ D ∧ z ∈ ball w ε :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ball_mem_nhds w hε))
  obtain ⟨z, ⟨u, ⟨hu, huD⟩, hRu⟩, hzD, hzw⟩ := (hfreq.and_eventually hev).exists
  have huz : u = z := hinj huD hzD hRu
  subst huz
  rw [mem_ball] at hu hzw
  have := dist_triangle v u w
  rw [dist_comm v u] at this
  linarith

/-- An injective open map `R` of the open set `D` onto the unit disc is proper:
`‖R z‖ → 1` as `z → w` within `D`, for every `w ∉ D`. -/
theorem tendsto_norm_nhdsWithin_one {D : Set ℂ} {R : ℂ → ℂ} (hD : IsOpen D)
    (hinj : InjOn R D) (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (R '' s))
    (himg : R '' D = ball 0 1) {w : ℂ} (hw : w ∉ D) :
    Tendsto (fun z ↦ ‖R z‖) (𝓝[D] w) (𝓝 1) := by
  have hlt : ∀ z ∈ D, ‖R z‖ < 1 := fun z hz ↦ by
    have : R z ∈ ball (0 : ℂ) 1 := himg ▸ mem_image_of_mem R hz
    simpa using this
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_contra hne
    have hfreq : ∃ᶠ z in 𝓝[D] w, ‖R z‖ ≤ a := by
      rw [Filter.not_eventually] at hne
      exact hne.mono fun z hz ↦ not_lt.1 hz
    have hnb := frequently_iff_neBot.1 hfreq
    set l := 𝓝[D] w ⊓ 𝓟 {z | ‖R z‖ ≤ a}
    have hle : map R l ≤ 𝓟 (closedBall 0 a) := by
      rw [le_principal_iff, mem_map]
      refine mem_inf_of_right ?_
      intro z hz
      simpa using hz
    obtain ⟨c, hc, hcl⟩ := (isCompact_closedBall (0 : ℂ) a).exists_clusterPt hle
    have hcball : c ∈ ball (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right] at hc
      rw [mem_ball, dist_zero_right]
      linarith
    rw [← himg] at hcball
    obtain ⟨v, hv, rfl⟩ := hcball
    exact not_mapClusterPt_of_injOn hD hinj hopen hw hv
      (hcl.mono (map_mono inf_le_left))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hlt z hz).trans hb

/-! ### Null sets on the unit circle -/

/-- Null sets of the real line pulled back by `θ ↦ tan (θ / 2)`: if `P x` holds for almost
every real `x`, then for almost every `θ`, `cos (θ / 2) ≠ 0` and `P (tan (θ / 2))`. The bad
`θ` lie in the countable set `(2k + 1) π` or in the images of the null set `{¬ P}` under the
differentiable maps `x ↦ 2 arctan x + 2πk`. -/
theorem ae_cos_ne_zero_and {P : ℝ → Prop} (hP : ∀ᵐ x : ℝ, P x) :
    ∀ᵐ θ : ℝ, Real.cos (θ / 2) ≠ 0 ∧ P (Real.tan (θ / 2)) := by
  have hN : volume {x : ℝ | ¬ P x} = 0 := ae_iff.1 hP
  have hπ := Real.pi_pos
  rw [ae_iff]
  refine measure_mono_null (t := range (fun k : ℤ ↦ (2 * k + 1) * Real.pi) ∪
    ⋃ k : ℤ, (fun x ↦ 2 * Real.arctan x + 2 * Real.pi * k) '' {x | ¬ P x}) ?_ ?_
  · intro θ hθ
    simp only [mem_ofPred_eq, not_and_or, not_not] at hθ
    by_cases hc : Real.cos (θ / 2) = 0
    · left
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
      exact ⟨k, by linarith⟩
    · right
      have hnP : ¬ P (Real.tan (θ / 2)) := hθ.resolve_left hc
      set u := θ / 2 with hu
      set u' := toIocMod hπ (-(Real.pi / 2)) u
      set k := toIocDiv hπ (-(Real.pi / 2)) u
      have hmem := toIocMod_mem_Ioc hπ (-(Real.pi / 2)) u
      have hsub := self_sub_toIocMod hπ (-(Real.pi / 2)) u
      rw [zsmul_eq_mul] at hsub
      have hu'lt : u' < Real.pi / 2 := by
        rcases hmem.2.lt_or_eq with h | h
        · linarith
        · exfalso
          apply hc
          rw [Real.cos_eq_zero_iff]
          exact ⟨k, by linarith⟩
      have htan : Real.tan u = Real.tan u' := by
        have : u = u' + k * Real.pi := by linarith
        rw [this, Real.tan_periodic.int_mul k u']
      refine mem_iUnion.2 ⟨k, Real.tan u, hnP, ?_⟩
      simp only
      rw [htan, Real.arctan_tan hmem.1 hu'lt]
      linarith
  · refine measure_union_null ((countable_range _).measure_zero _)
      (measure_iUnion_null fun k ↦ ?_)
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      ((Real.differentiable_arctan.const_mul 2).add_const _).differentiableOn hN

/-! ### Radial limits of `R ∘ F ∘ T` -/

/-- If `F` maps `ℍ` into `D` and tends to `w ∈ ∂D` at the real point `tan (θ / 2)`, and `R` is
an injective open map of `D` onto the unit disc, then `|R (F (T (r e^{iθ})))| → 1` as
`r → 1⁻`. -/
theorem tendsto_norm_radial {D : Set ℂ} {F R : ℂ → ℂ} (hD : IsOpen D)
    (hFm : MapsTo F upperHalfPlane D) (hinj : InjOn R D)
    (hopen : ∀ s ⊆ D, IsOpen s → IsOpen (R '' s)) (himg : R '' D = ball 0 1) {θ : ℝ}
    (hc : Real.cos (θ / 2) ≠ 0) {w : ℂ} (hw : w ∈ frontier D)
    (hF : Tendsto F (𝓝[upperHalfPlane] (Real.tan (θ / 2) : ℂ)) (𝓝 w)) :
    Tendsto (fun r : ℝ ↦ ‖R (F (cayley ((r : ℂ) * exp ((θ : ℂ) * I))))‖) (𝓝[<] 1) (𝓝 1) := by
  have hwD : w ∉ D := by
    rw [hD.frontier_eq] at hw
    exact hw.2
  have hT : Tendsto (fun r : ℝ ↦ cayley ((r : ℂ) * exp ((θ : ℂ) * I))) (𝓝[<] 1)
      (𝓝[upperHalfPlane] (Real.tan (θ / 2) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ cayley ((r : ℂ) * exp ((θ : ℂ) * I))) 1 := by
        refine ContinuousAt.comp (g := cayley) ?_ (by fun_prop)
        simpa using continuousAt_cayley (one_add_exp_ne_zero hc)
      simpa [cayley_exp hc] using hcont.tendsto
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
      refine mapsTo_cayley ?_
      rw [mem_ball, dist_zero_right, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2
  have hFT : Tendsto (fun r : ℝ ↦ F (cayley ((r : ℂ) * exp ((θ : ℂ) * I)))) (𝓝[<] 1)
      (𝓝[D] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.comp hT,
      (hT.eventually self_mem_nhdsWithin).mono fun r hr ↦ hFm hr⟩
  exact (tendsto_norm_nhdsWithin_one hD hinj hopen himg hwD).comp hFT

/-! ### Lemma 3.7 -/

/-- Lemma 3.7 (`lem:boundary-surjectivity`) from the Riemann mapping theorem, the Parseval
identity for unimodular radial limits and the area formula: a univalent map of `ℍ` into a
simply connected domain `D ⊊ ℂ` with boundary limits in `∂D` at almost every real point maps
`ℍ` onto `D`. -/
theorem boundarySurjectivity (hR : RiemannMappingInput) (hP : UnimodularParsevalInput)
    (hA : AreaInequalityInput) : BoundarySurjectivityStatement := by
  intro D F hDo hDs hDne hFd hFi hFm hae
  have hiH : I ∈ upperHalfPlane := by
    change 0 < I.im
    simp
  obtain ⟨R, hRd, hRi, hRim, hR0⟩ := hR D hDo hDs hDne (F I) (hFm hiH)
  -- `R` is an open map on `D`
  have hopen : ∀ s ⊆ D, IsOpen s → IsOpen (R '' s) := by
    rcases (hRd.analyticOnNhd hDo).is_constant_or_isOpen
      hDs.isPathConnected.isConnected.isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have h0 : (0 : ℂ) ∈ R '' D := hRim ▸ mem_ball_self one_pos
      have h1 : (1 / 2 : ℂ) ∈ R '' D := by
        rw [hRim, mem_ball, dist_zero_right]
        norm_num
      obtain ⟨a, ha, hRa⟩ := h0
      obtain ⟨b, hb, hRb⟩ := h1
      have : (0 : ℂ) = 1 / 2 := by rw [← hRa, ← hRb, hc a ha, hc b hb]
      norm_num at this
    · exact h
  -- the function `f = R ∘ F ∘ T` on the unit disc
  set f : ℂ → ℂ := fun ζ ↦ R (F (cayley ζ))
  have hmF : MapsTo (fun ζ ↦ F (cayley ζ)) (ball 0 1) D := hFm.comp mapsTo_cayley
  have hfd : DifferentiableOn ℂ f (ball 0 1) :=
    hRd.comp (hFd.comp differentiableOn_cayley mapsTo_cayley) hmF
  have hfi : InjOn f (ball 0 1) := hRi.comp (hFi.comp injOn_cayley mapsTo_cayley) hmF
  have hfm : MapsTo f (ball 0 1) (ball 0 1) := fun ζ hζ ↦ hRim ▸ mem_image_of_mem R (hmF hζ)
  have hf0 : taylorCoeff f 0 = 0 := by simp [taylorCoeff, f, hR0]
  -- unimodular radial limits almost everywhere
  have hrad : ∀ᵐ θ : ℝ,
      Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * exp ((θ : ℂ) * I))‖) (𝓝[<] 1) (𝓝 1) := by
    filter_upwards [ae_cos_ne_zero_and hae] with θ ⟨hc, w, hw, hF⟩
    exact tendsto_norm_radial hDo hFm hRi hopen hRim hc hw hF
  have hPs := hP f hfd hfm hrad
  obtain ⟨s, hs, hAs⟩ := hA f hfd hfi hfm
  -- `f` is a rotation
  have hlin : ∀ ζ ∈ ball (0 : ℂ) 1, f ζ = taylorCoeff f 1 * ζ ∧ ‖taylorCoeff f 1‖ = 1 := by
    intro ζ hζ
    refine eq_mul_of_hasSum hf0 hPs hAs hs ?_
    convert Complex.hasSum_taylorSeries_on_ball hfd hζ using 1
    funext n
    simp only [taylorCoeff, sub_zero, smul_eq_mul]
    ring
  -- conclusion
  refine Subset.antisymm hFm.image_subset fun w hw ↦ ?_
  have ha1 := (hlin 0 (mem_ball_self one_pos)).2
  set a := taylorCoeff f 1
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha1
    exact zero_ne_one ha1
  have hRw : R w ∈ ball (0 : ℂ) 1 := hRim ▸ mem_image_of_mem R hw
  have hζ : R w / a ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_div, ha1, div_one]
    simpa using hRw
  have hfζ : f (R w / a) = R w := by
    rw [(hlin _ hζ).1]
    field_simp
  exact ⟨cayley (R w / a), mapsTo_cayley hζ, hRi (hmF hζ) hw hfζ⟩

end PWExtremals
