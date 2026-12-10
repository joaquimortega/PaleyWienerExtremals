/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ConformalImage
public import PWExtremals.Proofs.PowerIdentity
public import PWExtremals.Proofs.CauchyTransform
public import PWExtremals.Proofs.ImageDomain

/-!
# Boundary correspondence of `Ψ_p`

Proof of `ShiftedMapBoundaryCorrespondenceStatement` (module `ConformalImage`; the supplier of
the interface `HasBoundaryCorrespondence` for `Ψ_p = shiftedMap p W`, used in §5 and §9): if
`Ψ_p(x + iy) → w` as `y → 0⁺` and `Ψ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. The hypotheses
of the statement suffice; no literature input is used.

The proof is a crosscut argument local to `x`. It needs neither the behaviour of `Ψ_p` at `∞`
nor its behaviour at `0` and at the zeros of `φ_p`.

* **Endpoints.** For every `ε > 0` there is `0 < r < ε` such that `Ψ_p` has limits `v_± ≠ w`
  from `ℍ` at `x ± r`: `W_p` continues analytically across every real point other than `0` and
  the zeros of `φ_p` (`primitiveContinuation_aux`, `cauchyContinuation`), these exceptional
  points are isolated, and by the identity theorem and injectivity the continuation takes the
  value `w` only at isolated points.
* **Local connectivity of `Δ_p`.** If `w ∈ closure Δ_p`, then `w + t ∈ Δ_p` for `t > 0` (a
  point of a pocket strictly to the left of another point of the pocket is an interior point).
  Hence a thin box around `w` meets `Δ_p` in a preconnected set: its points are joined by
  horizontal segments in `Δ_p` to a vertical spine in `Δ_p`.
* **Crosscut.** The image of the semicircle `|z - x| = r`, `z ∈ ℍ`, stays at positive distance
  from `w` (compactness, `w ∉ Δ_p`, `v_± ≠ w`). A preconnected set `E ⊆ Δ_p` containing a
  neighbourhood of `w` in `Δ_p` and avoiding that image lies in the union of the disjoint open
  sets `Ψ_p(D_in)` and `Ψ_p(D_out)` (inside and outside of the semicircle). It contains
  `Ψ_p(x + iy) ∈ Ψ_p(D_in)` for small `y`, hence `E ⊆ Ψ_p(D_in)`, and eventually `z_k ∈ D_in`.

## Main results

* `ShiftedBoundaryAux.eventually_norm_sub_lt`: the crosscut argument for an injective
  holomorphic map of `ℍ` onto a set that is locally connected at `w`.
* `ShiftedBoundaryAux.exists_preconnected_inter_imageDomain`: local connectivity of `Δ_p` at
  the points of its closure.
* `ShiftedBoundaryAux.exists_radius`: the choice of the crosscut for `Ψ_p`.
* `shiftedMapBoundaryCorrespondence`: `ShiftedMapBoundaryCorrespondenceStatement p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology Metric

namespace ShiftedBoundaryAux

/-! ### Local connectivity of `Δ_p` -/

/-- `closure Δ_p` is invariant under the reflection `reflectHalf` in the line `v = π/2`. -/
theorem reflectHalf_mem_closure {p : ℝ} {w : ℂ} (hw : w ∈ closure (imageDomain p)) :
    reflectHalf w ∈ closure (imageDomain p) :=
  map_mem_closure continuous_reflectHalf hw fun _ hz ↦ imageDomain_reflect.2 hz

/-- A point of `closure Δ_p` moved to the right lies in `Δ_p`: if `w + t`, `t > 0`, were in a
pocket, then `w` would be an interior point of that pocket. -/
theorem add_mem_imageDomain_of_mem_closure {p : ℝ} {w : ℂ} (hw : w ∈ closure (imageDomain p))
    {t : ℝ} (ht : 0 < t) : w + t ∈ imageDomain p := by
  rw [mem_imageDomain]
  intro n
  constructor
  · intro h
    rw [mem_pocketPlus_iff_exp] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re] at h1 h2 h3
    exact notMem_interior_pocketPlus_of_mem_closure (m := n) hw
      (mem_interior_pocketPlus h1 h2 ((Real.exp_lt_exp.2 (by linarith)).trans_le h3))
  · intro h
    rw [mem_pocketMinus_iff, mem_pocketPlus_iff_exp] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [reflectHalf_im, reflectHalf_re, add_im, ofReal_im, add_zero, add_re,
      ofReal_re] at h1 h2 h3
    refine notMem_interior_pocketPlus_of_mem_closure (m := n) (reflectHalf_mem_closure hw)
      (mem_interior_pocketPlus ?_ ?_ ?_)
    · simpa using h1
    · simpa using h2
    · simp only [reflectHalf_im, reflectHalf_re]
      exact (Real.exp_lt_exp.2 (by linarith)).trans_le h3

/-- Local connectivity of `Δ_p` at a point `w` of its closure: every ball around `w` contains a
preconnected subset of `Δ_p` that contains `U ∩ Δ_p` for a neighbourhood `U` of `w`. The set is
the box `|Re z - Re w| < ε/2`, `|Im z - Im w| < δ`, intersected with `Δ_p`. Its points are joined
by horizontal segments in `Δ_p` (`add_ofReal_mem_imageDomain`) to the vertical spine
`Re z = Re w + ε/4`, which lies in a disc around `w + ε/4 ∈ Δ_p`
(`add_mem_imageDomain_of_mem_closure`). -/
theorem exists_preconnected_inter_imageDomain {p : ℝ} (hp : 0 < p) {w : ℂ}
    (hw : w ∈ closure (imageDomain p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 w, ∃ E : Set ℂ, IsPreconnected E ∧ U ∩ imageDomain p ⊆ E ∧
      E ⊆ ball w ε ∩ imageDomain p := by
  set a : ℂ := w + ((ε / 4 : ℝ) : ℂ) with ha
  have haD : a ∈ imageDomain p := add_mem_imageDomain_of_mem_closure hw (by positivity)
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 (isOpen_imageDomain hp) a haD
  set δ := min ρ (ε / 4)
  have hδ0 : 0 < δ := lt_min hρ (by positivity)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  set c : ℝ := w.re + ε / 4 with hc
  set E : Set ℂ := {z | |z.re - w.re| < ε / 2 ∧ |z.im - w.im| < δ} ∩ imageDomain p
  set f : ℝ → ℂ := fun v ↦ (c : ℂ) + (v : ℂ) * I with hf
  have hf_re : ∀ v, (f v).re = c := fun v ↦ by simp [hf]
  have hf_im : ∀ v, (f v).im = v := fun v ↦ by simp [hf]
  have hfE : ∀ v, |v - w.im| < δ → f v ∈ E := by
    intro v hv
    refine ⟨⟨?_, ?_⟩, hρD ?_⟩
    · rw [hf_re, hc, abs_lt]
      constructor <;> linarith
    · rwa [hf_im]
    · rw [mem_ball, dist_eq_norm]
      have : f v - a = ((v - w.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hf, ha, hc]
      rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
  set S : Set ℂ := f '' Ioo (w.im - δ) (w.im + δ)
  have hSc : IsPreconnected S :=
    isPreconnected_Ioo.image f (by rw [hf]; fun_prop : Continuous f).continuousOn
  have hSE : S ⊆ E := by
    rintro _ ⟨v, hv, rfl⟩
    exact hfE v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hfS : ∀ v, |v - w.im| < δ → f v ∈ S := fun v hv ↦
    ⟨v, ⟨by linarith [(abs_lt.1 hv).1], by linarith [(abs_lt.1 hv).2]⟩, rfl⟩
  have haS : a ∈ S := by
    have : a = f w.im := by
      apply Complex.ext <;> simp [hf, ha, hc]
    rw [this]
    exact hfS _ (by simpa using hδ0)
  refine ⟨ball w δ, ball_mem_nhds w hδ0, E, ?_, ?_, ?_⟩
  · refine isPreconnected_of_forall a fun y hy ↦ ?_
    obtain ⟨⟨hyre, hyim⟩, hyD⟩ := hy
    set g : ℝ → ℂ := fun u ↦ (u : ℂ) + (y.im : ℂ) * I with hg
    set T : Set ℂ := g '' uIcc y.re c with hT
    have hTc : IsPreconnected T :=
      isPreconnected_uIcc.image g (by rw [hg]; fun_prop : Continuous g).continuousOn
    have hTE : T ⊆ E := by
      rintro _ ⟨u, hu, rfl⟩
      have hgre : (g u).re = u := by simp [hg]
      have hgim : (g u).im = y.im := by simp [hg]
      rw [abs_lt] at hyre
      refine ⟨⟨?_, by rw [hgim]; exact hyim⟩, ?_⟩
      · rw [hgre, abs_lt]
        rcases mem_uIcc.1 hu with h | h <;> constructor <;> linarith [h.1, h.2]
      · rcases le_or_gt y.re u with h | h
        · have : g u = y + ((u - y.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hg]
          rw [this]
          exact add_ofReal_mem_imageDomain hyD (by linarith)
        · have hcu : c ≤ u := by
            rcases mem_uIcc.1 hu with h' | h'
            · linarith [h'.1]
            · exact h'.1
          have : g u = f y.im + ((u - c : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hg, hf]
          rw [this]
          exact add_ofReal_mem_imageDomain (hfE y.im hyim).2 (by linarith)
    have hfT : f y.im ∈ T := ⟨c, right_mem_uIcc, by simp [hg, hf]⟩
    have hyT : y ∈ T := ⟨y.re, left_mem_uIcc, by simp [hg, Complex.re_add_im]⟩
    exact ⟨S ∪ T, union_subset hSE hTE, Or.inl haS, Or.inr hyT,
      hSc.union (f y.im) (hfS y.im hyim) hfT hTc⟩
  · rintro z ⟨hz, hzD⟩
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (abs_re_le_norm (z - w)).trans_lt hz
    have h2 := (abs_im_le_norm (z - w)).trans_lt hz
    rw [sub_re] at h1
    rw [sub_im] at h2
    exact ⟨⟨by linarith, h2⟩, hzD⟩
  · rintro z ⟨⟨h1, h2⟩, hzD⟩
    refine ⟨?_, hzD⟩
    rw [mem_ball, dist_eq_norm]
    calc ‖z - w‖ ≤ |(z - w).re| + |(z - w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < ε := by rw [sub_re, sub_im]; linarith

/-! ### The crosscut argument for an injective holomorphic map of `ℍ` -/

/-- An injective holomorphic map of `ℍ` maps open subsets of `ℍ` to open sets (open mapping
theorem; injectivity excludes the constant case). -/
theorem isOpen_image_of_injOn {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hinj : InjOn F upperHalfPlane) {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ upperHalfPlane) :
    IsOpen (F '' U) := by
  rcases (hF.analyticOnNhd isOpen_upperHalfPlane).is_constant_or_isOpen
    isPreconnected_upperHalfPlane with ⟨c, hc⟩ | h
  · exfalso
    have h1 : I ∈ upperHalfPlane := by simp [upperHalfPlane]
    have h2 : 2 * I ∈ upperHalfPlane := by simp [upperHalfPlane]
    have h3 := congrArg Complex.im (hinj h1 h2 ((hc I h1).trans (hc _ h2).symm))
    norm_num at h3
  · exact h U hUH hU

/-- A vertical boundary limit of an injective holomorphic map `F` of `ℍ` is not a value of `F`
on `ℍ`. -/
theorem notMem_image_of_vertical {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    (hinj : InjOn F upperHalfPlane) {x : ℝ} {w : ℂ}
    (hvert : Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 w)) :
    w ∉ F '' upperHalfPlane :=
  notMem_image_of_mapClusterPt hF hinj
    (MapClusterPt.of_comp (tendsto_add_ofReal_mul_I_nhdsWithin x) hvert.mapClusterPt)

/-- The image of the semicircle `|z - x| = r`, `z ∈ ℍ`, under `F` stays at positive distance
from `w`, if `w` is not a value of `F` on `ℍ` and differs from the limits `v_±` of `F` at
`x ± r` from `ℍ` (compactness of the closed semicircle). -/
theorem exists_pos_le_norm_sub {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlane)
    {x r : ℝ} {w v₁ v₂ : ℂ} (hw : w ∉ F '' upperHalfPlane)
    (h₁ : Tendsto F (𝓝[upperHalfPlane] ((x + r : ℝ) : ℂ)) (𝓝 v₁)) (hv₁ : v₁ ≠ w)
    (h₂ : Tendsto F (𝓝[upperHalfPlane] ((x - r : ℝ) : ℂ)) (𝓝 v₂)) (hv₂ : v₂ ≠ w) :
    ∃ η > 0, ∀ ζ ∈ upperHalfPlane, ‖ζ - x‖ = r → η ≤ ‖F ζ - w‖ := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ k : ℕ, ∃ ζ ∈ upperHalfPlane, ‖ζ - x‖ = r ∧ ‖F ζ - w‖ < 1 / ((k : ℝ) + 1) :=
    fun k ↦ hcon _ (by positivity)
  choose ζ hζH hζr hζw using hseq
  have hK : IsCompact (sphere (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_im)
  have hζK : ∀ k, ζ k ∈ sphere (x : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := fun k ↦
    ⟨by rw [mem_sphere, dist_eq_norm]; exact hζr k, (show 0 < (ζ k).im from hζH k).le⟩
  obtain ⟨a, haK, ψ, hψ, hlim⟩ := hK.tendsto_subseq hζK
  have hFw : Tendsto (fun k ↦ F (ζ (ψ k))) atTop (𝓝 w) := by
    have h1 : Tendsto (fun k ↦ ‖F (ζ k) - w‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hζw k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact (tendsto_iff_norm_sub_tendsto_zero.2 h1).comp hψ.tendsto_atTop
  rcases (show 0 ≤ a.im from haK.2).eq_or_lt with ha0 | ha0
  · have ha : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← ha0])
    have hdist : |a.re - x| = r := by
      have h := haK.1
      rw [mem_sphere, dist_eq_norm, ha, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h
      exact h
    have hζa : Tendsto (fun k ↦ ζ (ψ k)) atTop (𝓝[upperHalfPlane] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ hζH (ψ k)⟩
    rcases (abs_eq (hdist ▸ abs_nonneg _)).1 hdist with h | h
    · have hax : a = ((x + r : ℝ) : ℂ) := by rw [ha]; congr 1; linarith
      rw [hax] at hζa
      exact hv₁ (tendsto_nhds_unique (h₁.comp hζa) hFw)
    · have hax : a = ((x - r : ℝ) : ℂ) := by rw [ha]; congr 1; linarith
      rw [hax] at hζa
      exact hv₂ (tendsto_nhds_unique (h₂.comp hζa) hFw)
  · have haH : a ∈ upperHalfPlane := ha0
    have hcont : Tendsto (fun k ↦ F (ζ (ψ k))) atTop (𝓝 (F a)) :=
      ((hF.continuousOn.continuousAt (isOpen_upperHalfPlane.mem_nhds haH)).tendsto).comp hlim
    exact hw ⟨a, haH, tendsto_nhds_unique hcont hFw⟩

/-- **The crosscut argument.** Let `F` be an injective holomorphic map of `ℍ` onto `D` with
`F(x + iy) → w` as `y → 0⁺`, limits `v_± ≠ w` of `F` from `ℍ` at `x ± r`, and `D` locally
connected at `w` in the form `hloc`. If `F(z_k) → w` with `z_k ∈ ℍ`, then eventually
`|z_k - x| < r`. -/
theorem eventually_norm_sub_lt {F : ℂ → ℂ} {D : Set ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane) (hinj : InjOn F upperHalfPlane)
    (himg : F '' upperHalfPlane = D) {x r : ℝ} (hr : 0 < r) {w v₁ v₂ : ℂ}
    (hloc : ∀ ε > 0, ∃ U ∈ 𝓝 w, ∃ E : Set ℂ, IsPreconnected E ∧ U ∩ D ⊆ E ∧
      E ⊆ ball w ε ∩ D)
    (hvert : Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 w))
    (h₁ : Tendsto F (𝓝[upperHalfPlane] ((x + r : ℝ) : ℂ)) (𝓝 v₁)) (hv₁ : v₁ ≠ w)
    (h₂ : Tendsto F (𝓝[upperHalfPlane] ((x - r : ℝ) : ℂ)) (𝓝 v₂)) (hv₂ : v₂ ≠ w)
    {z : ℕ → ℂ} (hz : ∀ k, z k ∈ upperHalfPlane)
    (hzw : Tendsto (fun k ↦ F (z k)) atTop (𝓝 w)) : ∀ᶠ k in atTop, ‖z k - x‖ < r := by
  have hw := notMem_image_of_vertical hF hinj hvert
  obtain ⟨η, hη, hηle⟩ := exists_pos_le_norm_sub hF hw h₁ hv₁ h₂ hv₂
  obtain ⟨U, hU, E, hEc, hUE, hED⟩ := hloc η hη
  have hmemD : ∀ ζ ∈ upperHalfPlane, F ζ ∈ D := fun ζ hζ ↦ by
    rw [← himg]
    exact mem_image_of_mem F hζ
  set Din : Set ℂ := upperHalfPlane ∩ {ζ | ‖ζ - x‖ < r}
  set Dout : Set ℂ := upperHalfPlane ∩ {ζ | r < ‖ζ - x‖}
  have hoin : IsOpen (F '' Din) := isOpen_image_of_injOn hF hinj
    (isOpen_upperHalfPlane.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
  have hoout : IsOpen (F '' Dout) := isOpen_image_of_injOn hF hinj
    (isOpen_upperHalfPlane.inter (isOpen_lt continuous_const (by fun_prop))) inter_subset_left
  have hdisj : Disjoint (F '' Din) (F '' Dout) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba := hinj hb.1 ha.1 hab
    rw [hba] at hb
    exact lt_asymm (show ‖a - x‖ < r from ha.2) (show r < ‖a - x‖ from hb.2)
  have hcover : E ⊆ F '' Din ∪ F '' Dout := by
    intro e he
    obtain ⟨heb, heD⟩ := hED he
    rw [← himg] at heD
    obtain ⟨ζ, hζ, rfl⟩ := heD
    rw [mem_ball, dist_eq_norm] at heb
    rcases lt_trichotomy ‖ζ - x‖ r with h | h | h
    · exact Or.inl ⟨ζ, ⟨hζ, h⟩, rfl⟩
    · exact absurd (hηle ζ hζ h) (not_le.2 heb)
    · exact Or.inr ⟨ζ, ⟨hζ, h⟩, rfl⟩
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0, F (x + y * I) ∈ U ∧ 0 < y ∧ y < r :=
    (hvert.eventually hU).and ((eventually_nhdsWithin_of_forall fun y hy ↦ hy).and
      (nhdsWithin_le_nhds (eventually_lt_nhds hr)))
  obtain ⟨y, hyU, hy0, hyr⟩ := hev.exists
  have hyH : (x : ℂ) + y * I ∈ upperHalfPlane := by
    change 0 < ((x : ℂ) + y * I).im
    simpa using hy0
  have hyin : (x : ℂ) + y * I ∈ Din := by
    refine ⟨hyH, ?_⟩
    change ‖(x : ℂ) + y * I - x‖ < r
    rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hy0]
    exact hyr
  have hyE : F (x + y * I) ∈ E := hUE ⟨hyU, hmemD _ hyH⟩
  have hEin : E ⊆ F '' Din := by
    rcases hEc.subset_or_subset hoin hoout hdisj hcover with h | h
    · exact h
    · exact (Set.disjoint_left.1 hdisj ⟨_, hyin, rfl⟩ (h hyE)).elim
  filter_upwards [hzw.eventually hU] with k hk
  obtain ⟨d, hd, hdk⟩ := hEin (hUE ⟨hk, hmemD _ (hz k)⟩)
  rw [← hinj hd.1 (hz k) hdk]
  exact hd.2

/-! ### Boundary values of `Ψ_p` near the regular real points -/

/-- `s ↦ (s : ℂ)` maps punctured neighbourhoods in `ℝ` to punctured neighbourhoods in `ℂ`. -/
theorem tendsto_ofReal_nhdsNE (t : ℝ) :
    Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hs ↦ ofReal_injective.ne hs⟩

/-- On a punctured neighbourhood of every real point `t`, `s ≠ 0` and `φ(s) ≠ 0`, for an entire
`φ` with `φ(0) ≠ 0` (identity theorem). -/
theorem eventually_ne_zero {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0) (t : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[≠] t, s ≠ 0 ∧ φ (s : ℂ) ≠ 0 := by
  have hne : ∀ᶠ s : ℝ in 𝓝[≠] t, s ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ hs
    · exact nhdsWithin_le_nhds (eventually_ne_nhds ht)
  rcases (hφ.analyticAt (t : ℂ)).eventually_eq_or_eventually_ne
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) (t : ℂ)) with h | h
  · exfalso
    have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ ↦ hφ.analyticAt z) isPreconnected_univ (mem_univ (t : ℂ)) h (mem_univ 0)
    exact h0 hz
  · exact hne.and ((tendsto_ofReal_nhdsNE t).eventually h)

variable {p : ℝ} {φ W : ℂ → ℂ}

/-- Near a real point `t ≠ 0` with `φ(t) ≠ 0`, `Ψ_p` has a limit from `ℍ` at every real point,
and this limit differs from a given `w` on a punctured neighbourhood of `t`: otherwise the
continuation of `W_p` across `t` would be constant near `t` (identity theorem), against the
injectivity of `Ψ_p`. -/
theorem eventually_exists_tendsto_ne (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hinj : InjOn (shiftedMap p W) upperHalfPlane)
    {t : ℝ} (ht : t ≠ 0) (hφt : φ t ≠ 0) (w : ℂ) :
    ∀ᶠ s : ℝ in 𝓝[≠] t, ∃ v, v ≠ w ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 v) := by
  have hc := cauchyContinuation hp hφ (hφ.im_eq_zero hp)
  obtain ⟨r, hr, g, hg, hgW⟩ := PowerIdentityAux.primitiveContinuation_aux hW hc t ht hφt
  set κ : ℂ := (Real.log (extremalValue p / Real.pi) : ℂ)
  have hlim : ∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r →
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (s : ℂ)) (𝓝 (g s - κ)) := fun s hs ↦
    (PowerIdentityAux.tendsto_of_eqOn_ball hg.continuousOn hgW hs).sub_const κ
  have hball : ∀ᶠ s : ℝ in 𝓝[≠] t, (s : ℂ) ∈ ball (t : ℂ) r :=
    nhdsWithin_le_nhds ((continuous_ofReal.tendsto t).eventually (ball_mem_nhds (t : ℂ) hr))
  rcases (hg.analyticAt (ball_mem_nhds _ hr)).eventually_eq_or_eventually_ne
    (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ w + κ) (t : ℂ)) with h | h
  · exfalso
    obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff_ball.1 h
    set δ := min ε r
    have hδ0 : 0 < δ := lt_min hε hr
    have key : ∀ c : ℝ, 0 < c → c < δ → (t : ℂ) + c * I ∈ upperHalfPlane ∧
        shiftedMap p W ((t : ℂ) + c * I) = w := by
      intro c hc0 hcδ
      have hH : (t : ℂ) + c * I ∈ upperHalfPlane := by
        change 0 < ((t : ℂ) + c * I).im
        simpa using hc0
      have hb : (t : ℂ) + c * I ∈ ball (t : ℂ) δ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_eq_abs, abs_of_pos hc0]
        exact hcδ
      refine ⟨hH, ?_⟩
      have h1 : g ((t : ℂ) + c * I) = w + κ := hεg _ (ball_subset_ball (min_le_left _ _) hb)
      have h2 : g ((t : ℂ) + c * I) = W ((t : ℂ) + c * I) :=
        hgW ⟨ball_subset_ball (min_le_right _ _) hb, hH⟩
      change W _ - κ = w
      rw [← h2, h1]
      ring
    obtain ⟨hH1, h1⟩ := key (δ / 2) (by positivity) (by linarith)
    obtain ⟨hH2, h2⟩ := key (δ / 4) (by positivity) (by linarith)
    have h3 := congrArg Complex.im (hinj hH1 hH2 (h1.trans h2.symm))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at h3
    linarith
  · filter_upwards [(tendsto_ofReal_nhdsNE t).eventually h, hball] with s hs hsb
    refine ⟨g s - κ, fun h' ↦ hs ?_, hlim s hsb⟩
    rw [← h']
    ring

/-- The choice of the crosscut: for every `ε > 0` there is `0 < r < ε` such that `Ψ_p` has
limits from `ℍ` different from `w` at `x + r` and at `x - r`. First `x ± r₁` are taken off `0`
and the zeros of `φ` (`eventually_ne_zero`), then `r` near `r₁` with
`eventually_exists_tendsto_ne`. -/
theorem exists_radius (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hinj : InjOn (shiftedMap p W) upperHalfPlane) (x : ℝ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r < ε ∧
      (∃ v, v ≠ w ∧ Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] ((x + r : ℝ) : ℂ)) (𝓝 v)) ∧
      (∃ v, v ≠ w ∧ Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] ((x - r : ℝ) : ℂ)) (𝓝 v)) := by
  have hdφ : Differentiable ℂ φ := hφ.1.1.1.1
  have h0 : φ 0 ≠ 0 := by
    rw [hφ.1.2]
    exact one_ne_zero
  have hplus : ∀ r₀ : ℝ, Tendsto (fun r ↦ x + r) (𝓝[≠] r₀) (𝓝[≠] (x + r₀)) := fun r₀ ↦
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto r₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun r hr ↦ by simpa using hr⟩
  have hminus : ∀ r₀ : ℝ, Tendsto (fun r ↦ x - r) (𝓝[≠] r₀) (𝓝[≠] (x - r₀)) := fun r₀ ↦
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto r₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun r hr ↦ by simpa using hr⟩
  have hIoo : ∀ r₀ ∈ Ioo 0 ε, ∀ᶠ r in 𝓝[≠] r₀, r ∈ Ioo 0 ε := fun r₀ h ↦
    nhdsWithin_le_nhds (Ioo_mem_nhds h.1 h.2)
  obtain ⟨r₁, hr₁, ⟨hp0, hpφ⟩, ⟨hm0, hmφ⟩⟩ := ((hIoo (ε / 2) ⟨by positivity, by linarith⟩).and
    (((hplus (ε / 2)).eventually (eventually_ne_zero hdφ h0 _)).and
      ((hminus (ε / 2)).eventually (eventually_ne_zero hdφ h0 _)))).exists
  obtain ⟨r, hr, h₁, h₂⟩ := ((hIoo r₁ hr₁).and
    (((hplus r₁).eventually (eventually_exists_tendsto_ne hp hφ hW hinj hp0 hpφ w)).and
      ((hminus r₁).eventually (eventually_exists_tendsto_ne hp hφ hW hinj hm0 hmφ w)))).exists
  exact ⟨r, hr.1, hr.2, h₁, h₂⟩

end ShiftedBoundaryAux

open ShiftedBoundaryAux

/-- **Boundary correspondence of `Ψ_p`** (`ShiftedMapBoundaryCorrespondenceStatement`): if
`Ψ_p(x + iy) → w` as `y → 0⁺` and `Ψ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. For every
`ε > 0` the crosscut argument (`eventually_norm_sub_lt`) is applied to the semicircle of radius
`r < ε` given by `exists_radius`, with the local connectivity of `Δ_p` at `w ∈ closure Δ_p`
(`exists_preconnected_inter_imageDomain`). -/
theorem shiftedMapBoundaryCorrespondence (p : ℝ) :
    ShiftedMapBoundaryCorrespondenceStatement p := by
  intro φ W hp hφ hW hconf x w hvert z hz hzw
  have hcl : w ∈ closure (imageDomain p) := by
    refine mem_closure_of_tendsto hvert ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [← hconf.2]
    exact mem_image_of_mem _ (show 0 < ((x : ℂ) + y * I).im by simpa using hy)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hrε, ⟨v₁, hv₁, h₁⟩, ⟨v₂, hv₂, h₂⟩⟩ := exists_radius hp hφ hW hconf.1 x w hε
  filter_upwards [eventually_norm_sub_lt hW.differentiableOn_shiftedMap hconf.1 hconf.2 hr
    (fun η hη ↦ exists_preconnected_inter_imageDomain hp hcl hη) hvert h₁ hv₁ h₂ hv₂ hz hzw]
    with k hk
  rw [dist_eq_norm]
  exact hk.trans hrε

end PWExtremals
