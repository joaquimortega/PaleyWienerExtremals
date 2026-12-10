/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.PhaseMap
public import PWExtremals.Proofs.PhaseSplittingKernel
public import PWExtremals.Proofs.PhaseSplittingFourier
public import PWExtremals.Proofs.PhaseSplittingLaurent

/-!
# Proofs for `PhaseMap`: the representation (6.5)–(6.6) of the phase map

Section 6.2 of the paper (tex lines 1008–1018), plan item Q6 of the `PhaseMap` guide. Helper
lemmas are in the namespace `PWExtremals.PhaseSplittingAux`; the properties of the correction
term `K` (holomorphy, the bound `|K(z)| ≤ C (Re z)^{-1/2}`, the boundary values on `iℝ`), the
vanishing of the Laurent coefficients of index `≥ 2` and the annulus Cauchy formula are in
`PWExtremals.Proofs.PhaseSplittingKernel`, `PhaseSplittingFourier` and `PhaseSplittingLaurent`.

* `phaseSplitting_of_realBoundary`: (6.5)–(6.6) for a phase map, from Lemma 6.3 and the real
  boundary values of `ϱ_p` on `(a_p, ∞)`, with `SchwarzReflectionInput`.
* `phaseContinuation`: the planned theorem (its statement carries a zero enumeration `τ`, so
  `PhaseRealBoundaryStatement` applies).
* `phaseSplitting_of_zeroEnumeration`, `laplaceRepresentation_of_zeroEnumeration`,
  `laplaceRepresentationResonant_of_zeroEnumeration`: the planned `phaseSplitting`,
  `laplaceRepresentation` and `laplaceRepresentationResonant` with the additional hypothesis
  `ZeroEnumerationExistsStatement`. `PhaseRealBoundaryStatement` is stated for a given zero
  enumeration, and the planned hypotheses provide none.

The proof (`phaseSplitting_of_analytic`): the density `ω` (continuity, decay from Lemma 6.4 and
the closed form of Lemma 6.3, local Lipschitz bound); the two reflections of
`R = ϱ - z - 1/2 + 1/p - K` (`exists_reflected_extension`, with `differentiableOn_reflect_imag`
for the reflection in `iℝ`); the growth `R = o(|z|)` (positivity of `Im ϱ` kills the Laurent
coefficients of index `≥ 2`, and `eq_zero_of_rectangle`, Cauchy's theorem on a rectangle against
Lemma 6.4, kills the linear one); and `phaseSplitting_of_remainder`.
-/

@[expose] public noncomputable section

namespace PWExtremals.PhaseSplittingAux

open MeasureTheory Complex Set Filter Topology

/-! ### Schwarz reflection in the imaginary axis -/

/-- The Schwarz reflection principle across `iℝ`, from `SchwarzReflectionInput` by the rotation
`z ↦ iz`: if `g` is holomorphic on `V ∩ {Re z > 0}`, continuous on `V ∩ {Re z ≥ 0}` and purely
imaginary on `V ∩ iℝ`, then `g` extended by `z ↦ -conj (g (-conj z))` is holomorphic on `V`. -/
theorem differentiableOn_reflect_imag (hS : SchwarzReflectionInput) {V : Set ℂ} {g : ℂ → ℂ}
    (hV : IsOpen V) (hsymm : ∀ z ∈ V, -starRingEnd ℂ z ∈ V)
    (hd : DifferentiableOn ℂ g (V ∩ {z | 0 < z.re}))
    (hc : ContinuousOn g (V ∩ {z | 0 ≤ z.re}))
    (hre : ∀ y : ℝ, (y : ℂ) * I ∈ V → (g (y * I)).re = 0) :
    DifferentiableOn ℂ
      (fun z ↦ if 0 ≤ z.re then g z else -starRingEnd ℂ (g (-starRingEnd ℂ z))) V := by
  set U : Set ℂ := (fun w ↦ -I * w) ⁻¹' V with hU
  set f : ℂ → ℂ := fun w ↦ I * g (-I * w) with hf
  have hre' : ∀ w : ℂ, (-I * w).re = w.im := fun w ↦ by simp
  have hUo : IsOpen U := hV.preimage (by fun_prop)
  have hUs : ∀ w ∈ U, starRingEnd ℂ w ∈ U := by
    intro w hw
    have h := hsymm _ hw
    simp only [hU, mem_preimage] at h ⊢
    convert h using 1
    simp [map_mul, map_neg, Complex.conj_I]
  have hmapsd : MapsTo (fun w ↦ -I * w) (U ∩ upperHalfPlane) (V ∩ {z | 0 < z.re}) :=
    fun w hw ↦ ⟨hw.1, by have h : 0 < w.im := hw.2; simpa [hre'] using h⟩
  have hmapsc : MapsTo (fun w ↦ -I * w) (U ∩ {w | 0 ≤ w.im}) (V ∩ {z | 0 ≤ z.re}) :=
    fun w hw ↦ ⟨hw.1, by simpa [hre'] using hw.2⟩
  have hfd : DifferentiableOn ℂ f (U ∩ upperHalfPlane) :=
    (hd.comp (by fun_prop) hmapsd).const_mul I
  have hfc : ContinuousOn f (U ∩ {w | 0 ≤ w.im}) :=
    continuousOn_const.mul (hc.comp (by fun_prop) hmapsc)
  have hfr : ∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0 := by
    intro x hx
    have e : -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
    have hx' : ((-x : ℝ) : ℂ) * I ∈ V := by
      have : -I * (x : ℂ) ∈ V := hx
      rwa [e] at this
    simp only [hf, e, mul_im, I_re, zero_mul, I_im, one_mul, zero_add]
    exact hre _ hx'
  have hF := hS U f hUo hUs hfd hfc hfr
  have hmapsI : MapsTo (fun z ↦ I * z) V U := fun z hz ↦ by
    simp only [hU, mem_preimage]
    convert hz using 1
    ring_nf
    simp
  have hG := (hF.comp (by fun_prop) hmapsI).const_mul (-I)
  refine hG.congr fun z _ ↦ ?_
  simp only [Function.comp_apply, hf]
  have hIm : (I * z).im = z.re := by simp
  by_cases hz : 0 ≤ z.re
  · have hz' : 0 ≤ (I * z).im := by rw [hIm]; exact hz
    simp only [hz, hz', ↓reduceIte]
    ring_nf
    simp
  · have hz' : ¬ 0 ≤ (I * z).im := by rw [hIm]; exact hz
    simp only [hz, hz', ↓reduceIte]
    have e1 : -I * starRingEnd ℂ (I * z) = -starRingEnd ℂ z := by
      simp only [map_mul, Complex.conj_I]
      ring_nf
      simp
    rw [e1, map_mul, Complex.conj_I]
    ring_nf
    simp

/-! ### The two reflections of the remainder (Q6(b), Q6(e)) -/

/-- The quarter plane `{Re z > 0, Im z > 0, |z| > a}` is open. -/
theorem isOpen_quarter (a : ℝ) : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖} :=
  (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const continuous_norm))

/-- The half plane `{Im z > 0, |z| > a}` is open. -/
theorem isOpen_upperOut (a : ℝ) : IsOpen {z : ℂ | 0 < z.im ∧ a < ‖z‖} :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const continuous_norm)

/-- The points `iy`, `y > a > 0`, lie in the closure of the quarter plane outside the disc. -/
theorem mem_closure_quarter {a y : ℝ} (ha : 0 < a) (hy : a < y) :
    (y : ℂ) * I ∈ closure {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖} := by
  have hy0 : 0 < y := ha.trans hy
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε : ℝ ↦ (y : ℂ) * I + ε) ?_ ?_
  · have h : Tendsto (fun ε : ℝ ↦ (y : ℂ) * I + ε) (𝓝 0) (𝓝 ((y : ℂ) * I + ((0 : ℝ) : ℂ))) :=
      (continuous_const.add continuous_ofReal).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    refine ⟨by simpa using hε', by simpa using hy0, ?_⟩
    calc a < y := hy
      _ = |((y : ℂ) * I + ε).im| := by simp [abs_of_pos hy0]
      _ ≤ ‖(y : ℂ) * I + ε‖ := abs_im_le_norm _

/-- The real points `x`, `|x| > a`, lie in the closure of `{Im z > 0, |z| > a}`. -/
theorem mem_closure_upperOut {a x : ℝ} (hx : a < |x|) :
    (x : ℂ) ∈ closure {z : ℂ | 0 < z.im ∧ a < ‖z‖} := by
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε : ℝ ↦ (x : ℂ) + ε * I) ?_ ?_
  · have h : Tendsto (fun ε : ℝ ↦ (x : ℂ) + ε * I) (𝓝 0) (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    refine ⟨by simpa using hε', ?_⟩
    calc a < |x| := hx
      _ = |((x : ℂ) + ε * I).re| := by simp
      _ ≤ ‖(x : ℂ) + ε * I‖ := abs_re_le_norm _

/-- The two reflections of the remainder (guide Q6(b) and Q6(e)): a function `R₀` holomorphic on
the quarter plane `{Re z > 0, Im z > 0, |z| > a}`, with purely imaginary boundary values on
`{iy : y > a}` and real boundary values on `(a, ∞)`, extends to a function holomorphic on
`{|z| > a}` with `R(conj z) = conj R(z)` and `R(-conj z) = -conj R(z)`. -/
theorem exists_reflected_extension (hS : SchwarzReflectionInput) {a : ℝ} (ha : 0 < a)
    {R₀ : ℂ → ℂ} (hd : DifferentiableOn ℂ R₀ {z | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖})
    (himag : ∀ y : ℝ, a < y →
      ∃ w : ℂ, Tendsto R₀ (𝓝[{z | 0 < z.re}] ((y : ℂ) * I)) (𝓝 w) ∧ w.re = 0)
    (hreal : ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto R₀ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ))) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R {z | a < ‖z‖} ∧
      (∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z)) ∧
      (∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z)) ∧
      ∀ z : ℂ, 0 < z.re → 0 < z.im → a < ‖z‖ → R z = R₀ z := by
  set Q : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖}
  set H : Set ℂ := {z | 0 < z.im ∧ a < ‖z‖}
  have hQo : IsOpen Q := isOpen_quarter a
  have hHo : IsOpen H := isOpen_upperOut a
  -- first extension, to the imaginary axis
  set g := extendFrom Q R₀
  have hg1 : ∀ z ∈ Q, g z = R₀ z := fun z hz ↦
    extendFrom_eq (subset_closure hz)
      ((hd.continuousOn.continuousAt (hQo.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  have himag' : ∀ y : ℝ, a < y → ∃ w : ℂ, Tendsto R₀ (𝓝[Q] ((y : ℂ) * I)) (𝓝 w) ∧
      w.re = 0 ∧ g ((y : ℂ) * I) = w := by
    intro y hy
    obtain ⟨w, hw, hw0⟩ := himag y hy
    have hw' : Tendsto R₀ (𝓝[Q] ((y : ℂ) * I)) (𝓝 w) :=
      hw.mono_left (nhdsWithin_mono _ fun z hz ↦ hz.1)
    exact ⟨w, hw', hw0, extendFrom_eq (mem_closure_quarter ha hy) hw'⟩
  have hax : ∀ z ∈ H, z.re = 0 → ∃ y : ℝ, z = (y : ℂ) * I ∧ a < y := by
    intro z hz hz0
    have e : z = ((z.im : ℝ) : ℂ) * I := Complex.ext (by simp [hz0]) (by simp)
    refine ⟨z.im, e, ?_⟩
    have h2 := hz.2
    rw [e] at h2
    simpa [abs_of_pos hz.1] using h2
  have hgc : ContinuousOn g (H ∩ {z | 0 ≤ z.re}) := by
    refine continuousOn_extendFrom (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases (show (0 : ℝ) ≤ z.re from hz.2).lt_or_eq with h | h
      · exact subset_closure ⟨h, hz.1.1, hz.1.2⟩
      · obtain ⟨y, rfl, hy⟩ := hax z hz.1 h.symm
        exact mem_closure_quarter ha hy
    · rcases (show (0 : ℝ) ≤ z.re from hz.2).lt_or_eq with h | h
      · exact ⟨R₀ z, (hd.continuousOn.continuousAt
          (hQo.mem_nhds ⟨h, hz.1.1, hz.1.2⟩)).tendsto.mono_left nhdsWithin_le_nhds⟩
      · obtain ⟨y, rfl, hy⟩ := hax z hz.1 h.symm
        obtain ⟨w, hw, -, -⟩ := himag' y hy
        exact ⟨w, hw⟩
  have hgd : DifferentiableOn ℂ g (H ∩ {z | 0 < z.re}) :=
    (hd.congr fun z hz ↦ hg1 z hz).mono fun z hz ↦ ⟨hz.2, hz.1.1, hz.1.2⟩
  have hgre : ∀ y : ℝ, (y : ℂ) * I ∈ H → (g (y * I)).re = 0 := by
    intro y hy
    have hy0 : 0 < y := by simpa using hy.1
    have hy' : a < y := by simpa [abs_of_pos hy0] using hy.2
    obtain ⟨w, -, hw0, hgw⟩ := himag' y hy'
    rw [hgw, hw0]
  have hHs : ∀ z ∈ H, -starRingEnd ℂ z ∈ H := fun z hz ↦
    ⟨by simpa using hz.1, by simpa using hz.2⟩
  set R₁ : ℂ → ℂ := fun z ↦ if 0 ≤ z.re then g z else -starRingEnd ℂ (g (-starRingEnd ℂ z))
    with hR₁
  have hR₁d : DifferentiableOn ℂ R₁ H := differentiableOn_reflect_imag hS hHo hHs hgd hgc hgre
  have hR₁Q : ∀ z ∈ Q, R₁ z = R₀ z := fun z hz ↦ by
    simp only [hR₁, hz.1.le, ↓reduceIte]
    exact hg1 z hz
  have hR₁s : ∀ z ∈ H, R₁ (-starRingEnd ℂ z) = -starRingEnd ℂ (R₁ z) := by
    intro z hz
    have hre : (-starRingEnd ℂ z).re = -z.re := by simp
    rcases lt_trichotomy z.re 0 with h | h | h
    · have h1 : 0 ≤ (-starRingEnd ℂ z).re := by rw [hre]; linarith
      have h2 : ¬ 0 ≤ z.re := not_le.2 h
      simp only [hR₁, h1, h2, ↓reduceIte, Complex.conj_conj, neg_neg, map_neg]
    · obtain ⟨y, rfl, hy⟩ := hax z hz h
      have hzz : -starRingEnd ℂ ((y : ℂ) * I) = (y : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hzz]
      obtain ⟨w, -, hw0, hgw⟩ := himag' y hy
      have h0 : 0 ≤ ((y : ℂ) * I).re := by simp
      simp only [hR₁, h0, ↓reduceIte]
      rw [hgw]
      apply Complex.ext <;> simp [hw0]
    · have h1 : ¬ 0 ≤ (-starRingEnd ℂ z).re := by rw [hre]; linarith
      simp only [hR₁, h1, h.le, ↓reduceIte, neg_neg, Complex.conj_conj, map_neg]
  -- second extension, to the real axis
  set U : Set ℂ := {z | a < ‖z‖} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_norm
  set f := extendFrom H R₁
  have hf1 : ∀ z ∈ H, f z = R₁ z := fun z hz ↦
    extendFrom_eq (subset_closure hz)
      ((hR₁d.continuousOn.continuousAt (hHo.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
  have hsymlim : ∀ x w : ℂ, Tendsto R₁ (𝓝[H] x) (𝓝 w) →
      Tendsto R₁ (𝓝[H] (-starRingEnd ℂ x)) (𝓝 (-starRingEnd ℂ w)) := by
    intro x w hw
    have hc : Continuous fun z : ℂ ↦ -starRingEnd ℂ z := continuous_conj.neg
    have hm : Tendsto (fun z ↦ -starRingEnd ℂ z) (𝓝[H] (-starRingEnd ℂ x)) (𝓝[H] x) := by
      have h := (hc.continuousWithinAt (s := H) (x := -starRingEnd ℂ x)).tendsto_nhdsWithin
        (t := H) (fun z hz ↦ hHs z hz)
      simpa using h
    have h2 := (hc.tendsto w).comp (hw.comp hm)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h3 := hR₁s (-starRingEnd ℂ z) (hHs z hz)
    simp only [map_neg, Complex.conj_conj, neg_neg] at h3
    simp only [Function.comp_apply, h3]
  have hlimpos : ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto R₁ (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := by
    intro x hx
    obtain ⟨r, hr⟩ := hreal x hx
    have hmono : 𝓝[H] (x : ℂ) ≤ 𝓝[upperHalfPlane] (x : ℂ) :=
      nhdsWithin_mono _ fun z (hz : z ∈ H) ↦ (hz.1 : z ∈ upperHalfPlane)
    refine ⟨r, (hr.mono_left hmono).congr' ?_⟩
    have hx0 : (0 : ℝ) < (x : ℂ).re := by simpa using ha.trans hx
    have hN : {z : ℂ | 0 < z.re} ∈ 𝓝 (x : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hx0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hN] with z hz hz'
    exact (hR₁Q z ⟨hz', hz.1, hz.2⟩).symm
  have hlim : ∀ x : ℝ, a < |x| → ∃ r : ℝ, Tendsto R₁ (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := by
    intro x hx
    rcases lt_or_ge x 0 with h | h
    · have hx' : a < -x := by rwa [abs_of_neg h] at hx
      obtain ⟨r, hr⟩ := hlimpos (-x) hx'
      refine ⟨-r, ?_⟩
      have h3 := hsymlim _ _ hr
      simpa using h3
    · exact hlimpos x (by rwa [abs_of_nonneg h] at hx)
  have hrealpt : ∀ z ∈ U, z.im = 0 → ∃ x : ℝ, z = x ∧ a < |x| := by
    intro z hz hz0
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz0])
    refine ⟨z.re, e, ?_⟩
    have h2 : a < ‖z‖ := hz
    rw [e] at h2
    simpa using h2
  have hfc : ContinuousOn f (U ∩ {z | 0 ≤ z.im}) := by
    refine continuousOn_extendFrom (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
      · exact subset_closure ⟨h, hz.1⟩
      · obtain ⟨x, rfl, hx⟩ := hrealpt z hz.1 h.symm
        exact mem_closure_upperOut hx
    · rcases (show (0 : ℝ) ≤ z.im from hz.2).lt_or_eq with h | h
      · exact ⟨R₁ z, (hR₁d.continuousOn.continuousAt (hHo.mem_nhds ⟨h, hz.1⟩)).tendsto.mono_left
          nhdsWithin_le_nhds⟩
      · obtain ⟨x, rfl, hx⟩ := hrealpt z hz.1 h.symm
        obtain ⟨r, hr⟩ := hlim x hx
        exact ⟨r, hr⟩
  have hfd : DifferentiableOn ℂ f (U ∩ upperHalfPlane) :=
    (hR₁d.congr fun z hz ↦ hf1 z hz).mono fun z hz ↦ ⟨hz.2, hz.1⟩
  have hfval : ∀ x : ℝ, a < |x| →
      ∃ r : ℝ, f x = r ∧ Tendsto R₁ (𝓝[H] (x : ℂ)) (𝓝 (r : ℂ)) := by
    intro x hx
    obtain ⟨r, hr⟩ := hlim x hx
    exact ⟨r, extendFrom_eq (mem_closure_upperOut hx) hr, hr⟩
  have hfr : ∀ x : ℝ, (x : ℂ) ∈ U → (f x).im = 0 := by
    intro x hx
    have hx' : a < |x| := by simpa [hU] using hx
    obtain ⟨r, hr, -⟩ := hfval x hx'
    rw [hr]
    simp
  have hR := hS U f hUo (fun z hz ↦ by simpa [hU] using hz) hfd hfc hfr
  refine ⟨_, hR, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z h1 h2 h3 ↦ ?_⟩
  · rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 : 0 ≤ (starRingEnd ℂ z).im := by simp only [conj_im]; linarith
      have h2 : ¬ 0 ≤ z.im := not_le.2 h
      simp only [h1, h2, ↓reduceIte, Complex.conj_conj]
    · obtain ⟨x, rfl, hx⟩ := hrealpt z hz h
      obtain ⟨r, hr, -⟩ := hfval x hx
      simp [hr]
    · have h1 : ¬ 0 ≤ (starRingEnd ℂ z).im := by simp only [conj_im]; linarith
      simp only [h1, h.le, ↓reduceIte, Complex.conj_conj]
  · rcases lt_trichotomy z.im 0 with h | h | h
    · have h1 : ¬ 0 ≤ (-starRingEnd ℂ z).im := by simp only [neg_im, conj_im, neg_neg]; linarith
      have h2 : ¬ 0 ≤ z.im := not_le.2 h
      simp only [h1, h2, ↓reduceIte]
      have hmz : -z ∈ H := ⟨by simp only [neg_im]; linarith, by simpa using hz⟩
      have hcz : starRingEnd ℂ z ∈ H := ⟨by simp only [conj_im]; linarith, by simpa using hz⟩
      have e : starRingEnd ℂ (-starRingEnd ℂ z) = -z := by simp
      rw [e, hf1 _ hmz, hf1 _ hcz, Complex.conj_conj]
      have h3 := hR₁s _ hcz
      rw [Complex.conj_conj] at h3
      rw [h3]
      simp
    · obtain ⟨x, rfl, hx⟩ := hrealpt z hz h
      obtain ⟨r, hr, hrl⟩ := hfval x hx
      have hx' : a < |-x| := by rwa [abs_neg]
      obtain ⟨r', hr', hrl'⟩ := hfval (-x) hx'
      have h3 := hsymlim _ _ hrl
      have e1 : -starRingEnd ℂ (x : ℂ) = ((-x : ℝ) : ℂ) := by simp
      rw [e1] at h3
      have hnb := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_upperOut hx')
      have huniq := tendsto_nhds_unique hrl' h3
      have h0 : (0 : ℝ) ≤ ((x : ℂ)).im := by simp
      have h0' : (0 : ℝ) ≤ (-starRingEnd ℂ (x : ℂ)).im := by simp
      simp only [h0, h0', ↓reduceIte]
      rw [e1, hr, hr', huniq]
    · have h1 : 0 ≤ (-starRingEnd ℂ z).im := by simp only [neg_im, conj_im, neg_neg]; linarith
      have hzH : z ∈ H := ⟨h, hz⟩
      simp only [h1, h.le, ↓reduceIte]
      rw [hf1 _ (hHs z hzH), hf1 _ hzH]
      exact hR₁s z hzH
  · simp only [h2.le, ↓reduceIte]
    rw [hf1 _ ⟨h2, h3⟩]
    exact hR₁Q z ⟨h1, h2, h3⟩

/-! ### The density `ω(t) = Re ϱ(it) - 1/2 + 1/p` (Q6(c)) -/

/-- The points `it`, `t ≥ a > 0`, lie in the closed quarter plane outside the disc. -/
theorem ofReal_mul_I_mem_quarter {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    (t : ℂ) * I ∈ {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} := by
  have ht0 : 0 < t := ha.trans_le ht
  refine ⟨by simp, by simpa using ht0, ?_⟩
  simpa [abs_of_pos ht0] using ht

/-- `t ↦ Re ρ(it) - c` is continuous on `[a, ∞)` when `ρ` is holomorphic on an open set containing
the closed quarter plane outside the disc of radius `a`. -/
theorem continuousOn_re_mul_I {a c : ℝ} {ρ : ℂ → ℂ} {Ω : Set ℂ} (ha : 0 < a)
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω) (hρd : DifferentiableOn ℂ ρ Ω) :
    ContinuousOn (fun t : ℝ ↦ (ρ (t * I)).re - c) (Ici a) := by
  have hmaps : MapsTo (fun t : ℝ ↦ (t : ℂ) * I) (Ici a) Ω :=
    fun t ht ↦ hquad (ofReal_mul_I_mem_quarter ha ht)
  exact (continuous_re.comp_continuousOn
    (hρd.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousOn
      hmaps)).sub continuousOn_const

/-- The decay `|ω(t)| ≤ C_ε e^{-(2π - ε)t}` for every `t > a`: Lemma 6.4 for large `t`, and
continuity on `[a, T]` (this uses `ia ∈ Ω_p`, the closed form of Lemma 6.3). -/
theorem decay_re_mul_I {a c : ℝ} {ρ : ℂ → ℂ} {Ω : Set ℂ} (ha : 0 < a)
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hdec : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - c| ≤ C * Real.exp (-((2 - ε) * Real.pi * y))) :
    ∀ ε > 0, ∃ C : ℝ, ∀ t > a,
      |(ρ (t * I)).re - c| ≤ C * Real.exp (-((2 * Real.pi - ε) * t)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hdec (ε / Real.pi) (div_pos hε Real.pi_pos)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set T' := max T a
  have hcont : ContinuousOn (fun t : ℝ ↦ |(ρ (t * I)).re - c| * Real.exp ((2 * Real.pi - ε) * t))
      (Icc a T') :=
    ((continuousOn_re_mul_I ha hquad hρd).mono Icc_subset_Ici_self).abs.mul
      (by fun_prop : Continuous fun t : ℝ ↦ Real.exp ((2 * Real.pi - ε) * t)).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max C M, fun t ht ↦ ?_⟩
  have hexp : 0 < Real.exp (-((2 * Real.pi - ε) * t)) := Real.exp_pos _
  rcases le_or_gt T' t with h | h
  · have h1 := hT t (le_trans (le_max_left _ _) h)
    have e : (2 - ε / Real.pi) * Real.pi * t = (2 * Real.pi - ε) * t := by
      field_simp
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp.le)
  · have h1 := hM t ⟨ht.le, h.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have e : |(ρ (t * I)).re - c| = |(ρ (t * I)).re - c| * Real.exp ((2 * Real.pi - ε) * t) *
        Real.exp (-((2 * Real.pi - ε) * t)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (h1.trans (le_max_right _ _)) hexp.le

/-- `t ↦ Re ρ(it) - c` is Lipschitz near every `y₀ > a` (`ρ` is holomorphic near `iy₀`). -/
theorem exists_lipschitzOnWith_re_mul_I {a c : ℝ} {ρ : ℂ → ℂ} {Ω : Set ℂ} (ha : 0 < a)
    (hΩ : IsOpen Ω) (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω)
    (hρd : DifferentiableOn ℂ ρ Ω) {y₀ : ℝ} (hy₀ : a < y₀) :
    ∃ δ > 0, ∃ L : NNReal,
      LipschitzOnWith L (fun t : ℝ ↦ (ρ (t * I)).re - c) (Ioo (y₀ - δ) (y₀ + δ)) := by
  have hmem : (y₀ : ℂ) * I ∈ Ω := hquad (ofReal_mul_I_mem_quarter ha hy₀.le)
  have hcd : ContDiffAt ℂ 1 ρ ((y₀ : ℂ) * I) :=
    (hρd.contDiffOn hΩ).contDiffAt (hΩ.mem_nhds hmem)
  have hlin : ContDiffAt ℝ 1 (fun t : ℝ ↦ (t : ℂ) * I) y₀ :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).contDiffAt
  have hcomp : ContDiffAt ℝ 1 (fun t : ℝ ↦ ρ ((t : ℂ) * I)) y₀ :=
    (hcd.restrict_scalars ℝ).comp y₀ hlin
  obtain ⟨L, s, hs, hL⟩ := hcomp.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨δ, hδ, L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [← Real.ball_eq_Ioo] at hx hy
  have h := hL.dist_le_mul x (hball hx) y (hball hy)
  rw [Real.dist_eq]
  calc |(ρ (x * I)).re - c - ((ρ (y * I)).re - c)| = |(ρ (x * I) - ρ (y * I)).re| := by
        rw [sub_re]; ring_nf
    _ ≤ ‖ρ (x * I) - ρ (y * I)‖ := abs_re_le_norm _
    _ = dist (ρ (x * I)) (ρ (y * I)) := (dist_eq_norm _ _).symm
    _ ≤ L * dist x y := h

/-- The density is integrable on `(a, ∞)` and bounded there (from the decay with `ε = π`). -/
theorem integrableOn_re_mul_I {a c : ℝ} {ρ : ℂ → ℂ} {Ω : Set ℂ} (ha : 0 < a)
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hdec : ∀ ε > 0, ∃ C : ℝ, ∀ t > a,
      |(ρ (t * I)).re - c| ≤ C * Real.exp (-((2 * Real.pi - ε) * t))) :
    IntegrableOn (fun t : ℝ ↦ (ρ (t * I)).re - c) (Ioi a) ∧
      ∃ B : ℝ, ∀ t > a, |(ρ (t * I)).re - c| ≤ B := by
  obtain ⟨C, hC⟩ := hdec Real.pi Real.pi_pos
  have hC' : ∀ t > a, |(ρ (t * I)).re - c| ≤ max C 0 * Real.exp (-Real.pi * t) := by
    intro t ht
    have e : -((2 * Real.pi - Real.pi) * t) = -Real.pi * t := by ring
    have h := hC t ht
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨?_, max C 0, fun t ht ↦ ?_⟩
  · refine Integrable.mono' ((exp_neg_integrableOn_Ioi a Real.pi_pos).const_mul (max C 0))
      (((continuousOn_re_mul_I ha hquad hρd).mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hC' t ht
  · have ht0 : 0 < t := ha.trans ht
    calc |(ρ (t * I)).re - c| ≤ max C 0 * Real.exp (-Real.pi * t) := hC' t ht
      _ ≤ max C 0 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
          rw [Real.exp_le_one_iff]
          nlinarith [Real.pi_pos, ht0]
      _ = max C 0 := mul_one _

/-! ### The linear coefficient of the remainder (Q6(f)) -/

/-- The horizontal sides of the rectangle `[0, 1] × [Y, 2Y]`: if `ρ = z + c + K + R` on the
quarter plane, `|K(z)| ≤ C (Re z)^{-1/2}` and `R = d₀ + d₁ z + O(1)`, then
`|∫₀¹ (ρ - z - c)(x + iY) dx| ≤ 2C + |d₀| + |d₁|(1 + Y) + M`. -/
theorem norm_integral_horizontal_le {a c C M r₀ Y : ℝ} {ρ K R : ℂ → ℂ} {d₀ d₁ : ℂ}
    (hY : a < Y) (hYr : r₀ ≤ Y)
    (hsplit : ∀ z : ℂ, 0 < z.re → 0 < z.im → a < ‖z‖ → ρ z = z + c + K z + R z)
    (hK : ∀ z : ℂ, 0 < z.re → 0 ≤ z.im → ‖K z‖ ≤ C * z.re ^ (-(1 / 2 : ℝ)))
    (hR : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖R z - d₀ - d₁ * z‖ ≤ M) (hY0 : 0 < Y) :
    ‖∫ x in (0 : ℝ)..1, (ρ (x + Y * I) - (x + Y * I) - c)‖ ≤
      2 * C + (‖d₀‖ + ‖d₁‖ * (1 + Y) + M) := by
  set G := ‖d₀‖ + ‖d₁‖ * (1 + Y) + M
  have hg : IntervalIntegrable (fun x : ℝ ↦ C * x ^ (-(1 / 2 : ℝ)) + G) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C).add
      intervalIntegrable_const
  have hint : ∫ x in (0 : ℝ)..1, (C * x ^ (-(1 / 2 : ℝ)) + G) = 2 * C + G := by
    rw [intervalIntegral.integral_add
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), intervalIntegral.integral_const]
    norm_num
    ring
  rw [← hint]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun x hx ↦ ?_) hg
  obtain ⟨hx0, hx1⟩ := hx
  set z : ℂ := x + Y * I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = Y := by simp [hz]
  have hzn : Y ≤ ‖z‖ := by
    calc Y = |z.im| := by rw [hzim, abs_of_pos hY0]
      _ ≤ ‖z‖ := abs_im_le_norm _
  have hzn' : ‖z‖ ≤ 1 + Y := by
    calc ‖z‖ ≤ |z.re| + |z.im| := norm_le_abs_re_add_abs_im _
      _ = x + Y := by rw [hzre, hzim, abs_of_pos hx0, abs_of_pos hY0]
      _ ≤ 1 + Y := by linarith
  have hs := hsplit z (by rw [hzre]; exact hx0) (by rw [hzim]; exact hY0) (hY.trans_le hzn)
  have e : ρ z - z - c = K z + ((R z - d₀ - d₁ * z) + d₀ + d₁ * z) := by rw [hs]; ring
  rw [e]
  have h1 := hK z (by rw [hzre]; exact hx0) (by rw [hzim]; exact hY0.le)
  rw [hzre] at h1
  have h2 := hR z (hYr.trans hzn)
  calc ‖K z + ((R z - d₀ - d₁ * z) + d₀ + d₁ * z)‖
      ≤ ‖K z‖ + (‖R z - d₀ - d₁ * z‖ + ‖d₀‖ + ‖d₁‖ * ‖z‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _)) ?_)
        rw [norm_mul]
    _ ≤ C * x ^ (-(1 / 2 : ℝ)) + (M + ‖d₀‖ + ‖d₁‖ * (1 + Y)) := by
        gcongr
    _ = C * x ^ (-(1 / 2 : ℝ)) + G := by ring


/-- The linear coefficient vanishes (guide Q6(f), last step): if `ρ = z + c + K + R` on the
quarter plane with `R = d₀ + d₁ z + O(1)` and `|K(z)| ≤ C (Re z)^{-1/2}`, and along the
imaginary axis `Re ρ(iy) - c` is bounded and `Im ρ(iy) / y → 1` (Lemma 6.4), then `d₁ = 0`.
Cauchy's theorem on the rectangle `[0, 1] × [Y, 2Y]` (inside the domain of `ρ`) compares
`∫_Y^{2Y} (ρ - z - c)(1 + iy) dy = (3/2) i d₁ Y² + O(Y)` with the integral along `iℝ`, which is
`o(Y²)`. -/
theorem eq_zero_of_rectangle {a c C M r₀ : ℝ} {ρ K R : ℂ → ℂ} {Ω : Set ℂ} {d₀ d₁ : ℂ}
    (ha : 0 < a) (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω)
    (hρd : DifferentiableOn ℂ ρ Ω)
    (hsplit : ∀ z : ℂ, 0 < z.re → 0 < z.im → a < ‖z‖ → ρ z = z + c + K z + R z)
    (hK : ∀ z : ℂ, 0 < z.re → 0 ≤ z.im → ‖K z‖ ≤ C * z.re ^ (-(1 / 2 : ℝ)))
    (hR : ∀ z : ℂ, r₀ ≤ ‖z‖ → ‖R z - d₀ - d₁ * z‖ ≤ M)
    (hre : ∃ B Y₁ : ℝ, ∀ y ≥ Y₁, |(ρ (y * I)).re - c| ≤ B)
    (him : Tendsto (fun y : ℝ ↦ (ρ (y * I)).im / y) atTop (𝓝 1))
    (hhor : ∀ Y : ℝ, a < Y → r₀ ≤ Y → 0 < Y →
      ‖∫ x in (0 : ℝ)..1, (ρ (x + Y * I) - (x + Y * I) - c)‖ ≤
        2 * C + (‖d₀‖ + ‖d₁‖ * (1 + Y) + M)) :
    d₁ = 0 := by
  obtain ⟨B, Y₁, hB⟩ := hre
  by_contra hne
  have hd : 0 < ‖d₁‖ := norm_pos_iff.2 hne
  set ε := ‖d₁‖ / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Y₂, hY₂⟩ : ∃ Y₂ : ℝ, ∀ y ≥ Y₂, |(ρ (y * I)).im - y| ≤ ε * y := by
    have h := him.eventually (Metric.ball_mem_nhds 1 hε0)
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
    refine ⟨Y, fun y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hY y hy
    rw [Real.dist_eq] at h1
    have e : (ρ (y * I)).im - y = ((ρ (y * I)).im / y - 1) * y := by field_simp
    rw [e, abs_mul, abs_of_pos h2]
    exact mul_le_mul_of_nonneg_right h1.le h2.le
  set E := |B| + ‖d₀‖ + 4 * ‖d₁‖ + |M| + |C| + |4 * C + 2 * ‖d₀‖ + 2 * ‖d₁‖ + 2 * M| with hE
  have hE0 : 0 ≤ E := by positivity
  set Y := max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) + 1
  have hYa : a < Y := by
    have : a ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    linarith
  have hYr : r₀ ≤ Y := by
    have : r₀ ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
    linarith
  have hY1 : Y₁ ≤ Y := by
    have : Y₁ ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    linarith
  have hY2 : Y₂ ≤ Y := by
    have : Y₂ ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    linarith
  have hYone : 1 ≤ Y := by
    have : 1 ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_right (le_max_left _ _)
    linarith
  have hYE : E / ε < Y := by
    have : E / ε ≤ max (max (max a r₀) (max Y₁ Y₂)) (max 1 (E / ε)) :=
      le_max_of_le_right (le_max_right _ _)
    linarith
  have hY0 : 0 < Y := ha.trans hYa
  set f : ℂ → ℂ := fun z ↦ ρ z - z - c with hf
  have hsub : uIcc (0 : ℝ) 1 ×ℂ uIcc Y (2 * Y) ⊆ Ω := by
    intro z hz
    rw [Complex.mem_reProdIm, Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by linarith)] at hz
    refine hquad ⟨hz.1.1, by linarith [hz.2.1], ?_⟩
    calc a ≤ Y := hYa.le
      _ ≤ |z.im| := by rw [abs_of_pos (by linarith [hz.2.1])]; exact hz.2.1
      _ ≤ ‖z‖ := abs_im_le_norm _
  have hdiff : DifferentiableOn ℂ f (uIcc (0 : ℝ) 1 ×ℂ uIcc Y (2 * Y)) :=
    ((hρd.mono hsub).sub differentiableOn_id).sub_const (c : ℂ)
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨0, Y⟩ ⟨1, 2 * Y⟩ hdiff
  dsimp only at hrect
  set A₁ := ∫ x in (0 : ℝ)..1, f (x + Y * I)
  set A₂ := ∫ x in (0 : ℝ)..1, f (x + ((2 * Y : ℝ) : ℂ) * I)
  set A₃ := ∫ y in Y..2 * Y, f (((1 : ℝ) : ℂ) + y * I) with hA₃
  set A₄ := ∫ y in Y..2 * Y, f (((0 : ℝ) : ℂ) + y * I) with hA₄
  have h34 : A₃ = A₄ + I * A₁ - I * A₂ := by
    simp only [smul_eq_mul] at hrect
    linear_combination (-I) * hrect + (A₃ - A₄) * I_sq
  -- the vertical side `Re z = 1`
  have hcont : ∀ x₀ : ℝ, x₀ ∈ uIcc (0 : ℝ) 1 →
      IntervalIntegrable (fun y : ℝ ↦ f ((x₀ : ℂ) + y * I)) volume Y (2 * Y) := by
    intro x₀ hx₀
    refine ContinuousOn.intervalIntegrable ?_
    refine hdiff.continuousOn.comp (by fun_prop : Continuous fun y : ℝ ↦
      (x₀ : ℂ) + y * I).continuousOn fun y hy ↦ ?_
    rw [Complex.mem_reProdIm]
    exact ⟨by simpa using hx₀, by simpa using hy⟩
  have hlin : ∫ y in Y..2 * Y, d₁ * I * (y : ℂ) = d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_id]
    congr 2
    ring
  have hb3 : ‖A₃ - d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ)‖ ≤ (‖d₀‖ + ‖d₁‖ + M + C) * Y := by
    rw [← hlin, hA₃, ← intervalIntegral.integral_sub (hcont 1 (by simp))
      ((by fun_prop : Continuous fun y : ℝ ↦ d₁ * I * (y : ℂ)).intervalIntegrable _ _)]
    have hYY : |2 * Y - Y| = Y := by rw [show 2 * Y - Y = Y by ring, abs_of_pos hY0]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖d₀‖ + ‖d₁‖ + M + C)
      fun y hy ↦ ?_).trans_eq (by rw [hYY])
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    set z : ℂ := ((1 : ℝ) : ℂ) + y * I with hz
    have hzre : z.re = 1 := by simp [hz]
    have hzim : z.im = y := by simp [hz]
    have hzn : y ≤ ‖z‖ := by
      calc y = |z.im| := by rw [hzim, abs_of_pos hy0]
        _ ≤ ‖z‖ := abs_im_le_norm _
    have hs := hsplit z (by rw [hzre]; exact one_pos) (by rw [hzim]; exact hy0)
      (hYa.trans (hy.1.trans_le hzn))
    have e : f z - d₁ * I * y = K z + (R z - d₀ - d₁ * z) + d₀ + d₁ := by
      simp only [hf]; rw [hs, hz]; push_cast; ring
    rw [e]
    have h1 := hK z (by rw [hzre]; exact one_pos) (by rw [hzim]; exact hy0.le)
    rw [hzre, Real.one_rpow, mul_one] at h1
    have h2 := hR z (hYr.trans (hy.1.le.trans hzn))
    calc ‖K z + (R z - d₀ - d₁ * z) + d₀ + d₁‖
        ≤ ‖K z‖ + ‖R z - d₀ - d₁ * z‖ + ‖d₀‖ + ‖d₁‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact norm_add_le _ _
      _ ≤ C + M + ‖d₀‖ + ‖d₁‖ := by gcongr
      _ = ‖d₀‖ + ‖d₁‖ + M + C := by ring
  -- the imaginary axis
  have hb4 : ‖A₄‖ ≤ (|B| + 2 * ε * Y) * Y := by
    have hYY : |2 * Y - Y| = Y := by rw [show 2 * Y - Y = Y by ring, abs_of_pos hY0]
    rw [hA₄]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |B| + 2 * ε * Y)
      fun y hy ↦ ?_).trans_eq (by rw [hYY])
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [hf, ofReal_zero, zero_add]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have hre' : (ρ (y * I) - y * I - c).re = (ρ (y * I)).re - c := by simp
    have him' : (ρ (y * I) - y * I - c).im = (ρ (y * I)).im - y := by simp
    rw [hre', him']
    have h1 := hB y (hY1.trans hy.1.le)
    have h2 := hY₂ y (hY2.trans hy.1.le)
    have h3 : ε * y ≤ 2 * ε * Y := by nlinarith [hy.2]
    linarith [le_abs_self B]
  have hb1 := hhor Y hYa hYr hY0
  have hb2 := hhor (2 * Y) (by linarith) (by linarith) (by linarith)
  have hA₁' : A₁ = ∫ x in (0 : ℝ)..1, (ρ (x + Y * I) - (x + Y * I) - c) := rfl
  have hA₂' : A₂ = ∫ x in (0 : ℝ)..1, (ρ (x + ((2 * Y : ℝ) : ℂ) * I) -
      (x + ((2 * Y : ℝ) : ℂ) * I) - c) := rfl
  rw [← hA₁'] at hb1
  rw [← hA₂'] at hb2
  have hnorm : ‖d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ)‖ = ‖d₁‖ * ((3 / 2) * Y ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmain : ‖d₁‖ * ((3 / 2) * Y ^ 2) ≤ (|B| + 2 * ε * Y) * Y +
      (2 * C + (‖d₀‖ + ‖d₁‖ * (1 + Y) + M)) + (2 * C + (‖d₀‖ + ‖d₁‖ * (1 + 2 * Y) + M)) +
      (‖d₀‖ + ‖d₁‖ + M + C) * Y := by
    rw [← hnorm]
    have h1 : ‖d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ)‖ ≤
        ‖A₃‖ + ‖A₃ - d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ)‖ := by
      have := norm_sub_le A₃ (A₃ - d₁ * I * (((3 / 2) * Y ^ 2 : ℝ) : ℂ))
      simpa using this
    have h2 : ‖A₃‖ ≤ ‖A₄‖ + ‖A₁‖ + ‖A₂‖ := by
      rw [h34]
      calc ‖A₄ + I * A₁ - I * A₂‖ ≤ ‖A₄ + I * A₁‖ + ‖I * A₂‖ := norm_sub_le _ _
        _ ≤ ‖A₄‖ + ‖I * A₁‖ + ‖I * A₂‖ := by gcongr; exact norm_add_le _ _
        _ = ‖A₄‖ + ‖A₁‖ + ‖A₂‖ := by simp
    linarith
  have hεY : E * Y < ε * Y * Y := by
    have h := hYE
    rw [div_lt_iff₀ hε0, mul_comm] at h
    exact mul_lt_mul_of_pos_right h hY0
  have hmain' : ‖d₁‖ * Y ^ 2 ≤ Y * (|B| + ‖d₀‖ + 4 * ‖d₁‖ + M + C) +
      (4 * C + 2 * ‖d₀‖ + 2 * ‖d₁‖ + 2 * M) := by
    have k : 2 * ε * Y * Y = ‖d₁‖ * Y ^ 2 / 2 := by rw [hε]; ring
    linarith
  have hC4 : 4 * C + 2 * ‖d₀‖ + 2 * ‖d₁‖ + 2 * M ≤
      |4 * C + 2 * ‖d₀‖ + 2 * ‖d₁‖ + 2 * M| * Y :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hYone)
  have hM : M * Y ≤ |M| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le
  have hCC : C * Y ≤ |C| * Y := mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le
  have hfin : ‖d₁‖ * Y ^ 2 ≤ E * Y := by
    rw [hE]
    linarith
  have hEY : 0 ≤ E * Y := mul_nonneg hE0 hY0.le
  have k2 : ε * Y * Y = ‖d₁‖ * Y ^ 2 / 4 := by rw [hε]; ring
  linarith [hfin, hEY, k2, hεY]

/-! ### Assembly of (6.5)–(6.6) -/
/-- Equations (6.5)–(6.6) from analytic data (guide Q6): `ρ` holomorphic on an open set `Ω`
containing the closed quarter plane outside the disc of radius `a`, with `Im ρ > 0` there, real
boundary values on `(a, ∞)`, and the behaviour of Lemma 6.4 on the imaginary axis. With
`ω(t) = Re ρ(it) - 1/2 + 1/p` and `K = phaseCorrectionK a ω`, the remainder
`R = ρ - z - 1/2 + 1/p - K` has real boundary values on `(a, ∞)` and purely imaginary ones on
`{iy : y > a}`, so it extends by two reflections to `{|z| > a}`; positivity of `Im ρ` and the
bound `|K(z)| ≤ C (Re z)^{-1/2}` kill its Laurent coefficients of index `≥ 2`, and the rectangle
argument kills the linear one, so `R = o(|z|)` and `phaseSplitting_of_remainder` applies. -/
theorem phaseSplitting_of_analytic (hS : SchwarzReflectionInput) {p a : ℝ} {ρ : ℂ → ℂ}
    {Ω : Set ℂ} (ha : 0 < a) (hΩ : IsOpen Ω)
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ Ω)
    (hρd : DifferentiableOn ℂ ρ Ω) (hρim : ∀ z ∈ Ω, 0 < (ρ z).im)
    (hreal : ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto ρ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)))
    (hdec : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - (1 / 2 - 1 / p)| ≤ C * Real.exp (-((2 - ε) * Real.pi * y)))
    (him : Tendsto (fun y : ℝ ↦ (ρ (y * I)).im / y) atTop (𝓝 1)) :
    PhaseSplitting p a ρ := by
  set c : ℝ := 1 / 2 - 1 / p with hc
  set ω : ℝ → ℝ := fun t ↦ (ρ (t * I)).re - c
  have hωc : ContinuousOn ω (Ioi a) :=
    (continuousOn_re_mul_I ha hquad hρd).mono Ioi_subset_Ici_self
  have hdec' : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - c| ≤ C * Real.exp (-((2 - ε) * Real.pi * y)) := by
    simpa [hc] using hdec
  have hωdec := decay_re_mul_I ha hquad hρd hdec'
  obtain ⟨hωi, B, hB⟩ := integrableOn_re_mul_I ha hquad hρd hωdec
  set K := phaseCorrectionK a ω with hK
  have hKd : DifferentiableOn ℂ K {z : ℂ | 0 < z.re} := differentiableOn_phaseCorrectionK hωi
  obtain ⟨CK, hCK⟩ := exists_norm_phaseCorrectionK_le ha.le hωi hB
  have hQΩ : ∀ z : ℂ, 0 < z.re → 0 < z.im → a < ‖z‖ → z ∈ Ω := fun z h1 h2 h3 ↦
    hquad ⟨h1.le, h2, h3.le⟩
  set R₀ : ℂ → ℂ := fun z ↦ ρ z - z - c - K z with hR₀
  have hR₀d : DifferentiableOn ℂ R₀ {z | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖} :=
    (((hρd.mono fun z (hz : z ∈ {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖}) ↦
      hQΩ z hz.1 hz.2.1 hz.2.2).sub differentiableOn_id).sub_const (c : ℂ)).sub
      (hKd.mono fun z (hz : z ∈ {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ a < ‖z‖}) ↦ hz.1)
  have himag : ∀ y : ℝ, a < y →
      ∃ w : ℂ, Tendsto R₀ (𝓝[{z | 0 < z.re}] ((y : ℂ) * I)) (𝓝 w) ∧ w.re = 0 := by
    intro y hy
    obtain ⟨wK, hwK, hwK0⟩ := exists_tendsto_phaseCorrectionK_mul_I ha.le hωi hy
      (exists_lipschitzOnWith_re_mul_I ha hΩ hquad hρd hy)
    have hmem : (y : ℂ) * I ∈ Ω := hquad (ofReal_mul_I_mem_quarter ha hy.le)
    have hρc : Tendsto ρ (𝓝[{z | 0 < z.re}] ((y : ℂ) * I)) (𝓝 (ρ ((y : ℂ) * I))) :=
      ((hρd.differentiableAt (hΩ.mem_nhds hmem)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[{z | 0 < z.re}] ((y : ℂ) * I)) (𝓝 ((y : ℂ) * I)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨ρ ((y : ℂ) * I) - (y : ℂ) * I - c - wK, ((hρc.sub hid).sub tendsto_const_nhds).sub hwK,
      ?_⟩
    rw [sub_re, sub_re, sub_re, hwK0]
    simp
  have hreal' : ∀ x : ℝ, a < x →
      ∃ r : ℝ, Tendsto R₀ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)) := by
    intro x hx
    obtain ⟨r, hr⟩ := hreal x hx
    have hx0 : (0 : ℝ) < (x : ℂ).re := by simpa using ha.trans hx
    have hKc : Tendsto K (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (K x)) :=
      ((hKd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        hx0)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (x : ℂ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨r - x - c - (K x).re, ?_⟩
    have e : (r : ℂ) - x - c - K x = ((r - x - c - (K x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [phaseCorrectionK_ofReal_im a ω x, hK]
    rw [← e]
    exact ((hr.sub hid).sub tendsto_const_nhds).sub hKc
  obtain ⟨R, hRd, hR1, hR2, hRQ⟩ := exists_reflected_extension hS ha hR₀d himag hreal'
  have hsplit : ∀ z : ℂ, 0 < z.re → 0 < z.im → a < ‖z‖ → ρ z = z + c + K z + R z := by
    intro z h1 h2 h3
    rw [hRQ z h1 h2 h3]
    simp only [hR₀]
    ring
  have hlow : ∀ z : ℂ, a < ‖z‖ → 0 < z.re → 0 < z.im →
      -z.im - CK * z.re ^ (-(1 / 2 : ℝ)) ≤ (R z).im := by
    intro z h3 h1 h2
    rw [hRQ z h1 h2 h3]
    have hpos := hρim z (hQΩ z h1 h2 h3)
    have hKz : ‖K z‖ ≤ CK * z.re ^ (-(1 / 2 : ℝ)) := hCK z h1 h2.le
    have hKim : (K z).im ≤ ‖K z‖ := (le_abs_self _).trans (abs_im_le_norm _)
    simp only [hR₀, sub_im, ofReal_im, sub_zero]
    linarith
  have hcoef : ∀ r > a, ∀ n : ℕ, 2 ≤ n → ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * R z = 0 :=
    fun r hr n hn ↦ circleIntegral_inv_pow_mul_eq_zero_of_im_ge ha hRd hR1 hR2 hlow hr hn
  obtain ⟨d₀, d₁, M, r₀, -, hM⟩ := exists_norm_sub_affine_le_of_circleIntegral ha hRd hcoef
  have hreb : ∃ B Y₁ : ℝ, ∀ y ≥ Y₁, |(ρ (y * I)).re - c| ≤ B :=
    ⟨B, a + 1, fun y hy ↦ hB y (by linarith)⟩
  have hd₁ : d₁ = 0 := eq_zero_of_rectangle ha hquad hρd hsplit hCK hM hreb him
    fun Y hYa hYr hY0 ↦ norm_integral_horizontal_le hYa hYr hsplit hCK hM hY0
  have hRo : R =o[Bornology.cobounded ℂ] fun z ↦ z := by
    have h1 : R =O[Bornology.cobounded ℂ] fun _ ↦ (1 : ℂ) := by
      refine Asymptotics.IsBigO.of_bound (M + ‖d₀‖) ?_
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop r₀] with z hz
      have h := hM z hz
      rw [hd₁, zero_mul, sub_zero] at h
      rw [norm_one, mul_one]
      calc ‖R z‖ = ‖(R z - d₀) + d₀‖ := by ring_nf
        _ ≤ ‖R z - d₀‖ + ‖d₀‖ := norm_add_le _ _
        _ ≤ M + ‖d₀‖ := by linarith
    have h2 : (fun _ : ℂ ↦ (1 : ℂ)) =o[Bornology.cobounded ℂ] fun z ↦ z :=
      Asymptotics.isLittleO_const_left.2 (Or.inr tendsto_norm_cobounded_atTop)
    exact h1.trans_isLittleO h2
  refine phaseSplitting_of_remainder ha hωc (fun t _ ↦ rfl) hωdec hRd hRo hR1 hR2
    fun z hz hza ↦ ?_
  have hz0 : 0 < z.re := ha.trans hza
  rw [hsplit z hz0 hz (hza.trans_le (Complex.re_le_norm z)), hc]
  push_cast
  ring

end PWExtremals.PhaseSplittingAux

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- Equations (6.5)–(6.6) for a phase map `ρ` on `Ω_p`, from Lemma 6.3 (the closed quadrant
outside the disc of radius `a` lies in `Ω_p`) and the real boundary values of `ρ` on `(a, ∞)`
(the conclusion of `PhaseRealBoundaryStatement`, which needs no zero enumeration), with the
Schwarz reflection principle. Holomorphy of `ρ` is `phaseMapHolomorphic` and the behaviour on
the imaginary axis is Lemma 6.4 (`phaseDistortion`). -/
theorem phaseSplitting_of_realBoundary (hS : SchwarzReflectionInput) {p a : ℝ} (hp : 0 < p)
    {φ W Υ ρ : ℂ → ℂ} (hφ : IsExtremal p φ) (hev : ∀ z, φ (-z) = φ z)
    (hW : IsNormalizedPrimitive p φ W) (hcorr : CorrectionLimit p φ)
    (hax : ImagAxisPhaseStatement p W) (hΥ : IsPeriodicPrimitive p Υ)
    (hImg : PeriodicImage p Υ) (hρ : IsPhaseMap p W Υ ρ (phaseDomain p W)) (ha : 0 < a)
    (hquad : {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a ≤ ‖z‖} ⊆ phaseDomain p W)
    (hreal : ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto ρ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ))) :
    PhaseSplitting p a ρ := by
  obtain ⟨hΩ, hρd⟩ := phaseMapHolomorphic p hp φ W Υ ρ hW hΥ hImg hρ
  obtain ⟨-, hdec, him⟩ := phaseDistortion p hp φ W Υ ρ hφ hev hW hcorr hax hΥ hImg hρ
  exact PhaseSplittingAux.phaseSplitting_of_analytic hS ha hΩ hquad hρd
    (fun z hz ↦ hρ.mapsTo hz) hreal hdec him

/-- `PhaseSplittingStatement` with the hypotheses of the planned `phaseSplitting` and, in
addition, the existence of a zero enumeration (`ZeroEnumerationExistsStatement`), without which
`PhaseRealBoundaryStatement` (stated for a given enumeration `τ`) cannot be applied. -/
theorem phaseSplitting_of_zeroEnumeration (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hE : ∀ p, ZeroEnumerationExistsStatement p) (p : ℝ) : PhaseSplittingStatement p := by
  intro hp φ W Υ ρ a hφ hev hW hcorr hconf hax hΥ hImg hρ ha htip
  obtain ⟨τ, hτ, -⟩ := hE p φ hφ
  refine phaseSplitting_of_realBoundary hS hp hφ hev hW hcorr hax hΥ hImg hρ ha
    (hQ p hp φ W a hφ hev hW hconf hax ha htip) fun x hx ↦ ?_
  obtain ⟨r, hr, -⟩ := hB p hp φ W Υ ρ a τ hφ hev hτ hW hcorr hconf hax hΥ hImg hρ ha htip x hx
  exact ⟨r, hr⟩

/-- Lemma 6.5 (`LaplaceRepresentationStatement`) with the hypotheses of the planned
`laplaceRepresentation` and, in addition, `ZeroEnumerationExistsStatement` (see
`phaseSplitting_of_zeroEnumeration`). -/
theorem laplaceRepresentation_of_zeroEnumeration (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (hE : ∀ p, ZeroEnumerationExistsStatement p) (p : ℝ) :
    LaplaceRepresentationStatement p :=
  laplaceRepresentation_of_splitting (phaseSplitting_of_zeroEnumeration hS hQ hB hE p) (hT p)

/-- Lemma 6.5 in the resonant case (`LaplaceRepresentationResonantStatement`) with the
hypotheses of the planned `laplaceRepresentationResonant` and, in addition,
`ZeroEnumerationExistsStatement` (see `phaseSplitting_of_zeroEnumeration`). -/
theorem laplaceRepresentationResonant_of_zeroEnumeration (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (hR : ∀ p, PhaseAxisResonantStatement p)
    (hE : ∀ p, ZeroEnumerationExistsStatement p) (p : ℝ) :
    LaplaceRepresentationResonantStatement p :=
  laplaceRepresentationResonant_of_splitting (phaseSplitting_of_zeroEnumeration hS hQ hB hE p)
    (hT p) (hQ p) (hR p)

open Classical in
/-- The package of §§7–9 (`PhaseContinuationStatement`), with the planned signature. The zero
enumeration `τ` of the statement makes `PhaseRealBoundaryStatement` applicable, so
`phaseSplitting_of_realBoundary` gives (6.5)–(6.6); the rest is the argument of
`phaseContinuation_of_splitting`. -/
theorem phaseContinuation (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (p : ℝ) : PhaseContinuationStatement p := by
  intro hp φ W Υ τ hφ hev hτ hW hcorr hconf hax hΥ hImg
  obtain ⟨a, ha, htip⟩ := hT p hp φ W hφ hev hW hconf
  have hρ₀ := isPhaseMap_phaseMap (W := W) hImg
  have hsplit : PhaseSplitting p a (phaseMap p W Υ) :=
    phaseSplitting_of_realBoundary hS hp hφ hev hW hcorr hax hΥ hImg hρ₀ ha
      (hQ p hp φ W a hφ hev hW hconf hax ha htip) fun x hx ↦ by
        obtain ⟨r, hr, -⟩ := hB p hp φ W Υ (phaseMap p W Υ) a τ hφ hev hτ hW hcorr hconf hax hΥ
          hImg hρ₀ ha htip x hx
        exact ⟨r, hr⟩
  obtain ⟨ρ', hagree, hL⟩ := laplaceFromSplitting p a (phaseMap p W Υ) ha.le hsplit
  have hLρ := PhaseMapAux.laplaceRepresentation_piecewise hagree hL
  refine ⟨a, ha, _, PhaseMapAux.isPhaseMap_piecewise hImg,
    fun z hz ↦ hQ p hp φ W a hφ hev hW hconf hax ha htip ⟨hz.1, hz.2.1, hz.2.2.le⟩, hLρ,
    hLρ.phaseRealOnRay, ?_⟩
  have htend := hτ.tendsto_atTop hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero)
  obtain ⟨B, hBd, -, -, hBb, hρ'⟩ := hL
  filter_upwards [htend.eventually_gt_atTop a, eventually_ge_atTop 1] with n hn hn1
  have hnΩ : (τ n : ℂ) ∉ phaseDomain p W := fun h ↦ by
    have h1 : 0 < ((τ n : ℝ) : ℂ).im := h.1
    simp at h1
  simp only [hnΩ, ↓reduceIte]
  obtain ⟨r, hr, hrn⟩ := hB p hp φ W Υ (phaseMap p W Υ) a τ hφ hev hτ hW hcorr hconf hax hΥ
    hImg hρ₀ ha htip (τ n) hn
  have hra : {z : ℂ | a < z.re} ∈ 𝓝 (τ n : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hn)
  have h1 : Tendsto ρ' (𝓝[upperHalfPlane] (τ n : ℂ)) (𝓝 (r : ℂ)) := by
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hra] with z hz hz'
    exact (hagree z hz hz').symm
  have hcont : ContinuousAt ρ' (τ n : ℂ) := by
    have h2 : (fun z ↦ z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ)
        =ᶠ[𝓝 (τ n : ℂ)] ρ' := by
      filter_upwards [hra] with z hz using (hρ' z hz).symm
    refine ContinuousAt.congr ?_ h2
    exact ((continuousAt_id.add continuousAt_const).sub continuousAt_const).add
      (PhaseMapAux.continuousAt_laplace hBd hBb (by simpa using hn))
  have := nhdsWithin_upperHalfPlane_neBot (τ n)
  rw [tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) h1, hrn n hn1 rfl,
    ofReal_natCast]

end PWExtremals
