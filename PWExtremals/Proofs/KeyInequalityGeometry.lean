/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.ImageDomain

/-!
# Geometry of the reflection argument of Lemma 5.3 (§5.3)

The elementary geometry behind the proof of Lemma 5.3 (`KeyInequalityStatement`, tex lines
836–921): the centre line `v = χ_n = -π/2 - πpn` of the pocket `S_n^+`, the reflection `R_n`
in it, the reflection domain `Ω_n = Δ_p ∩ R_n Δ_p ∩ {v < χ_n}`, and the chart
`ζ ↦ -log ζ - iπpn` that maps the line `Im ζ = 1` onto the boundary arc of `S_n^+`.

## Main results

* `KeyInequalityAux.reflectChi_mem_pocketPlus_iff`: `R_n S_m^+ = S_{2n-m}^+` for `m ∈ ℤ`.
* `KeyInequalityAux.reflectChi_notMem_pocketPlus`: if `w ∈ Δ_p` and `Im w < χ_n`, then `R_n w`
  lies in no pocket `S_m^+`, `m ≥ 0`. For `2n - m < 0` (possible when `p(n + 1) < 1/2`) the
  set `S_{2n-m}^+` is not a pocket of `Δ_p`, but its part below `-π/2` lies in `S_0^+`
  (`mem_pocketPlus_zero_of_neg`).
* `KeyInequalityAux.frontier_reflectionDomain_cases`: the three kinds of frontier points of
  `Ω_n`, with no exceptional points.
* `KeyInequalityAux.eventually_mem_imageDomain`: near an arc point of `S_n^+`, the complement
  of `S_n^+` lies in `Δ_p`.
* `KeyInequalityAux.arcChart_notMem_pocketPlus`: in the chart, the complement of `S_n^+` is
  the half-plane `Im ζ < 1`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace KeyInequalityAux

/-! ### The reflection `R_n` -/

/-- The centre line `v = χ_n = -π/2 - πpn` of the pocket `S_n^+` (tex line 846). -/
def chi (p : ℝ) (n : ℕ) : ℝ := -(Real.pi / 2) - Real.pi * p * n

/-- `χ_n ≤ -π/2` for `p ≥ 0`. -/
theorem chi_le {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : chi p n ≤ -(Real.pi / 2) := by
  have : 0 ≤ Real.pi * p * n := by positivity
  unfold chi
  linarith

/-- `χ_n < 0` for `p ≥ 0`. -/
theorem chi_neg {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : chi p n < 0 :=
  (chi_le hp n).trans_lt (by linarith [Real.pi_pos])

/-- The reflection `R_n` in the horizontal line `v = χ_n` (tex line 846). -/
def reflectChi (p : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  (starRingEnd ℂ) w + ((2 * chi p n : ℝ) : ℂ) * I

/-- Real part of `R_n w`. -/
@[simp] theorem reflectChi_re (p : ℝ) (n : ℕ) (w : ℂ) : (reflectChi p n w).re = w.re := by
  simp [reflectChi]

/-- Imaginary part of `R_n w`. -/
@[simp] theorem reflectChi_im (p : ℝ) (n : ℕ) (w : ℂ) :
    (reflectChi p n w).im = 2 * chi p n - w.im := by
  simp [reflectChi]
  ring

/-- `R_n` is an involution. -/
@[simp] theorem reflectChi_reflectChi (p : ℝ) (n : ℕ) (w : ℂ) :
    reflectChi p n (reflectChi p n w) = w := by
  apply Complex.ext <;> simp

/-- `R_n` is continuous. -/
theorem continuous_reflectChi (p : ℝ) (n : ℕ) : Continuous (reflectChi p n) := by
  unfold reflectChi
  fun_prop

/-- `R_n` is an isometry. -/
theorem norm_reflectChi_sub (p : ℝ) (n : ℕ) (z w : ℂ) :
    ‖reflectChi p n z - reflectChi p n w‖ = ‖z - w‖ := by
  have : reflectChi p n z - reflectChi p n w = (starRingEnd ℂ) (z - w) := by
    simp [reflectChi]
  rw [this, Complex.norm_conj]

/-- `R_n` fixes the points of the line `v = χ_n`. -/
theorem reflectChi_eq_self {p : ℝ} {n : ℕ} {w : ℂ} (h : w.im = chi p n) :
    reflectChi p n w = w := by
  apply Complex.ext
  · simp
  · rw [reflectChi_im, h]
    ring

/-- `R_n S_m^+ = S_{2n-m}^+` for every `m ∈ ℤ`. -/
theorem reflectChi_mem_pocketPlus_iff {p : ℝ} {n : ℕ} {m : ℤ} {w : ℂ} :
    reflectChi p n w ∈ pocketPlus p m ↔ w ∈ pocketPlus p (2 * n - m) := by
  simp only [pocketPlus, mem_ofPred_eq, reflectChi_im, reflectChi_re, chi, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have key : Real.sin (2 * (-(Real.pi / 2) - Real.pi * p * n) - w.im + Real.pi * (1 + p * m)) =
      Real.sin (w.im + Real.pi * (1 + p * (2 * n - m))) := by
    rw [← Real.sin_pi_sub]
    congr 1
    ring
  rw [key]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- `S_n^+` is invariant under `R_n`. -/
theorem reflectChi_mem_pocketPlus_self_iff {p : ℝ} {n : ℕ} {w : ℂ} :
    reflectChi p n w ∈ pocketPlus p n ↔ w ∈ pocketPlus p n := by
  rw [reflectChi_mem_pocketPlus_iff, show 2 * (n : ℤ) - n = n by ring]

/-- For `k < 0` the part of `S_k^+` below the line `v = -π/2` lies in `S_0^+`: there
`0 < v + π(1 + pk) < v + π < π/2` and the sine is increasing. -/
theorem mem_pocketPlus_zero_of_neg {p : ℝ} (hp : 0 < p) {k : ℤ} (hk : k < 0) {w : ℂ}
    (hw : w ∈ pocketPlus p k) (him : w.im < -(Real.pi / 2)) : w ∈ pocketPlus p 0 := by
  rw [mem_pocketPlus_iff_exp] at hw ⊢
  obtain ⟨h1, h2, h3⟩ := hw
  have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
  have hπ := Real.pi_pos
  have hb : 0 < -(Real.pi * p * k) := by nlinarith [mul_pos hπ hp]
  simp only [Int.cast_zero, mul_zero, add_zero, mul_one, neg_zero]
  refine ⟨by linarith, by linarith, h3.trans ?_⟩
  refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- If `w ∈ Δ_p` lies below the line `v = χ_n`, then `R_n w` lies in no pocket `S_m^+`,
`m ≥ 0`: otherwise `w ∈ S_{2n-m}^+`, which is a pocket of `Δ_p` if `2n - m ≥ 0` and whose part
below `χ_n ≤ -π/2` lies in `S_0^+` if `2n - m < 0`. -/
theorem reflectChi_notMem_pocketPlus {p : ℝ} (hp : 0 < p) {n : ℕ} {w : ℂ}
    (hw : w ∈ imageDomain p) (him : w.im < chi p n) (m : ℕ) :
    reflectChi p n w ∉ pocketPlus p m := by
  intro h
  rw [reflectChi_mem_pocketPlus_iff] at h
  rcases lt_or_ge (2 * (n : ℤ) - m) 0 with hk | hk
  · have h0 := mem_pocketPlus_zero_of_neg hp hk h (him.trans_le (chi_le hp.le n))
    exact ((mem_imageDomain.1 hw) 0).1 (by simpa using h0)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hj] at h
    exact ((mem_imageDomain.1 hw) j).1 h

/-- If `w ∈ Δ_p` lies below the line `v = χ_n` and `R_n w ∉ Δ_p`, then `R_n w` lies in an upper
pocket `S_m^-`, so `Im R_n w > π`. -/
theorem pi_lt_im_reflectChi {p : ℝ} (hp : 0 < p) {n : ℕ} {w : ℂ} (hw : w ∈ imageDomain p)
    (him : w.im < chi p n) (hR : reflectChi p n w ∉ imageDomain p) :
    Real.pi < (reflectChi p n w).im := by
  rw [mem_imageDomain] at hR
  push Not at hR
  obtain ⟨m, hm⟩ := hR
  have h := hm (reflectChi_notMem_pocketPlus hp hw him m)
  have h1 := h.1
  have : 0 ≤ Real.pi * (p * ((m : ℤ) : ℝ)) := by positivity
  linarith

/-! ### The reflection domain `Ω_n` -/

/-- The reflection domain `Ω_n = Δ_p ∩ R_n Δ_p ∩ {v < χ_n}` (tex line 848). -/
def reflectionDomain (p : ℝ) (n : ℕ) : Set ℂ :=
  {w | w ∈ imageDomain p ∧ reflectChi p n w ∈ imageDomain p ∧ w.im < chi p n}

/-- `Ω_n` is open. -/
theorem isOpen_reflectionDomain {p : ℝ} (hp : 0 < p) (n : ℕ) :
    IsOpen (reflectionDomain p n) :=
  (isOpen_imageDomain hp).inter
    (((isOpen_imageDomain hp).preimage (continuous_reflectChi p n)).inter
      (isOpen_lt continuous_im continuous_const))

/-- The complement of `Ω_n` contains the open half-plane `v > χ_n`. -/
theorem interior_compl_reflectionDomain_nonempty (p : ℝ) (n : ℕ) :
    (interior (reflectionDomain p n)ᶜ).Nonempty := by
  refine ⟨((chi p n + 1 : ℝ) : ℂ) * I, mem_interior.2 ⟨{w : ℂ | chi p n < w.im}, ?_, ?_, ?_⟩⟩
  · intro w (hw : chi p n < w.im) hΩ
    exact lt_asymm hw hΩ.2.2
  · exact isOpen_lt continuous_const continuous_im
  · simp

/-- The frontier points of `Ω_n` are of three kinds: frontier points of `Δ_p` below the real
axis; points of `Δ_p` whose reflection is a frontier point of `Δ_p` on an upper pocket; and
points of `Δ_p` on the line `v = χ_n`. This corrects the boundary analysis of tex lines
917–918. -/
theorem frontier_reflectionDomain_cases {p : ℝ} (hp : 0 < p) {n : ℕ} {w : ℂ}
    (hw : w ∈ frontier (reflectionDomain p n)) :
    (w ∈ frontier (imageDomain p) ∧ w.im < 0) ∨
      (w ∈ imageDomain p ∧ reflectChi p n w ∈ frontier (imageDomain p) ∧
        Real.pi < (reflectChi p n w).im) ∨
      (w ∈ imageDomain p ∧ reflectChi p n w = w) := by
  rw [(isOpen_reflectionDomain hp n).frontier_eq] at hw
  obtain ⟨hcl, hnot⟩ := hw
  have h1 : w ∈ closure (imageDomain p) :=
    closure_mono (show reflectionDomain p n ⊆ imageDomain p from fun z hz ↦ hz.1) hcl
  have h2 : reflectChi p n w ∈ closure (imageDomain p) :=
    map_mem_closure (continuous_reflectChi p n) hcl fun z hz ↦ hz.2.1
  have h3 : w.im ≤ chi p n := by
    have : w ∈ closure {z : ℂ | z.im ≤ chi p n} :=
      closure_mono (show reflectionDomain p n ⊆ {z : ℂ | z.im ≤ chi p n} from
        fun z hz ↦ hz.2.2.le) hcl
    rwa [(isClosed_le continuous_im continuous_const).closure_eq] at this
  have hfr := (isOpen_imageDomain hp).frontier_eq
  by_cases hwD : w ∈ imageDomain p
  · by_cases hRD : reflectChi p n w ∈ imageDomain p
    · exact Or.inr (Or.inr ⟨hwD, reflectChi_eq_self
        (le_antisymm h3 (not_lt.1 fun h ↦ hnot ⟨hwD, hRD, h⟩))⟩)
    · have hlt : w.im < chi p n := by
        refine lt_of_le_of_ne h3 fun h ↦ hRD ?_
        rwa [reflectChi_eq_self h]
      refine Or.inr (Or.inl ⟨hwD, ?_, pi_lt_im_reflectChi hp hwD hlt hRD⟩)
      rw [hfr]
      exact ⟨h2, hRD⟩
  · refine Or.inl ⟨?_, h3.trans_lt (chi_neg hp.le n)⟩
    rw [hfr]
    exact ⟨h1, hwD⟩

/-! ### Arc points -/

/-- `R_n` maps the arc point of `S_n^+` with parameter `θ` to the one with parameter
`π - θ`. -/
theorem reflectChi_arcPoint (p : ℝ) (n : ℕ) (θ : ℝ) :
    reflectChi p n (arcPoint p n θ) = arcPoint p n (Real.pi - θ) := by
  apply Complex.ext
  · simp [Real.sin_pi_sub]
  · simp only [reflectChi_im, arcPoint_im, chi, Int.cast_natCast]
    ring

/-- The arc point of `S_n^+` with parameter `θ > π/2` lies below the line `v = χ_n`. -/
theorem arcPoint_im_lt_chi {p : ℝ} {n : ℕ} {θ : ℝ} (hθ : Real.pi / 2 < θ) :
    (arcPoint p n θ).im < chi p n := by
  simp only [arcPoint_im, chi, Int.cast_natCast]
  linarith

/-- Near a point of the boundary arc of `S_n^+` on `∂Δ_p`, the complement of `S_n^+` lies in
`Δ_p`: such a point is `arcPoint p n θ' + ε` with `θ' ∈ arcRange p n` and `ε > 0`. -/
theorem eventually_mem_imageDomain {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ arcRange p n) :
    ∀ᶠ w in 𝓝 (arcPoint p n θ), w ∉ pocketPlus p n → w ∈ imageDomain p := by
  have hopen : IsOpen {w : ℂ | -(Real.pi * p * n) - w.im ∈ arcRange p n} :=
    isOpen_Ioo.preimage (by fun_prop)
  have hmem : arcPoint p n θ ∈ {w : ℂ | -(Real.pi * p * n) - w.im ∈ arcRange p n} := by
    simp only [mem_ofPred_eq, arcPoint_im, Int.cast_natCast]
    convert hθ using 1
    ring
  filter_upwards [hopen.mem_nhds hmem] with w hw hnot
  set θ' := -(Real.pi * p * n) - w.im with hθ'
  obtain ⟨h0, hπ'⟩ := arcRange_subset p n hw
  have hlt : Real.log (Real.sin θ') < w.re := by
    by_contra hle
    push Not at hle
    refine hnot ⟨?_, ?_, ?_⟩
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
    · have e : w.im + Real.pi * (1 + p * ((n : ℤ) : ℝ)) = Real.pi - θ' := by
        simp only [Int.cast_natCast, hθ']
        ring
      rwa [e, Real.sin_pi_sub]
  have e : w = arcPoint p n θ' + ((w.re - Real.log (Real.sin θ') : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hθ']
  rw [e]
  exact arcPoint_add_mem_imageDomain hp hw (by linarith)

/-! ### The chart straightening the boundary arc -/

/-- The chart `ζ ↦ -log ζ - iπpn`, the inverse of `w ↦ exp(-(w + iπpn))`. It maps the upper
half-plane onto the strip of `S_n^+`, the line `Im ζ = 1` onto the boundary arc of `S_n^+`
and `Im ζ ≥ 1` onto `S_n^+`. -/
def arcChart (p : ℝ) (n : ℕ) (ζ : ℂ) : ℂ :=
  -Complex.log ζ - ((Real.pi * p * n : ℝ) : ℂ) * I

/-- Real part of the chart. -/
theorem arcChart_re (p : ℝ) (n : ℕ) (ζ : ℂ) : (arcChart p n ζ).re = -Real.log ‖ζ‖ := by
  simp [arcChart, Complex.log_re]

/-- Imaginary part of the chart. -/
theorem arcChart_im (p : ℝ) (n : ℕ) (ζ : ℂ) :
    (arcChart p n ζ).im = -arg ζ - Real.pi * p * n := by
  simp [arcChart, Complex.log_im]

/-- The chart has derivative `-1/ζ` on the slit plane. -/
theorem hasDerivAt_arcChart (p : ℝ) (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    HasDerivAt (arcChart p n) (-ζ⁻¹) ζ :=
  ((Complex.hasDerivAt_log hζ).neg).sub_const _

/-- In the chart, the points with `0 < Im ζ < 1` lie outside `S_n^+`. -/
theorem arcChart_notMem_pocketPlus (p : ℝ) (n : ℕ) {ζ : ℂ} (h0 : 0 < ζ.im) (h1 : ζ.im < 1) :
    arcChart p n ζ ∉ pocketPlus p n := by
  intro h
  rw [mem_pocketPlus_iff_exp] at h
  obtain ⟨-, -, h3⟩ := h
  have hζ : ζ ≠ 0 := fun h ↦ by simp [h] at h0
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have e : (arcChart p n ζ).im + Real.pi * (1 + p * ((n : ℤ) : ℝ)) = Real.pi - arg ζ := by
    rw [arcChart_im, Int.cast_natCast]
    ring
  rw [e, Real.sin_pi_sub, Complex.sin_arg, arcChart_re, Real.exp_neg, Real.exp_log hn,
    inv_eq_one_div, div_le_div_iff_of_pos_right hn] at h3
  linarith

/-- The point of the line `Im ζ = 1` over the arc point with parameter `θ`:
`exp(-log sin θ + iθ) = cot θ + i`. -/
def arcChartBase (θ : ℝ) : ℂ :=
  Complex.exp (((-Real.log (Real.sin θ) : ℝ) : ℂ) + (θ : ℂ) * I)

/-- The base point lies on the line `Im ζ = 1`. -/
theorem arcChartBase_im {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) : (arcChartBase θ).im = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  simp only [arcChartBase, Complex.exp_im, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
    I_im, mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
  rw [Real.exp_neg, Real.exp_log hs, inv_mul_cancel₀ hs.ne']

/-- The chart maps the base point to the arc point. -/
theorem arcChart_arcChartBase (p : ℝ) (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    arcChart p n (arcChartBase θ) = arcPoint p n θ := by
  have hlog : Complex.log (arcChartBase θ) =
      ((-Real.log (Real.sin θ) : ℝ) : ℂ) + (θ : ℂ) * I := by
    refine Complex.log_exp ?_ ?_
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      linarith
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      exact hπ.le
  rw [arcChart, hlog]
  apply Complex.ext
  · simp
  · simp
    ring

/-- The inverse of the base point: `1/(cot θ + i) = sin θ · e^{-iθ}`. -/
theorem inv_arcChartBase {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    (arcChartBase θ)⁻¹ = (Real.sin θ : ℂ) * Complex.exp (-((θ : ℂ) * I)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  rw [arcChartBase, ← Complex.exp_neg, neg_add, Complex.exp_add, ← Complex.ofReal_neg, neg_neg,
    ← Complex.ofReal_exp, Real.exp_log hs]

end KeyInequalityAux

end PWExtremals
