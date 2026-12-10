/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Monotonicity
public import TauCeti.Analysis.PDE.Harnack.StrongPrinciple
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# The extended minimum principle for bounded harmonic functions

Proof of the external input `ExtendedMinimumPrincipleInput` (used for `J ≥ 0` in the proof of
Lemma 5.3, `KeyInequalityAux.reflJ_nonneg`): a bounded harmonic function on an open set
`Ω ⊆ ℂ` whose complement has nonempty interior, with nonnegative lower limits at all frontier
points outside a finite set `E`, is nonnegative. No condition is imposed at infinity, so `∞`
is an exceptional point as well. The literature source named by the input is the extended
maximum principle of [T. Ransford, *Potential Theory in the Complex Plane*, §3.6], which allows
a polar exceptional set; only the elementary case of a finite set and `∞` is needed here.

The proof is the classical one with logarithmic barriers and uses no potential theory.

* `nonneg_of_frontier_of_cobounded` (the minimum principle with lower limits): if `u` is
  harmonic on the open set `Ω ≠ ℂ`, has nonnegative lower limits at *every* frontier point and
  is nonnegative on `Ω` outside a bounded set, then `u ≥ 0` on `Ω`. If `u z₀ < 0`, the sublevel
  set `{u ≤ u z₀}` is a compact subset of `Ω`, so `u` attains its minimum over `Ω`; by the
  strong minimum principle on discs (Tau Ceti's
  `TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn`) the set where the minimum is attained is
  open, and it is closed, hence it is all of `ℂ`.
* `barrier a r F`: for a disc `B(a, r) ⊆ Ωᶜ` and a finite set `F ⊆ Ωᶜ`, the function
  `b(z) = log (|z - a| / r) + ∑_{e ∈ F} log ((1 + |a - e| / r) |z - a| / |z - e|)` is harmonic
  and nonnegative on `Ω` and tends to `+∞` at `∞` and at the points of `F`.
* `extendedMinimumPrincipleInput_holds`: the first result applied to `J + ε b` with
  `F = E \ Ω`, and `ε → 0`.

## Main results

* `extendedMinimumPrincipleInput_holds`: `ExtendedMinimumPrincipleInput` holds.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology InnerProductSpace

namespace LiteratureMinimumAux

/-! ### The minimum principle with lower limits at the frontier -/

/-- Minimum principle with lower limits: a function harmonic on an open set `Ω ≠ ℂ`, with
nonnegative lower limits at every frontier point and nonnegative on `Ω` outside a bounded set,
is nonnegative on `Ω`. -/
theorem nonneg_of_frontier_of_cobounded {u : ℂ → ℝ} {Ω : Set ℂ} {a : ℂ} (ha : a ∉ Ω)
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω)
    (hfr : ∀ w ∈ frontier Ω, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Ω, ‖z - w‖ < δ → -ε ≤ u z)
    (hinf : ∃ R : ℝ, ∀ z ∈ Ω, R ≤ ‖z‖ → 0 ≤ u z) :
    ∀ z ∈ Ω, 0 ≤ u z := by
  intro z₀ hz₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨R, hR⟩ := hinf
  -- the sublevel set `K = {u ≤ u z₀}` is a compact subset of `Ω`
  set K : Set ℂ := {z | z ∈ Ω ∧ u z ≤ u z₀}
  have hKΩ : K ⊆ Ω := fun z hz ↦ hz.1
  have hKb : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff]
    by_contra h
    rw [not_le] at h
    linarith [hR z hz.1 h.le, hz.2]
  have hKc : IsClosed K := by
    refine isClosed_of_closure_subset fun w hw ↦ ?_
    by_cases hwΩ : w ∈ Ω
    · have h1 : u w ∈ closure (u '' K) :=
        (hu w hwΩ).1.continuousAt.continuousWithinAt.mem_closure_image hw
      have h2 : u '' K ⊆ Iic (u z₀) := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz.2
      exact ⟨hwΩ, closure_minimal h2 isClosed_Iic h1⟩
    · exfalso
      have hwf : w ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨closure_mono hKΩ hw, hwΩ⟩
      obtain ⟨δ, hδ, h⟩ := hfr w hwf (-u z₀ / 2) (by linarith)
      obtain ⟨z, hzK, hzw⟩ := Metric.mem_closure_iff.1 hw δ hδ
      have h3 := h z hzK.1 (by rwa [← dist_eq_norm, dist_comm])
      linarith [hzK.2]
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  -- `u` attains its minimum over `Ω` at a point `z₁ ∈ K`
  obtain ⟨z₁, hz₁K, hz₁min⟩ :=
    hKcomp.exists_isMinOn ⟨z₀, hz₀, le_rfl⟩ (hu.continuousOn.mono hKΩ)
  have hmin : ∀ z ∈ Ω, u z₁ ≤ u z := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact hz₁min hzK
    · have h1 : u z₀ < u z := not_le.1 fun h ↦ hzK ⟨hz, h⟩
      linarith [hz₁K.2]
  -- the set where the minimum is attained is closed and open
  set S : Set ℂ := {z | z ∈ Ω ∧ u z = u z₁}
  have hSK : S ⊆ K := fun z hz ↦ ⟨hz.1, hz.2.le.trans hz₁K.2⟩
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun w hw ↦ ?_
    have hwΩ : w ∈ Ω := hKΩ (closure_minimal hSK hKc hw)
    have h1 : u w ∈ closure (u '' S) :=
      (hu w hwΩ).1.continuousAt.continuousWithinAt.mem_closure_image hw
    have h2 : u '' S ⊆ {u z₁} := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
    exact ⟨hwΩ, closure_minimal h2 isClosed_singleton h1⟩
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩ z hz.1
    have hminball : IsMinOn u (Metric.ball z ρ) z :=
      isMinOn_iff.2 fun y hy ↦ hz.2.trans_le (hmin y (hball hy))
    have hconst := TauCeti.eqOn_const_of_harmonicOnNhd_of_isMinOn (Metric.ball_mem_nhds z hρ)
      (convex_ball z ρ).isPreconnected (hu.mono hball) hminball
    exact ⟨ρ, hρ, fun y hy ↦ ⟨hball hy, (hconst hy).trans hz.2⟩⟩
  have hSuniv : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨z₁, hz₁K.1, rfl⟩
  have haS : a ∈ S := hSuniv ▸ mem_univ a
  exact ha haS.1

/-! ### The logarithmic barrier -/

/-- The logarithmic barrier for the point at infinity and for a finite set `F` of exceptional
points, relative to a disc `B(a, r)` in the complement of the domain:
`b(z) = log (|z - a| / r) + ∑_{e ∈ F} log ((1 + |a - e| / r) |z - a| / |z - e|)`. -/
def barrier (a : ℂ) (r : ℝ) (F : Finset ℂ) (z : ℂ) : ℝ :=
  Real.log (‖z - a‖ / r) + ∑ e ∈ F, Real.log ((1 + ‖a - e‖ / r) * ‖z - a‖ / ‖z - e‖)

variable {a e z : ℂ} {r : ℝ} {F : Finset ℂ}

/-- Outside the disc `B(a, r)` the ratio in each term of the barrier is at least `1`:
`|z - e| ≤ |z - a| + |a - e| ≤ (1 + |a - e| / r) |z - a|`. -/
theorem one_le_barrierRatio (hr : 0 < r) (hz : r ≤ ‖z - a‖) (hze : z ≠ e) :
    1 ≤ (1 + ‖a - e‖ / r) * ‖z - a‖ / ‖z - e‖ := by
  have hpos : 0 < ‖z - e‖ := norm_pos_iff.2 (sub_ne_zero.2 hze)
  rw [one_le_div hpos]
  have h1 : ‖z - e‖ ≤ ‖z - a‖ + ‖a - e‖ := norm_sub_le_norm_sub_add_norm_sub z a e
  have h2 : ‖a - e‖ ≤ ‖a - e‖ / r * ‖z - a‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  linarith

/-- The barrier dominates its term for the point at infinity. -/
theorem log_le_barrier (hr : 0 < r) (hz : r ≤ ‖z - a‖) (hzF : ∀ e ∈ F, z ≠ e) :
    Real.log (‖z - a‖ / r) ≤ barrier a r F z :=
  le_add_of_nonneg_right
    (Finset.sum_nonneg fun e he ↦ Real.log_nonneg (one_le_barrierRatio hr hz (hzF e he)))

/-- The barrier dominates each of its terms for the points of `F`. -/
theorem term_le_barrier (hr : 0 < r) (hz : r ≤ ‖z - a‖) (hzF : ∀ e ∈ F, z ≠ e) (he : e ∈ F) :
    Real.log ((1 + ‖a - e‖ / r) * ‖z - a‖ / ‖z - e‖) ≤ barrier a r F z := by
  have h0 : 0 ≤ Real.log (‖z - a‖ / r) := Real.log_nonneg ((one_le_div hr).2 hz)
  have h1 := Finset.single_le_sum
    (f := fun e ↦ Real.log ((1 + ‖a - e‖ / r) * ‖z - a‖ / ‖z - e‖))
    (fun e' he' ↦ Real.log_nonneg (one_le_barrierRatio hr hz (hzF e' he'))) he
  rw [barrier]
  linarith

/-- The barrier is nonnegative outside the disc `B(a, r)` and the points of `F`. -/
theorem barrier_nonneg (hr : 0 < r) (hz : r ≤ ‖z - a‖) (hzF : ∀ e ∈ F, z ≠ e) :
    0 ≤ barrier a r F z :=
  (Real.log_nonneg ((one_le_div hr).2 hz)).trans (log_le_barrier hr hz hzF)

/-- The barrier is harmonic away from `a` and the points of `F`. -/
theorem harmonicAt_barrier (hr : 0 < r) (hza : z ≠ a) (hzF : ∀ e ∈ F, z ≠ e) :
    HarmonicAt (barrier a r F) z := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h0 : HarmonicAt (fun y : ℂ ↦ Real.log ‖(y - a) / (r : ℂ)‖) z :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_const hr0).harmonicAt_log_norm
      (div_ne_zero (sub_ne_zero.2 hza) hr0)
  have h1 : ∀ e ∈ F, HarmonicAt
      (fun y : ℂ ↦ Real.log ‖((1 + ‖a - e‖ / r : ℝ) : ℂ) * (y - a) / (y - e)‖) z := by
    intro e he
    have hM : ((1 + ‖a - e‖ / r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖a - e‖ / r).ne'
    exact ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div
      (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 (hzF e he))).harmonicAt_log_norm
      (div_ne_zero (mul_ne_zero hM (sub_ne_zero.2 hza)) (sub_ne_zero.2 (hzF e he)))
  have heq : barrier a r F = (fun y : ℂ ↦ Real.log ‖(y - a) / (r : ℂ)‖) +
      fun y ↦ ∑ e ∈ F, Real.log ‖((1 + ‖a - e‖ / r : ℝ) : ℂ) * (y - a) / (y - e)‖ := by
    funext y
    simp only [barrier, Pi.add_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hr]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [abs_of_pos (by positivity)]
  rw [heq]
  exact h0.add (HarmonicAt.sum h1)

/-- The barrier tends to `+∞` at infinity. -/
theorem barrier_ge_far (hr : 0 < r) (B : ℝ) :
    ∃ R : ℝ, ∀ z : ℂ, r ≤ ‖z - a‖ → (∀ e ∈ F, z ≠ e) → R ≤ ‖z‖ → B ≤ barrier a r F z := by
  refine ⟨‖a‖ + r * Real.exp B, fun z hz hzF hzR ↦ ?_⟩
  refine le_trans ?_ (log_le_barrier hr hz hzF)
  have h1 : ‖z‖ - ‖a‖ ≤ ‖z - a‖ := norm_sub_norm_le z a
  have hpos : 0 < ‖z - a‖ / r := div_pos (hr.trans_le hz) hr
  rw [Real.le_log_iff_exp_le hpos, le_div_iff₀ hr]
  linarith

/-- The barrier tends to `+∞` at every point of `F`. -/
theorem barrier_ge_near (hr : 0 < r) (he : e ∈ F) (B : ℝ) :
    ∃ δ > 0, ∀ z : ℂ, r ≤ ‖z - a‖ → (∀ e' ∈ F, z ≠ e') → ‖z - e‖ < δ →
      B ≤ barrier a r F z := by
  refine ⟨r * Real.exp (-B), by positivity, fun z hz hzF hze ↦ ?_⟩
  refine le_trans ?_ (term_le_barrier hr hz hzF he)
  have hpos : 0 < ‖z - e‖ := norm_pos_iff.2 (sub_ne_zero.2 (hzF e he))
  have hM : ‖z - a‖ ≤ (1 + ‖a - e‖ / r) * ‖z - a‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [div_nonneg (norm_nonneg (a - e)) hr.le])
  have hratio : 0 < (1 + ‖a - e‖ / r) * ‖z - a‖ / ‖z - e‖ :=
    div_pos (lt_of_lt_of_le (hr.trans_le hz) hM) hpos
  rw [Real.le_log_iff_exp_le hratio, le_div_iff₀ hpos]
  have h1 : Real.exp B * ‖z - e‖ ≤ Real.exp B * (r * Real.exp (-B)) :=
    mul_le_mul_of_nonneg_left hze.le (Real.exp_pos B).le
  have h2 : Real.exp B * (r * Real.exp (-B)) = r := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

end LiteratureMinimumAux

open LiteratureMinimumAux in
/-- The extended minimum principle `ExtendedMinimumPrincipleInput` holds unconditionally.
Proof: with a disc `B(a, r) ⊆ Ωᶜ` and `F = E \ Ω`, the function `J + ε b`, where `b` is the
logarithmic barrier `LiteratureMinimumAux.barrier a r F`, is harmonic on `Ω`, has nonnegative
lower limits at every frontier point (`b ≥ 0`, and `b → +∞` at the points of `F` while `J` is
bounded below) and is nonnegative far out (`b → +∞` at infinity). By
`LiteratureMinimumAux.nonneg_of_frontier_of_cobounded`, `J + ε b ≥ 0` on `Ω` for every
`ε > 0`, and `ε → 0` gives `J ≥ 0`. -/
theorem extendedMinimumPrincipleInput_holds : ExtendedMinimumPrincipleInput := by
  classical
  rintro J Ω E hΩ ⟨a, ha⟩ hJ ⟨C, hC⟩ hfr z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a ha
  have haΩ : a ∉ Ω := interior_subset ha
  have hdist : ∀ z ∈ Ω, r ≤ ‖z - a‖ := by
    intro z hz
    by_contra h
    rw [not_le, ← dist_eq_norm] at h
    exact interior_subset (hball h) hz
  set F : Finset ℂ := E.filter (· ∉ Ω)
  have hFΩ : ∀ z ∈ Ω, ∀ e ∈ F, z ≠ e := by
    rintro z hz e he rfl
    exact (Finset.mem_filter.1 he).2 hz
  have hza : ∀ z ∈ Ω, z ≠ a := fun z hz h ↦ haΩ (h ▸ hz)
  have hbh : HarmonicOnNhd (barrier a r F) Ω :=
    fun z hz ↦ harmonicAt_barrier hr (hza z hz) (hFΩ z hz)
  have hb0 : ∀ z ∈ Ω, 0 ≤ barrier a r F z :=
    fun z hz ↦ barrier_nonneg hr (hdist z hz) (hFΩ z hz)
  have hlow : ∀ z ∈ Ω, -C ≤ J z := fun z hz ↦ (abs_le.1 (hC z hz)).1
  -- `J + ε b ≥ 0` for every `ε > 0`
  have key : ∀ ε > 0, 0 ≤ J z₀ + ε * barrier a r F z₀ := by
    intro ε hε
    have hbig : ∀ z ∈ Ω, C / ε ≤ barrier a r F z → 0 ≤ (J + ε • barrier a r F) z := by
      intro z hz h
      rw [div_le_iff₀' hε] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hlow z hz]
    have h := nonneg_of_frontier_of_cobounded (u := J + ε • barrier a r F) haΩ hΩ
      (hJ.add hbh.const_smul) ?_ ?_ z₀ hz₀
    · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
    · intro w hw η hη
      by_cases hwE : w ∈ E
      · have hwΩ : w ∉ Ω := by
          rw [hΩ.frontier_eq] at hw
          exact hw.2
        have hwF : w ∈ F := Finset.mem_filter.2 ⟨hwE, hwΩ⟩
        obtain ⟨δ, hδ, h⟩ := barrier_ge_near (a := a) hr hwF (C / ε)
        refine ⟨δ, hδ, fun z hz hzw ↦ ?_⟩
        linarith [hbig z hz (h z (hdist z hz) (hFΩ z hz) hzw)]
      · obtain ⟨δ, hδ, h⟩ := hfr w hw hwE η hη
        refine ⟨δ, hδ, fun z hz hzw ↦ ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [h z hz hzw, mul_nonneg hε.le (hb0 z hz)]
    · obtain ⟨R, hR⟩ := barrier_ge_far (a := a) (F := F) hr (C / ε)
      exact ⟨R, fun z hz hzR ↦ hbig z hz (hR z (hdist z hz) (hFΩ z hz) hzR)⟩
  -- let `ε → 0`
  by_contra hneg
  rw [not_le] at hneg
  have hb := hb0 z₀ hz₀
  have hden : 0 < 2 * (barrier a r F z₀ + 1) := by linarith
  have h1 := key (-J z₀ / (2 * (barrier a r F z₀ + 1))) (div_pos (by linarith) hden)
  have h2 : -J z₀ / (2 * (barrier a r F z₀ + 1)) * barrier a r F z₀ ≤ -J z₀ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  linarith

end PWExtremals
