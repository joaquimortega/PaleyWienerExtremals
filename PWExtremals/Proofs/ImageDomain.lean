/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.ImageDomain

/-!
# The frontier of `Δ_p`

Proof of `FrontierImageDomainStatement` ((3.17)–(3.18), Lemma 3.5; tex lines 545–572): for
`p > 0`, every frontier point of the image domain `Δ_p` is a point `arcPoint p n θ` of the
boundary curve of a pocket `S_n^+` (`n ≥ 0`) with parameter `θ ∈ closure (arcRange p n)`, or
the reflection in `v = π/2` of such a point.

A frontier point `w` lies in some pocket `S_n^+` (or `S_n^-`, reduced to `S_n^+` by the
reflection `reflectHalf`). Strict inequalities define an open subset of `S_n^+` disjoint from
`Δ_p`, so `w` lies on the profile curve: `w = arcPoint p n θ` with `θ = -πpn - Im w`. If `θ`
is outside the closed parameter range (possible only for `p < 1`), then at the same height
the neighbouring pocket `S_{n ± 1}^+` has parameter `θ ∓ πp`, strictly closer to `π/2`, and `w`
is an interior point of that pocket; a contradiction.

## Main results

* `sin_lt_sin_of_abs_lt`: the strict version of `sin_le_sin_of_abs_le`.
* `mem_interior_pocketPlus`: strict inequalities give interior points of `S_n^+`.
* `exists_arcPoint_of_mem_pocketPlus`: the case of a frontier point in `S_n^+`.
* `frontierImageDomain`: `FrontierImageDomainStatement p` for every `p`.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- If `0 ≤ x, y ≤ π` and `y` is strictly farther from `π/2` than `x`, then `sin y < sin x`. -/
theorem sin_lt_sin_of_abs_lt {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (hy0 : 0 ≤ y)
    (hyπ : y ≤ Real.pi) (h : |x - Real.pi / 2| < |y - Real.pi / 2|) :
    Real.sin y < Real.sin x := by
  rw [← Real.cos_sub_pi_div_two, ← Real.cos_sub_pi_div_two, ← Real.cos_abs (y - _),
    ← Real.cos_abs (x - _)]
  refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ h
  rw [abs_le]; constructor <;> linarith

/-- Points satisfying the defining inequalities of `S_n^+` strictly are interior points
of `S_n^+`. -/
theorem mem_interior_pocketPlus {p : ℝ} {n : ℤ} {w : ℂ} (h1 : -(Real.pi * (1 + p * n)) < w.im)
    (h2 : w.im < -(Real.pi * p * n))
    (h3 : Real.exp w.re < Real.sin (w.im + Real.pi * (1 + p * n))) :
    w ∈ interior (pocketPlus p n) := by
  let U : Set ℂ := {z | -(Real.pi * (1 + p * n)) < z.im ∧ z.im < -(Real.pi * p * n) ∧
    Real.exp z.re < Real.sin (z.im + Real.pi * (1 + p * n))}
  have hU : IsOpen U := by
    simp only [U, ofPred_and]
    refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
  refine mem_interior.2 ⟨U, fun z hz ↦ ?_, hU, ⟨h1, h2, h3⟩⟩
  exact mem_pocketPlus_iff_exp.2 ⟨hz.1, hz.2.1, hz.2.2.le⟩

/-- A point of the closure of `Δ_p` is not an interior point of a pocket `S_m^+`, `m ≥ 0`. -/
theorem notMem_interior_pocketPlus_of_mem_closure {p : ℝ} {m : ℕ} {w : ℂ}
    (hw : w ∈ closure (imageDomain p)) : w ∉ interior (pocketPlus p m) := by
  intro hint
  obtain ⟨z, hzi, hzD⟩ := mem_closure_iff.1 hw _ isOpen_interior hint
  exact ((mem_imageDomain.1 hzD) m).1 (interior_subset hzi)

/-- A point of the closure of `Δ_p` in the open strip of `S_m^+` (`m ≥ 0`) is not strictly
to the left of the profile curve. -/
theorem sin_le_exp_of_mem_closure {p : ℝ} {m : ℕ} {w : ℂ} (hw : w ∈ closure (imageDomain p))
    (h1 : -(Real.pi * (1 + p * m)) < w.im) (h2 : w.im < -(Real.pi * p * m)) :
    Real.sin (w.im + Real.pi * (1 + p * m)) ≤ Real.exp w.re := by
  by_contra h
  push Not at h
  refine notMem_interior_pocketPlus_of_mem_closure (m := m) hw ?_
  exact mem_interior_pocketPlus (by simpa using h1) (by simpa using h2) (by simpa using h)

/-- The closure of the parameter range of the boundary arc of `S_n^+`, for `p > 0`. -/
theorem closure_arcRange {p : ℝ} (hp : 0 < p) (n : ℕ) :
    closure (arcRange p n) =
      Icc (if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p)) := by
  have hm : 0 < min 1 p := lt_min one_pos hp
  have hπ := Real.pi_pos
  refine closure_Ioo (ne_of_lt ?_)
  split_ifs
  · positivity
  · nlinarith

/-- A point of `S_n^+` (`n ≥ 0`) in the closure of `Δ_p` is a point of the boundary arc of
`S_n^+` with parameter in the closed range `closure (arcRange p n)`. -/
theorem exists_arcPoint_of_mem_pocketPlus {p : ℝ} (hp : 0 < p) {n : ℕ} {w : ℂ}
    (hwS : w ∈ pocketPlus p n) (hw : w ∈ closure (imageDomain p)) :
    ∃ θ ∈ closure (arcRange p n) ∩ Ioo 0 Real.pi, w = arcPoint p n θ := by
  have hπ := Real.pi_pos
  rw [mem_pocketPlus_iff_exp] at hwS
  simp only [Int.cast_natCast] at hwS
  obtain ⟨h1, h2, h3⟩ := hwS
  set θ := -(Real.pi * p * n) - w.im with hθ
  have hθ0 : 0 < θ := by linarith
  have hθπ : θ < Real.pi := by linarith
  have hsθ : Real.sin (w.im + Real.pi * (1 + p * n)) = Real.sin θ := by
    rw [← Real.sin_pi_sub]; congr 1; ring
  have hsin : Real.exp w.re = Real.sin θ :=
    le_antisymm (hsθ ▸ h3) (hsθ ▸ sin_le_exp_of_mem_closure hw h1 h2)
  have hwarc : w = arcPoint p n θ := by
    apply Complex.ext
    · rw [arcPoint_re, ← hsin, Real.log_exp]
    · rw [arcPoint_im, hθ]; push_cast; ring
  refine ⟨θ, ⟨?_, hθ0, hθπ⟩, hwarc⟩
  rw [closure_arcRange hp n]
  constructor
  · -- lower end: otherwise `w` is interior to `S_{n-1}^+`
    split_ifs with hn
    · exact hθ0.le
    · by_contra hlo
      push Not at hlo
      have hm : min 1 p = p := by
        rcases min_choice 1 p with h | h
        · rw [h] at hlo; linarith
        · exact h
      rw [hm] at hlo
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hk : ((k.succ : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [hk] at h1 h2 hθ
      set θ' := θ + Real.pi * p with hθ'
      have hθ'0 : 0 < θ' := by positivity
      have hθ'π : θ' < Real.pi := by nlinarith
      have hfar : |θ' - Real.pi / 2| < |θ - Real.pi / 2| := by
        rw [abs_lt, abs_of_neg (by nlinarith)]
        constructor <;> nlinarith
      have hlt := sin_lt_sin_of_abs_lt hθ'0.le hθ'π.le hθ0.le hθπ.le hfar
      have hs' : Real.sin (w.im + Real.pi * (1 + p * k)) = Real.sin θ' := by
        rw [← Real.sin_pi_sub]; congr 1; rw [hθ', hθ]; ring
      have := sin_le_exp_of_mem_closure (m := k) hw (by nlinarith) (by nlinarith)
      linarith
  · -- upper end: otherwise `w` is interior to `S_{n+1}^+`
    by_contra hhi
    push Not at hhi
    have hm : min 1 p = p := by
      rcases min_choice 1 p with h | h
      · rw [h] at hhi; linarith
      · exact h
    rw [hm] at hhi
    set θ' := θ - Real.pi * p with hθ'
    have hθ'0 : 0 < θ' := by nlinarith
    have hθ'π : θ' < Real.pi := by nlinarith
    have hfar : |θ' - Real.pi / 2| < |θ - Real.pi / 2| := by
      rw [abs_lt, abs_of_pos (by nlinarith)]
      constructor <;> nlinarith
    have hlt := sin_lt_sin_of_abs_lt hθ'0.le hθ'π.le hθ0.le hθπ.le hfar
    have hs' : Real.sin (w.im + Real.pi * (1 + p * ((n + 1 : ℕ) : ℝ))) = Real.sin θ' := by
      rw [← Real.sin_pi_sub]; congr 1; rw [hθ', hθ]; push_cast; ring
    have := sin_le_exp_of_mem_closure (m := n + 1) hw (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    linarith

/-- `FrontierImageDomainStatement` ((3.17)–(3.18), Lemma 3.5): for `p > 0` every frontier point
of `Δ_p` is an arc point `arcPoint p n θ`, `θ ∈ closure (arcRange p n) ∩ (0, π)`, or the
reflection of one. -/
theorem frontierImageDomain (p : ℝ) : FrontierImageDomainStatement p := by
  intro hp w hw
  rw [(isOpen_imageDomain hp).frontier_eq] at hw
  obtain ⟨hcl, hnot⟩ := hw
  have hex : ∃ n : ℕ, w ∈ pocketPlus p n ∨ w ∈ pocketMinus p n := by
    by_contra h
    push Not at h
    exact hnot (mem_imageDomain.2 h)
  obtain ⟨n, hn | hn⟩ := hex
  · obtain ⟨θ, hθ, rfl⟩ := exists_arcPoint_of_mem_pocketPlus hp hn hcl
    exact ⟨n, θ, hθ, Or.inl rfl⟩
  · have hcl' : reflectHalf w ∈ closure (imageDomain p) :=
      map_mem_closure continuous_reflectHalf hcl fun z hz ↦ imageDomain_reflect.2 hz
    obtain ⟨θ, hθ, hwθ⟩ :=
      exists_arcPoint_of_mem_pocketPlus hp (mem_pocketMinus_iff.1 hn) hcl'
    refine ⟨n, θ, hθ, Or.inr ?_⟩
    rw [← hwθ, reflectHalf_reflectHalf]

end PWExtremals
