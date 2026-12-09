# Module `ImageDomain` (group C)

File: `PWExtremals/ImageDomain.lean`. Imports `Interfaces` only. **Every theorem of this module
is proved; the only open item is `FrontierImageDomainStatement` (elementary).**

## 1. Source

- §3.3, definitions of `S_n^±` and `Δ_p` (tex lines 562–572), Figure 1 (tex 574–650).
- The boundary curves (3.17) `eq:boundary1`, (3.18) `eq:boundary2` (tex 545–549) and Lemma 3.5
  `lem:thetaV` (tex 555–563).
- §6.1, definition of `Σ_p` and the claim "`Σ_p ⊆ Δ_p` iff `2/p` is a positive integer"
  (tex 976–978); used in §§6–9 (tex 1012, 1160, 1186–1190, 1321–1323).
- (4.2) `eq:origin-symmetry` (reflection `w ↦ conj w + iπ`), §5.3 (reflection `R_n` in
  `v = χ_n`, tex 846–848).

Numbering note: in the compiled source (checked with `pdflatex`, `.aux`), `e:cf:onto` is
**Theorem 3.6**, `lem:boundary-surjectivity` is **Lemma 3.7**, the power identity is (3.14),
`eq:aroundzero` is (3.16) and the boundary curves are (3.17)–(3.18). (The blueprint README and
`Interfaces.lean` used "Theorem 3.7", "Lemma 3.6", "(3.8)" before the consolidation; corrected.)

## 2. Statements

Throughout, `S_n^+ = pocketPlus p n`, `S_n^- = pocketMinus p n` (`n : ℤ`), `Δ_p = imageDomain p`,
`Σ_p = periodicDomain p` (all in `Objects.lean`), with the **corrected** profile
`u ≤ log sin (v + π(1 + pn))` for `S_n^+`. With `θ = -πpn - v ∈ (0, π)` this reads
`u ≤ log sin θ`, which is the curve (3.18) (`v = V^+(τ_n) + θ^+(τ_n) - θ = -πpn - θ` by Lemma 3.5).

### Reflections and elementary facts

`reflectHalf w = conj w + iπ` is the reflection in `v = π/2`.

```lean
def reflectHalf (w : ℂ) : ℂ := (starRingEnd ℂ) w + (Real.pi : ℂ) * I

theorem mem_pocketPlus_iff_exp {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketPlus p n ↔ -(Real.pi * (1 + p * n)) < w.im ∧ w.im < -(Real.pi * p * n) ∧
      Real.exp w.re ≤ Real.sin (w.im + Real.pi * (1 + p * n))
theorem pocketPlus_eq_closed (p : ℝ) (n : ℤ) :
    pocketPlus p n = {w : ℂ | -(Real.pi * (1 + p * n)) ≤ w.im ∧ w.im ≤ -(Real.pi * p * n) ∧
      Real.exp w.re ≤ Real.sin (w.im + Real.pi * (1 + p * n))}
theorem isClosed_pocketPlus (p : ℝ) (n : ℤ) : IsClosed (pocketPlus p n)
theorem isClosed_pocketMinus (p : ℝ) (n : ℤ) : IsClosed (pocketMinus p n)
theorem re_nonpos_of_mem_pocketPlus {p : ℝ} {n : ℤ} {w : ℂ} (hw : w ∈ pocketPlus p n) :
    w.re ≤ 0
theorem mem_pocketPlus_of_add {p : ℝ} {n : ℤ} {w : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hw : w + t ∈ pocketPlus p n) : w ∈ pocketPlus p n
theorem mem_pocketPlus_succ_iff {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketPlus p (n + 1) ↔ w + (Real.pi * p : ℝ) * I ∈ pocketPlus p n
theorem mem_pocketPlus_reflect_center {p : ℝ} {n : ℤ} {w : ℂ} :
    (starRingEnd ℂ) w - ((Real.pi + 2 * Real.pi * p * n : ℝ) : ℂ) * I ∈ pocketPlus p n ↔
      w ∈ pocketPlus p n
theorem mem_pocketMinus_iff {p : ℝ} {n : ℤ} {w : ℂ} :
    w ∈ pocketMinus p n ↔ reflectHalf w ∈ pocketPlus p n
theorem mem_imageDomain {p : ℝ} {w : ℂ} :
    w ∈ imageDomain p ↔ ∀ n : ℕ, w ∉ pocketPlus p n ∧ w ∉ pocketMinus p n
theorem mem_periodicDomain {p : ℝ} {w : ℂ} :
    w ∈ periodicDomain p ↔ ∀ n : ℤ, w ∉ pocketPlus p n
theorem mem_imageDomain_of_re_pos {p : ℝ} {w : ℂ} (hw : 0 < w.re) : w ∈ imageDomain p
theorem mem_periodicDomain_of_re_pos {p : ℝ} {w : ℂ} (hw : 0 < w.re) :
    w ∈ periodicDomain p
theorem add_ofReal_mem_imageDomain {p : ℝ} {w : ℂ} {t : ℝ} (hw : w ∈ imageDomain p)
    (ht : 0 ≤ t) : w + t ∈ imageDomain p
theorem add_ofReal_mem_periodicDomain {p : ℝ} {w : ℂ} {t : ℝ} (hw : w ∈ periodicDomain p)
    (ht : 0 ≤ t) : w + t ∈ periodicDomain p
theorem sub_period_mem_periodicDomain {p : ℝ} {w : ℂ} :
    w - (Real.pi * p : ℝ) * I ∈ periodicDomain p ↔ w ∈ periodicDomain p
```

(Each pocket is closed in `ℂ`, lies in `Re w ≤ 0`, is stable under `w ↦ w - t`; `S_{n+1}^+` is
`S_n^+ - iπp`; `S_n^+` is symmetric about its centre line `v = χ_n = -π/2 - πpn`.)

### (a) Reflection invariance and (b) the strip

```lean
theorem imageDomain_reflect {p : ℝ} {w : ℂ} :
    reflectHalf w ∈ imageDomain p ↔ w ∈ imageDomain p
theorem strip_subset_imageDomain {p : ℝ} (hp : 0 ≤ p) :
    {w : ℂ | 0 ≤ w.im ∧ w.im ≤ Real.pi} ⊆ imageDomain p
```

### (c) Resonance

Mathematically: if `pN = 2` then `S_n^- = S^+_{-n-N}`; for `p > 0`, `Σ_p ⊆ Δ_p` iff
`2/p ∈ ℤ_{>0}`; and `Δ_2 = Σ_2`.

```lean
theorem pocketMinus_eq_pocketPlus {p : ℝ} {N : ℕ} (hN : p * N = 2) (n : ℤ) :
    pocketMinus p n = pocketPlus p (-n - N)
theorem tip_mem_pocketMinus_zero (p : ℝ) :
    ((3 * Real.pi / 2 : ℝ) : ℂ) * I ∈ pocketMinus p 0
theorem eq_pi_div_two_of_sin_eq_one {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (h : Real.sin θ = 1) : θ = Real.pi / 2
theorem periodicDomain_subset_imageDomain_iff {p : ℝ} (hp : 0 < p) :
    periodicDomain p ⊆ imageDomain p ↔ ∃ N : ℕ, 0 < N ∧ 2 / p = N
theorem imageDomain_two : imageDomain 2 = periodicDomain 2
```

### Topology (hypotheses of Lemma 3.7 for `D = Δ_p` and `D = Σ_p`)

```lean
theorem locallyFinite_pocketPlus {p : ℝ} (hp : 0 < p) :
    LocallyFinite fun n : ℤ ↦ pocketPlus p n
theorem isClosed_iUnion_pocketPlus {p : ℝ} (hp : 0 < p) :
    IsClosed (⋃ n : ℤ, pocketPlus p n)
theorem isOpen_periodicDomain {p : ℝ} (hp : 0 < p) : IsOpen (periodicDomain p)
theorem isOpen_imageDomain {p : ℝ} (hp : 0 < p) : IsOpen (imageDomain p)
theorem imageDomain_ne_univ (p : ℝ) : imageDomain p ≠ univ
theorem isSimplyConnected_of_add_ofReal_mem {U : Set ℂ}
    (hpos : ∀ w : ℂ, 0 < w.re → w ∈ U) (hadd : ∀ w ∈ U, ∀ t : ℝ, 0 ≤ t → w + t ∈ U) :
    IsSimplyConnected U
theorem isSimplyConnected_imageDomain (p : ℝ) : IsSimplyConnected (imageDomain p)
theorem isSimplyConnected_periodicDomain (p : ℝ) : IsSimplyConnected (periodicDomain p)
theorem isPathConnected_imageDomain (p : ℝ) : IsPathConnected (imageDomain p)
theorem periodicDomain_ne_univ (p : ℝ) : periodicDomain p ≠ univ
```

`Σ_p` needs the same three hypotheses as `Δ_p` when Lemma 3.7 is applied to `Υ_p` in §6.1
(tex 977, "completely analogous"); `PeriodicMap` uses them. `periodicDomain_ne_univ` (the tip
`-iπ/2` of `S_0^+` is missing) can replace `ZeroExpansion`'s
`neg_pi_div_two_mul_I_notMem_periodicDomain`.

### (d) Boundary arcs, tips, corners

`arcPoint p n θ = log sin θ + i(-πpn - θ)` is the point of the boundary curve of `S_n^+` with
parameter `θ` (in `Ψ_p`-coordinates, i.e. (3.17)–(3.18) shifted by `-log(𝓜_p/π)`).
`arcRange p n` is the parameter interval of Lemma 3.5: `(θ^+(τ_n), θ^-(τ_{n+1}))` for `n ≥ 1`
and `(0, θ^-(τ_1))` for `n = 0`, `θ^± = (π/2)(1 ∓ min(1,p))`.

```lean
def arcPoint (p : ℝ) (n : ℤ) (θ : ℝ) : ℂ :=
  (Real.log (Real.sin θ) : ℂ) + ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I
def arcRange (p : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p))

theorem arcPoint_mem_pocketPlus (p : ℝ) (n : ℤ) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    arcPoint p n θ ∈ pocketPlus p n
theorem arcPoint_pi_div_two (p : ℝ) (n : ℤ) :
    arcPoint p n (Real.pi / 2) = ((-(Real.pi * p * n) - Real.pi / 2 : ℝ) : ℂ) * I
theorem tip_mem_pocketPlus (p : ℝ) (n : ℤ) :
    ((-(Real.pi * p * n) - Real.pi / 2 : ℝ) : ℂ) * I ∈ pocketPlus p n
theorem arcRange_subset (p : ℝ) (n : ℕ) : arcRange p n ⊆ Ioo 0 Real.pi
theorem sin_le_sin_of_abs_le {x y : ℝ} (hx0 : 0 ≤ x) (hxπ : x ≤ Real.pi) (hy0 : 0 ≤ y)
    (hyπ : y ≤ Real.pi) (h : |x - Real.pi / 2| ≤ |y - Real.pi / 2|) :
    Real.sin y ≤ Real.sin x
theorem arcPoint_add_mem_imageDomain {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ arcRange p n) {ε : ℝ} (hε : 0 < ε) : arcPoint p n θ + ε ∈ imageDomain p
theorem arcPoint_mem_frontier {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ} (hθ : θ ∈ arcRange p n) :
    arcPoint p n θ ∈ frontier (imageDomain p)
theorem reflectHalf_arcPoint_mem_frontier {p : ℝ} (hp : 0 < p) {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ arcRange p n) : reflectHalf (arcPoint p n θ) ∈ frontier (imageDomain p)
theorem arcPoint_corner (p : ℝ) (n : ℤ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) = arcPoint p (n + 1) (Real.pi / 2 * (1 - p))
theorem corner_mem_pocketPlus {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) ∈ pocketPlus p n ∩ pocketPlus p (n + 1)
theorem pocketPlus_inter_succ_nonempty {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℤ) :
    (pocketPlus p n ∩ pocketPlus p (n + 1)).Nonempty
theorem corner_mem_frontier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    arcPoint p n (Real.pi / 2 * (1 + p)) ∈ frontier (imageDomain p)
theorem pocketPlus_disjoint {p : ℝ} (hp : 1 ≤ p) {m n : ℤ} (h : m ≠ n) :
    Disjoint (pocketPlus p m) (pocketPlus p n)
```

The periodic analogue: for every `n ∈ ℤ` the arc of `S_n^+` with parameter
`(π/2)(1 - min(1,p)) < θ < (π/2)(1 + min(1,p))` lies on `∂Σ_p`; it is the image of `(n, n+1)`
under `Υ_p` (tex 975).

```lean
def periodicArcRange (p : ℝ) : Set ℝ :=
  Ioo (Real.pi / 2 * (1 - min 1 p)) (Real.pi / 2 * (1 + min 1 p))

theorem arcPoint_add_mem_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) {ε : ℝ} (hε : 0 < ε) :
    arcPoint p n θ + ε ∈ periodicDomain p
theorem arcPoint_mem_frontier_periodicDomain {p : ℝ} (hp : 0 < p) {n : ℤ} {θ : ℝ}
    (hθ : θ ∈ periodicArcRange p) : arcPoint p n θ ∈ frontier (periodicDomain p)
```

### Open: characterization of `∂Δ_p`

```lean
def FrontierImageDomainStatement (p : ℝ) : Prop :=
  0 < p → ∀ w ∈ frontier (imageDomain p), ∃ n : ℕ,
    ∃ θ ∈ closure (arcRange p n) ∩ Ioo 0 Real.pi,
      w = arcPoint p n θ ∨ w = reflectHalf (arcPoint p n θ)
```

The guard `0 < p` is part of the statement: for `p = 0` all `S_n^+` coincide, `arcRange 0 n = ∅`
for `n ≥ 1`, and `arcPoint 0 0 (3π/4) ∈ ∂Δ_0` is neither an arc point with `θ ∈ [0, π/2]` nor a
reflected one, so the unguarded statement is false.

Sanity check `p = 2`: `arcRange 2 n = (0, π)`, the pockets are disjoint, `Δ_2 = Σ_2`, and the
boundary of `S_n^+` is `u = log sin θ`, `v = -2πn - θ`, which is the image of `(n, n+1)` under
`Υ_2(z) = log sin(πz) - iπz` (`= Ψ_2`).

## 3. Dependencies

No external input, no interface result. Only `Objects.lean` (`pocketPlus`, `pocketMinus`,
`imageDomain`, `periodicDomain`).

Consumers: `ConformalImage` (open, simply connected, `≠ univ`, strip, right half-plane, frontier
lemmas, `arcPoint`/`arcRange` for the boundary arcs), `Uniqueness` (right half-plane),
`PeriodicMap` (the `Σ_p` topology and periodic arcs, to apply Lemma 3.7 to `Υ_p`; it must import
this module), `PhaseMap`/`ZeroExpansion` (resonance, `sub_period_mem_periodicDomain`,
`imageDomain_two`), `Monotonicity` (`mem_pocketPlus_reflect_center`).

## 4. Detailed proof (all proved; recorded for the reader)

1. *Exp form and closedness* (proved). In the open strip the profile `s(v) = sin(v + π(1+pn))`
   is positive (`Real.sin_pos_of_pos_of_lt_pi`), so `u ≤ log s ↔ e^u ≤ s`
   (`Real.le_log_iff_exp_le`). At the endpoints of the strip `s = 0 < e^u`, so the closed strip
   gives the same set; it is closed by `isClosed_le`. This avoids `Real.log`'s junk values.
2. *Reflection* (proved). `reflectHalf` maps `Im w ↦ π - Im w` and fixes `Re w`; the profiles of
   `S_n^-` and of the reflected `S_n^+` agree because their arguments sum to `π`
   (`Real.sin_pi_sub`). Hence `S_n^- = reflectHalf⁻¹(S_n^+)` and (a).
3. *Strip* (proved). `S_n^+ ⊆ {v < -πpn ≤ 0}` and `S_n^- ⊆ {v > π(1+pn) ≥ π}` for `n ≥ 0`, `p ≥ 0`.
4. *Resonance* (proved). If `pN = 2` the three defining conditions of `S_n^-` and
   `S^+_{-n-N}` coincide (`linear_combination π * hN`). Conversely the tip `i·3π/2` of `S_0^-`
   is in `Δ_p`'s complement, so (if `Σ_p ⊆ Δ_p`) in some `S_m^+`; then `0 ≤ log sin θ`,
   `θ = 3π/2 + π(1+pm) ∈ (0,π)`, forces `sin θ = 1`, `θ = π/2` (`Real.injOn_cos`), `pm = -2`,
   `N = (-m).toNat`. `imageDomain_two` adds the inclusion `Δ_2 ⊆ Σ_2` (`S_m^+ = S^-_{-m-1}` for
   `m < 0`).
5. *Openness* (proved). The ball `|Im z - Im w| < 1` meets `S_n^+` only for `n` in an explicit
   integer interval (`Int.floor_le`, `Int.le_ceil`), so the family is `LocallyFinite`;
   `LocallyFinite.comp_injective` (ℕ ↪ ℤ), `LocallyFinite.preimage_continuous` (for `S_n^-`) and
   `LocallyFinite.isClosed_iUnion` give closed unions.
6. *Simple connectivity* (proved, for every `p`, for `Δ_p` and `Σ_p`). The general lemma
   `isSimplyConnected_of_add_ofReal_mem`: a set `U` with `{Re w > 0} ⊆ U` and `U + t ⊆ U` for
   `t ≥ 0` is contractible. The homotopy `w + t(|Re w| + 1)` deforms the identity to a map into
   `{Re ≥ 1}`, and the straight-line homotopy to the constant `1` stays in `{Re > 0}`.
   `ContinuousMap.Homotopic.trans`, `contractible_iff_id_nullhomotopic`,
   `SimplyConnectedSpace.ofContractible`. Both `Δ_p` and `Σ_p` satisfy the hypotheses
   (`mem_*_of_re_pos`, `add_ofReal_mem_*`). `Σ_p ≠ ℂ`: the tip of `S_0^+` (`tip_mem_pocketPlus`).
7. *Arcs on the frontier* (proved). For `θ ∈ arcRange p n` and `m ≠ n`, put
   `θ' = θ + πp(n - m)` (the parameter of `S_m^+` at height `v = -πpn - θ`). The inequality
   `|θ - π/2| ≤ |θ' - π/2|` reduces to `πp(n-m)(2(θ - π/2) + πp(n-m)) ≥ 0`, which follows from
   the bounds of `arcRange` (for `n = 0` only `m > n` occurs). Then `sin θ' ≤ sin θ`
   (`sin_le_sin_of_abs_le`, via `Real.cos_sub_pi_div_two`, `Real.cos_abs`,
   `Real.cos_le_cos_of_nonneg_of_le_pi`), so `arcPoint + ε ∉ S_m^+`; `S_m^-` lies in `v > 0`.
   Hence `arcPoint ∈ closure Δ_p \ Δ_p = ∂Δ_p` (`IsOpen.frontier_eq`, `mem_closure_of_tendsto`).
   Corners are limits of arc points (`Real.continuousAt_log`, `Ioo_mem_nhdsLT`) and the frontier
   is closed. For `Σ_p` (`arcPoint_mem_frontier_periodicDomain`) the same comparison works for
   every `m ≠ n` in `ℤ` (`θ' = θ + πp(n - m)` is at least as far from `π/2`), on the symmetric
   range `periodicArcRange p`.

## 5. Implementation plan

Done: everything except `FrontierImageDomainStatement` (including the `Σ_p` geometry requested
by review C: `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ`, the periodic arcs).

`FrontierImageDomainStatement p` (for `0 < p`), elementary, ≈120 lines:
1. `w ∈ ∂Δ_p`, `Δ_p` open ⇒ `w ∉ Δ_p` ⇒ `w ∈ S_n^+` or `w ∈ S_n^-` for some `n : ℕ`; by
   `imageDomain_reflect` and `Homeomorph`-invariance of the frontier reduce to `S_n^+`.
2. If `Re w < log sin θ` (`θ = -πpn - Im w`), then `w` is in the interior of `S_n^+` (strict
   inequalities are open), contradicting `w ∈ closure Δ_p`. So `w = arcPoint p n θ`.
3. If `θ ∉ closure (arcRange p n)`, then `p < 1` and `θ > (π/2)(1+p)` or (`n ≥ 1` and
   `θ < (π/2)(1-p)`); then `θ' = θ ∓ πp ∈ (0,π)` is strictly closer to `π/2`, so
   `Re w = log sin θ < log sin θ'` and `w` is in the interior of `S_{n±1}^+`. Contradiction.
Difficulty: easy/medium.

## 6. Source issues

- **Error** (tex 567): the profile of `S_n^+` must be `log sin (v + π(1+pn))` (equivalently
  `log sin(-πpn - v)`), not `log sin(π(1+pn) - v)`. The printed one is negative for
  `n = 0`, `v ∈ (-π, 0)`, contradicts (3.17)–(3.18) with Lemma 3.5 (`v = -πpn - θ`) and is not
  the reflection of the (correct) `S_n^-`. Already corrected in `Objects.lean`.
- **Clarification** (tex 666, 667): Lemma 3.7 is applied to `D = Δ_p`, which requires `Δ_p` to be
  open, simply connected and `≠ ℂ`; the paper does not say why. Openness: local finiteness of the
  pockets. Simple connectivity: `Δ_p + t ⊆ Δ_p` (`t ≥ 0`) and `{Re > 0} ⊆ Δ_p`, so `Δ_p` is
  contractible. The same applies to `Σ_p` (tex 977, "completely analogous"): open, simply
  connected, `≠ ℂ` (`-iπ/2 ∉ Σ_p`), and its arcs `θ ∈ periodicArcRange p` lie on `∂Σ_p` for every
  `n ∈ ℤ`.
- **Clarification** (tex 666): "every point `x` … is mapped to a finite point of `∂Δ_p`" needs
  that the arcs `θ ∈ (θ^+, θ^-)` of (3.18) are not covered by the neighbouring pockets when
  `p < 1`; this is `arcPoint_mem_frontier` (strict inequality `|θ' - π/2| > |θ - π/2|`).
- **Clarification** (tex 978): "`Σ_p ⊆ Δ_p` iff `2/p` is a positive integer" — proof: the
  identity `S_n^- = S^+_{-n-N}`; conversely the tip `i·3π/2` of `S_0^-` lies in some `S_m^+` only
  if `pm = -2`.
- **Typo** (tex 638, legend of Figure 1): "complement of `D_p`" should be "complement of `Δ_p`";
  tex 651: "the conformal map `L`" should be "`Ψ_p`".
