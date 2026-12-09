# Module `ConformalImage` (group C)

File: `PWExtremals/ConformalImage.lean`. Imports `ImageDomain`, `BoundarySurjectivity`,
`PowerIdentity` (to consume Group B's boundary statements; acyclic).
**Theorem 3.6 is proved from named hypotheses**; what remains is to supply the hypotheses.

## 1. Source

Theorem 3.6 (`e:cf:onto`, tex lines 652–666): `Ψ_p = W_p - log(𝓜_p/π)` maps `ℍ` conformally onto `Δ_p`. The proof in the paper
is one paragraph (tex 666): "The preceding discussion shows that `Ψ_p` maps `ℍ` into `Δ_p`. It
also verifies that every point `x` … that is not a zero of `xφ_p(x)` is mapped to a finite point
of `∂Δ_p`. Theorem 3.6 is therefore a consequence of [Lemma 3.7]." The "preceding discussion"
is Lemma 3.4 (`u:lem:W-identity`, tex 511–537), (3.16)–(3.18) (tex 543–553) and Lemma 3.5
(`lem:thetaV`, tex 555–563).

## 2. Statements

**Hypotheses on the boundary behaviour of `Ψ_p`.**

```lean
def BoundaryLimitStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ᵐ x : ℝ, ∃ w ∈ frontier (imageDomain p),
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

def FrontierClusterStatement (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ w ∈ frontier (imageDomain p), ∃ x : ℝ,
    MapClusterPt w (𝓝[upperHalfPlane] (x : ℂ)) (shiftedMap p W)

def BoundaryArcStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∃ τ σ : ℕ → ℝ, ZeroEnumeration φ τ ∧ ZeroEnumeration (fun z ↦ φ (-z)) σ ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (τ n) (τ (n + 1)), ∃ θ ∈ arcRange p n,
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ))) ∧
    (∀ n : ℕ, ∀ θ ∈ arcRange p n, ∃ x ∈ Ioo (τ n) (τ (n + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (arcPoint p n θ))) ∧
    (∀ n : ℕ, ∀ x ∈ Ioo (σ n) (σ (n + 1)), ∃ θ ∈ arcRange p n,
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n θ)))) ∧
    (∀ n : ℕ, ∀ θ ∈ arcRange p n, ∃ x ∈ Ioo (σ n) (σ (n + 1)),
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(x : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n θ))))
```

`BoundaryArcStatement` is (3.16)–(3.18) with Lemma 3.5 in `Ψ_p`-coordinates: on `(τ_n, τ_{n+1})`,
`Ψ_p(x + i0) = arcPoint p n θ_p(x)`; on `(τ_{-n-1}, τ_{-n}) = (-σ(n+1), -σ n)`,
`Ψ_p(x + i0) = reflectHalf (arcPoint p n (π - θ_p(x)))` (from `V = π(2 + pn) - θ_p` on that
interval, Group B's `NegativeIntervalStatement`). The former last clause (for `p < 1`, `Ψ_p`
tends to the corners at the zeros `±τ_n`) was removed after review: no module supplied it, and
Theorem 3.6 does not need it, because the corners are cluster values as limits of arc points
(plan of `frontierCluster_of_boundaryArc`). The limits at the zeros are now
`ZeroLimitExistsStatement` and `ZeroCornerLimitStatement` in `PowerIdentity` (planned from
Lemma 3.2, (3.6)); they are used in §4 (`boundaryExtension_of_boundaryArc` in `Uniqueness`), and
`ZeroCornerLimitStatement.tendsto_shiftedMap` below recovers the removed clause from them.

**Boundary correspondence of `Ψ_p`** (planned; supplier of the interface
`HasBoundaryCorrespondence`, moved to `Interfaces` from `ZeroExpansion` after review F, used by
`Monotonicity` and `ZeroExpansion`).

```lean
def ShiftedMapBoundaryCorrespondenceStatement (p : ℝ) : Prop :=
  ∀ φ W : ℂ → ℂ, 0 < p → IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
    HasBoundaryCorrespondence (shiftedMap p W)
```

**Group B's boundary curves in the coordinates of `ImageDomain`** (proved).

```lean
theorem boundaryArc_eq (p : ℝ) (n : ℕ) :
    boundaryArc p n = (fun w ↦ w + (Real.log (extremalValue p / Real.pi) : ℂ)) ''
      (arcPoint p n '' arcRange p n)
theorem arcPoint_corner_eq {p : ℝ} (hp1 : p < 1) (n : ℕ) :
    arcPoint p n (Real.pi / 2 * (1 - p)) =
      (Real.log (Real.cos (Real.pi * p / 2)) : ℂ) + (vPlus p n : ℂ) * I
theorem ZeroCornerLimitStatement.tendsto_shiftedMap {p : ℝ} (hp1 : p < 1) {W : ℂ → ℂ}
    {τ σ : ℕ → ℝ} (h : ZeroCornerLimitStatement p W τ σ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (τ n : ℂ))
        (𝓝 (arcPoint p n (Real.pi / 2 * (1 - p)))) ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(σ n : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n (Real.pi / 2 * (1 - p)))))
```

**Elementary facts about `Ψ_p`** (proved). The generic facts
`IsNormalizedPrimitive.differentiableOn_shiftedMap`, `injOn_shiftedMap` and `shiftedMap_im`
moved to `Objects`, and `tendsto_ofReal_mul_I_nhdsWithin`, `isOpen_upperHalfPlane`,
`isPreconnected_upperHalfPlane` to `Basic` (the private copies here were removed).

```lean
theorem IsNormalizedPrimitive.tendsto_im_I_mul {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) :
    Tendsto (fun ε : ℝ ↦ (W ((ε : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (Real.pi / 2))
```

**`Ψ_p(ℍ) ⊆ Δ_p`** (proved).

```lean
theorem notMem_image_of_mapClusterPt {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlane) (hinj : InjOn F upperHalfPlane) {x : ℝ}
    {w : ℂ} (hw : MapClusterPt w (𝓝[upperHalfPlane] (x : ℂ)) F) :
    w ∉ F '' upperHalfPlane
theorem mapsTo_imageDomain {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hinj : InjOn W upperHalfPlane)
    (hcl : FrontierClusterStatement p W) :
    MapsTo (shiftedMap p W) upperHalfPlane (imageDomain p)
```

**Theorem 3.6** (proved from the hypotheses).

```lean
theorem conformalImage_of_boundary {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) (hinj : InjOn W upperHalfPlane)
    (hcl : FrontierClusterStatement p W) (hlim : BoundaryLimitStatement p W)
    (hBS : BoundarySurjectivityStatement) : ConformalImage p W
```

Planned (implementation phase, elementary):

```lean
theorem boundaryLimit_of_boundaryArc (hp : 0 < p) (hφ : Differentiable ℂ φ) (hφ0 : φ 0 = 1)
    (h : BoundaryArcStatement p φ W) : BoundaryLimitStatement p W
theorem frontierCluster_of_boundaryArc (hp : 0 < p) (hF : FrontierImageDomainStatement p)
    (h : BoundaryArcStatement p φ W) : FrontierClusterStatement p W
```

Sanity check `p = 2`: `Ψ_2 = Υ_2 = log sin(πz) - iπz`, injective on `ℍ`, `Ψ_2(x + i0) =
arcPoint 2 n (π(x - n))` on `(n, n+1)`; every point of `∂Δ_2` is such a boundary value, and
`Ψ_2(ℍ) = Σ_2 = Δ_2`. This checks the chain behind Theorem 3.6 (`BoundaryLimitStatement`,
`FrontierClusterStatement`, `BoundaryArcStatement` hold at `p = 2`). It does **not** check the
uniqueness chain of `Uniqueness`: `BoundaryExtensionStatement` and `ZeroLimitExistsStatement`
are false at `p = 2`, where the zeros go to `Re w = -∞`.

## 3. Dependencies

| Used | Kind | Supplier |
| --- | --- | --- |
| `InjOn W upperHalfPlane` | hypothesis | `Univalence` (`IsNormalizedPrimitive.injOn`), using `Im G_p > 0` (`CauchyTransform`) |
| `IsNormalizedPrimitive p φ W` | `Objects` | existence: `PowerIdentity` (`NormalizedPrimitiveExistsStatement`) |
| `BoundarySurjectivityStatement` | hypothesis | `BoundarySurjectivity` (from three external inputs) |
| `FrontierClusterStatement`, `BoundaryLimitStatement` | hypotheses | from `BoundaryArcStatement` + `ImageDomain` (planned theorems above) |
| `BoundaryArcStatement` | cross-group | `PowerIdentity`: `BoundaryRelationStatement`, `BoundaryCurveStatement`, `ZeroArgLimitStatement`, `PositiveIntervalStatement`, `NegativeIntervalStatement`, translated by `boundaryArc_eq`; the enumerations from `ZeroEnumerationExistsStatement` (`SimpleZeros`) |
| `ZeroCornerLimitStatement` (for `ZeroCornerLimitStatement.tendsto_shiftedMap`), `boundaryArc`, `vPlus` | cross-group | `PowerIdentity` (imported) |
| `HasBoundaryCorrespondence` | interface predicate | `Interfaces` |
| `isOpen_imageDomain`, `isSimplyConnected_imageDomain`, `imageDomain_ne_univ`, `strip_subset_imageDomain`, `arcPoint_mem_frontier`, `reflectHalf_arcPoint_mem_frontier`, `corner_mem_frontier`, `FrontierImageDomainStatement` | same group | `ImageDomain` |
| `ZeroEnumeration.tendsto_atTop`, `ZeroEnumeration.exists_mem_Ioo` | group A (proved) | `SimpleZeros` (through `PowerIdentity`) |
| `shiftedMap_im`, `injOn_shiftedMap`, `IsNormalizedPrimitive.differentiableOn_shiftedMap`; topology of `ℍ` | shared | `Objects`, `Basic` |

Translation from Group B (`PowerIdentity.md`): its `boundaryArc p n` is
`(· + log(𝓜_p/π)) '' {arcPoint p n θ | θ ∈ arcRange p n}` (`boundaryArc_eq`, proved); its
`BoundaryRelationStatement` gives `Tendsto W (𝓝[ℍ] x) (𝓝 (boundaryValue W x))` at every
`x ≠ 0` with `φ x ≠ 0`; its `BoundaryCurveStatement` gives the images of the intervals. The
corner limits for `p < 1` are `ZeroCornerLimitStatement` (planned in `PowerIdentity` from
Lemma 3.2, (3.6), and `ZeroImWLimitStatement`); `arcPoint_corner_eq` and
`ZeroCornerLimitStatement.tendsto_shiftedMap` translate their values. Theorem 3.6 does not use
them.

## 4. Detailed proof

**`notMem_image_of_mapClusterPt`** (proved). Let `w = F(z₀)`, `z₀ ∈ ℍ`, `r = Im z₀ / 2`,
`B = ball z₀ r ⊆ ℍ`. `F` is analytic on `ℍ` (`DifferentiableOn.analyticOnNhd`) and not constant
(injective), so `F(B)` is open (`AnalyticOnNhd.is_constant_or_isOpen`) and a neighbourhood of
`w`. By `mapClusterPt_iff_frequently`, frequently in `𝓝[ℍ] x` the value `F(z)` lies in `F(B)`;
eventually `z ∈ ℍ \ B` (`|Im z| < r` near the real point `x`). `Frequently.and_eventually` gives
`z ∉ B`, `z' ∈ B` with `F z = F z'`, contradicting injectivity.

**`mapsTo_imageDomain`** (proved). `S = Ψ_p(ℍ)` is preconnected (`IsPreconnected.image`,
`ℍ` convex). `S ∩ Δ_p ≠ ∅`: `Im W(iε) → π/2` (from `tendsto_sub_log`, `arg (εi) = π/2`:
`arg_real_mul`, `arg_I`), so for small `ε` the point `Ψ_p(iε)` lies in the strip
`0 ≤ Im ≤ π ⊆ Δ_p`. If `w ∈ closure Δ_p ∩ S` and `w ∉ Δ_p`, then `w ∈ ∂Δ_p`
(`IsOpen.frontier_eq`), so `w` is a boundary cluster value (`FrontierClusterStatement`) and
`w ∉ S` (previous lemma). `IsPreconnected.subset_of_closure_inter_subset` gives `S ⊆ Δ_p`.

**`conformalImage_of_boundary`** (proved). Apply `BoundarySurjectivityStatement` to
`D = Δ_p` (open, simply connected, `≠ ℂ` by `ImageDomain`) and `F = Ψ_p`.

**`boundaryLimit_of_boundaryArc`** (to do; formalizable now, ≈60 lines).
1. `τ n → ∞` and `σ n → ∞`: `ZeroEnumeration.tendsto_atTop` (proved in `SimpleZeros`; a bounded
   strictly increasing sequence of zeros would accumulate, and `φ ≡ 0` by the identity theorem).
2. The exceptional set `{0} ∪ range τ ∪ range (-σ)` is countable, hence null
   (`Set.Countable.measure_zero`); use `measure_mono_null` / `ae_iff`.
3. For `x > 0` outside it: `x ∈ Ioo (τ n) (τ (n+1))` for some `n` (`ZeroEnumeration.exists_mem_Ioo`);
   the arc clause gives the limit `arcPoint p n θ ∈ ∂Δ_p` (`arcPoint_mem_frontier`). For `x < 0`
   use `σ` and `reflectHalf_arcPoint_mem_frontier`. (`boundaryExtension_of_boundaryArc` in
   `Uniqueness` already carries out steps 1 and 3.)

**`frontierCluster_of_boundaryArc`** (to do; formalizable now, ≈80 lines).
By `FrontierImageDomainStatement`, `w = arcPoint p n θ` or its reflection, with
`θ ∈ closure (arcRange p n) ∩ (0, π)`. If `θ ∈ arcRange p n`, the "onto" clause gives `x` and a
limit, hence a cluster point (`Tendsto.mapClusterPt`, using `𝓝[ℍ] x ≠ ⊥`). Otherwise `p < 1`
and `θ = θ*` is an endpoint (a corner); no limit at the zeros is needed:
1. Take `θ_k → θ*` in `arcRange p n`. The "onto" clause gives `x_k ∈ Ioo (τ n) (τ (n+1))` with
   `Ψ_p → arcPoint p n θ_k` at `x_k`.
2. Pass to a subsequence `x_k → x* ∈ [τ n, τ (n+1)]` (compactness; `tendsto_subseq`).
3. The corner `arcPoint p n θ*` is a cluster value of `Ψ_p` in `𝓝[ℍ] x*`: for neighbourhoods
   `U ∋ x*`, `V ∋ corner`, pick `k` with `x_k ∈ U` and `arcPoint p n θ_k ∈ V` (continuity of
   `arcPoint p n` at `θ*`), then `z ∈ U ∩ ℍ` near `x_k` with `Ψ_p z ∈ V`.
This suffices because `FrontierClusterStatement` asks only for `∃ x`.

**`ShiftedMapBoundaryCorrespondenceStatement`** (planned; route not fixed, L–XL). Let
`Ψ_p(x + iy) → w` and `Ψ_p(z_k) → w`. Then `w ∈ ∂Δ_p`: it is a boundary value, and `Ψ_p(ℍ) = Δ_p`
is open, so `w ∉ Δ_p` by `notMem_image_of_mapClusterPt`. Hence `z_k` has no limit point in
`ℍ`. A limit point `x' ∈ ℝ`, `x' ≠ x`, is excluded because the cluster set at `x'` is the single
boundary value there (continuation across the intervals, corners for `p < 1`, `Re → -∞` at `0`
and, for `p ≥ 1`, at the zeros) and distinct real points have distinct boundary values (`θ_p`
strictly monotone on each arc; distinct arcs are disjoint). The case `z_k → ∞` needs the
behaviour of `Ψ_p` near `∞` (the prime end at `∞`); this is the Carathéodory-type core, and if no
elementary route appears it should be ledgered as an input.

## 5. Implementation plan

- Proved: `notMem_image_of_mapClusterPt`, `mapsTo_imageDomain`, `conformalImage_of_boundary` and
  the helpers.
- Proved after review: `boundaryArc_eq`, `arcPoint_corner_eq`,
  `ZeroCornerLimitStatement.tendsto_shiftedMap` (bridges to `PowerIdentity`).
- To prove: `boundaryLimit_of_boundaryArc`, `frontierCluster_of_boundaryArc` (easy–medium), after
  `FrontierImageDomainStatement` in `ImageDomain`.
- `ShiftedMapBoundaryCorrespondenceStatement`: planned, hard (see §4); not needed for
  Theorem 3.6 or Theorem 1.1, only for §5 (`Monotonicity`) and §9 (`ZeroExpansion`).
- Then the interface `ConformalImage p W` holds for an extremal `φ` (`0 < p`) conditionally on
  `BoundarySurjectivityStatement` (three external inputs) and Group B's boundary statements.

## 6. Source issues

- **Gap** (tex 666): "The preceding discussion shows that `Ψ_p` maps `ℍ` into `Δ_p`" is not
  shown; Lemma 3.4 and Lemma 3.5 only describe boundary values. Fix: every point of `∂Δ_p` is a
  boundary value (or, at corners, a limit) of `Ψ_p` at a real point — the arcs are traversed
  completely because `θ_p` is continuous and increasing between `θ^+(τ_n)` and `θ^-(τ_{n+1})`;
  an injective holomorphic map does not attain its boundary cluster values (open mapping);
  `Ψ_p(ℍ)` is connected and contains `Ψ_p(iε)`, which lies in the strip `0 < v < π ⊆ Δ_p`.
  Hence `Ψ_p(ℍ) ⊆ Δ_p`. This inclusion is essential for Lemma 3.7 (see `BoundarySurjectivity`).
- **Clarification** (tex 666): "mapped to a finite point of `∂Δ_p`": that the arcs lie on `∂Δ_p`
  (rather than inside overlapping pockets for `p < 1`) is `arcPoint_mem_frontier`.
- **Clarification** (tex 550): "by symmetry" cannot refer to evenness of `φ_p` (not yet known).
  The image of `(τ_{-n-1}, τ_{-n})` is obtained from Lemma 3.2 at the negative zeros (same local
  form) and the computation `V = π(2 + pn) - θ_p` on that interval; it is the reflection in
  `v = π/2` of the arc of `S_n^+`, with parameter `π - θ_p(x)`.
- **Typo** (tex 543, (3.16)): "`θ^-(0) = V^+(0) = π`" should read "`θ^-(0) = V^-(0) = π`".
