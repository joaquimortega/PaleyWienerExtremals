# Module `ConformalImage` (group C)

File: `PWExtremals/ConformalImage.lean`. Imports `ImageDomain`, `BoundarySurjectivity`.
**Theorem 3.6 is proved from named hypotheses**; what remains is to supply the hypotheses.

## 1. Source

Theorem 3.6 (`e:cf:onto`, tex lines 652–666; the README and `Interfaces.lean` call it
Theorem 3.7): `Ψ_p = W_p - log(𝓜_p/π)` maps `ℍ` conformally onto `Δ_p`. The proof in the paper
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
        (𝓝 (reflectHalf (arcPoint p n θ)))) ∧
    (p < 1 → ∀ n : ℕ, 1 ≤ n →
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (τ n : ℂ))
        (𝓝 (arcPoint p n (Real.pi / 2 * (1 - p)))) ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (-(σ n : ℂ)))
        (𝓝 (reflectHalf (arcPoint p n (Real.pi / 2 * (1 - p))))))
```

`BoundaryArcStatement` is (3.16)–(3.18) with Lemma 3.5 in `Ψ_p`-coordinates: on `(τ_n, τ_{n+1})`,
`Ψ_p(x + i0) = arcPoint p n θ_p(x)`; on `(τ_{-n-1}, τ_{-n}) = (-σ(n+1), -σ n)`,
`Ψ_p(x + i0) = reflectHalf (arcPoint p n (π - θ_p(x)))` (from `V = π(2 + pn) - θ_p` on that
interval, Group B's `NegativeIntervalStatement`); for `p < 1` the zeros go to the corners.

**Elementary facts about `Ψ_p`** (proved).

```lean
theorem IsNormalizedPrimitive.differentiableOn_shiftedMap {p : ℝ} {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) : DifferentiableOn ℂ (shiftedMap p W) upperHalfPlane
theorem injOn_shiftedMap {p : ℝ} {W : ℂ → ℂ} (hinj : InjOn W upperHalfPlane) :
    InjOn (shiftedMap p W) upperHalfPlane
theorem shiftedMap_im (p : ℝ) (W : ℂ → ℂ) (z : ℂ) :
    (shiftedMap p W z).im = (W z).im
theorem tendsto_ofReal_mul_I_nhdsWithin :
    Tendsto (fun ε : ℝ ↦ (ε : ℂ) * I) (𝓝[>] 0) (𝓝[upperHalfPlane] 0)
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
`Ψ_2(ℍ) = Σ_2 = Δ_2`.

## 3. Dependencies

| Used | Kind | Supplier |
| --- | --- | --- |
| `InjOn W upperHalfPlane` | hypothesis | `Univalence` (`IsNormalizedPrimitive.injOn`), using `Im G_p > 0` (`CauchyTransform`) |
| `IsNormalizedPrimitive p φ W` | `Objects` | existence: `PowerIdentity` (`NormalizedPrimitiveExistsStatement`) |
| `BoundarySurjectivityStatement` | hypothesis | `BoundarySurjectivity` (from three external inputs) |
| `FrontierClusterStatement`, `BoundaryLimitStatement` | hypotheses | from `BoundaryArcStatement` + `ImageDomain` (planned theorems above) |
| `BoundaryArcStatement` | cross-group | `PowerIdentity`: `BoundaryRelationStatement`, `BoundaryCurveStatement`, `ZeroArgLimitStatement`, plus a **corner limit** for `p < 1` (see below) |
| `isOpen_imageDomain`, `isSimplyConnected_imageDomain`, `imageDomain_ne_univ`, `strip_subset_imageDomain`, `arcPoint_mem_frontier`, `reflectHalf_arcPoint_mem_frontier`, `corner_mem_frontier`, `FrontierImageDomainStatement` | same group | `ImageDomain` |

Translation from Group B (`PowerIdentity.md`): its `boundaryArc p n` is
`(· + log(𝓜_p/π)) '' {arcPoint p n θ | θ ∈ arcRange p n}` (same `arcStart`/upper bound); its
`BoundaryRelationStatement` gives `Tendsto W (𝓝[ℍ] x) (𝓝 (boundaryValue W x))` at every
`x ≠ 0` with `φ x ≠ 0`; its `BoundaryCurveStatement` gives the images of the intervals. The
corner limits `Tendsto (shiftedMap p W) (𝓝[ℍ] (τ n)) (𝓝 corner)` for `p < 1` are **not** among
Group B's statements: they follow from Lemma 3.2 (3.6) (`|W'(τ + η)| ≤ C|η|^{-p}`, integrable)
and `ZeroImWLimitStatement`; requested as a cross-group statement.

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

**`boundaryLimit_of_boundaryArc`** (to do; formalizable now, ≈100 lines).
1. `τ n → ∞` and `σ n → ∞`: a bounded strictly increasing sequence of zeros would accumulate,
   and `φ ≡ 0` near the limit by the identity theorem
   (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), contradicting `φ 0 = 1`.
2. The exceptional set `{0} ∪ range τ ∪ range (-σ)` is countable, hence null
   (`Set.Countable.measure_zero`); use `measure_mono_null` / `ae_iff`.
3. For `x > 0` outside it: `n = max {k | τ k < x}` exists by step 1, and `x ∈ Ioo (τ n) (τ (n+1))`;
   the arc clause gives the limit `arcPoint p n θ ∈ ∂Δ_p` (`arcPoint_mem_frontier`). For `x < 0`
   use `σ` and `reflectHalf_arcPoint_mem_frontier`.

**`frontierCluster_of_boundaryArc`** (to do; formalizable now, ≈80 lines).
By `FrontierImageDomainStatement`, `w = arcPoint p n θ` or its reflection, with
`θ ∈ closure (arcRange p n) ∩ (0, π)`. If `θ ∈ arcRange p n`, the "onto" clause gives `x` and a
limit, hence a cluster point (`Tendsto.mapClusterPt`, using `𝓝[ℍ] x ≠ ⊥`). Otherwise `p < 1`
and `θ` is an endpoint: the upper endpoint `π(1+p)/2` is the corner
`arcPoint p (n+1) (π(1-p)/2)` (`arcPoint_corner`), the limit at `τ (n+1)`; the lower endpoint
(`n ≥ 1`) is the limit at `τ n`. (Alternatively, without the corner limits: corners are limits of
arc boundary values `Ψ_p(x + i0)`, `x → τ_n`, which already makes them cluster values.)

## 5. Implementation plan

- Proved: `notMem_image_of_mapClusterPt`, `mapsTo_imageDomain`, `conformalImage_of_boundary` and
  the helpers.
- To prove: `boundaryLimit_of_boundaryArc`, `frontierCluster_of_boundaryArc` (easy–medium), after
  `FrontierImageDomainStatement` in `ImageDomain`.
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
