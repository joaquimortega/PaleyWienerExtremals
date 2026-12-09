# Module `PowerIdentity` (group B)

File: `PWExtremals/PowerIdentity.lean`. Imports `CauchyTransform`, `DifferentialEquation`,
`LocalCauchy`, `Univalence`.

## 1. Source

§3.3 "The map `W_p` and its boundary values" (tex lines 492–563):
- (3.12) `eq:difflog`: `𝓜_p/G_p = (d/dz) log(z² φ_p^p/G_p)`;
- definition of `W_p`, normalized by (3.13) `u:eq:W`: `W_p(z) = log z + O(z)`;
- `θ_p(x) = arg G_p(x + i0)`;
- Lemma 3.4 (`u:lem:W-identity`): univalence, (3.14) `u:eq:power-identity`
  `φ^p = G_p e^{W_p}/(𝓜_p z²)`, continuation, (3.15) `u:eq:boundary-mod`
  `e^{U_p} = (𝓜_p/π) sin θ_p`, `V_p' = -θ_p' < 0`;
- `θ^±(t)`, `V^±(t)`, (3.16) `eq:aroundzero`, (3.17) `eq:boundary1`, (3.18) `eq:boundary2`, the
  reflection statement for negative zeros (tex 550);
- Lemma 3.5 (`lem:thetaV`).

Also used: (4.3) `eq:L-formula` from §4 (tex 717), which is the logarithmic form of (3.14).
Not stated in the source: for `0 < p < 1`, the limits of `W_p` at the zeros (the corners of
`Δ_p`), which follow from Lemma 3.2, (3.6) (`LocalCauchy`) and Lemma 3.5; they are used
implicitly in §4 (tex 701) and supply `BoundaryExtensionStatement` (`Uniqueness`).

## 2. Statements

Notation: `W = U + iV`. `boundaryValue W x` is `W(x + i0)` and `boundaryArg p φ x` is `θ_p(x)`
(both from `CauchyTransform`). Negative zeros are `τ_{-n} = -σ n`, where `σ` enumerates the
positive zeros of `z ↦ φ(-z)` (`ZeroEnumeration (fun z ↦ φ (-z)) σ`). `m = min(1, p)`.

**Existence and uniqueness of `W_p`.**

```lean
def UpperHalfPlanePrimitiveStatement : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlane →
    ∃ F : ℂ → ℂ, ∀ z ∈ upperHalfPlane, HasDerivAt F (f z) z

def NormalizedPrimitiveExistsStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W

def NormalizedPrimitiveBigOStatement (W : ℂ → ℂ) : Prop :=
  (fun z ↦ W z - Complex.log z) =O[𝓝[upperHalfPlane] 0] fun z ↦ z

theorem IsNormalizedPrimitive.eqOn {p : ℝ} {φ W₁ W₂ : ℂ → ℂ}
    (h₁ : IsNormalizedPrimitive p φ W₁) (h₂ : IsNormalizedPrimitive p φ W₂) :
    EqOn W₁ W₂ upperHalfPlane                                          -- proved
```

Univalence is `IsNormalizedPrimitive.injOn` (module `Univalence`).

**Power identity.**

```lean
def LogBranchExistsStatement (φ : ℂ → ℂ) : Prop :=
  ∃ L : ℂ → ℂ, IsLogBranch φ L

def LogFormulaStatement (p : ℝ) (φ W L : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane, W z =
    p * L z + 2 * Complex.log z - Complex.log (cauchyG p φ z) + (Real.log (extremalValue p) : ℂ)

theorem powerIdentity_of_logFormula {p : ℝ} {φ W L : ℂ → ℂ} (hL : IsLogBranch φ L)
    (hF : LogFormulaStatement p φ W L) (hM : 0 < extremalValue p)
    (hG : ∀ z ∈ upperHalfPlane, cauchyG p φ z ≠ 0) : PowerIdentity p φ W   -- proved
```

**Boundary values.**

```lean
def PrimitiveContinuationStatement (φ W : ℂ → ℂ) : Prop :=
  ∀ x₀ : ℝ, x₀ ≠ 0 → φ x₀ ≠ 0 → ∃ r > 0, ∃ g : ℂ → ℂ,
    DifferentiableOn ℂ g (Metric.ball (x₀ : ℂ) r) ∧
    EqOn g W (Metric.ball (x₀ : ℂ) r ∩ upperHalfPlane)

def BoundaryRelationStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 →
    Tendsto W (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (boundaryValue W x)) ∧
    0 < boundaryArg p φ x ∧ boundaryArg p φ x < Real.pi ∧
    Real.exp (boundaryValue W x).re = extremalValue p / Real.pi * Real.sin (boundaryArg p φ x) ∧
    ((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im < 0 ∧
    HasDerivAt (fun s : ℝ ↦ (boundaryValue W s).im)
      ((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im x ∧
    HasDerivAt (boundaryArg p φ)
      (-((extremalValue p : ℂ) / boundaryValue (cauchyG p φ) x).im) x

def AroundZeroStatement (p : ℝ) (φ W : ℂ → ℂ) : Prop :=
  Tendsto (boundaryArg p φ) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (boundaryArg p φ) (𝓝[<] 0) (𝓝 Real.pi) ∧
  Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] 0) (𝓝 Real.pi)

def PositiveIntervalStatement (p : ℝ) (φ W : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    (boundaryValue W x).im = -(Real.pi * p * n) - boundaryArg p φ x

def NegativeIntervalStatement (p : ℝ) (φ W : ℂ → ℂ) (σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (-σ (n + 1)) (-σ n),
    (boundaryValue W x).im = Real.pi * (2 + p * n) - boundaryArg p φ x
```

**Lemma 3.5.**

```lean
def ZeroArgLimitStatement (p : ℝ) (φ : ℂ → ℂ) (τ : ℝ) : Prop :=
  Tendsto (boundaryArg p φ) (𝓝[>] τ) (𝓝 (Real.pi / 2 * (1 - min 1 p))) ∧
  Tendsto (boundaryArg p φ) (𝓝[<] τ) (𝓝 (Real.pi / 2 * (1 + min 1 p)))

def vPlus (p : ℝ) (n : ℕ) : ℝ := -(Real.pi * n * p) - Real.pi / 2 * (1 - min 1 p)
def vMinus (p : ℝ) (n : ℕ) : ℝ := -(Real.pi * (n - 1) * p) - Real.pi / 2 * (1 + min 1 p)

def ZeroImWLimitStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] (τ n)) (𝓝 (vPlus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] (τ n)) (𝓝 (vMinus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[>] (-σ n)) (𝓝 (Real.pi - vMinus p n)) ∧
    Tendsto (fun x : ℝ ↦ (boundaryValue W x).im) (𝓝[<] (-σ n)) (𝓝 (Real.pi - vPlus p n))
```

**Corners: limits at the zeros for `0 < p < 1`.**

```lean
def ZeroLimitExistsStatement (φ W : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, φ t = 0 → ∃ w : ℂ, Tendsto W (𝓝[upperHalfPlane] (t : ℂ)) (𝓝 w)

def ZeroCornerLimitStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Tendsto W (𝓝[upperHalfPlane] (τ n : ℂ))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + (vPlus p n : ℂ) * I)) ∧
    Tendsto W (𝓝[upperHalfPlane] (-(σ n : ℂ)))
      (𝓝 (((Real.log (extremalValue p / Real.pi) + Real.log (Real.cos (Real.pi * p / 2)) : ℝ)
        : ℂ) + ((Real.pi - vPlus p n : ℝ) : ℂ) * I))
```

These are the full `𝓝[ℍ]` limits (unrestricted approach in `ℍ`), not the one-sided limits of
`V(x + i0)` along `ℝ` given by `ZeroImWLimitStatement`. `ZeroLimitExistsStatement` is what
`BoundaryExtensionStatement` needs at the zeros (`boundaryExtension_of_boundaryArc` in
`Uniqueness`). `ZeroCornerLimitStatement` gives the values: `sin θ^±(τ) = cos(πp/2)` and
`V⁺ = V⁻` at the zeros when `p < 1`. In the coordinates of `ImageDomain` the value at `τ_n` is
`arcPoint p n (π(1 - p)/2)` shifted by `log(𝓜_p/π)` (`arcPoint_corner_eq` and
`ZeroCornerLimitStatement.tendsto_shiftedMap` in `ConformalImage`). Both statements fail for
`p ≥ 1`, where the zeros are mapped to `Re w = -∞`; the planned theorems carry `p < 1`.

**Boundary curves (3.17)–(3.18) and their reflections.**

```lean
def arcStart (p : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else Real.pi / 2 * (1 - min 1 p)

def boundaryArc (p : ℝ) (n : ℕ) : Set ℂ :=
  {w | ∃ θ ∈ Ioo (arcStart p n) (Real.pi / 2 * (1 + min 1 p)),
    w = ((Real.log (extremalValue p / Real.pi) + Real.log (Real.sin θ) : ℝ) : ℂ) +
      ((-(Real.pi * p * n) - θ : ℝ) : ℂ) * I}

def BoundaryCurveStatement (p : ℝ) (W : ℂ → ℂ) (τ σ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, boundaryValue W '' Ioo (τ n) (τ (n + 1)) = boundaryArc p n) ∧
  ∀ n : ℕ, boundaryValue W '' Ioo (-σ (n + 1)) (-σ n) =
    (fun w ↦ conj w + (Real.pi : ℂ) * I) '' boundaryArc p n
```

`boundaryArc p n` is the arc `arcPoint p n '' arcRange p n` of `ImageDomain` shifted by
`log(𝓜_p/π)` (`boundaryArc_eq`, proved in `ConformalImage`, which imports this module).

Sanity check `p = 2`. Here `G_2 = π⁻¹ sin(πz) e^{iπz}` and `W_2 = -iπz + log(sin(πz)/π)`.
- On `(n, n+1)`: `θ = π(x - n)` and `V = -πx - nπ = -2πn - θ`; on `(-n-1, -n)`: `V = π(2 + 2n) - θ`.
- `e^U = |sin πx|/π = π⁻¹ sin θ` and `V' = -π = Im(1/G_2)`.
- `vPlus 2 1 = -2π`, `vMinus 2 1 = -π`, `π - vMinus 2 1 = 2π` and `π - vPlus 2 1 = 3π` all agree
  with these formulas.
- The interval formulas were also checked numerically by integrating `W_2' = 1/G_2` along paths.

## 3. Dependencies

| Used | Kind | Supplier |
| --- | --- | --- |
| `CauchyDerivStatement`, `im_cauchyG_pos`, `CauchyNearZeroStatement`, `CauchyContinuationStatement` | same group | `CauchyTransform` |
| `IsExtremal.extremalValue_pos` | group A | `Competitors` (through `CauchyTransform`) |
| `boundaryValue`, `boundaryArg`, `boundaryValue_eq_of_tendsto`; `isOpen_upperHalfPlane`, `convex_upperHalfPlane`, `nhdsWithin_upperHalfPlane_neBot` | shared | `Objects`, `Basic` |
| `DifferentialEquationStatement` | same group (conditional) | `DifferentialEquation` |
| `LocalExpansion{Small,One,Large}Statement`, `LocalZeroLimitStatement`, `localConstSmall_pos` | same group (conditional) | `LocalCauchy` |
| `IsNormalizedPrimitive.injOn`, `convex_upperHalfPlane` | same group | `Univalence` |
| `RealSimpleZeros φ` | interface | `SimpleZeros` |
| `ZeroEnumeration` | `Basic` | — (existence: `ZeroEnumerationExistsStatement`, `SimpleZeros`) |
| realness of `φ` on `ℝ` | cross-group | `Competitors.IsExtremal.im_eq_zero` |

No new external input.

Planned theorem signatures:

```lean
-- context: variable {p r : ℝ} {k : ℕ} {τ₀ : ℝ} {φ W L : ℂ → ℂ} {τ σ : ℕ → ℝ}
-- (typechecked with `:= sorry` in a scratch file against the compiled modules)
theorem upperHalfPlanePrimitive : UpperHalfPlanePrimitiveStatement
theorem normalizedPrimitiveExists (hp : 0 < p) (hφ : IsExtremal p φ)
    (hd : CauchyDerivStatement p φ) (h0 : CauchyNearZeroStatement p φ) :
    NormalizedPrimitiveExistsStatement p φ
theorem IsNormalizedPrimitive.bigO (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (h0 : CauchyNearZeroStatement p φ) :
    NormalizedPrimitiveBigOStatement W
theorem logBranchExists (hφ : φ ∈ PW p) (hφ0 : φ 0 = 1) (hZ : RealSimpleZeros φ) :
    LogBranchExistsStatement φ
theorem logFormula (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hd : CauchyDerivStatement p φ)
    (hode : DifferentialEquationStatement p φ) (h0 : CauchyNearZeroStatement p φ) :
    LogFormulaStatement p φ W L
theorem primitiveContinuation (hp : 0 < p) (hφ : IsExtremal p φ)
    (hW : IsNormalizedPrimitive p φ W) (hc : CauchyContinuationStatement p φ) :
    PrimitiveContinuationStatement φ W
theorem boundaryRelation (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hW : IsNormalizedPrimitive p φ W) (hL : IsLogBranch φ L)
    (hF : LogFormulaStatement p φ W L) (hc : CauchyContinuationStatement p φ) :
    BoundaryRelationStatement p φ W
theorem aroundZero (hp : 0 < p) (hφ : IsExtremal p φ) (hW : IsNormalizedPrimitive p φ W)
    (h0 : CauchyNearZeroStatement p φ) (hc : CauchyContinuationStatement p φ) :
    AroundZeroStatement p φ W
theorem positiveInterval (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hτ : ZeroEnumeration φ τ) (hW : IsNormalizedPrimitive p φ W)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) : PositiveIntervalStatement p φ W τ
theorem negativeInterval (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hW : IsNormalizedPrimitive p φ W) (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hc : CauchyContinuationStatement p φ) : NegativeIntervalStatement p φ W σ
theorem zeroArgLimit (hp : 0 < p) (hφ : IsExtremal p φ) (hreal : ∀ x : ℝ, (φ x).im = 0)
    (hZ : RealSimpleZeros φ) (ht : φ τ₀ = 0)
    (hexp : (p < 1 → LocalExpansionSmallStatement p φ τ₀) ∧
      (p = 1 → LocalExpansionOneStatement φ τ₀) ∧ (1 < p → LocalExpansionLargeStatement p φ τ₀))
    (hc : CauchyContinuationStatement p φ) : ZeroArgLimitStatement p φ τ₀
theorem zeroImWLimit (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hpos : PositiveIntervalStatement p φ W τ) (hneg : NegativeIntervalStatement p φ W σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    ZeroImWLimitStatement p W τ σ
theorem boundaryCurve (hp : 0 < p) (hφ : IsExtremal p φ) (hτ : ZeroEnumeration φ τ)
    (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ) (hrel : BoundaryRelationStatement p φ W)
    (h0 : AroundZeroStatement p φ W) (hpos : PositiveIntervalStatement p φ W τ)
    (hneg : NegativeIntervalStatement p φ W σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    BoundaryCurveStatement p W τ σ
theorem zeroLimitExists (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hZ : RealSimpleZeros φ) (hW : IsNormalizedPrimitive p φ W)
    (hexp : ∀ t : ℝ, φ t = 0 → LocalExpansionSmallStatement p φ t) :
    ZeroLimitExistsStatement φ W
theorem zeroCornerLimit (hp : 0 < p) (hp1 : p < 1) (hφ : IsExtremal p φ)
    (hτ : ZeroEnumeration φ τ) (hσ : ZeroEnumeration (fun z ↦ φ (-z)) σ)
    (hlim : ZeroLimitExistsStatement φ W) (hrel : BoundaryRelationStatement p φ W)
    (hV : ZeroImWLimitStatement p W τ σ)
    (harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t) :
    ZeroCornerLimitStatement p W τ σ
```

`zeroLimitExists` is the theorem requested by review C as `cornerLimit_of_localExpansion`
(`CornerLimitStatement` there is `ZeroLimitExistsStatement` in `Ψ_p` coordinates; the zero `t = 0`
is excluded automatically by `φ 0 = 1`). It needs `LocalExpansionSmallStatement` at zeros of
either sign; Lemma 3.2 is stated in the tex for positive zeros only, but the Lean statement and
its proof are for any real zero.

The assembled interface result is
`PowerIdentity p φ W := powerIdentity_of_logFormula hL (logFormula …) hM hG`.

## 4. Detailed proof

1. *Primitives on `ℍ`* — formalizable now (≈80 lines). Let `B_n = ball (n I) n` (`n ≥ 1`), so
   `z ∈ B_n ↔ |z|² < 2n Im z`; the `B_n` increase and exhaust `ℍ`, and `I ∈ B_n`.
   `DifferentiableOn.isExactOn_ball` and `IsExactOn.with_val_at` give `F_n` with `F_n' = f` on
   `B_n` and `F_n(I) = 0`. For `m ≤ n`, `F_m = F_n` on `B_m` (`IsOpen.eqOn_of_deriv_eq`, balls are
   preconnected). Set `F(z) = F_{N(z)}(z)` with `N(z) = ⌈|z|²/(2 Im z)⌉₊ + 1`. Then `F = F_{N(z)}`
   on the open set `B_{N(z)}`, so `HasDerivAt.congr_of_eventuallyEq` applies. (Alternatively,
   transport `isExactOn_ball` on the unit disc by the Cayley map.)
2. *Existence of `W`* — formalizable now. `f = 𝓜/G` is holomorphic on `ℍ`
   (`CauchyDerivStatement`, `im_cauchyG_pos` gives `G ≠ 0`); let `W₀` be a primitive (step 1).
   From `CauchyNearZeroStatement`: `|G(z) - 𝓜 z| ≤ C|z|²` and `|G(z)| ≥ 𝓜|z|/2` on
   `S = ℍ ∩ ball 0 δ`, so `|𝓜/G - 1/z| ≤ 2C/𝓜` on `S`. Then `F₀ = W₀ - log` has bounded derivative
   on the convex set `S` (`Complex.hasDerivAt_log` on the slit plane ⊇ `ℍ`), hence is Lipschitz
   there (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`). `F₀(iδ/(k+2))` is Cauchy and
   converges to some `c` (`cauchySeq_tendsto_of_complete`). By the Lipschitz bound,
   `F₀(z) → c` as `z → 0` in `ℍ` and `|F₀(z) - c| ≤ K|z|`. Take `W = W₀ - c`; this also gives
   `NormalizedPrimitiveBigOStatement`.
3. *Uniqueness* (proved). `W₁ - W₂` is constant on `ℍ`
   (`IsOpen.exists_eq_add_of_deriv_eq`), and the constant is the limit of
   `(W₁ - log) - (W₂ - log)` at `0`, which is `0`.
4. *Log branch* — formalizable now. Let `L₀` be a primitive of `φ'/φ` on `ℍ` (step 1;
   `φ ≠ 0` on `ℍ` by `RealSimpleZeros`). Then `(φ e^{-L₀})' = 0`, so `φ = κ e^{L₀}`. On
   `S' = ℍ ∩ ball 0 δ'`, where `|φ - 1| < 1`, `Complex.log ∘ φ` is a primitive of `φ'/φ`, so
   `L₀ - log φ ≡ c'` on `S'`. Put `L = L₀ - c'`: then `L = log φ → 0` at `0`, and `e^L = φ` on
   `ℍ` (`e^{-c'} = κ`). (Alternatively `Complex.exists_continuousOn_eqOn_exp_comp` on the simply
   connected `ℍ`, plus holomorphy of continuous logarithms.)
5. *`LogFormulaStatement`* — formalizable now. Let
   `Φ = pL + 2 log z - log G + log 𝓜 - W` on `ℍ`. Here `log G` is holomorphic since `G(ℍ) ⊆ ℍ`
   (`HasDerivAt.clog`). By the ODE, `Φ' = pφ'/φ + 2/z - G'/G - 𝓜/G = 0`, so `Φ` is constant
   (`IsOpen.is_const_of_deriv_eq_zero`). As `z → 0` in `ℍ`: `pL → 0`, `W - log z → 0`, and
   `log G - log z = log(G/z) → log 𝓜`. The last step uses `arg G, arg z ∈ (0, π)`, so
   `Im(log G - log z) ∈ (-π, π)` and `Complex.log_exp` identifies it with `log(G/z)`; and
   `G/z → 𝓜 > 0`. Hence `Φ ≡ 0`.
6. *`PowerIdentity`* (proved): exponentiate 5 (`Complex.exp_log`, `Complex.exp_nat_mul`).
7. *Continuation of `W`* — formalizable now. At `x₀ ≠ 0` with `φ(x₀) ≠ 0`, take the continuation
   `g` of `G` (`CauchyContinuationStatement`). Since `Im g(x₀) = π x₀²|φ(x₀)|^p > 0`, shrink to
   `r < |x₀|` with `g ≠ 0` on the ball. Let `Ŵ` be a primitive of `𝓜/g` on the ball
   (`isExactOn_ball`). `Ŵ - W` has zero derivative on `ball ∩ ℍ` (convex), so add a constant.
8. *`BoundaryRelationStatement`* — formalizable now. With `g`, `Ŵ` as in 7, `bv G x = g(x)` and
   `bv W x = Ŵ(x)` (`boundaryValue_eq_of_tendsto`).
   - `Im g(x) = πx²|φ(x)|^p > 0` gives `0 < θ < π`.
   - From 5, `Re W = p log|φ| + 2 log|z| - log|G| + log 𝓜` (since `Re L = log|φ|`). Passing to
     the boundary, `e^{U(x)} = 𝓜 x²|φ(x)|^p/|g(x)| = (𝓜/π) Im g(x)/|g(x)| = (𝓜/π) sin θ(x)`
     (`Complex.sin_arg`).
   - `V' = Im Ŵ'(x) = Im(𝓜/g(x))` (`HasDerivAt.comp_ofReal`, then `Complex.imCLM`), and
     `Im(𝓜/g) < 0` (`im_ofReal_div_neg`).
   - `θ' = -V'`: by 5, `V + θ = p Im L + 2 arg z` on the boundary. The right-hand side is locally
     constant on real intervals free of zeros (its derivative is `p Im(φ'/φ) = 0` for real `φ`),
     so `θ' = -V'` (`HasDerivAt` of `arg ∘ g` via `HasDerivAt.clog`, `Complex.log_im`). This avoids
     extending the ODE to the boundary.
9. *`AroundZeroStatement`* — formalizable now. Near `0`, `bv G x = g₀(x)` with
   `g₀(x)/x → 𝓜 > 0` and `Im g₀(x) > 0` for `x ≠ 0`. For `x ↓ 0`, `arg g₀(x) = arg(g₀(x)/x) → 0`.
   For `x ↑ 0`, `g₀(x) = -|x| · (g₀(x)/x)` with `Im(g₀(x)/x) < 0`, so
   `arg g₀(x) = π + arg(g₀(x)/x) → π` (`Complex.continuousAt_arg` at `𝓜`). For `V`:
   `bv W x - log x → 0` as `x → 0`, since `W - log z → 0` uniformly in `ℍ`, `log` is continuous
   from above at `x ≠ 0` (`Complex.continuousWithinAt_log_of_re_neg_of_im_zero` for `x < 0`), and
   `arg x = 0` for `x > 0`, `π` for `x < 0`.
10. *`PositiveIntervalStatement`* — formalizable now. On `(τ_n, τ_{n+1})`, by 5 on the boundary,
    `V(x) = p Im L(x + i0) + 2 arg x - θ(x)` with `arg x = 0`. The claim is
    **`Im L(x + i0) = -nπ` on `(τ_n, τ_{n+1})`**:
    - It is locally constant: its derivative is `Im(φ'/φ) = 0` (real `φ`), or `e^L = φ ∈ ℝ`
      gives `Im L ∈ πℤ`.
    - It is `0` on `(0, τ_1)`, because `L → 0` at `0`.
    - It drops by `π` across each simple zero `τ`. Near `τ`, `L = log(z - τ) + ℓ(z) + 2πij` on
      `ℍ ∩ ball τ ρ`, where `ℓ` is a holomorphic log of `ψ = dslope φ τ` (`ψ(τ) = φ'(τ) ≠ 0`
      real); `arg(s + i0)` is `0` for `s > 0` and `π` for `s < 0`.

    Induction on `n` with `ZeroEnumeration φ τ`, which guarantees no zeros between consecutive
    `τ n`.
11. *`NegativeIntervalStatement`* — same, with `arg x = π` (so `2 arg x = 2π`) and
    `Im L = +nπ` on `(-σ_{n+1}, -σ_n)` (`Im L` increases by `π` when moving left across a zero).
12. *`ZeroArgLimitStatement`* — formalizable now. The `O`/`o` remainders in the expansions are
    uniform on `ℍ ∩ ball 0 ρ`, so they pass to boundary values. For real `s ≠ 0` small,
    `bv G(τ + s) = C₁ i^{1-p}(s + i0)^p + O(|s|)`, where `(s + i0)^p = s^p` for `s > 0` and
    `|s|^p e^{iπp}` for `s < 0`. This is Mathlib's `cpow` of a negative real, the limit from
    above since `cpow = exp(p log)` and `log` is continuous from above. Hence `θ → (π/2)(1 - p)`
    for `s ↓ 0` and `θ → (π/2)(1 + p)` for `s ↑ 0` (`Complex.continuousAt_arg` at
    `e^{iπ(1∓p)/2} ∈ ℍ`; the relative error is `O(|s|^{1-p})`).
    - `p = 1`: `bv G(τ + s) ≈ C₂ s(log(1/|s|) - iπ[s<0])`, relative error `O(1/log(1/|s|))`, so
      `θ → 0, π`.
    - `p > 1`: `bv G(τ + s) = C₃ s + o(s)` together with `Im > 0` gives `θ → 0, π`.
13. *`ZeroImWLimitStatement`* — from 10–12:
    - `V^+(τ_n) = -pnπ - θ^+(τ_n) = vPlus`, `V^-(τ_n) = -p(n - 1)π - θ^-(τ_n) = vMinus`;
    - `V^+(-σ_n) = 2π + p(n - 1)π - θ^+(-σ_n) = π - vMinus p n`;
    - `V^-(-σ_n) = 2π + pnπ - θ^-(-σ_n) = π - vPlus p n`.
14. *`BoundaryCurveStatement`* — formalizable now.
    - On `(τ_n, τ_{n+1})`, `θ` is continuous and strictly increasing (`θ' = -V' > 0`, by 8), with
      one-sided limits `arcStart p n` and `(π/2)(1 + m)` (9, 12). So `θ` maps the interval onto
      `(arcStart p n, (π/2)(1 + m))` (IVT, `StrictMonoOn`).
    - `U = log(𝓜/π) + log sin θ` (by 8, `sin θ > 0`) and `V = -pnπ - θ` (by 10).
    - On the negative interval, `V = π(2 + pn) - θ`; with `θ' = π - θ` the point is
      `conj w + iπ`, `w ∈ boundaryArc p n`, since `sin(π - θ') = sin θ'`. The ranges match: the
      left end is `θ^+(-σ_{n+1}) = (π/2)(1 - m)`, the right end is `θ^-(-σ_n) = (π/2)(1 + m)`,
      or `π` for `n = 0`.
15. *`ZeroLimitExistsStatement`* (`zeroLimitExists`, `0 < p < 1`) — formalizable now, moderate.
    Fix a real zero `t` (`t ≠ 0` since `φ(0) = 1`).
    1. `C₁ > 0` by `localConstSmall_pos` (`t ≠ 0`, `φ'(t) ≠ 0` by `RealSimpleZeros`).
    2. The `O(η)` remainder of (3.6) gives `|G(t + η)| ≥ (C₁/2)|η|^p` on `ℍ ∩ ball 0 ρ` with
       `ρ ≤ (C₁/2K)^{1/(1-p)}`, hence `‖W'(t + η)‖ ≤ (2𝓜/C₁)|η|^{-p}`.
    3. Join `ζ ∈ ℍ ∩ ball t ρ` to `t + i|ζ - t|` by the chord; its points stay at distance
       `≥ |ζ - t|/√2` from `t`, so `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` gives
       `|W(ζ) - W(t + i|ζ - t|)| ≤ C'|ζ - t|^{1-p}`.
    4. Along the imaginary segment,
       `|W(t + is) - W(t + is')| ≤ (2𝓜/C₁)|s^{1-p} - s'^{1-p}|/(1-p)`. The sup-bound mean value
       inequality does not give this (`sup u^{-p}` blows up as `s' → 0`); use the FTC along the
       segment (`intervalIntegral.integral_eq_sub_of_hasDerivAt`,
       `intervalIntegral.norm_integral_le_of_norm_le`, `integral_rpow` with `-p > -1`), or
       `image_norm_le_of_norm_deriv_right_le_deriv_boundary` with majorant
       `B(s) = C s^{1-p}/(1-p)`.
    5. Hence `W` is Cauchy along `𝓝[ℍ] t` and has a limit by completeness
       (`cauchy_map_iff_exists_tendsto`; `𝓝[ℍ] t ≠ ⊥` by `nhdsWithin_upperHalfPlane_neBot`).
16. *`ZeroCornerLimitStatement`* (`zeroCornerLimit`) — formalizable now, easy–moderate.
    1. If `W → w` at `τ_n` in `𝓝[ℍ]`, then `bv W x → w` as `x → τ_n⁺` (diagonal argument: for
       each `x` pick `z_x ∈ ℍ` with `|z_x - x| < x - τ_n` and `|W z_x - bv W x| < x - τ_n`).
    2. `Im w = vPlus p n` (`ZeroImWLimitStatement`).
    3. `e^{Re w} = (𝓜/π) sin θ⁺(τ_n) = (𝓜/π) cos(πp/2)` (`BoundaryRelationStatement`,
       `ZeroArgLimitStatement`; `cos(πp/2) > 0`).
    4. At `-σ_n`, use the right-hand limit `π - vMinus p n` and `vMinus p n = vPlus p n` for
       `p < 1` (`simp only [vMinus, vPlus, min_eq_right hp1.le]; ring`).

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| `IsNormalizedPrimitive.eqOn`, `powerIdentity_of_logFormula` | proved | — |
| `upperHalfPlanePrimitive` | formalizable now | moderate |
| `normalizedPrimitiveExists`, `bigO`, `logBranchExists` | formalizable now | moderate |
| `logFormula` | formalizable now (given the ODE) | moderate (branch bookkeeping) |
| `primitiveContinuation`, `boundaryRelation`, `aroundZero` | formalizable now | moderate |
| `positiveInterval`, `negativeInterval` | formalizable now | hard (jump of `Im L` at zeros, induction) |
| `zeroArgLimit`, `zeroImWLimit`, `boundaryCurve` | formalizable now | moderate–hard |
| `zeroLimitExists` | formalizable now (given `LocalExpansionSmallStatement`) | moderate |
| `zeroCornerLimit` | formalizable now | easy–moderate |

Everything is conditional only on the same-group statements listed above, and through them on
`OrthogonalityInput` and `HadamardPartialFractionInput`.

## 6. Source issues

- **(3.16) typo.** `θ⁻(0) = V⁺(0) = π` should be `θ⁻(0) = V⁻(0) = π`.
- **Lemma 3.5, proof.** It is one line; the missing ingredient is
  `Im log φ_p(x + i0) = -nπ` on `(τ_n, τ_{n+1})` (sign changes at simple zeros, branch with
  `log φ(0) = 0`). Combined with the log form of (3.14), i.e. (4.3) shifted, which the paper
  writes only in §4, this gives `V_p + θ_p = -πnp` on `(τ_n, τ_{n+1})`. Then
  `V⁺(τ_n) = -πnp - θ⁺(τ_n)`, and (3.17)–(3.18) follow at once.
- **"By symmetry" (tex 550).** This cannot mean evenness of `φ_p`, which is not available before
  §4 for `p < 1`. It means the same computation on `x < 0`: `arg x = π`, Lemma 3.2 holds at
  negative zeros, so `V_p + θ_p = π(2 + pn)` on `(τ_{-n-1}, τ_{-n})`. The relation
  `V^±(τ_{-n}) = π - V^∓(τ_n)` and the reflection of the curves follow.
- **(3.14) "immediate from (3.12) and our normalization".** The constant of integration vanishes
  because `log G_p - log z → log 𝓜_p`, using `arg G_p, arg z ∈ (0, π)`; this deserves a line.
  Existence of the normalized primitive needs `G_p = 𝓜_p z + O(z²)` inside `ℍ` (Lemma 3.3), so
  that `W_p' - 1/z` is bounded near `0`.
- **Lemma 3.4, continuation.** `G_p` continues across `0` as well (Lemma 3.3); only `W_p` needs
  intervals avoiding `0`.
- **`V_p' = -θ_p'` "by (3.2)".** This uses that `φ_p'/φ_p` is real on `ℝ`; alternatively
  `V_p + θ_p` is locally constant by the log formula.
- **`θ_p`.** "We may assume `0 < θ_p < π`" needs no choice: `Im G_p(x + i0) = π x²|φ_p(x)|^p > 0`.
- **For `p < 1` the zeros are mapped to the corners (gap, tex 563–566).** The text describes `W_p`
  only on the open intervals between zeros. By (3.6), `|W_p'(τ_n + η)| ≍ |η|^{-p}` is integrable
  near `0`, so `W_p` extends continuously to `τ_n` with
  `W_p(τ_n) = log(𝓜_p/π) + log cos(πp/2) + i V⁺(τ_n)`. This is used implicitly for the corners
  of `∂Δ_p` and in §4 (`ZeroLimitExistsStatement`, `ZeroCornerLimitStatement`).
