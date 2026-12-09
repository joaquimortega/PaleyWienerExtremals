# Module `Monotonicity`: strict monotonicity of `p 𝓜_p` (§5.2–5.3, Lemma 5.3, Theorem 1.2)

Lean file: `PWExtremals/Monotonicity.lean` (imports `PWExtremals.MassDerivative`, hence
`CorrectionLimit` and `TailEstimate`, and `PWExtremals.ConformalImage`, for the boundary
statements used by `ArgBoundaryValuesStatement`). It does not need any result of
`ZeroExpansion`; `HasBoundaryCorrespondence` is an interface (`Interfaces`).

## 1. Source

- Theorem 1.2 (`thm:monotonicity`, tex lines 156–168), equation (1.6) (`eq:monotonicity`,
  line 163). The equation numbers in §1 are (1.1) `eq:extremalproblem`, …, (1.6)
  `eq:monotonicity`, (1.7) `eq:positive-integral`, (1.8) `eq:zero-expansion`.
- §5.2 "A Poisson integral", lines 771–820: `F = G_p log φ_p / z²` (773), the `H²` claim
  (774–775), (5.4) (`eq:Poisson`, 776), (5.5) (`e:eq:regularized`, 787–792), Lemma 5.2
  (`e:lem:correction`, 794–814, interface `CorrectionLimit`), (5.6) (`e:eq:bridge`, 816–820).
- §5.3 "A reflection argument on `Δ_p`", lines 822–921: the change of variables (825–830),
  Lemma 5.3 (832–835, (5.7) `eq:keyin`), its proof (836–921, (5.8) `eq:keymap` at 841, `Q` at
  843, `χ_n`, `R_n`, `Ω_n`, `J` at 846–850, the boundary analysis at 917, Hopf at 920).

## 2. Statements

### Theorem 1.2

```lean
def entropyIntegral (p : ℝ) (f : ℂ → ℂ) : ℝ :=
  ∫ x : ℝ, ‖f x‖ ^ p * (1 + p * Real.log ‖f x‖)

def MonotonicityStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    (∀ p : ℝ, 0 < p →
      HasDerivAt (fun q ↦ 1 / (q * extremalValue q))
        (-entropyIntegral p (φ p) / (p ^ 2 * extremalValue p ^ 2)) p ∧
      -entropyIntegral p (φ p) / (p ^ 2 * extremalValue p ^ 2) < 0) ∧
    StrictMonoOn (fun p ↦ p * extremalValue p) (Ioi 0)

def EntropyPositivityStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ →
    Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖) ∧ 0 < logMoment p φ + extremalValue p / p
```

`EntropyPositivityStatement p` is the inequality in (1.6) in the form of the right side of
(5.6): `∫ |φ_p|^p (1 + p log |φ_p|) = p (∫ |φ_p|^p log |φ_p| + 𝓜_p/p)`. After review F (RC10)
it also asserts the integrability of `|φ_p|^p log |φ_p|`, so that the junk value `0` of a
non-integrable `logMoment` cannot make it trivially true (the integrability comes from
`MassDerivativeStatement`).

**Numerical sanity check at `p = 2`** (`φ_2 = sinc πx`, `𝓜_2 = 1`):
`∫ sinc² log |sinc| = γ - 1 = -0.4227843351…`, so `∫ |φ_2|² log |φ_2| + 𝓜_2/2 = γ - ½ =
0.0772156649… > 0`, `∫ |φ_2|²(1 + 2 log |φ_2|) = 2γ - 1 > 0`, and
`d/dp (1/(p𝓜_p))|_{p=2} = -(2γ - 1)/4 < 0`.

### The Poisson integral (§5.2)

```lean
def IsVerticalBoundaryValue (F : ℂ → ℂ) (g : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (g x))

def zeroCount (τ : ℕ → ℝ) (x : ℝ) : ℕ := Nat.card {n : ℕ // 1 ≤ n ∧ τ n ≤ x}

def poissonWeight (R x : ℝ) : ℝ := R ^ 2 / (x ^ 2 + R ^ 2)
```

The predicates `EnvelopeBound p φ` (`sup_x x² |φ(x)|^p < ∞`) and `LogAxisGrowth φ`
(`log |φ(iy)|/y → π`) moved to `Interfaces` at the consolidation, with unchanged bodies:

```lean
def EnvelopeBound (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, x ^ 2 * ‖φ (x : ℂ)‖ ^ p ≤ C

def LogAxisGrowth (φ : ℂ → ℂ) : Prop :=
  Tendsto (fun y : ℝ ↦ Real.log ‖φ ((y : ℂ) * I)‖ / y) atTop (𝓝 Real.pi)
```

```lean
def InHardyTwo (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F upperHalfPlane ∧ ∃ C : ℝ, ∀ y : ℝ, 0 < y →
    Integrable (fun x : ℝ ↦ ‖F (x + y * I)‖ ^ 2) ∧ ∫ x : ℝ, ‖F (x + y * I)‖ ^ 2 ≤ C

def HardyPoissonInput : Prop :=
  ∀ (F : ℂ → ℂ) (f : ℝ → ℂ), InHardyTwo F →
    (∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) →
    ∀ z ∈ upperHalfPlane,
      F z = ((z.im / Real.pi : ℝ) : ℂ) * ∫ t : ℝ, f t / ((‖z - t‖ ^ 2 : ℝ) : ℂ)

def BoundedImaginaryPartInput : Prop :=
  ∀ (G : ℂ → ℂ) (M : ℝ), DifferentiableOn ℂ G upperHalfPlane →
    (∀ z ∈ upperHalfPlane, 0 ≤ (G z).im ∧ (G z).im ≤ M) →
    ∃ C : ℝ, ∀ y ∈ Ioc (0 : ℝ) 1,
      Integrable (fun x : ℝ ↦ ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2)) ∧
        ∫ x : ℝ, ‖G (x + y * I)‖ ^ 2 / (1 + x ^ 2) ≤ C

def correctionF (p : ℝ) (φ L : ℂ → ℂ) (z : ℂ) : ℂ := cauchyG p φ z * L z / z ^ 2
```

The corrected (5.5), for given data, and the `H²` gap:

```lean
def RegularizedIdentity (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R →
    IntegrableOn (fun x : ℝ ↦ (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x)
      (Ioi 0) ∧
    2 * ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x =
      (∫ x : ℝ, ‖φ x‖ ^ p * Real.log ‖φ x‖ * poissonWeight R x) +
        (cauchyG p φ (R * I)).im * Real.log ‖φ (R * I)‖ / R

def RegularizedIdentityStatement (p : ℝ) : Prop :=
  ∀ (φ L : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    ZeroEnumeration φ τ → Tendsto τ atTop atTop → RealSimpleZeros φ → IsLogBranch φ L →
    IsVerticalBoundaryValue (cauchyG p φ) g → Continuous g → EnvelopeBound p φ →
    InHardyTwo (correctionF p φ L) → HardyPoissonInput → RegularizedIdentity p φ τ g

def CorrectionInHardyStatement (p : ℝ) : Prop :=
  ∀ (φ L : ℂ → ℂ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    RealSimpleZeros φ → IsLogBranch φ L → IsVerticalBoundaryValue (cauchyG p φ) g →
    Continuous g → EnvelopeBound p φ → BoundedImaginaryPartInput →
    InHardyTwo (correctionF p φ L)
```

```lean
def BridgeLimit (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  Tendsto (fun R : ℝ ↦
      2 * ∫ x in Ioi (0 : ℝ), (zeroCount τ x : ℝ) * ((g x).re / x ^ 2) * poissonWeight R x)
    atTop (𝓝 (logMoment p φ + extremalValue p / p))
```

**Numerical check of (5.5) at `p = 2`.** Here `G_2(z) = (i/2π)(1 - e^{2πiz})`,
`Re G_2(x + i0) = sin(2πx)/(2π)`, `n_+(x) = ⌊x⌋`, `Im G_2(iR) = (1 - e^{-2πR})/(2π)` and
`φ_2(iR) = sinh(πR)/(πR)`. The table compares the left side of (5.5) with the right side in
the corrected form and in the printed form.

| `R` | left side | `∫ … - R Im F(iR)` (corrected) | `∫ … + R Im F(iR)` (as printed) |
| --- | --- | --- | --- |
| 0.5 | 0.0085459350 | 0.0085459350 | -0.2240672853 |
| 1 | 0.0236988834 | 0.0236988834 | -0.3899178449 |
| 3 | 0.0535207481 | 0.0535207482 | -0.6349080492 |

The limit of the left side is `0.07721566…`, which equals `γ - ½`, the right side of (5.6). The
per-interval contributions `2n ∫_n^{n+1} sin(2πx)/(2πx²) dx` are `0.0329, 0.0134, 0.0072, …`,
all positive. Scripts: `/tmp/claude-1000/s/435926756752/scratchpad/groupF/p2check.py` and
`/tmp/claude-1000/s/435926756752/scratchpad/groupF/p2finiteR.py`.

### The reflection argument (§5.3)

```lean
structure BoundaryArgumentData (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop where
  continuous : Continuous g
  im_eq : ∀ x : ℝ, (g x).im = Real.pi * x ^ 2 * ‖φ (x : ℂ)‖ ^ p
  hasDerivAt_arg : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    HasDerivAt (fun t ↦ arg (g t)) (extremalValue p * (g x).im / ‖g x‖ ^ 2) x
  tendsto_left : ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun t ↦ arg (g t)) (𝓝[>] (τ n)) (𝓝 (Real.pi / 2 * (1 - min 1 p)))
  tendsto_right : ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun t ↦ arg (g t)) (𝓝[<] (τ (n + 1))) (𝓝 (Real.pi / 2 * (1 + min 1 p)))

def KeyInequality (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x x' : ℝ, τ n < x → x < x' → x' < τ (n + 1) →
    arg (g x) + arg (g x') = Real.pi → ‖g x'‖ / x' < ‖g x‖ / x
```

```lean
def HopfLemmaInput : Prop :=
  ∀ (J : ℂ → ℝ) (c w₀ : ℂ) (r : ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd J (Metric.ball c r) →
    ContinuousOn J (Metric.closedBall c r) → (∀ w ∈ Metric.ball c r, 0 < J w) →
    w₀ ∈ Metric.sphere c r →
      ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, κ * t ≤ J (w₀ + (t : ℂ) * (c - w₀))

def ExtendedMinimumPrincipleInput : Prop :=
  ∀ (J : ℂ → ℝ) (Ω : Set ℂ) (E : Finset ℂ), IsOpen Ω → (interior Ωᶜ).Nonempty →
    InnerProductSpace.HarmonicOnNhd J Ω → (∃ C : ℝ, ∀ w ∈ Ω, |J w| ≤ C) →
    (∀ w ∈ frontier Ω, w ∉ E → ∀ ε > 0, ∃ δ > 0, ∀ z ∈ Ω, ‖z - w‖ < δ → -ε ≤ J z) →
    ∀ z ∈ Ω, 0 ≤ J z

def AnalyticContinuationAcross (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℝ, x ≠ 0 → φ x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H (Metric.ball (x : ℂ) r) ∧
    ∀ z ∈ Metric.ball (x : ℂ) r, 0 < z.im → H z = cauchyG p φ z

def ArcBoundaryValues (p : ℝ) (W : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo (τ n) (τ (n + 1)),
    Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (x : ℂ))
      (𝓝 ((Real.log (Real.sin (arg (g x))) : ℂ) +
        ((-(Real.pi * p * n) - arg (g x) : ℝ) : ℂ) * I))

def ArgBoundaryValues (p : ℝ) (W : ℂ → ℂ) : Prop :=
  ∀ w ∈ frontier (imageDomain p), ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
    Tendsto (fun k ↦ shiftedMap p W (z k)) atTop (𝓝 w) →
      (w.im < 0 → Tendsto (fun k ↦ arg (z k)) atTop (𝓝 0)) ∧
      (Real.pi < w.im → Tendsto (fun k ↦ arg (z k)) atTop (𝓝 Real.pi))
```

`HasBoundaryCorrespondence` is defined in `Interfaces` (moved from `ZeroExpansion` after
review F); its supplier for `Ψ_p` is the planned `ShiftedMapBoundaryCorrespondenceStatement`
(`ConformalImage`). After review F (RC2) the hypothesis `ArgBoundaryValues` has a supplier:

```lean
/-- Supplier for the hypothesis `ArgBoundaryValues` of `KeyInequalityStatement`, from the frontier
characterization of `Δ_p` (`FrontierImageDomainStatement`), the boundary arcs
(`BoundaryArcStatement`), the corners for `p < 1` (`ZeroCornerLimitStatement`, in the
coordinates of `ImageDomain` by `ZeroCornerLimitStatement.tendsto_shiftedMap`) and the boundary
correspondence of `Ψ_p`. A frontier point with `Im w < 0` is an arc point or a corner
`arcPoint p n θ` over some `x > 0`, one with `Im w > π` a reflected one over some `x < 0`; the
boundary correspondence forces `z_k → x`. Here `τ` and `σ` coincide with the enumerations of
`BoundaryArcStatement` (a zero enumeration is unique). -/
def ArgBoundaryValuesStatement (p : ℝ) : Prop :=
  ∀ (φ W : ℂ → ℂ) (τ σ : ℕ → ℝ), 0 < p → IsExtremal p φ → IsNormalizedPrimitive p φ W →
    ConformalImage p W → ZeroEnumeration φ τ → ZeroEnumeration (fun z ↦ φ (-z)) σ →
    HasBoundaryCorrespondence (shiftedMap p W) → BoundaryArcStatement p φ W →
    (p < 1 → ZeroCornerLimitStatement p W τ σ) → FrontierImageDomainStatement p →
    ArgBoundaryValues p W
```

`τ`, `σ` are quantified up front because those of `BoundaryArcStatement` are existential; the
proof identifies them (a zero enumeration is unique: it is the increasing enumeration of the
positive zeros).

```lean
def KeyInequalityStatement (p : ℝ) : Prop :=
  ∀ (φ W : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → IsExtremal p φ → UniqueExtremal p →
    ZeroEnumeration φ τ → Tendsto τ atTop atTop → RealSimpleZeros φ →
    IsNormalizedPrimitive p φ W → PowerIdentity p φ W → ConformalImage p W →
    IsVerticalBoundaryValue (cauchyG p φ) g → BoundaryArgumentData p φ τ g →
    AnalyticContinuationAcross p φ → ArcBoundaryValues p W τ g → ArgBoundaryValues p W →
    HasBoundaryCorrespondence (shiftedMap p W) →
    HopfLemmaInput → ExtendedMinimumPrincipleInput → KeyInequality τ g
```

```lean
def IntervalPositivity (τ : ℕ → ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ w : ℝ → ℝ, AntitoneOn w (Ioi 0) → (∀ x : ℝ, 0 < x → 0 < w x) →
    IntegrableOn (fun x ↦ (g x).re / x ^ 2 * w x) (Ioo (τ n) (τ (n + 1))) ∧
    0 < ∫ x in Ioo (τ n) (τ (n + 1)), (g x).re / x ^ 2 * w x

def IntervalPositivityStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → 0 < extremalValue p →
    ZeroEnumeration φ τ → BoundaryArgumentData p φ τ g → KeyInequality τ g →
    IntervalPositivity τ g

def BridgePositivityStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ) (τ : ℕ → ℝ) (g : ℝ → ℂ), 0 < p → ZeroEnumeration φ τ →
    Tendsto τ atTop atTop → RegularizedIdentity p φ τ g → IntervalPositivity τ g →
    BridgeLimit p φ τ g → 0 < logMoment p φ + extremalValue p / p
```

### Proved in the scaffold (namespace `PWExtremals.Monotonicity`)

```lean
theorem tendsto_poissonWeight (x : ℝ) : Tendsto (fun R ↦ poissonWeight R x) atTop (𝓝 1) := by
  ...

theorem poissonWeight_mem {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ poissonWeight R x ∧ poissonWeight R x ≤ 1 := by
  ...

theorem bridgeLimit_of_regularizedIdentity {p : ℝ} (hp : 0 < p) {φ : ℂ → ℂ} {τ : ℕ → ℝ}
    {g : ℝ → ℂ} (hid : RegularizedIdentity p φ τ g) (hcorr : CorrectionLimit p φ)
    (hlog : LogAxisGrowth φ) (hint : Integrable (fun x : ℝ ↦ ‖φ x‖ ^ p * Real.log ‖φ x‖)) :
    BridgeLimit p φ τ g := by
  ...
```

```lean
theorem hasDerivAt_one_div_mul {M : ℝ → ℝ} {D p : ℝ} (hp : 0 < p) (hM : HasDerivAt M D p)
    (hMp : 0 < M p) :
    HasDerivAt (fun q ↦ 1 / (q * M q)) (-(M p + p * D) / (p ^ 2 * M p ^ 2)) p := by
  ...

theorem strictMonoOn_mul {M D : ℝ → ℝ} (hM : ∀ p : ℝ, 0 < p → HasDerivAt M (D p) p)
    (hpos : ∀ p : ℝ, 0 < p → 0 < M p + p * D p) :
    StrictMonoOn (fun p ↦ p * M p) (Ioi 0) := by
  ...

theorem monotonicity_of_massDerivative (hmass : MassDerivativeStatement)
    (hent : ∀ p : ℝ, 0 < p → EntropyPositivityStatement p) : MonotonicityStatement := by
  ...
```

## 3. Dependencies

| Result | Uses |
| --- | --- |
| `monotonicity_of_massDerivative` (proved) | `MassDerivativeStatement` (module `MassDerivative`), `EntropyPositivityStatement`; `𝓜_p > 0` is derived inside from the extremal family (`IsExtremal.extremalValue_pos` in Group A `Competitors`; the former hypothesis `hMpos` was dropped after review F, RC6) |
| `bridgeLimit_of_regularizedIdentity` (proved) | `RegularizedIdentity`, `CorrectionLimit` (interface, Group D), `LogAxisGrowth` (interface; the first conjunct of `ImaginaryAxisLogStatement` in Group D's `CorrectionLimit`), integrability of `|φ|^p log |φ|` |
| `RegularizedIdentityStatement` | `HardyPoissonInput` (external), `InHardyTwo (correctionF p φ L)` (the gap `CorrectionInHardyStatement`), `EnvelopeBound` (interface; supplied by `envelopeBound_of_realAmplitude` of Group E `Amplitudes`, from `RealAmplitudeStatement`), `IsLogBranch` (from `PowerIdentity`, Group B), `RealSimpleZeros` (Group A), `UniqueExtremal` (Group C), boundary values `g` of `G_p` (`CauchyBoundaryContinuityStatement` in Group B's `LocalCauchy`) |
| `CorrectionInHardyStatement` | `EnvelopeBound`, `BoundedImaginaryPartInput` (external); hypothesis list open |
| `KeyInequalityStatement` | `ConformalImage` (Group C); `ArcBoundaryValues` (local form of Group B's `BoundaryCurveStatement` and Group C's `BoundaryArcStatement`); `ArgBoundaryValues` (`ArgBoundaryValuesStatement`, this module, from Group C's `BoundaryArcStatement`, `FrontierImageDomainStatement` and Group B's `ZeroCornerLimitStatement`); `HasBoundaryCorrespondence (shiftedMap p W)` (Group C, `ShiftedMapBoundaryCorrespondenceStatement`, planned; Carathéodory-type, an unsupplied hypothesis so far); `AnalyticContinuationAcross` (Group B's `PrimitiveContinuationStatement` in `G_p` form, `G = 𝓜_p/W'`); `BoundaryArgumentData` and `ArcBoundaryValues` (Group B's `BoundaryRelationStatement`, `ZeroArgLimitStatement`, `PositiveIntervalStatement` and Group C's `BoundaryArcStatement`, through `tendsto_vertical_of_tendsto_nhdsWithin` of `Basic`); `Tendsto τ atTop atTop` (`ZeroEnumeration.tendsto_atTop`, `SimpleZeros`); `HopfLemmaInput`, `ExtendedMinimumPrincipleInput` (external) |
| `ArgBoundaryValuesStatement` | `FrontierImageDomainStatement` (Group C `ImageDomain`), `BoundaryArcStatement`, `ZeroCornerLimitStatement.tendsto_shiftedMap` (Group C `ConformalImage`), `ZeroCornerLimitStatement` (Group B `PowerIdentity`), `HasBoundaryCorrespondence`, `tendsto_vertical_of_tendsto_nhdsWithin` (`Basic`), uniqueness of zero enumerations |
| `IntervalPositivityStatement` | `BoundaryArgumentData`, `KeyInequality` |
| `BridgePositivityStatement` | `RegularizedIdentity`, `IntervalPositivity`, `BridgeLimit`, `τ_n → ∞` (Lemma 2.3) |
| `EntropyPositivityStatement p` | chain: `RegularizedIdentityStatement` → `bridgeLimit_of_regularizedIdentity` → (`KeyInequalityStatement` → `IntervalPositivityStatement`) → `BridgePositivityStatement` |

The source invokes Theorem 1.4 (line 774) only for `|Im G_p(x + i0)| = π x² |φ_p(x)|^p ≤ C`,
i.e. `EnvelopeBound`. That bound follows from the amplitude formula of §7.1,
`φ_p(x) = α_p x^{-2/p} ϱ_p'(x)^{-1/p} sin(π ϱ_p(x))` with `ϱ_p' > 1/2` for large `x`
(`envelopeBound_of_realAmplitude` in `Amplitudes`, proved from `RealAmplitudeStatement`), and
is a hypothesis here. There is no circularity: §6–7 use Lemma 5.2 only.

Glue between the vertical boundary values used here and the limits `Tendsto F (𝓝[ℍ] x)` of
groups B and C (review F, RC13): `tendsto_vertical_of_tendsto_nhdsWithin` (`Basic`) turns the
latter into the former, so `BoundaryArgumentData` and `ArcBoundaryValues` follow from
`BoundaryRelationStatement`, `ZeroArgLimitStatement`, `PositiveIntervalStatement` and
`BoundaryArcStatement`. `AnalyticContinuationAcross` follows from
`PrimitiveContinuationStatement` (`PowerIdentity`): `G_p = 𝓜_p/W_p'`, and the continuation of
`W_p` has nonzero derivative near a real non-zero `x` because `Im G_p(x + i0) > 0`.

## 4. Detailed proof

### 4.1 Theorem 1.2 from the positivity (proved: `monotonicity_of_massDerivative`)

1. `∫ |φ_p|^p (1 + p log |φ_p|) = 𝓜_p + p 𝓜_p'`: `integral_add`, `integral_const_mul`,
   `IsExtremal.lpMass_eq` (`Competitors`), using the integrability from `MassDerivativeStatement`.
2. `d/dp (1/(p𝓜_p)) = -(𝓜_p + p𝓜_p')/(p² 𝓜_p²)`: `HasDerivAt.mul`, `HasDerivAt.inv`, which
   needs `𝓜_p > 0`.
3. `0 < 𝓜_p + p𝓜_p' = p(𝓜_p' + 𝓜_p/p)` by `EntropyPositivityStatement`, so the derivative
   is negative and `p𝓜_p` has positive derivative. `strictMonoOn_of_deriv_pos` on the convex
   set `(0, ∞)` gives `StrictMonoOn`.

### 4.2 The corrected (5.5) (`RegularizedIdentityStatement`)

For `x > 0` not a zero, let `L(x + i0) = log |φ_p(x)| - iπ n_+(x)`: passing a simple zero
`τ > 0` through `ℍ` turns `arg (z - τ)` from `π` to `0`. Since `Im G_p(x + i0) = πx² |φ_p|^p`,

`Im F(x + i0) = π |φ_p(x)|^p log |φ_p(x)| - π n_+(x) Re G_p(x + i0)/x²` for `x > 0`.

`φ_p` is even and real (`UniqueExtremal`), so `G_p(-x̄) = -conj G_p(x)`,
`L(-x + i0) = conj L(x + i0)`, and `Im F(· + i0)` is even (the source says `F(x + i0)` is
even; in fact `Re F(· + i0)` is odd). Take imaginary parts in (5.4) at `z = iR` and multiply by
`R`:
`R Im F(iR) = π⁻¹ ∫ Im F(t + i0) R²/(t² + R²) dt
           = ∫ |φ|^p log |φ| R²/(t² + R²) dt - 2 ∫_0^∞ n_+ (Re G_p/t²) R²/(t² + R²) dt`.
This is (5.5) with `-R Im F(iR)`. Finally `F(iR) = -G_p(iR) L(iR)/R²`, with `L(iR)` real and
`L(iR) = log φ_p(iR) > 0`, so `-R Im F(iR) = Im G_p(iR) log φ_p(iR)/R`.

Given `F ∈ H²` (hypothesis `InHardyTwo (correctionF p φ L)`), `HardyPoissonInput` gives
(5.4). The boundary function is in `L²` by Fatou (`MeasureTheory.lintegral_liminf_le`), which
makes all integrals above absolutely convergent. The boundary values of `L` follow from
`IsLogBranch`, `RealSimpleZeros` and `ZeroEnumeration`: `Im L(x + i0) ∈ πℤ` is locally
constant between zeros and jumps by `-π` at each positive zero. *Formalizable now, given the
hypotheses*; hard (about 600 lines).

**The `H²` claim (`CorrectionInHardyStatement`).** The source's justification is a gap:
"`|Im G_p(x+i0)| ≤ C` ⟹ `G_p` BMO ⟹ `F ∈ H²`". A possible route:

1. `0 < Im G_p(z) ≤ π sup x² |φ_p|^p` on `ℍ`. Indeed `Im G_p` is the Poisson integral of
   `π t² |φ_p(t)|^p`, directly from the definition of `cauchyG`, and `EnvelopeBound` bounds it.
2. `BoundedImaginaryPartInput` then bounds `G_p(· + iy)` in `L²(dx/(1 + x²))` uniformly for
   `0 < y ≤ 1`. For `y ≥ 1`, `|G_p(z)| ≲ log(2 + |z|)`.
3. `|F|² ≤ |G_p|² |L|²/|z|⁴`. Away from the zeros `|L(z)| ≲ 1 + |z|`, which gives uniform
   `L²` bounds. Near the zeros `L` has log singularities. Since `G_p(τ_n + i0) = 0`, the product
   `G_p L` stays bounded there, but **uniformity in `n` is not provided** by the listed
   hypotheses (it needs a lower bound on `|φ_p|` away from the zeros, or local Hölder bounds
   for `G_p` uniform in `n`).

So the hypothesis list of `CorrectionInHardyStatement` is open.

### 4.3 (5.6) (proved: `bridgeLimit_of_regularizedIdentity`)

Dominated convergence (`tendsto_integral_filter_of_dominated_convergence`, majorant
`|φ|^p |log |φ||`, since `0 ≤ R²/(x² + R²) ≤ 1` and `→ 1`) gives
`∫ |φ|^p log |φ| R²/(x² + R²) → ∫ |φ|^p log |φ|`. `CorrectionLimit` and `LogAxisGrowth` give
`Im G_p(iR) log φ_p(iR)/R → (𝓜_p/(pπ)) π = 𝓜_p/p`.

### 4.4 Lemma 5.3 (`KeyInequalityStatement`)

Notation: `Ψ = Ψ_p`, `χ_n = -π/2 - πpn`, `R_n(u + iv) = u + i(2χ_n - v)`,
`Ω_n = Δ_p ∩ R_n Δ_p ∩ {v < χ_n}`.

1. *Reduction.* `(log Ψ⁻¹)'(w) = G_p(z)/(𝓜_p z)` with `z = Ψ⁻¹(w)`, from `Ψ' = 𝓜_p/G_p` (the
   source writes `L⁻¹` for `Ψ_p⁻¹` at line 838). By (3.18) `eq:boundary2` and Lemma 3.5
   (hypothesis `ArcBoundaryValues`), `Ψ` maps
   `(τ_n, τ_{n+1})` onto the open arc
   `{u = log sin θ, v = -πpn - θ : π/2 - ω < θ < π/2 + ω}` of `∂S_n^+`, with
   `ω = (π/2) min(1, p)`. The points `θ = π/2 ∓ ξ` go to `u + i(χ_n ± ξ)` with the same
   `u = log cos ξ`. So (5.7) is (5.8): `|(log Ψ⁻¹)'(w_+)| > |(log Ψ⁻¹)'(w_-)|`, where
   `w_± = u + i(χ_n ± ξ)`.
2. *The harmonic function.* `Q = π⁻¹ arg Ψ⁻¹ = π⁻¹ Im log Ψ⁻¹` (the source's `π⁻¹ Im Ψ⁻¹`,
   line 843, is unbounded). It satisfies `0 < Q < 1` on `Δ_p`, `Q → 0` at finite boundary
   points with `v < 0` (images of `x > 0`) and `Q → 1` at those with `v > π` (images of
   `x < 0`). These limits are the hypothesis `ArgBoundaryValues` (`ArgBoundaryValuesStatement`).
   On the open arcs, `log Ψ⁻¹` extends holomorphically across the boundary, by
   `AnalyticContinuationAcross`, `HasBoundaryCorrespondence`, `Ψ' = 𝓜_p/g ≠ 0` (`Im g > 0`),
   and the inverse function
   theorem `HasStrictDerivAt.to_localInverse`. There `|(log Ψ⁻¹)'| = π |∇Q| = π ∂_ν Q`
   (Cauchy–Riemann; `Q = 0` on the arc). *Formalizable given the interfaces.*
3. *Boundary values of `J = Q ∘ R_n - Q` on `∂Ω_n`.*
   - On `v = χ_n`: `J = 0`.
   - On `∂Δ_p ∩ {v < χ_n}` (lower pockets): `Q = 0`, so `J ≥ 0` (the source writes `G(w) = 0`).
   - On `∂(R_n Δ_p) ∩ {v < χ_n}`: `R_n w ∈ ∂Δ_p` with `v > χ_n`. Either `R_n w ∈ ∂S_m^+` with
     `m < n`, whose reflection `S_{2n-m}^+` is again a pocket, so `w ∈ ∂Δ_p` and `J = 0`; or
     `R_n w ∈ ∂S_m^-`, where `Q(R_n w) = 1`, so `J = 1 - Q(w) ≥ 0` (the source writes
     `G(R_n(w)) = 1` and `2ξ_n` for `2χ_n`).

   `J` is bounded and harmonic (`Q ∘ R_n` is the imaginary part of an antiholomorphic
   function). `ExtendedMinimumPrincipleInput` applies, with the corners and tips as the
   exceptional set: `J ≥ 0` on `Ω_n`.
4. `J` is locally the imaginary part of a holomorphic function, so on each connected component
   of `Ω_n` either `J ≡ 0` or `J > 0` (open mapping theorem,
   `AnalyticOnNhd.is_constant_or_isOpen`, with `J ≥ 0`). What is needed is `J ≢ 0` on the
   component `Ω_n'` of `Ω_n` whose closure contains the lower half of the arc `∂S_n^+` (the
   points `w_-`), not merely somewhere in `Ω_n` (review F, RC15). On `Ω_n'`, `J` tends to
   `1 - Q(w) > 0` along the parts of `∂(R_n Δ_p)` that are reflections of `∂S_m^-` and meet
   `∂Ω_n'`; alternatively, prove that `Ω_n` is connected (not checked). Then `J > 0` on
   `Ω_n'`.
5. *Hopf.* At `w_-` on the lower half of the arc `∂S_n^+`, the arc is analytic, so a disc
   `B ⊂ Ω_n'` is tangent at `w_-`. `J` is continuous on `B̄` and `J(w_-) = 0`, so
   `HopfLemmaInput` gives `J(w_- + tν) ≥ κt` with `ν` the inward normal; hence
   `∂_ν J(w_-) > 0`. `R_n` maps `ν` at `w_-` to the inward normal at `w_+ = R_n w_-`, so
   `∂_ν Q(w_+) > ∂_ν Q(w_-)`, which is (5.8). The source's sentence (line 920) states this the
   wrong way round ("the directional derivative of `Q(w)` is strictly larger than that of
   `Q(R_n(w))`"); (5.8) itself is stated correctly.

### 4.5 Positivity of each interval (`IntervalPositivityStatement`), formalizable now

On `I_n = (τ_n, τ_{n+1})`: `Im g > 0`, because `x > 0` and `φ(x) ≠ 0` by `ZeroEnumeration.surj`.
So `θ = arg g` is `C¹` with `θ' = 𝓜_p Im g/|g|² > 0`, and it is a bijection onto
`(π/2 - ω, π/2 + ω)` (endpoint limits, IVT). Since `Re g = Im g cot θ`:

`∫_{I_n} Re g(x)/x² w(x) dx = 𝓜_p⁻¹ ∫_{π/2-ω}^{π/2+ω} cot θ |g(x(θ))|²/x(θ)² w(x(θ)) dθ`

`= 𝓜_p⁻¹ ∫_0^ω tan ξ [ |g(x_-)|² w(x_-)/x_-² - |g(x_+)|² w(x_+)/x_+² ] dξ`, with
`x_∓ = x(π/2 ∓ ξ)` and `x_- < x_+`.

`KeyInequality` (with `x = x_-`, `x' = x_+`, `arg g(x_-) + arg g(x_+) = π`) and
`0 < w(x_+) ≤ w(x_-)` make the bracket positive for every `ξ ∈ (0, ω)`, so the integral is
positive. The source also has a typo here: `Re G_p/x² = π cot θ |φ_p|^p` (line 825 drops the
factor `π`; not used afterwards). Mathlib: `MeasureTheory.integral_image_eq_integral_abs_deriv_smul`
(change of variables on intervals for injective differentiable maps),
`intervalIntegral.integral_comp_neg`. *Medium to hard*: improper endpoints, and for `p ≥ 1`
`cot θ` is unbounded at the ends.

### 4.6 The limit is positive (`BridgePositivityStatement`), formalizable now

1. For `R > 0`, split `(0, ∞)` into `(0, τ_1)`, the intervals `I_n` and the null set `{τ_n}`.
   This uses `τ_n → ∞`. On `(0, τ_1)`, `n_+ = 0`; on `I_n`, `n_+ = n` (strict monotonicity).
   `MeasureTheory.integral_iUnion` (with the integrability from `RegularizedIdentity`) gives
   `LHS(R) = 2 ∑_{n ≥ 1} n ∫_{I_n} Re g/x² · R²/(x² + R²)`.
2. Each term is `> 0` by `IntervalPositivity` with `w = R²/(x² + R²)`, which is antitone and
   positive on `(0, ∞)`. So `LHS(R) ≥ 2 ∫_{I_1} Re g/x² · R²/(x² + R²)` (`le_hasSum`).
3. As `R → ∞`, the right side tends to `2 ∫_{I_1} Re g/x²` by dominated convergence on `I_1`,
   and that limit is `> 0` by `IntervalPositivity` with `w = 1`. With `BridgeLimit`:
   `∫ |φ|^p log |φ| + 𝓜_p/p = lim LHS(R) ≥ 2 ∫_{I_1} Re g/x² > 0`.

   This strictness step is not in the source. Without it one only gets `≥ 0`.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| `monotonicity_of_massDerivative`, `hasDerivAt_one_div_mul`, `strictMonoOn_mul` | proved | done |
| `bridgeLimit_of_regularizedIdentity`, `tendsto_poissonWeight`, `poissonWeight_mem` | proved | done |
| `BridgePositivityStatement` | to prove (§4.6) | medium, about 250 lines |
| `IntervalPositivityStatement` | to prove (§4.5) | hard, about 400 lines |
| `RegularizedIdentityStatement` | conditional on `HardyPoissonInput` and `F ∈ H²` (§4.2) | hard, about 600 lines |
| `CorrectionInHardyStatement` | gap of the source; hypothesis list open (§4.2) | research-level for a complete proof |
| `KeyInequalityStatement` | conditional on Hopf, the extended minimum principle and the boundary hypotheses (§4.4); hypothesis list believed complete but not checked in detail | very hard, about 800 lines; the geometry of `Ω_n` is the bulk |
| `ArgBoundaryValuesStatement` | to prove (§3): case split of `FrontierImageDomainStatement`, arcs and corners, then boundary correspondence | medium |
| `EntropyPositivityStatement p` | conditional assembly of the chain, given per-`φ` data `τ, g, L, W` from Groups A–C | easy once the above exist |
| `MonotonicityStatement` | `monotonicity_of_massDerivative` | done, conditional |

## 6. Source issues

1. **(5.5) is misprinted** (lines 790–791; error). `|φ_p(x)|² → |φ_p(x)|^p` and
   `+ R Im F(iR) → - R Im F(iR)`. With the printed sign the limit would be
   `∫ |φ|^p log |φ| - 𝓜_p/p`, inconsistent with (5.6). The corrected identity holds
   numerically at `p = 2` to `10⁻¹¹` (table above); (5.6) is correct as printed.
2. **Sign of the remaining claim** (line 823; error). "It remains to show that the limit on the
   left-hand side of (5.6) is negative" should read "positive": (1.6) needs
   `∫ |φ_p|^p log |φ_p| + 𝓜_p/p > 0`. The subsequent argument, (5.7) with the decreasing
   weight, does prove positivity.
3. **Strictness of the limit** (lines 831, 823; gap). For each `R`, every interval
   contributes positively, but the limit `R → ∞` only gives `≥ 0`. Add: the `n = 1`
   contribution has the positive limit `∫_{τ_1}^{τ_2} Re G_p(x + i0)/x² dx`, by (5.7) with
   weight `1`.
4. **"By Theorem 1.4, `|Im G_p(x+i0)| ≤ C`"** (line 774; clarification). What is used is
   `sup x² |φ_p(x)|^p < ∞`, which follows from the amplitude formula of §7.1, not from the
   zero expansion. Cite §7.1, or the zero asymptotics plus a product estimate.
5. **The `H²` claim** (lines 774–775; gap). "`G_p` is BMO and `|log φ_p(z)| ≤ C|z|` away from the
   zeros, so `F ∈ H²`" does not control the log singularities near the real axis uniformly.
   Proposed: prove (5.4) for `F(· + iε)`, which is `O(log|z|/|z|)` in `ℍ`, and let `ε → 0`
   using `0 < Im G_p ≤ π sup x² |φ_p|^p` and the M. Riesz theorem (§4.2 above); uniformity near the zeros still needs an argument.
6. **"`F(x+i0)` is an even function"** (line 786; typo). `Im F(· + i0)` is even and
   `Re F(· + i0)` is odd.
7. **Wrong reference** (line 815; typo). "the integral on the right-hand side of
   `\eqref{e:lem:correction}`" should be `\eqref{e:eq:regularized}`.
8. **Missing factor `π`** (line 825; typo). `Re G_p(x + i0)/x² = π cot θ(x) |φ_p(x)|^p`.
9. **`Q` misdefined** (line 843; error). `Q(w) = π⁻¹ Im Ψ_p⁻¹(w)` is unbounded; it must be
   `π⁻¹ Im log Ψ_p⁻¹(w) = π⁻¹ arg Ψ_p⁻¹(w)`, which is what (5.8) differentiates.
10. **Typos in the proof of Lemma 5.3** (lines 838, 846, 847, 917, 920). `L⁻¹ → Ψ_p⁻¹`;
    "symmetrize `G`" → "symmetrize `Q`"; "the line `v = iχ_n`" → "`v = χ_n`";
    "`G(w) = 0`" → "`Q(w) = 0`"; "`v ≥ 2ξ_n`" / "`v < 2ξ_n`" → `χ_n`-based conditions;
    "`G(R_n(w)) = 1`" → "`Q(R_n(w)) = 1`"; "`J(λ(z))`" → "`J(Λ(z))`".
11. **Direction in the Hopf sentence** (line 920; error). `∂_ν J > 0` means that the normal
    derivative of `Q ∘ R_n` exceeds that of `Q`, i.e. the derivative of `Q` at the reflected
    point `u + iv_+` is the larger one. The text says the opposite; (5.8) is right.
12. **Maximum principle on an unbounded domain** (line 917; clarification). `J ≥ 0` on `∂Ω_n`
    gives `J ≥ 0` in `Ω_n` only through a maximum principle for bounded harmonic functions,
    since `Ω_n` is unbounded and has corners and tips. Cite the extended maximum principle
    [Ransford, Thm 3.6.9], or use the conformal map to the disc as the source sketches.
13. **Hidden boundary regularity** (lines 836–841; clarification). The equivalence of (5.7)
    and (5.8) and the Hopf step use the continuity of `Ψ_p⁻¹` up to the arcs and its
    analyticity across them. These follow from Lemma 3.4 and the boundary correspondence of
    Theorem 3.6 and should be stated.
