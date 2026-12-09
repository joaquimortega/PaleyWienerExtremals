# Module `PeriodicMap` (Group D)

Lean file: `PWExtremals/PeriodicMap.lean` (imports `PWExtremals.Interfaces`,
`PWExtremals.BoundarySurjectivity` and `PWExtremals.ImageDomain`).

## 1. Source

Section 6.1, "The periodic comparison map `Υ_p`", tex lines 925–978 of
`fixed/PW_extremals_unifiedv2_original.tex`. Numbers below are those of the compiled paper:
equations (6.1) `eq:diffeqper`, (6.2) `p:eq:periodic`, (6.3) `eq:peridentity`,
(6.4) `eq:perinter`. (The task description numbers them one higher.)

- Definition of `H_p` (tex 927–930) and its two displayed forms.
- **Lemma 6.1** (`lem:diffper`, tex 932–947): the differential equation (6.1)
  `H_p'/H_p = pπ cot(πz) - p ℓ_p / H_p`, `ℓ_p = π² ∫₀¹ sin^p(πt) dt`.
- (6.2) (tex 949–951): `Υ_p = log π + p log sin(πz) - log H_p`.
- **Lemma 6.2** (`lem:mapper`, tex 953–973): univalence of `Υ_p`, identity (6.3)
  `sin^p(πz) = (H_p/π) e^{Υ_p}`, continuation across intervals free of integers and the boundary
  formulas (6.4) `e^{𝒰} = sin ϑ`, `𝒱' = -ϑ' < 0`.
- Tex 974–978: the image of `(n, n+1)`, the domain `Σ_p = ℂ \ ⋃_{n∈ℤ} S_n^+` and
  `Υ_p(ℍ) = Σ_p` (interface `PeriodicImage`).

Facts about `Υ_p` used later and proved here as well: `Im Υ_p(iy) = (p-1)π/2` (eq. (8.1),
tex 1305), `Im Υ_p(1/2 + iy) = -π/2` (tex 1316), and the expansion of `Υ_p` at `i∞` used in
the proof of Lemma 6.4 (tex 1004–1006).

Objects from `Objects.lean`: `periodicH p z = z ∫ |sin πx|^p / (x(x - z)) dx` (the absolutely
convergent form), `ellP p`, `IsPeriodicPrimitive p Υ` (derivative `p ℓ_p / H_p` on `ℍ` and
`Υ(1/2 + i) = log π + p log cosh π - log H_p(1/2 + i)`), `pocketPlus`, `periodicDomain`.

## 2. Statements

### 2.1 Definitions

`logSinPi` is an explicit holomorphic branch of `log sin(πz)` on `ℍ`. It is real on the line
`Re z = 1/2`, where it equals `log cosh(πy)`, so it matches the normalization in
`IsPeriodicPrimitive`. The explicit candidate for `Υ_p` is `periodicUpsilon`.
`upsilonConst p = κ_p` is the constant term of the expansion at `i∞`.

```lean
/-- The branch of `log sin (π z)` on the upper half-plane:
`logSinPi z = iπ/2 - log 2 - iπ z + log (1 - e^{2π i z})`. On `ℍ` the number
`1 - e^{2π i z}` has positive real part, so the principal logarithm is holomorphic there,
`exp (logSinPi z) = sin (π z)` and `logSinPi (1/2 + iy) = log cosh (π y)`. -/
def logSinPi (z : ℂ) : ℂ :=
  I * Real.pi / 2 - Real.log 2 - I * Real.pi * z +
    Complex.log (1 - Complex.exp (2 * Real.pi * I * z))

/-- The explicit periodic comparison map `Υ_p(z) = log π + p log sin(π z) - log H_p(z)` of
(6.2), with the branch `logSinPi` and the principal logarithm of `H_p(z) ∈ ℍ`. -/
def periodicUpsilon (p : ℝ) (z : ℂ) : ℂ :=
  Real.log Real.pi + p * logSinPi z - Complex.log (periodicH p z)

/-- The real constant `κ_p = log (π² / (2^p ℓ_p))` in the asymptotic expansion of `Υ_p`
at `i∞` (absent from the paper's version of the expansion in Lemma 6.4). -/
def upsilonConst (p : ℝ) : ℝ := Real.log (Real.pi ^ 2 / (2 ^ p * ellP p))
```

### 2.2 The function `H_p` (Lemma 6.1)

`ℓ_p > 0` (proved):

```lean
/-- `ℓ_p > 0` for `p > 0`. -/
theorem ellP_pos {p : ℝ} (hp : 0 < p) : 0 < ellP p := by
  unfold ellP
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ zero_lt_one
  · refine ContinuousOn.intervalIntegrable ?_
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr hp.le)
  · intro t ht
    have : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
        (by nlinarith [Real.pi_pos, ht.2])
    positivity
```

Periodization, `H_p(z) = π ∫₀¹ sin^p(πt) cot(π(t - z)) dt`:

```lean
/-- Periodization of `H_p` (first display of the proof of Lemma 6.1):
`H_p(z) = π ∫₀¹ sin^p(π t) cot(π(t - z)) dt` for `z ∈ ℍ`. -/
def PeriodizationStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane,
    periodicH p z = Real.pi * ∫ t in (0 : ℝ)..1,
      ((Real.sin (Real.pi * t) ^ p : ℝ) : ℂ) * Complex.cot (Real.pi * (t - z))
```

`H_p` is holomorphic on `ℍ` and `Im H_p > 0` there:

```lean
/-- `H_p` is holomorphic on the upper half-plane. -/
def PeriodicHDifferentiableStatement (p : ℝ) : Prop :=
  0 < p → DifferentiableOn ℂ (periodicH p) upperHalfPlane

/-- `H_p` maps the upper half-plane into itself:
`Im H_p(x + iy) = ∫ |sin π t|^p y / ((t - x)² + y²) dt > 0`. -/
def PeriodicHImPosStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane, 0 < (periodicH p z).im
```

Periodicity, and the reflection `H_p(-z̄) = -conj(H_p(z))`. Together these give
`H_p(iy), H_p(1/2 + iy) ∈ iℝ_{>0}`.

```lean
/-- `H_p` is `1`-periodic on the upper half-plane. -/
def PeriodicHPeriodicStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane, periodicH p (z + 1) = periodicH p z

/-- The reflection symmetry `H_p(-conj z) = -conj H_p(z)` (from the evenness of
`|sin π x|^p`). Together with periodicity it gives `H_p(iy), H_p(1/2 + iy) ∈ iℝ`. -/
def PeriodicHReflectStatement (p : ℝ) : Prop :=
  ∀ z : ℂ, periodicH p (-(starRingEnd ℂ z)) = -(starRingEnd ℂ (periodicH p z))
```

Lemma 6.1 in multiplied form, `H_p' = pπ cot(πz) H_p - p ℓ_p`:

```lean
/-- Lemma 6.1, equation (6.1), in multiplied form:
`H_p'(z) = p π cot(π z) H_p(z) - p ℓ_p` for `z ∈ ℍ`. -/
def PeriodicODEStatement (p : ℝ) : Prop :=
  0 < p → ∀ z ∈ upperHalfPlane,
    HasDerivAt (periodicH p)
      (p * Real.pi * Complex.cot (Real.pi * z) * periodicH p z - p * ellP p) z
```

Expansion at `i∞`, `H_p(z) = iℓ_p/π + O(e^{-2π Im z})`:

```lean
/-- The uniform expansion `H_p(z) = i ℓ_p / π + O(e^{-2π Im z})` for `Im z ≥ 1`
(from `cot(π(t - z)) = i + O(e^{-2π Im z})`). -/
def PeriodicHAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    ‖periodicH p z - I * (ellP p / Real.pi : ℝ)‖ ≤ C * Real.exp (-2 * Real.pi * z.im)
```

### 2.3 The branch `logSinPi`

```lean
/-- `logSinPi` is a holomorphic branch of `log sin (π z)` on `ℍ` with derivative
`π cot (π z)`. -/
def LogSinPiStatement : Prop :=
  ∀ z ∈ upperHalfPlane,
    Complex.exp (logSinPi z) = Complex.sin (Real.pi * z) ∧
      HasDerivAt logSinPi (Real.pi * Complex.cot (Real.pi * z)) z

/-- `logSinPi` shifts by `-iπ` under `z ↦ z + 1`. -/
theorem logSinPi_add_one (z : ℂ) : logSinPi (z + 1) = logSinPi z - Real.pi * I := by
  have h : Complex.exp (2 * Real.pi * I * (z + 1)) = Complex.exp (2 * Real.pi * I * z) := by
    rw [show 2 * Real.pi * I * (z + 1) = 2 * Real.pi * I * z + 2 * Real.pi * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [logSinPi, h]
  ring
```

### 2.4 The map `Υ_p` (Lemma 6.2 and consequences)

Uniqueness of the normalized primitive (proved):

```lean
/-- Two normalized primitives in the sense of `IsPeriodicPrimitive` agree on `ℍ`
(uniqueness of `Υ_p`). -/
theorem IsPeriodicPrimitive.eqOn {p : ℝ} {Υ₁ Υ₂ : ℂ → ℂ} (h₁ : IsPeriodicPrimitive p Υ₁)
    (h₂ : IsPeriodicPrimitive p Υ₂) : EqOn Υ₁ Υ₂ upperHalfPlane := by
  have hmem : (1 / 2 + I : ℂ) ∈ upperHalfPlane := by
    change 0 < (1 / 2 + I : ℂ).im
    simp
  refine isOpen_upperHalfPlane.eqOn_of_deriv_eq isPreconnected_upperHalfPlane
    (fun z hz ↦ (h₁.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (h₂.hasDerivAt z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) hmem ?_
  · rw [(h₁.hasDerivAt z hz).deriv, (h₂.hasDerivAt z hz).deriv]
  · rw [h₁.normalization, h₂.normalization]
```

Existence (the explicit map is a normalized primitive), the exact form (6.2) and
identity (6.3):

```lean
/-- Existence of `Υ_p`: the explicit `periodicUpsilon p` is a normalized primitive of
`p ℓ_p / H_p` (consequence of the ODE (6.1)). -/
def UpsilonExistsStatement (p : ℝ) : Prop :=
  0 < p → IsPeriodicPrimitive p (periodicUpsilon p)

/-- Every normalized primitive equals the explicit map: `Υ = log π + p · logSinPi - log H_p`
on `ℍ` (the exact form (6.2), with the branch `logSinPi`). Immediate from
`UpsilonExistsStatement` and `IsPeriodicPrimitive.eqOn`. -/
def UpsilonEqOnStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → EqOn Υ (periodicUpsilon p) upperHalfPlane

/-- Identity (6.3): `sin^p(π z) = (H_p(z)/π) e^{Υ_p(z)}` on `ℍ`, where
`sin^p(π z) = exp (p · logSinPi z)`. -/
def PeriodicPowerIdentityStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ z ∈ upperHalfPlane,
    Complex.exp (p * logSinPi z) = periodicH p z / Real.pi * Complex.exp (Υ z)
```

Univalence:

```lean
/-- Univalence part of Lemma 6.2: `Υ_p` is injective on `ℍ` (because `Im Υ_p' < 0`). -/
def UpsilonInjOnStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → InjOn Υ upperHalfPlane
```

Quasi-periodicity, the two vertical lines, monotonicity and the expansion at `i∞`. The last one
is `Υ_p(x+iy) = κ_p + pπy + i(π/2)(p(1-2x) - 1) + O(e^{-2πy})`, uniformly in `x`.

```lean
/-- Quasi-periodicity `Υ_p(z + 1) = Υ_p(z) - i p π` on `ℍ`. -/
def UpsilonQuasiPeriodicStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ z ∈ upperHalfPlane,
    Υ (z + 1) = Υ z - p * Real.pi * I

/-- `Im Υ_p(1/2 + iy) = -π/2` for `y > 0` (used in §8). -/
def UpsilonImHalfLineStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ y : ℝ, 0 < y →
    (Υ (1 / 2 + y * I)).im = -(Real.pi / 2)

/-- Equation (8.1): `Im Υ_p(iy) = (p - 1) π / 2` for `y > 0`. -/
def UpsilonImAxisStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ y : ℝ, 0 < y →
    (Υ (y * I)).im = (p - 1) * Real.pi / 2

/-- `Im Υ_p` is strictly decreasing along every horizontal line in `ℍ` and `Re Υ_p` is
strictly increasing along every vertical half-line in `ℍ` (since `Im (p ℓ_p / H_p) < 0`). -/
def UpsilonMonotoneStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ →
    (∀ y : ℝ, 0 < y → StrictAnti fun x : ℝ ↦ (Υ (x + y * I)).im) ∧
      ∀ x : ℝ, StrictMonoOn (fun y : ℝ ↦ (Υ (x + y * I)).re) (Ioi 0)

/-- The asymptotic expansion of `Υ_p` at `i∞`, uniform in `Re z`:
`Υ_p(z) = κ_p + i (p - 1) π / 2 - i p π z + O(e^{-2π Im z})` for `Im z ≥ Y`, i.e.
`Υ_p(x + iy) = κ_p + p π y + i (π/2)(p (1 - 2x) - 1) + O(e^{-2π y})`. -/
def UpsilonAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ z.im →
    ‖Υ z - (upsilonConst p + (p - 1) * Real.pi / 2 * I - p * Real.pi * I * z)‖ ≤
      C * Real.exp (-2 * Real.pi * z.im)
```

### 2.5 Boundary values and the image `Υ_p(ℍ) = Σ_p`

These are (6.4), the image of `(n, n+1)` (tex 974–976) and the last assertion of §6.1.

```lean
/-- Lemma 6.2, (6.4), and the image of `(n, n + 1)` (tex lines 974–976): `Υ_p` extends
continuously from `ℍ` to each point `x ∈ (n, n + 1)`, with boundary value `w x` satisfying
`Re w = log sin θ`, `Im w = -p n π - θ`, where `θ = θ(x) = arg H_p(x + i0)` increases strictly
from `π/2 (1 - min(1,p))` to `π/2 (1 + min(1,p))` on `(n, n + 1)`. -/
def PeriodicBoundaryArcStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ n : ℤ, ∃ θ : ℝ → ℝ,
    StrictMonoOn θ (Ioo (n : ℝ) (n + 1)) ∧
    Tendsto θ (𝓝[>] (n : ℝ)) (𝓝 (Real.pi / 2 * (1 - min 1 p))) ∧
    Tendsto θ (𝓝[<] ((n : ℝ) + 1)) (𝓝 (Real.pi / 2 * (1 + min 1 p))) ∧
    ∀ x ∈ Ioo (n : ℝ) (n + 1),
      Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ))
        (𝓝 ((Real.log (Real.sin (θ x)) : ℂ) + (-(p * n * Real.pi) - θ x : ℝ) * I))

/-- The boundary values of `Υ_p` at non-integer real points lie on the frontier of `Σ_p`
(the input of the boundary surjectivity argument). -/
def PeriodicBoundaryFrontierStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → ∀ x : ℝ, (∀ n : ℤ, x ≠ n) →
    ∃ w ∈ frontier (periodicDomain p), Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)

/-- `Υ_p(ℍ) ⊆ Σ_p`. Used without proof in the paper (the analogue of "the preceding
discussion shows that `Ψ_p` maps `ℍ` into `Δ_p`"); see the module guide. -/
def PeriodicMapsToStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → MapsTo Υ upperHalfPlane (periodicDomain p)

/-- The periodic analogue of Theorem 3.6 (`e:cf:onto`): `Υ_p` maps `ℍ` conformally onto `Σ_p`
(tex line 977). Proved by `periodicImageStatement_of` from `UpsilonInjOnStatement`,
`PeriodicMapsToStatement`, `PeriodicBoundaryFrontierStatement` and Lemma 3.7
(`BoundarySurjectivityStatement` of `BoundarySurjectivity`) applied to `D = Σ_p`. -/
def PeriodicImageStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → PeriodicImage p Υ

/-- Boundary correspondence of `Υ_p` (supplier of the interface `HasBoundaryCorrespondence` for
`Υ_p`, used by `ZeroExpansion`; the periodic analogue of
`ShiftedMapBoundaryCorrespondenceStatement` of `ConformalImage`): if `Υ_p(x + iy) → w` as
`y → 0⁺` and `Υ_p(z_k) → w` with `z_k ∈ ℍ`, then `z_k → x`. The finite points of `∂Σ_p` are arc
points and (for `p < 1`) corners, each the boundary value at a single real point. Planned; a
Carathéodory-type statement (see the module guide). -/
def PeriodicBoundaryCorrespondenceStatement (p : ℝ) : Prop :=
  0 < p → ∀ Υ, IsPeriodicPrimitive p Υ → PeriodicImage p Υ → HasBoundaryCorrespondence Υ
```

Proved (P19): the image theorem from the statements above and Lemma 3.7. The integers form a
null set, so the boundary values at every non-integer point give the a.e. hypothesis of
Lemma 3.7.

```lean
/-- `Υ_p(ℍ) = Σ_p` from univalence, `Υ_p(ℍ) ⊆ Σ_p`, boundary values on `∂Σ_p` at every
non-integer real point, and Lemma 3.7 applied to `D = Σ_p`. The integers form a null set. -/
theorem periodicImage_of_boundary {p : ℝ} (hp : 0 < p) {Υ : ℂ → ℂ}
    (hΥ : IsPeriodicPrimitive p Υ) (hinj : InjOn Υ upperHalfPlane)
    (hmaps : MapsTo Υ upperHalfPlane (periodicDomain p))
    (hfr : ∀ x : ℝ, (∀ n : ℤ, x ≠ n) →
      ∃ w ∈ frontier (periodicDomain p), Tendsto Υ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w))
    (hBS : BoundarySurjectivityStatement) : PeriodicImage p Υ := by
  ...

/-- The periodic analogue of Theorem 3.6 from the statements of this module and Lemma 3.7. -/
theorem periodicImageStatement_of {p : ℝ} (hinj : UpsilonInjOnStatement p)
    (hmaps : PeriodicMapsToStatement p) (hfr : PeriodicBoundaryFrontierStatement p)
    (hBS : BoundarySurjectivityStatement) : PeriodicImageStatement p := fun hp Υ hΥ ↦
  periodicImage_of_boundary hp hΥ (hinj hp Υ hΥ) (hmaps hp Υ hΥ) (hfr hp Υ hΥ) hBS
```

**Sanity check, `p = 2`.** `ℓ_2 = π²/2`. `H_2(z) = (iπ/2)(1 - e^{2πiz})` (the only nonzero
Fourier coefficient of `sin²(πt)` is `c_1 = -1/4`). `Υ_2(z) = -log 2 + iπ/2 - 2πiz +
log(1 - e^{2πiz})` and `κ_2 = -log 2`. On `(0,1)`, `Υ_2(x) = log sin(πx) - iπx`, so `θ(x) = πx`
and the boundary point mapped to the tip `-iπ/2` is `a_2 = 1/2`. Every statement above holds
here; for example `Im Υ_2(iy) = π/2 = (2-1)π/2`. `G_2 = H_2/π²`, not `H_2` (the sanity line
of `CONVENTIONS.md` has been corrected accordingly); `Ψ_2 = Υ_2` because the two derivatives agree
(`𝓜_2/G_2 = π²/H_2 = 2ℓ_2/H_2`).

All statements in 2.2–2.4 were also checked numerically with `mpmath` for
`p ∈ {0.5, 1.3, 3}`. Periodization agrees with the definition to about `1e-10`, the limit of
the truncation. The ODE residual is about `1e-11`; (6.3) holds to `1e-20`. The asymptotic error
is `≤ 2 e^{-2πy}`, and it vanishes without `κ_p`. Quasi-periodicity, the normalization and the
two line values hold exactly.

## 3. Dependencies

- **Interfaces/Objects:** `periodicH`, `ellP`, `IsPeriodicPrimitive`, `periodicDomain`,
  `pocketPlus`, `PeriodicImage`.
- **Other groups:**
  - Lemma 3.7 is Group C's `BoundarySurjectivityStatement` (`BoundarySurjectivity`, imported).
    The local copy `SurjectivityFromBoundaryStatement`, with the same body, was removed at the
    consolidation.
  - The geometry of `Σ_p` comes from Group C `ImageDomain` (imported): `isOpen_periodicDomain`,
    `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ` (used in
    `periodicImage_of_boundary`) and, for P17, `periodicArcRange` and
    `arcPoint_mem_frontier_periodicDomain`.
  - The boundary correspondence `PeriodicBoundaryCorrespondenceStatement` is the `Υ_p` half of
    the interface `HasBoundaryCorrespondence`; its consumer is `ZeroExpansion`
    (`IntegerCaseHerglotzStatement`). The `Ψ_p` half is Group C's
    `ShiftedMapBoundaryCorrespondenceStatement`.
  - Univalence: Group B `Univalence` proves `IsPeriodicPrimitive.injOn` from
    `0 < p * ellP p` and `Im H_p > 0`. `PeriodicMap` may import `Univalence` to prove
    `UpsilonInjOnStatement` (cross-group imports are allowed when acyclic).
- **External inputs:**
  - None for 2.2–2.4.
  - For 2.5: the local behaviour of `H_p` at the integers (the analogue of Lemma 3.2), the
    boundary values of Cauchy integrals (Plemelj), and Lemma 3.7 itself, which depends on its
    own inputs (Riemann mapping, Parseval for inner functions, the area theorem).
- **Inside the module:**
  - P8 (existence) uses P1, P2, P6 and P7.
  - P10 (identity (6.3)), P12, P13, P14 and P15 use P8 and the uniqueness lemma.
  - P13 uses P5.
  - P15 uses P3.

## 4. Detailed proof

Notation: `f(t) = |sin πt|^p`, `z = x + iy ∈ ℍ`, `q = e^{2πiz}` (so `|q| = e^{-2πy} < 1`).
Throughout, `0 < p`.

**P1. `Im H_p > 0`** *(formalizable now)*.
1. Use `z/(t(t-z)) = 1/(t-z) - 1/t` for `t ∉ {0, z}`. Since `Im(-1/t) = 0`,
   `Im(z/(t(t-z))) = y/((t-x)² + y²)`.
2. Integrability of the integrand `f(t) z/(t(t-z))`:
   - near `0`, `f(t) ≤ (π|t|)^p`, so the integrand is `≤ C|t|^{p-1}` because `|t - z| ≥ y`;
   - for `|t| ≥ 2|z|`, it is `≤ 2|z|/t²`.
   This is the integrability statement behind the docstring of `periodicH`. Group B proves the
   same estimate for `cauchyG` (`integrable_cauchyG_integrand`, `im_cauchyG`), which can serve
   as a template.
3. Take `Im` inside the integral (`integral_im`, or `Complex.imCLM.integral_comp_comm`). This
   gives `Im H_p(z) = ∫ f(t) y/|t - z|² dt`.
4. Positivity: the integrand is continuous and nonnegative, and `≥ (sin(π/4))^p y/(|z|+1)²`
   on `[1/4, 3/4]`. Use `setIntegral_pos`-type lemmas, or `integral_pos_iff_support_of_nonneg`.

**P2. Holomorphy** *(formalizable now)*.
1. Write `F(w,t) = f(t)(1/(t-w) - 1/t)`, with `∂_w F = f(t)/(t-w)²`.
2. For `|w - z₀| < y₀/2` we have `|t - w| ≥ |t - z₀|/2`, so
   `|∂_w F| ≤ 4/((t-x₀)² + y₀²)`, which is integrable.
3. Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le`. As a by-product,
   `H_p'(z) = ∫ f(t)/(t-z)² dt`.

**P3. Periodization** *(formalizable now; medium-hard, about 150 lines)*.
1. Split `ℝ = ⋃_{n∈ℤ} [n, n+1)` (`hasSum_integral_iUnion`, integrability from P1) and
   translate each piece (`integral_add_right_eq_self`, or interval-integral translation). Since
   `f(t+n) = f(t)`, this gives `H_p(z) = Σ_n ∫₀¹ f(t)(1/(t+n-z) - 1/(t+n)) dt`.
2. Interchange the sum and the integral (`integral_tsum`). The bound needed:
   - `|1/(t+n-z) - 1/(t+n)| ≤ |z|/((|n|-1)(|n|-1-|z|))` for `|n|` large;
   - the terms `n = 0` and `n = -1` carry the integrable singularities `f(t)/t` and
     `f(t)/(1-t)` (`f(t) ≤ (πt)^p`).
3. Mittag-Leffler (`cot_series_rep`, valid for `w ∈ integerComplement`):
   `π cot(πw) = 1/w + Σ_{n≥1}(1/(w-n) + 1/(w+n))`. Apply it to `w = t - z` and `w = t`
   (`t ∈ (0,1)`) and subtract; the differences are absolutely summable. Reindex the ℤ-sum as
   `n = 0` plus the pairs `±n` (`HasSum.nat_add_neg` / `tsum_of_nat_of_neg_add_one`). Result:
   `Σ_{n∈ℤ}(1/(t-z+n) - 1/(t+n)) = π cot(π(t-z)) - π cot(πt)`.
4. `∫₀¹ f(t) cot(πt) dt = 0`:
   - integrability: `|f cot(π·)| = sin^{p-1}(πt)|cos(πt)| ≤ max(1, (2 min(t, 1-t))^{p-1})`
     (for `p > 1` the right side is `1`; for `p ≤ 1` use `sin(πt) ≥ 2 min(t, 1-t)`);
   - the substitution `t ↦ 1-t` (`intervalIntegral.integral_comp_sub_left`) sends `I` to `-I`.
5. On `[0,1]`, `f(t) = Real.sin(πt)^p`. Hence
   `H_p(z) = π ∫₀¹ sin^p(πt) cot(π(t-z)) dt`.

**P4. Periodicity** *(formalizable now, from P3)*. `cot(w - π) = cot w`: take `cos(w-π) = -cos w`
and `sin(w-π) = -sin w` from `Complex.cos_sub_pi` and `Complex.sin_sub_pi` (or from
`Complex.tan_add_pi`), with `cot_eq_cos_div_sin`.

**P5. Reflection** *(formalizable now; all `z`, unconditionally)*. Combine
`integral_neg_eq_self` (substitution `x ↦ -x`, unconditional), `integral_conj` and
`|sin(-πx)| = |sin πx|`. Consequences: `-conj(iy) = iy` gives `Re H_p(iy) = 0`. Since
`-conj(1/2 + iy) = -1/2 + iy` and `H_p` is periodic (P4), `Re H_p(1/2 + iy) = 0`. By P1 both
values lie in `iℝ_{>0}`, so `Complex.arg_eq_pi_div_two_iff` gives `arg = π/2`.

**P6. The ODE (6.1)** *(formalizable now; medium)*.
1. Differentiate P3 under the integral sign (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`
   on `[0,1]`). Here `d/dz cot(π(t-z)) = π/sin²(π(t-z))` and
   `|sin(π(t-z))|² = sin²(π(t-x)) + sinh²(πy) ≥ sinh²(πy)`, which is bounded below near `z₀`.
   This gives `H_p'(z) = π² ∫₀¹ sin^p(πt)/sin²(π(t-z)) dt`.
2. Integrate by parts with `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right`,
   taking `u = sin^p(π·)` and `v = cot(π(· - z))`.
   - This version needs only continuity of `u` on `[0,1]` and derivatives on `(0,1)`, so it
     covers `p ≤ 1`.
   - On `(0,1)`, `u' = pπ sin^{p-1}(πt) cos(πt)` by `HasDerivAt.rpow_const`, using
     `sin(πt) > 0`.
   - `u'` is interval integrable for `p > 0` (bound as in P3.4).
   - The boundary terms vanish because `u(0) = u(1) = 0` (`Real.zero_rpow`, `p ≠ 0`; note
     `sin π = 0` in `ℝ`).
   Result: `H_p'(z) = pπ² ∫₀¹ sin^{p-1}(πt) cos(πt) cot(π(t-z)) dt`.
3. The identity `cos t cot(t-s) = cot s sin t cot(t-s) - cos(t-s)/sin s` holds for complex `s`
   when `sin s ≠ 0` and `sin(t-s) ≠ 0` (both hold for `Im s > 0`). Prove it with
   `Complex.sin_sub`, `Complex.cos_sub`, `field_simp` and `ring`.
4. Apply it with `t = πx` and `s = πz`, then expand `cos(π(x-z))`. Using
   `sin^{p-1}·sin = sin^p` on `(0,1)` (`Real.rpow_sub_one`, positive base) and
   `∫₀¹ sin^{p-1} cos = 0` (as in P3.4):
   `H_p' = pπ cot(πz) H_p - (pπ²/sin πz)(sin πz · ℓ_p/π²) = pπ cot(πz) H_p - p ℓ_p`.

**P7. `logSinPi`** *(formalizable now; easy)*.
1. `‖q‖ = e^{-2πy} < 1` (`Complex.norm_exp`), so `Re(1 - q) > 0`, `1 - q ∈ slitPlane` and
   `1 - q ≠ 0`.
2. `exp(logSinPi z) = e^{iπ/2} e^{-log 2} e^{-iπz}(1 - q) = (i/2)(e^{-iπz} - e^{iπz})`, using
   `Complex.exp_add`, `Complex.exp_log` and `Complex.exp_pi_div_two_mul_I`-type lemmas. This
   equals `Complex.sin(πz)`, since Mathlib defines `sin w = (exp(-wI) - exp(wI)) I/2`.
3. Derivative (`HasDerivAt.clog`):
   `-iπ - 2πiq/(1-q) = -iπ(1+q)/(1-q) = π cos(πz)/sin(πz)`.
4. `logSinPi_add_one` is **proved**.

**P8. Existence** *(formalizable now, from P1, P2, P6, P7)*.
1. `periodicH p z ∈ slitPlane` because `Im > 0`, so `HasDerivAt.clog` applies.
2. `Υ' = p π cot(πz) - H'/H = p π cot - (p π cot · H - p ℓ_p)/H = p ℓ_p / H` (needs `H ≠ 0`).
3. Normalization. `e^{2πi(1/2+i)} = -e^{-2π}`, so
   `logSinPi(1/2+i) = π - log 2 + log(1 + e^{-2π}) = log cosh π`. Use `Complex.ofReal_log`
   (positive real), `Real.cosh_eq` and `Real.log_div` / `Real.log_mul`.
4. `UpsilonEqOnStatement` then follows from `IsPeriodicPrimitive.eqOn`.

**P9. Uniqueness** — **proved** (`IsPeriodicPrimitive.eqOn`): `IsOpen.eqOn_of_deriv_eq` on the
convex, hence preconnected, set `ℍ`, with matching values at `1/2 + i`.

**P10. Identity (6.3)** *(formalizable now, from P8 and P9)*. Rewrite `Υ = periodicUpsilon`, then
`exp(log π + pL - log H) = π e^{pL}/H` (`Complex.exp_sub`, `Complex.exp_add`,
`Complex.exp_log`, using `π ≠ 0` and `H ≠ 0`).

**P11. Univalence** *(formalizable now, from P1 and `ellP_pos`)*. Use Group B's
`IsPeriodicPrimitive.injOn` (mean value theorem on `s ↦ Re(c Υ(z₁ + s(z₂-z₁)))`), with
`0 < p * ellP p` by `ellP_pos`.

**P12. Quasi-periodicity** *(formalizable now, from P4, P8, P9, `logSinPi_add_one`)*.
`periodicUpsilon(z+1) = log π + p(logSinPi z - iπ) - log H(z)`.

**P13. The two vertical lines** *(formalizable now, from P1, P4, P5, P8, P9)*.
1. `logSinPi(iy) = iπ/2 - log 2 + πy + log(1 - e^{-2πy})`. The last logarithm is of a positive
   real, so `Im logSinPi(iy) = π/2`.
2. `logSinPi(1/2 + iy) = πy - log 2 + log(1 + e^{-2πy})` is real.
3. `arg H(iy) = arg H(1/2 + iy) = π/2` (P5).
4. Hence `Im Υ(iy) = pπ/2 - π/2` and `Im Υ(1/2 + iy) = -π/2`. Use `Complex.log_im`,
   `Complex.im_add` and so on; no limit is needed.

**P14. Monotonicity** *(formalizable now, from P1 and P8)*.
1. `Im(p ℓ_p/H) = -p ℓ_p Im H/|H|² < 0` (Group B's `im_ofReal_div_neg`).
2. Chain rule for `x ↦ Υ(x + iy)` (`HasDerivAt.comp_ofReal` after composing with `· + iy`), then
   take imaginary parts: compose with `Complex.imCLM`.
3. `strictAnti_of_deriv_neg`. Vertically, `d/dy Re Υ(x+iy) = -Im Υ' > 0`; use
   `strictMonoOn_of_deriv_pos` on `Ioi 0`.

**P15. Expansion at `i∞`** *(formalizable now, from P3, P8, P9; medium)*.
1. With `w = π(t-z)` and `Q = e^{-2iw}` (`|Q| = e^{-2πy}`):
   `cot w - i = 2iQ/(1-Q)`. For `y ≥ 1`, `|cot w - i| ≤ 2e^{-2πy}/(1 - e^{-2π})`. Integrating
   against `sin^p` gives `PeriodicHAsymptoticStatement`:
   `|H_p(z) - iℓ_p/π| ≤ (2ℓ_p/(π(1-e^{-2π}))) e^{-2πy}`.
2. Write `H = (iℓ_p/π)(1+δ)` with `|δ| ≤ C e^{-2πy}`, and choose `Y` with `|δ| ≤ 1/2` for
   `y ≥ Y`. Then `log H = log(ℓ_p/π) + iπ/2 + log(1+δ)`:
   - the principal logarithm is additive here because `arg(1+δ) ∈ (-π/6, π/6)` (or compare
     `exp` of both sides and their imaginary parts);
   - `|log(1+δ)| ≤ 2|δ|` (`Complex.norm_log_one_add_le`).
3. `logSinPi z = iπ/2 - log 2 - iπz + log(1 - q)` with `|log(1-q)| ≤ 2|q|`.
4. Sum the pieces: `Υ = (2 log π - log ℓ_p - p log 2) + i(p-1)π/2 - ipπz + O(e^{-2πy})`. The
   constant is `κ_p` by `Real.log_div`, `Real.log_mul` and `Real.log_rpow`.

**P16. Boundary arcs (6.4)** *(needs missing theory)*. Fix `x₀ ∈ (n, n+1)`.
1. *Continuation.* Contour deformation in P3: `sin^p(πt)` extends holomorphically to a complex
   neighbourhood of `(n, n+1)` (principal power of `sin πt`, which has positive real part near
   the interval). For `z ∈ ℍ` near `x₀`, replace `[0,1]` by a path dipping below `x₀`; no pole
   is crossed. This continues `H_p` across `(n, n+1)`. Comparing with the path above `x₀`
   (residue of `cot(π(t-z))` at `t = z` is `1/π`) gives `Im H_p(x+i0) = π|sin πx|^p > 0`.
   *Missing:* Mathlib has Cauchy's theorem for rectangles and circles but no general contour
   deformation; rectangle versions suffice with some effort.
2. *Arc.* `θ(x) = arg H_p(x+i0) ∈ (0, π)`. Taking absolute values in (6.3) gives
   `e^{Re Υ} = sin θ` (P10). On `(n, n+1)`, `Im logSinPi(x+i0) = -πn`, so `Im Υ = -pnπ - θ`.
   `θ' > 0` because `Im(pℓ_p/H_p(x+i0)) < 0`.
3. *Endpoints.* `θ → π/2(1 ∓ min(1,p))` at `n⁺` and `(n+1)⁻`. This is the analogue of
   Lemma 3.2 for the density `|sin πx|^p` at the integers. Group B's `LocalCauchy` handles the
   same local integrals `J_p(η)` and can be reused.

**P17. Frontier** *(formalizable once P16 holds)*. For `θ` in the range above,
`log sin θ + i(-pnπ - θ)` lies on `∂S_n^+` and outside every other pocket `S_{n+k}^+`, `k ≠ 0`
(for small `p` pockets other than `S_{n±1}^+` reach the same heights):
`sin θ - sin(θ - kpπ) = 2 cos(θ - kpπ/2) sin(kpπ/2) > 0` in the arc range. Group C proves it:
`arcPoint_mem_frontier_periodicDomain` (`θ ∈ periodicArcRange p`, `n ∈ ℤ`). So P17 is P16
followed by that lemma.

**P18. `Υ(ℍ) ⊆ Σ_p`** *(gap in the source; missing theory)*. Proposed argument.
1. By P16, `Υ` extends holomorphically across each `(n, n+1)` with nonzero derivative. If
   `Υ(z₀) = w₀ ∈ ∂Σ_p` for some `z₀ ∈ ℍ`, then `w₀` is an arc point `Υ(x₀+i0)` (or a corner when
   `p < 1`, handled by the local structure at the integers).
2. A disc around `z₀` covers a neighbourhood of `w₀`, and so does the image of a half-disc at
   `x₀`. This contradicts injectivity (P11).
3. Hence `Υ(ℍ) ∩ ∂Σ_p = ∅`. Since `Υ(ℍ)` is connected and contains `Υ(1/2 + iy)` with
   `Re → +∞`, which lies in `Σ_p` (`Re > 0`), we get `Υ(ℍ) ⊆ Σ_p`.
   This needs every point of `∂Σ_p` to be a boundary value, which P16, P17 and the explicit
   arcs give.

**P19. Image** *(proved: `periodicImage_of_boundary`, `periodicImageStatement_of`)*. Apply
`BoundarySurjectivityStatement` with `D = Σ_p`, which needs:
- `IsOpen`, `IsSimplyConnected` and `Σ_p ≠ univ` (Group C: `isOpen_periodicDomain`,
  `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ`);
- holomorphy on `ℍ` (from `IsPeriodicPrimitive.hasDerivAt`) and P11;
- P18;
- P17 for the a.e. boundary limits: every non-integer `x`; the integers are a null set
  (`Set.Countable.measure_zero`, `measure_eq_zero_iff_ae_notMem`).

**P20. Boundary correspondence** (`PeriodicBoundaryCorrespondenceStatement`) *(missing theory:
Carathéodory)*. If `Υ(x + iy) → w` and `Υ(z_k) → w`, then `z_k → x`. Route: the finite points
of `∂Σ_p` are the arc points of P16–P17 and, for `p < 1`, the corners `Υ(n)`; near an arc point
`Υ` continues holomorphically and univalently across `(n, n+1)` (P16.1, `Υ' ≠ 0`), so a local
inverse exists on a neighbourhood of `w`, and `z_k` eventually lies in its image. At a corner
the local model `Υ(z) - Υ(n) ≍ (z - n)^{1-p}` gives the same conclusion. A general route is
Carathéodory's prime-end theory, which Mathlib lacks. No consumer before §9.

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `ellP_pos`, `logSinPi_add_one`, `IsPeriodicPrimitive.eqOn`, `periodicImage_of_boundary` | **proved** | — |
| P1 `PeriodicHImPosStatement`, P5 `PeriodicHReflectStatement` | now | easy–medium |
| P2 `PeriodicHDifferentiableStatement` | now | medium |
| P7 `LogSinPiStatement` | now | easy |
| P3 `PeriodizationStatement`, P4 | now | medium-hard (≈150 lines) |
| P6 `PeriodicODEStatement` | now | medium (≈120 lines) |
| P8 `UpsilonExistsStatement`, `UpsilonEqOnStatement` | now | easy given P1–P7 |
| P10, P11, P12, P13 | now | easy |
| P14 `UpsilonMonotoneStatement` | now | easy–medium |
| P15 `PeriodicHAsymptoticStatement`, `UpsilonAsymptoticStatement` | now | medium |
| P16 `PeriodicBoundaryArcStatement` | conditional (contour deformation, local analysis at integers) | hard |
| P17 `PeriodicBoundaryFrontierStatement` | from P16 + Group C geometry | medium |
| P18 `PeriodicMapsToStatement` | conditional (gap; P16 + local inverse) | hard |
| P19 `PeriodicImageStatement` | **proved** (`periodicImageStatement_of`, from P11, P17, P18 and Lemma 3.7) | — |
| P20 `PeriodicBoundaryCorrespondenceStatement` | conditional (Carathéodory-type; local inverse at arcs and corners) | hard |

Everything that §§6.2, 7, 8 and 9 use from this module, apart from `PeriodicImage`, is in the
"now" rows.

## 6. Source issues

1. Tex 927–930 (the formula is on tex 928): the second form `∫ |sin πx|^p/(x - z) dx` of `H_p`
   is not absolutely convergent (a clarification, not an error: its symmetric limit
   `lim_R ∫_{-R}^{R}` exists and equals the absolutely convergent form, since
   `∫_{-R}^{R} |sin πx|^p/x dx = 0`). `Objects.lean` uses
   `z ∫ |sin πx|^p/(x(x-z)) dx = ∫ |sin πx|^p (1/(x-z) - 1/x) dx`.
2. Tex 938: the periodization holds, but needs the absolutely convergent
   `Σ_n(1/(x+n-z) - 1/(x+n)) = π cot(π(x-z)) - π cot(πx)` and `∫₀¹ sin^p(πx) cot(πx) dx = 0`
   (P3).
3. Tex 940: for `p ≤ 1` the integration by parts is still valid. The boundary terms vanish and
   `sin^{p-1}` is integrable because `p > 0`.
4. Tex 949 and tex 965: the branch of `log sin(πz)` in (6.2) and "our normalization of `Υ_p`"
   are not specified. Take the branch real on `Re z = 1/2` (equivalently
   `Im log sin(π(x+i0)) = -πn` on `(n, n+1)`) and principal `log H_p`; this is
   `IsPeriodicPrimitive`.
5. Tex 967 typos:
   - `\im H_px+i0)` should be `Im H_p(x+i0)`;
   - `p\mathscr \ell_p` should be `p ℓ_p`;
   - `ϑ(x)` "the argument of `H_p(x)`" should read `H_p(x+i0)`;
   - "continues analytically by Lemma 3.2" — Lemma 3.2 is about zeros of `φ_p`; continuation
     across integer-free intervals is the contour-deformation fact P16.1 (the same miscitation
     occurs in Lemma 3.4, tex 531).
6. Tex 974–978: `Υ_p(ℍ) ⊆ Σ_p` is never shown (gap; Theorem 3.6 has the same gap for
   `Ψ_p(ℍ) ⊆ Δ_p`, tex 666). Lemma 3.7 assumes `F : ℍ → D`, and boundary values on `∂D` alone
   do not imply it. Proposed fix: P18.
7. Tex 1004–1006 (proof of Lemma 6.4): the expansion of `Υ_p` lacks the real constant
   `κ_p = log(π²/(2^p ℓ_p))` (`κ_2 = -log 2`). The correct form is
   `Υ_p(x+iy) = κ_p + i(π/2)(p(1-2x) - 1) + pπy + O(e^{-2πy})`. The constant only shifts
   `Im ϱ_p(iy)` by `O(1)`, so Lemma 6.4 survives. "Uniformly in `x`" holds for all `x ∈ ℝ`
   because of the quasi-periodicity `Υ_p(z+1) = Υ_p(z) - ipπ`, worth stating.
8. Numbering:
   - The conformal-image theorem is Theorem 3.6 (`e:cf:onto`) and the boundary-surjectivity
     lemma Lemma 3.7 in the compiled paper (the README and `Interfaces.lean` used "Theorem 3.7"
     and "Lemma 3.6" before the consolidation; corrected).
   - The task description shifts the §6 equation numbers by one.
9. `CONVENTIONS.md` sanity case: `G_2 = H_2/π²`, not `H_2` (corrected at the consolidation).
