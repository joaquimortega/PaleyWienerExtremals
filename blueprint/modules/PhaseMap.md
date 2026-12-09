# Module `PhaseMap` (Group D)

Lean file: `PWExtremals/PhaseMap.lean`. It imports `PWExtremals.PeriodicMap` (same group) and
`PWExtremals.ImageDomain` (group C, for `mem_periodicDomain_of_re_pos` and
`isOpen_periodicDomain`); `CorrectionLimit` enters only through the interface of the same name,
and (4.4) through the interface `ImagAxisPhaseStatement` (supplied by `imagAxisPhase_of_even`
of `Uniqueness`).

After review D and E the module also states three results that the source leaves implicit or
does not prove: the holomorphy of `ϱ_p` on the open set `Ω_p` (`PhaseMapHolomorphicStatement`,
review E, RC2), the existence of `a_p` (`TipPreimageStatement`, review D, R6) and the uniform
asymptotics of `ϱ_p` up to the imaginary axis that §8 needs
(`PhaseQuadrantAsymptoticStatement`, review E, RC8; a gap of the source).

## 1. Source

§6.2, "A distortion of the identity map", tex lines 980–1038. Equation numbers are those of the
compiled paper; the task description shifts them by one.

- Tex 980–982: `ϱ_p = Υ_p⁻¹ ∘ Ψ_p` and its domain `Ω_p`.
- **Lemma 6.3** (unlabelled, tex 983–992): with `Ψ_p(a_p) = -iπ/2`,
  `{x ≥ 0, y > 0, |z| > a_p} ⊂ Ω_+ ⊂ Ω_p`.
- Tex 993–995: Schwarz reflection across `x > a_p`.
- **Lemma 6.4** (`lem:distort`, tex 996–1007):
  `ϱ_p(iy) = 1/2 - 1/p + O(e^{-(2-ε)π|y|}) + i(y + o(|y|))`.
- Tex 1008–1018: `ω`, the Cauchy integral `K`, (6.5) `ϱ_p = z + 1/2 - 1/p + K + R`,
  `R = o(|z|)` and (6.6) `R = Σ c_k z^{-2k-1}`.
- Tex 1023–1037: Laplace forms of `K` and `R`, and **Lemma 6.5** (`lem:Laplace`, (6.7),
  interface `LaplaceRepresentation`).
- Used later: "`K ≡ 0` when `2/p ∈ ℤ`" (tex 1012, used at tex 1160 for Theorem 1.3) and
  `ϱ_p(τ_n) = n` (abstract; `PhaseInterpolation`, defined here and used by `ZeroExpansion`).

## 2. Statements

### 2.1 The phase map (proved)

```lean
/-- The domain `Ω_p = {z ∈ ℍ : Ψ_p(z) ∈ Σ_p}` of the phase map. -/
def phaseDomain (p : ℝ) (W : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ upperHalfPlane ∧ shiftedMap p W z ∈ periodicDomain p}

/-- The phase map `ϱ_p = Υ_p⁻¹ ∘ Ψ_p`, with the inverse of `Υ_p` taken on `ℍ`. Its values are
meaningful on `phaseDomain p W`. -/
def phaseMap (p : ℝ) (W Υ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Function.invFunOn Υ upperHalfPlane (shiftedMap p W z)

/-- If `Υ_p(ℍ) = Σ_p`, then `phaseMap p W Υ` is a phase map on `phaseDomain p W`. -/
theorem isPhaseMap_phaseMap {p : ℝ} {W Υ : ℂ → ℂ} (h : PeriodicImage p Υ) :
    IsPhaseMap p W Υ (phaseMap p W Υ) (phaseDomain p W) := by
  have hex : ∀ z ∈ phaseDomain p W, ∃ w ∈ upperHalfPlane, Υ w = shiftedMap p W z := by
    intro z hz
    have hz' : shiftedMap p W z ∈ Υ '' upperHalfPlane := by
      rw [h.2]
      exact hz.2
    obtain ⟨w, hw, hwz⟩ := hz'
    exact ⟨w, hw, hwz⟩
  exact
    { subset := fun z hz ↦ hz.1
      mapsTo := fun z hz ↦ Function.invFunOn_mem (hex z hz)
      comp_eq := fun z hz ↦ Function.invFunOn_eq (hex z hz) }

/-- `Ω_p` is open: `Ψ_p` is continuous on the open set `ℍ` and `Σ_p` is open. -/
theorem isOpen_phaseDomain {p : ℝ} (hp : 0 < p) {φ W : ℂ → ℂ}
    (hW : IsNormalizedPrimitive p φ W) : IsOpen (phaseDomain p W) :=
  hW.differentiableOn_shiftedMap.continuousOn.isOpen_inter_preimage isOpen_upperHalfPlane
    (isOpen_periodicDomain hp)

/-- `Ω_p` is open and the phase map is holomorphic on it (inverse function theorem for the
univalent `Υ_p`, `Υ_p' = pℓ_p/H_p ≠ 0`, together with the open mapping theorem). Openness is
`isOpen_phaseDomain`. Used by the amplitude identity of §7.1 (`Amplitudes`). -/
def PhaseMapHolomorphicStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsNormalizedPrimitive p φ W → IsPeriodicPrimitive p Υ →
    PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    IsOpen (phaseDomain p W) ∧ DifferentiableOn ℂ ρ (phaseDomain p W)
```

`PhaseMapHolomorphicStatement` is the hypothesis `IsOpen Ω ∧ DifferentiableOn ℂ ρ Ω` of the
planned `amplitudeIdentity` (`Amplitudes`). Since `Υ_p` is injective on `ℍ`, `ρ` is determined on
`Ω_p` by `IsPhaseMap`, so the statement may quantify over every phase map.

That the right half-plane lies in `Σ_p` is Group C's `mem_periodicDomain_of_re_pos`
(`ImageDomain`, imported); the duplicate `mem_periodicDomain_of_zero_lt_re` was removed at the
consolidation.

### 2.2 Lemma 6.3 and the case `p ≥ 3/2`

```lean
/-- The remark before Lemma 6.3: for `p ≥ 3/2` the first quadrant together with the positive
imaginary axis, `{Re z ≥ 0, Im z > 0}`, lies in `Ω_p`. Uses `Im Ψ_p(iy) = π/2` (eq. (4.4),
supplied by `Uniqueness`) and `Ψ_p(ℍ) = Δ_p` (Theorem 3.6). -/
def PhaseDomainThreeHalvesStatement (p : ℝ) : Prop :=
  3 / 2 ≤ p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im} ⊆ phaseDomain p W

/-- Existence of `a_p`: the boundary point of `(0, τ_1)` where `θ_p = π/2`, i.e.
`Ψ_p(a_p + i0) = -iπ/2` (from Lemma 3.5 / Group C's `BoundaryArcStatement` with `n = 0`,
`θ = π/2`, since `arcPoint p 0 (π/2) = -iπ/2`). The source writes `Ψ_p(a_p) = -iπ/2` for this
boundary value. -/
def TipPreimageStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ∃ a : ℝ, 0 < a ∧
      Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I)))

/-- Lemma 6.3: if `a = a_p > 0` is the boundary point with `Ψ_p(a_p) = -iπ/2`, then
`{z : Re z ≥ 0, Im z > 0, |z| > a_p} ⊆ Ω_p`. -/
def PhaseDomainQuadrantStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W : ℂ → ℂ) (a : ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ phaseDomain p W
```

### 2.3 Lemma 6.4

```lean
/-- Lemma 6.4 (`lem:distort`): along the imaginary axis,
`ϱ_p(iy) = 1/2 - 1/p + O(e^{-(2-ε)π y}) + i (y + o(y))` as `y → +∞`, the two error terms being
real. The points `iy` lie in `Ω_p` for large `y`. Uses Lemma 5.2 (`CorrectionLimit`) and
`Im Ψ_p(iy) = π/2` (eq. (4.4)). -/
def PhaseDistortionStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    (∀ᶠ y : ℝ in atTop, (y : ℂ) * I ∈ phaseDomain p W) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      |(ρ (y * I)).re - (1 / 2 - 1 / p)| ≤ C * Real.exp (-((2 - ε) * Real.pi * y))) ∧
    Tendsto (fun y : ℝ ↦ (ρ (y * I)).im / y) atTop (𝓝 1)
```

### 2.4 Schwarz reflection and the real-axis behaviour (tex 993–995)

The Schwarz reflection principle is the shared external input `SchwarzReflectionInput`
(`PWExtremals/Inputs.lean`; it was defined here before the consolidation).

```lean
/-- The claim of tex line 993 and the abstract: at every `x > a_p` the phase map has a real
boundary value from `ℍ`, equal to `n` at the zero `x = τ_n` (`ϱ_p(τ_n) = n`), because
`(τ_n, τ_{n+1})` and `(n, n + 1)` are mapped by `Ψ_p` and `Υ_p` onto the same arc of `∂S_n^+`. -/
def PhaseRealBoundaryStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ ρ : ℂ → ℂ) (a : ℝ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    ∀ x : ℝ, a < x → ∃ r : ℝ, Tendsto ρ (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 (r : ℂ)) ∧
      ∀ n : ℕ, 1 ≤ n → τ n = x → r = n
```

### 2.5 The representation (6.5)–(6.6)

```lean
/-- The correction term `K(z) = (1/π) ∫_{|t| > a} ω(t) / (z - it) dt` of (6.5) for an even
density `ω`, written as `(2/π) ∫_{t > a} z ω(t) / (z² + t²) dt`. -/
def phaseCorrectionK (a : ℝ) (ω : ℝ → ℝ) (z : ℂ) : ℂ :=
  2 / Real.pi * ∫ t in Ioi a, z * (ω t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2)

/-- The cosine transform `(2/π) ∫_{t > a} ω(t) cos(t ξ) dt`, the Laplace density of
`phaseCorrectionK a ω`. -/
def phaseCosineTransform (a : ℝ) (ω : ℝ → ℝ) (ξ : ℂ) : ℂ :=
  2 / Real.pi * ∫ t in Ioi a, (ω t : ℂ) * Complex.cos (t * ξ)

/-- The Borel transform `Σ_k c_k ξ^{2k} / (2k)!` of the odd Laurent series
`Σ_k c_k z^{-2k-1}`; its Laplace transform is that series. -/
def oddBorel (c : ℕ → ℝ) (ξ : ℂ) : ℂ :=
  ∑' k : ℕ, (c k : ℂ) * ξ ^ (2 * k) / ((2 * k).factorial : ℂ)

/-- The representation (6.5)–(6.6) on `{Re z > a, Im z > 0}`:
`ϱ(z) = z + 1/2 - 1/p + K(z) + Σ_k c_k z^{-2k-1}`, where `ω(t) = Re ϱ(it) - 1/2 + 1/p` decays
like `e^{-(2π - ε) t}` and the odd Laurent series converges absolutely for `|z| > a`. -/
def PhaseSplitting (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ (ω : ℝ → ℝ) (c : ℕ → ℝ),
    ContinuousOn ω (Ioi a) ∧
    (∀ t > a, ω t = (ρ (t * I)).re - (1 / 2 - 1 / p)) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t))) ∧
    (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) ∧
    ∀ z : ℂ, 0 < z.im → a < z.re →
      ρ z = z + 1 / 2 - 1 / p + phaseCorrectionK a ω z + ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- Equations (6.5)–(6.6): the phase map has the representation `PhaseSplitting p a ρ` with
`a = a_p` the point of Lemma 6.3. -/
def PhaseSplittingStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ ρ : ℂ → ℂ) (a : ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    0 < a → Tendsto (shiftedMap p W) (𝓝[upperHalfPlane] (a : ℂ)) (𝓝 (-(Real.pi / 2 * I))) →
    PhaseSplitting p a ρ

/-- **Gap of the source (used in §8, tex 1303–1311; stated nowhere in §6).** Uniform asymptotics
of the phase map up to the imaginary axis: `ϱ_p(z) = z + 1/2 - 1/p + O(1/|z|)` and
`ϱ_p'(z) = 1 + O(1/|z|)` on `{Re z ≥ 0, Im z > 0, |z| ≥ R}`, which lies in `Ω_p` for large `R`
(Lemma 6.3); in particular `Im ϱ_p(iy) = y + O(1/y)`. Lemma 6.4 gives only
`Im ϱ_p(iy) = y + o(y)`, and `PhaseSplitting` covers only `Re z > a`. Expected proof: (6.5)–(6.6)
on `{Re z ≥ 0, |z| > a_p}`, where the odd Laurent series is `O(1/|z|)` and `K` is the Cauchy
integral of the real-analytic, exponentially decaying density `ω`. Needed for the bound
`|J_p(z)| ≤ C |z|^{-2/p} e^{-π Im z}` in `ContourKernelStatement` (`Positivity`). The values of
`ρ` and `deriv ρ` there are determined by `IsPhaseMap`, since `Ω_p` is open and `Υ_p` is
injective. -/
def PhaseQuadrantAsymptoticStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ ρ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W → IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    IsPhaseMap p W Υ ρ (phaseDomain p W) →
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 ≤ z.re → 0 < z.im → R ≤ ‖z‖ →
      z ∈ phaseDomain p W ∧ ‖ρ z - (z + 1 / 2 - 1 / p)‖ ≤ C / ‖z‖ ∧
        ‖deriv ρ z - 1‖ ≤ C / ‖z‖
```

`PhaseQuadrantAsymptoticStatement` was added after review E (RC8): the bound of
`IsContourKernel` (`Positivity`) needs `Im ϱ_p(z) ≥ Im z - C` and `|ϱ_p'(z)| ≥ c` up to the
imaginary axis, which neither Lemma 6.4 (`o(y)` only) nor `PhaseSplitting` (`Re z > a` only)
gives. At `p = 2` it holds with `C = 0` (`ϱ_2 = id`). Plan: Q10 below.

### 2.6 Lemma 6.5

The reality of the kernel `B` (`B(conj ξ) = conj B(ξ)`), which Lemma 7.1 needs (Group E's
`IsLaplaceKernel.conj_apply`), is part of the interface `LaplaceRepresentation` since the
consolidation; the former local strengthening `LaplaceRepresentationReal` (with the theorem
`LaplaceRepresentationReal.laplaceRepresentation`) was removed, and the statements below use
the interface directly.

The self-contained ingredients. `laplaceCosineStatement` is **proved**.

```lean
/-- The Laplace transform of the cosine: `∫₀^∞ e^{-zξ} cos(tξ) dξ = z / (z² + t²)` for
`Re z > 0`. -/
def LaplaceCosineStatement : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ t : ℝ,
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * Complex.cos (t * ξ) = z / (z ^ 2 + (t : ℂ) ^ 2)

/-- Proof of `LaplaceCosineStatement`: split `cos` into exponentials and use
`integral_exp_mul_complex_Ioi`. -/
theorem laplaceCosineStatement : LaplaceCosineStatement := by
  intro z hz t
  have h1 : (-z + t * I).re < 0 := by simp only [add_re, neg_re, mul_re, ofReal_re, I_re,
    mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith
  have h2 : (-z - t * I).re < 0 := by simp only [sub_re, neg_re, mul_re, ofReal_re, I_re,
    mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero]; linarith
  have e : ∀ ξ : ℝ, Complex.exp (-z * ξ) * Complex.cos (t * ξ) =
      (Complex.exp ((-z + t * I) * ξ) + Complex.exp ((-z - t * I) * ξ)) / 2 := by
    intro ξ
    rw [Complex.cos, show (-z + t * I) * ξ = -z * ξ + t * ξ * I by ring,
      show (-z - t * I) * ξ = -z * ξ + -(t * ξ) * I by ring, Complex.exp_add, Complex.exp_add]
    ring_nf
  simp_rw [e]
  rw [integral_div, integral_add (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have ha : -z + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [zero_re] at this; linarith
  have hb : -z - t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [zero_re] at this; linarith
  have hc : z ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    have : z ^ 2 + (t : ℂ) ^ 2 = (-z + t * I) * (-z - t * I) := by
      ring_nf; simp [Complex.I_sq]
    rw [this]; exact mul_ne_zero ha hb
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- The Borel–Laplace identity `∫₀^∞ ξ^n / n! e^{-zξ} dξ = z^{-n-1}` for `Re z > 0`. -/
def BorelLaplaceStatement : Prop :=
  ∀ z : ℂ, 0 < z.re → ∀ n : ℕ,
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * ((ξ : ℂ) ^ n / (n.factorial : ℂ)) =
      1 / z ^ (n + 1)

/-- Odd Laurent series (6.6): a function holomorphic on `{|z| > a}`, of size `o(|z|)` at
infinity, real on the real axis and purely imaginary on the imaginary axis (in the reflected
forms below) is an odd Laurent series `Σ_k c_k z^{-2k-1}` with real coefficients. -/
def OddLaurentStatement : Prop :=
  ∀ (a : ℝ) (R : ℂ → ℂ), 0 < a → DifferentiableOn ℂ R {z | a < ‖z‖} →
    R =o[Bornology.cobounded ℂ] (fun z ↦ z) →
    (∀ z : ℂ, a < ‖z‖ → R (starRingEnd ℂ z) = starRingEnd ℂ (R z)) →
    (∀ z : ℂ, a < ‖z‖ → R (-starRingEnd ℂ z) = -starRingEnd ℂ (R z)) →
    ∃ c : ℕ → ℝ, (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) ∧
      ∀ z : ℂ, a < ‖z‖ → R z = ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- The Borel transform of an odd Laurent series converging for `|z| > a` is an even entire
function of exponential type at most `a` whose Laplace transform is the series. -/
def OddBorelStatement : Prop :=
  ∀ (a : ℝ) (c : ℕ → ℝ), 0 ≤ a → (∀ r > a, Summable fun k : ℕ ↦ |c k| / r ^ (2 * k + 1)) →
    Differentiable ℂ (oddBorel c) ∧ (∀ ξ, oddBorel c (-ξ) = oddBorel c ξ) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖oddBorel c ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) ∧
    ∀ z : ℂ, a < z.re →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * oddBorel c ξ =
        ∑' k : ℕ, (c k : ℂ) / z ^ (2 * k + 1)

/-- The cosine transform of a density decaying like `e^{-(2π - ε) t}` is even, holomorphic
and bounded on closed substrips of `|Im ξ| < 2π`, and its Laplace transform is the
correction term `K`. -/
def CosineTransformStatement : Prop :=
  ∀ (a : ℝ) (ω : ℝ → ℝ), 0 ≤ a → ContinuousOn ω (Ioi a) →
    (∀ ε > 0, ∃ C : ℝ, ∀ t > a, |ω t| ≤ C * Real.exp (-((2 * Real.pi - ε) * t))) →
    DifferentiableOn ℂ (phaseCosineTransform a ω) {ξ | |ξ.im| < 2 * Real.pi} ∧
    (∀ ξ, phaseCosineTransform a ω (-ξ) = phaseCosineTransform a ω ξ) ∧
    (∀ δ, δ < 2 * Real.pi → ∃ C : ℝ, ∀ ξ : ℂ, |ξ.im| ≤ δ → ‖phaseCosineTransform a ω ξ‖ ≤ C) ∧
    ∀ z : ℂ, 0 < z.re →
      ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * phaseCosineTransform a ω ξ =
        phaseCorrectionK a ω z

/-- From (6.5)–(6.6) to (6.7): a map with the representation `PhaseSplitting p a ρ` agrees on
`{Re z > a, Im z > 0}` with a map having the Laplace representation of Lemma 6.5 (with real
kernel). -/
def LaplaceFromSplittingStatement (p : ℝ) : Prop :=
  ∀ (a : ℝ) (ρ : ℂ → ℂ), 0 ≤ a → PhaseSplitting p a ρ →
    ∃ ρ' : ℂ → ℂ, (∀ z : ℂ, 0 < z.im → a < z.re → ρ' z = ρ z) ∧
      LaplaceRepresentation p a ρ'
```

Lemma 6.5 and the package used by §§7–9. The package supplies the predicates `PhaseRealOnRay`
and `PhaseInterpolation` (moved here from Group F's `ZeroExpansion`, which uses them as
hypotheses) and the quadrant inclusion `{Re ≥ 0, Im > 0, |z| > a} ⊆ Ω`.

```lean
/-- Lemma 6.5 (`lem:Laplace`): there are `a > 0` and a map `ρ` which is a phase map on `Ω_p`
and has the Laplace representation (6.7), with a kernel real on the real axis, on
`{Re z > a}` (there `ρ` is the analytic continuation of `ϱ_p`); this is the interface
`LaplaceRepresentation`. -/
def LaplaceRepresentationStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧ LaplaceRepresentation p a ρ

/-- `ϱ_p` is real on the ray `(a, ∞)` (§6: "`ϱ_p` is real on the real line"); a property of
the continued phase map, since `IsPhaseMap` only covers points of `ℍ`. -/
def PhaseRealOnRay (ρ : ℂ → ℂ) (a : ℝ) : Prop :=
  ∀ x : ℝ, a < x → (ρ (x : ℂ)).im = 0

/-- A Laplace representation with a real kernel forces `ϱ` to be real on `(a, ∞)`. -/
theorem LaplaceRepresentation.phaseRealOnRay {p a : ℝ} {ρ : ℂ → ℂ}
    (h : LaplaceRepresentation p a ρ) : PhaseRealOnRay ρ a := by
  ...

/-- `ϱ_p(τ_n) = n` for all large `n` (abstract of the paper, §6): `(τ_n, τ_{n+1})` and
`(n, n + 1)` have the same image arc under `Ψ_p` and `Υ_p`. A property of the continued phase
map, since `IsPhaseMap` only covers points of `ℍ`. -/
def PhaseInterpolation (ρ : ℂ → ℂ) (τ : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ρ (τ n : ℂ) = n

/-- The package used by §§7–9: the continued phase map `ρ` is a phase map on `Ω_p ⊇`
`{Re z ≥ 0, Im z > 0, |z| > a}` (Lemma 6.3), has the Laplace representation of Lemma 6.5,
is real on `(a, ∞)` (`PhaseRealOnRay`) and interpolates the zeros, `ϱ_p(τ_n) = n` for large
`n` (`PhaseInterpolation`). -/
def PhaseContinuationStatement (p : ℝ) : Prop :=
  0 < p → ∀ (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    ZeroEnumeration φ τ → IsNormalizedPrimitive p φ W → CorrectionLimit p φ →
    ConformalImage p W → ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ,
      IsPhaseMap p W Υ ρ (phaseDomain p W) ∧
      {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ phaseDomain p W ∧
      LaplaceRepresentation p a ρ ∧ PhaseRealOnRay ρ a ∧ PhaseInterpolation ρ τ
```

### 2.7 The resonant case `2/p ∈ ℤ`

```lean
/-- The claim "when `2/p` is an integer, `K ≡ 0`" after (6.5): then `Re ϱ_p(iy) = 1/2 - 1/p`
exactly at every point `iy` of `Ω_p`, because `Υ_p` maps the line `Re w = 1/2 - 1/p ∈ ½ℤ`
into the line `Im w = π/2`, which contains `Ψ_p(iℝ₊)`. -/
def PhaseAxisResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ W Υ ρ : ℂ → ℂ,
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → IsPhaseMap p W Υ ρ (phaseDomain p W) →
    ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ phaseDomain p W → (ρ (y * I)).re = 1 / 2 - 1 / p

/-- Laplace representation with an entire, even density of exponential type at most `a`, real
on the real axis: the form of Lemma 6.5 when `K ≡ 0` (used for the last assertion of
Theorem 1.3). -/
def LaplaceEntire (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (∀ ξ, B (-ξ) = B ξ) ∧
    (∀ ξ, B (starRingEnd ℂ ξ) = starRingEnd ℂ (B ξ)) ∧
    (∀ ε > 0, ∃ C : ℝ, ∀ ξ : ℂ, ‖B ξ‖ ≤ C * Real.exp ((a + ε) * ‖ξ‖)) ∧
    ∀ z : ℂ, a < z.re →
      ρ z = z + 1 / 2 - 1 / p + ∫ ξ in Ioi (0 : ℝ), Complex.exp (-z * ξ) * B ξ

/-- An entire Laplace density gives the interface `LaplaceRepresentation`, with the same
kernel. -/
theorem LaplaceEntire.laplaceRepresentation {p a : ℝ} {ρ : ℂ → ℂ} (ha : 0 ≤ a)
    (h : LaplaceEntire p a ρ) : LaplaceRepresentation p a ρ := by
  ...

/-- Lemma 6.5 in the resonant case `2/p ∈ ℤ`: the density `B` can be taken entire of
exponential type at most `a` (and then `LaplaceEntire.laplaceRepresentation` gives the interface
`LaplaceRepresentation` with the same kernel). -/
def LaplaceRepresentationResonantStatement (p : ℝ) : Prop :=
  0 < p → (∃ N : ℕ, 2 / p = N) → ∀ φ W Υ : ℂ → ℂ, IsExtremal p φ → (∀ z, φ (-z) = φ z) →
    IsNormalizedPrimitive p φ W → CorrectionLimit p φ → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ →
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : ℂ → ℂ, IsPhaseMap p W Υ ρ (phaseDomain p W) ∧ LaplaceEntire p a ρ
```

**Sanity check, `p = 2`.**
- `Ψ_2 = Υ_2`, `Σ_2 = Δ_2` (Group C's `imageDomain_two`), `Ω_2 = ℍ` and `ϱ_2 = id`.
- `a_2 = 1/2`, since `Υ_2(x) = log sin πx - iπx` on `(0,1)`.
- Lemma 6.4 holds with zero errors. `PhaseSplitting 2 a id` holds with `ω = 0` and `c = 0`.
- `LaplaceRepresentation 2 a id` and `LaplaceEntire 2 a id` hold with `B = 0`.
- `2/2 = 1 ∈ ℕ`, and `Re ϱ_2(iy) = 0 = 1/2 - 1/2`.

All hypotheses of the statements are satisfiable there.

## 3. Dependencies

- **Interfaces:** `IsPhaseMap`, `PeriodicImage`, `ConformalImage`, `CorrectionLimit`,
  `LaplaceRepresentation`, `ImagAxisPhaseStatement` (eq. (4.4)).
- **Objects:** `shiftedMap`, `IsNormalizedPrimitive`, `IsPeriodicPrimitive`,
  `periodicDomain`, `imageDomain`.
- **`ImageDomain` (group C, imported):** `mem_periodicDomain_of_re_pos`, `isOpen_periodicDomain`.
- **`PeriodicMap` (same group):**
  - P12 quasi-periodicity, P13 the vertical lines, P14 monotonicity and P15 the expansion at
    `i∞` (for Lemma 6.4 and the resonant case);
  - P16 boundary arcs (for the real-axis behaviour of `ϱ_p`).
- **Other groups (as hypotheses):**
  - `Im Ψ_p(iy) = π/2`: eq. (4.4), the interface `ImagAxisPhaseStatement`, supplied by
    `imagAxisPhase_of_even` (Group C, `Uniqueness`, proved from the evenness of `|φ_p|`).
  - The point `a_p`: `TipPreimageStatement`, from Group C's `BoundaryArcStatement`
    (`n = 0`, `θ = π/2`).
  - Evenness of `φ_p`: Theorem 1.1 with Group A's `UniqueExtremal.even`.
  - `Im G_p > 0`: Group B `im_cauchyG_pos`.
  - `𝓜_p > 0`: Group A/B.
  - The boundary values of `Ψ_p` on `ℝ` (Group B `PowerIdentity`, Lemmas 3.4/3.5), for
    Lemma 6.3 and the real-axis behaviour.
- **External inputs** (to be added as hypotheses of the planned theorems):
  - `SchwarzReflectionInput` (shared, `PWExtremals.Inputs`), real-axis version. The imaginary-axis
    version is the rotation `z ↦ iz`. Mathlib lacks it; it is provable from Mathlib's Morera
    theorem on discs (`Complex.IsConservativeOn.isExactOn_ball`) with real effort.
  - Boundary correspondence for `Ψ_p⁻¹` and `Υ_p⁻¹`, i.e. continuity up to the boundary arcs,
    at the corners/channels, and properness at `∞`. Mathlib lacks Carathéodory's theorem. The
    concrete facts needed are listed in Q4 and Q6(a) below.
- **Mathlib theory needed but missing:**
  - Laurent expansions on annuli (Q6(f)). They can be replaced by Fourier coefficients on
    circles with `circleIntegral` and
    `Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable`.
  - Boundary limits of the Poisson integral on a line (Q6(d)), an elementary
    approximate-identity argument.

## 4. Detailed proof

Throughout `0 < p`. `Ψ = shiftedMap p W` with `Ψ' = 𝓜_p/G_p` on `ℍ`. `Υ` is a normalized
periodic primitive, and `ρ` a phase map on `Ω_p = phaseDomain p W`.

**Q1. `isPhaseMap_phaseMap`** — **proved**, with `Function.invFunOn_mem` and
`Function.invFunOn_eq`. `Ψ z ∈ Σ_p = Υ '' ℍ`.

**Q1'. `PhaseMapHolomorphicStatement`** *(formalizable now)*. Openness is `isOpen_phaseDomain`
(**proved**: `ContinuousOn.isOpen_inter_preimage`). For holomorphy, `Υ` is holomorphic and
injective on `ℍ` with `Υ' = pℓ_p/H_p ≠ 0`, so it is an open map
(`AnalyticOnNhd.is_constant_or_isOpen`) with a holomorphic local inverse
(`HasStrictDerivAt.to_localInverse`); on `Ω_p`, `ρ` coincides with `Υ⁻¹ ∘ Ψ` because `Υ` is
injective on `ℍ` and `ρ(Ω_p) ⊆ ℍ`.

**Q2. The right half-plane lies in `Σ_p`** — **proved** (`mem_periodicDomain_of_re_pos` in
`ImageDomain`). A pocket point has `Re w ≤ log sin(·) ≤ 0`.

**Q3. `p ≥ 3/2`** *(formalizable now)*.
1. `x ↦ Im Ψ(x + iy)` is strictly decreasing, because `Im Ψ' = Im(𝓜_p/G_p) < 0`. Use the same
   chain rule as `PeriodicMap` P14, with Group B's `im_ofReal_div_neg`.
2. So for `Re z ≥ 0`, `Im Ψ(z) ≤ Im Ψ(i Im z) = π/2`.
3. `Ψ(z) ∈ Δ_p` (`ConformalImage`) excludes `S_n^+` for `n ∈ ℕ`.
4. For `n < 0`, `S_n^+` needs `Im w > π(p|n| - 1) ≥ π(p - 1) ≥ π/2`, which is impossible.
5. Hence `Ψ(z) ∈ Σ_p`.

**Q4'. `TipPreimageStatement`** *(formalizable now given `BoundaryArcStatement`)*. Group C's
`BoundaryArcStatement` attains every arc point of `S_0^+`: take `θ = π/2 ∈ arcRange p 0` and
`arcPoint p 0 (π/2) = -iπ/2` (`arcPoint_pi_div_two` of `ImageDomain`); the point `x` it
returns lies in `(τ_0, τ_1) = (0, τ_1)`, so `a = x > 0`.

**Q4. Lemma 6.3** *(needs boundary correspondence)*.
1. The segment `S = {it : -π/2 < t ≤ π/2}` lies in `Δ_p`. Pocket points have `Re < 0` except
   the tips; the tip of `S_n^+` is at height `-pnπ - π/2 ≤ -π/2`, and the tips of `S_n^-` are
   above `π/2`. This part is formalizable now.
2. Let `γ(t) = Ψ⁻¹(it)`. Then `γ' = iG_p(γ)/𝓜_p`; the paper's display lacks the factor
   `1/𝓜_p`. Consequences:
   - `Re γ` is strictly decreasing, since `Im G > 0`;
   - `|γ|²` is strictly decreasing, because `y Re G_p(z) < x Im G_p(z)` for `x > 0`;
   - that inequality follows from
     `G_p(z) = z ∫ t²|φ|^p/|t-z|² dt - |z|² ∫ t|φ|^p/|t-z|² dt`, whose second integral is
     `> 0` for `Re z > 0` by evenness (pair `t` with `-t`, and use `|t - z| < |t + z|`).
   Formalizable now, given `Ψ⁻¹` holomorphic on `Δ_p` (inverse function theorem:
   `HasDerivAt.of_local_left_inverse`, open mapping `AnalyticOnNhd.is_constant_or_isOpen`).
3. `γ(t) → a_p` as `t → -π/2⁺`. This needs:
   - continuity of the boundary extension of `Ψ` on `ℝ \ Z(φ)` (Lemma 3.4);
   - uniqueness of the preimage of the tip (`θ_p` strictly monotone);
   - that the cluster set of `Ψ` at `∞` is `{∞}`.
   **Missing theory / input.**
4. From steps 2–3, `Ψ⁻¹(S) ⊂ {|z| < a_p}`.
5. Separation without the Jordan curve theorem. Inside `X = (Δ_p ∩ {Im w ≤ π/2}) \ S`, the set
   `L = {Re w < 0, -π/2 < Im w ≤ π/2} ∩ X` is relatively clopen. Its only possible exits are
   through `Re w = 0` (blocked by `S`) and `Im w = -π/2, Re w < 0` (inside `S_0^+`).
   `U = {Re z ≥ 0, Im z > 0, |z| > a_p}` is connected, and `Ψ(U) ⊂ X` by step 4 and Q3.1.
   `Ψ(U)` meets `X \ L`: take `iy₀ = γ(π/2)`, so `|y₀| < a_p` by step 2 and
   `Re Ψ(iy₀) = 0`. Since `y ↦ Re Ψ(iy)` is increasing (`(d/dy) Ψ(iy) = 𝓜_p/g(y) > 0`), any
   `y > a_p` gives `Re Ψ(iy) > 0`. No use of Lemma 5.2 is needed. Hence `Ψ(U) ⊂ X \ L`.
6. `X \ L ⊂ Σ_p`. A point of `X \ L` has `Re w > 0`, or `Im w < -π/2`. In the second case it
   avoids `S_n^+` for `n ≥ 0` (it is in `Δ_p`). For `n < 0`, `S_n^+ ∩ {Im < -π/2} ⊂ S_0^+`,
   because there `sin(v + π(1 + pn)) < sin(v + π)`. Formalizable now.

**Q5. Lemma 6.4** *(formalizable now given `PeriodicMap` P12–P15)*.
1. `Re G_p(iy) = -y² ∫ x|φ|^p/(x²+y²) dx = 0` by evenness (odd integrand;
   `integral_neg_eq_self`). So `G_p(iy) = i g(y)` with `g > 0` (Group B).
2. `(d/dy) Ψ(iy) = iΨ'(iy) = 𝓜_p/g(y) → pπ` (`CorrectionLimit`, `𝓜_p > 0`).
   `Re Ψ(iy) = Re Ψ(i) + ∫₁^y 𝓜_p/g` (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), and a
   Cesàro argument gives `Re Ψ(iy)/y → pπ`.
3. `Im Ψ(iy) = π/2` (hypothesis) and `Re Ψ(iy) > 0` eventually. By Q2, `iy ∈ Ω_p` eventually:
   first conjunct.
4. Put `ξ + iη = ρ(iy)`, so `Υ(ξ + iη) = Ψ(iy)`. Then `η → ∞`:
   - `Re Υ` is 1-periodic in `x` (P12) and increasing in `y` (P14);
   - so `Re Υ ≤ M(η₀) = max_{x∈[0,1]} Re Υ(x + iη₀)` on `{0 < Im ≤ η₀}`;
   - but `Re Υ(ρ(iy)) = Re Ψ(iy) → ∞`.
   The source does not justify this step.
5. P15 at `ξ + iη` with `η ≥ Y`:
   - imaginary parts give `(p-1)π/2 - pπξ = π/2 + O(e^{-2πη})`, i.e.
     `|ξ - (1/2 - 1/p)| ≤ C e^{-2πη}/(pπ)`; P15 is valid for every real `ξ`, so there is no
     ambiguity modulo 1;
   - real parts give `κ_p + pπη + O(e^{-2πη}) = Re Ψ(iy)`, so `η/y → 1`: third conjunct;
     `κ_p` disappears in the limit.
6. Eventually `η ≥ (1 - ε/2)y`, so `e^{-2πη} ≤ e^{-(2-ε)πy}`: second conjunct.

**Q6. (6.5)–(6.6)** *(conditional: Schwarz reflection, boundary correspondence, Laurent)*.
Fix `a = a_p`. By Lemma 6.3, `{Re z > a, Im z > 0} ∪ {it : t > a} ⊂ Ω_p`.
- **(a) Real-axis behaviour** (`PhaseRealBoundaryStatement`; *needs boundary correspondence*).
  - `ρ` extends continuously to `(a, ∞)` with real values, and `ρ(τ_n) = n`. The reasons:
    `Ψ` maps `(τ_n, τ_{n+1})` onto the arc of `S_n^+` with
    `θ ∈ (π/2(1 - min(1,p)), π/2(1 + min(1,p)))` (Lemma 3.5), and `Υ` maps `(n, n+1)` onto the
    same arc (P16).
  - This needs continuity of `Υ⁻¹` up to these arcs and at the corner/channel points. Along
    the arcs it follows from the analytic continuation of `Υ` across `(n, n+1)` with
    `Υ' ≠ 0`; at the corners it is the local analysis at the integers.
- **(b)** Schwarz reflection across `(a, ∞)` (*input*) gives `ρ(z̄) = conj ρ(z)` on
  `{Re z > 0, |z| > a}`.
- **(c)** `ω(t) = Re ρ(it) - 1/2 + 1/p` for `t > a`, extended evenly.
  - `ω` is continuous on `[a, ∞)`: `ia ∈ Ω_p` because `Re Ψ(ia) > 0` (Q4.2).
  - `|ω(t)| ≤ C_ε e^{-(2π-ε)t}`: Lemma 6.4 for large `t`, boundedness near `a`.
- **(d)** `K(z) = (2/π) ∫_{t>a} zω(t)/(z²+t²) dt` (formalizable now).
  - `K` is holomorphic off `{it : |t| ≥ a}`, `K(z̄) = conj K(z)`, and `K = O(1/|z|)`.
  - For `|y| > a`, `Re K(x+iy) → ω(y)` as `x → 0⁺` (Poisson kernel
    `(1/π) x/(x² + (y-t)²)`; approximate identity, *small missing lemma*).
- **(e)** `R = ρ - z - 1/2 + 1/p - K` is holomorphic on `{Re z > 0, |z| > a}` and continuous up
  to `{iy : |y| > a}` with `Re R = 0` there. Schwarz reflection across `iℝ` (*input*, rotated)
  extends it to `{|z| > a}` with `R(-z̄) = -conj R(z)`; also `R(z̄) = conj R(z)`.
- **(f)** Growth.
  - On `{Im z > 0, |z| > b}` (any `b > a`): `Im R ≥ -Im z - sup|Im K|`, because `Im ρ > 0`;
    in the second quadrant use `Im R(-z̄) = Im R(z)`.
  - Expand `R(z) = Σ_{n∈ℤ} d_n z^n` on `|z| > a`, with `d_n ∈ ℝ`. Then
    `Im R(re^{iθ}) = Σ_{n≥1}(d_n r^n - d_{-n} r^{-n}) sin nθ`.
  - Integrate against `sin nθ` on `[0,π]`. With `h = Im R + r sin θ + C ≥ 0` and
    `|sin nθ| ≤ n sin θ`, this gives `|d_n| r^n ≤ C_n(r+1)` for `n ≥ 2`, so `d_n = 0`.
  - `d_1 = lim R(iy)/(iy) = 0` by Lemma 6.4.
  - Then `R = o(|z|)`, and `OddLaurentStatement` gives (6.6) with summability for every
    `r > a`.
  - **Missing theory:** Laurent series on annuli, or the same computation with circle Fourier
    coefficients. This replaces the paper's argument.
- **(g)** Assemble: `PhaseSplitting p a ρ`.

**Q7. From (6.5)–(6.6) to Lemma 6.5** *(formalizable now)*.
- `laplaceCosineStatement` — **proved**: split `cos` into exponentials and use
  `integral_exp_mul_complex_Ioi` and `integrableOn_exp_mul_complex_Ioi`.
- `BorelLaplaceStatement`. Two routes:
  - induction on `n` with `MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul`, taking
    `u = ξ^{n+1}/(n+1)!` and `v = -e^{-zξ}/z`;
  - or the real case `Complex.integral_cpow_mul_exp_neg_mul_Ioi` (real `r > 0` only) plus the
    identity theorem in `z`.
- `OddLaurentStatement`.
  - `w ↦ R(1/w)` on `0 < |w| < 1/a` is `o(1/|w|)`, so
    `Complex.differentiableOn_update_limUnder_of_isLittleO` removes the singularity.
  - Taylor series on the disc (`DifferentiableOn.hasFPowerSeriesOnBall`).
  - Reality and parity of the coefficients: uniqueness of the series
    (`HasFPowerSeriesAt.eq_formalMultilinearSeries`) applied to `w ↦ conj R(conj(1/w))`
    and `w ↦ -conj R(-conj(1/w))`.
  - Absolute summability inside the radius.
- `OddBorelStatement`.
  - Summability gives `|c_k| ≤ C_r r^{2k+1}`, so `|oddBorel c ξ| ≤ C_r r cosh(r|ξ|)`.
  - Entire by `differentiableOn_tsum_of_summable_norm`; even by inspection.
  - Laplace termwise by `integral_tsum` with
    `Σ ∫ |c_k| ξ^{2k}/(2k)! e^{-Re z ξ} = Σ |c_k|/(Re z)^{2k+1} < ∞`, and
    `BorelLaplaceStatement`.
- `CosineTransformStatement`.
  - Holomorphy by `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, with
    `|ω(t) t sin(tξ)| ≤ C t e^{-(2π - ε - δ')t}`; evenness trivial.
  - Boundedness on `|Im ξ| ≤ δ`: `|cos(tξ)| ≤ e^{δt}`, and choose `ε = (2π - δ)/2`.
  - Laplace by `integral_integral_swap`, with `e^{-Re z ξ}|ω(t)|` integrable on
    `Ioi 0 × Ioi a`, and `laplaceCosineStatement`.
- `LaplaceFromSplittingStatement`.
  - Take `B = phaseCosineTransform a ω + oddBorel c` and
    `ρ' z = z + 1/2 - 1/p + ∫ e^{-zξ} B`.
  - `B` is real on `ℝ` (`Complex.conj_tsum`, `integral_conj`).
  - Bounds: the first summand is bounded, the second is `≤ C e^{(a+ε)(|Re ξ| + δ)}` (`a ≥ 0`).
  - The Laplace integral splits (`integral_add`), and agrees with `ρ` on
    `{Im > 0, Re > a}` by `PhaseSplitting`.

**Q8. Lemma 6.5 and the package** *(conditional on Q4, Q6)*.
1. Define `ρ̃ z = if z ∈ Ω_p then phaseMap p W Υ z else ρ' z`.
   - `IsPhaseMap` holds by Q1.
   - For `Re z > a`: if `Im z > 0` then `z ∈ Ω_p` and `phaseMap = ρ'` (Q7); otherwise
     `ρ̃ = ρ'` by definition. Hence `LaplaceRepresentation p a ρ̃`.
2. Reality on `(a, ∞)`: the Laplace integral of a real kernel at real `x` is real; this is the
   proved `LaplaceRepresentation.phaseRealOnRay`.
3. `ρ̃(τ_n) = n`: continuity of `ρ'` at `τ_n` and Q6(a).

**Q9. Resonant case** *(formalizable now given P12–P14)*.
1. `Im Υ(k/2 + iη) = (p-1)π/2 - kpπ/2` for `k ∈ ℤ`, by P13 and P12.
2. If `2/p = N ∈ ℕ`, then `1/2 - 1/p = (1 - N)/2 ∈ ½ℤ` and `Im Υ((1-N)/2 + iη) = π/2`.
3. `Im Υ(ρ(iy)) = Im Ψ(iy) = π/2` and P14 (strict monotonicity in `x`) give
   `Re ρ(iy) = 1/2 - 1/p`.
4. Hence `ω ≡ 0`, `K ≡ 0` and `B = oddBorel c` is entire of exponential type `≤ a`
   (`OddBorelStatement`), even, and real on `ℝ` (real coefficients `c_k`), which is
   `LaplaceEntire p a ρ`. `LaplaceEntire.laplaceRepresentation` (**proved**) then gives the
   interface with the same kernel.

**Q10. `PhaseQuadrantAsymptoticStatement`** *(gap of the source; conditional on Q6)*. On
`{Re z ≥ 0, Im z > 0, |z| > a_p}` (inside `Ω_p` by Lemma 6.3) use (6.5) in the form valid up to
the imaginary axis, `ϱ_p = z + 1/2 - 1/p + K + R`:
1. `R = Σ c_k z^{-2k-1}` is `O(1/|z|)` with `R' = O(1/|z|²)` for `|z| ≥ R₀ > a_p` (Q6(f)).
2. `K(z) = (1/π) ∫_{|t|>a_p} ω(t)/(z - it) dt` is a Cauchy integral along the imaginary axis.
   Its density `ω` is real-analytic on `(a_p, ∞)` (since `it ∈ Ω_p` and `ϱ_p` is holomorphic
   there) and `O(e^{-(2-ε)πt})` (Lemma 6.4). Split `ω = ω χ_{|t - y| < 1} + ω χ_{|t - y| ≥ 1}`
   for `z = x + iy`: the far part is `O(1/|z|)` with derivative `O(1/|z|²)`; the near part has
   boundary values `ω(y) + PV` (Plemelj) bounded by `C sup_{|t-y|<2} (|ω| + |ω'|)`, which is
   exponentially small in `y`. Both bounds are uniform up to `x = 0⁺`.
3. Hence `|ϱ_p - z - 1/2 + 1/p| ≤ C/|z|` and `|ϱ_p' - 1| ≤ C/|z|` there. In particular
   `Im ϱ_p(iy) = y + O(1/y)`, the input of the contour bound of §8 (`Positivity`, §4.4).
Missing theory: boundary behaviour of Cauchy integrals (Plemelj–Privalov) on a line, as in
Q6(d).

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `isPhaseMap_phaseMap`, `laplaceCosineStatement`, `isOpen_phaseDomain`, `LaplaceRepresentation.phaseRealOnRay`, `LaplaceEntire.laplaceRepresentation` | **proved** | — |
| `PhaseMapHolomorphicStatement` (Q1') | now | medium (inverse function theorem) |
| `TipPreimageStatement` (Q4') | now, given `BoundaryArcStatement` | easy |
| `PhaseDomainThreeHalvesStatement` (Q3) | now | easy–medium |
| `PhaseDistortionStatement` (Q5) | now, given `PeriodicMap` P12–P15 | medium |
| `PhaseAxisResonantStatement` (Q9) | now, given P12–P14 | easy |
| `BorelLaplaceStatement`, `OddBorelStatement`, `CosineTransformStatement`, `OddLaurentStatement`, `LaplaceFromSplittingStatement` (Q7) | now | medium each |
| `PhaseDomainQuadrantStatement` (Q4) | conditional (boundary correspondence for `Ψ_p`) | hard |
| `PhaseRealBoundaryStatement` (Q6(a)) | conditional (boundary correspondence for `Υ_p⁻¹`, `PeriodicBoundaryArcStatement`, Lemma 3.5) | hard |
| `PhaseSplittingStatement` (Q6) | conditional (Schwarz reflection ×2, boundary correspondence, Laurent) | hard |
| `LaplaceRepresentationStatement`, `PhaseContinuationStatement`, `LaplaceRepresentationResonantStatement` (Q8) | conditional on the above and `TipPreimageStatement` | easy given them |
| `PhaseQuadrantAsymptoticStatement` (Q10) | conditional (gap of the source; Cauchy integrals up to the contour) | hard |

Planned signatures of the conditional theorems:

```lean
theorem phaseSplitting (hS : SchwarzReflectionInput) (hQ : ∀ p, PhaseDomainQuadrantStatement p)
    (hB : ∀ p, PhaseRealBoundaryStatement p) (p : ℝ) : PhaseSplittingStatement p
theorem laplaceRepresentation (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (p : ℝ) : LaplaceRepresentationStatement p
theorem phaseContinuation (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (p : ℝ) : PhaseContinuationStatement p
theorem laplaceRepresentationResonant (hS : SchwarzReflectionInput)
    (hQ : ∀ p, PhaseDomainQuadrantStatement p) (hB : ∀ p, PhaseRealBoundaryStatement p)
    (hT : ∀ p, TipPreimageStatement p) (hR : ∀ p, PhaseAxisResonantStatement p) (p : ℝ) :
    LaplaceRepresentationResonantStatement p
```

`LaplaceRepresentationStatement` and `PhaseContinuationStatement` cannot be proved without the
existence of `a_p`, hence the hypothesis `TipPreimageStatement` (review D, R6). With the
`PeriodicMap` statements these discharge `PhaseContinuationStatement`. Q4.3 and Q6(a) are the
only places where boundary correspondence enters. Also missing from Mathlib (noted in §3): the
boundary limits of the Poisson integral on a line (Q6(d)) and the Laurent/Fourier coefficient
machinery (Q6(f)).

## 6. Source issues

1. **Error** (tex 982): `Ω_p` is "those `z` in `ℍ` such that `Ψ_p(z)` is in `Δ_p`", which is
   all of `ℍ`. It should read `Σ_p`.
2. **Lemma 6.3** (tex 983–992).
   - `a_p` is defined by `Ψ_p(a_p) = -iπ/2` with `Ψ_p` defined on `ℍ` only; this means the
     boundary value (Lemma 3.4), with `a_p ∈ (0, τ_1)` unique by monotonicity of `θ_p`.
   - The open set `Ω_+` is superfluous; the content is the inclusion.
   - **Typos:** `z(t) = a + i∫G_p(Ψ_p⁻¹(is)) ds` lacks the factor `1/𝓜_p`; `z(iπ/2)` should
     be `z(π/2)`.
   - "`Ψ_p⁻¹((0,∞))` lies in `Ω_p`" is unclear. What is needed is that the part of the
     quadrant outside the disc is mapped into `{Re w > 0} ∪ {Im w < -π/2}`, which lies in
     `Σ_p` (Q4.5–6).
   - **Gap:** `γ(t) → a_p` needs a boundary-correspondence argument.
3. **Gap** (tex 993–995): "`ϱ_p` is real on the real line and extends analytically across
   `x ≥ a_p`" needs the boundary correspondence of `Υ_p⁻¹` along the arcs and at the
   corners/channels, which gives `ϱ_p(τ_n) = n`. Neither this nor `ϱ_p(τ_n) = n` (abstract)
   is argued in §6.
4. **Typos** (tex 998–999):
   - `O(e^{-(2-ε)|y|})` should be `O(e^{-(2-ε)π|y|})`;
   - stray parenthesis in `(i(y + o(|y|))`;
   - before reflection only `y → +∞` makes sense.
5. **Proof of Lemma 6.4** (tex 1002–1006).
   - **Clarification:** `Ψ_p(iy) = iπ/2 + pπy + o(y)` uses `Re G_p(iy) = 0` (evenness) besides
     Lemma 5.2, and needs `Im Ψ_p(iy) = π/2` exactly (4.4) for the exponentially small error.
   - **Error, harmless:** the expansion of `Υ_p` lacks the real constant
     `κ_p = log(π²/(2^p ℓ_p))`; see the `PeriodicMap` guide.
   - **Gap:** `η = Im ϱ_p(iy) → ∞` is used but not shown. It follows from the monotonicity of
     `Re Υ_p` in `Im` and the 1-periodicity of `Re Υ_p`.
6. **Typos** (tex 1008):
   - `ω(t) = Re ϱ_p(iy) - …` should be `Re ϱ_p(it) - …`;
   - `ω` must be extended evenly (`ω(-t) = ω(t)`, from `ϱ_p(z̄) = conj ϱ_p(z)`); the evenness
     is used at tex 1026.
7. **Typo** (tex 1010): "continuous function on `ℍ ∪ {iy : |y| > a}`" should read
   `{Re z > 0} ∪ {iy : |y| > a}`. That `Re K(iy) = ω(y)` (Poisson kernel) should be stated.
8. **Sign error** (tex 1011): `Re(ϱ_p(iy) + 1/2 - 1/p - K(iy)) = 0` should be
   `Re(ϱ_p(iy) - 1/2 + 1/p - K(iy)) = 0`. "`ϱ_p - K` extends … by Schwarz reflection" should
   be `ϱ_p - z - 1/2 + 1/p - K`, the function with vanishing real part on `iℝ`.
9. **Clarification** (tex 1012), "`R ≡ 0` when `p ≥ 3/2`" (corrected after review D, R13). As
   written (`K` cut off at `|t| > a_p`), `R ≡ 0` fails for `p ≥ 3/2`, `p ≠ 2`: it would force
   `Re ϱ_p(iy) = 1/2 - 1/p` on `(0, a_p)`, whereas `ϱ_p(iy) → 0` as `y → 0⁺`. The intended
   statement holds with cutoff `0`, which is allowed for `p ≥ 3/2` because the whole quadrant
   lies in `Ω_p`. The even extension of `ω` is then continuous and Hölder at `0`
   (`ω(0) = 1/p - 1/2`, since `ϱ_p(iy) → 0`), so `K₀` is bounded near `0` (a Cauchy integral has
   logarithmic singularities only where its density jumps). `R₀` is then entire, `o(|z|)`, real
   on `ℝ` and imaginary on `iℝ`, hence `0`. Suggested text: "when `p ≥ 3/2` we may take
   `a_p = 0` in the definition of `ω` and `K`, and then `R ≡ 0`". Not used later; no Lean
   statement asserts `R ≡ 0`.
   "`K ≡ 0` when `2/p ∈ ℤ`" is true but deserves its one-line proof (Q9), since Theorem 1.3
   uses it (tex 1160); that proof uses (8.1) and `Im Υ_p(1/2 + iy) = -π/2`, which are proved
   in §6.1 but displayed only in §8.
10. **Gap** (tex 1014). The proof of `R = o(|z|)` is sketchy: "maps the half-plane `Re z > a_p`
    into another half-plane"; "Hurwitz" should be "Herglotz". A rigorous replacement is
    Q6(f): positivity of `Im ϱ_p` plus Laurent coefficient bounds (`|sin nθ| ≤ n sin θ`) give
    `d_n = 0` for `n ≥ 2`, and Lemma 6.4 gives `d_1 = 0`.
11. **Typo** (tex 1016): "Laurent expansion about `0`" should be "about `∞`" (in
    `|z| > a_p`). "Purely imaginary on the imaginary axis" should be stated as the reflection
    `R(-z̄) = -conj R(z)`.
12. **Typos** (tex 1024–1027): the Fubini display drops the factor `2/π`. It should be
    `K(z) = (2/π) ∫_{t>a_p} ω(t)(∫₀^∞ e^{-zξ} cos(tξ) dξ) dt`, so
    `B_K(ξ) = (2/π) ∫_{t>a_p} ω(t) cos(tξ) dt`. Also `a` should be `a_p`.
13. **Clarification** (tex 1028): analyticity of `B_K` in `|Im ξ| < 2π` uses
    `ω(t) = O(e^{-(2-ε)πt})` for every `ε > 0`, i.e. Lemma 6.4.
14. **Error** (tex 1037): "`R` is an entire function of exponential type at most `a_p`" should
    be: the Borel transform `Σ c_k ξ^{2k}/(2k)!` of `R` is entire of exponential type at most
    `a_p`, since `limsup |c_k|^{1/(2k)} ≤ a_p`. `R` itself is a Laurent series at `∞`.
15. **Clarification** (Lemma 6.5, tex 1032–1035).
    - `B` should also be stated real on `ℝ` (used in Lemma 7.1). The condition
      `∀ ξ, B (conj ξ) = conj (B ξ)` is now part of the interface `LaplaceRepresentation`.
    - `|B(ξ)| ≤ C_ε e^{(a_p+ε)|ξ|}` is meant on closed substrips, where it is equivalent to
      `e^{(a_p+ε)|Re ξ|}`.
    - (6.7) holds for the analytic continuation of `ϱ_p`; `ϱ_p` itself is defined on
      `Ω_p ⊂ ℍ`.
16. **Gap, downstream** (tex 1311, §8): `|J_p(z)| ≤ C e^{-π Im z}` in the closed first quadrant
    "by Lemma 6.5" goes beyond `Re z > a_p`. The strip `0 ≤ Re z ≤ a_p` needs the uniform
    asymptotics `PhaseQuadrantAsymptoticStatement` (Q10), which the source does not state.
17. **Interface remark**: `LaplaceRepresentation p a ρ` constrains `ρ` on all of `Re z > a`,
    including `Im z ≤ 0`, while `IsPhaseMap` constrains `ρ` only on `Ω ⊂ ℍ`. So
    `∀ ρ, IsPhaseMap … ρ Ω → LaplaceRepresentation p a ρ` is false (take `ρ = invFunOn …`).
    The statements here are existential in `ρ`, which is the correct form for downstream use.
