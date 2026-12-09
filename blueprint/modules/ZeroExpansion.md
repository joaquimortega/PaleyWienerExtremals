# Module `ZeroExpansion`: the zero expansion and its domain of convergence

Lean file: `PWExtremals/ZeroExpansion.lean` (imports `PWExtremals.Interfaces` and
`PWExtremals.PhaseMap`, the latter for `PhaseInterpolation`, `PeriodicBoundaryArcStatement` and,
through it, the pocket geometry of `ImageDomain`).

## 1. Source

- Theorem 1.4 (`thm:radius`), tex lines 191–200, with equation (1.8) (`eq:zero-expansion`,
  line 195). The abstract (lines 80–92) gives the radius as `2/(N - 1)` with `N = 2/p`, which
  equals `2p/(2 - p)`.
- Section 9 (`sec:zeros`), tex lines 1320–1336:
  - the integer case `2/p = N ≥ 2`, the map `μ_p = Ψ_p⁻¹ ∘ Υ_p(· - 1/p + 1/2)` and its
    Herglotz representation (lines 1321–1330);
  - the non-integer case: expansion by integration by parts in Lemma 6.5 (`lem:Laplace`,
    line 1032), and the radius-0 argument "by lack of symmetry" (lines 1332–1335).
- Used from elsewhere: Lemma 6.5 (interface `LaplaceRepresentation`), the symmetry (4.4)
  (`eq:L-axis`, line 722: `Im Ψ_p(iy) = π/2`), Theorem 3.6 (`ConformalImage`), the periodic
  analogue (`PeriodicImage`), the remark "`Σ_p ⊆ Δ_p` iff `2/p ∈ ℤ`" (line 978, Group C) and
  Lemma 6.3 (the unlabeled lemma at line 983: `{x ≥ 0, y > 0, |z| > a_p} ⊆ Ω_+ ⊆ Ω_p`).

## 2. Statements

### Theorem 1.4

Write `s_n = n + 1/p - 1/2` (`referenceZero p n`). Equation (1.8) says that for every `N ≥ 0`,
`τ_n = s_n - ∑_{j=0}^{N} a_j s_n^{-2j-1} + O(n^{-2N-3})`.

```lean
def oddExpansionPartial (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  s - ∑ j ∈ Finset.range (N + 1), a j * s⁻¹ ^ (2 * j + 1)

def HasZeroExpansion (p : ℝ) (τ : ℕ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (fun n : ℕ ↦ τ n - oddExpansionPartial a N (referenceZero p n)) =O[atTop]
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (2 * N + 3))
```

Theorem 1.4, corrected (see §6): the coefficients exist and are unique; if `2/p ∉ ℤ` the
series `∑ a_j w^{2j+1}` has radius 0, written as "no `r > 0` makes `∑ |a_j| r^{2j+1}`
converge"; if `p = 2` all `a_j` vanish; if `2/p = N ≥ 2` then every `a_j > 0` and the series
converges exactly on the closed disc `|w| ≤ 2p/(2 - p)`. Since `a_j > 0`, convergence on the
circle is absolute, and divergence outside is the non-summability for every `r > 2p/(2-p)`.
The case `N = 1` is separate because `2 * p / (2 - p)` evaluates to `0` at `p = 2` in Lean.

```lean
def ZeroExpansionStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, ∀ τ : ℕ → ℝ, IsExtremal p φ → ZeroEnumeration φ τ →
    (∃! a : ℕ → ℝ, HasZeroExpansion p τ a) ∧
    ∀ a : ℕ → ℝ, HasZeroExpansion p τ a →
      ((∀ N : ℕ, 2 / p ≠ N) →
        ∀ r : ℝ, 0 < r → ¬ Summable (fun j : ℕ ↦ |a j| * r ^ (2 * j + 1))) ∧
      (2 / p = 1 → a = 0) ∧
      (∀ N : ℕ, 2 ≤ N → 2 / p = N →
        (∀ j, 0 < a j) ∧
        Summable (fun j : ℕ ↦ a j * (2 * p / (2 - p)) ^ (2 * j + 1)) ∧
        ∀ r : ℝ, 2 * p / (2 - p) < r → ¬ Summable (fun j : ℕ ↦ a j * r ^ (2 * j + 1)))
```

The sanity case is `p = 2`: there `τ_n = n = s_n`, `a = 0` satisfies (1.8) exactly, and the
other clauses are vacuous.

### Integer case `2/p = N`

Here `c = 1/p - 1/2 = (N - 1)/2` and `1/c = 2p/(2 - p)`. The coefficients are the even
moments `a_j = π⁻¹ ∫_{-c}^{c} x^{2j} m(x) dx` of `m = Im μ_p(· + i0)`.

```lean
def herglotzHalfWidth (p : ℝ) : ℝ := 1 / p - 1 / 2

def herglotzCoeff (c : ℝ) (m : ℝ → ℝ) (j : ℕ) : ℝ :=
  1 / Real.pi * ∫ x in (-c)..c, x ^ (2 * j) * m x
```

The Herglotz data: `m` is continuous on `[-c, c]`, even, and positive on `(-c, c)`, and
`τ_n = s_n + π⁻¹ ∫_{-c}^{c} m(x)/(x - s_n) dx` for `n ≥ 1`. This is the paper's first
(correct) form of the Herglotz representation, evaluated at `z = s_n`, where
`μ_p(s_n) = τ_n`. At `p = 2` it holds with `c = 0` and `m = 0`.

```lean
structure HerglotzZeroData (p : ℝ) (τ : ℕ → ℝ) (m : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn m (Icc (-herglotzHalfWidth p) (herglotzHalfWidth p))
  even : ∀ x : ℝ, m (-x) = m x
  pos : ∀ x ∈ Ioo (-herglotzHalfWidth p) (herglotzHalfWidth p), 0 < m x
  eq : ∀ n : ℕ, 1 ≤ n → τ n = referenceZero p n +
    1 / Real.pi * ∫ x in (-herglotzHalfWidth p)..(herglotzHalfWidth p),
      m x / (x - referenceZero p n)
```

Derived input (the content of §9, integer case), its external inputs, and the
boundary-circle gap:

The Herglotz–Nevanlinna representation is the shared external input
`HerglotzRepresentationInput` (`PWExtremals/Inputs.lean`); the local copy
`NevanlinnaRepresentationInput`, with the same body, was removed at the consolidation.
`HasBoundaryCorrespondence` is now defined in `Interfaces` (moved from this module after
review F, RC1; suppliers: `ShiftedMapBoundaryCorrespondenceStatement` in `ConformalImage` for
`Ψ_p`, `PeriodicBoundaryCorrespondenceStatement` in `PeriodicMap` for `Υ_p`). It is listed below
for reference. The Stieltjes inversion formula is the shared input `StieltjesInversionInput`
(`Inputs`, added after review F, RC4).

```lean
def HasBoundaryCorrespondence (F : ℂ → ℂ) : Prop :=
  ∀ (x : ℝ) (w : ℂ), Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 w) →
    ∀ z : ℕ → ℂ, (∀ k, z k ∈ upperHalfPlane) →
      Tendsto (fun k ↦ F (z k)) atTop (𝓝 w) → Tendsto z atTop (𝓝 (x : ℂ))
```

```lean
def IntegerCaseHerglotzStatement (p : ℝ) : Prop :=
  ∀ (φ W Υ : ℂ → ℂ) (τ : ℕ → ℝ), 0 < p → (∃ N : ℕ, 2 / p = N) →
    IsExtremal p φ → UniqueExtremal p → ZeroEnumeration φ τ →
    IsNormalizedPrimitive p φ W → ConformalImage p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → periodicDomain p ⊆ imageDomain p →
    HasBoundaryCorrespondence (shiftedMap p W) → HasBoundaryCorrespondence Υ →
    PeriodicBoundaryArcStatement p → HerglotzRepresentationInput → SchwarzReflectionInput →
    StieltjesInversionInput →
    ∃ m : ℝ → ℝ, HerglotzZeroData p τ m

def EndpointIntegrabilityStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, ∀ τ : ℕ → ℝ, ∀ m : ℝ → ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) →
    IsExtremal p φ → ZeroEnumeration φ τ → HerglotzZeroData p τ m →
      IntegrableOn (fun x ↦ m x / (herglotzHalfWidth p - x))
        (Ioo (-herglotzHalfWidth p) (herglotzHalfWidth p))
```

`IntegerCaseHerglotzStatement` is a derived statement, not a literature input, and the integer
case of Theorem 1.4 is conditional on it (recorded in the ledger). After review F (RC4) its type
lists Schwarz reflection (`SchwarzReflectionInput`), the Stieltjes inversion formula
(`StieltjesInversionInput`) and the boundary arcs of `Υ_p` (`PeriodicBoundaryArcStatement` of
`PeriodicMap`), besides the Herglotz representation and both boundary correspondences. The
hypothesis list is still **open**: two ingredients of §4.2 are not hypotheses yet,
- the boundary identity `μ_p(s_n) = τ_n` for **every** `n ≥ 1` (§4.2, step 7: corners for
  `p < 1`, prime ends at `u = -∞` for `p = 1`; `PhaseInterpolation` gives `ϱ_p(τ_n) = n` only for
  large `n`, and no statement gives the limit of `Υ_p` at an integer), and
- the normalization `μ_p(z) - z → 0` (§4.2, step 6; from Lemma 6.5 or from the oddness of step 5).

Real-variable statements, both formalizable now:

```lean
def HerglotzExpansionStatement : Prop :=
  ∀ p : ℝ, ∀ τ : ℕ → ℝ, ∀ m : ℝ → ℝ, 0 < p → p ≤ 2 → HerglotzZeroData p τ m →
    HasZeroExpansion p τ (herglotzCoeff (herglotzHalfWidth p) m)

def HerglotzRadiusStatement : Prop :=
  ∀ c : ℝ, ∀ m : ℝ → ℝ, 0 < c → ContinuousOn m (Icc (-c) c) → (∀ x, m (-x) = m x) →
    (∀ x ∈ Ioo (-c) c, 0 < m x) →
    (∀ r : ℝ, 0 ≤ r → r < 1 / c →
      Summable (fun j : ℕ ↦ herglotzCoeff c m j * r ^ (2 * j + 1))) ∧
    (∀ r : ℝ, 1 / c < r → ¬ Summable (fun j : ℕ ↦ herglotzCoeff c m j * r ^ (2 * j + 1))) ∧
    (Summable (fun j : ℕ ↦ herglotzCoeff c m j * (1 / c) ^ (2 * j + 1)) ↔
      IntegrableOn (fun x ↦ m x / (c - x)) (Ioo (-c) c))
```

### Non-integer case

The predicates `PhaseInterpolation ρ τ` (`ϱ_p(τ_n) = n` for large `n`) and `PhaseRealOnRay ρ a`
(`ϱ_p` real on `(a, ∞)`) moved to `PhaseMap` at the consolidation, where
`PhaseContinuationStatement` supplies them; they keep their names and bodies. After review F
(RC14) the statements below no longer take `PhaseRealOnRay ρ a`: it follows from the reality of
the kernel in `LaplaceRepresentation p a ρ` (`LaplaceRepresentation.phaseRealOnRay`, proved in
`PhaseMap`).

```lean
def NotAnalyticAtInfinity (p a : ℝ) (ρ : ℂ → ℂ) : Prop :=
  ¬ ∃ (R : ℝ) (ℓ : ℕ → ℂ), 0 < R ∧ Summable (fun k : ℕ ↦ ‖ℓ k‖ * R⁻¹ ^ (k + 1)) ∧
    ∀ x : ℝ, max a R < x →
      ρ (x : ℂ) = x + 1 / 2 - 1 / p + ∑' k : ℕ, ℓ k * (x : ℂ)⁻¹ ^ (k + 1)
```

```lean
def LaplaceExpansionStatement : Prop :=
  ∀ p a : ℝ, ∀ ρ : ℂ → ℂ, ∀ τ : ℕ → ℝ, 0 < p → LaplaceRepresentation p a ρ →
    PhaseInterpolation ρ τ → Tendsto τ atTop atTop → ∃ c : ℕ → ℝ, HasZeroExpansion p τ c

def LaplaceRadiusStatement : Prop :=
  ∀ p a : ℝ, ∀ ρ : ℂ → ℂ, ∀ τ : ℕ → ℝ, 0 < p → LaplaceRepresentation p a ρ →
    PhaseInterpolation ρ τ → Tendsto τ atTop atTop →
    NotAnalyticAtInfinity p a ρ → ∀ c : ℕ → ℝ, HasZeroExpansion p τ c →
      ∀ r : ℝ, 0 < r → ¬ Summable (fun j : ℕ ↦ |c j| * r ^ (2 * j + 1))

def PhaseNotAnalyticStatement (p : ℝ) : Prop :=
  ∀ (φ W Υ ρ : ℂ → ℂ) (Ω : Set ℂ) (a : ℝ), 0 < p → (∀ N : ℕ, 2 / p ≠ N) →
    IsExtremal p φ → IsNormalizedPrimitive p φ W → ConformalImage p W →
    ImagAxisPhaseStatement p W →
    IsPeriodicPrimitive p Υ → PeriodicImage p Υ → IsPhaseMap p W Υ ρ Ω →
    {z : ℂ | 0 ≤ z.re ∧ 0 < z.im ∧ a < ‖z‖} ⊆ Ω →
    LaplaceRepresentation p a ρ → NotAnalyticAtInfinity p a ρ
```

### Proved in the scaffold (namespace `PWExtremals.ZeroExpansion`)

```lean
theorem eventually_referenceZero_pos (p : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < referenceZero p n := by
  ...

theorem inv_isBigO_inv_referenceZero (p : ℝ) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹) =O[atTop] (fun n : ℕ ↦ (referenceZero p n)⁻¹) := by
  ...

theorem inv_pow_add_two_isLittleO (k : ℕ) :
    (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (k + 2)) =o[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ k) := by
  ...
```

```lean
theorem hasZeroExpansion_unique {p : ℝ} {τ a b : ℕ → ℝ} (ha : HasZeroExpansion p τ a)
    (hb : HasZeroExpansion p τ b) : a = b := by
  ...
```

```lean
theorem herglotzCoeff_pos {c : ℝ} (hc : 0 < c) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc (-c) c))
    (hpos : ∀ x ∈ Ioo (-c) c, 0 < m x) (j : ℕ) : 0 < herglotzCoeff c m j := by
  ...
```

The former helper `neg_pi_div_two_mul_I_notMem_periodicDomain` was removed (review C, R1): the
tip `-iπ/2` of `S_0^+` is `tip_mem_pocketPlus p 0` of `ImageDomain`, used inline.

```lean
theorem exists_int_of_periodicDomain_symm {p : ℝ} (hp : p ≠ 0)
    (h : ∀ w ∈ periodicDomain p, (starRingEnd ℂ w + (Real.pi : ℂ) * I) ∈ periodicDomain p) :
    ∃ n : ℤ, 2 / p = n := by
  ...
```

## 3. Dependencies

| Result | Uses |
| --- | --- |
| `hasZeroExpansion_unique` (proved) | none |
| `herglotzCoeff_pos` (proved) | none |
| `exists_int_of_periodicDomain_symm` (proved) | `periodicDomain`, `pocketPlus` (Objects), `tip_mem_pocketPlus`, `mem_periodicDomain` (`ImageDomain`) |
| `HerglotzExpansionStatement` | none (finite geometric sums) |
| `HerglotzRadiusStatement` | none (moments, monotone convergence) |
| `IntegerCaseHerglotzStatement` | in its type: `ConformalImage` (Group C, Theorem 3.6), `PeriodicImage` (Group D), `Σ_p ⊆ Δ_p` (Group C, `periodicDomain_subset_imageDomain_iff`), `HasBoundaryCorrespondence` for `Ψ_p` and `Υ_p` (Carathéodory-type; `ShiftedMapBoundaryCorrespondenceStatement`, `PeriodicBoundaryCorrespondenceStatement`, both planned), `PeriodicBoundaryArcStatement` (Group D), the shared external inputs `HerglotzRepresentationInput` ([Teschl, 2nd ed., Thm 3.20]), `SchwarzReflectionInput` and `StieltjesInversionInput`. Not in its type (list open): the boundary identity `μ_p(s_n) = τ_n` for every `n ≥ 1` and the normalization `μ_p(z) - z → 0` |
| `EndpointIntegrabilityStatement` | local expansions of `H_p` near `0` (Lemma 3.2 analogue for `H_p`, Group B/D) and the boundary regularity of `Ψ_p⁻¹` on the smooth arc `∂S_0^+` |
| `LaplaceExpansionStatement` | `LaplaceRepresentation` (interface, Group D; with a real kernel `B`, which gives `PhaseRealOnRay` by `LaplaceRepresentation.phaseRealOnRay`), `PhaseInterpolation` (defined in `PhaseMap`, imported); both, together with the quadrant inclusion, are supplied by `PhaseContinuationStatement` in `PhaseMap` (Group D), in the same format; `Tendsto τ atTop atTop` by `ZeroEnumeration.tendsto_atTop` (`SimpleZeros`) |
| `LaplaceRadiusStatement` | the same, `NotAnalyticAtInfinity`, `hasZeroExpansion_unique` |
| `PhaseNotAnalyticStatement` | `IsNormalizedPrimitive`, `ConformalImage`, `IsPeriodicPrimitive`, `PeriodicImage`, `IsPhaseMap`, `LaplaceRepresentation`, `ImagAxisPhaseStatement` (interfaces; the last is (4.4), supplied by `imagAxisPhase_of_even` of `Uniqueness`), `exists_int_of_periodicDomain_symm` |
| `ZeroExpansionStatement` | all of the above: integer case from `IntegerCaseHerglotzStatement`, `EndpointIntegrabilityStatement`, `HerglotzExpansionStatement`, `HerglotzRadiusStatement`; non-integer case from `LaplaceExpansionStatement`, `LaplaceRadiusStatement`, `PhaseNotAnalyticStatement`; uniqueness from `hasZeroExpansion_unique` |

The pre-consolidation README listed `ImageDomain` (`Σ_p ⊆ Δ_p ↔ 2/p ∈ ℤ`) as a dependency (it
is now imported indirectly, through `PhaseMap`). The proof of
`IntegerCaseHerglotzStatement` needs the direction `2/p ∈ ℤ → Σ_p ⊆ Δ_p` and the pocket
identity. The radius-0 argument needs the converse of a different statement: symmetry of
`Σ_p` about `v = π/2` forces `2/p ∈ ℤ`. That converse is proved here, with no dependency on
Group C.

## 4. Detailed proof

### 4.1 Uniqueness (proved: `hasZeroExpansion_unique`)

Let `a` and `b` both satisfy (1.8). By strong induction on `k`, assume `a_j = b_j` for
`j < k`. Subtracting the two expansions with `N = k` gives
`(a_k - b_k) s_n^{-2k-1} = O(n^{-2k-3})`. Moreover `n⁻¹ = O(s_n⁻¹)` (`s_n ≤ 2n` eventually) and
`n^{-2k-3} = o(n^{-2k-1})`. Hence `(a_k - b_k) s_n^{-2k-1} = o(s_n^{-2k-1})`, and
`isLittleO_const_mul_left_iff` together with `isLittleO_irrefl` (`s_n ≠ 0` eventually) give
`a_k = b_k`. *Formalizable now; done.* The argument is elementary, as the task anticipated:
the identity theorem the paper mentions is not needed.

### 4.2 Integer case: Herglotz data (`IntegerCaseHerglotzStatement`, derived input)

Let `2/p = N ≥ 2` and `c = (N - 1)/2`.

1. *Pocket identity.* `S_n^- = S_{-N-n}^+`: the `v`-ranges and profiles coincide because
   `π(1 + pn) = -π(1 + p(-N-n))` when `pN = 2`. Group C has proved it
   (`pocketMinus_eq_pocketPlus` in `ImageDomain`), together with
   `periodicDomain_subset_imageDomain_iff`. Hence
   `Δ_p = ℂ ∖ (⋃_{n ≥ 0} S_n^+ ∪ ⋃_{m ≤ -N} S_m^+)` and
   `Σ_p = Δ_p ∖ ⋃_{m=-(N-1)}^{-1} S_m^+ ⊆ Δ_p`. *Formalizable now (Group C).*
2. `μ_p(z) = Ψ_p⁻¹(Υ_p(z - c))` maps `ℍ` univalently into `ℍ` (`PeriodicImage`,
   `ConformalImage`, step 1). *Formalizable now, given the interfaces.*
3. For real `x` with `|x| > c` and `x - c ∉ ℤ`, the point `Υ_p(x - c)` lies on an arc of
   `∂S_m^+` with `m ≥ 0` or `m ≤ -N`, i.e. on `∂Δ_p`. `Ψ_p⁻¹` extends analytically across these
   arcs with real values, so `μ_p` extends analytically across `ℝ ∖ [-c, c]` (the exceptional
   points `x - c ∈ ℤ` are removable, by boundedness) and is real there. *Needs Schwarz
   reflection and the boundary correspondence of `Ψ_p⁻¹` (missing Mathlib theory).*
4. For `x ∈ (-c, c)`, `Υ_p(x - c)` lies on an arc or corner of an extra pocket `S_m^+`,
   `-(N-1) ≤ m ≤ -1`, which is interior to `Δ_p`. Hence `μ_p(x) ∈ ℍ`, so `m(x) = Im μ_p(x) > 0`,
   and `m` is continuous on `[-c, c]` with `m(±c) = 0`. At `p = 1` the endpoints map to the tips
   at `u = -∞`, and `μ_1(±1/2) = 0`. *Same inputs.*
5. *Oddness.* `μ_p(-z̄) = -conj μ_p(z)`, from `Ψ_p(-z̄) = conj Ψ_p(z) + iπ` ((4.2) `eq:origin-symmetry`) and the
   corresponding symmetry of `Υ_p(· - c)` about `Re z = 0`. The latter holds because `Σ_p` is
   symmetric about `v = π/2` exactly when `2/p ∈ ℤ`. So `m` is even.
6. *Herglotz.* `μ_p` is a Herglotz function, analytic across `ℝ ∖ [-c, c]`, with
   `μ_p(z) = z + O(1/z)` at `∞` (from Lemma 6.5: `ϱ_p(w) = w - c + O(1/w)` and
   `μ_p(z) = ϱ_p⁻¹(z - c)`). By [Teschl, Thm 3.20] (`HerglotzRepresentationInput`) and the
   Stieltjes inversion formula (`StieltjesInversionInput`; no point masses at `±c` because `m`
   is continuous there), `μ_p(z) = z + b + π⁻¹ ∫_{-c}^{c} m(x)/(x - z) dx`, and `b = 0` because
   `μ_p(z) - z → 0` (either from Lemma 6.5 or from the oddness of step 5; `μ_p(z)/z → 1` alone
   does not suffice). *External inputs (not in Mathlib).*
7. `μ_p(s_n) = τ_n`. `Υ_p(n)` is the corner between `S_{n-1}^+` and `S_n^+` (`p < 1`), the tip
   at `u = -∞` (`p = 1`), or a channel end (`p > 1`, not relevant here since `p ≤ 1`).
   `Ψ_p(τ_n)` is the same boundary point, so `μ_p(n + c) = τ_n` by the boundary correspondence
   (prime ends at `p = 1`). *Missing theory (Carathéodory); should come from Group C.*

**Source issue.** The second displayed form in the source drops a factor 2, since
`1/(x - z) + 1/(-x - z) = 2z/(x² - z²)`. We use the full-interval form.

### 4.3 Integer case: the expansion (`HerglotzExpansionStatement`), formalizable now

For `n ≥ 1`, `s = s_n ≥ 1 + c > c ≥ |x|`. Use the finite geometric identity
`1/(s - x) = ∑_{k=0}^{K} x^k s^{-k-1} + x^{K+1} / (s^{K+1}(s - x))` with `K = 2N + 1`. The odd
moments vanish because `m` is even (`intervalIntegral.integral_comp_neg`), so

`τ_n - (s_n - ∑_{j ≤ N} a_j s_n^{-2j-1}) = -π⁻¹ ∫_{-c}^{c} m(x) x^{2N+2} / (s^{2N+2}(s - x)) dx`,

of absolute value at most `π⁻¹ ‖m‖_∞ 2c^{2N+3} / (s^{2N+2}(s - c)) = O(s_n^{-2N-3}) = O(n^{-2N-3})`.
At `p = 2` (`c = 0`) every integral is `0`.

Mathlib: `intervalIntegral.integral_finsetSum`, `intervalIntegral.integral_comp_neg`,
`intervalIntegral.norm_integral_le_of_norm_le_const`, `ContinuousOn.intervalIntegrable`,
`IsCompact.exists_bound_of_continuousOn`. *Difficulty: medium.*

### 4.4 Integer case: positivity and domain of convergence

- `herglotzCoeff_pos` (proved): `m ≥ 0` on `[-c, c]` by continuity
  (`ContinuousOn.image_closure`, `closure_Ioo`), and `x^{2j} m(x) > 0` at `x = c/2`, so
  `intervalIntegral.integral_pos` applies.
- `HerglotzRadiusStatement`, formalizable now:
  1. `r < 1/c`: `0 ≤ a_j r^{2j+1} ≤ (2c‖m‖_∞/π) r (cr)^{2j}`, a geometric series
     (`summable_geometric_of_lt_one`, `Summable.of_nonneg_of_le`).
  2. `r > 1/c` (the moment bound): pick `1/r < c' < c'' < c`. Then `m ≥ δ > 0` on `[c', c'']` (compactness), so
     `a_j ≥ (δ(c'' - c')/π) c'^{2j}`. The terms `a_j r^{2j+1}` therefore do not tend to `0`
     (`(c'r)^{2j} → ∞`), and `Summable.tendsto_atTop_zero` gives non-summability.
  3. On the circle `r = 1/c`, by monotone convergence (`lintegral_tsum`, nonnegative terms),
     `∑_j a_j c^{-2j-1} = π⁻¹ ∫_{-c}^{c} m(x) c/(c² - x²) dx` in `[0, ∞]`. Since
     `c/(c² - x²) = ½ (1/(c - x) + 1/(c + x))` and `m` is even, finiteness is equivalent to
     `∫_{-c}^{c} m(x)/(c - x) dx < ∞`. *Difficulty: medium.*
- **Gap: is the endpoint integral finite?** (`EndpointIntegrabilityStatement`.) Near `x = c`:
  - For `p < 1` (`N ≥ 3`), `Υ_p(η) = Υ_p(0) + C η^{1-p}(1 + o(1))`, because
    `Υ_p' = p ℓ_p/H_p` and `H_p(η) ≈ C₁ i^{1-p} η^p` (the analogue of (3.6) `eq:smallp` for `H_p`). The
    point `Υ_p(0)` lies on the smooth arc `∂S_0^+ ⊂ ∂Δ_p`, where `Ψ_p⁻¹` is analytic with
    nonzero derivative. Hence `m(c - t) ≍ t^{1-p}` and `∫ m/(c - x) < ∞` because `p < 1`.
  - For `p = 1` (`N = 2`), `μ_1(z) ≈ C / log(1/(z - ½))`, so `m(½ - t) ≍ log^{-2}(1/t)`, and
    `∫_0 dt/(t log²(1/t)) < ∞`.

  Both computations are mine and absent from the source. They make the closed-disc claim
  plausible, but a proof needs the local boundary behaviour of `Ψ_p⁻¹` and `Υ_p`.

### 4.5 Non-integer case: existence (`LaplaceExpansionStatement`), formalizable now

1. *Watson's lemma (finite order).* Let `B` be analytic in `|Im ξ| < 2π` with
   `|B(ξ)| ≤ C e^{(a+ε)|Re ξ|}` on `|Im ξ| ≤ δ`. Cauchy estimates on discs of radius `δ` give
   `|B^{(K)}(η)| ≤ K! δ^{-K} C e^{(a+ε)(η+δ)}` for real `η ≥ 0`. Taylor's theorem then gives
   `|B(ξ) - ∑_{k<K} B^{(k)}(0) ξ^k/k!| ≤ C' ξ^K e^{(a+ε)ξ}`. Using
   `∫_0^∞ e^{-xξ} ξ^k dξ = k!/x^{k+1}`, for real `x → ∞`:
   `L(x) := ∫_0^∞ e^{-xξ} B(ξ) dξ = ∑_{k<K} B^{(k)}(0) x^{-k-1} + O(x^{-K-1})`.
   Mathlib: `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` (iterate it, or use the
   `iteratedDeriv` Cauchy estimate if available), `taylor_mean_remainder_bound` (real part
   and imaginary part separately) or `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`,
   and `Real.Gamma_nat_eq_factorial` with `Real.integral_rpow_mul_exp_neg_mul_Ioi` (names
   checked by review F).
2. `B` even gives `B^{(k)}(0) = 0` for odd `k`. The reality of the kernel (the `conj` clause of
   `LaplaceRepresentation`, i.e. `LaplaceRepresentation.phaseRealOnRay`) gives `Im L(x) = 0` for
   `x > a`, so the imaginary parts of all coefficients vanish (uniqueness as in 4.1, in the
   variable `x⁻¹`). Write `b_j = B^{(2j)}(0) ∈ ℝ`.
3. At `x = τ_n` (`τ_n → ∞`), `PhaseInterpolation` gives
   `n = τ_n + ½ - 1/p + L(τ_n)`, i.e.
   `s_n = τ_n + ∑_{j ≤ N} b_j τ_n^{-2j-1} + O(τ_n^{-2N-3})`.
4. *Reversion.* With `u_n = 1/τ_n` and `v_n = 1/s_n`, step 3 reads
   `v = u/(1 + ∑_j b_j u^{2j+2}) + O(u^{2N+4})`. Prove by induction on `N`, using only
   polynomial algebra and `O`-calculus, that
   `u = v(1 + ∑_{j ≤ N} a'_j v^{2j+2}) + O(v^{2N+4})`, where `a'` are the coefficients of the
   formal inverse. This is equivalent to (1.8) with `a_j` polynomial in the `b`'s. Also use
   `τ_n/s_n → 1`. The formal inverse may be taken from
   `FormalMultilinearSeries.rightInv`, or defined by the recursion directly.
   *Difficulty: hard (the reversion bookkeeping).*

### 4.6 Non-integer case: radius 0 (`LaplaceRadiusStatement`), formalizable now

Suppose `∑ |a_j| r^{2j+1} < ∞` for some `r > 0`.

1. By uniqueness (§4.1), the `a` of the hypothesis is the formal reversion of `b` from 4.5,
   so `b` is the formal reversion of `a`. A reverted convergent series converges
   (`FormalMultilinearSeries.radius_rightInv_pos_of_radius_pos`), hence
   `|b_j| ≤ C R^{2j+1}` for some `R`.
2. `B̃(ξ) = ∑_j b_j ξ^{2j}/(2j)!` is entire with `|B̃(ξ)| ≤ C' cosh(R|ξ|)`. Since
   `B^{(k)}(0) = B̃^{(k)}(0)` for all `k`, `B = B̃` on the strip (convex, hence preconnected) by
   `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. Analyticity of `B` comes from
   `DifferentiableOn.analyticOnNhd` on the open strip.
3. For real `x > R`, termwise integration (`integral_tsum` or
   `hasSum_integral_of_dominated_convergence`) gives
   `L(x) = ∑_j b_j x^{-2j-1}`. This contradicts `NotAnalyticAtInfinity` with `ℓ_{2j} = b_j`,
   `ℓ_{2j+1} = 0` and any `R' > R`.

### 4.7 Non-integer case: "lack of symmetry" (`PhaseNotAnalyticStatement`)

Suppose `R, ℓ` as in `NotAnalyticAtInfinity` exist, and let
`ϱ̃(z) = z + ½ - 1/p + ∑ ℓ_k z^{-k-1}`, holomorphic on `|z| > R`.

1. `L` is holomorphic on `Re z > a` (differentiation under the integral), and `ϱ = ϱ̃` on the
   real ray, so `ϱ = ϱ̃` on `{Re z > a, |z| > R}`, which is connected. Identity theorem:
   `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`. *Formalizable now.*
2. As in 4.5(2), `ℓ_k = B^{(k)}(0)` is real and vanishes for odd `k`. Hence
   `Re ϱ̃(iy) = ½ - 1/p` for `|y| > R`. *Formalizable now.*
3. `ϱ = Υ_p⁻¹ ∘ Ψ_p` is continuous on `Ω ⊇ Ω' = {Re z ≥ 0, Im z > 0, |z| > a}` and
   holomorphic on its interior. `Υ_p` is injective (`PeriodicImage`) and has nonvanishing
   derivative `p ℓ_p / H_p`, using `Im H_p > 0` and `ℓ_p > 0` (both from the definitions), so
   `HasStrictDerivAt.to_localInverse` applies. Hence `ϱ = ϱ̃` on `Ω' ∩ {|z| > R}`, including
   the points `iy`. *Formalizable now (inverse function theorem in Mathlib).*
4. `Im Ψ_p(iy) = π/2` is a hypothesis, (4.4) `eq:L-axis`. It is the same hypothesis Group D's
   `PhaseMap` statements take, and it follows from `UniqueExtremal` (evenness and reality,
   `UniqueExtremal.even` and `UniqueExtremal.conj_conj` in `Competitors`) and `PowerIdentity`.
5. `y ↦ ϱ(iy)` is injective (`ConformalImage` gives `Ψ_p` injective) and continuous, so it
   traces a nondegenerate segment `I` of the line `Re z = x₀ = ½ - 1/p`, on which
   `Im Υ_p = π/2`. The function `h(z) = conj Υ_p(2x₀ - z̄) + iπ - Υ_p(z)` is holomorphic on `ℍ`
   and vanishes on `I`, so `h ≡ 0`. Then `Υ_p(2x₀ - z̄) = conj Υ_p(z) + iπ`, and
   `Σ_p = Υ_p(ℍ)` is invariant under `w ↦ conj w + iπ`. *Formalizable now.*
6. `exists_int_of_periodicDomain_symm` (proved) gives `2/p ∈ ℤ`, hence `2/p ∈ ℕ` (`p > 0`), a
   contradiction. Its proof: `-iπ/2` is the tip `u = 0` of `S_0^+`, so it is not in `Σ_p`; its
   mirror image `3πi/2` must lie in some `S_n^+`; `log sin t ≥ 0` with `0 < t < π` forces
   `t = π/2`, i.e. `pn = -2`.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| `hasZeroExpansion_unique`, `herglotzCoeff_pos`, `exists_int_of_periodicDomain_symm` | proved | done |
| `HerglotzExpansionStatement` | to prove (§4.3) | medium, about 150 lines |
| `HerglotzRadiusStatement` | to prove (§4.4) | medium, about 250 lines |
| `LaplaceExpansionStatement` | to prove (§4.5): Watson, then reversion | hard, about 500 lines |
| `LaplaceRadiusStatement` | to prove (§4.6) | hard, about 300 lines |
| `PhaseNotAnalyticStatement` | to prove (§4.7), conditional on the interfaces | hard, about 400 lines |
| `IntegerCaseHerglotzStatement` | stays a derived statement (Herglotz representation, Schwarz reflection, Stieltjes inversion, Carathéodory); hypothesis list open (`μ_p(s_n) = τ_n` for all `n`, `μ_p(z) - z → 0`); the integer case of Theorem 1.4 is conditional on it | out of reach |
| `EndpointIntegrabilityStatement` | stays a gap statement unless the local boundary analysis is added | out of reach |
| `ZeroExpansionStatement p` | conditional assembly theorem from the statements above, for `0 < p`; it needs the per-`φ` existence of `ρ, a, W, Υ, Ω` (Group D) and of `m` (integer case) as hypotheses | easy to medium, mostly logic plus `2p/(2-p) = 1/c` |

## 6. Source issues

1. **Factor 2 in the Herglotz formula** (line 1328, error). The even reduction of
   `π⁻¹ ∫_{-c}^{c} Im μ_p(x)/(x - z) dx` is `-(2/(πz)) ∫_0^c Im μ_p(x)/(1 - x²/z²) dx`. The
   source has `1/(πz)`. The task description repeats this.
2. **Sign and strictness of the coefficients** (line 1330, and the statement at line 199;
   clarification). The Laurent coefficients of `μ_p(z) - z` are `-a_j < 0`. The positive
   quantities are `a_{p,j} = (2/π) ∫_0^c x^{2j} Im μ_p > 0`, for `N ≥ 2`. For `N = 1`
   (`p = 2`) all `a_{2,j} = 0` and the radius is `∞`, while `2p/(2 - p)` is undefined. Proposed
   text: "When `2/p = N ≥ 2` is an integer, `a_{p,j} > 0` for all `j` and the domain of
   convergence is `|z| ≤ 2p/(2 - p)`; for `p = 2` all `a_{p,j}` vanish."
3. **Closed disc not proved** (lines 199, 1329–1330; gap). The source proves convergence only
   for `|w| < 2p/(2 - p)`. Convergence on the circle is equivalent to
   `∫_0^c Im μ_p(x)/(c - x) dx < ∞`. The local analysis at `x = c` (§4.4) shows that this
   holds: `Im μ_p(c - t) ≍ t^{1-p}` for `p < 1`, `≍ log^{-2}(1/t)` for `p = 1`. Divergence
   outside the disc follows from `Im μ_p > 0` near `c` (Pringsheim, or the moment bound of §4.4).
   Both arguments should be added.
4. **Radius 0: the analytic-inverse argument** (lines 1333–1335; gap). "If the inverse map
   `g⁻¹` extends to be analytic at 0, then so does `g`" conflates `g` with its asymptotic
   series: a convergent asymptotic series need not sum to the function. Correct route: the
   coefficients in powers of `1/τ_n` are `B^{(2j)}(0)` (Watson's lemma); a positive radius
   makes `B` entire of exponential type (identity theorem in the strip); then
   `ϱ_p(z) - z - ½ + 1/p = ∑_j B^{(2j)}(0) z^{-2j-1}` near `∞`.
5. **"By lack of symmetry"** (line 1335; gap). One line of argument is needed: holomorphy at
   `∞` with real odd coefficients gives `Re ϱ_p(iy) = ½ - 1/p`. By (4.4) `eq:L-axis`, `Υ_p` then maps the
   line `Re z = ½ - 1/p` into `Im w = π/2`, and reflection makes `Σ_p` symmetric about
   `v = π/2`. That forces `2/p ∈ ℤ`, since the tip `iχ_n` of `S_n^+` must be mirrored onto
   another tip: `p(n + m) = -2`.
6. **Boundary interpolation identities** (line 1323 and the abstract, line 87; clarification).
   `μ_p(n + 1/p - 1/2) = τ_n` and `ϱ_p(τ_n) = n` are boundary statements. They need the
   boundary correspondence of `Ψ_p`, through prime ends at `p = 1` where `τ_n ↦ u = -∞`, and
   are not proved in §6 or §9. State them as a lemma in §6.
7. **Herglotz normalization** (line 1324; clarification). "`μ_p(z) → z`" is not enough to kill
   the constant term: one needs `μ_p(z) - z → 0` or the oddness `μ_p(-z̄) = -conj μ_p(z)`. The
   latter follows from the symmetry of `Σ_p` about `v = π/2` when `2/p ∈ ℤ`.
8. **"Herglotz representation ... must take the form"** (line 1325; clarification). The
   support claim `[-c, c]` uses the analytic continuation across `|x| > c` with real values.
   That `Im μ_p` is a genuine continuous density (no point masses at `±c`) uses the continuity
   of `μ_p` at `±c`, which should be noted.
