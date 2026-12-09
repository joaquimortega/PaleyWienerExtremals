# Module `CorrectionLimit` (Group D)

Lean file: `PWExtremals/CorrectionLimit.lean` (imports `PWExtremals.Interfaces` and
`PWExtremals.DifferentialEquation`).

## 1. Source

- **Lemma 5.2** (`e:lem:correction`, tex lines 794–814): `Im G_p(iy) → 𝓜_p/(pπ)` as `y → ∞`
  (interface `CorrectionLimit`).
- The sentence before it (tex 793): "`R Im F(iR) → -𝓜_p/p`, since `log φ(iR)/R → π`".
  The limit `log φ(iy)/y → π` is the fact `c = 0` established *inside* the proof of
  Lemma 5.2. Group F's `Monotonicity` needs it (the interface `LogAxisGrowth`), so it is exported here
  as `ImaginaryAxisLogStatement`.

The paper's proof has three steps:
1. `Re G_p'(iy) = -(d/dy) Im G_p(iy) → 0`, because
   `Im G_p(iy) = y ∫ t²|φ|^p/(t²+y²) dt`.
2. The ODE (1.4)/(3.2) on the imaginary axis gives
   `lim Im G_p(iy) = 𝓜_p/(p lim (d/dy) log φ(iy))`.
3. `(d/dy) log φ(iy) → π`. The nonnegative harmonic function `π Im z - log|φ(z)|` is
   `c Im z + (Im z/π) ∫ dμ/|z-t|²`, the type forces `c = 0`, and dominated convergence does the
   rest.

## 2. Statements

External input: the Herglotz–Nevanlinna representation of Pick functions,
`HerglotzRepresentationInput`, now shared in `PWExtremals/Inputs.lean` (it was stated here and,
under the name `NevanlinnaRepresentationInput`, in `ZeroExpansion`; both copies were merged at
the consolidation).

Cross-group results:
- Lemma 3.1 in multiplied form is Group B's `DifferentialEquationStatement`
  (`DifferentialEquation`, imported); the local copy `CauchyGODEStatement` with the same body
  was removed at the consolidation.
- The Phragmén–Lindelöf bound, to be proved in this module. After review D (R8) it is stated
  for every entire function of exponential type `≤ π` bounded by `1` on `ℝ`, with
  `e^{π |Im z|}` on all of `ℂ`; it is then verbatim Group F's former external input
  `ExpTypeBoundInput`, which was removed: `MassDerivative` imports this module and uses
  `UpperGrowthStatement` instead.

```lean
/-- Phragmén–Lindelöf bound: an entire function of exponential type at most `π` bounded by `1`
on `ℝ` satisfies `|f(z)| ≤ e^{π |Im z|}` on `ℂ` ([B. Ya. Levin, *Lectures on entire functions*,
Lecture 6]; R. P. Boas, *Entire functions*, Thm 6.2.4; references to be checked). For
`φ ∈ PW^p` with `|φ| ≤ 1` on `ℝ` it makes `π Im z - log |φ(z)|` nonnegative on `ℍ` (here) and
gives the normal-family bound in the proof of Lemma 5.1 (`MassDerivative`). Neither
integrability nor `0 < p` is involved. To be proved from
`PhragmenLindelof.right_half_plane_of_bounded_on_real` applied to `f(± iu) e^{-(π + ε)u}`
(it replaces the former external input `ExpTypeBoundInput` of `MassDerivative`). -/
def UpperGrowthStatement : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → (∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) →
    ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Real.pi * |z.im|)
```

The behaviour of `φ_p` on the imaginary axis, i.e. `c = 0`. Group F needs the first conjunct,
which is the interface `LogAxisGrowth` (`Interfaces`):

```lean
/-- The behaviour of an extremal function on the imaginary axis (proof of Lemma 5.2 and
§5.2): `log |φ(iy)| / y → π` (the interface `LogAxisGrowth`), `L(iy) / y → π` and
`φ'(iy)/φ(iy) → -iπ` as `y → ∞`. The hypotheses `φ` real on `ℝ` and `|φ| ≤ 1` on `ℝ`
(§2, `Competitors`) and the holomorphic branch `L` of `log φ` on `ℍ` (`PowerIdentity`) come
from other modules. -/
def ImaginaryAxisLogStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L →
    LogAxisGrowth φ ∧
      Tendsto (fun y : ℝ ↦ L (y * I) / y) atTop (𝓝 Real.pi) ∧
      Tendsto (fun y : ℝ ↦ deriv φ (y * I) / φ (y * I)) atTop (𝓝 (-(Real.pi * I)))
```

Lemma 5.2, first in a stronger complex form, then the interface form:

```lean
/-- Lemma 5.2 in the stronger complex form `G_p(iy) → i 𝓜_p / (p π)` as `y → ∞`. -/
def CorrectionLimitComplexStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → DifferentialEquationStatement p φ →
    Tendsto (fun y : ℝ ↦ cauchyG p φ (y * I)) atTop
      (𝓝 (I * (extremalValue p / (p * Real.pi) : ℝ)))

/-- Lemma 5.2 (`e:lem:correction`): `Im G_p(iy) → 𝓜_p / (p π)` as `y → ∞`
(the interface `CorrectionLimit`). -/
def CorrectionLimitStatement (p : ℝ) : Prop :=
  0 < p → ∀ φ L : ℂ → ℂ, IsExtremal p φ → (∀ x : ℝ, (φ x).im = 0) → (∀ x : ℝ, ‖φ x‖ ≤ 1) →
    IsLogBranch φ L → DifferentialEquationStatement p φ → CorrectionLimit p φ
```

Hypotheses and where they come from:
- `IsExtremal p φ`.
- `φ` real on `ℝ` and `|φ| ≤ 1` on `ℝ`: Group A, `IsExtremal.im_eq_zero` and
  `IsExtremal.norm_le_one`.
- a branch `L` of `log φ` on `ℍ`: interface `PowerIdentity`, or `IsLogBranch` from Group B.
- the ODE: Group B, Lemma 3.1.

**Not needed:** evenness of `φ` (hence Theorem 1.1), `TailBound`, `LocalBound`, any
monotonicity or boundedness of `Im G_p(iy)`.

**Sanity check, `p = 2`.** `φ = sinc(πz)` and `G_2 = H_2/π² = (i/(2π))(1 - e^{2πiz})`, so
`G_2(iy) → i/(2π) = i𝓜_2/(2π)`. Also `log|φ(iy)|/y = (log sinh(πy) - log(πy))/y → π` and
`φ'(iy)/φ(iy) = -i(π coth(πy) - 1/y) → -iπ`. On the imaginary axis
`g(y) = Im G_2(iy) = (1 - e^{-2πy})/(2π)` satisfies `g' = 2gλ + 2g/y - 1` with
`λ = π coth πy - 1/y`, as the ODE predicts. All hypotheses hold.

## 3. Dependencies

- **External input:** `HerglotzRepresentationInput` (`PWExtremals.Inputs`; Teschl,
  *Mathematical Methods in Quantum Mechanics*, Thm. 3.20; Mathlib has only the Poisson and
  Herglotz–Riesz formulas on discs). Group F's §9 Herglotz representation of `μ_p` uses the
  same input.
- **Group B (imported, as hypotheses):** Lemma 3.1 (`DifferentialEquationStatement` of
  `DifferentialEquation`) and a branch `L` of `log φ` on `ℍ` (`IsLogBranch`, provided inside
  the interface `PowerIdentity`).
- **Exported:** the interface `LogAxisGrowth` (first conjunct of `ImaginaryAxisLogStatement`),
  used by `Monotonicity`.
- **Group A (as hypotheses):** `φ` real on `ℝ` and `|φ| ≤ 1` on `ℝ`. Also used in the proof
  (imported from `Competitors`, which is allowed since the graph stays acyclic): `lpMass` scaling and `HasExpTypeLE` scaling
  (`Competitors.lpMass_comp_mul`, `HasExpTypeLE.comp_mul`), and `𝓜_p > 0`
  (`IsExtremal.extremalValue_pos`).
- **Within the module:** C1–C9 below. `ImaginaryAxisLogStatement` comes from C3–C8;
  `CorrectionLimitComplexStatement` from it together with C1, C2 and C9; and
  `CorrectionLimitStatement` from that.

## 4. Detailed proof

Write `w(x) = |φ(x)|^p`, which is integrable (`φ ∈ PW^p`), `G = cauchyG p φ` and
`𝓜 = extremalValue p = lpMass p φ` (`IsExtremal.lpMass_eq` in `Competitors`).

**C1. `G'(z) = ∫ x² w(x)/(x - z)² dx` on `ℍ`** *(formalizable now)*.
1. The kernel `F(ζ,x) = ζ x w(x)/(x - ζ)` has `∂_ζ F = x² w(x)/(x-ζ)²`, since
   `x/(x-ζ) + ζx/(x-ζ)² = x²/(x-ζ)²`.
2. For `|ζ - z| < Im z/2`, `|x/(x-ζ)| ≤ 1 + |ζ|/|x-ζ| ≤ 1 + 2(|z| + Im z)/Im z`. So
   `|∂_ζ F| ≤ C w(x)`, which is integrable.
3. Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
4. With the hypothesis `DifferentialEquationStatement`, `HasDerivAt.unique` identifies the right-hand side
   of the ODE with this integral.

**C2. `G(iy)/(iy) → 0` and `G'(iy) → 0` as `y → +∞`** *(formalizable now)*. Use
`tendsto_integral_filter_of_dominated_convergence` with majorant `w`:
- `|G(iy)/(iy)| ≤ ∫ |x| w/√(x²+y²)`, and `|x|/√(x²+y²) ≤ 1` tends to `0` pointwise;
- `|G'(iy)| ≤ ∫ x² w/(x²+y²)`.
This replaces the paper's step 1. No bound on `Im G(iy)` and no monotonicity is needed.
Monotonicity of `Im G(iy)` is neither evident nor needed (at `p = 2` it is increasing:
`Im G_2(iy) = (1 - e^{-2πy})/(2π)`).

**C3. `φ ≠ 0` on `ℍ` and `φ'/φ = L'` on `ℍ`** *(formalizable now)*.
1. `exp ∘ L = φ` on the open set `ℍ`, so `φ z ≠ 0` there (`Complex.exp_ne_zero`).
2. `L` is differentiable at `z` (`DifferentiableOn` on an open set gives `DifferentiableAt`).
3. `Filter.EventuallyEq.deriv_eq` with `HasDerivAt.cexp` gives `deriv φ z = φ z · deriv L z`.
4. `Re L z = Real.log ‖φ z‖`, from `Complex.norm_exp` and `Real.log_exp`.

**C4. Phragmén–Lindelöf: `|f(z)| ≤ e^{π |Im z|}` on `ℂ`** *(formalizable now; medium)*.
`UpperGrowthStatement`, for every `f` with `HasExpTypeLE f π` and `|f| ≤ 1` on `ℝ` (no
integrability is used, so `PW^p` plays no role). For the upper half-plane and `ε > 0` let
`g(u) = f(iu) e^{-(π+ε)u}` on `Re u > 0`, so that `Im(iu) = Re u`. Apply
`PhragmenLindelof.right_half_plane_of_bounded_on_real` with `C = 1`:
- `g` is entire, so `DiffContOnCl` holds;
- growth is `O(exp(B|u|))`, from `HasExpTypeLE f π`, with exponent `1 < 2`;
- on the positive real axis `|g(s)| ≤ C_{ε/2} e^{-(ε/2)s}`, which is bounded;
- on the imaginary axis `|g(it)| = |f(-t)| ≤ 1`.
Let `ε → 0`. The lower half-plane is the same with `g(u) = f(-iu) e^{-(π+ε)u}`. For the
extremal function, `|φ| ≤ 1` on `ℝ` is `IsExtremal.norm_le_one` (`Competitors`).

**C5. The Pick function** *(external input applied)*. Set `F(z) = π z - i L(z)`.
- It is holomorphic on `ℍ`.
- `Im F = π Im z - Re L = π Im z - log|φ| ≥ 0` by C3 and C4.
- `HerglotzRepresentationInput` gives `a`, `b ≥ 0` and `μ` with `∫ dμ/(1+t²) < ∞`.
- The kernel `k(t,z) = 1/(t-z) - t/(1+t²) = (1 + tz)/((t-z)(1+t²))` satisfies
  `|k(t,z)| ≤ C_z/(1+t²)`, so it is μ-integrable.

**C6. Consequences of the representation** *(formalizable now)*.
- (a) `Im F(z) = b Im z + ∫ Im z/|t-z|² dμ ≥ b Im z`, via `integral_im` and
  `Im k = Im z/|t-z|²`. Hence `log|φ(z)| ≤ (π - b) Im z` on `ℍ`.
- (b) `F(iy)/(iy) → b`. For `y ≥ 1`, `|k(t,iy)|/y ≤ 2/(1+t²)` (use `|t - iy| ≥ max(|t|, y)`),
  and the left side tends to `0` pointwise; apply DCT for the measure `μ`.
- (c) `Im F(iy)/y → b`: here `∫ dμ/(t²+y²) → 0` by DCT.
- (d) `F'(iy) → b`.
  - Differentiate the representation under the `μ`-integral, using
    `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `μ`: for `ζ` near `z`,
    `|1/(t-ζ)²| ≤ C/(1+t²)`. This gives `F'(z) = b + ∫ dμ/(t-z)²`.
  - On the axis `|1/(t-iy)²| = 1/(t²+y²) ≤ 1/(1+t²)`, which tends to `0` pointwise.

**C7. `b = 0`** *(formalizable now; this is the paper's "since the type of `φ_p` is `π`")*.
1. `φ` is real on `ℝ`, so `φ(z̄) = conj φ(z)` (identity theorem:
   `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` applied to `z ↦ conj(φ(z̄))`).
   Hence `|φ(z)| ≤ e^{(π-b)|Im z|}` on `ℂ \ ℝ` by C6(a), and on `ℝ` because `|φ| ≤ 1`.
2. Suppose `b > 0` and put `σ = max(π - b, π/2) < π`. Then `‖φ z‖ ≤ e^{σ‖z‖}`, so
   `HasExpTypeLE φ σ`.
3. Put `c = π/σ > 1` and `ψ(z) = φ(cz)`. Then `ψ ∈ PW^p` (type `≤ cσ = π`; integrability by
   `Integrable.comp_mul_left'`) and `ψ(0) = 1`.
4. `lpMass p ψ = lpMass p φ / c < lpMass p φ` (`Measure.integral_comp_mul_left`, `𝓜 > 0`).
   This contradicts `IsExtremal`.

The paper's sentence hides two points:
- the type of `φ_p` is *exactly* `π`, which is the scaling argument above;
- `c` is the defect of the indicator at `π/2`, and relating it to the type needs the reflection
  symmetry (or evenness).

**C8. Limits on the axis** *(formalizable now)*. With `b = 0`:
- `log|φ(iy)|/y = π - Im F(iy)/y → π` by C6(c);
- `L(iy)/y = π - F(iy)/(iy) → π` by C6(b);
- `φ'(iy)/φ(iy) = L'(iy) = -i(π - F'(iy)) → -iπ` by C3 and C6(d).

This is `ImaginaryAxisLogStatement`.

**C9. Lemma 5.2** *(formalizable now)*.
1. Write `ψ(y) = φ'(iy)/φ(iy)`. The ODE at `iy` reads
   `p G(iy) ψ(y) = G'(iy) - 2G(iy)/(iy) + 𝓜`, and the right side tends to `𝓜` by C2.
2. Since `ψ(y) → -iπ ≠ 0` (C8), `G(iy) → 𝓜/(p · (-iπ)) = i𝓜/(pπ)` (`Tendsto.div`).
3. Take imaginary parts (`Complex.continuous_im`).

No evenness is used, and `Re G(iy) → 0` comes for free.

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| C1, C2 | now | medium (parametric integrals, DCT) |
| C3 | now | easy |
| C4 `UpperGrowthStatement` | now | medium (Phragmén–Lindelöf bookkeeping) |
| C6 (a)–(d) | now, given the input | medium (integrals against a general `μ`) |
| C7 | now | medium (scaling competitor; reuse Group A's `lpMass_comp_mul`, `HasExpTypeLE.comp_mul` by importing `Competitors`) |
| `ImaginaryAxisLogStatement` | conditional on `HerglotzRepresentationInput` | — |
| `CorrectionLimitComplexStatement`, `CorrectionLimitStatement` | conditional on `HerglotzRepresentationInput` | easy given the above |

Planned signatures:

```lean
theorem imaginaryAxisLog (hH : HerglotzRepresentationInput) (p : ℝ) :
    ImaginaryAxisLogStatement p
theorem correctionLimitComplex (hH : HerglotzRepresentationInput) (p : ℝ) :
    CorrectionLimitComplexStatement p
theorem correctionLimit (hH : HerglotzRepresentationInput) (p : ℝ) : CorrectionLimitStatement p
theorem upperGrowth : UpperGrowthStatement
```

## 6. Source issues

1. **Typo** (tex 800): `Re G_p'(iy) = -(d/dy) Im G_p(iy)`. Since `(d/dy) G(iy) = iG'(iy)`, the
   sign is `+`.
2. **Gap** (tex 800–802): why `(d/dy) Im G_p(iy) → 0` is not explained.
   - The displayed formula for `Im G_p(iy)` suggests monotonicity or boundedness, but
     monotonicity of `Im G_p(iy)` is neither evident nor needed (at `p = 2` it is increasing).
   - The clean argument is `|G_p'(iy)| ≤ ∫ x²|φ|^p/(x²+y²) dx → 0` by dominated convergence
     (and likewise `G_p(iy)/y → 0`).
   - Neither the tail bound nor boundedness of `Im G_p(iy)` is needed, and convergence of
     `Im G_p(iy)` is an *output*.
3. **Gap/clarification** (tex 805): "the function `π Im z - log|φ_p(z)|` is a nonnegative
   harmonic function". Nonnegativity needs `|φ_p(z)| ≤ e^{π Im z}`, i.e. Phragmén–Lindelöf
   from `|φ_p| ≤ 1` on `ℝ`; add a reference.
4. **Gap** (tex 808): "Since the type of `φ_p` is `π`, we must have `c = 0`." Two points are
   missing:
   - the type is exactly `π`: otherwise `φ_p(πz/σ)` is a competitor with smaller `L^p` mass;
   - `c > 0` forces type `≤ π - c`: from the representation `|φ_p(z)| ≤ e^{(π-c)|Im z|}` in
     `ℍ`, and in `-ℍ` by `φ_p(z̄) = conj φ_p(z)`.
   Suggested text: "If `c > 0`, then `|φ_p(z)| ≤ e^{(π - c)|Im z|}` on `ℂ` (by reflection), so
   `φ_p((π/(π - c)) z)` would be admissible with smaller `L^p` integral."
5. **Clarification** (tex 803–804): the displayed limit identity divides by
   `(d/dy) log φ(iy)` and silently uses that `G(iy)` and `φ'(iy)/φ(iy)` are purely imaginary
   (`φ` even and real). It is cleaner to pass to the limit in the complex ODE:
   `G(iy) → i𝓜_p/(pπ)`, which needs no symmetry.
6. **Ordering** (tex 793): "`log φ(iR)/R → π`" is used before Lemma 5.2 but is proved only
   inside its proof (as `c = 0`). State it as part of Lemma 5.2. Here it is
   `ImaginaryAxisLogStatement`, with `log φ` meaning `log|φ|` or the branch `L`; both work.
7. **Typo** (tex 815): "the integral on the right-hand side of `\eqref{e:lem:correction}`"
   refers to a lemma label. It should be `\eqref{e:eq:regularized}` (5.5). Also (5.5) (tex 790) has
   `|φ_p(x)|^2` where `|φ_p(x)|^p` is meant (Group F's area; recorded for completeness).
