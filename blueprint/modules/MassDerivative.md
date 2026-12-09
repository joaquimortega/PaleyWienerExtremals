# Module `MassDerivative`: the derivative of `p ↦ 𝓜_p` (Lemma 5.1)

Lean file: `PWExtremals/MassDerivative.lean` (imports `PWExtremals.Interfaces`,
`PWExtremals.TailEstimate`, hence `Competitors`, and `PWExtremals.CorrectionLimit`, for the
Phragmén–Lindelöf bound `UpperGrowthStatement`).

## 1. Source

- Lemma 5.1 (`e:env:derivative`), tex lines 730–763: equation (5.1) (`e:eq:mass-derivative`,
  line 732), the sandwich (5.2) (`e:env:sandwich`, line 738), the identity
  `(s^q - s^p)/(q - p) = ∫_0^1 s^{p+t(q-p)} log s dt` (line 744), equation (5.3) (`eq:left`,
  line 752), the dyadic Hölder argument "`φ_p ∈ L^q` for `q > p/2`" (lines 754–758), and the
  continuity argument (normal families, Fatou, uniqueness; lines 759–761).
- Used: Lemma 2.1 (`u:lem:tail`, interface `TailBound`), Lemma 2.2 (`u:lem:local`; the source
  cites "Lemma~\ref{u:eq:peetre}", which is the equation label (2.2)), `|φ_p| ≤ 1` (§2.1),
  Theorem 1.1 (interface `UniqueExtremal`).

## 2. Statements

```lean
def logMoment (p : ℝ) (f : ℂ → ℂ) : ℝ := ∫ x : ℝ, ‖f x‖ ^ p * Real.log ‖f x‖

def MassDerivativeStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ p * Real.log ‖φ p x‖) ∧
      HasDerivAt extremalValue (logMoment p (φ p)) p
```

The statement quantifies over every family `φ` of extremals; by Theorem 1.1 there is only one.
Integrability of `|φ_p|^p log |φ_p|` is part of the statement, so `logMoment` is not the
Bochner value `0` of a non-integrable function. At `p = 2` (`φ_2 = sinc πz`) the derivative is
`∫ sinc² log |sinc| = γ - 1 ≈ -0.42278` (numerical check, `γ` Euler's constant).

### Inputs and intermediate statements

The tail bound uniform in the exponent is `TailEstimateUniformStatement` of `TailEstimate`
(group A), proved there from `BernsteinInput` (`tailEstimateUniform`); the local copy
`UniformTailBoundStatement`, with the same body, was removed at the consolidation.

```lean
def MontelInput : Prop :=
  ∀ (f : ℕ → ℂ → ℂ) (B : ℂ → ℝ), Continuous B → (∀ k, Differentiable ℂ (f k)) →
    (∀ k z, ‖f k z‖ ≤ B z) →
      ∃ (ψ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ψ ∧
        TendstoLocallyUniformly (fun k ↦ f (ψ k)) g atTop
```

The former input `ExpTypeBoundInput` (`|f(z)| ≤ e^{π |Im z|}` for `f` of exponential type `≤ π`
bounded by `1` on `ℝ`) was removed after review D (R8): it is verbatim Group D's
`UpperGrowthStatement` (`CorrectionLimit`, imported), a planned statement provable in Mathlib
from `PhragmenLindelof.right_half_plane_of_bounded_on_real`.

```lean
def ExtremalContinuityStatement (φ : ℝ → ℂ → ℂ) (p : ℝ) : Prop :=
  Tendsto extremalValue (𝓝 p) (𝓝 (extremalValue p)) ∧
    TendstoLocallyUniformly φ (φ p) (𝓝 p)

def LebesgueRangeStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ q : ℝ, p / 2 < q → Integrable (fun x : ℝ ↦ ‖φ (x : ℂ)‖ ^ q)

structure ExponentRegularity (φ : ℝ → ℂ → ℂ) (p : ℝ) : Prop where
  integrable : ∀ᶠ qr : ℝ × ℝ in 𝓝 (p, p),
    Integrable (fun x : ℝ ↦ ‖φ qr.1 x‖ ^ qr.2) ∧
      Integrable (fun x : ℝ ↦ ‖φ qr.1 x‖ ^ qr.2 * Real.log ‖φ qr.1 x‖)
  tendsto : Tendsto (fun qr : ℝ × ℝ ↦ logMoment qr.2 (φ qr.1)) (𝓝 (p, p))
    (𝓝 (logMoment p (φ p)))

def ExponentRegularityStatement : Prop :=
  ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
    (∀ q : ℝ, 0 < q → ∀ x : ℝ, ‖φ q x‖ ≤ 1) → TailEstimateUniformStatement →
    ∀ p : ℝ, 0 < p → ExtremalContinuityStatement φ p → ExponentRegularity φ p
```

`ExtremalContinuityStatement` and `LebesgueRangeStatement` are predicates (on the family `φ`
and on `(p, φ)`), not results. After review F (RC9) the results that supply them carry their
inputs in their types:

```lean
/-- The continuity step of Lemma 5.1 with its inputs visible in the type (the bound
`limsup 𝓜_q ≤ 𝓜_p` uses `φ_p ∈ L^{p₀}`, `p₀ < p`, hence Lemma 2.1 for `φ_p`; the normal-family
bound `|φ_q(z)| ≤ e^{π |Im z|}` is the Phragmén–Lindelöf bound `UpperGrowthStatement`). -/
def ExtremalContinuityOfInputsStatement : Prop :=
  MontelInput → UpperGrowthStatement →
    ∀ φ : ℝ → ℂ → ℂ, (∀ q : ℝ, 0 < q → IsExtremal q (φ q)) →
      ∀ p : ℝ, 0 < p → UniqueExtremal p → TailBound p (φ p) → ExtremalContinuityStatement φ p

/-- "`φ_p ∈ L^q` for `q > p/2`" for an extremal function, from Lemma 2.1. -/
def LebesgueRangeOfTailStatement : Prop :=
  ∀ (p : ℝ) (φ : ℂ → ℂ), 0 < p → IsExtremal p φ → TailBound p φ → LebesgueRangeStatement p φ
```

### Proved in the scaffold (namespace `PWExtremals.MassDerivative`)

`𝓜_p = ‖φ_p‖_p^p` is `IsExtremal.lpMass_eq` (`Competitors`); the local copy
`MassDerivative.extremalValue_eq_lpMass` was removed at the consolidation.

```lean
theorem rpow_mul_log_le_rpow_sub_rpow {s p q : ℝ} (hs : 0 ≤ s) (hp : p ≠ 0) (hq : q ≠ 0) :
    s ^ p * ((q - p) * Real.log s) ≤ s ^ q - s ^ p := by
  ...

theorem rpow_sub_rpow_le_rpow_mul_log {s p q : ℝ} (hs : 0 ≤ s) (hp : p ≠ 0) (hq : q ≠ 0) :
    s ^ q - s ^ p ≤ s ^ q * ((q - p) * Real.log s) := by
  ...
```

```lean
theorem integrable_rpow_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : f ∈ PW p)
    (hle : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ 1) : Integrable (fun x : ℝ ↦ ‖f (x : ℂ)‖ ^ q) := by
  ...

theorem rpow_sub_rpow_eq_integral {s : ℝ} (hs : 0 < s) (p q : ℝ) :
    s ^ q - s ^ p = (q - p) * ∫ t in (0 : ℝ)..1, s ^ (p + t * (q - p)) * Real.log s := by
  ...
```

```lean
theorem sandwich {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {φp φq : ℂ → ℂ}
    (hφp : IsExtremal p φp) (hφq : IsExtremal q φq)
    (hqp : Integrable (fun x : ℝ ↦ ‖φq x‖ ^ p))
    (hpq : Integrable (fun x : ℝ ↦ ‖φp x‖ ^ q))
    (hlq : Integrable (fun x : ℝ ↦ ‖φq x‖ ^ p * Real.log ‖φq x‖))
    (hlp : Integrable (fun x : ℝ ↦ ‖φp x‖ ^ q * Real.log ‖φp x‖)) :
    (q - p) * logMoment p φq ≤ extremalValue q - extremalValue p ∧
      extremalValue q - extremalValue p ≤ (q - p) * logMoment q φp := by
  ...
```

```lean
theorem hasDerivAt_extremalValue_of_tendsto {φ : ℝ → ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q))
    (hint : ∀ᶠ q in 𝓝 p,
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ p) ∧ Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ q) ∧
      Integrable (fun x : ℝ ↦ ‖φ q x‖ ^ p * Real.log ‖φ q x‖) ∧
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ q * Real.log ‖φ p x‖))
    (h₁ : Tendsto (fun q ↦ logMoment p (φ q)) (𝓝 p) (𝓝 (logMoment p (φ p))))
    (h₂ : Tendsto (fun q ↦ logMoment q (φ p)) (𝓝 p) (𝓝 (logMoment p (φ p)))) :
    HasDerivAt extremalValue (logMoment p (φ p)) p := by
  ...

theorem contDiffOn_one_of_hasDerivAt {f D : ℝ → ℝ}
    (hf : ∀ p : ℝ, 0 < p → HasDerivAt f (D p) p) (hD : ContinuousOn D (Ioi 0)) :
    ContDiffOn ℝ 1 f (Ioi 0) := by
  ...
```

```lean
theorem massDerivative_of_exponentRegularity {φ : ℝ → ℂ → ℂ}
    (hext : ∀ q : ℝ, 0 < q → IsExtremal q (φ q))
    (hreg : ∀ p : ℝ, 0 < p → ExponentRegularity φ p) :
    ContDiffOn ℝ 1 extremalValue (Ioi 0) ∧
    ∀ p : ℝ, 0 < p →
      Integrable (fun x : ℝ ↦ ‖φ p x‖ ^ p * Real.log ‖φ p x‖) ∧
      HasDerivAt extremalValue (logMoment p (φ p)) p := by
  ...
```

## 3. Dependencies

| Result | Uses |
| --- | --- |
| power bounds, `integrable_rpow_of_le`, `rpow_sub_rpow_eq_integral` (proved) | none |
| `sandwich` (proved) | `IsExtremal.lpMass_eq` (`Competitors`), power bounds |
| `hasDerivAt_extremalValue_of_tendsto` (proved) | `sandwich` |
| `massDerivative_of_exponentRegularity` (proved) | the above, `contDiffOn_one_of_hasDerivAt` |
| `LebesgueRangeOfTailStatement` (supplies `LebesgueRangeStatement p (φ p)`) | `TailBound p (φ p)` (interface, Group A `TailEstimate`), `|φ_p| ≤ 1` (`IsExtremal.norm_le_one` in Group A `Competitors`), `integrable_rpow_of_le` |
| `ExtremalContinuityOfInputsStatement` (supplies `ExtremalContinuityStatement φ p`) | `MontelInput` (external), `UpperGrowthStatement` (Phragmén–Lindelöf, Group D `CorrectionLimit`, planned there; formerly the input `ExpTypeBoundInput`), `|φ_q| ≤ 1`, `UniqueExtremal p` (Group C `Uniqueness`), `TailBound p (φ p)` (for `LebesgueRangeStatement p (φ p)`) |
| `ExponentRegularityStatement` | `ExtremalContinuityStatement`, `TailEstimateUniformStatement` (group A `TailEstimate`, proved there from `BernsteinInput` by `tailEstimateUniform`), `|φ_q| ≤ 1` |
| `MassDerivativeStatement` | `massDerivative_of_exponentRegularity` with `ExponentRegularityStatement`, `ExtremalContinuityStatement` at every `p > 0` |

Lemma 2.2 (`LocalBound`) is not needed, contrary to the source's citation.

## 4. Detailed proof

Fix a family `φ` with `IsExtremal q (φ q)` for every `q > 0`.

### 4.1 The difference quotient (proved)

1. `𝓜_q = ∫ |φ_q|^q` (`IsExtremal.lpMass_eq`, via `IsLeast.csInf_eq`).
2. **Power bounds.** For `s ≥ 0` and `p, q ≠ 0`:
   `s^p (q - p) log s ≤ s^q - s^p ≤ s^q (q - p) log s`. For `s > 0`, write
   `s^q = s^p e^{(q-p) log s}` and use `e^x ≥ 1 + x` (`Real.add_one_le_exp`); for `s = 0` all
   terms vanish because `Real.log 0 = 0`. This replaces the source's identity (line 744) and
   Fubini; the identity itself is `rpow_sub_rpow_eq_integral`.
3. **Sandwich (5.2).** If `φ_q ∈ L^p` and `φ_p ∈ L^q`, then `φ_q` is admissible for `p` and
   `φ_p` for `q`, so `𝓜_p ≤ ∫ |φ_q|^p` and `𝓜_q ≤ ∫ |φ_p|^q`. Integrating the power bounds
   (`integral_mono`, `integral_sub`, `integral_const_mul`) gives
   `(q - p) ∫ |φ_q|^p log |φ_q| ≤ 𝓜_q - 𝓜_p ≤ (q - p) ∫ |φ_p|^q log |φ_p|`, valid for both signs
   of `q - p`.
4. Hence the slope `(𝓜_q - 𝓜_p)/(q - p)` lies between `A(q) = ∫ |φ_q|^p log |φ_q|` and
   `B(q) = ∫ |φ_p|^q log |φ_p|`, so `|slope - D| ≤ |A(q) - D| + |B(q) - D|`. If `A, B → D` as
   `q → p`, then `HasDerivAt extremalValue D p` (`hasDerivAt_iff_tendsto_slope`,
   `squeeze_zero_norm'`).
5. **`C¹`.** `contDiffOn_succ_iff_deriv_of_isOpen` with `n = 0` and `contDiffOn_zero` turn a
   continuous pointwise derivative into `ContDiffOn ℝ 1`.

All of this is `massDerivative_of_exponentRegularity`: Lemma 5.1 follows from
`ExponentRegularity φ p` at every `p > 0`, since `A`, `B` and `q ↦ ∫ |φ_q|^q log |φ_q|` are
restrictions of the joint map `(q, r) ↦ ∫ |φ_q|^r log |φ_q|`.

### 4.2 `φ_p ∈ L^q` for `q > p/2` (`LebesgueRangeStatement`), formalizable now

- `q ≥ p`: `integrable_rpow_of_le` (proved).
- `p/2 < q < p`: on `A_k = {2^k ≤ |x| < 2^{k+1}}`, Hölder with exponents `p/q` and
  `(1 - q/p)⁻¹` gives `∫_{A_k} |φ|^q ≤ |A_k|^{1-q/p} (∫_{A_k} |φ|^p)^{q/p} ≤ C 2^{k(1 - 2q/p)}`,
  using `TailBound`. The exponents in the source (line 757) are correct; the series is
  geometric when `q > p/2`, and `|x| < 1` contributes at most `2`.
  Mathlib: `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, and
  `MeasureTheory.integrableOn_iUnion_of_summable_integral_norm` (check the exact name).
  An alternative is the weighted Hölder inequality with weight `(1 + |x|)^α`, using the
  layer-cake bound `∫ |φ|^p |x|^β ≤ ∫_0^∞ β R^{β-1} C/(1 + R) dR < ∞` for `β < 1`.
- Consequence: the sandwich applies for `p/2 < q < 2p`.

### 4.3 Continuity of `q ↦ (𝓜_q, φ_q)` (`ExtremalContinuityStatement`)

1. `limsup_{q → p} 𝓜_q ≤ 𝓜_p`: `𝓜_q ≤ ∫ |φ_p|^q → ∫ |φ_p|^p`, by dominated convergence with
   majorant `|φ_p|^{p_0}`, `p/2 < p_0 < p`, and `|φ_p| ≤ 1`.
   Mathlib: `tendsto_integral_filter_of_dominated_convergence`. *Formalizable now.*
2. `|φ_q(z)| ≤ e^{π |Im z|}` (`UpperGrowthStatement` of `CorrectionLimit`, from `|φ_q| ≤ 1` on
   `ℝ`). *Planned statement of Group D (Phragmén–Lindelöf,
   `PhragmenLindelof.right_half_plane_of_bounded_on_real`).*
3. For `q_k → p`, `MontelInput` gives a subsequence converging locally uniformly to an entire
   `ψ` with `|ψ(z)| ≤ e^{π |Im z|}` (`TendstoLocallyUniformlyOn.differentiableOn` with
   `s = univ`, `Mathlib/Analysis/Complex/LocallyUniformLimit.lean`), so
   `HasExpTypeLE ψ π`, and `ψ(0) = 1`. *External input (Montel), then formalizable.*
4. Fatou (`MeasureTheory.lintegral_liminf_le`), with `|φ_{q_k}(x)|^{q_k} → |ψ(x)|^p`
   pointwise (continuity of `(s, r) ↦ s^r` at `r = p > 0`), gives
   `∫ |ψ|^p ≤ liminf 𝓜_{q_k} ≤ 𝓜_p`. So `ψ` is admissible and extremal, hence `ψ = φ_p`
   (`UniqueExtremal p`), and `𝓜_{q_k} → 𝓜_p`. *Formalizable now.*
5. The subsequence principle (`Filter.tendsto_of_subseq_tendsto`, and
   `tendstoLocallyUniformly_iff_forall_isCompact` to reduce to uniform convergence on each
   compact set, a real-valued sequence) gives full convergence. *Formalizable now.*

### 4.4 Continuity in the exponent (`ExponentRegularityStatement`)

Fix `δ > 0` small with `p - δ > (p + δ)/2 + δ`. For `q, r ∈ [p - δ, p + δ]`:

1. *Uniform tails.* Since `𝓜_q ≤ M` near `p` (§4.3), `TailEstimateUniformStatement` gives
   `∫_{|x| > R} |φ_q|^q ≤ C/(1 + R)` with `C` independent of `q`. The dyadic Hölder argument
   (§4.2) then gives `∫_{|x| > R} |φ_q|^{r'} ≤ C' R^{1 - 2r'/q}` for `r' = r - η > q/2`,
   uniformly in `q, r`.
2. *Integrability.* `s^r |log s| ≤ (eη)⁻¹ s^{r-η}` on `[0, 1]`, so
   `|φ_q|^r |log |φ_q|| ≤ C_η |φ_q|^{r-η}`, which is integrable by step 1.
3. *Convergence.* On `[-R, R]`, `φ_q → φ_p` uniformly, and `(s, r) ↦ s^r log s` is uniformly
   continuous on `[0, 1] × [p - δ, p + δ]` (with value `0` at `s = 0`), so the integrals over
   `[-R, R]` converge. The tails are uniformly `O(R^{1 - 2r'/q})`. An `ε/3` argument concludes.
   *Formalizable now, given step 1; medium to hard.*

**Why the source's argument is incomplete.** The source invokes (2.2)/(2.5), which give
`|φ_q(x)|^q ≤ C/(1 + |x|)`. That majorant is not integrable after raising to the power
`(p - δ)/q < 1`, so it cannot dominate the integrands. A tail bound uniform in `q` is
necessary. The proof of Lemma 2.1 provides one, since its constants are explicit and
continuous in `q` and `𝓜_q`.

## 5. Implementation plan

| Item | Status | Difficulty |
| --- | --- | --- |
| power bounds, identity, sandwich, slope squeeze, `C¹` criterion, `massDerivative_of_exponentRegularity` | proved | done |
| `LebesgueRangeOfTailStatement` | to prove from `TailBound`, `|φ| ≤ 1` | medium, about 200 lines |
| `ExtremalContinuityOfInputsStatement` | to prove; conditional on `MontelInput`, `UpperGrowthStatement`, `UniqueExtremal`, `TailBound` | medium to hard, about 300 lines |
| `ExponentRegularityStatement` | conditional on `TailEstimateUniformStatement` (available from `BernsteinInput`) | hard, about 400 lines |
| `MassDerivativeStatement` | conditional assembly: `massDerivative_of_exponentRegularity` with `ExponentRegularityStatement` and `ExtremalContinuityOfInputsStatement` (and `UniqueExtremal`, `TailBound` at every `p > 0`) | easy |

## 6. Source issues

1. **`C¹` not proved** (Lemma 5.1, line 731; gap). The proof gives differentiability with the
   formula (5.1). Continuity of `p ↦ ∫ |φ_p|^p log |φ_p|`, where both the exponent and the
   function vary, is not addressed. It follows from the same argument as (5.3) once the
   exponent is allowed to vary too (joint continuity in `(q, r)`).
2. **Wrong reference and insufficient majorant for (5.3)** (line 761; gap). "Lemma
   `\ref{u:eq:peetre}`" points to an equation label (2.2). The pointwise bounds (2.2)/(2.5)
   do not give an integrable majorant for `|φ_q|^p log |φ_q|`. What is needed is Lemma 2.1
   with a constant uniform for `q` near `p` (its proof gives a constant depending continuously
   on `q` and `𝓜_q`), followed by dyadic Hölder as on lines 755–758.
3. **Reduction to (5.3)** (line 751; clarification and simplification). "Taking into
   account that `|φ_q| ≤ 1`" hides the monotonicity of `r ↦ s^r log s` on `[0, 1]`. A simpler
   route: `s^p (q - p) log s ≤ s^q - s^p ≤ s^q (q - p) log s` (from `e^x ≥ 1 + x`). This puts
   `(𝓜_q - 𝓜_p)/(q - p)` between `∫ |φ_q|^p log |φ_q|` and `∫ |φ_p|^q log |φ_p|` for either sign
   of `q - p`, with no Fubini and no integral identity.
4. **Range of the sandwich** (line 738; clarification). (5.2) needs `φ_q ∈ L^p` and
   `φ_p ∈ L^q`. By the `L^q` statement (lines 754–758), applied to `φ_p` and to `φ_q`, this
   holds for `p/2 < q < 2p`; the text should say so before (5.2).
5. **Dependency on Theorem 1.1** (line 761; clarification). The identification of the limit
   with `φ_p` uses uniqueness. This is fine, since §4 precedes §5, but the dependency should be
   stated.
6. **Normal families** (line 759; clarification). `|φ_q(z)| ≤ e^{π |Im z|}` uses
   Phragmén–Lindelöf together with `|φ_q| ≤ 1` on `ℝ`; cite it.
