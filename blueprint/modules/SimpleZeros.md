# Module `SimpleZeros` (group A)

File: `PWExtremals/SimpleZeros.lean`. Imports `Interfaces`, `Competitors`, `BetaIntegral`.
Compiles with `lake build PWExtremals.SimpleZeros`. Supplies the interface `RealSimpleZeros`
(Lemma 2.3), the density limits (2.7) and the existence of the zero enumeration
(`ZeroEnumerationExistsStatement`, the hypothesis `ZeroEnumeration φ τ` of §§3–9).

## 1. Source

Lemma 2.3 (`u:lem:zeros`, tex 329–375) and (2.7) `eq:LC` (tex 331). Proof: Cartwright–Levinson
[Levin, p. 129] for (2.7) (tex 334); reduction to `0 < p < 1/2` by [BCOS, Theorem 1.4] (tex 334);
reduction to `mp ≤ 1` by [BCOS, proof of Lemma 3.2] (tex 336); the perturbation `φ_{p,ε}`
(tex 339–342), (2.9) `eq:perturb` (tex 345–347), the region `|ξ| > 1` (tex 349), (2.10) `eq:int1`
and (2.11) `eq:int2` (tex 350–353), the case `mp = 1` (tex 354–357), the case `mp < 1` and
`I(m,p)` (tex 359–374). Uses: Lemma 3.1 (tex 407: `n_±(R) = O(1+R)`), canonical product (tex 706),
the enumeration `τ_1 < τ_2 < ⋯` of the positive zeros (tex 192, used from §3 on).

## 2. Statements

**Definitions.**

```lean
def HasZeroOfOrder (φ : ℂ → ℂ) (t : ℂ) (m : ℕ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g t ≠ 0 ∧ ∀ z, φ z = (z - t) ^ m * g z
def zeroSplit (φ : ℂ → ℂ) (t ε : ℝ) (z : ℂ) : ℂ :=
  (t : ℂ) ^ 2 * ((1 - z / ((t : ℂ) - ε)) * (1 - z / ((t : ℂ) + ε))) *
    dslope (dslope φ t) t z
def zeroCountPos (φ : ℂ → ℂ) (R : ℝ) : ℕ :=
  Set.ncard {x : ℝ | 0 < x ∧ x ≤ R ∧ φ x = 0}
def zeroCountNeg (φ : ℂ → ℂ) (R : ℝ) : ℕ :=
  Set.ncard {x : ℝ | -R ≤ x ∧ x < 0 ∧ φ x = 0}
```

`zeroSplit φ t ε` is the paper's `φ_{p,ε}`. The literal quotient
`(1 - z/(t-ε))(1 - z/(t+ε))/(1 - z/t)² · φ(z)` evaluates to `0` at `z = t` under Lean's division,
while the true value is `≠ 0` when `m = 2`; the `dslope` form is entire (`differentiable_zeroSplit`)
and agrees with the quotient off `z = t` (`zeroSplit_eq`). The counts are without multiplicity
(after simplicity this is the paper's count; `ncard` of the finite zero set in a bounded interval).

**External inputs.**

```lean
def MultiplicityBoundInput (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ (t : ℝ) (m : ℕ), 2 ≤ m → HasZeroOfOrder φ t m →
    (m : ℝ) * p ≤ 1
def CartwrightLevinsonInput : Prop :=
  ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, f 0 = 1 → (∀ x : ℝ, (f x).im = 0) → RealSimpleZeros f →
    (∀ c : ℝ, 1 < c → (fun z ↦ f (c * z)) ∉ PW p) →
    Tendsto (fun R : ℝ ↦ (zeroCountPos f R : ℝ) / R) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ (zeroCountNeg f R : ℝ) / R) atTop (𝓝 1)
```

`MultiplicityBoundInput` is [BCOS, Lemma 3.2] in its corrected form (via the first variation
[BCOS, Lemma 3.1] with `r(z) = z²/(z-t)²`, admissible when `m p > 1`). It **replaces** the separate
appeal to [BCOS, Theorem 1.4] for `p ≥ 1/2`: for `p > 1/2` every `m ≥ 2` has `mp > 1`, and
`p = 1/2, m = 2` is the case `mp = 1` handled below. Sanity at `p = 2`: `sinc` has simple zeros, the
hypothesis `HasZeroOfOrder φ t m`, `m ≥ 2`, never holds; the input is true.
`CartwrightLevinsonInput` pins exact type `π` (as "`f(c·) ∉ PW^p` for `c > 1`") and reality; both
are needed: `sinc(πz/2)` (real, type `π/2`) and `e^{iπz/2} sinc(πz/2)` (type `π`, real simple
zeros `2ℤ \ {0}`, not real on `ℝ`) lie in `PW²` and have density `1/2`. Locator: the paper's
`[Levin, p. 129]` is B. Ya. Levin, *Lectures on entire functions* (AMS 1996), Lecture 17 "Zeros of
functions of class C" (not *Distribution of zeros*). Sanity: `sinc(πz)` satisfies all hypotheses
and `n_+(R) = ⌊R⌋`.

**Statements.**

```lean
def RealZerosStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ z : ℂ, φ z = 0 → z.im = 0
def ZeroOrderStatement : Prop :=
  ∀ φ : ℂ → ℂ, Differentiable ℂ φ → φ 0 ≠ 0 → ∀ t : ℂ, φ t = 0 → deriv φ t = 0 →
    ∃ m : ℕ, 2 ≤ m ∧ HasZeroOfOrder φ t m
def ZeroSplitMemStatement (p : ℝ) : Prop :=
  ∀ φ ∈ PW p, ∀ t ε : ℝ, t ≠ 0 → φ t = 0 → deriv φ t = 0 → 0 < ε → ε < |t| →
    zeroSplit φ t ε ∈ PW p
def ZeroSplitAdmissibleStatement (p : ℝ) : Prop :=
  ∀ φ ∈ Admissible p, ∀ t ε : ℝ, t ≠ 0 → φ t = 0 → deriv φ t = 0 → 0 < ε → ε < |t| →
    zeroSplit φ t ε ∈ Admissible p
def ZeroSplitDecreaseStatement (p : ℝ) : Prop :=
  ∀ φ ∈ PW p, ∀ (t : ℝ) (m : ℕ), t ≠ 0 → 2 ≤ m → HasZeroOfOrder φ t m → (m : ℝ) * p ≤ 1 →
    ∃ ε : ℝ, 0 < ε ∧ ε < |t| ∧ zeroSplit φ t ε ∈ PW p ∧
      lpMass p (zeroSplit φ t ε) < lpMass p φ
def SimpleZerosStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → RealSimpleZeros φ
def ZeroDensityStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ →
    Tendsto (fun R : ℝ ↦ (zeroCountPos φ R : ℝ) / R) atTop (𝓝 1) ∧
      Tendsto (fun R : ℝ ↦ (zeroCountNeg φ R : ℝ) / R) atTop (𝓝 1)
def ZeroEnumerationExistsStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∃ τ : ℕ → ℝ, ZeroEnumeration φ τ ∧ Tendsto τ atTop atTop
```

`ZeroSplitDecreaseStatement` contains `zeroSplit φ t ε ∈ PW p` in its conclusion; without it the
strict inequality would be vacuous (`lpMass` of a non-integrable function is `0`).
`ZeroSplitMemStatement` is the membership form used by `zeroSplitDecrease` (for `φ ∈ PW^p` with
arbitrary `φ(0)`); `ZeroSplitAdmissibleStatement` is its corollary (`zeroSplitAdmissible_of_mem`).
Neither carries a guard: both are only claimed for `0 < p` (for `p = -3/10`,
`φ = (1 - z/4)²(1 - z/5)³ cosh(πz)`, `t = 4`, `ε = 1`, the admissible form fails), and the
planned theorems carry `hp`. `ZeroEnumerationExistsStatement` closes an interface gap: six
modules (`PowerIdentity`, `ConformalImage`, `Monotonicity`, `PhaseMap`, `ZeroExpansion`,
`Uniqueness`) assume `ZeroEnumeration φ τ`; `.reflect` gives the enumeration `σ` of the negative
zeros through `z ↦ φ(-z)`. Its second conjunct is automatic (`ZeroEnumeration.tendsto_atTop`).

**Proved.**

```lean
theorem dslope_dslope_of_ne {φ : ℂ → ℂ} {t z : ℂ} (h0 : φ t = 0) (h1 : deriv φ t = 0)
    (hz : z ≠ t) : dslope (dslope φ t) t z = φ z / (z - t) ^ 2
theorem differentiable_zeroSplit {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (t ε : ℝ) :
    Differentiable ℂ (zeroSplit φ t ε)
theorem zeroSplit_eq {φ : ℂ → ℂ} {t ε : ℝ} (ht : t ≠ 0) (h0 : φ t = 0) (h1 : deriv φ t = 0)
    {z : ℂ} (hz : z ≠ t) :
    zeroSplit φ t ε z =
      (1 - z / ((t : ℂ) - ε)) * (1 - z / ((t : ℂ) + ε)) / (1 - z / t) ^ 2 * φ z
theorem zeroSplit_zero {φ : ℂ → ℂ} {t ε : ℝ} (ht : t ≠ 0) (h0 : φ t = 0) (h1 : deriv φ t = 0) :
    zeroSplit φ t ε 0 = φ 0
theorem zeroSplit_ofReal_add {φ : ℂ → ℂ} {t ε ξ : ℝ} (ht : t ≠ 0) (htε : |ε| < |t|)
    (h0 : φ t = 0) (h1 : deriv φ t = 0) (hξ : ξ ≠ 0) :
    zeroSplit φ t ε ((t + ξ : ℝ) : ℂ) =
      (((ξ ^ 2 - ε ^ 2) / (ξ ^ 2 * (1 - ε ^ 2 / t ^ 2)) : ℝ) : ℂ) * φ ((t + ξ : ℝ) : ℂ)
theorem simpleZeros_of {p : ℝ} (hR : RealZerosStatement p) (hM : MultiplicityBoundInput p)
    (hO : ZeroOrderStatement) (hD : ZeroSplitDecreaseStatement p) : SimpleZerosStatement p
theorem zeroDensity_of {p : ℝ} (hp : 0 < p) (hCL : CartwrightLevinsonInput)
    (hS : SimpleZerosStatement p) : ZeroDensityStatement p
theorem zeroOrder : ZeroOrderStatement
theorem zeroSplitAdmissible_of_mem {p : ℝ} (h : ZeroSplitMemStatement p) :
    ZeroSplitAdmissibleStatement p
theorem ZeroEnumerationExistsStatement.reflect {p : ℝ} {φ : ℂ → ℂ}
    (hE : ZeroEnumerationExistsStatement p) (h : IsExtremal p φ) :
    ∃ σ : ℕ → ℝ, ZeroEnumeration (fun z ↦ φ (-z)) σ ∧ Tendsto σ atTop atTop
theorem ZeroEnumeration.tendsto_atTop {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : Differentiable ℂ φ)
    (h0 : φ 0 ≠ 0) (h : ZeroEnumeration φ τ) : Tendsto τ atTop atTop
theorem ZeroEnumeration.exists_mem_Ioo {φ : ℂ → ℂ} {τ : ℕ → ℝ} (h : ZeroEnumeration φ τ)
    (hτ : Tendsto τ atTop atTop) {t : ℝ} (ht : 0 < t) (hφt : φ t ≠ 0) :
    ∃ n, t ∈ Ioo (τ n) (τ (n + 1))
```

`zeroSplit_ofReal_add` is (2.9). `simpleZeros_of` is the contradiction argument;
`zeroDensity_of` discharges the hypotheses of the Cartwright–Levinson input with
`IsExtremal.im_eq_zero` and `IsExtremal.comp_mul_not_mem_PW` (`Competitors`).
`ZeroEnumeration.tendsto_atTop` (identity theorem: bounded zeros `τ_n` would accumulate) and
`ZeroEnumeration.exists_mem_Ioo` (every non-zero `t > 0` lies in a gap `(τ_n, τ_{n+1})`) are
used by `boundaryExtension_of_boundaryArc` in `Uniqueness`.

**Planned.**

```lean
theorem realZeros {p : ℝ} (hp : 0 < p) : RealZerosStatement p
theorem zeroSplitMem {p : ℝ} (hp : 0 < p) : ZeroSplitMemStatement p
theorem zeroSplitDecrease {p : ℝ} (hp : 0 < p) (hB : BetaNegStatement) :
    ZeroSplitDecreaseStatement p
theorem simpleZeros {p : ℝ} (hp : 0 < p) (hM : MultiplicityBoundInput p) :
    SimpleZerosStatement p
theorem realSimpleZeros {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hM : MultiplicityBoundInput p)
    (h : IsExtremal p φ) : RealSimpleZeros φ
theorem zeroDensity {p : ℝ} (hp : 0 < p) (hM : MultiplicityBoundInput p)
    (hCL : CartwrightLevinsonInput) : ZeroDensityStatement p
theorem zeroEnumerationExists_of {p : ℝ} (hp : 0 < p) (hD : ZeroDensityStatement p) :
    ZeroEnumerationExistsStatement p
```

The admissible form follows from `zeroSplitMem` by `zeroSplitAdmissible_of_mem`.

## 3. Dependencies

- Inputs: `MultiplicityBoundInput` ([BCOS, Lemma 3.2] corrected / Lemma 3.1), `CartwrightLevinsonInput`
  (Levin, *Lectures on entire functions*, Lecture 17 "Zeros of functions of class C"; the paper's
  `[Levin, p. 129]`).
- `zeroEnumerationExists_of`: `ZeroDensityStatement` (same module) and the identity theorem; no
  input.
- `BetaIntegral`: `BetaNegStatement` (case `mp < 1`), and `betaI` as the limit integral.
- `Competitors`: `IsExtremal.im_eq_zero`, `comp_mul_not_mem_PW`, `HasExpTypeLE.dslope`, `.mul`,
  `.const`, `.id`, `.add`, `.const_mul`, `continuous_norm_rpow`, `eq_zero_of_integral_eq_zero`.
- Not needed: [BCOS, Theorem 1.4] (see §2), the reality input of the lead's draft (planned proof
  below).

## 4. Detailed proof

**A. `realZeros`** ([BCOS, Lemma 3.2], first part; *formalizable now*, medium).
1. `φ` is real on `ℝ` (`im_eq_zero`), hence `conj (φ (conj z)) = φ z` on `ℂ`: the difference is
   entire and vanishes on `ℝ`, which has accumulation points (identity theorem,
   `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`).
2. Let `φ(w) = 0`, `w = a + ib`, `b ≠ 0`. Then `φ(w̄) = 0`, and
   `φ(z) = ((z-a)² + b²) φ₂(z)` with `φ₂ = dslope (dslope φ w) w̄` entire (`sub_smul_dslope` twice,
   `differentiableOn_dslope`), of type `π` (`HasExpTypeLE.dslope`).
3. `δ = b²/(2(a²+b²))`: `r(x) = ((x-a)² + b² - δx²)/((x-a)² + b²) ∈ (0, 1]` on `ℝ`, `< 1` for
   `x ≠ 0` (discriminant). `ψ(z) = ((z-a)² + b² - δz²) φ₂(z)` is entire of type `π`
   (polynomial × `φ₂`), `ψ(0) = φ(0) = 1`, `|ψ(x)| = r(x)|φ(x)|` on `ℝ`, so `ψ ∈ Admissible p`.
4. `lpMass φ - lpMass ψ = ∫ (1 - r^p)|φ|^p > 0`: the integrand is continuous, `≥ 0` and `> 0` near
   any `x ≠ 0` close to `0` (where `φ ≠ 0`); `integral_pos_iff_support_of_nonneg` with an open
   nonempty support (`IsOpen.measure_pos`). Contradiction with extremality.

**B. `zeroOrder`** (*formalized*). `φ(0) ≠ 0` and the identity theorem give
`analyticOrderAt φ t ≠ ⊤` (`analyticOrderAt_eq_top`); let `n = analyticOrderNatAt φ t` and `g`
local with `φ = (z-t)^n g`, `g(t) ≠ 0` (`AnalyticAt.analyticOrderAt_ne_top`). `n ≥ 2` because
`φ(t) = 0` (`n ≠ 0`) and `φ'(t) = 0` (`n ≠ 1`, since then `φ'(t) = g(t)`). Global `G`:
`Function.update (fun z ↦ φ z / (z - t)^n) t (g t)`, entire (`Filter.EventuallyEq.differentiableAt_iff`
at `t`; quotient elsewhere).

**C. `zeroSplitMem` (membership in `PW^p`; the admissible form is `zeroSplitAdmissible_of_mem`)**
(*formalizable now*). Let `φ ∈ PW^p`, `0 < ε < |t|`.
1. Entire: `differentiable_zeroSplit`. Type: `dslope` twice keeps type `π`; the two linear factors
   and `t²` have type `0` (`HasExpTypeLE.const`, `.id`, `.const_mul`, `.add`); `.mul`, `.mono`.
2. Value at `0`: `zeroSplit_zero`.
3. Integrability: by `zeroSplit_ofReal_add`, `‖zeroSplit(t+ξ)‖ = ρ_ε(ξ)‖φ(t+ξ)‖` with
   `ρ_ε(ξ) = |1 - ε²/ξ²| / (1 - ε²/t²)`; for `|ξ| ≥ 1`, `ρ_ε ≤ (1 + ε²)/(1 - ε²/t²)`, a constant, so
   `‖·‖^p ≤ K‖φ‖^p`; on `|ξ| ≤ 1` the function is continuous (`Continuous.integrableOn_Icc`). Glue
   with `integrableOn_union` / `IntegrableOn.integrable_of_forall_notMem_eq_zero`-type lemmas.

**D. `zeroSplitDecrease`** (*formalizable now*, the hard part). Let `φ = (z-t)^m g`, `c = ‖g t‖ > 0`,
`a(ξ) = ‖g(t+ξ)‖^p` (continuous, `a(0) = c^p`), so `‖φ(t+ξ)‖^p = |ξ|^{mp} a(ξ)`. Take
`0 < ε < min(1, |t|/2)`; `κ = (1 - ε²/t²)^{-p} ∈ [1, (4/3)^p]`, `κ - 1 ≤ C₀ ε²` (mean value theorem).
1. *Identity.* Translating by `t` (`integral_add_right_eq_self`) and using C.3:
   `Δ(ε) := lpMass(zeroSplit) - lpMass φ = κ D(ε) + (κ - 1) lpMass φ` with
   `D(ε) = ∫ (|1 - ε²/ξ²|^p - 1) ‖φ(t+ξ)‖^p dξ` (an integrable integrand: difference of two
   integrable ones).
2. *Outer part.* For `|ξ| > 1`: `0 ≤ 1 - |1 - ε²/ξ²|^p ≤ ε²` (`1 - (1-u)^p ≤ u`, `0 ≤ u ≤ 1`,
   `p ≤ 1`), so `|D_out(ε)| ≤ ε² lpMass φ`.
3. *Inner part, rescaled.* `ξ = εv` (`Measure.integral_comp_mul_left`):
   `D_in(ε) = ε^{mp+1} J(ε)`, `J(ε) = ∫ 1_{|v| ≤ 1/ε} (|1 - v^{-2}|^p - 1) |v|^{mp} a(εv) dv`.
   Let `A = sup_{|ξ|≤1} a` (compactness).
4. *Case `mp < 1`.* Dominated convergence (`tendsto_integral_filter_of_dominated_convergence`,
   filter `𝓝[>] 0`) with bound `A · |(|1 - v^{-2}|^p - 1)| |v|^{mp}`, which is `≤ 2A` on `|v| ≤ 1`
   (there `|1 - v^{-2}|^p |v|^{mp} = |1 - v²|^p |v|^{(m-2)p} ≤ 1`) and `≤ A |v|^{mp-2}` on
   `|v| ≥ 1` (integrable since `mp < 1`). Pointwise limit `c^p (|1 - v^{-2}|^p - 1)|v|^{mp}
   = c^p · betaIntegrand m p v` (`v ≠ 0`). So `J(ε) → c^p I(m,p) < 0` (`BetaNegStatement`). For
   small `ε`: `J(ε) ≤ c^p I(m,p)/2`, and `Δ(ε) ≤ ε^{mp+1} c^p I(m,p)/2 + C ε² < 0` because
   `ε² = o(ε^{mp+1})` (`κ ≥ 1`, `J < 0`).
5. *Case `mp = 1`.* `J(ε) → -∞`: the part `|v| ≤ 1` is bounded by `2A`; on `1 < |v| ≤ 1/ε` the
   integrand is `≤ 0`, so for fixed `L > 1` and `ε < 1/L` it is at most the integral over
   `1 < |v| ≤ L`, which tends (dominated convergence on a compact set) to
   `-c^p ∫_{1<|v|≤L} (1 - (1 - v^{-2})^p)|v| dv ≤ -2p c^p log L` (`1 - (1-u)^p ≥ pu`). Then
   `Δ(ε) ≤ ε² (J(ε) + C) < 0` for small `ε`.
6. Return `ε` with `0 < ε < |t|`, membership from C.

The paper's sharper asymptotics (`c^p ε^{mp+1} I(m,p) + O(ε²)`, `-2pc^p ε² log(1/ε) + O(ε²)`) are
correct but not needed; only `limsup J < 0` (resp. `J → -∞`) is used, and the expansion
`|φ(t+ξ)|^p = c^p|ξ|^{mp} + O(|ξ|^{mp+1})` can be replaced by continuity of `a` at `0`.
Numerical check (scratch): `φ(x) = sinc²(πx/8) sinc⁴(3πx/16)`, double zero at `t = 8`, `p = 0.3`:
`Δ(ε)/(c^p ε^{1.6} I(2, 0.3)) = 0.60, 0.69, 0.79, 0.84` for `ε = 0.1, 0.05, 0.02, 0.01`, approaching
`1` at the predicted rate `ε^{1-mp} = ε^{0.4}`; `Δ(ε) < 0` throughout.

**E. Assembly.** `simpleZeros = simpleZeros_of (realZeros hp) hM zeroOrder
(zeroSplitDecrease hp betaNeg)`; `zeroDensity = zeroDensity_of hp hCL (simpleZeros hp hM)`.

**F. `zeroEnumerationExists_of`** (*formalizable now*, medium; no input). Let
`Z₊ = {t > 0 : φ t = 0}`.
1. `Z₊` is infinite: `n_+(R)/R → 1` forces `n_+(R) → ∞`.
2. `Z₊ ∩ (0, R]` is finite: `φ` is entire and `φ(0) = 1`, so its zeros are isolated
   (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), and `[0, R]` is compact
   (`IsCompact.finite`); in particular `inf Z₊ > 0`.
3. Define `τ 0 = 0` and `τ (n+1) = sInf {t | τ n < t ∧ φ t = 0}`. The set is non-empty by 1 and
   its infimum is attained (`IsClosed.csInf_mem` on `{t | τ n + δ ≤ t ∧ φ t = 0}` for a `δ > 0`
   given by 2), so `τ n < τ (n+1)` and no zero lies in `(τ n, τ (n+1))`.
4. Surjectivity onto `Z₊`: a zero `t > 0` has finitely many zeros below it (2), so it is some
   `τ n` (induction on that number). `τ n → ∞` is `ZeroEnumeration.tendsto_atTop` (proved).
(`Nat.nth` and `Nat.Subtype.orderIsoOfNat` enumerate subsets of `ℕ`, not of `ℝ`.)

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `dslope_dslope_of_ne`, `differentiable_zeroSplit`, `zeroSplit_eq`, `zeroSplit_zero`, `zeroSplit_ofReal_add`, `simpleZeros_of`, `zeroDensity_of`, `zeroOrder`, `zeroSplitAdmissible_of_mem`, `ZeroEnumerationExistsStatement.reflect`, `ZeroEnumeration.tendsto_atTop`, `ZeroEnumeration.exists_mem_Ioo` | proved | — |
| `zeroSplitMem` | to do, no input | medium (integrability glue) |
| `realZeros` | to do, no input | medium (identity theorem, strict integral inequality) |
| `zeroSplitDecrease` | to do, needs `BetaNegStatement` | hard (dominated convergence, two cases) |
| `simpleZeros`, `realSimpleZeros`, `zeroDensity` | one-liners | easy |
| `zeroEnumerationExists_of` | to do, needs `ZeroDensityStatement` | medium (enumeration of a discrete subset of `ℝ`) |

Remaining inputs after implementation: `MultiplicityBoundInput`, `CartwrightLevinsonInput`. (If
`realZeros` turns out to be costly, it can be supplied as the input "[BCOS, Lemma 3.2]" without
changing any statement, since `simpleZeros_of` takes it as a hypothesis.)

## 6. Source issues

- **NB (typo), tex 355.** `\varphi-p(t+\xi)` should be `\varphi_p(t+\xi)`.
- **NB (typo), tex 349.** In `∫_{|ξ|>1} |φ_{p,ε}(t+ξ)|^p dx` the variable is `dξ`.
- **NB (clarification), tex 350.** The constant `c` is not defined: `c = |φ_p^{(m)}(t)|/m!`, i.e.
  `φ_p(t+ξ) = c' ξ^m (1 + O(ξ))`, `|c'| = c`.
- **NB (clarification), tex 350–353, 361–362.** The remainders in (2.10), (2.11) are in fact
  `O(ε^{mp+2})`; the stated `O(ε²)` is correct but crude. In the case `mp < 1` the total remainder
  `O(ε²)` collects three terms (the factor `(1 - ε²/t²)^{-p} - 1 = O(ε²)`, the region `|ξ| > 1`, and
  the truncation of `∫_{|v|≥1}` at `1/ε`, which is `O(ε^{1-mp})` before multiplying by
  `ε^{mp+1}`). Since `mp + 1 < 2`, `ε² = o(ε^{mp+1})`: the claim is correct (also checked
  numerically). The `O(|ξ|^{mp+1})` expansion of `|φ_p|^p` can be replaced by continuity at `t` of
  `|φ_p(x)|^p/|x - t|^{mp}`.
- **NB (clarification), tex 334–336.** The published [BCOS, Theorem 1.4] states simplicity for all
  `p`; its proof (via [BCOS, Lemma 3.1] with `r = z²/(z-t)²`) needs `|φ_p|^p r ∈ L¹`, i.e. `mp > 1`,
  which for `m ≥ 2` holds iff `p > 1/2` or `m ≥ 3`. The case `p = 1/2`, `m = 2` (`mp = 1`) is
  exactly the case `mp = 1` of the present proof. Proposed simplification: cite only "by [BCOS,
  Lemma 3.1] applied to `r(z) = z²/(z-t)²`, a zero of order `m ≥ 2` has `mp ≤ 1`" and drop the
  restriction to `p < 1/2`; the argument then covers every `p > 0` (for `p > 1/2` there is nothing
  left to prove). Also note that this needs the corrected Lemma 3.1 (with the integrability
  hypothesis on `|φ|^p r`).
- **NB (gap), tex 334.** The Cartwright–Levinson theorem gives density `(h(π/2) + h(-π/2))/(2π)`;
  density `1` needs `φ_p` real and of exact type `π`. Exact type follows from minimality
  (`φ_p(cz)`, `c > 1`, would be a better competitor); worth one sentence. (Same entry as in
  `Competitors`.)
- **NB (clarification), tex 336–342.** `φ_{p,ε}` is entire because `m ≥ 2`; with `0 < ε < |t|/2`
  the factor `1 - ε²/t² ≥ 3/4`. The proof never uses `ε < 1` except to make `ε²/ξ² ≤ 1` on
  `|ξ| > 1`.
- Checked: (2.9), the `mp = 1` asymptotics `-2pc^p ε² log(1/ε) + O(ε²)`, and the identification of
  the rescaled limit with `I(m,p)` are correct.
