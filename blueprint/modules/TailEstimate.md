# Module `TailEstimate` (group A)

File: `PWExtremals/TailEstimate.lean`. Imports `Interfaces`, `Competitors`. Compiles with
`lake build PWExtremals.TailEstimate`. Supplies the interface `TailBound` (Lemma 2.1).
**Status: everything is proved; the only hypothesis is `BernsteinInput`** (`tailBound`).

## 1. Source

Lemma 2.1 (`u:lem:tail`, equation (2.1) `u:eq:tail`, tex 258–285):
`∫_{|x|>R} |φ_p|^p ≤ C/(1+R)` for `R ≥ 0`, with `C` depending only on `p` and `𝓜_p`.
Proof steps: Bernstein (tex 266), the local mass `c` (tex 266–268), the sinc competitor and the
threshold `A` (tex 269–275), the self competitor and `ε = A/(A+R)` (tex 277–284). Remark on
optimality (tex 286). Downstream uses: Lemma 3.3 (tex 487), (2.5) via Lemma 2.2 (tex 312), and
Lemma 5.1 (tex 754–761), which needs the bound **uniformly for `φ_q`, `q` near `p`**.

## 2. Statements

**External input.**

```lean
def BernsteinInput : Prop :=
  ∀ f : ℂ → ℂ, HasExpTypeLE f Real.pi → ∀ M : ℝ, (∀ x : ℝ, ‖f x‖ ≤ M) →
    ∀ x : ℝ, ‖deriv f x‖ ≤ Real.pi * M
```

Stated only for type `π` (the general-`σ` version is false for `σ < 0` unless `M ≥ 0` is added).
Sanity: `f = sinc(πz)` has `|f'| ≤ π`.

**Explicit constants.** `c(p) = 2^{-p-1/p}/(2π)`, `A(p, M) = max 2 (1/2 + (2/c)^{1/p} +
(2/c)^{1+1/p} M)`, `C(p, M) = 2 A(p, M) M`. They depend only on `(p, M)` and are monotone in `M`,
which is what Lemma 5.1 needs (with `M = 𝓜_q` bounded for `q` near `p`).

```lean
def localMassConst (p : ℝ) : ℝ := (2 : ℝ) ^ (-p - 1 / p) / (2 * Real.pi)
def tailThreshold (p M : ℝ) : ℝ :=
  max 2 (1 / 2 + (2 / localMassConst p) ^ (1 / p) +
    (2 / localMassConst p) ^ (1 + 1 / p) * M)
def tailConst (p M : ℝ) : ℝ := 2 * tailThreshold p M * M
```

**The three steps and the lemma** (all for `0 < p`, which the theorems take as hypothesis).

```lean
def LocalMassStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ ξ : ℝ, 1 / 2 ≤ ‖φ ξ‖ ^ p →
    localMassConst p ≤ ∫ x in Icc (ξ - 1 / 2) (ξ + 1 / 2), ‖φ x‖ ^ p
def ThresholdStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ t : ℝ, tailThreshold p (extremalValue p) ≤ |t| →
    ‖φ t‖ ^ p < 1 / 2
def TailEstimateStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → ∀ R : ℝ, 0 ≤ R →
    ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ tailConst p (extremalValue p) / (1 + R)
```

**Proved.**

```lean
theorem extremalValue_le_sincCompetitor (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    extremalValue p ≤
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p
theorem extremalValue_le_selfCompetitor (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    extremalValue p ≤
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖φ ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p
theorem tail_le_of_threshold (hp : 0 < p) (h : IsExtremal p φ) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ t : ℝ, A ≤ |t| → ‖φ t‖ ^ p ≤ 1 / 2) (R : ℝ) (hR : 0 ≤ R) :
    ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ 2 * A * extremalValue p / (1 + R)
theorem two_le_tailThreshold (p M : ℝ) : 2 ≤ tailThreshold p M
theorem tailEstimate_of_threshold (hp : 0 < p) (hT : ThresholdStatement p) :
    TailEstimateStatement p
theorem tailBound_of_tailEstimate (hT : TailEstimateStatement p) (h : IsExtremal p φ) :
    TailBound p φ
```

```lean
theorem localMassConst_pos (p : ℝ) : 0 < localMassConst p
theorem localMassConst_le_one (hp : 0 < p) : localMassConst p ≤ 1
theorem threshold (hp : 0 < p) (hL : LocalMassStatement p) : ThresholdStatement p
theorem localMass (hp : 0 < p) (hB : BernsteinInput) : LocalMassStatement p
theorem tailEstimate (hp : 0 < p) (hB : BernsteinInput) : TailEstimateStatement p
theorem tailBound (hp : 0 < p) (hB : BernsteinInput) (h : IsExtremal p φ) : TailBound p φ
```

**Uniformity in the exponent (for Lemma 5.1).** `MassDerivative` (group F) imports this module
and uses `TailEstimateUniformStatement` as a hypothesis of `ExponentRegularityStatement`; its
former copy `UniformTailBoundStatement`, with the same body, was removed at the consolidation.

```lean
def TailEstimateUniformStatement : Prop :=
  ∀ a b M : ℝ, 0 < a → ∃ C : ℝ, ∀ q ∈ Icc a b, ∀ φ : ℂ → ℂ, IsExtremal q φ →
    extremalValue q ≤ M → ∀ R : ℝ, 0 ≤ R →
      ∫ x in {x : ℝ | R < |x|}, ‖φ (x : ℂ)‖ ^ q ≤ C / (1 + R)
theorem tailEstimateUniform (hB : BernsteinInput) : TailEstimateUniformStatement
```

Proof: for `q ∈ [a, b]`, `c(q) ≥ 2^{-b-1/a}/(2π)`, so `2/c(q) ≤ K` and `A(q, 𝓜_q) ≤ A₀(a, b, M)`.

**Status: Lemma 2.1 is completely proved, conditional only on `BernsteinInput`, including the
uniform version.**

Sanity check `p = 2`, `φ = sinc(πz)`, `𝓜_2 = 1`: `c(2) ≈ 0.0281`, `A ≈ 608.3`, `C ≈ 1216.6`, and
indeed `∫_{|x|>R} sinc²(πx) ≤ 2/(π² R)`; `sinc²(πt) < 1/2` for `|t| ≥ 609`.

## 3. Dependencies

- `BernsteinInput` (Bernstein 1923; Levin, *Lectures on entire functions*, Lecture 28, confirmed;
  Boas, *Entire functions*, Thm 11.1.2, locator unverified) for `LocalMassStatement` only.
- `Competitors`: `IsExtremal.norm_le_one` (gives `M = 1` in Bernstein and `|φ(ay)|^p ≤ 1`),
  `IsExtremal.lpMass_eq`, `extremalValue_pos`, `sincCompetitor_mem_admissible`,
  `selfCompetitor_mem_admissible`, `lpMass_sincCompetitor`, `lpMass_selfCompetitor`,
  `norm_csinc_ofReal_le_one`, `norm_csinc_ofReal_le_inv`, `continuous_norm_rpow`.

## 4. Detailed proof

Notation: `M = 𝓜_p = lpMass p φ > 0`, `c = c(p)`, `θ = 2^{-1/p}` (so `θ^p = 1/2`).

**Step 1 (`LocalMassStatement`).** *Formalized (`localMass`), given `BernsteinInput`.*
1. `‖φ x‖ ≤ 1` on `ℝ` (`norm_le_one`) and `HasExpTypeLE φ π` (`h.1.1.1`), so Bernstein with
   `M = 1` gives `‖deriv φ y‖ ≤ π` for real `y`.
2. `y ↦ φ(y)` has derivative `deriv φ y` (`HasDerivAt.comp_ofReal`); the mean value inequality
   (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` on `s = univ`) gives
   `‖φ x - φ ξ‖ ≤ π |x - ξ|`.
3. If `‖φ ξ‖^p ≥ 1/2` then `‖φ ξ‖ ≥ θ` (`Real.rpow_le_rpow_iff` / `Real.rpow_inv_natCast_pow`-type
   manipulation: `θ^p = 1/2 ≤ ‖φ ξ‖^p`, monotonicity of `t ↦ t^p`). With `r = θ/(2π) < 1/2`,
   `‖φ x‖ ≥ θ/2` for `|x - ξ| ≤ r`, so `‖φ x‖^p ≥ (θ/2)^p = 2^{-1-p}`.
4. `∫_{Icc(ξ-1/2, ξ+1/2)} ‖φ‖^p ≥ ∫_{Icc(ξ-r, ξ+r)} ‖φ‖^p ≥ 2r · 2^{-1-p} = c`
   (`setIntegral_mono_set`, `setIntegral_mono_on` against the constant, `Real.volume_Icc`).

**Step 2 (`ThresholdStatement`).** *Formalized (`threshold`), given Step 1.* Suppose `|ξ| ≥ A` and
`‖φ ξ‖^p ≥ 1/2` (no intermediate-value argument is needed: work with "`≥ 1/2`" directly).
1. `L := |ξ| - 1/2 ≥ A - 1/2 > (2/c)^{1/p} > 0` (use `M ≥ 0`). Put `ε := (2/c)^{1/p}/L ∈ (0,1)`.
2. `extremalValue_le_sincCompetitor`: `M ≤ (1-ε)⁻¹ ∫ ‖φ y‖^p ‖sinc(εy/(1-ε))‖^p dy`.
3. Split `ℝ = J ∪ Jᶜ`, `J = Icc(ξ-1/2, ξ+1/2)` (`integral_add_compl`). On `J`: `|y| ≥ L > 0`, so
   `‖sinc(εy/(1-ε))‖ ≤ (1-ε)/(ε|y|) ≤ 1/(εL) = (2/c)^{-1/p}` (`norm_csinc_ofReal_le_inv`), hence
   `‖·‖^p ≤ c/2`. On `Jᶜ`: `‖·‖^p ≤ 1`.
4. With `m_J = ∫_J ‖φ‖^p`: `c ≤ m_J` (Step 1) and `m_J ≤ 1` (`‖φ‖ ≤ 1`, `|J| = 1`). Hence
   `∫ ≤ M - m_J (1 - c/2) ≤ M - c/2`, using `c ≤ 1`.
5. `(1-ε) M ≤ M - c/2`, i.e. `c/2 ≤ ε M = (2/c)^{1/p} M / L`, i.e. `L ≤ (2/c)^{1+1/p} M`
   (`Real.rpow_add`, `Real.rpow_one`). Then `|ξ| ≤ 1/2 + (2/c)^{1+1/p} M < A`, a contradiction.

**Step 3 (`tail_le_of_threshold`).** *Formalized.* For `R > 0`, `ε = A/(A+R)`, `a = ε/(1-ε) = A/R`.
`G(y) = ‖φ y‖^p ‖φ(ay)‖^p ≤ ‖φ y‖^p`, and `≤ ‖φ y‖^p / 2` on `S = {R < |y|}` (there `|ay| > A`).
So `∫ G ≤ M - (∫_S ‖φ‖^p)/2`; with `M ≤ (1-ε)⁻¹ ∫ G` this gives `∫_S ‖φ‖^p ≤ 2εM =
2AM/(A+R) ≤ 2AM/(1+R)` (`A ≥ 1`). `R = 0` is trivial. Lean: `integral_add_compl`,
`setIntegral_mono_on`, `measurableSet_lt`.

**Assembly.** `tailEstimate_of_threshold` (formalized, uses `A ≥ 2`) and
`tailBound_of_tailEstimate` (formalized).

## 5. Implementation plan

Done: `tailBound (hp) (hB) (h) : TailBound p φ` and the explicit `tailEstimate`. Nothing is left
in this module. `BernsteinInput` remains an input (Bernstein's inequality is not in Mathlib); if it
is ever proved, it should be proved in the generality stated (type `π`, bounded on `ℝ`).

## 6. Source issues

- **NB (gap), tex 264–275.** The argument only bounds points `ξ` with `|φ_p(ξ)|^p = 1/2` exactly.
  To conclude `|φ_p(t)|^p ≤ 1/2` for all `|t| ≥ A` one needs an intermediate-value step (if
  `|φ_p(t)|^p > 1/2` at some large `t`, there is a larger `ξ` with `|φ_p(ξ)|^p = 1/2`, because
  `|φ_p|^p` is integrable). Simpler: run the argument at any `ξ` with `|φ_p(ξ)|^p ≥ 1/2`. Proposed
  text: "suppose `|ξ| ≥ 2` and `|φ_p(ξ)|^p ≥ 1/2`".
- **NB (clarification), tex 266–268.** `|φ_p'| ≤ π` does not keep `|φ_p|` away from `0` on the whole
  interval `|x - ξ| ≤ 1/2` (`π/2` may exceed `2^{-1/p}`); the lower bound comes from the smaller
  interval `|x - ξ| ≤ 2^{-1/p}/(2π)`, giving `c = 2^{-p-1/p}/(2π)`. Also "an absolute constant `c`,
  depending only on `p`" is self-contradictory; drop "absolute".
- **NB (clarification), tex 269–271.** "the `L^p` integral ... exceeds `𝓜_p`" should be "is at
  least `𝓜_p`". In the display the last term should be `c_ξ/(ε^p(|ξ|-1/2)^p)` with
  `c_ξ = ∫_{|x-ξ|≤1/2} |φ_p|^p`; the printed form follows because `c_ξ ≤ 1` (`|φ_p| ≤ 1`) and
  `c ≤ c_ξ`. The factor `1/(1-ε)` is the Jacobian of `y = (1-ε)x`; after the substitution the sinc
  factor is `sinc(εy/(1-ε))`, bounded by `(1-ε)/(ε|y|) ≤ 1/(ε|y|)` (a harmless factor `(1-ε)^p` is
  dropped).
- **NB (clarification), tex 273–275.** The choice of `ε` requires `ε < 1`, i.e.
  `|ξ| - 1/2 > (2/c)^{1/p}`, which is where `max(·, 1)` comes from; the simplification
  `(2/c)^{1/p} max(2𝓜_p/c, 1) = (2/c)^{1/p+1}𝓜_p` needs `c ≤ 2𝓜_p`, true because
  `c ≤ c_ξ ≤ 𝓜_p`. Also `A ≥ 2` must be imposed separately (`A = max(2, ...)`).
- **NB (clarification), tex 260 / 754–761.** Lemma 5.1 applies the tail bound to `φ_q` for `q`
  near `p` and needs a constant uniform in `q`. The proof gives the explicit
  `C = 2A𝓜_p`, `A = A(p, 𝓜_p)`, continuous in `p` and increasing in `𝓜_p`; it would help to say so
  in the statement ("with `C` bounded when `p` ranges over a compact subset of `(0,∞)`").
  Formalized as `TailEstimateStatement` with `tailConst p (extremalValue p)`.
- Checked: the second competitor display (`a = ε/(1-ε)`), the bound `∫_{|x|≥A/a} ≤ 2ε𝓜_p` and the
  choice `ε = A/(A+R)` (giving `A/a = R` and `C = 2A𝓜_p`, using `A ≥ 1`) are correct.
