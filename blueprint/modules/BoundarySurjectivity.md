# Module `BoundarySurjectivity` (group C)

File: `PWExtremals/BoundarySurjectivity.lean`. Imports `Interfaces` only.

## 1. Source

Lemma 3.7 (`lem:boundary-surjectivity`, tex lines 667–690; it comes after Theorem 3.6
`e:cf:onto` in the compiled source, and the blueprint README called it "Lemma 3.6" before the
consolidation).

> Let `D ⊊ ℂ` be a simply connected domain and `F : ℍ → D` univalent. Suppose that for almost
> every `x ∈ ℝ`, `F(z)` tends to a finite point of `∂D` as `z → x` in `ℍ`. Then `F(ℍ) = D`.

Proof in the paper: `f = R ∘ F ∘ T` (`T : 𝔻 → ℍ` Möbius, `R : D → 𝔻` Riemann map, `f(0) = 0`)
has radial limits of modulus one a.e., hence is inner, so `Σ|a_n|² = 1`; univalence and the
area formula give `Σ n|a_n|² = area(f(𝔻))/π ≤ 1`; hence `f(z) = a_1 z`, `|a_1| = 1`.

## 2. Statements

**Coefficient lemma** (proved). If `a_0 = 0`, `Σ|a_n|² = 1` and `Σ n|a_n|² = s ≤ 1` (the
second series *convergent*: with `tsum` the hypothesis would hold by junk value for divergent
series such as `a_n ∝ 1/n`), then `a_n = 0` for `n ≥ 2` and `|a_1| = 1`; the power series is
the rotation `a_1 z`.

```lean
theorem coeff_eq_zero_of_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0)
    (h1 : HasSum (fun n ↦ ‖a n‖ ^ 2) 1) {s : ℝ}
    (h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2) s) (hs : s ≤ 1) :
    (∀ n, 2 ≤ n → a n = 0) ∧ ‖a 1‖ = 1
theorem eq_mul_of_hasSum {a : ℕ → ℂ} (h0 : a 0 = 0) (h1 : HasSum (fun n ↦ ‖a n‖ ^ 2) 1)
    {s : ℝ} (h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * ‖a n‖ ^ 2) s) (hs : s ≤ 1) {z w : ℂ}
    (hz : HasSum (fun n ↦ a n * z ^ n) w) : w = a 1 * z ∧ ‖a 1‖ = 1
```

**External inputs.**

```lean
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

def RiemannMappingInput : Prop :=
  ∀ D : Set ℂ, IsOpen D → IsSimplyConnected D → D ≠ univ → ∀ w₀ ∈ D,
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R D ∧ InjOn R D ∧ R '' D = ball 0 1 ∧ R w₀ = 0

def UnimodularParsevalInput : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) (ball 0 1) →
    (∀ᵐ θ : ℝ, Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * exp ((θ : ℂ) * I))‖) (𝓝[<] 1) (𝓝 1)) →
    HasSum (fun n ↦ ‖taylorCoeff f n‖ ^ 2) 1

def AreaInequalityInput : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
    MapsTo f (ball 0 1) (ball 0 1) →
    ∃ s ≤ 1, HasSum (fun n : ℕ ↦ (n : ℝ) * ‖taylorCoeff f n‖ ^ 2) s
```

**Lemma 3.7.**

```lean
def BoundarySurjectivityStatement : Prop :=
  ∀ (D : Set ℂ) (F : ℂ → ℂ), IsOpen D → IsSimplyConnected D → D ≠ univ →
    DifferentiableOn ℂ F upperHalfPlane → InjOn F upperHalfPlane →
    MapsTo F upperHalfPlane D →
    (∀ᵐ x : ℝ, ∃ w ∈ frontier D, Tendsto F (𝓝[upperHalfPlane] (x : ℂ)) (𝓝 w)) →
    F '' upperHalfPlane = D
```

Planned (implementation phase):

```lean
theorem boundarySurjectivity (hR : RiemannMappingInput) (hP : UnimodularParsevalInput)
    (hA : AreaInequalityInput) : BoundarySurjectivityStatement
```

Non-vacuity: `D = ℍ`, `F = id` satisfies all hypotheses (`ℍ` is convex, hence simply connected;
`frontier ℍ = ℝ`). For `D = Δ_p` the hypotheses on `D` are proved in `ImageDomain`.

## 3. Dependencies

| Used | Kind | Source |
| --- | --- | --- |
| `RiemannMappingInput` | external input | Ahlfors, *Complex Analysis*, Ch. 6 §1; Mathlib has only private partial results in `Mathlib/Analysis/Complex/RiemannMapping.lean` |
| `UnimodularParsevalInput` | external input (missing Mathlib theory: Hardy space `H²`) | Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces*, §1.1, §2.4 (sections to be checked) |
| `AreaInequalityInput` | external input (area formula for univalent maps of `𝔻`, `area f(𝔻) = π Σ n|a_n|²`; not Gronwall's area theorem, which concerns the exterior class `Σ`) | Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3 (sections to be checked) |
| `coeff_eq_zero_of_hasSum`, `eq_mul_of_hasSum` | same module | proved |

No interface result.

## 4. Detailed proof of `BoundarySurjectivityStatement`

Let `D`, `F` be as in the statement.

1. *Cayley map* — formalizable now. `T(ζ) = i(1 + ζ)/(1 - ζ)` maps `ball 0 1` bijectively onto
   `ℍ`, is holomorphic there (`DifferentiableOn.div`), and extends continuously to
   `∂𝔻 \ {1}` with `T(e^{iθ}) = -cot(θ/2) ∈ ℝ`; `T(0) = i`. Radial approach `r e^{iθ} → e^{iθ}`
   (`r → 1⁻`) gives `T(r e^{iθ}) → -cot(θ/2)` inside `ℍ`.
2. *Riemann map* — external input `RiemannMappingInput` with `w₀ = F(i) ∈ D`: `R : D → 𝔻`
   holomorphic, injective, onto, `R(F(i)) = 0`.
3. *`R` is proper* — formalizable now. `R` is analytic on the connected open set `D` and not
   constant, so it is an open map (`AnalyticOnNhd.is_constant_or_isOpen`); an injective
   continuous open map is a homeomorphism onto its image. Hence if `w_k ∈ D`, `w_k → w ∈ ∂D`,
   then `‖R(w_k)‖ → 1`: otherwise `R(w_k)` has a subsequence in a closed ball `ρ < 1`, whose
   preimage is compact in `D` (`IsCompact.image` of the inverse), forcing a limit point of
   `w_k` in `D`.
   Only "`F(z)` leaves every compact subset of `D`" is used; boundary points of `D` that are not
   reached are irrelevant.
4. *`f = R ∘ F ∘ T`* — formalizable now. Holomorphic on `𝔻` (composition; `F ∘ T` maps into
   `D`), injective, `f(𝔻) ⊆ 𝔻`, `f(0) = 0` so `taylorCoeff f 0 = 0`.
5. *Unimodular radial limits a.e.* — formalizable now (measure theory). The set
   `E = {x : F(z) ↛ ∂D}` is Lebesgue-null by hypothesis. `θ ↦ -cot(θ/2)` is a `C¹`
   diffeomorphism of `(0, 2π)` onto `ℝ`, so `{θ : -cot(θ/2) ∈ E}` is null
   (`MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` applied to the
   inverse `2 arccot(-x)`), and so is `2πℤ`. For the other `θ`, steps 1 and 3 give
   `‖f(r e^{iθ})‖ → 1`. Extend from `(0, 2π)` to `ℝ` by periodicity.
6. *Parseval* — external input `UnimodularParsevalInput`: `Σ ‖a_n‖² = 1`.
   (It is provable: `Σ |a_n|² r^{2n} = (2π)⁻¹ ∫ |f(r e^{iθ})|² dθ` by Parseval on circles
   (`tsum_sq_fourierCoeff`, or orthogonality of `e^{inθ}` for an absolutely convergent series);
   dominated convergence (`|f| ≤ 1`) gives the limit `1` as `r → 1⁻`, monotone convergence the
   left side. No inner-function theory is needed: only `|f(re^{iθ})| → 1` a.e. is used.)
7. *Area* — external input `AreaInequalityInput`: `Σ n ‖a_n‖² = s ≤ 1`.
   (Provable from `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` for the injective
   map `f` on `ball 0 r`, the Jacobian `|f'|²` of a holomorphic map, and
   `∫_{|z|<r} |f'|² = π Σ n |a_n|² r^{2n}` (polar coordinates and Parseval); `area(f(𝔻)) ≤ π`.)
8. *Coefficients* — proved: `coeff_eq_zero_of_hasSum` gives `a_n = 0` (`n ≥ 2`), `‖a_1‖ = 1`.
9. *Conclusion* — formalizable now. By `Complex.hasSum_taylorSeries_on_ball` and
   `eq_mul_of_hasSum`, `f(ζ) = a_1 ζ` on `𝔻`, so `f(𝔻) = 𝔻`. Then
   `F(ℍ) = F(T(𝔻)) = R⁻¹(f(𝔻)) = R⁻¹(𝔻) ∩ D = D` (using `R '' D = ball 0 1` and injectivity
   of `R` on `D`).

## 5. Implementation plan

- Proved now: `coeff_eq_zero_of_hasSum`, `eq_mul_of_hasSum`.
- To prove: `boundarySurjectivity` from the three inputs (steps 1, 3, 4, 5, 9 formalizable now).
  Difficulty: medium–hard (≈450–600 lines; review C: Cayley bijectivity, the properness of `R`
  and the null-set transfer each take 100 lines or more); the measure-theoretic transfer in
  step 5 and the properness in step 3 are the longest parts.
- Optional: replace `UnimodularParsevalInput` and `AreaInequalityInput` by proofs (each ≈200–400
  lines; Parseval on circles is the common core).

## 6. Source issues

- **Clarification** (tex 671–689): the argument is correct. (i) "Inner" needs only
  `|f(re^{iθ})| → 1` for a.e. `θ`, which follows from the hypothesis via the Cayley map
  (null sets are preserved) and the properness of `R`; (ii) `Σ_{n≥1}|a_n|² = 1` is
  `‖f‖²_{H²} = 1` and follows from Parseval on circles and dominated convergence, no Hardy-space
  theory needed; (iii) `Σ n|a_n|² = area(f(𝔻))/π` uses univalence (area without multiplicity);
  (iv) the normalization `f(0) = 0` requires choosing `R` with `R(F(T(0))) = 0`;
  (v) `D ≠ ℂ` is used for the existence of `R`; unreached boundary points of `D` play no role.
- **Clarification** (tex 666): the lemma assumes `F(ℍ) ⊆ D`; in the application this is the
  unproved step "`Ψ_p` maps `ℍ` into `Δ_p`" (see `ConformalImage`). Without it the lemma fails:
  `z ↦ z²` maps `ℍ` onto `ℂ \ [0, ∞)` with real boundary values in `∂ℍ`, and meets `ℍ`.
