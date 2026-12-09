# Module `LocalMaximal` (group A)

File: `PWExtremals/LocalMaximal.lean`. Imports `Interfaces`, `Competitors`. Compiles with
`lake build PWExtremals.LocalMaximal`. Supplies the interface `LocalBound` (estimate (2.5)).

## 1. Source

- Lemma 2.2 (`u:lem:local`, (2.2) `u:eq:peetre`, tex 288–311): for fixed `p, N > 0` there is `C`
  with `|f(x)|^p + |f'(x)|^p ≤ C ∫ |f(t)|^p (1+|x-t|)^{-N} dt` for all `f ∈ PW^p`, `x ∈ ℝ`.
  Proof: `f = η ∗ f`, `f' = η' ∗ f` with `η̂ = 1` on `[-π, π]`; Hölder for `p ≥ 1`; for `p < 1` the
  pointwise bound (2.3) `eq:point`, the bound (2.4) `eq:onone`, the triangle inequality
  `1 + |y - t| ≤ (1 + |x - y|)(1 + |x - t|)` and absorption of a supremum (tex 301–310).
- (2.5) `u:eq:local` (tex 312–316): `|φ_p(x)|^p + |φ_p'(x)|^p ≤ C/(1+|x|)`, from Lemma 2.2 with
  `N = 2` and Lemma 2.1.
- (2.6) `eq:local-holder` (tex 317–322): for `|x| ≥ 2`, `|u|, |v| ≤ 1`,
  `||φ_p(x+u)|^p - |φ_p(x+v)|^p| ≤ C|u - v|^{min(p,1)}/(1+|x|)`.
- Later uses: Lemma 3.1 (tex 400), Lemma 5.1 (tex 761, "Lemma~\ref{u:eq:peetre}").

## 2. Statements

**External inputs.**

```lean
def ReproducingInput : Prop :=
  ∃ η : 𝓢(ℝ, ℂ), ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, ∀ x : ℝ,
    f x = ∫ t : ℝ, η (x - t) * f t ∧ deriv f x = ∫ t : ℝ, deriv (⇑η) (x - t) * f t
def PlancherelPolyaInput : Prop :=
  ∀ p : ℝ, 0 < p → ∀ f ∈ PW p, ∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M
```

`ReproducingInput` is guarded by `0 < p`: with Mathlib's `rpow`, `cosh(πz) ∈ PW p` for `p < 0`
and the convolution is not integrable. It only asks for *some* Schwartz `η` (the Fourier condition
is what makes it true, but the proof only uses decay). It is true for every `p > 0`: `f` is bounded
on `ℝ` (Plancherel–Pólya) and `f̂` is a distribution supported in `[-π, π]` (Paley–Wiener–Schwartz),
and `1 - η̂` vanishes to infinite order on `[-π, π]`.

**Lemma 2.2 and its real-variable cores.**

```lean
def peetreIntegral (p N : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, ‖f t‖ ^ p * (1 + |x - t|) ^ (-N)
def PeetreStatement (p N : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f ∈ PW p, ∀ x : ℝ, ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤ C * peetreIntegral p N f x
def PeetreBoundedStatement (p N : ℝ) : Prop :=
  ∃ C : ℝ, ∀ f ∈ PW p, (∃ M : ℝ, ∀ x : ℝ, ‖f x‖ ≤ M) →
    ∀ x : ℝ, ‖f x‖ ^ p + ‖deriv f x‖ ^ p ≤ C * peetreIntegral p N f x
def PeetreBootstrapStatement : Prop :=
  ∀ p N K : ℝ, 0 < p → p < 1 → 0 ≤ N → 0 ≤ K → ∀ g h : ℝ → ℝ, (∀ t, 0 ≤ g t) →
    BddAbove (range g) → (∀ y, Integrable fun t ↦ g t ^ p * (1 + |y - t|) ^ (-N)) →
    (∀ x, g x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p))) → (∀ x, 0 ≤ h x) →
    (∀ x, h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p))) →
    ∀ x, h x ^ p ≤ K * ∫ t, g t ^ p * (1 + |x - t|) ^ (-N)
def PeetreHolderStatement : Prop :=
  ∀ p N K : ℝ, 1 ≤ p → 0 ≤ N → 0 ≤ K → ∀ g h : ℝ → ℝ, Continuous g → (∀ t, 0 ≤ g t) →
    (∀ y, Integrable fun t ↦ g t ^ p * (1 + |y - t|) ^ (-N)) →
    (∀ x, 0 ≤ h x) → (∀ x, h x ≤ K * ∫ t, g t * (1 + |x - t|) ^ (-(N / p + 2))) →
    ∀ x, h x ^ p ≤ (2 * K) ^ p * ∫ t, g t ^ p * (1 + |x - t|) ^ (-N)
```

**(2.5) and (2.6).**

```lean
def LocalBoundStatement (p : ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, IsExtremal p φ → LocalBound p φ
def LocalHolderStatement (p : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
    |‖φ ((x + u : ℝ) : ℂ)‖ ^ p - ‖φ ((x + v : ℝ) : ℂ)‖ ^ p| ≤
      C * |u - v| ^ min p 1 / (1 + |x|)
```

(2.6) is stated for all real `x` (it holds there, see §4); this is stronger than the paper's
`|x| ≥ 2`.

**Proved.**

```lean
theorem localBound_of {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (hP : PeetreBoundedStatement p 2)
    (hT : TailBound p φ) (h : IsExtremal p φ) : LocalBound p φ
theorem peetreIntegral_two_le {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ) {C : ℝ}
    (hC : ∀ R : ℝ, 0 ≤ R → ∫ x in {x : ℝ | R < |x|}, ‖φ x‖ ^ p ≤ C / (1 + R)) (x : ℝ) :
    peetreIntegral p 2 φ x ≤ (2 * max C 0 + 2 * extremalValue p) / (1 + |x|)
theorem bootstrap_key {p N : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hN : 0 ≤ N) {a W V U Mv : ℝ}
    (ha : 0 ≤ a) (hW : 1 ≤ W) (hV : 1 ≤ V) (hU : 1 ≤ U) (hWVU : W ≤ V * U)
    (hM : a ^ p * W ^ (-N) ≤ Mv) :
    a * U ^ (-(N / p)) ≤ V ^ (N / p) * Mv ^ ((1 - p) / p) * (a ^ p * W ^ (-N))
theorem peetreBootstrap : PeetreBootstrapStatement
theorem peetre_of_bounded {p N : ℝ} (hp : 0 < p) (hPP : PlancherelPolyaInput)
    (h : PeetreBoundedStatement p N) : PeetreStatement p N
theorem IsExtremal.exists_bound {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ) :
    ∃ M : ℝ, ∀ x : ℝ, ‖φ x‖ ≤ M
```

**Planned.**

```lean
theorem peetreHolder : PeetreHolderStatement
theorem peetreBounded {p N : ℝ} (hp : 0 < p) (hN : 0 < N) (hR : ReproducingInput) :
    PeetreBoundedStatement p N
theorem peetre {p N : ℝ} (hp : 0 < p) (hN : 0 < N) (hR : ReproducingInput)
    (hPP : PlancherelPolyaInput) : PeetreStatement p N
theorem localBound {p : ℝ} (hp : 0 < p) (hR : ReproducingInput) (hB : BernsteinInput) :
    LocalBoundStatement p      -- from localBound_of, peetreBounded, TailEstimate.tailBound;
                               -- needs an import of TailEstimate, or a later home
theorem localHolder_of {p : ℝ} {φ : ℂ → ℂ} (hp : 0 < p) (h : IsExtremal p φ)
    (hL : LocalBound p φ) : LocalHolderStatement p φ
```

Sanity `p = 2`, `φ = sinc(πz)`: `|φ|² + |φ'|² ≲ 1/(1+x²) ≤ C/(1+|x|)`; (2.6) holds with exponent 1.

`PeetreStatement` and `PeetreBoundedStatement` carry no guard on `p, N` and are only claimed for
`0 < p`, `0 < N` (stated in their docstrings): with `N < 0` the integrand of `peetreIntegral` need
not be integrable and the Bochner integral is `0` (e.g. `sinc(πz)`, `p = 2`, `N = -2`, `x = 0`),
and for `p < 0`, `(1 + n z²) cosh(πz) ∈ PW^p` has value `1` at `0` and mass `→ 0`. The planned
theorems carry `hp` and `hN`.

## 3. Dependencies

- `ReproducingInput` (Paley–Wiener–Schwartz; e.g. Hörmander, *ALPDO I*, Thm 7.3.1, with
  Plancherel–Pólya) for `peetreBounded`.
- `PlancherelPolyaInput` (Plancherel–Pólya, Comment. Math. Helv. 10 (1937), 110–163, confirmed;
  Levin, *Lectures*, Lecture 20, locator unverified) only for the general-`f` `PeetreStatement`.
  **Not** needed for (2.5)/(2.6): `‖φ‖ ≤ 1` (`Competitors`).
- `localBound`: `localBound_of` (proved), `peetreBounded` (`ReproducingInput`) and
  `TailEstimate.tailBound` (`BernsteinInput`); this needs an import of `TailEstimate` (not
  imported here) or a later home.
- Interface `TailBound p φ` (from `TailEstimate`) for `localBound_of`.
- `Competitors`: `IsExtremal.norm_le_one`, `lpMass_eq`, `continuous_norm_rpow`.

## 4. Detailed proof

**A. Kernel decay** (*formalizable now*). For `η : 𝓢(ℝ, ℂ)` and `k : ℕ`:
`(1 + |s|)^k ‖η s‖ ≤ C_k` and the same for `deriv η`, from
`SchwartzMap.one_add_le_sup_seminorm_apply` with `n = 0` (`norm_iteratedFDeriv_zero`) and for
`SchwartzMap.derivCLM ℝ ℂ η` (`SchwartzMap.derivCLM_apply`: its coercion is `deriv η`). Take
`k = ⌈N/p⌉₊ + 2` and `K = max C_k C'_k`; then `‖η s‖, ‖η' s‖ ≤ K (1+|s|)^{-(N/p+2)}`
(`Real.rpow_le_rpow_of_exponent_le` on base `≥ 1`, `Real.rpow_natCast`, `Real.rpow_neg`).

**B. Pointwise bound** (*formalizable now, given the input*). For bounded `f ∈ PW^p`:
`‖f x‖ = ‖∫ η(x-t) f(t)‖ ≤ ∫ ‖η(x-t)‖ ‖f t‖ ≤ K ∫ ‖f t‖ (1+|x-t|)^{-(N/p+2)}`
(`norm_integral_le_integral_norm`, `integral_mono_of_nonneg`), same for `f'`. The right side is
integrable: for `p < 1`, `‖f‖ ≤ B^{1-p} ‖f‖^p`; for `p ≥ 1`, `‖f‖ ≤ B` and
`(1+|s|)^{-(N/p+2)}` is integrable (`integrable_one_add_norm` (checked), in `Mathlib/Analysis/SpecialFunctions/JapaneseBracket`).

**C. Bootstrap, `0 < p < 1`** (*formalized: `bootstrap_key`, `peetreBootstrap`*). Let `w_y(t) = (1+|y-t|)`,
`I(y) = ∫ g^p w_y^{-N}`, `M(y) = ⨆ x, g(x)^p w_y(x)^{-N}` (`BddAbove` by `B^p`, since `w ≥ 1`).
1. `g(t)^p ≤ M(y) w_y(t)^N` (`le_ciSup`), so `g(t) = g(t)^p (g(t)^p)^{(1-p)/p} ≤
   g(t)^p (M(y) w_y(t)^N)^{(1-p)/p}` (`Real.rpow_add`, `Real.rpow_le_rpow`; the case `g t = 0` is
   trivial).
2. `w_x(t)^{-N/p} ≤ w_x(y)^{N/p} w_y(t)^{-N/p}` from `w_y(t) ≤ w_x(y) w_x(t)`.
3. Pointwise `g(t) w_x(t)^{-N/p} ≤ w_x(y)^{N/p} M(y)^{(1-p)/p} · g(t)^p w_y(t)^{-N}` (exponents:
   `N(1-p)/p - N/p = -N`), hence `∫ g w_x^{-N/p} ≤ w_x(y)^{N/p} M(y)^{(1-p)/p} I(y)`
   (`integral_mono_of_nonneg`, needs only integrability of the right side).
4. With `hg`: `g(x)^p w_y(x)^{-N} ≤ K^p M(y)^{1-p} I(y)^p`; `ciSup_le` gives
   `M(y) ≤ K^p M(y)^{1-p} I(y)^p`, hence `M(y) ≤ K I(y)` (divide by `M(y)^{1-p}` if `M(y) > 0`;
   **this is where finiteness of `M(y)` is used**).
5. With `hh` and step 3 at `y = x`: `h(x) ≤ K M(x)^{(1-p)/p} I(x) ≤ K (K I(x))^{(1-p)/p} I(x)`,
   so `h(x)^p ≤ K^p (K I(x))^{1-p} I(x)^p = K I(x)`.

**D. Hölder, `p ≥ 1`** (*formalizable now*). `h(x) ≤ K ∫ w^{-2/p'} · (w^{-2/p} w^{-N/p} g)` and
Hölder (`integral_mul_le_Lp_mul_Lq_of_nonneg`, with `Real.HolderConjugate`; for `p = 1` direct) with
`∫ (1+|s|)^{-2} ds = 2` give `h(x)^p ≤ K^p 2^{p-1} I(x) ≤ (2K)^p I(x)`.

**E. Lemma 2.2.** `peetreBounded`: combine A–D with `g = ‖f‖`, `h = ‖f‖` and `h = ‖f'‖`, and add;
`C = 2K` (`p < 1`) or `2(2K)^p` (`p ≥ 1`). `peetre` follows by `peetre_of_bounded` (proved).

**F. (2.5)** (*formalized: `peetreIntegral_two_le`, `localBound_of`*). `C₁` from `PeetreBoundedStatement p 2` (applied with `M = 1`),
`C_T` from `TailBound`. Split at `S = {t | |x|/2 < |t|}`: on `S` the weight is `≤ 1` and
`∫_S ‖φ‖^p ≤ C_T/(1+|x|/2) ≤ 2C_T/(1+|x|)`; on `Sᶜ`, `|x-t| ≥ |x|/2`, the weight is
`≤ (1+|x|/2)^{-2} ≤ 2/(1+|x|)` and `∫ ≤ 𝓜_p`. Hence `C = max C₁ 0 · (2C_T + 2𝓜_p)`.

**G. (2.6)** (*formalizable now*). Let `C` be from `LocalBound`. For `|s| ≤ 1`:
`1 + |x+s| ≥ max(1, |x|) ≥ (1+|x|)/2`, so `‖φ(x+s)‖^p, ‖φ'(x+s)‖^p ≤ 2C/(1+|x|)`. Mean value
inequality: `‖φ(x+u) - φ(x+v)‖ ≤ |u-v| sup‖φ'‖`.
- `p ≤ 1`: `|a^p - b^p| ≤ |a - b|^p` for `a, b ≥ 0` (from `Real.rpow_add_le_add_rpow`), so the
  difference is `≤ |u-v|^p · 2C/(1+|x|)`.
- `p > 1`: `|a^p - b^p| ≤ p max(a,b)^{p-1} |a - b|` (mean value theorem for `t ↦ t^p`,
  `exists_deriv_eq_slope`), and `S^{p-1} D ≤ 2C/(1+|x|)` when `S^p, D^p ≤ 2C/(1+|x|)`; constant `2pC`.

## 5. Implementation plan

| Theorem | Status | Difficulty |
| --- | --- | --- |
| `peetre_of_bounded`, `IsExtremal.exists_bound`, `bootstrap_key`, `peetreBootstrap`, `peetreIntegral_two_le`, `localBound_of` | proved | — |
| `peetreHolder` | to do, no input | medium (Hölder in Mathlib form) |
| `peetreBounded` | to do, conditional on `ReproducingInput` | medium (Schwartz decay API + the two cores) |
| `localHolder_of` | to do, no input beyond `LocalBound` | medium |
| `peetre` | one-liner | easy |
| `localBound` | assembly, needs `peetreBounded` (`ReproducingInput`) and `tailBound` (`BernsteinInput`), and an import of `TailEstimate` | easy once `peetreBounded` is done |

(2.6) is not referenced in the paper (only at tex 319 and 322) and has no consumer in Lean. Before
lowering the priority of `localHolder_of`, check with group B whether the continuity of
`G_p(x + i0)` at the zeros (`CauchyContinuationStatement`, the `LocalExpansion…Statement`s used
by `PowerIdentity`; `Monotonicity.md` §4.2 asks for local Hölder bounds) will use it.

After implementation, (2.5) for an extremal function depends on `ReproducingInput` and (through
`TailBound`) `BernsteinInput` only; `PlancherelPolyaInput` is used only by the general-`f`
`PeetreStatement`.

## 6. Source issues

- **NB (gap), tex 301–310.** The absorption step divides by
  `sup_y |f(y)|^{p}(1+|x-y|)^{-N}` (raised to `1-p`) and so needs it finite a priori. For a general
  `f ∈ PW^p` this follows from `f` being bounded on `ℝ` (Plancherel–Pólya), which is also what makes
  `f = η ∗ f` meaningful for `p < 1`. Proposed addition: "Since `f` is bounded on `ℝ` [PP], the
  supremum below is finite." For an extremal function, `|φ_p| ≤ 1` suffices.
- **NB (clarification), tex 307–309.** In the display after "Taking the supremum with respect to
  `x`", the roles of `x` and `y` are interchanged relative to the preceding display (the left side
  should read `sup_x |f(x)|^p/(1+|x-y|)^N ≤ C ∫ |f(t)|^p/(1+|y-t|)^N dt`), and the constant is
  `C^p` before absorption. Harmless relabeling.
- **NB (simplification), tex 317–322.** (2.6) holds for every `x ∈ ℝ`, not only `|x| ≥ 2`: for
  `|s| ≤ 1`, `1 + |x+s| ≥ (1+|x|)/2`. The restriction can be dropped.
- **NB (typo), tex 761** (Lemma 5.1, outside §2). "Lemma~\ref{u:eq:peetre}" refers to an equation
  label; it should be `Lemma~\ref{u:lem:local}`.
- **NB (clarification), tex 297.** For `p ≥ 1` the Hölder step needs `η` (and `η'`) to decay
  faster than `(1+|s|)^{-N/p-1}`; any Schwartz `η` does. It may help to say "`η` a Schwartz
  function" explicitly in the `p ≥ 1` sentence (it is said at the start).
