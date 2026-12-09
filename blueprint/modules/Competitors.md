# Module `Competitors` (group A)

File: `PWExtremals/Competitors.lean`. Imports `Interfaces` only. **Status: everything in this
module is proved** (no `...Statement`, no `...Input`). It compiles with
`lake build PWExtremals.Competitors`.

## 1. Source

- §2 opening sentence (tex 256): "a minimizer `φ_p` is a real entire function with only real
  zeros [BCOS]. We will use freely the trivial facts that `|φ_p(x)| ≤ 1` and `φ_p'(0) = 0`."
- Intro (tex 151): "uniqueness immediately implies that `φ_p` is an even function, since
  `φ_p(-x)` will also be an extremal function."
- Lemma 2.1 (`u:lem:tail`, tex 258–285): the competitors `φ_p((1-ε)x) sinc(εx)` (tex 269) and
  `φ_p((1-ε)x) φ_p(εx)` (tex 277–279) and the factor `1/(1-ε)`.
- Lemma 2.3, (2.7) (`eq:LC`, tex 331, 334): the Cartwright–Levinson density needs `φ_p` real of
  exact type `π`; the exact type is the dilation argument `IsExtremal.comp_mul_not_mem_PW`.
- [BCOS, Lemma 2.3] (`lem:real` in `pwpeval_revision_corr2.tex`): an extremal function is real on
  `ℝ` (competitor `(φ + φ^*)/2`).
- `𝓜_p > 0`, `‖φ_p‖_p^p = 𝓜_p`: used throughout (e.g. tex 487, 754).

## 2. Statements

All results below are **proved**. Variables: `{f g : ℂ → ℂ} {a b : ℝ}`, `{p : ℝ} {φ : ℂ → ℂ}`.

**Exponential type** (namespace `PWExtremals.HasExpTypeLE`). Closure of the class of entire
functions of exponential type at most `a` (`HasExpTypeLE f a`, Basic.lean) under the operations
used to build competitors. Types add under products; a dilation by `c` multiplies the type by `‖c‖`.

```lean
lemma const_nonneg {C σ : ℝ} (h : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (σ * ‖z‖)) : 0 ≤ C
theorem mono (hf : HasExpTypeLE f a) (hab : a ≤ b) : HasExpTypeLE f b
theorem const (c : ℂ) : HasExpTypeLE (fun _ ↦ c) 0
theorem id : HasExpTypeLE (fun z ↦ z) 0
theorem mul (hf : HasExpTypeLE f a) (hg : HasExpTypeLE g b) :
    HasExpTypeLE (fun z ↦ f z * g z) (a + b)
theorem add (hf : HasExpTypeLE f a) (hg : HasExpTypeLE g a) :
    HasExpTypeLE (fun z ↦ f z + g z) a
theorem const_mul (hf : HasExpTypeLE f a) (c : ℂ) : HasExpTypeLE (fun z ↦ c * f z) a
theorem comp_mul (hf : HasExpTypeLE f a) (c : ℂ) :
    HasExpTypeLE (fun z ↦ f (c * z)) (‖c‖ * a)
theorem comp_add (hf : HasExpTypeLE f a) (w : ℂ) : HasExpTypeLE (fun z ↦ f (z + w)) a
theorem comp_neg (hf : HasExpTypeLE f a) : HasExpTypeLE (fun z ↦ f (-z)) a
theorem conj_conj (hf : HasExpTypeLE f a) :
    HasExpTypeLE (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) a
theorem dslope (hf : HasExpTypeLE f a) (ha : 0 ≤ a) (w : ℂ) :
    HasExpTypeLE (_root_.dslope f w) a
```

`dslope f w` is Mathlib's difference quotient (`(f z - f w)/(z - w)`, and `f' w` at `w`); it is
how zeros are divided out (used for `csinc` here and for `zeroSplit` in `SimpleZeros`).

**Complex sinc.** Paper's convention `sinc x = sin x / x`.

```lean
lemma norm_sin_le_exp_norm (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖
theorem hasExpTypeLE_sin : HasExpTypeLE Complex.sin 1
def csinc : ℂ → ℂ := dslope Complex.sin 0
theorem hasExpTypeLE_csinc : HasExpTypeLE csinc 1
theorem csinc_ofReal (x : ℝ) : csinc (x : ℂ) = (Real.sinc x : ℂ)
theorem norm_csinc_ofReal_le_one (x : ℝ) : ‖csinc (x : ℂ)‖ ≤ 1
theorem norm_csinc_ofReal_le_inv {x : ℝ} (hx : x ≠ 0) : ‖csinc (x : ℂ)‖ ≤ |x|⁻¹
```

**`lpMass` and `PW`.**

```lean
theorem lpMass_nonneg (p : ℝ) (f : ℂ → ℂ) : 0 ≤ lpMass p f
theorem continuous_norm_rpow {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun x : ℝ ↦ ‖f x‖ ^ p
theorem eq_zero_of_integral_eq_zero {F : ℝ → ℝ} (hF : Continuous F) (h0 : ∀ x, 0 ≤ F x)
    (hi : Integrable F) (h : ∫ x, F x = 0) (x : ℝ) : F x = 0
theorem lpMass_comp_mul (p : ℝ) (f : ℂ → ℂ) {c : ℝ} (hc : 0 < c) :
    lpMass p (fun z ↦ f (c * z)) = c⁻¹ * lpMass p f
theorem lpMass_comp_mul_mul (p : ℝ) (f S : ℂ → ℂ) {c : ℝ} (hc : 0 < c) :
    lpMass p (fun z ↦ f (c * z) * S z) =
      c⁻¹ * ∫ y : ℝ, ‖f y‖ ^ p * ‖S ((y / c : ℝ) : ℂ)‖ ^ p
theorem mem_PW_comp_mul_mul {p c : ℝ} (hp : 0 < p) {f S : ℂ → ℂ} (hf : f ∈ PW p)
    (hc : 0 < c) (hS : HasExpTypeLE S ((1 - c) * Real.pi)) {B : ℝ}
    (hSB : ∀ x : ℝ, ‖S x‖ ≤ B) : (fun z ↦ f (c * z) * S z) ∈ PW p
theorem mem_PW_translate {p : ℝ} {f : ℂ → ℂ} (hf : f ∈ PW p) (w : ℝ) :
    (fun z ↦ (f w)⁻¹ * f (z + w)) ∈ PW p
```

`lpMass_comp_mul_mul` is the change of variables `y = c x` that produces the factor `1/(1-ε)` in
Lemma 2.1 (with `c = 1 - ε`); note that the multiplier is evaluated at `y / c`.

**Facts about an extremal function.**

```lean
theorem IsExtremal.lpMass_eq (h : IsExtremal p φ) : lpMass p φ = extremalValue p
theorem IsExtremal.lpMass_pos (hp : 0 < p) (h : IsExtremal p φ) : 0 < lpMass p φ
theorem IsExtremal.extremalValue_pos (hp : 0 < p) (h : IsExtremal p φ) :
    0 < extremalValue p
theorem IsExtremal.norm_le_one (hp : 0 < p) (h : IsExtremal p φ) (x : ℝ) : ‖φ x‖ ≤ 1
theorem IsExtremal.reflect (h : IsExtremal p φ) : IsExtremal p (fun z ↦ φ (-z))
theorem IsExtremal.conj_conj (h : IsExtremal p φ) :
    IsExtremal p (fun z ↦ (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)))
theorem IsExtremal.im_eq_zero (hp : 0 < p) (h : IsExtremal p φ) (x : ℝ) : (φ x).im = 0
theorem IsExtremal.deriv_zero (hp : 0 < p) (h : IsExtremal p φ) : deriv φ 0 = 0
theorem UniqueExtremal.even (hu : UniqueExtremal p) (h : IsExtremal p φ) (z : ℂ) :
    φ (-z) = φ z
theorem UniqueExtremal.conj_conj (hu : UniqueExtremal p) (h : IsExtremal p φ) (z : ℂ) :
    (starRingEnd ℂ) (φ ((starRingEnd ℂ) z)) = φ z
theorem IsExtremal.comp_mul_not_mem_PW (hp : 0 < p) (h : IsExtremal p φ) {c : ℝ}
    (hc : 1 < c) : (fun z ↦ φ (c * z)) ∉ PW p
```

`𝓜_p > 0` is stated *under the existence of an extremal*: unconditionally it is the boundedness
of point evaluation on `PW^p` (a Plancherel–Pólya fact), which is not needed anywhere because the
paper always works with a given minimizer. `comp_mul_not_mem_PW` says that `φ` has exact type
`π`. It is the hypothesis `CartwrightLevinsonInput` needs (see `SimpleZeros`).

**Competitors of Lemma 2.1.**

```lean
def sincCompetitor (φ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  φ (((1 - ε : ℝ) : ℂ) * z) * csinc (ε * z)
def selfCompetitor (φ : ℂ → ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  φ (((1 - ε : ℝ) : ℂ) * z) * φ (ε * z)
theorem sincCompetitor_mem_admissible (hp : 0 < p) (hφ : φ ∈ Admissible p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : sincCompetitor φ ε ∈ Admissible p
theorem selfCompetitor_mem_admissible (hp : 0 < p) (h : IsExtremal p φ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : selfCompetitor φ ε ∈ Admissible p
theorem lpMass_sincCompetitor (φ : ℂ → ℂ) {ε : ℝ} (hε1 : ε < 1) :
    lpMass p (sincCompetitor φ ε) =
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖csinc ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p
theorem lpMass_selfCompetitor (φ : ℂ → ℂ) {ε : ℝ} (hε1 : ε < 1) :
    lpMass p (selfCompetitor φ ε) =
      (1 - ε)⁻¹ * ∫ y : ℝ, ‖φ y‖ ^ p * ‖φ ((ε / (1 - ε) * y : ℝ) : ℂ)‖ ^ p
```

Sanity check `p = 2`, `φ = sinc(πz)`: `‖φ x‖ ≤ 1`, `φ'(0) = 0`, `φ` even and real, `φ(cz)` has
type `cπ > π` for `c > 1`. The sinc competitor has type `(1-ε)π + ε ≤ π`.

## 3. Dependencies

No external input and no other module: only `Basic.lean` (through `Interfaces`). Downstream:
`TailEstimate` (competitors, `norm_le_one`, `lpMass_eq`), `LocalMaximal` (boundedness of `φ`),
`SimpleZeros` (`im_eq_zero`, `comp_mul_not_mem_PW`, `HasExpTypeLE.dslope`). Since the
consolidation this module is the canonical home of the facts about extremal functions:
`CauchyTransform` (`IsExtremal.lpMass_eq` in (3.11)), `Uniqueness` (`UniqueExtremal.even`) and,
through `TailEstimate`, `MassDerivative` (`IsExtremal.lpMass_eq` in the sandwich (5.2)) import
it. Other modules may use `norm_le_one` (Lemma 5.1 uses `|φ_q| ≤ 1`, tex 751), `im_eq_zero`,
`deriv_zero` and `UniqueExtremal.conj_conj` to discharge the corresponding hypotheses of their
statements.

## 4. Detailed proof (as implemented)

1. *Exponential type* (formalized). `mono`: the constant in a bound is `≥ 0` (evaluate at `0`),
   then `gcongr`. `mul`: use `ε/2` for each factor and `Real.exp_add`. `comp_mul`: case `c = 0`
   (constant); otherwise use `ε/‖c‖`. `comp_add`: `(a+ε)‖z+w‖ ≤ (a+ε)‖z‖ + |a+ε| ‖w‖` from
   `abs_norm_sub_norm_le`. `conj_conj`: `DifferentiableAt.conj_conj` and `Complex.norm_conj`.
   `dslope`: `differentiableOn_dslope` (removable singularity) gives entire; on
   `closedBall w 1` use `IsCompact.exists_bound_of_continuousOn`; off it,
   `‖slope‖ ≤ ‖f z‖ + ‖f w‖` and `1 ≤ exp((a+ε)‖z‖)` (needs `0 ≤ a`).
2. *sinc* (formalized). `‖sin z‖ ≤ (‖e^{-iz}‖ + ‖e^{iz}‖)/2 ≤ e^{‖z‖}` via `Complex.norm_exp`,
   `Complex.abs_im_le_norm`. `csinc = dslope sin 0`; `csinc_ofReal` from `dslope_of_ne`,
   `slope_def_field`, `dslope_same`, `Complex.deriv_sin`; bounds from `Real.abs_sinc_le_one`,
   `Real.abs_sin_le_one`.
3. *Change of variables* (formalized): `Measure.integral_comp_mul_left`,
   `Real.mul_rpow`. Membership in `PW` of `f(cz)S(z)`: type `cπ + (1-c)π = π`; integrability by
   domination `‖f(cx)S(x)‖^p ≤ B^p ‖f(cx)‖^p` with `Integrable.comp_mul_left'`, `Integrable.mono'`.
4. *`lpMass_eq`*: `IsLeast.csInf_eq`. *`lpMass_pos`*: if `∫‖φ‖^p = 0` then the continuous
   integrand vanishes (`integral_eq_zero_iff_of_nonneg`, `Continuous.ae_eq_iff_eq`), contradicting
   `φ 0 = 1`.
5. *`norm_le_one`*: if `φ x ≠ 0`, `z ↦ φ(x)⁻¹ φ(z + x)` is admissible (`mem_PW_translate`) with mass
   `‖φ x‖^{-p} lpMass φ` (`integral_add_right_eq_self`); extremality and `lpMass φ > 0` give
   `‖φ x‖^p ≤ 1`, hence `‖φ x‖ ≤ 1` (`Real.one_lt_rpow`).
6. *Reflections*: `integral_neg_eq_self`, `Integrable.comp_neg`; conjugation preserves `‖φ x‖`.
7. *`im_eq_zero`* ([BCOS, Lemma 2.3]): `ψ = (φ + φ^*)/2` equals `Re φ` on `ℝ`, so
   `‖ψ x‖^p ≤ ‖φ x‖^p`; `ψ` is admissible, so `lpMass ψ = lpMass φ`, the continuous nonnegative
   function `‖φ‖^p - ‖ψ‖^p` has integral `0` and vanishes; `Real.rpow_left_inj`,
   `Complex.abs_re_eq_norm`.
8. *`deriv_zero`*: `x ↦ Re φ(x)` has a local max at `0` (`Complex.re_le_norm`, `norm_le_one`), so
   `Re φ'(0) = 0` (`HasDerivAt.real_of_complex`, `IsLocalMax.hasDerivAt_eq_zero`); since `φ` is
   real on `ℝ`, `x ↦ φ(x)` equals `x ↦ (Re φ(x) : ℂ)`, whose derivative is real
   (`HasDerivAt.ofReal_comp`, `HasDerivAt.unique`).
9. *Exact type*: if `φ(c ·) ∈ PW^p`, `c > 1`, it is admissible with mass `c⁻¹ lpMass φ < lpMass φ`.
10. *Competitors*: `mem_PW_comp_mul_mul` with `S = csinc(ε ·)` (type `ε ≤ επ`, bounded by `1`)
    resp. `S = φ(ε ·)` (type `επ`, bounded by `1` by `norm_le_one`).

## 5. Implementation plan

Done. Possible additions if other modules need them: `HasExpTypeLE` of polynomials (products of
`id` and `const`), `IsExtremal` of `φ(-z)` combined with conjugation, a strict version of
`norm_le_one` (`‖φ x‖ < 1` for `x ≠ 0`, which follows from the same translate argument and
`φ'(0) = 0`; not needed in §2).

## 6. Source issues

- **NB (clarification), tex 256.** "`φ_p'(0) = 0`" is not a consequence of `|φ_p| ≤ 1` alone; it
  uses that `φ_p` is real on `ℝ` (then `x = 0` is a maximum of `φ_p|_ℝ`). For a non-real
  admissible function only `Re φ'(0) = 0` would follow. Proposed text: "...the trivial facts that
  `|φ_p(x)| ≤ 1` (compare `φ_p` with `φ_p(z+x)/φ_p(x)`) and, since `φ_p` is real and attains its
  maximum on `ℝ` at `0`, `φ_p'(0) = 0`."
- **NB (simplification), tex 256.** That a minimizer is real on `ℝ` is the one-line competitor
  argument of [BCOS, Lemma 2.3] (`(φ + φ^*)/2`); it does not need uniqueness and could be
  recalled in a sentence.
- **NB (gap), tex 331/334.** The Cartwright–Levinson density `n_±(R)/R → 1` requires `φ_p` to have
  exact type `π` in both half-planes. This follows from reality and minimality (`φ_p(cz)`, `c > 1`,
  would be a better competitor), which the paper does not say. Proposed addition before "by a
  classical result": "Since `φ_p` is real and, by minimality, of exact type `π`, ...".
- **Formalization note (not a source issue).** `IsExtremal.reflect` was first named
  `IsExtremal.comp_neg`, which clashed with an identical lemma in `Uniqueness.lean` (group C).
  At the consolidation the copies in `CauchyTransform` (`lpMass_eq_extremalValue_of_isExtremal`,
  `extremalValue_pos_of_isExtremal`), `Uniqueness` (`IsExtremal.comp_neg`,
  `even_of_uniqueExtremal`) and `MassDerivative` (`MassDerivative.extremalValue_eq_lpMass`) were
  removed in favour of the lemmas here.
