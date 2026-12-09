# Module `Univalence` (group B)

File: `PWExtremals/Univalence.lean`. Status: **fully proved** (no inputs, no sorry).

## 1. Source

- Lemma 3.4 (`u:lem:W-identity`), first assertion and first paragraph of its proof
  (tex lines 511–528): `W_p` is univalent on `ℍ` because
  `(W_p(z₂) - W_p(z₁))/(z₂ - z₁) = ∫₀¹ 𝓜_p / G_p(z₁ + s(z₂ - z₁)) ds` has negative imaginary part.
- Introduction, after (1.5) (tex line 141): "Since `Im(𝓜_p/G_p) < 0`, `W_p` is univalent".
- Lemma 6.2 (`lem:mapper`, tex lines 953–964): "Univalence is established as in the proof of
  Lemma 3.4" for `Υ_p`, a primitive of `p ℓ_p / H_p`.

## 2. Statements

**Noshiro–Warschawski criterion.** Let `U ⊆ ℂ` be convex, `f` complex differentiable at every
point of `U` with derivative `f'`, and suppose `f'(U)` lies in an open half-plane
`{w : Re(c w) > 0}`. Then `f` is injective on `U`.

```lean
theorem injOn_of_re_mul_deriv_pos {U : Set ℂ} (hU : Convex ℝ U) {f f' : ℂ → ℂ} (c : ℂ)
    (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) (hpos : ∀ z ∈ U, 0 < (c * f' z).re) :
    InjOn f U

theorem injOn_of_im_deriv_neg {U : Set ℂ} (hU : Convex ℝ U) {f f' : ℂ → ℂ}
    (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) (hneg : ∀ z ∈ U, (f' z).im < 0) : InjOn f U

theorem im_ofReal_div_neg {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    ((a : ℂ) / w).im < 0
```

`convex_upperHalfPlane` (formerly here) is in `Basic` since the consolidation.

**Univalence of `W_p`** (Lemma 3.4) and **of `Υ_p`** (Lemma 6.2):

```lean
theorem IsNormalizedPrimitive.injOn {p : ℝ} {φ W : ℂ → ℂ} (hW : IsNormalizedPrimitive p φ W)
    (hM : 0 < extremalValue p) (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im) :
    InjOn W upperHalfPlane

theorem IsPeriodicPrimitive.injOn {p : ℝ} {Υ : ℂ → ℂ} (hΥ : IsPeriodicPrimitive p Υ)
    (hℓ : 0 < p * ellP p) (hH : ∀ z ∈ upperHalfPlane, 0 < (periodicH p z).im) :
    InjOn Υ upperHalfPlane
```

The normalization of `W` (resp. `Υ`) plays no role; only the derivative is used.

## 3. Dependencies

No inputs and no import from the group (only `Interfaces`; `convex_upperHalfPlane` comes from
`Basic`). The hypotheses of the two applications are supplied by:
- `0 < extremalValue p`: `Competitors.IsExtremal.extremalValue_pos`;
- `0 < Im G_p` on `ℍ`: `CauchyTransform.im_cauchyG_pos`;
- `0 < p ℓ_p` and `0 < Im H_p` on `ℍ`: `PeriodicMap` (group D). (`Im H_p(z) = ∫ |sin πx|^p y/|x - z|² dx`,
  exactly as for `G_p`; `ℓ_p > 0` since `sin^p(πt) > 0` on `(0,1)`.)

## 4. Detailed proof (all steps formalized)

1. Let `z₁ ≠ z₂ ∈ U` with `f z₁ = f z₂`; put `d = z₂ - z₁ ≠ 0`. By convexity
   (`Convex.add_smul_sub_mem`) `z₁ + s d ∈ U` for `s ∈ [0,1]`.
2. `F(w) = c f(z₁ + w d)/d` is complex differentiable at real `s ∈ [0,1]` with derivative
   `c f'(z₁ + s d)` (chain rule `HasDerivAt.comp`, `const_mul`, `div_const`).
3. `h(s) = Re F(s)` has real derivative `Re(c f'(z₁ + s d)) > 0` (`HasDerivAt.real_of_complex`).
4. Mean value theorem (`exists_hasDerivAt_eq_slope`) on `[0,1]`: some `ξ` has
   `h'(ξ) = h(1) - h(0) = Re(c (f z₂ - f z₁)/d) = 0`, contradicting step 3.
5. `c = I` gives the `Im f' < 0` version (`Re(I w) = -Im w`).
6. `Im(a/w) = -a Im w/|w|² < 0` (`Complex.div_im`, `Complex.normSq_pos`).
7. `ℍ` is convex (`convex_halfSpace_im_gt 0`); apply 5 with `f' = 𝓜_p/G_p` (resp. `p ℓ_p/H_p`).

The paper's integral formula would need continuity of `W'` along segments (true, `W'` is
holomorphic); the mean value theorem route avoids it.

## 5. Implementation plan

Done. Possible later addition (not needed by the paper): injectivity when `f'` takes values in
any open half-plane not containing `0` is exactly `injOn_of_re_mul_deriv_pos`.

## 6. Source issues

- Lemma 6.2's proof ("as in the proof of Lemma 3.4") silently needs `Im H_p > 0` on `ℍ` and
  `ℓ_p > 0`; both are true and easy, but should be stated (they are hypotheses of
  `IsPeriodicPrimitive.injOn`).
