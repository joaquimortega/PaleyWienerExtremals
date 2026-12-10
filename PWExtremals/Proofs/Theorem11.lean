/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.MainTheorems
public import PWExtremals.Proofs.Uniqueness
public import PWExtremals.Proofs.PowerIdentity
public import PWExtremals.Proofs.SimpleZeros
public import PWExtremals.Proofs.BoundarySurjectivity
public import PWExtremals.Proofs.DifferentialEquation
public import PWExtremals.Proofs.LocalCauchy
public import PWExtremals.Proofs.LocalMaximal
public import PWExtremals.Proofs.CauchyTransform

/-!
# Theorem 1.1 from the literature inputs

Assembly of Theorem 1.1 (`thm:uniqueness`, `Theorem11`: for every `p > 0` the extremal function
is unique) in which every remaining hypothesis is an external input (`...Input`, a result cited
from the literature). The reduction `theorem11_of_inputs` (`MainTheorems`) needs, besides the
inputs on existence, the case `p ≥ 1` and the automorphisms of `ℍ`, the conformal data of §3
(`ConformalDataStatement p`) for `0 < p < 1`. Here that statement is proved from the inputs by
chaining the proved results of the modules:

* Lemma 2.3 (`SimpleZeros`): real simple zeros (`realSimpleZeros`), the density (2.7)
  (`zeroDensity`) and the enumeration of the zeros (`zeroEnumerationExists_of`);
* Lemmas 2.1–2.2 (`TailEstimate`, `LocalMaximal`): the local bound (2.5) (`localBound`);
* §3.1 (`CauchyTransform`): holomorphy (3.3) and continuation of `G_p` (`hasDerivAt_cauchyG`,
  `cauchyNearZero`, `cauchyContinuation`);
* Lemma 3.1 (`DifferentialEquation`): the differential equation (3.2) (`differentialEquation`,
  with `linearZeroCountOfDensity`);
* Lemma 3.2 (`LocalCauchy`): the local expansion (3.6) at the zeros (`localExpansionSmall`);
* §3.3 (`PowerIdentity`): `W_p`, the power identity (3.14), the boundary relations (3.15)–(3.18),
  Lemma 3.5 and the limits at the zeros (`normalizedPrimitiveExists`, `logBranchExists`,
  `logFormula`, `boundaryRelation`, `aroundZero`, `positiveInterval`, `negativeInterval`,
  `zeroArgLimit`, `boundaryCurve`, `zeroLimitExists`);
* Lemma 3.7 (`BoundarySurjectivity`) and Theorem 3.6 (`ConformalImage`, through
  `conformalData_of_boundaryCurve` of `Proofs.Uniqueness`).

No `...Statement` remains as a hypothesis.

## Main results

* `Theorem11Aux.exists_normalizedPrimitive_data`: the data required by
  `conformalData_of_boundaryCurve` for one extremal function, `0 < p < 1`.
* `Theorem11Aux.conformalData`: `ConformalDataStatement p` for `0 < p < 1` from the inputs.
* `theorem11_of_literature`: Theorem 1.1 from twelve literature inputs.
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

namespace Theorem11Aux

/-- The real zeros in `[-R, R]` of an entire function `φ` with `φ 0 ≠ 0` form a finite set (the
finiteness hypothesis of `linearZeroCountOfDensity`). -/
theorem finite_zeros_abs_le {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (h0 : φ 0 ≠ 0) (R : ℝ) :
    {t : ℝ | φ t = 0 ∧ |t| ≤ R}.Finite :=
  (finite_real_zeros_of_isCompact hφ h0 (isCompact_Icc (a := -R) (b := R))).subset
    fun _ ht ↦ ⟨abs_le.1 ht.2, ht.1⟩

/-- For `0 < p < 1` and an extremal function `φ`, the normalized primitive `W_p` exists and
satisfies the power identity (3.14), the boundary relations (3.15), the boundary curves
(3.17)–(3.18) for every pair of zero enumerations, and has a limit at every real zero: the
hypothesis of `conformalData_of_boundaryCurve`. Only literature inputs are assumed. -/
theorem exists_normalizedPrimitive_data {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hM : MultiplicityBoundInput p) (hCL : CartwrightLevinsonInput) (hR : ReproducingInput)
    (hB : BernsteinInput) (hhad : HadamardPartialFractionInput) {φ : ℂ → ℂ}
    (hφ : IsExtremal p φ) (hortho : OrthogonalityInput p φ) :
    ∃ W : ℂ → ℂ, IsNormalizedPrimitive p φ W ∧ PowerIdentity p φ W ∧
      BoundaryRelationStatement p φ W ∧
      (∀ τ σ : ℕ → ℝ, ZeroEnumeration φ τ → ZeroEnumeration (fun z ↦ φ (-z)) σ →
        BoundaryCurveStatement p W τ σ) ∧ ZeroLimitExistsStatement φ W := by
  have hreal : ∀ x : ℝ, (φ x).im = 0 := hφ.im_eq_zero hp
  have hZ : RealSimpleZeros φ := realSimpleZeros hp hM hφ
  have hd : CauchyDerivStatement p φ := hasDerivAt_cauchyG hφ
  have h0 : CauchyNearZeroStatement p φ := cauchyNearZero hp hφ hreal
  have hc : CauchyContinuationStatement p φ := cauchyContinuation hp hφ hreal
  have hcount : LinearZeroCountStatement φ :=
    linearZeroCountOfDensity (zeroDensity hp hM hCL) φ hφ
      (finite_zeros_abs_le hφ.1.1.1.1 (by rw [hφ.1.2]; exact one_ne_zero))
  have hode : DifferentialEquationStatement p φ :=
    differentialEquation hp hφ hreal (hφ.deriv_zero hp) hZ (localBound hp hR hB φ hφ) hcount
      hortho hhad
  have hexp : ∀ t : ℝ, φ t = 0 → LocalExpansionSmallStatement p φ t := fun _ ht ↦
    localExpansionSmall hp hp1 hφ hreal hZ hortho ht
  have harg : ∀ t : ℝ, φ t = 0 → ZeroArgLimitStatement p φ t := fun t ht ↦
    zeroArgLimit hp hφ hreal hZ ht
      ⟨fun _ ↦ hexp t ht, fun h ↦ (hp1.ne h).elim, fun h ↦ (lt_asymm hp1 h).elim⟩ hc
  obtain ⟨W, hW⟩ := normalizedPrimitiveExists hp hφ hd h0
  obtain ⟨L, hL⟩ := logBranchExists hφ.1.1 hφ.1.2 hZ
  have hF : LogFormulaStatement p φ W L := logFormula hp hφ hW hL hd hode h0
  have hrel : BoundaryRelationStatement p φ W := boundaryRelation hp hφ hreal hZ hW hL hF hc
  exact ⟨W, hW, powerIdentity_of_logFormula hL hF (hφ.extremalValue_pos hp)
      (fun _ hz ↦ PowerIdentityAux.cauchyG_ne_zero hp hφ hz), hrel,
    fun _ _ hτ hσ ↦ boundaryCurve hp hφ hτ hσ hrel (aroundZero hp hφ hW h0 hc)
      (positiveInterval hp hφ hreal hZ hτ hW hL hF hc)
      (negativeInterval hp hφ hreal hZ hσ hW hL hF hc) harg,
    zeroLimitExists hp hp1 hφ hZ hW hexp⟩

/-- The conformal data of §3 (`ConformalDataStatement p`, the hypothesis of Theorem 1.1 for
`0 < p < 1`) from the literature inputs: Lemma 3.7 (from the Riemann mapping theorem, the
Parseval identity and the area formula), the enumeration of the zeros (from the multiplicity
bound and the Cartwright–Levinson theorem) and `exists_normalizedPrimitive_data`. -/
theorem conformalData {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hM : MultiplicityBoundInput p)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput)
    (hO : ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) : ConformalDataStatement p :=
  conformalData_of_boundaryCurve hp (boundarySurjectivity hRM hUP hAI)
    (zeroEnumerationExists_of hp (zeroDensity hp hM hCL))
    fun φ hφ ↦ exists_normalizedPrimitive_data hp hp1 hM hCL hR hB hhad hφ (hO φ hφ)

end Theorem11Aux

/-- **Theorem 1.1** (`thm:uniqueness`): for every `p > 0` the extremal function is unique,
assuming only external inputs from the literature. Every hypothesis is an `...Input`; no
`...Statement` (open formalization target) remains.

The literature inputs used (sources as recorded in their docstrings):

* `ExtremalExistenceInput p`, `p > 0` (`Uniqueness`): existence of an extremal function
  [Levin–Lubinsky; BCOS, §2], where [Levin–Lubinsky] is E. Levin and D. S. Lubinsky, *`L_p`
  Christoffel functions, `L_p` universality, and Paley–Wiener spaces*, J. Anal. Math. 125
  (2015), 243–283 (cited at tex line 107; locator to be checked).
* `UniquenessOneLeInput p`, `p ≥ 1` (`Uniqueness`): uniqueness for `p ≥ 1` [Levin–Lubinsky,
  J. Anal. Math. 125 (2015), 243–283; locator to be checked]; for `p > 1` it is the strict
  convexity of `L^p`.
* `ConformalEquivalenceInput` (`Uniqueness`): two univalent maps of `ℍ` with the same image
  differ by a real Möbius automorphism [Ahlfors, *Complex Analysis*, Ch. 4, §3 (Schwarz lemma)
  and Ch. 6; Rudin, *Real and Complex Analysis*, Thm. 12.6 (automorphisms of the disc),
  transported by a Cayley map; Rudin, Thm. 10.33 (numbering to be checked) for the
  holomorphy of the inverse].
* `MultiplicityBoundInput p`, `0 < p < 1` (`SimpleZeros`): a zero of order `m ≥ 2` of an
  extremal function satisfies `m p ≤ 1` [BCOS, Lemma 3.2] in its corrected form (proof via the
  first variation [BCOS, Lemma 3.1] applied to `r(z) = z² / (z - t)²`).
* `OrthogonalityInput p φ`, `0 < p < 1`, `φ` extremal (`CauchyTransform`): the orthogonality
  relation (1.2) [BCOS, Lemma 3.3(a)], from the first-variation lemma [BCOS, Lemma 3.1]
  (numbering of the revised BCOS manuscript; the paper cites "[BCOS, Lemma 3.1]").
* `CartwrightLevinsonInput` (`SimpleZeros`): the Cartwright–Levinson theorem (B. Ya. Levin,
  *Lectures on entire functions*, AMS 1996, Lecture 17; the paper's [Levin, p. 129]).
* `ReproducingInput` (`LocalMaximal`): the reproducing formula `f = η ∗ f`, `f' = η' ∗ f` of
  Paley–Wiener theory (tex line 297; the Paley–Wiener–Schwartz theorem together with the
  boundedness of `f` on `ℝ`).
* `BernsteinInput` (`TailEstimate`): Bernstein's inequality (S. N. Bernstein; see B. Ya. Levin,
  *Lectures on entire functions*, Lecture 28, or R. P. Boas, *Entire functions*,
  Theorem 11.1.2 (reference to be checked)).
* `HadamardPartialFractionInput` (`DifferentialEquation`): the partial-fraction expansion (3.5)
  from the Hadamard factorization theorem (the paper's [Levin, Ch. I, §10], or Boas, *Entire
  functions*, Ch. 2; both references to be checked).
* `RiemannMappingInput` (`BoundarySurjectivity`): the Riemann mapping theorem [Ahlfors,
  *Complex Analysis*, Ch. 6, Thm. 1].
* `UnimodularParsevalInput` (`BoundarySurjectivity`): `Σ |a_n|² = 1` for a self-map of the disc
  with unimodular radial limits a.e. [Garnett, *Bounded analytic functions*, Ch. II; Duren,
  *Theory of H^p spaces*, §1.1 and §2.4 (sections to be checked)].
* `AreaInequalityInput` (`BoundarySurjectivity`): `Σ n |a_n|² ≤ 1` for a univalent self-map of
  the disc [Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3
  (sections to be checked)].

The inputs indexed by `p` are assumed only in the range where the proof uses them. -/
theorem theorem11_of_literature
    (hex : ∀ p : ℝ, 0 < p → ExtremalExistenceInput p)
    (hge : ∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p)
    (hE : ConformalEquivalenceInput)
    (hM : ∀ p : ℝ, 0 < p → p < 1 → MultiplicityBoundInput p)
    (hO : ∀ p : ℝ, 0 < p → p < 1 → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ)
    (hCL : CartwrightLevinsonInput) (hR : ReproducingInput) (hB : BernsteinInput)
    (hhad : HadamardPartialFractionInput) (hRM : RiemannMappingInput)
    (hUP : UnimodularParsevalInput) (hAI : AreaInequalityInput) : Theorem11 :=
  theorem11_of_inputs hex hge
    (fun p hp hp1 ↦ Theorem11Aux.conformalData hp hp1 (hM p hp hp1) hCL hR hB hhad
      (hO p hp hp1) hRM hUP hAI) hE

end PWExtremals
