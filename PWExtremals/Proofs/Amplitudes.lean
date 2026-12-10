/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PWExtremals.Proofs.AmplitudesIdentity
public import PWExtremals.Proofs.AmplitudesLaplace
public import PWExtremals.Proofs.AmplitudesRegular
public import PWExtremals.Proofs.AmplitudesConvolution

/-!
# Proofs for the amplitudes of the extremal function

Proofs of the planned statements of `PWExtremals.Amplitudes` (§7.1 of the paper, Lemma 7.1).
The work is done in the helper files `PWExtremals.Proofs.AmplitudesIdentity` (the amplitude
identity on `Ω_p`), `PWExtremals.Proofs.AmplitudesLaplace` (holomorphy of Laplace transforms,
the Gamma integral with complex rate, the half-plane and real forms of the amplitude identity)
`PWExtremals.Proofs.AmplitudesRegular` (holomorphy and growth of `T_±`) and
`PWExtremals.Proofs.AmplitudesConvolution` (Laplace convolution theorem, series bookkeeping and
the Laplace form (7.5)).
-/

@[expose] public noncomputable section

namespace PWExtremals

open MeasureTheory Complex Set Filter Topology

/-- The amplitude identity on the domain of the phase map (the display after (7.2), continued to
`Ω_p`), from the logarithmic forms (4.3) and (6.2). -/
theorem amplitudeIdentity {p : ℝ} (hp : 0 < p) {φ W Υ ρ L : ℂ → ℂ} {Ω : Set ℂ}
    (hM : 0 < extremalValue p) (hℓ : 0 < ellP p)
    (hW : IsNormalizedPrimitive p φ W) (hΥ : IsPeriodicPrimitive p Υ)
    (hL : IsLogBranch φ L) (hF : LogFormulaStatement p φ W L)
    (hU : UpsilonEqOnStatement p) (hS : LogSinPiStatement)
    (hρ : IsPhaseMap p W Υ ρ Ω) (hΩ : IsOpen Ω) (hρd : DifferentiableOn ℂ ρ Ω)
    (hG : ∀ z ∈ upperHalfPlane, 0 < (cauchyG p φ z).im)
    (hH : ∀ w ∈ upperHalfPlane, 0 < (periodicH p w).im) :
    AmplitudeIdentityStatement p φ ρ Ω :=
  AmplitudesIdentity.amplitudeIdentity' hp hM hℓ hW hΥ hL hF hU hS hρ hΩ hρd hG hH

/-- The amplitude representation (7.4) on a right half-plane. The hypothesis `0 < p` of the
planned signature is not needed (binder `_hp`). -/
theorem amplitudeRepresentation {p a : ℝ} (_hp : 0 < p) {φ ρ B : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : Differentiable ℂ φ) (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeIdentityStatement p φ ρ Ω)
    (hΩ : ∃ R : ℝ, {z : ℂ | R < z.re ∧ 0 < z.im} ⊆ Ω) :
    AmplitudeRepresentationStatement p φ ρ :=
  AmplitudesLaplace.amplitudeRepresentation' _hp hφ hB hρ hA hΩ

/-- The real form of the amplitude identity, with `ϱ_p'(x) > 1/2` for large `x`. The hypothesis
`0 < p` of the planned signature is not needed (binder `_hp`). -/
theorem realAmplitude {p a : ℝ} (_hp : 0 < p) {φ ρ B : ℂ → ℂ} (hB : IsLaplaceKernel a B)
    (hρ : ∀ z : ℂ, a < z.re → ρ z = laplacePhase p B z)
    (hA : AmplitudeRepresentationStatement p φ ρ) : RealAmplitudeStatement p φ ρ :=
  AmplitudesLaplace.realAmplitude' _hp hB hρ hA

/-- The Gamma integral with complex rate: `∫₀^∞ e^{-zξ} ξ^{r-1} dξ = Γ(r) z^{-r}` for `Re z > 0`
(the Gamma step of the proof of Lemma 7.1). -/
theorem laplace_cpow_mul_exp {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    ∫ ξ in Ioi (0 : ℝ), Complex.exp (-(z * ξ)) * ((ξ ^ (r - 1) : ℝ) : ℂ) =
      (Real.Gamma r : ℂ) * z ^ (-(r : ℂ)) :=
  AmplitudesLaplace.laplace_cpow_mul_exp' hr hz

/-- Lemma 7.1, regularity: `T_±` is holomorphic in the strip `|Im ξ| < 2π`, with exponential
growth on closed substrips. -/
theorem ampTRegular {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    AmpTRegularStatement p B :=
  AmplitudesRegular.ampTRegular' hp hB

/-- The integer case of §7.3: `T_±` is entire of exponential type when `B` is. -/
theorem ampTEntire {p : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : ∃ c, HasExpTypeLE B c) :
    AmpTEntireStatement p B :=
  AmplitudesRegular.ampTEntire' hp hB

/-- Lemma 7.1, Laplace form (7.5): `z^{-2/p} A_±(z) = e^{± iπ(1/2 - 1/p)}/Γ(2/p) ∫₀^∞ e^{-zξ}
ξ^{2/p-1} T_±(ξ) dξ` on a right half-plane. -/
theorem amplitudeLaplace {p a : ℝ} (hp : 0 < p) {B : ℂ → ℂ} (hB : IsLaplaceKernel a B) :
    AmplitudeLaplaceStatement p B :=
  AmplitudesConvolution.amplitudeLaplace_of hp hB (fun _ hr _ hz ↦ laplace_cpow_mul_exp hr hz)
    (fun _ hz ↦ AmplitudesLaplace.hasDerivAt_laplacePhase hB hz)

end PWExtremals
