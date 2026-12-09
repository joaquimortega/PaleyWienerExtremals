# Blueprint: *Paley–Wiener extremals via conformal maps*

Source: `fixed/PW_extremals_unifiedv2_original.tex` (local snapshot of the 9 December 2026
draft by Bondarenko, Ortega-Cerdà, Radchenko and Seip). The main results are

- **Theorem 1.1** (`thm:uniqueness`): for every `p > 0` the extremal function `φ_p` is unique.
- **Theorem 1.2** (`thm:monotonicity`): `p ↦ 𝓜_p` is `C¹` on `(0, ∞)`, with
  `d/dp (1/(p𝓜_p)) = -∫ |φ_p|^p (1 + p log|φ_p|) / (p² 𝓜_p²) < 0`.
- **Theorem 1.3** (`thm:analyticity`): `φ_p(z) = π⁻¹ ∫₀^π φ̂_p(ξ) cos(ξz) dξ`, and
  `(π² - ξ²)^{1-2/p} φ̂_p(ξ)` continues analytically to `|Re ξ| < 3π`, positive at `±π`;
  entire of exponential type when `2/p ∈ ℤ`.
- **Theorem 1.4** (`thm:radius`): odd asymptotic expansion of the zeros `τ_n` in powers of
  `(n + 1/p - 1/2)⁻¹`; radius of convergence `0` unless `2/p ∈ ℤ`, closed disc otherwise.

Mathlib lacks Paley–Wiener spaces, the Riemann mapping theorem, Hardy spaces, Schwarz
reflection, the Herglotz representation, the Hopf lemma and Laplace transforms. The paper also
imports results of [BCOS], [LevinLubinsky] and Levin's book. The formalization therefore states
the main theorems in full, proves the self-contained parts, and proves the main theorems
**conditionally** on explicitly named `...Input` propositions. There is no `sorry` and no
`axiom`. See [CONVENTIONS.md](CONVENTIONS.md) and the [implementation ledger](STATUS.md).

## Shared files

| File | Content |
| --- | --- |
| `PWExtremals/Basic.lean` | `PW p`, `lpMass`, `extremalValue` (`𝓜_p`), `IsExtremal`, `upperHalfPlane`, `ZeroEnumeration`, `referenceZero` |
| `PWExtremals/Objects.lean` | `cauchyG` (`G_p`), `periodicH` (`H_p`), `ellP` (`ℓ_p`), `IsNormalizedPrimitive` (`W_p`), `shiftedMap` (`Ψ_p`), `IsPeriodicPrimitive` (`Υ_p`), `pocketPlus/Minus` (`S_n^±`), `imageDomain` (`Δ_p`), `periodicDomain` (`Σ_p`) |
| `PWExtremals/Interfaces.lean` | Cross-group results: `TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`, `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation` |

## Modules and dependency graph

The dependency graph is **not** the section order: §5.2 uses Theorem 1.4 (proved in §9 from
§6), and §6 uses Lemma 5.2. Lemma 5.2 therefore has its own module `CorrectionLimit`
upstream of `PhaseMap`, and `Monotonicity` sits downstream of `ZeroExpansion`.

| Group | Module | Paper | Uses (besides Basic/Objects/Interfaces) |
| --- | --- | --- | --- |
| A | [Competitors](modules/Competitors.md) | §2 facts `|φ_p| ≤ 1`, `𝓜_p > 0`, reflections, admissible competitors | — |
| A | [TailEstimate](modules/TailEstimate.md) | Lemma 2.1 | Competitors |
| A | [LocalMaximal](modules/LocalMaximal.md) | Lemma 2.2, (2.4), (2.5) | TailEstimate (via `TailBound`) |
| A | [BetaIntegral](modules/BetaIntegral.md) | `I(m,p)`, `I(2,p) = B(½,1+p)(1 - sec πp) < 0` | — |
| A | [SimpleZeros](modules/SimpleZeros.md) | Lemma 2.3 | Competitors, BetaIntegral |
| B | [CauchyTransform](modules/CauchyTransform.md) | `G_p`: holomorphy, `Im G_p > 0`, (3.6), Lemma 3.3 | `TailBound` |
| B | [DifferentialEquation](modules/DifferentialEquation.md) | Lemma 3.1 (eq. (1.4)/(3.2)) | CauchyTransform, `LocalBound`, `RealSimpleZeros` |
| B | [LocalCauchy](modules/LocalCauchy.md) | Lemma 3.2 | CauchyTransform |
| B | [Univalence](modules/Univalence.md) | univalence parts of Lemmas 3.4 and 6.2 | — |
| B | [PowerIdentity](modules/PowerIdentity.md) | Lemma 3.4, boundary curves (3.9)–(3.11), Lemma 3.5 | CauchyTransform, DifferentialEquation, LocalCauchy, Univalence |
| C | [ImageDomain](modules/ImageDomain.md) | `S_n^±`, `Δ_p`, `Σ_p`; `Σ_p ⊆ Δ_p ↔ 2/p ∈ ℤ` | — |
| C | [BoundarySurjectivity](modules/BoundarySurjectivity.md) | Lemma 3.6 | — |
| C | [ConformalImage](modules/ConformalImage.md) | Theorem 3.7 | ImageDomain, BoundarySurjectivity, `PowerIdentity` |
| C | [Uniqueness](modules/Uniqueness.md) | §4, Theorem 1.1, (4.1)–(4.4) | ConformalImage, Competitors-type reflections |
| D | [PeriodicMap](modules/PeriodicMap.md) | Lemmas 6.1–6.2, `Υ_p(ℍ) = Σ_p` | Univalence-type argument |
| D | [CorrectionLimit](modules/CorrectionLimit.md) | Lemma 5.2 | DifferentialEquation (via hypotheses) |
| D | [PhaseMap](modules/PhaseMap.md) | §6.2: `ϱ_p`, Lemmas 6.3–6.5, (6.6)–(6.7) | `ConformalImage`, `PeriodicImage`, `CorrectionLimit` |
| E | [Amplitudes](modules/Amplitudes.md) | (7.1)–(7.3), Lemma 7.1 | `LaplaceRepresentation` |
| E | [FourierContinuation](modules/FourierContinuation.md) | Lemma 7.2, (7.9)–(7.10), Theorem 1.3 | Amplitudes |
| E | [Positivity](modules/Positivity.md) | §8, (1.5) | `LaplaceRepresentation`, `PeriodicImage` |
| F | [ZeroExpansion](modules/ZeroExpansion.md) | §9, Theorem 1.4 | `LaplaceRepresentation`, `ConformalImage`, `PeriodicImage`, ImageDomain |
| F | [MassDerivative](modules/MassDerivative.md) | Lemma 5.1 | `TailBound`, `LocalBound`, `UniqueExtremal` |
| F | [Monotonicity](modules/Monotonicity.md) | §5.2–5.3, Lemma 5.3, Theorem 1.2 | MassDerivative, `CorrectionLimit`, ZeroExpansion |
| — | [MainTheorems](modules/MainTheorems.md) | Theorems 1.1–1.4 assembled | all |

Reviews of the module guides are in `reviews/`. The [formalization notebook](NOTEBOOK.md)
records mistakes, gaps, clarifications and simplifications found in the source.
