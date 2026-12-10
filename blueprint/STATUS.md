# Implementation ledger

This file records, for every `...Statement` of `PWExtremals/`, whether it is proved, by which
theorem and in which file (the proofs are in `PWExtremals/Proofs/`), which statements and
literature inputs remain, and which literature inputs are proved in `PWExtremals/Literature/`
(from the Tau Ceti library or by new proofs). It is generated from the Lean files by
`python3 scripts/mkstatus.py`; the manual notes, sources and plan notes are kept in
`scripts/status_data.py`. Do not edit it by hand.

## Main theorems

The four main results are the frozen propositions `Theorem11`–`Theorem14` of
`PWExtremals/MainTheorems.lean`. They are proved, together with formula (1.7) for `p > 2`, **with
no hypotheses**, by the theorems below of `PWExtremals/Proofs/Unconditional.lean`; each depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean theorem | File | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11` | `Proofs/Unconditional.lean` | 0 |
| Theorem 1.2 (monotonicity) | `theorem12` | `Proofs/Unconditional.lean` | 0 |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13` | `Proofs/Unconditional.lean` | 0 |
| Theorem 1.4 (zero expansion) | `theorem14` | `Proofs/Unconditional.lean` | 0 |
| Formula (1.7), `p > 2` | `formula17` | `Proofs/Unconditional.lean` | 0 |

They apply the theorems of `Proofs/FinalTheorems.lean` below to the theorems `...Input_holds` of
`PWExtremals/Literature/`, which prove all 22 literature inputs without hypotheses (column
"Proved in Lean" of the table "Literature inputs"):

- nine from the Tau Ceti library (tag v4.36.0, commit
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, a Lake dependency, see `lakefile.toml`): Schwarz
  reflection, the Riemann mapping theorem, Montel's theorem, Harnack's inequality
  (`HopfLemmaInput`), the automorphisms of the half-plane (`ConformalEquivalenceInput`), the
  Hadamard partial-fraction expansion, the even Hadamard product (used by no main theorem), the
  Herglotz–Nevanlinna representation and Stieltjes inversion;
- thirteen by new proofs, partly ported from sibling formalizations: the area inequality,
  unimodular Parseval, Bernstein's inequality with the sharp constant `π`, the Cartwright–Levinson
  density for the class of the input, the reproducing formula, the Plancherel–Pólya theorem, the
  four inputs specific to the extremal problem (existence of extremals for every `p > 0`,
  uniqueness for `p ≥ 1` including `p = 1`, the multiplicity bound `mp ≤ 1` and the orthogonality
  relation (1.2), each by a short self-contained argument: NB-000a, NB-001a, NB-013a), the Poisson
  formula for `H²` of the half-plane, the bounded-imaginary-part corollary (by a Pick majorant,
  without M. Riesz's theorem) and the extended minimum principle.

The axiom audit of `verification/quality.sh` admits only `propext`, `Classical.choice` and
`Quot.sound`.

**Final theorems (from the remaining inputs).** These were the final theorems before the last
seven inputs were proved; they discharge the fifteen inputs proved first and take the other seven
as hypotheses, all now discharged in `Proofs/Unconditional.lean`.

| Result | Final theorem | File | Inputs taken as hypotheses (all proved) |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11_final` | `Proofs/FinalTheorems.lean` | 4: `ExtremalExistenceInput`, `UniquenessOneLeInput`, `MultiplicityBoundInput`, `OrthogonalityInput` (the two [BCOS] inputs only for `0 < p < 1`) |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13_final` | `Proofs/FinalTheorems.lean` | 4: `ExtremalExistenceInput`, `UniquenessOneLeInput`, `MultiplicityBoundInput`, `OrthogonalityInput` |
| Theorem 1.4 (zero expansion) | `theorem14_final` | `Proofs/FinalTheorems.lean` | 4: `ExtremalExistenceInput`, `UniquenessOneLeInput`, `MultiplicityBoundInput`, `OrthogonalityInput` |
| Theorem 1.2 (monotonicity) | `theorem12_final` | `Proofs/FinalTheorems.lean` | 7: `ExtremalExistenceInput`, `UniquenessOneLeInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `HardyPoissonInput`, `BoundedImaginaryPartInput`, `ExtendedMinimumPrincipleInput` |
| Formula (1.7), `p > 2` | `positiveIntegral_final` | `Proofs/FinalTheorems.lean` | 3: `UniquenessOneLeInput`, `MultiplicityBoundInput`, `OrthogonalityInput` |

**Earlier assemblies (reductions).** The final theorems apply the following theorems to the
`...Input_holds` theorems of `PWExtremals/Literature/`. These take every literature input they
use as a hypothesis; their hypothesis lists below mark them as proved.

| Result | Lean theorem | File | Status |
| --- | --- | --- | --- |
| Theorem 1.1 (uniqueness) | `theorem11_of_literature` | `Proofs/Theorem11.lean` | conditional only on literature inputs |
| Theorem 1.3 (analyticity of `φ̂_p`) | `theorem13_of_literature'` | `Proofs/PhaseRealBoundary.lean` | conditional only on literature inputs |
| Theorem 1.4 (zero expansion) | `theorem14_of_literature_only` | `Proofs/Theorem14.lean` | conditional only on literature inputs (the integer case via `integerCaseHerglotz` and `endpointIntegrability_of_literature`) |
| Formula (1.7), `p > 2` | `positiveIntegral_of_literature` | `Proofs/Formula17.lean` | conditional only on literature inputs (with `absolutelyMonotone_of_literature`) |
| Theorem 1.4, non-integer `2/p` | `theorem14_nonInteger_of_literature` | `Proofs/Theorem14NonInteger.lean` | conditional only on literature inputs |
| Theorem 1.2 (monotonicity) | `theorem12_of_literature_only` | `Proofs/Theorem12.lean` | conditional only on literature inputs (the three statements of §5.2–5.3 that `theorem12_of_literature'` assumes are proved: `regularizedIdentity`, `correctionInHardy`, `keyInequality`) |

**No open formalization target and no hypothesis remains.** All `...Statement`s used by the main
theorems and by formula (1.7) are proved, and so are the 22 literature inputs. Literature locators
marked "to be checked" in the input docstrings have not been confirmed against the sources; they
now only record where the classical results are stated.

**Hypotheses of the final theorems**, read from their signatures.

*Theorem 1.1*, `theorem11_final`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → p < 1 → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → p < 1 → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)

*Theorem 1.3*, `theorem13_final`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)

*Theorem 1.4*, `theorem14_final`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)

*Theorem 1.2*, `theorem12_final`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `HardyPoissonInput` (literature input, proved: `hardyPoissonInput_holds` in `Literature/HardyPoisson.lean`)
- `BoundedImaginaryPartInput` (literature input, proved: `boundedImaginaryPartInput_holds` in `Literature/BoundedImaginaryPart.lean`)
- `ExtendedMinimumPrincipleInput` (literature input, proved: `extendedMinimumPrincipleInput_holds` in `Literature/ExtendedMinimumPrinciple.lean`)

*Formula (1.7)*, `positiveIntegral_final`:
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)

**Hypotheses of the earlier assemblies**, read from their signatures (confirmed with `#check`).
A literature input marked "proved" is discharged in the final theorems or in
`Proofs/Unconditional.lean`; a statement hypothesis marked "proved" is proved in the library.

*Theorem 1.1*, `theorem11_of_literature`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → p < 1 → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → p < 1 → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)

*Theorem 1.3*, `theorem13_of_literature'`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)

*Theorem 1.4*, `theorem14_of_literature_only`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)
- `StieltjesInversionInput` (literature input, proved: `stieltjesInversionInput_holds` in `Literature/StieltjesInversion.lean`)

*Formula (1.7)*, `positiveIntegral_of_literature`:
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)

*Theorem 1.4, reduction*, `theorem14_of_literature'`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)
- `StieltjesInversionInput` (literature input, proved: `stieltjesInversionInput_holds` in `Literature/StieltjesInversion.lean`)
- `∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → IntegerCaseHerglotzStatement p` (statement hypothesis, proved)
- `∀ p : ℝ, 0 < p → (∃ N : ℕ, 2 / p = N) → EndpointIntegrabilityStatement p` (statement hypothesis, proved)

*Theorem 1.4, non-integer case*, `theorem14_nonInteger_of_literature`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)

*Theorem 1.2*, `theorem12_of_literature_only`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)
- `MontelInput` (literature input, proved: `montelInput_holds` in `Literature/Montel.lean`)
- `HardyPoissonInput` (literature input, proved: `hardyPoissonInput_holds` in `Literature/HardyPoisson.lean`)
- `BoundedImaginaryPartInput` (literature input, proved: `boundedImaginaryPartInput_holds` in `Literature/BoundedImaginaryPart.lean`)
- `HopfLemmaInput` (literature input, proved: `hopfLemmaInput_holds` in `Literature/HopfLemma.lean`)
- `ExtendedMinimumPrincipleInput` (literature input, proved: `extendedMinimumPrincipleInput_holds` in `Literature/ExtendedMinimumPrinciple.lean`)

*Theorem 1.2, reduction*, `theorem12_of_literature'`:
- `∀ p : ℝ, 0 < p → ExtremalExistenceInput p` (literature input, proved: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`)
- `∀ p : ℝ, 1 ≤ p → UniquenessOneLeInput p` (literature input, proved: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`)
- `ConformalEquivalenceInput` (literature input, proved: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`)
- `∀ p : ℝ, 0 < p → MultiplicityBoundInput p` (literature input, proved: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`)
- `∀ p : ℝ, 0 < p → ∀ φ : ℂ → ℂ, IsExtremal p φ → OrthogonalityInput p φ` (literature input, proved: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`)
- `CartwrightLevinsonInput` (literature input, proved: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`)
- `ReproducingInput` (literature input, proved: `reproducingInput_holds` in `Literature/Reproducing.lean`)
- `BernsteinInput` (literature input, proved: `bernsteinInput_holds` in `Literature/Bernstein.lean`)
- `HadamardPartialFractionInput` (literature input, proved: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`)
- `RiemannMappingInput` (literature input, proved: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`)
- `UnimodularParsevalInput` (literature input, proved: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`)
- `AreaInequalityInput` (literature input, proved: `areaInequalityInput_holds` in `Literature/AreaInequality.lean`)
- `HerglotzRepresentationInput` (literature input, proved: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`)
- `SchwarzReflectionInput` (literature input, proved: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`)
- `MontelInput` (literature input, proved: `montelInput_holds` in `Literature/Montel.lean`)
- `HardyPoissonInput` (literature input, proved: `hardyPoissonInput_holds` in `Literature/HardyPoisson.lean`)
- `BoundedImaginaryPartInput` (literature input, proved: `boundedImaginaryPartInput_holds` in `Literature/BoundedImaginaryPart.lean`)
- `HopfLemmaInput` (literature input, proved: `hopfLemmaInput_holds` in `Literature/HopfLemma.lean`)
- `ExtendedMinimumPrincipleInput` (literature input, proved: `extendedMinimumPrincipleInput_holds` in `Literature/ExtendedMinimumPrinciple.lean`)
- `∀ p : ℝ, 0 < p → RegularizedIdentityStatement p` (statement hypothesis, proved)
- `∀ p : ℝ, 0 < p → CorrectionInHardyStatement p` (statement hypothesis, proved)
- `∀ p : ℝ, 0 < p → KeyInequalityStatement p` (statement hypothesis, proved)

## Conventions

The ledger is computed syntactically from the signatures of the theorems (`lake build` checks
that every theorem is proved; `bash verification/quality.sh` checks that no `sorry` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound` is used).

- A theorem **concludes** a statement when the conclusion of its signature is that statement,
  possibly applied to arguments (`theorem foo … : FooStatement p`). Its **hypotheses** are the
  named propositions among its binders: `...Input`, `...Statement`, the interface propositions
  of `Interfaces.lean` and result predicates such as `RegularizedIdentity` or `IsContourKernel`;
  bundles such as `MainAssemblyAux.LiteratureInputs` are expanded. Hypotheses that are ordinary
  data or facts (`0 < p`, `IsExtremal p φ`, `ZeroEnumeration φ τ`, `IsNormalizedPrimitive p φ W`,
  ...) are not listed. Quantifier ranges (`∀ p, 0 < p → …`) are ignored by this analysis; the
  main theorems above give them exactly.
- **Status of a statement.** *proved*: some theorem concludes it and each of its hypotheses is a
  literature input or is itself proved, recursively (the column names one such theorem and its
  hypotheses). *conditional*: theorems conclude it, but each of them depends, recursively, on an
  open statement; the open statements reached are listed. *open*: no theorem concludes it.
  *predicate*: a hypothesis predicate used inside other statements rather than a result; "supplied
  by" names the statement that provides it.
- **(iii) `...Input`**: an external result (from the literature or classical theory missing from
  Mathlib), never assumed globally: theorems that need it take it as an explicit hypothesis.
  Locators marked "to be checked" or "unverified" have not been confirmed against the book.
  All 22 inputs are proved, as theorems `...Input_holds` without hypotheses in
  `PWExtremals/Literature/`: nine from Tau Ceti declarations and thirteen by new proofs, partly
  ported from sibling projects (column "Proved in Lean" of the table "Literature inputs"). The
  main theorems (`Proofs/Unconditional.lean`) have no hypotheses.

Totals: 159 statements: 156 proved, 0 conditional, 0 open, 3 predicates; 22 literature inputs (22 proved in 30 files of `PWExtremals/Literature/`, 9 from Tau Ceti declarations and 13 by new proofs; 0 assumed); 262 theorems in the statement files and 1324 in 61 proof files.

## Notes on the formerly open statements and the statement hypotheses

- **Gaps of the source** among the formerly open statements (all proved now): `ContourKernelStatement` (`Positivity`, §8)
  and the uniform asymptotics `PhaseQuadrantAsymptoticStatement` (`PhaseMap`) that its planned
  proof needs; `CorrectionInHardyStatement` (`Monotonicity`, §5.2); `IntegerCaseHerglotzStatement`
  and `EndpointIntegrabilityStatement` (`ZeroExpansion`, §9). `RegularizedIdentityStatement` and
  `KeyInequalityStatement` (`Monotonicity`, §5.2–5.3) need Hardy-space theory, the Hopf lemma and
  boundary regularity. See §6 of the guides and `blueprint/NOTEBOOK.md`.
- **Possibly incomplete hypothesis lists.** `IntegerCaseHerglotzStatement` (the boundary identity
  `μ_p(s_n) = τ_n` for every `n ≥ 1` and the normalization `μ_p(z) - z → 0` are not hypotheses)
  and `CorrectionInHardyStatement` (hypothesis list of a gap of the source). If false as stated,
  every theorem assuming them is vacuous. `RegularizedIdentityStatement` lacks the hypothesis
  `Im g(x) = π x² |φ(x)|^p` (which would come from `CauchyContinuationStatement`).
- **Unused premises of frozen statements.** Some statements carry premises their proofs do not
  use (they are frozen, so the premises stay): `PhaseDomainThreeHalvesStatement` (evenness),
  `PhaseDistortionStatement` (`PeriodicImage`), `TipPreimageStatement`,
  `ArgBoundaryValuesStatement`, `PeriodicBoundaryCorrespondenceStatement` (`PeriodicImage`),
  `ExponentRegularityStatement` (`|φ_q| ≤ 1`), `BridgePositivityStatement` (`0 < p`).
- **Variants with an extra hypothesis.** `PhaseSplittingStatement`, `LaplaceRepresentationStatement`
  and `LaplaceRepresentationResonantStatement` quantify over a zero enumeration that the
  statement does not provide; they are proved through the `*_of_zeroEnumeration` variants, with
  `ZeroEnumerationExistsStatement`.
- **Theorem 1.2.** `MassDerivativeStatement` and `MonotonicityStatement` quantify over a family
  of extremal functions; its existence is `ExtremalExistenceInput p` for every `p > 0`.
  `CorrectionInHardyStatement` supplies the premise `InHardyTwo (correctionF p φ L)` of
  `RegularizedIdentityStatement`; the ledger does not follow premises inside an open statement, so
  the rows of `MonotonicityStatement` and `EntropyPositivityStatement` below list only
  `RegularizedIdentityStatement` and `KeyInequalityStatement`, while `theorem12_of_literature'`
  assumes all three open statements.

## Open statements

No theorem concludes these statements. *Diff.* is the estimate of the module guide (S, M, L, XL).

| Statement | Module | Paper | Diff. | Note |
| --- | --- | --- | --- | --- |

## Conditional statements

Concluded by theorems that depend, recursively, on open statements.

| Statement | Module | Theorem (file) | Open statements reached |
| --- | --- | --- | --- |

## Literature inputs

*Proved in Lean*: the theorem of `PWExtremals/Literature/` proving the input, with either the main Tau Ceti declarations it uses or the further files and the method of the new proof (code ported from sibling formalizations is named in the docstrings of the files). *Final theorems*: the final theorems (`Proofs/FinalTheorems.lean`) taking the input as a hypothesis, discharged in `Proofs/Unconditional.lean`. *Earlier assemblies*: the reductions taking it as a hypothesis.

| Input | Module | Source | Proved in Lean | Final theorems | Earlier assemblies |
| --- | --- | --- | --- | --- | --- |
| `AreaInequalityInput` | `BoundarySurjectivity` | Duren, *Univalent functions*, Ch. 2; Pommerenke, *Univalent functions*, §1.3 (sections to be checked) | **proved**: `areaInequalityInput_holds` in `Literature/AreaInequality.lean` (with `AreaInequalityAux.lean`), new proof: Tau Ceti's area formula `TauCeti.volume_image_eq_lintegral_enorm_deriv_sq` and `∫_𝔻 \|g\|² = π ∑ \|b_n\|²/(n + 1)`, with the measures, polar coordinates and Parseval on circles ported from the RudinDiag project (Rudin diagonal restriction) | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `BernsteinInput` | `TailEstimate` | Bernstein inequality: Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2 (locator unverified) | **proved**: `bernsteinInput_holds` in `Literature/Bernstein.lean`, new proof: sharp constant `π`, from M. Riesz's interpolation formula in a truncated form (Phragmén–Lindelöf, Cauchy estimate, `∑ 1/(2j+1)² = π²/8`) | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `BoundedImaginaryPartInput` | `Monotonicity` | corollary of M. Riesz / Zygmund, Garnett, *Bounded Analytic Functions*, Ch. III (not in this form in the literature; derivation in the docstring) | **proved**: `boundedImaginaryPartInput_holds` in `Literature/BoundedImaginaryPart.lean`, new proof: Pick majorant `i(G² + 2M²)` and the Poisson inequality for Pick functions from the Herglotz representation and Stieltjes inversion; no M. Riesz theorem | `theorem12_final` | `theorem12_of_literature'`, `theorem12_of_literature_only` |
| `CartwrightLevinsonInput` | `SimpleZeros` | Cartwright–Levinson: Levin, *Lectures on entire functions*, AMS 1996, Lecture 17 (the paper's [Levin, p. 129]) | **proved**: `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean` (with `CartwrightLevinsonBounded.lean`, `CartwrightLevinsonPick.lean`, `CartwrightLevinsonPoisson.lean`, `CartwrightLevinsonCount.lean`), new proof: for the class of the input (real zeros): boundedness on `ℝ`, a Pick function (`herglotzRepresentationInput_holds`), Poisson sums over the zeros (`hadamardPartialFractionInput_holds`) and an elementary Tauberian count (NB-012a); the general Cartwright–Levinson theorem is not formalized | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `ConformalEquivalenceInput` | `Uniqueness` | Ahlfors, *Complex Analysis*, Ch. 4, §3 (Schwarz lemma) and Ch. 6; Rudin, *Real and Complex Analysis*, Thm. 12.6 (automorphisms of the disc), transported by a Cayley map | **proved**: `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`, from Tau Ceti's `TauCeti.exists_eqOn_unitDiscStandardAutomorphismFormula_comp`, `TauCeti.isOpen_image_of_differentiableOn_of_injOn` | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only` |
| `ExtendedMinimumPrincipleInput` | `Monotonicity` | Ransford, *Potential Theory in the Complex Plane*, Thm 3.6.9 (theorem number to be checked) | **proved**: `extendedMinimumPrincipleInput_holds` in `Literature/ExtendedMinimumPrinciple.lean`, new proof: minimum principle at the frontier and at infinity (Tau Ceti's strong minimum principle on discs) plus logarithmic barriers at the exceptional points | `theorem12_final` | `theorem12_of_literature'`, `theorem12_of_literature_only` |
| `ExtremalExistenceInput` | `Uniqueness` | [Levin–Lubinsky, J. Anal. Math. 125 (2015)]; [BCOS, §2] (locator to be checked) | **proved**: `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`, new proof: minimizing sequence, a uniform bound on `ℝ` from the Plancherel–Pólya lemmas, Phragmén–Lindelöf, Montel (`montelInput_holds`) and Fatou; witness `sinc(πz/k)^k`, `kp > 1` | `theorem11_final`, `theorem13_final`, `theorem14_final`, `theorem12_final` | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only` |
| `HadamardEvenInput` | `Uniqueness` | Levin, *Lectures on entire functions*, Lecture 4; Boas, *Entire functions*, Thm. 2.10.1 | **proved**: `hadamardEvenInput_holds` in `Literature/HadamardEven.lean`, from Tau Ceti's `TauCeti.hadamard_of_orderLE_one` | none | none |
| `HadamardPartialFractionInput` | `DifferentialEquation` | Hadamard factorization: [Levin, Ch. I, §10] or Boas, *Entire functions*, Ch. 2 (references to be checked) | **proved**: `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`, from Tau Ceti's `TauCeti.OrderLE.logDeriv_eq_add_tsum`, `TauCeti.OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div` | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `HardyPoissonInput` | `Monotonicity` | Garnett, *Bounded Analytic Functions*, Ch. II (chapter-level reference) | **proved**: `hardyPoissonInput_holds` in `Literature/HardyPoisson.lean` (with `HardyPoissonAux.lean`), new proof: Poisson formula for bounded holomorphic functions (Cauchy on rectangles), applied on horizontal slices, a Fatou bound and the limit by truncation and dominated convergence; guided by the Tau Ceti HEAD proof, one lemma copied from it (commit `ba0390d8`) | `theorem12_final` | `theorem12_of_literature'`, `theorem12_of_literature_only` |
| `HerglotzRepresentationInput` | `Inputs` | Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, AMS 2014, §3.4, Thm. 3.20 | **proved**: `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`, from Tau Ceti's `TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add` | none | `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `HopfLemmaInput` | `Monotonicity` | lower Harnack inequality: Ransford, *Potential Theory in the Complex Plane*, §1.3 (reference to be checked); Hopf lemma: Gilbarg–Trudinger, Lemma 3.4 | **proved**: `hopfLemmaInput_holds` in `Literature/HopfLemma.lean`, from Tau Ceti's `InnerProductSpace.HarmonicOnNhd.harnack_inequality_center` | none | `theorem12_of_literature'`, `theorem12_of_literature_only` |
| `MontelInput` | `MassDerivative` | Montel: Conway, *Functions of One Complex Variable I*, 2nd ed., Thm VII.2.9; Rudin, *Real and Complex Analysis*, 3rd ed., Thm 14.6 (reference to be checked) | **proved**: `montelInput_holds` in `Literature/Montel.lean`, from Tau Ceti's `TauCeti.montel` | none | `theorem12_of_literature'`, `theorem12_of_literature_only` |
| `MultiplicityBoundInput` | `SimpleZeros` | [BCOS, Lemma 3.2] (corrected; proof via [BCOS, Lemma 3.1]) | **proved**: `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`, new proof: direct competitor `(1 - s²z²/(z - t)²)φ`: loss `O(s^{mp+1})` near the zero against a gain of order `s²` near the origin (NB-013a); no first-variation lemma | `theorem11_final`, `theorem13_final`, `theorem14_final`, `theorem12_final`, `positiveIntegral_final` | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `OrthogonalityInput` | `CauchyTransform` | [BCOS, Lemma 3.3(a)], from the first-variation lemma [BCOS, Lemma 3.1] (the paper cites "[BCOS, Lemma 3.1]"); orthogonality relation (1.2) | **proved**: `orthogonalityInput_holds` in `Literature/Orthogonality.lean`, new proof: first variation `φ(z)(1 + εz/(z - τ))`, `ε` real, with dominated convergence and `\|(\|1+εr\|^p - 1)/ε\| ≤ \|1+r\|^p + \|1-r\|^p + \|r\|`, for every `p > 0` (NB-001a) | `theorem11_final`, `theorem13_final`, `theorem14_final`, `theorem12_final`, `positiveIntegral_final` | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `PlancherelPolyaInput` | `LocalMaximal` | Plancherel–Pólya, Comment. Math. Helv. 10 (1937) 110–163; Levin, *Lectures on entire functions*, Lecture 20 (locator unverified) | **proved**: `plancherelPolyaInput_holds` in `Literature/PlancherelPolya.lean` (with `PlancherelPolyaAux.lean`), new proof: window integrals and two Phragmén–Lindelöf steps (Plancherel–Pólya 1937), with the sub-mean-value inequality from Tau Ceti's Jensen formula and maximum principle; assumed by no main theorem, used by `reproducingInput_holds` | none | none |
| `ReproducingInput` | `LocalMaximal` | reproducing formula `f = η ∗ f` of Paley–Wiener theory (Paley–Wiener–Schwartz theorem), tex line 297 | **proved**: `reproducingInput_holds` in `Literature/Reproducing.lean` (with `ReproducingGauss.lean`), new proof: kernel `η = 𝓕⁻¹ψ`, Gaussian regularization and Fourier inversion, with the Gaussian contour-shift bound ported from the Fourier frames project `MR1923965`; boundedness on `ℝ` from `plancherelPolyaInput_holds` | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `RiemannMappingInput` | `BoundarySurjectivity` | Ahlfors, *Complex Analysis*, Ch. 6, Thm. 1 | **proved**: `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`, from Tau Ceti's `TauCeti.exists_isNormalizedRiemannMapOn` | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `SchwarzReflectionInput` | `Inputs` | Ahlfors, *Complex Analysis*, §4.6.5 | **proved**: `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`, from Tau Ceti's `TauCeti.differentiableOn_schwarzReflection_of_symmetric` | none | `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `StieltjesInversionInput` | `Inputs` | Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., GSM 157, §3.4 (theorem number to be checked) | **proved**: `stieltjesInversionInput_holds` in `Literature/StieltjesInversion.lean`, from Tau Ceti's `MeasureTheory.tendsto_intervalIntegral_im_resolventTransform` | none | `theorem14_of_literature'`, `theorem14_of_literature_only` |
| `UnimodularParsevalInput` | `BoundarySurjectivity` | Garnett, *Bounded analytic functions*, Ch. II; Duren, *Theory of H^p spaces*, §1.1 and §2.4 (sections to be checked) | **proved**: `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`, new proof: Parseval on circles of radius `r < 1`, radial limit and monotone limit; the Cauchy-formula lemma `circleCoeff_eq_taylorCoeff` ported from the weighted `L¹` Dirichlet project, the termwise integration after RudinDiag | none | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |
| `UniquenessOneLeInput` | `Uniqueness` | [Levin–Lubinsky, J. Anal. Math. 125 (2015)] (strict convexity for `p > 1`; locator to be checked) | **proved**: `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`, new proof: for every `p ≥ 1`, including `p = 1`: convex combinations of extremals are extremal and their zeros are common zeros, so `ψ/φ` omits `(-∞, 0]` and Liouville makes it constant (NB-000a); no strict convexity, no Levin–Lubinsky | `theorem11_final`, `theorem13_final`, `theorem14_final`, `theorem12_final`, `positiveIntegral_final` | `theorem11_of_literature`, `theorem13_of_literature'`, `theorem14_of_literature'`, `theorem14_nonInteger_of_literature`, `theorem12_of_literature'`, `theorem12_of_literature_only`, `theorem14_of_literature_only`, `positiveIntegral_of_literature` |

## Summary by module

| Module | Group | Statements | proved | conditional | open | predicates | Inputs | Proof files concluding its statements |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| [Basic](#basic-shared) | shared | 0 | 0 | 0 | 0 | 0 | 0 | — |
| [Objects](#objects-shared) | shared | 0 | 0 | 0 | 0 | 0 | 0 | — |
| [Inputs](#inputs-shared) | shared | 0 | 0 | 0 | 0 | 0 | 3 | — |
| [Interfaces](#interfaces-shared) | shared | 1 | 1 | 0 | 0 | 0 | 0 | — |
| [Competitors](#competitors-group-a) | A | 0 | 0 | 0 | 0 | 0 | 0 | — |
| [TailEstimate](#tailestimate-group-a) | A | 4 | 4 | 0 | 0 | 0 | 1 | — |
| [LocalMaximal](#localmaximal-group-a) | A | 6 | 6 | 0 | 0 | 0 | 2 | `Proofs/LocalMaximal.lean` |
| [BetaIntegral](#betaintegral-group-a) | A | 8 | 8 | 0 | 0 | 0 | 0 | `Proofs/BetaIntegral.lean` |
| [SimpleZeros](#simplezeros-group-a) | A | 8 | 8 | 0 | 0 | 0 | 2 | `Proofs/MainAssembly.lean`, `Proofs/SimpleZeros.lean` |
| [CauchyTransform](#cauchytransform-group-b) | B | 7 | 7 | 0 | 0 | 0 | 1 | `Proofs/CauchyTransform.lean` |
| [DifferentialEquation](#differentialequation-group-b) | B | 6 | 5 | 0 | 0 | 1 | 1 | `Proofs/DifferentialEquation.lean` |
| [LocalCauchy](#localcauchy-group-b) | B | 11 | 11 | 0 | 0 | 0 | 0 | `Proofs/LocalCauchy.lean` |
| [Univalence](#univalence-group-b) | B | 0 | 0 | 0 | 0 | 0 | 0 | — |
| [PowerIdentity](#poweridentity-group-b) | B | 15 | 15 | 0 | 0 | 0 | 0 | `Proofs/PowerIdentity.lean` |
| [ImageDomain](#imagedomain-group-c) | C | 1 | 1 | 0 | 0 | 0 | 0 | `Proofs/ImageDomain.lean` |
| [BoundarySurjectivity](#boundarysurjectivity-group-c) | C | 1 | 1 | 0 | 0 | 0 | 3 | `Proofs/BoundarySurjectivity.lean` |
| [ConformalImage](#conformalimage-group-c) | C | 4 | 4 | 0 | 0 | 0 | 0 | `Proofs/ConformalImage.lean`, `Proofs/MainAssembly.lean`, `Proofs/ShiftedBoundary.lean` |
| [Uniqueness](#uniqueness-group-c) | C | 5 | 5 | 0 | 0 | 0 | 4 | `Proofs/Theorem11.lean`, `Proofs/Uniqueness.lean` |
| [PeriodicMap](#periodicmap-group-d) | D | 22 | 22 | 0 | 0 | 0 | 0 | `Proofs/PeriodicBoundary.lean`, `Proofs/PeriodicMap.lean` |
| [CorrectionLimit](#correctionlimit-group-d) | D | 4 | 4 | 0 | 0 | 0 | 0 | `Proofs/CorrectionLimit.lean` |
| [PhaseMap](#phasemap-group-d) | D | 18 | 18 | 0 | 0 | 0 | 0 | `Proofs/MainAssembly.lean`, `Proofs/PhaseMap.lean`, `Proofs/PhaseQuadrant.lean`, `Proofs/PhaseQuadrantAsymptotic.lean`, `Proofs/PhaseRealBoundary.lean`, `Proofs/PhaseSplitting.lean` |
| [Amplitudes](#amplitudes-group-e) | E | 6 | 6 | 0 | 0 | 0 | 0 | `Proofs/Amplitudes.lean`, `Proofs/AmplitudesConvolution.lean`, `Proofs/AmplitudesIdentity.lean`, `Proofs/AmplitudesLaplace.lean`, `Proofs/AmplitudesRegular.lean`, `Proofs/MainAssembly.lean` |
| [FourierContinuation](#fouriercontinuation-group-e) | E | 5 | 5 | 0 | 0 | 0 | 0 | `Proofs/FourierContinuation.lean`, `Proofs/FourierContinuationContour.lean`, `Proofs/FourierReflection.lean`, `Proofs/MainAssembly.lean` |
| [Positivity](#positivity-group-e) | E | 5 | 5 | 0 | 0 | 0 | 0 | `Proofs/ContourKernel.lean`, `Proofs/Formula17.lean`, `Proofs/Positivity.lean` |
| [ZeroExpansion](#zeroexpansion-group-f) | F | 8 | 8 | 0 | 0 | 0 | 0 | `Proofs/EndpointIntegrability.lean`, `Proofs/IntegerCaseHerglotz.lean`, `Proofs/MainAssembly.lean`, `Proofs/Theorem14NonInteger.lean`, `Proofs/ZeroExpansion.lean` |
| [MassDerivative](#massderivative-group-f) | F | 6 | 4 | 0 | 0 | 2 | 1 | `Proofs/MassDerivative.lean` |
| [Monotonicity](#monotonicity-group-f) | F | 8 | 8 | 0 | 0 | 0 | 4 | `Proofs/CorrectionInHardy.lean`, `Proofs/KeyInequality.lean`, `Proofs/Monotonicity.lean`, `Proofs/RegularizedIdentity.lean` |
| [MainTheorems](#maintheorems-assembly) | assembly | 0 | 0 | 0 | 0 | 0 | 0 | — |

## Proof files

| File | Theorems | Statements concluded | Direct imports |
| --- | --- | --- | --- |
| `Proofs/Amplitudes.lean` | 7 | `AmpTEntireStatement`, `AmpTRegularStatement`, `AmplitudeIdentityStatement`, `AmplitudeLaplaceStatement`, `AmplitudeRepresentationStatement`, `RealAmplitudeStatement` | `Proofs.AmplitudesIdentity`, `Proofs.AmplitudesLaplace`, `Proofs.AmplitudesRegular`, `Proofs.AmplitudesConvolution` |
| `Proofs/AmplitudesConvolution.lean` | 21 | `AmplitudeLaplaceStatement` | `Amplitudes` |
| `Proofs/AmplitudesIdentity.lean` | 2 | `AmplitudeIdentityStatement` | `Amplitudes`, `PowerIdentity`, `PeriodicMap` |
| `Proofs/AmplitudesLaplace.lean` | 24 | `AmplitudeRepresentationStatement`, `RealAmplitudeStatement` | `Amplitudes` |
| `Proofs/AmplitudesRegular.lean` | 32 | `AmpTEntireStatement`, `AmpTRegularStatement` | `Amplitudes` |
| `Proofs/BetaIntegral.lean` | 28 | `BetaComparisonStatement`, `BetaIntegrableStatement`, `BetaNegStatement`, `BetaTwoDiffStatement`, `BetaTwoFormulaStatement`, `BetaTwoSecStatement`, `RealBetaGammaStatement`, `RealBetaStrictAntiStatement` | `BetaIntegral` |
| `Proofs/BoundarySurjectivity.lean` | 15 | `BoundarySurjectivityStatement` | `BoundarySurjectivity` |
| `Proofs/CauchyTransform.lean` | 19 | `CauchyContinuationStatement`, `CauchyDerivStatement`, `CauchyGrowthExplicitStatement`, `CauchyGrowthStatement`, `CauchyNearZeroStatement`, `OrthogonalityIntegrableStatement`, `SegmentContinuationStatement` | `CauchyTransform` |
| `Proofs/ConformalImage.lean` | 10 | `BoundaryArcStatement`, `BoundaryLimitStatement`, `FrontierClusterStatement` | `ConformalImage`, `Proofs.ImageDomain` |
| `Proofs/ContourKernel.lean` | 13 | `ContourKernelStatement` | `Proofs.PhaseQuadrantAsymptotic`, `Proofs.ContourKernelLocal`, `Proofs.Positivity` |
| `Proofs/ContourKernelLocal.lean` | 13 | — | `Proofs.PeriodicMap` |
| `Proofs/CorrectionInHardy.lean` | 14 | `CorrectionInHardyStatement` | `Proofs.PhaseRealBoundary`, `Proofs.CorrectionInHardyStrip` |
| `Proofs/CorrectionInHardyLogSin.lean` | 14 | — | `Proofs.PeriodicBoundary` |
| `Proofs/CorrectionInHardyStrip.lean` | 22 | — | `Monotonicity`, `Proofs.Theorem11`, `Proofs.CorrectionLimit`, `Proofs.CorrectionInHardyLogSin` |
| `Proofs/CorrectionLimit.lean` | 21 | `CorrectionLimitComplexStatement`, `CorrectionLimitStatement`, `ImaginaryAxisLogStatement`, `UpperGrowthStatement` | `CorrectionLimit`, `Proofs.CauchyTransform` |
| `Proofs/DifferentialEquation.lean` | 24 | `DifferentialEquationStatement`, `IntegrationByPartsStatement`, `LinearZeroCountOfDensityStatement`, `PartialFractionSummabilityStatement`, `ZeroTermIdentityStatement` | `DifferentialEquation`, `Proofs.CauchyTransform`, `Proofs.LocalMaximal` |
| `Proofs/EndpointIntegrability.lean` | 5 | `EndpointIntegrabilityStatement` | `Proofs.PhaseRealBoundary`, `Proofs.EndpointIntegrabilityAux` |
| `Proofs/EndpointIntegrabilityAux.lean` | 20 | — | `ZeroExpansion`, `Proofs.CauchyTransform` |
| `Proofs/FinalTheorems.lean` | 5 | — | `Proofs.Theorem12`, `Proofs.Theorem14`, `Proofs.Formula17`, `Literature.SchwarzReflection`, `Literature.RiemannMapping`, `Literature.Montel`, `Literature.HopfLemma`, `Literature.ConformalEquivalence`, `Literature.HadamardPartialFraction`, `Literature.Herglotz`, `Literature.StieltjesInversion`, `Literature.AreaInequality`, `Literature.UnimodularParseval`, `Literature.Bernstein`, `Literature.CartwrightLevinson`, `Literature.Reproducing` |
| `Proofs/Formula17.lean` | 3 | `PositiveIntegralStatement` | `Proofs.ContourKernel` |
| `Proofs/FourierContinuation.lean` | 6 | `AnalyticityStatement`, `ExactCosineStatement`, `ReflectionStatement`, `RemainderVanishesStatement` | `Proofs.Amplitudes`, `Proofs.FourierReflection`, `Proofs.FourierContinuationContour` |
| `Proofs/FourierContinuationContour.lean` | 34 | `ExactCosineStatement`, `RemainderVanishesStatement` | `FourierContinuation` |
| `Proofs/FourierReflection.lean` | 34 | `AnalyticityStatement`, `ReflectionStatement` | `FourierContinuation` |
| `Proofs/ImageDomain.lean` | 7 | `FrontierImageDomainStatement` | `ImageDomain` |
| `Proofs/IntegerCaseHerglotz.lean` | 4 | `IntegerCaseHerglotzStatement` | `Proofs.IntegerCaseHerglotzBoundary` |
| `Proofs/IntegerCaseHerglotzBoundary.lean` | 25 | — | `Proofs.PhaseRealBoundary`, `Proofs.IntegerCaseHerglotzPeriodic`, `Proofs.IntegerCaseHerglotzMeasure` |
| `Proofs/IntegerCaseHerglotzMeasure.lean` | 15 | — | `Proofs.MainAssembly` |
| `Proofs/IntegerCaseHerglotzPeriodic.lean` | 18 | — | `Proofs.PeriodicBoundary`, `Proofs.PhaseMap` |
| `Proofs/KeyInequality.lean` | 7 | `KeyInequalityStatement` | `Proofs.KeyInequalityAux` |
| `Proofs/KeyInequalityAux.lean` | 25 | — | `Monotonicity`, `Proofs.KeyInequalityGeometry`, `Proofs.PhaseQuadrant`, `Proofs.ConformalImage` |
| `Proofs/KeyInequalityGeometry.lean` | 26 | — | `Proofs.ImageDomain` |
| `Proofs/LocalCauchy.lean` | 84 | `CauchyBoundaryContinuityStatement`, `LocalConstLargePosStatement`, `LocalExpansionLargeStatement`, `LocalExpansionOneStatement`, `LocalExpansionSmallStatement`, `LocalIntegralAStatement`, `LocalJDivisionStatement`, `LocalJOneStatement`, `LocalJSmallStatement`, `LocalZeroLimitStatement`, `VerticalLimitStatement` | `LocalCauchy`, `Proofs.CauchyTransform` |
| `Proofs/LocalMaximal.lean` | 19 | `LocalBoundStatement`, `LocalHolderStatement`, `PeetreBoundedStatement`, `PeetreHolderStatement`, `PeetreStatement` | `LocalMaximal`, `TailEstimate` |
| `Proofs/MainAssembly.lean` | 28 | `AmplitudeRepresentationStatement`, `AnalyticityStatement`, `BoundaryArcStatement`, `PhaseSplittingStatement`, `TipPreimageStatement`, `ZeroEnumerationExistsStatement`, `ZeroExpansionStatement` | `Proofs.Theorem11`, `Proofs.MassDerivative`, `Proofs.Monotonicity`, `Proofs.CorrectionLimit`, `Proofs.FourierContinuation`, `Proofs.Amplitudes`, `Proofs.PhaseSplitting`, `Proofs.PhaseMap`, `Proofs.PeriodicMap`, `Proofs.PeriodicBoundary`, `Proofs.ZeroExpansion`, `Proofs.ConformalImage`, `Proofs.ImageDomain`, `Proofs.LocalCauchy`, `Proofs.ShiftedBoundary`, `Proofs.PhaseQuadrant` |
| `Proofs/MassDerivative.lean` | 26 | `ExponentRegularityStatement`, `ExtremalContinuityOfInputsStatement`, `LebesgueRangeOfTailStatement`, `MassDerivativeStatement` | `MassDerivative` |
| `Proofs/Monotonicity.lean` | 13 | `ArgBoundaryValuesStatement`, `BridgePositivityStatement`, `EntropyPositivityStatement`, `IntervalPositivityStatement`, `MonotonicityStatement` | `Monotonicity`, `Proofs.MassDerivative` |
| `Proofs/PeriodicBoundary.lean` | 97 | `PeriodicBoundaryArcStatement`, `PeriodicBoundaryCorrespondenceStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicImageStatement`, `PeriodicMapsToStatement` | `Proofs.PeriodicMap`, `Proofs.LocalCauchy`, `Proofs.ImageDomain`, `Proofs.BoundarySurjectivity` |
| `Proofs/PeriodicMap.lean` | 55 | `LogSinPiStatement`, `PeriodicBoundaryFrontierStatement`, `PeriodicHAsymptoticStatement`, `PeriodicHDifferentiableStatement`, `PeriodicHImPosStatement`, `PeriodicHPeriodicStatement`, `PeriodicHReflectStatement`, `PeriodicImageStatement`, `PeriodicODEStatement`, `PeriodicPowerIdentityStatement`, `PeriodizationStatement`, `UpsilonAsymptoticStatement`, `UpsilonEqOnStatement`, `UpsilonExistsStatement`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`, `UpsilonInjOnStatement`, `UpsilonMonotoneStatement`, `UpsilonQuasiPeriodicStatement` | `Proofs.PeriodicMapAux`, `Univalence` |
| `Proofs/PeriodicMapAux.lean` | 54 | — | `PeriodicMap`, `CauchyTransform` |
| `Proofs/PhaseMap.lean` | 51 | `BorelLaplaceStatement`, `CosineTransformStatement`, `LaplaceFromSplittingStatement`, `LaplaceRepresentationResonantStatement`, `LaplaceRepresentationStatement`, `OddBorelStatement`, `OddLaurentStatement`, `PhaseAxisResonantStatement`, `PhaseContinuationStatement`, `PhaseDistortionStatement`, `PhaseDomainThreeHalvesStatement`, `PhaseMapHolomorphicStatement`, `TipPreimageStatement` | `PhaseMap`, `CauchyTransform`, `Univalence`, `ConformalImage`, `Proofs.PeriodicMap` |
| `Proofs/PhaseQuadrant.lean` | 12 | `PhaseDomainQuadrantStatement` | `Proofs.PhaseMap`, `Proofs.ShiftedBoundary`, `Proofs.ImageDomain` |
| `Proofs/PhaseQuadrantAsymptotic.lean` | 21 | `PhaseQuadrantAsymptoticStatement` | `Proofs.PhaseRealBoundary` |
| `Proofs/PhaseRealBoundary.lean` | 19 | `PhaseRealBoundaryStatement` | `Proofs.MainAssembly` |
| `Proofs/PhaseSplitting.lean` | 19 | `LaplaceRepresentationResonantStatement`, `LaplaceRepresentationStatement`, `PhaseContinuationStatement`, `PhaseSplittingStatement` | `Proofs.PhaseMap`, `Proofs.PhaseSplittingKernel`, `Proofs.PhaseSplittingFourier`, `Proofs.PhaseSplittingLaurent` |
| `Proofs/PhaseSplittingFourier.lean` | 21 | — | `Basic` |
| `Proofs/PhaseSplittingKernel.lean` | 21 | — | `Proofs.PhaseMap` |
| `Proofs/PhaseSplittingLaurent.lean` | 7 | — | `Basic` |
| `Proofs/Positivity.lean` | 50 | `AbsolutelyMonotoneStatement`, `ContourIdentityStatement`, `PositiveIntegralStatement` | `Positivity` |
| `Proofs/PowerIdentity.lean` | 88 | `AroundZeroStatement`, `BoundaryCurveStatement`, `BoundaryRelationStatement`, `LogBranchExistsStatement`, `LogFormulaStatement`, `NegativeIntervalStatement`, `NormalizedPrimitiveBigOStatement`, `NormalizedPrimitiveExistsStatement`, `PositiveIntervalStatement`, `PrimitiveContinuationStatement`, `UpperHalfPlanePrimitiveStatement`, `ZeroArgLimitStatement`, `ZeroCornerLimitStatement`, `ZeroImWLimitStatement`, `ZeroLimitExistsStatement` | `PowerIdentity` |
| `Proofs/RegularizedIdentity.lean` | 18 | `RegularizedIdentityStatement` | `Monotonicity`, `Uniqueness`, `Proofs.CauchyTransform`, `Proofs.PowerIdentity`, `Proofs.Monotonicity` |
| `Proofs/ShiftedBoundary.lean` | 12 | `ShiftedMapBoundaryCorrespondenceStatement` | `ConformalImage`, `Proofs.PowerIdentity`, `Proofs.CauchyTransform`, `Proofs.ImageDomain` |
| `Proofs/SimpleZeros.lean` | 25 | `RealZerosStatement`, `SimpleZerosStatement`, `ZeroDensityStatement`, `ZeroEnumerationExistsStatement`, `ZeroSplitDecreaseStatement`, `ZeroSplitMemStatement` | `SimpleZeros`, `Proofs.BetaIntegral` |
| `Proofs/Theorem11.lean` | 4 | `ConformalDataStatement` | `MainTheorems`, `Proofs.Uniqueness`, `Proofs.PowerIdentity`, `Proofs.SimpleZeros`, `Proofs.BoundarySurjectivity`, `Proofs.DifferentialEquation`, `Proofs.LocalCauchy`, `Proofs.LocalMaximal`, `Proofs.CauchyTransform` |
| `Proofs/Theorem12.lean` | 1 | — | `Proofs.PhaseRealBoundary`, `Proofs.RegularizedIdentity`, `Proofs.CorrectionInHardy`, `Proofs.KeyInequality` |
| `Proofs/Theorem14.lean` | 1 | — | `Proofs.IntegerCaseHerglotz`, `Proofs.EndpointIntegrability` |
| `Proofs/Theorem14NonInteger.lean` | 3 | `EndpointIntegrabilityStatement`, `ZeroExpansionStatement` | `Proofs.PhaseRealBoundary` |
| `Proofs/Unconditional.lean` | 5 | — | `Proofs.FinalTheorems`, `Literature.ExtremalExistence`, `Literature.UniquenessOneLe`, `Literature.MultiplicityBound`, `Literature.Orthogonality`, `Literature.BoundedImaginaryPart`, `Literature.ExtendedMinimumPrinciple`, `Literature.HardyPoisson` |
| `Proofs/Uniqueness.lean` | 4 | `CauchyGExpansionStatement`, `ConformalDataStatement` | `Uniqueness`, `Proofs.ConformalImage` |
| `Proofs/ZeroExpansion.lean` | 18 | `HerglotzExpansionStatement`, `HerglotzRadiusStatement`, `LaplaceExpansionStatement`, `LaplaceRadiusStatement`, `PhaseNotAnalyticStatement`, `ZeroExpansionStatement` | `ZeroExpansion`, `SimpleZeros`, `Proofs.ZeroExpansionAux`, `Proofs.ZeroExpansionPhase`, `Proofs.AmplitudesLaplace` |
| `Proofs/ZeroExpansionAux.lean` | 24 | — | `ZeroExpansion` |
| `Proofs/ZeroExpansionPhase.lean` | 11 | — | `Proofs.ZeroExpansionAux` |

## `Basic` (shared)

Imports: `Mathlib`. 9 theorems in the statement file, 0 statements, 0 inputs, 10 other definitions.

**Theorems in the statement file**: `isOpen_upperHalfPlane`, `convex_upperHalfPlane`, `isPreconnected_upperHalfPlane`, `ofReal_mul_I_mem_upperHalfPlane`, `nhdsWithin_upperHalfPlane_neBot`, `nhdsWithin_upperHalfPlane_zero_neBot`, `tendsto_ofReal_mul_I_nhdsWithin`, `tendsto_add_ofReal_mul_I_nhdsWithin`, `tendsto_vertical_of_tendsto_nhdsWithin`.

Predicates (`Prop`-valued, neither statement nor input): `HasExpTypeLE`, `IsExtremal`, `ZeroEnumeration`.

Definitions: `upperHalfPlane`, `lpMass`, `PW`, `Admissible`, `extremalValue`, `zeroSet`, `referenceZero`.

## `Objects` (shared)

Imports: `Basic`. 4 theorems in the statement file, 0 statements, 0 inputs, 12 other definitions.

**Theorems in the statement file**: `shiftedMap_im`, `injOn_shiftedMap`, `IsNormalizedPrimitive.differentiableOn_shiftedMap`, `boundaryValue_eq_of_tendsto`.

Predicates (`Prop`-valued, neither statement nor input): `IsNormalizedPrimitive`, `IsPeriodicPrimitive`.

Definitions: `cauchyG`, `periodicH`, `ellP`, `shiftedMap`, `boundaryValue`, `boundaryArg`, `pocketPlus`, `pocketMinus`, `imageDomain`, `periodicDomain`.

## `Inputs` (shared)

Imports: `Basic`. 0 theorems in the statement file, 0 statements, 3 inputs, 0 other definitions.

**External inputs**: `HerglotzRepresentationInput` (proved by `herglotzRepresentationInput_holds` in `Literature/Herglotz.lean`), `SchwarzReflectionInput` (proved by `schwarzReflectionInput_holds` in `Literature/SchwarzReflection.lean`), `StieltjesInversionInput` (proved by `stieltjesInversionInput_holds` in `Literature/StieltjesInversion.lean`) (sources in "Literature inputs").

## `Interfaces` (shared)

Imports: `Objects`, `Inputs`. 0 theorems in the statement file, 1 statement, 0 inputs, 14 other definitions.

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `ImagAxisPhaseStatement` | (4.4), (4.2) | proved | `imagAxisPhase_of_even` (`Uniqueness.lean`) | — |

Predicates (`Prop`-valued, neither statement nor input): `TailBound`, `LocalBound`, `RealSimpleZeros`, `IsLogBranch`, `PowerIdentity`, `ConformalImage`, `UniqueExtremal`, `PeriodicImage`, `CorrectionLimit`, `IsPhaseMap`, `LaplaceRepresentation`, `LogAxisGrowth`, `EnvelopeBound`, `HasBoundaryCorrespondence`.

## `Competitors` (group A)

Imports: `Interfaces`. 40 theorems in the statement file, 0 statements, 0 inputs, 3 other definitions. Guide: [modules/Competitors.md](modules/Competitors.md).

**Theorems in the statement file**: `HasExpTypeLE.const_nonneg`, `HasExpTypeLE.mono`, `HasExpTypeLE.const`, `HasExpTypeLE.id`, `HasExpTypeLE.mul`, `HasExpTypeLE.add`, `HasExpTypeLE.const_mul`, `HasExpTypeLE.comp_mul`, `HasExpTypeLE.comp_add`, `HasExpTypeLE.comp_neg`, `HasExpTypeLE.conj_conj`, `HasExpTypeLE.dslope`, `norm_sin_le_exp_norm`, `hasExpTypeLE_sin`, `hasExpTypeLE_csinc`, `csinc_ofReal`, `norm_csinc_ofReal_le_one`, `norm_csinc_ofReal_le_inv`, `lpMass_nonneg`, `continuous_norm_rpow`, `eq_zero_of_integral_eq_zero`, `lpMass_comp_mul`, `lpMass_comp_mul_mul`, `mem_PW_comp_mul_mul`, `mem_PW_translate`, `IsExtremal.lpMass_eq`, `IsExtremal.lpMass_pos`, `IsExtremal.extremalValue_pos`, `IsExtremal.norm_le_one`, `IsExtremal.reflect`, `IsExtremal.conj_conj`, `IsExtremal.im_eq_zero`, `IsExtremal.deriv_zero`, `UniqueExtremal.even`, `UniqueExtremal.conj_conj`, `IsExtremal.comp_mul_not_mem_PW`, `sincCompetitor_mem_admissible`, `selfCompetitor_mem_admissible`, `lpMass_sincCompetitor`, `lpMass_selfCompetitor`.

Definitions: `csinc`, `sincCompetitor`, `selfCompetitor`.

## `TailEstimate` (group A)

Imports: `Interfaces`, `Competitors`. 13 theorems in the statement file, 4 statements, 1 input, 3 other definitions. Guide: [modules/TailEstimate.md](modules/TailEstimate.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `LocalMassStatement` | Lemma 2.1, tex lines 266–268 | proved | `localMass` (`TailEstimate.lean`) | `BernsteinInput` |
| `ThresholdStatement` | Lemma 2.1, tex lines 264–275 | proved | `threshold` (`TailEstimate.lean`) | `LocalMassStatement` |
| `TailEstimateStatement` | Lemma 2.1, (2.1) | proved | `tailEstimate` (`TailEstimate.lean`) (also `tailEstimate_of_threshold`) | `BernsteinInput` |
| `TailEstimateUniformStatement` | Lemma 2.1, Lemma 5.1 | proved | `tailEstimateUniform` (`TailEstimate.lean`) | `BernsteinInput` |

**External inputs**: `BernsteinInput` (proved by `bernsteinInput_holds` in `Literature/Bernstein.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `extremalValue_le_sincCompetitor`, `extremalValue_le_selfCompetitor`, `tail_le_of_threshold`, `two_le_tailThreshold`, `tailEstimate_of_threshold`, `tailBound_of_tailEstimate`, `localMassConst_pos`, `localMassConst_le_one`, `threshold`, `localMass`, `tailEstimate`, `tailBound`, `tailEstimateUniform`.

Definitions: `localMassConst`, `tailThreshold`, `tailConst`.

## `LocalMaximal` (group A)

Imports: `Interfaces`, `Competitors`. 6 theorems in the statement file, 6 statements, 2 inputs, 1 other definition. Guide: [modules/LocalMaximal.md](modules/LocalMaximal.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `PeetreStatement` | Lemma 2.2, (2.2) | proved | `peetre_of_bounded` (`LocalMaximal.lean`) (also `peetre`) | `PeetreBoundedStatement`, `PlancherelPolyaInput` |
| `PeetreBoundedStatement` | Lemma 2.2 | proved | `peetreBounded` (`Proofs/LocalMaximal.lean`) | `ReproducingInput` |
| `PeetreBootstrapStatement` | Lemma 2.2, tex lines 301–310 | proved | `peetreBootstrap` (`LocalMaximal.lean`) | — |
| `PeetreHolderStatement` | Lemma 2.2 | proved | `peetreHolder` (`Proofs/LocalMaximal.lean`) | — |
| `LocalBoundStatement` | (2.5) | proved | `localBound` (`Proofs/LocalMaximal.lean`) | `BernsteinInput`, `ReproducingInput` |
| `LocalHolderStatement` | (2.6) | proved | `localHolder_of` (`Proofs/LocalMaximal.lean`) | `LocalBound` |

**External inputs**: `ReproducingInput` (proved by `reproducingInput_holds` in `Literature/Reproducing.lean`), `PlancherelPolyaInput` (proved by `plancherelPolyaInput_holds` in `Literature/PlancherelPolya.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `peetre_of_bounded`, `IsExtremal.exists_bound`, `peetreIntegral_two_le`, `localBound_of`, `bootstrap_key`, `peetreBootstrap`.

Definitions: `peetreIntegral`.

## `BetaIntegral` (group A)

Imports: `Interfaces`. 2 theorems in the statement file, 8 statements, 0 inputs, 3 other definitions. Guide: [modules/BetaIntegral.md](modules/BetaIntegral.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `BetaIntegrableStatement` | — | proved | `betaIntegrable` (`Proofs/BetaIntegral.lean`) | — |
| `BetaComparisonStatement` | tex lines 366–369 | proved | `betaComparison` (`Proofs/BetaIntegral.lean`) | — |
| `BetaTwoFormulaStatement` | tex line 372 | proved | `betaTwoFormula` (`Proofs/BetaIntegral.lean`) | — |
| `BetaTwoDiffStatement` | — | proved | `betaTwoDiff` (`Proofs/BetaIntegral.lean`) | — |
| `RealBetaStrictAntiStatement` | — | proved | `realBetaStrictAnti` (`Proofs/BetaIntegral.lean`) | — |
| `RealBetaGammaStatement` | — | proved | `realBetaGamma` (`Proofs/BetaIntegral.lean`) | — |
| `BetaTwoSecStatement` | tex line 373 | proved | `betaTwoSec` (`Proofs/BetaIntegral.lean`) | — |
| `BetaNegStatement` | Lemma 2.3 | proved | `betaNeg` (`Proofs/BetaIntegral.lean`) (also `betaI_neg_of`) | — |

**Theorems in the statement file**: `lt_half_of_mul_lt_one`, `betaI_neg_of`.

Definitions: `betaIntegrand`, `betaI`, `realBeta`.

## `SimpleZeros` (group A)

Imports: `Interfaces`, `Competitors`, `BetaIntegral`. 12 theorems in the statement file, 8 statements, 2 inputs, 4 other definitions. Guide: [modules/SimpleZeros.md](modules/SimpleZeros.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `RealZerosStatement` | Lemma 2.3 (first part); [BCOS, Lemma 3.2] | proved | `realZeros` (`Proofs/SimpleZeros.lean`) | — |
| `ZeroOrderStatement` | Lemma 2.3 | proved | `zeroOrder` (`SimpleZeros.lean`) | — |
| `ZeroSplitMemStatement` | tex line 341 | proved | `zeroSplitMem` (`Proofs/SimpleZeros.lean`) | — |
| `ZeroSplitAdmissibleStatement` | tex line 341 | proved | `zeroSplitAdmissible_of_mem` (`SimpleZeros.lean`) | `ZeroSplitMemStatement` |
| `ZeroSplitDecreaseStatement` | Lemma 2.3, tex lines 344–374 | proved | `zeroSplitDecrease` (`Proofs/SimpleZeros.lean`) | `BetaNegStatement` |
| `SimpleZerosStatement` | Lemma 2.3 | proved | `simpleZeros` (`Proofs/SimpleZeros.lean`) (also `simpleZeros_of`) | `MultiplicityBoundInput` |
| `ZeroDensityStatement` | Lemma 2.3, (2.7) | proved | `zeroDensity` (`Proofs/SimpleZeros.lean`) (also `zeroDensity_of`) | `CartwrightLevinsonInput`, `MultiplicityBoundInput` |
| `ZeroEnumerationExistsStatement` | tex line 192, (2.7) | proved | `zeroEnumerationExists_of` (`Proofs/SimpleZeros.lean`) (also `MainAssemblyAux.zeroEnumerationExists`) | `ZeroDensityStatement` |

**External inputs**: `MultiplicityBoundInput` (proved by `multiplicityBoundInput_holds` in `Literature/MultiplicityBound.lean`), `CartwrightLevinsonInput` (proved by `cartwrightLevinsonInput_holds` in `Literature/CartwrightLevinson.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `ZeroEnumerationExistsStatement.reflect`, `ZeroEnumeration.tendsto_atTop`, `ZeroEnumeration.exists_mem_Ioo`, `dslope_dslope_of_ne`, `differentiable_zeroSplit`, `zeroSplit_eq`, `zeroSplit_zero`, `zeroSplitAdmissible_of_mem`, `zeroSplit_ofReal_add`, `simpleZeros_of`, `zeroDensity_of`, `zeroOrder`.

Predicates (`Prop`-valued, neither statement nor input): `HasZeroOfOrder`.

Definitions: `zeroSplit`, `zeroCountPos`, `zeroCountNeg`.

## `CauchyTransform` (group B)

Imports: `Interfaces`, `Competitors`. 12 theorems in the statement file, 7 statements, 1 input, 1 other definition. Guide: [modules/CauchyTransform.md](modules/CauchyTransform.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `CauchyDerivStatement` | (3.3) | proved | `hasDerivAt_cauchyG` (`Proofs/CauchyTransform.lean`) | — |
| `CauchyGrowthStatement` | Lemma 3.3, (3.10), Lemma 2.1 | proved | `cauchyGrowth` (`Proofs/CauchyTransform.lean`) | `TailBound` |
| `CauchyGrowthExplicitStatement` | Lemma 3.3 | proved | `cauchyGrowthExplicit` (`Proofs/CauchyTransform.lean`) | — |
| `CauchyNearZeroStatement` | Lemma 3.3 | proved | `cauchyNearZero` (`Proofs/CauchyTransform.lean`) | — |
| `SegmentContinuationStatement` | Lemmas 3.2–3.4 | proved | `segmentContinuation` (`Proofs/CauchyTransform.lean`) | — |
| `CauchyContinuationStatement` | Lemma 3.4 | proved | `cauchyContinuation` (`Proofs/CauchyTransform.lean`) | — |
| `OrthogonalityIntegrableStatement` | (1.2) | proved | `orthogonalityIntegrable` (`Proofs/CauchyTransform.lean`) | — |

**External inputs**: `OrthogonalityInput` (proved by `orthogonalityInput_holds` in `Literature/Orthogonality.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `continuous_comp_ofReal_of_mem_PW`, `continuous_norm_rpow_of_mem_PW`, `ofReal_sub_ne_zero`, `im_le_norm_ofReal_sub`, `norm_inv_ofReal_sub_le`, `continuous_inv_ofReal_sub`, `integrable_massCauchy_integrand`, `integrable_cauchyG_integrand`, `cauchyG_eq_mass_add`, `im_mul_cauchyG_integrand`, `im_cauchyG`, `im_cauchyG_pos`.

Definitions: `massCauchy`.

## `DifferentialEquation` (group B)

Imports: `CauchyTransform`, `SimpleZeros`. 5 theorems in the statement file, 6 statements, 1 input, 0 other definitions. Guide: [modules/DifferentialEquation.md](modules/DifferentialEquation.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `LinearZeroCountStatement` | (2.7), Lemma 2.3 | predicate | — | supplied by `LinearZeroCountOfDensityStatement` |
| `LinearZeroCountOfDensityStatement` | Lemma 2.3, (2.7) | proved | `linearZeroCountOfDensity` (`Proofs/DifferentialEquation.lean`) | — |
| `IntegrationByPartsStatement` | (3.4) | proved | `integrationByParts` (`Proofs/DifferentialEquation.lean`) | `HadamardPartialFractionInput`, `LinearZeroCountStatement`, `LocalBound`, `RealSimpleZeros` |
| `PartialFractionSummabilityStatement` | (3.5), (3.4) | proved | `partialFractionSummability` (`Proofs/DifferentialEquation.lean`) | `LinearZeroCountStatement`, `LocalBound` |
| `ZeroTermIdentityStatement` | (1.2), Lemma 3.1 | proved | `zeroTermIdentity` (`Proofs/DifferentialEquation.lean`) | `OrthogonalityInput` |
| `DifferentialEquationStatement` | Lemma 3.1, (1.4), (3.2) | proved | `differentialEquation` (`Proofs/DifferentialEquation.lean`) (also `DifferentialEquationAux.differentialEquation_of_statements`) | `HadamardPartialFractionInput`, `LinearZeroCountStatement`, `LocalBound`, `OrthogonalityInput`, `RealSimpleZeros` |

**External inputs**: `HadamardPartialFractionInput` (proved by `hadamardPartialFractionInput_holds` in `Literature/HadamardPartialFraction.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `deriv_div_eq_of_differentialEquation`, `one_div_mul_sub_eq`, `one_div_sub_add_one_div`, `orthogonality_shift_identity`, `div_sub_eq_one_add`.

## `LocalCauchy` (group B)

Imports: `CauchyTransform`. 3 theorems in the statement file, 11 statements, 0 inputs, 5 other definitions. Guide: [modules/LocalCauchy.md](modules/LocalCauchy.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `LocalConstLargePosStatement` | — | proved | `localConstLarge_pos` (`Proofs/LocalCauchy.lean`) | — |
| `LocalIntegralAStatement` | — | proved | `localIntegralA` (`Proofs/LocalCauchy.lean`) | — |
| `LocalJSmallStatement` | Lemma 3.2 | proved | `localJSmall` (`Proofs/LocalCauchy.lean`) | — |
| `LocalJOneStatement` | — | proved | `localJOne` (`Proofs/LocalCauchy.lean`) | — |
| `LocalJDivisionStatement` | — | proved | `localJDivision` (`Proofs/LocalCauchy.lean`) | — |
| `VerticalLimitStatement` | (3.9), (1.2) | proved | `verticalLimit` (`Proofs/LocalCauchy.lean`) | `OrthogonalityInput` |
| `LocalZeroLimitStatement` | — | proved | `localZeroLimit` (`Proofs/LocalCauchy.lean`) | `OrthogonalityInput`, `RealSimpleZeros` |
| `LocalExpansionSmallStatement` | (3.6) | proved | `localExpansionSmall` (`Proofs/LocalCauchy.lean`) | `OrthogonalityInput`, `RealSimpleZeros` |
| `LocalExpansionOneStatement` | (3.7) | proved | `localExpansionOne` (`Proofs/LocalCauchy.lean`) | `OrthogonalityInput`, `RealSimpleZeros` |
| `LocalExpansionLargeStatement` | (3.8) | proved | `localExpansionLarge` (`Proofs/LocalCauchy.lean`) | `OrthogonalityInput`, `RealSimpleZeros` |
| `CauchyBoundaryContinuityStatement` | — | proved | `cauchyBoundaryContinuity` (`Proofs/LocalCauchy.lean`) (also `cauchyBoundaryContinuity_of`) | `OrthogonalityInput`, `RealSimpleZeros` |

**Theorems in the statement file**: `localConstantA_pos`, `localConstSmall_pos`, `localConstOne_pos`.

Definitions: `localConstantA`, `localConstSmall`, `localConstOne`, `localConstLarge`, `localJ`.

## `Univalence` (group B)

Imports: `Interfaces`. 5 theorems in the statement file, 0 statements, 0 inputs, 0 other definitions. Guide: [modules/Univalence.md](modules/Univalence.md).

**Theorems in the statement file**: `injOn_of_re_mul_deriv_pos`, `injOn_of_im_deriv_neg`, `im_ofReal_div_neg`, `IsNormalizedPrimitive.injOn`, `IsPeriodicPrimitive.injOn`.

## `PowerIdentity` (group B)

Imports: `CauchyTransform`, `DifferentialEquation`, `LocalCauchy`, `Univalence`. 2 theorems in the statement file, 15 statements, 0 inputs, 4 other definitions. Guide: [modules/PowerIdentity.md](modules/PowerIdentity.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `UpperHalfPlanePrimitiveStatement` | — | proved | `upperHalfPlanePrimitive` (`Proofs/PowerIdentity.lean`) | — |
| `NormalizedPrimitiveExistsStatement` | (3.13) | proved | `normalizedPrimitiveExists` (`Proofs/PowerIdentity.lean`) | `CauchyDerivStatement`, `CauchyNearZeroStatement` |
| `NormalizedPrimitiveBigOStatement` | (3.13) | proved | `IsNormalizedPrimitive.bigO` (`Proofs/PowerIdentity.lean`) | `CauchyNearZeroStatement` |
| `LogBranchExistsStatement` | — | proved | `logBranchExists` (`Proofs/PowerIdentity.lean`) | `RealSimpleZeros` |
| `LogFormulaStatement` | (3.14), (4.3) | proved | `logFormula` (`Proofs/PowerIdentity.lean`) | `CauchyNearZeroStatement`, `DifferentialEquationStatement`, `IsLogBranch` |
| `PrimitiveContinuationStatement` | Lemma 3.4 | proved | `primitiveContinuation` (`Proofs/PowerIdentity.lean`) (also `PowerIdentityAux.primitiveContinuation_aux`) | `CauchyContinuationStatement` |
| `BoundaryRelationStatement` | Lemma 3.4, (3.15) | proved | `boundaryRelation` (`Proofs/PowerIdentity.lean`) | `CauchyContinuationStatement`, `IsLogBranch`, `LogFormulaStatement` |
| `AroundZeroStatement` | (3.16) | proved | `aroundZero` (`Proofs/PowerIdentity.lean`) | `CauchyContinuationStatement`, `CauchyNearZeroStatement` |
| `PositiveIntervalStatement` | (3.17)–(3.18), Lemma 3.5 | proved | `positiveInterval` (`Proofs/PowerIdentity.lean`) | `CauchyContinuationStatement`, `IsLogBranch`, `LogFormulaStatement`, `RealSimpleZeros` |
| `NegativeIntervalStatement` | — | proved | `negativeInterval` (`Proofs/PowerIdentity.lean`) | `CauchyContinuationStatement`, `IsLogBranch`, `LogFormulaStatement`, `RealSimpleZeros` |
| `ZeroArgLimitStatement` | Lemma 3.5 | proved | `zeroArgLimit` (`Proofs/PowerIdentity.lean`) | `CauchyContinuationStatement`, `LocalExpansionLargeStatement`, `LocalExpansionOneStatement`, `LocalExpansionSmallStatement`, `RealSimpleZeros` |
| `ZeroImWLimitStatement` | Lemma 3.5 | proved | `zeroImWLimit` (`Proofs/PowerIdentity.lean`) | `NegativeIntervalStatement`, `PositiveIntervalStatement`, `ZeroArgLimitStatement` |
| `ZeroLimitExistsStatement` | (3.6) | proved | `zeroLimitExists` (`Proofs/PowerIdentity.lean`) | `LocalExpansionSmallStatement`, `RealSimpleZeros` |
| `ZeroCornerLimitStatement` | — | proved | `zeroCornerLimit` (`Proofs/PowerIdentity.lean`) | `BoundaryRelationStatement`, `ZeroArgLimitStatement`, `ZeroImWLimitStatement`, `ZeroLimitExistsStatement` |
| `BoundaryCurveStatement` | (3.17)–(3.18) | proved | `boundaryCurve` (`Proofs/PowerIdentity.lean`) | `AroundZeroStatement`, `BoundaryRelationStatement`, `NegativeIntervalStatement`, `PositiveIntervalStatement`, `ZeroArgLimitStatement` |

**Theorems in the statement file**: `IsNormalizedPrimitive.eqOn`, `powerIdentity_of_logFormula`.

Definitions: `vPlus`, `vMinus`, `arcStart`, `boundaryArc`.

## `ImageDomain` (group C)

Imports: `Interfaces`. 57 theorems in the statement file, 1 statement, 0 inputs, 4 other definitions. Guide: [modules/ImageDomain.md](modules/ImageDomain.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `FrontierImageDomainStatement` | (3.17)–(3.18), Lemma 3.5 | proved | `frontierImageDomain` (`Proofs/ImageDomain.lean`) | — |

**Theorems in the statement file**: `reflectHalf_re`, `reflectHalf_im`, `reflectHalf_reflectHalf`, `continuous_reflectHalf`, `sin_pos_of_mem_strip`, `mem_pocketPlus_iff_exp`, `pocketPlus_eq_closed`, `isClosed_pocketPlus`, `re_nonpos_of_mem_pocketPlus`, `mem_pocketPlus_of_add`, `mem_pocketPlus_succ_iff`, `mem_pocketPlus_reflect_center`, `mem_pocketMinus_iff`, `pocketMinus_eq_preimage`, `isClosed_pocketMinus`, `re_nonpos_of_mem_pocketMinus`, `pocketMinus_eq_pocketPlus`, `mem_imageDomain`, `mem_periodicDomain`, `imageDomain_reflect`, `mem_imageDomain_of_re_pos`, `mem_periodicDomain_of_re_pos`, `add_ofReal_mem_imageDomain`, `add_ofReal_mem_periodicDomain`, `sub_period_mem_periodicDomain`, `strip_subset_imageDomain`, `tip_mem_pocketMinus_zero`, `eq_pi_div_two_of_sin_eq_one`, `periodicDomain_subset_imageDomain_iff`, `imageDomain_two`, `locallyFinite_pocketPlus`, `isClosed_iUnion_pocketPlus`, `isOpen_periodicDomain`, `isOpen_imageDomain`, `imageDomain_ne_univ`, `isSimplyConnected_of_add_ofReal_mem`, `isSimplyConnected_imageDomain`, `isSimplyConnected_periodicDomain`, `isPathConnected_imageDomain`, `arcPoint_re`, `arcPoint_im`, `arcPoint_mem_pocketPlus`, `arcPoint_pi_div_two`, `tip_mem_pocketPlus`, `periodicDomain_ne_univ`, `arcRange_subset`, `sin_le_sin_of_abs_le`, `arcPoint_add_mem_periodicDomain`, `arcPoint_mem_frontier_periodicDomain`, `arcPoint_add_mem_imageDomain`, `arcPoint_mem_frontier`, `reflectHalf_arcPoint_mem_frontier`, `arcPoint_corner`, `corner_mem_pocketPlus`, `pocketPlus_inter_succ_nonempty`, `corner_mem_frontier`, `pocketPlus_disjoint`.

Definitions: `reflectHalf`, `arcPoint`, `arcRange`, `periodicArcRange`.

## `BoundarySurjectivity` (group C)

Imports: `Interfaces`. 2 theorems in the statement file, 1 statement, 3 inputs, 1 other definition. Guide: [modules/BoundarySurjectivity.md](modules/BoundarySurjectivity.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `BoundarySurjectivityStatement` | Lemma 3.7 | proved | `boundarySurjectivity` (`Proofs/BoundarySurjectivity.lean`) | `AreaInequalityInput`, `RiemannMappingInput`, `UnimodularParsevalInput` |

**External inputs**: `RiemannMappingInput` (proved by `riemannMappingInput_holds` in `Literature/RiemannMapping.lean`), `UnimodularParsevalInput` (proved by `unimodularParsevalInput_holds` in `Literature/UnimodularParseval.lean`), `AreaInequalityInput` (proved by `areaInequalityInput_holds` in `Literature/AreaInequality.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `coeff_eq_zero_of_hasSum`, `eq_mul_of_hasSum`.

Definitions: `taylorCoeff`.

## `ConformalImage` (group C)

Imports: `ImageDomain`, `BoundarySurjectivity`, `PowerIdentity`. 7 theorems in the statement file, 4 statements, 0 inputs, 0 other definitions. Guide: [modules/ConformalImage.md](modules/ConformalImage.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `BoundaryLimitStatement` | Lemma 3.7 | proved | `boundaryLimit_of_boundaryArc` (`Proofs/ConformalImage.lean`) | `BoundaryArcStatement` |
| `FrontierClusterStatement` | — | proved | `frontierCluster_of_boundaryArc` (`Proofs/ConformalImage.lean`) | `BoundaryArcStatement`, `FrontierImageDomainStatement` |
| `BoundaryArcStatement` | (3.16)–(3.18), Lemma 3.5, tex line 550, Theorem 3.6 | proved | `boundaryArc_of_boundaryCurve` (`Proofs/ConformalImage.lean`) (also `MainAssemblyAux.boundaryArc_of_inputs`) | `BoundaryCurveStatement`, `BoundaryRelationStatement` |
| `ShiftedMapBoundaryCorrespondenceStatement` | — | proved | `shiftedMapBoundaryCorrespondence` (`Proofs/ShiftedBoundary.lean`) | — |

**Theorems in the statement file**: `boundaryArc_eq`, `arcPoint_corner_eq`, `ZeroCornerLimitStatement.tendsto_shiftedMap`, `IsNormalizedPrimitive.tendsto_im_I_mul`, `notMem_image_of_mapClusterPt`, `mapsTo_imageDomain`, `conformalImage_of_boundary`.

## `Uniqueness` (group C)

Imports: `ConformalImage`, `Competitors`. 20 theorems in the statement file, 5 statements, 4 inputs, 1 other definition. Guide: [modules/Uniqueness.md](modules/Uniqueness.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `BoundaryExtensionStatement` | Lemma 3.4, Lemma 3.2, (3.6) | proved | `boundaryExtension_of_boundaryArc` (`Uniqueness.lean`) | `BoundaryArcStatement`, `ZeroLimitExistsStatement` |
| `ConformalDataStatement` | §3, (3.13), (3.14), Theorem 3.6 | proved | `conformalData_of_boundaryArc` (`Proofs/Uniqueness.lean`) (also `Theorem11Aux.conformalData`, `conformalData_of_boundaryCurve`) | `BoundaryArcStatement`, `BoundarySurjectivityStatement`, `PowerIdentity`, `ZeroLimitExistsStatement` |
| `PairedProductStatement` | (4.1) | proved | `pairedProduct_of_hadamard` (`Uniqueness.lean`) | `HadamardEvenInput`, `RealSimpleZeros` |
| `CauchyGExpansionStatement` | (4.2), Lemma 3.3 | proved | `cauchyGExpansion` (`Proofs/Uniqueness.lean`) | `CauchyContinuationStatement`, `CauchyNearZeroStatement` |
| `FirstQuadrantStatement` | (4.4), Theorem 3.6, (4.2) | proved | `firstQuadrant_of_conformalImage` (`Uniqueness.lean`) | `ConformalImage` |

**External inputs**: `ConformalEquivalenceInput` (proved by `conformalEquivalenceInput_holds` in `Literature/ConformalEquivalence.lean`), `ExtremalExistenceInput` (proved by `extremalExistenceInput_holds` in `Literature/ExtremalExistence.lean`), `UniquenessOneLeInput` (proved by `uniquenessOneLeInput_holds` in `Literature/UniquenessOneLe.lean`), `HadamardEvenInput` (proved by `hadamardEvenInput_holds` in `Literature/HadamardEven.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `mobius_im`, `mobius_denom_ne_zero`, `mobius_mem`, `mobius_mobius_inv`, `mobius_inv_near`, `boundaryExtension_of_boundaryArc`, `exists_eventually_le_im`, `exists_norm_gt_im_lt`, `tendsto_re_shiftedMap_I_mul`, `eqOn_of_conformalImage`, `eq_of_eqOn_normalizedPrimitive`, `uniqueExtremal_of_inputs`, `cauchyG_neg_conj`, `conj_log_neg_conj`, `normalizedPrimitive_neg_conj`, `shiftedMap_neg_conj`, `im_shiftedMap_I_mul`, `imagAxisPhase_of_even`, `pairedProduct_of_hadamard`, `firstQuadrant_of_conformalImage`.

Definitions: `mobius`.

## `PeriodicMap` (group D)

Imports: `Interfaces`, `BoundarySurjectivity`, `ImageDomain`. 5 theorems in the statement file, 22 statements, 0 inputs, 3 other definitions. Guide: [modules/PeriodicMap.md](modules/PeriodicMap.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `PeriodizationStatement` | Lemma 6.1 | proved | `periodization` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicHDifferentiableStatement` | — | proved | `periodicHDifferentiable` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicHImPosStatement` | — | proved | `periodicHImPos` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicHPeriodicStatement` | — | proved | `periodicHPeriodic` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicHReflectStatement` | — | proved | `periodicHReflect` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicODEStatement` | Lemma 6.1, (6.1) | proved | `periodicODE` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicHAsymptoticStatement` | — | proved | `periodicHAsymptotic` (`Proofs/PeriodicMap.lean`) | — |
| `LogSinPiStatement` | — | proved | `logSinPi_spec` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonExistsStatement` | (6.1) | proved | `upsilonExists` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonEqOnStatement` | (6.2) | proved | `upsilonEqOn` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicPowerIdentityStatement` | (6.3) | proved | `periodicPowerIdentity` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonInjOnStatement` | Lemma 6.2 | proved | `upsilonInjOn` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonQuasiPeriodicStatement` | — | proved | `upsilonQuasiPeriodic` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonImHalfLineStatement` | §8 | proved | `upsilonImHalfLine` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonImAxisStatement` | (8.1) | proved | `upsilonImAxis` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonMonotoneStatement` | — | proved | `upsilonMonotone` (`Proofs/PeriodicMap.lean`) | — |
| `UpsilonAsymptoticStatement` | — | proved | `upsilonAsymptotic` (`Proofs/PeriodicMap.lean`) | — |
| `PeriodicBoundaryArcStatement` | Lemma 6.2, (6.4), tex lines 974–976 | proved | `periodicBoundaryArc` (`Proofs/PeriodicBoundary.lean`) | — |
| `PeriodicBoundaryFrontierStatement` | — | proved | `periodicBoundaryFrontier` (`Proofs/PeriodicBoundary.lean`) (also `PeriodicMapAux.periodicBoundaryFrontier_of_arc`) | — |
| `PeriodicMapsToStatement` | — | proved | `periodicMapsTo` (`Proofs/PeriodicBoundary.lean`) | — |
| `PeriodicImageStatement` | Theorem 3.6, tex line 977, Lemma 3.7 | proved | `periodicImage` (`Proofs/PeriodicBoundary.lean`) (also `periodicImageStatement_of`, `PeriodicBoundaryAux.periodicImage_of_inputs`, `PeriodicMapAux.periodicImageStatement_of_arc`) | `BoundarySurjectivityStatement` |
| `PeriodicBoundaryCorrespondenceStatement` | — | proved | `periodicBoundaryCorrespondence` (`Proofs/PeriodicBoundary.lean`) | — |

**Theorems in the statement file**: `ellP_pos`, `logSinPi_add_one`, `IsPeriodicPrimitive.eqOn`, `periodicImage_of_boundary`, `periodicImageStatement_of`.

Definitions: `logSinPi`, `periodicUpsilon`, `upsilonConst`.

## `CorrectionLimit` (group D)

Imports: `Interfaces`, `DifferentialEquation`. 0 theorems in the statement file, 4 statements, 0 inputs, 0 other definitions. Guide: [modules/CorrectionLimit.md](modules/CorrectionLimit.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `UpperGrowthStatement` | proofs of Lemma 5.2 (tex line 805) and Lemma 5.1 (tex line 759) | proved | `upperGrowth` (`Proofs/CorrectionLimit.lean`) | — |
| `ImaginaryAxisLogStatement` | Lemma 5.2, §5.2, §2 | proved | `imaginaryAxisLog` (`Proofs/CorrectionLimit.lean`) | `HerglotzRepresentationInput` |
| `CorrectionLimitComplexStatement` | Lemma 5.2 | proved | `correctionLimitComplex` (`Proofs/CorrectionLimit.lean`) | `HerglotzRepresentationInput` |
| `CorrectionLimitStatement` | Lemma 5.2 | proved | `correctionLimit` (`Proofs/CorrectionLimit.lean`) | `HerglotzRepresentationInput` |

## `PhaseMap` (group D)

Imports: `PeriodicMap`, `ImageDomain`. 5 theorems in the statement file, 18 statements, 0 inputs, 9 other definitions. Guide: [modules/PhaseMap.md](modules/PhaseMap.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `PhaseMapHolomorphicStatement` | §7.1 | proved | `phaseMapHolomorphic` (`Proofs/PhaseMap.lean`) (also `phaseMapHolomorphic_of`) | — |
| `PhaseDomainThreeHalvesStatement` | Lemma 6.3, (4.4), Theorem 3.6 | proved | `phaseDomainThreeHalves` (`Proofs/PhaseMap.lean`) | — |
| `TipPreimageStatement` | Lemma 3.5 | proved | `tipPreimage_of_boundaryArc` (`Proofs/PhaseMap.lean`) (also `MainAssemblyAux.tipPreimage_of_inputs`) | `BoundaryArcStatement`, `ConformalImage` |
| `PhaseDomainQuadrantStatement` | Lemma 6.3 | proved | `phaseDomainQuadrant` (`Proofs/PhaseQuadrant.lean`) | — |
| `PhaseDistortionStatement` | Lemma 6.4, Lemma 5.2, (4.4) | proved | `phaseDistortion` (`Proofs/PhaseMap.lean`) (also `phaseDistortion_of`) | — |
| `PhaseRealBoundaryStatement` | tex line 993 | proved | `phaseRealBoundary_of_inputs` (`Proofs/PhaseRealBoundary.lean`) (also `phaseRealBoundary_of_sectionThree`) | `AreaInequalityInput`, `BernsteinInput`, `CartwrightLevinsonInput`, `HadamardPartialFractionInput`, `HerglotzRepresentationInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `ReproducingInput`, `RiemannMappingInput`, `UnimodularParsevalInput` |
| `PhaseSplittingStatement` | (6.5)–(6.6), Lemma 6.3 | proved | `phaseSplitting_of_zeroEnumeration` (`Proofs/PhaseSplitting.lean`) (also `MainAssemblyAux.phaseSplitting_of_inputs`) | `PhaseDomainQuadrantStatement`, `PhaseRealBoundaryStatement`, `SchwarzReflectionInput`, `ZeroEnumerationExistsStatement` |
| `PhaseQuadrantAsymptoticStatement` | §8, §6, Lemma 6.3, Lemma 6.4 | proved | `phaseQuadrantAsymptotic_of` (`Proofs/PhaseQuadrantAsymptotic.lean`) (also `phaseQuadrantAsymptotic_of_inputs`) | `PhaseRealBoundaryStatement`, `SchwarzReflectionInput`, `TipPreimageStatement`, `ZeroEnumerationExistsStatement` |
| `LaplaceCosineStatement` | — | proved | `laplaceCosineStatement` (`PhaseMap.lean`) | — |
| `BorelLaplaceStatement` | — | proved | `borelLaplace` (`Proofs/PhaseMap.lean`) | — |
| `OddLaurentStatement` | (6.6) | proved | `oddLaurent` (`Proofs/PhaseMap.lean`) | — |
| `OddBorelStatement` | — | proved | `oddBorelStatement` (`Proofs/PhaseMap.lean`) | — |
| `CosineTransformStatement` | — | proved | `cosineTransform` (`Proofs/PhaseMap.lean`) | — |
| `LaplaceFromSplittingStatement` | (6.5)–(6.6), (6.7), Lemma 6.5 | proved | `laplaceFromSplitting` (`Proofs/PhaseMap.lean`) | — |
| `LaplaceRepresentationStatement` | Lemma 6.5, (6.7) | proved | `laplaceRepresentation_of_splitting` (`Proofs/PhaseMap.lean`) (also `laplaceRepresentation_of_zeroEnumeration`) | `PhaseSplittingStatement`, `TipPreimageStatement` |
| `PhaseContinuationStatement` | §7, Lemma 6.3, Lemma 6.5 | proved | `phaseContinuation_of_splitting` (`Proofs/PhaseMap.lean`) (also `phaseContinuation`) | `PhaseDomainQuadrantStatement`, `PhaseRealBoundaryStatement`, `PhaseSplittingStatement`, `TipPreimageStatement` |
| `PhaseAxisResonantStatement` | (6.5) | proved | `phaseAxisResonant` (`Proofs/PhaseMap.lean`) (also `phaseAxisResonant_of`) | — |
| `LaplaceRepresentationResonantStatement` | Lemma 6.5 | proved | `laplaceRepresentationResonant_of_splitting` (`Proofs/PhaseMap.lean`) (also `laplaceRepresentationResonant_of_zeroEnumeration`) | `PhaseAxisResonantStatement`, `PhaseDomainQuadrantStatement`, `PhaseSplittingStatement`, `TipPreimageStatement` |

**Theorems in the statement file**: `isPhaseMap_phaseMap`, `isOpen_phaseDomain`, `laplaceCosineStatement`, `LaplaceRepresentation.phaseRealOnRay`, `LaplaceEntire.laplaceRepresentation`.

Predicates (`Prop`-valued, neither statement nor input): `PhaseSplitting`, `PhaseRealOnRay`, `PhaseInterpolation`, `LaplaceEntire`.

Definitions: `phaseDomain`, `phaseMap`, `phaseCorrectionK`, `phaseCosineTransform`, `oddBorel`.

## `Amplitudes` (group E)

Imports: `Interfaces`. 23 theorems in the statement file, 6 statements, 0 inputs, 13 other definitions. Guide: [modules/Amplitudes.md](modules/Amplitudes.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `AmplitudeIdentityStatement` | (7.2) | proved | `amplitudeIdentity` (`Proofs/Amplitudes.lean`) (also `AmplitudesIdentity.amplitudeIdentity'`) | `IsLogBranch`, `IsPhaseMap`, `LogFormulaStatement`, `LogSinPiStatement`, `UpsilonEqOnStatement` |
| `AmplitudeRepresentationStatement` | (7.4) | proved | `amplitudeRepresentation` (`Proofs/Amplitudes.lean`) (also `AmplitudesLaplace.amplitudeRepresentation'`, `MainAssemblyAux.amplitudeRepresentation_of_phaseMap`) | `AmplitudeIdentityStatement` |
| `RealAmplitudeStatement` | (7.2) | proved | `realAmplitude` (`Proofs/Amplitudes.lean`) (also `AmplitudesLaplace.realAmplitude'`) | `AmplitudeRepresentationStatement` |
| `AmplitudeLaplaceStatement` | Lemma 7.1, (7.5) | proved | `amplitudeLaplace` (`Proofs/Amplitudes.lean`) (also `AmplitudesConvolution.amplitudeLaplace_of`) | — |
| `AmpTRegularStatement` | Lemma 7.1 | proved | `ampTRegular` (`Proofs/Amplitudes.lean`) (also `AmplitudesRegular.ampTRegular'`) | — |
| `AmpTEntireStatement` | §7.3 | proved | `ampTEntire` (`Proofs/Amplitudes.lean`) (also `AmplitudesRegular.ampTEntire'`) | — |

**Theorems in the statement file**: `laplaceRepresentation_of_isLaplaceKernel`, `LaplaceRepresentation.exists_isLaplaceKernel`, `envelopeBound_of_realAmplitude`, `segConv_neg`, `convPow_neg_of_even`, `kernelOne_neg`, `convPow_kernelOne_neg`, `expSeries_neg`, `binomSeries_neg`, `ampKernel_neg`, `ampT_neg`, `ampT_zero`, `conj_intervalIntegral_zero_one`, `segConv_conj`, `convPow_conj`, `kernelOne_conj`, `expSeries_conj`, `binomSeries_conj`, `ampKernel_conj`, `ampT_conj`, `ampT_imaginaryAxis_im`, `norm_convPow_le`, `norm_convPow_le_of_linear`.

Predicates (`Prop`-valued, neither statement nor input): `IsLaplaceKernel`, `IsSegmentStar`.

Definitions: `alphaP`, `horizontalStrip`, `laplacePhase`, `segConv`, `convPow`, `expSeries`, `kernelOne`, `binomSeries`, `ampKernel`, `ampT`, `amplitude`.

## `FourierContinuation` (group E)

Imports: `Amplitudes`. 2 theorems in the statement file, 5 statements, 0 inputs, 4 other definitions. Guide: [modules/FourierContinuation.md](modules/FourierContinuation.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `ExactCosineStatement` | Lemma 7.2, (7.12) | proved | `exactCosine` (`Proofs/FourierContinuation.lean`) (also `FourierContour.exactCosine_of`) | `AmplitudeRepresentationStatement` |
| `FourierFormulaStatement` | (7.13) | proved | `fourierFormula_of_exactCosine` (`FourierContinuation.lean`) | `ExactCosineStatement` |
| `RemainderVanishesStatement` | §7.3 | proved | `remainderVanishes` (`Proofs/FourierContinuation.lean`) (also `FourierContour.remainderVanishes_of`) | `AmplitudeRepresentationStatement` |
| `ReflectionStatement` | (7.14) | proved | `reflection` (`Proofs/FourierContinuation.lean`) (also `FourierReflection.reflection_of`) | `RemainderVanishesStatement` |
| `AnalyticityStatement` | Theorem 1.3 | proved | `analyticity` (`Proofs/FourierContinuation.lean`) (also `FourierReflection.analyticity_of`, `MainAssemblyAux.analyticity_of_inputs`) | `AmplitudeRepresentationStatement` |

**Theorems in the statement file**: `fourierDensity_neg`, `fourierFormula_of_exactCosine`.

Predicates (`Prop`-valued, neither statement nor input): `CosineRepresentation`.

Definitions: `cosineIntegral`, `remainderKernel`, `fourierDensity`.

## `Positivity` (group E)

Imports: `Amplitudes`, `FourierContinuation`, `PeriodicMap`, `PhaseMap`. 6 theorems in the statement file, 5 statements, 0 inputs, 4 other definitions. Guide: [modules/Positivity.md](modules/Positivity.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `ContourKernelStatement` | §8, §4.4 | proved | `contourKernel_of_inputs` (`Proofs/ContourKernel.lean`) (also `contourKernel`) | `AreaInequalityInput`, `BernsteinInput`, `CartwrightLevinsonInput`, `HadamardPartialFractionInput`, `HerglotzRepresentationInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `ReproducingInput`, `RiemannMappingInput`, `SchwarzReflectionInput`, `UnimodularParsevalInput` |
| `PhaseStripStatement` | (8.2) | proved | `phaseStrip` (`Positivity.lean`) | `ImagAxisPhaseStatement`, `IsPhaseMap`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement` |
| `ContourIdentityStatement` | §8 | proved | `contourIdentity` (`Proofs/Positivity.lean`) | `IsContourKernel` |
| `PositiveIntegralStatement` | (1.7) | proved | `positiveIntegral` (`Proofs/Positivity.lean`) (also `positiveIntegral_of_inputs`) | `AmplitudeIdentityStatement`, `AnalyticityStatement`, `ImagAxisPhaseStatement`, `IsContourKernel`, `IsPhaseMap`, `RealSimpleZeros`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement` |
| `AbsolutelyMonotoneStatement` | (1.7) | proved | `absolutelyMonotone` (`Proofs/Positivity.lean`) | — |

**Theorems in the statement file**: `re_exp_mul_I_div_sin`, `re_exp_mul_I_div_sin_pos`, `re_mem_Ioo_of_im_strictAnti`, `phaseStrip`, `imaginaryAxis_real_pos`, `re_jFun_pos`.

Predicates (`Prop`-valued, neither statement nor input): `IsContourKernel`.

Definitions: `closedQuadrant`, `jFun`, `coshTransform`.

## `ZeroExpansion` (group F)

Imports: `Interfaces`, `PhaseMap`. 6 theorems in the statement file, 8 statements, 0 inputs, 6 other definitions. Guide: [modules/ZeroExpansion.md](modules/ZeroExpansion.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `ZeroExpansionStatement` | Theorem 1.4, (1.8) | proved | `Theorem14NonIntegerAux.zeroExpansion_of_inputs_nonInteger` (`Proofs/Theorem14NonInteger.lean`) (also `MainAssemblyAux.zeroExpansion_of_inputs`, `zeroExpansion_of_data`, `zeroExpansion`) | `AreaInequalityInput`, `BernsteinInput`, `CartwrightLevinsonInput`, `HadamardPartialFractionInput`, `HerglotzRepresentationInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `ReproducingInput`, `RiemannMappingInput`, `SchwarzReflectionInput`, `UnimodularParsevalInput`, `UniqueExtremal` |
| `IntegerCaseHerglotzStatement` | Theorem 1.4, Lemma 6.5 | proved | `integerCaseHerglotz` (`Proofs/IntegerCaseHerglotz.lean`) | `AreaInequalityInput`, `BernsteinInput`, `CartwrightLevinsonInput`, `HadamardPartialFractionInput`, `HerglotzRepresentationInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `ReproducingInput`, `RiemannMappingInput`, `UnimodularParsevalInput` |
| `EndpointIntegrabilityStatement` | — | proved | `Theorem14NonIntegerAux.endpointIntegrability_of_nonInteger` (`Proofs/Theorem14NonInteger.lean`) (also `endpointIntegrability`) | — |
| `HerglotzExpansionStatement` | (1.8) | proved | `herglotzExpansion` (`Proofs/ZeroExpansion.lean`) | — |
| `HerglotzRadiusStatement` | — | proved | `herglotzRadius` (`Proofs/ZeroExpansion.lean`) | — |
| `LaplaceExpansionStatement` | (1.8) | proved | `laplaceExpansion` (`Proofs/ZeroExpansion.lean`) | — |
| `LaplaceRadiusStatement` | — | proved | `laplaceRadius` (`Proofs/ZeroExpansion.lean`) | — |
| `PhaseNotAnalyticStatement` | (4.4), §6.2, Lemma 6.3 | proved | `phaseNotAnalytic` (`Proofs/ZeroExpansion.lean`) | — |

**Theorems in the statement file**: `ZeroExpansion.eventually_referenceZero_pos`, `ZeroExpansion.inv_isBigO_inv_referenceZero`, `ZeroExpansion.inv_pow_add_two_isLittleO`, `ZeroExpansion.hasZeroExpansion_unique`, `ZeroExpansion.herglotzCoeff_pos`, `ZeroExpansion.exists_int_of_periodicDomain_symm`.

Predicates (`Prop`-valued, neither statement nor input): `HasZeroExpansion`, `HerglotzZeroData`, `NotAnalyticAtInfinity`.

Definitions: `oddExpansionPartial`, `herglotzHalfWidth`, `herglotzCoeff`.

## `MassDerivative` (group F)

Imports: `Interfaces`, `TailEstimate`, `CorrectionLimit`. 8 theorems in the statement file, 6 statements, 1 input, 2 other definitions. Guide: [modules/MassDerivative.md](modules/MassDerivative.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `MassDerivativeStatement` | Lemma 5.1, (5.1), Theorem 1.1 | proved | `massDerivative` (`Proofs/MassDerivative.lean`) (also `massDerivative_of_bernstein`) | `MontelInput`, `TailEstimateUniformStatement`, `UniqueExtremal`, `UpperGrowthStatement` |
| `ExtremalContinuityStatement` | Lemma 5.1 | predicate | — | supplied by `ExtremalContinuityOfInputsStatement` |
| `LebesgueRangeStatement` | Lemma 5.1, Lemma 2.1 | predicate | — | supplied by `LebesgueRangeOfTailStatement` |
| `ExtremalContinuityOfInputsStatement` | Lemma 5.1, Lemma 2.1 | proved | `extremalContinuityOfInputs` (`Proofs/MassDerivative.lean`) | — |
| `LebesgueRangeOfTailStatement` | Lemma 2.1 | proved | `lebesgueRangeOfTail` (`Proofs/MassDerivative.lean`) | — |
| `ExponentRegularityStatement` | — | proved | `exponentRegularity` (`Proofs/MassDerivative.lean`) | — |

**External inputs**: `MontelInput` (proved by `montelInput_holds` in `Literature/Montel.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `MassDerivative.rpow_mul_log_le_rpow_sub_rpow`, `MassDerivative.rpow_sub_rpow_le_rpow_mul_log`, `MassDerivative.integrable_rpow_of_le`, `MassDerivative.rpow_sub_rpow_eq_integral`, `MassDerivative.sandwich`, `MassDerivative.hasDerivAt_extremalValue_of_tendsto`, `MassDerivative.contDiffOn_one_of_hasDerivAt`, `MassDerivative.massDerivative_of_exponentRegularity`.

Predicates (`Prop`-valued, neither statement nor input): `ExponentRegularity`.

Definitions: `logMoment`.

## `Monotonicity` (group F)

Imports: `MassDerivative`, `ConformalImage`. 6 theorems in the statement file, 8 statements, 4 inputs, 14 other definitions. Guide: [modules/Monotonicity.md](modules/Monotonicity.md).

**Statements**

| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / open statements reached / plan |
| --- | --- | --- | --- | --- |
| `MonotonicityStatement` | Theorem 1.2, (1.6) | proved | `Monotonicity.monotonicity_of_massDerivative` (`Monotonicity.lean`) (also `monotonicity_of_chain`) | `EntropyPositivityStatement`, `MassDerivativeStatement` |
| `EntropyPositivityStatement` | (1.6), (5.6) | proved | `entropyPositivity_of_chain` (`Proofs/Monotonicity.lean`) | `BoundaryArgumentData`, `CorrectionLimit`, `KeyInequality`, `LogAxisGrowth`, `RegularizedIdentity`, `TailBound` |
| `RegularizedIdentityStatement` | (5.5), (5.4) | proved | `regularizedIdentity` (`Proofs/RegularizedIdentity.lean`) | — |
| `CorrectionInHardyStatement` | §5.2, tex lines 774–775 | proved | `correctionInHardy` (`Proofs/CorrectionInHardy.lean`) | `AreaInequalityInput`, `BernsteinInput`, `CartwrightLevinsonInput`, `HadamardPartialFractionInput`, `HerglotzRepresentationInput`, `MultiplicityBoundInput`, `OrthogonalityInput`, `ReproducingInput`, `RiemannMappingInput`, `SchwarzReflectionInput`, `UnimodularParsevalInput` |
| `ArgBoundaryValuesStatement` | — | proved | `argBoundaryValues` (`Proofs/Monotonicity.lean`) | — |
| `KeyInequalityStatement` | Lemma 5.3, §5.3, (5.8), (5.7) | proved | `keyInequality` (`Proofs/KeyInequality.lean`) | — |
| `IntervalPositivityStatement` | §5.3 | proved | `intervalPositivity` (`Proofs/Monotonicity.lean`) | — |
| `BridgePositivityStatement` | (5.6) | proved | `bridgePositivity` (`Proofs/Monotonicity.lean`) | — |

**External inputs**: `HardyPoissonInput` (proved by `hardyPoissonInput_holds` in `Literature/HardyPoisson.lean`), `BoundedImaginaryPartInput` (proved by `boundedImaginaryPartInput_holds` in `Literature/BoundedImaginaryPart.lean`), `HopfLemmaInput` (proved by `hopfLemmaInput_holds` in `Literature/HopfLemma.lean`), `ExtendedMinimumPrincipleInput` (proved by `extendedMinimumPrincipleInput_holds` in `Literature/ExtendedMinimumPrinciple.lean`) (sources in "Literature inputs").

**Theorems in the statement file**: `Monotonicity.tendsto_poissonWeight`, `Monotonicity.poissonWeight_mem`, `Monotonicity.bridgeLimit_of_regularizedIdentity`, `Monotonicity.hasDerivAt_one_div_mul`, `Monotonicity.strictMonoOn_mul`, `Monotonicity.monotonicity_of_massDerivative`.

Predicates (`Prop`-valued, neither statement nor input): `IsVerticalBoundaryValue`, `InHardyTwo`, `RegularizedIdentity`, `BridgeLimit`, `BoundaryArgumentData`, `KeyInequality`, `AnalyticContinuationAcross`, `ArcBoundaryValues`, `ArgBoundaryValues`, `IntervalPositivity`.

Definitions: `entropyIntegral`, `zeroCount`, `poissonWeight`, `correctionF`.

## `MainTheorems` (assembly)

Imports: `Uniqueness`, `Monotonicity`, `FourierContinuation`, `ZeroExpansion`. 2 theorems in the statement file, 0 statements, 0 inputs, 4 other definitions.

**Theorems in the statement file**: `theorem11_of_inputs`, `theorem12_of_statements`.

Predicates (`Prop`-valued, neither statement nor input): `Theorem11`, `Theorem12`, `Theorem13`, `Theorem14`.
