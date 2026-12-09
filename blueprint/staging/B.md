# Group B NB candidates (Univalence, CauchyTransform, DifferentialEquation, LocalCauchy, PowerIdentity)
- B1 typo Lemma 3.1 proof tex411: LHS should be z²∫|φ|^p/(x−z)² (RHS correct via zx²−z²x=zx(x−z) and ∫x|φ|^p/(t(x−t))=0 by (1.2)).
- B2 typo Lemma 3.1 tex416: H(z) → G_p(z).
- B3 typo (3.16) tex543: θ⁻(0)=V⁻(0)=π (V⁺(0) printed twice).
- B4 gap (3.4) tex393–407: integration by parts for p≤1: |φ|^p not differentiable at zeros; it is locally absolutely continuous ((|φ|^p)'=O(|x−t|^{p−1})), boundary terms vanish; integrability of RHS needs the later Tonelli bound — move that bound before (3.4).
- B5 clarif tex398: state (3.5) for complex z: Hadamard gives φ'/φ=φ'(0)+Σ(1/(z−t)+1/t), φ'(0)=0.
- B6 gap Lemma 3.2 tex433–436: "(3.9) we see" needs (1.2) at τ plus dominated convergence (dominant |x||φ|^p/|x−τ|).
- B7 clarif Lemma 3.2 tex439–464: decomposition absorbs (τ+η); C1=(π/cos(πp/2))τ²|φ'(τ)|^p, C2=2τ²|φ'(τ)|; a(0)>0 needs simple zero; valid at negative zeros; C3 arises as τ∫t|φ|^p/(t−τ)², equal to stated C3 by (1.2).
- B8 gap tex457–461: q=p−2k∈(−1,1]; first case covers −1<q<1 (A_q=π/cos(πq/2)); q=0 is a logarithm; odd series Σ(−1)^k r^{p−1−2k}y^{2k+1}/(2k+1−p); homogeneity simpler than identity theorem.
- B9 gap Lemma 3.5 proof tex561–563: needs Im log φ(x+i0)=−nπ on (τ_n,τ_{n+1}) plus log form of (3.14) (shifted (4.3)); gives V+θ=−πnp, hence V⁺(τ_n) and (3.17)–(3.18).
- B10 clarif tex550: "by symmetry" is not evenness (not available before §4 for p<1); same computation on x<0 (arg x=π, Lemma 3.2 at negative zeros) gives V+θ=π(2+pn), hence the reflection.
- B11 clarif tex483,516,531–532: φ_p^p should be |φ_p|^p; "by Lemma 3.2" means the Plemelj decomposition in its proof; G_p also continues across 0 (only W_p must avoid 0); Im G_p(x+i0)=πx²|φ|^p is a Plemelj/Poisson limit.
- B12 simplif Lemma 3.3 tex486–489: split valid for non-real z; use strict |x−z|<|z|/2 so set ⊆ {|x|>|z|/2}; 3𝓜+2C/ε suffices.
- B13 clarif tex495–499,529: integration constant 0 because log G−log z→log 𝓜 (args in (0,π)); existence of W_p needs G=𝓜z+O(z²) inside ℍ.
- B14 typo tex128: 𝓗_p → H_p; Lemma 6.2 univalence needs Im H_p>0 and ℓ_p>0.
Shared proposals: compiled numbering: PowerIdentity is (3.14) not (3.8); LocalBound is (2.5) not (2.4); Thm 3.6 = e:cf:onto, Lemma 3.7 boundary surjectivity. Move isOpen/convex upperHalfPlane, nhdsWithin_upperHalfPlane_neBot, boundaryValue to Basic; duplicates lpMass_eq_extremalValue_of_isExtremal/extremalValue_pos_of_isExtremal vs Competitors IsExtremal.lpMass_eq/IsExtremal.extremalValue_pos. Statement style: A puts hyps inside Statements, B uses conclusion predicates (p,φ) — choose. README deps incomplete (LocalCauchy uses OrthogonalityInput, RealSimpleZeros; DE uses Hadamard input, LinearZeroCount, Competitors; PowerIdentity uses RealSimpleZeros, ZeroEnumeration); Mathlib gaps list stale (BranchLogRoot, JensenFormula, partial RiemannMapping exist). `lake env lean` ignores lakefile linter options; only `lake build` is a real check.
