# Group D NB candidates (PeriodicMap, CorrectionLimit, PhaseMap)
- D1 error §6.2 tex982: domain of ϱ_p: "Ψ_p(z) ∈ Δ_p" → Σ_p. (= E10)
- D2 error Lemma 6.4 proof tex1005: expansion of Υ_p misses constant κ_p=log(π²/(2^pℓ_p)): Υ(z)=κ_p+i(p−1)π/2−ipπz+O(e^{−2π Im z}); harmless for Lemma 6.4 (numerically checked p=0.5,1.3,3).
- D3 gap tex974–978, Thm 3.6 tex666: Υ_p(ℍ)⊆Σ_p never shown; Lemma 3.7 assumes F(ℍ)⊆D. Fix via injectivity + continuation across boundary arcs (PeriodicMap.md P18).
- D4 gap Lemma 5.2 tex808: c=0 not justified; if c>0 then |φ_p(z)|≤e^{(π−c)|Im z|} so φ_p(πz/(π−c)) is a competitor with smaller mass.
- D5 gap tex800–802: why d/dy Im G(iy)→0: |G'(iy)| ≤ ∫x²|φ|^p/(x²+y²)→0 (dominated convergence); sign: Re G'(iy)=+(d/dy)Im G(iy). Im G(iy) is not monotone.
- D6 gap tex1014: R=o(|z|) argument sketchy; replace by positivity of Im ϱ + Laurent coefficient bounds (|sin nθ|≤n sin θ). "Hurwitz"→"Herglotz".
- D7 error tex1037: it is the Borel transform Σc_kξ^{2k}/(2k)! that is entire of type ≤a_p, not R.
- D8 error tex1012: "R≡0 when p≥3/2" unjustified (K cut at |t|>a_p, log singularity at 0); delete. "K≡0 when 2/p∈ℤ" fine.
- D9 error tex1011: sign: Re(ϱ_p(iy)−1/2+1/p−K(iy))=0; reflected function ϱ_p−z−1/2+1/p−K.
- D10 gap tex993–995, Lemma 6.3 987–992: boundary correspondence needed for ϱ_p real on (a_p,∞), ϱ_p(τ_n)=n, γ(t)→a_p.
- D11 gap tex1006: Im ϱ_p(iy)→∞ unproved; follows from 1-periodicity of Re Υ_p and monotonicity in Im.
- D12 error tex929: second form of H_p not absolutely convergent; write ∫|sin πx|^p(1/(x−z)−1/x)dx.
- D13 clarif Lemma 6.5: state B(conj ξ)=conj B(ξ) (used in Lemma 7.1). (= E6)
- D14 typos §6 tex968,987–988,998–999,1008,1010,1016,1024–1027: missing factors 1/𝓜_p and 2/π; Lemma 6.4 second error e^{−(2−ε)π|y|}; ω(t) written with iy; ℍ should be right half-plane (tex1010 "continuous on ℍ∪..."); Laurent expansion "about 0"→"about ∞". Full list in PhaseMap.md/PeriodicMap.md §6.
- D15 typos §5 tex790,815: |φ_p|²→|φ_p|^p; \eqref{e:lem:correction}→\eqref{e:eq:regularized}.
Shared proposals: LaplaceRepresentation add B(conj ξ)=conj B(ξ); "∀ρ IsPhaseMap → LaplaceRepresentation" false off ℍ so statements existential in ρ; CONVENTIONS p=2: G_2=H_2/π² (not G_2=H_2); README numbering Thm 3.6 conformal image, Lemma 3.7 boundary surjectivity (compiled numbering); make HerglotzRepresentationInput, SchwarzReflectionInput shared; duplicates: mem_periodicDomain_of_re_pos (C) vs mem_periodicDomain_of_zero_lt_re (D); SurjectivityFromBoundaryStatement = C's BoundarySurjectivityStatement; CauchyGODEStatement = B's DifferentialEquationStatement; Positivity PeriodicVerticalLinesStatement, Amplitudes PeriodicLogIdentityStatement, ZeroExpansion PhaseInterpolation/PhaseRealOnRay covered by D's statements. Question: may PeriodicMap import Univalence (B)? -> yes.
