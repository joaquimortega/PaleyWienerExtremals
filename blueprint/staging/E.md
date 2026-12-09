# Group E NB candidates (Amplitudes, FourierContinuation, Positivity)
- E1 error §8 tex1303–1311: J_p singular at 0 (ϱ_p(0)=0; J_2=e^{iπz}/(πz)); bound Ce^{−π Im z} insufficient on arcs and not given by Lemma 6.5 near iℝ; replace by |J_p(z)| ≤ C|z|^{−2/p}e^{−π Im z} on closed quadrant minus 0 (this is where p>2 is used).
- E2 gap §8 1304–1316: z=0 is also a zero of sin(πϱ_p); (8.1) alone doesn't localize ϱ_p(iy); add x↦Im Υ_p(x+iη) strictly decreasing (Im(pℓ_p/H_p)<0).
- E3 gap intro 181/§8: K_p(y) ≤ Cy^{−2/p}e^{−πy} not shown in §8 (true; K_p ≍ y^{−1/(p−1)} at 0); follows from E1 bound.
- E4 error Lemma 7.1 proof 1080: B_1(t)=−tB(t), not −tB(t)/π.
- E5 error Lemma 7.1 1066,1087: abscissa a_p+π unjustified; summing (7.8) gives O(e^{(a+ε+√c)|ξ|}), c=(1+1/p)C_ε; state for Re z>σ_p (value never used).
- E6 gap Lemma 6.5 / 1100: add "B real on ℝ" (needed for T_− = conj T_+(conj ·)).
- E7 clarif. Lemma 7.2 proof 1125: (7.11) gives φ−E→0 uniformly on Re z ≥ X0, evenness on Re z ≤ −X0; boundedness by PL in strip |Re z| ≤ X0.
- E8 clarif. §7.3 1140: F≡0 follows from injectivity of the Laplace transform for continuous F.
- E9 simplif. §7.1 1044–1059: interior derivation: exact (4.3),(6.2) with Υ∘ϱ=Ψ in ℍ give φ_p=α_p z^{−2/p}ϱ_p'^{−1/p} sin(πϱ_p) on Ω_p with principal branches, no boundary values; sign claim and ϱ_p'>0 follow.
- E10 error §6.2 981: "Ψ_p(z) ∈ Δ_p" vacuous → Σ_p.
- E11 clarif. 177,1114,1130,1136,1158: strip |Re ξ|<3π; c_p undefined (=α_p); s^{α−1}→s^{2/p−1}; positivity at ±π uses α_p>0; integer case extension α_pπ/Γ(N)(π−ξ)^{N−1}T_+(i(π−ξ)), agrees on (−π,0) by (7.14).
- E12 typos 1048,1051,1075,1085,1093,1139,1145: sin(ϱ_p(x))→sin(πϱ_p(x)); "Noe"→"Now"; (7.7) e^{i±π}→e^{±iπ}, (−iπ)^m→(±iπ)^m; |πξ|^{n−1}→|ξ|^{n−1}; Γ(α)→Γ(r); title mixes x and ξ; 2nd display §7.3 should read (π+it)^{2/p−1}T_+(i(π+it)).
- E13 typos 185,1195,1304: "mononotonic", "monotonicty", "sin(πϱ_p z))".
Shared-file proposals: reality of B in LaplaceRepresentation (or move LaplaceRepresentationReal/LaplaceEntire to Interfaces); LogIdentityStatement = Uniqueness.LogFormulaStatement → move to Interfaces with (6.2) exact form, (4.4), (8.1). Contour kernel IsContourKernel unowned → PhaseMap. Numbering: tex (7.3)→(7.4),(7.5)→(7.7),(7.6)→(7.8),(7.9)→(7.13),(7.10)→(7.14),(1.5)→(1.7).
