# Group A NB candidates (Competitors, TailEstimate, LocalMaximal, BetaIntegral, SimpleZeros)
- A1 gap Lemma 2.1 tex264–275: threshold argued only at |φ|^p=1/2 needs unstated IVT step; run at any ξ with |φ_p(ξ)|^p ≥ 1/2.
- A2 clarif Lemma 2.1 tex266–275 (and 754–761): radius 2^{−1/p}/(2π) so c=2^{−p−1/p}/(2π) (drop "absolute"); "exceeds"→"is at least"; max-simplification needs c ≤ 2𝓜_p; A=max(2,…); C=2A𝓜_p uniform for p in compacts (Lemma 5.1 needs).
- A3 clarif §2 tex256: φ_p'(0)=0 needs realness: φ_p real on ℝ by (φ+φ*)/2 competitor [BCOS, Lemma 2.3], so 0 is a max of φ_p|ℝ.
- A4 gap Lemma 2.2 tex301–310: absorbed sup must be finite; add "f bounded on ℝ (Plancherel–Pólya)"; x and y interchanged in display after "Taking the supremum".
- A5 simplif tex317–322: (2.6) for all x, since 1+|x+s| ≥ (1+|x|)/2 for |s|≤1; drop |x|≥2.
- A6 typo Lemma 5.1 tex761: Lemma~\ref{u:eq:peetre} → Lemma~\ref{u:lem:local}.
- A7 typo Lemma 2.3 tex349–362: \varphi-p→\varphi_p; dx→dξ; define c=|φ_p^{(m)}(t)|/m!; O(ε²) in (2.10)–(2.11) really O(ε^{mp+2}); expansion correct since ε²=o(ε^{mp+1}).
- A8 simplif Lemma 2.3 tex334–336: cite [BCOS, Lemma 3.1] (corrected, with |φ|^p r∈L¹) with r=z²/(z−t)² to exclude mp>1 for every p; drop "0<p<1/2" since p=1/2, m=2 is the mp=1 case.
- A9 gap Lemma 2.3/(2.7) tex334: Cartwright–Levinson density 1 needs φ_p real and exact type π; add "by minimality φ_p(cz), c>1, is not admissible".
- A10 simplif tex370–373: I(2,p)=p/(p+1/2)(B(1/2,p)−B(1/2−p,p))<0 since B(a,p) decreasing in a (no reflection formula).
Proved: Competitors complete (incl. reality via (φ+φ*)/2, exact type π, φ'(0)=0, reflections); Lemma 2.1 fully proved from BernsteinInput with explicit uniform tailConst; Peetre bootstrap; localBound_of; betaI_neg_of; simpleZeros_of, zeroDensity_of.
Shared proposals: numbering (2.5)=u:eq:local, (2.6)=eq:local-holder, (2.7)=eq:LC, (2.9)=eq:perturb; fix LocalBound docstring; move lpMass_eq, extremalValue_pos, norm_le_one, im_eq_zero, reflections to shared; Competitors can discharge CorrectionLimit (φ real, |φ|≤1), MassDerivative (|φ_q|≤1), PhaseMap (evenness), Positivity (reality). Missing bridge: LinearZeroCountStatement from ZeroDensityStatement + finiteness of zeros on compacts. Name clash: A's IsExtremal.reflect vs C's IsExtremal.comp_neg (identical).
