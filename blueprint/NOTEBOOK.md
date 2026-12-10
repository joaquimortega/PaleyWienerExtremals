# Formalization notebook: *Paley–Wiener extremals via conformal maps*

**Source.** `fixed/PW_extremals_unifiedv2_original.tex`, the 9 December 2026 draft by
J. Ortega-Cerdà, D. Radchenko and K. Seip (the `\author` block of A. Bondarenko is commented out
in this version; see NB-000). It is the local snapshot used for the Lean formalization
and is never edited. `fixed/paper_reading_copy.tex` is a reading copy with the TikZ coordinate lines
truncated; its line numbers agree with the original. The original stays local in `fixed/`; this
notebook is the input for a minimally corrected version of the tex. Date: 9 December 2026.

**How the entries were produced.** Six module authors (groups A: §2; B: §3.1–3.3; C: §3.4 and §4;
D: Lemma 5.2 and §6; E: §§7–8; F: §5 and §9) wrote the Lean scaffold and the module guides. They
reported candidate entries in `blueprint/staging/{A,…,F}.md` (identifiers A1–A10, B1–B14, C1–C9,
D1–D15, E1–E13, F1–F13); the lead added a few observations. Six independent reviewers then checked
every candidate against the tex, often numerically, and gave a verdict for each
(`blueprint/reviews/{A,…,F}.md`). The verdicts were CONFIRMED (sometimes with refinements or a
changed kind), REFUTED, or UNCLEAR. The reviewers also proposed new candidates. Further detail comes
from the "Source issues" sections (§6) of the module guides `blueprint/modules/*.md`.

In the implementation phase, the Lean implementers reported further candidates, I1–I23, in
`blueprint/staging/impl.md`. They were merged as follows:
- an I-entry that confirms or refines an existing entry was added to that entry's `Correction` and
  `Verified` fields;
- the others became new entries with suffixed numbers (NB-014a, NB-016a, NB-019a, NB-063a). This
  keeps NB-001 to NB-092 unchanged; those numbers are cited in `fixed/README.md` and
  `fixed/make_versions.py`. NB-084a was added later, with I13–I23.

NB-000 (author metadata) was added by the lead.

When an implementer formalized a complete argument for a gap that had been only sketched, the
entry's Correction now gives that argument, and its apply status changes accordingly (see the
summary table).

**Formalization status (10 December 2026; matches the "Main theorems" section of
`blueprint/STATUS.md`).**
- The four main results are the frozen propositions `Theorem11`–`Theorem14` of
  `PWExtremals/MainTheorems.lean`.
- They are proved, with formula (1.7) for $p>2$, **with no hypotheses** by the theorems
  `theorem11`, `theorem12`, `theorem13`, `theorem14` and `formula17` of
  `PWExtremals/Proofs/Unconditional.lean`, which depend only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`.
- These apply the final theorems of `PWExtremals/Proofs/FinalTheorems.lean` (whose hypotheses
  were the last seven literature inputs) to the theorems `...Input_holds` of
  `PWExtremals/Literature/`, which prove all 22 literature inputs without hypotheses.
  - Nine from the Tau Ceti library (tag v4.36.0, commit
    `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, a Lake dependency): Schwarz reflection
    (`schwarzReflectionInput_holds`), the Riemann mapping theorem (`riemannMappingInput_holds`),
    Montel (`montelInput_holds`), Harnack's inequality (`hopfLemmaInput_holds`),
    $\operatorname{Aut}\mathbb H$ (`conformalEquivalenceInput_holds`), the Hadamard partial
    fractions (`hadamardPartialFractionInput_holds`), the even Hadamard product
    (`hadamardEvenInput_holds`, used by no main theorem), the Herglotz–Nevanlinna representation
    (`herglotzRepresentationInput_holds`) and Stieltjes inversion
    (`stieltjesInversionInput_holds`).
  - Thirteen by new proofs, partly ported from sibling formalizations: the area inequality
    (`areaInequalityInput_holds`; Tau Ceti's area formula, with polar coordinates and Parseval on
    circles ported from RudinDiag), unimodular Parseval (`unimodularParsevalInput_holds`; lemmas
    ported from weighted-l1-dirichlet and RudinDiag), Bernstein's inequality with the sharp
    constant $\pi$ (`bernsteinInput_holds`; M. Riesz's interpolation formula), the
    Cartwright–Levinson density for the class of the input (`cartwrightLevinsonInput_holds`,
    NB-012a), the reproducing formula (`reproducingInput_holds`; Gaussian bounds ported from
    MR1923965), the Plancherel–Pólya theorem (`plancherelPolyaInput_holds`); the four inputs
    specific to the problem, by short self-contained arguments: existence of extremals for every
    $p>0$ (`extremalExistenceInput_holds`; Montel and Fatou), uniqueness for every $p\ge1$
    including $p=1$ (`uniquenessOneLeInput_holds`, NB-000a), the multiplicity bound $mp\le1$ for
    every $p>0$ (`multiplicityBoundInput_holds`, NB-013a) and the orthogonality relation (1.2) for
    every $p>0$ (`orthogonalityInput_holds`, NB-001a); and the three classical inputs of Theorem
    1.2: the Poisson formula for $H^2$ of the half-plane (`hardyPoissonInput_holds`), the
    bounded-imaginary-part corollary (`boundedImaginaryPartInput_holds`, by a Pick majorant,
    without M. Riesz's theorem) and the extended minimum principle
    (`extendedMinimumPrincipleInput_holds`).
- The earlier assemblies (`theorem11_of_literature`, `theorem13_of_literature'`,
  `theorem14_of_literature_only`, `theorem12_of_literature_only`,
  `positiveIntegral_of_literature`) take all their literature inputs as hypotheses; the final
  theorems apply them to the `...Input_holds` theorems.
- The project admits only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no
  `sorry` and no `axiom`.

How the main theorems were assembled (the inputs called "remaining" below are now proved too):
- **Theorem 1.1** is `theorem11_final`, assembled as `theorem11_of_literature`
  (`PWExtremals/Proofs/Theorem11.lean`). Its four remaining inputs:
  - existence of extremals, and uniqueness for $p\ge1$ [LevinLubinsky];
  - for $p<1$, the [BCOS] first-variation results (`MultiplicityBoundInput`,
    `OrthogonalityInput`).

  The other eight inputs of `theorem11_of_literature` are proved: $\operatorname{Aut}\mathbb H$,
  Hadamard and the Riemann mapping theorem from Tau Ceti; Cartwright–Levinson, the reproducing
  formula, Bernstein, unimodular Parseval and the area formula by new proofs.
- **Theorem 1.3** is `theorem13_final`, assembled as `theorem13_of_literature'`
  (`PWExtremals/Proofs/PhaseRealBoundary.lean`). Its four remaining inputs are those above, with
  the [BCOS] inputs for every $p>0$; the Herglotz–Nevanlinna representation and Schwarz
  reflection, also assumed by `theorem13_of_literature'`, are proved from Tau Ceti.
- **Theorem 1.4 for non-integer $2/p$** (unique odd expansion, radius 0) is conditional only on
  the inputs of `theorem13_of_literature'`: `theorem14_nonInteger_of_literature`, in
  `PWExtremals/Proofs/Theorem14NonInteger.lean`; `theorem14_final` covers this case.
- **Theorem 1.4** is `theorem14_final`, with the four remaining inputs of Theorem 1.3 (Stieltjes
  inversion is proved from Tau Ceti). It is assembled from `theorem14_of_literature'`, which
  assumes the inputs of `theorem13_of_literature'`, Stieltjes inversion, and, only when
  $2/p\in\mathbb N$, `IntegerCaseHerglotzStatement` (NB-088) and `EndpointIntegrabilityStatement`
  (NB-090); both are proved from literature inputs (`integerCaseHerglotz`,
  `endpointIntegrability_of_literature`), which gives `theorem14_of_literature_only`.
- **Theorem 1.2** is `theorem12_final`, with seven remaining inputs: those of Theorem 1.3;
  Hardy–Poisson and bounded imaginary part; the extended minimum principle (Montel and
  Hopf–Harnack are proved from Tau Ceti). Its three former open targets are proved:
  `RegularizedIdentityStatement` (NB-047) as `regularizedIdentity`, `CorrectionInHardyStatement`
  (NB-046) as `correctionInHardy`, and `KeyInequalityStatement` (Lemma 5.3, NB-053–NB-056) as
  `keyInequality`. This gives `theorem12_of_literature_only` (`PWExtremals/Proofs/Theorem12.lean`),
  from which `theorem12_final` is assembled.
- **Formula (1.7)** (`PositiveIntegralStatement`, for $p>2$) is not part of `Theorem13`. It is
  `positiveIntegral_final`, with three remaining inputs (those of Theorem 1.3 without existence),
  assembled as `positiveIntegral_of_literature`, with the absolute monotonicity
  `absolutelyMonotone_of_literature` (`PWExtremals/Proofs/Formula17.lean`);
  `ContourKernelStatement` (NB-085) and `PhaseQuadrantAsymptoticStatement` are proved.

No open formalization target and no hypothesis remains: `IntegerCaseHerglotzStatement`,
`EndpointIntegrabilityStatement`, `ContourKernelStatement` and `PhaseQuadrantAsymptoticStatement`
are proved from literature inputs, and formula (1.7) is `positiveIntegral_of_literature`.

**Caveats.**
- The docstrings of `IntegerCaseHerglotzStatement` and `CorrectionInHardyStatement` warned that
  their hypothesis lists might be incomplete; both statements are now proved (from literature
  inputs), so the warning no longer affects any main theorem.
- `RegularizedIdentityStatement` is now proved (`regularizedIdentity`); the earlier concern about
  a missing hypothesis was unfounded.
- `BoundedImaginaryPartInput` is a corollary of M. Riesz's theorem, but it is not stated in this
  form in the literature; it is now proved without M. Riesz's theorem. The proof of
  `CorrectionInHardyStatement` (through the phase map of §6) does not use it, so it is a
  hypothesis of the Theorem 1.2 chain only syntactically.

**What is included.**
- Every CONFIRMED candidate, with the reviewer's refinements applied.
- No reviewer returned UNCLEAR.
- The one REFUTED candidate (D8) is omitted. The corrected entry that its reviewer proposed in its
  place is included.
- Duplicates across groups are merged.
- The `Verified` line of each entry states its provenance, in one of three tiers:
  1. *staging candidate + reviewer verdict*;
  2. *new candidate proposed by a reviewer*: checked by that reviewer only, not counter-reviewed;
  3. *guide only* or *not reviewed*: details taken from a guide's §6, or noticed while compiling
     this notebook by grepping the tex. These are always marked as such.
  4. *implementation phase*: "proved in Lean by the implementer (file …)" when the argument was
     formalized, otherwise "implementer observation, not counter-reviewed".
- Formalization-only remarks (Lean docstrings, citation locators inside Lean files, review change
  requests) are not entries. They appear only in the `Lean` lines.

**Kinds.**
- *error*: the text is wrong.
- *gap*: an argument is missing or insufficient.
- *clarification*: correct, but a step, hypothesis or reference should be stated.
- *simplification*: an optional shorter or cleaner route.
- *typo*: a misprint, a wrong label or a missing symbol.

Each entry has exactly one kind.

**Conventions.**
- *Order and placement.* Entries follow the paper: abstract and introduction, then §2, …, §9 and
  the bibliography. A suffixed entry follows the entry with the same number. An entry sits where
  its main tex change goes, and other locations are listed
  in its `Location` line. The pure typos of a section are grouped in one entry at the end of that
  section.
- *Line numbers.* "tex N" is a line of the original source. All line numbers were re-checked by
  grepping the original. They sometimes differ by one to three lines from those quoted in the
  staging and review files.
- *Numbering.* Equation and theorem numbers are those of the compiled source (two `pdflatex`
  runs, read off the `.aux`).
- *Lean names.* Declarations are named as they appear in `PWExtremals/*.lean` and
  `PWExtremals/Proofs/*.lean`. On 10 December 2026 every `Lean` line was refreshed against the
  final state of the formalization (the statement-to-proof map of `blueprint/STATUS.md`). A
  closing "Status:" sentence gives, for each statement named in the line, the theorem and file
  that prove it, or says that it is conditional or an open formalization target. Mathlib lemmas
  (`PhragmenLindelof.…`) and file names are cited as such.
- *"Sketch".* Marks a correction whose argument is only outlined in the reviews and still has to
  be written out.

## NB-000. Author metadata disagrees with the author list

**Location.** Front matter, tex lines 44–51.
**Kind.** Clarification.
**Issue.** In this version the `\author` block of A. Bondarenko is commented out (lines 49–51), so the
typeset authors are Ortega-Cerdà, Radchenko and Seip. The `\hypersetup` metadata (line 45) still sets
`pdfauthor={Andriy Bondarenko, Joaquim Ortega-Cerda, Danylo Radchenko, Kristian Seip}`, so the PDF
properties name four authors.
**Correction.** Make `pdfauthor` agree with the intended author list (a decision for the authors). Applied in the corrected tex at the authors' request (10 December 2026).
**Lean.** Not applicable. The repository README, the blueprint and `formalization.yaml` name the
three typeset authors.
**Verified.** By the lead from the tex source.

## NB-000a. A self-contained proof of uniqueness for $p\ge1$

**Location.** Introduction, tex 107 ("it is unique when $p\ge1$ \cite{LevinLubinsky}").
**Kind.** simplification
**Issue.** Uniqueness for $p\ge1$ is cited; for $p=1$ the $L^1$ norm is not strictly convex.
**Correction.** One elementary argument covers every $p\ge1$, including $p=1$: if $\varphi,\psi$ are
extremal, every convex combination $\chi_t=(1-t)\varphi+t\psi$ is extremal, with
$|\chi_t|^p=(1-t)|\varphi|^p+t|\psi|^p$ at every real point (convexity of $|\cdot|^p$, equality of the
integrals). Since the zeros of an extremal are real, every zero of $\chi_t$ is a common zero of
$\varphi$ and $\psi$; hence $\psi/\varphi$ omits $(-\infty,0]$ off the common zeros, so
$(\log(\psi/\varphi)+2\pi i)^{-1}$ is bounded and, after removing the isolated singularities,
constant by Liouville's theorem; $\varphi(0)=\psi(0)=1$ gives $\varphi=\psi$. Optional.
**Lean.** `UniquenessOneLeInput` is proved as `uniquenessOneLeInput_holds`
(`PWExtremals/Literature/UniquenessOneLe.lean`), with no further hypotheses.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-001. Citation of the orthogonality relation (1.2)
**Location.** Introduction, sentence after (1.2) `eq:ortho1`, tex 113. The same relation is used
throughout §3.

**Kind.** clarification

**Issue.** The paper attributes (1.2) to "[BCOS, Lemma 3.1]". In the revised [BCOS] manuscript
(`pwpeval_revision_corr2.tex` in the workspace), Lemma 3.1 (`lem:variational`) is the general
first-variation lemma. The relation (1.2) itself is Lemma 3.3(a) (`lem:orthogonality`), obtained
from Lemma 3.1 with $r(z)=z/(z-\tau)$. In its corrected form Lemma 3.1 carries the extra
hypothesis $|\varphi|^p r\in L^1$, which holds here.

**Correction.** Replace "This was established in \cite[Lemma 3.1]{BCOS} by a first variation
argument" with "This was established in \cite[Lemma 3.3]{BCOS} by a first variation argument
(\cite[Lemma 3.1]{BCOS} with $r(z)=z/(z-\tau)$)". Check the numbering against the published
version (J. Anal. Math. 153 (2024)) before applying.

**Lean.** External input `CauchyTransform.OrthogonalityInput` (true at every real zero of any
multiplicity). Its docstring now cites [BCOS, Lemma 3.3(a)] (review B, R3). Now proved for every
$p>0$ as `orthogonalityInput_holds` (NB-001a).

**Verified.** New candidate, proposed independently by reviewers A (N4) and B; not
counter-reviewed. The numbering was checked only in the revised BCOS manuscript of the workspace.

## NB-001a. One elementary first-variation proof of (1.2) for all $p>0$

**Location.** Introduction, after (1.2) `eq:ortho1`, tex 113 (cf. NB-001, NB-013).
**Kind.** simplification
**Issue.** (1.2) is cited from [BCOS], whose proof treats $p\le1$ and $p>1$ separately.
**Correction.** (1.2) follows for every $p>0$ from the real perturbations
$\varphi(z)(1+\varepsilon z/(z-\tau))$ and dominated convergence with
$|(|1+\varepsilon r|^p-1)/\varepsilon|\le|1+r|^p+|1-r|^p+|r|$ for $0<|\varepsilon|\le1$: no case split
beyond this inequality, no complex $\varepsilon$, no reality of $\varphi$; the hypothesis
$|\varphi|^pr\in L^1$ of the corrected [BCOS, Lemma 3.1] is exactly the third term of the
dominator. Optional.
**Lean.** `OrthogonalityInput` is proved as `orthogonalityInput_holds`
(`PWExtremals/Literature/Orthogonality.lean`), for every $p>0$ and zeros of any multiplicity.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-002. Which [BCOS] result gives real zeros and which gives simple zeros
**Location.** Introduction, tex 113 and 192; §2, before and in the proof of Lemma 2.3, tex 326,
334 and 336.

**Kind.** clarification

**Issue.** In the red-marked revision of [BCOS], "and simple" is struck out of Theorem 1.4, which
now asserts only that the zeros are real, for every $p$. The corrected Lemma 3.2 states that the
zeros are real and simple for $p\ge\frac12$, and that their multiplicity is at most $1/p$ for
$0<p<\frac12$. The paper cites these the other way round:
- Theorem 1.4 for simplicity when $p\ge\frac12$ (tex 192, 334);
- Lemma 3.2 for realness (tex 113, 326).

**Correction.**
- Tex 192: replace "It is known from \cite[Theorem 1.4]{BCOS} that the zeros of $\varphi_p$ are
  real for all $p>0$ and simple when $p\ge \tfrac12$." with "It is known from
  \cite[Theorem 1.4]{BCOS} that the zeros of $\varphi_p$ are real for all $p>0$; by
  \cite[Lemma 3.2]{BCOS} they are simple when $p\ge\frac12$, and a zero of order $m$ satisfies
  $mp\le1$ in general."
- Tex 113 and 326: "\cite[Lemma 3.2]{BCOS}" → "\cite[Theorem 1.4]{BCOS}" (realness).
- Tex 334: "In view of \cite[Theorem 1.4]{BCOS}" → "In view of \cite[Lemma 3.2]{BCOS}". This
  sentence disappears entirely if NB-013 is adopted.

Check against the published [BCOS] before applying; the guide `SimpleZeros.md` notes that the
published Theorem 1.4 still states simplicity for all $p$.

**Lean.** `SimpleZeros.RealZerosStatement`, `SimpleZeros.MultiplicityBoundInput`.
Status: `RealZerosStatement` is proved as `realZeros` (`PWExtremals/Proofs/SimpleZeros.lean`);
`MultiplicityBoundInput` is proved as `multiplicityBoundInput_holds` (NB-013a).

**Verified.** New candidate, proposed by reviewer A (N1); not counter-reviewed. Based on the
red-marked revision in the workspace.

## NB-003. Theorem 1.3: the strip is $|\operatorname{Re}\xi|<3\pi$
**Location.** Theorem 1.3 (`thm:analyticity`), tex 177; the same phrase in §7.3, tex 1159.

**Kind.** clarification

**Issue.** "the strip $|\xi|<3\pi$" for complex $\xi$ describes a disc. The proof gives
holomorphy on the whole vertical strip $|\operatorname{Re}\xi|<3\pi$, because $T_+$ is holomorphic
on the horizontal strip $|\operatorname{Im}\zeta|<2\pi$. The abstract (tex 89) already has
$-3\pi<\operatorname{Re}\xi<3\pi$.

**Correction.** At tex 177 and tex 1159, replace "in the strip $|\xi|<3\pi$" with "in the strip
$|\re\xi|<3\pi$". Positivity at $\pm\pi$ is treated in NB-081.

**Lean.** `FourierContinuation.AnalyticityStatement` uses $|\operatorname{Re}\xi|<3\pi$.
Status: `AnalyticityStatement` is proved as `analyticity`
(`PWExtremals/Proofs/FourierContinuation.lean`).

**Verified.** Lead's observation and staging E11; CONFIRMED by reviewer E (Summary: "the right
reading").

## NB-004. Empty citations
**Location.** Introduction, tex 185 ("the forthcoming paper \cite{}") and tex 212 ("the proof to be
given in \cite{}").

**Kind.** typo

**Issue.** Two `\cite{}` commands have an empty key.

**Correction.** Insert the reference. Otherwise write "a forthcoming paper" at tex 185, and "the
proof to be given in that paper" at tex 212.

**Lean.** Not formalized.

**Verified.** Lead's observation and new candidate of reviewer E; checked by grep.

## NB-005. Theorem 1.4: sign of the coefficients and the case $p=2$
**Location.** Theorem 1.4 (`thm:radius`), tex 199; §9, tex 1330; abstract, tex 91.

**Kind.** clarification

**Issue.**
- In §9, $\mu_p(z)-z=-\sum_j a_j z^{-2j-1}$ with $a_j=\frac2\pi\int_0^{c}x^{2j}\operatorname{Im}
  \mu_p(x)\,dx$, where $c=\frac1p-\frac12$. So the Laurent coefficients of $\mu_p$ are
  *negative*.
- The positive quantities are $a_{p,j}=a_j$, and they are strictly positive when $2/p=N\ge2$. The
  theorem states only $a_{p,j}\ge0$, and tex 1330 claims that "all the coefficients in the
  Laurent series are strictly positive".
- At $p=2$ ($N=1$), all $a_{2,j}$ vanish, the radius is $\infty$, and $\frac{2p}{2-p}$ is
  undefined.
- *Not reviewed (noticed while compiling):* the abstract (tex 91) uses $N$ without defining it,
  and its radius $2/(N-1)$ is undefined at $N=1$.

**Correction.**
- Tex 199: "When $2/p$ is an integer,  $a_{p,j}\ge 0$ for all $j$ and the domain of convergence
  is the closed disc $|z|\le \tfrac{2p}{2-p} $" → "When $2/p=N\ge2$ is an integer, $a_{p,j}>0$ for all
  $j$ and the domain of convergence is the closed disc $|z|\le\frac{2p}{2-p}$; when $p=2$, all
  $a_{p,j}$ vanish."
- Tex 1330: "all the coefficients in the Laurent series are strictly positive" → "the Laurent
  coefficients of $\mu_p(z)-z$ are $-a_{p,j}$, with $a_{p,j}=\frac{2}{\pi}\int_0^{1/p-1/2}x^{2j}
  \im\mu_p(x)\dd x>0$" (this uses the corrected factor of NB-089).
- Tex 91: "In the latter case" → "If $2/p=N\ge2$ is an integer".

Whether the circle belongs to the domain of convergence is a separate gap, NB-090.

**Lean.** `ZeroExpansion.ZeroExpansionStatement` ($a_j>0$ for $N\ge2$, $a=0$ at $p=2$) is conditional.
It is concluded by `zeroExpansion` (`PWExtremals/Proofs/ZeroExpansion.lean`) from
`IntegerCaseHerglotzStatement` and `EndpointIntegrabilityStatement`, needed only in the integer
case and both now proved (`integerCaseHerglotz`, `endpointIntegrability_of_literature`). `herglotzCoeff` and `herglotzCoeff_pos` are proved.

**Verified.** Lead's observation and staging F10, CONFIRMED by reviewer F ($\mu_2=\mathrm{id}$
checked, normalization included). The abstract item is not reviewed.

## NB-006. Typos in the introduction
**Location.** Introduction, tex 113, 128, 185, 216 and 232.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 128: "$G_p$ and $\mathcal H_p$" → "$G_p$ and $H_p$" (staging B14, first half).
- Tex 185: "absolutely mononotonic" → "absolutely monotonic" (staging E13).
- Tex 232: "Theorrm~\ref{thm:radius}" → "Theorem~\ref{thm:radius}" (lead; new candidate of
  reviewer E).
- *Not reviewed (noticed while compiling):*
  - Tex 113: "at all the zeros $\tau$ of $\varphi$" → "of $\varphi_p$".
  - Tex 216: "the ``kernel'' $|\varphi_1|^{-1}\varphi_p$" → "$|\varphi_1|^{-1}\varphi_1$".
  - Tex 232: "the images of the two conformal maps ``resonates''" → "``resonate''".

**Lean.** Not applicable.

**Verified.** B14 is CONFIRMED (reviewer B asked for it to be split; its second half is
NB-059). E13 is CONFIRMED. "Theorrm" is the lead's observation, confirmed by reviewer E. The
three items marked "not reviewed" were checked by grep only.

## NB-007. $\varphi_p'(0)=0$ uses that $\varphi_p$ is real
**Location.** §2.1, tex 256.

**Kind.** clarification

**Issue.** From $|\varphi_p|\le1=\varphi_p(0)$ alone one gets only
$\operatorname{Re}\varphi_p'(0)=0$. The conclusion $\varphi_p'(0)=0$ needs $\varphi_p$ real on
$\mathbb R$: then $0$ is a maximum of $\varphi_p|_{\mathbb R}$. Realness is the one-line
competitor argument of [BCOS, Lemma 2.3]: replace $\varphi$ by $(\varphi+\varphi^*)/2$, where
$\varphi^*(z)=\overline{\varphi(\bar z)}$. It does not need uniqueness.

**Correction.** Replace "We will use freely the trivial facts that $|\varphi_p(x)|\le 1$ and
$\varphi_p'(0)=0$." with "We will use freely the trivial facts that $|\varphi_p(x)|\le 1$
(compare $\varphi_p$ with $\varphi_p(z+x)/\varphi_p(x)$) and, since $\varphi_p$ is real on $\R$
and attains its maximum there at $0$, $\varphi_p'(0)=0$."

**Lean.** `Competitors.IsExtremal.norm_le_one`, `IsExtremal.im_eq_zero` (= [BCOS, Lemma 2.3]),
`IsExtremal.deriv_zero`; all proved.

**Verified.** Staging A3, CONFIRMED by reviewer A (low priority). The competitor remark comes
from the `Competitors` guide.

## NB-008. Lemma 2.1: the threshold argument needs $|\varphi_p(\xi)|^p\ge\frac12$, not $=\frac12$
**Location.** Proof of Lemma 2.1 (`u:lem:tail`), tex 265.

**Kind.** gap

**Issue.** The argument is run only at points with $|\varphi_p(\xi)|^p=\frac12$, but it
concludes that $|\varphi_p(t)|^p\le\frac12$ for all $|t|\ge A$. Passing from one to the other
needs an unstated step: $|\varphi_p(x)|\to0$ as $|x|\to\infty$ (from $\varphi_p\in L^p$ and
$|\varphi_p'|\le\pi$), followed by the intermediate value theorem.

**Correction.** At tex 265 replace "$|\xi|\ge 2$ and $|\varphi_p(\xi)|^p=\frac12$" with
"$|\xi|\ge 2$ and $|\varphi_p(\xi)|^p\ge\frac12$". The rest of the argument is unchanged: it uses
only $|\varphi_p(\xi)|\ge2^{-1/p}$.

**Lean.** `TailEstimate.ThresholdStatement`, `threshold` (proved from `BernsteinInput`).
`BernsteinInput` is proved, with the sharp constant $\pi$: `bernsteinInput_holds`
(`PWExtremals/Literature/Bernstein.lean`).

**Verified.** Staging A1, CONFIRMED by reviewer A.

## NB-009. Lemma 2.1: the constants $c$, $A$, $C$
**Location.** Lemma 2.1 and its proof, tex 259–275.

**Kind.** clarification

**Issue.**
- (a) $|\varphi_p'|\le\pi$ keeps $|\varphi_p|\ge2^{-1/p}/2$ only on $|x-\xi|\le2^{-1/p}/(2\pi)$.
  This gives $c=2^{-p-1/p}/(2\pi)$. "An absolute constant $c$, depending only on $p$" is
  self-contradictory.
- (b) "exceeds $\mathscr M_p$" should be "is at least $\mathscr M_p$": equality is not excluded.
- (c) The equality $\frac12+(2/c)^{1/p}\max(\frac2c\mathscr M_p,1)=\frac12+(2/c)^{1/p+1}\mathscr
  M_p$ needs $c\le2\mathscr M_p$. This holds, since step 1 at $\xi=0$ gives $c\le\mathscr M_p$.
  The $\max(\cdot,1)$ comes from the requirement $\varepsilon<1$.
- (d) $A\ge2$ is imposed in the statement but not in the formula. It is in fact automatic.
- (e) Lemma 5.1 uses the tail bound for $\varphi_q$ with $q$ near $p$, so it needs to know how $C$
  depends on $p$. The proof gives the explicit $C=2A\mathscr M_p$, which is continuous in $p$ and
  increasing in $\mathscr M_p$.
- *Guide only:* in the display at tex 268–269, the printed form follows from the sharper one with
  $c_\xi=\int_{|x-\xi|\le1/2}|\varphi_p|^p$, because $c_\xi\le1$ and $c\le c_\xi$.

**Correction.**
- Tex 265: "there is an absolute constant $c$, depending only on $p$ such that" → "there is a
  constant $c=2^{-p-1/p}/(2\pi)$, depending only on $p$, such that". The constant comes from
  $|\varphi_p|\ge 2^{-1/p}/2$ on $|x-\xi|\le 2^{-1/p}/(2\pi)$.
- Tex 267: "exceeds" → "is at least".
- Tex 273–274: replace the display with "$A=\max\big(2,\tfrac12+(2/c)^{1/p}\max(\tfrac2c\mathscr
  M_p,1)\big)=\max\big(2,\tfrac12+(2/c)^{1/p+1}\mathscr M_p\big)$". The second equality uses
  $c\le\mathscr M_p$ (step 1 at $\xi=0$).
- After the proof: "The proof gives $C=2A\mathscr M_p$, an explicit function of $p$ and $\mathscr
  M_p$, continuous in $p$ and increasing in $\mathscr M_p$."

**Lean.** `TailEstimate.localMassConst`, `tailThreshold`, `tailConst` (explicit),
`TailEstimateStatement`, `TailEstimateUniformStatement`; all proved.
Status: `TailEstimateStatement` and `TailEstimateUniformStatement` are proved as `tailEstimate` and
`tailEstimateUniform` (`PWExtremals/TailEstimate.lean`).

**Verified.** Staging A2, CONFIRMED by reviewer A, each sub-claim checked. At $p=2$:
$c=0.0281349$, $A=608.28$, $C=1216.55$. The display remark is guide only.

## NB-010. Lemma 2.2: the absorbed supremum must be finite
**Location.** Proof of Lemma 2.2 (`u:lem:local`), case $0<p<1$, tex 301–310.

**Kind.** gap

**Issue.**
- The absorption $S\le C^pS^{1-p}I^p\Rightarrow S\le CI$, with
  $S=\sup_y|f(y)|^p(1+|x-y|)^{-N}$, needs $S<\infty$ a priori. For a general $f\in PW^p$ this
  follows from the boundedness of $f$ on $\mathbb R$ (Plancherel–Pólya), which also makes
  $f=\eta*f$ meaningful for $p<1$. For an extremal function, $|\varphi_p|\le1$ suffices.
- The display after "Taking the supremum" (tex 309) is a correct inequality. It is obtained from
  the preceding display only after renaming $x\leftrightarrow y$. This is cosmetic, not an error.

**Correction.**
- Insert after (2.4) `eq:onone`: "Since $f$ is bounded on $\R$ by the Plancherel--Pólya theorem,
  the suprema below are finite."
- Cite either M. Plancherel and G. Pólya, Comment. Math. Helv. 10 (1937) 110–163, or the
  corresponding lecture of [Levin]. The Levin locator still has to be checked.
- Optional: rename the variables in the display at tex 306–307.

**Lean.** `LocalMaximal.PlancherelPolyaInput`; `PeetreStatement`; `PeetreBoundedStatement` (the
bounded case, which suffices for extremals); `peetre_of_bounded` and `PeetreBootstrapStatement`
(proved).
Status: `PeetreBoundedStatement` is proved as `peetreBounded`
(`PWExtremals/Proofs/LocalMaximal.lean`); `PeetreBootstrapStatement` is proved as `peetreBootstrap`
(`PWExtremals/LocalMaximal.lean`). `PlancherelPolyaInput` is proved by the window-integral
argument of Plancherel and Pólya: `plancherelPolyaInput_holds`
(`PWExtremals/Literature/PlancherelPolya.lean`).

**Verified.** Staging A4, CONFIRMED by reviewer A for the gap. The relabelling remark is
cosmetic. The Comment. Math. Helv. reference was confirmed by reviewer A.

## NB-011. Estimate (2.6) holds for all $x$ and is never used
**Location.** §2.1, (2.6) `eq:local-holder` and the surrounding text, tex 317–322.

**Kind.** simplification

**Issue.**
- For $|s|\le1$ we have $1+|x+s|\ge(1+|x|)/2$. So (2.6) holds for every $x\in\mathbb R$, with the
  constant doubled, and the restriction "for $|x|\ge2$" is unnecessary.
- `\eqref{eq:local-holder}` is not referenced anywhere in the paper. It may be meant implicitly
  for the continuity of $G_p(x+i0)$ across the zeros, where the density $x^2|\varphi_p|^p$ is only
  Hölder of order $\min(p,1)$.

**Correction.** One of two options:
- Delete the text from "A useful consequence of \eqref{u:eq:local}" through "before invoking
  \eqref{u:eq:local}." (tex 317–322).
- Keep it, delete "for $|x|\ge 2$," (tex 318), and cite (2.6) where it is used (§3, boundary
  continuity of $G_p$).

The implementation found a concrete use: the logarithm-free Tonelli bound after (3.5), given in
NB-018 (I5). If that bound is adopted, keep (2.6) and drop "for $|x|\ge2$".

**Lean.** `LocalMaximal.LocalHolderStatement` (stated for all $x$). It now has a consumer: the
proof of `partialFractionSummability` uses it through `localHolder_of`.

**Verified.** Staging A5, CONFIRMED by reviewer A. Merged with reviewer A's new candidate N2
(grep: the label occurs only at tex 319 and 322).

## NB-012. Lemma 2.3: the Cartwright–Levinson density needs realness and exact type $\pi$
**Location.** Proof of Lemma 2.3 (`u:lem:zeros`), (2.7) `eq:LC`, tex 334.

**Kind.** gap

**Issue.** For a function of the Cartwright class, the zero density is
$(h(\pi/2)+h(-\pi/2))/(2\pi)$. Density $1$ therefore needs both indicator values to equal $\pi$.
- Realness gives $h(\pi/2)=h(-\pi/2)$.
- Minimality gives exact type $\pi$: if $\varphi_p(c\,\cdot)\in PW^p$ for some $c>1$, it would be
  admissible with mass $\mathscr M_p/c$.

The paper says neither.

**Correction.** Tex 334: "The limits in \eqref{eq:LC} hold by a classical result" → "Since
$\varphi_p$ is real on $\R$ and, by minimality, $\varphi_p(cz)\notin PW^p$ for $c>1$ (so that
$\varphi_p$ has exact type $\pi$), the limits in \eqref{eq:LC} hold by a classical result".

**Lean.**
- `SimpleZeros.CartwrightLevinsonInput` has realness and exact type as hypotheses. Realness is
  necessary: $e^{i\pi z/2}\operatorname{sinc}(\pi z/2)$ has density $\frac12$.
- `Competitors.IsExtremal.comp_mul_not_mem_PW` and `SimpleZeros.zeroDensity_of` are proved.
- `CartwrightLevinsonInput` is proved as `cartwrightLevinsonInput_holds` (NB-012a).

**Verified.** Staging A9, CONFIRMED by reviewer A, who refined the wording. The same item appears
in the `Competitors` and `SimpleZeros` guides.

## NB-012a. Lemma 2.3: a self-contained proof of the zero density

**Location.** Lemma 2.3, (2.7), tex 334.
**Kind.** simplification
**Issue.** The density (2.7) is cited from the Cartwright–Levinson theorem, whose hypotheses need
the checks of NB-012.
**Correction.** For real zeros, (2.7) follows directly from the Herglotz representation of
$\pi z-i\log\varphi_p$ (exact type removes the linear term, so the horizontal variation of its
imaginary part is $o(y)$) and the partial fractions of $\varphi_p'/\varphi_p$: integrating their
imaginary parts along a horizontal segment gives
$\sum_t(\arctan((b-t)/y)-\arctan((a-t)/y))=\pi(b-a)+o(y)$, and an elementary Tauberian argument
gives density $1$. Simplicity of the zeros is not needed. Optional.
**Lean.** `CartwrightLevinsonInput` is proved as `cartwrightLevinsonInput_holds`
(`PWExtremals/Literature/CartwrightLevinson.lean` and `CartwrightLevinsonBounded`, `…Pick`,
`…Poisson`, `…Count`), via `exists_bound_of_realZeros` (an $f\in PW^p$ with real zeros and $f(0)=1$
is bounded on $\mathbb R$) and `cartwrightLevinson_of_bounded`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-013. Lemma 2.3: one first-variation argument covers every $p$
**Location.** Proof of Lemma 2.3, tex 334–336 and 368.

**Kind.** simplification

**Issue.**
- The corrected [BCOS, Lemma 3.1] (with $|\varphi|^pr\in L^1$) applies to $r(z)=z^2/(z-t)^2$
  exactly when $mp>1$: $r(0)=0$, the degrees match, $\varphi r$ is entire for $m\ge2$, and
  $r\to1$ at infinity. It yields $\int|\varphi_p|^px^2/(x-t)^2=0$, a contradiction. So a zero of
  order $m\ge2$ has $mp\le1$, for every $p$.
- The case $p=\frac12$, $m=2$ is the case $mp=1$ of the present proof, whose argument never uses
  $p<\frac12$. The case $mp<1$ forces $p<\frac12$ by itself.
- Hence the restriction to $0<p<\frac12$ and the appeal to [BCOS, Theorem 1.4] can go.

**Correction.**
- Delete "In view of \cite[Theorem 1.4]{BCOS}, we may assume that $0<p<\frac12$." (tex 334).
- Replace "As shown in the proof of \cite[Lemma 3.2]{BCOS}, we may assume that $mp\le 1$." (tex
  336) with "By \cite[Lemma 3.1]{BCOS} applied to $r(z)=z^2/(z-t)^2$, a zero of order $m\ge2$
  satisfies $mp\le1$."
- At tex 368, replace "Since \(0<p<1/2\)" with "Since $mp<1$ and $m\ge2$ force $p<1/2$".

**Lean.** `SimpleZeros.MultiplicityBoundInput` (true for every $p$; an instance of the corrected
[BCOS, Lemma 3.1]). Now proved for every $p>0$ as `multiplicityBoundInput_holds`, by a direct
competitor (NB-013a).

**Verified.** Staging A8, CONFIRMED by reviewer A. If this entry is not adopted, the citation at
tex 334 must still be fixed as in NB-002.

## NB-013a. The multiplicity bound without the first-variation lemma

**Location.** Lemma 2.3, tex 334–336 (refines NB-013).
**Kind.** simplification
**Issue.** The reduction to $mp\le1$ is cited from [BCOS, Lemmas 3.1–3.2] (a first-variation
argument).
**Correction.** $mp\le1$ follows from the direct competitor
$\psi_s=(1-s^2z^2/(z-t)^2)\varphi_p$: on $|x-t|\le2s|t|$ the loss is $O(s^{mp+1})$, elsewhere
$|\psi_s|\le|\varphi_p|$, and on a fixed interval near $0$ (where $|\varphi_p|\ge\frac12$) the gain is
$\asymp s^2$. This needs neither [BCOS, Lemma 3.1] nor $|\varphi_p|^pr\in L^1$, and is uniform in $p>0$.
Optional.
**Lean.** `MultiplicityBoundInput` is proved as `multiplicityBoundInput_holds`
(`PWExtremals/Literature/MultiplicityBound.lean`), for every $p>0$.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-014. Lemma 2.3: the constant $c$, the remainders and the conclusion
**Location.** Proof of Lemma 2.3, (2.10)–(2.11) and the case $mp<1$, tex 348–375.

**Kind.** clarification

**Issue.**
- The constant $c$ is never defined. It is $c=|\varphi_p^{(m)}(t)|/m!$.
- The remainders in (2.10) and (2.11) are in fact $O(\varepsilon^{mp+2})\subset
  O(\varepsilon^2)$.
- In the case $mp<1$ the expansion is valid because $\varepsilon^2=o(\varepsilon^{mp+1})$.
- The proof ends without its final sentence.
- *Guide only:* $\varphi_{p,\varepsilon}$ is entire because $m\ge2$. The expansion
  $|\varphi_p(t+\xi)|^p=c^p|\xi|^{mp}+O(|\xi|^{mp+1})$ can be replaced by the continuity at $t$ of
  $|\varphi_p(x)|^p/|x-t|^{mp}$.

**Correction.**
- After "for small $\xi$" (tex 348), add "where $c\coloneqq|\varphi_p^{(m)}(t)|/m!$".
- After (2.11), optionally add "(the remainders are in fact $O(\varepsilon^{mp+2})$)".
- After the display for $I(2,p)$ (tex 373–374), add "Since $mp+1<2$ and $I(m,p)<0$,
  \eqref{eq:tobep} holds for sufficiently small $\varepsilon$, a contradiction."

**Lean.** `SimpleZeros.ZeroSplitDecreaseStatement`; `zeroSplit` and `zeroSplit_ofReal_add` (= (2.9),
proved).
Status: `ZeroSplitDecreaseStatement` is proved as `zeroSplitDecrease`
(`PWExtremals/Proofs/SimpleZeros.lean`).

**Verified.** Staging A7 (clarification part), CONFIRMED by reviewer A. An independent quadrature
of $\|\varphi_{p,\varepsilon}\|_p^p-\|\varphi_p\|_p^p$ confirms the leading terms for $mp=0.6$,
$0.75$ and $1$.

## NB-014a. Lemma 2.3: an upper bound suffices for $\|\varphi_{p,\varepsilon}\|_p^p<\|\varphi_p\|_p^p$
**Location.** Proof of Lemma 2.3, (2.9)–(2.11) and the two cases $mp=1$, $mp<1$, tex 344–374.

**Kind.** simplification

**Issue.** The proof computes $\|\varphi_{p,\varepsilon}\|_p^p-\|\varphi_p\|_p^p$ up to $O(\varepsilon^2)$
in three regions, with the bookkeeping of NB-014. Only an upper bound is needed.
- By (2.9), $\|\varphi_{p,\varepsilon}\|_p^p=(1-\varepsilon^2/t^2)^{-p}\int|1-\varepsilon^2/\xi^2|^p
  |\varphi_p(t+\xi)|^p\,d\xi$.
- For $|\xi|\ge\varepsilon$ the integrand of $\int(|1-\varepsilon^2/\xi^2|^p-1)|\varphi_p(t+\xi)|^p\,d\xi$
  is $\le0$. So the region $|\xi|>1$ and the truncation error can be dropped, keeping only
  $|\xi|\le\varepsilon L$.
- After the rescaling $\xi=\varepsilon v$, this part is $\varepsilon^{mp+1}J(\varepsilon)$ with
  $\limsup_{\varepsilon\to0}J(\varepsilon)<0$. This follows from $I(m,p)<0$ if $mp<1$, and from the
  logarithmic divergence of the truncated integral if $mp=1$.
- The prefactor satisfies $(1-\varepsilon^2/t^2)^{-p}\le(1-\varepsilon^2/t^2)^{-1}$ for $p\le1$.
  It changes the total only by $O(\varepsilon^2)\|\varphi_p\|_p^p$.

**Correction.** Optional. Replace the estimates (2.10)–(2.11) and the $O(\varepsilon^2)$ bookkeeping
of tex 346–363 by the one-sided argument above. The conclusion (2.8) follows in one sentence.

**Lean.** `SimpleZeros.ZeroSplitDecreaseStatement`, proved as `zeroSplitDecrease` in
`PWExtremals/Proofs/SimpleZeros.lean`. The file's docstring describes this route.

**Verified.** Implementation phase, I2 (`SimpleZeros` implementer): proved in Lean by the
implementer (file `PWExtremals/Proofs/SimpleZeros.lean`); not counter-reviewed.

## NB-015. Lemma 2.3: convergence of $I(m,p)$ and the comparison with $I(2,p)$
**Location.** Proof of Lemma 2.3, tex 362–367.

**Kind.** clarification

**Issue.**
- $I(m,p)$ converges only as the integral of the difference. Each of $|v^2-1|^p|v|^{(m-2)p}$ and
  $|v|^{mp}$ diverges at infinity, while the difference is $O(|v|^{mp-2})$, which is integrable
  because $mp<1$.
- The inequality $I(m,p)\le2^{-(m-2)p/2}I(2,p)$ uses two facts that the text does not state:
  - the first factor $|v^2-1|^p-|v|^{2p}$ is positive exactly for $|v|<2^{-1/2}$;
  - the weight $|v|^{(m-2)p}$ increases in $|v|$.

**Correction.** Tex 364: "The function  inside the latter integral changes sign at
\(|v|=2^{-1/2}\). Thus" → "The integral converges, since its integrand is $O(|v|^{mp-2})$ at
infinity. The first factor $|v^2-1|^p-|v|^{2p}$ changes sign at $|v|=2^{-1/2}$, while the weight
$|v|^{(m-2)p}$ increases in $|v|$. Thus".

**Lean.** `BetaIntegral.BetaIntegrableStatement`, `BetaComparisonStatement`.
Status: `BetaIntegrableStatement` and `BetaComparisonStatement` are proved as `betaIntegrable` and
`betaComparison` (`PWExtremals/Proofs/BetaIntegral.lean`).

**Verified.** New candidate of reviewer A (N3, from the `BetaIntegral` guide); not
counter-reviewed. The comparison was checked numerically for $m=3,4,5,6,9$.

## NB-016. Lemma 2.3: the sign of $I(2,p)$ without the reflection formula
**Location.** Proof of Lemma 2.3, tex 368–373.

**Kind.** simplification

**Issue.** Since $\mathrm B(\frac12,1+p)=\frac{p}{p+1/2}\mathrm B(\frac12,p)$, we have
$I(2,p)=\frac{p}{p+1/2}\big(\mathrm B(\frac12,p)-\mathrm B(\frac12-p,p)\big)$. This is negative
because $a\mapsto\mathrm B(a,p)$ is strictly decreasing ($s^{a-1}$ decreases in $a$ on $(0,1)$).
The reflection formula is not needed.

**Correction.** Optionally replace the display at tex 370–372 with "$I(2,p)=\frac{p}{p+1/2}
\big(\mathrm B(\tfrac12,p)-\mathrm B(\tfrac12-p,p)\big)<0$, since $a\mapsto\mathrm B(a,p)$ is
strictly decreasing". The closed form with $\sec\pi p$ can stay as a remark.

**Lean.** `BetaIntegral.BetaTwoDiffStatement`, `RealBetaStrictAntiStatement`, `betaI_neg_of`
(proved).
Status: `BetaTwoDiffStatement` and `RealBetaStrictAntiStatement` are proved as `betaTwoDiff` and
`realBetaStrictAnti` (`PWExtremals/Proofs/BetaIntegral.lean`).

**Verified.** Staging A10, CONFIRMED by reviewer A. It agrees with both printed closed forms to 13
digits.

## NB-016a. Lemma 2.3: how "the beta integral" gives $I(2,p)$
**Location.** Proof of Lemma 2.3, case $mp<1$, tex 368–372 ("the beta integral and the reflection
formula give").

**Kind.** clarification

**Issue.** Only the part $|v|<1$ of $I(2,p)=2\int_0^\infty(|v^2-1|^p-v^{2p})\,dv$ is a beta integral.
- Substituting $v^2=s$ gives $\int_0^1((1-v^2)^p-v^{2p})\,dv=\frac12\mathrm B(\frac12,1+p)-
  \frac1{2p+1}$.
- For $v>1$ the substitution $v=s^{-1/2}$ gives $\frac12\int_0^1s^{-p-3/2}((1-s)^p-1)\,ds$.
- Integrating by parts with the primitive $s^{-p-1/2}((1-s)^p-1)$ turns this into
  $\frac1{2p+1}-\frac{p}{2p+1}\mathrm B(\frac12-p,p)$. The boundary term at $0$ vanishes because
  $p<\frac12$.
- Adding the two parts gives the first expression of the display. The reflection formula is used
  only for the form with $\sec\pi p$.

**Correction.** Tex 368: "Since \(0<p<1/2\), the beta integral and the reflection formula give"
→ "Since \(0<p<1/2\), splitting the integral at $|v|=1$, substituting $v^2=s$ (resp. $v^{-2}=s$)
and integrating by parts on $(0,1)$ (the boundary term vanishes as $p<\frac12$), the beta
integral gives the first expression below; the reflection formula then gives the second:".
If NB-016 is adopted, the reflection formula is not needed at all.

**Lean.** `BetaIntegral.BetaTwoFormulaStatement`, proved as `betaTwoFormula` in
`PWExtremals/Proofs/BetaIntegral.lean`, with the integration by parts on $(0,1)$.

**Verified.** Implementation phase, I1 (`BetaIntegral` implementer): proved in Lean by the
implementer (file `PWExtremals/Proofs/BetaIntegral.lean`); not counter-reviewed.

## NB-017. Typos in §2
**Location.** Proof of Lemma 2.3, tex 347, 348 and 354.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 347: in $\int_{|\xi|>1}|\varphi_{p,\varepsilon}(t+\xi)|^p\,\dd x=\int_{|\xi|>1}
  |\varphi_p(t+\xi)|^p\,\dd x+O(\varepsilon^2)$, both "$\dd x$" → "$\dd\xi$". The staging and
  review files cite tex 349; the line is 347.
- Tex 354: "\varphi-p(t+\xi)" → "\varphi_p(t+\xi)".
- *Not reviewed (noticed while compiling):* tex 348, "$|\varphi(t+\xi)|^p$" →
  "$|\varphi_p(t+\xi)|^p$".

**Lean.** Not applicable.

**Verified.** Staging A7 (typo part), CONFIRMED by reviewer A. The tex 348 item is not reviewed.

## NB-018. Lemma 3.1: integration by parts (3.4) for $p\le1$ and integrability
**Location.** Proof of Lemma 3.1 (`u:lem:Cauchy-ode`), (3.4) `eq:intp` and the bound after (3.5),
tex 393–407.

**Kind.** gap

**Issue.**
- For $p\le1$, $|\varphi_p|^p$ is not differentiable at the zeros, so (3.4) needs a justification.
  The formula holds because $|\varphi_p|^p$ is locally absolutely continuous, with
  $(|\varphi_p|^p)'=O(|x-t|^{p-1})$ near each zero $t$, and the boundary terms vanish.
- The absolute convergence of the right side of (3.4) is used where (3.4) is written, but it is
  only established by the bound that follows (3.5).
- The constant in that bound depends on $z$.

**Correction.**
- Move the bound "By \eqref{u:eq:local}, we have … $\le\sum_t C\log(|t|+2)/t^2$" (tex 400–407)
  before (3.4).
- After (3.4), add: "Here $|\varphi_p|^p$ is locally absolutely continuous, with derivative
  $p|\varphi_p|^p\varphi_p'/\varphi_p=O(|x-t|^{p-1})$ near each zero $t$, and the boundary terms
  vanish, so the integration by parts is valid for every $p>0$."
- In the bound, write $C=C(z)$.

A direct estimate from (2.5) and the zero count is an alternative route to the integrability. The
implementer's version (I5) avoids logarithms:
- near $t$, use (2.6): $|\varphi_p(x)|^p\le C|x-t|^{\min(p,1)}/(1+|t|)$;
- away from $t$, use $\frac1{ab}\le2T^{-1/2}(a^{-3/2}+b^{-3/2})$ for $a+b\ge T$, with $a=1+|x|$,
  $b=1+|x-t|$ and $T=1+|t|$;
- then each zero contributes $O((1+|t|)^{-3/2})$, which is summable by dyadic blocks since
  $n(R)=O(R)$.

This also gives (2.6) a use (see NB-011).

**Lean.** `DifferentialEquation.IntegrationByPartsStatement`,
`PartialFractionSummabilityStatement`. Both are proved in
`PWExtremals/Proofs/DifferentialEquation.lean`: `integrationByParts` by the off-countable
fundamental theorem of calculus, and `partialFractionSummability` by the route above, through
`localHolder_of`.

**Verified.** Staging B4, CONFIRMED by reviewer B (with the nuance above).
`IntegrationByPartsStatement` was checked numerically for $p=0.3,0.5,2$ (agreement $10^{-12}$).
Implementation phase, I5 (`DifferentialEquation` implementer): the logarithm-free bound was proved
in Lean by the implementer (file `PWExtremals/Proofs/DifferentialEquation.lean`); not
counter-reviewed.

## NB-019. Lemma 3.1: state (3.5) for complex $z$
**Location.** (3.5) `eq:sump`, tex 398–399; used at $z\in\mathbb H$ in the last display of the
proof.

**Kind.** clarification

**Issue.** (3.5) is written for real $x$, but the last step uses $\varphi_p'(z)/\varphi_p(z)$ at
$z\in\mathbb H$. It is Hadamard's expansion
$\varphi_p'/\varphi_p=\varphi_p'(0)+\sum_t\big(\frac1{z-t}+\frac1t\big)$, and here
$\varphi_p'(0)=0$.

**Correction.** Replace (3.5) with $\frac{\varphi_p'(z)}{\varphi_p(z)}=\sum_{t\in\mathcal
Z(\varphi_p)}\big(\frac1{z-t}+\frac1t\big)$, $z\in\C\setminus\mathcal Z(\varphi_p)$. Add "(Hadamard
factorization; the constant term $\varphi_p'(0)$ vanishes)".

**Lean.** `DifferentialEquation.HadamardPartialFractionInput` (external input; true). Now proved
from Tau Ceti: `hadamardPartialFractionInput_holds`
(`PWExtremals/Literature/HadamardPartialFraction.lean`).

**Verified.** Staging B5, CONFIRMED by reviewer B.

## NB-019a. Lemma 3.1: the contribution of one zero in one step
**Location.** Proof of Lemma 3.1, the displays from "Hence" to the last display, tex 408–416.

**Kind.** simplification

**Issue.** The paper reaches $z^2\int|\varphi_p|^p/(x-z)^2=pG_p(z)\varphi_p'(z)/\varphi_p(z)$ through
two uses of (1.2) and an intermediate display, which has the typo of NB-035. The term of one
zero $t$ can be computed directly.
- We have $\frac{x}{(x-z)(x-t)}=\frac1{z-t}\big(\frac{z}{x-z}-\frac{t}{x-t}\big)$ and
  $\frac{t|\varphi_p|^p}{x-t}=\frac{x|\varphi_p|^p}{x-t}-|\varphi_p|^p$.
- Using (1.2) once and $\int|\varphi_p|^p=\mathscr M_p$, we get
  $z^2\int\frac{x|\varphi_p(x)|^p}{(x-z)t(x-t)}\,dx=\frac{z}{t(z-t)}\big(z^2\int\frac{|\varphi_p|^p}{x-z}
  +\mathscr M_pz\big)$.
- By (3.11) this equals $G_p(z)\big(\frac1{z-t}+\frac1t\big)$.

**Correction.** Optional. Replace tex 410–416 with: "For each zero $t$, since
$\frac{x}{(x-z)(x-t)}=\frac{1}{z-t}\big(\frac{z}{x-z}-\frac{t}{x-t}\big)$ and, by
\eqref{eq:ortho1}, $\int_\R\frac{t|\varphi_p(x)|^p}{x-t}\dd x=-\mathscr M_p$, we get from
\eqref{eq:Hrep} that $z^2\int_\R\frac{x|\varphi_p(x)|^p}{(x-z)(x-t)t}\dd
x=G_p(z)\big(\frac1{z-t}+\frac1t\big)$. Summing over $t$ and using \eqref{eq:sump} at $z$, we
conclude that $z^2\int_\R\frac{|\varphi_p(x)|^p}{(x-z)^2}\dd x=pG_p(z)\frac{\varphi_p'(z)}{\varphi_p(z)}$."

**Lean.** `DifferentialEquation.ZeroTermIdentityStatement`, proved as `zeroTermIdentity` in
`PWExtremals/Proofs/DifferentialEquation.lean` (one use of (1.2), $\int|\varphi_p|^p=\mathscr M_p$
and (3.11)).

**Verified.** Implementation phase, I4 (`DifferentialEquation` implementer): proved in Lean by the
implementer (file `PWExtremals/Proofs/DifferentialEquation.lean`); not counter-reviewed.

## NB-020. Lemma 3.2: the decomposition, the constants, and zeros of either sign
**Location.** Lemma 3.2: statement, tex 423; decomposition, tex 438–446; $C_3$, tex 462–464.

**Kind.** clarification

**Issue.**
- The decomposition $G_p(\tau+\eta)=\int_{-r}^r|t|^pa(t)/(t-\eta)\,dt+R(\eta)$ silently absorbs
  the factor $\tau+\eta$, via $(\tau+\eta)/(t-\eta)=(\tau+t)/(t-\eta)-1$. So
  $a(t)=(\tau+t)^2|\varphi_p(\tau+t)/t|^p$.
- This gives $C_1=\frac{\pi}{\cos(\pi p/2)}\tau^2|\varphi_p'(\tau)|^p$ and
  $C_2=2\tau^2|\varphi_p'(\tau)|$. $a(0)>0$ needs a simple zero (Lemma 2.3).
- Since $\tau^2>0$, the lemma and its proof hold at negative zeros. The "symmetry" argument after
  (3.18) and §4 need this (NB-028, NB-030), but the statement says "Let $\tau$ be a
  positive zero".
- $C_3$ arises as $\tau\int t|\varphi_p|^p/(t-\tau)^2\,dt$. This equals the printed
  $\int t^2|\varphi_p|^p/(t-\tau)^2$ by (1.2).

**Correction.**
- Tex 423: "Let $\tau$ be a positive zero of $\varphi_p$." → "Let $\tau\ne0$ be a real zero of
  $\varphi_p$."
- Tex 440: after "where", insert "$a$ is the holomorphic extension of
  $(\tau+t)^2|\varphi_p(\tau+t)/t|^p$ (positive at $0$ because the zero is simple),".
- Optional: record $C_1$ and $C_2$, and note that $C_3$ is $\tau\int t|\varphi_p|^p/(t-\tau)^2$
  rewritten by (1.2).

**Lean.** `LocalCauchy.localConstSmall`, `localConstOne`, `LocalExpansionSmallStatement`,
`LocalExpansionOneStatement`, `LocalExpansionLargeStatement` (all stated at a real zero of either
sign).
Status: `LocalExpansionSmallStatement`, `LocalExpansionOneStatement` and
`LocalExpansionLargeStatement` are proved as `localExpansionSmall`, `localExpansionOne` and
`localExpansionLarge` (`PWExtremals/Proofs/LocalCauchy.lean`).

**Verified.** Staging B7, CONFIRMED by reviewer B. $C_1$ and $C_2$ were confirmed numerically with
a surrogate density, and $C_3=1$ at $p=2$. The "either sign" point is reviewer C's addition to
C4.

## NB-021. Lemma 3.2: the vertical limit (3.9) uses (1.2)
**Location.** Proof of Lemma 3.2 (`e:cf:local`), (3.9) `eq:vert`, tex 432–437.

**Kind.** gap

**Issue.** "we see that $\lim_{y\to0^+}G_p(\tau+iy)=0$" hides two facts:
- dominated convergence, with dominants $|x||\varphi_p|^p/|x-\tau|$ and
  $|x||\varphi_p|^p/(2|x-\tau|)$;
- the first limit $\int x|\varphi_p|^p/(x-\tau)$ vanishes only by (1.2) at $\tau$.

**Correction.** Tex 434: "we see that" → "we see, by dominated convergence and \eqref{eq:ortho1}
at $\tau$, that".

**Lean.** `LocalCauchy.VerticalLimitStatement` (takes (1.2) at $\tau$ as a hypothesis).
Status: `VerticalLimitStatement` is proved as `verticalLimit`
(`PWExtremals/Proofs/LocalCauchy.lean`).

**Verified.** Staging B6, CONFIRMED by reviewer B.

## NB-022. Lemma 3.2: the case $p>1$ also needs exponents $q\in(-1,0]$
**Location.** Proof of Lemma 3.2, the odd series (tex 453) and the case $p>1$ (tex 457–461).

**Kind.** gap

**Issue.**
- With $q=p-2k\in(-1,1]$, "as in one of the first two cases" (that is, $0<p<1$ or $p=1$) does
  not cover $q\in(-1,0]$.
- The first-case computation works verbatim for $-1<q<1$, with $A=\pi/\cos(\pi q/2)$ finite and
  $A_0=\pi$, so $q=0$ needs no separate logarithm.
- The odd series is $y^q\int_{r/y}^\infty v^q/(1+v^2)\,dv=\sum_k(-1)^kr^{q-1-2k}y^{2k+1}/(2k+1-q)$.
- The identity-theorem step is correct. A homogeneity argument is only a simplification.

**Correction.** Tex 460: "The latter integral can be be dealt with as in one of the first two
cases" → "With $q=p-2k\in(-1,1]$, the latter integral can be dealt with as in the first case when
$-1<q<1$ (the computation holds verbatim, with $A=2\int_0^\infty\frac{v^q}{1+v^2}\dd
v=\frac{\pi}{\cos(\pi q/2)}$) and as in the second case when $q=1$". Optionally display the odd
series at tex 453.

The implementer found that the symmetric forms $J_q(\eta)=2\eta\int_0^rt^q/(t^2-\eta^2)\,dt$ and
$K_q(\eta)=A_qi^{1-q}\eta^q$, with $A_q=\pi/\cos(\pi q/2)$, hold for all $-1<q<1$, $q=0$ included.
The $O(|\eta|)$ remainders need the holomorphic extension of the density $a$ (tex 440). Real
Lipschitz bounds blow up like $\log(1/\im\eta)$ under tangential approach.

Alternatively (implementer, I7), the case $p>1$ needs no polynomial division:
- by (1.2), $G_p(\tau+\eta)=(\tau+\eta)\,\eta\int x|\varphi_p|^p/((x-\tau-\eta)(x-\tau))\,dx$;
- the local density is $|t|^{p-2}\,(t\,c(\tau+t))$ with $c$ real-analytic, so the analysis of the
  case $p<1$ at the exponent $p-2>-1$ shows that the integral tends to
  $\int x|\varphi_p|^p/(x-\tau)^2$, for unrestricted approach in $\Hp$;
- this gives (3.8) with $C_3=\tau\int x|\varphi_p|^p/(x-\tau)^2=\int x^2|\varphi_p|^p/(x-\tau)^2$
  (by (1.2)).

**Lean.** `LocalCauchy.LocalJSmallStatement` ($-1<q<1$), `LocalJOneStatement`,
`LocalJDivisionStatement`, `LocalIntegralAStatement`.
Status: `LocalJSmallStatement`, `LocalJOneStatement`, `LocalJDivisionStatement` and
`LocalIntegralAStatement` are proved as `localJSmall`, `localJOne`, `localJDivision` and
`localIntegralA` (`PWExtremals/Proofs/LocalCauchy.lean`).

**Verified.** Staging B8, CONFIRMED by reviewer B, with the nuance that the separate logarithm for
$q=0$ is optional. The odd series was checked numerically ($10^{-20}$ for $q=-0.5,0.3$).
Implementation phase (`LocalCauchy` implementer), both proved in Lean by the implementer (file
`PWExtremals/Proofs/LocalCauchy.lean`); not counter-reviewed:
- I8 confirms the gap: `localJSmall`, through the folded form `localJ_eq_fold`;
- I7, the division-free route: `localExpansionLarge`.

## NB-023. Lemma 3.3: continuation of $G_p$ near $0$
**Location.** Proof of Lemma 3.3 (`u:lem:H`), tex 483.

**Kind.** clarification

**Issue.** "Since $\varphi_p^p$ has an analytic continuation" should refer to $|\varphi_p|^p$. Near
$0$ this coincides with $\varphi_p^p=\exp(p\log\varphi_p)$, because $\varphi_p>0$ there. The
continuation of the Cauchy integral is the Plemelj–Sokhotski argument, which the paper does not
spell out.

**Correction.** Tex 483: "Since $\varphi_p^p$ has an analytic continuation to a neighborhood of
the origin" → "Since $|\varphi_p|^p$ coincides near the origin with the analytic function
$\varphi_p^p=\exp(p\log\varphi_p)$".

**Lean.** `CauchyTransform.CauchyNearZeroStatement`, `SegmentContinuationStatement`,
`CauchyContinuationStatement`.
Status: `CauchyNearZeroStatement`, `SegmentContinuationStatement` and `CauchyContinuationStatement`
are proved as `cauchyNearZero`, `segmentContinuation` and `cauchyContinuation`
(`PWExtremals/Proofs/CauchyTransform.lean`).

**Verified.** Staging B11 (first point), CONFIRMED by reviewer B ("cosmetic", since $\varphi_p>0$
near $0$).

## NB-024. Lemma 3.3: a sharper constant
**Location.** Proof of Lemma 3.3, (3.10), tex 486–489.

**Kind.** simplification

**Issue.**
- The splitting is valid for every non-real $z$: $|x-z|\le|z|/2$ implies $|x|\ge|z|/2$.
- The bound $|z|^2C/(\varepsilon(1+|z|/2))\le2C|z|/\varepsilon$ gives
  $C_\varepsilon=3\mathscr M_p+2C/\varepsilon$. The paper's $4C/\varepsilon$ is valid but slack.
- Using the strict inequality $|x-z|<|z|/2$ matters only in Lean: on paper the set $\{|x|=R\}$ is
  null.

**Correction.** Optional. Tex 489: "$C_\varepsilon=3\mathscr M_p+4C/\varepsilon$" →
"$C_\varepsilon=3\mathscr M_p+2C/\varepsilon$".

**Lean.** `CauchyTransform.CauchyGrowthExplicitStatement` (constant $3\mathscr M_p+2C/\varepsilon$).
Status: `CauchyGrowthExplicitStatement` is proved as `cauchyGrowthExplicit`
(`PWExtremals/Proofs/CauchyTransform.lean`).

**Verified.** Staging B12, CONFIRMED by reviewer B.

## NB-025. Lemma 3.4: existence and normalization of $W_p$, and the boundary relations
**Location.** §3.3: definition (3.13) of $W_p$ (tex 495–500), $\theta_p$ (tex 504), and Lemma 3.4
and its proof (tex 516, 529, 532, 536–537).

**Kind.** clarification

**Issue.**
- Existence of a primitive with $W_p(z)=\log z+O(z)$ needs $W_p'-1/z$ to be bounded near $0$,
  that is, $G_p=\mathscr M_pz+O(z^2)$ inside $\mathbb H$ (Lemma 3.3).
- "(3.14) is immediate from (3.12) and our normalization": the constant of integration vanishes
  because $\log G_p-\log z\to\log\mathscr M_p$. This uses $\arg G_p,\arg z\in(0,\pi)$, so that the
  principal difference stays in $(-\pi,\pi)$.
- Tex 516: $G_p$ also continues across $0$ (Lemma 3.3). Only $W_p$ must avoid $0$.
- Tex 532: "\(\im G_p(x+i0)=\pi x^2|\varphi_p(x)|^p>0\)" is the Plemelj formula, or the Poisson
  limit of the formula for $\operatorname{Im}G_p$.
- *Guide only:*
  - Tex 504: "we may assume that $0<\theta_p(x) < \pi$" needs no choice, because
    $\operatorname{Im}G_p(x+i0)>0$.
  - Tex 536–537: the step $V_p'=-\theta_p'$ "by (3.2)" uses that $\varphi_p'/\varphi_p$ and $2/x$
    are real on $\mathbb R$.

**Correction.**
- After (3.13): "Such a primitive exists because $G_p(z)=\mathscr M_pz+O(z^2)$ in $\Hp$ (Lemma
  \ref{u:lem:H}), so that $W_p'-1/z$ is bounded near $0$."
- Tex 529: "is immediate from \eqref{eq:difflog} and our normalization of $W_p$" → "follows from
  \eqref{eq:difflog}: the constant of integration vanishes because $\log G_p(z)-\log
  z\to\log\mathscr M_p$ as $z\to0$, the arguments of $G_p$ and $z$ lying in $(0,\pi)$".
- Tex 504: "we may assume that" → "hence".
- Tex 537: add "since $\varphi_p'/\varphi_p$ and $2/x$ are real on $\R$".

**Lean.** `PowerIdentity.NormalizedPrimitiveExistsStatement`, `NormalizedPrimitiveBigOStatement`,
`LogFormulaStatement`, `powerIdentity_of_logFormula` (proved), `PrimitiveContinuationStatement`,
`BoundaryRelationStatement`.
Status: `NormalizedPrimitiveExistsStatement`, `NormalizedPrimitiveBigOStatement`,
`PrimitiveContinuationStatement`, `BoundaryRelationStatement` and `LogFormulaStatement` are proved
as `normalizedPrimitiveExists`, `IsNormalizedPrimitive.bigO`, `primitiveContinuation`,
`boundaryRelation` and `logFormula` (`PWExtremals/Proofs/PowerIdentity.lean`).

**Verified.** Staging B13 and B11 (the points at tex 516 and 532), CONFIRMED by reviewer B. The
tex 504 and 537 points are guide only (`PowerIdentity` §6); reviewer B's check of
`BoundaryRelationStatement` uses the same reality argument.

## NB-026. Lemma 3.4: the branch of $\varphi_p^p$ in (3.14)
**Location.** Lemma 3.4, (3.14) `u:eq:power-identity`, tex 514; the definition in the
introduction, tex 141.

**Kind.** clarification

**Issue.** (3.14) prints $\varphi(z)^p$, with the subscript missing. It does not fix the branch
inside the lemma, while (3.14) determines $\varphi_p$ only up to that branch (see NB-036). Tex
141 writes "$\varphi^p(0)=1$".

**Correction.**
- Tex 514: "\varphi(z)^p=" → "\varphi_p(z)^p=".
- Add after (3.14): "where $\varphi_p(z)^p\coloneqq\exp(p\log\varphi_p(z))$, with $\log\varphi_p$
  the branch on $\Hp$ that tends to $0$ as $z\to0$ (as in \eqref{eq:L-formula})".
- Tex 141: "such that $\varphi^p(0)=1$" → "such that $\varphi_p(z)^p\to1$ as $z\to0$".

**Lean.** `Interfaces.IsLogBranch`, `PowerIdentity.LogBranchExistsStatement`, `PowerIdentity`
(interface).
Status: `LogBranchExistsStatement` is proved as `logBranchExists`
(`PWExtremals/Proofs/PowerIdentity.lean`).

**Verified.** New candidate of reviewer B; not counter-reviewed.

## NB-027. "Continues analytically by Lemma 3.2" cites the wrong result
**Location.** Proof of Lemma 3.4, tex 531–532; proof of Lemma 6.2, tex 967 (the same sentence
for $H_p$).

**Kind.** error

**Issue.** Lemma 3.2 (`e:cf:local`) describes the local behaviour of $G_p$ at a zero of
$\varphi_p$. Its statement does not give continuation across intervals. What is meant is:
- for $G_p$: the decomposition argument inside its proof;
- for $H_p$ (§6.1), whose density has no zeros of $\varphi_p$: the standard continuation of a
  Cauchy integral with real-analytic density across an interval, by contour deformation.

**Correction.**
- Tex 531–532: "Hence \(G_p\) continues analytically by Lemma~\ref{e:cf:local}" → "Hence \(G_p\)
  continues analytically across each such interval, by deforming the contour of the Cauchy
  integral (as in the proof of Lemma~\ref{e:cf:local})".
- Tex 967 (Lemma 6.2), with no continuation needed (implementer, I13; formalized). Replace "Hence
  \(H_p\) continues analytically by Lemma~\ref{e:cf:local}, with" with:

  "By periodicity, $H_p(u+iy)=i\pi f(u)+\pi\int_{-1/2}^{1/2}(f(u+s)-f(u))\cot(\pi(s-iy))\dd s$, with
  $f(x)=|\sin\pi x|^p$. The right-hand side is continuous on $\C$ by dominated convergence, since
  $f$ is Hölder continuous and $|\cot(\pi(s-iy))|\le1/(2|s|)$. Hence \(H_p\) extends continuously
  to $\R$, with".

  Then:
  - $\vartheta$ is strictly increasing on each $(n,n+1)$, by the mean value theorem on horizontal
    lines.
  - Its endpoint values follow from the local expansion of $H_p$ at $0$, periodicity and
    $H_p(-x+i0)=-\overline{H_p(x+i0)}$.
  - So the description (6.4) of the arcs needs neither contour deformation nor Lemma 3.2.
  - In the statement of Lemma 6.2, the continuation claim can be kept, justified by contour
    deformation, or dropped, with $\mathcal V'=-\vartheta'<0$ replaced by "$\vartheta$ is strictly
    increasing".
  - Equivalently (I3), $\int_0^1\cot(\pi(t-z))\,dt=i$ for $z\in\Hp$.
- Alternative for tex 967 if the continuation is kept: "Hence \(H_p\) continues analytically by
  Lemma~\ref{e:cf:local}" → "Hence \(H_p\) continues analytically across each such interval by
  the same contour deformation".

**Lean.** `CauchyTransform.SegmentContinuationStatement` (generic contour-deformation statement),
`CauchyContinuationStatement`, `PeriodicMap.PeriodicBoundaryArcStatement`.
Status: `SegmentContinuationStatement` and `CauchyContinuationStatement` are proved as
`segmentContinuation` and `cauchyContinuation` (`PWExtremals/Proofs/CauchyTransform.lean`);
`PeriodicBoundaryArcStatement` is proved as `periodicBoundaryArc`
(`PWExtremals/Proofs/PeriodicBoundary.lean`).

**Verified.** Staging B11 (point "by Lemma 3.2"), CONFIRMED by reviewer B as a clarification.
New candidate of reviewer D, classed as an error. Merged here; the kind *error* is chosen because
the cited statement does not contain the claim. Implementation phase, I3 (`PeriodicMap`
implementer): the alternative for $H_p$ was proved in Lean by the implementer, as
`integral_cot_pi_mul_sub` (file `PWExtremals/Proofs/PeriodicMap.lean`) and
`periodicH_eq_boundaryForm` (file `PWExtremals/Proofs/PeriodicBoundary.lean`); not
counter-reviewed. Implementation phase, I13 (`PeriodicBoundary` implementer): the full boundary
description of Lemma 6.2 without continuation (continuity of `boundaryForm`, monotonicity of
$\vartheta$, endpoint values) was proved in Lean by the implementer (file
`PWExtremals/Proofs/PeriodicBoundary.lean`); not counter-reviewed.

## NB-028. "By symmetry" before Lemma 3.5 cannot mean evenness
**Location.** §3.3, the paragraph after (3.18), tex 550.

**Kind.** clarification

**Issue.** For $0<p<1$, evenness of $\varphi_p$ is not available before §4. "By symmetry" must
mean the same computation on the negative axis:
- $\arg x=\pi$ there, and Lemma 3.2 holds at the negative zeros (NB-020);
- this gives $V_p+\theta_p=\pi(2+pn)$ on $(\tau_{-n-1},\tau_{-n})$;
- from this, $V^\pm(\tau_{-n})=\pi-V^\mp(\tau_n)$ for $n\ge0$, and the image of
  $(\tau_{-n-1},\tau_{-n})$ is the reflection in $v=\pi/2$ of the arc of $(\tau_n,\tau_{n+1})$,
  with parameter $\pi-\theta_p$.

**Correction.** Tex 550: "Then, by symmetry and \eqref{eq:aroundzero}," → "The computation of
Lemma~\ref{lem:thetaV} below, carried out on the negative axis (where $\arg x=\pi$, and
Lemma~\ref{e:cf:local} applies at the negative zeros), gives
$V_p+\theta_p=\pi(2+pn)$ on $(\tau_{-n-1},\tau_{-n})$. Hence, by \eqref{eq:aroundzero},". After
"in the horizontal line $v=\frac{\pi}{2}$", add "(with parameter $\pi-\theta_p$)".

**Lean.** `PowerIdentity.NegativeIntervalStatement`, `ZeroImWLimitStatement`,
`BoundaryCurveStatement`.
Status: `NegativeIntervalStatement`, `ZeroImWLimitStatement` and `BoundaryCurveStatement` are proved
as `negativeInterval`, `zeroImWLimit` and `boundaryCurve` (`PWExtremals/Proofs/PowerIdentity.lean`).

**Verified.** Staging B10 = C4, CONFIRMED by reviewers B and C. Both recomputed
$V=\pi(2+pn)-\theta_p$ and the reflection.

## NB-029. Lemma 3.5: the one-line proof omits the argument bookkeeping
**Location.** Proof of Lemma 3.5 (`lem:thetaV`), tex 561–563.

**Kind.** gap

**Issue.** The formula for $V^+(\tau_n)$ needs two ingredients:
- $\operatorname{Im}\log\varphi_p(x+i0)=-n\pi$ on $(\tau_n,\tau_{n+1})$, from simple zeros and
  the branch with $\log\varphi_p(0)=0$;
- the logarithmic form of (3.14), which the paper writes only in §4 as (4.3).

Together they give $V_p+\theta_p=-\pi np$ on $(\tau_n,\tau_{n+1})$, for every $p>0$.

**Correction.** Replace the second sentence of the proof (tex 562) with: "On $(\tau_n,\tau_{n+1})$
we have $\im\log\varphi_p(x+i0)=-n\pi$, since the zeros are simple and $\log\varphi_p(0)=0$.
Taking imaginary parts in the logarithmic form $W_p=\log\mathscr M_p+2\log z+p\log\varphi_p-\log
G_p$ of \eqref{u:eq:power-identity} gives $V_p+\theta_p=-\pi np$ there. Hence
$V^+(\tau_n)=-\pi np-\theta^+(\tau_n)$, and \eqref{eq:boundary1}–\eqref{eq:boundary2} follow."

**Lean.** `PowerIdentity.PositiveIntervalStatement`, `ZeroArgLimitStatement`, `vPlus`.
Status: `PositiveIntervalStatement` and `ZeroArgLimitStatement` are proved as `positiveInterval` and
`zeroArgLimit` (`PWExtremals/Proofs/PowerIdentity.lean`).

**Verified.** Staging B9, CONFIRMED by reviewer B. Reviewer B re-derived it: across a simple zero
$p\arg\varphi$ jumps by $p\pi$ and $\arg G_p$ by $\pi\min(1,p)$.

## NB-030. For $0<p<1$ the zeros are mapped to the corners of $\partial\Delta_p$
**Location.** After Lemma 3.5, tex 563–564. It is used implicitly in Theorem 3.6 (tex 666) and in
§4 (tex 701).

**Kind.** gap

**Issue.**
- The text describes $W_p$ only on the open intervals between zeros. Two later steps need the
  limit of $W_p$ (or $\Psi_p$) at a real zero, for unrestricted approach in $\mathbb H$:
  - the corners are counted among the boundary values (Theorem 3.6);
  - "$T$ fixes $\infty$" (§4, NB-037) uses that $\widetilde\Psi_p$ has a finite limit at
    every real $x\ne0$, the zeros included.
- This is where $p<1$ enters.
- One-sided limits of $V_p$ along $\mathbb R$ are not enough.

**Correction.** Insert after Lemma 3.5: "For $0<p<1$, \eqref{eq:smallp} gives
$|G_p(\tau+\eta)|\ge c|\eta|^p$ near every nonzero real zero $\tau$, so
$|W_p'(\tau+\eta)|=\mathscr M_p/|G_p(\tau+\eta)|\le C|\eta|^{-p}$ is integrable, and $W_p$
extends continuously to $\tau$. In particular $W_p(z)\to\log\frac{\mathscr
M_p}{\pi}+\log\cos\frac{\pi p}{2}+iV^+(\tau_n)$ as $z\to\tau_n$ in $\Hp$, where $V^+(\tau_n)=
V^-(\tau_n)$ when $p<1$: the zeros are mapped to the corners of $\partial\Delta_p$."

**Lean.**
- `PowerIdentity.ZeroLimitExistsStatement` and `ZeroCornerLimitStatement` are proved as
  `zeroLimitExists` and `zeroCornerLimit` (`PWExtremals/Proofs/PowerIdentity.lean`).
- `ConformalImage.ZeroCornerLimitStatement.tendsto_shiftedMap` and
  `Uniqueness.boundaryExtension_of_boundaryArc` connect them to `BoundaryExtensionStatement`.

**Verified.** New candidate, proposed independently by reviewers B and C; not counter-reviewed.
The proof plan is in review B, R1 (moderate, formalizable now).

## NB-031. The profile of $S_n^+$
**Location.** §3.3, definition of $S_n^+$, tex 567.

**Kind.** error

**Issue.** Put $s=v+\pi(1+pn)\in(0,\pi)$ on the strip of $S_n^+$. The printed profile
$\log\sin(\pi(1+pn)-v)$ is then $\log\sin(2\pi pn-s)=\log(-\sin(s-2\pi pn))$.
- It is undefined (negative argument) for $n=0$ and every $v\in(-\pi,0)$, so the printed $S_0^+$
  is empty.
- It contradicts (3.17)–(3.18) with Lemma 3.5, which give $v=-\pi pn-\theta$.
- It is not the reflection in $v=\pi/2$ of the (correct) $S_n^-$.

The correct profile is $\log\sin(v+\pi(1+pn))=\log\sin(-\pi pn-v)$.

**Correction.** Tex 567: "u\le \log \sin(\pi(1+pn)-v)" → "u\le \log \sin(v+\pi(1+pn))".

**Lean.** `Objects.pocketPlus` (corrected profile); `ImageDomain.arcPoint_mem_pocketPlus`,
`mem_pocketMinus_iff`.

**Verified.** Lead's observation and staging C1, CONFIRMED by reviewer C. At $p=2$ the complement
of $\Psi_2(\mathbb H)$ is exactly $\bigcup_kS_k^+$ with the corrected profile, and
$\Psi_2(x+i0)$ satisfies $u=\log\sin(v+\pi(1+2n))$ to 6 digits (review C, `p2.py`).

## NB-032. Theorem 3.6: the inclusion $\Psi_p(\mathbb H)\subseteq\Delta_p$ is not shown
**Location.** After Theorem 3.6 (`e:cf:onto`), tex 666. The same gap occurs for $\Upsilon_p$ in
§6.1; see NB-060.

**Kind.** gap

**Issue.**
- "The preceding discussion shows that $\Psi_p$ maps $\mathbb H$ into $\Delta_p$." The discussion
  (tex 539–566) only identifies boundary values on intervals.
- Lemma 3.7 assumes $F(\mathbb H)\subseteq D$, and boundary data alone do not give it:
  $z\mapsto z^2$ maps $\mathbb H$ onto $\mathbb C\setminus[0,\infty)$, with boundary values on
  $\partial\mathbb H$, and meets $\mathbb H$.
- The repair also needs the converse boundary correspondence: every point of $\partial\Delta_p$
  is a cluster value of $\Psi_p$ at a real point.

**Correction.** Tex 666: replace "The preceding discussion shows that $\Psi_p$ maps $\mathbb H$
into $\Delta_p$." with:

"The preceding discussion shows that every point of $\partial\Delta_p$ is a boundary value of
$\Psi_p$ at a real point or, at a corner, a limit of such boundary values. The arcs are traversed
completely, since $\theta_p$ is continuous and increasing between $\theta^+(\tau_n)$ and
$\theta^-(\tau_{n+1})$. An injective holomorphic map, being open, does not attain its boundary
cluster values, so $\Psi_p(\Hp)\cap\partial\Delta_p=\emptyset$. Since $\Psi_p(\Hp)$ is connected
and contains the points $\Psi_p(i\varepsilon)$, which lie in the strip $0<v<\pi\subset\Delta_p$
for small $\varepsilon$, we get $\Psi_p(\Hp)\subseteq\Delta_p$."

**Lean.** `ConformalImage.FrontierClusterStatement`; `notMem_image_of_mapClusterPt`,
`mapsTo_imageDomain`, `conformalImage_of_boundary` (proved).
Status: `FrontierClusterStatement` is proved as `frontierCluster_of_boundaryArc`
(`PWExtremals/Proofs/ConformalImage.lean`).

**Verified.** Staging C2, CONFIRMED by reviewer C (who added the converse-correspondence point).
The counterexample is from the `BoundarySurjectivity` guide.

## NB-033. Hypotheses of Lemma 3.7 for $\Delta_p$, and the arcs on $\partial\Delta_p$
**Location.** Text after Theorem 3.6, tex 666–667.

**Kind.** clarification

**Issue.**
- Lemma 3.7 is applied to $D=\Delta_p$. This needs $\Delta_p$ open, simply connected and $\ne\mathbb
  C$, and the paper does not say why. These facts are easy:
  - openness: the pockets form a locally finite family of closed sets;
  - simple connectivity: $\Delta_p+t\subseteq\Delta_p$ for $t\ge0$ and $\Delta_p$ contains the
    right half-plane, so $\Delta_p$ is contractible.
- "Every point $x$ … is mapped to a finite point of $\partial\Delta_p$" also needs, for $p<1$,
  that the arcs (3.17)–(3.18) are not covered by the neighbouring pockets. This holds by the strict
  inequality $|\theta'-\pi/2|>|\theta-\pi/2|$ at equal heights.

**Correction.** Add before Lemma 3.7: "Here $\Delta_p$ is open, since the pockets form a locally
finite family of closed sets. It is simply connected, since $\Delta_p+t\subseteq\Delta_p$ for
$t\ge0$ and $\Delta_p$ contains the right half-plane. And $\Delta_p\ne\C$. For $p<1$ the arcs
\eqref{eq:boundary1}–\eqref{eq:boundary2} are not covered by the neighbouring pockets, so they lie
on $\partial\Delta_p$."

**Lean.** `ImageDomain.isOpen_imageDomain`, `isSimplyConnected_imageDomain`,
`imageDomain_ne_univ`, `arcPoint_mem_frontier`, `reflectHalf_arcPoint_mem_frontier`,
`corner_mem_frontier` (proved).

**Verified.** Staging C8, CONFIRMED by reviewer C but reclassified from gap to clarification. The
arc point is from the `ImageDomain` and `ConformalImage` guides.

## NB-034. Lemma 3.7: details of the proof
**Location.** Proof of Lemma 3.7 (`lem:boundary-surjectivity`), tex 671–689.

**Kind.** clarification

**Issue.** The argument is correct; the following points are implicit.
- (i) The normalization $f(0)=0$ means choosing $R$ with $R(F(T(0)))=0$.
- (ii) "Inner" needs only $|f(re^{i\theta})|\to1$ for a.e. $\theta$. This follows from the
  hypothesis because the Cayley map preserves null sets and $R$ is proper.
- (iii) $\sum_{n\ge1}|a_n|^2=1$ follows from Parseval on circles and dominated convergence
  ($|f|<1$). No Hardy-space theory is needed.
- (iv) The area formula is used for a univalent map, so area is counted without multiplicity. The
  paper's term "area formula" is the right one.
- (v) $D\ne\mathbb C$ is used for the existence of $R$.
- Unreached boundary points of $D$ play no role.

**Correction.** Optional additions:
- Tex 679: "for almost every \(\theta\)" → "for almost every \(\theta\) (the Cayley map $T$ maps
  null sets to null sets)".
- After "\sum_{n\ge1}|a_n|^2=1": "(by Parseval's identity on the circles $|z|=r$ and dominated
  convergence)".

**Lean.** `BoundarySurjectivity.BoundarySurjectivityStatement`, `RiemannMappingInput`,
`UnimodularParsevalInput`, `AreaInequalityInput`.
Status: `BoundarySurjectivityStatement` is proved as `boundarySurjectivity`
(`PWExtremals/Proofs/BoundarySurjectivity.lean`). `RiemannMappingInput` is now proved from Tau
Ceti: `riemannMappingInput_holds` (`PWExtremals/Literature/RiemannMapping.lean`).
`UnimodularParsevalInput` and `AreaInequalityInput` are proved: `unimodularParsevalInput_holds`
(`PWExtremals/Literature/UnimodularParseval.lean`) and `areaInequalityInput_holds`
(`PWExtremals/Literature/AreaInequality.lean`, with Tau Ceti's area formula).

**Verified.** Staging C7, CONFIRMED by reviewer C.

## NB-035. Typos in §3
**Location.** §3: tex 411, 416, 460, 543, 638 and 651.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 411 (proof of Lemma 3.1): the left side lacks $z^2$. In
  `\[ \int_\R\frac{|\varphi_p(x)|^p}{(x-z)^2}\dd x = p z \sum`, insert `z^2` before `\int_\R`.
  The right side is correct, via $zx^2-z^2x=zx(x-z)$ and $\int x|\varphi_p|^p/(t(x-t))=0$ (1.2).
- Tex 416: "p H(z)" → "p G_p(z)".
- Tex 543, (3.16): "\theta^-(0)=V^+(0)=\pi" → "\theta^-(0)=V^-(0)=\pi". Since $W_p=\log z+o(1)$,
  $V_p\to\pi$ only as $x\to0^-$.
- Tex 638, legend of Figure 1: "complement of $D_p$" → "complement of $\Delta_p$".
- Tex 651: "the main theorem concerning the conformal map $L$" → "… the conformal map $\Psi_p$".
- *Not reviewed (noticed while compiling):* tex 460, "can be be dealt" → "can be dealt" (also
  covered by the rewrite in NB-022).

**Lean.** Not applicable.

**Verified.**
- B1, B2 and B3: staging, CONFIRMED by reviewer B. B1 was checked numerically through
  `ZeroTermIdentityStatement` at $p=2$.
- C9 (tex 543, 638, 651): CONFIRMED by reviewer C.
- The tex 460 item is not reviewed.

## NB-036. From $W_p=\widetilde W_p$ to $\varphi_p=\widetilde\varphi_p$
**Location.** §4, proof of Theorem 1.1 for $0<p<1$, tex 698–699.

**Kind.** clarification

**Issue.** "then $G_p=\widetilde G_p$ by construction, and so $\varphi_p=\widetilde\varphi_p$ by
(3.14)" uses two things:
- $\mathscr M_p\ne0$, to recover $G_p=\mathscr M_p/W_p'$;
- the fact that (3.14) determines $\varphi_p$ only up to the branch of $\varphi_p^p$.

**Correction.** Tex 698–699: replace "then $G_p=\tilde{G}_p$ by construction, and so
$\varphi_p=\tilde{\varphi}_p$ by \eqref{u:eq:power-identity}" with "then
$G_p=\mathscr M_p/W_p'=\tilde G_p$ (as $\mathscr M_p\ne0$), so \eqref{u:eq:power-identity} gives
$e^{p\log\varphi_p}=e^{p\log\tilde\varphi_p}$ on $\Hp$. Since
$p(\log\varphi_p-\log\tilde\varphi_p)$ is continuous on $\Hp$, takes values in $2\pi i\Z$ and tends
to $0$ at $0$, it vanishes. Thus $\varphi_p=\tilde\varphi_p$ on $\Hp$, hence everywhere."

**Lean.** `Uniqueness.eq_of_eqOn_normalizedPrimitive` (proved).

**Verified.** New candidate of reviewer C (from the `Uniqueness` guide); not counter-reviewed.
The Lean proof follows this argument.

## NB-037. "$T$ fixes $\infty$" is not proved
**Location.** §4, proof of Theorem 1.1, tex 701.

**Kind.** gap

**Issue.**
- "We see that $T$ fixes $\infty$ because $W_p(x)\to\infty$ when $x\to\infty$" is not a proof.
- The normalization at $0$ cannot replace it: $T(z)=z/(1+\kappa z)$ ($\kappa\in\mathbb R$) is an
  automorphism of $\mathbb H$ with $T(0)=0$, $T'(0)=1$, and $W\circ T=\log z+O(z)$.
- The modulus statement "$W_p(x)\to\infty$" cannot exclude $T^{-1}(\infty)=0$ either, because
  $|\widetilde W_p(z)|\to\infty$ as $z\to0$ too (with $\operatorname{Re}\to-\infty$).
- What separates $0$ from $\infty$ is the imaginary part:
  - $\operatorname{Im}\widetilde W_p=\arg z+o(1)$ stays bounded near $0$;
  - $\operatorname{Im}W_p$ is unbounded below near $\infty$.
- The paper also uses implicitly that $T$ is a bijection of $\mathbb H$ (not just a self-map), and
  the classification $\operatorname{Aut}\mathbb H=PSL_2(\mathbb R)$.

**Correction.** Replace the sentence at tex 701, from "We see that $T$ fixes $\infty$" up to "$b$
real", with (sketch; this is the argument proved in Lean):

"Since $W_p$ and $\tilde W_p$ map $\Hp$ conformally onto the same domain, $T$ is an automorphism
of $\Hp$, so $T(z)=(az+b)/(cz+d)$ with real coefficients and $ad-bc>0$. Suppose $c\ne0$, and put
$x^*=-d/c=T^{-1}(\infty)$. For $0<p<1$, $\tilde\Psi_p$ extends continuously to every real $x\ne0$,
zeros included (see NB-030), and $\im\tilde\Psi_p(z)=\arg z+O(1)$ near $0$. So
$\im\tilde\Psi_p$ is bounded below near $x^*$. On the other hand, $\im\Psi_p$ is unbounded below
near $\infty$: $\Delta_p$ contains the right half-plane, and $\im\Psi_p$ is bounded below on
bounded parts of $\Hp$. This contradicts $\tilde\Psi_p=\Psi_p\circ T$. Hence $c=0$, and
$T(z)=az+b$ with $a>0$ and $b$ real."

The rest is as in the paper: $b=0$ because $\re\tilde\Psi_p(i\varepsilon)\to-\infty$ while $\Psi_p$
is bounded near $b\ne0$; then $a=1$ from the normalization.

**Lean.**
- `Uniqueness.ConformalEquivalenceInput` (literature input), now proved from Tau Ceti:
  `conformalEquivalenceInput_holds` (`PWExtremals/Literature/ConformalEquivalence.lean`).
- `exists_eventually_le_im`, `exists_norm_gt_im_lt`, `tendsto_re_shiftedMap_I_mul` and
  `eqOn_of_conformalImage` are proved.
- `BoundaryExtensionStatement` is proved as `boundaryExtension_of_boundaryArc`
  (`PWExtremals/Uniqueness.lean`), from `BoundaryArcStatement` and
  `PowerIdentity.ZeroLimitExistsStatement` (NB-030).
- The proof of Theorem 1.1 is assembled in `theorem11_of_literature`
  (`PWExtremals/Proofs/Theorem11.lean`).

**Verified.** Staging C3, CONFIRMED by reviewer C as a gap in rigor (not an error), checked line by
line. The modulus point and $\operatorname{Aut}\mathbb H$ are the reviewer's additions.

## NB-038. The coefficient $i\pi$ in (4.2)
**Location.** §4, (4.2) `eq:origin-symmetry`, tex 710–712.

**Kind.** clarification

**Issue.**
- By Plemelj, $\int|\varphi_p|^p/(x-z)\to\mathrm{PV}\!\int|\varphi_p|^p/x+i\pi|\varphi_p(0)|^p$
  as $z\to0$ in $\mathbb H$. So the coefficient is $i\pi|\varphi_p(0)|^p$ plus a principal value.
- The principal value vanishes by evenness, established two lines earlier (tex 705), not by
  $\varphi_p(0)=1$ alone.
- The $O(z^3)$ needs the continuation of Lemma 3.3.

**Correction.** Tex 710: "Moreover, since \(\varphi(0)=1\), we get" → "Moreover, since
$\varphi_p(0)=1$ and $\varphi_p$ is even (so that the principal value
$\mathrm{PV}\!\int|\varphi_p|^p/x$ vanishes), we get".

**Lean.** `Uniqueness.CauchyGExpansionStatement`, proved as `cauchyGExpansion`
(`PWExtremals/Proofs/Uniqueness.lean`).

**Verified.** Staging C5, CONFIRMED by reviewer C. Check at $p=2$:
$G_2=z+i\pi z^2+O(z^3)$.

## NB-039. (4.4) follows directly from (4.2)
**Location.** §4, (4.2)–(4.4), tex 712–724.

**Kind.** simplification

**Issue.**
- (4.4), $\operatorname{Im}\Psi_p(iy)=\pi/2$, follows at once from the third identity of (4.2) at
  $z=iy$, where $-\bar z=z$. The paired product (4.1) and the positivity of $\log\varphi_p$ on
  $i\mathbb R_+$ are not needed.
- The third identity of (4.2) needs no use of (4.3): $\overline{\Psi_p(-\bar z)}+i\pi$ is another
  primitive of $\mathscr M_p/G_p$ with the same normalization at $0$.
- The paper's own route to (4.4) through (4.3) also needs $\arg G_p(iy)=\pi/2$, which comes from
  (4.2). So (4.2) is used anyway.

**Correction.** Optional. Replace "A further consequence of \eqref{eq:paired-product} is that …
and so" (tex 721) with "Setting $z=iy$ in the last identity of \eqref{eq:origin-symmetry}, we
get".

**Lean.** `Uniqueness.cauchyG_neg_conj`, `normalizedPrimitive_neg_conj`, `shiftedMap_neg_conj`,
`im_shiftedMap_I_mul` (proved, without (4.1) and (4.3)).

**Verified.** Staging C6, CONFIRMED by reviewer C. Both simplifications are proved in Lean.

## NB-040. $\Psi_p$ maps the first quadrant onto $\Delta_p\cap\{v<\pi/2\}$
**Location.** §4, tex 725–726.

**Kind.** clarification

**Issue.** "Thus $\Psi_p$ maps the first quadrant onto $\Delta_p\cap\{v<\pi/2\}$" also uses two
facts:
- $\operatorname{Im}\Psi_p=\pi/2$ only on the imaginary axis, by (4.2) and injectivity;
- some point of the quadrant has $v<\pi/2$, for instance near $0$.

**Correction.** Tex 725: "Thus" → "Since, by \eqref{eq:origin-symmetry} and injectivity,
$\im\Psi_p(z)=\pi/2$ only on the imaginary axis, and $\im\Psi_p<\pi/2$ near $0^+$,".

**Lean.** `Uniqueness.FirstQuadrantStatement`, `firstQuadrant_of_conformalImage` (proved).

**Verified.** Guide only (`Uniqueness` §6); not separately verdicted. The Lean theorem was checked
by reviewer C.

## NB-041. Typo in §4
**Location.** §4, tex 697.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.** "its associated Hilbert transform $\tilde{G}_p$" → "its associated
Cauchy transform $\tilde{G}_p$". $\widetilde G_p$ is a regularized Cauchy transform.

**Lean.** Not applicable.

**Verified.** Staging C9, CONFIRMED by reviewer C.

## NB-042. Lemma 5.1: a sandwich without Fubini, and its range
**Location.** Proof of Lemma 5.1, (5.2) `e:env:sandwich` and the reduction to (5.3), tex 738–751.

**Kind.** simplification

**Issue.**
- For $0<s\le1$, $e^x\ge1+x$ gives $s^p(q-p)\log s\le s^q-s^p\le s^q(q-p)\log s$, for either
  sign of $q-p$.
- Inserted in (5.2), this puts $(\mathscr M_q-\mathscr M_p)/(q-p)$ between
  $\int|\varphi_q|^p\log|\varphi_q|$ and $\int|\varphi_p|^q\log|\varphi_p|$. No Fubini, no
  integral identity, and no hidden monotonicity of $r\mapsto s^r\log s$ are needed. The phrase
  "Taking into account that $|\varphi_q|\le1$" at tex 751 hides that monotonicity.
- In either route, (5.2) needs $\varphi_q\in L^p$ and $\varphi_p\in L^q$. By the $L^q$ statement
  of tex 754–758, this holds for $p/2<q<2p$, and the text should say so before (5.2).

**Correction.**
- Optional: replace tex 743–751 with the two-sided bound above.
- In any case, add before (5.2): "(for $p/2<q<2p$, so that $\varphi_q\in L^p$ and
  $\varphi_p\in L^q$; see below)".

**Lean.** `MassDerivative.rpow_mul_log_le_rpow_sub_rpow`, `rpow_sub_rpow_le_rpow_mul_log`,
`sandwich` (proved).

**Verified.** Staging F8, CONFIRMED by reviewer F (power bounds proved in Lean; the range is
right).

## NB-043. Lemma 5.1: the Phragmén–Lindelöf bound and the use of Theorem 1.1
**Location.** Proof of Lemma 5.1, tex 759–761.

**Kind.** clarification

**Issue.**
- "$|\varphi_q(z)|\le e^{\pi|\operatorname{Im}z|}$" uses $|\varphi_q|\le1$ on $\mathbb R$ and the
  Phragmén–Lindelöf bound for functions of exponential type $\pi$ bounded on $\mathbb R$.
- The identification of the limit of a subsequence with $\varphi_p$ uses Theorem 1.1. This is fine,
  since §4 precedes §5, but it should be said.

**Correction.**
- Tex 759: "By the bound $|\varphi_q(z)|\le e^{\pi|\im z|}$" → "By the bound $|\varphi_q(z)|\le
  e^{\pi|\im z|}$, which follows from $|\varphi_q|\le1$ on $\R$ by the Phragmén–Lindelöf principle
  \cite{Levin}".
- Tex 761: "and thus equals to $\varphi_p$" → "and thus equals $\varphi_p$ by
  Theorem~\ref{thm:uniqueness}".
- Refinement (implementer, I12): only the identification $\varphi_q\to\varphi_p$ needs Theorem 1.1.
  The inequality $\liminf\mathscr M_q\ge\mathscr M_p$ follows from Montel and Fatou without it,
  since any locally uniform limit is admissible. At tex 761, after "gives the reverse inequality
  $\mathscr M_p\le\liminf_{q\to p}\mathscr M_q$", add "(any such limit is admissible, so this needs
  no uniqueness)".

**Lean.**
- `CorrectionLimit.UpperGrowthStatement` (the Phragmén–Lindelöf bound) is proved as
  `upperGrowth` (`PWExtremals/Proofs/CorrectionLimit.lean`), from Mathlib's
  `PhragmenLindelof.right_half_plane_of_bounded_on_real`. It replaced the former external input
  ExpTypeBoundInput, as reviewer D proposed.
- `MontelInput` (literature input), now proved from Tau Ceti: `montelInput_holds`
  (`PWExtremals/Literature/Montel.lean`).
- `ExtremalContinuityOfInputsStatement` is proved as `extremalContinuityOfInputs`
  (`PWExtremals/Proofs/MassDerivative.lean`).
- `Interfaces.UniqueExtremal`.

**Verified.** New candidate of reviewer F (also in the `MassDerivative` guide); not
counter-reviewed. Book locators for Phragmén–Lindelöf are unverified (review F, §1).
Implementation phase, I12 (`MassDerivative` implementer): proved in Lean by the implementer, as
`extremalContinuityOfInputs` (file `PWExtremals/Proofs/MassDerivative.lean`). There, lower
semicontinuity of $\mathscr M$ is obtained without uniqueness.

## NB-044. Lemma 5.1: continuity of the derivative and the majorant for (5.3)
**Location.** Lemma 5.1 (`e:env:derivative`), statement (tex 731) and last sentence of the proof
(tex 761).

**Kind.** gap

**Issue.**
- The proof gives differentiability with formula (5.1). It does not address the continuity of
  $p\mapsto\int|\varphi_p|^p\log|\varphi_p|$ (exponent and function both vary), which is needed
  for $C^1$.
- The cited "Lemma~\ref{u:eq:peetre}" points to an equation label, (2.2). The PDF prints "Lemma
  2.2" correctly only because (2.2) and Lemma 2.2 share the number.
- The pointwise bounds (2.2) and (2.5) give no integrable majorant for $|\varphi_q|^p\log|\varphi_q|$:
  $|\varphi_q|^q\le C/(1+|x|)$ gives $(1+|x|)^{-p/q}$, which is not integrable when $q\ge p$.
- What is needed is Lemma 2.1 with a constant uniform for $q$ near $p$ (see NB-009),
  followed by the dyadic Hölder estimate of tex 754–758.

**Correction.** (sketch) Replace "That, in conjunction with Lemma~\ref{u:eq:peetre}, yields
\eqref{eq:left}." with:

"By Lemma~\ref{u:lem:tail}, whose constant is bounded for $q$ in a compact neighbourhood of $p$,
and the dyadic Hölder estimate above applied to $\varphi_q$, the functions
$|\varphi_q|^p\log|\varphi_q|$ have uniformly small tails. Together with the locally uniform
convergence, this yields \eqref{eq:left}. The same argument with the exponent also varying (the
map $(s,r)\mapsto s^r\log s$ is jointly continuous on $[0,1]\times(0,\infty)$) shows that
$p\mapsto\int_\R|\varphi_p|^p\log|\varphi_p|$ is continuous. Hence $\mathscr M_p\in C^1$."

If the original sentence is kept, at least replace `Lemma~\ref{u:eq:peetre}` with
`Lemma~\ref{u:lem:local}`.

The implementer's route (I11), which makes the uniformity explicit:
- Replace the dyadic Hölder estimate (tex 754–758) by the pointwise splitting
  $s^b\le\mu^{b-a}s^a+\mu^b$ on each shell $\{2^kR\le|x|<2^{k+1}R\}$, with
  $\mu=(2^kR)^{-2/p}$.
- With Lemma 2.1, this gives $\int_{|x|\ge R}|\varphi|^b\lesssim R^{1-2b/p}$ directly.
- With the fixed exponent $s_0=4p/5$ and
  $|\varphi_q|^r|\log|\varphi_q||\le(10/p)|\varphi_q|^{s_0}$, the tails are uniform for $(q,r)$
  near $(p,p)$.
- This gives both (5.3) and the continuity of $p\mapsto\int|\varphi_p|^p\log|\varphi_p|$.

**Lean.** `MassDerivative.ExponentRegularityStatement`, `massDerivative_of_exponentRegularity` and
`contDiffOn_one_of_hasDerivAt` (proved); `TailEstimate.TailEstimateUniformStatement`.
Status: `TailEstimateUniformStatement` is proved as `tailEstimateUniform`
(`PWExtremals/TailEstimate.lean`); `ExponentRegularityStatement` is proved as `exponentRegularity`
(`PWExtremals/Proofs/MassDerivative.lean`).

**Verified.** Staging F7, CONFIRMED by reviewer F. Staging A6 (the label), CONFIRMED by reviewer
A. The lead noted the same label. The F7 correction replaces the reference, which settles A6.
Implementation phase, I11 (`MassDerivative` implementer): the uniform-tail argument was proved in
Lean by the implementer, as `MassDerivativeAux.lintegral_tail_le` and `exponentRegularity` (file
`PWExtremals/Proofs/MassDerivative.lean`, conditional on `TailEstimateUniformStatement`). It is
not counter-reviewed. The sketch is therefore now backed by a formal proof.

## NB-045. §5.2: the bound $\operatorname{Im}G_p(x+i0)\le C$ comes from §7.1, not Theorem 1.4
**Location.** §5.2, tex 774.

**Kind.** clarification

**Issue.**
- What is used is $\operatorname{Im}G_p(x+i0)=\pi x^2|\varphi_p(x)|^p$ and $\sup_xx^2|\varphi_p(x)|^p
  <\infty$.
- Theorem 1.4 (zero locations) does not give this without an extra product estimate.
- The amplitude formula of §7.1 gives it directly: $x^2|\varphi_p(x)|^p=\alpha_p^p|\sin\pi\varrho_p
  (x)|^p/\varrho_p'(x)\le2\alpha_p^p$ for large $x$, since $\varrho_p'(x)=1+O(x^{-2})$ by Lemma
  6.5.
- There is no circularity: §§6–7 use only Lemma 5.2 from §5.

**Correction.** Tex 774: "By Theorem~\ref{thm:radius}, $|\im G_p(x+i0)|\le C$." → "By the
representation of $\varphi_p$ in Section~\ref{sec:fourier} (and $|\varphi_p|\le1$),
$\im G_p(x+i0)=\pi x^2|\varphi_p(x)|^p\le C$. (Sections~\ref{sec:phase} and \ref{sec:fourier} use
only Lemma~\ref{e:lem:correction} from this section.)"

**Lean.** `Interfaces.EnvelopeBound` is supplied by
`Amplitudes.envelopeBound_of_realAmplitude`, from `RealAmplitudeStatement`. That statement was strengthened to $\varrho'>1/2$ (review E, RC1) and is
proved as `realAmplitude` (`PWExtremals/Proofs/Amplitudes.lean`).

**Verified.** Staging F6 (first half), CONFIRMED by reviewer F. Also a new candidate of reviewer
E; the two reviewers reached it independently.

## NB-046. §5.2: the claim $F\in H^2$ is not justified
**Location.** §5.2, tex 774–777 (the definition of $F$ and (5.4) `eq:Poisson`).

**Kind.** gap

**Issue.** "$G_p(x+i0)$ is BMO and $|\log\varphi_p(z)|\le C|z|$ away from the zeros, so $F\in
H^2$" does not control the logarithmic singularities of $\log\varphi_p$ near the real zeros
uniformly in $n$.

**Correction.** Replace the BMO sketch by the following argument (complete; proved in Lean).
$|F|$ is even in $x$. For $\operatorname{Re}z>K$, inside $\Omega_p$, Lemma 6.5 and the logarithm of
the amplitude identity of §7.1 give $G_p$ bounded and
$|\log\varphi_p|\le C(1+|z|)+|\log|1-e^{2\pi i\varrho_p}||$; the last term is square-integrable on
horizontal unit intervals uniformly in the height (substitute $u=\operatorname{Re}\varrho_p(x+iy)$,
$u'\ge\frac12$). For $0\le\operatorname{Re}z\le K$, (3.5) gives
$\operatorname{Im}(\varphi_p'/\varphi_p)\le0$ on $\mathbb H$, so $\operatorname{Im}\log\varphi_p$ is
monotone in $x$, $\log|\varphi_p(x)|\le\log|\varphi_p(x+iy)|\le\pi y$, and $\log^2|\varphi_p|$ is
locally integrable. This needs a forward reference to §6 and evenness (Theorem 1.1); there is no
circularity, since §§6–7 use only Lemma 5.2. (The earlier proposal via $F(\cdot+i\varepsilon)$ and
the M. Riesz theorem is superseded.)

**Lean.** `Monotonicity.CorrectionInHardyStatement` is proved, from the literature inputs of
§§2–6 and Schwarz reflection, as `correctionInHardy` (`PWExtremals/Proofs/CorrectionInHardy.lean`,
with `CorrectionInHardyStrip`, `CorrectionInHardyLogSin`). Its statement is true; several of its
hypotheses (the boundary function $g$, `EnvelopeBound`, `BoundedImaginaryPartInput`) are not used.
With it, Theorem 1.2 is `theorem12_of_literature_only` (`PWExtremals/Proofs/Theorem12.lean`),
conditional only on literature inputs.

**Verified.** Staging F6 (second half), CONFIRMED by reviewer F (with the nuance above). The
correction above is proved in Lean by the implementer; not counter-reviewed as prose.

## NB-046a. $G_p$ is bounded for large $|\operatorname{Re}z|$

**Location.** §5.2, tex 774.
**Kind.** simplification
**Issue.** The text derives control of $G_p(x+i0)$ from "BMO" and the envelope bound attributed to
Theorem 1.4.
**Correction.** On $\Omega_p$, $G_p=(\mathscr M_p/(p\ell_p))\,H_p(\varrho_p)/\varrho_p'$, with $H_p$
bounded on $\mathbb H$ and $\varrho_p'\to1$. Hence $G_p$ is bounded on
$\{|\operatorname{Re}z|>K,\ \operatorname{Im}z>0\}$, and the envelope bound is not needed for this
step. Optional.
**Lean.** `CorrectionInHardyAux.phase_identities`, `exists_quadrant_bounds`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-047. (5.5) is misprinted
**Location.** §5.2, (5.5) `e:eq:regularized`, tex 790–791.

**Kind.** error

**Issue.**
- The display has $|\varphi_p(x)|^2$ where $|\varphi_p(x)|^p$ is meant.
- The last term has the wrong sign. For $x>0$, $L(x+i0)=\log|\varphi_p|-i\pi n_+(x)$, so
  $\operatorname{Im}F(x+i0)=\pi|\varphi_p|^p\log|\varphi_p|-\pi n_+\operatorname{Re}G_p(x+i0)/x^2$.
  Evaluating (5.4) at $iR$ then gives $-R\operatorname{Im}F(iR)$.
- With the printed sign, the limit would be $\int|\varphi_p|^p\log|\varphi_p|-\mathscr M_p/p$,
  inconsistent with (5.6).
- (5.6) is correct as printed, and so is the sentence after (5.5), $R\operatorname{Im}F(iR)\to
  -\mathscr M_p/p$.

**Correction.** Tex 790: "|\varphi_p(x)|^2\log|\varphi(x)|" → "|\varphi_p(x)|^p\log|\varphi_p(x)|".
Tex 791: "+ R \im F(iR)" → "- R \im F(iR)".

**Lean.** `Monotonicity.RegularizedIdentity`. `RegularizedIdentityStatement` (the corrected
(5.5)) is proved as stated: `regularizedIdentity` in `PWExtremals/Proofs/RegularizedIdentity.lean`.
The earlier concern that it lacks the hypothesis $\operatorname{Im}g(x)=\pi x^2|\varphi(x)|^p$ is
withdrawn: this identity is derived at real non-zeros from `cauchyContinuation`, which suffices
since the zeros are countable. `bridgeLimit_of_regularizedIdentity` is proved.

**Verified.** Staging F1 (and D15, first part), CONFIRMED by reviewer F, who derived it
independently. Numerics at $p=2$ (review F, §5):

| $R$ | left side of (5.5) | with $-R\operatorname{Im}F(iR)$ | with $+R\operatorname{Im}F(iR)$ (printed) |
| --- | --- | --- | --- |
| 0.5 | 0.0085459349667 | 0.008545934967 | −0.22406728532 |
| 1 | 0.023698883417 | 0.023698883418 | −0.38991784488 |
| 3 | 0.053520748101 | 0.05352074811 | −0.63490804925 |

At $p=2$ the check cannot distinguish $|\varphi|^2$ from $|\varphi|^p$; that correction rests on
$\operatorname{Im}G_p(x+i0)=\pi x^2|\varphi_p|^p$.

## NB-047a. Convergence of the integrals in (5.5)

**Location.** §5.2, (5.4)–(5.5), tex 776–792.
**Kind.** clarification
**Issue.** The source does not say why the integrals in (5.5) converge; no pointwise bound on
$\operatorname{Re}G_p(x+i0)$ is available.
**Correction.** Add after (5.4): "Since $F\in H^2$, $F(\cdot+i0)\in L^2(\mathbb R)$ by Fatou's lemma,
so $F(t+i0)R^2/(t^2+R^2)$ is integrable; as $|\varphi_p|^p\log|\varphi_p|$ is bounded,
$n_+(x)\operatorname{Re}G_p(x+i0)x^{-2}R^2/(x^2+R^2)$ is then integrable on $(0,\infty)$."
**Lean.** `RegularizedIdentityAux.aestronglyMeasurable_and_integrable_sq_of_inHardyTwo` in
`PWExtremals/Proofs/RegularizedIdentity.lean`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-047b. $\operatorname{Re}G_p(iR)=0$ in the evaluation of $R\operatorname{Im}F(iR)$

**Location.** §5.2, sentence after (5.5), tex 793.
**Kind.** simplification
**Issue.** The evaluation of $R\operatorname{Im}F(iR)$ uses the realness of $\log\varphi_p(iR)$.
**Correction.** By (4.2), $G_p(iR)$ is purely imaginary, so
$\operatorname{Im}(G_p(iR)\log\varphi_p(iR))=\operatorname{Im}G_p(iR)\,\log|\varphi_p(iR)|$ for any
branch; hence $R\operatorname{Im}F(iR)=-\operatorname{Im}G_p(iR)\log|\varphi_p(iR)|/R$. Optional.
**Lean.** `RegularizedIdentityAux.re_cauchyG_mul_I`, `im_correctionF_mul_I`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-048. State $\log|\varphi_p(iy)|/y\to\pi$ as part of Lemma 5.2
**Location.** §5.2, sentence after (5.5), tex 793; Lemma 5.2 (`e:lem:correction`), tex 794–796.

**Kind.** clarification

**Issue.** "since $\log\varphi(iR)/R\to\pi$" is used before Lemma 5.2. It is proved only inside
the proof of Lemma 5.2, as $c=0$, and it is not part of the statement. Either $\log|\varphi_p|$
or the branch $L$ works.

**Correction.** Tex 795–796: "We have \(\im G_p(iy)\to \mathscr M_p/(p\pi)\) as \(y\to\infty\)."
→ "We have $\log|\varphi_p(iy)|/y\to\pi$ and $\im G_p(iy)\to\mathscr M_p/(p\pi)$ as $y\to\infty$."

**Lean.** `Interfaces.LogAxisGrowth`, `CorrectionLimit.ImaginaryAxisLogStatement`.
Status: `ImaginaryAxisLogStatement` is proved as `imaginaryAxisLog`
(`PWExtremals/Proofs/CorrectionLimit.lean`).

**Verified.** Guide only (`CorrectionLimit` §6, item 6); not separately verdicted. Reviewer D
checked the corresponding Lean statement (true; C3–C8 chain rechecked).

## NB-049. Lemma 5.2: the sign of $\operatorname{Re}G_p'(iy)$, and why it tends to $0$
**Location.** Proof of Lemma 5.2, tex 799–804.

**Kind.** gap

**Issue.**
- Since $\frac{d}{dy}G_p(iy)=iG_p'(iy)$, we have $\frac{d}{dy}\operatorname{Im}G_p(iy)=
  +\operatorname{Re}G_p'(iy)$. Tex 800 has the wrong sign.
- Why the derivative tends to $0$ is not explained. The displayed formula for
  $\operatorname{Im}G_p(iy)$ does not give it.
- The clean argument is dominated convergence: $|G_p'(iy)|\le\int x^2|\varphi_p|^p/(x^2+y^2)\,dx
  \to0$, and likewise $|G_p(iy)/(iy)|\le\int|x||\varphi_p|^p/\sqrt{x^2+y^2}\to0$.
- *Refinement:* the staging and guide remark that "$\operatorname{Im}G_p(iy)$ is not monotone" is
  dropped. It is unsupported, and false at $p=2$, where $\operatorname{Im}G_2(iy)=(1-e^{-2\pi
  y})/(2\pi)$ is increasing. Monotonicity is neither evident nor needed.
- *Guide only:* the displayed limit identity divides by $\frac{d}{dy}\log\varphi_p(iy)$ and uses
  silently that $G_p(iy)$ and $\varphi_p'(iy)/\varphi_p(iy)$ are purely imaginary. Passing to the
  limit in the complex ODE gives $G_p(iy)\to i\mathscr M_p/(p\pi)$ with no symmetry argument.

**Correction.**
- Tex 800: "\re G_p'(iy)=-\frac{\dd}{\dd y}\im G_p(iy)\to 0" → "\re
  G_p'(iy)=\frac{\dd}{\dd y}\im G_p(iy)\to 0".
- Tex 801–802: replace the display after "because" with "$G_p'(iy)=\int_\R\frac{x^2|\varphi_p(x)|^p}
  {(x-iy)^2}\dd x$, so that, by dominated convergence,
  $|G_p'(iy)|\le\int_\R\frac{x^2|\varphi_p(x)|^p}{x^2+y^2}\dd x\to0$ (and similarly
  $G_p(iy)/y\to0$)".

A simpler alternative (implementer, I6) is the guide's complex-ODE route; it makes the two items
above moot.
- Subtracting (3.3) from (3.2) gives $pG_p(z)\varphi_p'(z)/\varphi_p(z)=z^2\int|\varphi_p|^p/(x-z)^2$.
- At $z=iy$ the right side tends to $\mathscr M_p$ by dominated convergence, since
  $|y^2/(x-iy)^2|\le1$.
- Dividing by the limit $-i\pi$ of $\varphi_p'(iy)/\varphi_p(iy)$ gives
  $G_p(iy)\to i\mathscr M_p/(p\pi)$.
- No monotonicity, tail bound or evenness is needed.

As tex text, replace tex 799–804 ("We note that" through "\frac{\mathscr M_p}{p \lim_{y\to
\infty} \frac{\dd}{\dd y} \log\varphi(iy)}.") with: "By \eqref{eq:diffeq2} and \eqref{eq:Hder},
$pG_p(z)\varphi_p'(z)/\varphi_p(z)=z^2\int_\R|\varphi_p(x)|^p(x-z)^{-2}\dd x$, and at $z=iy$ the
right-hand side tends to $\mathscr M_p$ by dominated convergence. Since
$\frac{\dd}{\dd y}\log\varphi_p(iy)=i\varphi_p'(iy)/\varphi_p(iy)$, this gives $G_p(iy)\to
i\mathscr M_p/(p\lim_{y\to\infty}\frac{\dd}{\dd y}\log\varphi_p(iy))$." The paper's next sentence
then supplies the limit $\pi$.

**Lean.** `CorrectionLimit.CorrectionLimitComplexStatement` (the complex limit),
`CorrectionLimitStatement`.
Status: `CorrectionLimitComplexStatement` and `CorrectionLimitStatement` are proved as
`correctionLimitComplex` and `correctionLimit` (`PWExtremals/Proofs/CorrectionLimit.lean`).

**Verified.** Staging D5, CONFIRMED by reviewer D, with the monotonicity sub-claim dropped. The
complex-ODE remark is guide only; reviewer D checked the Lean statement. At $p=2$,
$G_2(iy)\to i/(2\pi)$. The formula $G_p'(iy)=\int x^2|\varphi_p|^p(x-iy)^{-2}\,dx$ in the correction
is the compiler's derivation from (3.1); reviewer D gives only the bound. Implementation phase,
I6 (`CorrectionLimit` implementer): the complex-ODE route was proved in Lean by the implementer,
as `correctionLimitComplex` (file `PWExtremals/Proofs/CorrectionLimit.lean`); not
counter-reviewed.

## NB-050. Lemma 5.2: nonnegativity of $\pi\operatorname{Im}z-\log|\varphi_p|$, and $c=0$
**Location.** Proof of Lemma 5.2, tex 805–808.

**Kind.** gap

**Issue.**
- "$\pi\operatorname{Im}z-\log|\varphi_p(z)|$ is a nonnegative harmonic function" needs
  $|\varphi_p(z)|\le e^{\pi\operatorname{Im}z}$. This is Phragmén–Lindelöf from $|\varphi_p|\le1$
  on $\mathbb R$.
- "Since the type of $\varphi_p$ is $\pi$, we must have $c=0$" is missing three steps:
  - the type is exactly $\pi$ by minimality;
  - $c>0$ forces type $\le\pi-c$. The representation gives
    $|\varphi_p(z)|\le e^{(\pi-c)\operatorname{Im}z}$ only in $\mathbb H$; in $-\mathbb H$ one needs
    $\varphi_p(\bar z)=\overline{\varphi_p(z)}$;
  - $c<\pi$, since otherwise $\varphi_p$ would be bounded, hence constant.

**Correction.**
- Tex 805: after "is a nonnegative harmonic function on $\mathbb H$", add "(by the
  Phragmén–Lindelöf principle, since $|\varphi_p|\le1$ on $\R$)".
- Tex 808: replace "Since the type of $\varphi_p$ is $\pi$, we must have $c=0$." with "If $c>0$,
  then $|\varphi_p(z)|\le e^{(\pi-c)|\im z|}$ on $\C$ (on the lower half-plane by
  $\varphi_p(\bar z)=\overline{\varphi_p(z)}$), and $c<\pi$ because $\varphi_p$ is not constant.
  So $\varphi_p(\pi z/(\pi-c))$ would be admissible with $L^p$ integral $(1-c/\pi)\mathscr
  M_p<\mathscr M_p$. Hence $c=0$."

**Lean.** `CorrectionLimit.UpperGrowthStatement`, `ImaginaryAxisLogStatement`.
Status: `UpperGrowthStatement` and `ImaginaryAxisLogStatement` are proved as `upperGrowth` and
`imaginaryAxisLog` (`PWExtremals/Proofs/CorrectionLimit.lean`).

**Verified.** Staging D4, CONFIRMED by reviewer D, refined with the reflection and $c<\pi$. The
Phragmén–Lindelöf point comes from the `CorrectionLimit` guide (§6, item 3).

## NB-051. "Negative" should be "positive"
**Location.** §5.3, first sentence, tex 823.

**Kind.** error

**Issue.**
- $\frac{d}{dp}\frac1{p\mathscr M_p}=-p(\mathscr M_p'+\mathscr M_p/p)/(p^2\mathscr M_p^2)$, so
  (1.6) needs $\int|\varphi_p|^p\log|\varphi_p|+\mathscr M_p/p>0$.
- That is, the limit in (5.6) must be positive. The argument that follows ((5.7) with a
  decreasing weight) does prove positivity.

**Correction.** Tex 823: "is negative" → "is positive".

**Lean.**
- `Monotonicity.EntropyPositivityStatement` is conditional: it is concluded by
  `entropyPositivity_of_chain` (`PWExtremals/Proofs/Monotonicity.lean`) from
  `KeyInequalityStatement` and `RegularizedIdentityStatement`, both now proved (`keyInequality`,
  `regularizedIdentity`).
- `BridgePositivityStatement` is proved as `bridgePositivity`
  (`PWExtremals/Proofs/Monotonicity.lean`).
- `MonotonicityStatement` is conditional, through `Monotonicity.monotonicity_of_massDerivative`
  (`PWExtremals/Monotonicity.lean`).

**Verified.** Staging F2, CONFIRMED by reviewer F. At $p=2$ the limit is
$\gamma-\frac12=0.0772156649>0$ (numerical value of $-2\sum_k\mathrm{Ci}(2\pi k)$).

## NB-052. Strict positivity survives the limit $R\to\infty$
**Location.** §5.3, tex 831.

**Kind.** gap

**Issue.** For each $R$ every interval contributes positively, but the limit $R\to\infty$ only
gives $\ge0$.

**Correction.** Tex 831: after "from the following lemma", add "Strict inequality persists in the
limit: the contribution of $(\tau_1,\tau_2)$ tends to $2\int_{\tau_1}^{\tau_2}\re
G_p(x+i0)x^{-2}\dd x$, which is positive by \eqref{eq:keyin} (with weight $1$) and bounds the
limit from below."

**Lean.** `Monotonicity.BridgePositivityStatement` (strictness via the $n=1$ term),
`IntervalPositivityStatement`.
Status: `BridgePositivityStatement` and `IntervalPositivityStatement` are proved as
`bridgePositivity` and `intervalPositivity` (`PWExtremals/Proofs/Monotonicity.lean`).

**Verified.** Staging F5, CONFIRMED by reviewer F. Per-interval contributions at $p=2$:
$0.0329, 0.0134, 0.0072,\dots$ (all positive).

## NB-053. Lemma 5.3: $Q$ must be $\pi^{-1}\arg\Psi_p^{-1}$
**Location.** Proof of Lemma 5.3 (unlabelled), tex 843.

**Kind.** error

**Issue.** $Q(w)=\pi^{-1}\operatorname{Im}\Psi_p^{-1}(w)$ is unbounded, and
$\operatorname{Im}\Psi_p^{-1}\to0$ at every finite boundary point. So it cannot equal $1$ on the
upper boundary. The function with the stated properties is $\pi^{-1}\arg\Psi_p^{-1}$, and that is
what (5.8) differentiates. (5.8) itself is correct.

**Correction.** Tex 843: "Q(w)\coloneqq \frac{1}{\pi}\im \Psi_p^{-1}(w)" → "Q(w)\coloneqq
\frac{1}{\pi}\im\log\Psi_p^{-1}(w)=\frac1\pi\arg\Psi_p^{-1}(w)".

**Lean.** `Monotonicity.KeyInequality`, and `KeyInequalityStatement`, which encodes the correct
version. It is proved as `keyInequality` (`PWExtremals/Proofs/KeyInequality.lean`).

**Verified.** Staging F3 (first part), CONFIRMED by reviewer F.

## NB-054. Lemma 5.3: the boundary analysis of $J$
**Location.** Proof of Lemma 5.3, tex 917–918.

**Kind.** error

**Issue.**
- "If $w=u+iv$ is in $\partial\Omega_n$ with $v\ge2\xi_n$, then $w$ is in $\Delta_p$" has the wrong
  conclusion. For $w\in\partial\Omega_n\cap\partial(R_n\Delta_p)$ with $v\ge2\chi_n$, the right
  conclusion is $w\in\partial\Delta_p$ and $J(w)=0$.
- $\xi_n$ is undefined; $\chi_n$ is meant.
- $G$ is written for $Q$ twice.

**Correction.** Replace the sentences at tex 917–918 from "Moreover, if $w$ is in" up to "since
$G(R_n(w))=1$." with:

"Moreover, if $w\in\partial\Omega_n\cap\partial\Delta_p$, then $J(w)\ge0$ since $Q(w)=0$. If
$w=u+iv\in\partial\Omega_n\cap\partial(R_n\Delta_p)$ with $v\ge2\chi_n$, then $R_n(w)$ lies on
$\partial S_m^+$ for some $m\le n$, whose reflection $S_{2n-m}^+$ is a pocket of $\Delta_p$. So
$w\in\partial\Delta_p$ and $J(w)=0$. On the other hand, if $w=u+iv\in\partial\Omega_n$ with
$v<2\chi_n$ and $w\in\partial R_n\Delta_p$, then $J(w)\ge0$ since $Q(R_n(w))=1$."

**Lean.** `Monotonicity.KeyInequalityStatement` is proved as `keyInequality`
(`PWExtremals/Proofs/KeyInequality.lean`); the boundary analysis needs the repair NB-054a for
reflected pockets with negative index.

**Verified.** Staging F4 (the $\xi_n\to\chi_n$ and $G\to Q$ items), CONFIRMED by reviewer F with the
refinement that the minimal fix is more than a typo. Reviewer F's new candidate gives the
rewrite.

## NB-055. Lemma 5.3: maximum principle and boundary regularity
**Location.** Proof of Lemma 5.3: the equivalence (5.7) ⇔ (5.8) (tex 836–841) and the last
paragraph (tex 920–921).

**Kind.** clarification

**Issue.**
- $J\ge0$ on $\partial\Omega_n$ gives $J\ge0$ in $\Omega_n$ only through a maximum principle for
  bounded harmonic functions on an unbounded domain with corners and tips.
- $J>0$ needs $J\not\equiv0$ on the component of $\Omega_n$ adjacent to the arc (or a proof that
  $\Omega_n$ is connected).
- The equivalence (5.7) ⇔ (5.8) and Hopf's lemma use that $\Psi_p^{-1}$ extends continuously to
  the open arcs of $\partial S_n^+$ and analytically across them (Lemma 3.4 together with the
  boundary correspondence of Theorem 3.6), and that the arc is analytic (an interior tangent disc
  exists).
- Hopf's lemma is used only in the form of the Harnack inequality in that disc.

**Correction.** Tex 920: "We see that $0<J(w)<1$ for $w$ in $\Omega_n$." → "By the extended
maximum principle for bounded harmonic functions [Ransford, Thm 3.6.9], $J\ge0$ in $\Omega_n$, and
$0<J(w)<1$ on the component of $\Omega_n$ adjacent to $\partial S_n^+$." After (5.8) (tex 841), add
"Here we use that $\Psi_p^{-1}$ extends analytically across the open arcs of $\partial S_n^+$ (Lemma
\ref{u:lem:W-identity} and Theorem \ref{e:cf:onto})." The Ransford theorem number is unverified,
and the reference would have to be added to the bibliography.

**Lean.** `Monotonicity.ExtendedMinimumPrincipleInput`, `HopfLemmaInput` (really the lower Harnack
inequality; its hypothesis $J(w_0)=0$ is unused), `ArcBoundaryValues`;
`Interfaces.HasBoundaryCorrespondence` (stated, not supplied; review F, M1). `HopfLemmaInput` is
now proved from Tau Ceti's Harnack inequality: `hopfLemmaInput_holds`
(`PWExtremals/Literature/HopfLemma.lean`).

**Verified.** New candidate of reviewer F (also `Monotonicity` guide §6, items 12–13); not
counter-reviewed.

## NB-054a. Lemma 5.3: reflected pockets with negative index

**Location.** Proof of Lemma 5.3, tex 917–918 (repairs the correction proposed in NB-054).
**Kind.** error
**Issue.** The boundary analysis uses: "$R_n(w)$ lies on $\partial S_m^+$ for some $m\le n$, whose
reflection $S_{2n-m}^+$ is a pocket". This fails when $p(n+1)<\frac12$: then $m>2n$ occurs, and
$S_{2n-m}^+$ (negative index) is not a pocket of $\Delta_p$.
**Correction.** Replace by: "if $R_n(w)\in S_m^+$ with $m\ge0$, then $w\in S_{2n-m}^+$; for $m\le 2n$
this is a pocket, and for $m>2n$ its part below $v=-\pi/2$ lies in $S_0^+$; either way
$w\notin\Delta_p$." Then every point of $\partial\Omega_n$ has $\liminf J\ge0$, with no exceptional
points (so the extended minimum principle is used with an empty exceptional set).
**Lean.** `KeyInequalityAux.reflectChi_mem_pocketPlus_iff` ($R_nS_m^+=S_{2n-m}^+$, $m\in\mathbb Z$),
`mem_pocketPlus_zero_of_neg`, `frontier_reflectionDomain_cases`, `reflJ_nonneg`, in
`PWExtremals/Proofs/KeyInequalityGeometry.lean` and `KeyInequalityAux.lean`.
**Verified.** Proved in Lean by the implementer (Lemma 5.3 is `keyInequality`); not
counter-reviewed.

## NB-055a. Lemma 5.3: $J>0$ on $\Omega_n$ without connectedness or the map $\Lambda$

**Location.** Proof of Lemma 5.3, tex 920.
**Kind.** simplification
**Issue.** The source writes $J\circ\Lambda$ as a Poisson integral with a conformal map $\Lambda$ of
the disc onto $\Omega_n$, which needs $\Omega_n$ simply connected (NB-055).
**Correction.** Replace the Poisson-integral sentence by: "$J=\operatorname{Im}F$ with
$F=\pi^{-1}(-\overline{\log\Psi_p^{-1}\circ R_n}-\log\Psi_p^{-1})$ holomorphic on $\Omega_n$. If $J\ge0$
vanished at a point, $F$ would be a real constant $c$ nearby (open mapping theorem), so
$R_n\Psi_p(z)=\Psi_p(e^{-\pi c}/\bar z)$ on an open subset of $\mathbb H$, hence on $\mathbb H$. Then
$Q\circ R_n=Q$ on $\Delta_p=R_n\Delta_p$, contradicting $Q\to1$ at the tip $3\pi i/2$ of $S_0^-$ and
$Q\to0$ at its reflection." Optional; it also settles the condition $J\not\equiv0$ (review F, RC15).
**Lean.** `KeyInequalityAux.reflJ_pos`, `false_of_reflect_symmetry`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-055b. Lemma 5.3: Hopf's lemma in a straightening chart

**Location.** Proof of Lemma 5.3, tex 920.
**Kind.** simplification
**Issue.** Hopf's lemma is applied at a boundary point of a curved pocket without saying how.
**Correction.** Add: "Under $\zeta=\exp(-(w+i\pi pn))$ the pocket $S_n^+$ becomes
$\{\operatorname{Im}\zeta\ge1\}$; apply Hopf's lemma in a disc tangent to $\operatorname{Im}\zeta=1$."
Optional.
**Lean.** `KeyInequalityAux.arcChart`; `exists_local_inverse` (analytic continuation of
$\Psi_p^{-1}$ across the open arcs, with derivative $G_p(x+i0)/\mathscr M_p$).
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-056. Lemma 5.3: the conclusion from Hopf's lemma is stated backwards
**Location.** Proof of Lemma 5.3, tex 920.

**Kind.** error

**Issue.** Hopf at $w_-$ gives $\partial_\nu J(w_-)>0$, that is, the inward normal derivative of
$Q\circ R_n$ exceeds that of $Q$. Since $R_n$ maps the inward normal at $w_-$ to the inward normal
at $w_+$, this means $\partial_\nu Q(w_+)>\partial_\nu Q(w_-)$: the derivative of $Q$ at the
reflected point $u+iv_+$ is the larger one. The text says the opposite. (5.8) is stated correctly.

**Correction.** Tex 920: "But this means that the directional derivative of $Q(w)$ is strictly
larger than that of $Q(R_n(w))$." → "But this means that the directional derivative of
$Q(R_n(w))$ is strictly larger than that of $Q(w)$, i.e. the normal derivative of $Q$ at the
reflected point $u+iv_+$ is the larger one."

**Lean.** `Monotonicity.KeyInequality` (direction of (5.7)), `HopfLemmaInput`. `HopfLemmaInput` is
now proved from Tau Ceti: `hopfLemmaInput_holds` (`PWExtremals/Literature/HopfLemma.lean`).

**Verified.** Staging F3 (second part), CONFIRMED by reviewer F, who mapped
$\theta=\pi/2-\xi\mapsto v=\chi_n+\xi$.

## NB-057. Typos in §5
**Location.** §5: tex 761, 786, 815, 825, 838, 846, 847 and 920.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 786: "taking into account that $F(x+i0)$ is an even function" → "… that $\im F(x+i0)$ is an
  even function". $\operatorname{Re}F(\cdot+i0)$ is odd.
- Tex 815: "the integral on the right-hand side of \eqref{e:lem:correction}" → "…
  \eqref{e:eq:regularized}". The printed "(5.2)" is the sandwich inequality `e:env:sandwich`.
- Tex 825: "\frac{\re G_p(x+i0)}{x^2}=\cot \theta(x) |\varphi_p(x)|^p" → "… $=\pi\cot\theta(x)
  |\varphi_p(x)|^p$", since $\operatorname{Re}G_p=\operatorname{Im}G_p\cot\theta=\pi
  x^2|\varphi_p|^p\cot\theta$.
- Tex 838: "\frac{\dd}{\dd w}\log L^{-1}(w)" → "\frac{\dd}{\dd w}\log \Psi_p^{-1}(w)".
- Tex 846: "We will symmetrize $G$" → "We will symmetrize $Q$".
- Tex 847: "reflection in the horizontal line $v=i\chi_n$" → "… $v=\chi_n$".
- Tex 920: "$J(\lambda(z))$" → "$J(\Lambda(z))$".
- *Not reviewed (noticed while compiling):* tex 761, "and thus equals to $\varphi_p$" → "and thus
  equals $\varphi_p$" (also covered by NB-043).
- The typos at tex 917–918 are fixed by the rewrite in NB-054; tex 761 "u:eq:peetre" is
  in NB-044.

**Lean.** Not applicable.

**Verified.**
- Staging F4, CONFIRMED by reviewer F, including the factor $\pi$.
- Staging D15 (tex 815), CONFIRMED by reviewer D.
- Tex 815 is also a lead observation.
- The tex 761 item is not reviewed.

## NB-058. $H_p$: the second form, and the proof of Lemma 6.1
**Location.** §6.1, definition of $H_p$, tex 927–930 (the formula is on tex 928); proof of Lemma
6.1 (`lem:diffper`), tex 938–940.

**Kind.** clarification

**Issue.**
- The second form $\int_{\mathbb R}|\sin\pi x|^p/(x-z)\,dx$ is not absolutely convergent. Its
  symmetric limit $\lim_R\int_{-R}^R$ exists and equals the first, absolutely convergent form,
  because $\int_{-R}^R|\sin\pi x|^p/x\,dx=0$.
- *Guide only:* the periodization (tex 938) rests on two facts:
  - the absolutely convergent expansion $\sum_n\big(\frac1{x+n-z}-\frac1{x+n}\big)=\pi\cot(\pi(x-z))
    -\pi\cot(\pi x)$;
  - $\int_0^1\sin^p(\pi x)\cot(\pi x)\,dx=0$.
- *Guide only:* for $p\le1$ the integration by parts at tex 940 is still valid. The boundary
  terms vanish, and $\sin^{p-1}$ is integrable because $p>0$.

**Correction.** Tex 928: "= \int_\R\frac{|\sin\pi x|^p}{x-z}\dd x." → "=
\int_\R|\sin\pi x|^p\Big(\frac{1}{x-z}-\frac1x\Big)\dd x." Alternatively, keep the display and add
"(as a symmetric limit $\lim_{R\to\infty}\int_{-R}^R$)".

**Lean.** `Objects.periodicH` (absolutely convergent form), `PeriodicMap.PeriodizationStatement`,
`PeriodicODEStatement`.
Status: `PeriodizationStatement` and `PeriodicODEStatement` are proved as `periodization` and
`periodicODE` (`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.**
- Lead's observation and staging D12, CONFIRMED by reviewer D. D12 was staged as an error and
  reclassified as a clarification; the line is tex 928, not 929.
- Periodization and integration by parts are guide only (`PeriodicMap` §6, items 2–3).
- Reviewer D checked `PeriodizationStatement` numerically (agreement $10^{-5}$, the truncation
  error).

## NB-059. Lemma 6.2: the branch in (6.2) and the hypotheses of univalence
**Location.** §6.1, (6.2) `p:eq:periodic` (tex 950–952); proof of Lemma 6.2 (`lem:mapper`), tex
965.

**Kind.** clarification

**Issue.**
- *Guide only:* the branch of $\log\sin(\pi z)$ in (6.2), and hence "our normalization of
  $\Upsilon_p$" (tex 965), are not specified.
- "Univalence is established as in the proof of Lemma 3.4" needs $\operatorname{Im}H_p>0$ on
  $\mathbb H$ and $\ell_p>0$. Both are true and easy, but should be stated.

**Correction.**
- After (6.2): "with the branch of $\log\sin(\pi z)$ on $\Hp$ that is real on $\re z=\frac12$
  (so that $\im\log\sin(\pi(x+i0))=-\pi n$ on $(n,n+1)$), and the principal branch of $\log H_p$
  (note $H_p(\Hp)\subset\Hp$)".
- Tex 965: "Univalence is established as in the proof of Lemma~\ref{u:lem:W-identity}." → "…,
  since $\im H_p>0$ on $\Hp$ and $\ell_p>0$."

**Lean.** `PeriodicMap.logSinPi`, `periodicUpsilon`, `IsPeriodicPrimitive`, `ellP_pos`,
`PeriodicHImPosStatement`; `Univalence.IsPeriodicPrimitive.injOn` (proved).
Status: `PeriodicHImPosStatement` is proved as `periodicHImPos`
(`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.**
- Staging B14 (second half), CONFIRMED by reviewer B, who asked for B14 to be split.
- The branch point is guide only (`PeriodicMap` §6, item 4). Reviewer D confirmed that
  `logSinPi` is the branch of (6.2) and of tex 975.

## NB-060. Lemma 3.7 applied to $\Upsilon_p$: its hypotheses, including $\Upsilon_p(\mathbb H)\subseteq\Sigma_p$
**Location.** §6.1, "The remaining part of the analysis is completely analogous…", tex 974–977.

**Kind.** gap

**Issue.** To apply Lemma 3.7 to $\Upsilon_p$ one needs:
- $\Sigma_p$ open (the pockets form a locally finite family);
- $\Sigma_p$ simply connected ($\Sigma_p+t\subseteq\Sigma_p$ for $t\ge0$, and $\operatorname{Re}
  w>0\Rightarrow w\in\Sigma_p$, so $\Sigma_p$ is contractible);
- $\Sigma_p\ne\mathbb C$ ($-i\pi/2\notin\Sigma_p$);
- the arcs $u=\log\sin\theta$, $v=-pn\pi-\theta$, $\frac\pi2(1-\min(1,p))<\theta<\frac\pi2(1+\min
  (1,p))$ lying on $\partial\Sigma_p$ for every $n\in\mathbb Z$. At the same height, every other
  pocket has a parameter $\theta'=\theta+\pi p(n-m)$ at least as far from $\pi/2$;
- $\Upsilon_p(\mathbb H)\subseteq\Sigma_p$. This is never shown; it is the same gap as
  NB-032.

**Correction.** Tex 976 (after "The image of $\mathbb H$ under $\Upsilon_p$ is now just"): add
before the display "(by Lemma~\ref{lem:boundary-surjectivity})". After the display, add:

"Here $\Sigma_p$ is open, simply connected (as $\Sigma_p+t\subseteq\Sigma_p$ for $t\ge0$ and
$\Sigma_p$ contains the right half-plane) and different from $\C$ ($-i\pi/2\notin\Sigma_p$). The
arcs above lie on $\partial\Sigma_p$ for every $n\in\Z$, since at the same height every other pocket
has a parameter $\theta+\pi p(n-m)$ at least as far from $\pi/2$. As in the proof of
Theorem~\ref{e:cf:onto}, $\Upsilon_p(\Hp)$ is connected, misses $\partial\Sigma_p$ (injectivity
and the continuation across the arcs), and contains $\Upsilon_p(\frac12+iy)$, whose real part
tends to $+\infty$. Hence $\Upsilon_p(\Hp)\subseteq\Sigma_p$."

The argument in detail (implementer, I14):
- $\Upsilon_p(\Hp)$ is open (open mapping theorem) and connected, and it meets $\Sigma_p$.
- If it left $\Sigma_p$, it would meet $\partial\Sigma_p$, and hence contain an arc point.
- Every arc point is a boundary limit $\Upsilon_p(x+i0)$ (NB-027, I13). By injectivity, such
  a limit is never a value on $\Hp$.

**Lean.**
- `ImageDomain.isOpen_periodicDomain`, `isSimplyConnected_periodicDomain`, `periodicDomain_ne_univ`,
  `periodicArcRange` and `arcPoint_mem_frontier_periodicDomain` are proved in
  `PWExtremals/ImageDomain.lean`.
- `PeriodicMap.PeriodicBoundaryFrontierStatement`, `PeriodicMapsToStatement` and
  `PeriodicImageStatement` are proved as `periodicBoundaryFrontier`, `periodicMapsTo` and
  `periodicImage` (`PWExtremals/Proofs/PeriodicBoundary.lean`).

**Verified.** Implementation phase, I14 (`PeriodicBoundary` implementer): proved in Lean by the
implementer (file `PWExtremals/Proofs/PeriodicBoundary.lean`); not counter-reviewed. Staging D3,
CONFIRMED by reviewer D (the P18 argument is sound). Merged with reviewer
C's new candidate "Hypotheses of Lemma 3.7 for $\Upsilon_p$".

## NB-061. Why $\Sigma_p\subseteq\Delta_p$ exactly when $2/p\in\mathbb N$
**Location.** §6.1, tex 978.

**Kind.** clarification

**Issue.** "$\Sigma_p$ is a subset of $\Delta_p$ if and only if $2/p$ is a positive integer" is
stated without proof. The proof has two directions:
- if $2/p=N$, then $S_n^-=S^+_{-n-N}$;
- conversely, the tip $3\pi i/2$ of $S_0^-$ lies in some $S_m^+$ only if $pm=-2$.

**Correction.** Tex 978: add "(if $2/p=N$ then $S_n^-=S^+_{-n-N}$; conversely, the tip
$\frac{3\pi i}{2}$ of $S_0^-$ lies in some $S_m^+$ only if $pm=-2$)".

**Lean.** `ImageDomain.pocketMinus_eq_pocketPlus`, `periodicDomain_subset_imageDomain_iff`,
`imageDomain_two` (proved).

**Verified.** Guide only (`ImageDomain` §6); not separately verdicted. Reviewer C checked the Lean
theorem ("Faithful to tex 978").

## NB-062. The domain $\Omega_p$ of $\varrho_p$ is defined through $\Sigma_p$
**Location.** §6.2, definition of $\Omega_p$, tex 982.

**Kind.** error

**Issue.** "$\Omega_p$ consists of those $z$ in $\mathbb H$ such that $\Psi_p(z)$ is in
$\Delta_p$" is all of $\mathbb H$, by Theorem 3.6. The intended set is $\Psi_p^{-1}(\Sigma_p)$,
on which $\Upsilon_p^{-1}\circ\Psi_p$ is defined.

**Correction.** Tex 982: "such that $\Psi_p(z)$ is in $\Delta_p$" → "such that $\Psi_p(z)$ is in
$\Sigma_p$".

**Lean.** `PhaseMap.phaseDomain` (uses $\Sigma_p$).

**Verified.** Lead's observation; staging D1 = E10, CONFIRMED by reviewers D and E.

## NB-063. Lemma 6.3: the definition of $a_p$ and the last step
**Location.** Lemma 6.3 (unlabelled), statement (tex 983–984) and last sentence of the proof (tex
991).

**Kind.** clarification

**Issue.**
- $\Psi_p$ is defined on $\mathbb H$ only, so "$\Psi_p(a_p)=-i\pi/2$" means the boundary value
  (Lemma 3.4).
- $a_p$ is the unique point of $(0,\tau_1)$ with $\theta_p(a_p)=\pi/2$: $\theta_p$ increases from
  $0$ to $\frac\pi2(1+\min(1,p))$ there, and no other boundary arc reaches the tip of $S_0^+$.
- *Guide only:* the open set $\Omega_+$ is superfluous; the content is the inclusion.
- *Guide only:* "$\Psi_p^{-1}((0,\infty))$ lies in $\Omega_p$" is unclear. What is needed is that
  the part of the quadrant outside the disc $|z|\le a_p$ is mapped into
  $\{\operatorname{Re}w>0\}\cup\{\operatorname{Im}w<-\pi/2\}$, which lies in $\Sigma_p$.

**Correction.**
- Tex 983: "Let $a_p$ be the real number such that $\Psi_p(a_p)=-i\tfrac{\pi}{2}$." → "Let $a_p$
  be the unique point of $(0,\tau_1)$ with $\Psi_p(a_p+i0)=-i\tfrac{\pi}{2}$, i.e. $\theta_p(a_p)=
  \pi/2$."
- Optional: drop $\Omega_+$, and state the inclusion directly.
- Optional: in the last sentence (tex 991), say "the part of the quadrant outside the disc
  $|z|\le a_p$ is mapped into $\{\re w>0\}\cup\{\im w<-\pi/2\}\subset\Sigma_p$".

**Lean.**
- `PhaseMap.PhaseDomainQuadrantStatement` is proved as `phaseDomainQuadrant`
  (`PWExtremals/Proofs/PhaseQuadrant.lean`).
- `PhaseMap.TipPreimageStatement` (existence of $a_p$) is proved as `tipPreimage_of_boundaryArc`
  (`PWExtremals/Proofs/PhaseMap.lean`), and from the literature inputs as
  `MainAssemblyAux.tipPreimage_of_inputs`.
- The last step is argued in NB-063a (I22).

**Verified.** New candidate of reviewer D ("definition of $a_p$"); not counter-reviewed. The other
items are guide only (`PhaseMap` §6, item 2).

## NB-063a. Lemma 6.3 must include the circle $|z|=a_p$
**Location.** Statement of Lemma 6.3, tex 984. It is used in the definition of $\omega$ (tex 1008)
and in the bound for $\omega$ behind Lemma 6.5 (tex 1028).

**Kind.** gap

**Issue.**
- The bound $|\omega(t)|\le Ce^{-(2\pi-\varepsilon)t}$ is needed for every $t>a_p$, uniformly up
  to $t=a_p$ (NB-072). It uses $ia_p\in\Omega_p$.
- Lemma 6.3 as stated gives only $|z|>a_p$, so it does not give $ia_p\in\Omega_p$.
- The proof already shows $\re\Psi_p(ia_p)>0$, so the closed version holds.
- Otherwise, for $p=1$, $\Psi_p(ia_p)$ could be the tip $i\pi/2$ of $S_{-1}^+$.

**Correction.** Tex 984: "\{z=x+iy: \ x\ge 0, y>0, |z|>a_p\}" → "\{z=x+iy: \ x\ge 0, y>0,
|z|\ge a_p\}". After the proof, add "(the proof shows $\re\Psi_p(ia_p)>0$, so that $ia_p\in\Omega_p$)".

Proof details of Lemma 6.3, tex 985–991 (implementer, I22):
- The representation $z(t)=a_p+\frac{i}{\mathscr M_p}\int_{-\pi/2}^tG_p(\Psi_p^{-1}(is))\,ds$
  presupposes $\Psi_p^{-1}(it)\to a_p$ as $t\to-\pi/2^+$. This is the boundary correspondence at
  $a_p$ (NB-064), now proved.
- The monotonicity is cleanest in the form $\frac{d}{dt}|\gamma|^2=-\frac{2}{\mathscr M_p}|\gamma|^2
  \im\frac{G_p(\gamma)}{\gamma}$, with $\im\int t|\varphi_p|^p/(t-z)\,dt=2xy\int t^2|\varphi_p|^p/(|t-z|^2|t+z|^2)\,dt>0$
  by evenness.
- The last sentence needs a connectedness argument, and Lemma 5.2 is not needed for it. Replace
  "We finish the proof by observing  that $\Psi_p^{-1}((0,\infty))$ lies in $\Omega_p$." (tex 991)
  with: "The set $\{x\ge0,\ y>0,\ |z|\ge a_p\}$ is connected. Its image under $\Psi_p$ avoids the
  segment $[-i\frac\pi2,i\frac\pi2]$ and the half-line $\{\re w\le0,\ \im w=-\frac\pi2\}\subset
  S_0^+$, and it contains $\Psi_p(ia_p)$, which has positive real part. Hence it lies in
  $\Delta_p\cap(\{\re w>0\}\cup\{\im w<-\frac\pi2\})\subset\Sigma_p$." (The image lies in
  $\Delta_p$, since $\Psi_p(\mathbb H)=\Delta_p$; the bare union $\{\re w>0\}\cup\{\im w<-\frac\pi2\}$
  meets the pockets $S_n^+$, $n\ge1$, so the intersection with $\Delta_p$ is needed. Applied in
  this form in the corrected tex.)

**Lean.** `PhaseMap.PhaseDomainQuadrantStatement` uses $a\le\|z\|$. It is now proved, with no
hypotheses beyond its own, as `phaseDomainQuadrant` in `PWExtremals/Proofs/PhaseQuadrant.lean`.

**Verified.** Implementation phase, I9 (`PhaseMap` implementer). This is an implementer
observation, not counter-reviewed. It corresponds to the "STATEMENT FIX TODO" in
`blueprint/staging/impl.md`, now applied. The proof details come from I22 (`MainAssembly`
implementer): proved in Lean by the implementer (file `PWExtremals/Proofs/PhaseQuadrant.lean`);
not counter-reviewed.

## NB-064. Boundary correspondence: $\varrho_p$ on $(a_p,\infty)$, $\varrho_p(\tau_n)=n$, $\mu_p(n+\frac1p-\frac12)=\tau_n$
**Location.**
- §6.2: tex 987–992 ($\gamma(t)\to a_p$) and tex 993–995 ("$\varrho_p$ is real on the real line
  and extends analytically across $x\ge a_p$").
- Abstract, tex 87 ("$(\Upsilon_p^{-1}\Psi_p)(\tau_n)=n$").
- §8, tex 1304 ("because $\varrho_p(\tau_n)=n$").
- §9, tex 1323 ("$\mu_p(n+\frac1p-\frac12)=\tau_n$").

**Kind.** gap

**Issue.** Several claims are boundary statements, asserted without argument:
- the reality and continuity of $\varrho_p$ up to $(a_p,\infty)$;
- $\varrho_p(\tau_n)=n$;
- $\gamma(t)\to a_p$;
- and, for $2/p\in\mathbb Z$, $\mu_p(n+\frac1p-\frac12)=\tau_n$.

They need the boundary correspondence of $\Psi_p^{-1}$ and $\Upsilon_p^{-1}$, along the arcs and
at the special points: corners ($p<1$), cusps or prime ends at $u=-\infty$ ($p=1$), and channel
ends ($p>1$). Neither §6 nor §9 proves them.

**Correction.** State and prove at the beginning of §6.2 (the arguments are those formalized in
Lean during the implementation phase; no corner, cusp, channel or prime-end analysis is needed):

"*Boundary correspondence.* Let $F$ be $\Psi_p$ or $\Upsilon_p$, let $x\in\R$, and suppose
$F(x+iy)\to w$ as $y\to0^+$. If $z_k\in\Hp$ and $F(z_k)\to w$, then $z_k\to x$."

- *Proof for $\Upsilon_p$* (I15):
  - Since $\im\Upsilon_p+p\pi\re z$ is bounded and $\re\Upsilon_p\to\infty$ at $i\infty$,
    the $z_k$ are bounded.
  - A limit point in $\Hp$ contradicts injectivity.
  - A real limit point $a\ne x$ contradicts the strict monotonicity of $\im\Upsilon_p$ on
    horizontal lines and of $\vartheta$.
  - This uses neither $\Upsilon_p(\Hp)=\Sigma_p$ nor any corner analysis.
- *Proof for $\Psi_p$* (I21, a crosscut argument):
  - $\Psi_p:\Hp\to\Delta_p$ is conformal, and $W_p$ continues across
    $\R\setminus(\{0\}\cup\{\text{zeros}\})$ (Lemma 3.4).
  - For $w\in\overline{\Delta_p}$ we have $w+t\in\Delta_p$ for $t>0$, so $\Delta_p$ is locally
    connected at its frontier.
  - Take the crosscut $|z-x|=r$, with $r$ small and $\Psi_p(x\pm r+i0)\ne w$ (identity theorem).
  - The behaviour at $\infty$, at $0$ and at the zeros never enters.
- *Consequences* (I23), valid for every $p>0$:
  - For $x\in(\tau_m,\tau_{m+1})$ with $x>a_p$, $\Psi_p(x)$ is the point of $\partial S_m^+$ with
    parameter $\theta_p(x)$, which lies in the periodic arc range. For $m=0$ this holds because
    $\theta_p$ increases and $\theta_p(a_p)=\pi/2$.
  - So $\Psi_p(x)=\Upsilon_p(t)$ for a unique $t\in(m,m+1)$, and the correspondence for
    $\Upsilon_p$ gives $\varrho_p(x)=t$. Hence $\varrho_p$ has real boundary values on
    $(a_p,\infty)$.
  - At $\tau_n$: for small $r$, $\Upsilon_p$ maps the semicircle $|\zeta-n|=r$ into $\Delta_p$
    (there $\im\Upsilon_p<-\pi/2$), and its endpoints are images of points $\ne\tau_n$.
  - $\Psi_p$ maps a small half-disc at $\tau_n$ into the region cut off by that crosscut, which
    forces $\varrho_p(z)\to n$.
  - When $2/p\in\Z$, $\mu_p(n+\tfrac1p-\tfrac12)=\tau_n$ follows.

**Lean.** `Interfaces.HasBoundaryCorrespondence`, in the form stated above. Proofs:
- for $\Psi_p$: `ConformalImage.ShiftedMapBoundaryCorrespondenceStatement`, proved as
  `shiftedMapBoundaryCorrespondence` in `PWExtremals/Proofs/ShiftedBoundary.lean`;
- for $\Upsilon_p$: `PeriodicMap.PeriodicBoundaryCorrespondenceStatement`, proved as
  `periodicBoundaryCorrespondence` and `hasBoundaryCorrespondence_upsilon` in
  `PWExtremals/Proofs/PeriodicBoundary.lean`;
- the consequences: `PhaseMap.PhaseRealBoundaryStatement`, proved from the literature inputs as
  `phaseRealBoundary_of_inputs` in `PWExtremals/Proofs/PhaseRealBoundary.lean`.

**Verified.**
- Staging D10, CONFIRMED by reviewer D.
- Staging F13 (boundary part), CONFIRMED by reviewer F. Its Herglotz-normalization part is
  NB-087.
- The details come from the `PhaseMap` (§6, items 2–3) and `ZeroExpansion` (§6, item 6) guides.
- Implementation phase: I15 (`PeriodicBoundary` implementer), I21 (`ShiftedBoundary` implementer)
  and I23 (`PhaseRealBoundary` implementer). All three were proved in Lean by the implementers
  (files above); not counter-reviewed. They supersede the earlier case-by-case sketch, which
  invoked prime ends.

## NB-065. Lemma 6.4: the proof uses (4.4) and evenness
**Location.** Proof of Lemma 6.4 (`lem:distort`), tex 1002–1003.

**Kind.** clarification

**Issue.** "$\Psi_p(iy)=i\frac\pi2+p\pi y+o(y)$, where $o(y)$ is real" needs two inputs:
- $\operatorname{Im}\Psi_p(iy)=\pi/2$ exactly, that is (4.4), which rests on the evenness of
  $\varphi_p$;
- $\operatorname{Re}\Psi_p(iy)/y\to p\pi$, from Lemma 5.2 via $\frac{d}{dy}\operatorname{Re}
  \Psi_p(iy)=\mathscr M_p/\operatorname{Im}G_p(iy)$.

**Correction.** Tex 1002: "By the definition of $\Psi_p$ and Lemma~\ref{e:lem:correction}, we
have" → "By \eqref{eq:L-axis} and Lemma~\ref{e:lem:correction} (note that
$\frac{\dd}{\dd y}\re\Psi_p(iy)=\mathscr M_p/\im G_p(iy)$), we have".

**Lean.** `PhaseMap.PhaseDistortionStatement` (takes $\operatorname{Im}\Psi(iy)=\pi/2$ as a
hypothesis).
Status: `PhaseDistortionStatement` is proved as `phaseDistortion`
(`PWExtremals/Proofs/PhaseMap.lean`).

**Verified.** New candidate of reviewer D (also in the `PhaseMap` guide §6, item 5); not
counter-reviewed.

## NB-066. Lemma 6.4: the expansion of $\Upsilon_p$ misses the constant $\kappa_p$
**Location.** Proof of Lemma 6.4, tex 1005.

**Kind.** error

**Issue.**
- The correct expansion is $\Upsilon_p(x+iy)=\kappa_p+i\frac\pi2(p(1-2x)-1)+p\pi y+O(e^{-2\pi y})$,
  with $\kappa_p=\log\frac{\pi^2}{2^p\ell_p}$ (so $\kappa_2=-\log2$).
- The constant is real, so it only shifts $\eta=\operatorname{Im}\varrho_p(iy)$ by $O(1)$. Lemma
  6.4 is unaffected.
- *Guide only:* "uniformly in $x$" holds for all $x\in\mathbb R$, because of the quasi-periodicity
  $\Upsilon_p(z+1)=\Upsilon_p(z)-ip\pi$.

**Correction.** Tex 1005: "\Upsilon_p(x+iy)= i \frac{\pi}{2}\big(p(1-2x)-1\big)+p\pi
y+O(e^{-2\pi y})" → "\Upsilon_p(x+iy)=\kappa_p+ i \frac{\pi}{2}\big(p(1-2x)-1\big)+p\pi
y+O(e^{-2\pi y}),\quad \kappa_p=\log\frac{\pi^2}{2^p\ell_p}". Also add "(the real constant
$\kappa_p$ only shifts $\eta$ by $O(1)$)".

**Lean.** `PeriodicMap.upsilonConst`, `UpsilonAsymptoticStatement`,
`UpsilonQuasiPeriodicStatement`.
Status: `UpsilonAsymptoticStatement` and `UpsilonQuasiPeriodicStatement` are proved as
`upsilonAsymptotic` and `upsilonQuasiPeriodic` (`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.** Staging D2, CONFIRMED by reviewer D. $\kappa_p$ was confirmed numerically to 10
digits for $p\in\{0.2,0.5,1.3,2,3,6\}$; the error behaves like $c_pe^{-2\pi y}$ uniformly in $x$.

## NB-067. Lemma 6.4: why $\eta=\operatorname{Im}\varrho_p(iy)\to\infty$
**Location.** Proof of Lemma 6.4, tex 1006.

**Kind.** gap

**Issue.** Combining the two expansions uses $\eta\to\infty$, which is not shown.
$\operatorname{Re}\Upsilon_p$ is 1-periodic in $x$ and increasing in $y$, hence bounded on
$\{0<\operatorname{Im}z\le\eta_0\}$. Since $\operatorname{Re}\Upsilon_p(\varrho_p(iy))=
\operatorname{Re}\Psi_p(iy)\to\infty$, it follows that $\eta\to\infty$.

**Correction.** Tex 1006: before "the desired result follows", add "Since $\re\Upsilon_p$ is
$1$-periodic in $x$ and increasing in $y$, it is bounded on $\{0<\im z\le\eta_0\}$. As
$\re\Upsilon_p(\varrho_p(iy))=\re\Psi_p(iy)\to\infty$, we get $\eta\to\infty$, and".

**Lean.** `PhaseMap.PhaseDistortionStatement`; `PeriodicMap.UpsilonMonotoneStatement`,
`UpsilonQuasiPeriodicStatement`.
Status: `PhaseDistortionStatement` is proved as `phaseDistortion`
(`PWExtremals/Proofs/PhaseMap.lean`); `UpsilonMonotoneStatement` and `UpsilonQuasiPeriodicStatement`
are proved as `upsilonMonotone` and `upsilonQuasiPeriodic` (`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.** Staging D11, CONFIRMED by reviewer D.

## NB-068. The correction term $K$: evenness of $\omega$, boundary values, and a sign
**Location.** §6.2, definition of $\omega$ and $K$ and the reflection step, tex 1008–1011.

**Kind.** error

**Issue.**
- With $\omega(t)=\operatorname{Re}\varrho_p(it)-\frac12+\frac1p$ and $\operatorname{Re}K(0^++iy)=
  \omega(y)$, the function whose real part vanishes on $i\mathbb R$ is
  $\varrho_p-z-\frac12+\frac1p-K$.
- The text has the opposite signs on $\frac12-\frac1p$, and omits $-z$, both in
  "$\operatorname{Re}(\varrho_p(iy)+\frac12-\frac1p-K(iy))=0$" and in "$\varrho_p-K$ extends".
- *Guide only:* $\omega$ must be extended evenly ($\omega(-t)=\omega(t)$, from
  $\varrho_p(\bar z)=\overline{\varrho_p(z)}$). The evenness is used at tex 1026.
- *Guide only:* that $\operatorname{Re}K(x+iy)\to\omega(y)$ for $|y|>a_p$ (Poisson kernel) should
  be stated.

**Correction.**
- Tex 1010: "\re (\varrho_p(iy)+\tfrac12-\tfrac1p-K(i y))=0" → "\re
  (\varrho_p(iy)-\tfrac12+\tfrac1p-K(i y))=0".
- Tex 1010: "and so $\varrho_p-K$ extends" → "and so $\varrho_p-z-\tfrac12+\tfrac1p-K$ extends".
- Tex 1008: after the definition of $\omega$, add "extended to an even function, which is
  possible since $\varrho_p(\bar z)=\overline{\varrho_p(z)}$".
- Tex 1010: after "$K$ extends to a continuous function on …", add "with $\re K(iy)=\omega(y)$
  for $|y|>a_p$".

**Lean.** `PhaseMap.phaseCorrectionK` (matches for even $\omega$), `PhaseSplitting`,
`PhaseSplittingStatement`.
Status: `PhaseSplittingStatement` is proved as `phaseSplitting_of_zeroEnumeration`
(`PWExtremals/Proofs/PhaseSplitting.lean`).

**Verified.** Staging D9, CONFIRMED by reviewer D. The paragraph is on tex 1010, just before (6.5)
on tex 1011. The evenness and boundary-value points are guide only (`PhaseMap` §6, items 6–7).

## NB-069. "$R\equiv0$ when $p\ge3/2$" holds only with cutoff $0$
**Location.** §6.2, after (6.5) `eq:repr`, tex 1012.

**Kind.** clarification

**Issue.**
- With $K$ cut off at $|t|>a_p$, as written, $R\equiv0$ fails for $p\ge3/2$, $p\ne2$. It would
  force $\operatorname{Re}\varrho_p(iy)=\frac12-\frac1p$ on $(0,a_p)$, whereas $\varrho_p(iy)\to0$
  as $y\to0^+$.
- For $p\ge3/2$ the whole quadrant lies in $\Omega_p$, so one may take the cutoff $0$. Then:
  - the even extension of $\omega$ is continuous and Hölder at $0$, with $\omega(0)=\frac1p-
    \frac12$, so $K$ is bounded near $0$;
  - $R$ is entire, $o(|z|)$, real on $\mathbb R$ and imaginary on $i\mathbb R$, hence $R\equiv0$.
- The claim is not used later.

**Correction.** Tex 1012: "Note that, by our initial observation, $R\equiv 0$ when $p\ge 3/2$." →
"When $p\ge 3/2$ we may take $a_p=0$ in the definition of $\omega$ and $K$, and then $R\equiv0$."

**Lean.** No Lean statement asserts $R\equiv0$.

**Verified.** Staging D8 ("$R\equiv0$ unjustified; delete") was REFUTED by reviewer D. The literal
claim does fail, but D8's reason (a logarithmic singularity of $K$ at $0$) and its correction
(delete) are wrong: log singularities occur only at the jumps $\pm ia_p$ (toy check `kcut.py`).
This replacement entry was proposed by reviewer D and is not counter-reviewed.

## NB-070. Why $K\equiv0$ when $2/p\in\mathbb Z$
**Location.** §6.2, tex 1012 ("when $2/p$ is an integer, $K\equiv0$"). It is used for Theorem 1.3
at tex 1160.

**Kind.** clarification

**Issue.** The claim is true but given without proof, and its proof uses (8.1), which is only
displayed in §8. The proof:
- if $2/p=N$, then $\frac12-\frac1p=\frac{1-N}{2}$;
- by $\operatorname{Im}\Upsilon_p(iy)=(p-1)\frac\pi2$, $\operatorname{Im}\Upsilon_p(\frac12+iy)=-
  \frac\pi2$ and $\Upsilon_p(z+1)=\Upsilon_p(z)-ip\pi$, $\Upsilon_p$ maps the line
  $\operatorname{Re}z=\frac{1-N}2$ into $\operatorname{Im}w=\frac\pi2$;
- since $x\mapsto\operatorname{Im}\Upsilon_p(x+iy)$ is strictly decreasing and
  $\operatorname{Im}\Psi_p(iy)=\frac\pi2$, this gives $\operatorname{Re}\varrho_p(iy)=\frac12-\frac1p$;
- so $\omega\equiv0$ and $K\equiv0$.

**Correction.**
- Tex 1012: after "$K\equiv 0$", add "(if $2/p=N$, $\Upsilon_p$ maps the line $\re z=\frac{1-N}2$
  into $\im w=\frac\pi2$ by \eqref{eq:imL}, $\im\Upsilon_p(\frac12+iy)=-\frac\pi2$ and
  $\Upsilon_p(z+1)=\Upsilon_p(z)-ip\pi$; since $x\mapsto\im\Upsilon_p(x+iy)$ is strictly decreasing
  and $\im\Psi_p(iy)=\frac\pi2$, $\re\varrho_p(iy)=\frac12-\frac1p$, so $\omega\equiv0$)".
- State (8.1) and $\operatorname{Im}\Upsilon_p(\frac12+iy)=-\frac\pi2$ in §6.1, where they are
  proved.

**Lean.** `PhaseMap.PhaseAxisResonantStatement`; `PeriodicMap.UpsilonImAxisStatement`,
`UpsilonImHalfLineStatement`, `UpsilonMonotoneStatement`.
Status: `PhaseAxisResonantStatement` is proved as `phaseAxisResonant`
(`PWExtremals/Proofs/PhaseMap.lean`); `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement` and
`UpsilonMonotoneStatement` are proved as `upsilonImAxis`, `upsilonImHalfLine` and `upsilonMonotone`
(`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.** New candidate of reviewer D; not counter-reviewed. The identity
$\operatorname{Im}\Upsilon_p(\frac{1-N}2+i\eta)=\frac\pi2$ was checked numerically for $N=1,\dots,5$
(it fails for $p=0.7$).

## NB-071. The proof that $R(z)=o(|z|)$
**Location.** §6.2, the paragraph "We now prove that that $R(z)=o(|z|)$…" (tex 1014) and the
Laurent parity (tex 1016–1018).

**Kind.** gap

**Issue.**
- The argument is sketchy: "maps the half-plane $\operatorname{Re}z>a_p$ into another half-plane",
  then "a Hurwitz integral" (meant: Herglotz) and an estimate in the strip.
- The parity of the Laurent coefficients uses $R(\bar z)=\overline{R(z)}$ and
  $R(-\bar z)=-\overline{R(z)}$. "Purely imaginary on the imaginary axis" should be stated as the
  second of these.

**Correction.** Write $R(z)=\sum_{n\in\mathbb Z}d_nz^n$ in $|z|>a_p$, and replace the argument with
the reviewer's Fourier-coefficient argument, corrected in two places by the implementer (I20):

"Since $\im\varrho_p>0$, we have $\im R\ge-\im z-|K(z)|$ on $\{\re z\ge0,\ \im z>0,\ |z|\ge
b\}$ for $b>a_p$, where $|K(z)|\le C(\re z)^{-1/2}$ is integrable on circles. Also $\im
R(-\bar z)=\im R(z)$. Pairing $\im R(re^{i\theta})$ with $\sin n\theta$, and using $|\sin
n\theta|\le n\sin\theta$, gives $|d_nr^n-d_{-n}r^{-n}|\le C_n(r+1)$. Hence $d_n=0$ for $n\ge2$.
Finally $d_1=0$: compare the integrals of $R$ over $[Y,2Y]$ along $\re z=1$ and along $i\R$, by
Cauchy's theorem on the rectangle $[0,1]\times[Y,2Y]$, and use Lemma~\ref{lem:distort}."

The two corrections are:
- $\im K$ is not known to be bounded near $i\R$, so the bound $\sup|\im K|$ of the earlier
  version is replaced by the integrable bound $C(\re z)^{-1/2}$;
- $d_1=0$ does not follow directly from Lemma 6.4, so the rectangle comparison is added.

If the paper's argument is kept, at least "Hurwitz" → "Herglotz" (tex 1014).

**Lean.** `PhaseMap.PhaseSplittingStatement` (its plan item Q6(f) was rechecked by reviewer D).
It is proved as `phaseSplitting_of_zeroEnumeration` and `phaseSplitting_of_analytic` in
`PWExtremals/Proofs/PhaseSplitting.lean`, with the rectangle step `eq_zero_of_rectangle`. The
supporting files are `PWExtremals/Proofs/PhaseSplittingLaurent.lean` (Laurent coefficients) and
`PWExtremals/Proofs/PhaseSplittingKernel.lean` (bounds for $K$). See also `OddLaurentStatement`.
Status: `OddLaurentStatement` is proved as `oddLaurent` (`PWExtremals/Proofs/PhaseMap.lean`).

**Verified.** Staging D6, CONFIRMED by reviewer D, who rechecked the replacement argument. The
parity remark is from the `PhaseMap` guide (§6, item 11). Implementation phase, I20
(`PhaseSplitting` implementer): the corrected argument was proved in Lean by the implementer
(files above); not counter-reviewed.

## NB-072. Lemma 6.5: $B$ is real on $\mathbb R$; the bound and the domain of (6.7)
**Location.** §6.2, tex 1028; Lemma 6.5 (`lem:Laplace`), tex 1032–1035. The missing property is
used in the proof of Lemma 7.1, tex 1099 ("since both $B$ and $B_1$ are real").

**Kind.** gap

**Issue.**
- Lemma 6.5 does not record that $B$ is real on $\mathbb R$, i.e. $B(\bar\xi)=\overline{B(\xi)}$.
  Lemma 7.1 needs it for $T_-=\overline{T_+(\bar\cdot)}$.
- It follows from the construction ($\omega$ and the $c_k$ are real). Alternatively: $\varrho_p$
  is real on $(a_p,\infty)$, Laplace uniqueness makes $B$ real on $(0,\infty)$, and the identity
  theorem extends this.
- *Guide only:*
  - The bound $|B(\xi)|\le C_\varepsilon e^{(a_p+\varepsilon)|\xi|}$ is meant on closed substrips,
    where it is equivalent to $e^{(a_p+\varepsilon)|\operatorname{Re}\xi|}$.
  - (6.7) holds for the analytic continuation of $\varrho_p$ ($\varrho_p$ itself is defined on
    $\Omega_p\subset\mathbb H$).
  - The analyticity of the inner integral in $|\operatorname{Im}\xi|<2\pi$ (tex 1028) uses
    $\omega(t)=O(e^{-(2-\varepsilon)\pi t})$, i.e. Lemma 6.4.

**Correction.**
- Tex 1033: "There exists an even function $B$ analytic in the strip $|\im \xi|<2\pi$" → "There
  exists an even function $B$, analytic in the strip $|\im \xi|<2\pi$ and real on the real axis,".
- Tex 1028–1029: after "analytic in the strip $|\im \xi|<2\pi$", add "(by Lemma~\ref{lem:distort},
  $\omega(t)=O(e^{-(2-\varepsilon)\pi t})$)".

**Lean.** `Interfaces.LaplaceRepresentation` (carries $B(\bar\xi)=\overline{B(\xi)}$ and the bound in
the form $e^{(a+\varepsilon)|\operatorname{Re}\xi|}$), `PhaseMap.LaplaceRepresentationStatement`.
Status: `LaplaceRepresentationStatement` is proved as `laplaceRepresentation_of_splitting`
(`PWExtremals/Proofs/PhaseMap.lean`).

**Verified.**
- Staging E6, CONFIRMED by reviewer E as a gap.
- Staging D13 (staged as a clarification), CONFIRMED by reviewer D and already applied in the
  interface.
- The kind *gap* follows E6. The other items are guide only (`PhaseMap` §6, items 13 and 15).

## NB-073. It is the Borel transform of $R$, not $R$, that is entire of exponential type
**Location.** §6.2, sentence after Lemma 6.5, tex 1037.

**Kind.** error

**Issue.** $R$ is a Laurent series at $\infty$, holomorphic in $|z|>a_p$ and not entire. What is
entire of exponential type $\le a_p$ is $\sum_kc_k\xi^{2k}/(2k)!$, because
$\limsup|c_k|^{1/(2k+1)}\le a_p$.

**Correction.** Tex 1037: "from the fact that $R$ is an entire function of exponential type at
most $a_p$" → "from the fact that $\sum_k c_k\xi^{2k}/(2k)!$ is an entire function of exponential
type at most $a_p$, since $\limsup_k|c_k|^{1/(2k+1)}\le a_p$".

**Lean.** `PhaseMap.oddBorel`, `OddBorelStatement`, `BorelLaplaceStatement`.
Status: `OddBorelStatement` and `BorelLaplaceStatement` are proved as `oddBorelStatement` and
`borelLaplace` (`PWExtremals/Proofs/PhaseMap.lean`).

**Verified.** Staging D7, CONFIRMED by reviewer D.

## NB-074. Typos in §6
**Location.** §6: tex 952, 967, 987–991, 998, 999, 1008, 1010, 1014, 1016, 1025 and 1027.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 952: "let $\vartheta (x)$ be the argument of $H_p(x)$" → "… of $H_p(x+i0)$".
- Tex 967: "\(\im H_px+i0)" → "\(\im H_p(x+i0)", and "p\mathscr  \ell_p/H_p(z)" →
  "p\ell_p/H_p(z)".
- Tex 987: the factor $1/\mathscr M_p$ is missing, since $\frac{d}{dt}\Psi_p^{-1}(it)=
  iG_p/\mathscr M_p$. "\Psi_p^{-1}(it)=a+i\int_{-\frac{\pi}{2}}^t G_p(\Psi_p^{-1}(is)) \dd s" →
  "\Psi_p^{-1}(it)=a_p+\frac{i}{\mathscr M_p}\int_{-\frac{\pi}{2}}^t G_p(\Psi_p^{-1}(is)) \dd s".
- Tex 988: "$z(i\tfrac{\pi}2)$" → "$z(\tfrac{\pi}2)$"; "$0\le x \le a$" → "$0\le x\le a_p$".
- Tex 991: "$|z|=a$" → "$|z|=a_p$".
- Tex 998: stray parenthesis, "+(i(y+o(|y|))" → "+i(y+o(|y|))".
- Tex 999: "O(e^{-(2-\varepsilon)|y|})" → "O(e^{-(2-\varepsilon)\pi|y|})".
  - *Guide only:* before the reflection, only $y\to+\infty$ makes sense.
- Tex 1008: "\omega(t)=\re \varrho_p(iy)-\frac12+\frac{1}p" → "\omega(t)=\re
  \varrho_p(it)-\frac12+\frac{1}p".
- Tex 1010: "a continuous function on $\mathbb H\cup \{z=iy: |y|>a\}$" → "… on $\{\re
  z>0\}\cup\{z=iy:|y|>a_p\}$"; "in $|z|>a$" → "in $|z|>a_p$".
- Tex 1014: "taking into account \eqref{lem:distort}" → "taking into account
  Lemma~\ref{lem:distort}". The printed "(6.4)" is equation (6.4) `eq:perinter`.
  - "Hurwitz" → "Herglotz", if the argument is kept (NB-071).
  - *Not reviewed:* "We now prove that that" → "We now prove that".
- Tex 1016: "Laurent expansion about $0$" → "Laurent expansion about $\infty$" (in $|z|>a_p$).
- Tex 1025: the factor $2/\pi$ is dropped. At the start of the line, insert `\frac{2}{\pi}` before
  `\int_{t>a_p} \omega(t) \left(\int_0^{\infty} e^{-z \xi} \cos(t\xi) \dd \xi \right)`.
- Tex 1027: "\int_{t>a} \omega(t) \cos(t\xi) \dd t" → "\frac2\pi\int_{t>a_p} \omega(t) \cos(t\xi)
  \dd t". So $B_K(\xi)=\frac2\pi\int_{t>a_p}\omega(t)\cos(t\xi)\,dt$.

**Lean.** Not applicable (the Lean objects use the corrected forms, e.g. `PhaseMap.phaseCosineTransform`).

**Verified.**
- Staging D14, CONFIRMED by reviewer D. The reviewer corrected tex 968 to 967 and added the stray
  parenthesis at 998.
- The tex 967 items are also a new candidate of reviewer B.
- `\eqref{lem:distort}` is the lead's observation, checked against the `.aux`.
- From the guides (`PeriodicMap` §6, item 5; `PhaseMap` §6): tex 952, and the remark under tex
  999.
- "that that" is not reviewed.

## NB-075. §7.1: derive the amplitude formula inside $\mathbb H$
**Location.** §7.1, tex 1040–1059: (7.1)–(7.2), the sign claim (tex 1048), and the formula for
$\varphi_p$ (tex 1050).

**Kind.** simplification

**Issue.**
- The paper eliminates $G_p/H_p(\varrho_p)$ between (7.1) and (7.2) on the real line. This
  requires boundary values and branch bookkeeping for $\varphi_p^p$ and $\sin^p$.
- It also asserts without proof that $\sin(\pi\varrho_p(x))$ and $\varphi_p(x)$ have the same sign
  and that $\varrho_p'(x)>0$.
- Working inside $\mathbb H$ is cleaner. Combine the exact logarithmic identities (4.3) and (6.2)
  with $\Upsilon_p\circ\varrho_p=\Psi_p$ and $\varrho_p'=\mathscr M_pH_p(\varrho_p)/(p\ell_pG_p)$:
  - since $\arg G_p,\arg H_p\in(0,\pi)$, we get exactly $\log\varrho_p'=\log\frac{\mathscr
    M_p}{p\ell_p}+\log H_p(\varrho_p)-\log G_p$;
  - exponentiating gives $\varphi_p=\alpha_pz^{-2/p}\varrho_p'^{-1/p}\sin(\pi\varrho_p)$ on
    $\Omega_p$, with principal branches.
- This shows $\varrho_p'(\Omega_p)\cap(-\infty,0]=\emptyset$. The sign claim and $\varrho_p'>0$ on
  the real axis follow as corollaries.

**Correction.** Optional. Replace tex 1046–1050 with the interior derivation above.

**Lean.** `Amplitudes.AmplitudeIdentityStatement` (derived this way, on $\Omega_p$),
`AmplitudeRepresentationStatement`.
Status: `AmplitudeIdentityStatement` and `AmplitudeRepresentationStatement` are proved as
`amplitudeIdentity` and `amplitudeRepresentation` (`PWExtremals/Proofs/Amplitudes.lean`).

**Verified.** Staging E9, CONFIRMED by reviewer E, who re-derived the branch bookkeeping.

## NB-076. Lemma 7.1: the abscissa $a_p+\pi$ is unjustified
**Location.** Lemma 7.1 (`a:lem:amplitudes`), (7.5), tex 1067; its proof, tex 1089 and 1091.

**Kind.** gap

**Issue.**
- Summing (7.8) gives $e_\pm=O(e^{(a+\varepsilon)|\xi|+O(\sqrt{|\xi|})})$, but only
  $d=O(e^{(a+\varepsilon+\sqrt c)|\xi|})$, with $c=(1+1/p)C_\varepsilon$, where $C_\varepsilon$ is
  the constant in the bound for $B$. The constant $C_\varepsilon$ is not uniform in $\varepsilon$.
- So the bound $e^{(a_p+\pi+\varepsilon)|\xi|}$ and the abscissa $\operatorname{Re}z>a_p+\pi$ are
  not justified. They are not shown false either.
- Nothing downstream uses the value.

**Correction.**
- Tex 1067: "\quad \re z>a_p+\pi" → "\quad \re z>\sigma_p", where $\sigma_p$ is a suitable real
  number.
- Tex 1089: "bounded by a constant times $e^{(a_p+\pi+\varepsilon)|\xi|}$" → "of at most
  exponential growth".
- Tex 1091: "for $\re z>\pi+a$" → "for $\re z>\sigma_p$".

An explicit abscissa (implementer, I10):
- bounds on the real axis suffice for exchanging sum and integral;
- $e_\pm$ is fine for $\re z>a+\varepsilon$;
- for $d$, the only condition is $(1+1/p)C_\varepsilon<(\re z-a-\varepsilon)^2$, which also gives
  $\|\mathcal LB_1\|<1$;
- so (7.5) holds for $\re z>\sigma_p\coloneqq a_p+\varepsilon+(1+1/p)C_\varepsilon+1$, and $a_p+\pi$
  is not needed.

At tex 1067 one may define $\sigma_p$ this way.

**Lean.** `Amplitudes.AmplitudeLaplaceStatement` (with $\exists\sigma$), proved through
`amplitudeLaplace_of` in `PWExtremals/Proofs/AmplitudesConvolution.lean`, with abscissa
$\kappa+(1+1/p)C+1$.
Status: `AmplitudeLaplaceStatement` is proved as `amplitudeLaplace`
(`PWExtremals/Proofs/Amplitudes.lean`).

**Verified.** Staging E5 (staged as an error), CONFIRMED by reviewer E as "unjustified", not
shown false. It is classified here as a gap, following the header's definition of *error*.
Implementation phase, I10 (`Amplitudes` implementer): the explicit abscissa was proved in Lean by
the implementer (file `PWExtremals/Proofs/AmplitudesConvolution.lean`); not counter-reviewed.

## NB-077. Lemma 7.1: $B_1(t)=-tB(t)$, without the factor $1/\pi$
**Location.** Proof of Lemma 7.1, tex 1077.

**Kind.** error

**Issue.** By (6.7), $b'(z)=\int_0^\infty e^{-z\xi}(-\xi B(\xi))\,d\xi$. So $B_1(t)=-tB(t)$, not
$-tB(t)/\pi$.

**Correction.** Tex 1077: "\(B_1(t)\coloneqq -tB(t)/\pi\)" → "\(B_1(t)\coloneqq -tB(t)\)".

**Lean.** `Amplitudes.kernelOne` ($B_1(\xi)=-\xi B(\xi)$).

**Verified.** Staging E4, CONFIRMED by reviewer E. Numerically, (7.5) holds for the kernel
$B\equiv0.3$ with defect $3\cdot10^{-17}$ using $-\xi B$, and fails (defect $6\cdot10^{-4}$)
using $-\xi B/\pi$. The staging and review files cite tex 1080; the line is 1077.

## NB-078. (7.8): the factor $|\pi\xi|^{n-1}$ can be $|\xi|^{n-1}$
**Location.** (7.8) `a:eq:convolution-bounds`, first bound, tex 1086.

**Kind.** simplification

**Issue.** The printed bound $|B^{*n}(\xi)|\le C_\varepsilon^ne^{(a+\varepsilon)|\xi|}|\pi\xi|^{n-1}/
(n-1)!$ is true, but not sharp. The same induction gives $|\xi|^{n-1}$.

**Correction.** Optional. Tex 1086: "|\pi \xi|^{n-1}" → "|\xi|^{n-1}".

**Lean.** `Amplitudes.norm_convPow_le` (proved in the sharper form).

**Verified.** Staging E12 listed it as a typo; reviewer E reclassified it as a simplification
(RC9).

## NB-079. Lemma 7.2: the Phragmén–Lindelöf step
**Location.** §7.2, the paragraph before Lemma 7.2 (`a:lem:remainder`), tex 1127.

**Kind.** clarification

**Issue.**
- "$\varphi_p-E\to0$ along rays $0<|\theta|<\pi/2$, so bounded" needs a word. The representation
  (7.11) gives $\varphi_p-E\to0$ uniformly on $\operatorname{Re}z\ge X_0$, not only along rays,
  and evenness gives the same on $\operatorname{Re}z\le-X_0$.
- In the strip $|\operatorname{Re}z|\le X_0$, where $\varphi_p-E$ has exponential type,
  Phragmén–Lindelöf gives boundedness.
- Equivalently, apply it in the sectors of opening $\pi/2$ between the rays $\pm\pi/4$,
  $\pm3\pi/4$.

**Correction.** Tex 1127: replace "By the integral representation … whenever
$0<|\theta|<\frac{\pi}2$. The Phragmén--Lindel\"{o}f principle then implies that $\varphi_p-E$ is a
bounded function" with "By \eqref{a:eq:R-Laplace} and the exponential boundedness of $F$,
$\varphi_p-E\to0$ uniformly in $\re z\ge X_0$ as $|z|\to\infty$, and, $\varphi_p-E$ being even,
also in $\re z\le -X_0$. The Phragmén--Lindel\"{o}f principle in the strip $|\re z|\le X_0$ then
implies that $\varphi_p-E$ is a bounded function".

**Lean.** `FourierContinuation.ExactCosineStatement` (plan via `PhragmenLindelof.vertical_strip`).
Status: `ExactCosineStatement` is proved as `exactCosine`
(`PWExtremals/Proofs/FourierContinuation.lean`).

**Verified.** Staging E7, CONFIRMED by reviewer E.

## NB-080. $F\equiv0$ follows from the injectivity of the Laplace transform
**Location.** §7.3, first sentence, tex 1140.

**Kind.** clarification

**Issue.** "The proof of Lemma 7.2 shows that $F\equiv0$": the proof shows that the Laplace
transform of $F$ vanishes on a half-plane. $F\equiv0$ then follows because the Laplace transform
is injective on continuous functions.

**Correction.** Tex 1140: "The proof of Lemma~\ref{a:lem:remainder} shows that $F\equiv 0$" →
"The proof of Lemma~\ref{a:lem:remainder} shows that $\int_0^\infty e^{-zt}F(t)\dd t=0$ for large
$\re z$, so $F\equiv0$ by the injectivity of the Laplace transform ($F$ is continuous)".

**Lean.** `FourierContinuation.RemainderVanishesStatement`.
Status: `RemainderVanishesStatement` is proved as `remainderVanishes`
(`PWExtremals/Proofs/FourierContinuation.lean`).

**Verified.** Staging E8, CONFIRMED by reviewer E.

## NB-081. §7.3: positivity at $\pm\pi$ and the integer case
**Location.** §7.3, tex 1159–1160.

**Kind.** clarification

**Issue.**
- Positivity at $\xi=\pi$ uses $T_+(0)=1$ and $\alpha_p>0$, that is $\mathscr M_p>0$ and
  $\ell_p>0$. The value is $\alpha_p\pi(2\pi)^{1-2/p}/\Gamma(2/p)$.
- "When $2/p$ is an integer, $T$ is an entire function of exponential type because $K$ vanishes"
  compresses three steps:
  - $K\equiv0$ makes $B$ entire of exponential type, by (6.6);
  - then $T_\pm$ are entire, by the bounds (7.8) on all of $\mathbb C$;
  - the entire extension of $\widehat\varphi_p$ from $(-\pi,\pi)$ is
    $\frac{\alpha_p\pi}{\Gamma(N)}(\pi-\xi)^{N-1}T_+(i(\pi-\xi))$, which agrees with
    $\widehat\varphi_p$ on $(-\pi,0)$ by (7.14).

**Correction.**
- Tex 1159: "which is positive at $\xi=\pi$ by Lemma~\ref{a:lem:amplitudes}" → "which at $\xi=\pi$
  equals $\alpha_p\pi(2\pi)^{1-2/p}/\Gamma(\frac2p)>0$ by Lemma~\ref{a:lem:amplitudes} ($T_+(0)=1$)".
- Tex 1160: "When $2/p$ is an integer, $T$ is an entire function of exponential type because the
  function $K$ in the representation \eqref{eq:repr} vanishes." → "When $2/p=N$ is an integer, the
  function $K$ in \eqref{eq:repr} vanishes, so $B$ is entire of exponential type by
  \eqref{eq:Rsum}. By \eqref{a:eq:convolution-bounds}, $T_\pm$ are then entire, and
  $\frac{\alpha_p\pi}{\Gamma(N)}(\pi-\xi)^{N-1}T_+(i(\pi-\xi))$ is an entire extension of
  $\widehat\varphi_p$ from $(-\pi,\pi)$ (it agrees with $\widehat\varphi_p$ on $(-\pi,0)$ by
  \eqref{a:eq:reflection-h})."

**Lean.** `FourierContinuation.AnalyticityStatement`; `PhaseMap.LaplaceEntire`,
`LaplaceRepresentationResonantStatement`; `Amplitudes.AmpTEntireStatement`.
Status: `AnalyticityStatement` is proved as `analyticity`
(`PWExtremals/Proofs/FourierContinuation.lean`); `LaplaceRepresentationResonantStatement` is proved
as `laplaceRepresentationResonant_of_splitting` (`PWExtremals/Proofs/PhaseMap.lean`);
`AmpTEntireStatement` is proved as `ampTEntire` (`PWExtremals/Proofs/Amplitudes.lean`).

**Verified.** Staging E11 (these parts), CONFIRMED by reviewer E. The details are from the
`FourierContinuation` guide (§6, items 7–8).

## NB-082. Typos in §7
**Location.** §7: tex 1048, 1051, 1060, 1075, 1092, 1115, 1131, 1132, 1136, 1139, 1145 and 1157.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 1048: "\(\sin(\varrho_p(x))\) and \(\varphi_p(x)\) have the same sign" →
  "\(\sin(\pi\varrho_p(x))\) …".
- Tex 1051: "Noe writing" → "Now writing".
- Tex 1060: "the branch of $z^{-\alpha}$" → "the branch of $z^{-2/p}$" ($\alpha$ is undefined and
  clashes with $\alpha_p$).
- Tex 1075, (7.7): "e^{i\pm \pi(\frac12-\frac1p)}" → "e^{\pm i\pi(\frac12-\frac1p)}", and
  "\frac{(-i\pi)^m}{m!}" → "\frac{(\pm i\pi)^m}{m!}".
- Tex 1092: "is $\Gamma(\alpha) z^{-r}$" → "is $\Gamma(r) z^{-r}$".
- Tex 1115 and 1132: "s^{\alpha-1}" → "s^{\frac2p-1}".
- Tex 1131, 1136 and 1157: "c_p" → "\alpha_p". $c_p$ is never defined; it is $\alpha_p$, as in
  the definition of $E$.
- Tex 1139, subsection title: "\((1-x^2/\pi^2)^{1-\frac2p}\,\widehat{\varphi}_p(\xi)\)" →
  "\((\pi^2-\xi^2)^{1-\frac2p}\,\widehat{\varphi}_p(\xi)\)". The title mixes $x$ and $\xi$; the
  text uses $(\pi^2-\xi^2)^{1-2/p}$.
- Tex 1145, second display of §7.3: "(2\pi-i(\pi-it))^{\frac2p-1}T_-(i(2\pi-i(\pi-it))" →
  "(\pi+it)^{\frac2p-1}T_+(i(\pi+it))". This uses $T_-(t-i\pi)=T_+(i\pi-t)$ and
  $e^{-i\pi(\frac12-\frac1p)}(t-i\pi)^{\frac2p-1}=(\pi+it)^{\frac2p-1}$.

**Lean.** Not applicable.

**Verified.**
- Staging E12, CONFIRMED by reviewer E. The tex 1145 identity was confirmed numerically for
  $p\in\{0.3,0.8,1.7,3,9\}$.
- Staging E11 ($c_p$, $s^{\alpha-1}$), CONFIRMED by reviewer E.
- Tex 1060 is a new candidate of reviewer E.

## NB-083. $J_p$ is singular at $0$
**Location.** §8, definition of $J_p$ and the sentence after it, tex 1303–1304.

**Kind.** error

**Issue.**
- $0$ lies in the closed right half-plane, and $\varrho_p(0)=0$. So $\sin(\pi\varrho_p(0))=0$
  while $\varphi_p(0)=1$, and "$J_p$ is analytic in the closure of the right half-plane" is false
  at $0$. For example, $J_2(z)=e^{i\pi z}/(\pi z)$.
- For $p>2$: near $0$, $\Psi_p=\log z+O(1)$ and $\Upsilon_p(w)=(p-1)\log w+c$ with $c$ real. Hence
  $\varrho_p\approx Cz^{1/(p-1)}$, and $|J_p(z)|\asymp|z|^{-1/(p-1)}$. This is integrable, so a
  small arc around $0$ contributes nothing in the limit.
- By the amplitude identity, $J_p=\alpha_pz^{-2/p}\varrho_p'^{-1/p}e^{i\pi\varrho_p}$ on
  $\Omega_p$. This makes analyticity at the $\tau_n$ (and elsewhere) immediate.

**Correction.** Tex 1304: "which is analytic in the closure of the right half-plane because
$\varrho_p(\tau_n)=n$ and $p>2$" → "which is analytic in the closed right half-plane minus $0$
(by \eqref{a:eq:amplitude}, $J_p=\alpha_pz^{-2/p}(\varrho_p')^{-1/p}e^{i\pi\varrho_p}$), and
satisfies $|J_p(z)|=O(|z|^{-1/(p-1)})$ as $z\to0$". The zeros of the denominator are treated in
NB-084.

**Lean.** `Positivity.jFun` (`jFun 2 id` $=e^{i\pi z}/(\pi z)$), `IsContourKernel`.

**Verified.** Staging E1 (first part), CONFIRMED by reviewer E. $J_2=e^{i\pi z}/(\pi z)$ holds
exactly. The local analysis for $p>2$ was re-derived by reviewer E. The amplitude form is from the
`Positivity` guide (§6, items 1 and 4).

## NB-084. Zeros of $\sin(\pi\varrho_p)$ on the imaginary axis, and $0<u<\pi/2$
**Location.** §8, tex 1304–1305 and 1314–1316.

**Kind.** gap

**Issue.**
- In the closed right half-plane the zeros of $\sin(\pi\varrho_p)$ are $0$ and the $\tau_n$.
- (8.1) alone does not exclude zeros on the imaginary axis. The source does cite
  $\operatorname{Im}\Upsilon_p(\frac12+iy)=-\frac\pi2$ at tex 1316. The missing ingredient is the
  strict monotonicity of $x\mapsto\operatorname{Im}\Upsilon_p(x+i\eta)$, which holds since
  $\operatorname{Im}(p\ell_p/H_p)<0$.
- Together these give $0<\operatorname{Re}\varrho_p(iy)<\frac12$. This also uses $p>2$, through
  $(p-1)\frac\pi2>\frac\pi2$.

**Correction.**
- Tex 1304: "has no other zeros in the closure of the right half-plane than $\tau_1, \tau_2,
  \ldots$, because" → "has no zeros in the closed right half-plane other than $0$ and
  $\tau_1,\tau_2,\ldots$: on the imaginary axis $0<\re\varrho_p(iy)<\frac12$ (see below), because
  of".
- Tex 1314: "because of \eqref{eq:imL} and the additional fact that" → "because of
  \eqref{eq:imL} (where $(p-1)\frac\pi2>\frac\pi2$ as $p>2$), the strict decrease of
  $x\mapsto\im\Upsilon_p(x+i\eta)$ (as $\im(p\ell_p/H_p)<0$), and the additional fact that".

**Lean.** `Positivity.PhaseStripStatement`, `re_mem_Ioo_of_im_strictAnti`, `phaseStrip` (proved);
`PeriodicMap.UpsilonMonotoneStatement`, `UpsilonImAxisStatement`, `UpsilonImHalfLineStatement`.
Status: `UpsilonMonotoneStatement`, `UpsilonImAxisStatement` and `UpsilonImHalfLineStatement` are
proved as `upsilonMonotone`, `upsilonImAxis` and `upsilonImHalfLine`
(`PWExtremals/Proofs/PeriodicMap.lean`).

**Verified.** Staging E2, CONFIRMED by reviewer E. The proved `re_mem_Ioo_of_im_strictAnti` shows
that these ingredients suffice.

## NB-084a. §8: the formula for $\widehat\varphi_p$ needs Abel summation, since $\varphi_p\notin L^1$
**Location.** §8, tex 1306–1310 ("we may write $\widehat\varphi_p(\xi)=2\lim_{R\to\infty}\im\int_0^R
J_p(x)\cos(\xi x)\dd x$"). The result is (1.7), tex 182–184.

**Kind.** gap

**Issue.**
- §8 only evaluates the improper integral $\lim_{R\to\infty}2\int_0^R\varphi_p(x)\cos(\xi x)\,dx$.
- For $p>2$, $\varphi_p\notin L^1$. So it is not justified that this limit equals
  $\widehat\varphi_p(\xi)$, the Fourier transform given by Theorem 1.3.

**Correction.** After the display at tex 1308, add: "Since $\varphi_p\notin L^1$ for $p>2$, we
justify this by Abel summation. Replacing $J_p(z)$ by $J_p(z)e^{-\varepsilon z}$, the argument below
evaluates $2\int_0^\infty\varphi_p(x)e^{-\varepsilon x}\cos(\xi x)\dd x$, which is the Poisson
integral of $\widehat\varphi_p$. As $\varepsilon\to0$, it tends to $\widehat\varphi_p(\xi)$ for
$|\xi|<\pi$, by the continuity of $\widehat\varphi_p$ (Theorem~\ref{thm:analyticity})."

**Lean.** `Positivity.PositiveIntegralStatement` is conditional. It is concluded by `positiveIntegral`
(`PWExtremals/Proofs/Positivity.lean`) through the damped identity (`damped_identity`,
`tendsto_coshTransform_damped`, `damped_cosine`), from `ContourKernelStatement` (NB-085), now proved;
the literature-only version is `positiveIntegral_of_literature` (`PWExtremals/Proofs/Formula17.lean`).

**Verified.** Implementation phase, I19 (`Positivity` implementer): proved in Lean by the
implementer (file `PWExtremals/Proofs/Positivity.lean`); not counter-reviewed.

## NB-085. The contour move needs $|J_p(z)|\le C|z|^{-2/p}e^{-\pi\operatorname{Im}z}$, and that bound needs an argument
**Location.** §8, tex 1311. The bound for $K_p$ is claimed in the introduction, tex 180–182.

**Kind.** gap

**Issue.**
- "$|J_p(z)|\le Ce^{-\pi\operatorname{Im}z}$ in the closure of the first quadrant by Lemma 6.5"
  fails in three ways:
  - (a) It is false near $0$ (NB-083).
  - (b) It is insufficient at infinity: with it, the large arc (or the right edge of a rectangle)
    contributes $O(1)$, not $o(1)$.
  - (c) Lemma 6.5 covers only $\operatorname{Re}z>a_p$, not a neighbourhood of the imaginary axis.
- The correct bound is $|J_p(z)|\le C|z|^{-2/p}e^{-\pi\operatorname{Im}z}$ on the closed first
  quadrant minus $0$.
  - At $p=2$ it is an equality, since $|J_2|=\pi^{-1}|z|^{-1}e^{-\pi\operatorname{Im}z}$.
  - Near $0$ it needs $1/(p-1)<2/p$, i.e. $p>2$. This is where $p>2$ is used.
- The bound needs $\operatorname{Im}\varrho_p(z)\ge\operatorname{Im}z-C$ and $|\varrho_p'|\ge c$ up
  to the imaginary axis.
- Lemma 6.4 gives only $\operatorname{Im}\varrho_p(iy)=y+o(y)$, and $e^{-\pi(y+o(y))}$ is not
  $O(e^{-\pi y})$.
- The same bound is what proves the claim of the introduction (tex 181) that
  $K_p(y)\le Cy^{-2/p}e^{-\pi y}$, which §8 does not otherwise prove. The factor $y^{-2/p}$ matters
  at both ends: $K_p(y)\asymp y^{-1/(p-1)}$ as $y\to0^+$, and $K_p(y)\sim\alpha_p\sin(2\pi/p)
  y^{-2/p}e^{-\pi y}$ as $y\to\infty$.

**Correction.** (complete; the bound and the asymptotics below are proved in Lean, see NB-085a for
a simpler route to the asymptotics) Replace tex 1311 with:

"This is justified when $|\xi|<\pi$ because $|J_p(z)|\le C|z|^{-2/p}e^{-\pi\im z}$ on the closed
first quadrant minus $0$. This follows from $J_p=\alpha_pz^{-2/p}(\varrho_p')^{-1/p}e^{i\pi\varrho_p}$,
from the local behaviour of $\varrho_p$ at $0$, and from the uniform asymptotics
$\varrho_p(z)=z+\frac12-\frac1p+O(1/|z|)$, $\varrho_p'(z)=1+O(1/|z|)$ on $\{\re z\ge0,\
|z|>a_p\}$. These asymptotics come from \eqref{eq:repr}–\eqref{eq:Rsum}: $R$ is analytic there,
and $K$ is the Cauchy integral of the real-analytic, exponentially decaying $\omega$. In
particular $\im\varrho_p(iy)=y+O(1/y)$. The factor $|z|^{-2/p}$ makes the integral over the large
arc tend to $0$, and the small arc around $0$ contributes nothing. Taking $z=iy$ gives
$K_p(y)=\re J_p(iy)\le Cy^{-2/p}e^{-\pi y}$."

**Lean.** `Positivity.ContourKernelStatement` is proved as `contourKernel` / `contourKernel_of_inputs`
(`PWExtremals/Proofs/ContourKernel.lean`, `ContourKernelLocal.lean`), and the uniform asymptotics
`PhaseMap.PhaseQuadrantAsymptoticStatement` as `phaseQuadrantAsymptotic_of_inputs`
(`PWExtremals/Proofs/PhaseQuadrantAsymptotic.lean`), both from literature inputs and Schwarz
reflection. Formula (1.7) is `positiveIntegral_of_literature` and the absolute monotonicity
`absolutelyMonotone_of_literature` (`PWExtremals/Proofs/Formula17.lean`), for every $p>2$,
conditional only on literature inputs.

**Verified.**
- Staging E1 (main part) and E3, CONFIRMED by reviewer E.
- The supporting argument was a new candidate of reviewer E ("argued plausible, not verified");
  it is now proved in Lean by the implementer (not counter-reviewed as prose).
- Numerically, for the model kernel $e^{i\pi z}$, the quarter-arc term stays $O(1)$ for $R\le160$;
  with the factor $|z|^{-2/3}$ it decays like $R^{-2/3}$.

## NB-085a. Asymptotics of $\varrho_p$ up to the imaginary axis without the Cauchy integral $K$

**Location.** §8, tex 1311; §6.2 (complements NB-085).
**Kind.** simplification
**Issue.** The uniform asymptotics of $\varrho_p$ in the closed quadrant are derived through the
Cauchy integral $K$ of (6.6), which needs boundary estimates.
**Correction.** $\Lambda(z)=i(\Psi_p(z)-\kappa_p)/(\pi p)-z+1/(2p)$ is holomorphic on $\mathbb H$ with
$\Lambda(-\bar z)=-\overline{\Lambda(z)}$ by (4.2); it is $O(1/|z|)$ on $\arg z=\pi/4$ by Lemma 6.5, so
Phragmén–Lindelöf on $|\operatorname{Re}z|\le\operatorname{Im}z$ gives
$\Psi_p(z)=\kappa_p-i\pi pz+i\pi/2+O(1/|z|)$ there, hence $\varrho_p=z+\frac12-\frac1p+O(1/|z|)$
and, by Cauchy's estimate, $\varrho_p'=1+O(1/|z|^2)$. Optional.
**Lean.** `PhaseQuadrantAsymptoticAux.lam`, `lam_neg_conj`, `exists_norm_mul_lam_le`,
`im_cauchyG_ge`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-085b. §8 needs $\varrho_p$ continued across all of $(0,\infty)$ with $\varrho_p'>0$

**Location.** §8, tex 1303–1304; §6.2, tex 990–993.
**Kind.** gap
**Issue.** §6 continues $\varrho_p$ only across $x>a_p$, and "$\varrho_p(\tau_n)=n$" does not give the
analyticity of $J_p$ at $\tau_n$.
**Correction.** Add: "for $p\ge3/2$, $\varrho_p$ has real boundary values on all of $(0,\infty)$,
extends by Schwarz reflection, and $\varrho_p'>0$ there since $\operatorname{Im}\varrho_p>0$ in
$\mathbb H$."
**Lean.** `ContourKernelAux.exists_tendsto_phase_real`, `exists_schwarz_extension`,
`exists_continued_phase`, `deriv_pos_of_im_pos`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-085c. The bound for $J_p$ at $0$ needs only $|\sin(\pi\varrho_p(z))|\ge c|z|^{2/p}$

**Location.** §8, tex 1304 (complements NB-083).
**Kind.** simplification
**Issue.** The bound near $0$ is argued via $\varrho_p\asymp|z|^{1/(p-1)}$ and boundary regularity of
$H_p$ at $0$.
**Correction.** With $|J_p|\le|\varphi_p|/|\sin(\pi\varrho_p)|$, $e^{\operatorname{Re}\Upsilon_p(\varrho_p(z))}
=e^{\operatorname{Re}\Psi_p(z)}\asymp|z|$ and $e^{\operatorname{Re}\Upsilon_p(w)}\le C|w-n|^{p-1}$ near
integers (identity (6.3), Harnack for $\operatorname{Im}H_p$ in the cone, monotonicity of
$\operatorname{Re}\Upsilon_p$ in $\operatorname{Im}w$ below it), one gets
$c\,e^{2\operatorname{Re}\Upsilon_p(w)}\le|\sin\pi w|^p$ for $p\ge2$; neither
$\varrho_p\asymp|z|^{1/(p-1)}$ nor boundary regularity of $H_p$ at $0$ is needed. Optional.
**Lean.** `ContourKernelAux.exists_le_norm_sin_rpow`, `exists_exp_re_upsilon_le`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-086. Typos in §8
**Location.** §8: tex 1195 (section title) and tex 1304.

**Kind.** typo

**Issue.** Misprints and wrong labels at the lines listed below.

**Correction.**
- Tex 1195: "Absolute monotonicty" → "Absolute monotonicity".
- Tex 1304: "$\sin(\pi \varrho_p z))$" → "$\sin(\pi\varrho_p(z))$".

**Lean.** Not applicable.

**Verified.** Staging E13, CONFIRMED by reviewer E.

## NB-087. §9: the normalization of the Herglotz representation of $\mu_p$
**Location.** §9, tex 1325.

**Kind.** clarification

**Issue.** "since $\mu_p(z)\to z$ when $z\to\infty$" is not enough to remove the constant term of
the Herglotz representation: $\mu_p(z)/z\to1$ allows a constant. One needs $\mu_p(z)-z\to0$. This
follows from Lemma 6.5: $\varrho_p(w)=w-c+O(1/w)$ with $c=\frac1p-\frac12$, and
$\mu_p(z)=\varrho_p^{-1}(z-c)$. Alternatively, it follows from the oddness
$\mu_p(-\bar z)=-\overline{\mu_p(z)}$, but oddness is not needed.

**Correction.** Tex 1325: "since $\mu_p(z)\to z $ when $z\to \infty$" → "since $\mu_p(z)-z\to0$
when $z\to\infty$ (by Lemma~\ref{lem:Laplace}, as $\mu_p(z)=\varrho_p^{-1}(z-\frac1p+\frac12)$)".

**Lean.** `ZeroExpansion.IntegerCaseHerglotzStatement` is proved as `integerCaseHerglotz`
(`PWExtremals/Proofs/IntegerCaseHerglotz.lean`), from the literature inputs of §§2–6, which supply
$\mu_p(z)-z\to0$ and $\mu_p(s_n)=\tau_n$ (earlier listed as missing hypotheses).

**Verified.** Staging F13 (normalization part), CONFIRMED by reviewer F with a correction: F13's
"needs $\mu_p(-\bar z)=-\overline{\mu_p(z)}$" is too strong. The text is reviewer F's new
candidate.

## NB-087a. §6.1: limits of $\Upsilon_p$ at the integers

**Location.** §6.1, tex 974–976; used in §9, tex 1324–1329.
**Kind.** gap
**Issue.** Continuity of $\mu_p$ at $\pm c$ and at the $N-2$ points $x\in(-c,c)$ with
$x-c\in\mathbb Z$ needs the limits of $\Upsilon_p$ at the integers; the boundary correspondences
(NB-064, NB-088) do not give them.
**Correction.** Add after tex 975: "As $z\to n$ in $\mathbb H$, $\Upsilon_p(z)\to\log\cos(\pi p/2)
-i(\pi pn+\pi(1-p)/2)$ if $p<1$, and $\operatorname{Re}\Upsilon_p(z)\to-\infty$ if $p\ge1$
($\operatorname{Im}\Upsilon_p$ is squeezed by its monotonicity on horizontal lines; another cluster
value of $\operatorname{Re}\Upsilon_p$ would, by the intermediate value theorem on half-discs, give a
cluster value of $\Upsilon_p$ in $\Sigma_p$)."
**Lean.** `IntegerCaseHerglotzAux.tendsto_upsilon_corner` ($p<1$),
`tendsto_re_upsilon_zero_atBot` ($p\ge1$), in `PWExtremals/Proofs/IntegerCaseHerglotz*.lean`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-087b. §9: evenness of $\operatorname{Im}\mu_p$

**Location.** §9, tex 1329.
**Kind.** gap
**Issue.** "$\operatorname{Im}\mu_p(x)$ is an even function" is asserted without proof.
**Correction.** Add: "since $\mu_p(-\bar z)=-\overline{\mu_p(z)}$, by (4.2) and
$\Upsilon_p(-\bar z-(N-1))=\overline{\Upsilon_p(z)}+i\pi$ (which follows from
$H_p(-\bar z)=-\overline{H_p(z)}$, (8.1) and quasi-periodicity)". NB-087's remark that oddness is not
needed covers only the normalization.
**Lean.** `IntegerCaseHerglotzAux.upsilon_neg_conj`, `upsilon_neg_conj_sub`, `Setup.muMap_neg_conj`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-088. §9: identification of the Herglotz measure of $\mu_p$
**Location.** §9, tex 1323–1329.

**Kind.** gap

**Issue.**
- That the Herglotz measure of $\mu_p$ is $\pi^{-1}\operatorname{Im}\mu_p(x)\,dx$ on $[-c,c]$,
  with $c=\frac1p-\frac12$ and no mass outside, follows from the Stieltjes inversion formula, once
  $\mu_p$ extends continuously to $\mathbb H\cup\mathbb R$ with real values off $[-c,c]$.
- The absence of point masses at $\pm c$ needs the continuity of $\mu_p$ at $\pm c$. That
  continuity holds:
  - for $p<1$, $\mu_p(c)=\Psi_p^{-1}(\Upsilon_p(0))\in(0,\tau_1)$, where
    $\Upsilon_p(0)=\log\cos\frac{\pi p}2-i\frac{\pi(1-p)}2$ is a smooth point of
    $\partial S_0^+\subset\partial\Delta_p$;
  - for $p=1$, $\mu_1(\pm\frac12)=0$.
- *Guide only:* the support claim uses the analytic continuation across $|x|>c$ with real values.

**Correction.** Tex 1325: after "must take the form", add "(by the Stieltjes inversion formula,
$\mu_p$ being continuous on $\Hp\cup\R$ and real on $\R\setminus[-c,c]$, $c=\frac1p-\frac12$; at
$\pm c$, $\mu_p(c)=\Psi_p^{-1}(\Upsilon_p(0))$ is finite, $\Upsilon_p(0)$ being a smooth point of
$\partial S_0^+$ when $p<1$)".

The continuity of $\mu_p$ at finite boundary points follows from the boundary correspondences of
$\Psi_p$ and $\Upsilon_p$, now proved (NB-064).

**Lean.**
- `Inputs.StieltjesInversionInput` (literature input, assumed by `theorem14_of_literature'`), now
  proved from Tau Ceti: `stieltjesInversionInput_holds`
  (`PWExtremals/Literature/StieltjesInversion.lean`); `theorem14_final` does not assume it.
- `ZeroExpansion.IntegerCaseHerglotzStatement` is proved, from the literature inputs of §§2–6
  (bundle `MainAssemblyAux.LiteratureInputs p`), as `integerCaseHerglotz`
  (`PWExtremals/Proofs/IntegerCaseHerglotz.lean` and `IntegerCaseHerglotzBoundary`, `…Periodic`,
  `…Measure`). The statement is true; its own hypotheses do not give the §3 boundary values of
  $\Psi_p$ or $\tau_n-s_n\to0$, hence the inputs. Both `HasBoundaryCorrespondence` hypotheses and
  `PeriodicBoundaryArcStatement` are unused. The case $N=1$ ($p=2$, $c=0$) is covered.
- `HerglotzZeroData`; `IntegerCaseHerglotzAux.herglotzZeroData_of_boundaryData`,
  `Setup.tendsto_psiInv_zero` ($\mu_p(s_n)=\tau_n$ for all $n\ge1$, by a crosscut seeded by
  $\varrho_p(\tau_n)=n$), `Setup.tendsto_psiInv_origin` ($\mu_1(\frac12)=0$, $\mu_2(0)=0$).

**Verified.** New candidate of reviewer F (also `ZeroExpansion` guide §6, item 8); not
counter-reviewed. The geometry of $\Upsilon_p(0)$ was checked numerically for $p=2/3$ (review F,
`hp_local.py`). The apply status changed to "yes" once the boundary correspondence was proved
(I15, I21). The Stieltjes step and the endpoint value $\mu_1(\pm\frac12)=0$ (a crosscut at $0$,
using $W_p(z)-\log z\to0$) are now proved in Lean by the implementer. The argument also covers
$N=1$; "$N\ge2$" at tex 1321 is kept in the corrected tex, since at $p=2$ the radius $2p/(2-p)$ is
undefined (all $a_{p,j}=0$, NB-005).

## NB-089. §9: a factor $2$ is missing in the even reduction of the Herglotz formula
**Location.** §9, second form of the Herglotz representation of $\mu_p$, tex 1327–1328.

**Kind.** error

**Issue.** $\frac1{x-z}-\frac1{x+z}=\frac{2z}{x^2-z^2}$. So
$\frac1\pi\int_{-c}^c\frac{m(x)}{x-z}dx=-\frac{2}{\pi z}\int_0^c\frac{m(x)}{1-x^2/z^2}dx$ for even
$m$. The source has $\frac1{\pi z}$.

**Correction.** Tex 1327: "z-\frac{1}{\pi z}\int_{0}^{\frac1p-\frac12}" →
"z-\frac{2}{\pi z}\int_{0}^{\frac1p-\frac12}".

**Lean.** `ZeroExpansion.herglotzCoeff` ($a_j=\pi^{-1}\int_{-c}^cx^{2j}m$; the docstring records the
missing factor).

**Verified.** Staging F9, CONFIRMED by reviewer F.

## NB-090. §9: convergence on the boundary circle is not proved
**Location.** §9, tex 1329–1330; the claim is in Theorem 1.4 (tex 199) and the abstract (tex 91).

**Kind.** gap

**Issue.**
- The source proves convergence only for $|w|<\frac{2p}{2-p}=1/c$. On the circle,
  $\sum_ja_jc^{-2j-1}=\pi^{-1}\int_{-c}^cm(x)\,c/(c^2-x^2)\,dx=\pi^{-1}\int_{-c}^cm(x)/(c-x)\,dx$,
  by evenness.
- So convergence on the circle is equivalent to $\int_0^c\operatorname{Im}\mu_p(x)/(c-x)\,dx<\infty$.
- Divergence outside the closed disc follows from $\operatorname{Im}\mu_p>0$ near $c$.
- Neither direction is argued in the paper.

**Correction.** Add after tex 1330 (complete argument, proved in Lean; it replaces the local
corner analysis previously proposed here):

"On $|w|=\frac{2p}{2-p}$ the series converges if and only if $\int_0^c\im\mu_p(x)(c-x)^{-1}\dd
x<\infty$. Now $\mu_p$ is real and continuous on $(c,\infty)$, $c=\frac1p-\frac12$, with
$\mu_p(c+1)=\tau_1>0$. It has no zero in $(c,c+1)$: at a zero $x_0$, $\Psi_p(\mu_p(z))=\log\mu_p(z)+O(1)$
would be unbounded as $z\to x_0$, while $\Upsilon_p(z-c)$ tends to a finite point of $\partial S_0^+$.
Hence $\mu_p>0$ on $(c,c+1)$, that is, $\pi^{-1}\int\im\mu_p(t)/(x-t)\dd t=x-\mu_p(x)<x$ there, and
$x\downarrow c$ gives $\int\im\mu_p(t)/(c-t)\dd t<\infty$. Outside the closed disc the series
diverges, because $\im\mu_p>0$ near $c$ (Pringsheim)."

(The local rates $\im\mu_p(c-t)\asymp t^{1-p}$ for $p<1$ and $\asymp\log^{-2}(1/t)$ for $p=1$, found
by reviewer F, are not needed and are not verified in Lean.)

**Lean.** `ZeroExpansion.EndpointIntegrabilityStatement` is proved, from the literature inputs of
§§2–6, Schwarz reflection and uniqueness, as `endpointIntegrability` and
`endpointIntegrability_of_literature` (`PWExtremals/Proofs/EndpointIntegrability.lean`,
`EndpointIntegrabilityAux.lean`); it does not use `IntegerCaseHerglotzStatement` or Stieltjes
inversion. `HerglotzRadiusStatement` is proved as `herglotzRadius`
(`PWExtremals/Proofs/ZeroExpansion.lean`).

**Verified.** Staging F11, CONFIRMED by reviewer F. The argument above is proved in Lean by the
implementer; not counter-reviewed as prose.

## NB-089a. §9: the Herglotz density is determined by the zeros

**Location.** §9, tex 1323–1328.
**Kind.** clarification
**Issue.** The identification of $\mu_p$ with a Herglotz function is argued through Schwarz
reflection and Stieltjes inversion.
**Correction.** In the integer case $\varrho_p(w)=w-c+\sum c_kw^{-2k-1}$ is holomorphic at $\infty$
($K\equiv0$ in (6.5)). Any $M(z)=z+\pi^{-1}\int m(x)/(x-z)\dd x$ with $M(s_n)=\tau_n$ for large $n$
therefore satisfies $\varrho_p(M(z))=z-c$ near $\infty$ (identity theorem in $1/z$), hence equals
$\mu_p$ on $\mathbb H$. This uses neither Schwarz reflection of $\mu_p$ nor Stieltjes inversion.
Optional.
**Lean.** `EndpointIntegrabilityAux.shiftedMap_herglotzMap_eq`, `exists_resonant_laurent`,
`exists_forall_eq_of_interpolation`.
**Verified.** Proved in Lean by the implementer; not counter-reviewed.

## NB-091. §9: the radius-$0$ argument for $2/p\notin\mathbb Z$
**Location.** §9, tex 1332–1335.

**Kind.** gap

**Issue.**
- "If the inverse map $g^{-1}$ extends to be analytic at $0$, then so does $g$" conflates $g$,
  which is analytic only in a sector, with its asymptotic series. A convergent asymptotic series
  need not sum to the function.
- "By lack of symmetry" needs an argument.

**Correction.** Replace tex 1335, from "If the inverse map" to "in any domain $|z|>R$.", with:

"By Watson's lemma applied to \eqref{eq:Laplace}, the coefficients of the expansion in odd powers
of $1/z$ are $B^{(2j)}(0)$. By reversion of odd series, the expansions in powers of
$1/(n+\frac1p-\frac12)$ and of $1/\tau_n$ have a positive radius of convergence simultaneously. If
they did, then $B$ would be entire of exponential type (identity theorem in the strip). Hence
$\varrho_p(z)-z-\frac12+\frac1p=\sum_jB^{(2j)}(0)z^{-2j-1}$ would be holomorphic at $\infty$, with
real odd coefficients, so $\re\varrho_p(iy)=\frac12-\frac1p$. Then, by \eqref{eq:L-axis},
$\Upsilon_p$ maps the line $\re z=\frac12-\frac1p$ into $\im w=\frac\pi2$, and reflection makes
$\Sigma_p$ symmetric about $v=\frac\pi2$. This forces $2/p\in\Z$, since the tip of $S_n^+$ must be
mirrored onto another tip, which gives $p(n+m)=-2$."

Details from the implementation (all formalized):
- (I16) Watson's lemma needs no derivative bounds: use the even Taylor polynomial of $B$ at $0$,
  the growth of $B$ on $[0,\infty)$, and one Gamma integral.
- (I17) The reversion is analytic. A convergent expansion gives $\tau/s=Q(1/s)+O(s^{-m})$. Inverting
  $G(w)=w/Q(w)$ shows that the coefficients $b_j$ are geometrically bounded. Hence $B$ is entire,
  and $\varrho_p$ is analytic at $\infty$.
- (I18) The "lack of symmetry" step needs no inverse of $\Upsilon_p$. If the series $\tilde\varrho$
  converges for $|z|>R$, then $\Upsilon_p\circ\tilde\varrho=\Psi_p$ on $\{\im z>R'\}$. So
  $\im\Upsilon_p(\tilde\varrho(iy))=\pi/2$ by \eqref{eq:L-axis}, and
  $\re\tilde\varrho(iy)=\frac12-\frac1p$. Only the injectivity of $\Psi_p$ is used.

**Lean.** Proved in `PWExtremals/Proofs/ZeroExpansion.lean`:
- `ZeroExpansion.LaplaceExpansionStatement`, as `laplaceExpansion`;
- `LaplaceRadiusStatement`, as `laplaceRadius`;
- `PhaseNotAnalyticStatement`, as `phaseNotAnalytic`.

Supporting lemmas: `watson` and `reversion_fixed` (`PWExtremals/Proofs/ZeroExpansionAux.lean`),
`periodicDomain_symm_of_frequently` (`PWExtremals/Proofs/ZeroExpansionPhase.lean`), and
`exists_int_of_periodicDomain_symm` (the geometric core).

**Verified.** Staging F12, CONFIRMED by reviewer F, who re-derived every step. The "lack of
symmetry" detail is from the `ZeroExpansion` guide (§6, item 5). Implementation phase, I16–I18
(`ZeroExpansion` implementer): proved in Lean by the implementer (files above); not
counter-reviewed.

## NB-092. Bibliography: missing comma and uncited entries
**Location.** Bibliography, tex 1377 (`HB1993`), 1400 (`Nguyen-Dang`) and 1402 (`DLMF`).

**Kind.** typo

**Issue.** A missing comma, and uncited entries. *Not reviewed (noticed while compiling).*

**Correction.**
- Tex 1400: "K.-H. Nguyen-Dang\emph{Admissibility" → "K.-H. Nguyen-Dang, \emph{Admissibility".
- The entries `HB1993` (Hörmander–Bernhardsson) and `DLMF` are never cited (grep of `\cite`).
  Cite them, or delete them.
- If NB-010 and NB-055 are applied, entries for Plancherel–Pólya and Ransford
  (*Potential Theory in the Complex Plane*) must be added.

**Lean.** Not applicable.

**Verified.** Not reviewed; checked by grep only.

## Summary table

114 entries (NB-000, NB-001 to NB-092, and the suffixed entries NB-000a, NB-001a, NB-012a, NB-013a, NB-014a, NB-016a, NB-019a, NB-046a, NB-047a, NB-047b, NB-054a, NB-055a, NB-055b, NB-063a, NB-084a, NB-085a, NB-085b, NB-085c, NB-087a, NB-087b, NB-089a): 15 errors, 31 gaps, 38 clarifications, 20 simplifications, 10 typos.

| NB | Kind | Location | Title | Apply in the corrected tex |
| --- | --- | --- | --- | --- |
| NB-000 | clarification | front matter, tex 44–51 | pdfauthor lists Bondarenko, whose \author block is commented out | yes (authors' decision) |
| NB-000a | simplification | §1, tex 107 | self-contained uniqueness proof for p ≥ 1 | optional |
| NB-001 | clarification | §1, (1.2), tex 113 | (1.2) is [BCOS, Lemma 3.3], not Lemma 3.1 | partial: check the published [BCOS] numbering first |
| NB-001a | simplification | §1, tex 113 | one first-variation proof of (1.2) for all p > 0 | optional |
| NB-002 | clarification | §1 and §2, tex 113, 192, 326, 334, 336 | [BCOS] citations for real vs simple zeros | partial: check the published [BCOS] numbering first |
| NB-003 | clarification | Thm 1.3, tex 177; §7.3, tex 1159 | Theorem 1.3: the strip is abs(Re ξ) < 3π | yes |
| NB-004 | typo | §1, tex 185, 212 | Empty citations | partial: needs the reference from the authors |
| NB-005 | clarification | Thm 1.4, tex 199; §9, tex 1330; abstract, tex 91 | Theorem 1.4: coefficients positive for N ≥ 2; the case p = 2 | yes |
| NB-006 | typo | §1, tex 113, 128, 185, 216, 232 | Typos in the introduction | yes |
| NB-007 | clarification | §2.1, tex 256 | φ_p'(0) = 0 uses that φ_p is real | yes |
| NB-008 | gap | Lemma 2.1, tex 265 | Lemma 2.1: threshold argument at ≥ 1/2, not = 1/2 | yes |
| NB-009 | clarification | Lemma 2.1, tex 259–275 | Lemma 2.1: the constants c, A, C | yes |
| NB-010 | gap | Lemma 2.2, tex 296–310 | Lemma 2.2: the absorbed supremum must be finite | yes (needs a new bibitem, or a Levin locator still to be checked) |
| NB-011 | simplification | §2.1, (2.6), tex 317–322 | (2.6) holds for all x; unused in the paper (I5 uses it) | no: optional (authors decide: delete the paragraph, or drop the restriction) |
| NB-012 | gap | Lemma 2.3, tex 334 | Cartwright–Levinson needs realness and exact type π | yes |
| NB-012a | simplification | Lemma 2.3, tex 334 | self-contained proof of the zero density (2.7) | optional |
| NB-013 | simplification | Lemma 2.3, tex 334–336, 368 | Lemma 2.3: one first-variation argument for all p | no: optional (if not adopted, fix the citation at tex 334 as in NB-002) |
| NB-013a | simplification | Lemma 2.3, tex 334–336 | multiplicity bound by a direct competitor | optional |
| NB-014 | clarification | Lemma 2.3, tex 348–375 | Lemma 2.3: constant c, remainders, conclusion | yes |
| NB-014a | simplification | Lemma 2.3, tex 344–374 | Lemma 2.3: an upper bound suffices (I2) | no: optional |
| NB-015 | clarification | Lemma 2.3, tex 362–367 | Convergence of I(m,p) and the comparison | yes |
| NB-016 | simplification | Lemma 2.3, tex 368–373 | Sign of I(2,p) without the reflection formula | no: optional |
| NB-016a | clarification | Lemma 2.3, tex 368–372 | Lemma 2.3: how the beta integral gives I(2,p) (I1) | yes |
| NB-017 | typo | §2, tex 347, 348, 354 | Typos in §2 | yes |
| NB-018 | gap | Lemma 3.1, (3.4), tex 393–407 | Integration by parts (3.4) for p ≤ 1; integrability (+I5) | yes |
| NB-019 | clarification | Lemma 3.1, (3.5), tex 398–399 | (3.5) for complex z | yes |
| NB-019a | simplification | Lemma 3.1, tex 408–416 | Lemma 3.1: one zero in one step (I4) | no: optional |
| NB-020 | clarification | Lemma 3.2, tex 423, 438–446, 462–464 | Lemma 3.2: decomposition, constants, zeros of either sign | yes |
| NB-021 | gap | Lemma 3.2, (3.9), tex 432–437 | (3.9) uses (1.2) and dominated convergence | yes |
| NB-022 | gap | Lemma 3.2, tex 453–461 | Lemma 3.2: case p > 1 needs q in (−1, 0] (+I7, I8) | yes |
| NB-023 | clarification | Lemma 3.3, tex 483 | Lemma 3.3: continuation of G_p near 0 | yes |
| NB-024 | simplification | Lemma 3.3, tex 486–489 | Lemma 3.3: sharper constant | no: optional |
| NB-025 | clarification | §3.3 and Lemma 3.4, tex 495–537 | W_p: existence, normalization, boundary relations | yes |
| NB-026 | clarification | Lemma 3.4, (3.14), tex 514; also tex 141 | Branch of φ_p^p in (3.14) | yes |
| NB-027 | error | Lemma 3.4, tex 531–532; Lemma 6.2, tex 967 | "Continues analytically by Lemma 3.2" cites the wrong result (+I3) (+I13) | yes |
| NB-028 | clarification | §3.3, tex 550 | "By symmetry" cannot mean evenness | yes |
| NB-029 | gap | Lemma 3.5, tex 561–563 | Lemma 3.5: argument bookkeeping missing | yes |
| NB-030 | gap | after Lemma 3.5, tex 563–564; used at tex 666 and 701 | For p < 1 the zeros map to corners of ∂Δ_p | yes |
| NB-031 | error | §3.3, definition of S_n^+, tex 567 | Profile of S_n^+ | yes |
| NB-032 | gap | Thm 3.6, tex 666; same gap for Υ_p at tex 974–977 | Theorem 3.6: Ψ_p(ℍ) ⊆ Δ_p not shown | yes |
| NB-033 | clarification | Thm 3.6, tex 666–667 | Δ_p open, simply connected; arcs on ∂Δ_p | yes |
| NB-034 | clarification | Lemma 3.7, tex 671–689 | Lemma 3.7: details of the proof | yes |
| NB-035 | typo | §3, tex 411, 416, 460, 543, 638, 651 | Typos in §3 | yes |
| NB-036 | clarification | §4, tex 698–699 | From W_p = W̃_p to φ_p = φ̃_p | yes |
| NB-037 | gap | §4, tex 701 | "T fixes ∞" is not proved | yes |
| NB-038 | clarification | §4, (4.2), tex 710–712 | Coefficient iπ in (4.2) | yes |
| NB-039 | simplification | §4, (4.2)–(4.4), tex 712–724 | (4.4) follows directly from (4.2) | no: optional |
| NB-040 | clarification | §4, tex 725–726 | First quadrant onto Δ_p ∩ {v < π/2} | yes |
| NB-041 | typo | §4, tex 697 | Typo in §4 | yes |
| NB-042 | simplification | Lemma 5.1, tex 738–751 | Lemma 5.1: sandwich without Fubini; its range | no: optional (the range remark is worth adding) |
| NB-043 | clarification | Lemma 5.1, tex 759–761 | Lemma 5.1: Phragmén–Lindelöf bound; use of Theorem 1.1 (+I12) | yes |
| NB-044 | gap | Lemma 5.1, tex 731, 754–761 | Lemma 5.1: C¹ and the majorant for (5.3) (+I11) | yes: argument formalized along route I11 |
| NB-045 | clarification | §5.2, tex 774 | Envelope bound comes from §7.1, not Theorem 1.4 | yes |
| NB-046 | gap | §5.2, tex 774–777 | F ∈ H² is not justified | yes (complete argument, proved in Lean) |
| NB-046a | simplification | §5.2, tex 774 | G_p bounded for large Re z via the phase map | optional |
| NB-047 | error | §5.2, (5.5), tex 790–791 | (5.5) is misprinted | yes |
| NB-047a | clarification | §5.2, (5.4)–(5.5), tex 776–792 | why the integrals in (5.5) converge | yes |
| NB-047b | simplification | §5.2, tex 793 | Re G_p(iR)=0 simplifies R Im F(iR) | optional |
| NB-048 | clarification | §5.2, tex 793–796 | Put log abs φ_p(iy)/y → π into Lemma 5.2 | yes |
| NB-049 | gap | Lemma 5.2, tex 799–804 | Lemma 5.2: sign and limit of Re G_p'(iy) (+I6) | yes |
| NB-050 | gap | Lemma 5.2, tex 805–808 | Lemma 5.2: nonnegativity and c = 0 | yes |
| NB-051 | error | §5.3, tex 823 | "Negative" should be "positive" | yes |
| NB-052 | gap | §5.3, tex 831 | Strict positivity survives R → ∞ | yes |
| NB-053 | error | Lemma 5.3, tex 843 | Q must be π⁻¹ arg Ψ_p⁻¹ | yes |
| NB-054 | error | Lemma 5.3, tex 917–918 | Boundary analysis of J in Lemma 5.3 | yes |
| NB-055 | clarification | Lemma 5.3, tex 836–841, 920–921 | Lemma 5.3: maximum principle, boundary regularity | partial: Ransford theorem number unverified, new bibitem needed |
| NB-054a | error | Lemma 5.3, tex 917–918 | reflected pockets with negative index | yes |
| NB-055a | simplification | Lemma 5.3, tex 920 | J > 0 on Omega_n by the open mapping theorem | optional |
| NB-055b | simplification | Lemma 5.3, tex 920 | Hopf's lemma in a straightening chart | optional |
| NB-056 | error | Lemma 5.3, tex 920 | Lemma 5.3: Hopf conclusion stated backwards | yes |
| NB-057 | typo | §5, tex 761, 786, 815, 825, 838, 846, 847, 920 | Typos in §5 | yes |
| NB-058 | clarification | §6.1, tex 927–940 | H_p second form; proof of Lemma 6.1 | yes |
| NB-059 | clarification | §6.1, (6.2), tex 950–952, 965 | Lemma 6.2: branch in (6.2); univalence hypotheses | yes |
| NB-060 | gap | §6.1, tex 974–977 | Lemma 3.7 for Υ_p; Υ_p(ℍ) ⊆ Σ_p (+I14) | yes |
| NB-061 | clarification | §6.1, tex 978 | Why Σ_p ⊆ Δ_p iff 2/p ∈ ℕ | yes |
| NB-062 | error | §6.2, tex 982 | Ω_p is defined through Σ_p | yes |
| NB-063 | clarification | Lemma 6.3, tex 983–991 | Lemma 6.3: definition of a_p, last step | yes |
| NB-063a | gap | Lemma 6.3, tex 984; used at tex 1008–1028 | Lemma 6.3 must include the circle abs(z) = a_p (I9; +I22) | yes |
| NB-064 | gap | §6.2, tex 987–995; abstract, tex 87; §8, tex 1304; §9, tex 1323 | Boundary correspondence: ϱ_p(τ_n) = n, μ_p(s_n) = τ_n (+I15, I21, I23) | yes: argument formalized (I15, I21, I23) |
| NB-065 | clarification | Lemma 6.4, tex 1002–1003 | Lemma 6.4 uses (4.4) and evenness | yes |
| NB-066 | error | Lemma 6.4, tex 1005 | Lemma 6.4: missing constant κ_p | yes |
| NB-067 | gap | Lemma 6.4, tex 1006 | Lemma 6.4: why Im ϱ_p(iy) → ∞ | yes |
| NB-068 | error | §6.2, tex 1008–1011 | K: evenness of ω, boundary values, sign | yes |
| NB-069 | clarification | §6.2, tex 1012 | R ≡ 0 for p ≥ 3/2 only with cutoff 0 | yes |
| NB-070 | clarification | §6.2, tex 1012; used at tex 1160 | Why K ≡ 0 for 2/p ∈ ℤ | yes |
| NB-071 | gap | §6.2, tex 1014–1018 | Proof that R(z) = o(abs z) (+I20) | yes: argument formalized (I20) |
| NB-072 | gap | Lemma 6.5, tex 1028–1035; used at tex 1099 | Lemma 6.5: B real on ℝ; bound; domain | yes |
| NB-073 | error | §6.2, tex 1037 | Borel transform of R, not R, is entire | yes |
| NB-074 | typo | §6, tex 952, 967, 987–991, 998–999, 1008, 1010, 1014, 1016, 1025–1027 | Typos in §6 | yes |
| NB-075 | simplification | §7.1, tex 1040–1059 | Amplitude formula derived inside ℍ | no: optional |
| NB-076 | gap | Lemma 7.1, tex 1067, 1089, 1091 | Lemma 7.1: abscissa a_p + π unjustified (+I10) | yes |
| NB-077 | error | Lemma 7.1, tex 1077 | B_1(t) = −tB(t), not −tB(t)/π | yes |
| NB-078 | simplification | Lemma 7.1, (7.8), tex 1086 | (7.8): the factor π^(n−1) can be dropped | no: optional |
| NB-079 | clarification | §7.2, tex 1127 | Phragmén–Lindelöf step before Lemma 7.2 | yes |
| NB-080 | clarification | §7.3, tex 1140 | F ≡ 0 by injectivity of the Laplace transform | yes |
| NB-081 | clarification | §7.3, tex 1159–1160 | Positivity at ±π; the integer case | yes |
| NB-082 | typo | §7, tex 1048, 1051, 1060, 1075, 1092, 1115, 1131–1132, 1136, 1139, 1145, 1157 | Typos in §7 | yes |
| NB-083 | error | §8, tex 1304 | J_p is singular at 0 | yes |
| NB-084 | gap | §8, tex 1304–1305, 1314–1316 | Zeros of sin(πϱ_p) on iℝ; 0 < u < π/2 | yes |
| NB-084a | gap | §8, tex 1306–1310; (1.7), tex 182–184 | §8: Abel summation for the formula of φ̂_p (I19) | yes |
| NB-085 | gap | §8, tex 1311; intro, tex 180–182 | Contour move: bound C abs(z)^(−2/p) e^(−π Im z); bound for K_p | yes (complete argument, proved in Lean) |
| NB-085a | simplification | §8, tex 1311; §6.2 | asymptotics of ϱ_p by Phragmén–Lindelöf | optional |
| NB-085b | gap | §8, tex 1303–1304; §6.2, tex 990–993 | continue ϱ_p across (0,∞) with ϱ_p' > 0 | yes |
| NB-085c | simplification | §8, tex 1304 | bound for J_p at 0 via a lower bound for sin(πϱ_p) | optional |
| NB-086 | typo | §8, tex 1195, 1304 | Typos in §8 | yes |
| NB-087 | clarification | §9, tex 1325 | Herglotz normalization: μ_p(z) − z → 0 | yes |
| NB-087a | gap | §6.1, tex 974–976 (used in §9) | limits of Υ_p at the integers | yes |
| NB-087b | gap | §9, tex 1329 | evenness of Im μ_p | yes |
| NB-088 | gap | §9, tex 1323–1329 | Herglotz measure of μ_p: Stieltjes inversion | yes (complete argument, proved in Lean, including the Stieltjes step) |
| NB-089 | error | §9, tex 1327 | Missing factor 2 in the Herglotz formula | yes |
| NB-089a | clarification | §9, tex 1323–1328 | the Herglotz density is determined by the zeros | optional |
| NB-090 | gap | §9, tex 1329–1330; Thm 1.4, tex 199; abstract, tex 91 | Convergence on the boundary circle not proved | yes (complete argument, proved in Lean) |
| NB-091 | gap | §9, tex 1332–1335 | Radius-0 argument for 2/p ∉ ℤ (+I16–I18) | yes |
| NB-092 | typo | Bibliography, tex 1377, 1400, 1402 | Bibliography: comma, uncited entries | yes: cosmetic |
