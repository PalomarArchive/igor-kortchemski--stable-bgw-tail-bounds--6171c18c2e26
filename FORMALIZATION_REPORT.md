# Formalization report

Lean 4 formalization of *Sub-exponential tail bounds for conditioned stable Bienaymé–Galton–Watson
trees* by Igor Kortchemski. This report records the coverage of the numbered results of the paper,
the encodings, and the differences between the paper and the Lean statements and proofs.

## Scope

- **Paper and version:** arXiv:1504.04358v2 (main file `uniformbounds.tex`, SHA-256
  `aed65dd1d9fed0d06e3108c8453da62454936db778e3258f16f67b88ccef0ffb`), published in Probab. Theory
  Relat. Fields 168 (2017), 1–40, doi:10.1007/s00440-016-0704-6, with the same numbering.
- **Scope:** the 25 numbered results, Theorem 1 to Remark 25, as 39 Lean statements. All are proved.
- **Not formalized:** the optimality of the exponent $\alpha-1$ in Theorem 5 (last sentence of
  Remark 25), which the paper infers from the unconditioned tree without an argument for the
  conditioned one; the unnumbered comments, such as the optimality of the exponents in Theorems 1
  and 2 and the limit laws quoted from the literature.
- **Versions:** Lean `v4.35.0`, Mathlib `v4.35.0`, random-trees-lean `v1.1.0` (Lake package `bgw`,
  namespace `BGW`, called "the library" below), locked in `lake-manifest.json`.

## Result correspondence

Declarations are in the namespace `StableBGWTailBounds`; those of Theorem 12, Corollary 13,
Remark 14 and Proposition 18 are in `BridgeStatements.lean`, the others in `Statements.lean`.
"Imported": the result is a theorem of the library, restated here in the paper's form. "Adapted":
derived here from a library theorem of similar content. "Assembled": proved here from several
library results. "New": the main argument is written for this formalization.

| Paper | Label | Lean | Proof | Form |
| --- | --- | --- | --- | --- |
| Theorem 1 | `thm:width` | `theorem1` | imported | as printed |
| Theorem 2 | `thm:height` | `theorem2` | imported | as printed |
| Theorem 3 | `thm:degree` | `theorem3` | imported | as printed |
| Theorem 4 | `thm:degree2` | `theorem4` | adapted | as printed |
| Theorem 5 | `thm:gen` | `theorem5` | imported | level rounded up (D4) |
| Proposition 6 | `prop:Z` | `proposition6` | imported | as printed |
| Corollary 7 | `cor:gen` | `corollary7_i`, `corollary7_ii` | imported | level rounded up (D4); `η > 0` fixed in (ii) |
| Proposition 8 | `prop:devRW` | `proposition8` | imported | as printed |
| Theorem 9 | `thm:borneW` | `theorem9` | imported | as printed |
| Proposition 10 | `prop:vervaat` | `proposition10` | assembled | for every offspring law |
| Lemma 11 | `lem:shifts` | `lemma11` | assembled | for every offspring law |
| Theorem 12 | `thm:Xbr` | `theorem12` | new (D5) | with the convergence of the integral |
| Corollary 13 | `cor:Xbr` | `corollary13` | new | as printed |
| Remark 14 | `rem:rayleigh` | `remark14_shift`, `remark14_vervaat`, `remark14_uniform`, `remark14_uniformPoint`, `remark14_tail`, `remark14_brownian`, `remark14_le`, `remark14_optimal` | `_shift` imported, `_vervaat` adapted, the others new | one statement per claim |
| Lemma 15 | `lem:cod` | `lemma15_i`, `lemma15_ii`, `lemma15_iii` | assembled | as printed, with the order convention of D3 |
| Proposition 16 | `prop:RW` | `proposition16` | assembled | with `ζ_j` almost surely finite |
| Theorem 17 | `thm:coding` | `theorem17` | imported | as printed |
| Proposition 18 | none | `proposition18` | assembled | with the limit moment finite |
| Corollary 19 | `cor:cor1` | `corollary19` | adapted, from `theorem4` | as printed |
| Theorem 20 | `thm:nc` | `theorem20`, `theorem20_graph` | new (D6) | corrected: `n ≥ 2`; outdegree and graph degree |
| Lemma 21 | `lem:pB` | `lemma21` | imported | for both integer parts of `n / B_n` |
| Lemma 22 | `lem:sb` | `lemma22` | imported | corrected: constant `C` |
| Lemma 23 | `lem:exp` | `lemma23` | imported | as printed |
| Lemma 24 | `lem:inflame` | `lemma24` | imported | as printed |
| Remark 25 | `rem:CK` | `remark25_smallBall`, `remark25_laplace`, `remark25_limit`, `remark25_optimal` | `_smallBall`, `_laplace` adapted, the others new | corrected: a probability, with a constant; last sentence not formalized |

For the imported lemmas 22 to 24, the passage from the library's normalizing sequence to the paper's
$B'$ is proved here (`Proofs/SizeScale.lean`). More generally, where an imported or adapted result
uses this project's own definitions, their identification with the library's objects is proved here
(`TreeTransfer`, `WalkTransfer`, `CodingTransfer`, `ForestTransfer` and `SurvivingTransfer` in
`Proofs/`).

## Definitions and encoding

- **E1. Offspring law.** `StableDomain μ α B`: `μ` is a critical law on the nonnegative integers with
  $\mu(1)\ne1$, $1<\alpha\le2$, `B` is nondecreasing, with $B_n>0$ for $n\ge1$, and $W_n/B_n$ converges in law to
  a variable $Y_\alpha$ with $E[e^{-\lambda Y_\alpha}]=e^{\lambda^\alpha}$. For critical $\mu$, the
  condition $\mu(1)\neq1$ is the paper's $\mu(0)+\mu(1)<1$.
- **E2. Trees and conditioning.** Finite plane trees carry the measure `bgwLaw μ`, with mass
  $\prod_u\mu(k_u)$ at each tree. The conditioned tree $\mathfrak t_n$ has law `condTreeLaw μ n`, and
  `Admissible μ n` says that $P(|\tau|=n)>0$. The paper's "for every $n\ge1$" is read as "for every
  admissible $n$".
- **E3. Walk.** The steps $X_i-1$ are functions of a sequence of independent variables with law `μ`;
  `walk`, `hittingTime j` and `steps n` are $W$, $\zeta_j$ and the first $n$ steps.
- **E4. Surviving tree.** `survivingTreeLaw` is the law of the tree conditioned to survive with its
  spine; $Z^*_n$ and $M^*_n$ are `survivingGeneration` and `survivingBranchCount`.
- **E5. The sequence $B'$.** `sizeScale μ α x` is the paper's infimum for real $x\ge1$, extended by
  $B'_x=B'_1$ for $x<1$.
- **E6. Bridge and excursion.** `stableBridgeLaw α` and `levyExcLaw α` are laws on the Skorokhod space
  of càdlàg functions on $[0,1]$, constructed in the library; `stableDensity α` is $d_\alpha$.
- **E7. Non-crossing trees.** A non-crossing tree on $n$ labels is a set of chords that forms a tree
  and has no two crossing chords. `uniformNoncrossingProb` is the proportion of such trees in a set.

## Differences with the paper

- **D1. Aperiodicity.** The paper assumes $\mu$ aperiodic throughout. Here it is a hypothesis of
  Theorem 4, Corollary 19 and Proposition 18 only; the other results hold for every admissible $n$.
- **D2. Admissible sizes.** Results on conditioned trees, forests and walks are stated when the
  conditioning event has positive probability.
- **D3. Orders.** In the lexicographical and reverse-lexicographical orders an ancestor comes before
  its descendants; the paper's definition omits this case.
- **D4. Levels.** In Theorem 5 and Corollary 7 the generation $un/B_n$ is read as
  $\lceil un/B_n\rceil$. In Lemmas 22 to 24, $un/(2B_n)$ is an integer, as the paper assumes there.
- **D5. Theorem 12, proof.** The paper approximates the bridge by a conditioned random walk. The Lean
  proof works with the stable process: first passage times and Kendall's identity give the
  distribution of the minimum of a prefix of the bridge, and time reversal and exhaustion give the
  supremum.
- **D6. Theorem 20, proof.** The decomposition at the root is the paper's, with the outdegree of the
  root treated as part of the maximum, which the printed proof omits.
- **D7. Imported results.** Their proofs are in the library. This report does not compare them step by
  step with those of the paper.

## Corrections to the paper

Statements:

1. **Lemma 22:** the right-hand side needs a constant, which the proof introduces and then drops. With
   constant 1 the statement fails for some choice of the sequence $(B_n)$.
2. **Theorem 20:** holds for $n\ge2$; $\log_3\log_3 1$ is not defined.
3. **Corollary 7(ii):** $\eta>0$ is not introduced; the constants depend on it.
4. **Remark 25:** the bound is on the probability $P_\mu(p_nZ_n\le x\mid Z_n>0)$, with a constant.

Unnumbered definitions, displays and proofs (not formalized as separate statements):

5. Equation (1) and the display after it: the height is multiplied by $B_n/n$, not $n/B_n$.
6. Lower tail of the height after Theorem 2: holds for $n\ge2$.
7. Equation (33) holds for $\beta\ge1$ only, which is the case used.
8. For $\alpha=2$ and infinite variance, $n^2\mu([n,\infty))$ need not be slowly varying.
9. Proofs of Theorems 4, 9, 12 and 20 and of Lemma 23: repairs are needed (small $n$; one more event
   in the case analysis; the limit of the last passage time; the outdegree of the root; an integral
   inequality stated for exponents at least 1). The results hold.
10. Definition of $M(z)$ before Lemma 22: it must count the children of strict ancestors of $z$
    that are not on the path from the root to $z$; as printed it also counts $z$. The Lean definition
    (`branchCount`) is the corrected one.
11. Proof of Lemma 24: the exponent of $t$ obtained is $\gamma(\alpha-1-\varepsilon)$, not $\gamma$. The
    lemma holds.

Misprints that affect no statement are not listed.

## Verification

Checks made in December 2026 on the current Lean sources:

- **Build:** `lake build --wfail StableBGWTailBounds Solution` passes.
- **Axioms:** each of the 39 statements depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Statements:** approved by the author before the proofs were written, then fixed; a check of their
  elaborated types and definitions passes on the final sources.
- **Comparator:** a local run on commit `b3db6f8`, which has the same Lean files, compares `Challenge.lean`, which imports only Mathlib, with
  `Solution.lean` on Theorems 1 to 5 and `theorem20_graph`: statements and every definition they reach
  match, only permitted axioms are used, and the replays in `leanchecker` and NanoDa pass. This is not
  an official Palomar report.
- **CI:** the build with warnings as errors and the axiom check of the 39 statements passed on commit
  `96c230c`.
- **Palomar preflight:** the official full mechanical preflight (profile `palomar-standard-v1`, request
  `dgrme2s4bink`) passed on commit `96c230c`, with one warning: the Challenge is longer than the
  preferred 300 lines. It is distinct from Palomar's own verification of a submitted commit. Later
  commits change only documentation.
- **Review:** independent fidelity reviews by agents covering all 39 statements, and blind read-backs of
  Theorems 1 to 5, 9, 12, 17 and 20 and of Corollary 13; after the proofs, an audit by an agent that had
  not written them, covering Theorems 1 to 5, 9, 12, 17 and 20, Corollary 13, Remarks 14 and 25 and
  every corrected statement. These are not human peer review, and no human line-by-line review of the proofs is claimed.
