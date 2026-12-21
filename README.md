# Sub-exponential tail bounds for conditioned stable Bienaymé–Galton–Watson trees

[![CI](https://github.com/igor-kortchemski/stable-bgw-tail-bounds/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/stable-bgw-tail-bounds/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: the CI build with its axiom check and the official Palomar full mechanical preflight
passed on commit `96c230c`; later commits change only documentation (see [Verify](#verify)). The CI
badge shows the build of the current `main`.

Lean 4 and Mathlib formalization of *Sub-exponential tail bounds for conditioned stable
Bienaymé–Galton–Watson trees* by Igor Kortchemski
([arXiv:1504.04358v2](https://arxiv.org/abs/1504.04358v2)), published in *Probab. Theory Relat.
Fields* 168 (2017), 1–40,
[doi:10.1007/s00440-016-0704-6](https://doi.org/10.1007/s00440-016-0704-6), with the same
numbering. **All 25 numbered results of the paper (Theorem 1 to Remark 25) are proved, except the
last sentence of Remark 25; four of them are proved in corrected form. The proofs use only the
axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Many of them, including Theorems 1, 2, 3 and 5, are restatements of theorems proved in the library
[random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean): see
[Imported and new proofs](#imported-and-new-proofs).
Links: [statements](StableBGWTailBounds/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

Let $\mu$ be a critical offspring law in the domain of attraction of a stable law of index
$\alpha\in(1,2]$, with scaling sequence $(B_n)$, and let $\mathfrak t_n$ be a
Bienaymé–Galton–Watson tree with offspring law $\mu$ conditioned on having $n$ vertices. The paper
bounds the width, the height and the maximum outdegree of $\mathfrak t_n$, uniformly in $n$. Below,
$C_1,C_2>0$ depend on $\mu$, on $(B_n)$, on the exponents and, where they occur, on $M$ (Theorem 4)
and $\eta$ (Theorem 5), but not on $n$, $u$ or $v$; in Theorem 20 they depend only on $c$.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](StableBGWTailBounds/Statements.lean#L54) | width: $P(W(\mathfrak t_n)\ge uB_n)\le C_1e^{-C_2u^\gamma}$ for $0<\gamma<\alpha/(\alpha-1)$ |
| Theorem 2 | [`theorem2`](StableBGWTailBounds/Statements.lean#L61) | height: $P(H(\mathfrak t_n)\ge un/B_n)\le C_1e^{-C_2u^\delta}$ for $0<\delta<\alpha$ |
| Theorem 3 | [`theorem3`](StableBGWTailBounds/Statements.lean#L69) | maximum outdegree: $P(\Delta(\mathfrak t_n)\ge uB_n)\le C_1e^{-C_2u^\delta}$ for $0<\delta<\alpha/(\alpha-1)$ |
| Theorem 4 | [`theorem4`](StableBGWTailBounds/Statements.lean#L78) | both tails of the maximum outdegree of a forest of $j\le MB_n$ trees conditioned on having $n$ vertices, for aperiodic $\mu$ |
| Theorem 5 | [`theorem5`](StableBGWTailBounds/Statements.lean#L90) | generations: $P(0<Z_{un/B_n}(\mathfrak t_n)<vB_n)\le C_1v^\gamma$ for $u\ge\eta>0$ and $0<\gamma<\alpha-1$ |
| Theorem 9 | [`theorem9`](StableBGWTailBounds/Statements.lean#L130) | tail of the maximum of the walk conditioned to hit $-1$ first at time $n$ |
| Theorem 12 | [`theorem12`](StableBGWTailBounds/BridgeStatements.lean#L42) | explicit integral formula for the law of the supremum of the stable bridge |
| Corollary 13 | [`corollary13`](StableBGWTailBounds/BridgeStatements.lean#L49) | asymptotic equivalent of its tail, for $\alpha<2$ |
| Theorem 17 | [`theorem17`](StableBGWTailBounds/Statements.lean#L193) | tails of the maxima of the lexicographical, reverse-lexicographical and breadth-first coding paths |
| Theorem 20, corrected | [`theorem20`](StableBGWTailBounds/Statements.lean#L213), [`theorem20_graph`](StableBGWTailBounds/Statements.lean#L225) | upper and lower tail bounds for the maximum degree of a uniform non-crossing tree on $n\ge2$ vertices |

The paper states Theorem 20 for $n\ge1$, but $\log_3\log_3 1$ is undefined. For $n\ge2$, let
$L=\log_3 n$, $m=L+\log_3 L$ and $r=c\log_3 L$, where $c>0$. Let $D$ denote either the maximum degree
of the graph or the maximum outdegree of the tree rooted at its first vertex. In each case we prove

$$
P(D\ge m+r)\le C_1 L^{-c},\qquad P(D\le m-r)\le C_1\exp(-C_2 L^c).
$$

The thresholds reverse at $n=2$ and coincide at $n=3$. For $n>3$ they bound a window of radius
$r$ about $m$. For each fixed $c>0$, the probability that $D$ lies in this window tends to one
as $n\to\infty$.

Lemma 22 is proved with a constant that the paper omits, Corollary 7(ii) with $\eta>0$
fixed, and Remark 25 with a probability and a constant instead of an expectation and no constant. In
Theorem 5 and Corollary 7 the level $un/B_n$ is rounded up. Aperiodicity of $\mu$, a standing
assumption of the paper, is assumed only in Theorem 4, Proposition 18 and Corollary 19. The one claim
not formalized is the optimality of the exponent $\alpha-1$ in Theorem 5 (end of Remark 25). The
[correspondence record](FORMALIZATION_REPORT.md) maps all 25 results to 39 Lean statements and lists
the [corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper).

## Imported and new proofs

- **Proved in random-trees-lean, restated here in the paper's form:** Theorems 1, 2, 3, 5, 9 and
  17, Propositions 6 and 8, Corollary 7, and Lemmas 21 to 24.
- **Adapted or assembled here from results of that library:** Theorem 4, Corollary 19 (from
  Theorem 4), Propositions 10, 16 and 18, Lemmas 11 and 15, and the first two claims of Remarks 14
  and 25.
- **New here:** Theorems 12 and 20, Corollary 13, and the other claims of Remarks 14 and 25, using
  the library's stable processes, local limit theorems and bijection for non-crossing trees.

## Where to start

- [Challenge.lean](Challenge.lean): Theorems 1 to 5 and Theorem 20 for the graph degree, with every
  definition they reach, importing only Mathlib. Its six `sorry`s are deliberate holes, filled by
  [Solution.lean](Solution.lean). The other results are not compared; in particular Theorem 12 and
  Corollary 13 are not, because their statements reach the library's construction of the stable
  bridge.
- [Statements.lean](StableBGWTailBounds/Statements.lean) and
  [BridgeStatements.lean](StableBGWTailBounds/BridgeStatements.lean): all the statements.
- [Defs.lean](StableBGWTailBounds/Defs.lean) and
  [BridgeDefs.lean](StableBGWTailBounds/BridgeDefs.lean): the definitions added here.
- [Proofs/](StableBGWTailBounds/Proofs): one module per result (`Theorem12.lean`, `Theorem20.lean`, …),
  with auxiliary modules and modules that transfer results from the library.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` and random-trees-lean `v1.1.0`; all dependencies
are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/stable-bgw-tail-bounds.git
cd stable-bgw-tail-bounds
lake exe cache get
lake build --wfail StableBGWTailBounds Solution
```

Do not run `lake update`. The Mathlib cache does not cover random-trees-lean, which is built from
source. To print the axioms of the compared results:

```bash
{ echo 'import StableBGWTailBounds'
  printf '#print axioms StableBGWTailBounds.%s\n' theorem1 theorem2 theorem3 theorem4 theorem5 \
    theorem20_graph; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
(the output folder must lie outside the clone and be new or empty). The script checks that the
declarations of [comparator.json](comparator.json) match and use only the permitted axioms, and
replays the Solution in `leanchecker` and NanoDa. It runs without the Linux sandbox of
`lake comparator` and is not an official Palomar report; it passed on commit `b3db6f8`, which has the
same Lean files. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build, elaborates the Challenge and
checks the axioms of the 39 statements; it does not run Comparator. The
[preflight](https://github.com/igor-kortchemski/stable-bgw-tail-bounds/actions/runs/50127721178)
(profile `palomar-standard-v1`, request `dgrme2s4bink`) compares the same six statements and replays
the Solution in independent kernels; it is the maintainer's own check, distinct from Palomar's
verification of a submitted commit. To browse the code, open the
cloned folder in VS Code with the Lean 4 extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper: Claude Code coordinated agents from the Claude, Kimi and GPT model families,
which wrote and audited the proofs. The author approved the 39 statements before any proof was
written; they were then fixed, and every proof was checked against them. The proofs of Theorems 1 to
5, 9, 12, 17 and 20, of Corollary 13, of Remarks 14 and 25 and of every corrected statement were
audited by an agent that had not written them. The Lean kernel checks the proofs; no human
line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper, which
is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the paper; to
cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used. Report problems or
propose changes through the
[issue tracker](https://github.com/igor-kortchemski/stable-bgw-tail-bounds/issues) or a pull request,
keeping the pinned versions and the statements unchanged.
