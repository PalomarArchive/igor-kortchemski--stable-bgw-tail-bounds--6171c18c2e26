/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import StableBGWTailBounds.Proofs.Theorem1
import StableBGWTailBounds.Proofs.Theorem2
import StableBGWTailBounds.Proofs.Theorem3
import StableBGWTailBounds.Proofs.Theorem4
import StableBGWTailBounds.Proofs.Theorem5
import StableBGWTailBounds.Proofs.Proposition6
import StableBGWTailBounds.Proofs.Corollary7
import StableBGWTailBounds.Proofs.Proposition8
import StableBGWTailBounds.Proofs.Theorem9
import StableBGWTailBounds.Proofs.Proposition10
import StableBGWTailBounds.Proofs.Lemma11
import StableBGWTailBounds.Proofs.Lemma15
import StableBGWTailBounds.Proofs.Proposition16
import StableBGWTailBounds.Proofs.Theorem17
import StableBGWTailBounds.Proofs.Corollary19
import StableBGWTailBounds.Proofs.Theorem20
import StableBGWTailBounds.Proofs.Lemma21
import StableBGWTailBounds.Proofs.Lemma22
import StableBGWTailBounds.Proofs.Lemma23
import StableBGWTailBounds.Proofs.Lemma24
import StableBGWTailBounds.Proofs.Remark25

/-!
# Statements on trees, forests and walks

The results of the paper that do not involve the limiting stable processes. Throughout, `B` is the
scaling sequence `(B_n)`: `StableDomain μ α B` says that `μ` is critical with `μ 1 ≠ 1`, that
`1 < α ≤ 2`, that `B` is nondecreasing and positive, and that `W_n / B_n` converges in law to the
variable `Y_α` with `E[exp(-λ Y_α)] = exp(λ^α)`. Aperiodicity is assumed only where it appears.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped Topology ENNReal

namespace StableBGWTailBounds

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-! ## Width, height, maximum outdegree and generations -/

/-- Theorem 1 (`thm:width`): `P(W(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^γ)` for the width, with constants that
depend only on `μ`, `B` and `γ`. -/
theorem theorem1 (h : StableDomain μ α B) {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.treeWidth : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ γ) := by
  exact theorem1_proof h hγ hγα

/-- Theorem 2 (`thm:height`): `P(H(t_n) ≥ u n / B_n) ≤ C₁ exp(-C₂ u^δ)` for the height, with constants
that depend only on `μ`, `B` and `δ`. -/
theorem theorem2 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * (n / B n) ≤ (t.treeHeight : ℝ)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact theorem2_proof h hδ hδα

/-- Theorem 3 (`thm:degree`): `P(Δ(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^δ)` for the maximum outdegree, with
constants that depend only on `μ`, `B` and `δ`. -/
theorem theorem3 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.maxDegree : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact theorem3_proof h hδ hδα

/-- Theorem 4 (`thm:degree2`): both tails of the maximum outdegree of a forest conditioned on its
size `n`, uniformly in its number `1 ≤ j ≤ M B_n` of trees, with constants that depend only on `μ`,
`B` and `M`. The conditioning is on an event of positive probability, which the paper leaves
implicit. Here `μ` is assumed aperiodic. -/
theorem theorem4 (h : StableDomain μ α B) (hap : Aperiodic μ) {M : ℝ} (hM : 0 < M) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ M * B n → forestLaw μ j {F | forestSize F = n} ≠ 0 →
        ((forestLaw μ j)[|{F | forestSize F = n}]).real {F | forestMaxDegree F ≤ k} ≤
            C₁ * Real.exp (-C₂ * n * μ.toMeasure.real (Set.Ici (k + 1))) ∧
          ((forestLaw μ j)[|{F | forestSize F = n}]).real {F | k ≤ forestMaxDegree F} ≤
            C₁ * n * μ.toMeasure.real (Set.Ici k) := by
  exact theorem4_proof h hap hM

/-- Theorem 5 (`thm:gen`): a nonempty generation is unlikely to be small. The generation `u n / B_n`
of the paper is read at its upper integer part, `level B n u`; the paper does not specify the
rounding. The constant depends only on `μ`, `B`, `γ` and `η`. -/
theorem theorem5 (h : StableDomain μ α B) {γ η : ℝ} (hγ : 0 < γ) (hγα : γ < α - 1) (hη : 0 < η) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | 0 < t.generationSize (level B n u) ∧
        (t.generationSize (level B n u) : ℝ) < v * B n} ≤ C₁ * v ^ γ := by
  exact theorem5_proof h hγ hγα hη

/-- Proposition 6 (`prop:Z`): small values of the generations of the surviving tree. -/
theorem proposition6 (h : StableDomain μ α B) {β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      (survivingTreeLaw μ h.critical).real {T | heightTail μ n * survivingGeneration T n ≤ x} ≤
        C * x ^ β := by
  exact proposition6_proof h hβ hβα

/-- Corollary 7 (i) (`cor:gen`): large values of a generation. -/
theorem corollary7_i (h : StableDomain μ α B) {γ δ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1))
    (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | v * B n < (t.generationSize (level B n u) : ℝ)} ≤
        C₁ * Real.exp (-C₂ * (u ^ δ + v ^ γ)) := by
  exact corollary7_i_proof h hγ hγα hδ hδα

/-- Corollary 7 (ii) (`cor:gen`): small positive values of a generation, for `u ≥ η`, with
constants that depend on `η > 0`. -/
theorem corollary7_ii (h : StableDomain μ α B) {γ δ η : ℝ} (hγ : 0 < γ) (hγα : γ < (α - 1) / 2)
    (hδ : 0 < δ) (hδα : δ < α) (hη : 0 < η) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | 0 < t.generationSize (level B n u) ∧
        (t.generationSize (level B n u) : ℝ) < v * B n} ≤ C₁ * v ^ γ * Real.exp (-C₂ * u ^ δ) := by
  exact corollary7_ii_proof h hγ hγα hδ hδα hη

/-! ## The walk -/

/-- Proposition 8 (`prop:devRW`): tail of the minimum of the walk. -/
theorem proposition8 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, 1 ≤ n →
      (stepsLaw μ).real {ω | ∃ i ≤ n, (walk ω i : ℝ) ≤ -(u * B n)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact proposition8_proof h hδ hδα

/-- Theorem 9 (`thm:borneW`): tail of the maximum of the walk conditioned on `ζ_1 = n`. -/
theorem theorem9 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ,
      stepsLaw μ {ω | hittingTime 1 ω = n} ≠ 0 →
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).real
          {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (walk ω i : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact theorem9_proof h hδ hδα

/-- Proposition 10 (`prop:vervaat`): the Vervaat transform of the steps conditioned on `W_n = -1`
has the law of the steps conditioned on `ζ_1 = n`. It holds for every offspring law. -/
theorem proposition10 (μ : PMF ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((stepsLaw μ)[|{ω | walk ω n = -1}]).map (fun ω => vervaat (steps n ω)) =
      ((stepsLaw μ)[|{ω | hittingTime 1 ω = n}]).map (steps n) := by
  exact proposition10_proof μ hn

/-- Lemma 11 (`lem:shifts`): for a function `F` invariant under cyclic shifts,
`E[F(X) 1_{ζ_j = n}] = (j / n) E[F(X) 1_{W_n = -j}]`, and `F(X)` has the same law conditionally
on `ζ_j = n` and on `W_n = -j`. It holds for every offspring law. -/
theorem lemma11 (μ : PMF ℕ) {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) (F : (Fin n → ℝ) → ℝ)
    (hF : ∀ (x : Fin n → ℝ) (i : ℕ), F (cyclicShift i x) = F x) :
    (∫ ω in {ω | hittingTime j ω = n}, F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ =
        (j / n : ℝ) * ∫ ω in {ω | walk ω n = -(j : ℤ)}, F (fun i => (steps n ω i : ℝ)) ∂stepsLaw μ) ∧
      ((stepsLaw μ)[|{ω | hittingTime j ω = n}]).map (fun ω => F fun i => (steps n ω i : ℝ)) =
        ((stepsLaw μ)[|{ω | walk ω n = -(j : ℤ)}]).map (fun ω => F fun i => (steps n ω i : ℝ)) := by
  exact lemma11_proof μ hn hj F hF

/-! ## Coding paths -/

/-- Lemma 15 (i) (`lem:cod`): the lexicographical path counts the children branching to the right
of the path from the root. -/
theorem lemma15_i (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    codingPath .lex t i =
      {w | w ∈ t.vertices ∧ BranchesRight ((orderedVertices .lex t).getD i []) w}.ncard := by
  exact lemma15_i_proof t hi

/-- Lemma 15 (ii) (`lem:cod`): the reverse-lexicographical path counts the children branching to
the left of the path from the root. -/
theorem lemma15_ii (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    codingPath .rev t i =
      {w | w ∈ t.vertices ∧ BranchesLeft ((orderedVertices .rev t).getD i []) w}.ncard := by
  exact lemma15_ii_proof t hi

/-- Lemma 15 (iii) (`lem:cod`): for `v = u(i - 1)` at generation `k`, `W^bfs_i + 1` is the number of
children of the vertices of generation `k` up to `v`, plus the number of vertices of generation
`k` after `v`. -/
theorem lemma15_iii (t : PlaneTree) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t.size) :
    let v := (orderedVertices .bfs t).getD (i - 1) []
    codingPath .bfs t i + 1 =
      {w | w ∈ t.vertices ∧ w.length = v.length + 1 ∧
          (w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v)}.ncard +
        {w | w ∈ t.vertices ∧ w.length = v.length ∧ VertexOrder.bfs.Before v w}.ncard := by
  exact lemma15_iii_proof t hi hit

/-- Proposition 16 (`prop:RW`): for each of the three orders, the coding path of a forest of `j`
trees has the law of `(W_0, …, W_{ζ_j})`, where `ζ_j` is almost surely finite. In particular the
total progeny has the law of `ζ_j`. -/
theorem proposition16 (hc : IsCritical μ) (h1 : μ 1 ≠ 1) {j : ℕ} (hj : 1 ≤ j) :
    (∀ᵐ ω ∂stepsLaw μ, hittingTime j ω ≠ ⊤) ∧
      (∀ o : VertexOrder,
        (forestLaw μ j).map (forestCodingPath o) = (stepsLaw μ).map (stoppedPath j)) ∧
      (forestLaw μ j).map (fun F => (forestSize F : ℕ∞)) = (stepsLaw μ).map (hittingTime j) := by
  exact proposition16_proof hc h1 hj

/-- Theorem 17 (`thm:coding`): tail of the maxima of the three coding paths. -/
theorem theorem17 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ o : VertexOrder, ∀ u : ℝ, 0 ≤ u →
      ∀ n : ℕ, Admissible μ n →
        (condTreeLaw μ n).real {t | ∃ i, 1 ≤ i ∧ i ≤ n ∧ u * B n ≤ (codingPath o t i : ℝ)} ≤
          C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact theorem17_proof h hδ hδα

/-! ## Consequences for the maximum outdegree -/

/-- Corollary 19 (`cor:cor1`): if `n μ([p_n, ∞)) → ∞` and `n μ([q_n, ∞)) → 0`, then
`P(p_n ≤ Δ(t_n) ≤ q_n) → 1`. -/
theorem corollary19 (h : StableDomain μ α B) (hap : Aperiodic μ) {p q : ℕ → ℝ}
    (hp : Tendsto (fun n : ℕ => n * μ.toMeasure.real {k : ℕ | p n ≤ k}) atTop atTop)
    (hq : Tendsto (fun n : ℕ => n * μ.toMeasure.real {k : ℕ | q n ≤ k}) atTop (𝓝 0)) :
    Tendsto (fun n => (condTreeLaw μ n).real {t | p n ≤ t.maxDegree ∧ (t.maxDegree : ℝ) ≤ q n})
      atTop (𝓝 1) := by
  exact corollary19_proof h hap hp hq

/-- Theorem 20 (`thm:nc`): concentration of the maximum outdegree of a uniform non-crossing tree
with `n ≥ 2` vertices, rooted at its first vertex. For `n = 1`, `log_3 log_3 n` is not defined. -/
theorem theorem20 {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      uniformNoncrossingProb {θ : NoncrossingTree n | Real.logb 3 n + Real.logb 3 (Real.logb 3 n) +
          c * Real.logb 3 (Real.logb 3 n) ≤ rootedMaxDegree (by omega) θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n | (rootedMaxDegree (by omega) θ : ℝ) ≤ Real.logb 3 n +
          Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n)} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  exact theorem20_proof hc

/-- Theorem 20 (`thm:nc`), for the maximum degree of the non-crossing tree as a graph, which differs by
at most one from the maximum outdegree of the tree rooted at its first vertex. It is stated for
`n ≥ 2`: for `n = 1`, `log_3 log_3 n` is not defined. -/
theorem theorem20_graph {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n →
      uniformNoncrossingProb {θ : NoncrossingTree n | Real.logb 3 n + Real.logb 3 (Real.logb 3 n) +
          c * Real.logb 3 (Real.logb 3 n) ≤ graphMaxDegree θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n | (graphMaxDegree θ : ℝ) ≤ Real.logb 3 n +
          Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n)} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  exact theorem20_graph_proof hc

/-! ## Ingredients of the height bound -/

/-- Lemma 21 (`lem:pB`): `B_n P_μ(Z_{n/B_n} > 0) → (α - 1)^{-1/(α - 1)}`, for both integer parts
of `n / B_n`. -/
theorem lemma21 (h : StableDomain μ α B) :
    Tendsto (fun n : ℕ => B n * (bgwLaw μ).real {t | 0 < t.generationSize ⌊n / B n⌋₊}) atTop
        (𝓝 ((α - 1) ^ (-1 / (α - 1)))) ∧
      Tendsto (fun n : ℕ => B n * (bgwLaw μ).real {t | 0 < t.generationSize ⌈n / B n⌉₊}) atTop
        (𝓝 ((α - 1) ^ (-1 / (α - 1)))) := by
  exact lemma21_proof h

/-- Lemma 22 (`lem:sb`), with a constant `C` that the printed bound omits: the probability that
`t_n` is high while every branching count is small. Here `g = u n / (2 B_n)` is an integer, as the
paper assumes. -/
theorem lemma22 (h : StableDomain μ α B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ u : ℝ) (n g : ℕ), Admissible μ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n →
      (condTreeLaw μ n).real {t | u * (n / B n) ≤ (t.treeHeight : ℝ) ∧
          ∀ v ∈ t.vertices, (branchCount t v : ℝ) ≤ u ^ (δ - 1) * B n} ≤
        C * (1 / (bgwLaw μ).real {t | t.size = n}) *
          (∫ T, 1 / (survivingGeneration T g : ℝ) ∂survivingTreeLaw μ h.critical) *
          ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ u ^ (δ - 1) * B n},
            1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical := by
  exact lemma22_proof h

/-- Lemma 23 (`lem:exp`): the second expectation of Lemma 22. Here `g = u n / (2 B_n)`. -/
theorem lemma23 (h : StableDomain μ α B) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (u : ℝ) (n g : ℕ), 1 ≤ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n →
      n * ∫ T in {T | (survivingBranchCount T g : ℝ) ≤ u ^ (δ - 1) * B n},
          1 / sizeScale μ α (survivingBranchCount T g) ∂survivingTreeLaw μ h.critical ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  exact lemma23_proof h hδ hδα

/-- Lemma 24 (`lem:inflame`): small values of the branching count of the spine. Here
`g = u n / (2 B_n)`. -/
theorem lemma24 (h : StableDomain μ α B) {δ : ℝ} (hδ : 1 < δ) (hδα : δ < α) {c₀ C₀ α₁ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hα₁ : α < α₁) :
    ∃ γ C₁ C₂ : ℝ, 0 < γ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∀ (u t : ℝ) (n g : ℕ), 1 ≤ n → 2 ≤ u → u ≤ B n →
      2 * g * B n = u * n → c₀ * u * n / B n ≤ u ^ (δ - 1) * B n → 1 ≤ t →
      t ≤ sizeScale μ α (u ^ (δ - 1) * B n) / sizeScale μ α (c₀ * u * n / B n) →
      (survivingTreeLaw μ h.critical).real
          {T | (survivingBranchCount T g : ℝ) ≤ C₀ * (u ^ (δ - 1) * B n / t ^ (1 / α₁))} ≤
        C₁ * Real.exp (-C₂ * u ^ δ * t ^ γ) := by
  exact lemma24_proof h hδ hδα hc₀ hC₀ hα₁

/-! ## Remark 25 -/

/-- Remark 25 (`rem:CK`), first claim: small values of `Z_n` conditioned on survival. -/
theorem remark25_smallBall (h : StableDomain μ α B) {β : ℝ} (hβ : 0 < β) (hβα : β < α - 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
        {t | heightTail μ n * t.generationSize n ≤ x} ≤ C * x ^ β := by
  exact remark25_smallBall_proof h hβ hβα

/-- Remark 25 (`rem:CK`, `eq:cvZ0`), second claim: the Laplace transform of `p_n Z_n` conditioned
on survival converges. -/
theorem remark25_laplace (h : StableDomain μ α B) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ => ∫ t, Real.exp (-lam * (heightTail μ n * t.generationSize n))
        ∂(bgwLaw μ)[|{t | 0 < t.generationSize n}]) atTop
      (𝓝 (1 - lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1)))) := by
  exact remark25_laplace_proof h hlam

/-- Remark 25 (`rem:CK`), third claim: the limit is the Laplace transform of a variable `Z ≥ 0`
such that `P(Z ≤ x) ≥ C x^{α-1+ε}` on `[0, 1]`, for every `ε > 0`. -/
theorem remark25_limit (hα : 1 < α) (hα2 : α ≤ 2) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
      (∀ lam : ℝ, 0 ≤ lam →
        ∫ z, Real.exp (-lam * z) ∂ν = 1 - lam / (1 + lam ^ (α - 1)) ^ (1 / (α - 1))) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        C * x ^ (α - 1 + ε) ≤ ν.real (Set.Iic x) := by
  exact remark25_limit_proof hα hα2

/-- Remark 25 (`rem:CK`), fourth claim: the exponent `α - 1` is optimal in the first claim. -/
theorem remark25_optimal (h : StableDomain μ α B) {β : ℝ} (hβ : α - 1 < β) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      ((bgwLaw μ)[|{t | 0 < t.generationSize n}]).real
        {t | heightTail μ n * t.generationSize n ≤ x} ≤ C * x ^ β := by
  exact remark25_optimal_proof h hβ

end StableBGWTailBounds
