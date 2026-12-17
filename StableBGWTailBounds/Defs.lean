/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Defs
public import BGW.StableTrees.Scalar.Density
public import BGW.Spine.GenerationTail
public import BGW.Spine.OffSpineMoments
public import BGW.Combinatorics.NonCrossingTree.Basic
public import BGW.Tree.AttachedForestHeight
public import BGW.Tree.Weight
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability

/-!
# Trees, forests, walks and coding paths

The discrete objects of the paper: Bienaymé–Galton–Watson trees and forests and their size
conditioning, the walk `W` and its hitting times, the Vervaat transform, the three orders on the
vertices of a tree and their coding paths, the branching counts, the scaling sequence `B'`, and
non-crossing trees. Conditional probabilities are written `P[|A]` (`ProbabilityTheory.cond`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BGW BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped ENNReal

namespace StableBGWTailBounds

/-! ## Trees and forests -/

/-- Every set of finite plane trees is measurable. -/
instance : MeasurableSpace PlaneTree := ⊤

instance : DiscreteMeasurableSpace PlaneTree := ⟨fun _ => trivial⟩

/-- The law `P_μ` of the Bienaymé–Galton–Watson tree with offspring law `μ`, on finite plane
trees: a tree has mass `∏ μ(k_u)`, the product being over its vertices `u`, with `k_u` the
number of children of `u`. It is a probability measure when `μ` is critical and `μ 1 ≠ 1`. -/
noncomputable def bgwLaw (μ : PMF ℕ) : Measure PlaneTree :=
  Measure.sum fun t => PlaneTree.weight (fun k => μ k) t • Measure.dirac t

/-- The law `P_{μ,j}` of a forest of `j` independent trees with law `P_μ`. -/
noncomputable def forestLaw (μ : PMF ℕ) (j : ℕ) : Measure (Fin j → PlaneTree) :=
  Measure.pi fun _ => bgwLaw μ

/-- The total number of vertices of a forest. -/
def forestSize {j : ℕ} (F : Fin j → PlaneTree) : ℕ := ∑ i, (F i).size

/-- The maximum outdegree of a forest. -/
def forestMaxDegree {j : ℕ} (F : Fin j → PlaneTree) : ℕ :=
  Finset.univ.sup fun i => (F i).maxDegree

/-- The sizes `n` for which the conditioned tree `t_n` is defined: `P_μ(|τ| = n) > 0`. -/
def Admissible (μ : PMF ℕ) (n : ℕ) : Prop := bgwLaw μ {t | t.size = n} ≠ 0

/-- The law of `t_n`, the tree with law `P_μ` conditioned on having `n` vertices. -/
noncomputable def condTreeLaw (μ : PMF ℕ) (n : ℕ) : Measure PlaneTree :=
  (bgwLaw μ)[|{t | t.size = n}]

/-- Aperiodicity: the support of `μ` generates the group `ℤ`. -/
def Aperiodic (μ : PMF ℕ) : Prop :=
  AddSubgroup.closure {z : ℤ | ∃ k : ℕ, μ k ≠ 0 ∧ z = k} = ⊤

/-- The integer level standing for the generation `u n / B_n`: its upper integer part. -/
noncomputable def level (B : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℕ := ⌈u * n / B n⌉₊

/-! ## The walk -/

/-- The law of a sequence `K_1, K_2, …` of independent variables with law `μ`. -/
noncomputable def stepsLaw (μ : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ => μ.toMeasure

/-- The step `X_{i+1} = K_{i+1} - 1` of the walk. -/
def step (ω : ℕ → ℕ) (i : ℕ) : ℤ := (ω i : ℤ) - 1

/-- The walk `W_k = X_1 + ⋯ + X_k`. -/
def walk (ω : ℕ → ℕ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, step ω i

/-- The hitting time `ζ_j = inf {n : W_n = -j}`, infinite when `-j` is not reached. -/
noncomputable def hittingTime (j : ℕ) (ω : ℕ → ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : walk ω n = -(j : ℤ)), (n : ℕ∞)

/-- The vector `(X_1, …, X_n)` of the first steps. -/
def steps (n : ℕ) (ω : ℕ → ℕ) : Fin n → ℤ := fun i => step ω i

/-- Every set of finite integer paths is measurable. -/
instance : MeasurableSpace (List ℤ) := ⊤

/-- The path `(W_0, W_1, …, W_{ζ_j})`, as a list. -/
noncomputable def stoppedPath (j : ℕ) (ω : ℕ → ℕ) : List ℤ :=
  (List.range ((hittingTime j ω).toNat + 1)).map (walk ω)

/-! ## Cyclic shifts and the Vervaat transform -/

/-- The `i`-th cyclic shift `x^{(i)}`, with coordinates `x_{i+k mod n}`. -/
def cyclicShift {n : ℕ} {E : Type*} (i : ℕ) (x : Fin n → E) : Fin n → E :=
  fun k => x ⟨(i + k) % n, Nat.mod_lt _ k.pos⟩

/-- The sum of the first `m` coordinates. -/
def partialSum {n : ℕ} (x : Fin n → ℤ) (m : ℕ) : ℤ := ∑ i with i.val < m, x i

/-- The first time `m` in `{1, …, n}` at which the partial sums reach their minimum over
`{1, …, n}`. -/
noncomputable def firstMinTime {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  sInf {m | 1 ≤ m ∧ m ≤ n ∧ ∀ l, 1 ≤ l → l ≤ n → partialSum x m ≤ partialSum x l}

/-- The Vervaat transform of a vector: its cyclic shift at the first time of the minimum. -/
noncomputable def vervaat {n : ℕ} (x : Fin n → ℤ) : Fin n → ℤ := cyclicShift (firstMinTime x) x

/-! ## Orders on the vertices and coding paths -/

/-- The three orders: lexicographical, reverse-lexicographical and breadth-first. -/
inductive VertexOrder
  | lex
  | rev
  | bfs

/-- `v ≺ w` for each order on addresses. An ancestor comes before its descendants. Otherwise, at
the first coordinate where `v` and `w` differ, `v` is smaller for `lex` and larger for `rev`;
for `bfs`, lower generations come first and the vertices of a generation are in lexicographical
order. -/
def VertexOrder.Before : VertexOrder → List ℕ → List ℕ → Prop
  | .lex, v, w => List.Lex (· < ·) v w
  | .rev, v, w => List.Lex (· > ·) v w
  | .bfs, v, w => v.length < w.length ∨ v.length = w.length ∧ List.Lex (· < ·) v w

open Classical in
/-- The vertices `u(0) ≺ u(1) ≺ ⋯` of a tree, listed in the given order. -/
noncomputable def orderedVertices (o : VertexOrder) (t : PlaneTree) : List (List ℕ) :=
  t.vertices.mergeSort fun v w => decide (v = w ∨ o.Before v w)

/-- The jumps `k_{u(i)} - 1` of the coding path, in the given order. -/
noncomputable def codingJumps (o : VertexOrder) (t : PlaneTree) : List ℤ :=
  (orderedVertices o t).map fun u => (t.degreeAt u : ℤ) - 1

/-- The coding path `W^*(τ)`: `W^*_0 = 0` and `W^*_{i+1} = W^*_i + k_{u(i)} - 1`. -/
noncomputable def codingPath (o : VertexOrder) (t : PlaneTree) (i : ℕ) : ℤ :=
  ((codingJumps o t).take i).sum

/-- The coding path `(W^*_0(F), …, W^*_{|F|}(F))` of a forest, as a list: the jumps of the paths
of its trees are concatenated. -/
noncomputable def forestCodingPath (o : VertexOrder) {j : ℕ} (F : Fin j → PlaneTree) : List ℤ :=
  ((List.ofFn fun i => codingJumps o (F i)).flatten).scanl (· + ·) 0

/-! ## Branching off an ancestral line -/

/-- `w` is a child of a strict ancestor of `v` and lies to the right of the path to `v`. -/
def BranchesRight (v w : List ℕ) : Prop :=
  ∃ l < v.length, ∃ c, w = v.take l ++ [c] ∧ v.getD l 0 < c

/-- `w` is a child of a strict ancestor of `v` and lies to the left of the path to `v`. -/
def BranchesLeft (v w : List ℕ) : Prop :=
  ∃ l < v.length, ∃ c, w = v.take l ++ [c] ∧ c < v.getD l 0

/-- `M(v)`: the number of children of strict ancestors of `v` which are not on the path from the
root to `v`. -/
noncomputable def branchCount (t : PlaneTree) (v : List ℕ) : ℕ :=
  {w ∈ {w | w ∈ t.vertices} | BranchesRight v w ∨ BranchesLeft v w}.ncard

/-! ## The surviving tree and the sequence `B'` -/

/-- The law of the tree `T^*` conditioned to survive (Kesten's tree), together with its spine: the
second component gives, for each `n`, the rank among its siblings of the spine vertex of generation
`n + 1`. Spine vertices have independent size-biased numbers of children, the next spine vertex is
uniform among them, and the other vertices have offspring law `μ`. -/
noncomputable def survivingTreeLaw (μ : PMF ℕ) (hμ : IsCritical μ) :
    Measure (LocallyFinite.Tree × (ℕ → ℕ)) :=
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp hμ
  Spine.jointLaw μ.toMeasure (by rw [hm]; exact one_ne_zero) (by rw [hm]; exact ENNReal.one_ne_top)

/-- The spine vertex `U^*_n` of generation `n`. -/
def spineVertex (T : LocallyFinite.Tree × (ℕ → ℕ)) (n : ℕ) : List ℕ := (List.range n).map T.2

/-- `Z^*_n`, the number of vertices of `T^*` at generation `n`. -/
def survivingGeneration (T : LocallyFinite.Tree × (ℕ → ℕ)) (n : ℕ) : ℕ :=
  LocallyFinite.generationSize T.1 n

/-- `M^*_n`, the number of children branching off the spine of `T^*` up to generation `n - 1`. -/
def survivingBranchCount (T : LocallyFinite.Tree × (ℕ → ℕ)) (n : ℕ) : ℕ :=
  ∑ l ∈ Finset.range n, (T.1.val (spineVertex T l) - 1)

/-- `P_μ(H ≥ n)`, the probability that the tree reaches generation `n`. -/
noncomputable def heightTail (μ : PMF ℕ) (n : ℕ) : ℝ := (bgwLaw μ).real {t | n ≤ t.treeHeight}

/-- The sequence `B'_x = inf {y ≥ 0 : P_μ(|τ| ≥ y) ≤ α d_α(0) / x}`, for real `x ≥ 1`, extended by
`B'_x = B'_1` for `x < 1`. -/
noncomputable def sizeScale (μ : PMF ℕ) (α x : ℝ) : ℝ :=
  sInf {y : ℝ | 0 ≤ y ∧ (bgwLaw μ).real {t | y ≤ (t.size : ℝ)} ≤
    α * Scalar.stableDensity α 0 / max x 1}

/-! ## Non-crossing trees -/

/-- The probability of a set of non-crossing trees under the uniform law on the non-crossing
trees of the regular polygon with `n` vertices. -/
noncomputable def uniformNoncrossingProb {n : ℕ} (A : Set (NoncrossingTree n)) : ℝ :=
  (A.ncard : ℝ) / ((Set.univ : Set (NoncrossingTree n)).ncard : ℝ)

/-- The maximum degree of a non-crossing tree, as a graph. -/
def graphMaxDegree {n : ℕ} (θ : NoncrossingTree n) : ℕ :=
  Finset.univ.sup fun v : Fin n => (θ.edges.filter (v ∈ ·)).card

/-- The maximum outdegree of a non-crossing tree rooted at its first vertex. -/
noncomputable def rootedMaxDegree {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) : ℕ :=
  (shape hn θ).maxDegree

end StableBGWTailBounds
