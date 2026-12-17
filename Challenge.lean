/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.W.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Sub-exponential tail bounds for conditioned stable Bienaymé–Galton–Watson trees

Theorems 1 to 5 and 20 of I. Kortchemski, *Sub-exponential tail bounds for conditioned stable
Bienaymé–Galton–Watson trees*, Probab. Theory Relat. Fields 168 (2017), 1–40, arXiv:1504.04358.

The offspring law `μ` is critical and in the domain of attraction of a stable law of index
`α ∈ (1, 2]`, with scaling sequence `B = (B_n)`: this is `StableDomain μ α B`. The tree `t_n` is a
Bienaymé–Galton–Watson tree with offspring law `μ` conditioned on having `n` vertices; its law is
`condTreeLaw μ n`, and `Admissible μ n` says that this conditioning makes sense. The theorems bound,
uniformly in `n`, the tails of the width (Theorem 1), of the height (Theorem 2) and of the maximum
outdegree (Theorem 3) of `t_n`, the maximum outdegree of conditioned forests (Theorem 4), and the
probability that a generation of `t_n` is small but not empty (Theorem 5). Theorem 20 is an
application to uniform non-crossing trees, stated here for the maximum degree of the tree as a graph.

The paper assumes throughout that `μ` is aperiodic. Here this is a hypothesis of Theorem 4 only
(`Aperiodic μ`); Theorems 1, 2, 3 and 5 hold for every size `n` with `Admissible μ n`.

Conditional probabilities are written `P[|A]` (`ProbabilityTheory.cond`), and `P.real A` is the
probability of `A` as a real number. This file depends on Mathlib only.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-! ## Finite plane trees -/

namespace BGW

/-- Finite rooted ordered trees, with no vertex labels. -/
def PlaneTree : Type := WType (fun n : ℕ => Fin n)

namespace PlaneTree

/-- A tree is determined by the ordered list of subtrees attached to its root. -/
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm

/-- Attach an ordered list of trees to a new root. -/
def node (ts : List PlaneTree) : PlaneTree := equivChildren.symm ts

/-- The ordered subtrees attached to the root. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t

@[simp] theorem node_children (t : PlaneTree) : node t.children = t :=
  equivChildren.symm_apply_apply t

/-- Induction over all the children of a root. This is the default `induction` principle. -/
@[elab_as_elim, induction_eliminator] theorem induction_on {motive : PlaneTree → Prop}
    (t : PlaneTree) (node : ∀ ts, (∀ s ∈ ts, motive s) → motive (PlaneTree.node ts)) :
    motive t := by
  induction t with
  | mk n f ih =>
    rw [← node_children (WType.mk n f)]
    apply node
    intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact ih i

/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the
children of the root, in child order. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)

@[simp] theorem fold_node {β : Type*} (g : List β → β) (ts : List PlaneTree) :
    fold g (node ts) = g (ts.map (fold g)) := by
  change g (List.ofFn (fold g ∘ ts.get)) = _
  rw [← List.map_ofFn, List.ofFn_get]

-- Technical: fixes which of several equal instances is used; the zero of `ℕ` is the usual one.
attribute [local instance 10000] AddZero.toZero in
/-- The number of vertices, including the root. -/
def size : PlaneTree → ℕ := fold fun ns => 1 + ns.sum

-- Technical: fixes which of several equal instances is used; the zero of `ℕ` is the usual one.
attribute [local instance 10000] AddZero.toZero in
@[simp] theorem size_node (ts : List PlaneTree) :
    (node ts).size = 1 + (ts.map size).sum :=
  fold_node _ ts

/-- Outdegrees in root-first depth-first order, counting every vertex occurrence. -/
def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten

/-- The vertices, as addresses (the root is `[]`, and `i :: u` is the vertex `u` of the `i`-th subtree
of the root, counted from zero), listed in depth-first order. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten

@[simp] theorem vertices_node (ts : List PlaneTree) :
    (node ts).vertices =
      [] :: (ts.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).flatten := by
  simp only [vertices, fold_node, List.mapIdx_eq_ofFn, List.length_map, List.get_eq_getElem,
    List.getElem_map]
  rfl

/-- The address enumeration has one entry for each vertex counted by `size`. -/
@[simp] theorem length_vertices (t : PlaneTree) : t.vertices.length = t.size := by
  induction t with
  | node ts ih =>
    have hmap : (ts.mapIdx (fun i t => t.vertices.map (fun u => i :: u))).map List.length =
        ts.map size := by
      apply List.ext_getElem (by simp)
      intro j _ hj
      simp [ih _ (List.getElem_mem (by simpa using hj))]
    rw [vertices_node, size_node, List.length_cons, List.length_flatten, hmap, Nat.add_comm]

/-- The number of vertices at depth `h`, with the root at depth zero. -/
def generationSize (t : PlaneTree) (h : ℕ) : ℕ :=
  t.vertices.countP (fun u => decide (u.length = h))

/-- The height (generation) of the vertex of index `i` in depth-first order. -/
def height (t : PlaneTree) (i : Fin t.size) : ℕ :=
  (t.vertices[i.val]'(by simpa only [length_vertices] using i.isLt)).length

-- Technical: fixes which of several equal instances is used; the order on `ℕ` is the usual one.
attribute [local instance 10000] DistribLattice.toLattice in
/-- The height of a plane tree: the maximal height (generation) of its vertices, the root
having height zero. -/
def treeHeight (τ : PlaneTree) : ℕ := Finset.univ.sup τ.height

-- Technical: fixes which of several equal instances is used; the order on `ℕ` is the usual one.
attribute [local instance 10000] DistribLattice.toLattice in
/-- The width: the largest size of a generation. Generations beyond `treeHeight` are empty. -/
noncomputable def treeWidth (t : PlaneTree) : ℕ :=
  (Finset.range (t.treeHeight + 1)).sup t.generationSize

/-- The product of `p` over the outdegrees of all vertices, with multiplicity. -/
noncomputable def weight (p : ℕ → ℝ≥0∞) (t : PlaneTree) : ℝ≥0∞ := (t.degrees.map p).prod

end PlaneTree

namespace Probability.WordStatistics

-- Technical: fixes which of several equal instances is used; the order on `ℕ` is the usual one.
attribute [local instance 10000] DistribLattice.toLattice in
/-- The largest entry of a list of natural numbers, zero for the empty list. -/
def listMaxDegree (ds : List ℕ) : ℕ := ds.toFinset.sup id

end Probability.WordStatistics

/-- The largest outdegree of a finite plane tree, read from its DFS degree word. -/
def PlaneTree.maxDegree (t : PlaneTree) : ℕ := Probability.WordStatistics.listMaxDegree t.degrees

/-! ## The offspring law -/

namespace StableTrees

/-- The offspring mean is one, including finiteness of the mean. -/
def IsCritical (μ : PMF ℕ) : Prop := ∑' j : ℕ, (j : ℝ≥0∞) * μ j = 1

/-- The law of one increment `X = K - 1`. -/
noncomputable def stepLaw (μ : PMF ℕ) : Measure ℤ :=
  μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)

/-- The law of the sum of `n` independent increments; the empty sum is zero. -/
noncomputable def walkLaw (μ : PMF ℕ) : ℕ → Measure ℤ
  | 0 => Measure.dirac 0
  | m + 1 => (walkLaw μ m).conv (stepLaw μ)

/-- The offspring law `μ` is critical, `1 < α ≤ 2`, and the centred sum of `n` independent variables with
law `μ`, divided by `a n`, converges in law to a probability measure `ν` with
`∫ exp(-λ y) dν(y) = exp(λ ^ α)` for `λ > 0`, which is the law of the paper's `Y_α`. The sequence `a` is
nondecreasing (the paper says increasing) and positive for `n ≥ 1`. For a critical `μ`, the condition
`μ 1 ≠ 1` is the paper's `μ(0) + μ(1) < 1`. -/
structure StableDomain (μ : PMF ℕ) (α : ℝ) (a : ℕ → ℝ) : Prop where
  critical : IsCritical μ
  nondegenerate : μ 1 ≠ 1
  alpha_mem : 1 < α ∧ α ≤ 2
  monotone : Monotone a
  pos : ∀ n : ℕ, 1 ≤ n → 0 < a n
  converges : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂ν = Real.exp (lam ^ α)) ∧
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ => ∫ x, f x ∂((walkLaw μ n).map (fun z : ℤ => (z : ℝ) / a n)))
        atTop (𝓝 (∫ x, f x ∂ν))

end StableTrees

/-! ## Non-crossing trees -/

namespace Combinatorics

namespace Dissection

/-- `b` lies strictly between `a` and `c` in cyclic order. -/
def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val

/-- Two chords cross when their endpoints strictly alternate on the boundary. -/
def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a

end Dissection

namespace NonCrossingTree

-- Technical: only affects the name of an auxiliary declaration, not the definition.
set_option bootstrap.genMatcherCode false in
/-- Chords on at least one boundary label cross according to the dissection geometry. -/
def ChordCross {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) → Prop :=
  match n with
  | 0 => fun _ _ => False
  | _ + 1 => fun e f => Dissection.Cross e f

/-- The simple graph whose edges are the nonloop members of a finite chord set. -/
def chordGraph {n : ℕ} (edges : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin n)))

/-- A tree drawn by noncrossing straight chords on `n` boundary labels in cyclic order. -/
structure NoncrossingTree (n : ℕ) where
  /-- The chords of the tree, as unordered pairs of boundary labels. -/
  edges : Finset (Sym2 (Fin n))
  noLoops : ∀ e ∈ edges, ¬e.IsDiag
  isTree : (chordGraph edges).IsTree
  noncrossing : ∀ e ∈ edges, ∀ f ∈ edges, ¬ChordCross e f

end NonCrossingTree

end Combinatorics

end BGW

open BGW BGW.StableTrees BGW.Combinatorics.NonCrossingTree

namespace StableBGWTailBounds

/-! ## Conditioned trees and forests -/

/-- Every set of finite plane trees is measurable. -/
instance instMeasurableSpacePlaneTree_stableBGWTailBounds : MeasurableSpace PlaneTree := ⊤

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

/-- The probability of a set of non-crossing trees under the uniform law on the non-crossing
trees of the regular polygon with `n` vertices. It is used for `n ≥ 2`. -/
noncomputable def uniformNoncrossingProb {n : ℕ} (A : Set (NoncrossingTree n)) : ℝ :=
  (A.ncard : ℝ) / ((Set.univ : Set (NoncrossingTree n)).ncard : ℝ)

/-- The maximum degree of a non-crossing tree, as a graph. -/
def graphMaxDegree {n : ℕ} (θ : NoncrossingTree n) : ℕ :=
  Finset.univ.sup fun v : Fin n => (θ.edges.filter (v ∈ ·)).card

/-! ## The theorems -/

variable {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}

/-- Theorem 1 (`thm:width`): `P(W(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^γ)` for the width, with constants that
depend only on `μ`, `B` and `γ`. -/
theorem theorem1 (h : StableDomain μ α B) {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.treeWidth : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ γ) := by
  sorry

/-- Theorem 2 (`thm:height`): `P(H(t_n) ≥ u n / B_n) ≤ C₁ exp(-C₂ u^δ)` for the height, with constants
that depend only on `μ`, `B` and `δ`. -/
theorem theorem2 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * (n / B n) ≤ (t.treeHeight : ℝ)} ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  sorry

/-- Theorem 3 (`thm:degree`): `P(Δ(t_n) ≥ u B_n) ≤ C₁ exp(-C₂ u^δ)` for the maximum outdegree, with
constants that depend only on `μ`, `B` and `δ`. -/
theorem theorem3 (h : StableDomain μ α B) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | u * B n ≤ (t.maxDegree : ℝ)} ≤ C₁ * Real.exp (-C₂ * u ^ δ) := by
  sorry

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
  sorry

/-- Theorem 5 (`thm:gen`): a nonempty generation is unlikely to be small. The generation `u n / B_n`
of the paper is read at its upper integer part, `level B n u`; the paper does not specify the
rounding. The constant depends only on `μ`, `B`, `γ` and `η`. -/
theorem theorem5 (h : StableDomain μ α B) {γ η : ℝ} (hγ : 0 < γ) (hγα : γ < α - 1) (hη : 0 < η) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, Admissible μ n →
      (condTreeLaw μ n).real {t | 0 < t.generationSize (level B n u) ∧
        (t.generationSize (level B n u) : ℝ) < v * B n} ≤ C₁ * v ^ γ := by
  sorry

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
  sorry

end StableBGWTailBounds
