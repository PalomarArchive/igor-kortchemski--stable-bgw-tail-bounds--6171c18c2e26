/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import BGW.Combinatorics.NonCrossingTree.Basic
import BGW.Probability.WordStatistics.DeleteMaximum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD

/-!
# Graph degrees and outdegrees of noncrossing trees

The graph degree of a vertex is its outdegree in the tree rooted at its first vertex, plus one when
the vertex is not the root. So the two maximum degrees of Theorem 20 (`thm:nc`) differ by at most
one.
-/

public section

open BGW BGW.Combinatorics.NonCrossingTree

namespace StableBGWTailBounds.Theorem20

private theorem card_edges_filter {n : ℕ} (θ : NoncrossingTree n) (v : Fin n) :
    (θ.edges.filter (v ∈ ·)).card =
      (by classical exact (chordGraph θ.edges).degree v) := by
  classical
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, chordGraph]
  simp only [Finset.mem_filter, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
    Finset.mem_coe]
  exact ⟨fun h => ⟨⟨h.1, θ.noLoops e h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

private theorem vertexClock_surjective {n : ℕ} (hn : 2 ≤ n) (θ : NoncrossingTree n) :
    Function.Surjective (vertexClock (by omega)
      (noncrossingTreeEquiv_decoratedPlaneTree (by omega : 0 < n) θ)) := by
  let hpos : 0 < n := by omega
  let D := noncrossingTreeEquiv_decoratedPlaneTree hpos θ
  have hθ : leftCornerInverse hpos D = θ := leftCornerInverse_noncrossingTreeEquiv hpos θ
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0, hpos⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  intro v
  obtain ⟨u, hu⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial v
  rw [← hθ] at hu
  change (chordGraph (leftCornerEdges hpos D)).Adj v u at hu
  rw [chordGraph, SimpleGraph.fromEdgeSet_adj] at hu
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu.1
  rcases Sym2.eq_iff.mp hi with hi | hi
  · exact ⟨i.1, hi.1⟩
  · exact ⟨parentIndex D i, hi.2⟩

private theorem card_edges_vertexClock {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) (i : Fin n) :
    (θ.edges.filter (vertexClock hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ) i ∈ ·)).card =
      if i.1 = 0 then (shape hn θ).degrees.getD i.1 0
      else (shape hn θ).degrees.getD i.1 0 + 1 := by
  rw [card_edges_filter]
  have h := degree_leftCornerInverse_vertexClock hn
    (noncrossingTreeEquiv_decoratedPlaneTree hn θ) i
  have hs := shape_leftCornerInverse hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ)
  rw [leftCornerInverse_noncrossingTreeEquiv] at h hs
  rw [hs]
  convert h using 1

/-- The maximum outdegree is at most the maximum graph degree. -/
theorem rootedMaxDegree_le_graphMaxDegree {n : ℕ} (hn : 0 < n) (θ : NoncrossingTree n) :
    rootedMaxDegree hn θ ≤ graphMaxDegree θ := by
  have hlen : (shape hn θ).degrees.length = n := by simp
  have hne : (shape hn θ).degrees ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  obtain ⟨i, hi, hmax⟩ := List.getElem_of_mem
    (BGW.Probability.WordStatistics.listMaxDegree_mem hne)
  have hi' : i < n := hlen ▸ hi
  have hd := card_edges_vertexClock hn θ ⟨i, hi'⟩
  rw [List.getD_eq_getElem _ _ hi, hmax] at hd
  refine le_trans ?_ (Finset.le_sup (f := fun v : Fin n => (θ.edges.filter (v ∈ ·)).card)
    (Finset.mem_univ (vertexClock hn (noncrossingTreeEquiv_decoratedPlaneTree hn θ) ⟨i, hi'⟩)))
  change (shape hn θ).maxDegree ≤ _
  rw [hd]
  change BGW.Probability.WordStatistics.listMaxDegree (shape hn θ).degrees ≤ _
  split_ifs <;> omega

/-- The maximum graph degree is at most the maximum outdegree plus one. -/
theorem graphMaxDegree_le_rootedMaxDegree_add_one {n : ℕ} (hn : 2 ≤ n) (θ : NoncrossingTree n) :
    graphMaxDegree θ ≤ rootedMaxDegree (by omega) θ + 1 := by
  apply Finset.sup_le
  intro v _
  obtain ⟨i, rfl⟩ := vertexClock_surjective hn θ v
  rw [card_edges_vertexClock]
  have hi : i.1 < (shape (by omega : 0 < n) θ).degrees.length := by simp
  have hle : (shape (by omega : 0 < n) θ).degrees.getD i.1 0 ≤ rootedMaxDegree (by omega) θ := by
    rw [List.getD_eq_getElem _ _ hi]
    exact BGW.Probability.WordStatistics.le_listMaxDegree_of_mem (List.getElem_mem hi)
  split_ifs <;> omega

end StableBGWTailBounds.Theorem20
