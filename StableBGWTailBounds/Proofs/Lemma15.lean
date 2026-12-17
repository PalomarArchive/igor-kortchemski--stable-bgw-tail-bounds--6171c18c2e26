/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.CodingTransfer
import StableBGWTailBounds.Proofs.Lemma15Aux
import BGW.Tree.BranchingOff
import Mathlib.Data.List.GetD

/-!
# Proof of Lemma 15

The branching-count descriptions of the three coding paths. The two depth-first cases use finite
decompositions of branching vertices and the library's Łukasiewicz branching identities.
-/

public section

open BGW
open scoped BigOperators

namespace StableBGWTailBounds

private theorem isVertex_append_singleton_of_lt_degreeAt (t : PlaneTree) (u : List ℕ)
    {c : ℕ} (hc : c < t.degreeAt u) : t.IsVertex (u ++ [c]) := by
  cases h : t.fringe? u with
  | none => simp [PlaneTree.degreeAt, h] at hc
  | some s =>
    rw [PlaneTree.degreeAt_of_fringe h] at hc
    exact (PlaneTree.isVertex_append_iff t u [c]).mpr
      ⟨s, h, (PlaneTree.isVertex_singleton_iff s c).mpr hc⟩

private theorem lt_degreeAt_of_isVertex_append_singleton {t : PlaneTree} {u : List ℕ}
    {c : ℕ} (hc : t.IsVertex (u ++ [c])) : c < t.degreeAt u := by
  obtain ⟨s, hs, hvc⟩ := (PlaneTree.isVertex_append_iff t u [c]).mp hc
  rw [PlaneTree.degreeAt_of_fringe hs]
  exact (PlaneTree.isVertex_singleton_iff s c).mp hvc

private def rightBranchBlock (t : PlaneTree) (v : List ℕ) (l : ℕ) : Finset (List ℕ) :=
  ((Finset.range (t.degreeAt (v.take l))).filter (v.getD l 0 < ·)).image
    (fun c => v.take l ++ [c])

private def leftBranchBlock (t : PlaneTree) (v : List ℕ) (l : ℕ) : Finset (List ℕ) :=
  ((Finset.range (t.degreeAt (v.take l))).filter (· < v.getD l 0)).image
    (fun c => v.take l ++ [c])

private def rightBranchFinset (t : PlaneTree) (v : List ℕ) : Finset (List ℕ) :=
  (Finset.range v.length).biUnion (rightBranchBlock t v)

private def leftBranchFinset (t : PlaneTree) (v : List ℕ) : Finset (List ℕ) :=
  (Finset.range v.length).biUnion (leftBranchBlock t v)

private theorem card_rightBranchBlock (t : PlaneTree) (v : List ℕ) (l : ℕ) :
    (rightBranchBlock t v l).card = t.degreeAt (v.take l) - (v.getD l 0 + 1) := by
  rw [rightBranchBlock, Finset.card_image_iff.mpr]
  · have h : (Finset.range (t.degreeAt (v.take l))).filter (v.getD l 0 < ·) =
        Finset.Ico (v.getD l 0 + 1) (t.degreeAt (v.take l)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [h, Nat.card_Ico]
  · intro c _ d _ h
    exact List.singleton_inj.mp (List.append_cancel_left h)

private theorem card_leftBranchBlock (t : PlaneTree) (v : List ℕ) (l : ℕ) :
    (leftBranchBlock t v l).card = min (t.degreeAt (v.take l)) (v.getD l 0) := by
  rw [leftBranchBlock, Finset.card_image_iff.mpr]
  · have h : (Finset.range (t.degreeAt (v.take l))).filter (· < v.getD l 0) =
        Finset.range (min (t.degreeAt (v.take l)) (v.getD l 0)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h, Finset.card_range]
  · intro c _ d _ h
    exact List.singleton_inj.mp (List.append_cancel_left h)

private theorem disjoint_rightBranchBlocks (t : PlaneTree) (v : List ℕ) :
    (↑(Finset.range v.length) : Set ℕ).PairwiseDisjoint (rightBranchBlock t v) := by
  intro l hl l' hl' hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro w hw hw'
  simp only [rightBranchBlock, Finset.mem_image] at hw hw'
  obtain ⟨c, hc, rfl⟩ := hw
  obtain ⟨c', hc', heq⟩ := hw'
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton, List.length_take_of_le
    (Nat.le_of_lt (Finset.mem_range.mp hl)),
    List.length_take_of_le (Nat.le_of_lt (Finset.mem_range.mp hl'))] at hlen
  exact hne (by omega)

private theorem disjoint_leftBranchBlocks (t : PlaneTree) (v : List ℕ) :
    (↑(Finset.range v.length) : Set ℕ).PairwiseDisjoint (leftBranchBlock t v) := by
  intro l hl l' hl' hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro w hw hw'
  simp only [leftBranchBlock, Finset.mem_image] at hw hw'
  obtain ⟨c, hc, rfl⟩ := hw
  obtain ⟨c', hc', heq⟩ := hw'
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton, List.length_take_of_le
    (Nat.le_of_lt (Finset.mem_range.mp hl)),
    List.length_take_of_le (Nat.le_of_lt (Finset.mem_range.mp hl'))] at hlen
  exact hne (by omega)

private theorem ncard_branchesRight (t : PlaneTree) (v : List ℕ) :
    {w | w ∈ t.vertices ∧ BranchesRight v w}.ncard =
      ((List.range v.length).map fun l => t.degreeAt (v.take l) - (v.getD l 0 + 1)).sum := by
  classical
  have hfin : {w | w ∈ t.vertices ∧ BranchesRight v w}.Finite :=
    t.vertices.finite_toSet.subset fun _ h => h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hset : hfin.toFinset = rightBranchFinset t v := by
    ext w
    simp only [Set.Finite.mem_toFinset, rightBranchFinset, Finset.mem_biUnion,
      rightBranchBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, l, hl, c, rfl, hc⟩
      refine ⟨l, hl, c, ⟨?_, hc⟩, rfl⟩
      exact lt_degreeAt_of_isVertex_append_singleton
        ((PlaneTree.mem_vertices_iff t _).mp hv)
    · rintro ⟨l, hl, c, ⟨hc, hc'⟩, rfl⟩
      exact ⟨(PlaneTree.mem_vertices_iff t _).mpr
        (isVertex_append_singleton_of_lt_degreeAt t _ hc), l, hl, c, rfl, hc'⟩
  rw [hset, rightBranchFinset, Finset.card_biUnion (disjoint_rightBranchBlocks t v)]
  simp_rw [card_rightBranchBlock]
  rw [← List.toFinset_range, List.sum_toFinset _ (List.nodup_range)]

private theorem ncard_branchesLeft (t : PlaneTree) (v : List ℕ) :
    {w | w ∈ t.vertices ∧ BranchesLeft v w}.ncard =
      ((List.range v.length).map fun l => min (t.degreeAt (v.take l)) (v.getD l 0)).sum := by
  classical
  have hfin : {w | w ∈ t.vertices ∧ BranchesLeft v w}.Finite :=
    t.vertices.finite_toSet.subset fun _ h => h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hset : hfin.toFinset = leftBranchFinset t v := by
    ext w
    simp only [Set.Finite.mem_toFinset, leftBranchFinset, Finset.mem_biUnion,
      leftBranchBlock, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hv, l, hl, c, rfl, hc⟩
      refine ⟨l, hl, c, ⟨?_, hc⟩, rfl⟩
      exact lt_degreeAt_of_isVertex_append_singleton
        ((PlaneTree.mem_vertices_iff t _).mp hv)
    · rintro ⟨l, hl, c, ⟨hc, hc'⟩, rfl⟩
      exact ⟨(PlaneTree.mem_vertices_iff t _).mpr
        (isVertex_append_singleton_of_lt_degreeAt t _ hc), l, hl, c, rfl, hc'⟩
  rw [hset, leftBranchFinset, Finset.card_biUnion (disjoint_leftBranchBlocks t v)]
  simp_rw [card_leftBranchBlock]
  rw [← List.toFinset_range, List.sum_toFinset _ (List.nodup_range)]

private theorem getD_lt_degreeAt_take {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v)
    {l : ℕ} (hl : l < v.length) : v.getD l 0 < t.degreeAt (v.take l) := by
  have hvpre : t.IsVertex (v.take (l + 1)) := by
    apply PlaneTree.IsVertex.prefix (v := v.drop (l + 1))
    simpa only [List.take_append_drop] using hv
  have htake : v.take (l + 1) = v.take l ++ [v.getD l 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hl]
    simp only [Option.toList_some, List.getD_eq_getElem _ _ hl]
  rw [htake] at hvpre
  exact lt_degreeAt_of_isVertex_append_singleton hvpre

private theorem rightBranchingOff_eq_ncard {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) : (PlaneTree.rightBranchingOff t v : ℤ) =
      ({w | w ∈ t.vertices ∧ BranchesRight v w}.ncard : ℤ) := by
  rw [ncard_branchesRight, PlaneTree.rightBranchingOff]
  push_cast
  apply congrArg List.sum
  rw [List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  have h := getD_lt_degreeAt_take hv hl
  rw [Nat.cast_sub (by omega : v.getD l 0 + 1 ≤ t.degreeAt (v.take l))]
  push_cast
  omega

private theorem leftBranchingOff_eq_ncard {t : PlaneTree} {v : List ℕ}
    (hv : t.IsVertex v) : (PlaneTree.leftBranchingOff v : ℤ) =
      ({w | w ∈ t.vertices ∧ BranchesLeft v w}.ncard : ℤ) := by
  rw [ncard_branchesLeft, PlaneTree.leftBranchingOff]
  push_cast
  apply congrArg List.sum
  rw [List.map_map]
  simp only [Function.comp_def]
  apply List.map_congr_left
  intro l hl
  rw [List.mem_range] at hl
  have h := getD_lt_degreeAt_take hv hl
  rw [min_eq_right (by omega : v.getD l 0 ≤ t.degreeAt (v.take l))]

/-- Lemma 15 (i) (`lem:cod`): the lexicographical path counts the children branching to the right
of the path from the root. -/
theorem lemma15_i_proof (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    codingPath .lex t i =
      {w | w ∈ t.vertices ∧ BranchesRight ((orderedVertices .lex t).getD i []) w}.ncard := by
  let k : Fin t.size := ⟨i, hi⟩
  have hv : t.IsVertex t.vertices[k] := by
    exact (PlaneTree.mem_vertices_iff t _).mp (List.getElem_mem (by simpa only [PlaneTree.length_vertices] using k.isLt))
  rw [codingPath_lex, PlaneTree.lukasiewicz_eq_rightBranching t k, orderedVertices_lex,
    List.getD_eq_getElem _ _ (by simpa using hi)]
  obtain ⟨s, hs⟩ := hv
  exact rightBranchingOff_eq_ncard ⟨s, hs⟩

/-- Lemma 15 (ii) (`lem:cod`): the reverse-lexicographical path counts the children branching to
the left of the path from the root. -/
theorem lemma15_ii_proof (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    codingPath .rev t i =
      {w | w ∈ t.vertices ∧ BranchesLeft ((orderedVertices .rev t).getD i []) w}.ncard := by
  classical
  let v := (orderedVertices .rev t).getD i []
  have hsize : (orderedVertices .rev t).length = t.size := by
    have hlen := congrArg List.length (orderedVertices_rev t)
    simpa only [List.length_map, PlaneTree.length_vertices, PlaneTree.size_mirror] using hlen
  have hidx : i < (orderedVertices .rev t).length := by simpa only [hsize] using hi
  have hv : t.IsVertex v := by
    have hm : v ∈ orderedVertices .rev t := by
      change (orderedVertices .rev t).getD i [] ∈ _
      rw [List.getD_eq_getElem _ _ hidx]
      exact List.getElem_mem hidx
    rw [orderedVertices] at hm
    exact (PlaneTree.mem_vertices_iff t _).mp ((List.mem_mergeSort).mp hm)
  have hmi : i < t.mirror.vertices.length := by simpa [PlaneTree.size_mirror] using hi
  have haddr : codingMirrorAddress t v = t.mirror.vertices.get ⟨i, hmi⟩ := by
    have hm := (List.getD_map (n := i) (orderedVertices .rev t) [] (codingMirrorAddress t)).symm
    rw [orderedVertices_rev] at hm
    simpa only [v, codingMirrorAddress_nil,
      List.getD_eq_getElem _ _ hmi, List.get_eq_getElem] using hm
  let k : Fin t.mirror.size := ⟨i, by simpa only [PlaneTree.size_mirror] using hi⟩
  obtain ⟨s, hs⟩ := hv
  rw [codingPath_rev, PlaneTree.reverseLexWalk_eq_lukasiewicz_mirror,
    PlaneTree.lukasiewicz_eq_rightBranching t.mirror k]
  change PlaneTree.rightBranchingOff t.mirror (t.mirror.vertices.get ⟨i, hmi⟩) = _
  rw [← haddr, rightBranchingOff_codingMirror hs]
  exact leftBranchingOff_eq_ncard ⟨s, hs⟩

/-- Lemma 15 (iii) (`lem:cod`): for `v = u(i - 1)` at generation `k`, `W^bfs_i + 1` is the number of
children of the vertices of generation `k` up to `v`, plus the number of vertices of generation
`k` after `v`. -/
theorem lemma15_iii_proof (t : PlaneTree) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t.size) :
    let v := (orderedVertices .bfs t).getD (i - 1) []
    codingPath .bfs t i + 1 =
      {w | w ∈ t.vertices ∧ w.length = v.length + 1 ∧
          (w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v)}.ncard +
        {w | w ∈ t.vertices ∧ w.length = v.length ∧ VertexOrder.bfs.Before v w}.ncard := by
  exact lemma15_iii_aux t hi hit

end StableBGWTailBounds
