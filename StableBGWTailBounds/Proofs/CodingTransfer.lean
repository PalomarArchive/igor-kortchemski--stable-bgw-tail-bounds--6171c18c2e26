/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
public import StableBGWTailBounds.Proofs.CodingTransferAux
import BGW.Tree.Vertices
import Mathlib.Data.List.Indexes
import BGW.Tree.ReverseLexWalk
import BGW.Tree.BranchingOff

/-!
# Transfer between coding orders

The paper's sorted vertex enumerations agree with the library's depth-first traversals, and the
resulting coding paths agree with the library coding walks.
-/

public section

open BGW
open scoped BigOperators

namespace StableBGWTailBounds

open CodingTransferAux

private theorem pairwise_lex_vertices (t : PlaneTree) :
    t.vertices.Pairwise (List.Lex (· < ·)) := by
  induction t with
  | node ts ih =>
    rw [PlaneTree.vertices_node, List.pairwise_cons]
    constructor
    · intro v hv
      cases v with
      | nil =>
        obtain ⟨_, hblock, hmem⟩ := List.mem_flatten.mp hv
        obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hblock
        obtain ⟨w, _, heq⟩ := List.mem_map.mp hmem
        cases heq
      | cons a v => exact .nil
    · rw [List.pairwise_flatten]
      constructor
      · intro block hblock
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hblock
        rw [List.pairwise_map]
        exact (ih _ (List.getElem_mem hi)).imp fun h => List.Lex.cons h
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_mapIdx]
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact List.Lex.rel hij

theorem orderedVertices_lex (t : PlaneTree) : orderedVertices .lex t = t.vertices := by
  classical
  rw [orderedVertices]
  apply mergeSort_eq_self_of_pairwise (r := VertexOrder.lex.Before)
  · intro a b c hab hbc
    change List.Lex (· < ·) a b at hab
    change List.Lex (· < ·) b c at hbc
    change List.Lex (· < ·) a c
    exact lex_trans (r := (· < ·)) (fun h₁ h₂ => Nat.lt_trans h₁ h₂) hab hbc
  · intro a b
    exact lex_total (fun x y => by omega) a b
  · intro a b hab hba
    change List.Lex (· < ·) a b at hab
    change List.Lex (· < ·) b a at hba
    exact (_root_.asymm hab hba).elim
  · exact List.Perm.refl _
  · exact pairwise_lex_vertices t

private theorem map_degreeAt_vertices (t : PlaneTree) :
    t.vertices.map t.degreeAt = t.degrees := by
  change t.vertices.map (fun u => ((t.fringe? u).map PlaneTree.rootDegree).getD 0) = _
  have h := congrArg (List.map (Option.getD · 0))
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simpa only [PlaneTree.degreeAt, List.map_map, Function.comp_def, Option.getD_map,
    Option.getD_some, List.map_id, List.map_id'] using h

/-- The lexicographic jumps are the library Łukasiewicz increments. -/
theorem codingJumps_lex (t : PlaneTree) : codingJumps .lex t = t.increments := by
  unfold codingJumps PlaneTree.increments
  rw [orderedVertices_lex]
  calc
    _ = (t.vertices.map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
      List.map_map.symm
    _ = _ := by rw [map_degreeAt_vertices]

/-- The lexicographic coding path is the library Łukasiewicz path. -/
theorem codingPath_lex (t : PlaneTree) (i : ℕ) : codingPath .lex t i = t.lukasiewicz i := by
  unfold codingPath PlaneTree.lukasiewicz
  rw [show codingJumps .lex t = t.increments from by
    unfold codingJumps PlaneTree.increments
    rw [orderedVertices_lex]
    calc
      _ = (t.vertices.map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
        List.map_map.symm
      _ = _ := by rw [map_degreeAt_vertices]]

private def reverseVertices : PlaneTree → List (List ℕ) :=
  PlaneTree.fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).reverse.flatten

private theorem reverseVertices_node (ts : List PlaneTree) :
    reverseVertices (PlaneTree.node ts) = [] ::
      (ts.mapIdx (fun i t => (reverseVertices t).map (fun u => i :: u))).reverse.flatten := by
  simp only [reverseVertices, PlaneTree.fold_node, List.mapIdx_eq_ofFn, List.length_map,
    List.get_eq_getElem, List.getElem_map]
  rfl

private theorem mem_reverseVertices_iff (t : PlaneTree) (u : List ℕ) :
    u ∈ reverseVertices t ↔ t.IsVertex u := by
  induction t generalizing u with
  | node ts ih =>
    cases u with
    | nil => simp [reverseVertices_node, PlaneTree.IsVertex]
    | cons i u =>
      simp only [reverseVertices_node, List.mem_cons, reduceCtorEq, false_or, List.mem_reverse,
        List.mem_flatten, List.mem_mapIdx, PlaneTree.IsVertex, PlaneTree.fringe?_node_cons]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, hmem⟩
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp hmem
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨s, hs⟩ := (ih _ (List.getElem_mem hj) v).mp hv
        exact ⟨s, by simpa [hj] using hs⟩
      · rintro ⟨s, hs⟩
        by_cases hi : i < ts.length
        · have hsub : ts[i].IsVertex u := ⟨s, by simpa [hi] using hs⟩
          exact ⟨_, ⟨i, hi, rfl⟩,
            List.mem_map_of_mem ((ih _ (List.getElem_mem hi) u).mpr hsub)⟩
        · simp [hi] at hs

private theorem pairwise_reverseVertices (t : PlaneTree) :
    (reverseVertices t).Pairwise (List.Lex (· > ·)) := by
  induction t with
  | node ts ih =>
    rw [reverseVertices_node, List.pairwise_cons]
    constructor
    · intro v hv
      cases v with
      | nil =>
        obtain ⟨block, hblock, hmem⟩ := List.mem_flatten.mp hv
        have hblock' := List.mem_reverse.mp hblock
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hblock'
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
        cases heq
      | cons a v => exact .nil
    · rw [List.pairwise_flatten]
      constructor
      · intro block hblock
        have hblock' := List.mem_reverse.mp hblock
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hblock'
        rw [List.pairwise_map]
        exact (ih _ (List.getElem_mem hi)).imp fun h => List.Lex.cons h
      · rw [List.pairwise_reverse, List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_mapIdx]
        intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        exact List.Lex.rel hij

private theorem reverseVertices_perm (t : PlaneTree) : (reverseVertices t).Perm t.vertices := by
  apply List.Subperm.antisymm
  · exact (pairwise_reverseVertices t).nodup.subperm fun u hu =>
      (PlaneTree.mem_vertices_iff t u).mpr ((mem_reverseVertices_iff t u).mp hu)
  · exact (PlaneTree.nodup_vertices t).subperm fun u hu =>
      (mem_reverseVertices_iff t u).mpr ((PlaneTree.mem_vertices_iff t u).mp hu)

private theorem orderedVertices_reverseVertices (t : PlaneTree) :
    orderedVertices .rev t = reverseVertices t := by
  classical
  rw [orderedVertices]
  apply mergeSort_eq_self_of_pairwise (r := VertexOrder.rev.Before)
  · intro a b c hab hbc
    change List.Lex (· > ·) a b at hab
    change List.Lex (· > ·) b c at hbc
    change List.Lex (· > ·) a c
    exact lex_trans (r := (· > ·)) (fun h₁ h₂ => Nat.lt_trans h₂ h₁) hab hbc
  · intro a b
    exact lex_total (fun x y => by omega) a b
  · intro a b hab hba
    change List.Lex (· > ·) a b at hab
    change List.Lex (· > ·) b a at hba
    exact (_root_.asymm hab hba).elim
  · exact (reverseVertices_perm t).symm
  · exact pairwise_reverseVertices t

/-- The mirrored address, obtained by replacing each child index by its index from the right. -/
def codingMirrorAddress (t : PlaneTree) (v : List ℕ) : List ℕ :=
  (List.range v.length).map fun l => t.degreeAt (v.take l) - 1 - v.getD l 0

/-- Mirroring fixes the root address. -/
theorem codingMirrorAddress_nil (t : PlaneTree) : codingMirrorAddress t [] = [] := by
  simp [codingMirrorAddress]

private theorem codingMirrorAddress_cons {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    {w : List ℕ} (hi : ts[i]? = some r) :
    codingMirrorAddress (PlaneTree.node ts) (i :: w) =
      (ts.length - 1 - i) :: codingMirrorAddress r w := by
  rw [codingMirrorAddress, List.length_cons, List.range_succ_eq_map, List.map_cons]
  simp only [List.take_zero, PlaneTree.degreeAt, PlaneTree.fringe?_nil, Option.map_some,
    PlaneTree.rootDegree_node, Option.getD_some, List.getD_cons_zero]
  congr 1
  rw [codingMirrorAddress]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro l hl
  simp only [List.take_succ_cons, List.getD_cons_succ]
  have hf : (PlaneTree.node ts).fringe? (i :: w.take l) = r.fringe? (w.take l) := by
    simp [hi]
  cases h : r.fringe? (w.take l) <;> simp [PlaneTree.degreeAt, hf, h]

private theorem map_codingMirrorAddress_reverseVertices (t : PlaneTree) :
    (reverseVertices t).map (codingMirrorAddress t) = t.mirror.vertices := by
  induction t with
  | node ts ih =>
    rw [reverseVertices_node, PlaneTree.mirror_node, PlaneTree.vertices_node]
    simp only [List.map_cons]
    congr 1
    rw [List.map_flatten, List.map_reverse]
    apply congrArg List.flatten
    apply List.ext_getElem (by simp)
    intro k hk hk'
    simp only [List.getElem_map, List.getElem_reverse, List.length_mapIdx,
      List.getElem_mapIdx, List.getElem_map, List.map_map,
      List.length_map, List.length_mapIdx, Function.comp_def]
    let i := ts.length - 1 - k
    have hkts : k < ts.length := by simpa using hk
    have hi : i < ts.length := by simp [i]; omega
    have hik : ts.length - 1 - i = k := by simp [i]; omega
      -- The two reversed blocks refer to the same original child.
    change List.map (fun x => codingMirrorAddress (PlaneTree.node ts) (i :: x))
      (reverseVertices ts[i]) = List.map (fun u => k :: u) ts[i].mirror.vertices
    have hb := congrArg (List.map (fun u => k :: u)) (ih ts[i] (List.getElem_mem hi))
    rw [← hb]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro u hu
    rw [codingMirrorAddress_cons (List.getElem?_eq_getElem hi), hik]
/-- Mapping the reverse-order addresses to the mirrored tree gives its depth-first enumeration. -/
theorem orderedVertices_rev (t : PlaneTree) :
    (orderedVertices .rev t).map (codingMirrorAddress t) = t.mirror.vertices := by
  rw [orderedVertices_reverseVertices, map_codingMirrorAddress_reverseVertices]

private theorem rightBO_cons {ts : List PlaneTree} {r : PlaneTree} {j : ℕ} {w : List ℕ}
    (hj : ts[j]? = some r) :
    PlaneTree.rightBranchingOff (PlaneTree.node ts) (j :: w) =
      ((ts.length : ℤ) - 1 - j) + PlaneTree.rightBranchingOff r w := by
  unfold PlaneTree.rightBranchingOff
  simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def, List.take_zero, List.getD_cons_zero]
  congr 1
  · simp [PlaneTree.degreeAt]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    simp only [List.take_succ_cons, List.getD_cons_succ]
    have hf : (PlaneTree.node ts).fringe? (j :: w.take l) = r.fringe? (w.take l) := by
      simp [hj]
    cases h : r.fringe? (w.take l) <;> simp [PlaneTree.degreeAt, hf, h]

private theorem leftBO_cons (j : ℕ) (w : List ℕ) :
    PlaneTree.leftBranchingOff (j :: w) = (j : ℤ) + PlaneTree.leftBranchingOff w := by
  simp [PlaneTree.leftBranchingOff, List.range_succ_eq_map, List.map_map, Function.comp_def]

private theorem codingMirror_lookup_cons {ts : List PlaneTree} {r : PlaneTree} {i : ℕ}
    (hi : ts[i]? = some r) :
    (ts.map PlaneTree.mirror).reverse[ts.length - 1 - i]? = some r.mirror := by
  have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getElem?_reverse']
  · rw [List.getElem?_map, hi]
    rfl
  · simp only [List.length_map]
    omega

/-- Right-branching counts in the mirrored tree become left-branching sums. -/
theorem rightBranchingOff_codingMirror {t s : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = some s) :
    PlaneTree.rightBranchingOff t.mirror (codingMirrorAddress t v) =
      PlaneTree.leftBranchingOff v := by
  induction v generalizing t s with
  | nil => simp [codingMirrorAddress, PlaneTree.rightBranchingOff, PlaneTree.leftBranchingOff]
  | cons i w ih =>
    cases t with
    | node ts =>
      simp only [PlaneTree.fringe?_node_cons] at hv
      cases hi : ts[i]? with
      | none => simp [hi] at hv
      | some r =>
        simp only [hi, Option.bind_some] at hv
        have hi' : i < ts.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [codingMirrorAddress_cons hi, PlaneTree.mirror_node,
          rightBO_cons (codingMirror_lookup_cons hi), ih hv, leftBO_cons]
        simp only [List.length_reverse, List.length_map]
        omega

private theorem map_degreeAt_reverseVertices (t : PlaneTree) :
    (reverseVertices t).map t.degreeAt = t.reverseDegrees := by
  induction t with
  | node ts ih =>
    have hblocks : (ts.mapIdx (fun i t => (reverseVertices t).map (fun u => i :: u))).map
        (List.map (PlaneTree.node ts).degreeAt) = ts.map PlaneTree.reverseDegrees := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have hi'' : i < ts.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_mapIdx]
      rw [← ih _ (List.getElem_mem hi''), List.map_map]
      apply List.map_congr_left
      intro u hu
      simp [PlaneTree.degreeAt, hi'']
    rw [reverseVertices_node, PlaneTree.reverseDegrees_node]
    simp only [List.map_cons, PlaneTree.degreeAt, PlaneTree.fringe?_nil, Option.map_some,
      Option.getD_some, PlaneTree.rootDegree_node, List.map_flatten, List.map_reverse]
    rw [hblocks]

/-- The reverse-lexicographic jumps are the depth-first increments of the mirrored tree. -/
theorem codingJumps_rev (t : PlaneTree) : codingJumps .rev t = t.mirror.increments := by
  unfold codingJumps PlaneTree.increments
  rw [orderedVertices_reverseVertices]
  calc
    _ = ((reverseVertices t).map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
      List.map_map.symm
    _ = _ := by rw [map_degreeAt_reverseVertices, PlaneTree.reverseDegrees_eq_degrees_mirror]

/-- The reverse-lexicographic coding path is the library right-first depth-first walk. -/
theorem codingPath_rev (t : PlaneTree) (i : ℕ) : codingPath .rev t i = t.reverseLexWalk i := by
  unfold codingPath
  rw [show codingJumps .rev t = t.mirror.increments from by
    unfold codingJumps PlaneTree.increments
    rw [orderedVertices_reverseVertices]
    calc
      _ = ((reverseVertices t).map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
        List.map_map.symm
      _ = _ := by rw [map_degreeAt_reverseVertices, PlaneTree.reverseDegrees_eq_degrees_mirror]]
  exact (PlaneTree.reverseLexWalk_eq_lukasiewicz_mirror t i).symm

end StableBGWTailBounds
