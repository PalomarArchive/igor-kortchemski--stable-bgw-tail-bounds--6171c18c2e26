/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import BGW.Tree.BreadthFirst.Basic
import BGW.Tree.Width
import BGW.Tree.Vertices
import BGW.Tree.Fringe
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort

/-!
# Breadth-first coding transfer

Generationwise addresses identify the paper's breadth-first sorting with the library's FIFO
traversal and coding path.
-/

public section

open BGW
open scoped BigOperators

namespace StableBGWTailBounds

namespace CodingTransferAux

/-- The addresses of the children of `v`. -/
@[expose] def childAddresses (t : PlaneTree) (v : List ℕ) : List (List ℕ) :=
  (List.range (t.degreeAt v)).map fun c => v ++ [c]

/-- The addresses of the children of the vertices of a list. -/
@[expose] def nextAddresses (t : PlaneTree) : List (List ℕ) → List (List ℕ) :=
  List.flatMap (childAddresses t)

/-- The addresses of the vertices of generation `h`, in lexicographical order. -/
@[expose] def generationAddresses (t : PlaneTree) : ℕ → List (List ℕ)
  | 0 => [[]]
  | h + 1 => nextAddresses t (generationAddresses t h)

/-- The breadth-first list of vertex addresses, grouped by generation. -/
@[expose] def breadthFirstVertices (t : PlaneTree) : List (List ℕ) :=
  (List.range (t.treeHeight + 1)).flatMap (generationAddresses t)

/-- The subtrees hanging at a list of addresses. -/
@[expose] def fringeForest (t : PlaneTree) (vs : List (List ℕ)) : PlaneForest :=
  vs.filterMap t.fringe?

theorem fringeForest_childAddresses {t s : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = some s) :
    fringeForest t (childAddresses t v) = s.children := by
  have hd : t.degreeAt v = s.children.length := by
    rw [PlaneTree.degreeAt_of_fringe hv]
    rfl
  rw [fringeForest, childAddresses, hd, List.filterMap_map]
  change (List.range s.children.length).filterMap (fun c => t.fringe? (v ++ [c])) = _
  have hmap : (List.range s.children.length).filterMap
      (fun c => t.fringe? (v ++ [c])) =
      (List.range s.children.length).map (fun c => s.children.getD c PlaneTree.leaf) := by
    apply List.filterMap_eq_map_iff_forall_eq_some.mpr
    intro c hc
    rw [List.mem_range] at hc
    rw [PlaneTree.fringe?_append, hv, Option.bind_some]
    simp [PlaneTree.fringe?_cons, hc]
  rw [hmap]
  apply List.ext_getElem (by simp)
  intro c h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h₂

theorem fringeForest_childAddresses_of_none {t : PlaneTree} {v : List ℕ}
    (hv : t.fringe? v = none) :
    fringeForest t (childAddresses t v) = [] := by
  rw [fringeForest, childAddresses, List.filterMap_map]
  apply List.filterMap_eq_nil_iff.mpr
  intro c hc
  change t.fringe? (v ++ [c]) = none
  rw [PlaneTree.fringe?_append, hv]
  rfl

theorem fringeForest_nextAddresses (t : PlaneTree) (vs : List (List ℕ)) :
    fringeForest t (nextAddresses t vs) = PlaneForest.nextGeneration (fringeForest t vs) := by
  induction vs with
  | nil => simp [nextAddresses, fringeForest, PlaneForest.nextGeneration]
  | cons v vs ih =>
    simp only [nextAddresses, List.flatMap_cons, fringeForest, List.filterMap_append,
      List.filterMap_cons, PlaneForest.nextGeneration]
    cases hv : t.fringe? v with
    | none =>
      have hc : List.filterMap t.fringe? (childAddresses t v) = [] :=
        fringeForest_childAddresses_of_none hv
      simp only [hc, List.nil_append]
      simpa only [nextAddresses, fringeForest, PlaneForest.nextGeneration] using ih
    | some s =>
      simp only [List.map_cons, List.flatten_cons]
      have hc : List.filterMap t.fringe? (childAddresses t v) = s.children :=
        fringeForest_childAddresses hv
      rw [hc]
      exact congrArg (fun q : PlaneForest => s.children ++ q)
        (by simpa only [nextAddresses, fringeForest, PlaneForest.nextGeneration] using ih)

theorem frontier_succ_eq_nextGeneration (h : ℕ) (ts : PlaneForest) :
    PlaneForest.frontier (h + 1) ts =
      PlaneForest.nextGeneration (PlaneForest.frontier h ts) := by
  induction h generalizing ts with
  | zero => rfl
  | succ h ih => exact ih (PlaneForest.nextGeneration ts)

theorem fringeForest_generationAddresses (t : PlaneTree) (h : ℕ) :
    fringeForest t (generationAddresses t h) = PlaneForest.frontier h [t] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [generationAddresses, fringeForest_nextAddresses, ih]
    exact (frontier_succ_eq_nextGeneration h [t]).symm

theorem mem_generationAddresses {t : PlaneTree} {u : List ℕ} {h : ℕ} :
    u ∈ generationAddresses t h ↔ u ∈ t.vertices ∧ u.length = h := by
  induction h generalizing u with
  | zero =>
    constructor
    · intro hu
      have hu' : u = [] := by simpa [generationAddresses] using hu
      subst u
      simp [PlaneTree.mem_vertices_iff]
    · rintro ⟨hu, hl⟩
      have hu' : u = [] := List.length_eq_zero_iff.mp hl
      subst u
      simp [generationAddresses]
  | succ h ih =>
    constructor
    · intro hu
      rw [generationAddresses, nextAddresses, List.mem_flatMap] at hu
      obtain ⟨v, hv, hu⟩ := hu
      rw [childAddresses, List.mem_map] at hu
      obtain ⟨c, hc, rfl⟩ := hu
      rw [List.mem_range] at hc
      have hv' := ih.mp hv
      obtain ⟨s, hs⟩ := (PlaneTree.mem_vertices_iff t v).mp hv'.1
      have hc' : c < s.rootDegree := by
        simpa only [PlaneTree.degreeAt_of_fringe hs] using hc
      constructor
      · apply (PlaneTree.mem_vertices_iff t _).mpr
        exact (PlaneTree.isVertex_append_iff t v [c]).mpr
          ⟨s, hs, (PlaneTree.isVertex_singleton_iff s c).mpr hc'⟩
      · simp [hv'.2]
    · rintro ⟨hu, hl⟩
      have hne : u ≠ [] := by
        intro hu'
        subst u
        simp at hl
      let v := u.dropLast
      let c := u.getLast hne
      have huv : v ++ [c] = u := List.dropLast_append_getLast hne
      have hvvert : t.IsVertex v := by
        apply PlaneTree.IsVertex.prefix (v := [c])
        rw [huv]
        exact (PlaneTree.mem_vertices_iff t u).mp hu
      have hv : v ∈ generationAddresses t h := by
        apply ih.mpr
        constructor
        · exact (PlaneTree.mem_vertices_iff t v).mpr hvvert
        · simp [v, hl]
      obtain ⟨s, hs⟩ := hvvert
      have hchild : (v ++ [c]) ∈ t.vertices := by simpa only [huv] using hu
      have hc : c < t.degreeAt v := by
        rw [PlaneTree.degreeAt_of_fringe hs]
        apply (PlaneTree.isVertex_singleton_iff s c).mp
        obtain ⟨r, hr⟩ := (PlaneTree.mem_vertices_iff t (v ++ [c])).mp hchild
        rw [PlaneTree.fringe?_append, hs, Option.bind_some] at hr
        exact ⟨r, hr⟩
      rw [← huv, generationAddresses, nextAddresses, List.mem_flatMap]
      exact ⟨v, hv, by simp [childAddresses, hc]⟩

theorem breadthFirst_append_left (ts ss : PlaneForest) :
    PlaneForest.breadthFirst (ts ++ ss) =
      ts ++ PlaneForest.breadthFirst (ss ++ PlaneForest.nextGeneration ts) := by
  induction ts generalizing ss with
  | nil => simp [PlaneForest.nextGeneration]
  | cons t ts ih =>
    simp only [List.cons_append, PlaneForest.breadthFirst_cons, List.cons.injEq, true_and]
    rw [List.append_assoc, ih (ss ++ t.children)]
    simp only [List.append_assoc, PlaneForest.nextGeneration, List.map_cons, List.flatten_cons]

theorem breadthFirst_eq_cons_nextGeneration (ts : PlaneForest) :
    PlaneForest.breadthFirst ts =
      ts ++ PlaneForest.breadthFirst (PlaneForest.nextGeneration ts) := by
  simpa using breadthFirst_append_left ts []

theorem breadthFirst_take_frontier (ts : PlaneForest) (h : ℕ) :
    PlaneForest.breadthFirst ts =
      ((List.range h).flatMap fun k => PlaneForest.frontier k ts) ++
        PlaneForest.breadthFirst (PlaneForest.frontier h ts) := by
  induction h with
  | zero => simp [PlaneForest.frontier]
  | succ h ih =>
    rw [ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    congr 1
    rw [frontier_succ_eq_nextGeneration]
    exact breadthFirst_eq_cons_nextGeneration (PlaneForest.frontier h ts)

theorem lex_append_of_length_eq {α : Type*} {r : α → α → Prop} {v w : List α}
    (hlen : v.length = w.length) (h : List.Lex r v w) :
    ∀ xs ys : List α, List.Lex r (v ++ xs) (w ++ ys) := by
  induction h with
  | nil => simp at hlen
  | rel h =>
    intro xs ys
    exact .rel h
  | cons h ih =>
    intro xs ys
    exact List.Lex.cons (ih (by simpa using hlen) xs ys)

theorem pairwise_childAddresses (t : PlaneTree) (v : List ℕ) :
    (childAddresses t v).Pairwise (List.Lex (· < ·)) := by
  rw [childAddresses, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  exact List.Lex.append_left _ (.rel hij) v

theorem pairwise_generationAddresses (t : PlaneTree) (h : ℕ) :
    (generationAddresses t h).Pairwise (List.Lex (· < ·)) := by
  induction h with
  | zero => simp [generationAddresses]
  | succ h ih =>
    rw [generationAddresses, nextAddresses, List.pairwise_flatMap]
    constructor
    · intro v hv
      exact pairwise_childAddresses t v
    · rw [List.pairwise_iff_getElem] at ih ⊢
      intro i j hi hj hij x hx y hy
      have hvi := List.getElem_mem hi
      have hvj := List.getElem_mem hj
      have hlen : (generationAddresses t h)[i].length =
          (generationAddresses t h)[j].length := by
        rw [(mem_generationAddresses.mp hvi).2, (mem_generationAddresses.mp hvj).2]
      rw [childAddresses, List.mem_map] at hx hy
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      exact lex_append_of_length_eq hlen (ih i j hi hj hij) [c] [d]

theorem pairwise_before_generationAddresses (t : PlaneTree) (h : ℕ) :
    (generationAddresses t h).Pairwise VertexOrder.bfs.Before := by
  have hlex := pairwise_generationAddresses t h
  rw [List.pairwise_iff_getElem] at hlex ⊢
  intro i j hi hj hij
  exact Or.inr ⟨(mem_generationAddresses.mp (List.getElem_mem hi)).2.trans
    (mem_generationAddresses.mp (List.getElem_mem hj)).2.symm, hlex i j hi hj hij⟩

theorem pairwise_breadthFirstVertices (t : PlaneTree) :
    (breadthFirstVertices t).Pairwise VertexOrder.bfs.Before := by
  rw [breadthFirstVertices, List.pairwise_flatMap]
  constructor
  · intro h hh
    exact pairwise_before_generationAddresses t h
  · rw [List.pairwise_iff_getElem]
    intro h k hh hk hhk x hx y hy
    simp only [List.getElem_range] at hx hy ⊢
    exact Or.inl ((mem_generationAddresses.mp hx).2 ▸ (mem_generationAddresses.mp hy).2 ▸ hhk)

theorem bfs_before_irrefl {v w : List ℕ} (h : VertexOrder.bfs.Before v w) : v ≠ w := by
  intro hvw
  subst w
  rcases h with h | ⟨h, hlex⟩
  · exact (Nat.lt_irrefl _ h).elim
  · exact (_root_.asymm hlex hlex).elim

theorem breadthFirstVertices_nodup (t : PlaneTree) : (breadthFirstVertices t).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (pairwise_breadthFirstVertices t).imp fun h heq => bfs_before_irrefl h heq

theorem length_le_treeHeight_of_mem_vertices {t : PlaneTree} {u : List ℕ}
    (hu : u ∈ t.vertices) : u.length ≤ t.treeHeight := by
  have hle := Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hu)
  rwa [← PlaneTree.treeHeight_eq_vertices_sup] at hle

theorem mem_breadthFirstVertices_iff (t : PlaneTree) (u : List ℕ) :
    u ∈ breadthFirstVertices t ↔ u ∈ t.vertices := by
  constructor
  · intro hu
    rw [breadthFirstVertices, List.mem_flatMap] at hu
    obtain ⟨h, hh, hu⟩ := hu
    exact (mem_generationAddresses.mp hu).1
  · intro hu
    have hheight := length_le_treeHeight_of_mem_vertices hu
    rw [breadthFirstVertices, List.mem_flatMap]
    exact ⟨u.length, List.mem_range.mpr (by omega), mem_generationAddresses.mpr ⟨hu, rfl⟩⟩

theorem breadthFirstVertices_perm (t : PlaneTree) : (breadthFirstVertices t).Perm t.vertices := by
  apply List.Subperm.antisymm
  · exact (breadthFirstVertices_nodup t).subperm fun u hu =>
      (mem_breadthFirstVertices_iff t u).mp hu
  · exact (PlaneTree.nodup_vertices t).subperm fun u hu =>
      (mem_breadthFirstVertices_iff t u).mpr hu

theorem lex_total {α : Type*} {r : α → α → Prop}
    (hr : ∀ a b, r a b ∨ a = b ∨ r b a) : ∀ a b : List α,
      List.Lex r a b ∨ a = b ∨ List.Lex r b a := by
  intro a
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => exact Or.inl .nil
  | cons a as ih =>
    intro b
    cases b with
    | nil => exact Or.inr (Or.inr .nil)
    | cons b bs =>
      rcases hr a b with h | h | h
      · exact Or.inl (.rel h)
      · subst b
        rcases ih bs with h | h | h
        · exact Or.inl (.cons h)
        · exact Or.inr (Or.inl (congrArg (a :: ·) h))
        · exact Or.inr (Or.inr (.cons h))
      · exact Or.inr (Or.inr (.rel h))

theorem lex_trans {α : Type*} {r : α → α → Prop}
    (hr : ∀ {a b c : α}, r a b → r b c → r a c) :
    ∀ {a b c : List α}, List.Lex r a b → List.Lex r b c → List.Lex r a c := by
  intro a b c hab
  induction hab generalizing c with
  | nil =>
    intro hbc
    cases hbc with
    | rel h => exact .nil
    | cons h => exact .nil
  | rel h =>
    intro hbc
    cases hbc with
    | rel h' => exact .rel (hr h h')
    | cons h' => exact .rel h
  | cons h ih =>
    intro hbc
    cases hbc with
    | rel h' => exact .rel h'
    | cons h' => exact .cons (ih h')

theorem mergeSort_eq_self_of_pairwise {α : Type*} {r : α → α → Prop}
    [DecidableEq α] [DecidableRel r] (htrans : ∀ {a b c}, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ a = b ∨ r b a)
    (hasymm : ∀ {a b}, r a b → ¬r b a) {l l' : List α} (hperm : l.Perm l')
    (hl : l'.Pairwise r) :
    l.mergeSort (fun a b => decide (a = b ∨ r a b)) = l' := by
  classical
  apply List.Perm.eq_of_pairwise (le := fun a b => a = b ∨ r a b) (l₁ :=
      l.mergeSort (fun a b => decide (a = b ∨ r a b)))
  · intro a b _ _ hab hba
    rcases hab with rfl | hab
    · rfl
    rcases hba with rfl | hba
    · rfl
    · exact (hasymm hab hba).elim
  · have hs := List.pairwise_mergeSort (le := fun a b => decide (a = b ∨ r a b)) (l := l) (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      rcases hab with rfl | hab
      · exact hbc
      rcases hbc with rfl | hbc
      · exact Or.inr hab
      · exact Or.inr (htrans hab hbc)) (by
      intro a b
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      rcases htotal a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h))
    simpa only [decide_eq_true_eq] using hs
  · exact hl.imp fun h => Or.inr h
  · exact (List.mergeSort_perm l (fun a b => decide (a = b ∨ r a b))).trans hperm

theorem bfs_before_trans {a b c : List ℕ} (hab : VertexOrder.bfs.Before a b)
    (hbc : VertexOrder.bfs.Before b c) : VertexOrder.bfs.Before a c := by
  rcases hab with hlen | ⟨heq, hlex⟩
  · rcases hbc with hlen' | ⟨heq', hlex'⟩
    · exact Or.inl (hlen.trans hlen')
    · exact Or.inl (by omega)
  · rcases hbc with hlen' | ⟨heq', hlex'⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨heq.trans heq', lex_trans (r := ((· < ·) : ℕ → ℕ → Prop)) (fun h₁ h₂ => Nat.lt_trans h₁ h₂) hlex hlex'⟩

theorem bfs_before_total (v w : List ℕ) :
    VertexOrder.bfs.Before v w ∨ v = w ∨ VertexOrder.bfs.Before w v := by
  rcases lt_trichotomy v.length w.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lex_total (r := ((· < ·) : ℕ → ℕ → Prop)) (fun x y => by omega) v w with hlex | heq | hlex
    · exact Or.inl (Or.inr ⟨h, hlex⟩)
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hlex⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem bfs_before_asymm {a b : List ℕ} (hab : VertexOrder.bfs.Before a b) :
    ¬VertexOrder.bfs.Before b a := by
  intro hba
  rcases hab with hlen | ⟨heq, hlex⟩
  · rcases hba with hlen' | ⟨heq', hlex'⟩ <;> omega
  · rcases hba with hlen' | ⟨heq', hlex'⟩
    · omega
    · exact _root_.asymm hlex hlex'

end CodingTransferAux

open CodingTransferAux

/-- Sorting in breadth-first order gives the generationwise breadth-first vertex list. -/
theorem orderedVertices_bfs (t : PlaneTree) :
    orderedVertices .bfs t = breadthFirstVertices t := by
  classical
  rw [orderedVertices]
  apply mergeSort_eq_self_of_pairwise (r := VertexOrder.bfs.Before)
  · intro a b c hab hbc
    exact bfs_before_trans hab hbc
  · exact bfs_before_total
  · intro a b hab hba
    exact bfs_before_asymm hab hba
  · exact (breadthFirstVertices_perm t).symm
  · exact pairwise_breadthFirstVertices t

/-- Degrees along the fringe forest agree with degrees at its valid addresses. -/
theorem map_rootDegree_fringeForest {t : PlaneTree} {vs : List (List ℕ)}
    (hv : ∀ v ∈ vs, t.IsVertex v) :
    (fringeForest t vs).map PlaneTree.rootDegree = vs.map t.degreeAt := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨s, hs⟩ := hv v (by simp)
    have hv' : ∀ w ∈ vs, t.IsVertex w := fun w hw => hv w (by simp [hw])
    simp only [fringeForest, List.filterMap_cons, hs,
      List.map_cons, PlaneTree.degreeAt_of_fringe hs]
    exact congrArg (s.rootDegree :: ·) (by simpa only [fringeForest] using ih hv')

private theorem map_rootDegree_frontier (t : PlaneTree) (h : ℕ) :
    (PlaneForest.frontier h [t]).map PlaneTree.rootDegree =
      (generationAddresses t h).map t.degreeAt := by
  rw [← fringeForest_generationAddresses]
  apply map_rootDegree_fringeForest
  intro v hv
  exact (PlaneTree.mem_vertices_iff t v).mp (mem_generationAddresses.mp hv).1

private theorem generationAddresses_height_succ (t : PlaneTree) :
    generationAddresses t (t.treeHeight + 1) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  have hmem := mem_generationAddresses.mp hu
  have hheight := length_le_treeHeight_of_mem_vertices hmem.1
  omega

private theorem map_degreeAt_breadthFirstVertices (t : PlaneTree) :
    (breadthFirstVertices t).map t.degreeAt = PlaneForest.breadthFirstDegrees [t] := by
  have hdecomp := breadthFirst_take_frontier [t] (t.treeHeight + 1)
  have hfrontier : PlaneForest.frontier (t.treeHeight + 1) [t] = [] := by
    rw [← fringeForest_generationAddresses, generationAddresses_height_succ]
    rfl
  rw [hfrontier, PlaneForest.breadthFirst_nil, List.append_nil] at hdecomp
  change (breadthFirstVertices t).map t.degreeAt = (PlaneForest.breadthFirst [t]).map PlaneTree.rootDegree
  rw [hdecomp]
  simp only [breadthFirstVertices, List.map_flatMap]
  apply List.flatMap_congr
  intro h hh
  exact (map_rootDegree_frontier t h).symm

/-- Breadth-first jumps are the library breadth-first increments. -/
theorem codingJumps_bfs (t : PlaneTree) :
    codingJumps .bfs t = PlaneForest.breadthFirstIncrements [t] := by
  unfold codingJumps PlaneForest.breadthFirstIncrements
  rw [orderedVertices_bfs]
  calc
    _ = ((breadthFirstVertices t).map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
      List.map_map.symm
    _ = _ := by rw [map_degreeAt_breadthFirstVertices]

/-- The breadth-first coding path agrees with the library breadth-first walk through size. -/
theorem codingPath_bfs (t : PlaneTree) (i : ℕ) (hi : i ≤ t.size) :
    codingPath .bfs t i = t.breadthFirstWalk i := by
  rw [PlaneTree.breadthFirstWalk_eq_sum t i hi]
  unfold codingPath
  rw [show codingJumps .bfs t = PlaneForest.breadthFirstIncrements [t] from by
    unfold codingJumps PlaneForest.breadthFirstIncrements
    rw [orderedVertices_bfs]
    calc
      _ = ((breadthFirstVertices t).map t.degreeAt).map (fun d : ℕ => (d : ℤ) - 1) :=
        List.map_map.symm
      _ = _ := by rw [map_degreeAt_breadthFirstVertices]]

end StableBGWTailBounds
