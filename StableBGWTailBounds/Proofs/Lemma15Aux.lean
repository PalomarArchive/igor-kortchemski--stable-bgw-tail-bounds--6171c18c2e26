/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Defs
import StableBGWTailBounds.Proofs.CodingTransferAux
import BGW.Tree.BranchingOff
import Mathlib.Data.List.GetD

/-!
# Auxiliary BFS queue argument for Lemma 15 (iii)

The queue at a breadth-first position consists of the remaining vertices in the current
generation followed by the children of the processed prefix of that generation.
-/

public section

open BGW
open scoped BigOperators

namespace StableBGWTailBounds

open CodingTransferAux
private theorem length_fringeForest (t : PlaneTree) (vs : List (List ℕ))
    (hv : ∀ v ∈ vs, t.IsVertex v) : (fringeForest t vs).length = vs.length := by
  have h := map_rootDegree_fringeForest hv
  have hl := congrArg List.length h
  simpa only [List.length_map] using hl

private theorem length_frontier_generationAddresses (t : PlaneTree) (h : ℕ) :
    (PlaneForest.frontier h [t]).length = (generationAddresses t h).length := by
  rw [← fringeForest_generationAddresses]
  apply length_fringeForest
  intro v hv
  exact (PlaneTree.mem_vertices_iff t v).mp (mem_generationAddresses.mp hv).1

private theorem length_flatMap_frontier (ts : PlaneForest) (h : ℕ) :
    ((List.range h).flatMap fun k => PlaneForest.frontier k ts).length =
      PlaneForest.generationStart h ts := by
  induction h generalizing ts with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [PlaneForest.frontier]
    rw [List.length_append, ih (PlaneForest.nextGeneration ts)]
    rfl

private theorem get_flatMap_range_block {α : Type*} (F : ℕ → List α) {k H : ℕ} (hk : k < H) :
    ((((List.range H).flatMap F).drop ((List.range k).flatMap F).length).take (F k).length) =
      F k := by
  obtain ⟨r, hr, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [Nat.add_assoc k r 1, List.range_add (n := k) (m := r + 1),
    List.flatMap_append, List.drop_left]
  rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
  simp only [List.map_map, Function.comp_def, Nat.add_zero]
  rw [List.take_left]

private theorem queueAfter_take_drop (ts : PlaneForest) (n : ℕ) (hn : n ≤ ts.length) :
    PlaneForest.queueAfter n ts = ts.drop n ++ PlaneForest.nextGeneration (ts.take n) := by
  have h := PlaneForest.queueAfter_length_append (ts.take n) (ts.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

private theorem queueAfter_generation_add (t : PlaneTree) (k r : ℕ)
    (hr : r ≤ (PlaneForest.frontier k [t]).length) :
    PlaneForest.queueAfter (PlaneForest.generationStart k [t] + r) [t] =
      (PlaneForest.frontier k [t]).drop r ++
        PlaneForest.nextGeneration ((PlaneForest.frontier k [t]).take r) := by
  rw [PlaneForest.queueAfter_add, PlaneForest.queueAfter_generationStart,
    queueAfter_take_drop _ _ hr]

private theorem fringeForest_take (t : PlaneTree) (vs : List (List ℕ)) (r : ℕ)
    (hv : ∀ v ∈ vs, t.IsVertex v) :
    fringeForest t (vs.take r) = (fringeForest t vs).take r := by
  induction vs generalizing r with
  | nil => cases r <;> rfl
  | cons v vs ih =>
    obtain ⟨s, hs⟩ := hv v (by simp)
    have hv' : ∀ w ∈ vs, t.IsVertex w := fun w hw => hv w (by simp [hw])
    cases r with
    | zero => rfl
    | succ r => simpa [fringeForest, hs] using ih r hv'

private theorem fringeForest_drop (t : PlaneTree) (vs : List (List ℕ)) (r : ℕ)
    (hv : ∀ v ∈ vs, t.IsVertex v) :
    fringeForest t (vs.drop r) = (fringeForest t vs).drop r := by
  induction vs generalizing r with
  | nil => cases r <;> rfl
  | cons v vs ih =>
    obtain ⟨s, hs⟩ := hv v (by simp)
    have hv' : ∀ w ∈ vs, t.IsVertex w := fun w hw => hv w (by simp [hw])
    cases r with
    | zero => rfl
    | succ r => simpa [fringeForest, hs] using ih r hv'

private theorem mem_take_generation_iff (t : PlaneTree) (k r : ℕ) (v q : List ℕ)
    (hr : r < (generationAddresses t k).length)
    (hv : (generationAddresses t k)[r] = v) :
    q ∈ (generationAddresses t k).take (r + 1) ↔
      q ∈ generationAddresses t k ∧ (q = v ∨ List.Lex (· < ·) q v) := by
  let G := generationAddresses t k
  have hpair := pairwise_generationAddresses t k
  constructor
  · intro hq
    have hqG : q ∈ G := List.take_subset (r + 1) _ hq
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
    rw [List.getElem?_take] at hn
    split at hn
    next hnr =>
      have hnq := List.getElem?_eq_some_iff.mp hn
      refine ⟨hqG, ?_⟩
      by_cases hnr' : n = r
      · subst n
        exact Or.inl (hnq.2.symm.trans hv)
      · have hlt : n < r := by omega
        have hp := (List.pairwise_iff_getElem.mp hpair) n r hnq.1 hr hlt
        exact Or.inr (by simpa only [hnq.2, hv] using hp)
    next hnr => simp at hn
  · rintro ⟨hqG, hq⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hqG
    have hnq := List.getElem?_eq_some_iff.mp hn
    have hnr : n < r + 1 := by
      by_contra h
      have hrn : r < n := by omega
      have hp := (List.pairwise_iff_getElem.mp hpair) r n hr hnq.1 hrn
      rw [hv, hnq.2] at hp
      rcases hq with rfl | hlex
      · exact (_root_.asymm hp hp).elim
      · exact (_root_.asymm hlex hp).elim
    apply List.mem_of_getElem? (i := n)
    rw [List.getElem?_take, ite_eq_left hnr, List.getElem?_eq_getElem hnq.1, hnq.2]

private theorem mem_drop_generation_iff (t : PlaneTree) (k r : ℕ) (v q : List ℕ)
    (hr : r < (generationAddresses t k).length)
    (hv : (generationAddresses t k)[r] = v) :
    q ∈ (generationAddresses t k).drop (r + 1) ↔
      q ∈ generationAddresses t k ∧ List.Lex (· < ·) v q := by
  let G := generationAddresses t k
  have hpair := pairwise_generationAddresses t k
  constructor
  · intro hq
    have hqG : q ∈ G := List.drop_subset (r + 1) _ hq
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
    rw [List.getElem?_drop] at hn
    have hnq := List.getElem?_eq_some_iff.mp hn
    refine ⟨hqG, ?_⟩
    have hp := (List.pairwise_iff_getElem.mp hpair) r (r + 1 + n) hr hnq.1 (by omega)
    simpa only [hv, hnq.2] using hp
  · rintro ⟨hqG, hlex⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hqG
    have hnq := List.getElem?_eq_some_iff.mp hn
    have hrn : r < n := by
      by_contra h
      have hnr : n ≤ r := by omega
      rcases eq_or_lt_of_le hnr with heq | hlt
      · subst n
        have hvq : v = q := hv.symm.trans hnq.2
        rw [hvq] at hlex
        exact (_root_.asymm hlex hlex).elim
      · have hp := (List.pairwise_iff_getElem.mp hpair) n r hnq.1 hr hlt
        rw [hv, hnq.2] at hp
        exact (_root_.asymm hlex hp).elim
    apply List.mem_of_getElem? (i := n - (r + 1))
    have hnle : r + 1 ≤ n := by omega
    have heq : r + 1 + (n - (r + 1)) = n := by omega
    rw [List.getElem?_drop, heq, List.getElem?_eq_getElem hnq.1, hnq.2]

private theorem nextAddresses_valid {t : PlaneTree} {vs : List (List ℕ)} {w : List ℕ}
    (hv : ∀ q ∈ vs, t.IsVertex q) (hw : w ∈ nextAddresses t vs) : t.IsVertex w := by
  rw [nextAddresses, List.mem_flatMap] at hw
  obtain ⟨q, hq, hw⟩ := hw
  obtain ⟨s, hs⟩ := hv q hq
  rw [childAddresses, List.mem_map] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  rw [List.mem_range] at hc
  rw [PlaneTree.degreeAt_of_fringe hs] at hc
  exact (PlaneTree.isVertex_append_iff t q [c]).mpr
    ⟨s, hs, (PlaneTree.isVertex_singleton_iff s c).mpr hc⟩

private theorem mem_nextAddresses_take_iff (t : PlaneTree) (k r : ℕ) (v w : List ℕ)
    (hr : r < (generationAddresses t k).length)
    (hv : (generationAddresses t k)[r] = v) :
    w ∈ nextAddresses t ((generationAddresses t k).take (r + 1)) ↔
      w ∈ t.vertices ∧ w.length = v.length + 1 ∧
        (w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v) := by
  constructor
  · intro hw
    obtain ⟨q, hq, hw'⟩ := List.mem_flatMap.mp hw
    have hqG : q ∈ generationAddresses t k := List.take_subset (r + 1) _ hq
    have hqk := (mem_generationAddresses.mp hqG).2
    have hmemtake := (mem_take_generation_iff t k r v q hr hv).mp hq
    rw [childAddresses, List.mem_map] at hw'
    obtain ⟨c, hc, rfl⟩ := hw'
    rw [List.mem_range] at hc
    have hchild : (q ++ [c]) ∈ generationAddresses t (k + 1) := by
      rw [generationAddresses, nextAddresses, List.mem_flatMap]
      exact ⟨q, hqG, by simp [childAddresses, hc]⟩
    have hm := mem_generationAddresses.mp hchild
    have hvk : v.length = k := by
      have hvmem : v ∈ generationAddresses t k := by rw [← hv]; exact List.getElem_mem hr
      exact (mem_generationAddresses.mp hvmem).2
    refine ⟨hm.1, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    simp only [List.dropLast_concat]
    rcases hmemtake.2 with rfl | hlex
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hqk.trans hvk.symm, hlex⟩)
  · rintro ⟨hw, hlen, hparent⟩
    have hne : w ≠ [] := by
      intro h
      subst w
      simp at hlen
    let q := w.dropLast
    let c := w.getLast hne
    have hwq : q ++ [c] = w := List.dropLast_append_getLast hne
    have hqvert : t.IsVertex q := by
      apply PlaneTree.IsVertex.prefix (v := [c])
      rw [hwq]
      exact (PlaneTree.mem_vertices_iff t w).mp hw
    have hvk : k = v.length := by
      have hvmem : v ∈ generationAddresses t k := by rw [← hv]; exact List.getElem_mem hr
      exact (mem_generationAddresses.mp hvmem).2.symm
    have hqk : q.length = k := by simp [q, hlen, hvk]
    have hqG : q ∈ generationAddresses t k := mem_generationAddresses.mpr
      ⟨(PlaneTree.mem_vertices_iff t q).mpr hqvert, hqk⟩
    have hqv : q = v ∨ List.Lex (· < ·) q v := by
      change w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v at hparent
      rcases hparent with h | h
      · exact Or.inl h
      · rcases h with hlt | ⟨heq, hlex⟩
        · rw [List.length_dropLast] at hlt
          omega
        · exact Or.inr hlex
    have hqtake := (mem_take_generation_iff t k r v q hr hv).mpr ⟨hqG, hqv⟩
    have hc : c < t.degreeAt q := by
      obtain ⟨s, hs⟩ := hqvert
      rw [PlaneTree.degreeAt_of_fringe hs]
      apply (PlaneTree.isVertex_singleton_iff s c).mp
      obtain ⟨r', hr'⟩ := (PlaneTree.mem_vertices_iff t w).mp hw
      rw [← hwq, PlaneTree.fringe?_append, hs, Option.bind_some] at hr'
      exact ⟨r', hr'⟩
    rw [← hwq, nextAddresses, List.mem_flatMap]
    refine ⟨q, hqtake, ?_⟩
    rw [childAddresses, List.mem_map]
    exact ⟨c, List.mem_range.mpr hc, rfl⟩

private theorem mem_drop_generation_vertex_iff (t : PlaneTree) (k r : ℕ) (v w : List ℕ)
    (hr : r < (generationAddresses t k).length)
    (hv : (generationAddresses t k)[r] = v) :
    w ∈ (generationAddresses t k).drop (r + 1) ↔
      w ∈ t.vertices ∧ w.length = v.length ∧ VertexOrder.bfs.Before v w := by
  rw [mem_drop_generation_iff t k r v w hr hv]
  constructor
  · rintro ⟨hw, hlex⟩
    have hlen := (mem_generationAddresses.mp hw).2
    have hvk : v.length = k := by
      have hvmem : v ∈ generationAddresses t k := by rw [← hv]; exact List.getElem_mem hr
      exact (mem_generationAddresses.mp hvmem).2
    exact ⟨(mem_generationAddresses.mp hw).1, hlen.trans hvk.symm,
      Or.inr ⟨hvk.trans hlen.symm, hlex⟩⟩
  · rintro ⟨hw, hlen, hbefore⟩
    have hwG : w ∈ generationAddresses t k := by
      apply mem_generationAddresses.mpr
      have hvk : v.length = k := by
        have hvmem : v ∈ generationAddresses t k := by rw [← hv]; exact List.getElem_mem hr
        exact (mem_generationAddresses.mp hvmem).2
      exact ⟨hw, hlen.trans hvk⟩
    refine ⟨hwG, ?_⟩
    rcases hbefore with hlt | ⟨heq, hlex⟩
    · exact (Nat.lt_irrefl _ (hlen ▸ hlt)).elim
    · exact hlex

private theorem pairwise_nextAddresses_take (t : PlaneTree) (k r : ℕ) :
    (nextAddresses t ((generationAddresses t k).take r)).Pairwise (List.Lex (· < ·)) := by
  have hp := (pairwise_generationAddresses t k).take (i := r)
  rw [nextAddresses, List.pairwise_flatMap]
  constructor
  · intro q hq
    exact pairwise_childAddresses t q
  · rw [List.pairwise_iff_getElem] at hp ⊢
    intro i j hi hj hij x hx y hy
    have hfi := List.getElem_mem hi
    have hfj := List.getElem_mem hj
    have hgi : ((generationAddresses t k).take r)[i] ∈ generationAddresses t k :=
      List.take_subset r _ hfi
    have hgj : ((generationAddresses t k).take r)[j] ∈ generationAddresses t k :=
      List.take_subset r _ hfj
    have hlen : ((generationAddresses t k).take r)[i].length =
        ((generationAddresses t k).take r)[j].length := by
      rw [(mem_generationAddresses.mp hgi).2, (mem_generationAddresses.mp hgj).2]
    rw [childAddresses, List.mem_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    exact lex_append_of_length_eq hlen (hp i j hi hj hij) [c] [d]

private theorem ncard_eq_list_length {S : Set (List ℕ)} {l : List (List ℕ)}
    (hfin : S.Finite) (hl : l.Nodup) (hmem : ∀ w, w ∈ l ↔ w ∈ S) : S.ncard = l.length := by
  classical
  rw [Set.ncard_eq_toFinset_card S hfin, ← List.toFinset_card_of_nodup hl]
  congr 1
  ext w
  rw [Set.Finite.mem_toFinset, List.mem_toFinset, ← hmem w]

private theorem queue_length_card_at_generation (t : PlaneTree) (k r : ℕ) (v : List ℕ)
    (hr : r < (generationAddresses t k).length)
    (hv : (generationAddresses t k)[r] = v) :
    (PlaneForest.queueAfter (PlaneForest.generationStart k [t] + (r + 1)) [t]).length =
      {w | w ∈ t.vertices ∧ w.length = v.length + 1 ∧
          (w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v)}.ncard +
        {w | w ∈ t.vertices ∧ w.length = v.length ∧ VertexOrder.bfs.Before v w}.ncard := by
  let G := generationAddresses t k
  have hvalid : ∀ q ∈ G, t.IsVertex q := by
    intro q hq
    exact (PlaneTree.mem_vertices_iff t q).mp (mem_generationAddresses.mp hq).1
  have hvalidTake : ∀ q ∈ G.take (r + 1), t.IsVertex q :=
    fun q hq => hvalid q (List.take_subset (r + 1) _ hq)
  have hvalidDrop : ∀ q ∈ G.drop (r + 1), t.IsVertex q :=
    fun q hq => hvalid q (List.drop_subset (r + 1) _ hq)
  have hvalidNext : ∀ q ∈ nextAddresses t (G.take (r + 1)), t.IsVertex q :=
    fun q hq => nextAddresses_valid hvalidTake hq
  have hnextNodup : (nextAddresses t (G.take (r + 1))).Nodup :=
    (pairwise_nextAddresses_take t k (r + 1)).nodup
  have hdropNodup : (G.drop (r + 1)).Nodup :=
    (pairwise_generationAddresses t k).drop.nodup
  have hnextCard := ncard_eq_list_length
    (t.vertices.finite_toSet.subset fun w hw => hw.1) hnextNodup
    (fun w => mem_nextAddresses_take_iff t k r v w hr hv)
  have hdropCard := ncard_eq_list_length
    (t.vertices.finite_toSet.subset fun w hw => hw.1) hdropNodup
    (fun w => mem_drop_generation_vertex_iff t k r v w hr hv)
  have hr' : r + 1 ≤ (PlaneForest.frontier k [t]).length := by
    rw [length_frontier_generationAddresses]
    exact Nat.succ_le_of_lt hr
  have hq := queueAfter_generation_add t k (r + 1) hr'
  have hdrop : (PlaneForest.frontier k [t]).drop (r + 1) = fringeForest t (G.drop (r + 1)) := by
    rw [← fringeForest_generationAddresses, fringeForest_drop t G (r + 1) hvalid]
  have hnext : PlaneForest.nextGeneration ((PlaneForest.frontier k [t]).take (r + 1)) =
      fringeForest t (nextAddresses t (G.take (r + 1))) := by
    rw [← fringeForest_generationAddresses, ← fringeForest_take t G (r + 1) hvalid,
      fringeForest_nextAddresses]
  rw [hdrop, hnext] at hq
  have hlenDrop : (fringeForest t (G.drop (r + 1))).length = (G.drop (r + 1)).length :=
    length_fringeForest t _ hvalidDrop
  have hlenNext : (fringeForest t (nextAddresses t (G.take (r + 1)))).length =
      (nextAddresses t (G.take (r + 1))).length :=
    length_fringeForest t _ hvalidNext
  rw [hq, List.length_append, hlenDrop, hlenNext, ← hnextCard, ← hdropCard,
    Nat.add_comm]
  rfl

/-- The FIFO queue-length form of Lemma 15 (iii). -/
theorem lemma15_iii_aux (t : PlaneTree) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t.size) :
    let v := (orderedVertices .bfs t).getD (i - 1) []
    codingPath .bfs t i + 1 =
      {w | w ∈ t.vertices ∧ w.length = v.length + 1 ∧
          (w.dropLast = v ∨ VertexOrder.bfs.Before w.dropLast v)}.ncard +
        {w | w ∈ t.vertices ∧ w.length = v.length ∧ VertexOrder.bfs.Before v w}.ncard := by
  let m := i - 1
  let v := (orderedVertices .bfs t).getD m []
  have hm : m < t.size := by simp only [m]; omega
  have hBlen : (CodingTransferAux.breadthFirstVertices t).length = t.size := by
    have hp := (CodingTransferAux.breadthFirstVertices_perm t).length_eq
    simpa only [PlaneTree.length_vertices] using hp
  have hmB : m < (CodingTransferAux.breadthFirstVertices t).length := by simpa only [hBlen] using hm
  have hmOrd : m < (orderedVertices .bfs t).length := by
    rw [orderedVertices_bfs, hBlen]
    exact hm
  have hmval : (CodingTransferAux.breadthFirstVertices t)[m]? = some v := by
    change (CodingTransferAux.breadthFirstVertices t)[m]? = some ((orderedVertices .bfs t).getD m [])
    rw [← orderedVertices_bfs, List.getD_eq_getElem _ _ hmOrd,
      List.getElem?_eq_getElem hmOrd]
  have hvvert : v ∈ t.vertices := by
    apply (mem_breadthFirstVertices_iff t v).mp
    exact List.mem_of_getElem? hmval
  let k := v.length
  have hk : k < t.treeHeight + 1 := by
    have hh := length_le_treeHeight_of_mem_vertices hvvert
    simp only [k]
    omega
  have hvG : v ∈ generationAddresses t k :=
    mem_generationAddresses.mpr ⟨hvvert, rfl⟩
  obtain ⟨r, hr⟩ := List.getElem?_of_mem hvG
  have hr' := List.getElem?_eq_some_iff.mp hr
  have hstart : ((List.range k).flatMap (generationAddresses t)).length =
      PlaneForest.generationStart k [t] := by
    rw [← length_flatMap_frontier]
    simp only [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro h hh
    exact (length_frontier_generationAddresses t h).symm
  have hblock := get_flatMap_range_block (generationAddresses t) hk
  have hblockval := congrArg (fun l : List (List ℕ) => l[r]?) hblock
  rw [hstart, List.getElem?_take, ite_eq_left hr'.1, List.getElem?_drop, hr] at hblockval
  have hindex : m = PlaneForest.generationStart k [t] + r := by
    apply (CodingTransferAux.breadthFirstVertices_nodup t).eq_of_getElem?_eq hmB
    exact hmval.trans hblockval.symm
  have hrv : (generationAddresses t k)[r]'hr'.1 = v := hr'.2
  have hq := queue_length_card_at_generation t k r v hr'.1 hrv
  have hitime : PlaneForest.generationStart k [t] + (r + 1) = i := by
    simp only [m] at hindex
    omega
  rw [hitime] at hq
  dsimp only [v] at hq ⊢
  simp only [m] at hq ⊢
  rw [codingPath_bfs t i hit]
  unfold PlaneTree.breadthFirstWalk
  rw [hq]
  push_cast
  omega

end StableBGWTailBounds
